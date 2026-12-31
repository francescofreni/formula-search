"""Read the scalar declarations emitted by discovery and specialize them."""

import re
from dataclasses import dataclass
from functools import cache
from itertools import permutations
from pathlib import Path
from typing import Any

from discovery.loop import criterion_lang as crit
from formula_search.graph import ADMG
from formula_search.lean.ir import (
    Div,
    LeanExpr,
    Mul,
    Prob,
    Sum,
    factors,
    product,
    variables,
)

ROOT = Path(__file__).resolve().parents[2] / "lean"
MODULES = ROOT / ".lake/pearl"
NAMES = "TYAB"


class Declaration:
    """Parser for the small, machine-generated F and C grammar, not Lean."""

    def __init__(self, source: str):
        self.tokens = iter(re.findall(r"\.\w+|\w+|[^\s]", source))

    def expect(self, token: str) -> None:
        if next(self.tokens) != token:
            raise ValueError(f"Expected {token}")

    def indices(self) -> list[int]:
        opening = next(self.tokens)
        if opening == "∅":
            return []
        closing = {"[": "]", "{": "}"}[opening]
        result = []
        while (item := next(self.tokens)) != closing:
            if item != ",":
                result.append(int(item))
        return result

    def names(self) -> frozenset[str]:
        return frozenset(NAMES[i] for i in self.indices())

    def prob(self, *, pair: bool = False) -> Prob:
        output = NAMES[int(next(self.tokens))]
        if pair:
            self.expect(",")
        return Prob(frozenset([output]), self.names())

    def term(self) -> Sum:
        for token in ("{", "summed", ":", "="):
            self.expect(token)
        over = self.names()
        for token in (",", "factors", ":", "=", "["):
            self.expect(token)
        factors = []
        while True:
            self.expect("(")
            factors.append(self.prob(pair=True))
            self.expect(")")
            if next(self.tokens) == "]":
                break
        self.expect("}")
        return Sum(over, product(factors))

    def formula(self) -> LeanExpr:
        self.expect("(")
        op = next(self.tokens)
        result: LeanExpr
        if op == ".prob":
            result = self.prob()
        elif op == ".sum":
            result = Sum(self.names(), self.formula())
        elif op == ".mul":
            result = Mul(self.formula(), self.formula())
        elif op == ".div":
            result = Div(self.formula(), self.formula())
        else:
            raise ValueError(op)
        self.expect(")")
        return result

    def roles(self) -> list[str]:
        return [crit.ROLES[i] for i in self.indices()]

    def criterion(self) -> dict[str, Any]:
        token = next(self.tokens)
        if token in (".tt", ".ff"):
            return {"op": "true" if token == ".tt" else "false"}
        if token != "(":
            raise ValueError(f"Expected a criterion, got {token}")
        op = next(self.tokens)[1:]
        result: dict[str, Any] = {"op": op}
        if op in ("and", "or"):
            result["args"] = [self.criterion(), self.criterion()]
        elif op == "not":
            result["arg"] = self.criterion()
        else:
            self.expect("⟨")
            result["bar"] = self.roles()
            self.expect(",")
            result["under"] = self.roles()
            self.expect("⟩")
            if op == "dsep":
                result.update(x=self.roles(), z=self.roles(), s=self.roles())
            else:
                for key in ("u", "v"):
                    result[key] = crit.ROLES[int(next(self.tokens))]
        self.expect(")")
        return result


@dataclass(frozen=True)
class Shape:
    name: str
    expr: LeanExpr
    criterion: dict[str, Any]
    nested: bool

    def holds(self, graph: ADMG, binding: tuple[str, ...]) -> bool:
        parents = {v: graph.parents([v]) for v in graph.nodes}
        return crit.holds(
            self.criterion,
            parents,
            dict(zip(crit.ROLES, binding, strict=False)),
        )


@cache
def archive() -> tuple[Shape, ...]:
    shapes = []
    for path in sorted(ROOT.glob("Proofs/Shape*/Sufficient.lean")):
        source = path.read_text(encoding="utf-8")
        f, c = re.findall(r"^def [FC] : (.+)$", source, re.M)
        nested = f.startswith("Formula ")
        formula = Declaration(f.split(" := ", 1)[1])
        expr = formula.formula() if nested else formula.term()
        parser = Declaration(c.split(" := ", 1)[1])
        criterion = parser.criterion()
        if next(parser.tokens, None) or next(formula.tokens, None):
            raise ValueError(path)
        crit.check(criterion, len(variables(expr) | {"T", "Y"}))
        shapes.append(Shape(path.parent.name, expr, criterion, nested))
    if not shapes:
        raise FileNotFoundError(ROOT / "Proofs")
    return tuple(shapes)


def rename(expr: LeanExpr, mapping: dict[str, str]) -> LeanExpr:
    def names(group: frozenset[str]) -> frozenset[str]:
        return frozenset(mapping[x] for x in group)

    if isinstance(expr, Prob):
        return Prob(names(expr.outputs), names(expr.inputs))
    if isinstance(expr, Sum):
        return Sum(names(expr.variables), rename(expr.body, mapping))
    if isinstance(expr, Mul):
        return Mul(rename(expr.left, mapping), rename(expr.right, mapping))
    if isinstance(expr, Div):
        return Div(
            rename(expr.numerator, mapping), rename(expr.denominator, mapping)
        )
    return expr


def expanded(graph: ADMG) -> ADMG:
    """Use the concrete emitter's one-root-per-edge graph throughout."""
    edges = set(graph.directed)
    nodes = set(graph.nodes)
    for edge in sorted(graph.bidirected, key=sorted):
        root = f"_latent{len(nodes)}"
        while root in nodes:
            root += "_"
        nodes.add(root)
        edges.update((root, v) for v in edge)
    return ADMG(frozenset(nodes), frozenset(edges))


@cache
def normalized(expr: LeanExpr) -> LeanExpr:
    """Compare products modulo AC, and adjacent disjoint finite sums as one."""
    if isinstance(expr, Mul):
        return product(
            sorted((normalized(p) for p in factors(expr)), key=repr)
        )
    if isinstance(expr, Sum):
        child = normalized(expr.body)
        if isinstance(child, Sum) and expr.variables.isdisjoint(
            child.variables
        ):
            return Sum(expr.variables | child.variables, child.body)
        return Sum(expr.variables, child)
    if isinstance(expr, Div):
        return Div(normalized(expr.numerator), normalized(expr.denominator))
    return expr


def match(
    graph: ADMG, treatment: str, outcome: str, expr: LeanExpr
) -> tuple[Shape, tuple[str, ...]] | None:
    others = variables(expr) - {treatment, outcome}
    if len(others) > 2 or not others <= graph.nodes:
        return None
    for rest in permutations(sorted(others)):
        binding = (treatment, outcome, *rest)
        pattern = rename(expr, dict(zip(binding, NAMES, strict=False)))
        for shape in archive():
            if normalized(pattern) == normalized(shape.expr) and shape.holds(
                expanded(graph), binding
            ):
                return shape, binding
    return None


def _literal(expr: LeanExpr, binding: tuple[str, ...]) -> str:
    """Emit the submitted product order, with adjacent sums flattened."""

    def group(names: frozenset[str]) -> str:
        ids = sorted(binding.index(v) for v in names)
        return "{" + ", ".join(map(str, ids)) + "}" if ids else "∅"

    if isinstance(expr, Prob):
        (v,) = expr.outputs
        return f"(.prob {binding.index(v)} {group(expr.inputs)})"
    if isinstance(expr, Sum):
        over, body = expr.variables, expr.body
        while isinstance(body, Sum) and over.isdisjoint(body.variables):
            over, body = over | body.variables, body.body
        return f"(.sum {group(over)} {_literal(body, binding)})"
    if isinstance(expr, Mul):
        return f"(.mul {_literal(expr.left, binding)} {_literal(expr.right, binding)})"
    if isinstance(expr, Div):
        return f"(.div {_literal(expr.numerator, binding)} {_literal(expr.denominator, binding)})"
    raise ValueError("Constant terms are outside the archive grammar.")


def specialize(
    graph: ADMG,
    shape: Shape,
    binding: tuple[str, ...],
    expr: LeanExpr | None = None,
) -> str:
    """Lean rechecks the criterion, binding, acyclicity and theorem type."""
    dag = expanded(graph)
    nodes = dag.topological_order()
    n, k = len(nodes), len(binding)
    if k != len(variables(shape.expr) | {"T", "Y"}) or len(set(binding)) != k:
        raise ValueError("Expected one distinct node per role")
    parents = []
    for node in nodes:
        indices = sorted(nodes.index(p) for p in dag.parents([node]))
        parents.append(
            "{" + ", ".join(map(str, indices)) + "}" if indices else "∅"
        )
    roles = ", ".join(str(nodes.index(v)) for v in binding)
    valid = "Formula.ValidAll" if shape.nested else "ValidAll"
    if expr is None:
        expr = rename(shape.expr, dict(zip(NAMES, binding, strict=False)))
    return f"""import Bridge
import IdTheory.Formula
import Proofs.{shape.name}.Sufficient
open IdTheory IdTheory.Discovered.{shape.name}
namespace CausalLean.Problem
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
def graph : Graph (Fin {n}) := ![{', '.join(parents)}]
def binding : Fin {k} → Fin {n} := ![{roles}]
def submitted : Formula (Fin {k}) := {_literal(expr, binding)}
theorem generalizes : ∀ m (H : Graph (Fin m)), Acyclic H →
    ∀ r : Fin {k} → Fin m, Function.Injective r → C.Holds H r →
    {valid} H (F.map r) (r 0) (r 1) :=
  sufficient Bridge.doCalculusAll
theorem instantiated :
    {valid} graph (F.map binding) (binding 0) (binding 1) := by
  apply generalizes
  · exact ⟨Fin.val, by decide +kernel⟩
  · unfold Function.Injective
    decide +kernel
  · decide +kernel
theorem formula_identifies :
    Formula.ValidAll graph (submitted.map binding) (binding 0) (binding 1) := by
  intro card M x
  rw [← instantiated card M x]
  simp [submitted, F, Formula.map, Formula.eval, Term.map, Term.eval,
    mul_assoc, mul_comm, mul_left_comm]
#print axioms formula_identifies
end CausalLean.Problem
"""
