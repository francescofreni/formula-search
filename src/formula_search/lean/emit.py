"""Write a derivation as a Lean 4 proof over PearlDoCalculus.

The file states the graph as a ``DAG (Fin n)``, the query and the formula
as ``Expr (Fin n)``, and proves ``Derives G U query formula``: the query
rewrites to the formula by the rules of do-calculus and of probability.
With the library's soundness theorem this gives ``formula_identifies``: in
every causal model on the graph with finite value types and a positive
observed law, the formula equals the query.

Latent common causes come first in the numbering, as roots, and the
observed variables follow in a topological order, so every edge goes up and
the identity is a rank. Each step is a ``have`` with its statement written
out, so that side conditions and equalities of sets are closed by
``decide``.

A formula that the search first rewrites (:class:`~formula_search.lean.
search.Simplified`) has a second part: the file derives the simpler formula
from the query, and proves that the two formulas are equal by the steps of
the rewriting, stated about ``CausalLean.veval`` of ``versions.lean``. A
formula with versions is itself a ``VExpr``, and the theorem then reads the
query at version 0 of every variable.
"""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass
from importlib import resources
from itertools import pairwise

from ..docalculus import Query
from ..graph import ADMG
from .ir import (
    Div,
    LeanExpr,
    Mul,
    One,
    Prob,
    Sum,
    UnsupportedFormula,
    base,
    factors,
    has_versions,
    lean_prob,
    lean_set,
    lean_versions,
    product,
    pulled,
    separate,
    to_hiprof,
    to_lean,
    to_lean_versions,
    version,
)
from .search import (
    Average,
    Base,
    Chain,
    Conditional,
    Marginal,
    Nested,
    Proof,
    Pulled,
    Simplified,
    averaged,
)
from .simplify import Rewrite

IMPORTS = (
    "import PearlDoCalculus.Formula.Simplify\n"
    "import PearlDoCalculus.Computable.DSep\n"
)
NAMESPACE = "CausalLean.Problem"
STATEMENT = "theorem derives_formula : Derives G U query formula := by"
# Deciding d-separation in a graph of nine vertices exceeds the default
# limits of the elaborator, so the kernel evaluates, without those limits.
OPTIONS = "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
_DECIDE = "(by decide +kernel)"
_REFL = "Derives.refl _"


@dataclass(frozen=True)
class Problem:
    """A graph, a query, and a formula, with the numbering of the variables.

    :param index: The number of each observed variable.
    :param latents: The bidirected edges, in the order of their numbers.
    """

    graph: ADMG
    query: Query
    formula: LeanExpr
    index: dict[str, int]
    latents: tuple[frozenset[str], ...]

    @classmethod
    def of(cls, graph: ADMG, query: Query, formula: LeanExpr) -> Problem:
        latents = tuple(sorted(graph.bidirected, key=sorted))
        index = {
            node: number
            for number, node in enumerate(
                graph.topological_order(), start=len(latents)
            )
        }
        return cls(graph, query, formula, index, latents)

    @property
    def size(self) -> int:
        return len(self.latents) + len(self.index)

    def prob(self, query: Query) -> str:
        return lean_prob(
            query.outcomes, query.conditions, query.treatments, self.index
        )

    def set(self, names: Iterable[str]) -> str:
        return lean_set(names, self.index)

    def term(self, expr: LeanExpr) -> str:
        return to_lean(expr, self.index)

    @property
    def versioned(self) -> bool:
        """Whether the formula is a ``VExpr``, with copies as versions."""
        return has_versions(self.formula)

    def vterm(self, expr: LeanExpr) -> str:
        return to_lean_versions(expr, self.index)


def definitions(problem: Problem) -> str:
    """Return the definitions of the graph, the query, and the formula."""
    edges = sorted(
        [
            (problem.index[a], problem.index[b])
            for a, b in problem.graph.directed
        ]
        + [
            (number, problem.index[child])
            for number, latent in enumerate(problem.latents)
            for child in latent
        ]
    )
    relation = " ∨ ".join(f"(u = {a} ∧ v = {b})" for a, b in edges) or "False"
    names = ", ".join(
        [
            f"{number} = latent {' <-> '.join(sorted(latent))}"
            for number, latent in enumerate(problem.latents)
        ]
        + [f"{number} = {node}" for node, number in problem.index.items()]
    )
    fin = f"Fin {problem.size}"
    latents = (
        "{" + ", ".join(map(str, range(len(problem.latents)))) + "}"
        if problem.latents
        else "∅"
    )
    if problem.versioned:
        kind = f"CausalLean.VExpr ({fin})"
        formula = problem.vterm(problem.formula)
        note = (
            " A copy is a version of its\nvariable: a term reads version `k` "
            "of each variable `v` that its list names by\n`(v, k)`, and "
            "version 0 of the others, and `.sum S k` sums over version `k` "
            "of `S`."
        )
    else:
        kind, formula = f"Expr ({fin})", problem.term(problem.formula)
        note = ""
    return f"""
/-- The graph `{problem.graph}`. Numbering: {names}. -/
def G : DAG ({fin}) where
  edge u v := {relation}
  decEdge := fun u v => inferInstanceAs (Decidable ({relation}))
  rank v := v.val
  rank_strict_mono := by decide

/-- The latent variables. -/
def U : Finset ({fin}) := {latents}

/-- The query `{problem.query}`. -/
def query : Expr ({fin}) := {problem.prob(problem.query)}

/-- The formula `{_written(problem.formula)}`.{note} -/
def formula : {kind} := {formula}

"""


def _written(formula: LeanExpr) -> str:
    try:
        return to_hiprof(formula)
    except UnsupportedFormula:
        return "formula"


def header(problem: Problem, *, versions: bool = False) -> str:
    """Return the file up to the statement of ``derives_formula``.

    It holds the imports, the support lemmas, and the :func:`definitions`.

    :param versions: Whether to include ``versions.lean``, which a formula
        with versions or a rewriting needs.
    """
    package = resources.files(__package__)
    support = package.joinpath("support.lean").read_text()
    if versions:
        support += "\n" + package.joinpath("versions.lean").read_text()
    return (
        f"{IMPORTS}\n{support}\n"
        "open PearlDoCalculus DAG DoCalculus DoCalc Formula\n\n"
        f"namespace {NAMESPACE}\n\n{OPTIONS}{definitions(problem)}"
    )


def footer(problem: Problem) -> str:
    """Return the file after the proof of ``derives_formula``."""
    fin = f"Fin {problem.size}"
    return f"""
/-- The formula equals the query in every causal model on the graph with a positive
observed law. -/
theorem formula_identifies {{α : {fin} → Type*}} (M : G.CausalModel α)
    (hpos : ∀ a, M.marginal Uᶜ a ≠ 0) : eval M formula = eval M query :=
  (derives_sound derives_formula M hpos).symm

#print axioms formula_identifies

end {NAMESPACE}
"""


def _sep(conditions: list[str] | None, statement: str) -> str:
    if conditions is None:
        return _DECIDE
    if statement not in conditions:
        conditions.append(statement)
    return f"sep{conditions.index(statement)}"


def _parameters(problem: Problem, conditions: list[str]) -> str:
    return f"(G : DAG (Fin {problem.size}))" + "".join(
        f"\n    (sep{i} : {condition})"
        for i, condition in enumerate(conditions)
    )


def _arguments(conditions: list[str], concrete: bool) -> str:
    return " ".join(
        [
            "G",
            *(
                _DECIDE if concrete else f"sep{i}"
                for i in range(len(conditions))
            ),
        ]
    )


def lean_file(
    problem: Problem, proof: Proof | Simplified, *, generalize: bool = False
) -> str:
    """Return a Lean file that proves the formula of ``problem`` by ``proof``."""
    conditions: list[str] | None = [] if generalize else None
    if isinstance(proof, Simplified):
        return _simplified_file(problem, proof, conditions)
    writer = _Writer(problem, conditions)
    final = writer.derive(proof)
    body = "\n".join(f"  {line}" for line in [*writer.lines, f"exact {final}"])
    if conditions is not None:
        body = (
            f"theorem generalizes {_parameters(problem, conditions)} :\n"
            f"    Derives G U query formula := by\n{body}\n\n"
            f"{STATEMENT}\n  exact generalizes {_arguments(conditions, True)}"
        )
    else:
        body = f"{STATEMENT}\n{body}"
    return f"{header(problem)}{body}\n{footer(problem)}"


def _simplified_file(
    problem: Problem, proof: Simplified, conditions: list[str] | None
) -> str:
    """Return the file for a formula that is rewritten and then derived."""
    fin = f"Fin {problem.size}"
    simple = proof.premise.expr
    writer = _Writer(problem, conditions)
    derived = writer.derive(proof.premise)
    direct_conditions = list(conditions or [])
    derivation = _indented([*writer.lines, f"exact {derived}"])
    rewriter = _Rewriter(problem, conditions)
    equal = rewriter.equal(proof.rewrite, simple)
    if problem.versioned:
        binder = f"\n    (σ : ∀ p : {fin} × ℕ, α p.1)"
        claim = (
            "CausalLean.veval M formula σ = eval M query (fun v => σ (v, 0))"
        )
        last = f"exact CausalLean.identifies hpos {equal} derives_simple σ"
        reading = ", which is read at version 0 of every variable,"
    else:
        binder, claim = "", "eval M formula = eval M query"
        last = (
            f"exact (CausalLean.eval_of_veval {equal}).trans "
            "(derives_sound derives_simple M hpos).symm"
        )
        reading = ""
    parameters = ""
    name = "formula_identifies"
    specialize = ""
    signature = f"""{{α : {fin} → Type*}} (M : G.CausalModel α)
    (hpos : ∀ a, M.marginal Uᶜ a ≠ 0){binder} :
    {claim}"""
    if conditions is not None:
        parameters = " " + _parameters(problem, conditions)
        name = "generalizes"
        last = last.replace(
            "derives_simple",
            f"(derives_simple {_arguments(direct_conditions, False)})",
        )
        specialize = (
            f"\ntheorem formula_identifies {signature} :=\n"
            f"  generalizes {_arguments(conditions, True)} M hpos"
            + (" σ" if problem.versioned else "")
            + "\n"
        )
    return f"""{header(problem, versions=True)}\
/-- A simpler formula, `{_written(simple)}`, which equals the formula. -/
def simple : Expr ({fin}) := {problem.term(simple)}

theorem derives_simple{_parameters(problem, direct_conditions) if conditions is not None else ""} : Derives G U query simple := by
{derivation}

/-- The formula equals the query{reading} in every causal model
on the graph with a positive observed law. -/
theorem {name}{parameters} {signature} := by
{_indented([*rewriter.lines, last])}
{specialize}
#print axioms formula_identifies

end {NAMESPACE}
"""


def _indented(lines: Iterable[str]) -> str:
    return "\n".join(f"  {line}" for line in lines)


def _bare(term: Prob) -> Prob:
    """Return a term over the names of its variables, without versions."""
    return Prob(
        frozenset(map(base, term.outputs)), frozenset(map(base, term.inputs))
    )


class _Rewriter:
    """The steps of a rewriting, as ``have`` lines about ``veval M``.

    Each line states the two formulas in full, as ``VExpr`` terms, so that
    Lean decides the side conditions and the equalities of sets.
    """

    def __init__(
        self, problem: Problem, conditions: list[str] | None = None
    ) -> None:
        self.conditions = conditions
        self.problem = problem
        self.lines: list[str] = []
        self._names: dict[Rewrite, str] = {}

    def have(self, before: str, after: str, term: str) -> str:
        """Add ``have s : veval M before = veval M after``; return ``s``."""
        name = f"s{len(self.lines)}"
        self.lines.append(
            f"have {name} : CausalLean.veval M {before} = "
            f"CausalLean.veval M {after} := {term}"
        )
        return name

    def equal(self, rewrite: Rewrite, simple: LeanExpr) -> str:
        """Add the steps from the formula to ``simple``, an expression.

        :returns: The name of the conclusion. It is about the formula as a
            ``VExpr`` if the formula has versions, and as an expression read
            at version 0 otherwise.
        """
        p = self.problem
        steps = []
        start = p.vterm(rewrite.before)
        if not p.versioned:
            start = f"(.atom {p.term(rewrite.before)} [])"
            steps.append(
                self.have(
                    start,
                    p.vterm(rewrite.before),
                    f"(CausalLean.veval_collapse {p.vterm(rewrite.before)} "
                    f"[] {_DECIDE}).symm",
                )
            )
        if not rewrite.trivial:
            steps.append(self.write(rewrite))
        end = f"(.atom {p.term(simple)} [])"
        steps.append(
            self.have(
                p.vterm(rewrite.after),
                end,
                f"CausalLean.veval_collapse {p.vterm(rewrite.after)} [] "
                f"{_DECIDE}",
            )
        )
        return self.have(start, end, _trans(steps))

    def write(self, rewrite: Rewrite) -> str:
        """Add the steps of ``rewrite``; return the name of its conclusion."""
        if rewrite.trivial:
            return "rfl"
        if rewrite not in self._names:
            p = self.problem
            self._names[rewrite] = self.have(
                p.vterm(rewrite.before),
                p.vterm(rewrite.after),
                self._term(rewrite),
            )
        return self._names[rewrite]

    def _term(self, rewrite: Rewrite) -> str:
        p = self.problem
        before, rule = rewrite.before, rewrite.rule
        if rule == "symm":
            return f"{self.write(rewrite.parts[0])}.symm"
        if rule == "trans":
            return _trans([self.write(part) for part in rewrite.parts])
        if rule in ("mul", "div"):
            left, right = (self.write(part) for part in rewrite.parts)
            return f"CausalLean.veval_{rule} {left} {right}"
        if rule == "perm":
            return f"CausalLean.veval_of_perm {_DECIDE}"
        if rule in ("cancel", "div_self"):
            assert isinstance(before, Div)
            divisor = p.vterm(before.denominator)
            if rule == "div_self":
                return f"CausalLean.veval_div_self hpos {divisor} {_DECIDE}"
            return (
                f"CausalLean.veval_mul_div_cancel hpos "
                f"{p.vterm(rewrite.after)} {divisor} {_DECIDE}"
            )
        if rule in ("rule1", "chain"):
            assert isinstance(before, Prob)
            return self._within(before, rewrite)
        assert isinstance(before, Sum)
        return self._sum(before, rewrite)

    def _bound(self, expr: Sum) -> str:
        """Write the variables and the version that a sum binds."""
        (copy,) = {version(name) for name in expr.variables}
        return f"{self.problem.set(map(base, expr.variables))} {copy}"

    def _derives(self, term: str, source: str, target: str) -> str:
        """Write a step of the library, restated between two expressions."""
        return (
            f"(CausalLean.cast ({term}) {_DECIDE} {_DECIDE} : "
            f"Derives G U {source} {target})"
        )

    def _within(self, before: Prob, rewrite: Rewrite) -> str:
        """Write Rule 1 or the chain rule inside one term."""
        p = self.problem
        after = rewrite.after
        names = before.outputs | before.inputs
        versions = lean_versions(names, p.index)
        source = p.term(_bare(before))
        if rewrite.rule == "rule1":
            assert isinstance(after, Prob)
            (dropped,) = before.inputs - after.inputs
            sep = _sep(
                self.conditions,
                f"SetSound.DSeparatedSet (cutIn G ∅) (∅ ∪ {p.set(map(base, after.inputs))}) "
                f"{p.set(map(base, before.outputs))} {p.set([base(dropped)])}",
            )
            step = self._derives(
                f"Derives.rule1 (G := G) (U := U) ∅ "
                f"{p.set(map(base, before.outputs))} "
                f"{p.set(map(base, after.inputs))} {p.set([base(dropped)])} "
                + " ".join([_DECIDE] * 3 + [sep]),
                source,
                p.term(_bare(after)),
            )
            kept = lean_versions(after.outputs | after.inputs, p.index)
            return (
                f"CausalLean.veval_lift hpos {step} {versions} {kept} "
                f"{_DECIDE}"
            )
        assert isinstance(after, Mul)
        head, tail = after.left, after.right
        assert isinstance(head, Prob) and isinstance(tail, Prob)
        step = self._derives(
            f"Derives.chain (G := G) (U := U) "
            f"{p.set(map(base, head.outputs))} "
            f"{p.set(map(base, tail.outputs))} "
            f"{p.set(map(base, tail.inputs))} ∅",
            source,
            f"(.mul {p.term(_bare(head))} {p.term(_bare(tail))})",
        )
        return (
            f"(CausalLean.veval_lift hpos {step} {versions} {versions} "
            f"{_DECIDE}).trans (CausalLean.veval_collapse {p.vterm(after)} "
            f"{versions} {_DECIDE}).symm"
        )

    def _sum(self, before: Sum, rewrite: Rewrite) -> str:
        """Write a step at a sum."""
        p = self.problem
        after, rule, body = rewrite.after, rewrite.rule, before.body
        bound = self._bound(before)
        if rule == "sum":
            return (
                f"CausalLean.veval_sum {bound} {self.write(rewrite.parts[0])}"
            )
        if rule == "sum_mul":
            assert isinstance(body, Mul)
            return (
                f"CausalLean.veval_sum_mul {bound} {p.vterm(body.left)} "
                f"{p.vterm(body.right)} {_DECIDE}"
            )
        if rule == "sum_comm":
            assert isinstance(body, Sum)
            return (
                f"CausalLean.veval_sum_comm {bound} {self._bound(body)} "
                f"{p.vterm(body.body)} {_DECIDE}"
            )
        if rule == "sum_union":
            assert isinstance(after, Sum) and isinstance(after.body, Sum)
            outer = p.set(map(base, after.variables))
            inner = p.set(map(base, after.body.variables))
            whole, copy = bound.rsplit(" ", 1)
            return (
                f"CausalLean.veval_sum_union {outer} {inner} {whole} {copy} "
                f"{p.vterm(body)} {_DECIDE} {_DECIDE}"
            )
        assert rule == "marg" and isinstance(body, Prob)
        versions = lean_versions(body.outputs | body.inputs, p.index)
        summed = p.set(map(base, before.variables))
        inputs = p.set(map(base, body.inputs))
        whole = f"(.sum {summed} {p.term(_bare(body))})"
        if isinstance(after, One):
            step = self._derives(
                f"CausalLean.sum_prob_one (G := G) (U := U) {summed} "
                f"{inputs} ∅ {_DECIDE} {_DECIDE}",
                whole,
                ".one",
            )
            kept = "[]"
        else:
            assert isinstance(after, Prob)
            step = self._derives(
                f"Derives.marg (G := G) (U := U) "
                f"{p.set(map(base, after.outputs))} {inputs} ∅ {summed} "
                f"{_DECIDE}",
                p.term(_bare(after)),
                whole,
            )
            step = f"{step}.symm"
            kept = lean_versions(after.outputs | after.inputs, p.index)
        return (
            f"(CausalLean.veval_collapse {p.vterm(before)} {versions} "
            f"{_DECIDE}).trans (CausalLean.veval_lift hpos {step} {versions} "
            f"{kept} {_DECIDE})"
        )


class _Writer:
    """The steps of a derivation, as ``have`` lines of one tactic proof."""

    def __init__(
        self, problem: Problem, conditions: list[str] | None = None
    ) -> None:
        self.conditions = conditions
        self.problem = problem
        self.lines: list[str] = []
        self._names: dict[Proof, str] = {}

    def have(self, source: str, target: str, term: str) -> str:
        """Add ``have h : Derives G U source target := term``; return ``h``."""
        name = f"h{len(self.lines)}"
        self.lines.append(
            f"have {name} : Derives G U {source} {target} := {term}"
        )
        return name

    def cast(self, source: str, target: str, term: str) -> str:
        """Add a step whose statement holds up to equality of its sets."""
        return self.have(
            source, target, f"CausalLean.cast ({term}) {_DECIDE} {_DECIDE}"
        )

    def derive(self, proof: Proof) -> str:
        """Add the steps of ``proof``; return the name of its conclusion."""
        if proof not in self._names:
            self._names[proof] = self._derive(proof)
        return self._names[proof]

    def _derive(self, proof: Proof) -> str:
        p = self.problem
        if isinstance(proof, Pulled | Nested):
            if isinstance(proof, Pulled):
                back = self.restore(proof.expr)
            else:
                back = self.flatten(proof.variant, proof.expr)
            assert back is not None
            return self.have(
                p.prob(proof.query),
                p.term(proof.expr),
                _trans([self.derive(proof.premise), back]),
            )
        steps = [self.rule(a, b) for a, b in pairwise(proof.path)]
        member = proof.path[-1]
        y, x, w = member.outcomes, member.treatments, member.conditions
        if isinstance(proof, Base):
            pass
        elif isinstance(proof, Marginal):
            s = proof.expr.variables
            joint = Query(y | s, x, w)
            steps.append(
                self.cast(
                    p.prob(member),
                    f"(.sum {p.set(s)} {p.prob(joint)})",
                    f"Derives.marg (G := G) (U := U) {p.set(y)} {p.set(w)} "
                    f"{p.set(x)} {p.set(s)} {_DECIDE}",
                )
            )
            steps.append(
                f"Derives.sum {p.set(s)} {self.derive(proof.premise)}"
            )
        elif isinstance(proof, Chain):
            steps.extend(self.chain(member, proof))
        elif isinstance(proof, Conditional):
            given = proof.denominator.query.outcomes
            rest = w - given
            top, bottom = Query(y | given, x, rest), Query(given, x, rest)
            steps.append(
                self.cast(
                    p.prob(member),
                    f"(.div {p.prob(top)} {p.prob(bottom)})",
                    f"CausalLean.conditioning (G := G) (U := U) {p.set(y)} "
                    f"{p.set(given)} {p.set(rest)} {p.set(x)} {_DECIDE}",
                )
            )
            steps.append(
                f"Derives.div {self.derive(proof.numerator)} "
                f"{self.derive(proof.denominator)}"
            )
        else:
            steps.extend(self.average(member, proof))
        if not steps:
            return self.have(
                p.prob(proof.query), p.term(proof.expr), "Derives.refl _"
            )
        if len(steps) == 1 and steps[0] in self._conclusions():
            return steps[0]
        return self.have(
            p.prob(proof.query), p.term(proof.expr), _trans(steps)
        )

    def _conclusions(self) -> set[str]:
        return {f"h{number}" for number in range(len(self.lines))}

    def rule(self, before: Query, after: Query) -> str:
        """Add the step of do-calculus from ``before`` to ``after``.

        The two differ in one variable ``v``: Rule 2 exchanges ``do(v)``
        with ``v``, and Rule 3 inserts or deletes ``do(v)``.
        """
        p = self.problem
        y = p.set(before.outcomes)
        moved = (before.treatments ^ after.treatments) | (
            before.conditions ^ after.conditions
        )
        x = p.set((before.treatments & after.treatments) - moved)
        w = p.set((before.conditions & after.conditions) - moved)
        z = p.set(moved)
        if before.conditions != after.conditions:  # Rule 2
            sep = _sep(
                self.conditions,
                f"SetSound.DSeparatedSet (cutOut (cutIn G {x}) {z}) ({x} ∪ {w}) {y} {z}",
            )
            term = (
                f"Derives.rule2 (G := G) (U := U) {x} {y} {z} {w} "
                + " ".join([_DECIDE] * 4 + [sep])
            )
            forward = moved <= before.conditions
        else:
            cut = f"(Finset.filter (fun v => v ∉ Computable.ancSet (cutIn G {x}) {w}) {z})"
            sep = _sep(
                self.conditions,
                f"SetSound.DSeparatedSet (cutIn (cutIn G {x}) {cut}) ({x} ∪ {w}) {y} {z}",
            )
            term = (
                f"CausalLean.rule3c (G := G) (U := U) {x} {y} {z} {w} "
                + " ".join([_DECIDE] * 4 + [sep])
            )
            forward = moved <= before.treatments
        if not forward:
            term = f"({term}).symm"
        return self.cast(p.prob(before), p.prob(after), term)

    def chain(self, member: Query, proof: Chain) -> list[str]:
        """Split the joint query by the chain rule and derive each factor."""
        p = self.problem
        x, w = member.treatments, member.conditions
        premises = proof.premises
        parts = [premise.expr for premise in premises]
        tail = self.derive(premises[-1])
        later = premises[-1].query.outcomes
        for position in range(len(premises) - 2, -1, -1):
            premise = premises[position]
            first = premise.query.outcomes
            split = self.cast(
                p.prob(Query(first | later, x, w)),
                f"(.mul {p.prob(Query(first, x, w | later))} "
                f"{p.prob(Query(later, x, w))})",
                f"Derives.chain (G := G) (U := U) {p.set(first)} "
                f"{p.set(later)} {p.set(w)} {p.set(x)}",
            )
            tail = self.have(
                p.prob(Query(first | later, x, w)),
                p.term(product(parts[position:])),
                f"{split}.trans (Derives.mul {self.derive(premise)} {tail})",
            )
            later = first | later
        ordered = product(parts)
        if ordered == proof.expr:
            return [tail]
        return [tail, self.permute(ordered, proof.expr)]

    def average(self, member: Query, proof: Average) -> list[str]:
        """Average the query over the outputs of the weight."""
        p = self.problem
        weight, expr = proof.weight, proof.expr
        t = p.set(weight.outputs)
        goal, w = p.prob(member), p.term(weight)
        rest = averaged(expr, weight)
        steps = [
            self.have(
                goal,
                f"(.sum {t} (.mul {goal} {w}))",
                f"CausalLean.average (G := G) (U := U) {t} "
                f"{p.set(weight.inputs)} {goal} " + " ".join([_DECIDE] * 3),
            ),
            f"Derives.sum {t} (Derives.mul {self.derive(proof.premise)} "
            "(Derives.refl _))",
        ]
        inner = expr.variables - weight.outputs
        if not inner:
            summand: LeanExpr = Mul(rest, weight)
        else:
            assert isinstance(rest, Sum)
            summand = Mul(weight, rest.body)
            s, body = p.set(inner), p.term(rest.body)
            pull = self.have(
                f"(.mul {p.term(rest)} {w})",
                f"(.sum {s} {p.term(summand)})",
                "(Derives.mul_comm _ _).trans (Derives.sum_mul (G := G) "
                f"(U := U) {s} {w} {body} {_DECIDE}).symm",
            )
            steps.append(f"Derives.sum {t} {pull}")
            steps.append(
                self.cast(
                    f"(.sum {t} (.sum {s} {p.term(summand)}))",
                    f"(.sum {p.set(expr.variables)} {p.term(summand)})",
                    f"(Derives.sum_union (G := G) (U := U) {t} {s} "
                    f"{p.term(summand)} {_DECIDE}).symm",
                )
            )
        if summand != expr.body:
            steps.append(
                f"Derives.sum {p.set(expr.variables)} "
                f"{self.permute(summand, expr.body)}"
            )
        return steps

    def flatten(self, variant: LeanExpr, expr: LeanExpr) -> str | None:
        """Add the steps from a nesting of ``expr`` back to ``expr``.

        :returns: The name of the conclusion, or ``None`` if the two are
            the same formula.
        """
        p = self.problem
        if variant == expr:
            return None
        if isinstance(expr, Mul) and isinstance(variant, Mul):
            left = self.flatten(variant.left, expr.left)
            right = self.flatten(variant.right, expr.right)
            term = f"Derives.mul ({left or _REFL}) ({right or _REFL})"
        elif isinstance(expr, Div) and isinstance(variant, Div):
            left = self.flatten(variant.numerator, expr.numerator)
            right = self.flatten(variant.denominator, expr.denominator)
            term = f"Derives.div ({left or _REFL}) ({right or _REFL})"
        else:
            assert isinstance(expr, Sum)
            term = self._flatten_sum(variant, expr)
        return self.have(p.term(variant), p.term(expr), term)

    def _flatten_sum(self, variant: LeanExpr, expr: Sum) -> str:
        """Return the derivation of a sum from its nested form."""
        p = self.problem
        sets: list[frozenset[str]] = []
        inner = variant
        while frozenset().union(*sets) != expr.variables:
            assert isinstance(inner, Sum)
            sets.append(inner.variables)
            inner = inner.body
        body = p.term(inner)
        steps = []
        merged, name, nested = sets[-1], None, Sum(sets[-1], inner)
        for s in reversed(sets[:-1]):
            union = self.cast(
                f"(.sum {p.set(s)} (.sum {p.set(merged)} {body}))",
                f"(.sum {p.set(s | merged)} {body})",
                f"(Derives.sum_union (G := G) (U := U) {p.set(s)} "
                f"{p.set(merged)} {body} {_DECIDE}).symm",
            )
            nested = Sum(s, nested)
            if name is not None:
                union = self.have(
                    p.term(nested),
                    f"(.sum {p.set(s | merged)} {body})",
                    f"(Derives.sum {p.set(s)} {name}).trans {union}",
                )
            merged, name = s | merged, union
        if name is not None:
            steps.append(name)
        below = self.flatten(inner, expr.body)
        if below is not None:
            steps.append(f"Derives.sum {p.set(expr.variables)} {below}")
        return _trans(steps)

    def restore(self, expr: LeanExpr) -> str | None:
        """Add the steps from ``pulled(expr)`` back to ``expr``.

        :returns: The name of the conclusion, or ``None`` if the two are
            the same formula.
        """
        p = self.problem
        if isinstance(expr, Mul | Div):
            if isinstance(expr, Mul):
                rule, children = "mul", (expr.left, expr.right)
            else:
                rule, children = "div", (expr.numerator, expr.denominator)
            left, right = map(self.restore, children)
            if left is None and right is None:
                return None
            term = f"Derives.{rule} ({left or _REFL}) ({right or _REFL})"
        elif isinstance(expr, Sum):
            found = self._restore_sum(expr)
            if found is None:
                return None
            term = found
        else:
            return None
        return self.have(p.term(pulled(expr)), p.term(expr), term)

    def _restore_sum(self, expr: Sum) -> str | None:
        """Return the derivation of a sum from its pulled form, if any."""
        p = self.problem
        s = p.set(expr.variables)
        body = pulled(expr.body)
        parts = separate(Sum(expr.variables, body))
        inside = [stays for stays, _ in parts if stays is not None]
        outside = [leaves for _, leaves in parts if leaves is not None]
        steps, within = [], []
        if inside and outside:
            a, e = product(outside), product(inside)
            steps.append(
                self.have(
                    p.term(Mul(a, Sum(expr.variables, e))),
                    p.term(Sum(expr.variables, Mul(a, e))),
                    f"(Derives.sum_mul (G := G) (U := U) {s} {p.term(a)} "
                    f"{p.term(e)} {_DECIDE}).symm",
                )
            )
            splits = {
                part: (stays, leaves)
                for part, (stays, leaves) in zip(
                    factors(body), parts, strict=True
                )
                if isinstance(stays, Prob) and isinstance(leaves, Prob)
            }
            split = _replace(body, splits)
            if Mul(a, e) != split:
                within.append(self.permute(Mul(a, e), split))
            joined = self.join(body, splits)
            if joined is not None:
                within.append(joined)
        below = self.restore(expr.body)
        if below is not None:
            within.append(below)
        if within:
            steps.append(f"Derives.sum {s} ({_trans(within)})")
        return _trans(steps) if steps else None

    def join(
        self, expr: LeanExpr, splits: dict[LeanExpr, tuple[Prob, Prob]]
    ) -> str | None:
        """Add the steps that rejoin the split terms of a product."""
        p = self.problem
        if isinstance(expr, Mul):
            left, right = self.join(expr.left, splits), self.join(
                expr.right, splits
            )
            if left is None and right is None:
                return None
            return self.have(
                p.term(_replace(expr, splits)),
                p.term(expr),
                f"Derives.mul ({left or _REFL}) ({right or _REFL})",
            )
        if expr not in splits:
            return None
        stays, leaves = splits[expr]
        return self.cast(
            p.term(Mul(stays, leaves)),
            p.term(expr),
            f"(Derives.chain (G := G) (U := U) {p.set(stays.outputs)} "
            f"{p.set(leaves.outputs)} {p.set(leaves.inputs)} ∅).symm",
        )

    def permute(self, source: LeanExpr, target: LeanExpr) -> str:
        """Add the step between two products with the same factors."""
        assert sorted(map(repr, factors(source))) == sorted(
            map(repr, factors(target))
        )
        return self.have(
            self.problem.term(source),
            self.problem.term(target),
            f"CausalLean.derives_of_perm {_DECIDE}",
        )


def _replace(
    expr: LeanExpr, splits: dict[LeanExpr, tuple[Prob, Prob]]
) -> LeanExpr:
    """Return a product with each split term replaced by its two parts."""
    if isinstance(expr, Mul):
        return Mul(_replace(expr.left, splits), _replace(expr.right, splits))
    return Mul(*splits[expr]) if expr in splits else expr


def _trans(steps: list[str]) -> str:
    """Compose derivations in sequence."""
    *init, last = steps
    for step in reversed(init):
        last = f"({step}).trans ({last})"
    return last
