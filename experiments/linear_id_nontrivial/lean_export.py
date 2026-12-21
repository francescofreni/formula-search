"""Export exact counterexample models for the Lean necessity proofs.

For each shape and each minimal ADMG on which the shape is invalid, find a
model with rational tables on the realization of the ADMG (one latent per
bidirected edge, binary variables) where the formula differs from
``P(y | do t)`` at ``t = y = 1``, computed exactly with fractions. The
model is written as a Lean ``Witness`` (see ``lean/IdTheory/ADMG.lean``);
Lean re-checks the inequality.

Nodes are indexed as in Lean: ``T Y A B = 0 1 2 3``, and the latent of the
pair ``p`` (in the order of :data:`PAIRS`) is ``4 + p``.
"""

from __future__ import annotations

import argparse
import itertools
import json
import random
from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

from experiments.linear_id_nontrivial.criteria import route
from experiments.linear_id_nontrivial.terms import Term
from linear_id.admg import ADMG

ROLE_INDEX = {"T": 0, "Y": 1, "A": 2, "B": 3}
PAIRS = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
CHOICES = tuple(Fraction(k, 5) for k in range(1, 5))
ATTEMPTS = 500


@dataclass(frozen=True)
class Witness:
    """A counterexample model in the Lean encoding.

    :param card: Number of values of each of the 10 variables.
    :param parents: Parents read by each table, in code order.
    :param table: ``(variable, code) -> P(value 1)`` for binary variables.
    """

    card: tuple[int, ...]
    parents: tuple[tuple[int, ...], ...]
    table: dict[tuple[int, int], Fraction]


def realization(graph: ADMG) -> tuple[list[int], list[list[int]]]:
    """Cards and parent lists of the realization on ``Fin 10``."""
    card = [2 if r in graph.nodes else 1 for r in ("T", "Y", "A", "B")]
    card += [1] * 6
    parents: list[list[int]] = [[] for _ in range(10)]
    for p, c in graph.directed:
        parents[ROLE_INDEX[c]].append(ROLE_INDEX[p])
    for a, b in graph.bidirected:
        ia, ib = sorted((ROLE_INDEX[a], ROLE_INDEX[b]))
        latent = 4 + PAIRS.index((ia, ib))
        card[latent] = 2
        parents[ia].append(latent)
        parents[ib].append(latent)
    return card, [sorted(p) for p in parents]


def _code(parents: Sequence[int], x: Sequence[int]) -> int:
    code = 0
    for j in reversed(parents):
        code = 2 * code + x[j]
    return code


def _assignments(card: Sequence[int]) -> list[tuple[int, ...]]:
    return list(itertools.product(*(range(c) for c in card)))


def _cpt(w: Witness, i: int, x: Sequence[int], v: int) -> Fraction:
    if w.card[i] == 1:
        return Fraction(1)
    q = w.table[(i, _code(w.parents[i], x))]
    return q if v == 1 else 1 - q


def _marg(
    law: dict[tuple[int, ...], Fraction], s: set[int], x: Sequence[int]
) -> Fraction:
    return sum(
        (p for z, p in law.items() if all(z[i] == x[i] for i in s)),
        Fraction(0),
    )


def evaluate(
    w: Witness, term: Term, x: Sequence[int]
) -> tuple[Fraction, Fraction]:
    """``(F(P), P(y | do t))`` at ``x``, as Lean defines them."""
    points = _assignments(w.card)
    joint = {}
    doing = {}
    for z in points:
        factors = [_cpt(w, i, z, z[i]) for i in range(10)]
        p = Fraction(1)
        for value in factors:
            p *= value
        joint[z] = p
        rest = Fraction(1)
        for value in factors[1:]:
            rest *= value
        doing[z] = rest if z[0] == x[0] else Fraction(0)
    summed = {ROLE_INDEX[v] for v in term.summed}
    total = Fraction(0)
    for z in points:
        if any(z[i] != x[i] for i in range(10) if i not in summed):
            continue
        product = Fraction(1)
        for v, given in term.factors:
            c = {ROLE_INDEX[u] for u in given}
            s = {ROLE_INDEX[v]} | c
            product *= _marg(joint, s, z) / _marg(joint, c, z)
        total += product
    return total, _marg(doing, {1}, x)


def find_witness(
    term: Term, graph: ADMG, rng: random.Random
) -> tuple[Witness, tuple[int, ...]]:
    card, parents = realization(graph)
    x = (1, 1) + (0,) * 8
    for _ in range(ATTEMPTS):
        table = {
            (i, c): rng.choice(CHOICES)
            for i in range(10)
            if card[i] == 2
            for c in range(2 ** len(parents[i]))
        }
        w = Witness(tuple(card), tuple(map(tuple, parents)), table)
        f, truth = evaluate(w, term, x)
        if f != truth:
            return w, x
    raise RuntimeError(f"No witness found on {graph.key()}.")


def _lean_set(items: Sequence[int]) -> str:
    return "{" + ", ".join(map(str, items)) + "}" if items else "∅"


def _lean_term(term: Term) -> str:
    summed = _lean_set(sorted(ROLE_INDEX[v] for v in term.summed))
    factors = ", ".join(
        f"({ROLE_INDEX[v]}, ({_lean_set(sorted(ROLE_INDEX[u] for u in c))}"
        " : Finset (Fin 10)))"
        for v, c in term.factors
    )
    return f"⟨{summed}, [{factors}]⟩"


def dir_bit(a: int, b: int) -> int:
    """The bit of the directed edge ``a -> b`` (``a != b``)."""
    return 3 * a + (b if b < a else b - 1)


def mask(graph: ADMG) -> int:
    """The Lean bit mask: bit :func:`dir_bit` for ``a -> b``, bit
    ``12 + p`` for the bidirected edge of pair ``p``."""
    bits = 0
    for p, c in graph.directed:
        bits |= 1 << dir_bit(ROLE_INDEX[p], ROLE_INDEX[c])
    for a, b in graph.bidirected:
        pair = tuple(sorted((ROLE_INDEX[a], ROLE_INDEX[b])))
        bits |= 1 << (12 + PAIRS.index(pair))
    return bits


def _lean_rat(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}"


def _lean_witness(w: Witness) -> str:
    card = ", ".join(map(str, w.card))
    parents = ", ".join("[" + ", ".join(map(str, p)) + "]" for p in w.parents)
    table = ", ".join(
        f"(({i}, {c}), {_lean_rat(q)})"
        for (i, c), q in sorted(w.table.items())
    )
    return f"⟨![{card}], ![{parents}], [{table}]⟩"


Factor = tuple[frozenset[int], int, frozenset[int]]


class _Derivation:
    """Build a Lean derivation, simulating its states as Lean does."""

    def __init__(self) -> None:
        self.summed: set[int] = set()
        self.factors: list[Factor] = [(frozenset({0}), 1, frozenset())]
        self.steps: list[str] = []

    @staticmethod
    def deps(f: Factor) -> set[int]:
        return set(f[0]) | {f[1]} | set(f[2])

    def head(self, v: int, X: set[int] | None = None) -> Factor:
        """Bring the factor of ``v`` (under ``do(X)``) to the front."""
        k = next(
            i
            for i, f in enumerate(self.factors)
            if f[1] == v and (X is None or f[0] == frozenset(X))
        )
        if k:
            f = self.factors.pop(k)
            self.factors.insert(0, f)
            self.steps.append(f".perm {_lean_factors(self.factors)}")
        return self.factors[0]

    def insert(self, w: int) -> None:
        X, v, D = self.factors[0]
        assert w not in self.summed
        assert all(w not in self.deps(g) for g in self.factors)
        self.summed.add(w)
        self.factors[0:1] = [(X, w, D), (X, v, D | {w})]
        self.steps.append(f".insert {w}")

    def add_one(self, w: int, C: set[int]) -> None:
        assert w not in self.summed and w not in C
        assert all(w not in self.deps(g) for g in self.factors)
        self.summed.add(w)
        self.factors.insert(0, (frozenset(), w, frozenset(C)))
        self.steps.append(f".addOne {w} {_lean_set(sorted(C))}")

    def rule1(self, D2: set[int]) -> None:
        X, v, D = self.factors[0]
        if set(D) == D2:
            return
        self.factors[0] = (X, v, frozenset(D2))
        self.steps.append(f".rule1 {_lean_set(sorted(D2))}")

    def rule2in(self, Z: set[int]) -> None:
        X, v, D = self.factors[0]
        self.factors[0] = (X | Z, v, D - Z)
        self.steps.append(f".rule2in {_lean_set(sorted(Z))}")

    def rule2out(self, Z: set[int]) -> None:
        X, v, D = self.factors[0]
        self.factors[0] = (X - Z, v, D | Z)
        self.steps.append(f".rule2out {_lean_set(sorted(Z))}")

    def rule3(self, Z: set[int]) -> None:
        X, v, D = self.factors[0]
        self.factors[0] = (X - Z, v, D)
        self.steps.append(f".rule3 {_lean_set(sorted(Z))}")

    def swap(self, u: int, w: int) -> None:
        """``P(u | D) P(w | D, u) -> P(w | D) P(u | D, w)``."""
        _, _, D = next(f for f in self.factors if f[1] == u and not f[0])
        self.match(w, set(D) | {u})
        fu = next(f for f in self.factors if f[1] == u and not f[0])
        fw = next(f for f in self.factors if f[1] == w and not f[0])
        rest = [f for f in self.factors if f not in (fu, fw)]
        if self.factors[:2] != [fu, fw]:
            self.factors = [fu, fw, *rest]
            self.steps.append(f".perm {_lean_factors(self.factors)}")
        self.factors = [(fu[0], w, D), (fu[0], u, D | {w}), *rest]
        self.steps.append(".swap")

    def match(self, v: int, target: set[int]) -> None:
        """Rule 1 twice: ``D -> D & C -> C``."""
        _, _, D = self.head(v, set())
        common = set(D) & target
        self.rule1(common)
        self.rule1(target)

    def add_ones(self, items: list[tuple[int, set[int]]]) -> None:
        """Add factors that sum to one, in an order Lean accepts."""
        for order in itertools.permutations(items):
            deps = [self.deps(g) for g in self.factors]
            ok = True
            for w, C in order:
                if any(w in d for d in deps):
                    ok = False
                    break
                deps.append({w} | C)
            if ok:
                for w, C in order:
                    self.add_one(w, C)
                return
        raise RuntimeError("No order of factors that sum to one.")


def _do_free(d: _Derivation, step: Any, treatment: int) -> None:
    """Remove ``do(treatment)`` from a chain factor, as in ``step``."""
    v = ROLE_INDEX[step.variable]
    d.head(v, {treatment})
    kept = {ROLE_INDEX[u] for u in step.kept}
    d.rule1(kept)
    if step.rule == 2:
        d.rule2out({treatment})
    else:
        d.rule3({treatment})


def derivation(term: Term, found: Any) -> list[str]:
    """Lean steps for a route of :func:`criteria.route`."""
    given = {
        ROLE_INDEX[v]: {ROLE_INDEX[u] for u in c} for v, c in term.factors
    }
    d = _Derivation()
    weights = [ROLE_INDEX[w] for w in found.weights]
    weight_given = {
        ROLE_INDEX[w]: {ROLE_INDEX[u] for u in c}
        for w, c in found.weight_given
    }
    d.add_ones([(w, weight_given[w]) for w in weights])
    d.head(1)
    d.rule1(set(weights))
    chain = [s for s in found.steps if s.variable != "Y"]
    for s in chain:
        d.head(1)
        d.insert(ROLE_INDEX[s.variable])
    for s in found.steps:
        _do_free(d, s, 0)
    if found.front_door is not None:
        m = ROLE_INDEX[found.front_door.mediator]
        d.head(1)
        d.rule2in({m})
        d.rule3({0})
        for s in found.front_door.steps:
            if s.variable != "Y":
                d.head(1, {m})
                d.insert(ROLE_INDEX[s.variable])
        for s in found.front_door.steps:
            _do_free(d, s, m)
    for w, target in found.insertions:
        d.head(ROLE_INDEX[target], set())
        d.insert(ROLE_INDEX[w])
    used = {f[1] for f in d.factors}
    d.add_ones([(w, given[w]) for w in given if w not in used])
    if found.swap is not None:
        u, w = (ROLE_INDEX[r] for r in found.swap)
        d.swap(u, w)
    for v, target in given.items():
        d.match(v, target)
    assert d.summed == {ROLE_INDEX[v] for v in term.summed}
    final = sorted((sorted(X), v, sorted(D)) for X, v, D in d.factors)
    expect: list[tuple[list[int], int, list[int]]] = sorted(
        ([], v, sorted(c)) for v, c in given.items()
    )
    assert final == expect, (final, expect)
    return d.steps


def _lean_factors(factors: list[Factor]) -> str:
    return (
        "["
        + ", ".join(
            f"⟨{_lean_set(sorted(X))}, {v}, {_lean_set(sorted(D))}⟩"
            for X, v, D in factors
        )
        + "]"
    )


def ranking(graph: ADMG) -> list[int]:
    """Ranks for Lean's acyclicity check: latents 0, observed nodes after
    their parents."""
    _, parents = realization(graph)
    rank = [0] * 10
    for _ in range(4):
        for i in range(4):
            rank[i] = 1 + max((rank[j] for j in parents[i]), default=0)
    return rank


def _maximal_valid(data: dict[str, Any]) -> list[str]:
    nodes = list(data["nodes"])
    valid = {k for k, e in data["table"].items() if e["valid"]}
    covered = set()
    for k in valid:
        for sub in ADMG.from_key(nodes, k).deletions():
            covered.add(sub.key())
    return sorted(k for k in valid if k not in covered)


def _lean_graph(graph: ADMG) -> str:
    _, parents = realization(graph)
    return (
        "!["
        + ", ".join(f"({_lean_set(p)} : Finset (Fin 10))" for p in parents)
        + "]"
    )


def lean_shape(index: int, data: dict[str, Any], seed: int = 0) -> str:
    """The Lean file characterizing the validity domain of one shape."""
    term = Term.from_json(data["term"])
    nodes = list(data["nodes"])
    minimal = list(data["minimal_invalid"])
    maximal = _maximal_valid(data)
    node_bits = sum(1 << ROLE_INDEX[r] for r in nodes)
    rng = random.Random(seed)
    name = f"Shape{index:02d}"
    lines = [
        "import IdTheory.Characterization",
        "",
        f"/-! Shape {index}: `{data['shape']}`, over the nodes "
        f"{', '.join(nodes)}.",
        "Generated by the nontrivial experiment's Lean export; do not edit.",
        "-/",
        "",
        f"namespace IdTheory.{name}",
        "",
        "open IdTheory",
        "",
        f"def F : Term (Fin 10) := {_lean_term(term)}",
        "",
        "/-! ## Necessity: counterexamples on the minimal invalid ADMGs -/",
        "",
    ]
    names = []
    for k, key in enumerate(minimal):
        graph = ADMG.from_key(nodes, key)
        w, x = find_witness(term, graph, rng)
        point = ", ".join(map(str, x))
        names.append(f"g{k}")
        lines += [
            f"/-- `{key}` -/",
            f"def g{k} : ADMG := {mask(graph)}",
            f"def w{k} : Witness := {_lean_witness(w)}",
            f"theorem ok{k} : w{k}.Ok (ADMG.graph g{k}) :=",
            "  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩",
            f"theorem inv{k} : ¬ ValidAll (ADMG.graph g{k}) F :=",
            f"  w{k}.not_validAll ok{k} F (w{k}.point ok{k}.card_pos ![{point}])",
            "    (by decide +kernel)",
            "",
        ]
    lines += [
        "/-- The minimal ADMGs on which `F` is invalid. -/",
        f"def minimalInvalid : List ADMG := [{', '.join(names)}]",
        "",
        "theorem minimalInvalid_invalid :",
        "    ∀ g ∈ minimalInvalid, ¬ ValidAll (ADMG.graph g) F := by",
        "  simp only [minimalInvalid, List.forall_mem_cons, List.not_mem_nil,",
        "    IsEmpty.forall_iff, implies_true, and_true]",
        f"  exact ⟨{', '.join(f'inv{k}' for k in range(len(names)))}⟩",
        "",
        "/-! ## Sufficiency: derivations on the maximal valid ADMGs -/",
        "",
    ]
    valid_names = []
    for k, key in enumerate(maximal):
        graph = ADMG.from_key(nodes, key)
        found = route(term, graph)
        if found is None:
            raise RuntimeError(f"No route for shape {index} on {key}.")
        steps = derivation(term, found)
        rank = ", ".join(map(str, ranking(graph)))
        valid_names.append(f"h{k}")
        lines += [
            f"/-- `{key}` -/",
            f"def h{k} : ADMG := {mask(graph)}",
            f"def G{k} : Graph (Fin 10) := {_lean_graph(graph)}",
            f"theorem G{k}_eq : ADMG.graph h{k} = G{k} := by decide +kernel",
            f"theorem acyclic{k} : Acyclic G{k} := ⟨![{rank}], by decide +kernel⟩",
            f"def steps{k} : List (Step (Fin 10)) :=",
            "  [" + ",\n   ".join(steps) + "]",
            f"theorem cert{k} : certifies G{k} 0 1 F steps{k} = true := by decide +kernel",
            f"theorem suf{k} (dc : DoCalculusAll) : ValidAll (ADMG.graph h{k}) F := by",
            f"  rw [G{k}_eq]",
            f"  exact fun card => certifies_valid acyclic{k} cert{k} (dc card)",
            "",
        ]
    lines += [
        "/-- The maximal ADMGs on which `F` is valid. -/",
        f"def maximalValid : List ADMG := [{', '.join(valid_names)}]",
        "",
        "theorem maximalValid_valid (dc : DoCalculusAll) :",
        "    ∀ g ∈ maximalValid, ValidAll (ADMG.graph g) F := by",
        "  simp only [maximalValid, List.forall_mem_cons, List.not_mem_nil,",
        "    IsEmpty.forall_iff, implies_true, and_true]",
        "  exact ⟨"
        + ", ".join(f"suf{k} dc" for k in range(len(valid_names)))
        + "⟩",
        "",
        "/-! ## Characterization -/",
        "",
        f"/-- The observed nodes: {', '.join(nodes)}. -/",
        f"def nodes : ℕ := {node_bits}",
        "",
        "theorem covered : coverage nodes maximalValid minimalInvalid = true := by",
        "  decide +kernel",
        "",
        "/-- **Theorem.** Assuming the do-calculus, `F` identifies",
        "`P(y | do t)` on an acyclic ADMG over the nodes exactly when the",
        "ADMG contains none of the minimal invalid ADMGs. -/",
        "theorem valid_iff (dc : DoCalculusAll) (h : ADMG) (hh : InDomain nodes h) :",
        "    ValidAll (ADMG.graph h) F ↔ ¬ ∃ g ∈ minimalInvalid, ADMG.Sub g h :=",
        "  characterization (maximalValid_valid dc) minimalInvalid_invalid covered hh",
        "",
        f"end IdTheory.{name}",
        "",
    ]
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(prog="lean_export")
    parser.add_argument("--tables", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--shapes", type=int, nargs="*")
    args = parser.parse_args()
    paths = sorted(args.tables.glob("table_*.json"))
    for path in paths:
        index = int(path.stem.removeprefix("table_"))
        if args.shapes and index not in args.shapes:
            continue
        data = json.loads(path.read_text())
        text = lean_shape(index, data)
        (args.out / f"Shape{index:02d}.lean").write_text(text)
        print(path.name, len(data["minimal_invalid"]), flush=True)


if __name__ == "__main__":
    main()
