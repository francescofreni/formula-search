"""Procedure H: identification by fixing in the nested Markov model, Richardson et al. (2023).

A *CADMG* ``G(V, W)`` has random vertices ``V`` and fixed vertices ``W``; fixed
vertices have no parents and no bidirected edges, and districts contain random
vertices only. A random vertex ``r`` is *fixable* if ``dis(r) ∩ de(r) = {r}``
(Definition 17). Fixing ``r`` (Definition 19) moves it to ``W`` and removes the
edges with an arrowhead at ``r``; on a kernel ``q_V(x_V | x_W)`` it is (Eq. 20)::

    φ_r(q_V; G) = q_V(x_V | x_W) / q_V(x_r | x_mb(r)),   mb(r) = pa(dis(r)) ∪ (dis(r) ∖ {r}),

where marginals and conditionals of a kernel are taken over its random
vertices with ``W`` held fixed (Eq. 5). A sequence is *valid* if each vertex
is fixable when it is fixed; ``R`` is *reachable* if some valid sequence fixes
``V ∖ R``, and a district of a reachable graph is *intrinsic* (Definitions 26
and 33). By Theorem 48, with ``Y* = An(Y)`` in ``G_{V∖T}``, if every district
``D`` of ``G_{Y*}`` is intrinsic, then::

    P(y | do(t)) = Σ_{Y*∖Y} Π_{D ∈ D(G_{Y*})} φ_{V∖D}(p; G),

and otherwise the effect is not identifiable. The value of ``φ_{V∖D}`` does not
depend on the valid sequence (Theorem 31), so the procedure returns one formula,
fixing ``V∖D`` along one canonical valid sequence per district: at each step the
fixable vertex that has no children, else the fixable vertex latest in the
topological order of ``G``. A vertex without children is fixed by marginalizing
it (Proposition 20); otherwise Eq. (20) is applied. Fixability is preserved by
fixing another vertex (Lemma 22), so this greedy choice reaches ``D`` whenever
``D`` is reachable.

Kernels are held symbolically as
:class:`~id_formulas.id_algorithm.SymbolicDistribution` and simplified as in the
ID procedure, followed by fraction algebra
(:func:`~id_formulas.expressions.simplify_fractions`). Free variables other
than ``T`` and ``Y`` (fixed values the kernels do not depend on) are closed
with ``Σ_e P(e) ·``.
"""

from __future__ import annotations

from collections.abc import Iterator, Sequence
from dataclasses import dataclass, field
from typing import Any, Optional

from .admg import ADMG
from .expressions import Expr, Prob, Ratio, marginalize, product, simplify_fractions
from .graph import validate_query
from .id_algorithm import HedgeError, SymbolicDistribution, close_extra_variables, identify_effect
from .id_projection import _all_variables, _well_scoped
from .references import NESTED_FIXING
from .registry import Derivation


@dataclass(frozen=True)
class CADMG:
    """A conditional ADMG with random vertices ``random`` and fixed vertices ``fixed``."""

    random: frozenset[str]
    fixed: frozenset[str]
    directed: frozenset[tuple[str, str]]
    bidirected: frozenset[frozenset[str]]

    @classmethod
    def from_admg(cls, graph: ADMG) -> "CADMG":
        return cls(
            frozenset(graph.nodes),
            frozenset(),
            frozenset(graph.directed),
            frozenset(frozenset(e) for e in graph.bidirected),
        )

    def parents(self, v: str) -> frozenset[str]:
        return frozenset(a for a, b in self.directed if b == v)

    def children(self, v: str) -> frozenset[str]:
        return frozenset(b for a, b in self.directed if a == v)

    def descendants(self, v: str) -> frozenset[str]:
        seen = {v}
        stack = [v]
        while stack:
            u = stack.pop()
            for a, b in self.directed:
                if a == u and b not in seen:
                    seen.add(b)
                    stack.append(b)
        return frozenset(seen)

    def district(self, v: str) -> frozenset[str]:
        seen = {v}
        stack = [v]
        while stack:
            u = stack.pop()
            for e in self.bidirected:
                if u in e:
                    (w,) = e - {u}
                    if w not in seen:
                        seen.add(w)
                        stack.append(w)
        return frozenset(seen)

    def districts(self) -> list[frozenset[str]]:
        out: list[frozenset[str]] = []
        for v in sorted(self.random):
            if not any(v in d for d in out):
                out.append(self.district(v))
        return out

    def fixable(self, v: str) -> bool:
        """Definition 17: ``v`` is random and ``dis(v) ∩ de(v) = {v}``."""
        return v in self.random and self.district(v) & self.descendants(v) == {v}

    def markov_blanket(self, v: str) -> frozenset[str]:
        """Eq. (11): ``pa(dis(v)) ∪ (dis(v) ∖ {v})``."""
        d = self.district(v)
        return (frozenset().union(*(self.parents(u) for u in d)) | d) - {v}

    def fix(self, r: str) -> "CADMG":
        """Definition 19: move ``r`` to the fixed vertices and drop the edges with an arrowhead at ``r``."""
        return CADMG(
            self.random - {r},
            self.fixed | {r},
            frozenset((a, b) for a, b in self.directed if b != r),
            frozenset(e for e in self.bidirected if r not in e),
        )


def canonical_sequence(graph: CADMG, target: frozenset[str], order: Sequence[str]) -> Optional[tuple[str, ...]]:
    """A valid sequence fixing ``graph.random ∖ target``, or ``None`` if ``target`` is not reachable.

    At each step the fixable vertex without children is preferred, then the one
    latest in ``order``; by Lemma 22 the greedy choice never blocks reachability.
    """
    position = {v: i for i, v in enumerate(order)}
    seq = []
    while graph.random - target:
        fixable = [v for v in graph.random - target if graph.fixable(v)]
        if not fixable:
            return None
        r = max(fixable, key=lambda v: (not graph.children(v), position[v]))
        seq.append(r)
        graph = graph.fix(r)
    return tuple(seq)


def reachable(graph: CADMG, target: frozenset[str]) -> bool:
    """Whether some valid sequence fixes ``graph.random ∖ target`` (decided greedily, Lemma 22)."""
    return canonical_sequence(graph, target, sorted(graph.random | graph.fixed)) is not None


def fixing_sequences(graph: CADMG, target: frozenset[str]) -> Iterator[tuple[str, ...]]:
    """Every valid sequence fixing ``graph.random ∖ target``, in lexicographic order."""
    seq: list[str] = []

    def extend(g: CADMG) -> Iterator[tuple[str, ...]]:
        remaining = sorted(g.random - target)
        if not remaining:
            yield tuple(seq)
            return
        for r in remaining:
            if g.fixable(r):
                seq.append(r)
                yield from extend(g.fix(r))
                seq.pop()

    yield from extend(graph)


def fix_kernel(graph: CADMG, q: SymbolicDistribution, sequence: Sequence[str]) -> tuple[CADMG, SymbolicDistribution, list[dict[str, Any]]]:
    """Apply ``φ`` along ``sequence`` to the graph and the kernel ``q`` (over ``graph.random``).

    A vertex without children is marginalized (Proposition 20); otherwise Eq. (20) is applied.
    """
    steps: list[dict[str, Any]] = []
    for r in sequence:
        if not graph.fixable(r):
            raise ValueError(f"{r!r} is not fixable")
        if not graph.children(r):
            steps.append({"fixed": r, "rule": "marginalize (Proposition 20)"})
            q = q.restrict(q.domain - {r})
        else:
            mb = graph.markov_blanket(r)
            steps.append({"fixed": r, "rule": "divide by q(r | mb(r)) (Eq. 20)", "markov_blanket": sorted(mb)})
            denominator = q.conditional({r}, mb & graph.random)
            q = SymbolicDistribution(simplify_fractions(Ratio(q.expr, denominator)), q.domain - {r})
        graph = graph.fix(r)
    return graph, q, steps


def _valid_sequence(graph: CADMG, sequence: Sequence[str]) -> bool:
    for r in sequence:
        if r not in graph.random or graph.district(r) & graph.descendants(r) != {r}:
            return False
        graph = graph.fix(r)
    return True


@dataclass
class FixingAnalysis:
    """Result of identification by fixing."""

    treatment: str
    outcome: str
    ancestral_set: tuple[str, ...]
    districts: list[list[str]]
    non_intrinsic: list[list[str]] = field(default_factory=list)
    agrees_with_id: Optional[bool] = None
    formulas: list[tuple[Expr, Derivation]] = field(default_factory=list)

    def metadata(self) -> dict[str, Any]:
        return {
            "ancestral_set": list(self.ancestral_set),
            "districts": self.districts,
            "non_intrinsic_districts": self.non_intrinsic,
            "identifiability_agrees_with_id": self.agrees_with_id,
        }


def analyze_fixing(graph: ADMG, treatment: str, outcome: str, *, validate: bool = True) -> FixingAnalysis:
    """Identify ``P(y | do(t))`` by fixing (Theorem 48) along canonical valid sequences."""
    validate_query(graph, treatment, outcome)
    nodes = frozenset(graph.nodes)
    y_star = graph.induced_subgraph(nodes - {treatment}).ancestral_closure({outcome})
    districts = graph.induced_subgraph(y_star).districts()
    analysis = FixingAnalysis(treatment, outcome, tuple(sorted(y_star)), [sorted(d) for d in districts])
    g0 = CADMG.from_admg(graph)
    sequences = [canonical_sequence(g0, d, graph.topological_order) for d in districts]
    analysis.non_intrinsic = [sorted(d) for d, seq in zip(districts, sequences) if seq is None]
    id_identifies: Optional[bool] = None
    if validate:
        try:
            identify_effect(treatment, outcome, graph, graph.topological_order)
            id_identifies = True
        except HedgeError:
            id_identifies = False
        analysis.agrees_with_id = id_identifies == (not analysis.non_intrinsic)
    if analysis.non_intrinsic:
        return analysis
    p = SymbolicDistribution(Prob(nodes), nodes)
    kernels = []
    steps = []
    single = []
    for d, seq in zip(districts, sequences):
        assert seq is not None
        fixed_graph, q, trace = fix_kernel(g0, p, seq)
        kernels.append(q.expr)
        steps.append(trace)
        single.append(fixed_graph.districts() == [d])
    raw = simplify_fractions(marginalize(y_star - {outcome}, product(kernels)))
    expr, closed = close_extra_variables(raw, {treatment, outcome})
    details: dict[str, Any] = {
        "ancestral_set": sorted(y_star),
        "districts": [sorted(d) for d in districts],
        "fixing_sequences": [list(seq) for seq in sequences if seq is not None],
        "fixing_steps": steps,
        "closed_variables": list(closed),
    }
    checks: dict[str, bool] = {}
    if validate:
        free = expr.free_variables()
        checks = {
            "identifiable_according_to_id": bool(id_identifies),
            "fixing_sequences_valid": all(_valid_sequence(g0, seq) for seq in sequences if seq is not None),
            "fixing_sequences_cover_complement": all(
                seq is not None and set(seq) == nodes - d for seq, d in zip(sequences, districts)
            ),
            "district_is_single_district_after_fixing": all(single),
            "formula_variables_within_graph": _all_variables(expr) <= nodes,
            "formula_free_variables_are_treatment_outcome": free <= {treatment, outcome} and outcome in free,
            "formula_well_scoped": _well_scoped(expr, frozenset({treatment, outcome})),
        }
    analysis.formulas.append((expr, Derivation(NESTED_FIXING, details, checks)))
    return analysis
