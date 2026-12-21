"""Procedure I: conditional front-door adjustment, Xu et al. (2024).

A non-empty set ``M ⊆ V∖{T,Y}`` satisfies the conditional front-door criterion
relative to ``(T, Y)`` with conditioning set ``W ⊆ V∖({T,Y} ∪ M)`` (Definition 4) if

1. ``M`` intercepts every directed path from ``T`` to ``Y``;
2. ``W`` blocks every back-door path from ``T`` to ``M``; and
3. ``{T} ∪ W`` blocks every back-door path from ``M`` to ``Y``.

Then (Theorem 3)::

    P(y | do(t)) = Σ_{m,w} P(m | t, w) P(w) Σ_{t'} P(y | t', m, w) P(t' | w).

Definition 4 places no further restriction on ``W``; the paper's setting takes
``W`` to be pre-treatment and its proof uses ``P(w | do(t)) = P(w)``, so ``W`` is
additionally required to contain no descendant of ``T``. With ``W = ∅`` the
criterion and the formula are Pearl's front-door ones, and the registry merges
the two derivations.

The conditions are tested as in :mod:`id_formulas.frontdoor`: (1) ``Y`` is not
reachable from ``T`` by a directed path avoiding ``M``; (2) ``T`` and ``M`` are
d-separated by ``W`` in the graph without edges out of ``T``; (3) ``M`` and ``Y``
are d-separated by ``{T} ∪ W`` in the graph without edges out of ``M``.
Validation re-checks them by explicit path enumeration. On an ADMG they are
applied to the canonical DAG with ``M`` and ``W`` drawn from the observed nodes.

Every pair ``(M, W)`` over the eligible variables ``E = V∖{T,Y}`` is tested
(at most ``3^|E|`` pairs, guarded by ``max_eligible``).
"""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass, field
from itertools import combinations
from typing import Any, Optional

from .backdoor import DEFAULT_MAX_ELIGIBLE, _check_candidate
from .exceptions import EnumerationLimitError, InvalidQueryError
from .expressions import Expr, Prob, Product, Sum, normalize, product
from .frontdoor import _intercepts
from .graph import DAG, validate_query
from .references import CONDITIONAL_FRONTDOOR
from .registry import Derivation

CRITERION = (
    "Xu et al. (2024) conditional front-door criterion: (i) M intercepts all directed paths from T "
    "to Y; (ii) W blocks all back-door paths from T to M; (iii) {T} ∪ W blocks all back-door paths "
    "from M to Y; additionally, W contains no descendant of T."
)


def _candidates(
    graph: DAG, treatment: str, outcome: str, ms: Iterable[str], ws: Iterable[str]
) -> tuple[frozenset[str], frozenset[str]]:
    ms = _check_candidate(graph, treatment, outcome, ms)
    ws = _check_candidate(graph, treatment, outcome, ws)
    if not ms:
        raise InvalidQueryError("a front-door set must be non-empty")
    if ms & ws:
        raise InvalidQueryError("the front-door set and the conditioning set must be disjoint")
    return ms, ws


def eligible_variables(
    graph: DAG, treatment: str, outcome: str, *, observed: Optional[Iterable[str]] = None
) -> tuple[str, ...]:
    """``V ∖ {T, Y}`` (restricted to ``observed`` when ``graph`` is the canonical DAG of an ADMG)."""
    validate_query(graph, treatment, outcome)
    keep = frozenset(graph.nodes) if observed is None else frozenset(observed)
    return tuple(v for v in graph.nodes if v not in (treatment, outcome) and v in keep)


def conditional_frontdoor_conditions(
    graph: DAG, treatment: str, outcome: str, ms: Iterable[str], ws: Iterable[str]
) -> dict[str, bool]:
    """The three conditions and the restriction on ``W``, tested graphically."""
    ms, ws = _candidates(graph, treatment, outcome, ms, ws)
    return {
        "intercepts_all_directed_paths": _intercepts(graph, treatment, outcome, ms),
        "W_blocks_backdoor_paths_treatment_to_M": graph.remove_outgoing_edges(treatment).d_separated(
            {treatment}, ms, ws
        ),
        "treatment_and_W_block_backdoor_paths_M_to_outcome": graph.remove_outgoing_edges_of(ms).d_separated(
            ms, {outcome}, ws | {treatment}
        ),
        "W_has_no_descendant_of_treatment": not (ws & graph.descendants(treatment)),
    }


def satisfies_conditional_frontdoor(
    graph: DAG, treatment: str, outcome: str, ms: Iterable[str], ws: Iterable[str]
) -> bool:
    return all(conditional_frontdoor_conditions(graph, treatment, outcome, ms, ws).values())


def conditional_frontdoor_conditions_by_paths(
    graph: DAG, treatment: str, outcome: str, ms: Iterable[str], ws: Iterable[str]
) -> dict[str, bool]:
    """The conditions straight from their path definitions (independent of d-separation)."""
    ms, ws = _candidates(graph, treatment, outcome, ms, ws)
    directed = [p for p in graph.simple_paths(treatment, outcome) if graph.is_directed_path(p)]
    cond2 = all(
        graph.path_is_blocked(p, ws)
        for m in ms
        for p in graph.simple_paths(treatment, m, first_steps=graph.parents(treatment))
    )
    cond3 = all(
        graph.path_is_blocked(p, ws | {treatment})
        for m in ms
        for p in graph.simple_paths(m, outcome, first_steps=graph.parents(m))
        if not (set(p[1:]) & ms)
    )
    return {
        "intercepts_all_directed_paths": all(set(p[1:-1]) & ms for p in directed),
        "W_blocks_backdoor_paths_treatment_to_M": cond2,
        "treatment_and_W_block_backdoor_paths_M_to_outcome": cond3,
        "W_has_no_descendant_of_treatment": not any(treatment in graph.ancestral_closure({w}) for w in ws),
    }


def conditional_frontdoor_expression(treatment: str, outcome: str, ms: Iterable[str], ws: Iterable[str]) -> Expr:
    """``Σ_{m,w} P(m | t, w) P(w) Σ_{t'} P(y | t', m, w) P(t' | w)``."""
    ms, ws = frozenset(ms), frozenset(ws)
    inner = Sum({treatment}, Product((Prob({outcome}, {treatment} | ms | ws), Prob({treatment}, ws))))
    return Sum(ms | ws, product([Prob(ms, {treatment} | ws)] + ([Prob(ws)] if ws else []) + [inner]))


def _formula_checks(treatment: str, outcome: str, ms: frozenset[str], ws: frozenset[str], expr: Expr) -> dict[str, bool]:
    e = normalize(expr)
    if not (isinstance(e, Sum) and isinstance(e.body, Product)):
        return {"formula_conditional_front_door_shape": False}
    probs = {f for f in e.body.factors if isinstance(f, Prob)}
    sums = [f for f in e.body.factors if isinstance(f, Sum)]
    expected_probs = {Prob(ms, {treatment} | ws)} | ({Prob(ws)} if ws else set())
    inner_ok = (
        len(sums) == 1
        and sums[0].over == {treatment}
        and isinstance(sums[0].body, Product)
        and set(sums[0].body.factors) == {Prob({outcome}, {treatment} | ms | ws), Prob({treatment}, ws)}
    )
    return {
        "formula_conditional_front_door_shape": probs == expected_probs and inner_ok
        and len(e.body.factors) == len(expected_probs) + 1,
        "formula_outer_sum_over_M_and_W": e.over == ms | ws,
        "formula_free_variables_are_treatment_outcome": expr.free_variables() == {treatment, outcome},
    }


@dataclass
class ConditionalFrontdoorAnalysis:
    """Result of enumerating the conditional front-door pairs ``(M, W)`` of a query."""

    treatment: str
    outcome: str
    eligible: tuple[str, ...]
    valid_pairs: list[tuple[frozenset[str], frozenset[str]]]
    pairs_examined: int
    formulas: list[tuple[Expr, Derivation]] = field(default_factory=list)

    def metadata(self) -> dict[str, Any]:
        return {
            "eligible_variables": list(self.eligible),
            "pairs_examined": self.pairs_examined,
            "valid_pairs": [{"M": sorted(m), "W": sorted(w)} for m, w in self.valid_pairs],
        }


def _subsets(vs: tuple[str, ...], start: int = 0) -> list[frozenset[str]]:
    return [frozenset(c) for k in range(start, len(vs) + 1) for c in combinations(vs, k)]


def enumerate_conditional_frontdoor_pairs(
    graph: DAG,
    treatment: str,
    outcome: str,
    *,
    max_eligible: Optional[int] = DEFAULT_MAX_ELIGIBLE,
    observed: Optional[Iterable[str]] = None,
) -> tuple[list[tuple[frozenset[str], frozenset[str]]], int]:
    """All valid pairs ``(M, W)``, ordered by ``M`` (size, names) then ``W``, and the number of pairs examined."""
    eligible = eligible_variables(graph, treatment, outcome, observed=observed)
    if max_eligible is not None and len(eligible) > max_eligible:
        raise EnumerationLimitError(
            f"{len(eligible)} eligible variables means up to 3^{len(eligible)} pairs (M, W) to test; "
            f"raise max_eligible (currently {max_eligible}) or pass max_eligible=None to proceed"
        )
    descendants = graph.descendants(treatment)
    no_out_t = graph.remove_outgoing_edges(treatment)
    valid = []
    examined = 0
    for ms in _subsets(eligible, 1):
        if not _intercepts(graph, treatment, outcome, ms):
            continue
        no_out_m = graph.remove_outgoing_edges_of(ms)
        pool = tuple(v for v in eligible if v not in ms and v not in descendants)
        for ws in _subsets(pool):
            examined += 1
            if no_out_t.d_separated({treatment}, ms, ws) and no_out_m.d_separated(ms, {outcome}, ws | {treatment}):
                valid.append((ms, ws))
    return valid, examined


def analyze_conditional_frontdoor(
    graph: DAG,
    treatment: str,
    outcome: str,
    *,
    validate: bool = True,
    max_eligible: Optional[int] = DEFAULT_MAX_ELIGIBLE,
    observed: Optional[Iterable[str]] = None,
) -> ConditionalFrontdoorAnalysis:
    """Enumerate all conditional front-door pairs and build one formula per pair."""
    eligible = eligible_variables(graph, treatment, outcome, observed=observed)
    valid, examined = enumerate_conditional_frontdoor_pairs(
        graph, treatment, outcome, max_eligible=max_eligible, observed=observed
    )
    analysis = ConditionalFrontdoorAnalysis(treatment, outcome, eligible, valid, examined)
    for ms, ws in valid:
        expr = conditional_frontdoor_expression(treatment, outcome, ms, ws)
        details: dict[str, Any] = {
            "frontdoor_set": sorted(ms),
            "conditioning_set": sorted(ws),
            "criterion": CRITERION,
            "eligible_variables": list(eligible),
        }
        checks: dict[str, bool] = {}
        if validate:
            graphical = conditional_frontdoor_conditions(graph, treatment, outcome, ms, ws)
            by_paths = conditional_frontdoor_conditions_by_paths(graph, treatment, outcome, ms, ws)
            checks = {
                **{f"{k}_d_separation": v for k, v in graphical.items()},
                **{f"{k}_by_paths": v for k, v in by_paths.items()},
                **_formula_checks(treatment, outcome, ms, ws, expr),
            }
        analysis.formulas.append((expr, Derivation(CONDITIONAL_FRONTDOOR, details, checks)))
    return analysis
