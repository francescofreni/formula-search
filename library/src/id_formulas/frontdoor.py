"""Procedure D: front-door adjustment, Pearl (1995).

A non-empty set ``M ⊆ V∖{T,Y}`` satisfies the front-door criterion relative to ``(T, Y)`` if

1. ``M`` intercepts every directed path from ``T`` to ``Y``;
2. there is no unblocked back-door path from ``T`` to ``M``; and
3. every back-door path from ``M`` to ``Y`` is blocked by ``T``.

They are tested as (1) ``Y`` is not reachable from ``T`` by a directed path avoiding
``M``; (2) ``T`` and ``M`` are d-separated by ``∅`` in the graph without edges out of
``T``; (3) ``M`` and ``Y`` are d-separated by ``{T}`` in the graph without edges out
of ``M``. For every such ``M``::

    P(y | do(t)) = Σ_m P(m | t) Σ_{t'} P(y | t', m) P(t').

The inner sum re-binds ``T`` (written ``t'``); see :mod:`id_formulas.expressions`.
``M = ∅`` is not considered: the conditions then hold only when ``T`` is not an
ancestor of ``Y`` and the formula degenerates to ``P(y)``.

Ancestors of ``T`` always violate condition 2, so candidates are drawn from
``V∖({T,Y} ∪ An(T))``; every non-empty subset is tested (``2^|E|`` tests,
guarded by ``max_eligible``). Validation re-checks the three conditions by
explicit path enumeration.
"""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass, field
from itertools import combinations
from typing import Any, Optional

from .backdoor import DEFAULT_MAX_ELIGIBLE, _check_candidate
from .exceptions import EnumerationLimitError, InvalidQueryError
from .expressions import Expr, Prob, Product, Sum, normalize
from .graph import DAG, Path, validate_query
from .references import FRONTDOOR_ADJUSTMENT
from .registry import Derivation

CRITERION = (
    "Pearl (1995) front-door criterion: (i) M intercepts all directed paths from T to Y; "
    "(ii) there is no unblocked back-door path from T to M; (iii) all back-door paths from M "
    "to Y are blocked by T."
)


def _candidate(graph: DAG, treatment: str, outcome: str, ms: Iterable[str]) -> frozenset[str]:
    ms = _check_candidate(graph, treatment, outcome, ms)
    if not ms:
        raise InvalidQueryError("a front-door set must be non-empty")
    return ms


def eligible_mediators(
    graph: DAG, treatment: str, outcome: str, *, observed: Optional[Iterable[str]] = None
) -> tuple[str, ...]:
    """``V ∖ ({T, Y} ∪ An(T))``: the only variables a front-door set may contain.

    ``observed`` restricts the candidates to the observed nodes when ``graph`` is the
    canonical DAG of an ADMG (see :meth:`~id_formulas.admg.ADMG.canonical_dag`).
    """
    validate_query(graph, treatment, outcome)
    excluded = graph.ancestral_closure(treatment) | {outcome}
    keep = frozenset(graph.nodes) if observed is None else frozenset(observed)
    return tuple(v for v in graph.nodes if v not in excluded and v in keep)


def _intercepts(graph: DAG, treatment: str, outcome: str, ms: frozenset[str]) -> bool:
    rest = graph.induced_subgraph(set(graph.nodes) - ms)
    return outcome not in rest.descendants(treatment)


def frontdoor_conditions(graph: DAG, treatment: str, outcome: str, ms: Iterable[str]) -> dict[str, bool]:
    """The three front-door conditions, tested graphically."""
    ms = _candidate(graph, treatment, outcome, ms)
    return {
        "intercepts_all_directed_paths": _intercepts(graph, treatment, outcome, ms),
        "no_unblocked_backdoor_path_treatment_to_M": graph.remove_outgoing_edges(treatment).d_separated(
            {treatment}, ms, ()
        ),
        "treatment_blocks_backdoor_paths_M_to_outcome": graph.remove_outgoing_edges_of(ms).d_separated(
            ms, {outcome}, {treatment}
        ),
    }


def satisfies_frontdoor(graph: DAG, treatment: str, outcome: str, ms: Iterable[str]) -> bool:
    return all(frontdoor_conditions(graph, treatment, outcome, ms).values())


def frontdoor_conditions_by_paths(graph: DAG, treatment: str, outcome: str, ms: Iterable[str]) -> dict[str, bool]:
    """The three conditions straight from their path definitions (independent of d-separation)."""
    ms = _candidate(graph, treatment, outcome, ms)
    directed = [p for p in graph.simple_paths(treatment, outcome) if graph.is_directed_path(p)]
    cond1 = all(set(p[1:-1]) & ms for p in directed)
    cond2 = all(
        graph.path_is_blocked(p, ())
        for m in ms
        for p in graph.simple_paths(treatment, m, first_steps=graph.parents(treatment))
    )
    cond3 = all(
        graph.path_is_blocked(p, {treatment})
        for m in ms
        for p in graph.simple_paths(m, outcome, first_steps=graph.parents(m))
        if not (set(p[1:]) & ms)
    )
    return {
        "intercepts_all_directed_paths": cond1,
        "no_unblocked_backdoor_path_treatment_to_M": cond2,
        "treatment_blocks_backdoor_paths_M_to_outcome": cond3,
    }


def frontdoor_expression(treatment: str, outcome: str, ms: Iterable[str]) -> Expr:
    """``Σ_m P(m | t) Σ_{t'} P(y | t', m) P(t')``."""
    ms = frozenset(ms)
    inner = Sum({treatment}, Product((Prob({outcome}, {treatment} | ms), Prob({treatment}))))
    return Sum(ms, Product((Prob(ms, {treatment}), inner)))


def _formula_checks(treatment: str, outcome: str, ms: frozenset[str], expr: Expr) -> dict[str, bool]:
    e = normalize(expr)
    ok = isinstance(e, Sum) and e.over == ms and isinstance(e.body, Product) and len(e.body.factors) == 2
    if not ok:
        return {"formula_front_door_shape": False}
    probs = [f for f in e.body.factors if isinstance(f, Prob)]
    sums = [f for f in e.body.factors if isinstance(f, Sum)]
    inner_ok = (
        len(probs) == 1
        and len(sums) == 1
        and probs[0] == Prob(ms, {treatment})
        and sums[0].over == {treatment}
        and isinstance(sums[0].body, Product)
        and set(sums[0].body.factors) == {Prob({outcome}, {treatment} | ms), Prob({treatment})}
    )
    return {
        "formula_front_door_shape": inner_ok,
        "formula_outer_sum_over_M": e.over == ms,
        "formula_free_variables_are_treatment_outcome": expr.free_variables() == {treatment, outcome},
    }


@dataclass
class FrontdoorAnalysis:
    """Result of enumerating the front-door sets of a query."""

    treatment: str
    outcome: str
    eligible: tuple[str, ...]
    valid_sets: list[frozenset[str]]
    formulas: list[tuple[Expr, Derivation]] = field(default_factory=list)

    def metadata(self) -> dict[str, Any]:
        return {
            "eligible_mediators": list(self.eligible),
            "subsets_examined": max(2 ** len(self.eligible) - 1, 0),
            "valid_frontdoor_sets": [sorted(m) for m in self.valid_sets],
        }


def enumerate_frontdoor_sets(
    graph: DAG,
    treatment: str,
    outcome: str,
    *,
    max_eligible: Optional[int] = DEFAULT_MAX_ELIGIBLE,
    observed: Optional[Iterable[str]] = None,
) -> list[frozenset[str]]:
    """All non-empty front-door sets, ordered by size and then by sorted names."""
    eligible = eligible_mediators(graph, treatment, outcome, observed=observed)
    if max_eligible is not None and len(eligible) > max_eligible:
        raise EnumerationLimitError(
            f"{len(eligible)} candidate mediators means 2^{len(eligible)} subsets to test; "
            f"raise max_eligible (currently {max_eligible}) or pass max_eligible=None to proceed"
        )
    return [
        frozenset(combo)
        for k in range(1, len(eligible) + 1)
        for combo in combinations(eligible, k)
        if satisfies_frontdoor(graph, treatment, outcome, combo)
    ]


def analyze_frontdoor(
    graph: DAG,
    treatment: str,
    outcome: str,
    *,
    validate: bool = True,
    max_eligible: Optional[int] = DEFAULT_MAX_ELIGIBLE,
    observed: Optional[Iterable[str]] = None,
) -> FrontdoorAnalysis:
    """Enumerate all front-door sets and build one front-door formula per set.

    ``observed`` restricts the candidates to the observed nodes when ``graph`` is the
    canonical DAG of an ADMG; Pearl (1995) states the criterion for DAGs with latent variables.
    """
    eligible = eligible_mediators(graph, treatment, outcome, observed=observed)
    valid = enumerate_frontdoor_sets(graph, treatment, outcome, max_eligible=max_eligible, observed=observed)
    analysis = FrontdoorAnalysis(treatment, outcome, eligible, valid)
    for ms in valid:
        expr = frontdoor_expression(treatment, outcome, ms)
        details: dict[str, Any] = {
            "frontdoor_set": sorted(ms),
            "minimal": not any(other < ms for other in valid),
            "criterion": CRITERION,
            "eligible_mediators": list(eligible),
        }
        checks: dict[str, bool] = {}
        if validate:
            graphical = frontdoor_conditions(graph, treatment, outcome, ms)
            by_paths = frontdoor_conditions_by_paths(graph, treatment, outcome, ms)
            checks = {
                **{f"{k}_d_separation": v for k, v in graphical.items()},
                **{f"{k}_by_paths": v for k, v in by_paths.items()},
                **_formula_checks(treatment, outcome, ms, expr),
            }
        analysis.formulas.append((expr, Derivation(FRONTDOOR_ADJUSTMENT, details, checks)))
    return analysis
