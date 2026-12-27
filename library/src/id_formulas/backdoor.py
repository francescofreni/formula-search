"""Procedure B: classical back-door adjustment, Pearl (1995).

A set ``Z ⊆ V∖{T,Y}`` satisfies the back-door criterion relative to ``(T, Y)`` if

1. no variable in ``Z`` is a descendant of ``T``; and
2. ``Z`` blocks every path between ``T`` and ``Y`` that contains an arrow into ``T``.

Condition 2 is tested as d-separation of ``T`` and ``Y`` given ``Z`` in the graph
with all edges out of ``T`` removed. For every valid ``Z``::

    P(y | do(t)) = Σ_z P(y | t, z) P(z)        (= P(y | t) when Z = ∅).

Complexity
----------
All valid sets are enumerated, not only minimal ones, by testing every subset
of the eligible covariates ``E = V∖({T,Y} ∪ De(T))``. This is ``2^|E|``
d-separation tests, each linear in the graph size, so enumeration always
terminates on a finite graph but is exponential in ``|E|`` in the worst case
(the output itself can have ``2^|E|`` members, e.g. when ``T`` has no parents).
``max_eligible`` guards against accidentally huge enumerations. Validation
additionally enumerates the back-door paths explicitly, which can also be
exponential; pass ``validate=False`` to skip it on large graphs.
"""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass, field
from itertools import combinations
from typing import Any, Optional

from .exceptions import EnumerationLimitError, InvalidQueryError
from .expressions import Expr, Prob, Product, Sum, sum_product_form
from .graph import DAG, Path, validate_query
from .references import BACKDOOR_ADJUSTMENT
from .registry import Derivation

DEFAULT_MAX_ELIGIBLE = 20

CRITERION = (
    "Pearl (1995) back-door criterion: (i) no element of Z is a descendant of T; "
    "(ii) Z blocks every path between T and Y that contains an arrow into T."
)


def eligible_covariates(
    graph: DAG, treatment: str, outcome: str, *, observed: Optional[Iterable[str]] = None
) -> tuple[str, ...]:
    """``E = V ∖ ({T, Y} ∪ De(T))``: the only variables a back-door set may contain.

    ``observed`` restricts the candidates to the observed nodes when ``graph`` is the
    canonical DAG of an ADMG (see :meth:`~id_formulas.admg.ADMG.canonical_dag`).
    """
    validate_query(graph, treatment, outcome)
    excluded = {treatment, outcome} | graph.descendants(treatment)
    keep = frozenset(graph.nodes) if observed is None else frozenset(observed)
    return tuple(v for v in graph.nodes if v not in excluded and v in keep)


def _check_candidate(graph: DAG, treatment: str, outcome: str, zs: Iterable[str]) -> frozenset[str]:
    validate_query(graph, treatment, outcome)
    zs = frozenset([zs] if isinstance(zs, str) else zs)
    unknown = [z for z in zs if z not in graph]
    if unknown:
        raise InvalidQueryError(f"adjustment variables {sorted(unknown)} are not nodes of the graph")
    if treatment in zs or outcome in zs:
        raise InvalidQueryError("an adjustment set may not contain the treatment or the outcome")
    return zs


def satisfies_backdoor(graph: DAG, treatment: str, outcome: str, zs: Iterable[str]) -> bool:
    """Back-door test via d-separation in the graph without edges out of ``T``."""
    zs = _check_candidate(graph, treatment, outcome, zs)
    if zs & graph.descendants(treatment):
        return False
    return graph.remove_outgoing_edges(treatment).d_separated({treatment}, {outcome}, zs)


def backdoor_paths(graph: DAG, treatment: str, outcome: str) -> list[Path]:
    """Every simple path between ``T`` and ``Y`` that starts with an arrow into ``T``."""
    validate_query(graph, treatment, outcome)
    return list(graph.simple_paths(treatment, outcome, first_steps=graph.parents(treatment)))


def satisfies_backdoor_by_paths(
    graph: DAG, treatment: str, outcome: str, zs: Iterable[str], paths: Optional[list[Path]] = None
) -> bool:
    """Back-door test straight from the definition, by enumerating back-door paths.

    Independent of the d-separation implementation; used to validate results.
    """
    zs = _check_candidate(graph, treatment, outcome, zs)
    if zs & graph.descendants(treatment):
        return False
    if paths is None:
        paths = backdoor_paths(graph, treatment, outcome)
    return all(graph.path_is_blocked(p, zs) for p in paths)


def adjustment_expression(treatment: str, outcome: str, zs: Iterable[str]) -> Expr:
    """``Σ_z P(y | t, z) P(z)``, or ``P(y | t)`` when ``Z`` is empty."""
    zs = frozenset(zs)
    if not zs:
        return Prob({outcome}, {treatment})
    return Sum(zs, Product((Prob({outcome}, {treatment} | zs), Prob(zs))))


@dataclass
class BackdoorAnalysis:
    """Result of enumerating the classical back-door sets of a query."""

    treatment: str
    outcome: str
    descendants_of_treatment: tuple[str, ...]
    eligible_covariates: tuple[str, ...]
    valid_sets: list[frozenset[str]]
    subsets_examined: int
    backdoor_paths: Optional[list[Path]] = None
    formulas: list[tuple[Expr, Derivation]] = field(default_factory=list)

    def metadata(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "descendants_of_treatment": list(self.descendants_of_treatment),
            "eligible_covariates": list(self.eligible_covariates),
            "subsets_examined": self.subsets_examined,
            "valid_backdoor_sets": [sorted(z) for z in self.valid_sets],
        }
        if self.backdoor_paths is not None:
            out["backdoor_paths"] = [list(p) for p in self.backdoor_paths]
        return out


def enumerate_backdoor_sets(
    graph: DAG,
    treatment: str,
    outcome: str,
    *,
    max_eligible: Optional[int] = DEFAULT_MAX_ELIGIBLE,
    observed: Optional[Iterable[str]] = None,
) -> list[frozenset[str]]:
    """All valid classical back-door sets, ordered by size and then by sorted names."""
    eligible = eligible_covariates(graph, treatment, outcome, observed=observed)
    if max_eligible is not None and len(eligible) > max_eligible:
        raise EnumerationLimitError(
            f"{len(eligible)} eligible covariates means 2^{len(eligible)} subsets to test; "
            f"raise max_eligible (currently {max_eligible}) or pass max_eligible=None to proceed"
        )
    mutilated = graph.remove_outgoing_edges(treatment)
    valid = []
    for k in range(len(eligible) + 1):
        for combo in combinations(eligible, k):
            if mutilated.d_separated({treatment}, {outcome}, combo):
                valid.append(frozenset(combo))
    return valid


def adjustment_formula_checks(treatment: str, outcome: str, zs: frozenset[str], expr: Expr) -> dict[str, bool]:
    try:
        summed, factors = sum_product_form(expr)
    except ValueError:
        return {"formula_sum_of_product_form": False}
    expected = {Prob({outcome}, {treatment} | zs)}
    if zs:
        expected.add(Prob(zs))
    return {
        "formula_sum_of_product_form": True,
        "formula_factors": len(factors) == len(expected) and set(factors) == expected,
        "formula_summation_variables_equal_adjustment_set": summed == zs,
        "formula_free_variables_are_treatment_outcome": expr.free_variables() == {treatment, outcome},
    }


def analyze_backdoor(
    graph: DAG,
    treatment: str,
    outcome: str,
    *,
    validate: bool = True,
    max_eligible: Optional[int] = DEFAULT_MAX_ELIGIBLE,
    observed: Optional[Iterable[str]] = None,
) -> BackdoorAnalysis:
    """Enumerate all valid back-door sets and build one adjustment formula per set.

    ``observed`` restricts the candidates to the observed nodes when ``graph`` is the
    canonical DAG of an ADMG; the criterion is then Pearl's for DAGs with latent variables.
    """
    eligible = eligible_covariates(graph, treatment, outcome, observed=observed)
    descendants = graph.descendants(treatment)
    valid = enumerate_backdoor_sets(graph, treatment, outcome, max_eligible=max_eligible, observed=observed)
    paths = backdoor_paths(graph, treatment, outcome) if validate else None
    mutilated = graph.remove_outgoing_edges(treatment)
    analysis = BackdoorAnalysis(
        treatment=treatment,
        outcome=outcome,
        descendants_of_treatment=tuple(sorted(descendants)),
        eligible_covariates=eligible,
        valid_sets=valid,
        subsets_examined=2 ** len(eligible),
        backdoor_paths=paths,
    )
    for zs in valid:
        expr = adjustment_expression(treatment, outcome, zs)
        details: dict[str, Any] = {
            "adjustment_set": sorted(zs),
            "minimal": not any(other < zs for other in valid),
            "criterion": CRITERION,
            "eligible_covariates": list(eligible),
            "descendants_of_treatment": sorted(descendants),
        }
        checks: dict[str, bool] = {}
        if validate:
            assert paths is not None
            blocked_by = []
            for p in paths:
                hit = graph.blocking_node(p, zs)
                blocked_by.append(
                    {"path": list(p), "blocked_at": hit[0] if hit else None, "reason": hit[1] if hit else None}
                )
            details["backdoor_paths"] = blocked_by
            checks = {
                "subset_of_eligible_covariates": zs <= set(eligible),
                "no_descendant_of_treatment": not (zs & descendants),
                "d_separated_without_treatment_outgoing_edges": mutilated.d_separated(
                    {treatment}, {outcome}, zs
                ),
                "blocks_every_backdoor_path": all(b["blocked_at"] is not None for b in blocked_by),
                **adjustment_formula_checks(treatment, outcome, zs, expr),
            }
        analysis.formulas.append((expr, Derivation(BACKDOOR_ADJUSTMENT, details, checks)))
    return analysis
