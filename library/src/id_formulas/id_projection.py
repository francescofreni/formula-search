"""Procedure E: the ID algorithm (Shpitser & Pearl, 2006) over latent projections.

For every observed set ``O = {T, Y} ∪ S`` the DAG is projected onto ``O``
(:func:`~id_formulas.admg.latent_projection`) and ID is run on the projection for
up to ``max_orders`` topological orders. Each identified expression is a formula
for ``P(y | do(t))`` that only uses variables in ``O``; projections where the
effect is not identifiable (ID returns a hedge) are recorded in the metadata.

``S`` ranges over subsets of ``An(Y)∖{T, Y}``: adding non-ancestors of ``Y`` to ``O``
does not change the result, because ID line 2 marginalizes them out first and
the projection commutes with restriction to ancestral sets. The pool size is
guarded by ``max_projection_vars`` (``2^|pool|`` projections).

Formulas from different orders of the same projection that coincide after
simplification are reported once, with every order that produced them.
"""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass, field
from itertools import combinations
from typing import Any, Optional

from .admg import latent_projection, projection_by_paths
from .exceptions import EnumerationLimitError
from .expressions import Expr, Prob, Product, Ratio, Sum, formula_id
from .graph import DAG, validate_query
from .id_algorithm import HedgeError, identify_effect
from .references import ID_PROJECTION
from .registry import Derivation

DEFAULT_MAX_PROJECTION_VARS = 12
DEFAULT_MAX_ORDERS = 24


def projection_pool(
    graph: DAG,
    treatment: str,
    outcome: str,
    *,
    ancestors_only: bool = True,
    observed: Optional[Iterable[str]] = None,
) -> tuple[str, ...]:
    """Variables that may be added to ``{T, Y}`` to form an observed set.

    ``observed`` restricts the pool to the observed nodes when ``graph`` is the
    canonical DAG of an ADMG (see :meth:`~id_formulas.admg.ADMG.canonical_dag`).
    """
    validate_query(graph, treatment, outcome)
    base = graph.ancestral_closure(outcome) if ancestors_only else frozenset(graph.nodes)
    if observed is not None:
        base &= frozenset(observed)
    return tuple(v for v in graph.nodes if v in base and v not in (treatment, outcome))


def _well_scoped(expr: Expr, scope: frozenset[str]) -> bool:
    """Every variable occurrence is bound by an enclosing sum or is in ``scope``."""
    if isinstance(expr, Prob):
        return expr.free_variables() <= scope
    if isinstance(expr, Product):
        return all(_well_scoped(f, scope) for f in expr.factors)
    if isinstance(expr, Sum):
        return _well_scoped(expr.body, scope | expr.over)
    if isinstance(expr, Ratio):
        return _well_scoped(expr.numerator, scope) and _well_scoped(expr.denominator, scope)
    return False


def _all_variables(expr: Expr) -> frozenset[str]:
    return expr.free_variables() | expr.bound_variables()


@dataclass
class ProjectionAnalysis:
    """Result of running ID over the latent projections of a query."""

    treatment: str
    outcome: str
    pool: tuple[str, ...]
    max_orders: Optional[int]
    projections_examined: int = 0
    runs: int = 0
    non_identifiable: list[dict[str, Any]] = field(default_factory=list)
    formulas: list[tuple[Expr, Derivation]] = field(default_factory=list)

    def metadata(self) -> dict[str, Any]:
        return {
            "projection_pool": list(self.pool),
            "projections_examined": self.projections_examined,
            "id_runs": self.runs,
            "max_orders": self.max_orders,
            "non_identifiable": self.non_identifiable,
        }


def analyze_id_projections(
    graph: DAG,
    treatment: str,
    outcome: str,
    *,
    validate: bool = True,
    max_projection_vars: Optional[int] = DEFAULT_MAX_PROJECTION_VARS,
    max_orders: Optional[int] = DEFAULT_MAX_ORDERS,
    ancestors_only: bool = True,
    observed: Optional[Iterable[str]] = None,
) -> ProjectionAnalysis:
    """Run ID on ``P(G, O)`` for every observed set ``O`` and (capped) topological order.

    ``observed`` restricts ``O`` to the observed nodes when ``graph`` is the canonical
    DAG of an ADMG; ``P(G, O)`` is then the latent projection of the ADMG onto ``O``.
    """
    pool = projection_pool(graph, treatment, outcome, ancestors_only=ancestors_only, observed=observed)
    if max_projection_vars is not None and len(pool) > max_projection_vars:
        raise EnumerationLimitError(
            f"{len(pool)} candidate variables means 2^{len(pool)} projections; raise max_projection_vars "
            f"(currently {max_projection_vars}) or pass max_projection_vars=None to proceed"
        )
    analysis = ProjectionAnalysis(treatment, outcome, pool, max_orders)
    for k in range(len(pool) + 1):
        for extra in combinations(pool, k):
            observed = frozenset((treatment, outcome, *extra))
            analysis.projections_examined += 1
            admg = latent_projection(graph, observed)
            by_formula: dict[str, tuple[Expr, list[dict[str, Any]]]] = {}
            hedge: Optional[HedgeError] = None
            for order in admg.topological_orders(max_orders):
                analysis.runs += 1
                try:
                    result = identify_effect(treatment, outcome, admg, order)
                except HedgeError as err:
                    hedge = err
                    break  # identifiability does not depend on the order
                fid = formula_id(result.expression)
                runs = by_formula.setdefault(fid, (result.expression, []))[1]
                runs.append({"order": list(order), "closed_variables": list(result.closed_variables), "trace": result.trace})
            if hedge is not None:
                analysis.non_identifiable.append(
                    {"observed_set": sorted(observed), "hedge": {"F": sorted(hedge.f), "F_prime": sorted(hedge.f_prime)}}
                )
                continue
            projection_ok = (admg == projection_by_paths(graph, observed)) if validate else None
            for expr, runs in by_formula.values():
                details: dict[str, Any] = {
                    "observed_set": sorted(observed),
                    "latent_variables": sorted(set(graph.nodes) - observed),
                    "projection": admg.to_dict(),
                    "orders": [r["order"] for r in runs],
                    "closed_variables": runs[0]["closed_variables"],
                    "trace": runs[0]["trace"],
                }
                checks: dict[str, bool] = {}
                if validate:
                    free = expr.free_variables()
                    checks = {
                        "projection_matches_path_definition": bool(projection_ok),
                        "observed_set_contains_treatment_outcome": {treatment, outcome} <= observed,
                        "orders_are_topological": all(
                            all(r["order"].index(a) < r["order"].index(b) for a, b in admg.directed) for r in runs
                        ),
                        "formula_variables_within_observed_set": _all_variables(expr) <= observed,
                        "formula_free_variables_are_treatment_outcome": free <= {treatment, outcome}
                        and outcome in free,
                        "formula_well_scoped": _well_scoped(expr, frozenset({treatment, outcome})),
                        "no_hedge_in_trace": all(step["line"] != 5 for r in runs for step in r["trace"]),
                    }
                analysis.formulas.append((expr, Derivation(ID_PROJECTION, details, checks)))
    return analysis
