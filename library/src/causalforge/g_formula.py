"""Procedure A: the g-formula (truncated factorization), Robins (1986).

For a fully observed DAG ``G = (V, E)``::

    P(y | do(t)) = Σ_{v ∈ V∖{T,Y}}  Π_{W ∈ V∖{T}} P(w | pa(W))   at T=t, Y=y.
"""

from __future__ import annotations

from typing import Any

from .expressions import Expr, Prob, marginalize, product, sum_product_form, value_symbols
from .graph import DAG, validate_query
from .references import G_FORMULA
from .registry import Derivation


def g_formula_expression(graph: DAG, treatment: str, outcome: str) -> Expr:
    """The truncated-factorization expression, with one factor per variable other than T."""
    validate_query(graph, treatment, outcome)
    factors = [Prob({w}, graph.parents(w)) for w in graph.topological_order if w != treatment]
    summed = [v for v in graph.nodes if v not in (treatment, outcome)]
    return marginalize(summed, product(factors))


def _checks(graph: DAG, treatment: str, outcome: str, expr: Expr) -> dict[str, bool]:
    try:
        summed, factors = sum_product_form(expr)
    except ValueError:
        return {"sum_of_product_form": False}
    position = {v: i for i, v in enumerate(graph.topological_order)}
    targets = [next(iter(f.target)) for f in factors if len(f.target) == 1]
    non_treatment = set(graph.nodes) - {treatment}
    free = expr.free_variables()
    return {
        "sum_of_product_form": True,
        "graph_acyclic_order": all(position[u] < position[v] for u, v in graph.edges),
        "single_variable_factors": len(targets) == len(factors),
        "one_factor_per_non_treatment_variable": sorted(targets) == sorted(non_treatment),
        "treatment_factor_removed": treatment not in targets,
        "factor_conditioning_sets_are_parents": all(
            len(f.target) == 1 and f.given == graph.parents(next(iter(f.target))) for f in factors
        ),
        "summation_variables_are_V_minus_T_Y": summed == non_treatment - {outcome},
        "free_variables_within_treatment_outcome": free <= {treatment, outcome} and outcome in free,
    }


def derive_g_formula(graph: DAG, treatment: str, outcome: str, *, validate: bool = True) -> tuple[Expr, Derivation]:
    """Generate the g-formula with its derivation record."""
    expr = g_formula_expression(graph, treatment, outcome)
    sym = value_symbols(graph.nodes)
    details: dict[str, Any] = {
        "description": (
            "Truncated factorization: drop the factor of the treatment from the DAG "
            "factorization, fix T=t and Y=y, and sum over all other variables."
        ),
        "topological_order": list(graph.topological_order),
        "parents": {v: sorted(graph.parents(v)) for v in graph.topological_order},
        "removed_factor": {"target": [treatment], "given": sorted(graph.parents(treatment))},
        "factors": [
            {"target": [w], "given": sorted(graph.parents(w))} for w in graph.topological_order if w != treatment
        ],
        "fixed_assignments": {treatment: sym[treatment], outcome: sym[outcome]},
        "summed_variables": sorted(v for v in graph.nodes if v not in (treatment, outcome)),
    }
    checks = _checks(graph, treatment, outcome, expr) if validate else {}
    return expr, Derivation(G_FORMULA, details, checks)
