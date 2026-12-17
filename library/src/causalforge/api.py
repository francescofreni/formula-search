"""Top-level entry point: :func:`identify`."""

from __future__ import annotations

from collections.abc import Callable, Iterable
from typing import Any, Optional

from .adjustment import analyze_adjustment
from .backdoor import DEFAULT_MAX_ELIGIBLE, analyze_backdoor
from .exceptions import ValidationError
from .expressions import Expr
from .frontdoor import analyze_frontdoor
from .g_formula import derive_g_formula
from .graph import DAG, as_dag, validate_query
from .id_projection import DEFAULT_MAX_ORDERS, DEFAULT_MAX_PROJECTION_VARS, analyze_id_projections
from .references import (
    BACKDOOR_ADJUSTMENT,
    COMPLETE_ADJUSTMENT,
    FRONTDOOR_ADJUSTMENT,
    G_FORMULA,
    ID_PROJECTION,
)
from .registry import Derivation, FormulaRegistry, Query, library_scope

RunnerResult = tuple[list[tuple[Expr, Derivation]], Optional[tuple[str, dict[str, Any]]]]
Runner = Callable[[DAG, str, str, bool, dict[str, Any]], RunnerResult]


def _run_g_formula(dag: DAG, t: str, y: str, validate: bool, limits: dict[str, Any]) -> RunnerResult:
    return [derive_g_formula(dag, t, y, validate=validate)], None


def _run_backdoor(dag: DAG, t: str, y: str, validate: bool, limits: dict[str, Any]) -> RunnerResult:
    a = analyze_backdoor(dag, t, y, validate=validate, max_eligible=limits["max_eligible"])
    return a.formulas, ("backdoor", a.metadata())


def _run_adjustment(dag: DAG, t: str, y: str, validate: bool, limits: dict[str, Any]) -> RunnerResult:
    a = analyze_adjustment(dag, t, y, validate=validate, max_eligible=limits["max_eligible"])
    return a.formulas, ("complete_adjustment", a.metadata())


def _run_frontdoor(dag: DAG, t: str, y: str, validate: bool, limits: dict[str, Any]) -> RunnerResult:
    a = analyze_frontdoor(dag, t, y, validate=validate, max_eligible=limits["max_eligible"])
    return a.formulas, ("frontdoor", a.metadata())


def _run_id_projection(dag: DAG, t: str, y: str, validate: bool, limits: dict[str, Any]) -> RunnerResult:
    a = analyze_id_projections(
        dag,
        t,
        y,
        validate=validate,
        max_projection_vars=limits["max_projection_vars"],
        max_orders=limits["max_orders"],
    )
    return a.formulas, ("id_projection", a.metadata())


#: Every implemented procedure, in the order :func:`identify` runs them.
PROCEDURE_RUNNERS: dict[str, Runner] = {
    G_FORMULA: _run_g_formula,
    BACKDOOR_ADJUSTMENT: _run_backdoor,
    COMPLETE_ADJUSTMENT: _run_adjustment,
    FRONTDOOR_ADJUSTMENT: _run_frontdoor,
    ID_PROJECTION: _run_id_projection,
}


def identify(
    graph: Any,
    treatment: str,
    outcome: str,
    *,
    procedures: Optional[Iterable[str]] = None,
    validate: bool = True,
    max_eligible: Optional[int] = DEFAULT_MAX_ELIGIBLE,
    max_projection_vars: Optional[int] = DEFAULT_MAX_PROJECTION_VARS,
    max_orders: Optional[int] = DEFAULT_MAX_ORDERS,
) -> FormulaRegistry:
    """Identification formulas for ``P(Y=y | do(T=t))`` on a fully observed DAG.

    Returns the library formula set ``F_L(G;T,Y)``: the union of the formulas
    produced by the selected procedures (all by default, see
    :data:`PROCEDURE_RUNNERS`): the g-formula (Robins, 1986), classical
    back-door adjustment (Pearl, 1995), complete adjustment (Shpitser et al.,
    2010; Perković et al., 2018), front-door adjustment (Pearl, 1995) and the ID
    algorithm over latent projections (Shpitser & Pearl, 2006). Formulas with
    the same normalized expression are merged into one record that keeps every
    derivation and reference.

    Parameters
    ----------
    graph:
        A :class:`~causalforge.graph.DAG`, a directed graph exposing ``nodes``
        and ``edges`` (e.g. ``networkx.DiGraph``), or an iterable of
        ``(parent, child)`` edges. All variables are assumed observed.
    treatment, outcome:
        Distinct node names ``T`` and ``Y``.
    procedures:
        Procedure ids to run (any subset of :data:`PROCEDURE_RUNNERS`); they
        always run in the library order. ``None`` runs all of them.
    validate:
        Run the correctness checks on every derivation (each criterion is
        re-checked against an independent path-based implementation) and
        raise :class:`~causalforge.exceptions.ValidationError` if any fails.
    max_eligible:
        Refuse to enumerate adjustment / front-door sets when there are more
        candidate variables than this (enumeration costs ``2^|E|``). ``None``
        disables the guard.
    max_projection_vars:
        Refuse to enumerate latent projections when more than this many
        variables may be added to ``{T, Y}``. ``None`` disables the guard.
    max_orders:
        Run ID under at most this many topological orders per projection.
        ``None`` runs every order.

    Raises
    ------
    GraphError, CycleError
        If ``graph`` is malformed or cyclic.
    InvalidQueryError
        If ``treatment``/``outcome`` are missing from the graph or identical.
    ValueError
        If ``procedures`` names an unknown procedure.
    EnumerationLimitError
        If an enumeration guard is exceeded.

    Examples
    --------
    >>> reg = identify([("Z", "T"), ("Z", "Y"), ("T", "Y")], "T", "Y")
    >>> len(reg)
    1
    >>> reg[0].formula_display
    'Σ_{z} P(z) P(y | t, z)'
    >>> reg[0].procedures
    ['g_formula', 'backdoor_adjustment', 'complete_adjustment', 'id_projection']
    """
    dag = as_dag(graph)
    validate_query(dag, treatment, outcome)
    if procedures is None:
        selected = list(PROCEDURE_RUNNERS)
    else:
        requested = [procedures] if isinstance(procedures, str) else list(procedures)
        unknown = [p for p in requested if p not in PROCEDURE_RUNNERS]
        if unknown:
            raise ValueError(f"unknown procedures {unknown}; choose from {list(PROCEDURE_RUNNERS)}")
        selected = [p for p in PROCEDURE_RUNNERS if p in requested]

    registry = FormulaRegistry(Query(dag, treatment, outcome), {"scope": library_scope(selected)})
    limits = {"max_eligible": max_eligible, "max_projection_vars": max_projection_vars, "max_orders": max_orders}
    for name in selected:
        formulas, meta = PROCEDURE_RUNNERS[name](dag, treatment, outcome, validate, limits)
        for expr, derivation in formulas:
            registry.add(expr, derivation)
        if meta is not None:
            registry.metadata[meta[0]] = meta[1]
    registry.metadata["procedures"] = selected
    registry.metadata["validated"] = validate

    if validate:
        failures = registry.failed_derivations()
        if failures:
            msg = "; ".join(f"{r.formula_id} via {d.procedure}: {d.failed_checks}" for r, d in failures)
            raise ValidationError(f"generated formulas failed validation: {msg}")
    return registry
