"""Top-level entry point: :func:`identify`."""

from __future__ import annotations

from collections.abc import Callable, Iterable
from threading import RLock
from typing import Any, Optional, Union

from .adjustment import analyze_adjustment
from .admg import ADMG, as_graph
from .backdoor import DEFAULT_MAX_ELIGIBLE, analyze_backdoor
from .conditional_frontdoor import analyze_conditional_frontdoor
from .exceptions import ValidationError
from .expressions import Expr
from .frontdoor import analyze_frontdoor
from .g_formula import derive_g_formula
from .graph import DAG, validate_query
from .id_projection import (
    DEFAULT_MAX_ORDERS,
    DEFAULT_MAX_PROJECTION_VARS,
    analyze_id_projections,
)
from .nested_fixing import analyze_fixing
from .primal_fixability import analyze_primal
from .references import (
    BACKDOOR_ADJUSTMENT,
    COMPLETE_ADJUSTMENT,
    CONDITIONAL_FRONTDOOR,
    FRONTDOOR_ADJUSTMENT,
    G_FORMULA,
    ID_PROJECTION,
    NESTED_FIXING,
    PRIMAL_FIXABILITY,
    TIAN_IDENTIFY,
)
from .registry import Derivation, FormulaRegistry, Query, library_scope
from .tian_identify import analyze_tian

Graph = Union[DAG, ADMG]
RunnerResult = tuple[list[tuple[Expr, Derivation]], Optional[tuple[str, dict[str, Any]]]]
Runner = Callable[[Graph, str, str, bool, dict[str, Any]], RunnerResult]


def _canonical(graph: Graph) -> tuple[DAG, Optional[frozenset[str]]]:
    """The DAG the DAG-based criteria run on, and the observed nodes (``None`` for a DAG input)."""
    if isinstance(graph, DAG):
        return graph, None
    return graph.canonical_dag()[0], frozenset(graph.nodes)


def _admg(graph: Graph) -> ADMG:
    return graph if isinstance(graph, ADMG) else ADMG.from_dag(graph)


def _run_g_formula(graph: Graph, t: str, y: str, validate: bool, limits: dict[str, Any]) -> RunnerResult:
    if isinstance(graph, ADMG):
        if not graph.is_dag:
            return [], ("g_formula", {"applicable": False, "reason": "the graph has bidirected edges"})
        graph = DAG(graph.directed, graph.nodes)
    return [derive_g_formula(graph, t, y, validate=validate)], None


def _run_backdoor(graph: Graph, t: str, y: str, validate: bool, limits: dict[str, Any]) -> RunnerResult:
    dag, observed = _canonical(graph)
    a = analyze_backdoor(dag, t, y, validate=validate, max_eligible=limits["max_eligible"], observed=observed)
    return a.formulas, ("backdoor", a.metadata())


def _run_adjustment(graph: Graph, t: str, y: str, validate: bool, limits: dict[str, Any]) -> RunnerResult:
    dag, observed = _canonical(graph)
    a = analyze_adjustment(dag, t, y, validate=validate, max_eligible=limits["max_eligible"], observed=observed)
    return a.formulas, ("complete_adjustment", a.metadata())


def _run_frontdoor(graph: Graph, t: str, y: str, validate: bool, limits: dict[str, Any]) -> RunnerResult:
    dag, observed = _canonical(graph)
    a = analyze_frontdoor(dag, t, y, validate=validate, max_eligible=limits["max_eligible"], observed=observed)
    return a.formulas, ("frontdoor", a.metadata())


def _run_id_projection(graph: Graph, t: str, y: str, validate: bool, limits: dict[str, Any]) -> RunnerResult:
    dag, observed = _canonical(graph)
    a = analyze_id_projections(
        dag,
        t,
        y,
        validate=validate,
        max_projection_vars=limits["max_projection_vars"],
        max_orders=limits["max_orders"],
        observed=observed,
    )
    return a.formulas, ("id_projection", a.metadata())


def _run_tian(graph: Graph, t: str, y: str, validate: bool, limits: dict[str, Any]) -> RunnerResult:
    a = analyze_tian(_admg(graph), t, y, validate=validate, max_orders=limits["max_orders"])
    return a.formulas, ("tian_identify", a.metadata())


def _run_primal(graph: Graph, t: str, y: str, validate: bool, limits: dict[str, Any]) -> RunnerResult:
    a = analyze_primal(_admg(graph), t, y, validate=validate, max_orders=limits["max_orders"])
    return a.formulas, ("primal_fixability", a.metadata())


def _run_fixing(graph: Graph, t: str, y: str, validate: bool, limits: dict[str, Any]) -> RunnerResult:
    a = analyze_fixing(_admg(graph), t, y, validate=validate)
    return a.formulas, ("nested_fixing", a.metadata())


def _run_conditional_frontdoor(graph: Graph, t: str, y: str, validate: bool, limits: dict[str, Any]) -> RunnerResult:
    dag, observed = _canonical(graph)
    a = analyze_conditional_frontdoor(
        dag, t, y, validate=validate, max_eligible=limits["max_eligible"], observed=observed
    )
    return a.formulas, ("conditional_frontdoor", a.metadata())


REGISTRY_LOCK = RLock()

#: Every implemented procedure, in the order :func:`identify` runs them.
PROCEDURE_RUNNERS: dict[str, Runner] = {
    G_FORMULA: _run_g_formula,
    BACKDOOR_ADJUSTMENT: _run_backdoor,
    COMPLETE_ADJUSTMENT: _run_adjustment,
    FRONTDOOR_ADJUSTMENT: _run_frontdoor,
    ID_PROJECTION: _run_id_projection,
    TIAN_IDENTIFY: _run_tian,
    PRIMAL_FIXABILITY: _run_primal,
    NESTED_FIXING: _run_fixing,
    CONDITIONAL_FRONTDOOR: _run_conditional_frontdoor,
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
    """Identification formulas for ``P(Y=y | do(T=t))`` on a DAG or an ADMG.

    Returns the library formula set ``F_L(G;T,Y)``: the union of the formulas
    produced by the selected procedures (all by default, see
    :data:`PROCEDURE_RUNNERS`): the g-formula (Robins, 1986), classical
    back-door adjustment (Pearl, 1995), complete adjustment (Shpitser et al.,
    2010; Perković et al., 2018), front-door adjustment (Pearl, 1995), the ID
    algorithm over latent projections (Shpitser & Pearl, 2006), the Identify
    algorithm (Tian & Pearl, 2003; Huang & Valtorta, 2006), primal fixability
    (Tian & Pearl, 2002; Bhattacharya et al., 2022), identification by fixing
    (Richardson et al., 2023) and conditional front-door adjustment (Xu et al.,
    2024). Formulas with the same normalized expression are merged into one
    record that keeps every derivation and reference.

    On an ADMG, a bidirected edge stands for a hidden common cause. The
    adjustment and front-door criteria are applied to its canonical DAG (one
    latent parent per bidirected edge) with candidate sets drawn from the
    observed nodes, ID runs on the latent projections of the ADMG, and the
    g-formula applies only when there are no bidirected edges. When the effect
    is not identifiable the registry is empty.

    Parameters
    ----------
    graph:
        An :class:`~id_formulas.admg.ADMG`, a :class:`~id_formulas.graph.DAG`,
        a directed graph exposing ``nodes`` and ``edges`` (e.g.
        ``networkx.DiGraph``), or an iterable of ``(parent, child)`` edges.
        The nodes are the observed variables.
    treatment, outcome:
        Distinct node names ``T`` and ``Y``.
    procedures:
        Procedure ids to run (any subset of :data:`PROCEDURE_RUNNERS`); they
        always run in the library order. ``None`` runs all of them.
    validate:
        Run the correctness checks on every derivation (each criterion is
        re-checked against an independent path-based implementation) and
        raise :class:`~id_formulas.exceptions.ValidationError` if any fails.
    max_eligible:
        Refuse to enumerate adjustment / front-door sets when there are more
        candidate variables than this (enumeration costs ``2^|E|``, and
        ``3^|E|`` for conditional front-door pairs). ``None`` disables the guard.
    max_projection_vars:
        Refuse to enumerate latent projections when more than this many
        variables may be added to ``{T, Y}``. ``None`` disables the guard.
    max_orders:
        Run ID under at most this many topological orders per projection, and
        the Identify algorithm and primal fixability under at most this many
        orders. ``None`` runs every order.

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
    2
    >>> reg[0].formula_display
    'Σ_{z} P(z) P(y | t, z)'
    >>> reg[0].procedures
    ['g_formula', 'backdoor_adjustment', 'complete_adjustment', 'id_projection', 'tian_identify', 'nested_fixing']
    """
    dag = as_graph(graph)
    validate_query(dag, treatment, outcome)
    # Take the snapshot outside any other thread's temporary registrations.
    with REGISTRY_LOCK:
        runners = PROCEDURE_RUNNERS.copy()
    if procedures is None:
        selected = list(runners)
    else:
        requested = [procedures] if isinstance(procedures, str) else list(procedures)
        unknown = [p for p in requested if p not in runners]
        if unknown:
            raise ValueError(f"unknown procedures {unknown}; choose from {list(runners)}")
        selected = [p for p in runners if p in requested]

    registry = FormulaRegistry(Query(dag, treatment, outcome), {"scope": library_scope(selected)})
    limits = {"max_eligible": max_eligible, "max_projection_vars": max_projection_vars, "max_orders": max_orders}
    for name in selected:
        formulas, meta = runners[name](dag, treatment, outcome, validate, limits)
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
