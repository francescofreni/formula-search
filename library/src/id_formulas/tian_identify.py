"""Procedure F: the Identify algorithm of Tian & Pearl (2003), as stated by Huang & Valtorta (2006).

For ``S ⊆ V`` the c-factor ``Q[S] = P_{V∖S}(S)`` is the effect of intervening on
all other variables. For ``P(y | do(t))`` on an ADMG ``G`` over ``V``:

1. ``D = An(Y)`` in ``G_{V∖T}`` and ``P(y | do(t)) = Σ_{D∖Y} Q[D]``.
2. *Computing Q[D].* Let ``S_1, ..., S_k`` be the districts of ``G`` and
   ``D_1, ..., D_l`` those of ``G_D``. Each ``Q[S_j] = Π_{V_i ∈ S_j} P(v_i | v^(i-1))``
   (Lemma 2 with ``H = V``), and ``Q[D] = Π_i Q[D_i]`` with
   ``Q[D_i] = Identify(D_i, S_j, Q[S_j])`` for the ``S_j ⊇ D_i``.
3. *Identify(C, T, Q[T])*, for ``C ⊆ T`` each a single district: let
   ``A = An(C)`` in ``G_T``.

   i.   If ``A = C``, return ``Σ_{T∖C} Q[T]``.
   ii.  If ``A = T``, fail: ``Q[C]`` is not identifiable.
   iii. Otherwise let ``T'`` be the district of ``G_A`` that contains ``C``,
        compute ``Q[T']`` from ``Q[A] = Σ_{T∖A} Q[T]`` by Lemma 2 and return
        ``Identify(C, T', Q[T'])``.

Lemma 2 computes the c-factor of a district ``H_i`` of ``G_H`` from ``Q[H]`` as
``Π_{j: V_{h_j} ∈ H_i} Q[H^(j)] / Q[H^(j-1)]`` with ``Q[H^(j)] = Σ_{H∖H^(j)} Q[H]``
for a topological order ``V_{h_1} < ... < V_{h_k}`` of ``G_H``; each ratio is a
conditional of ``Q[H]``. The c-factors are held symbolically as
:class:`~id_formulas.id_algorithm.SymbolicDistribution` (kernels over their
domain, other variables fixed) and simplified as in the ID procedure. The order
is the restriction of one topological order of ``G``; different orders can give
syntactically different, equally valid formulas, so the procedure runs every
(capped) order. Free variables other than ``T`` and ``Y`` that remain in the
result (values the c-factors do not depend on) are closed with ``Σ_e P(e) ·``.
"""

from __future__ import annotations

from collections.abc import Iterable, Sequence
from dataclasses import dataclass, field
from typing import Any, Optional

from .admg import ADMG
from .exceptions import IdFormulasError
from .expressions import Expr, Prob, formula_id, marginalize, product, simplify
from .graph import validate_query
from .id_algorithm import HedgeError, SymbolicDistribution, close_extra_variables, identify_effect
from .id_projection import DEFAULT_MAX_ORDERS, _all_variables, _well_scoped
from .references import TIAN_IDENTIFY
from .registry import Derivation


class IdentifyFailure(IdFormulasError):
    """Identify(C, T, Q) reached case ii (``An(C)`` in ``G_T`` is ``T``): ``Q[C]`` is not identifiable."""

    def __init__(self, c: Iterable[str], t: Iterable[str]):
        self.c = frozenset(c)
        self.t = frozenset(t)
        super().__init__(f"Q[{sorted(self.c)}] is not identifiable from Q[{sorted(self.t)}]")


@dataclass
class _Run:
    graph: ADMG
    position: dict[str, int]
    trace: list[dict[str, Any]] = field(default_factory=list)

    def ordered(self, vs: Iterable[str]) -> list[str]:
        return sorted(vs, key=self.position.__getitem__)

    def lemma2(self, q: SymbolicDistribution, part: frozenset[str]) -> SymbolicDistribution:
        """``Q[part]`` for a district ``part`` of ``G_H``, ``H = q.domain`` (Lemma 2)."""
        h = q.domain
        factors = [
            q.conditional({v}, {u for u in h if self.position[u] < self.position[v]})
            for v in self.ordered(h)
            if v in part
        ]
        return SymbolicDistribution(simplify(product(factors)), part)


def _identify(c: frozenset[str], q: SymbolicDistribution, run: _Run, depth: int) -> Expr:
    t = q.domain
    a = run.graph.induced_subgraph(t).ancestral_closure(c)
    if a == c:
        run.trace.append({"case": "i", "depth": depth, "C": sorted(c), "T": sorted(t)})
        return q.marginal(c)
    if a == t:
        run.trace.append({"case": "ii", "depth": depth, "C": sorted(c), "T": sorted(t)})
        raise IdentifyFailure(c, t)
    t_prime = next(d for d in run.graph.induced_subgraph(a).districts() if c <= d)
    run.trace.append({"case": "iii", "depth": depth, "C": sorted(c), "T": sorted(t), "A": sorted(a), "T_prime": sorted(t_prime)})
    return _identify(c, run.lemma2(q.restrict(a), t_prime), run, depth + 1)


@dataclass
class TianResult:
    """A formula from the Identify algorithm with the trace of its recursive calls."""

    expression: Expr
    raw_expression: Expr
    closed_variables: tuple[str, ...]
    ancestral_set: frozenset[str]
    trace: list[dict[str, Any]]


def tian_identify(treatment: str, outcome: str, graph: ADMG, order: Sequence[str]) -> TianResult:
    """``P(outcome | do(treatment))`` by the Identify algorithm under the topological order ``order``.

    Raises :class:`IdentifyFailure` if the effect is not identifiable in ``graph``.
    """
    validate_query(graph, treatment, outcome)
    nodes = frozenset(graph.nodes)
    if set(order) != nodes or len(order) != len(nodes):
        raise ValueError("order must list every node of the graph exactly once")
    position = {v: i for i, v in enumerate(order)}
    if any(position[a] > position[b] for a, b in graph.directed):
        raise ValueError("order is not a topological order of the graph")
    run = _Run(graph, position)
    d = graph.induced_subgraph(nodes - {treatment}).ancestral_closure({outcome})
    full = SymbolicDistribution(Prob(nodes), nodes)
    districts = graph.districts()
    factors = []
    for d_i in graph.induced_subgraph(d).districts():
        s_j = next(s for s in districts if d_i <= s)
        run.trace.append({"call": "Identify", "C": sorted(d_i), "T": sorted(s_j)})
        factors.append(_identify(d_i, run.lemma2(full, s_j), run, 0))
    raw = simplify(marginalize(d - {outcome}, product(factors)))
    expr, closed = close_extra_variables(raw, {treatment, outcome})
    return TianResult(expr, raw, closed, d, run.trace)


@dataclass
class TianAnalysis:
    """Result of running the Identify algorithm under every (capped) topological order."""

    treatment: str
    outcome: str
    max_orders: Optional[int]
    runs: int = 0
    non_identifiable: Optional[dict[str, Any]] = None
    formulas: list[tuple[Expr, Derivation]] = field(default_factory=list)

    def metadata(self) -> dict[str, Any]:
        return {"runs": self.runs, "max_orders": self.max_orders, "non_identifiable": self.non_identifiable}


def analyze_tian(
    graph: ADMG,
    treatment: str,
    outcome: str,
    *,
    validate: bool = True,
    max_orders: Optional[int] = DEFAULT_MAX_ORDERS,
) -> TianAnalysis:
    """Run the Identify algorithm under up to ``max_orders`` topological orders of ``graph``."""
    validate_query(graph, treatment, outcome)
    analysis = TianAnalysis(treatment, outcome, max_orders)
    by_formula: dict[str, tuple[TianResult, list[list[str]]]] = {}
    for order in graph.topological_orders(max_orders):
        analysis.runs += 1
        try:
            result = tian_identify(treatment, outcome, graph, order)
        except IdentifyFailure as err:
            analysis.non_identifiable = {"C": sorted(err.c), "T": sorted(err.t)}
            break  # identifiability does not depend on the order
        by_formula.setdefault(formula_id(result.expression), (result, []))[1].append(list(order))
    id_identifies: Optional[bool] = None
    if validate:
        try:
            identify_effect(treatment, outcome, graph, graph.topological_order)
            id_identifies = True
        except HedgeError:
            id_identifies = False
        if analysis.non_identifiable is not None:
            analysis.non_identifiable["agrees_with_id"] = not id_identifies
    for result, orders in by_formula.values():
        expr = result.expression
        details: dict[str, Any] = {
            "ancestral_set": sorted(result.ancestral_set),
            "districts": [sorted(s) for s in graph.districts()],
            "orders": orders,
            "closed_variables": list(result.closed_variables),
            "trace": result.trace,
        }
        checks: dict[str, bool] = {}
        if validate:
            free = expr.free_variables()
            checks = {
                "identifiable_according_to_id": bool(id_identifies),
                "formula_variables_within_graph": _all_variables(expr) <= set(graph.nodes),
                "formula_free_variables_are_treatment_outcome": free <= {treatment, outcome} and outcome in free,
                "formula_well_scoped": _well_scoped(expr, frozenset({treatment, outcome})),
                "no_failure_in_trace": all(step.get("case") != "ii" for step in result.trace),
            }
        analysis.formulas.append((expr, Derivation(TIAN_IDENTIFY, details, checks)))
    return analysis
