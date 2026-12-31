"""Procedure G: primal fixability, Tian & Pearl (2002); Bhattacharya, Nabi & Shpitser (2022).

Tian & Pearl (2002, Theorems 3 and 4) show that ``P(y | do(t))`` is identified
when no bidirected path connects ``T`` to a child of ``T`` in ``G_{An(Y)}``,
i.e. when ``dis(T) ∩ ch(T) = ∅`` there (``T`` is *primal fixable*). The
procedure works on ``H = G_{An(Y)}``, in which ``Y`` has no descendants, and
writes the effect as the primal identifying functional of Bhattacharya, Nabi &
Shpitser (2022, Eq. 14)::

    P(y | do(t)) = Σ_{H∖{T,Y}} Π_{M_i ∈ 𝕄} p(M_i | mp(M_i))|_{T=t} · Σ_T Π_{L_i ∈ 𝕃} p(L_i | mp(L_i)) · p(ℂ)

for a topological order ``τ`` of ``H`` in which ``T`` follows all of its
non-descendants (``Y`` is then last), with the partition (Eq. 13)

* ``ℂ``: the variables before ``T``;
* ``𝕃``: the variables of ``dis(T)`` from ``T`` on (``T`` included);
* ``𝕄``: the remaining variables.

The Markov pillow ``mp(V_i)`` is the Markov blanket of ``V_i`` in the subgraph
over ``V_i`` and its predecessors ``S``: ``(dis_{G_S}(V_i) ∪ pa_{G_S}(dis_{G_S}(V_i))) ∖ {V_i}``.
The inner sum re-binds ``T`` (written ``t'``). Pillows depend on ``τ``, so the
procedure runs every (capped) admissible order. When ``T`` is not an ancestor
of ``Y`` no formula is produced (the effect is ``P(y)``, which other procedures return).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from itertools import islice, product as cartesian
from typing import Any, Optional

from .admg import ADMG
from .expressions import Expr, Prob, Sum, formula_id, marginalize, product
from .graph import validate_query
from .id_projection import DEFAULT_MAX_ORDERS, _all_variables, _well_scoped
from .references import PRIMAL_FIXABILITY
from .registry import Derivation


def primal_fixable(graph: ADMG, treatment: str) -> bool:
    """``dis(T) ∩ ch(T) = ∅``."""
    return not (graph.district_of(treatment) & graph.children(treatment))


def _bidirected_reach(graph: ADMG, start: str) -> frozenset[str]:
    """Nodes joined to ``start`` by a bidirected path, from the edge list (independent of :meth:`ADMG.districts`)."""
    seen = {start}
    frontier = [start]
    while frontier:
        v = frontier.pop()
        for a, b in graph.bidirected:
            for u, w in ((a, b), (b, a)):
                if u == v and w not in seen:
                    seen.add(w)
                    frontier.append(w)
    return frozenset(seen)


def markov_pillow(graph: ADMG, v: str, order: tuple[str, ...]) -> frozenset[str]:
    """``mp(v)``: the Markov blanket of ``v`` in the subgraph over ``v`` and its predecessors in ``order``."""
    sub = graph.induced_subgraph(order[: order.index(v) + 1])
    district = sub.district_of(v)
    parents = frozenset().union(*(sub.parents(d) for d in district))
    return (district | parents) - {v}


def admissible_orders(graph: ADMG, treatment: str, limit: Optional[int] = None) -> list[tuple[str, ...]]:
    """Topological orders in which ``T`` follows all of its non-descendants (at most ``limit``)."""
    de = graph.descendants(treatment)
    before = graph.induced_subgraph(set(graph.nodes) - de).topological_orders(limit)
    after = list(graph.induced_subgraph(de).topological_orders(limit))
    return [b + a for b, a in islice(cartesian(before, after), limit)]


def primal_expression(graph: ADMG, treatment: str, outcome: str, order: tuple[str, ...]) -> tuple[Expr, dict[str, Any]]:
    """The primal identifying functional on ``graph`` (= ``G_{An(Y)}``) under ``order``."""
    position = order.index(treatment)
    district = graph.district_of(treatment)
    pre = [v for v in order[:position]]
    lat = [v for v in order[position:] if v in district]
    med = [v for v in order[position:] if v not in district]
    pillows = {v: markov_pillow(graph, v, order) for v in lat + med}
    inner = Sum({treatment}, product([Prob({v}, pillows[v]) for v in lat]))
    factors = [Prob({v}, pillows[v]) for v in med] + [inner] + ([Prob(pre)] if pre else [])
    expr = marginalize(set(graph.nodes) - {treatment, outcome}, product(factors))
    parts = {"C": pre, "L": lat, "M": med, "markov_pillows": {v: sorted(p) for v, p in pillows.items()}}
    return expr, parts


@dataclass
class PrimalAnalysis:
    """Result of the primal fixability procedure."""

    treatment: str
    outcome: str
    ancestral_set: tuple[str, ...]
    applicable: bool
    reason: str
    max_orders: Optional[int]
    formulas: list[tuple[Expr, Derivation]] = field(default_factory=list)

    def metadata(self) -> dict[str, Any]:
        return {
            "ancestral_set": list(self.ancestral_set),
            "applicable": self.applicable,
            "reason": self.reason,
            "max_orders": self.max_orders,
        }


def analyze_primal(
    graph: ADMG,
    treatment: str,
    outcome: str,
    *,
    validate: bool = True,
    max_orders: Optional[int] = DEFAULT_MAX_ORDERS,
) -> PrimalAnalysis:
    """The primal identifying functional under every (capped) admissible order of ``G_{An(Y)}``."""
    validate_query(graph, treatment, outcome)
    an = graph.ancestral_closure({outcome})
    h = graph.induced_subgraph(an)
    if treatment not in an:
        return PrimalAnalysis(treatment, outcome, tuple(sorted(an)), False, "treatment is not an ancestor of the outcome", max_orders)
    if not primal_fixable(h, treatment):
        return PrimalAnalysis(treatment, outcome, tuple(sorted(an)), False, "dis(T) ∩ ch(T) ≠ ∅ in G_An(Y)", max_orders)
    analysis = PrimalAnalysis(treatment, outcome, tuple(sorted(an)), True, "dis(T) ∩ ch(T) = ∅ in G_An(Y)", max_orders)
    by_formula: dict[str, tuple[Expr, dict[str, Any], list[list[str]]]] = {}
    for order in admissible_orders(h, treatment, max_orders):
        expr, parts = primal_expression(h, treatment, outcome, order)
        by_formula.setdefault(formula_id(expr), (expr, parts, []))[2].append(list(order))
    for expr, parts, orders in by_formula.values():
        details: dict[str, Any] = {"ancestral_set": sorted(an), "district_of_treatment": sorted(h.district_of(treatment)), "orders": orders, **parts}
        checks: dict[str, bool] = {}
        if validate:
            de = h.descendants(treatment)
            free = expr.free_variables()
            checks = {
                "no_bidirected_path_to_child_of_treatment": not (_bidirected_reach(h, treatment) & h.children(treatment)),
                "orders_are_topological": all(all(o.index(a) < o.index(b) for a, b in h.directed) for o in orders),
                "treatment_after_its_non_descendants": all(
                    all(o.index(v) < o.index(treatment) for v in an - de) for o in orders
                ),
                "outcome_last": all(o[-1] == outcome for o in orders),
                "formula_variables_within_ancestral_set": _all_variables(expr) <= an,
                "formula_free_variables_are_treatment_outcome": free == {treatment, outcome},
                "formula_well_scoped": _well_scoped(expr, frozenset({treatment, outcome})),
            }
        analysis.formulas.append((expr, Derivation(PRIMAL_FIXABILITY, details, checks)))
    return analysis
