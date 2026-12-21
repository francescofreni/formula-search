"""The ID algorithm of Shpitser & Pearl (2006) on an ADMG, producing symbolic formulas.

``id_algorithm(y, x, G, order)`` returns an expression for ``P(y | do(x))`` in terms
of the observational distribution over the nodes of ``G``, or raises
:class:`HedgeError` when line 5 fails (the effect is not identifiable in ``G``).

The "current distribution" ``P`` of the recursion is kept symbolically as a pair
``(expr, domain)``: ``expr`` is a joint distribution over the variables in
``domain``; any other variable in ``expr`` refers to a value fixed further out
(an intervention value or an outer summation variable). Marginals are sums and
conditionals are ratios of marginals; both are passed through
:func:`~id_formulas.expressions.simplify`. Lines 6 and 7 condition on the
predecessors ``v_π^(i-1)`` in the supplied topological order ``order``; different
orders can give syntactically different, equally valid formulas.

When line 3 enlarges the intervention set, the result may keep extra free
variables (values that, by the algorithm's correctness, the effect does not
depend on). :func:`identify_effect` closes them with ``Σ_e P(e) · F``.
"""

from __future__ import annotations

from collections.abc import Iterable, Sequence
from dataclasses import dataclass, field
from typing import Any

from .admg import ADMG
from .exceptions import IdFormulasError
from .expressions import Expr, Prob, Product, Ratio, Sum, marginalize, product, simplify


class HedgeError(IdFormulasError):
    """ID line 5 failed: ``(F, F')`` form a hedge, so the effect is not identifiable."""

    def __init__(self, f: Iterable[str], f_prime: Iterable[str]):
        self.f = frozenset(f)
        self.f_prime = frozenset(f_prime)
        super().__init__(f"hedge: F = {sorted(self.f)}, F' = {sorted(self.f_prime)}")


@dataclass(frozen=True)
class SymbolicDistribution:
    """A joint distribution ``expr`` over the variables ``domain``."""

    expr: Expr
    domain: frozenset[str]

    def marginal(self, keep: Iterable[str]) -> Expr:
        keep = frozenset(keep)
        drop = self.domain - keep
        return simplify(Sum(drop, self.expr)) if drop else self.expr

    def conditional(self, target: Iterable[str], given: Iterable[str]) -> Expr:
        target, given = frozenset(target), frozenset(given)
        if not given:
            return self.marginal(target)
        return simplify(Ratio(self.marginal(target | given), self.marginal(given)))

    def restrict(self, keep: Iterable[str]) -> "SymbolicDistribution":
        keep = frozenset(keep)
        return SymbolicDistribution(self.marginal(keep), keep)


@dataclass
class _Run:
    position: dict[str, int]
    trace: list[dict[str, Any]] = field(default_factory=list)

    def log(self, line: int, y: frozenset[str], x: frozenset[str], depth: int, **extra: Any) -> None:
        entry: dict[str, Any] = {"line": line, "depth": depth, "y": sorted(y), "x": sorted(x)}
        entry.update({k: sorted(v) if isinstance(v, (set, frozenset)) else v for k, v in extra.items()})
        self.trace.append(entry)

    def predecessors(self, v: str, nodes: Iterable[str]) -> frozenset[str]:
        return frozenset(u for u in nodes if self.position[u] < self.position[v])


def _id(y: frozenset[str], x: frozenset[str], P: SymbolicDistribution, G: ADMG, run: _Run, depth: int) -> Expr:
    V = frozenset(G.nodes)
    # line 1
    if not x:
        run.log(1, y, x, depth)
        return P.marginal(y)
    # line 2
    an = G.ancestral_closure(y)
    if an != V:
        run.log(2, y, x, depth, keep=an)
        return _id(y, x & an, P.restrict(an), G.induced_subgraph(an), run, depth + 1)
    # line 3
    w = (V - x) - G.remove_incoming(x).ancestral_closure(y)
    if w:
        run.log(3, y, x, depth, w=w)
        return _id(y, x | w, P, G, run, depth + 1)
    # line 4
    components = G.induced_subgraph(V - x).districts()
    if len(components) > 1:
        run.log(4, y, x, depth, districts=[sorted(s) for s in components])
        factors = [_id(s, V - s, P, G, run, depth + 1) for s in components]
        return marginalize(V - (y | x), product(factors))
    s = components[0]
    districts = G.districts()
    # line 5
    if districts == [V]:
        run.log(5, y, x, depth, hedge=[sorted(V), sorted(s)])
        raise HedgeError(V, s)
    ordered = sorted(V, key=run.position.__getitem__)
    # line 6
    if s in districts:
        run.log(6, y, x, depth, district=s)
        factors = [P.conditional({v}, run.predecessors(v, V)) for v in ordered if v in s]
        return marginalize(s - y, product(factors))
    # line 7
    s_prime = next(d for d in districts if s < d)
    run.log(7, y, x, depth, district=s_prime)
    factors = [P.conditional({v}, run.predecessors(v, V)) for v in ordered if v in s_prime]
    P_prime = SymbolicDistribution(simplify(product(factors)), s_prime)
    return _id(y, x & s_prime, P_prime, G.induced_subgraph(s_prime), run, depth + 1)


@dataclass
class IdResult:
    """An identified formula with the trace of ID lines that produced it."""

    expression: Expr
    raw_expression: Expr
    closed_variables: tuple[str, ...]
    trace: list[dict[str, Any]]


def id_algorithm(y: Iterable[str], x: Iterable[str], graph: ADMG, order: Sequence[str]) -> tuple[Expr, list]:
    """Run ID for ``P(y | do(x))`` on ``graph`` with observational joint ``P(V)``.

    Returns ``(expression, trace)``; raises :class:`HedgeError` if not identifiable.
    The expression may contain free variables besides ``x ∪ y`` (see module docstring).
    """
    y, x = frozenset(y), frozenset(x)
    if set(order) != set(graph.nodes) or len(order) != len(graph.nodes):
        raise ValueError("order must list every node of the graph exactly once")
    position = {v: i for i, v in enumerate(order)}
    if any(position[a] > position[b] for a, b in graph.directed):
        raise ValueError("order is not a topological order of the graph")
    run = _Run(position)
    nodes = frozenset(graph.nodes)
    expr = _id(y, x, SymbolicDistribution(Prob(nodes), nodes), graph, run, 0)
    return simplify(expr), run.trace


def close_extra_variables(expr: Expr, keep: Iterable[str]) -> tuple[Expr, tuple[str, ...]]:
    """Close the free variables of ``expr`` outside ``keep`` with ``Σ_e P(e) ·``.

    Used for expressions whose value, by the correctness of the procedure that
    produced them, does not depend on those variables. Returns the closed
    expression and the closed variables.
    """
    extra = expr.free_variables() - frozenset(keep)
    if not extra:
        return expr, ()
    return simplify(Sum(extra, Product((Prob(extra), expr)))), tuple(sorted(extra))


def identify_effect(treatment: str, outcome: str, graph: ADMG, order: Sequence[str]) -> IdResult:
    """``P(outcome | do(treatment))`` on ``graph``; extra free variables are closed by ``Σ_e P(e) ·``."""
    raw, trace = id_algorithm({outcome}, {treatment}, graph, order)
    expr, closed = close_extra_variables(raw, {treatment, outcome})
    return IdResult(expr, raw, closed, trace)
