"""Numerical evaluation of formulas on finite discrete distributions.

Used for regression testing: formulas are evaluated on the observational
joint of a randomly parameterized causal Bayesian network and compared with
the interventional distribution computed directly from the mechanisms of
the mutilated model. Numerical agreement is a regression check, not a
substitute for the graphical identification argument.
"""

from __future__ import annotations

import random
from collections.abc import Hashable, Iterable, Mapping, Sequence
from itertools import product as cartesian
from typing import Optional

from .admg import ADMG
from .exceptions import PositivityError
from .expressions import Expr, Prob, Product, Ratio, Sum
from .graph import DAG

Value = Hashable


class Distribution:
    """A joint probability table over finitely many discrete variables."""

    def __init__(
        self,
        variables: Sequence[str],
        domains: Mapping[str, Sequence[Value]],
        table: Mapping[tuple[Value, ...], float],
    ):
        self.variables = tuple(variables)
        self.domains = {v: tuple(domains[v]) for v in self.variables}
        self.table = dict(table)
        total = sum(self.table.values())
        if abs(total - 1.0) > 1e-9:
            raise ValueError(f"probabilities sum to {total}, not 1")
        if any(p < 0 for p in self.table.values()):
            raise ValueError("probabilities must be non-negative")
        self._marginals: dict[tuple[str, ...], dict[tuple[Value, ...], float]] = {}

    def marginal(self, variables: Iterable[str]) -> dict[tuple[Value, ...], float]:
        """Marginal table keyed by values of ``sorted(variables)``."""
        key = tuple(sorted(set(variables)))
        cached = self._marginals.get(key)
        if cached is None:
            idx = [self.variables.index(v) for v in key]
            cached = {}
            for assignment, p in self.table.items():
                sub = tuple(assignment[i] for i in idx)
                cached[sub] = cached.get(sub, 0.0) + p
            self._marginals[key] = cached
        return cached

    def prob(self, assignment: Mapping[str, Value]) -> float:
        """``P(V_1 = v_1, ..., V_k = v_k)``; the empty assignment has probability 1."""
        if not assignment:
            return 1.0
        key = tuple(sorted(assignment))
        return self.marginal(key).get(tuple(assignment[v] for v in key), 0.0)

    def conditional(self, target: Mapping[str, Value], given: Mapping[str, Value]) -> float:
        denominator = self.prob(given)
        if denominator <= 0.0:
            raise PositivityError(f"P({dict(given)}) = 0; conditional probability undefined")
        return self.prob({**given, **target}) / denominator


def evaluate(expr: Expr, distribution: Distribution, values: Mapping[str, Value]) -> float:
    """Evaluate ``expr`` with free variables set by ``values``.

    Extra entries in ``values`` are ignored, so the same assignment
    ``{T: t, Y: y}`` can be used for any identification formula.
    """
    missing = expr.free_variables() - set(values)
    if missing:
        raise ValueError(f"no value given for free variables {sorted(missing)}")
    return _evaluate(expr, distribution, dict(values))


def _evaluate(expr: Expr, dist: Distribution, env: dict[str, Value]) -> float:
    if isinstance(expr, Prob):
        return dist.conditional({v: env[v] for v in expr.target}, {v: env[v] for v in expr.given})
    if isinstance(expr, Product):
        out = 1.0
        for f in expr.factors:
            out *= _evaluate(f, dist, env)
        return out
    if isinstance(expr, Sum):
        over = sorted(expr.over)
        total = 0.0
        for vals in cartesian(*(dist.domains[v] for v in over)):
            total += _evaluate(expr.body, dist, {**env, **dict(zip(over, vals))})
        return total
    if isinstance(expr, Ratio):
        denominator = _evaluate(expr.denominator, dist, env)
        if denominator == 0.0:
            raise PositivityError("ratio with a zero denominator")
        return _evaluate(expr.numerator, dist, env) / denominator
    raise TypeError(f"not an expression: {expr!r}")


class CausalBayesNet:
    """A DAG with a conditional probability table for every variable.

    ``cpts[v][parent_values]`` is the distribution of ``v`` (aligned with
    ``domains[v]``) given its parents' values, listed in sorted parent order.
    """

    def __init__(
        self,
        graph: DAG,
        domains: Mapping[str, Sequence[Value]],
        cpts: Mapping[str, Mapping[tuple[Value, ...], Sequence[float]]],
    ):
        self.graph = graph
        self.domains = {v: tuple(domains[v]) for v in graph.nodes}
        self.cpts = {v: {k: tuple(p) for k, p in cpts[v].items()} for v in graph.nodes}
        self._parents = {v: tuple(sorted(graph.parents(v))) for v in graph.nodes}

    @classmethod
    def random(
        cls,
        graph: DAG,
        domain_sizes: int | Mapping[str, int] = 2,
        *,
        seed: Optional[int] = None,
        min_weight: float = 0.05,
    ) -> "CausalBayesNet":
        """Random strictly positive CPTs (every cell probability > 0)."""
        rng = random.Random(seed)
        sizes = {v: domain_sizes if isinstance(domain_sizes, int) else domain_sizes[v] for v in graph.nodes}
        domains = {v: tuple(range(sizes[v])) for v in graph.nodes}
        cpts = {}
        for v in graph.nodes:
            parents = sorted(graph.parents(v))
            table = {}
            for pa in cartesian(*(domains[p] for p in parents)):
                weights = [rng.uniform(min_weight, 1.0) for _ in domains[v]]
                s = sum(weights)
                table[pa] = [w / s for w in weights]
            cpts[v] = table
        return cls(graph, domains, cpts)

    def _cpt(self, v: str, assignment: Mapping[str, Value]) -> float:
        pa = tuple(assignment[p] for p in self._parents[v])
        return self.cpts[v][pa][self.domains[v].index(assignment[v])]

    def _assignments(self) -> Iterable[dict[str, Value]]:
        nodes = self.graph.nodes
        for vals in cartesian(*(self.domains[v] for v in nodes)):
            yield dict(zip(nodes, vals))

    def joint(self, observed: Optional[Iterable[str]] = None) -> Distribution:
        """The observational joint distribution ``Π_v P(v | pa(v))``.

        With ``observed``, the marginal over those variables (the others are latent),
        e.g. the observed nodes of an ADMG whose canonical DAG is ``graph``.
        """
        keep = self.graph.nodes if observed is None else tuple(v for v in self.graph.nodes if v in set(observed))
        table: dict[tuple[Value, ...], float] = {}
        for a in self._assignments():
            p = 1.0
            for v in self.graph.nodes:
                p *= self._cpt(v, a)
            key = tuple(a[v] for v in keep)
            table[key] = table.get(key, 0.0) + p
        return Distribution(keep, {v: self.domains[v] for v in keep}, table)

    def interventional(self, treatment: str, value: Value, outcome: str) -> dict[Value, float]:
        """``P(Y = y | do(T = value))`` for every ``y``, from the mutilated model's mechanisms."""
        out = {y: 0.0 for y in self.domains[outcome]}
        for a in self._assignments():
            if a[treatment] != value:
                continue
            p = 1.0
            for v in self.graph.nodes:
                if v != treatment:
                    p *= self._cpt(v, a)
            out[a[outcome]] += p
        return out


def random_admg(
    n: int,
    edge_probability: float = 0.4,
    bidirected_probability: float = 0.3,
    *,
    seed: Optional[int] = None,
    prefix: str = "V",
) -> ADMG:
    """A random ADMG on nodes ``V0..V{n-1}``; directed edges only go from lower to higher index."""
    rng = random.Random(seed)
    nodes = [f"{prefix}{i}" for i in range(n)]
    pairs = [(nodes[i], nodes[j]) for i in range(n) for j in range(i + 1, n)]
    directed = [p for p in pairs if rng.random() < edge_probability]
    bidirected = [p for p in pairs if rng.random() < bidirected_probability]
    return ADMG(nodes, directed, bidirected)


def random_dag(n: int, edge_probability: float = 0.4, *, seed: Optional[int] = None, prefix: str = "V") -> DAG:
    """A random DAG on nodes ``V0..V{n-1}``; edges only go from lower to higher index."""
    rng = random.Random(seed)
    nodes = [f"{prefix}{i}" for i in range(n)]
    edges = [(nodes[i], nodes[j]) for i in range(n) for j in range(i + 1, n) if rng.random() < edge_probability]
    return DAG(edges, nodes)
