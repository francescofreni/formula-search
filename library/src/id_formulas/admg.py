"""Acyclic directed mixed graphs (ADMGs) and latent projections of DAGs.

An ADMG has directed edges ``a → b`` (acyclic) and bidirected edges ``a ↔ b``.
A bidirected edge stands for a hidden common cause: the *canonical DAG* of an
ADMG (:meth:`ADMG.canonical_dag`) adds one latent parent of ``a`` and ``b`` for
every ``a ↔ b``. Its latent projection onto the ADMG's nodes is the ADMG
itself, so m-separation in the ADMG is d-separation in the canonical DAG, and
criteria stated for DAGs with latent variables apply to the canonical DAG with
candidate sets restricted to the observed nodes.

The latent projection ``P(G, O)`` of a DAG ``G`` onto ``O ⊆ V`` (Verma & Pearl)
has, for ``a, b ∈ O``,

* ``a → b`` iff ``G`` has a directed path from ``a`` to ``b`` whose intermediate
  nodes all lie outside ``O``;
* ``a ↔ b`` iff some ``c ∉ O`` has directed paths to ``a`` and to ``b`` whose
  intermediate nodes all lie outside ``O``.

:func:`latent_projection` builds it by eliminating latent nodes one at a time;
:func:`projection_by_paths` builds it from the definition above and is used to
validate the former.
"""

from __future__ import annotations

import heapq
from collections.abc import Iterable, Iterator
from itertools import combinations
from typing import Any, Optional

from .exceptions import CycleError, GraphError
from .graph import DAG, _check_node, as_dag



def _pair(a: str, b: str) -> frozenset[str]:
    return frozenset((a, b))


class ADMG:
    """An immutable acyclic directed mixed graph with string-named nodes."""

    __slots__ = ("_nodes", "_directed", "_bidirected", "_parents", "_children", "_siblings", "_topo")

    def __init__(
        self,
        nodes: Iterable[str],
        directed: Iterable[tuple[str, str]] = (),
        bidirected: Iterable[tuple[str, str]] = (),
    ):
        node_set = {_check_node(v) for v in nodes}
        d_edges: set[tuple[str, str]] = set()
        for a, b in directed:
            if a not in node_set or b not in node_set:
                raise GraphError(f"directed edge {(a, b)!r} references an unknown node")
            if a == b:
                raise CycleError([a, a])
            d_edges.add((a, b))
        b_edges: set[frozenset[str]] = set()
        for a, b in bidirected:
            if a not in node_set or b not in node_set:
                raise GraphError(f"bidirected edge {(a, b)!r} references an unknown node")
            if a == b:
                raise GraphError(f"bidirected self-loop on {a!r}")
            b_edges.add(_pair(a, b))
        self._nodes = tuple(sorted(node_set))
        self._directed = tuple(sorted(d_edges))
        self._bidirected = tuple(sorted(tuple(sorted(p)) for p in b_edges))
        parents: dict[str, set[str]] = {v: set() for v in self._nodes}
        children: dict[str, set[str]] = {v: set() for v in self._nodes}
        siblings: dict[str, set[str]] = {v: set() for v in self._nodes}
        for a, b in self._directed:
            parents[b].add(a)
            children[a].add(b)
        for a, b in self._bidirected:
            siblings[a].add(b)
            siblings[b].add(a)
        self._parents = {v: frozenset(s) for v, s in parents.items()}
        self._children = {v: frozenset(s) for v, s in children.items()}
        self._siblings = {v: frozenset(s) for v, s in siblings.items()}
        self._topo = self._toposort()

    @classmethod
    def from_dag(cls, dag: DAG) -> "ADMG":
        return cls(dag.nodes, dag.edges)

    def canonical_dag(self) -> tuple[DAG, frozenset[str]]:
        """The DAG with one latent parent per bidirected edge, and the set of latent nodes.

        The latent for ``a ↔ b`` is named ``U[a,b]`` (primed until the name is unused).
        """
        taken = set(self._nodes)
        edges = list(self._directed)
        latents = set()
        for a, b in self._bidirected:
            u = f"U[{a},{b}]"
            while u in taken:
                u += "'"
            taken.add(u)
            latents.add(u)
            edges += [(u, a), (u, b)]
        return DAG(edges, taken), frozenset(latents)

    def _toposort(self) -> tuple[str, ...]:
        indegree = {v: len(self._parents[v]) for v in self._nodes}
        ready = [v for v in self._nodes if indegree[v] == 0]
        heapq.heapify(ready)
        order = []
        while ready:
            v = heapq.heappop(ready)
            order.append(v)
            for c in self._children[v]:
                indegree[c] -= 1
                if indegree[c] == 0:
                    heapq.heappush(ready, c)
        if len(order) < len(self._nodes):
            raise CycleError(sorted(set(self._nodes) - set(order)))
        return tuple(order)

    # ------------------------------------------------------------------ accessors

    @property
    def nodes(self) -> tuple[str, ...]:
        return self._nodes

    @property
    def directed(self) -> tuple[tuple[str, str], ...]:
        return self._directed

    @property
    def bidirected(self) -> tuple[tuple[str, str], ...]:
        """Bidirected edges as sorted pairs."""
        return self._bidirected

    @property
    def topological_order(self) -> tuple[str, ...]:
        return self._topo

    def __contains__(self, v: object) -> bool:
        return v in self._parents

    def __len__(self) -> int:
        return len(self._nodes)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, ADMG):
            return NotImplemented
        return (self._nodes, self._directed, self._bidirected) == (other._nodes, other._directed, other._bidirected)

    def __hash__(self) -> int:
        return hash((self._nodes, self._directed, self._bidirected))

    def __repr__(self) -> str:
        parts = [f"{a}->{b}" for a, b in self._directed] + [f"{a}<->{b}" for a, b in self._bidirected]
        return f"ADMG({', '.join(parts)}; nodes: {', '.join(self._nodes)})"

    def parents(self, v: str) -> frozenset[str]:
        return self._parents[v]

    def children(self, v: str) -> frozenset[str]:
        return self._children[v]

    def siblings(self, v: str) -> frozenset[str]:
        return self._siblings[v]

    @property
    def is_dag(self) -> bool:
        """Whether the graph has no bidirected edges."""
        return not self._bidirected

    def descendants(self, v: str) -> frozenset[str]:
        """``v`` together with all of its descendants (directed edges only)."""
        seen = {v}
        stack = [v]
        while stack:
            for c in self._children[stack.pop()]:
                if c not in seen:
                    seen.add(c)
                    stack.append(c)
        return frozenset(seen)

    def district_of(self, v: str) -> frozenset[str]:
        """The district (c-component) containing ``v``."""
        return next(d for d in self.districts() if v in d)

    def m_separated(self, xs: Iterable[str], ys: Iterable[str], zs: Iterable[str] = ()) -> bool:
        """m-separation, computed as d-separation in the canonical DAG."""
        return self.canonical_dag()[0].d_separated(xs, ys, zs)

    def ancestral_closure(self, vs: Iterable[str]) -> frozenset[str]:
        """``vs`` together with all of their ancestors (directed edges only)."""
        seen = set(vs)
        stack = list(seen)
        while stack:
            for p in self._parents[stack.pop()]:
                if p not in seen:
                    seen.add(p)
                    stack.append(p)
        return frozenset(seen)

    def induced_subgraph(self, vs: Iterable[str]) -> "ADMG":
        vs = frozenset(vs)
        return ADMG(
            vs,
            [(a, b) for a, b in self._directed if a in vs and b in vs],
            [(a, b) for a, b in self._bidirected if a in vs and b in vs],
        )

    def remove_incoming(self, vs: Iterable[str]) -> "ADMG":
        """``G`` with every edge into ``vs`` removed (directed edges into, and bidirected edges at, ``vs``)."""
        vs = frozenset(vs)
        return ADMG(
            self._nodes,
            [(a, b) for a, b in self._directed if b not in vs],
            [(a, b) for a, b in self._bidirected if a not in vs and b not in vs],
        )

    def districts(self) -> list[frozenset[str]]:
        """The c-components (connected components of the bidirected part), sorted."""
        seen: set[str] = set()
        out = []
        for v in self._nodes:
            if v in seen:
                continue
            comp = {v}
            stack = [v]
            while stack:
                for s in self._siblings[stack.pop()]:
                    if s not in comp:
                        comp.add(s)
                        stack.append(s)
            seen |= comp
            out.append(frozenset(comp))
        return sorted(out, key=lambda c: sorted(c))

    def topological_orders(self, limit: Optional[int] = None) -> Iterator[tuple[str, ...]]:
        """Yield topological orders in lexicographic order, at most ``limit`` of them."""
        indegree = {v: len(self._parents[v]) for v in self._nodes}
        order: list[str] = []
        count = 0

        def extend() -> Iterator[tuple[str, ...]]:
            nonlocal count
            if limit is not None and count >= limit:
                return
            if len(order) == len(self._nodes):
                count += 1
                yield tuple(order)
                return
            for v in [u for u in self._nodes if indegree[u] == 0 and u not in order]:
                order.append(v)
                for c in self._children[v]:
                    indegree[c] -= 1
                yield from extend()
                for c in self._children[v]:
                    indegree[c] += 1
                order.pop()
                if limit is not None and count >= limit:
                    return

        yield from extend()

    def to_dict(self) -> dict[str, Any]:
        return {
            "nodes": list(self._nodes),
            "directed": [list(e) for e in self._directed],
            "bidirected": [list(e) for e in self._bidirected],
        }


def latent_projection(dag: DAG, observed: Iterable[str]) -> ADMG:
    """``P(G, O)``: marginalize the nodes outside ``observed`` one at a time."""
    observed = frozenset(observed)
    unknown = observed - set(dag.nodes)
    if unknown:
        raise GraphError(f"observed set contains unknown nodes {sorted(unknown)}")
    nodes = set(dag.nodes)
    directed = set(dag.edges)
    bidirected: set[frozenset[str]] = set()
    for latent in sorted(nodes - observed):
        pa = {a for a, b in directed if b == latent}
        ch = {b for a, b in directed if a == latent}
        sib = {next(iter(p - {latent})) for p in bidirected if latent in p}
        directed |= {(p, c) for p in pa for c in ch}
        bidirected |= {_pair(a, b) for a, b in combinations(sorted(ch), 2)}
        bidirected |= {_pair(s, c) for s in sib for c in ch if s != c}
        nodes.discard(latent)
        directed = {(a, b) for a, b in directed if latent not in (a, b)}
        bidirected = {p for p in bidirected if latent not in p}
    return ADMG(nodes, directed, [tuple(sorted(p)) for p in bidirected])


def admg_projection(graph: ADMG, observed: Iterable[str]) -> ADMG:
    """The latent projection of an ADMG onto ``observed`` (via its canonical DAG)."""
    observed = frozenset(observed)
    unknown = observed - set(graph.nodes)
    if unknown:
        raise GraphError(f"observed set contains unknown nodes {sorted(unknown)}")
    return latent_projection(graph.canonical_dag()[0], observed)


def as_graph(graph: Any) -> "DAG | ADMG":
    """Coerce ``graph`` to an :class:`ADMG` (returned unchanged) or a :class:`DAG` (via :func:`as_dag`)."""
    return graph if isinstance(graph, ADMG) else as_dag(graph)


def projection_by_paths(dag: DAG, observed: Iterable[str]) -> ADMG:
    """``P(G, O)`` from its path definition (independent of :func:`latent_projection`)."""
    observed = frozenset(observed)

    def reach_through_latents(start: str) -> set[str]:
        """Observed nodes reachable from ``start`` by directed paths with latent intermediates."""
        hits: set[str] = set()
        seen = {start}
        stack = [start]
        while stack:
            for c in dag.children(stack.pop()):
                if c in observed:
                    hits.add(c)
                elif c not in seen:
                    seen.add(c)
                    stack.append(c)
        return hits

    directed = [(a, b) for a in sorted(observed) for b in sorted(reach_through_latents(a))]
    bidirected = set()
    for c in dag.nodes:
        if c not in observed:
            for a, b in combinations(sorted(reach_through_latents(c)), 2):
                bidirected.add((a, b))
    return ADMG(observed, directed, bidirected)
