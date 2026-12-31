"""Directed acyclic graphs over fully observed variables.

Provides DAG validation, basic graph manipulation, d-separation (the
Koller & Friedman "reachable" algorithm) and an independent path-based
blocking test that is used to cross-check d-separation results.
"""

from __future__ import annotations

import heapq
from collections.abc import Container, Iterable, Iterator, Mapping
from typing import Any, Optional

from .exceptions import CycleError, GraphError, InvalidQueryError

Path = tuple[str, ...]


def _check_node(v: Any) -> str:
    if not isinstance(v, str) or not v:
        raise GraphError(f"node names must be non-empty strings, got {v!r}")
    return v


class DAG:
    """An immutable finite directed acyclic graph with string-named nodes.

    Parameters
    ----------
    edges:
        Iterable of ``(parent, child)`` pairs.
    nodes:
        Optional iterable of node names. Use it to include isolated nodes.
        When given, every edge endpoint must be listed; otherwise the node
        set is inferred from the edges.

    Raises
    ------
    GraphError
        For malformed edges, non-string node names, or edges that refer to
        nodes missing from an explicit ``nodes`` list.
    CycleError
        If the graph contains a directed cycle (including self-loops).
    """

    __slots__ = ("_nodes", "_edges", "_parents", "_children", "_topo", "_position")

    def __init__(self, edges: Iterable[tuple[str, str]] = (), nodes: Optional[Iterable[str]] = None):
        if isinstance(edges, (str, bytes)) or isinstance(nodes, (str, bytes)):
            raise GraphError("edges and nodes must be iterables of names, not a single string")
        edge_set: set[tuple[str, str]] = set()
        endpoints: set[str] = set()
        for e in edges:
            try:
                u, v = e
            except (TypeError, ValueError):
                raise GraphError(f"edge {e!r} is not a (parent, child) pair") from None
            _check_node(u)
            _check_node(v)
            if u == v:
                raise CycleError([u, u])
            edge_set.add((u, v))
            endpoints.update((u, v))

        if nodes is None:
            node_set = endpoints
        else:
            node_set = {_check_node(v) for v in nodes}
            missing = endpoints - node_set
            if missing:
                raise GraphError(f"edges reference nodes missing from the node list: {sorted(missing)}")

        self._nodes: tuple[str, ...] = tuple(sorted(node_set))
        self._edges: tuple[tuple[str, str], ...] = tuple(sorted(edge_set))
        parents: dict[str, set[str]] = {v: set() for v in self._nodes}
        children: dict[str, set[str]] = {v: set() for v in self._nodes}
        for u, v in self._edges:
            parents[v].add(u)
            children[u].add(v)
        self._parents = {v: frozenset(ps) for v, ps in parents.items()}
        self._children = {v: frozenset(cs) for v, cs in children.items()}
        self._topo = self._toposort()
        self._position = {v: i for i, v in enumerate(self._topo)}

    # ------------------------------------------------------------------ construction

    @classmethod
    def from_parents(cls, parents: Mapping[str, Iterable[str]]) -> "DAG":
        """Build a DAG from a mapping ``node -> parents``.

        Every key becomes a node, so roots can be declared with an empty list.
        """
        nodes = set(parents)
        edges = []
        for child, ps in parents.items():
            if isinstance(ps, str):
                ps = [ps]
            for p in ps:
                nodes.add(p)
                edges.append((p, child))
        return cls(edges, nodes)

    def _toposort(self) -> tuple[str, ...]:
        # Kahn's algorithm; the heap makes the order deterministic (lexicographic tie-break).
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
            raise CycleError(self._find_cycle(set(self._nodes) - set(order)))
        return tuple(order)

    def _find_cycle(self, remaining: set[str]) -> list[str]:
        # Every node left over by Kahn's algorithm has a parent that is also
        # left over, so walking up through parents must eventually repeat.
        v = min(remaining)
        walk = [v]
        seen = {v: 0}
        while True:
            p = min(self._parents[v] & remaining)
            if p in seen:
                return [p] + list(reversed(walk[seen[p]:]))
            seen[p] = len(walk)
            walk.append(p)
            v = p

    # ------------------------------------------------------------------ basic accessors

    @property
    def nodes(self) -> tuple[str, ...]:
        """Nodes in sorted order."""
        return self._nodes

    @property
    def edges(self) -> tuple[tuple[str, str], ...]:
        """Edges as sorted ``(parent, child)`` pairs."""
        return self._edges

    @property
    def topological_order(self) -> tuple[str, ...]:
        """A deterministic topological order (ties broken lexicographically)."""
        return self._topo

    def __contains__(self, v: object) -> bool:
        return v in self._parents

    def __len__(self) -> int:
        return len(self._nodes)

    def __iter__(self) -> Iterator[str]:
        return iter(self._nodes)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, DAG):
            return NotImplemented
        return self._nodes == other._nodes and self._edges == other._edges

    def __hash__(self) -> int:
        return hash((self._nodes, self._edges))

    def __repr__(self) -> str:
        edges = ", ".join(f"{u}->{v}" for u, v in self._edges)
        isolated = [v for v in self._nodes if not self._parents[v] and not self._children[v]]
        extra = f"; isolated: {', '.join(isolated)}" if isolated else ""
        return f"DAG({edges}{extra})"

    def _require(self, v: str) -> str:
        if v not in self._parents:
            raise GraphError(f"unknown node {v!r}")
        return v

    def _node_set(self, vs: Iterable[str] | str) -> frozenset[str]:
        if isinstance(vs, str):
            vs = (vs,)
        return frozenset(self._require(v) for v in vs)

    def parents(self, v: str) -> frozenset[str]:
        return self._parents[self._require(v)]

    def children(self, v: str) -> frozenset[str]:
        return self._children[self._require(v)]

    def _reach(self, start: Iterable[str], step: Mapping[str, frozenset[str]]) -> set[str]:
        seen: set[str] = set()
        stack = list(start)
        while stack:
            v = stack.pop()
            for w in step[v]:
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        return seen

    def ancestors(self, v: str) -> frozenset[str]:
        """Proper ancestors of ``v`` (``v`` itself excluded)."""
        return frozenset(self._reach([self._require(v)], self._parents))

    def descendants(self, v: str) -> frozenset[str]:
        """Proper descendants of ``v`` (``v`` itself excluded)."""
        return frozenset(self._reach([self._require(v)], self._children))

    def ancestral_closure(self, vs: Iterable[str] | str) -> frozenset[str]:
        """``vs`` together with all of its ancestors."""
        vs = self._node_set(vs)
        return vs | self._reach(vs, self._parents)

    def remove_outgoing_edges(self, v: str) -> "DAG":
        """The graph with every edge out of ``v`` deleted (written G with T underlined)."""
        self._require(v)
        return DAG([(a, b) for a, b in self._edges if a != v], self._nodes)

    def remove_outgoing_edges_of(self, vs: Iterable[str] | str) -> "DAG":
        """The graph with every edge out of any node in ``vs`` deleted."""
        vs = self._node_set(vs)
        return DAG([(a, b) for a, b in self._edges if a not in vs], self._nodes)

    def remove_edges(self, edges: Iterable[tuple[str, str]]) -> "DAG":
        """The graph without the given ``(parent, child)`` edges (absent edges are ignored)."""
        drop = {(self._require(a), self._require(b)) for a, b in edges}
        return DAG([e for e in self._edges if e not in drop], self._nodes)

    def induced_subgraph(self, vs: Iterable[str] | str) -> "DAG":
        """The subgraph on ``vs`` with every edge between two nodes of ``vs``."""
        vs = self._node_set(vs)
        return DAG([(a, b) for a, b in self._edges if a in vs and b in vs], vs)

    def is_directed_path(self, path: Path) -> bool:
        """Whether every edge of ``path`` points forward (``path[0] -> ... -> path[-1]``)."""
        return all(a in self._parents[b] for a, b in zip(path, path[1:]))

    def to_dict(self) -> dict[str, Any]:
        return {"nodes": list(self._nodes), "edges": [list(e) for e in self._edges]}

    # ------------------------------------------------------------------ d-separation

    def d_separated(self, xs: Iterable[str] | str, ys: Iterable[str] | str, zs: Iterable[str] | str = ()) -> bool:
        """Return whether ``xs`` and ``ys`` are d-separated given ``zs``.

        The three sets must be pairwise disjoint. Implements the linear-time
        "reachable" algorithm (Koller & Friedman, 2009, Algorithm 3.1).
        """
        xs, ys, zs = self._node_set(xs), self._node_set(ys), self._node_set(zs)
        if xs & ys or xs & zs or ys & zs:
            raise GraphError("d-separation requires pairwise disjoint node sets")
        anc_z = self.ancestral_closure(zs)
        # "up": the trail reaches the node from one of its children;
        # "down": the trail reaches the node from one of its parents.
        stack = [(x, "up") for x in xs]
        visited: set[tuple[str, str]] = set()
        while stack:
            v, direction = stack.pop()
            if (v, direction) in visited:
                continue
            visited.add((v, direction))
            if v in ys:
                return False
            if direction == "up" and v not in zs:
                stack.extend((p, "up") for p in self._parents[v])
                stack.extend((c, "down") for c in self._children[v])
            elif direction == "down":
                if v not in zs:
                    stack.extend((c, "down") for c in self._children[v])
                if v in anc_z:
                    stack.extend((p, "up") for p in self._parents[v])
        return True

    # ------------------------------------------------------------------ explicit paths

    def simple_paths(self, a: str, b: str, *, first_steps: Optional[Iterable[str]] = None) -> Iterator[Path]:
        """Yield every simple path from ``a`` to ``b`` in the skeleton of the graph.

        If ``first_steps`` is given, only paths whose second node is in it are
        produced. The number of paths can be exponential in the graph size.
        """
        self._require(a)
        self._require(b)
        if a == b:
            raise GraphError("simple_paths requires distinct endpoints")
        neighbours = {v: sorted(self._parents[v] | self._children[v]) for v in self._nodes}
        allowed_first = None if first_steps is None else set(first_steps)
        path = [a]
        on_path = {a}

        def extend(v: str) -> Iterator[Path]:
            for w in neighbours[v]:
                if w in on_path:
                    continue
                if v == a and allowed_first is not None and w not in allowed_first:
                    continue
                if w == b:
                    yield tuple(path) + (b,)
                    continue
                path.append(w)
                on_path.add(w)
                yield from extend(w)
                path.pop()
                on_path.discard(w)

        yield from extend(a)

    def is_collider(self, a: str, m: str, b: str) -> bool:
        """Whether ``m`` is a collider on the path segment ``a - m - b`` (``a -> m <- b``)."""
        return a in self._parents[m] and b in self._parents[m]

    def blocking_node(self, path: Path, zs: Iterable[str]) -> Optional[tuple[str, str]]:
        """Return the first node blocking ``path`` given ``zs`` and the reason, or ``None``.

        A path is blocked by ``zs`` if it contains a non-collider in ``zs``, or
        a collider that is not in ``zs`` and has no descendant in ``zs``.
        """
        zs = self._node_set(zs)
        for i in range(1, len(path) - 1):
            a, m, b = path[i - 1], path[i], path[i + 1]
            if self.is_collider(a, m, b):
                if m not in zs and not (self.descendants(m) & zs):
                    return m, "collider not conditioned on (no descendant in the set)"
            elif m in zs:
                return m, "non-collider in the conditioning set"
        return None

    def path_is_blocked(self, path: Path, zs: Iterable[str]) -> bool:
        return self.blocking_node(path, zs) is not None


def as_dag(graph: Any) -> DAG:
    """Coerce ``graph`` to a :class:`DAG`.

    Accepts a :class:`DAG`, a directed graph object exposing ``nodes`` and
    ``edges`` (e.g. ``networkx.DiGraph``), or an iterable of ``(parent, child)``
    edges. Use :meth:`DAG.from_parents` for a parent mapping.
    """
    if isinstance(graph, DAG):
        return graph
    if isinstance(graph, Mapping):
        raise GraphError("ambiguous mapping input; use DAG.from_parents({...}) or DAG(edges)")
    if hasattr(graph, "nodes") and hasattr(graph, "edges"):
        is_directed = getattr(graph, "is_directed", None)
        if callable(is_directed) and not is_directed():
            raise GraphError("graph must be directed")
        return DAG(list(graph.edges), list(graph.nodes))
    try:
        return DAG(graph)
    except TypeError:
        raise GraphError(f"cannot interpret {type(graph).__name__} as a DAG") from None


def validate_query(graph: Container[str], treatment: Any, outcome: Any) -> None:
    """Check that ``treatment`` and ``outcome`` are distinct nodes of ``graph``."""
    for role, v in (("treatment", treatment), ("outcome", outcome)):
        if not isinstance(v, str):
            raise InvalidQueryError(f"{role} must be a node name (str), got {v!r}")
        if v not in graph:
            raise InvalidQueryError(f"{role} {v!r} is not a node of the graph")
    if treatment == outcome:
        raise InvalidQueryError(f"treatment and outcome must differ, both are {treatment!r}")
