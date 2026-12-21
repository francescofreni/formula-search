"""Directed acyclic graphs over observed variables.

Every graph the reasoning model proposes is a DAG whose nodes are all
observed. Variable names follow hiprof's grammar: capital letters with an
optional number, such as ``T``, ``Y`` or ``Z1``. A trailing prime is
reserved for the bound copies that formulas use, as in ``sum_{T'}``.
"""

from __future__ import annotations

import re
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass
from typing import Any

from formula_search.graph import ADMG

_NAME = re.compile(r"[A-Z]+(?:0|[1-9][0-9]*)?\Z")

Edge = tuple[str, str]


@dataclass(frozen=True)
class Dag:
    """A DAG, with its nodes and edges sorted.

    Build one with :meth:`build` or :meth:`from_json`, which check it.

    :param nodes: Variable names.
    :param edges: Directed edges, as ``(parent, child)`` pairs.
    """

    nodes: tuple[str, ...]
    edges: tuple[Edge, ...]

    @classmethod
    def build(cls, nodes: Iterable[str], edges: Iterable[Edge]) -> Dag:
        """Return the DAG with these nodes and edges.

        :raises ValueError: If a name is not a hiprof variable, a node or an
            edge repeats, an edge has an endpoint that is not a node or is a
            self-loop, or the edges form a directed cycle.
        """
        nodes = list(nodes)
        edges = [(edge[0], edge[1]) for edge in edges]
        for node in nodes:
            if not isinstance(node, str) or not _NAME.match(node):
                raise ValueError(
                    f"Invalid variable name {node!r}: use capital letters "
                    "with an optional number, such as Z1."
                )
        if len(set(nodes)) != len(nodes):
            raise ValueError("A variable is listed twice.")
        if len(set(edges)) != len(edges):
            raise ValueError("An edge is listed twice.")
        known = set(nodes)
        for edge in edges:
            if not set(edge) <= known:
                raise ValueError(f"Edge {edge} joins unknown variables.")
            if edge[0] == edge[1]:
                raise ValueError(f"Edge {edge} is a self-loop.")
        dag = cls(tuple(sorted(nodes)), tuple(sorted(edges)))
        if not dag.acyclic():
            raise ValueError("The edges form a directed cycle.")
        return dag

    @classmethod
    def from_json(
        cls, nodes: Sequence[str], edges: Sequence[Mapping[str, str]]
    ) -> Dag:
        """Return the DAG of a JSON proposal.

        :param nodes: Variable names.
        :param edges: Edges as ``{"parent": ..., "child": ...}`` objects.
        :raises ValueError: As :meth:`build`.
        """
        return cls.build(
            nodes, ((edge["parent"], edge["child"]) for edge in edges)
        )

    def to_json(self) -> dict[str, Any]:
        """Return the DAG as JSON, the inverse of :meth:`from_json`."""
        return {
            "variables": list(self.nodes),
            "edges": [
                {"parent": parent, "child": child}
                for parent, child in self.edges
            ],
        }

    def acyclic(self) -> bool:
        """Return whether the edges form no directed cycle."""
        indegree = {node: 0 for node in self.nodes}
        for _, child in self.edges:
            indegree[child] += 1
        pending = [node for node, count in indegree.items() if count == 0]
        placed = 0
        while pending:
            node = pending.pop()
            placed += 1
            for parent, child in self.edges:
                if parent == node:
                    indegree[child] -= 1
                    if indegree[child] == 0:
                        pending.append(child)
        return placed == len(self.nodes)

    def hiprof(self) -> str:
        """Write the DAG in hiprof's syntax, such as ``"T -> Y; Z"``.

        Isolated nodes are listed on their own, so they stay in the graph.
        The text is canonical: equal DAGs give equal text.
        """
        touched = {node for edge in self.edges for node in edge}
        parts = [f"{parent} -> {child}" for parent, child in self.edges]
        parts += [node for node in self.nodes if node not in touched]
        return "; ".join(parts)

    def admg(self) -> ADMG:
        """Return the DAG as an :class:`~formula_search.graph.ADMG`."""
        return ADMG(frozenset(self.nodes), frozenset(self.edges))

    def __str__(self) -> str:
        return self.hiprof()
