"""Graph operations on DAGs that graphical criteria are stated with."""

from __future__ import annotations

from collections.abc import Iterable, Iterator, Sequence

from .dag import Dag


class GraphView:
    """Read-only operations on a DAG.

    Sets of variables may be given as one name or an iterable of names.
    """

    def __init__(self, dag: Dag) -> None:
        self._dag = dag
        self._admg = dag.admg()

    @property
    def nodes(self) -> tuple[str, ...]:
        """The variables, sorted."""
        return self._dag.nodes

    @property
    def edges(self) -> tuple[tuple[str, str], ...]:
        """The edges, as sorted ``(parent, child)`` pairs."""
        return self._dag.edges

    def has_edge(self, parent: str, child: str) -> bool:
        """Return whether ``parent -> child`` is an edge."""
        return (parent, child) in self._admg.directed

    def parents(self, nodes: str | Iterable[str]) -> frozenset[str]:
        """Return the parents of ``nodes``, which may include some of them."""
        return self._admg.parents(_set(nodes))

    def children(self, nodes: str | Iterable[str]) -> frozenset[str]:
        """Return the children of ``nodes``, which may include some of them."""
        nodes = _set(nodes)
        return frozenset(c for p, c in self._dag.edges if p in nodes)

    def ancestors(self, nodes: str | Iterable[str]) -> frozenset[str]:
        """Return the ancestors of ``nodes``, each node included."""
        return self._admg.ancestors(_set(nodes))

    def descendants(self, nodes: str | Iterable[str]) -> frozenset[str]:
        """Return the descendants of ``nodes``, each node included."""
        found = _set(nodes)
        while more := self.children(found) - found:
            found |= more
        return found

    def d_separated(
        self,
        first: str | Iterable[str],
        second: str | Iterable[str],
        given: str | Iterable[str] = (),
    ) -> bool:
        """Return whether ``given`` d-separates ``first`` from ``second``.

        :raises ValueError: If the sets overlap.
        """
        return self._admg.d_separated(_set(first), _set(second), _set(given))

    def directed_paths(self, start: str, end: str) -> list[tuple[str, ...]]:
        """Return the directed paths from ``start`` to ``end``."""
        return [
            path
            for path in self._paths(start, end)
            if all(
                self.has_edge(a, b)
                for a, b in zip(path, path[1:], strict=False)
            )
        ]

    def paths(self, start: str, end: str) -> list[tuple[str, ...]]:
        """Return the paths from ``start`` to ``end``, ignoring directions.

        A path visits each node at most once.
        """
        return list(self._paths(start, end))

    def backdoor_paths(self, start: str, end: str) -> list[tuple[str, ...]]:
        """Return the paths from ``start`` to ``end`` with an edge into
        ``start``."""
        return [
            path
            for path in self._paths(start, end)
            if self.has_edge(path[1], path[0])
        ]

    def is_collider(self, path: Sequence[str], index: int) -> bool:
        """Return whether ``path[index]`` is a collider on ``path``."""
        if not 0 < index < len(path) - 1:
            return False
        node = path[index]
        return self.has_edge(path[index - 1], node) and self.has_edge(
            path[index + 1], node
        )

    def _paths(self, start: str, end: str) -> Iterator[tuple[str, ...]]:
        neighbours: dict[str, set[str]] = {n: set() for n in self.nodes}
        for parent, child in self._dag.edges:
            neighbours[parent].add(child)
            neighbours[child].add(parent)
        stack: list[tuple[str, ...]] = [(start,)]
        while stack:
            path = stack.pop()
            if path[-1] == end and len(path) > 1:
                yield path
                continue
            for node in sorted(neighbours[path[-1]], reverse=True):
                if node not in path:
                    stack.append((*path, node))


def _set(nodes: str | Iterable[str]) -> frozenset[str]:
    return frozenset({nodes}) if isinstance(nodes, str) else frozenset(nodes)
