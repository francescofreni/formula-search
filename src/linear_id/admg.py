"""ADMGs over a few labeled nodes, and exhaustive validity tables.

A formula that reads only the margin over ``W`` is valid on a DAG ``G``
exactly when it is valid on the latent projection of ``G`` onto ``W`` (an
acyclic directed mixed graph), with the variables outside ``W`` treated as
latent. Over four nodes there are 543 * 2^6 = 34,752 labeled ADMGs, so the
validity domain of such a formula can be tabulated.

An ADMG is realized as a DAG with one latent parent per maximal
bidirected clique (:func:`linear_id.latent.clique_dag`). Validity is closed
under deleting edges (a model of the smaller graph is a model of the larger
one), so :func:`validity_table` visits graphs by increasing size and calls
the oracle only on graphs all of whose one-edge deletions are valid; every
other graph inherits invalidity from a deleted subgraph. A latent is first
given two states: invalidity then already holds for any larger latent,
since a latent with more states can leave the extra ones unused. Graphs
valid with two-state latents are checked again, when two states are not
known to decide validity, with enough latent states to decide it for
latents of any state space (:mod:`linear_id.states`).
"""

from __future__ import annotations

import itertools
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass

from id_formulas.admg import ADMG as Mixed
from id_formulas.expressions import Expr
from id_formulas.graph import DAG

from discovery.dag import Dag
from linear_id.api import is_valid
from linear_id.factored import p_degree
from linear_id.latent import latent_model
from linear_id.states import deciding_states, sufficient_states

Pair = tuple[str, str]


@dataclass(frozen=True)
class ADMG:
    """An acyclic directed mixed graph.

    :param nodes: The observed nodes.
    :param directed: Directed edges ``(parent, child)``.
    :param bidirected: Bidirected edges, each as a sorted pair.
    """

    nodes: tuple[str, ...]
    directed: frozenset[Pair]
    bidirected: frozenset[Pair]

    def edges(self) -> int:
        return len(self.directed) + len(self.bidirected)

    def deletions(self) -> Iterator[ADMG]:
        """Yield every graph with one edge fewer."""
        for edge in sorted(self.directed):
            yield ADMG(self.nodes, self.directed - {edge}, self.bidirected)
        for edge in sorted(self.bidirected):
            yield ADMG(self.nodes, self.directed, self.bidirected - {edge})

    def latent_dag(self) -> tuple[Dag, tuple[str, ...]]:
        """Return the DAG with one latent parent per bidirected edge."""
        latents = tuple(f"U{k}" for k in range(len(self.bidirected)))
        edges = list(self.directed)
        for latent, (a, b) in zip(
            latents, sorted(self.bidirected), strict=True
        ):
            edges += [(latent, a), (latent, b)]
        return Dag.build(list(self.nodes) + list(latents), edges), latents

    def library_dag(self) -> DAG:
        dag, _ = self.latent_dag()
        return DAG(dag.edges, dag.nodes)

    def mixed(self) -> Mixed:
        """The graph as an :class:`id_formulas.admg.ADMG`."""
        return Mixed(self.nodes, self.directed, self.bidirected)

    def descendant(self, a: str, b: str) -> bool:
        """Whether ``b`` is a proper descendant of ``a`` by directed edges."""
        found = {a}
        stack = [a]
        while stack:
            v = stack.pop()
            for p, c in self.directed:
                if p == v and c not in found:
                    found.add(c)
                    stack.append(c)
        return b in found and b != a

    def key(self) -> str:
        directed = ",".join(f"{p}>{c}" for p, c in sorted(self.directed))
        bidirected = ",".join(f"{a}-{b}" for a, b in sorted(self.bidirected))
        return f"{directed}|{bidirected}"

    @staticmethod
    def from_key(nodes: Sequence[str], key: str) -> ADMG:
        def edges(text: str, sep: str) -> frozenset[Pair]:
            pairs = set()
            for edge in text.split(","):
                if edge:
                    a, b = edge.split(sep)
                    pairs.add((a, b))
            return frozenset(pairs)

        directed, bidirected = key.split("|")
        return ADMG(tuple(nodes), edges(directed, ">"), edges(bidirected, "-"))


def _acyclic(nodes: Sequence[str], edges: set[Pair]) -> bool:
    remaining = set(nodes)
    while remaining:
        sources = [
            v
            for v in remaining
            if not any(c == v and p in remaining for p, c in edges)
        ]
        if not sources:
            return False
        remaining -= set(sources)
    return True


def dags(nodes: Sequence[str]) -> list[frozenset[Pair]]:
    """Return the edge sets of every labeled DAG over ``nodes``."""
    pairs = list(itertools.combinations(nodes, 2))
    out = []
    for states in itertools.product((0, 1, 2), repeat=len(pairs)):
        edges: set[Pair] = set()
        for (a, b), state in zip(pairs, states, strict=True):
            if state == 1:
                edges.add((a, b))
            elif state == 2:
                edges.add((b, a))
        if _acyclic(nodes, edges):
            out.append(frozenset(edges))
    return out


def admgs(nodes: Sequence[str]) -> list[ADMG]:
    """Return every labeled ADMG over ``nodes``, by increasing size."""
    pairs = list(itertools.combinations(sorted(nodes), 2))
    graphs = [
        ADMG(tuple(nodes), directed, frozenset(bidirected))
        for directed in dags(nodes)
        for size in range(len(pairs) + 1)
        for bidirected in itertools.combinations(pairs, size)
    ]
    graphs.sort(key=lambda g: (g.edges(), g.key()))
    return graphs


@dataclass(frozen=True)
class Entry:
    """Validity of a formula on one ADMG.

    :param valid: Whether the formula identifies the effect.
    :param checked: Whether the oracle was called (otherwise inherited).
    :param source: The deleted subgraph the invalidity is inherited from.
    :param witness: Free CPT values of the exact counterexample, in the
        parameter order of the clique DAG's model
        (:func:`linear_id.latent.latent_model` with ``latent_states``
        states), when checked and invalid; ``None`` when the formula is
        invalid because ID does not identify the effect.
    :param latent_states: Latent states used for the deciding check.
    """

    valid: bool
    checked: bool
    source: str | None
    witness: tuple[int, ...] | None
    latent_states: int


Oracle = Callable[[ADMG, int | None], tuple[bool, tuple[int, ...] | None]]


def latent_states(
    formula: Expr,
    graph: ADMG | Mixed,
    treatment: str,
    outcome: str,
    cards: Mapping[str, int] | None = None,
) -> int:
    """The latent states that decide the validity of ``formula`` on
    ``graph`` (:func:`linear_id.states.sufficient_states`), with ``cards``
    states for the observed variables (binary by default)."""
    mixed = graph if isinstance(graph, Mixed) else graph.mixed()
    degree = p_degree(formula, latent_model(mixed, cards))
    return sufficient_states(degree, mixed, treatment, outcome, cards)


def oracle_for(
    formula: Expr, treatment: str, outcome: str, y: int = 1, t: int = 1
) -> Oracle:
    """Return an oracle that checks ``formula`` on the clique DAG of an
    ADMG, with latents of the given number of states (``None``:
    :func:`latent_states`)."""

    def check(
        graph: ADMG, states: int | None
    ) -> tuple[bool, tuple[int, ...] | None]:
        verdict = is_valid(
            graph.mixed(),
            treatment,
            outcome,
            y,
            t,
            formula,
            latent_states=states,
            allow_small_latents=True,
        )
        return verdict.valid, verdict.witness

    return check


def check_graph(
    graph: ADMG,
    oracle: Oracle,
    formula: Expr,
    treatment: str = "T",
    outcome: str = "Y",
) -> Entry:
    """Check one graph using the same latent-state rules as the table."""
    valid, witness = oracle(graph, 2)
    states = 2
    if valid and graph.bidirected:
        if deciding_states(graph.mixed(), treatment, outcome) is None:
            # ID is complete: no formula identifies the effect.
            return Entry(False, True, None, None, states)
        needed = latent_states(formula, graph, treatment, outcome)
        if needed > 2:
            valid, witness = oracle(graph, needed)
            states = needed
    return Entry(valid, True, None, witness, states)


def validity_table(
    graphs: Sequence[ADMG],
    oracle: Oracle,
    formula: Expr,
    treatment: str = "T",
    outcome: str = "Y",
) -> dict[str, Entry]:
    """Tabulate the validity of ``formula`` on ``graphs``, which must be
    closed under deletion.

    ``graphs`` must list every graph after all of its one-edge deletions,
    as :func:`admgs` does.
    """
    table: dict[str, Entry] = {}
    for graph in graphs:
        key = graph.key()
        source = next(
            (
                sub.key()
                for sub in graph.deletions()
                if not table[sub.key()].valid
            ),
            None,
        )
        if source is not None:
            table[key] = Entry(False, False, source, None, 0)
            continue
        table[key] = check_graph(graph, oracle, formula, treatment, outcome)
    return table


def minimal_invalid(table: dict[str, Entry]) -> list[str]:
    """Keys of the invalid graphs whose one-edge deletions are all valid."""
    return sorted(k for k, e in table.items() if not e.valid and e.checked)
