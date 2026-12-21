"""Tests of ADMG enumeration and validity tables."""

from __future__ import annotations

from id_formulas.expressions import Prob, Product, Sum

from linear_id.admg import (
    ADMG,
    admgs,
    dags,
    minimal_invalid,
    oracle_for,
    validity_table,
)
from linear_id.factored import model_batch_at
from linear_id.latent import latent_model

NODES = ("T", "Y", "A")
MEDIATOR = Sum(
    frozenset({"A"}), Product((Prob({"A"}, {"T"}), Prob({"Y"}, {"A"})))
)


def test_counts() -> None:
    assert len(dags(("T", "Y", "A", "B"))) == 543
    assert len(admgs(("T", "Y", "A", "B"))) == 543 * 64
    assert len(admgs(NODES)) == 25 * 8


def test_key_round_trip_and_order() -> None:
    graphs = admgs(NODES)
    seen: set[str] = set()
    for graph in graphs:
        assert ADMG.from_key(NODES, graph.key()) == graph
        assert all(sub.key() in seen for sub in graph.deletions())
        seen.add(graph.key())


def test_latent_dag_has_one_parent_per_bidirected_edge() -> None:
    graph = ADMG.from_key(NODES, "A>Y,T>A|T-Y")
    dag, latents = graph.latent_dag()
    assert latents == ("U0",)
    assert set(dag.edges) == {("T", "A"), ("A", "Y"), ("U0", "T"), ("U0", "Y")}


def test_mediator_table() -> None:
    table = validity_table(
        admgs(NODES), oracle_for(MEDIATOR, "T", "Y"), MEDIATOR
    )
    assert table["A>Y,T>A|"].valid
    for key in ("A>Y,T>A|T-Y", "A>Y,T>A|A-T", "A>Y,T>A,T>Y|"):
        assert not table[key].valid
    # Validity is closed under deletion.
    for key, entry in table.items():
        if entry.valid:
            graph = ADMG.from_key(NODES, key)
            assert all(table[s.key()].valid for s in graph.deletions())
    # Each minimal invalid graph has a witness that replays exactly.
    for key in minimal_invalid(table):
        entry = table[key]
        graph = ADMG.from_key(NODES, key)
        model = latent_model(graph.mixed(), latent_states=entry.latent_states)
        assert entry.witness is not None
        point = model_batch_at(model, "T", "Y", 1, 1, [entry.witness], None)
        value, ok = point.points.evaluate(MEDIATOR, {"T": 1, "Y": 1})
        assert ok[0] and value[0] != point.theta[0]
