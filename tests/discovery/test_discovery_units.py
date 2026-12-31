"""Tests of the discovery package's DAGs and graph operations."""

from __future__ import annotations

import pytest

from discovery.criterion import GraphView
from discovery.dag import Dag


def test_dag_is_canonical_and_round_trips() -> None:
    dag = Dag.build(["Z", "Y", "T", "M"], [("T", "Y"), ("Z", "T")])
    assert dag.nodes == ("M", "T", "Y", "Z")
    assert dag.hiprof() == "T -> Y; Z -> T; M"
    again = Dag.from_json(
        **{"nodes": dag.nodes, "edges": dag.to_json()["edges"]}
    )
    assert again == dag


@pytest.mark.parametrize(
    ("nodes", "edges"),
    [
        ("TY", [("T", "Y"), ("Y", "T")]),
        ("TY", [("T", "T")]),
        ("TY", [("T", "X")]),
        (["T", "y"], []),
        (["T'", "Y"], []),
        ("TT", []),
        ("TY", [("T", "Y"), ("T", "Y")]),
    ],
)
def test_dag_rejects_invalid_graphs(nodes, edges) -> None:
    with pytest.raises(ValueError):
        Dag.build(nodes, edges)


def test_graph_view() -> None:
    g = GraphView(
        Dag.build("MTYZ", [("Z", "T"), ("Z", "Y"), ("T", "M"), ("M", "Y")])
    )
    assert g.parents("Y") == {"Z", "M"}
    assert g.children("Z") == {"T", "Y"}
    assert g.ancestors("M") == {"M", "T", "Z"}
    assert g.descendants("T") == {"T", "M", "Y"}
    assert g.directed_paths("T", "Y") == [("T", "M", "Y")]
    assert g.backdoor_paths("T", "Y") == [("T", "Z", "Y")]
    assert g.d_separated("T", "Y", {"Z", "M"})
    assert not g.d_separated("T", "Y", "Z")
    collider = GraphView(Dag.build("TYZ", [("T", "Z"), ("Y", "Z")]))
    assert collider.is_collider(("T", "Z", "Y"), 1)
    assert collider.d_separated("T", "Y")
