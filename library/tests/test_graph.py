import itertools
import random

import pytest

from causalforge import DAG, CycleError, GraphError, as_dag
from causalforge.numeric import random_dag


def test_basic_structure():
    g = DAG([("Z", "T"), ("Z", "Y"), ("T", "Y")])
    assert g.nodes == ("T", "Y", "Z")
    assert g.parents("Y") == {"T", "Z"}
    assert g.children("Z") == {"T", "Y"}
    assert g.topological_order == ("Z", "T", "Y")
    assert g.descendants("Z") == {"T", "Y"}
    assert g.ancestors("Y") == {"T", "Z"}
    assert g.descendants("Y") == frozenset()


def test_isolated_nodes_and_from_parents():
    g = DAG.from_parents({"Y": ["T"], "T": [], "W": []})
    assert g.nodes == ("T", "W", "Y")
    assert g.edges == (("T", "Y"),)


def test_duplicate_edges_are_merged():
    assert DAG([("A", "B"), ("A", "B")]).edges == (("A", "B"),)


@pytest.mark.parametrize(
    "edges",
    [
        [("A", "B"), ("B", "A")],
        [("A", "B"), ("B", "C"), ("C", "A")],
        [("A", "A")],
        [("X", "A"), ("A", "B"), ("B", "C"), ("C", "A")],
    ],
)
def test_cycles_rejected(edges):
    with pytest.raises(CycleError) as info:
        DAG(edges)
    cycle = info.value.cycle
    assert cycle[0] == cycle[-1]
    edge_set = set(edges)
    assert all((a, b) in edge_set for a, b in zip(cycle, cycle[1:]))


@pytest.mark.parametrize(
    "edges, nodes",
    [
        ([("A", "B")], ["A"]),  # endpoint missing from explicit node list
        ([("A",)], None),  # malformed edge
        ([("A", 1)], None),  # non-string node
        ([("", "B")], None),  # empty name
        ("AB", None),  # a bare string is not an edge list
    ],
)
def test_malformed_graphs_rejected(edges, nodes):
    with pytest.raises(GraphError):
        DAG(edges, nodes)


def test_as_dag_accepts_networkx_like_objects():
    class FakeDiGraph:
        nodes = ["A", "B", "C"]
        edges = [("A", "B")]

        def is_directed(self):
            return True

    g = as_dag(FakeDiGraph())
    assert g.nodes == ("A", "B", "C")

    class FakeGraph(FakeDiGraph):
        def is_directed(self):
            return False

    with pytest.raises(GraphError):
        as_dag(FakeGraph())
    with pytest.raises(GraphError):
        as_dag({"A": ["B"]})


def test_remove_outgoing_edges():
    g = DAG([("Z", "T"), ("Z", "Y"), ("T", "Y")])
    h = g.remove_outgoing_edges("T")
    assert h.edges == (("Z", "T"), ("Z", "Y"))
    assert h.nodes == g.nodes


def test_d_separation_textbook_cases():
    chain = DAG([("A", "B"), ("B", "C")])
    assert not chain.d_separated("A", "C")
    assert chain.d_separated("A", "C", "B")

    fork = DAG([("B", "A"), ("B", "C")])
    assert not fork.d_separated("A", "C")
    assert fork.d_separated("A", "C", "B")

    collider = DAG([("A", "B"), ("C", "B"), ("B", "D")])
    assert collider.d_separated("A", "C")
    assert not collider.d_separated("A", "C", "B")
    assert not collider.d_separated("A", "C", "D")  # descendant of a collider opens it


def test_d_separation_requires_disjoint_sets():
    g = DAG([("A", "B")])
    with pytest.raises(GraphError):
        g.d_separated("A", "A")
    with pytest.raises(GraphError):
        g.d_separated("A", "B", "A")


def _path_d_separated(g, xs, ys, zs):
    return all(g.path_is_blocked(p, zs) for x in xs for y in ys for p in g.simple_paths(x, y))


def test_d_separation_agrees_with_path_definition_on_random_graphs():
    rng = random.Random(0)
    checked = 0
    for seed in range(60):
        g = random_dag(rng.randint(3, 7), rng.choice([0.3, 0.5, 0.7]), seed=seed)
        nodes = list(g.nodes)
        for _ in range(15):
            rng.shuffle(nodes)
            x, y, *rest = nodes
            zs = [v for v in rest if rng.random() < 0.4]
            assert g.d_separated({x}, {y}, zs) == _path_d_separated(g, [x], [y], zs)
            checked += 1
    assert checked == 900


def test_simple_paths_enumeration():
    g = DAG([("A", "B"), ("B", "C"), ("A", "C")])
    assert sorted(g.simple_paths("A", "C")) == [("A", "B", "C"), ("A", "C")]
    assert list(g.simple_paths("A", "C", first_steps={"B"})) == [("A", "B", "C")]


def test_blocking_node_reports_reason():
    g = DAG([("A", "M"), ("B", "M")])
    assert g.blocking_node(("A", "M", "B"), set())[0] == "M"
    assert g.blocking_node(("A", "M", "B"), {"M"}) is None
    chain = DAG([("A", "M"), ("M", "B")])
    assert chain.blocking_node(("A", "M", "B"), {"M"}) == ("M", "non-collider in the conditioning set")


def test_equality_and_hash():
    a = DAG([("A", "B"), ("B", "C")])
    b = DAG([("B", "C"), ("A", "B")])
    assert a == b and hash(a) == hash(b)
    assert len({a, b}) == 1
    assert list(itertools.islice(a, 2)) == ["A", "B"]
