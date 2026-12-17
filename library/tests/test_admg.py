"""ADMGs and latent projections."""

import random
from itertools import permutations

import pytest

from causalforge import ADMG, DAG, latent_projection, projection_by_paths
from causalforge.exceptions import CycleError, GraphError
from causalforge.numeric import random_dag


def test_confounder_projects_to_bidirected_edge():
    g = DAG([("Z", "T"), ("Z", "Y"), ("T", "Y")])
    p = latent_projection(g, {"T", "Y"})
    assert p.directed == (("T", "Y"),)
    assert p.bidirected == (("T", "Y"),)
    assert p.districts() == [frozenset({"T", "Y"})]


def test_chain_projects_to_directed_edge():
    p = latent_projection(DAG([("T", "M"), ("M", "Y")]), {"T", "Y"})
    assert p.directed == (("T", "Y"),) and p.bidirected == ()


def test_collider_leaves_no_edge():
    p = latent_projection(DAG([("A", "M"), ("B", "M")]), {"A", "B"})
    assert p.directed == () and p.bidirected == ()


def test_napkin_projection():
    g = DAG([("W", "Z"), ("Z", "X"), ("X", "Y"), ("U1", "W"), ("U1", "X"), ("U2", "W"), ("U2", "Y")])
    p = latent_projection(g, {"W", "Z", "X", "Y"})
    assert p.directed == (("W", "Z"), ("X", "Y"), ("Z", "X"))
    assert p.bidirected == (("W", "X"), ("W", "Y"))
    assert p.districts() == [frozenset({"W", "X", "Y"}), frozenset({"Z"})]


def test_latent_chain_with_sibling():
    # L1 -> L2 -> A, L1 -> B: A <-> B through a latent chain
    g = DAG([("L1", "L2"), ("L2", "A"), ("L1", "B")])
    assert latent_projection(g, {"A", "B"}).bidirected == (("A", "B"),)


@pytest.mark.parametrize("seed", range(60))
def test_projection_matches_path_definition(seed):
    rng = random.Random(seed)
    g = random_dag(rng.randint(3, 7), rng.choice([0.3, 0.5, 0.7]), seed=seed)
    observed = set(rng.sample(list(g.nodes), rng.randint(1, len(g.nodes))))
    assert latent_projection(g, observed) == projection_by_paths(g, observed)


def test_full_projection_is_the_dag():
    g = random_dag(5, 0.5, seed=3)
    assert latent_projection(g, g.nodes) == ADMG.from_dag(g)


def test_topological_orders_complete_and_capped():
    g = ADMG(["A", "B", "C", "D"], [("A", "C"), ("B", "C")], [("C", "D")])
    orders = list(g.topological_orders())
    brute = [o for o in permutations(g.nodes) if all(o.index(a) < o.index(b) for a, b in g.directed)]
    assert sorted(orders) == sorted(brute) and orders == sorted(orders)
    assert len(list(g.topological_orders(limit=3))) == 3
    assert next(g.topological_orders()) == g.topological_order


def test_remove_incoming_and_ancestors():
    g = ADMG(["A", "B", "C"], [("A", "B"), ("B", "C")], [("A", "C")])
    h = g.remove_incoming({"B"})
    assert h.directed == (("B", "C"),) and h.bidirected == (("A", "C"),)
    assert g.ancestral_closure({"C"}) == {"A", "B", "C"}
    assert h.ancestral_closure({"C"}) == {"B", "C"}


def test_invalid_admgs():
    with pytest.raises(CycleError):
        ADMG(["A", "B"], [("A", "B"), ("B", "A")])
    with pytest.raises(GraphError):
        ADMG(["A"], [], [("A", "A")])
    with pytest.raises(GraphError):
        latent_projection(DAG([("A", "B")]), {"Q"})
