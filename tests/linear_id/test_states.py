"""Latent states that decide validity, whatever the formula."""

from __future__ import annotations

import pytest
from id_formulas.admg import ADMG
from id_formulas.expressions import Prob

from experiments.linear_id_nontrivial.__main__ import small_graphs
from linear_id.api import is_valid
from linear_id.states import (
    deciding_states,
    intrinsic_sets,
    model_rank,
    nested_dimension,
    sufficient_states,
)

NODES = ["A", "B", "T", "Y"]
COMPLETE = [(a, b) for i, a in enumerate("ABTY") for b in "ABTY"[i + 1 :]]


def test_nested_dimension() -> None:
    assert nested_dimension(ADMG(NODES, COMPLETE, [])) == 15
    assert nested_dimension(ADMG(NODES, [], [])) == 4
    # One free entry per state but the reference one, given the parents.
    chain = ADMG("ATY", [("A", "T"), ("T", "Y")], [])
    assert nested_dimension(chain, {"A": 3, "T": 2, "Y": 4}) == 2 + 3 + 6
    pair = ADMG("TY", [], [("T", "Y")])
    assert intrinsic_sets(pair) == {
        frozenset("T"),
        frozenset("Y"),
        frozenset("TY"),
    }
    assert nested_dimension(pair, {"T": 3, "Y": 3}) == 2 + 2 + 4


def test_deciding_states() -> None:
    graphs = small_graphs(NODES)
    # T -> Y with A <-> B, A <-> T, A <-> Y.
    assert graphs[591].directed == (("T", "Y"),)
    assert deciding_states(graphs[591], "T", "Y") == 2
    three = graphs[33]
    n = nested_dimension(three)
    assert model_rank(three, "T", "Y", latent_states=2) < n
    assert model_rank(three, "T", "Y", latent_states=3) == n
    assert deciding_states(three, "T", "Y") == 3
    # A small degree still gives the smaller number.
    assert sufficient_states(1, three, "T", "Y") == 2
    assert sufficient_states(38, three, "T", "Y") == 3
    # The bow: not identified, so only the degree bound applies.
    bow = ADMG("TY", [("T", "Y")], [("T", "Y")])
    assert deciding_states(bow, "T", "Y") is None
    assert sufficient_states(4, bow, "T", "Y") == 5
    assert deciding_states(ADMG("TY", [("T", "Y")], []), "T", "Y") == 1


def test_one_latent_state_is_not_enough() -> None:
    # T <-> Y: P(y | t) is wrong, P(y) is right.
    pair = ADMG("TY", [], [("T", "Y")])
    assert deciding_states(pair, "T", "Y") == 2
    conditional = Prob(frozenset("Y"), frozenset("T"))
    assert not is_valid(pair, "T", "Y", 1, 1, conditional).valid
    assert is_valid(pair, "T", "Y", 1, 1, Prob(frozenset("Y"))).valid


@pytest.mark.parametrize("states", [2, 3, 4])
def test_rank_never_exceeds_the_dimension(states: int) -> None:
    for graph in small_graphs(NODES):
        rank = model_rank(graph, "T", "Y", latent_states=states)
        n = nested_dimension(graph)
        assert rank <= n
        if states > 2 or not graph.bidirected:
            assert rank == n
