"""Identification by fixing in the nested Markov model (Richardson et al., 2023)."""

import random

import pytest

from id_formulas import ADMG, CADMG, analyze_fixing, fixing_sequences, reachable, render
from id_formulas.nested_fixing import canonical_sequence
from id_formulas.numeric import random_admg

BOW = ADMG(["T", "Y"], [("T", "Y")], [("T", "Y")])
FRONT_DOOR = ADMG(["T", "M", "Y"], [("T", "M"), ("M", "Y")], [("T", "Y")])
VERMA = ADMG(["A", "B", "C", "D"], [("A", "B"), ("B", "C"), ("C", "D")], [("A", "C"), ("B", "D")])


def test_fixability_and_fixing():
    g = CADMG.from_admg(FRONT_DOOR)
    assert g.fixable("M") and g.fixable("Y") and not g.fixable("T")
    h = g.fix("M")
    assert h.random == {"T", "Y"} and h.fixed == {"M"}
    assert ("T", "M") not in h.directed and ("M", "Y") in h.directed
    assert h.fixable("T")
    assert g.markov_blanket("Y") == {"T", "M"}


def test_front_door():
    a = analyze_fixing(FRONT_DOOR, "T", "Y")
    (expr, d), = a.formulas
    assert d.passed
    assert d.details["fixing_sequences"] == [["Y", "T"], ["M", "T"]]
    assert render(expr, order=["T", "M", "Y"]) == "Σ_{m} P(m | t) [Σ_{t'} P(t', m, y) / P(m | t')]"


def test_childless_vertices_are_marginalized():
    a = analyze_fixing(FRONT_DOOR, "T", "Y")
    steps = a.formulas[0][1].details["fixing_steps"][0]
    assert steps[0] == {"fixed": "Y", "rule": "marginalize (Proposition 20)"}


def test_bow_district_is_not_intrinsic():
    a = analyze_fixing(BOW, "T", "Y")
    assert a.formulas == [] and a.non_intrinsic == [["Y"]] and a.agrees_with_id


def test_verma_graph():
    a = analyze_fixing(VERMA, "A", "D")
    assert a.districts == [["B", "D"], ["C"]]
    assert len(a.formulas) == 1 and a.formulas[0][1].passed


@pytest.mark.parametrize("seed", range(30))
def test_greedy_reachability_matches_exhaustive_search(seed):
    rng = random.Random(seed)
    g = random_admg(rng.randint(3, 5), 0.5, 0.35, seed=seed)
    c = CADMG.from_admg(g)
    for d in g.districts():
        exhaustive = next(fixing_sequences(c, d), None) is not None
        assert reachable(c, d) == exhaustive
        seq = canonical_sequence(c, d, g.topological_order)
        assert (seq is not None) == exhaustive
        if seq is not None:
            assert seq in set(fixing_sequences(c, d))
