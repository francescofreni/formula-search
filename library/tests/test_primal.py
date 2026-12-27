"""Primal fixability (Tian & Pearl, 2002; Bhattacharya, Nabi & Shpitser, 2022)."""

import pytest

from id_formulas import ADMG, analyze_primal, frontdoor_expression, markov_pillow, normalize, primal_fixable, render
from id_formulas.numeric import CausalBayesNet, evaluate
from id_formulas.primal_fixability import admissible_orders

FRONT_DOOR = ADMG(["T", "M", "Y"], [("T", "M"), ("M", "Y")], [("T", "Y")])
# Front-door with an observed confounder C of T and Y.
EXTENDED = ADMG(["C", "T", "M", "Y"], [("C", "T"), ("C", "Y"), ("T", "M"), ("M", "Y")], [("T", "Y")])


def test_front_door_is_the_primal_functional():
    a = analyze_primal(FRONT_DOOR, "T", "Y")
    (expr, d), = a.formulas
    assert d.passed and d.details["L"] == ["T", "Y"] and d.details["M"] == ["M"] and d.details["C"] == []
    assert normalize(expr) == normalize(frontdoor_expression("T", "Y", {"M"}))


def test_markov_pillows_follow_the_order():
    order = ("C", "T", "M", "Y")
    assert markov_pillow(EXTENDED, "T", order) == {"C"}
    assert markov_pillow(EXTENDED, "M", order) == {"T"}
    assert markov_pillow(EXTENDED, "Y", order) == {"C", "T", "M"}


def test_extended_front_door():
    a = analyze_primal(EXTENDED, "T", "Y")
    (expr, d), = a.formulas
    assert render(expr, order=["T", "C", "M", "Y"]) == (
        "Σ_{c, m} P(c) P(m | t) [Σ_{t'} P(t' | c) P(y | t', c, m)]"
    )


def test_not_primal_fixable():
    g = ADMG(["T", "M", "Y"], [("T", "M"), ("M", "Y")], [("T", "M")])
    assert not primal_fixable(g, "T")
    a = analyze_primal(g, "T", "Y")
    assert not a.applicable and a.formulas == []


def test_treatment_not_an_ancestor():
    a = analyze_primal(ADMG(["T", "Y"], [("Y", "T")]), "T", "Y")
    assert not a.applicable and a.formulas == []


def test_admissible_orders_put_treatment_after_its_non_descendants():
    g = ADMG(["A", "B", "T", "M", "Y"], [("A", "T"), ("T", "M"), ("M", "Y"), ("B", "Y")], [("T", "Y")])
    orders = admissible_orders(g, "T")
    assert orders and all(o.index("T") == 2 and o[-1] == "Y" for o in orders)


def test_numerically():
    dag, _ = EXTENDED.canonical_dag()
    model = CausalBayesNet.random(dag, 2, seed=2)
    joint = model.joint(observed=EXTENDED.nodes)
    (expr, _), = analyze_primal(EXTENDED, "T", "Y").formulas
    for t in (0, 1):
        for y, p in model.interventional("T", t, "Y").items():
            assert evaluate(expr, joint, {"T": t, "Y": y}) == pytest.approx(p, abs=1e-10)
