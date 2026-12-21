"""The Identify algorithm of Tian & Pearl (2003), in the form of Huang & Valtorta (2006)."""

import pytest

from id_formulas import ADMG, IdentifyFailure, analyze_tian, identify_effect, normalize, render, tian_identify
from id_formulas.numeric import CausalBayesNet, evaluate

BOW = ADMG(["T", "Y"], [("T", "Y")], [("T", "Y")])
FRONT_DOOR = ADMG(["T", "M", "Y"], [("T", "M"), ("M", "Y")], [("T", "Y")])
NAPKIN = ADMG(["W", "Z", "X", "Y"], [("W", "Z"), ("Z", "X"), ("X", "Y")], [("W", "X"), ("W", "Y")])


def test_bow_fails_in_case_ii():
    with pytest.raises(IdentifyFailure) as err:
        tian_identify("T", "Y", BOW, ["T", "Y"])
    assert err.value.c == {"Y"} and err.value.t == {"T", "Y"}


def test_front_door():
    result = tian_identify("T", "Y", FRONT_DOOR, ["T", "M", "Y"])
    assert result.ancestral_set == {"M", "Y"}
    assert render(result.expression, order=["T", "M", "Y"]) == "Σ_{m} P(m | t) [Σ_{t'} P(t') P(y | t', m)]"
    assert [step.get("case") for step in result.trace if "case" in step] == ["i", "i"]


def test_napkin_uses_case_iii_and_matches_id():
    order = ["W", "Z", "X", "Y"]
    result = tian_identify("X", "Y", NAPKIN, order)
    assert "iii" in [step.get("case") for step in result.trace]
    assert normalize(result.expression) == normalize(identify_effect("X", "Y", NAPKIN, order).expression)


def test_analysis_records_failure_and_agreement_with_id():
    a = analyze_tian(BOW, "T", "Y")
    assert a.formulas == [] and a.non_identifiable == {"C": ["Y"], "T": ["T", "Y"], "agrees_with_id": True}
    a = analyze_tian(NAPKIN, "X", "Y")
    assert len(a.formulas) == 1 and a.formulas[0][1].passed


def test_orders_must_be_topological():
    with pytest.raises(ValueError):
        tian_identify("T", "Y", FRONT_DOOR, ["M", "T", "Y"])


def test_numerically():
    dag, _ = NAPKIN.canonical_dag()
    model = CausalBayesNet.random(dag, 2, seed=5)
    joint = model.joint(observed=NAPKIN.nodes)
    for order in NAPKIN.topological_orders():
        expr = tian_identify("X", "Y", NAPKIN, order).expression
        for x in (0, 1):
            for y, p in model.interventional("X", x, "Y").items():
                assert evaluate(expr, joint, {"X": x, "Y": y}) == pytest.approx(p, abs=1e-10)
