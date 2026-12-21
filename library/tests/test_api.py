"""Integration tests for identify(): worked examples, input validation, provenance."""

import json

import pytest

from id_formulas import (
    DAG,
    HUANG_VALTORTA_2006,
    PEARL_1995,
    PERKOVIC_2018,
    PROCEDURE_RUNNERS,
    PROCEDURES,
    RICHARDSON_EVANS_ROBINS_SHPITSER_2023,
    ROBINS_1986,
    SHPITSER_PEARL_2006,
    SHPITSER_VANDERWEELE_ROBINS_2010,
    TIAN_PEARL_2003,
    VAN_DER_ZANDER_2019,
    CycleError,
    Derivation,
    FormulaRegistry,
    GraphError,
    InvalidQueryError,
    Prob,
    Query,
    identify,
)
from id_formulas.numeric import random_dag

CONFOUNDER = [("Z", "T"), ("Z", "Y"), ("T", "Y")]
MEDIATOR = [("T", "M"), ("M", "Y")]
REVERSE = [("Y", "T")]
# The two Phase 1 procedures; tests that pin exact outputs of those procedures select them.
PHASE1 = ("g_formula", "backdoor_adjustment")


# ------------------------------------------------------------------ worked examples (spec §7)


def test_confounder_g_formula_and_backdoor_merge():
    reg = identify(CONFOUNDER, "T", "Y", procedures=PHASE1)
    assert len(reg) == 1
    rec = reg[0]
    assert rec.formula_display == "Σ_{z} P(z) P(y | t, z)"
    assert rec.procedures == ["g_formula", "backdoor_adjustment"]
    assert [d.procedure for d in rec.derivations] == ["g_formula", "backdoor_adjustment"]
    assert rec.references == [ROBINS_1986, PEARL_1995]
    assert rec.adjustment_sets == [frozenset({"Z"})]
    assert reg.backdoor_sets == [frozenset({"Z"})]


def test_mediator_two_distinct_formulas():
    reg = identify(MEDIATOR, "T", "Y", procedures=PHASE1)
    assert [r.formula_display for r in reg] == ["Σ_{m} P(m | t) P(y | m)", "P(y | t)"]
    assert reg[0].procedures == ["g_formula"]
    assert reg[1].procedures == ["backdoor_adjustment"]
    assert reg[1].formula_ast == Prob("Y", "T")
    assert reg.backdoor_sets == [frozenset()]


def test_reverse_edge_only_g_formula():
    reg = identify(REVERSE, "T", "Y", procedures=PHASE1)
    assert len(reg) == 1
    assert reg[0].formula_display == "P(y)"
    assert reg[0].procedures == ["g_formula"]
    assert reg.backdoor_sets == []
    assert reg.by_procedure("backdoor_adjustment") == []


# ------------------------------------------------------------------ input validation


def test_rejects_cycles():
    with pytest.raises(CycleError):
        identify([("T", "Y"), ("Y", "T")], "T", "Y")


@pytest.mark.parametrize("t, y", [("T", "Q"), ("Q", "Y"), (None, "Y")])
def test_rejects_missing_nodes(t, y):
    with pytest.raises(InvalidQueryError):
        identify(CONFOUNDER, t, y)


def test_rejects_identical_treatment_and_outcome():
    with pytest.raises(InvalidQueryError):
        identify(CONFOUNDER, "T", "T")


def test_rejects_malformed_graph():
    with pytest.raises(GraphError):
        identify([("T",)], "T", "Y")


def test_disconnected_treatment_and_outcome():
    reg = identify(DAG([], nodes=["T", "Y"]), "T", "Y")
    # g-formula P(y) and back-door with Z = ∅, P(y | t), are different expressions
    assert [r.formula_display for r in reg] == ["P(y)", "P(y | t)"]


# ------------------------------------------------------------------ provenance and serialization


def test_every_record_has_matching_procedure_and_reference():
    expected_ref = {"g_formula": ROBINS_1986, "backdoor_adjustment": PEARL_1995}
    for seed in range(30):
        g = random_dag(6, 0.45, seed=seed)
        reg = identify(g, "V1", "V5", procedures=PHASE1)
        assert len(reg.by_procedure("g_formula")) == 1
        for rec in reg:
            assert rec.derivations
            assert rec.procedures == list(dict.fromkeys(d.procedure for d in rec.derivations))
            assert rec.references == [expected_ref[p] for p in rec.procedures]
            assert rec.validation["performed"] and rec.validation["passed"]
            assert rec.query.treatment == "V1" and rec.query.outcome == "V5"


def test_references_do_not_claim_priority_for_graph_specific_formula():
    for ref in (ROBINS_1986, PEARL_1995):
        assert "not claimed to be the first publication" in ref.note
    assert ROBINS_1986.doi == "10.1016/0270-0255(86)90088-6"
    assert PEARL_1995.doi == "10.1093/biomet/82.4.669"


def test_record_fields_and_json_output():
    reg = identify(CONFOUNDER, "T", "Y", procedures=PHASE1)
    data = json.loads(reg.to_json())
    rec = data["formulas"][0]
    assert set(rec) >= {
        "formula_id",
        "formula_ast",
        "formula_display",
        "procedures",
        "derivations",
        "references",
        "query",
        "validation",
    }
    assert rec["query"]["treatment"] == "T"
    assert rec["query"]["graph"]["edges"] == [["T", "Y"], ["Z", "T"], ["Z", "Y"]]
    assert rec["formula_ast"]["type"] == "sum"
    assert {r["key"] for r in rec["references"]} == {"robins1986", "pearl1995"}
    assert data["metadata"]["backdoor"]["valid_backdoor_sets"] == [["Z"]]
    assert "not the complete set" in data["metadata"]["scope"]


def test_formula_ids_are_deterministic():
    a = identify(CONFOUNDER, "T", "Y")
    b = identify(list(reversed(CONFOUNDER)), "T", "Y")
    assert [r.formula_id for r in a] == [r.formula_id for r in b]


def test_registry_merges_and_lookup():
    q = Query(DAG(CONFOUNDER), "T", "Y")
    reg = FormulaRegistry(q)
    r1 = reg.add(Prob("Y", "T"), Derivation("backdoor_adjustment", {"adjustment_set": []}))
    r2 = reg.add(Prob({"Y"}, {"T"}), Derivation("backdoor_adjustment", {"adjustment_set": []}))
    assert r1 is r2 and len(reg) == 1 and len(r1.derivations) == 2
    assert reg[r1.formula_id] is r1 and r1.formula_id in reg
    assert r1.references == [PEARL_1995]  # not duplicated
    with pytest.raises(KeyError):
        reg.add(Prob("Y"), Derivation("front_door", {}))


def test_validation_flag():
    reg = identify(CONFOUNDER, "T", "Y", validate=False)
    assert reg[0].validation["performed"] is False
    assert "backdoor_paths" not in reg.metadata["backdoor"]


def test_summary_mentions_every_formula():
    reg = identify(MEDIATOR, "T", "Y")
    text = str(reg)
    assert "P(y | do(t))" in text
    assert all(r.formula_id in text for r in reg)


def test_target_display_uses_value_symbols():
    q = identify([("Age", "Smoking"), ("Smoking", "Cancer")], "Smoking", "Cancer").query
    assert q.target_display == "P(cancer | do(smoking))"
    assert q.target_latex == r"P(\mathit{cancer} \mid do(\mathit{smoking}))"


# ------------------------------------------------------------------ the full library (all procedures)


def test_default_runs_every_procedure_in_library_order():
    reg = identify(CONFOUNDER, "T", "Y")
    assert reg.metadata["procedures"] == list(PROCEDURE_RUNNERS)
    assert set(reg.metadata) >= {"backdoor", "complete_adjustment", "frontdoor", "id_projection"}
    # The primal fixability formula keeps the factor Σ_{t'} P(t' | z) = 1 as written.
    assert [r.formula_display for r in reg] == ["Σ_{z} P(z) P(y | t, z)", "Σ_{z} P(z) P(y | t, z) [Σ_{t'} P(t' | z)]"]
    assert reg[0].procedures == [
        "g_formula", "backdoor_adjustment", "complete_adjustment", "id_projection", "tian_identify", "nested_fixing"
    ]
    assert reg[0].references == [ROBINS_1986, PEARL_1995, SHPITSER_VANDERWEELE_ROBINS_2010, PERKOVIC_2018,
                                 VAN_DER_ZANDER_2019, SHPITSER_PEARL_2006, TIAN_PEARL_2003, HUANG_VALTORTA_2006,
                                 RICHARDSON_EVANS_ROBINS_SHPITSER_2023]
    assert reg[1].procedures == ["primal_fixability"]
    assert "not the complete set" in reg.metadata["scope"]


def test_procedure_selection_keeps_library_order_and_rejects_unknown():
    reg = identify(CONFOUNDER, "T", "Y", procedures=["backdoor_adjustment", "g_formula"])
    assert reg.metadata["procedures"] == ["g_formula", "backdoor_adjustment"]
    assert identify(CONFOUNDER, "T", "Y", procedures="g_formula").metadata["procedures"] == ["g_formula"]
    with pytest.raises(ValueError):
        identify(CONFOUNDER, "T", "Y", procedures=["front_door"])


def test_observed_front_door_example_merges_across_procedures():
    # U is observed, so U is a back-door set and M a front-door set.
    reg = identify([("U", "T"), ("U", "Y"), ("T", "M"), ("M", "Y")], "T", "Y")
    by_display = {r.formula_display: r for r in reg}
    adj = by_display["Σ_{u} P(u) P(y | t, u)"]
    assert adj.procedures == ["backdoor_adjustment", "complete_adjustment", "id_projection"]
    assert adj.observed_sets == [frozenset({"T", "U", "Y"})]
    fd = by_display["Σ_{m} P(m | t) [Σ_{t'} P(t') P(y | t', m)]"]
    assert fd.procedures == ["frontdoor_adjustment", "id_projection", "conditional_frontdoor"]
    assert reg.frontdoor_sets == [frozenset({"M"})]
    assert reg.metadata["id_projection"]["non_identifiable"][0]["observed_set"] == ["T", "Y"]
    assert "frontdoor_adjustment(M={M})" in str(reg)


def test_every_record_references_match_its_procedures():
    for seed in range(15):
        g = random_dag(5, 0.5, seed=seed)
        reg = identify(g, "V1", "V4")
        for rec in reg:
            expected = list(dict.fromkeys(r for p in rec.procedures for r in PROCEDURES[p].references))
            assert rec.references == expected
            assert rec.validation["performed"] and rec.validation["passed"]


def test_new_references_carry_links():
    assert SHPITSER_PEARL_2006.url.startswith("https://")
    assert PERKOVIC_2018.url.startswith("https://www.jmlr.org/")
    assert "526–535" in SHPITSER_VANDERWEELE_ROBINS_2010.citation()
    assert PEARL_1995.citation().endswith("https://doi.org/10.1093/biomet/82.4.669")
