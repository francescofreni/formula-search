from dataclasses import replace
from itertools import combinations
from random import getstate
from unittest.mock import patch

import pytest
from hiprof import HPFalsifier
from id_formulas import EnumerationLimitError

from distance_metric import (
    DistanceConfig,
    estimate_distance,
    estimate_pairwise_distances,
)
from formula_search.agentic.evaluation import check_distances
from formula_search.agentic.problem import parse_problem
from formula_search.baselines.library import library_formulas
from formula_search.problem import Problem

GRAPH = "Z -> X; X -> M; M -> Y; Z -> Y"
TARGET = "p(Y | do(X))"


def test_full_library_on_paper_dag():
    graph, query = parse_problem(GRAPH, TARGET)
    frontdoor = "sum_{M} { p(M | X) sum_{X'} { p(X') p(Y | M, X') } }"
    other = "sum_{M, Z} { p(Z) p(M | X) p(Y | M, X, Z) }"
    report = check_distances(graph, query, [frontdoor, other, frontdoor])
    library = report["library_formulas"]
    assert len(library) == 7
    assert {p for r in library for p in r["procedures"]} == {
        "g_formula",
        "backdoor_adjustment",
        "complete_adjustment",
        "frontdoor_adjustment",
        "id_projection",
        "primal_fixability",
        "tian_identify",
        "conditional_frontdoor",
        "nested_fixing",
    }
    ids = {r["formula_id"] for r in library}
    first, second, repeated = report["library_distances"]
    assert first == repeated
    assert first["distances"].keys() == second["distances"].keys() == ids
    assert first["nearest_distance"] == 0
    assert set(first["nearest_formula_ids"]) == {
        r["formula_id"]
        for r in library
        if {"g_formula", "primal_fixability", "nested_fixing"}
        & set(r["procedures"])
        or r["formula"] == frontdoor
    }
    assert report["baseline_distances"][0]["distance"] == pytest.approx(2 / 3)
    assert second["nearest_distance"] == pytest.approx(0.25, abs=0.01)


def test_empty_run_preserves_library_without_scoring():
    graph, query = parse_problem(GRAPH, TARGET)
    report = check_distances(graph, query, [])
    assert len(report["library_formulas"]) == 7
    assert not report["library_distances"]
    assert report["mean_pairwise_distance_with_library"] is None


def test_joint_query_keeps_id():
    graph, query = parse_problem(GRAPH, "p(Y, M | do(X))")
    report = check_distances(graph, query, [])
    assert report["baseline_formula"]
    assert report["library_status"] == "unsupported_query"


def test_enumeration_limit_preserves_proposals_and_id_scores():
    graph, query = parse_problem(GRAPH, TARGET)
    formula = "sum_{Z} { p(Z) p(Y | X, Z) }"
    with patch("id_formulas.identify", side_effect=EnumerationLimitError):
        report = check_distances(graph, query, [formula])
    assert report["library_status"] == "enumeration_limit"
    assert report["library_formulas"] == report["library_distances"] == []
    assert report["mean_pairwise_distance_with_library"] is None
    assert report["baseline_distances"] == [
        {"formula": formula, "distance": 0}
    ]


def test_isolated_node_preserved():
    graph, query = parse_problem("X -> Y; Z", TARGET)
    assert any("p(Z)" in r.formula for r in library_formulas(graph, query))


def test_projected_napkin_ratio_is_a_conditional_division():
    graph, query = parse_problem(
        "W -> Z; Z -> X; X -> Y; U1 -> W; U1 -> X; U2 -> W; U2 -> Y",
        TARGET,
    )
    library = library_formulas(graph, query)
    assert any("icd_{X | Z}" in r.formula for r in library)
    verifier = HPFalsifier(str(graph))
    assert all(verifier.check(TARGET, r.formula) for r in library)


def test_shared_chains_match_individual_scores_and_preserve_rng():
    graph, query = parse_problem(GRAPH, TARGET)
    formulas = tuple(r.formula for r in library_formulas(graph, query))
    config = DistanceConfig(
        graph=GRAPH, target=TARGET, formulas=formulas, epsilon=0.4
    )
    state = getstate()
    scores = estimate_pairwise_distances(config)
    assert state == getstate()
    assert len(scores) == 21
    for pair in combinations(formulas, 2):
        assert scores[pair] == pytest.approx(
            estimate_distance(replace(config, formulas=pair)).distance
        )


def test_guo_nested_fixing_keeps_its_conditional_inputs():
    graph, query = parse_problem(
        "A -> Y; I1 -> A; O1 -> Y; W1 -> W2; W2 -> W4; W3 -> W4; W4 -> I1; W4 -> O1",
        "p(Y | do(A))",
    )
    library = library_formulas(graph, query)
    assert len(library) == 121
    (nested,) = [r for r in library if "nested_fixing" in r.procedures]
    assert "icd_{A | I1, O1}" in nested.formula
    assert "icd_{O1 | W4'}" in nested.formula
    verifier = HPFalsifier(str(graph))
    assert all(verifier.check(str(query), r.formula) for r in library)


def test_fixing_matches_the_original_formula_off_graph():
    from id_formulas import DAG, identify
    from id_formulas.numeric import CausalBayesNet, evaluate

    from formula_search.hiprof_to_expr import to_expr

    graph, query = parse_problem(GRAPH, TARGET)
    (original,) = identify(
        DAG(graph.directed), "X", "Y", procedures=["nested_fixing"]
    )
    translated = next(
        r
        for r in library_formulas(graph, query)
        if r.formula_id == original.formula_id
    )
    # A complete DAG imposes no conditional independences that could hide
    # a translation error on the simpler graph.
    full = DAG(combinations("ZXMY", 2))
    joint = CausalBayesNet.random(full, seed=42).joint()
    for x in (0, 1):
        values = {"X": x, "Y": 1}
        expected = evaluate(original.formula_ast, joint, values)
        assert evaluate(
            to_expr(translated.formula), joint, values
        ) == pytest.approx(expected)


def test_direct_translation_can_avoid_a_cycle_in_the_fixing_steps():
    problem = Problem.parse(
        "A -> B; A -> X; B -> X; B -> Y; X -> Y; A <-> Y", TARGET
    )
    records = library_formulas(problem.graph, problem.query)
    assert len(records) == 4
    verifier = HPFalsifier(str(problem.graph))
    assert all(verifier.check(TARGET, r.formula) for r in records)
