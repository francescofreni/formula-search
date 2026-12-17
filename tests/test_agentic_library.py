from dataclasses import replace
from itertools import combinations
from random import getstate
from unittest.mock import patch

import pytest
from causalforge import EnumerationLimitError
from hiprof import HPFalsifier

from distance_metric import (
    DistanceConfig,
    estimate_distance,
    estimate_pairwise_distances,
)
from formula_search.agentic.evaluation import check_distances
from formula_search.agentic.problem import parse_problem
from formula_search.baselines.library import library_formulas

GRAPH = "Z -> X; X -> M; M -> Y; Z -> Y"
TARGET = "p(Y | do(X))"


def test_full_library_on_paper_dag():
    graph, query = parse_problem(GRAPH, TARGET)
    frontdoor = "sum_{M} { p(M | X) sum_{X'} { p(X') p(Y | M, X') } }"
    other = "sum_{M, Z} { p(Z) p(M | X) p(Y | M, X, Z) }"
    report = check_distances(graph, query, [frontdoor, other, frontdoor])
    library = report["library_formulas"]
    assert len(library) == 4
    assert {p for r in library for p in r["procedures"]} == {
        "g_formula",
        "backdoor_adjustment",
        "complete_adjustment",
        "frontdoor_adjustment",
        "id_projection",
    }
    ids = {r["formula_id"] for r in library}
    first, second, repeated = report["library_distances"]
    assert first == repeated
    assert first["distances"].keys() == second["distances"].keys() == ids
    assert first["nearest_distance"] == 0
    assert set(first["nearest_formula_ids"]) == {
        r["formula_id"]
        for r in library
        if "g_formula" in r["procedures"] or r["formula"] == frontdoor
    }
    assert report["baseline_distances"][0]["distance"] == pytest.approx(2 / 3)
    assert second["nearest_distance"] == pytest.approx(0.25, abs=0.01)


def test_empty_run_preserves_library_without_scoring():
    graph, query = parse_problem(GRAPH, TARGET)
    report = check_distances(graph, query, [])
    assert len(report["library_formulas"]) == 4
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
    with patch("causalforge.identify", side_effect=EnumerationLimitError):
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
    assert len(scores) == 6
    for pair in combinations(formulas, 2):
        assert scores[pair] == pytest.approx(
            estimate_distance(replace(config, formulas=pair)).distance
        )
