from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from itertools import combinations
from random import getstate
from statistics import fmean
from unittest.mock import patch

import pytest
from hiprof import HPFalsifier
from hiprof.formula import parse_and_validate
from id_formulas import EnumerationLimitError, identify
from id_formulas.discovered import registered
from id_formulas.expressions import normalize

from discovery.loop.library import _records, procedure, using_library
from distance_metric import (
    DistanceConfig,
    estimate_distance,
    estimate_pairwise_distances,
)
from distance_metric.estimator import estimate_profiles, mean_pairwise
from formula_search.agentic.problem import parse_problem
from formula_search.baselines.library import (
    _kernel,
    library_formulas,
    load_library,
)
from formula_search.expression import render
from formula_search.pipeline import check_distances
from formula_search.problem import Problem

GRAPH = "Z -> X; X -> M; M -> Y; Z -> Y"
TARGET = "p(Y | do(X))"


def test_all_set_procedures_register_and_translate():
    before = registered()
    with using_library(None):
        records = list(_records(None))
        assert len(records) == len(set(registered()) - set(before)) == 66
        for record in records:
            proc = procedure(record)
            assert proc.sets and proc.id in registered()
            assert proc.expression is not None
            kernel = _kernel(normalize(proc.expression))
            parse_and_validate(render(kernel, reserved=frozenset({"T"})))
    assert registered() == before


def test_other_threads_only_see_permanent_procedures():
    graph = [("X", "Y")]
    expected = identify(graph, "X", "Y").metadata["procedures"]
    before = registered()
    with ThreadPoolExecutor(max_workers=2) as pool:
        with using_library(None):
            ids = pool.submit(registered)
            result = pool.submit(identify, graph, "X", "Y")
        assert ids.result() == before
        assert result.result().metadata["procedures"] == expected


def test_full_library_on_paper_dag():
    graph, query = parse_problem(GRAPH, TARGET)
    frontdoor = "sum_{M} { p(M | X) sum_{X'} { p(X') p(Y | M, X') } }"
    other = "sum_{M, Z} { p(Z) p(M | X) p(Y | M, X, Z) }"
    report = check_distances(
        graph,
        query,
        [frontdoor, other, frontdoor],
        library=load_library(graph, query, expanded=True),
    )
    library = report["library_formulas"]
    assert len(library) == 20
    procedures = {p for r in library for p in r["procedures"]}
    assert {p for p in procedures if not p.startswith("discovered_")} == {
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
    assert set(first["nearest_formula_ids"]) >= {
        r["formula_id"]
        for r in library
        if {"g_formula", "primal_fixability", "nested_fixing"}
        & set(r["procedures"])
        or r["formula"] == frontdoor
    }
    assert report["baseline_distances"][0]["distance"] == pytest.approx(2 / 3)
    assert second["nearest_distance"] == 0
    assert report["mean_pairwise_distance"] == pytest.approx(
        fmean(pair["distance"] for pair in report["pairwise_distances"])
    )
    assert any(
        "discovered_set_shape12" in r["procedures"]
        and r["formula_id"] in second["nearest_formula_ids"]
        for r in library
    )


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
    assert len(scores) == config.n_pairs
    profiles = estimate_profiles(config)
    assert mean_pairwise(list(profiles.values())) == pytest.approx(
        fmean(scores.values())
    )
    for pair in combinations(formulas, 2):
        assert scores[pair] == pytest.approx(
            estimate_distance(replace(config, formulas=pair)).distance
        )


def test_guo_nested_fixing_keeps_its_conditional_inputs():
    graph, query = parse_problem(
        "A -> Y; I1 -> A; O1 -> Y; W1 -> W2; W2 -> W4; W3 -> W4; W4 -> I1; W4 -> O1",
        "p(Y | do(A))",
    )
    library = library_formulas(graph, query, expanded=True)
    assert len(library) == 5162
    (nested,) = [r for r in library if "nested_fixing" in r.procedures]
    assert "icd_{A | I1, O1}" in nested.formula
    assert "icd_{O1 | W4'}" in nested.formula
    verifier = HPFalsifier(str(graph))
    assert all(verifier.check(str(query), r.formula) for r in library)


def test_fixing_matches_the_original_formula_off_graph():
    from id_formulas import DAG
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
