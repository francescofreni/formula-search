"""Front-door adjustment (Pearl, 1995)."""

from itertools import combinations

import pytest

from causalforge import (
    DAG,
    InvalidQueryError,
    analyze_frontdoor,
    eligible_mediators,
    enumerate_frontdoor_sets,
    frontdoor_conditions,
    frontdoor_conditions_by_paths,
    frontdoor_expression,
    identify,
    render,
    satisfies_frontdoor,
)
from causalforge.numeric import CausalBayesNet, evaluate, random_dag

FRONT_DOOR = DAG([("U", "T"), ("U", "Y"), ("T", "M"), ("M", "Y")])


def test_canonical_front_door_with_observed_confounder():
    assert eligible_mediators(FRONT_DOOR, "T", "Y") == ("M",)
    assert enumerate_frontdoor_sets(FRONT_DOOR, "T", "Y") == [frozenset({"M"})]
    a = analyze_frontdoor(FRONT_DOOR, "T", "Y")
    (expr, d), = a.formulas
    assert d.passed and d.details["frontdoor_set"] == ["M"]
    assert render(expr, order=["T", "M", "Y"]) == "Σ_{m} P(m | t) [Σ_{t'} P(t') P(y | t', m)]"
    assert expr.free_variables() == {"T", "Y"}


def test_direct_edge_rules_out_front_door():
    g = DAG([("U", "T"), ("U", "Y"), ("T", "M"), ("M", "Y"), ("T", "Y")])
    assert enumerate_frontdoor_sets(g, "T", "Y") == []
    assert not frontdoor_conditions(g, "T", "Y", {"M"})["intercepts_all_directed_paths"]


def test_confounded_mediator_rules_out_front_door():
    g = DAG([("U", "T"), ("U", "M"), ("T", "M"), ("M", "Y")])
    conds = frontdoor_conditions(g, "T", "Y", {"M"})
    assert not conds["no_unblocked_backdoor_path_treatment_to_M"]
    assert conds == frontdoor_conditions_by_paths(g, "T", "Y", {"M"})


def test_mediator_outcome_confounding_rules_out_front_door():
    g = DAG([("T", "M"), ("M", "Y"), ("W", "M"), ("W", "Y")])
    assert not frontdoor_conditions(g, "T", "Y", {"M"})["treatment_blocks_backdoor_paths_M_to_outcome"]
    assert enumerate_frontdoor_sets(g, "T", "Y") == [frozenset({"M", "W"})]


def test_two_parallel_mediators_need_both():
    g = DAG([("T", "M1"), ("T", "M2"), ("M1", "Y"), ("M2", "Y")])
    assert enumerate_frontdoor_sets(g, "T", "Y") == [frozenset({"M1", "M2"})]


def test_empty_set_rejected():
    with pytest.raises(InvalidQueryError):
        satisfies_frontdoor(FRONT_DOOR, "T", "Y", set())


@pytest.mark.parametrize("seed", range(60))
def test_d_separation_and_path_definitions_agree(seed):
    g = random_dag(3 + seed % 4, [0.3, 0.5, 0.7][seed % 3], seed=seed)
    nodes = list(g.nodes)
    t, y = nodes[0], nodes[-1]
    others = [v for v in nodes if v not in (t, y)]
    for k in range(1, len(others) + 1):
        for ms in combinations(others, k):
            assert frontdoor_conditions(g, t, y, ms) == frontdoor_conditions_by_paths(g, t, y, ms)
    found = enumerate_frontdoor_sets(g, t, y)
    brute = [
        frozenset(ms)
        for k in range(1, len(others) + 1)
        for ms in combinations(others, k)
        if all(frontdoor_conditions_by_paths(g, t, y, ms).values())
    ]
    assert sorted(map(sorted, found)) == sorted(map(sorted, brute))


@pytest.mark.parametrize("seed", range(40))
def test_every_frontdoor_formula_matches_interventional(seed):
    g = random_dag(4 + seed % 3, 0.5, seed=200 + seed)
    t, y = g.nodes[0], g.nodes[-1]
    model = CausalBayesNet.random(g, 2, seed=seed)
    joint = model.joint()
    reg = identify(g, t, y, procedures=["frontdoor_adjustment"])
    for rec in reg:
        for tv in (0, 1):
            for yv, p in model.interventional(t, tv, y).items():
                assert rec.evaluate(joint, tv, yv) == pytest.approx(p, abs=1e-10), rec.formula_display


def test_front_door_example_numerically_and_control():
    model = CausalBayesNet.random(FRONT_DOOR, 3, seed=4)
    joint = model.joint()
    good = frontdoor_expression("T", "Y", {"M"})
    for tv in range(3):
        for yv, p in model.interventional("T", tv, "Y").items():
            assert evaluate(good, joint, {"T": tv, "Y": yv}) == pytest.approx(p, abs=1e-10)
    # With a direct T -> Y edge the front-door formula is wrong.
    g = DAG([("U", "T"), ("U", "Y"), ("T", "M"), ("M", "Y"), ("T", "Y")])
    bad = CausalBayesNet.random(g, seed=4)
    truth = bad.interventional("T", 1, "Y")[1]
    assert abs(evaluate(good, bad.joint(), {"T": 1, "Y": 1}) - truth) > 1e-4
