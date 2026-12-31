"""Conditional front-door adjustment (Xu et al., 2024)."""

import random

import pytest

from id_formulas import (
    ADMG,
    DAG,
    InvalidQueryError,
    analyze_conditional_frontdoor,
    conditional_frontdoor_conditions,
    conditional_frontdoor_conditions_by_paths,
    conditional_frontdoor_expression,
    enumerate_conditional_frontdoor_pairs,
    frontdoor_expression,
    identify,
    normalize,
    render,
)
from id_formulas.numeric import CausalBayesNet, evaluate, random_dag

# W confounds T and M, and T and Y share a hidden cause U.
CFD = DAG([("W", "T"), ("W", "M"), ("W", "Y"), ("T", "M"), ("M", "Y"), ("U", "T"), ("U", "Y")])
OBSERVED = ["W", "T", "M", "Y"]


def test_conditioning_set_makes_front_door_valid():
    pairs, _ = enumerate_conditional_frontdoor_pairs(CFD, "T", "Y", observed=OBSERVED)
    assert pairs == [(frozenset({"M"}), frozenset({"W"}))]
    conds = conditional_frontdoor_conditions(CFD, "T", "Y", {"M"}, set())
    assert conds["intercepts_all_directed_paths"] and not conds["W_blocks_backdoor_paths_treatment_to_M"]
    for ws in (set(), {"W"}):
        assert conditional_frontdoor_conditions_by_paths(CFD, "T", "Y", {"M"}, ws) == conditional_frontdoor_conditions(
            CFD, "T", "Y", {"M"}, ws
        )


def test_formula():
    expr = conditional_frontdoor_expression("T", "Y", {"M"}, {"W"})
    assert render(expr, order=["T", "W", "M", "Y"]) == "Σ_{w, m} P(w) P(m | t, w) [Σ_{t'} P(t' | w) P(y | t', w, m)]"
    assert normalize(conditional_frontdoor_expression("T", "Y", {"M"}, ())) == normalize(
        frontdoor_expression("T", "Y", {"M"})
    )


def test_admg_input_and_numerical_check():
    g = ADMG(OBSERVED, [("W", "T"), ("W", "M"), ("W", "Y"), ("T", "M"), ("M", "Y")], [("T", "Y")])
    reg = identify(g, "T", "Y", procedures=["frontdoor_adjustment", "conditional_frontdoor"])
    (rec,) = reg
    assert rec.procedures == ["conditional_frontdoor"] and rec.derivations[0].passed
    model = CausalBayesNet.random(CFD, 2, seed=4)
    joint = model.joint(observed=OBSERVED)
    for t in (0, 1):
        for y, p in model.interventional("T", t, "Y").items():
            assert evaluate(rec.formula_ast, joint, {"T": t, "Y": y}) == pytest.approx(p, abs=1e-10)


def test_conditioning_set_excludes_descendants_of_treatment():
    for seed in range(20):
        g = random_dag(5, 0.5, seed=seed)
        t, y = g.nodes[0], g.nodes[-1]
        pairs, _ = enumerate_conditional_frontdoor_pairs(g, t, y)
        assert all(not (w & g.descendants(t)) for _, w in pairs)


def test_candidates_must_be_disjoint_and_non_empty():
    with pytest.raises(InvalidQueryError):
        conditional_frontdoor_conditions(CFD, "T", "Y", set(), {"W"})
    with pytest.raises(InvalidQueryError):
        conditional_frontdoor_conditions(CFD, "T", "Y", {"M"}, {"M"})


@pytest.mark.parametrize("seed", range(25))
def test_graphical_and_path_conditions_agree(seed):
    rng = random.Random(seed)
    g = random_dag(rng.randint(3, 6), rng.choice([0.3, 0.5, 0.7]), seed=seed)
    t, y = rng.sample(list(g.nodes), 2)
    a = analyze_conditional_frontdoor(g, t, y)
    assert all(d.passed for _, d in a.formulas)
