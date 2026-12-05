"""Numerical regression tests: every formula must reproduce the interventional
distribution of a strictly positive random causal Bayesian network.

Agreement here is a regression check on the generated formulas; the
identification argument itself is graphical.
"""

import random

import pytest

from causalforge import DAG, PositivityError, adjustment_expression, identify
from causalforge.numeric import CausalBayesNet, Distribution, evaluate, random_dag


def _assert_formulas_match(g, t, y, seed, sizes=2):
    model = CausalBayesNet.random(g, sizes, seed=seed)
    joint = model.joint()
    reg = identify(g, t, y)
    for t_val in model.domains[t]:
        truth = model.interventional(t, t_val, y)
        assert abs(sum(truth.values()) - 1) < 1e-12
        for rec in reg:
            for y_val, p in truth.items():
                assert rec.evaluate(joint, t_val, y_val) == pytest.approx(p, abs=1e-10), rec.formula_display
    return reg


@pytest.mark.parametrize(
    "edges",
    [
        [("Z", "T"), ("Z", "Y"), ("T", "Y")],
        [("T", "M"), ("M", "Y")],
        [("Y", "T")],
        [("A", "T"), ("A", "M"), ("B", "M"), ("B", "Y"), ("T", "Y")],
        [("Y", "W"), ("W", "T")],
    ],
)
def test_worked_examples(edges):
    _assert_formulas_match(DAG(edges), "T", "Y", seed=1, sizes=3)


@pytest.mark.parametrize("seed", range(40))
def test_random_graphs(seed):
    rng = random.Random(seed)
    g = random_dag(rng.randint(3, 6), rng.choice([0.3, 0.5, 0.7]), seed=seed)
    t, y = rng.sample(list(g.nodes), 2)
    sizes = {v: rng.choice([2, 3]) for v in g.nodes}
    _assert_formulas_match(g, t, y, seed, sizes)


def test_check_has_power_invalid_set_disagrees():
    # Adjusting for the collider M in the M-bias graph is not a back-door set
    # and does not give the causal effect, so the numerical check can fail.
    g = DAG([("A", "T"), ("A", "M"), ("B", "M"), ("B", "Y"), ("T", "Y")])
    model = CausalBayesNet.random(g, seed=3)
    joint = model.joint()
    wrong = adjustment_expression("T", "Y", {"M"})
    truth = model.interventional("T", 1, "Y")[1]
    assert abs(evaluate(wrong, joint, {"T": 1, "Y": 1}) - truth) > 1e-4


def test_distribution_and_positivity():
    d = Distribution(["A", "B"], {"A": (0, 1), "B": (0, 1)}, {(0, 0): 0.5, (0, 1): 0.5, (1, 0): 0.0, (1, 1): 0.0})
    assert d.prob({"A": 0}) == 1.0
    assert d.conditional({"B": 1}, {"A": 0}) == 0.5
    with pytest.raises(PositivityError):
        d.conditional({"B": 1}, {"A": 1})
    with pytest.raises(ValueError):
        Distribution(["A"], {"A": (0, 1)}, {(0,): 0.3, (1,): 0.3})


def test_evaluate_requires_free_values():
    reg = identify([("T", "Y")], "T", "Y")
    joint = CausalBayesNet.random(DAG([("T", "Y")]), seed=0).joint()
    with pytest.raises(ValueError):
        evaluate(reg[0].formula_ast, joint, {"T": 0})
