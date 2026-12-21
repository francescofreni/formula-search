import json

import pytest

from id_formulas.expressions import (
    Prob,
    Product,
    Sum,
    equivalent,
    formula_id,
    from_dict,
    normalize,
    render,
    simplify_fractions,
    sum_product_form,
    value_symbols,
)


def test_prob_validation():
    with pytest.raises(ValueError):
        Prob(set())
    with pytest.raises(ValueError):
        Prob({"A"}, {"A"})
    assert Prob("A", "B") == Prob({"A"}, {"B"})


def test_free_and_bound_variables():
    e = Sum({"Z"}, Product((Prob({"Y"}, {"T", "Z"}), Prob({"Z"}))))
    assert e.free_variables() == {"T", "Y"}
    assert e.bound_variables() == {"Z"}


def test_normalization_is_order_insensitive():
    a = Sum({"Z"}, Product((Prob({"Y"}, {"T", "Z"}), Prob({"Z"}))))
    b = Sum({"Z"}, Product((Prob({"Z"}), Prob({"Y"}, {"Z", "T"}))))
    assert a != b
    assert equivalent(a, b)
    assert formula_id(a) == formula_id(b)


def test_normalization_flattens_and_merges():
    nested = Sum({"A"}, Sum({"B"}, Product((Prob("A"), Product((Prob("B"), Prob("Y", {"A", "B"})))))))
    n = normalize(nested)
    assert isinstance(n, Sum) and n.over == {"A", "B"}
    assert isinstance(n.body, Product) and len(n.body.factors) == 3
    assert all(isinstance(f, Prob) for f in n.body.factors)
    assert normalize(n) == n  # idempotent


def test_normalization_does_not_merge_shadowing_sums():
    e = Sum({"A"}, Sum({"A"}, Prob("A")))
    assert isinstance(normalize(e).body, Sum)


def test_empty_sum_and_singleton_product_removed():
    assert normalize(Sum(set(), Product((Prob("Y", "T"),)))) == Prob("Y", "T")


def test_different_formulas_have_different_ids():
    assert formula_id(Prob("Y", "T")) != formula_id(Prob("Y"))
    assert formula_id(Prob({"A", "B"})) != formula_id(Product((Prob("A"), Prob("B"))))


def test_formula_id_is_stable_across_runs():
    # Pinned value: the id must not depend on hash seeds or insertion order.
    assert formula_id(Prob("Y", "T")) == "Fbe782e3597dc6c27"


def test_dict_round_trip_is_json_serializable():
    e = Sum({"M"}, Product((Prob("M", "T"), Prob("Y", "M"))))
    data = json.loads(json.dumps(e.to_dict()))
    assert from_dict(data) == e


def test_sum_product_form():
    e = Sum({"M"}, Product((Prob("M", "T"), Prob("Y", "M"))))
    over, factors = sum_product_form(e)
    assert over == {"M"} and set(factors) == {Prob("M", "T"), Prob("Y", "M")}
    with pytest.raises(ValueError):
        sum_product_form(Product((Prob("A"), Sum({"B"}, Prob("B")))))


def test_render_text_and_latex():
    e = Sum({"Z"}, Product((Prob({"Y"}, {"T", "Z"}), Prob({"Z"}))))
    order = ["T", "Z", "Y"]
    assert render(e, order=order) == "Σ_{z} P(z) P(y | t, z)"
    assert render(e, style="latex", order=order) == r"\sum_{z} P(z)\, P(y \mid t, z)"
    assert render(Product((Prob("A"), Sum({"B"}, Prob("B"))))) == "P(a) [Σ_{b} P(b)]"


def test_value_symbols():
    assert value_symbols(["T", "Y", "Z1"]) == {"T": "t", "Y": "y", "Z1": "z1"}
    # lower-casing would merge A and a, so keep names as they are
    assert value_symbols(["A", "a"]) == {"A": "A", "a": "a"}


def test_latex_symbols():
    assert render(Prob("Z1", "Age_grp"), style="latex") == r"P(z_{1} \mid \mathit{age\_grp})"


# ------------------------------------------------------------------ ratios, shadowing, simplify

import random  # noqa: E402

from id_formulas import DAG  # noqa: E402
from id_formulas.expressions import Ratio, simplify  # noqa: E402
from id_formulas.numeric import CausalBayesNet, evaluate  # noqa: E402


def test_ratio_node_round_trip_and_render():
    e = Ratio(Prob({"Y", "T"}), Prob("T"))
    assert e.free_variables() == {"T", "Y"}
    assert from_dict(json.loads(json.dumps(e.to_dict()))) == e
    assert render(e) == "P(t, y) / P(t)"
    assert render(e, style="latex", order=["T", "Y"]) == r"\frac{P(t, y)}{P(t)}"
    assert render(Product((Prob("A"), e)), order=["T", "Y"]) == "P(a) [P(t, y) / P(t)]"
    assert formula_id(e) != formula_id(Prob("Y", "T"))


def test_shadowing_sum_renders_with_prime():
    fd = Sum({"M"}, Product((Prob("M", "T"), Sum({"T"}, Product((Prob("Y", {"T", "M"}), Prob("T")))))))
    assert fd.free_variables() == {"T", "Y"}
    assert render(fd, order=["T", "M", "Y"]) == "Σ_{m} P(m | t) [Σ_{t'} P(t') P(y | t', m)]"
    assert render(fd, style="latex", order=["T", "M", "Y"]) == (
        r"\sum_{m} P(m \mid t)\, \left[\sum_{t'} P(t')\, P(y \mid t', m)\right]"
    )
    # a second level of shadowing gets a second prime
    assert render(Sum({"A"}, Product((Prob("A"), Sum({"A"}, Prob("A")))))) == "Σ_{a} P(a) [Σ_{a'} P(a')]"


@pytest.mark.parametrize(
    "before, after",
    [
        (Sum({"A"}, Prob({"A", "B"}, "C")), Prob("B", "C")),  # marginalization
        (Sum({"A"}, Product((Prob("A", "C"), Prob("B", "C")))), Prob("B", "C")),  # sums to one
        (Sum({"A", "B"}, Product((Prob("A"), Prob("B", "A"), Prob("Y", "A")))), Sum({"A"}, Product((Prob("A"), Prob("Y", "A"))))),
        (Ratio(Prob({"A", "B"}, "C"), Prob("B", "C")), Prob("A", {"B", "C"})),  # conditioning
        (Ratio(Product((Prob("A"), Prob("B", "A"))), Prob("A")), Prob("B", "A")),  # cancellation
        (Sum({"A"}, Product((Prob("C"), Prob("A"), Prob("Y", "A")))), Product((Prob("C"), Sum({"A"}, Product((Prob("A"), Prob("Y", "A"))))))),
    ],
)
def test_simplify_rules(before, after):
    assert simplify(before) == normalize(after)


def test_simplify_leaves_counting_sums_and_normal_form_alone():
    # Σ_b Σ_a P(a | b) is |B|, not 1: it must not be rewritten to a constant
    e = Sum({"B"}, Sum({"A"}, Prob("A", "B")))
    assert simplify(e) == normalize(e)
    g = Sum({"W"}, Product((Prob("W", "Y"), Prob("Y", "T"))))
    assert normalize(g) != simplify(g) == Prob("Y", "T")  # normalize never prunes


def _random_expression(rng, variables, depth=0):
    kind = rng.choice(["prob", "prob", "product", "sum", "ratio"] if depth < 3 else ["prob"])
    if kind == "prob":
        k = rng.randint(1, len(variables))
        chosen = rng.sample(variables, k)
        split = rng.randint(1, k)
        return Prob(set(chosen[:split]), set(chosen[split:]))
    if kind == "product":
        return Product(tuple(_random_expression(rng, variables, depth + 1) for _ in range(rng.randint(2, 3))))
    if kind == "sum":
        return Sum(set(rng.sample(variables, rng.randint(1, 2))), _random_expression(rng, variables, depth + 1))
    return Ratio(_random_expression(rng, variables, depth + 1), _random_expression(rng, variables, depth + 1))


@pytest.mark.parametrize("seed", range(60))
def test_simplify_preserves_value(seed):
    rng = random.Random(seed)
    variables = ["A", "B", "C", "D"]
    g = DAG([("A", "B"), ("A", "C"), ("B", "D"), ("C", "D")])
    joint = CausalBayesNet.random(g, 2, seed=seed).joint()
    e = _random_expression(rng, variables)
    s = simplify(e)
    assert s.free_variables() <= e.free_variables()
    for values in ({v: 0 for v in variables}, {v: 1 for v in variables}, {"A": 0, "B": 1, "C": 1, "D": 0}):
        assert evaluate(s, joint, values) == pytest.approx(evaluate(e, joint, values), rel=1e-9)


# ---------------------------------------------------------------------- fraction algebra


def test_simplify_fractions_cancels_nested_ratios():
    a, b = Prob({"A"}, {"B"}), Prob({"B"})
    assert simplify_fractions(Ratio(a, Ratio(a, b))) == b


def test_simplify_fractions_applies_conditioning_in_both_directions():
    joint = Prob({"A", "B"}, {"C"})
    assert simplify_fractions(Ratio(joint, Prob({"B"}, {"C"}))) == Prob({"A"}, {"B", "C"})
    assert simplify_fractions(Ratio(joint, Prob({"A"}, {"B", "C"}))) == Prob({"B"}, {"C"})


def test_simplify_fractions_moves_constant_denominators_out_of_sums():
    expr = Sum({"Y"}, Ratio(Prob({"T", "Z", "Y"}), Prob({"T"}, {"Z"})))
    assert simplify_fractions(expr) == Prob({"Z"})


def test_simplify_fractions_keeps_denominators_that_depend_on_the_summed_variable():
    expr = Sum({"T"}, Ratio(Prob({"T", "M", "Y"}), Prob({"M"}, {"T"})))
    assert simplify_fractions(expr) == normalize(expr)
