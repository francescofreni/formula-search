"""ID algorithm (Shpitser & Pearl, 2006) and the id_projection procedure."""

import random

import pytest

from causalforge import (
    ADMG,
    DAG,
    EnumerationLimitError,
    HedgeError,
    Ratio,
    analyze_id_projections,
    formula_id,
    frontdoor_expression,
    id_algorithm,
    identify,
    identify_effect,
    normalize,
    render,
)
from causalforge.expressions import Prob, Product, Sum
from causalforge.numeric import CausalBayesNet, evaluate, random_dag

BOW = ADMG(["T", "Y"], [("T", "Y")], [("T", "Y")])
FRONT_DOOR_ADMG = ADMG(["T", "M", "Y"], [("T", "M"), ("M", "Y")], [("T", "Y")])
NAPKIN_ADMG = ADMG(["W", "Z", "X", "Y"], [("W", "Z"), ("Z", "X"), ("X", "Y")], [("W", "X"), ("W", "Y")])
NAPKIN_DAG = DAG([("W", "Z"), ("Z", "X"), ("X", "Y"), ("U1", "W"), ("U1", "X"), ("U2", "W"), ("U2", "Y")])


def test_bow_graph_is_a_hedge():
    with pytest.raises(HedgeError) as err:
        id_algorithm({"Y"}, {"T"}, BOW, ["T", "Y"])
    assert err.value.f == {"T", "Y"} and err.value.f_prime == {"Y"}


def test_front_door_admg_gives_front_door_formula():
    expr, trace = id_algorithm({"Y"}, {"T"}, FRONT_DOOR_ADMG, ["T", "M", "Y"])
    assert normalize(expr) == normalize(frontdoor_expression("T", "Y", {"M"}))
    assert [step["line"] for step in trace][0] == 4
    assert 7 in [step["line"] for step in trace]


def test_napkin_needs_a_ratio_and_closure():
    result = identify_effect("X", "Y", NAPKIN_ADMG, ["W", "Z", "X", "Y"])
    assert result.closed_variables == ("Z",)
    assert isinstance(result.raw_expression, Ratio)
    assert result.expression.free_variables() == {"X", "Y"}
    assert render(result.raw_expression, order=["W", "Z", "X", "Y"]) == (
        "[Σ_{w} P(w) P(x | w, z) P(y | w, z, x)] / [Σ_{w} P(w) P(x | w, z)]"
    )


def test_napkin_numerically_for_every_value_of_the_closed_variable():
    model = CausalBayesNet.random(NAPKIN_DAG, 2, seed=11)
    joint = model.joint()
    raw = identify_effect("X", "Y", NAPKIN_ADMG, ["W", "Z", "X", "Y"]).raw_expression
    for x in (0, 1):
        for y, p in model.interventional("X", x, "Y").items():
            for z in (0, 1):  # the raw formula does not depend on z
                assert evaluate(raw, joint, {"X": x, "Y": y, "Z": z}) == pytest.approx(p, abs=1e-10)


def test_order_validation():
    with pytest.raises(ValueError):
        id_algorithm({"Y"}, {"T"}, FRONT_DOOR_ADMG, ["M", "T", "Y"])
    with pytest.raises(ValueError):
        id_algorithm({"Y"}, {"T"}, FRONT_DOOR_ADMG, ["T", "Y"])


def test_instrument_closure_merges_with_backdoor():
    # Z -> T -> Y: ID adds Z at line 3 and returns P(y | t, z); closing gives Σ_z P(z) P(y | t, z)
    reg = identify([("Z", "T"), ("T", "Y")], "T", "Y")
    rec = next(r for r in reg if "id_projection" in r.procedures and r.observed_sets == [frozenset("TYZ")])
    assert "backdoor_adjustment" in rec.procedures
    assert rec.derivations[-1].details["closed_variables"] == ["Z"]


def test_projection_of_observed_front_door_graph():
    reg = identify([("U", "T"), ("U", "Y"), ("T", "M"), ("M", "Y")], "T", "Y", procedures=["id_projection"])
    assert reg.observed_sets == [frozenset("MTY"), frozenset("TUY"), frozenset("MTUY")]
    meta = reg.metadata["id_projection"]
    assert meta["non_identifiable"] == [{"observed_set": ["T", "Y"], "hedge": {"F": ["T", "Y"], "F_prime": ["Y"]}}]
    fd = next(r for r in reg if r.observed_sets == [frozenset("MTY")])
    assert fd.formula_ast == normalize(frontdoor_expression("T", "Y", {"M"}))


def test_orders_can_give_distinct_formulas():
    # Projecting out U leaves the district {A, Y}; whether B precedes A changes line 6's P(a | ...).
    g = DAG([("T", "A"), ("A", "Y"), ("U", "A"), ("U", "Y"), ("B", "Y")])
    a = analyze_id_projections(g, "T", "Y")
    rendered = {
        render(e, order=["T", "A", "B", "Y"]): d.details["orders"]
        for e, d in a.formulas
        if d.details["observed_set"] == ["A", "B", "T", "Y"]
    }
    assert rendered == {
        "Σ_{a, b} P(a | t, b) P(b) P(y | t, a, b)": [["B", "T", "A", "Y"], ["T", "B", "A", "Y"]],
        "Σ_{a, b} P(a | t) P(b) P(y | t, a, b)": [["T", "A", "B", "Y"]],
    }
    model = CausalBayesNet.random(g, 2, seed=5)
    joint = model.joint()
    truth = model.interventional("T", 1, "Y")[1]
    for expr, _ in a.formulas:
        assert evaluate(expr, joint, {"T": 1, "Y": 1}) == pytest.approx(truth, abs=1e-10)


def test_order_cap_and_pool_guard():
    g = DAG([("A", "T"), ("B", "T"), ("C", "T"), ("A", "Y"), ("B", "Y"), ("C", "Y"), ("T", "Y")])
    full = analyze_id_projections(g, "T", "Y", max_orders=None)
    capped = analyze_id_projections(g, "T", "Y", max_orders=1)
    assert capped.runs < full.runs
    assert all(len(d.details["orders"]) == 1 for _, d in capped.formulas)
    with pytest.raises(EnumerationLimitError):
        analyze_id_projections(g, "T", "Y", max_projection_vars=2)


@pytest.mark.parametrize("seed", range(12))
def test_non_ancestors_of_outcome_do_not_change_formulas(seed):
    g = random_dag(5, 0.5, seed=300 + seed)
    t, y = g.nodes[1], g.nodes[3]
    restricted = analyze_id_projections(g, t, y)
    full = analyze_id_projections(g, t, y, ancestors_only=False)
    ids = lambda a: {formula_id(e) for e, _ in a.formulas}  # noqa: E731
    assert ids(restricted) == ids(full)


@pytest.mark.parametrize("seed", range(40))
def test_every_id_formula_matches_interventional(seed):
    rng = random.Random(seed)
    g = random_dag(rng.randint(3, 6), rng.choice([0.3, 0.5, 0.7]), seed=400 + seed)
    t, y = rng.sample(list(g.nodes), 2)
    sizes = {v: rng.choice([2, 3]) for v in g.nodes}
    model = CausalBayesNet.random(g, sizes, seed=seed)
    joint = model.joint()
    reg = identify(g, t, y, procedures=["id_projection"])
    assert len(reg) >= 1  # O = V is always identifiable in a fully observed DAG
    for rec in reg:
        for tv in model.domains[t]:
            for yv, p in model.interventional(t, tv, y).items():
                assert rec.evaluate(joint, tv, yv) == pytest.approx(p, abs=1e-10), rec.formula_display


def test_invalid_formula_control():
    # The bow graph's naive P(y | t) is not the effect: the numerical check has power here.
    g = DAG([("U", "T"), ("U", "Y"), ("T", "Y")])
    model = CausalBayesNet.random(g, seed=2)
    naive = Prob("Y", "T")
    truth = model.interventional("T", 1, "Y")[1]
    assert abs(evaluate(naive, model.joint(), {"T": 1, "Y": 1}) - truth) > 1e-4


def test_formulas_only_use_observed_variables_and_are_well_scoped():
    for _, d in analyze_id_projections(NAPKIN_DAG, "X", "Y").formulas:
        assert d.passed, d.failed_checks


def test_shadowed_sum_in_formula_ast():
    fd = frontdoor_expression("T", "Y", {"M"})
    assert isinstance(fd, Sum) and isinstance(fd.body, Product)
