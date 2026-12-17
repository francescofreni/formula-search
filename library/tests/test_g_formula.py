from causalforge import DAG, Prob, Product, Sum, derive_g_formula, g_formula_expression, normalize
from causalforge.expressions import sum_product_form
from causalforge.numeric import random_dag


def test_confounder_example():
    g = DAG([("Z", "T"), ("Z", "Y"), ("T", "Y")])
    expr = g_formula_expression(g, "T", "Y")
    assert normalize(expr) == normalize(Sum({"Z"}, Product((Prob("Z"), Prob("Y", {"T", "Z"})))))


def test_mediator_example():
    g = DAG([("T", "M"), ("M", "Y")])
    expr = g_formula_expression(g, "T", "Y")
    assert normalize(expr) == normalize(Sum({"M"}, Product((Prob("M", "T"), Prob("Y", "M")))))


def test_reverse_edge_example():
    assert g_formula_expression(DAG([("Y", "T")]), "T", "Y") == Prob("Y")


def test_literal_truncated_factorization_keeps_all_variables():
    # Variables that are not ancestors of Y still get factors and are summed out.
    g = DAG([("T", "Y"), ("Y", "W"), ("T", "W")], nodes=["T", "Y", "W", "I"])
    over, factors = sum_product_form(g_formula_expression(g, "T", "Y"))
    assert over == {"W", "I"}
    assert set(factors) == {Prob("Y", "T"), Prob("W", {"T", "Y"}), Prob("I")}


def test_derivation_details_and_checks():
    g = DAG([("Z", "T"), ("Z", "Y"), ("T", "Y"), ("T", "M"), ("M", "Y")])
    _, d = derive_g_formula(g, "T", "Y")
    assert d.procedure == "g_formula"
    assert d.details["removed_factor"] == {"target": ["T"], "given": ["Z"]}
    assert d.details["fixed_assignments"] == {"T": "t", "Y": "y"}
    assert d.details["summed_variables"] == ["M", "Z"]
    assert {f["target"][0]: f["given"] for f in d.details["factors"]} == {"Z": [], "M": ["T"], "Y": ["M", "T", "Z"]}
    assert d.checks and d.passed


def test_checks_pass_on_random_graphs():
    for seed in range(40):
        g = random_dag(6, 0.5, seed=seed)
        _, d = derive_g_formula(g, "V1", "V4")
        assert d.passed, d.failed_checks
        _, d = derive_g_formula(g, "V4", "V1")
        assert d.passed, d.failed_checks


def test_validation_can_be_skipped():
    _, d = derive_g_formula(DAG([("T", "Y")]), "T", "Y", validate=False)
    assert d.checks == {} and not d.validated
