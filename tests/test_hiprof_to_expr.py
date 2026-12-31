import pytest
from id_formulas import expressions as ex

from formula_search.hiprof_to_expr import to_expr


def test_adjustment():
    expr = to_expr("sum_{Z} { p(Z) p(Y | X, Z) }")
    assert expr == ex.Sum(
        {"Z"}, ex.Product((ex.Prob({"Z"}), ex.Prob({"Y"}, {"X", "Z"})))
    )


def test_flat_frontdoor_preserves_free_treatment():
    expr = to_expr("sum_{M, X'} { p(M | X) p(X') p(Y | M, X') }")
    nested = to_expr("sum_{M} { p(M | X) sum_{X'} { p(X') p(Y | M, X') } }")
    assert expr == nested
    assert expr.free_variables() == {"X", "Y"}
    assert expr.bound_variables() == {"X", "M"}


def test_treatment_copy_preserves_shape_without_fixed_treatment():
    flat = to_expr("sum_{A, T'} { p(A) p(T' | A) p(Y | T') }")
    nested = to_expr("sum_{A} { p(A) sum_{T'} { p(T' | A) p(Y | T') } }")
    assert flat.canonical_key() == nested.canonical_key()


def test_joint_copies_stay_in_one_sum():
    expr = to_expr("sum_{A', B'} { p(A', B') p(Y | A', B') }")
    assert isinstance(expr, ex.Sum)
    assert expr.over == {"A", "B"}


def test_treatment_and_outcome_copies():
    flat = to_expr(
        "sum_{A', O, Y', I} { p(A', O) p(Y' | A) p(I | A', O, Y') p(Y | A, I) }"
    )
    nested = to_expr(
        "sum_{O, I} { p(Y | A, I) sum_{Y'} { p(Y' | A) "
        "sum_{A'} { p(A', O) p(I | A', O, Y') } } }"
    )
    assert flat.canonical_key() == nested.canonical_key()


def test_internal_conditional_division():
    body = ex.Prob({"X", "Y"}, {"Z"})
    assert to_expr("icd_{X | Z} { p(X, Y | Z) }") == ex.Ratio(
        body, ex.Sum({"Y"}, body)
    )
    assert to_expr("icd_{X | Z, Y} { p(X, Y | Z) }") == ex.Ratio(
        body, ex.Ratio(body, ex.Sum({"X"}, body))
    )


@pytest.mark.parametrize("formula", ["p(Y | do(X))", "p(Y | X')"])
def test_reject_nonobservational_or_unbound_copies(formula):
    with pytest.raises(ValueError):
        to_expr(formula)
