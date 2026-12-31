"""The extended candidate grammars of :func:`linear_id.dictionary.grammar_terms`."""

from __future__ import annotations

from id_formulas.admg import ADMG
from id_formulas.api import identify
from id_formulas.expressions import Expr, Prob, Product, Ratio, Sum

from discovery.dag import Dag
from linear_id.dictionary import factorization_terms, grammar_terms
from linear_id.model import DiscreteModel
from linear_id.oracle import is_valid

NODES = ["A", "B", "T", "Y"]
ALL = ("g0", "g1", "g2")


def _keys() -> dict[tuple[object, ...], str]:
    return {
        e.canonical_key(): name
        for name, e in grammar_terms(NODES, "T", "Y", 2, 3, ALL)
    }


def test_g0_is_the_factorization_family() -> None:
    tagged = grammar_terms(NODES, "T", "Y", 2, 3, ("g0",))
    found, _ = factorization_terms(NODES, "T", "Y", 2, 3)
    assert [e for _, e in tagged] == found
    assert {name for name, _ in tagged} == {"g0"}


def test_counts_over_four_variables() -> None:
    names = list(_keys().values())
    assert (names.count("g0"), names.count("g1"), names.count("g2")) == (
        50,
        274,
        566,
    )


def test_frontdoor_formulas_are_generated() -> None:
    keys = _keys()
    frontdoor = ADMG(["A", "T", "Y"], [("T", "A"), ("A", "Y")], [("T", "Y")])
    conditional = ADMG(
        NODES,
        [("B", "T"), ("B", "A"), ("B", "Y"), ("T", "A"), ("A", "Y")],
        [("T", "Y")],
    )
    for graph, procedure in (
        (frontdoor, "frontdoor_adjustment"),
        (conditional, "conditional_frontdoor"),
    ):
        records = identify(graph, "T", "Y", procedures=[procedure])
        assert records
        for record in records:
            assert keys.get(record.formula_ast.canonical_key()) == "g1"


def test_napkin_formula_is_generated_and_valid() -> None:
    q = Sum(
        {"A"},
        Product(
            (
                Prob({"A"}),
                Prob({"T"}, {"A", "B"}),
                Prob({"Y"}, {"A", "B", "T"}),
            )
        ),
    )
    napkin = Sum({"B"}, Product((Prob({"B"}), Ratio(q, Sum({"Y"}, q)))))
    assert _keys().get(napkin.canonical_key()) == "g2"
    # Directed part of the napkin graph: the formula is valid there.
    dag = Dag.build(NODES, [("A", "B"), ("B", "T"), ("T", "Y")])
    assert is_valid(DiscreteModel(dag), "T", "Y", 1, 1, napkin).valid


def test_copy_never_mixes_with_fixed_treatment() -> None:
    for name, expr in grammar_terms(NODES, "T", "Y", 2, 3, ("g1",)):
        assert name == "g1"
        _check_shadow(expr, inside=False)


def _check_shadow(expr: Expr, inside: bool) -> None:
    """Inside the copy's sum every factor reading ``T`` reads the copy; a
    factor outside it reads the fixed ``t``. Both are fine, but no sum
    over ``T`` may be nested in another."""
    if isinstance(expr, Sum):
        if "T" in expr.over:
            assert not inside
            inside = True
        _check_shadow(expr.body, inside)
    elif isinstance(expr, Product):
        for factor in expr.factors:
            _check_shadow(factor, inside)
