"""Tests of the linear system representation of identification formulas."""

from __future__ import annotations

import math
import random

import pytest
from flint import fmpq, fmpz_mpoly
from id_formulas.graph import DAG
from id_formulas.numeric import CausalBayesNet

from discovery.dag import Dag
from linear_id import (
    DiscreteModel,
    IdentificationSpace,
    build_system,
    identification_formulas,
    identification_formulas_all,
)
from linear_id.model import evaluate
from linear_id.monomials import (
    coefficients,
    monomial_count,
    monomials,
    render_monomial,
)

DIRECT = Dag.build(["T", "Y"], [("T", "Y")])
BACKDOOR = Dag.build(["T", "Y", "Z"], [("Z", "T"), ("Z", "Y"), ("T", "Y")])
CHAIN = Dag.build(["M", "T", "Y"], [("T", "M"), ("M", "Y")])


def _vector(space: IdentificationSpace, poly: fmpz_mpoly) -> tuple[int, ...]:
    return coefficients(poly.to_dict(), space.system.basis)


def _contains(
    space: IdentificationSpace, numerator: fmpz_mpoly, denominator: fmpz_mpoly
) -> bool:
    return space.contains(
        _vector(space, numerator), _vector(space, denominator)
    )


def _observed(model: DiscreteModel, eta: list[fmpq]) -> list[fmpq]:
    """Return ``p_1, ..., p_{N-1}`` at the parameters ``eta``."""
    return [evaluate(poly, eta) for poly in model.joint[: model.size - 1]]


# -- Parameterization ------------------------------------------------------


def test_direct_parameterization_matches_paper_example() -> None:
    model = DiscreteModel(DIRECT)
    names = [parameter.name() for parameter in model.parameters]
    assert names == ["eta[T=1]", "eta[Y=1|T=0]", "eta[Y=1|T=1]"]
    e1, e2, e3 = model.ctx.gens()
    assert model.states == ((0, 0), (0, 1), (1, 0), (1, 1))
    assert model.joint == (
        (1 - e1) * (1 - e2),
        (1 - e1) * e2,
        e1 * (1 - e3),
        e1 * e3,
    )
    assert model.target("T", "Y", 1, 1) == e3
    assert model.target("T", "Y", 0, 1) == 1 - e3


def test_joint_sums_to_one() -> None:
    model = DiscreteModel(BACKDOOR, {"Z": 3})
    total = sum(model.joint, model.ctx.from_dict({}))
    assert total == model.ctx.from_dict({(0,) * len(model.parameters): 1})


@pytest.mark.parametrize(
    ("cards", "message"),
    [({"Q": 2}, "Unknown"), ({"T": 1}, "at least 2")],
)
def test_bad_cardinalities(cards: dict[str, int], message: str) -> None:
    with pytest.raises(ValueError, match=message):
        DiscreteModel(DIRECT, cards)


@pytest.mark.parametrize(
    ("treatment", "outcome", "y", "t", "k"),
    [
        ("T", "T", 1, 1, 1),
        ("T", "Q", 1, 1, 1),
        ("T", "Y", 2, 1, 1),
        ("T", "Y", 1, -1, 1),
        ("T", "Y", 1, 1, -1),
    ],
)
def test_bad_queries(
    treatment: str, outcome: str, y: int, t: int, k: int
) -> None:
    with pytest.raises(ValueError):
        build_system(DiscreteModel(DIRECT), treatment, outcome, y, t, k)


# -- Monomial basis --------------------------------------------------------


def test_monomial_basis() -> None:
    assert len(monomials(7, 3)) == monomial_count(7, 3) == 120
    assert monomials(2, 2) == ((), (0,), (1,), (0, 0), (0, 1), (1, 1))
    assert render_monomial((0, 0, 2), ["a", "b", "c"]) == "a^2*c"
    assert render_monomial((), ["a"]) == "1"


# -- Linear system ---------------------------------------------------------


def test_backdoor_system_size_matches_remark() -> None:
    system = build_system(DiscreteModel(BACKDOOR), "T", "Y", 1, 1, 3)
    assert system.dimension == math.comb(7 + 3, 3) == 120
    assert system.unknowns == 240
    assert system.M.ncols() == 240
    assert system.M.nrows() == len(system.rows)


def test_direct_k1_formula_is_conditional() -> None:
    space = identification_formulas(DIRECT, "T", "Y", k=1, y=1, t=1)
    model = space.system.model
    numerator = model.marginal({"T": 1, "Y": 1})
    denominator = model.marginal({"T": 1})
    assert _contains(space, numerator, denominator)
    assert space.admissible(_vector(space, denominator))
    assert len(space.formulas) == 1
    formula = space.formulas[0]
    assert formula.a == _vector(space, numerator)
    assert formula.b == _vector(space, denominator)


def test_backdoor_formula_in_kernel() -> None:
    """The paper's example: (a0 c0 b1 + a1 c1 b0) / (b0 b1)."""
    space = identification_formulas(BACKDOOR, "T", "Y", k=3, y=1, t=1)
    model = space.system.model
    a = [model.marginal({"Y": 1, "T": 1, "Z": z}) for z in (0, 1)]
    b = [model.marginal({"T": 1, "Z": z}) for z in (0, 1)]
    c = [model.marginal({"Z": z}) for z in (0, 1)]
    numerator = a[0] * c[0] * b[1] + a[1] * c[1] * b[0]
    denominator = b[0] * b[1]
    assert _contains(space, numerator, denominator)
    assert space.admissible(_vector(space, denominator))
    # The complete DAG has no equality constraints of degree <= 3, and the
    # back-door formula spans the whole kernel.
    assert space.vanishing_basis == ()
    assert len(space.kernel_basis) == 1
    formula = space.formulas[0]
    scaled = _vector(space, numerator)
    ratio = fmpq(scaled[next(i for i, v in enumerate(scaled) if v)])
    ratio /= formula.a[next(i for i, v in enumerate(formula.a) if v)]
    assert [fmpq(v) * ratio for v in formula.a] == [fmpq(v) for v in scaled]


def test_backdoor_unadjusted_conditional_is_not_valid() -> None:
    space = identification_formulas(BACKDOOR, "T", "Y", k=3, y=1, t=1)
    model = space.system.model
    numerator = model.marginal({"T": 1, "Y": 1})
    denominator = model.marginal({"T": 1})
    assert not _contains(space, numerator, denominator)


def test_backdoor_below_degree_three_has_no_formula() -> None:
    for k in (0, 1, 2):
        space = identification_formulas(BACKDOOR, "T", "Y", k=k, y=1, t=1)
        assert space.kernel_basis == ()
        assert space.formulas == ()


def test_chain_has_vanishing_polynomials() -> None:
    """T -> M -> Y implies T _||_ Y | M, a degree-2 constraint."""
    space = identification_formulas(CHAIN, "T", "Y", k=2, y=1, t=1)
    assert space.vanishing_basis
    width = space.system.dimension
    assert len(space.kernel_basis) == (
        2 * len(space.vanishing_basis) + len(space.formulas)
    )
    model = space.system.model
    rng = random.Random(0)
    for _ in range(3):
        p = _observed(model, model.random_parameters(rng))
        for vector in space.vanishing_basis:
            assert len(vector) == width
            value = sum(
                (
                    fmpq(coefficient) * math.prod(p[i] for i in monomial)
                    for coefficient, monomial in zip(
                        vector, space.system.basis, strict=True
                    )
                ),
                fmpq(0),
            )
            assert value == 0


# -- Every returned formula is valid ---------------------------------------

CASES = [
    (DIRECT, None, 1, 1, 1),
    (DIRECT, None, 2, 0, 1),
    (DIRECT, {"T": 3}, 1, 1, 2),
    (DIRECT, {"Y": 3}, 1, 2, 0),
    (BACKDOOR, None, 3, 1, 1),
    (BACKDOOR, None, 3, 0, 0),
    (CHAIN, None, 2, 1, 1),
]


@pytest.mark.parametrize(("dag", "cards", "k", "y", "t"), CASES)
def test_formulas_are_valid_exactly(
    dag: Dag, cards: dict[str, int] | None, k: int, y: int, t: int
) -> None:
    space = identification_formulas(dag, "T", "Y", k=k, y=y, t=t, cards=cards)
    assert space.formulas
    model = space.system.model
    theta = model.target("T", "Y", y, t)
    rng = random.Random(1)
    for _ in range(5):
        eta = model.random_parameters(rng)
        p = _observed(model, eta)
        for formula in space.formulas:
            assert space.admissible(formula.b)
            assert space.contains(formula.a, formula.b)
            assert formula.evaluate(p) == evaluate(theta, eta)


@pytest.mark.parametrize(("dag", "cards", "k", "y", "t"), CASES)
def test_formulas_match_library_numeric_model(
    dag: Dag, cards: dict[str, int] | None, k: int, y: int, t: int
) -> None:
    space = identification_formulas(dag, "T", "Y", k=k, y=y, t=t, cards=cards)
    model = space.system.model
    eta = model.random_parameters(random.Random(2))
    tables = model.cpt_values(eta)
    net = CausalBayesNet(
        DAG(dag.edges, dag.nodes),
        {node: range(model.cards[node]) for node in model.nodes},
        {
            node: {
                given: [float(value) for value in row]
                for given, row in table.items()
            }
            for node, table in tables.items()
        },
    )
    expected = net.interventional("T", t, "Y")[y]
    joint = net.joint()
    p = [
        fmpq(*float(joint.table[state]).as_integer_ratio())
        for state in model.states[:-1]
    ]
    for formula in space.formulas:
        value = formula.evaluate(p)
        assert value is not None
        assert float(value) == pytest.approx(expected, abs=1e-12)


def test_all_assignments() -> None:
    spaces = identification_formulas_all(DIRECT, "T", "Y", k=1)
    assert sorted(spaces) == [(0, 0), (0, 1), (1, 0), (1, 1)]
    for space in spaces.values():
        assert len(space.formulas) == 1


def test_render() -> None:
    space = identification_formulas(DIRECT, "T", "Y", k=1, y=1, t=1)
    assert str(space.formulas[0]) == (
        "(1 - p[T=0,Y=0] - p[T=0,Y=1] - p[T=1,Y=0]) / "
        "(1 - p[T=0,Y=0] - p[T=0,Y=1])"
    )
