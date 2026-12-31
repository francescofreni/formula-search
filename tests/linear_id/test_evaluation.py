"""Tests of point evaluation and the symmetry reduction."""

from __future__ import annotations

import math
import random

import pytest
from flint import fmpq, fmpq_mat, fmpz_mpoly

from discovery.dag import Dag
from linear_id import (
    DiscreteModel,
    EvaluationSpace,
    IdentificationSpace,
    homogeneous_basis,
    identification_formulas,
)
from linear_id.evaluation import _crt, primes, rational_reconstruction
from linear_id.homogeneous import coordinates, homogenize
from linear_id.model import evaluate

DIRECT = Dag.build(["T", "Y"], [("T", "Y")])
BACKDOOR = Dag.build(["T", "Y", "Z"], [("Z", "T"), ("Z", "Y"), ("T", "Y")])
CHAIN = Dag.build(["M", "T", "Y"], [("T", "M"), ("M", "Y")])

CASES = [
    (DIRECT, None, 1, 1, 1),
    (DIRECT, None, 2, 0, 1),
    (DIRECT, {"T": 3}, 2, 1, 2),
    (BACKDOOR, None, 2, 1, 1),
    (BACKDOOR, None, 3, 1, 1),
    (BACKDOOR, None, 3, 0, 0),
    (CHAIN, None, 2, 1, 1),
    (CHAIN, {"M": 3}, 1, 1, 0),
]


def _evaluation(
    dag: Dag,
    cards: dict[str, int] | None,
    k: int,
    y: int,
    t: int,
    symmetry: bool,
    seed: int = 0,
) -> EvaluationSpace:
    space = identification_formulas(
        dag,
        "T",
        "Y",
        k=k,
        y=y,
        t=t,
        cards=cards,
        method="evaluation",
        symmetry=symmetry,
        seed=seed,
    )
    assert isinstance(space, EvaluationSpace)
    return space


def _dims(space: IdentificationSpace | EvaluationSpace) -> tuple[int, ...]:
    return (
        len(space.kernel_basis),
        len(space.vanishing_basis),
        len(space.formulas),
    )


def _group_values(space: EvaluationSpace, p: list[fmpq]) -> list[fmpq]:
    """Value of every grouped basis element at the full vector ``p``."""
    return [
        sum(
            (math.prod((p[i] for i in m), start=fmpq(1)) for m in group),
            fmpq(0),
        )
        for group in space.basis.groups
    ]


def _in_span(
    vector: tuple[int, ...], basis: tuple[tuple[int, ...], ...]
) -> bool:
    if not basis:
        return not any(vector)
    rank = fmpq_mat([list(v) for v in basis]).rank()
    stacked = fmpq_mat([list(v) for v in basis] + [list(vector)])
    return bool(stacked.rank() == rank)


@pytest.mark.parametrize(("dag", "cards", "k", "y", "t"), CASES)
def test_evaluation_matches_coefficients(
    dag: Dag, cards: dict[str, int] | None, k: int, y: int, t: int
) -> None:
    """Degree-k forms in p_1..p_N and polynomials of degree <= k in
    p_1..p_{N-1} are the same space, so the dimensions agree."""
    exact = identification_formulas(dag, "T", "Y", k, y, t, cards=cards)
    space = _evaluation(dag, cards, k, y, t, symmetry=False)
    assert space.basis.size == math.comb(space.model.size - 1 + k, k)
    assert _dims(space) == _dims(exact)


@pytest.mark.parametrize(("dag", "cards", "k", "y", "t"), CASES)
@pytest.mark.parametrize("symmetry", [False, True])
def test_evaluation_formulas_are_valid(
    dag: Dag,
    cards: dict[str, int] | None,
    k: int,
    y: int,
    t: int,
    symmetry: bool,
) -> None:
    space = _evaluation(dag, cards, k, y, t, symmetry)
    model = space.model
    theta = model.target("T", "Y", y, t)
    width = space.basis.size
    assert len(space.kernel_basis) == (
        2 * len(space.vanishing_basis) + len(space.formulas)
    )
    rng = random.Random(3)
    for _ in range(4):
        eta = model.random_parameters(rng)
        full = [evaluate(poly, eta) for poly in model.joint]
        values = _group_values(space, full)
        target = evaluate(theta, eta)
        for formula in space.formulas:
            assert formula.evaluate(full[:-1]) == target
        for vector in space.kernel_basis:
            a = sum(
                (c * v for c, v in zip(vector[:width], values, strict=True)),
                fmpq(0),
            )
            b = sum(
                (c * v for c, v in zip(vector[width:], values, strict=True)),
                fmpq(0),
            )
            assert a == target * b
        for form in space.vanishing_basis:
            assert (
                sum(
                    (c * v for c, v in zip(form, values, strict=True)), fmpq(0)
                )
                == 0
            )


def test_symmetric_kernel_is_inside_full_kernel() -> None:
    full = _evaluation(CHAIN, None, 2, 1, 1, symmetry=False)
    sym = _evaluation(CHAIN, None, 2, 1, 1, symmetry=True)
    assert len(sym.kernel_basis) <= len(full.kernel_basis)
    for vector in sym.kernel_basis:
        width = sym.basis.size
        expanded = []
        for half in (vector[:width], vector[width:]):
            coefficients = {
                m: c
                for group, c in zip(sym.basis.groups, half, strict=True)
                for m in group
            }
            expanded.extend(coordinates(coefficients, full.basis))
        assert _in_span(tuple(expanded), full.kernel_basis)


def _backdoor(model: DiscreteModel) -> tuple[fmpz_mpoly, fmpz_mpoly]:
    a = [model.marginal({"Y": 1, "T": 1, "Z": z}) for z in (0, 1)]
    b = [model.marginal({"T": 1, "Z": z}) for z in (0, 1)]
    c = [model.marginal({"Z": z}) for z in (0, 1)]
    return a[0] * c[0] * b[1] + a[1] * c[1] * b[0], b[0] * b[1]


@pytest.mark.parametrize("symmetry", [False, True])
def test_backdoor_formula_spans_kernel(symmetry: bool) -> None:
    space = _evaluation(BACKDOOR, None, 3, 1, 1, symmetry)
    model = space.model
    numerator, denominator = _backdoor(model)
    a = coordinates(homogenize(numerator, model.size, 3), space.basis)
    b = coordinates(homogenize(denominator, model.size, 3), space.basis)
    assert len(space.kernel_basis) == 1
    assert _in_span(a + b, space.kernel_basis)
    assert space.contains(a, b)
    unadjusted = (
        model.marginal({"T": 1, "Y": 1}),
        model.marginal({"T": 1}),
    )
    a = coordinates(homogenize(unadjusted[0], model.size, 3), space.basis)
    b = coordinates(homogenize(unadjusted[1], model.size, 3), space.basis)
    assert not space.contains(a, b)


def test_orbits() -> None:
    model = DiscreteModel(BACKDOOR)
    basis = homogeneous_basis(model, "T", "Y", 1, 1, 1, symmetric=True)
    # Flipping Z pairs the 8 states into 4 orbits.
    assert basis.size == 4
    assert all(len(group) == 2 for group in basis.groups)
    model = DiscreteModel(DIRECT, {"T": 3})
    basis = homogeneous_basis(model, "T", "Y", 1, 1, 1, symmetric=True)
    # T=0 and T=2 can be swapped; T=1 and both Y states are fixed.
    assert sorted(len(group) for group in basis.groups) == [1, 1, 2, 2]


def test_seed_does_not_change_result() -> None:
    first = _evaluation(CHAIN, None, 2, 1, 1, symmetry=True, seed=0)
    second = _evaluation(CHAIN, None, 2, 1, 1, symmetry=True, seed=7)
    assert first.kernel_basis == second.kernel_basis
    assert first.vanishing_basis == second.vanishing_basis
    assert [f.a for f in first.formulas] == [f.a for f in second.formulas]


def test_bad_options() -> None:
    with pytest.raises(ValueError, match="evaluation"):
        identification_formulas(DIRECT, "T", "Y", 1, 1, 1, symmetry=True)
    with pytest.raises(ValueError, match="Unknown method"):
        identification_formulas(DIRECT, "T", "Y", 1, 1, 1, method="x")


def test_rational_reconstruction() -> None:
    prime = primes(1)[0]
    value = fmpq(-3, 7)
    residue = int(value.p) * pow(int(value.q), -1, prime) % prime
    assert rational_reconstruction(residue, prime) == value
    # A fraction too large for one prime needs two.
    big = fmpq(2**40 + 1, 3**20)
    moduli = primes(2)
    residues = [int(big.p) * pow(int(big.q), -1, m) % m for m in moduli]
    assert rational_reconstruction(residues[0], moduli[0]) != big
    assert (
        rational_reconstruction(_crt(residues, moduli), math.prod(moduli))
        == big
    )


def test_render_orbits() -> None:
    space = _evaluation(DIRECT, None, 1, 1, 1, symmetry=True)
    # Binary T and Y with fixed t and y: nothing moves, no orbit sums.
    assert "orbit" not in str(space.formulas[0])
    space = _evaluation(BACKDOOR, None, 3, 1, 1, symmetry=True)
    assert "orbit(" in str(space.formulas[0])
