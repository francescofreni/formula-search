"""Null space of ``M`` and its split into admissible and vanishing parts.

Let ``K = ker M``. A pair ``(a, b)`` in ``K`` is admissible when its
denominator does not vanish on the model, ``B(p_G(eta)) != 0``, that is
``C b != 0``. If ``C b = 0`` then also ``C a = D b = 0``, so the
inadmissible pairs form ``K_0 = ker C x ker C``: pairs of polynomials that
vanish on every distribution of the model.

``W`` is the complement of ``K_0`` in ``K`` whose vectors are zero at the
pivot coordinates of the reduced row echelon basis of ``ker C``, in both
``a`` and ``b``. Every nonzero vector of ``W`` is a valid formula, and

    dim K = 2 dim ker C + dim W.

All bases are in reduced row echelon form, scaled to primitive integer
vectors, so they depend only on the query and the monomial order.
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass

from flint import fmpq, fmpq_mat, fmpz_mat

from linear_id.monomials import Monomial, render_monomial
from linear_id.system import LinearSystem

Vector = tuple[int, ...]


@dataclass(frozen=True)
class RationalFormula:
    """The formula ``a^T m(p) / b^T m(p)`` for a basis ``m``.

    By default ``m = m_k`` is the monomials of degree at most ``k`` in
    ``p_1, ..., p_{N-1}``. With ``homogeneous`` the monomials are of degree
    exactly ``k`` in ``p_1, ..., p_N``. With ``orbits`` each basis element
    is the sum of a group of monomials, written ``orbit(m)`` after its
    first monomial ``m``.

    :param a: Numerator coefficients, one per basis element.
    :param b: Denominator coefficients, one per basis element.
    :param basis: The monomial, or first monomial, of each element.
    :param labels: Labels of the variables the monomials use.
    :param orbits: The monomials summed in each element, if grouped.
    :param homogeneous: Whether the monomials use ``p_N`` as well.
    """

    a: Vector
    b: Vector
    basis: tuple[Monomial, ...]
    labels: tuple[str, ...]
    orbits: tuple[tuple[Monomial, ...], ...] | None = None
    homogeneous: bool = False

    def _values(self, p: Sequence[fmpq]) -> list[fmpq]:
        if self.homogeneous:
            p = list(p) + [1 - sum(p, fmpq(0))]
        groups = self.orbits or tuple((m,) for m in self.basis)
        return [
            sum((_monomial(m, p) for m in group), fmpq(0)) for group in groups
        ]

    def numerator(self, p: Sequence[fmpq]) -> fmpq:
        """Return ``A(p)`` for the values ``p_1, ..., p_{N-1}``."""
        return _dot(self.a, self._values(p))

    def denominator(self, p: Sequence[fmpq]) -> fmpq:
        """Return ``B(p)`` for the values ``p_1, ..., p_{N-1}``."""
        return _dot(self.b, self._values(p))

    def evaluate(self, p: Sequence[fmpq]) -> fmpq | None:
        """Return ``A(p) / B(p)``, or ``None`` where ``B(p) = 0``."""
        denominator = self.denominator(p)
        if denominator == 0:
            return None
        return self.numerator(p) / denominator

    def render(self) -> str:
        """Write the formula as ``(A) / (B)`` in the labelled ``p``."""
        sizes = [len(group) for group in self.orbits or ()] or None
        return (
            f"({_render(self.a, self.basis, self.labels, sizes)}) / "
            f"({_render(self.b, self.basis, self.labels, sizes)})"
        )

    def __str__(self) -> str:
        return self.render()


@dataclass(frozen=True)
class IdentificationSpace:
    """Every valid formula of degree at most ``k`` for one query.

    :param system: The linear system.
    :param kernel_basis: A basis of ``ker M``, as vectors ``(a; b)``.
    :param vanishing_basis: A basis of ``ker C``: the polynomials of
        degree at most ``k`` that vanish on the model.
    :param formulas: A basis of ``W``, one valid formula per vector.
    """

    system: LinearSystem
    kernel_basis: tuple[Vector, ...]
    vanishing_basis: tuple[Vector, ...]
    formulas: tuple[RationalFormula, ...]

    def contains(self, a: Sequence[int], b: Sequence[int]) -> bool:
        """Return whether ``(a; b)`` solves ``M (a; b) = 0``."""
        residual = _apply(self.system.C, a) - _apply(self.system.D, b)
        return bool(residual.is_zero())

    def admissible(self, b: Sequence[int]) -> bool:
        """Return whether ``B(p_G(eta))`` is not identically zero."""
        return not _apply(self.system.C, b).is_zero()


def solve(system: LinearSystem) -> IdentificationSpace:
    """Compute ``ker M``, ``ker C`` and the admissible complement ``W``."""
    width = system.dimension
    kernel = _canonical(_nullspace(system.M))
    vanishing = _canonical(_nullspace(system.C))
    reduced = []
    for vector in kernel:
        a = _reduce(vector[:width], vanishing)
        b = _reduce(vector[width:], vanishing)
        reduced.append(a + b)
    complement = _canonical(reduced)
    if len(kernel) != 2 * len(vanishing) + len(complement):
        raise AssertionError("dim K != 2 dim ker C + dim W")
    labels = tuple(system.labels())
    formulas = []
    for vector in complement:
        integers = _scale_pair(vector, width)
        formulas.append(
            RationalFormula(
                integers[:width], integers[width:], system.basis, labels
            )
        )
    return IdentificationSpace(
        system,
        tuple(_primitive(v) for v in kernel),
        tuple(_primitive(v) for v in vanishing),
        tuple(formulas),
    )


def _nullspace(matrix: fmpz_mat) -> list[list[fmpq]]:
    basis, nullity = matrix.nullspace()
    return [
        [fmpq(basis[i, j]) for i in range(matrix.ncols())]
        for j in range(nullity)
    ]


def _canonical(vectors: list[list[fmpq]]) -> list[list[fmpq]]:
    """Return the nonzero rows of the reduced row echelon form."""
    if not vectors:
        return []
    echelon, rank = fmpq_mat(vectors).rref()
    return [
        [echelon[i, j] for j in range(echelon.ncols())] for i in range(rank)
    ]


def _reduce(vector: list[fmpq], echelon: list[list[fmpq]]) -> list[fmpq]:
    """Zero the pivot coordinates of ``vector`` using echelon rows."""
    vector = list(vector)
    for row in echelon:
        pivot = next(j for j, value in enumerate(row) if value != 0)
        factor = vector[pivot]
        if factor != 0:
            vector = [v - factor * r for v, r in zip(vector, row, strict=True)]
    return vector


def _scale_pair(vector: list[fmpq], width: int) -> Vector:
    """Scale ``(a; b)`` by one factor to coprime integers.

    The sign makes the leading entry of ``b`` positive.
    """
    integers = _primitive(vector)
    leading = next((v for v in integers[width:] if v != 0), 1)
    sign = -1 if leading < 0 else 1
    return tuple(sign * v for v in integers)


def _primitive(vector: Sequence[fmpq]) -> Vector:
    """Scale to coprime integers with a positive leading entry."""
    denominator = 1
    for value in vector:
        denominator = math.lcm(denominator, int(fmpq(value).q))
    integers = [int(fmpq(value) * denominator) for value in vector]
    divisor = math.gcd(*integers) or 1
    leading = next((v for v in integers if v != 0), 1)
    sign = -1 if leading < 0 else 1
    return tuple(sign * v // divisor for v in integers)


def _apply(matrix: fmpz_mat, vector: Sequence[int]) -> fmpz_mat:
    return matrix * fmpz_mat(len(vector), 1, [int(v) for v in vector])


def _monomial(monomial: Monomial, p: Sequence[fmpq]) -> fmpq:
    value = fmpq(1)
    for index in monomial:
        value *= p[index]
    return value


def _dot(coefficients: Vector, values: Sequence[fmpq]) -> fmpq:
    total = fmpq(0)
    for coefficient, value in zip(coefficients, values, strict=True):
        if coefficient:
            total += coefficient * value
    return total


def _render(
    coefficients: Vector,
    basis: tuple[Monomial, ...],
    labels: Sequence[str],
    sizes: Sequence[int] | None = None,
) -> str:
    parts = []
    for j, (coefficient, monomial) in enumerate(
        zip(coefficients, basis, strict=True)
    ):
        if not coefficient:
            continue
        text = render_monomial(monomial, labels)
        if sizes is not None and sizes[j] > 1:
            text = f"orbit({text})"
        if text == "1":
            body = str(abs(coefficient))
        elif abs(coefficient) == 1:
            body = text
        else:
            body = f"{abs(coefficient)}*{text}"
        sign = "-" if coefficient < 0 else "+"
        parts.append(f"{sign} {body}")
    if not parts:
        return "0"
    text = " ".join(parts)
    return text[2:] if text.startswith("+ ") else "-" + text[2:]
