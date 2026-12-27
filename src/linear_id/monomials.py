"""The monomial basis ``m_k(p)`` of polynomials of degree at most ``k``.

A monomial in ``p_1, ..., p_n`` is stored as a sorted tuple of variable
indices with repetition, so ``p_1^2 p_3`` is ``(0, 0, 2)``. The basis is in
graded lexicographic order: by degree, then lexicographically in these
tuples, starting with the constant ``()``.
"""

from __future__ import annotations

import itertools
import math
from collections.abc import Callable, Mapping, Sequence
from typing import TypeVar

Monomial = tuple[int, ...]
T = TypeVar("T")


def monomial_count(n: int, k: int) -> int:
    """Return ``D_k = C(n + k, k)``, the size of the basis."""
    return math.comb(n + k, k)


def monomials(n: int, k: int) -> tuple[Monomial, ...]:
    """Return every monomial in ``n`` variables of degree at most ``k``."""
    return tuple(
        combination
        for degree in range(k + 1)
        for combination in itertools.combinations_with_replacement(
            range(n), degree
        )
    )


def exponent(monomial: Monomial, n: int) -> tuple[int, ...]:
    """Return the exponent vector of a monomial in ``n`` variables."""
    vector = [0] * n
    for index in monomial:
        vector[index] += 1
    return tuple(vector)


def evaluate_monomials(
    basis: Sequence[Monomial],
    values: Sequence[T],
    one: T,
    multiply: Callable[[T, T], T],
) -> list[T]:
    """Evaluate every basis monomial at ``values``.

    Each monomial of degree ``d`` reuses the value of the monomial of
    degree ``d - 1`` that drops its last factor.

    :param basis: Monomials, each preceded by its prefixes, as
        :func:`monomials` returns them.
    :param values: The value of each variable.
    :param one: The value of the constant monomial.
    :param multiply: Multiplication of two values.
    """
    cache: dict[Monomial, T] = {(): one}
    result = []
    for monomial in basis:
        if monomial not in cache:
            cache[monomial] = multiply(
                cache[monomial[:-1]], values[monomial[-1]]
            )
        result.append(cache[monomial])
    return result


def coefficients(
    terms: Mapping[tuple[int, ...], object], basis: Sequence[Monomial]
) -> tuple[int, ...]:
    """Return the coordinates of a polynomial in the basis.

    :param terms: The polynomial as ``{exponent vector: coefficient}``,
        as ``fmpz_mpoly.to_dict`` returns it.
    :param basis: The basis monomials.
    :raises ValueError: If a term is not a basis monomial.
    """
    if not basis:
        return ()
    n = len(next(iter(terms))) if terms else 0
    position = {exponent(m, n): j for j, m in enumerate(basis)}
    vector = [0] * len(basis)
    for vector_exponent, coefficient in terms.items():
        if vector_exponent not in position:
            raise ValueError(f"Monomial {vector_exponent} is not in basis.")
        vector[position[vector_exponent]] = int(str(coefficient))
    return tuple(vector)


def render_monomial(monomial: Monomial, labels: Sequence[str]) -> str:
    """Write a monomial such as ``p[T=1,Y=1]^2*p[T=0,Y=1]``."""
    if not monomial:
        return "1"
    parts = []
    for index, group in itertools.groupby(monomial):
        power = len(list(group))
        label = labels[index]
        parts.append(label if power == 1 else f"{label}^{power}")
    return "*".join(parts)
