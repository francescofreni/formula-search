"""Homogeneous monomial basis and its orbits under state relabeling.

Because ``p_1 + ... + p_N = 1``, every polynomial of degree at most ``k`` in
``p_1, ..., p_{N-1}`` equals exactly one homogeneous polynomial of degree
``k`` in ``p_1, ..., p_N`` on the simplex. Both spaces have dimension
``D_k = C(N - 1 + k, k)``. The homogeneous form is used here because
relabeling the states of a variable permutes ``p_1, ..., p_N``, and so
permutes the homogeneous monomials.

The relabeling group ``G`` permutes the states of every variable other
than ``T`` and ``Y``, the states of ``T`` other than ``t``, and the states
of ``Y`` other than ``y``. It maps valid formulas to valid formulas, so
the formulas fixed by ``G`` are spanned by orbit sums of monomials.
"""

from __future__ import annotations

import itertools
from collections.abc import Mapping
from dataclasses import dataclass

from flint import fmpz_mpoly, fmpz_mpoly_ctx

from linear_id.model import DiscreteModel
from linear_id.monomials import Monomial


@dataclass(frozen=True)
class HomogeneousBasis:
    """Monomials of degree exactly ``k`` in ``p_1, ..., p_N``, grouped.

    Each basis element is the sum of the monomials in one group. Without
    symmetry every group is a single monomial; with symmetry the groups
    are the orbits under ``G``.

    :param N: Number of joint states.
    :param k: The degree.
    :param groups: The monomials of each basis element; the first one is
        the smallest and represents the group.
    :param symmetric: Whether the groups are orbits under ``G``.
    """

    N: int
    k: int
    groups: tuple[tuple[Monomial, ...], ...]
    symmetric: bool

    @property
    def size(self) -> int:
        """Return the number of basis elements."""
        return len(self.groups)

    @property
    def representatives(self) -> tuple[Monomial, ...]:
        """Return the representative monomial of each basis element."""
        return tuple(group[0] for group in self.groups)


def relabelings(
    model: DiscreteModel, treatment: str, outcome: str, y: int, t: int
) -> list[list[int]]:
    """Return generators of ``G`` as permutations of the joint states.

    Each generator swaps two adjacent movable states of one variable.
    """
    index = {state: j for j, state in enumerate(model.states)}
    generators = []
    for position, node in enumerate(model.nodes):
        movable = list(range(model.cards[node]))
        if node == treatment:
            movable.remove(t)
        elif node == outcome:
            movable.remove(y)
        for first, second in itertools.pairwise(movable):
            swap = {first: second, second: first}
            permutation = []
            for state in model.states:
                image = list(state)
                image[position] = swap.get(state[position], state[position])
                permutation.append(index[tuple(image)])
            generators.append(permutation)
    return generators


def homogeneous_basis(
    model: DiscreteModel,
    treatment: str,
    outcome: str,
    y: int,
    t: int,
    k: int,
    symmetric: bool,
) -> HomogeneousBasis:
    """Return the basis of degree-``k`` forms, optionally by orbits."""
    monomials = list(
        itertools.combinations_with_replacement(range(model.size), k)
    )
    if not symmetric:
        groups = tuple((monomial,) for monomial in monomials)
        return HomogeneousBasis(model.size, k, groups, False)
    generators = relabelings(model, treatment, outcome, y, t)
    seen: set[Monomial] = set()
    orbits = []
    for start in monomials:
        if start in seen:
            continue
        seen.add(start)
        orbit = [start]
        frontier = [start]
        while frontier:
            current = frontier.pop()
            for permutation in generators:
                image = tuple(sorted(permutation[i] for i in current))
                if image not in seen:
                    seen.add(image)
                    orbit.append(image)
                    frontier.append(image)
        orbits.append(tuple(sorted(orbit)))
    return HomogeneousBasis(model.size, k, tuple(orbits), True)


def homogenize(poly: fmpz_mpoly, N: int, k: int) -> dict[Monomial, int]:
    """Return a polynomial in ``p_1, ..., p_{N-1}`` as a degree-``k`` form.

    Each term ``c p^alpha`` becomes ``c p^alpha (p_1 + ... + p_N)^(k -
    |alpha|)``, which is equal on the simplex.

    :param poly: A polynomial of degree at most ``k`` over ``N - 1``
        generators, such as :meth:`DiscreteModel.marginal` returns.
    :returns: Coefficients keyed by monomials over ``N`` variables.
    :raises ValueError: If the degree of ``poly`` exceeds ``k``.
    """
    ctx = fmpz_mpoly_ctx.get(tuple(f"q{j}" for j in range(N)), "lex")
    gens = ctx.gens()
    total = sum(gens, ctx.from_dict({}))
    one = ctx.from_dict({(0,) * N: 1})
    result = ctx.from_dict({})
    for exponent, coefficient in poly.terms():
        degree = sum(exponent)
        if degree > k:
            raise ValueError(f"Degree {degree} exceeds k={k}.")
        term = one * int(coefficient)
        for j, power in enumerate(exponent):
            if power:
                term *= gens[j] ** power
        result += term * total ** (k - degree)
    coefficients: dict[Monomial, int] = {}
    for exponent, coefficient in result.terms():
        monomial = tuple(
            j for j, power in enumerate(exponent) for _ in range(power)
        )
        coefficients[monomial] = int(coefficient)
    return coefficients


def coordinates(
    coefficients: Mapping[Monomial, int], basis: HomogeneousBasis
) -> tuple[int, ...]:
    """Return the coordinates of a form in the grouped basis.

    :raises ValueError: If the form is not constant on a group, so it is
        not in the span of the basis.
    """
    vector = []
    for group in basis.groups:
        values = {coefficients.get(monomial, 0) for monomial in group}
        if len(values) != 1:
            raise ValueError("The form is not invariant under relabeling.")
        vector.append(values.pop())
    return tuple(vector)
