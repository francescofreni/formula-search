"""The homogeneous linear system ``M (a; b) = 0`` of valid formulas.

A formula of degree at most ``k`` is ``a^T m_k(p) / b^T m_k(p)`` in the
joint probabilities ``p_1, ..., p_{N-1}`` (``p_N`` is eliminated by the
normalization constraint). It is valid for ``G`` if and only if

    a^T m_k(p_G(eta)) - b^T m_k(p_G(eta)) theta_G(eta) == 0

as a polynomial in ``eta``. Matching the coefficient of each monomial
``eta^gamma`` gives ``M = (C | -D)`` with

    C[gamma, j] = [eta^gamma] m_{k,j}(p_G(eta)),
    D[gamma, j] = [eta^gamma] (m_{k,j}(p_G(eta)) theta_G(eta)).
"""

from __future__ import annotations

import operator
from dataclasses import dataclass

from flint import fmpz, fmpz_mat, fmpz_mpoly

from linear_id.model import DiscreteModel
from linear_id.monomials import Monomial, evaluate_monomials, monomials

Exponent = tuple[int, ...]


@dataclass(frozen=True)
class LinearSystem:
    """The coefficient-matching system for one query ``(G, T, Y, y, t, k)``.

    :param model: The CPT parameterization of ``G``.
    :param treatment: ``T``.
    :param outcome: ``Y``.
    :param y: The outcome state.
    :param t: The treatment state.
    :param k: The degree bound.
    :param basis: The monomials ``m_k`` in ``p_1, ..., p_{N-1}``.
    :param rows: The ``eta`` exponents ``gamma`` indexing the rows.
    :param C: Coefficients of ``m_k(p_G(eta))``, one column per monomial.
    :param D: Coefficients of ``m_k(p_G(eta)) theta_G(eta)``.
    """

    model: DiscreteModel
    treatment: str
    outcome: str
    y: int
    t: int
    k: int
    basis: tuple[Monomial, ...]
    rows: tuple[Exponent, ...]
    C: fmpz_mat
    D: fmpz_mat

    @property
    def dimension(self) -> int:
        """Return ``D_k``, the number of basis monomials."""
        return len(self.basis)

    @property
    def unknowns(self) -> int:
        """Return ``2 D_k``, the number of coefficients in ``(a; b)``."""
        return 2 * len(self.basis)

    @property
    def M(self) -> fmpz_mat:
        """Return ``M = (C | -D)``."""
        matrix = fmpz_mat(len(self.rows), self.unknowns)
        width = self.dimension
        for i in range(len(self.rows)):
            for j in range(width):
                matrix[i, j] = self.C[i, j]
                matrix[i, width + j] = -self.D[i, j]
        return matrix

    def labels(self) -> list[str]:
        """Return the labels of the ring variables ``p_1, ..., p_{N-1}``."""
        return [self.model.state_label(j) for j in range(self.model.size - 1)]


def build_system(
    model: DiscreteModel,
    treatment: str,
    outcome: str,
    y: int,
    t: int,
    k: int,
) -> LinearSystem:
    """Build ``M`` for the query ``P(Y=y | do(T=t))`` at degree ``k``.

    :raises ValueError: If the query is not well formed or ``k < 0``.
    """
    if k < 0:
        raise ValueError("The degree bound must be non-negative.")
    theta = model.target(treatment, outcome, y, t)
    variables = list(model.joint[: model.size - 1])
    basis = monomials(len(variables), k)
    one = model.ctx.from_dict({(0,) * len(model.parameters): 1})
    p_values: list[fmpz_mpoly] = evaluate_monomials(
        basis, variables, one, operator.mul
    )
    c_terms = [poly.to_dict() for poly in p_values]
    d_terms = [(poly * theta).to_dict() for poly in p_values]
    rows = sorted(
        {gamma for terms in c_terms + d_terms for gamma in terms},
        reverse=True,
    )
    position = {gamma: i for i, gamma in enumerate(rows)}
    C = _matrix(c_terms, position)
    D = _matrix(d_terms, position)
    return LinearSystem(
        model, treatment, outcome, y, t, k, basis, tuple(rows), C, D
    )


def _matrix(
    columns: list[dict[Exponent, fmpz]], position: dict[Exponent, int]
) -> fmpz_mat:
    matrix = fmpz_mat(len(position), len(columns))
    for j, terms in enumerate(columns):
        for gamma, coefficient in terms.items():
            matrix[position[gamma], j] = coefficient
    return matrix
