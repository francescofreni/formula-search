"""Every valid linear combination of a dictionary of factored formulas.

Given terms ``tau_1, ..., tau_m``, the combination ``sum_j c_j tau_j`` is
valid exactly when ``sum_j c_j tau_j(p_G(eta)) = theta(eta)`` for every
``eta``. This is linear in ``c``, so the valid ``c`` form an affine space

    particular + span(model relations),

where a model relation is a combination that vanishes on the model (an
element of the vanishing ideal ``ker Phi`` divided by the terms'
denominators). Relations that vanish on the whole simplex are identities:
they change the expression but not the function. Valid combinations are
reported modulo identities, i.e. up to functional equivalence.

The system is imposed at random points modulo primes below ``2^31``. Every
true solution survives reduction modulo a prime, so the modular solution set
contains the true one. Bases in reduced row echelon form are canonical, so
residues from several primes are combined by the Chinese remainder theorem
and lifted by rational reconstruction. Each lifted vector is then checked
exactly at fresh integer points, which bounds the probability of a false
acceptance by the Schwartz-Zippel lemma.
"""

from __future__ import annotations

import math
import random
from collections.abc import Sequence
from dataclasses import dataclass
from typing import Any

import numpy as np
from flint import fmpq, nmod_mat
from id_formulas.expressions import Expr

from linear_id.evaluation import _crt, rational_reconstruction
from linear_id.factored import (
    Points,
    degree,
    generic_points,
    model_batch,
    small_primes,
)
from linear_id.model import DiscreteModel

Rows = list[list[int]]
Exact = tuple[fmpq, ...]


@dataclass(frozen=True)
class SpanSolution:
    """The valid combinations of a dictionary.

    :param terms: The dictionary.
    :param particular: One valid combination, reduced modulo identities, or
        ``None`` when no combination is valid.
    :param relations: A basis of the model relations modulo identities;
        adding any of them to a valid combination keeps it valid but
        changes the function.
    :param identities: A basis of the combinations that vanish on the whole
        simplex.
    :param primes: Number of primes used.
    :param points: Model points per prime.
    :param error: Bound on the probability that a returned vector is wrong.
    """

    terms: tuple[Expr, ...]
    particular: Exact | None
    relations: tuple[Exact, ...]
    identities: tuple[Exact, ...]
    primes: int
    points: int
    error: float


def _evaluate_terms(
    points: Points, terms: Sequence[Expr], fixed: dict[str, int]
) -> tuple[np.ndarray, np.ndarray]:
    """Return values of shape ``(r, m)`` and the rows with no zero divisor."""
    columns = []
    ok = np.ones(points.count, dtype=bool)
    for term in terms:
        values, fine = points.evaluate(term, fixed)
        columns.append(values)
        ok &= fine
    return np.stack(columns, axis=1), ok


def _kernel(matrix: np.ndarray, prime: int) -> Rows:
    """Return the reduced row echelon basis of the kernel, modulo ``prime``."""
    rows, cols = matrix.shape
    flat = [int(v) for v in matrix.ravel().tolist()]
    basis, nullity = nmod_mat(rows, cols, flat, prime).nullspace()
    if nullity == 0:
        return []
    vectors = [[int(basis[i, j]) for i in range(cols)] for j in range(nullity)]
    return _echelon(vectors, cols, prime)


def _echelon(vectors: Rows, width: int, prime: int) -> Rows:
    if not vectors:
        return []
    flat = [v for vector in vectors for v in vector]
    echelon, rank = nmod_mat(len(vectors), width, flat, prime).rref()
    return [[int(echelon[i, j]) for j in range(width)] for i in range(rank)]


def _pivot(row: Sequence[int]) -> int:
    return next(j for j, value in enumerate(row) if value)


def _reduce(vector: list[int], echelon: Rows, prime: int) -> list[int]:
    for row in echelon:
        factor = vector[_pivot(row)]
        if factor:
            vector = [
                (v - factor * r) % prime
                for v, r in zip(vector, row, strict=True)
            ]
    return vector


@dataclass(frozen=True)
class _Residue:
    particular: list[int] | None
    relations: Rows
    identities: Rows

    def signature(self) -> tuple[object, ...]:
        return (
            self.particular is None,
            len(self.relations),
            len(self.identities),
            tuple(_pivot(row) for row in self.relations),
            tuple(_pivot(row) for row in self.identities),
        )


def _modular(
    model: DiscreteModel,
    treatment: str,
    outcome: str,
    y: int,
    t: int,
    terms: Sequence[Expr],
    prime: int,
    rng: random.Random,
    slack: int,
) -> tuple[_Residue, int]:
    m = len(terms)
    fixed = {treatment: t, outcome: y}
    target = m + 1 + slack
    blocks: list[np.ndarray] = []
    have = 0
    while have < target:
        batch = model_batch(
            model, treatment, outcome, y, t, target - have, rng, prime
        )
        values, ok = _evaluate_terms(batch.points, terms, fixed)
        block = np.concatenate(
            [values, ((-batch.theta) % prime)[:, None]], axis=1
        )[ok]
        blocks.append(block)
        have += block.shape[0]
    system = np.concatenate(blocks, axis=0)
    # Columns (c_1..c_m, lambda): sum c_j tau_j - lambda theta = 0.
    kernel = _kernel(system, prime)
    # Several echelon rows may have a nonzero lambda entry. Normalize the
    # first to lambda = 1 as the particular solution; every other row minus
    # its multiple of it has lambda = 0 and is a relation.
    particular = None
    relations: Rows = []
    for row in kernel:
        if not row[m]:
            relations.append(row[:m])
        elif particular is None:
            inverse = pow(row[m], -1, prime)
            particular = [v * inverse % prime for v in row[:m]]
        else:
            relations.append(
                [
                    (v - row[m] * p) % prime
                    for v, p in zip(row[:m], particular, strict=True)
                ]
            )
    generic = generic_points(model, m + slack, rng, prime)
    values, ok = _evaluate_terms(generic, terms, fixed)
    identities = _kernel(values[ok], prime)
    relations = _echelon(
        [_reduce(row, identities, prime) for row in relations], m, prime
    )
    relations = [row for row in relations if any(row)]
    if particular is not None:
        particular = _reduce(particular, identities, prime)
        particular = _reduce(particular, relations, prime)
    return _Residue(particular, relations, identities), system.shape[0]


def _lift_rows(
    residues: list[Rows], moduli: list[int]
) -> list[list[fmpq]] | None:
    modulus = math.prod(moduli)
    lifted = []
    for i in range(len(residues[0])):
        row = []
        for j in range(len(residues[0][i])):
            value = rational_reconstruction(
                _crt([r[i][j] for r in residues], moduli), modulus
            )
            if value is None:
                return None
            row.append(value)
        lifted.append(row)
    return lifted


def span_solve(
    model: DiscreteModel,
    treatment: str,
    outcome: str,
    y: int,
    t: int,
    terms: Sequence[Expr],
    seed: int = 0,
    slack: int = 8,
    max_primes: int = 6,
    error: float = 2.0**-64,
) -> SpanSolution:
    """Find every valid combination of ``terms``.

    :param seed: Seed of the random points.
    :param slack: Extra points beyond the number of unknowns.
    :param max_primes: Primes to try before giving up.
    :param error: Target bound on the probability of a wrong vector.
    :raises RuntimeError: If no lift passes the exact check.
    :raises NotImplementedError: If the model has latent variables.
    """
    if model.latent:
        raise NotImplementedError(
            "span_solve supports only models without latent variables."
        )
    terms = tuple(terms)
    if not terms:
        raise ValueError("The dictionary is empty.")
    # Echelon reduction eliminates leftmost columns, so put the most complex
    # terms first: canonical representatives then use the simplest terms.
    order = sorted(
        range(len(terms)),
        key=lambda j: (-sum(degree(terms[j], model)), -len(str(terms[j]))),
    )
    solution = _span_solve(
        model,
        treatment,
        outcome,
        y,
        t,
        tuple(terms[j] for j in order),
        seed,
        slack,
        max_primes,
        error,
    )
    back = [0] * len(order)
    for position, j in enumerate(order):
        back[j] = position

    def restore(vector: Exact) -> Exact:
        return tuple(vector[back[j]] for j in range(len(order)))

    def signed(vector: Exact) -> Exact:
        vector = restore(vector)
        leading = next((c for c in vector if c != 0), fmpq(1))
        return tuple(-c for c in vector) if leading < 0 else vector

    return SpanSolution(
        terms,
        None if solution.particular is None else restore(solution.particular),
        tuple(signed(v) for v in solution.relations),
        tuple(signed(v) for v in solution.identities),
        solution.primes,
        solution.points,
        solution.error,
    )


def _span_solve(
    model: DiscreteModel,
    treatment: str,
    outcome: str,
    y: int,
    t: int,
    terms: tuple[Expr, ...],
    seed: int,
    slack: int,
    max_primes: int,
    error: float,
) -> SpanSolution:
    rng = random.Random(seed)
    best: tuple[object, ...] | None = None
    residues: list[_Residue] = []
    moduli: list[int] = []
    points = 0
    for count, prime in enumerate(small_primes(max_primes), start=1):
        residue, points = _modular(
            model, treatment, outcome, y, t, terms, prime, rng, slack
        )
        signature = residue.signature()
        if best is None or signature < best:
            best, residues, moduli = signature, [], []
        if signature != best:
            continue
        residues.append(residue)
        moduli.append(prime)
        if len(moduli) < 2:
            continue
        lifted = _lift(residues, moduli)
        if lifted is None:
            continue
        particular, relations, identities = lifted
        bound = _check(
            model,
            treatment,
            outcome,
            y,
            t,
            terms,
            particular,
            relations,
            identities,
            rng,
            error,
        )
        if bound is not None:
            return SpanSolution(
                terms,
                None if particular is None else tuple(particular),
                tuple(tuple(row) for row in relations),
                tuple(tuple(row) for row in identities),
                count,
                points,
                bound,
            )
    raise RuntimeError(f"No verified lift within {max_primes} primes.")


def _lift(
    residues: list[_Residue], moduli: list[int]
) -> tuple[list[fmpq] | None, list[list[fmpq]], list[list[fmpq]]] | None:
    parts: list[list[list[fmpq]]] = []
    for rows in (
        [r.relations for r in residues],
        [r.identities for r in residues],
    ):
        lifted = _lift_rows(rows, moduli) if rows[0] else []
        if lifted is None:
            return None
        parts.append(lifted)
    particular = None
    if residues[0].particular is not None:
        lifted = _lift_rows(
            [[r.particular] for r in residues if r.particular is not None],
            moduli,
        )
        if lifted is None:
            return None
        particular = lifted[0]
    return particular, parts[0], parts[1]


def _check(
    model: DiscreteModel,
    treatment: str,
    outcome: str,
    y: int,
    t: int,
    terms: tuple[Expr, ...],
    particular: list[fmpq] | None,
    relations: list[list[fmpq]],
    identities: list[list[fmpq]],
    rng: random.Random,
    error: float,
) -> float | None:
    """Check lifted vectors exactly; return the error bound or ``None``."""
    bounds = [degree(term, model) for term in terms]
    denominators = sum(m for _, m in bounds)
    D = max(n for n, _ in bounds) + denominators + len(model.nodes)
    bits = max(64, D.bit_length() + 16)
    per_point = D / 2.0**bits
    needed = max(2, math.ceil(math.log(error) / math.log(per_point)))
    fixed = {treatment: t, outcome: y}
    accepted = 0
    tries = 0
    while accepted < needed:
        tries += 1
        if tries > needed + 16:
            raise RuntimeError("Too many points with a vanishing denominator.")
        batch = model_batch(
            model, treatment, outcome, y, t, 1, rng, None, bits=bits
        )
        values, ok = _evaluate_terms(batch.points, terms, fixed)
        if not ok[0]:
            continue
        if not _holds(list(values[0]), batch.theta[0], particular, relations):
            return None
        if not _holds(list(values[0]), fmpq(0), None, identities):
            return None
        accepted += 1
    for _ in range(needed):
        generic = generic_points(model, 1, rng, None, bits=bits)
        values, ok = _evaluate_terms(generic, terms, fixed)
        if not ok[0] or not _holds(list(values[0]), 0, None, identities):
            return None
    return float(per_point**accepted)


def _holds(
    column: list[Any],
    theta: Any,
    particular: list[fmpq] | None,
    rows: list[list[fmpq]],
) -> bool:
    """Return whether the particular gives ``theta`` and the rows vanish."""
    if particular is not None and _dot(particular, column) != theta:
        return False
    return all(_dot(row, column) == 0 for row in rows)


def _dot(coefficients: Sequence[fmpq], values: Sequence[Any]) -> fmpq:
    total = fmpq(0)
    for c, v in zip(coefficients, values, strict=True):
        if c:
            total += c * v
    return total
