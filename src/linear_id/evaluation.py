"""Valid formulas by evaluation at random points instead of coefficients.

A form pair ``(a, b)`` in a basis ``m`` of degree-``k`` forms is valid when

    a^T m(p_G(eta)) - theta_G(eta) b^T m(p_G(eta)) = 0

for every ``eta``. Matching coefficients in ``eta`` (``linear_id.system``)
expands every polynomial. Here the identity is instead imposed at random
points ``eta^(1), ..., eta^(r)``, one row per point, with ``r = 2 dim m +
slack``. Every valid pair solves these rows, so the computed kernel always
contains the true one. By the Schwartz-Zippel lemma it is no larger, with
high probability, because each entry is a polynomial of degree at most
``(k + 1) d`` in ``eta``, where ``d`` counts every variable, latent ones
included.

The rows are built and solved modulo a prime near ``2^62``. The reduced
row echelon bases are canonical, so bases from several primes are combined
by the Chinese remainder theorem and lifted to rationals by rational
reconstruction. Every lifted vector is then checked exactly over the
integers at fresh random points; a failed lift or check adds a prime.

Each returned vector therefore satisfies the identity at fresh random
points, which a wrong vector passes with probability at most
``(k + 1) d / 2^32`` per point.
"""

from __future__ import annotations

import itertools
import math
import random
from collections.abc import Sequence
from dataclasses import dataclass

from flint import fmpq, fmpz, nmod_mat

from linear_id.homogeneous import HomogeneousBasis, homogeneous_basis
from linear_id.model import DiscreteModel
from linear_id.monomials import Monomial
from linear_id.solve import RationalFormula, Vector, _primitive, _scale_pair

Rows = list[list[int]]


def primes(count: int) -> list[int]:
    """Return the ``count`` largest primes below ``2^62``."""
    found: list[int] = []
    candidate = 2**62 - 1
    while len(found) < count:
        if fmpz(candidate).is_prime():
            found.append(candidate)
        candidate -= 2
    return found


class PointEvaluator:
    """Evaluate ``p_G(eta)`` and ``theta_G(eta; y, t)`` at one point.

    Arithmetic is over the integers, or modulo ``modulus`` when given.
    """

    def __init__(
        self,
        model: DiscreteModel,
        treatment: str,
        outcome: str,
        y: int,
        t: int,
    ) -> None:
        model.check_query(treatment, outcome, y, t)
        self.model = model
        ids: dict[tuple[str, int, tuple[int, ...]], int] = {}

        def entry(node: str, state: int, given: tuple[int, ...]) -> int:
            return ids.setdefault((node, state, given), len(ids))

        self.free = [
            entry(
                parameter.variable,
                parameter.state,
                tuple(value for _, value in parameter.parents),
            )
            for parameter in model.parameters
        ]
        self.rows: list[tuple[int, list[int]]] = []
        for node in model.variables:
            for given in itertools.product(
                *(range(model.cards[parent]) for parent in model.parents[node])
            ):
                reference = entry(node, 0, given)
                others = [
                    entry(node, state, given)
                    for state in range(1, model.cards[node])
                ]
                self.rows.append((reference, others))
        self.size = len(ids)
        # One factor list per full joint state, latent states included; the
        # observed state it projects to is ``model.projection``.
        self.factors: list[list[int]] = []
        for state in model.full_states:
            factors = []
            for node in model.variables:
                given = tuple(
                    state[model.position[parent]]
                    for parent in model.parents[node]
                )
                factors.append(ids[(node, state[model.position[node]], given)])
            self.factors.append(factors)
        self.observed = model.size
        self.projection = model.projection
        position = model.position[treatment]
        self.target = [
            [f for i, f in enumerate(self.factors[j]) if i != position]
            for j, state in enumerate(model.full_states)
            if state[position] == t and state[model.position[outcome]] == y
        ]

    def point(
        self, eta: Sequence[int], modulus: int | None = None
    ) -> tuple[list[int], int]:
        """Return ``(p_G(eta), theta_G(eta))`` for free values ``eta``."""
        values = [0] * self.size
        for index, value in zip(self.free, eta, strict=True):
            values[index] = value
        for reference, others in self.rows:
            values[reference] = 1 - sum(values[i] for i in others)
        p = [0] * self.observed
        for j, factors in zip(self.projection, self.factors, strict=True):
            p[j] += _product(values, factors, modulus)
        theta = sum(_product(values, f, modulus) for f in self.target)
        if modulus is not None:
            p = [value % modulus for value in p]
            theta %= modulus
        return p, theta


def _product(
    values: list[int], indices: list[int], modulus: int | None
) -> int:
    result = 1
    for index in indices:
        result *= values[index]
        if modulus is not None:
            result %= modulus
    return result


class FormEvaluator:
    """Evaluate every element of a :class:`HomogeneousBasis` at ``p``."""

    def __init__(self, basis: HomogeneousBasis) -> None:
        self.basis = basis
        self.levels: list[tuple[list[int], list[int]]] = []
        previous: dict[Monomial, int] = {(): 0}
        for degree in range(1, basis.k + 1):
            prefixes: list[int] = []
            last: list[int] = []
            current: dict[Monomial, int] = {}
            for monomial in itertools.combinations_with_replacement(
                range(basis.N), degree
            ):
                current[monomial] = len(prefixes)
                prefixes.append(previous[monomial[:-1]])
                last.append(monomial[-1])
            self.levels.append((prefixes, last))
            previous = current
        self.group: list[int] | None = None
        if basis.symmetric:
            group = [0] * len(previous)
            for g, members in enumerate(basis.groups):
                for monomial in members:
                    group[previous[monomial]] = g
            self.group = group

    def values(
        self, p: Sequence[int], modulus: int | None = None
    ) -> list[int]:
        """Return the value of every basis element at ``p``."""
        current = [1]
        for prefixes, last in self.levels:
            if modulus is None:
                current = [
                    current[i] * p[v]
                    for i, v in zip(prefixes, last, strict=True)
                ]
            else:
                current = [
                    current[i] * p[v] % modulus
                    for i, v in zip(prefixes, last, strict=True)
                ]
        if self.group is None:
            return current
        totals = [0] * self.basis.size
        for g, value in zip(self.group, current, strict=True):
            totals[g] += value
        if modulus is not None:
            totals = [value % modulus for value in totals]
        return totals


@dataclass(frozen=True)
class EvaluationSpace:
    """Valid formulas of degree ``k`` found by point evaluation.

    Vectors are in the grouped homogeneous basis ``basis``. With symmetry
    they span the formulas invariant under state relabeling; otherwise
    they span all of them.

    :param model: The CPT parameterization of ``G``.
    :param treatment: ``T``.
    :param outcome: ``Y``.
    :param y: The outcome state.
    :param t: The treatment state.
    :param k: The degree.
    :param basis: The basis of degree-``k`` forms.
    :param kernel_basis: A basis of the valid pairs ``(a; b)``.
    :param vanishing_basis: A basis of the forms vanishing on the model.
    :param formulas: A basis of the admissible complement, as formulas.
    :param primes: Number of primes used.
    :param points: Evaluation points per prime.
    """

    model: DiscreteModel
    treatment: str
    outcome: str
    y: int
    t: int
    k: int
    basis: HomogeneousBasis
    kernel_basis: tuple[Vector, ...]
    vanishing_basis: tuple[Vector, ...]
    formulas: tuple[RationalFormula, ...]
    primes: int
    points: int

    def contains(
        self,
        a: Sequence[int],
        b: Sequence[int],
        points: int = 3,
        seed: int = 0,
    ) -> bool:
        """Check ``A(p_G) = theta B(p_G)`` exactly at random points."""
        evaluator = PointEvaluator(
            self.model, self.treatment, self.outcome, self.y, self.t
        )
        forms = FormEvaluator(self.basis)
        rng = random.Random(seed)
        for _ in range(points):
            eta = [rng.randrange(1, 2**32) for _ in evaluator.free]
            p, theta = evaluator.point(eta)
            values = forms.values(p)
            if _dot(a, values) != theta * _dot(b, values):
                return False
        return True


def solve_by_evaluation(
    model: DiscreteModel,
    treatment: str,
    outcome: str,
    y: int,
    t: int,
    k: int,
    symmetry: bool = False,
    seed: int = 0,
    slack: int = 10,
    verify_points: int = 2,
    max_primes: int = 8,
) -> EvaluationSpace:
    """Compute the valid formulas of degree ``k`` by point evaluation.

    :param symmetry: Restrict to formulas invariant under relabeling the
        states of variables other than ``T`` and ``Y`` (and the states of
        ``T`` other than ``t``, and of ``Y`` other than ``y``).
    :param seed: Seed of the random points.
    :param slack: Extra points beyond the number of unknowns.
    :param verify_points: Fresh integer points for the exact check.
    :param max_primes: Primes to try before giving up.
    :raises ValueError: If the query is not well formed or ``k < 0``.
    :raises RuntimeError: If no lift passes the check within
        ``max_primes`` primes.
    """
    if k < 0:
        raise ValueError("The degree bound must be non-negative.")
    evaluator = PointEvaluator(model, treatment, outcome, y, t)
    basis = homogeneous_basis(model, treatment, outcome, y, t, k, symmetry)
    forms = FormEvaluator(basis)
    rng = random.Random(seed)
    width = basis.size
    rows = 2 * width + slack
    results: list[tuple[Rows, Rows, Rows]] = []
    moduli: list[int] = []
    best: tuple[int, ...] | None = None
    used = 0
    for prime in primes(max_primes):
        used += 1
        result = _modular(evaluator, forms, prime, rows, rng)
        signature = _signature(result)
        if best is None or signature < best:
            best, results, moduli = signature, [], []
        if signature != best:
            continue
        results.append(result)
        moduli.append(prime)
        lifted = _lift(results, moduli)
        if lifted is None:
            continue
        kernel, vanishing, complement = lifted
        if _verified(
            evaluator,
            forms,
            kernel,
            vanishing,
            complement,
            width,
            rng,
            verify_points,
        ):
            labels = tuple(model.state_label(j) for j in range(model.size))
            formulas = []
            for vector in complement:
                integers = _scale_pair(vector, width)
                formulas.append(
                    RationalFormula(
                        integers[:width],
                        integers[width:],
                        basis.representatives,
                        labels,
                        basis.groups if basis.symmetric else None,
                        homogeneous=True,
                    )
                )
            return EvaluationSpace(
                model,
                treatment,
                outcome,
                y,
                t,
                k,
                basis,
                tuple(_primitive(v) for v in kernel),
                tuple(_primitive(v) for v in vanishing),
                tuple(formulas),
                used,
                rows,
            )
    raise RuntimeError(f"No verified lift within {max_primes} primes.")


def _modular(
    evaluator: PointEvaluator,
    forms: FormEvaluator,
    prime: int,
    rows: int,
    rng: random.Random,
) -> tuple[Rows, Rows, Rows]:
    """Return the echelon bases of ``K``, ``ker C`` and ``W`` mod ``prime``."""
    width = forms.basis.size
    full: list[int] = []
    left: list[int] = []
    for _ in range(rows):
        eta = [rng.randrange(prime) for _ in evaluator.free]
        p, theta = evaluator.point(eta, prime)
        values = forms.values(p, prime)
        full.extend(values)
        full.extend((-theta * value) % prime for value in values)
        left.extend(values)
    kernel = _echelon_nullspace(nmod_mat(rows, 2 * width, full, prime), prime)
    vanishing = _echelon_nullspace(nmod_mat(rows, width, left, prime), prime)
    reduced = [
        _reduce(row[:width], vanishing, prime)
        + _reduce(row[width:], vanishing, prime)
        for row in kernel
    ]
    complement = _echelon(reduced, 2 * width, prime)
    return kernel, vanishing, complement


def _echelon_nullspace(matrix: nmod_mat, prime: int) -> Rows:
    basis, nullity = matrix.nullspace()
    if nullity == 0:
        return []
    table = basis.tolist()
    columns = [[int(row[j]) for row in table] for j in range(nullity)]
    return _echelon(columns, matrix.ncols(), prime)


def _echelon(vectors: Rows, width: int, prime: int) -> Rows:
    if not vectors:
        return []
    flat = [value for vector in vectors for value in vector]
    echelon, rank = nmod_mat(len(vectors), width, flat, prime).rref()
    table = echelon.tolist()
    return [[int(value) for value in table[i]] for i in range(rank)]


def _reduce(vector: list[int], echelon: Rows, prime: int) -> list[int]:
    vector = list(vector)
    for row in echelon:
        pivot = next(j for j, value in enumerate(row) if value)
        factor = vector[pivot]
        if factor:
            vector = [
                (v - factor * r) % prime
                for v, r in zip(vector, row, strict=True)
            ]
    return vector


def _signature(result: tuple[Rows, Rows, Rows]) -> tuple[int, ...]:
    """Order results so that the smallest kernels, the likely ones, win."""
    sizes = tuple(len(rows) for rows in result)
    pivots = tuple(
        next(j for j, value in enumerate(row) if value)
        for rows in result
        for row in rows
    )
    return sizes + pivots


def _lift(
    results: list[tuple[Rows, Rows, Rows]], moduli: list[int]
) -> tuple[list[list[fmpq]], ...] | None:
    """Combine residues by CRT and reconstruct rationals, or ``None``."""
    modulus = math.prod(moduli)
    lifted = []
    for part in range(3):
        matrices = [result[part] for result in results]
        rows = []
        for i in range(len(matrices[0])):
            row = []
            for j in range(len(matrices[0][i])):
                residue = _crt([m[i][j] for m in matrices], moduli)
                value = rational_reconstruction(residue, modulus)
                if value is None:
                    return None
                row.append(value)
            rows.append(row)
        lifted.append(rows)
    return tuple(lifted)


def _crt(residues: list[int], moduli: list[int]) -> int:
    value, modulus = residues[0], moduli[0]
    for residue, prime in zip(residues[1:], moduli[1:], strict=True):
        step = (residue - value) * pow(modulus, -1, prime) % prime
        value += modulus * step
        modulus *= prime
    return value % modulus


def rational_reconstruction(residue: int, modulus: int) -> fmpq | None:
    """Return ``a / b`` congruent to ``residue`` with small ``|a|, b``.

    Both ``|a|`` and ``b`` are at most ``sqrt(modulus / 2)``; the fraction
    is unique when it exists. Returns ``None`` when there is none.
    """
    bound = math.isqrt(modulus // 2)
    r0, r1 = modulus, residue % modulus
    s0, s1 = 0, 1
    while r1 > bound:
        quotient = r0 // r1
        r0, r1 = r1, r0 - quotient * r1
        s0, s1 = s1, s0 - quotient * s1
    if s1 == 0 or abs(s1) > bound or math.gcd(r1, s1) != 1:
        return None
    if s1 < 0:
        r1, s1 = -r1, -s1
    return fmpq(r1, s1)


def _verified(
    evaluator: PointEvaluator,
    forms: FormEvaluator,
    kernel: list[list[fmpq]],
    vanishing: list[list[fmpq]],
    complement: list[list[fmpq]],
    width: int,
    rng: random.Random,
    points: int,
) -> bool:
    """Check every lifted vector exactly at fresh integer points."""
    pairs = [_scale_pair(v, width) for v in kernel + complement]
    forms_zero = [_primitive(v) for v in vanishing]
    nonzero = [False] * len(complement)
    for _ in range(points):
        eta = [rng.randrange(1, 2**32) for _ in evaluator.free]
        p, theta = evaluator.point(eta)
        values = forms.values(p)
        for pair in pairs:
            a, b = pair[:width], pair[width:]
            if _dot(a, values) != theta * _dot(b, values):
                return False
        for form in forms_zero:
            if _dot(form, values) != 0:
                return False
        for i, pair in enumerate(pairs[len(kernel) :]):
            if _dot(pair[width:], values) != 0:
                nonzero[i] = True
    return all(nonzero)


def _dot(coefficients: Sequence[int], values: Sequence[int]) -> int:
    return sum(c * v for c, v in zip(coefficients, values, strict=True) if c)
