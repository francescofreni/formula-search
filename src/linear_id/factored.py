"""Evaluate factored formulas on batches of points, modularly or exactly.

A formula is an ``id_formulas`` expression (``Prob``, ``Product``, ``Sum``,
``Ratio``). It is evaluated on ``r`` points at once. Each point is a joint
distribution stored as an array of shape ``(r, c_1, ..., c_d)`` over the
observed variables in model order; latent variables of the model are
summed out when the points are drawn. Marginals are sums over axes, so a
formula is never expanded into monomials.

Points come from the CPT parameterization ``p_G(eta)``, with the reference
state of each CPT row equal to ``1 - sum`` of the others, so every row sums
to one and so does the joint. Latent variables are exogenous, so each is
summed out of the product of the tables that mention it only (variable
elimination); the joint over all variables is never built. Arithmetic is either modulo a prime below
``2^31`` (``int64`` arrays) or exact (object arrays of ``fmpq``).

Degree bounds in ``eta`` for the Schwartz-Zippel lemma are tracked by
:func:`degree`.
"""

from __future__ import annotations

import random
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from typing import Any

import numpy as np
from flint import fmpq
from id_formulas.expressions import Expr, Prob, Product, Ratio, Sum

from linear_id.model import DiscreteModel

# numpy arrays: int64 under modular arithmetic, fmpq objects when exact.
Array = Any


@dataclass(frozen=True)
class Table:
    """Values of a sub-expression at every point and every free state.

    :param variables: Free variables, in model order.
    :param values: Shape ``(r, cards of variables...)``.
    :param ok: Shape ``(r,)``; false where a denominator vanished.
    """

    variables: tuple[str, ...]
    values: Array
    ok: Array


class Arithmetic:
    """Modular (``modulus`` given) or exact (``modulus`` is ``None``)."""

    def __init__(self, modulus: int | None) -> None:
        if modulus is not None and modulus >= 2**31:
            raise ValueError("Use a prime below 2^31 for int64 arithmetic.")
        self.modulus = modulus

    def mul(self, a: Array, b: Array) -> Array:
        if self.modulus is None:
            return a * b
        return (a * b) % self.modulus

    def add(self, a: Array, b: Array) -> Array:
        if self.modulus is None:
            return a + b
        return (a + b) % self.modulus

    def sub(self, a: Array, b: Array) -> Array:
        if self.modulus is None:
            return a - b
        return (a - b) % self.modulus

    def total(self, a: Array, axes: tuple[int, ...]) -> Array:
        if not axes:
            return a
        if self.modulus is None:
            return np.sum(a, axis=axes)
        return np.sum(a, axis=axes) % self.modulus

    def scale(self, a: Array, factor: int) -> Array:
        if self.modulus is None:
            return a * fmpq(factor)
        return (a * (factor % self.modulus)) % self.modulus

    def zero(self, a: Array) -> Array:
        if self.modulus is None:
            return np.vectorize(lambda v: v == 0, otypes=[bool])(a)
        return a == 0

    def inverse(self, a: Array) -> tuple[Array, Array]:
        """Return ``1 / a`` with zeros replaced by one, and the zero mask."""
        zero = self.zero(a)
        if self.modulus is None:
            one: Any = fmpq(1)
            safe = np.where(zero, one, a)
            return np.vectorize(lambda v: 1 / v, otypes=[object])(safe), zero
        safe = np.where(zero, 1, a)
        return _power(safe, self.modulus - 2, self.modulus), zero


def _power(base: Array, exponent: int, modulus: int) -> Array:
    result = np.ones_like(base)
    base = base % modulus
    while exponent:
        if exponent & 1:
            result = (result * base) % modulus
        base = (base * base) % modulus
        exponent >>= 1
    return result


class Points:
    """A batch of joint distributions and the formulas' values on them.

    :param model: The variables and their cardinalities.
    :param joint: Shape ``(r, c_1, ..., c_d)``, summing to one at each point.
    :param arithmetic: Modular or exact arithmetic.
    """

    def __init__(
        self, model: DiscreteModel, joint: Array, arithmetic: Arithmetic
    ) -> None:
        self.model = model
        self.joint = joint
        self.arithmetic = arithmetic
        self.count = joint.shape[0]
        self._marginals: dict[frozenset[str], Table] = {}

    def marginal(self, variables: frozenset[str]) -> Table:
        """Return ``P(x_A)`` over the variables ``A``, cached."""
        if variables not in self._marginals:
            keep = [self.model.index[v] for v in variables]
            axes = tuple(
                1 + i for i in range(len(self.model.nodes)) if i not in keep
            )
            values = self.arithmetic.total(self.joint, axes)
            order = tuple(v for v in self.model.nodes if v in variables)
            ok = np.ones(self.count, dtype=bool)
            self._marginals[variables] = Table(order, values, ok)
        return self._marginals[variables]

    def evaluate(
        self, expr: Expr, fixed: Mapping[str, int]
    ) -> tuple[Array, Array]:
        """Return the values of a formula with no other free variables.

        :param fixed: Values of the free variables, such as ``T`` and ``Y``.
        :returns: Values of shape ``(r,)`` and a mask of the points where no
            denominator vanished.
        :raises ValueError: If a free variable is not fixed.
        """
        table = self._evaluate(expr, dict(fixed))
        if table.variables:
            raise ValueError(f"Free variables {table.variables} not fixed.")
        return table.values, table.ok

    def _evaluate(self, expr: Expr, fixed: dict[str, int]) -> Table:
        if isinstance(expr, Prob):
            joint = self._slice(self.marginal(expr.target | expr.given), fixed)
            if not expr.given:
                return joint
            given = self._slice(self.marginal(expr.given), fixed)
            return self._divide(joint, given)
        if isinstance(expr, Product):
            tables = [self._evaluate(f, fixed) for f in expr.factors]
            result = tables[0]
            for table in tables[1:]:
                result = self._multiply(result, table)
            return result
        if isinstance(expr, Sum):
            inner = {v: x for v, x in fixed.items() if v not in expr.over}
            body = self._evaluate(expr.body, inner)
            axes = tuple(
                1 + i for i, v in enumerate(body.variables) if v in expr.over
            )
            values = self.arithmetic.total(body.values, axes)
            factor = 1
            for v in expr.over:
                if v not in body.variables:
                    factor *= self.model.cards[v]
            if factor != 1:
                values = self.arithmetic.scale(values, factor)
            rest = tuple(v for v in body.variables if v not in expr.over)
            return Table(rest, values, body.ok)
        if isinstance(expr, Ratio):
            numerator = self._evaluate(expr.numerator, fixed)
            denominator = self._evaluate(expr.denominator, fixed)
            return self._divide(numerator, denominator)
        raise TypeError(f"Not an expression: {expr!r}")

    def _slice(self, table: Table, fixed: Mapping[str, int]) -> Table:
        index: list[object] = [slice(None)]
        rest = []
        for v in table.variables:
            if v in fixed:
                index.append(fixed[v])
            else:
                index.append(slice(None))
                rest.append(v)
        return Table(tuple(rest), table.values[tuple(index)], table.ok)

    def _align(self, table: Table, variables: tuple[str, ...]) -> Array:
        """Insert unit axes so the table broadcasts over ``variables``."""
        shape = [self.count]
        for v in variables:
            shape.append(self.model.cards[v] if v in table.variables else 1)
        return table.values.reshape(shape)

    def _union(self, a: Table, b: Table) -> tuple[str, ...]:
        both = set(a.variables) | set(b.variables)
        return tuple(v for v in self.model.nodes if v in both)

    def _multiply(self, a: Table, b: Table) -> Table:
        variables = self._union(a, b)
        values = self.arithmetic.mul(
            self._align(a, variables), self._align(b, variables)
        )
        return Table(variables, values, a.ok & b.ok)

    def _divide(self, a: Table, b: Table) -> Table:
        inverse, zero = self.arithmetic.inverse(b.values)
        bad = zero.reshape(self.count, -1).any(axis=1)
        reciprocal = Table(b.variables, inverse, b.ok & ~bad)
        return self._multiply(a, reciprocal)


@dataclass(frozen=True)
class ModelBatch:
    """Model points ``p_G(eta)`` with their targets ``theta_G(eta; y, t)``.

    :param points: The joint distributions.
    :param theta: ``P(Y=y | do(T=t))`` at each point, shape ``(r,)``.
    :param eta: The free CPT values of each point, in parameter order.
    """

    points: Points
    theta: Array
    eta: tuple[tuple[int, ...], ...]


def _cpt_tables(
    model: DiscreteModel, free: Array, arithmetic: Arithmetic
) -> dict[str, Array]:
    """Return each node's CPT as shape ``(r, parent cards..., card)``."""
    r = free.shape[0]
    columns = {
        (p.variable, p.state, tuple(value for _, value in p.parents)): j
        for j, p in enumerate(model.parameters)
    }
    tables = {}
    for node in model.variables:
        parents = model.parents[node]
        shape = [model.cards[u] for u in parents]
        card = model.cards[node]
        if arithmetic.modulus is None:
            table = np.empty([r, *shape, card], dtype=object)
        else:
            table = np.zeros([r, *shape, card], dtype=np.int64)
        for given in np.ndindex(*shape):
            rest = None
            for state in range(1, card):
                column = free[:, columns[(node, state, tuple(given))]]
                table[(slice(None), *given, state)] = column
                rest = column if rest is None else arithmetic.add(rest, column)
            assert rest is not None
            one = (
                np.full(r, fmpq(1), dtype=object)
                if arithmetic.modulus is None
                else np.ones(r, dtype=np.int64)
            )
            table[(slice(None), *given, 0)] = arithmetic.sub(one, rest)
        tables[node] = table
    return tables


def _broadcast(model: DiscreteModel, node: str, table: Array) -> Array:
    """Reorder a CPT's axes to variable order and add unit axes."""
    positions = [model.position[u] for u in model.parents[node]]
    positions.append(model.position[node])
    order = sorted(range(len(positions)), key=lambda i: positions[i])
    moved = np.transpose(table, [0, *(1 + i for i in order)])
    shape = [table.shape[0]] + [1] * len(model.variables)
    for i in order:
        shape[1 + positions[i]] = table.shape[1 + i]
    return moved.reshape(shape)


def _product(
    model: DiscreteModel,
    tables: Mapping[str, Array],
    arithmetic: Arithmetic,
    skip: str | None = None,
) -> Array:
    r = next(iter(tables.values())).shape[0]
    full = [r] + [model.cards[v] for v in model.variables]
    if arithmetic.modulus is None:
        result = np.full(full, fmpq(1), dtype=object)
    else:
        result = np.ones(full, dtype=np.int64)
    for node in model.variables:
        if node != skip:
            result = arithmetic.mul(
                result, _broadcast(model, node, tables[node])
            )
    return result


#: The largest table, in cells per point, that latent elimination builds.
MAX_CELLS = 5 * 10**7


@dataclass(frozen=True)
class _Factor:
    """A table over named variables.

    :param axes: The variables, in model order.
    :param values: Shape ``(r, cards of axes...)``.
    """

    axes: tuple[str, ...]
    values: Array


def _cells(model: DiscreteModel, axes: set[str] | tuple[str, ...]) -> int:
    cells = 1
    for v in axes:
        cells *= model.cards[v]
    return cells


def elimination_order(
    model: DiscreteModel,
    skip: str | None = None,
    fixed: Sequence[str] = (),
) -> tuple[tuple[str, ...], int]:
    """Return the order in which latents are summed out, and the cells per
    point of the largest table built on the way.

    Each step sums out the latent whose tables span the fewest cells.
    ``skip`` names a variable whose table is left out and ``fixed`` the
    variables set to one state, as for ``theta``.

    :raises ValueError: If some table would exceed :data:`MAX_CELLS`.
    """
    scopes = [
        set(model.parents[v]) | {v} for v in model.variables if v != skip
    ]
    scopes = [scope - set(fixed) for scope in scopes]
    remaining = set(model.latent)
    order: list[str] = []
    largest = max((_cells(model, scope) for scope in scopes), default=1)
    while remaining:
        latent = min(
            remaining,
            key=lambda u: (
                _cells(model, _span(scopes, u)),
                model.position[u],
            ),
        )
        union = _span(scopes, latent)
        largest = max(largest, _cells(model, union))
        scopes = [s for s in scopes if latent not in s] + [union - {latent}]
        remaining.discard(latent)
        order.append(latent)
    observed = set().union(*scopes) if scopes else set()
    largest = max(largest, _cells(model, observed))
    if largest > MAX_CELLS:
        raise ValueError(
            f"Latent elimination needs a table of {largest} cells per point "
            f"(at most {MAX_CELLS})."
        )
    return tuple(order), largest


def _span(scopes: list[set[str]], variable: str) -> set[str]:
    """The variables of the scopes that contain ``variable``."""
    return set().union(*(s for s in scopes if variable in s))


def _ones(arithmetic: Arithmetic, shape: list[int]) -> Array:
    if arithmetic.modulus is None:
        return np.full(shape, fmpq(1), dtype=object)
    return np.ones(shape, dtype=np.int64)


def _cpt_factor(model: DiscreteModel, node: str, table: Array) -> _Factor:
    """A CPT of shape ``(r, parent cards..., card)`` as a factor."""
    names = [*model.parents[node], node]
    order = sorted(range(len(names)), key=lambda i: model.position[names[i]])
    return _Factor(
        tuple(names[i] for i in order),
        np.transpose(table, [0, *(1 + i for i in order)]),
    )


def _fix(factor: _Factor, variable: str, value: int) -> _Factor:
    axis = factor.axes.index(variable)
    index: list[object] = [slice(None)] * factor.values.ndim
    index[1 + axis] = value
    return _Factor(
        factor.axes[:axis] + factor.axes[axis + 1 :],
        factor.values[tuple(index)],
    )


def _multiply(
    model: DiscreteModel, factors: Sequence[_Factor], arithmetic: Arithmetic
) -> _Factor:
    axes = tuple(
        sorted(
            set().union(*(f.axes for f in factors)),
            key=model.position.__getitem__,
        )
    )
    r = factors[0].values.shape[0]
    result = _ones(arithmetic, [r, *(model.cards[v] for v in axes)])
    for factor in factors:
        shape = [r] + [model.cards[v] if v in factor.axes else 1 for v in axes]
        result = arithmetic.mul(result, factor.values.reshape(shape))
    return _Factor(axes, result)


def _sum_out(
    factor: _Factor, variable: str, arithmetic: Arithmetic
) -> _Factor:
    axis = factor.axes.index(variable)
    return _Factor(
        factor.axes[:axis] + factor.axes[axis + 1 :],
        arithmetic.total(factor.values, (1 + axis,)),
    )


def _eliminate(
    model: DiscreteModel,
    tables: Mapping[str, Array],
    arithmetic: Arithmetic,
    skip: str | None = None,
    fixed: Mapping[str, int] | None = None,
) -> _Factor:
    """The product of the CPTs (without ``skip``'s, with ``fixed``
    variables at their states) with every latent summed out."""
    fixed = dict(fixed or {})
    order, _ = elimination_order(model, skip, tuple(fixed))
    factors = []
    for node in model.variables:
        if node == skip:
            continue
        factor = _cpt_factor(model, node, tables[node])
        for variable, value in fixed.items():
            if variable in factor.axes:
                factor = _fix(factor, variable, value)
        factors.append(factor)
    for latent in order:
        touching = [f for f in factors if latent in f.axes]
        factors = [f for f in factors if latent not in f.axes]
        factors.append(
            _sum_out(
                _multiply(model, touching, arithmetic), latent, arithmetic
            )
        )
    return _multiply(model, factors, arithmetic)


def model_batch(
    model: DiscreteModel,
    treatment: str,
    outcome: str,
    y: int,
    t: int,
    count: int,
    rng: random.Random,
    modulus: int | None,
    bits: int = 32,
) -> ModelBatch:
    """Draw ``count`` model points with random free CPT values.

    Modular points draw values in ``[0, modulus)``; exact points draw
    integers in ``[1, 2^bits]``. The identity ``F(p_G) = theta`` is a
    polynomial identity in ``eta``, so integer points are as good as points
    inside the simplex.
    """
    width = len(model.parameters)
    if modulus is None:
        raw = [
            tuple(rng.randint(1, 2**bits) for _ in range(width))
            for _ in range(count)
        ]
    else:
        raw = [
            tuple(rng.randrange(modulus) for _ in range(width))
            for _ in range(count)
        ]
    return model_batch_at(model, treatment, outcome, y, t, raw, modulus)


def model_batch_at(
    model: DiscreteModel,
    treatment: str,
    outcome: str,
    y: int,
    t: int,
    rows: Sequence[tuple[int, ...]],
    modulus: int | None,
) -> ModelBatch:
    """Return the model points at the given free CPT values.

    :param rows: One tuple of free values per point, in parameter order.
    """
    model.check_query(treatment, outcome, y, t)
    arithmetic = Arithmetic(modulus)
    count = len(rows)
    width = len(model.parameters)
    raw = [tuple(row) for row in rows]
    if modulus is None:
        free = np.empty((count, width), dtype=object)
        for i, row in enumerate(raw):
            for j, value in enumerate(row):
                free[i, j] = fmpq(value)
    else:
        free = np.array(raw, dtype=np.int64).reshape(count, width) % modulus
    tables = _cpt_tables(model, free, arithmetic)
    if model.latent:
        joint = _eliminate(model, tables, arithmetic)
        assert joint.axes == model.nodes
        mutilated = _eliminate(
            model,
            tables,
            arithmetic,
            skip=treatment,
            fixed={treatment: t, outcome: y},
        ).values
        theta = arithmetic.total(mutilated, tuple(range(1, mutilated.ndim)))
        return ModelBatch(
            Points(model, joint.values, arithmetic), theta, tuple(raw)
        )
    joint = _product(model, tables, arithmetic)
    mutilated = _product(model, tables, arithmetic, skip=treatment)
    index: list[object] = [slice(None)]
    for v in model.variables:
        if v == treatment:
            index.append(t)
        elif v == outcome:
            index.append(y)
        else:
            index.append(slice(None))
    sliced = mutilated[tuple(index)]
    theta = arithmetic.total(sliced, tuple(range(1, sliced.ndim)))
    return ModelBatch(Points(model, joint, arithmetic), theta, tuple(raw))


def generic_points(
    model: DiscreteModel,
    count: int,
    rng: random.Random,
    modulus: int | None,
    bits: int = 32,
) -> Points:
    """Draw ``count`` arbitrary joint distributions.

    These points cover the whole simplex, not only the model, so they
    detect combinations that vanish identically as functions. Modular
    points draw cells in ``[1, modulus)``; exact points draw integers in
    ``[1, 2^bits]``. Each joint is divided by its total.
    """
    arithmetic = Arithmetic(modulus)
    shape = [count] + [model.cards[v] for v in model.nodes]
    size = int(np.prod(shape))
    if modulus is None:
        raw = np.empty(size, dtype=object)
        for i in range(size):
            raw[i] = fmpq(rng.randint(1, 2**bits))
        raw = raw.reshape(shape)
    else:
        raw = np.array(
            [rng.randrange(1, modulus) for _ in range(size)], dtype=np.int64
        ).reshape(shape)
    total = arithmetic.total(raw, tuple(range(1, raw.ndim)))
    inverse, zero = arithmetic.inverse(total)
    if zero.any():
        raise ArithmeticError("A random joint summed to zero; reseed.")
    joint = arithmetic.mul(
        raw, inverse.reshape([count] + [1] * (raw.ndim - 1))
    )
    return Points(model, joint, arithmetic)


def degree(expr: Expr, model: DiscreteModel) -> tuple[int, int]:
    """Bound the ``eta``-degrees of a formula's numerator and denominator.

    Every marginal of ``p_G(eta)`` has degree at most ``d``, the number of
    variables, latent ones included. Sums over ``s`` states combine
    fractions with different denominators, so the bound of ``(n, m)``
    becomes ``(n + (s - 1) m, s m)``.
    """
    return _degree(expr, model, len(model.variables))


def p_degree(expr: Expr, model: DiscreteModel) -> int:
    """Bound the degree in ``p`` of a formula's numerator and denominator.

    This is :func:`degree` with every marginal of degree one. A formula
    ``A / B`` with ``deg A, deg B <= k`` equals a ratio of degree-``k``
    forms on the simplex.
    """
    return max(_degree(expr, model, 1))


def _degree(expr: Expr, model: DiscreteModel, d: int) -> tuple[int, int]:
    if isinstance(expr, Prob):
        return (d, d) if expr.given else (d, 0)
    if isinstance(expr, Product):
        parts = [_degree(f, model, d) for f in expr.factors]
        return sum(n for n, _ in parts), sum(m for _, m in parts)
    if isinstance(expr, Sum):
        n, m = _degree(expr.body, model, d)
        s = 1
        for v in expr.over:
            s *= model.cards[v]
        return n + (s - 1) * m, s * m
    if isinstance(expr, Ratio):
        n1, m1 = _degree(expr.numerator, model, d)
        n2, m2 = _degree(expr.denominator, model, d)
        return n1 + m2, m1 + n2
    raise TypeError(f"Not an expression: {expr!r}")


def mismatch_degree(expr: Expr, model: DiscreteModel) -> int:
    """Bound the degree of the numerator of ``F(p_G(eta)) - theta(eta)``."""
    n, m = degree(expr, model)
    return max(n, m + len(model.variables))


def small_primes(count: int) -> list[int]:
    """Return the ``count`` largest primes below ``2^31``."""
    from flint import fmpz

    found: list[int] = []
    candidate = 2**31 - 1
    while len(found) < count:
        if fmpz(candidate).is_prime():
            found.append(candidate)
        candidate -= 2
    return found
