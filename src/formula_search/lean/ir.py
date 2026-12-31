"""Formulas as terms of ``DoCalc.Expr``, the formula type of PearlDoCalculus.

The Lean type has five constructors: ``prob Y Z X`` for ``P(Y | Z, do(X))``,
``one``, ``mul``, ``div``, and ``sum S e``. An expression is read at one
assignment of all variables, and ``sum S e`` rebinds the variables of ``S``
inside ``e``, as :class:`formula_search.expression.Sum` does. This module
mirrors the observational part of that type, translates hiprof formulas and
:mod:`formula_search.expression` kernels into it without any search, and
writes the terms in Lean syntax.

The translation is literal. A product keeps its factors, a marginalisation
its variables, and an internal conditional division ``icd_{C | I} { E }``
becomes ``E / sum_{A} { E }`` for the other outputs ``A`` of ``E``. A summed
copy such as ``T'`` becomes ``T`` bound by its sum. The one change of shape
serves such copies: a sum whose scope reads two versions of a variable is
moved inside the product, onto the factors that read the summed version.
:func:`to_hiprof` writes a term back in hiprof's syntax, so that the two
formulas can be compared.

Where no sum can move, as in ``sum_{X', Z, Z'} { p(X', Z) p(Z' | X') ... }``,
whose two terms need both ``Z`` and ``Z'``, the formula has no term of
``DoCalc.Expr``. It is then translated with *versions*: each copy keeps its
name, ``Z'`` is version 1 of ``Z``, and the Lean term is a ``VExpr`` of
``versions.lean``, whose terms say which version of each variable they
read. :func:`lowered` returns to names alone once every scope reads one
version of each variable.
"""

from __future__ import annotations

import itertools
from collections import Counter
from collections.abc import Iterable, Iterator, Mapping
from dataclasses import dataclass
from functools import cache
from typing import TypeAlias

from hiprof.formula import parse_and_validate
from hiprof.formula.formula import (
    BaseKernel,
    Formula,
    InternalConditionalDivision,
    Marginalisation,
    Variable,
)
from hiprof.formula.formula import Product as HiprofProduct

from ..expression import ICD, Expression, Product, Term
from ..expression import Sum as ExpressionSum


class UnsupportedFormula(ValueError):
    """The formula has no literal translation into a Lean term."""


class VersionClash(UnsupportedFormula):
    """A scope reads two versions of a variable, so the formula needs them."""


def base(name: str) -> str:
    """Return the variable that ``name`` is a version of."""
    return name.partition("'")[0]


def version(name: str) -> int:
    """Return 0 for a variable, 1 for ``X'``, and ``k + 1`` for ``X'k``."""
    _, prime, index = name.partition("'")
    return int(index or 0) + 1 if prime else 0


@dataclass(frozen=True)
class Prob:
    """The observational term ``P(outputs | inputs)``."""

    outputs: frozenset[str]
    inputs: frozenset[str] = frozenset()


@dataclass(frozen=True)
class One:
    """The constant one, the empty product."""


@dataclass(frozen=True)
class Mul:
    left: LeanExpr
    right: LeanExpr


@dataclass(frozen=True)
class Div:
    numerator: LeanExpr
    denominator: LeanExpr


@dataclass(frozen=True)
class Sum:
    """The sum of ``body`` over all values of ``variables``."""

    variables: frozenset[str]
    body: LeanExpr


LeanExpr: TypeAlias = Prob | One | Mul | Div | Sum


@dataclass(frozen=True)
class Signature:
    """A formula read as a kernel of ``outputs`` given ``inputs``."""

    outputs: frozenset[str]
    inputs: frozenset[str]


@cache
def signature(expr: LeanExpr) -> Signature | None:
    """Return the kernel that the shape of ``expr`` denotes, if it has one.

    A product is a kernel of the outputs of its factors, which must not
    repeat; a sum removes outputs; and a quotient ``a / b`` is the kernel of
    the outputs of ``a`` that ``b`` lacks, given those of ``b``.
    """
    if isinstance(expr, Prob):
        return Signature(expr.outputs, expr.inputs)
    if isinstance(expr, One):
        return Signature(frozenset(), frozenset())
    if isinstance(expr, Sum):
        body = signature(expr.body)
        if body is None or not expr.variables <= body.outputs:
            return None
        return Signature(body.outputs - expr.variables, body.inputs)
    if isinstance(expr, Mul):
        left, right = signature(expr.left), signature(expr.right)
        if left is None or right is None or left.outputs & right.outputs:
            return None
        outputs = left.outputs | right.outputs
        return Signature(outputs, (left.inputs | right.inputs) - outputs)
    top, bottom = signature(expr.numerator), signature(expr.denominator)
    if top is None or bottom is None or not bottom.outputs < top.outputs:
        return None
    return Signature(
        top.outputs - bottom.outputs,
        top.inputs | bottom.inputs | bottom.outputs,
    )


def factors(expr: LeanExpr) -> tuple[LeanExpr, ...]:
    """Return the factors of a product in order, as ``CausalLean.factors``."""
    if isinstance(expr, Mul):
        return factors(expr.left) + factors(expr.right)
    return () if isinstance(expr, One) else (expr,)


def product(parts: Iterable[LeanExpr]) -> LeanExpr:
    """Return the right-nested product of ``parts``, which is not empty."""
    *init, last = parts
    for part in reversed(init):
        last = Mul(part, last)
    return last


def separate(expr: Sum) -> list[tuple[LeanExpr | None, LeanExpr | None]]:
    """Split each factor of a summand into a part that stays and one that leaves.

    A factor that reads no summed variable leaves the sum. A term that
    outputs summed variables ``A`` and others ``B``, and is not conditioned
    on a summed variable, splits by the chain rule: ``p(A | B, C)`` stays
    and ``p(B | C)`` leaves. Every other factor stays.

    :returns: For each factor of the summand, in order, the part that stays
        and the part that leaves.
    """
    s = expr.variables
    parts: list[tuple[LeanExpr | None, LeanExpr | None]] = []
    for part in factors(expr.body):
        if not free(part) & s:
            parts.append((None, part))
        elif (
            isinstance(part, Prob)
            and part.outputs & s
            and part.outputs - s
            and not part.inputs & s
        ):
            rest = part.outputs - s
            parts.append(
                (
                    Prob(part.outputs & s, rest | part.inputs),
                    Prob(rest, part.inputs),
                )
            )
        else:
            parts.append((part, None))
    return parts


def pull(expr: Sum) -> LeanExpr:
    """Move out of a sum what does not depend on its variables.

    ``sum_{X} { p(X, Z) p(Y | M, X, Z) }`` becomes
    ``p(Z) sum_{X} { p(X | Z) p(Y | M, X, Z) }``. A sum that would lose
    nothing, or everything, is returned as it is.
    """
    parts = separate(expr)
    inside = [stays for stays, _ in parts if stays is not None]
    outside = [leaves for _, leaves in parts if leaves is not None]
    if not inside or not outside:
        return expr
    return Mul(product(outside), Sum(expr.variables, product(inside)))


def pulled(expr: LeanExpr) -> LeanExpr:
    """Apply :func:`pull` to every sum of ``expr``, innermost first."""
    if isinstance(expr, Mul):
        return Mul(pulled(expr.left), pulled(expr.right))
    if isinstance(expr, Div):
        return Div(pulled(expr.numerator), pulled(expr.denominator))
    if isinstance(expr, Sum):
        return pull(Sum(expr.variables, pulled(expr.body)))
    return expr


def nestings(expr: LeanExpr, limit: int = 32) -> Iterator[LeanExpr]:
    """Yield ``expr`` with its sums over two or three variables nested.

    Such a sum becomes sums over one variable each, in every order, as
    ``sum_{A, B} { e }`` becomes ``sum_{A} { sum_{B} { e } }``. The formula
    itself is not among the at most ``limit`` results.
    """
    return itertools.islice(_nestings(expr), 1, limit + 1)


def _nestings(expr: LeanExpr) -> Iterator[LeanExpr]:
    if isinstance(expr, Mul):
        sides = (_nestings(expr.left), _nestings(expr.right))
        yield from (Mul(*pair) for pair in itertools.product(*sides))
    elif isinstance(expr, Div):
        sides = (_nestings(expr.numerator), _nestings(expr.denominator))
        yield from (Div(*pair) for pair in itertools.product(*sides))
    elif isinstance(expr, Sum):
        for body in _nestings(expr.body):
            yield Sum(expr.variables, body)
            if 2 <= len(expr.variables) <= 3:
                yield from _orders(sorted(expr.variables), body)
    else:
        yield expr


def _orders(variables: list[str], body: LeanExpr) -> Iterator[LeanExpr]:
    for order in itertools.permutations(variables):
        nested = body
        for variable in reversed(order):
            nested = Sum(frozenset({variable}), nested)
        yield nested


def from_expression(expression: Expression) -> LeanExpr:
    """Translate a kernel expression of :mod:`formula_search.expression`."""
    if isinstance(expression, Term):
        return Prob(expression.outputs, expression.inputs)
    if isinstance(expression, Product):
        return product(map(from_expression, expression.factors))
    if isinstance(expression, ExpressionSum):
        return Sum(expression.variables, from_expression(expression.body))
    if isinstance(expression, ICD):
        body = from_expression(expression.body)
        rest = _divided(
            body, expression.given, expression.body.inputs | expression.extra
        )
        return Div(body, Sum(rest, body))
    raise TypeError(f"Unknown expression: {type(expression).__name__}")


def from_hiprof(source: str, *, versions: bool = False) -> LeanExpr:
    """Translate an observational formula in hiprof's syntax.

    A formula whose scopes each read one version of every variable becomes
    a term over the names of the variables. Any other formula keeps its
    copies as versions (:func:`has_versions`).

    :param versions: Keep every copy as a version, even where a sum could
        move inside a product instead.
    :raises ValueError: If hiprof rejects the formula.
    :raises UnsupportedFormula: If it has an intervention, a free copy, or
        a conditional division whose denominator conditions on outputs that
        it keeps.
    """
    formula = parse_and_validate(source).formula
    try:
        if not versions:
            return _from_hiprof(formula, {})
    except VersionClash:
        pass
    expr = _versioned(formula)
    loose = sorted(name for name in free(expr) if version(name))
    if loose:
        raise UnsupportedFormula(
            f"The copies {', '.join(loose)} are not summed."
        )
    return expr


def _versioned(node: Formula) -> LeanExpr:
    """Translate a formula with each copy kept as a version."""
    if isinstance(node, BaseKernel):
        if node.treatments:
            raise UnsupportedFormula(
                "The formula has an intervention, so it is not observational."
            )
        # hiprof rejects a term that reads two versions of a variable.
        return Prob(
            frozenset(map(_versioned_name, node.outputs)),
            frozenset(map(_versioned_name, node.inputs)),
        )
    if isinstance(node, HiprofProduct):
        return product(map(_versioned, node.factors))
    if isinstance(node, Marginalisation):
        bound = map(_versioned_name, node.variables)
        return _sums(bound, _versioned(node.body))
    if isinstance(node, InternalConditionalDivision):
        body = _versioned(node.body)
        rest = _divided(
            body,
            map(_versioned_name, node.denominator_outputs),
            map(_versioned_name, node.denominator_inputs),
        )
        return Div(body, _sums(rest, body))
    raise TypeError(f"Unknown formula node: {type(node).__name__}")


def _versioned_name(variable: Variable) -> str:
    if variable.copy_index is None:
        return str(variable.name)
    return f"{variable.name}'{variable.copy_index or ''}"


def _sums(names: Iterable[str], body: LeanExpr) -> LeanExpr:
    """Sum ``body`` over ``names``, the variables first and then each copy.

    Each sum of a formula with versions binds one version, so the copies
    have a sum each, in the order of their names.
    """
    names = sorted(names)
    plain = frozenset(name for name in names if not version(name))
    for name in reversed([name for name in names if version(name)]):
        body = Sum(frozenset({name}), body)
    return Sum(plain, body) if plain else body


def _divided(
    body: LeanExpr, given: Iterable[str], inputs: Iterable[str]
) -> frozenset[str]:
    """Return the outputs of ``body`` that a conditional division sums."""
    kernel = signature(body)
    if kernel is None or frozenset(inputs) != kernel.inputs:
        raise UnsupportedFormula(
            "A conditional division whose denominator conditions on "
            "outputs that it keeps is not supported."
        )
    rest = kernel.outputs - frozenset(given)
    if not rest:
        raise UnsupportedFormula("A conditional division leaves no output.")
    return rest


def has_versions(expr: LeanExpr) -> bool:
    """Return whether ``expr`` names a copy of a variable."""
    return any(version(name) for name in variables(expr))


def lowered(expr: LeanExpr) -> LeanExpr | None:
    """Return ``expr`` over the names of the variables, without versions.

    Each sum then rebinds its variables by name, as in ``DoCalc.Expr``.

    :returns: ``None`` if a term reads a version other than the one that its
        scope gives: version 0 outside every sum, and the version that an
        enclosing sum binds.
    """
    return _lowered(expr, {})


def _lowered(expr: LeanExpr, scope: Mapping[str, int]) -> LeanExpr | None:
    if isinstance(expr, Prob):
        if any(
            scope.get(base(name), 0) != version(name)
            for name in expr.outputs | expr.inputs
        ):
            return None
        return Prob(
            frozenset(map(base, expr.outputs)),
            frozenset(map(base, expr.inputs)),
        )
    if isinstance(expr, One):
        return expr
    if isinstance(expr, Sum):
        inner = {**scope, **{base(v): version(v) for v in expr.variables}}
        body = _lowered(expr.body, inner)
        if body is None:
            return None
        return Sum(frozenset(map(base, expr.variables)), body)
    if isinstance(expr, Mul):
        left, right = expr.left, expr.right
    else:
        left, right = expr.numerator, expr.denominator
    low, high = _lowered(left, scope), _lowered(right, scope)
    if low is None or high is None:
        return None
    return Mul(low, high) if isinstance(expr, Mul) else Div(low, high)


def _from_hiprof(node: Formula, names: Mapping[Variable, str]) -> LeanExpr:
    if isinstance(node, BaseKernel):
        if node.treatments:
            raise UnsupportedFormula(
                "The formula has an intervention, so it is not observational."
            )
        return Prob(
            frozenset(_name(v, names) for v in node.outputs),
            frozenset(_name(v, names) for v in node.inputs),
        )
    if isinstance(node, HiprofProduct):
        return product(_from_hiprof(f, names) for f in node.factors)
    if isinstance(node, Marginalisation):
        return _from_marginalisation(node, names)
    if isinstance(node, InternalConditionalDivision):
        return _from_division(node, names)
    raise TypeError(f"Unknown formula node: {type(node).__name__}")


def _from_marginalisation(
    node: Marginalisation, names: Mapping[Variable, str]
) -> LeanExpr:
    nested = _nest(node, names)
    if nested is not None:
        return _from_hiprof(nested, names)
    bound = {v: v.name for v in node.variables}
    if len(set(bound.values())) < len(bound):
        raise VersionClash("A sum binds two copies of one variable.")
    captured = sorted(
        str(v) for v in _free(node) if names.get(v, v.name) in bound.values()
    )
    if captured:
        raise VersionClash(
            "A sum reads a variable and its summed copy in one scope: "
            + ", ".join(captured)
        )
    body = _from_hiprof(node.body, {**names, **bound})
    return Sum(frozenset(bound.values()), body)


def _from_division(
    node: InternalConditionalDivision, names: Mapping[Variable, str]
) -> LeanExpr:
    body = _from_hiprof(node.body, names)
    rest = _divided(
        body,
        (_name(v, names) for v in node.denominator_outputs),
        (_name(v, names) for v in node.denominator_inputs),
    )
    return Div(body, Sum(rest, body))


def _nest(
    node: Marginalisation, names: Mapping[Variable, str]
) -> Formula | None:
    """Move the sum over one clashing variable inside the product.

    ``sum_{M, X'} { p(M | X) p(X') p(Y | M, X') }`` reads ``X`` and sums its
    copy in one scope, which no term of ``DoCalc.Expr`` does. The sum over
    ``X'`` concerns only the factors that read ``X'``, so the formula equals
    ``sum_{M} { p(M | X) sum_{X'} { p(X') p(Y | M, X') } }``, where each
    scope reads one version of ``X``.

    :returns: The equal formula with one sum moved, or ``None`` if no
        summed variable clashes or the sum cannot move.
    """
    summed = [v.name for v in node.variables]
    read = {names.get(v, v.name) for v in _free(node)}
    clashing = [
        v for v in node.variables if summed.count(v.name) > 1 or v.name in read
    ]
    if not clashing:
        return None
    moved = max(clashing, key=lambda v: (v.copy_index is not None, str(v)))
    parts = _factors(node.body)
    reads = [moved in _free(part) for part in parts]
    rest = tuple(v for v in node.variables if v != moved)
    if not any(reads) or (all(reads) and not rest):
        return None
    inner = [part for part, read_ in zip(parts, reads, strict=True) if read_]
    outer: list[Formula] = [
        part for part, read_ in zip(parts, reads, strict=True) if not read_
    ]
    outer.insert(reads.index(True), Marginalisation((moved,), _product(inner)))
    return Marginalisation(rest, _product(outer)) if rest else _product(outer)


def _factors(node: Formula) -> list[Formula]:
    if isinstance(node, HiprofProduct):
        return [part for factor in node.factors for part in _factors(factor)]
    return [node]


def _product(parts: list[Formula]) -> Formula:
    return parts[0] if len(parts) == 1 else HiprofProduct(tuple(parts))


def _name(variable: Variable, names: Mapping[Variable, str]) -> str:
    if variable in names:
        return names[variable]
    if variable.copy_index is not None:
        raise UnsupportedFormula(f"The copy {variable} is not summed.")
    return str(variable.name)


def _free(node: Formula) -> frozenset[Variable]:
    """Return the variables that a formula reads from outside itself."""
    if isinstance(node, BaseKernel):
        return frozenset(node.outputs) | frozenset(node.inputs)
    if isinstance(node, HiprofProduct):
        return frozenset().union(*map(_free, node.factors))
    if isinstance(node, Marginalisation):
        return _free(node.body) - frozenset(node.variables)
    if isinstance(node, InternalConditionalDivision):
        return _free(node.body)
    raise TypeError(f"Unknown formula node: {type(node).__name__}")


def variables(expr: LeanExpr) -> frozenset[str]:
    """Return every variable that occurs in ``expr``."""
    if isinstance(expr, Prob):
        return expr.outputs | expr.inputs
    if isinstance(expr, One):
        return frozenset()
    if isinstance(expr, Sum):
        return expr.variables | variables(expr.body)
    if isinstance(expr, Mul):
        return variables(expr.left) | variables(expr.right)
    return variables(expr.numerator) | variables(expr.denominator)


def free(expr: LeanExpr) -> frozenset[str]:
    """Return the variables that ``expr`` reads from outside itself."""
    if isinstance(expr, Prob):
        return expr.outputs | expr.inputs
    if isinstance(expr, One):
        return frozenset()
    if isinstance(expr, Sum):
        return free(expr.body) - expr.variables
    if isinstance(expr, Mul):
        return free(expr.left) | free(expr.right)
    return free(expr.numerator) | free(expr.denominator)


def to_hiprof(expr: LeanExpr) -> str:
    """Write ``expr`` in hiprof's syntax.

    A sum that rebinds a variable is written with a copy of it, so that
    ``from_hiprof(to_hiprof(expr)) == expr`` for every translated formula.

    :raises UnsupportedFormula: If ``expr`` has a constant one, or a
        quotient that does not divide a kernel by its own marginal.
    """
    names = {name: name for name in free(expr)}
    return _to_hiprof(expr, names, Counter(list(names)))


def _to_hiprof(
    expr: LeanExpr, names: Mapping[str, str], bindings: Counter[str]
) -> str:
    def listed(variables: Iterable[str]) -> str:
        return ", ".join(sorted(names[v] for v in variables))

    if isinstance(expr, Prob):
        bar = f" | {listed(expr.inputs)}" if expr.inputs else ""
        return f"p({listed(expr.outputs)}{bar})"
    if isinstance(expr, Mul):
        return " ".join(_to_hiprof(f, names, bindings) for f in factors(expr))
    if isinstance(expr, Sum):
        bound = {}
        for name in sorted(expr.variables):
            copy = bindings[name]
            bindings[name] += 1
            suffix = "" if copy == 0 else f"'{copy - 1 or ''}"
            bound[name] = name + suffix
        inner = {**names, **bound}
        body = _to_hiprof(expr.body, inner, bindings)
        return f"sum_{{{', '.join(sorted(bound.values()))}}} {{ {body} }}"
    if isinstance(expr, Div):
        bottom, kernel = expr.denominator, signature(expr.numerator)
        if (
            isinstance(bottom, Sum)
            and bottom.body == expr.numerator
            and kernel
        ):
            given = listed(kernel.outputs - bottom.variables)
            body = _to_hiprof(expr.numerator, names, bindings)
            return f"icd_{{{given} | {listed(kernel.inputs)}}} {{ {body} }}"
    raise UnsupportedFormula("The term has no formula in hiprof's syntax.")


def lean_set(names: Iterable[str], index: Mapping[str, int]) -> str:
    """Write a set of variables as a ``Finset`` literal over ``Fin n``."""
    members = sorted(index[name] for name in names)
    return "{" + ", ".join(map(str, members)) + "}" if members else "∅"


def lean_prob(
    outputs: Iterable[str],
    conditions: Iterable[str],
    treatments: Iterable[str],
    index: Mapping[str, int],
) -> str:
    """Write ``P(outputs | conditions, do(treatments))`` as a Lean term."""
    sets = (outputs, conditions, treatments)
    return "(.prob " + " ".join(lean_set(s, index) for s in sets) + ")"


def to_lean(expr: LeanExpr, index: Mapping[str, int]) -> str:
    """Write ``expr`` as a parenthesised Lean term of type ``Expr (Fin n)``."""
    if isinstance(expr, Prob):
        return lean_prob(expr.outputs, expr.inputs, (), index)
    if isinstance(expr, One):
        return ".one"
    if isinstance(expr, Sum):
        body = to_lean(expr.body, index)
        return f"(.sum {lean_set(expr.variables, index)} {body})"
    if isinstance(expr, Mul):
        return (
            f"(.mul {to_lean(expr.left, index)} {to_lean(expr.right, index)})"
        )
    top, bottom = to_lean(expr.numerator, index), to_lean(
        expr.denominator, index
    )
    return f"(.div {top} {bottom})"


def lean_versions(names: Iterable[str], index: Mapping[str, int]) -> str:
    """Write the versions of ``names`` as a Lean list, without version 0."""
    pairs = sorted((index[base(n)], version(n)) for n in names if version(n))
    return "[" + ", ".join(f"({v}, {k})" for v, k in pairs) + "]"


def to_lean_versions(expr: LeanExpr, index: Mapping[str, int]) -> str:
    """Write ``expr`` as a parenthesised Lean term of type ``VExpr (Fin n)``.

    Each sum of ``expr`` binds one version.
    """
    if isinstance(expr, Prob):
        term = lean_prob(
            map(base, expr.outputs), map(base, expr.inputs), (), index
        )
        versions = lean_versions(expr.outputs | expr.inputs, index)
        return f"(.atom {term} {versions})"
    if isinstance(expr, One):
        return "(.atom .one [])"
    if isinstance(expr, Sum):
        (copy,) = {version(name) for name in expr.variables}
        bound = lean_set(map(base, expr.variables), index)
        return f"(.sum {bound} {copy} {to_lean_versions(expr.body, index)})"
    if isinstance(expr, Mul):
        rule, left, right = "mul", expr.left, expr.right
    else:
        rule, left, right = "div", expr.numerator, expr.denominator
    sides = (to_lean_versions(side, index) for side in (left, right))
    return f"(.{rule} {' '.join(sides)})"
