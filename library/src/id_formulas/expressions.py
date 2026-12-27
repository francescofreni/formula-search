"""Symbolic probability expressions.

An expression is a tree built from four node types:

* :class:`Prob` -- a (conditional) probability ``P(target | given)``;
* :class:`Product` -- a product of sub-expressions;
* :class:`Sum` -- a sum of a sub-expression over all values of some variables;
* :class:`Ratio` -- a quotient of two sub-expressions.

Variables are referred to by name. A variable occurrence denotes the value
of that variable, which is either bound by an enclosing :class:`Sum` or free
(the free variables of an identification formula are the treatment and the
outcome, fixed to ``t`` and ``y``).

Scoping is lexical: a :class:`Sum` over a variable that is already free or
bound further out introduces a *new* binding that shadows the outer one
inside its body. The front-door formula ``Σ_m P(m | t) Σ_{t'} P(t') P(y | t', m)``
is written ``Sum({M}, Product(Prob(M, T), Sum({T}, ...)))``; :func:`render`
marks a shadowing binding with a prime (``t'``).

:func:`normalize` puts an expression in a canonical form (nested products and
sums flattened, factors sorted) so that syntactically equivalent formulas
compare equal and receive the same :func:`formula_id`. :func:`simplify` is a
separate, opt-in pass (used by the ID procedure) that additionally applies
marginalization, sum-to-one, factoring and ratio-cancellation identities.
"""

from __future__ import annotations

import hashlib
import json
import re
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass
from typing import Any, Optional


def _names(vs: Iterable[str] | str, field: str) -> frozenset[str]:
    if isinstance(vs, str):
        vs = (vs,)
    out = frozenset(vs)
    for v in out:
        if not isinstance(v, str) or not v:
            raise TypeError(f"{field} must contain non-empty variable names, got {v!r}")
    return out


class Expr:
    """Base class of probability expressions."""

    __slots__ = ()

    def free_variables(self) -> frozenset[str]:
        raise NotImplementedError

    def bound_variables(self) -> frozenset[str]:
        raise NotImplementedError

    def canonical_key(self) -> tuple:
        """A totally ordered key; equal for expressions with equal normal forms."""
        return normalize(self)._key()

    def _key(self) -> tuple:
        raise NotImplementedError

    def to_dict(self) -> dict[str, Any]:
        raise NotImplementedError


@dataclass(frozen=True)
class Prob(Expr):
    """``P(target | given)``, evaluated at the current values of the variables."""

    target: frozenset[str]
    given: frozenset[str] = frozenset()

    def __post_init__(self) -> None:
        object.__setattr__(self, "target", _names(self.target, "target"))
        object.__setattr__(self, "given", _names(self.given, "given"))
        if not self.target:
            raise ValueError("a probability factor needs at least one target variable")
        if self.target & self.given:
            raise ValueError(f"variables {sorted(self.target & self.given)} are both target and given")

    def free_variables(self) -> frozenset[str]:
        return self.target | self.given

    def bound_variables(self) -> frozenset[str]:
        return frozenset()

    def _key(self) -> tuple:
        return ("0prob", tuple(sorted(self.target)), tuple(sorted(self.given)))

    def to_dict(self) -> dict[str, Any]:
        return {"type": "prob", "target": sorted(self.target), "given": sorted(self.given)}


@dataclass(frozen=True)
class Product(Expr):
    """Product of two or more factors."""

    factors: tuple[Expr, ...]

    def __post_init__(self) -> None:
        object.__setattr__(self, "factors", tuple(self.factors))
        if not self.factors:
            raise ValueError("a product needs at least one factor")
        for f in self.factors:
            if not isinstance(f, Expr):
                raise TypeError(f"product factors must be expressions, got {f!r}")

    def free_variables(self) -> frozenset[str]:
        return frozenset().union(*(f.free_variables() for f in self.factors))

    def bound_variables(self) -> frozenset[str]:
        return frozenset().union(*(f.bound_variables() for f in self.factors))

    def _key(self) -> tuple:
        return ("1product", tuple(sorted(f._key() for f in self.factors)))

    def to_dict(self) -> dict[str, Any]:
        return {"type": "product", "factors": [f.to_dict() for f in self.factors]}


@dataclass(frozen=True)
class Sum(Expr):
    """Sum of ``body`` over every joint value of the variables in ``over``."""

    over: frozenset[str]
    body: Expr

    def __post_init__(self) -> None:
        object.__setattr__(self, "over", _names(self.over, "over"))
        if not isinstance(self.body, Expr):
            raise TypeError(f"sum body must be an expression, got {self.body!r}")

    def free_variables(self) -> frozenset[str]:
        return self.body.free_variables() - self.over

    def bound_variables(self) -> frozenset[str]:
        return self.over | self.body.bound_variables()

    def _key(self) -> tuple:
        return ("2sum", tuple(sorted(self.over)), self.body._key())

    def to_dict(self) -> dict[str, Any]:
        return {"type": "sum", "over": sorted(self.over), "body": self.body.to_dict()}


@dataclass(frozen=True)
class Ratio(Expr):
    """``numerator / denominator``."""

    numerator: Expr
    denominator: Expr

    def __post_init__(self) -> None:
        for part in (self.numerator, self.denominator):
            if not isinstance(part, Expr):
                raise TypeError(f"ratio parts must be expressions, got {part!r}")

    def free_variables(self) -> frozenset[str]:
        return self.numerator.free_variables() | self.denominator.free_variables()

    def bound_variables(self) -> frozenset[str]:
        return self.numerator.bound_variables() | self.denominator.bound_variables()

    def _key(self) -> tuple:
        return ("3ratio", self.numerator._key(), self.denominator._key())

    def to_dict(self) -> dict[str, Any]:
        return {"type": "ratio", "numerator": self.numerator.to_dict(), "denominator": self.denominator.to_dict()}


# ---------------------------------------------------------------------- reading and renaming


def from_dict(data: dict[str, Any]) -> Expr:
    """The expression written by :meth:`Expr.to_dict`."""
    kind = data["type"]
    if kind == "prob":
        return Prob(frozenset(data["target"]), frozenset(data["given"]))
    if kind == "product":
        return Product(tuple(from_dict(f) for f in data["factors"]))
    if kind == "sum":
        return Sum(frozenset(data["over"]), from_dict(data["body"]))
    if kind == "ratio":
        return Ratio(from_dict(data["numerator"]), from_dict(data["denominator"]))
    raise ValueError(f"unknown expression type {kind!r}")


def rename(expr: Expr, mapping: dict[str, str]) -> Expr:
    """``expr`` with every variable, free or bound, renamed by ``mapping``
    (which must be injective on the variables of ``expr``)."""

    def names(group: Iterable[str]) -> frozenset[str]:
        return frozenset(mapping.get(v, v) for v in group)

    if isinstance(expr, Prob):
        return Prob(names(expr.target), names(expr.given))
    if isinstance(expr, Product):
        return Product(tuple(rename(f, mapping) for f in expr.factors))
    if isinstance(expr, Sum):
        return Sum(names(expr.over), rename(expr.body, mapping))
    if isinstance(expr, Ratio):
        return Ratio(rename(expr.numerator, mapping), rename(expr.denominator, mapping))
    raise TypeError(f"not an expression: {expr!r}")


def bind_sets(expr: Expr, sets: Mapping[str, Iterable[str]]) -> Expr:  # noqa: C901
    """Replace every role of ``expr`` by the members of its set. A factor
    with an empty target and a sum over nothing are dropped."""

    def names(values: Iterable[str]) -> list[str]:
        return sorted(w for v in values for w in sets.get(v, (v,)))

    def walk(data: dict[str, Any]) -> dict[str, Any] | None:
        kind = data["type"]
        if kind == "prob":
            target = names(data["target"])
            if not target:
                return None
            return {**data, "target": target, "given": names(data["given"])}
        if kind == "product":
            factors = [g for g in map(walk, data["factors"]) if g is not None]
            if len(factors) < 2:
                return factors[0] if factors else None
            return {**data, "factors": factors}
        if kind == "sum":
            body = walk(data["body"])
            over = names(data["over"])
            if body is None or not over:
                return body
            return {**data, "over": over, "body": body}
        parts = {k: walk(data[k]) for k in ("numerator", "denominator")}
        if None in parts.values():
            raise ValueError("a ratio lost its numerator or denominator")
        return {**data, **parts}

    out = walk(expr.to_dict())
    if out is None:
        raise ValueError("the formula is constant")
    return from_dict(out)


# ---------------------------------------------------------------------- canonical form


def product(factors: Sequence[Expr]) -> Expr:
    """Build a product, returning the single factor unchanged when there is only one."""
    factors = tuple(factors)
    return factors[0] if len(factors) == 1 else Product(factors)


def marginalize(over: Iterable[str], body: Expr) -> Expr:
    """Build ``Sum(over, body)``, returning ``body`` when ``over`` is empty."""
    over = frozenset(over)
    return Sum(over, body) if over else body


def normalize(expr: Expr) -> Expr:
    """Return the canonical form of ``expr``.

    Nested products are flattened and their factors sorted; directly nested
    sums over disjoint variables are merged; empty sums and one-factor
    products are removed. Every rewrite is a value-preserving identity, so
    the normal form denotes the same function of the distribution.
    """
    if isinstance(expr, Prob):
        return expr
    if isinstance(expr, Product):
        flat: list[Expr] = []
        for f in expr.factors:
            n = normalize(f)
            flat.extend(n.factors if isinstance(n, Product) else (n,))
        return product(sorted(flat, key=lambda f: f._key()))
    if isinstance(expr, Sum):
        body = normalize(expr.body)
        over = expr.over
        if isinstance(body, Sum) and not (body.over & over):
            over, body = over | body.over, body.body
        return marginalize(over, body)
    if isinstance(expr, Ratio):
        return Ratio(normalize(expr.numerator), normalize(expr.denominator))
    raise TypeError(f"not an expression: {expr!r}")


# ---------------------------------------------------------------------- simplification


def _factor_list(e: Expr) -> list[Expr]:
    return list(e.factors) if isinstance(e, Product) else [e]


def _simplify(e: Expr) -> Optional[Expr]:
    """One bottom-up rewriting pass; ``None`` stands for the constant 1."""
    if isinstance(e, Prob):
        return e
    if isinstance(e, Product):
        fs: list[Expr] = []
        for f in e.factors:
            s = _simplify(f)
            if s is not None:
                fs.extend(_factor_list(s))
        return product(fs) if fs else None
    if isinstance(e, Sum):
        body = _simplify(e.body)
        if body is None:
            return e  # Σ_v 1 is a count, not 1; leave such (degenerate) sums alone
        over = set(e.over)
        if isinstance(body, Sum) and not (body.over & over):
            over |= body.over
            body = body.body
        fs = _factor_list(body)
        changed = True
        while changed:
            changed = False
            for v in sorted(over):
                users = [i for i, f in enumerate(fs) if v in f.free_variables()]
                if len(users) != 1:
                    continue
                f = fs[users[0]]
                if isinstance(f, Prob) and v in f.target:
                    # Σ_v P(v, R | C) = P(R | C), and Σ_v P(v | C) = 1, when v occurs nowhere else.
                    rest = f.target - {v}
                    if rest:
                        fs[users[0]] = Prob(rest, f.given)
                    else:
                        del fs[users[0]]
                    over.discard(v)
                    changed = True
                    break
        if not over:
            return product(fs) if fs else None
        inside = [f for f in fs if f.free_variables() & over]
        outside = [f for f in fs if not (f.free_variables() & over)]
        if not inside:
            return e  # the remaining summation variables are unused: leave it as written
        return product(outside + [Sum(frozenset(over), product(inside))])
    if isinstance(e, Ratio):
        num, den = _simplify(e.numerator), _simplify(e.denominator)
        if den is None:
            return num
        if num is None:
            return Ratio(normalize(e.numerator), den)
        nf, df = _factor_list(num), _factor_list(den)
        for f in list(df):
            if f in nf:
                nf.remove(f)
                df.remove(f)
        if not df:
            return product(nf) if nf else None
        if not nf:
            return Ratio(num, den)  # no constant node to put in the numerator
        if len(nf) == 1 and len(df) == 1 and isinstance(nf[0], Prob) and isinstance(df[0], Prob):
            a, b = nf[0], df[0]
            # P(A, B | C) / P(B | C) = P(A | B, C)
            if a.given == b.given and b.target < a.target:
                return Prob(a.target - b.target, a.given | b.target)
        return Ratio(product(nf), product(df))
    raise TypeError(f"not an expression: {e!r}")


def simplify(expr: Expr) -> Expr:
    """Simplify ``expr`` with value-preserving identities, then :func:`normalize` it.

    Applied until a fixed point:

    1. *marginalization* -- ``Σ_v P(v, R | C) → P(R | C)`` when ``v`` occurs in no
       other factor of the summand;
    2. *sum to one* -- ``Σ_v P(v | C) g → g`` when ``v`` occurs nowhere else;
    3. *factoring* -- factors that mention no summation variable move out of the sum;
    4. *ratios* -- identical factors of numerator and denominator cancel, and
       ``P(A, B | C) / P(B | C) → P(A | B, C)`` (definition of conditioning).

    The ratio rules assume the cancelled factors are non-zero (positivity).
    Unlike :func:`normalize`, this changes the expression (and its id), so it is
    used only where a procedure asks for it.
    """
    current = normalize(expr)
    while True:
        s = _simplify(current)
        nxt = current if s is None else normalize(s)
        if nxt == current:
            return current
        current = nxt


def _fraction(e: Expr) -> tuple[list[Expr], list[Expr]]:
    """``e`` as numerator and denominator factor lists, simplified bottom-up."""
    if isinstance(e, Prob):
        return [e], []
    if isinstance(e, Product):
        num: list[Expr] = []
        den: list[Expr] = []
        for f in e.factors:
            n, d = _fraction(f)
            num += n
            den += d
        return _cancel(num, den)
    if isinstance(e, Ratio):
        n1, d1 = _fraction(e.numerator)
        n2, d2 = _fraction(e.denominator)
        return _cancel(n1 + d2, d1 + n2)
    if isinstance(e, Sum):
        num, den = _fraction(e.body)
        if not num:
            return [e], []
        if any(f.free_variables() & e.over for f in den):
            return [Sum(e.over, _from_fraction(num, den))], []
        s = _simplify(normalize(Sum(e.over, product(num))))
        return _cancel(([] if s is None else _factor_list(normalize(s))), den)
    raise TypeError(f"not an expression: {e!r}")


def _cancel(num: list[Expr], den: list[Expr]) -> tuple[list[Expr], list[Expr]]:
    """Cancel equal factors and apply the definition of conditioning to factor pairs.

    For a numerator ``P(A, B | C)``: a denominator ``P(B | C)`` gives ``P(A | B, C)``
    and a denominator ``P(A | B, C)`` gives ``P(B | C)``. A numerator factor is
    never removed when it is the last one (there is no constant 1).
    """
    num = [normalize(f) for f in num]
    den = [normalize(f) for f in den]
    changed = True
    while changed and den:
        changed = False
        for d in den:
            if d in num and len(num) > 1:
                num.remove(d)
                den.remove(d)
                changed = True
                break
            for n in num:
                if not (isinstance(n, Prob) and isinstance(d, Prob)):
                    continue
                if d.given == n.given and d.target < n.target:
                    new = Prob(n.target - d.target, n.given | d.target)
                elif d.target < n.target and d.given == n.given | (n.target - d.target):
                    new = Prob(n.target - d.target, n.given)
                else:
                    continue
                num[num.index(n)] = new
                den.remove(d)
                changed = True
                break
            if changed:
                break
    return num, den


def _from_fraction(num: list[Expr], den: list[Expr]) -> Expr:
    return Ratio(product(num), product(den)) if den else product(num)


def simplify_fractions(expr: Expr) -> Expr:
    """:func:`simplify`, followed by fraction algebra, until a fixed point.

    Nested products and ratios are rewritten as one numerator over one
    denominator, a constant denominator is moved out of a sum
    (``Σ_v f / g = (Σ_v f) / g`` when ``v`` does not occur in ``g``), equal
    factors cancel, and ``P(A, B | C) / P(B | C) = P(A | B, C)``,
    ``P(A, B | C) / P(A | B, C) = P(B | C)``. Like :func:`simplify` it assumes
    positivity. It is used by procedures whose expressions are built from
    nested ratios of kernels (identification by fixing).
    """
    current = simplify(expr)
    while True:
        num, den = _fraction(current)
        nxt = simplify(_from_fraction(num, den))
        if nxt == current:
            return current
        current = nxt


def equivalent(a: Expr, b: Expr) -> bool:
    """Whether two expressions have the same canonical form."""
    return normalize(a) == normalize(b)


def formula_id(expr: Expr) -> str:
    """Stable identifier derived from the canonical form of ``expr``.

    The id depends only on the expression (not on insertion order, Python
    hash seeds or the procedure that produced it).
    """
    payload = json.dumps(normalize(expr).to_dict(), sort_keys=True, separators=(",", ":"))
    return "F" + hashlib.sha256(payload.encode("utf-8")).hexdigest()[:16]


def from_dict(data: Mapping[str, Any]) -> Expr:
    """Inverse of :meth:`Expr.to_dict`."""
    kind = data.get("type")
    if kind == "prob":
        return Prob(frozenset(data["target"]), frozenset(data.get("given", ())))
    if kind == "product":
        return Product(tuple(from_dict(f) for f in data["factors"]))
    if kind == "sum":
        return Sum(frozenset(data["over"]), from_dict(data["body"]))
    if kind == "ratio":
        return Ratio(from_dict(data["numerator"]), from_dict(data["denominator"]))
    raise ValueError(f"unknown expression type {kind!r}")


def sum_product_form(expr: Expr) -> tuple[frozenset[str], tuple[Prob, ...]]:
    """Decompose ``Σ_S Π_i P(..)`` into ``(S, factors)``.

    Raises ``ValueError`` if the (normalized) expression has any other shape.
    """
    expr = normalize(expr)
    over: frozenset[str] = frozenset()
    if isinstance(expr, Sum):
        over, expr = expr.over, expr.body
    factors = expr.factors if isinstance(expr, Product) else (expr,)
    if not all(isinstance(f, Prob) for f in factors):
        raise ValueError("expression is not a sum of a product of probability factors")
    return over, tuple(factors)  # type: ignore[return-value]


# ---------------------------------------------------------------------- display


def value_symbols(variables: Iterable[str]) -> dict[str, str]:
    """Map each variable to the symbol used for its value.

    Variables are written in lower case (``Z`` takes value ``z``) unless this
    would merge two variables, in which case names are kept as they are.
    """
    vs = sorted(set(variables))
    lower = {v: v.lower() for v in vs}
    if len(set(lower.values())) == len(vs):
        return lower
    return {v: v for v in vs}


_LATEX_SPECIAL = re.compile(r"([\\{}_^#$%&~])")


def latex_symbol(s: str) -> str:
    """Typeset a value symbol: ``z`` -> ``z``, ``z1`` -> ``z_{1}``, ``age`` -> ``\\mathit{age}``."""
    if re.fullmatch(r"[A-Za-z]", s):
        return s
    m = re.fullmatch(r"([A-Za-z])_?(\d+)", s)
    if m:
        return f"{m.group(1)}_{{{m.group(2)}}}"
    return r"\mathit{" + _LATEX_SPECIAL.sub(r"\\\1", s) + "}"


def render(
    expr: Expr,
    *,
    style: str = "text",
    symbols: Optional[Mapping[str, str]] = None,
    order: Optional[Sequence[str]] = None,
) -> str:
    """Render ``expr`` as human-readable text (``style="text"``) or LaTeX (``"latex"``).

    ``symbols`` maps variables to value symbols (default: :func:`value_symbols`).
    ``order`` fixes the display order of variables and factors; variables not
    listed come after the listed ones, alphabetically. Rendering never changes
    the expression, only how it is written.

    A summation variable that shadows an outer binding of the same variable
    (or the free occurrence of it) is written with a prime, e.g. ``t'`` in the
    front-door formula; one more prime is added per level of shadowing.
    """
    if style not in ("text", "latex"):
        raise ValueError("style must be 'text' or 'latex'")
    if symbols is None:
        symbols = value_symbols(expr.free_variables() | expr.bound_variables())
    position = {v: i for i, v in enumerate(order or ())}

    def var_key(v: str) -> tuple[int, str]:
        return (position.get(v, len(position)), v)

    def sym(v: str, primes: Mapping[str, int]) -> str:
        s = symbols.get(v, v)
        s = latex_symbol(s) if style == "latex" else s
        return s + "'" * primes.get(v, 0)

    def seq(vs: Iterable[str], primes: Mapping[str, int]) -> str:
        return ", ".join(sym(v, primes) for v in sorted(vs, key=var_key))

    def factor_key(item: tuple[int, Expr]) -> tuple:
        i, f = item
        if isinstance(f, Prob):
            return (0, sorted(var_key(v) for v in f.target), sorted(var_key(v) for v in f.given), i)
        return (1, [], [], i)

    def go(e: Expr, in_product: bool, primes: dict[str, int]) -> str:
        if isinstance(e, Prob):
            bar = r" \mid " if style == "latex" else " | "
            given = bar + seq(e.given, primes) if e.given else ""
            return f"P({seq(e.target, primes)}{given})"
        if isinstance(e, Product):
            parts = [go(f, True, primes) for _, f in sorted(enumerate(e.factors), key=factor_key)]
            return (r"\, " if style == "latex" else " ").join(parts)
        if isinstance(e, Sum):
            inner = dict(primes)
            for v in e.over:
                inner[v] = primes[v] + 1 if v in primes else 0
            if style == "latex":
                s = r"\sum_{" + seq(e.over, inner) + "} " + go(e.body, False, inner)
                return r"\left[" + s + r"\right]" if in_product else s
            s = "Σ_{" + seq(e.over, inner) + "} " + go(e.body, False, inner)
            return "[" + s + "]" if in_product else s
        if isinstance(e, Ratio):
            num, den = go(e.numerator, False, primes), go(e.denominator, False, primes)
            if style == "latex":
                return r"\frac{" + num + "}{" + den + "}"
            wrap = lambda part, s: s if isinstance(part, Prob) else "[" + s + "]"  # noqa: E731
            s = wrap(e.numerator, num) + " / " + wrap(e.denominator, den)
            return "[" + s + "]" if in_product else s
        raise TypeError(f"not an expression: {e!r}")

    return go(expr, False, {v: 0 for v in expr.free_variables()})
