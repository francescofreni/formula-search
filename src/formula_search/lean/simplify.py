"""Rewrite a formula into a simpler one that equals it, step by step.

:mod:`formula_search.lean.search` derives a formula whose parts each equal
a causal query. Some valid formulas have a part that equals none, and are
right only once their parts cancel, as ``icd_{T | B} { sum_{A} { p(A)
p(T, Y | A, B) } }`` is where ``p(T, Y | A, B) = p(Y | A, T) p(T | B)``:
the division removes ``p(T | B)``. This module removes such detours before
the search. It applies, innermost first and until nothing changes,

- Rule 1, which drops a conditioning variable that the graph separates
  from the outputs of its term;
- the chain rule, which splits a joint term into one term per output, in a
  topological order of the graph;
- marginalization, ``sum_{W} { p(A, W | C) } = p(A | C)``, for a summed
  variable that one term outputs and nothing else reads;
- moving a sum inside another sum, or a factor out of a sum that it does not
  depend on;
- cancellation, ``(a b) / b = a``.

Every step is recorded as a :class:`Rewrite`, which
:mod:`formula_search.lean.emit` writes as a line of Lean, so a mistake here
can lose a proof but cannot certify a wrong formula. The same steps serve
formulas whose terms read copies of a variable
(:func:`~formula_search.lean.ir.from_hiprof`): the graph is asked about the
variables, whatever their versions.
"""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass

from ..graph import ADMG
from .ir import (
    Div,
    LeanExpr,
    Mul,
    One,
    Prob,
    Sum,
    base,
    factors,
    free,
    product,
    version,
)


@dataclass(frozen=True)
class Rewrite:
    """A proof that ``before`` equals ``after``.

    :param rule: ``"refl"``; a rule of probability at the root of the
        formula (``"rule1"``, ``"chain"``, ``"marg"``, ``"sum_mul"``,
        ``"sum_union"``, ``"sum_comm"``, ``"perm"``, ``"cancel"``,
        ``"div_self"``), whose arguments are read off the two formulas; a
        congruence (``"mul"``, ``"div"``, ``"sum"``) with one part for each
        child; or ``"trans"``, the parts in sequence.
    """

    before: LeanExpr
    after: LeanExpr
    rule: str
    parts: tuple[Rewrite, ...] = ()

    @property
    def trivial(self) -> bool:
        return self.rule == "refl"


def refl(expr: LeanExpr) -> Rewrite:
    return Rewrite(expr, expr, "refl")


def _then(start: LeanExpr, steps: Iterable[Rewrite]) -> Rewrite:
    """Compose rewrites in sequence, from ``start``."""
    kept = [step for step in steps if not step.trivial]
    current = start
    for step in kept:
        assert step.before == current, (step.rule, step.before, current)
        current = step.after
    if not kept:
        return refl(start)
    if len(kept) == 1:
        return kept[0]
    return Rewrite(start, current, "trans", tuple(kept))


def _mul(left: Rewrite, right: Rewrite) -> Rewrite:
    before = Mul(left.before, right.before)
    if left.trivial and right.trivial:
        return refl(before)
    return Rewrite(before, Mul(left.after, right.after), "mul", (left, right))


def _div(top: Rewrite, bottom: Rewrite) -> Rewrite:
    before = Div(top.before, bottom.before)
    if top.trivial and bottom.trivial:
        return refl(before)
    return Rewrite(before, Div(top.after, bottom.after), "div", (top, bottom))


def _sum(variables: frozenset[str], inner: Rewrite) -> Rewrite:
    before = Sum(variables, inner.before)
    if inner.trivial:
        return refl(before)
    return Rewrite(before, Sum(variables, inner.after), "sum", (inner,))


def _perm(before: LeanExpr, after: LeanExpr) -> Rewrite:
    """Reorder a product, and drop its constant ones."""
    if before == after:
        return refl(before)
    assert sorted(map(repr, factors(before))) == sorted(
        map(repr, factors(after))
    )
    return Rewrite(before, after, "perm")


def _flat(parts: Iterable[LeanExpr]) -> LeanExpr:
    """Return the product of ``parts`` without constant ones."""
    kept = [part for whole in parts for part in factors(whole)]
    return product(kept) if kept else One()


def _tidy(expr: LeanExpr) -> Rewrite:
    return _perm(expr, _flat([expr]))


class Simplifier:
    """The rewriting of formulas in one graph.

    :param split: Whether the chain rule splits joint terms. Without it a
        joint term can still lose a summed output; with it the factors of a
        joint term can leave a sum or cancel on their own.
    """

    def __init__(self, graph: ADMG, *, split: bool) -> None:
        self.graph = graph
        self.split = split
        self._rank = {
            node: rank for rank, node in enumerate(graph.topological_order())
        }

    def simplify(self, expr: LeanExpr) -> Rewrite:
        """Return the rewriting of ``expr``, innermost parts first."""
        if isinstance(expr, Prob):
            return self.term(expr)
        if isinstance(expr, One):
            return refl(expr)
        if isinstance(expr, Mul):
            inner = _mul(self.simplify(expr.left), self.simplify(expr.right))
            return _then(expr, [inner, _tidy(inner.after)])
        if isinstance(expr, Sum):
            inner = _sum(expr.variables, self.simplify(expr.body))
            assert isinstance(inner.after, Sum)
            return _then(expr, [inner, self.sum(inner.after)])
        inner = _div(
            self.simplify(expr.numerator), self.simplify(expr.denominator)
        )
        assert isinstance(inner.after, Div)
        return _then(expr, [inner, self.cancel(inner.after)])

    def term(self, expr: Prob) -> Rewrite:
        """Drop conditioning variables by Rule 1, then split by the chain rule."""
        steps = []
        current = expr
        while (dropped := self._separated(current)) is not None:
            smaller = Prob(current.outputs, current.inputs - {dropped})
            steps.append(Rewrite(current, smaller, "rule1"))
            current = smaller
        if self.split and len(current.outputs) > 1:
            last = max(
                current.outputs,
                key=lambda name: (self._rank[base(name)], name),
            )
            rest = current.outputs - {last}
            head = Prob(frozenset({last}), rest | current.inputs)
            tail = Prob(rest, current.inputs)
            steps.append(Rewrite(current, Mul(head, tail), "chain"))
            steps.append(_mul(self.term(head), self.term(tail)))
        return _then(expr, steps)

    def _separated(self, term: Prob) -> str | None:
        """Return a conditioning variable that Rule 1 drops, if any."""
        outputs = {base(name) for name in term.outputs}
        for name in sorted(term.inputs):
            given = {base(other) for other in term.inputs - {name}}
            if self.graph.d_separated(outputs, {base(name)}, given):
                return name
        return None

    def sum(self, expr: Sum) -> Rewrite:
        """Sum out what one factor alone reads, then move the rest out."""
        steps = []
        current: LeanExpr = expr
        while isinstance(current, Sum):
            step = self._eliminate(current)
            if step is None:
                steps.append(self._pull(current))
                break
            steps.append(step)
            current = step.after
        return _then(expr, steps)

    def _eliminate(
        self, expr: Sum, *, index: str | None = None
    ) -> Rewrite | None:
        """Sum out one variable of ``expr`` that a single factor reads."""
        parts = factors(expr.body)
        for name in sorted(expr.variables) if index is None else [index]:
            readers = [part for part in parts if name in free(part)]
            if len(readers) != 1:
                continue
            (reader,) = readers
            if isinstance(reader, Prob) and name in reader.outputs:
                inner: Rewrite | None = self._marginal(name, reader)
            elif isinstance(reader, Sum) and name not in reader.variables:
                inner = self._sink(name, reader)
            else:
                inner = None
            if inner is not None:
                return self._isolate(expr, name, reader, inner)
        return None

    def _marginal(self, name: str, term: Prob) -> Rewrite:
        """Return ``sum_{name} { p(name, A | C) } = p(A | C)``, or one."""
        before = Sum(frozenset({name}), term)
        rest = term.outputs - {name}
        if not rest:
            return Rewrite(before, One(), "marg")
        marginal = Prob(rest, term.inputs)
        return _then(
            before,
            [Rewrite(before, marginal, "marg"), self.term(marginal)],
        )

    def _sink(self, name: str, inner: Sum) -> Rewrite | None:
        """Move the sum over ``name`` inside ``inner``, if it then vanishes."""
        single = frozenset({name})
        before = Sum(single, inner)
        swapped = Sum(inner.variables, Sum(single, inner.body))
        below = self.sum(Sum(single, inner.body))
        if any(
            isinstance(part, Sum) and name in part.variables
            for part in factors(below.after)
        ):
            return None
        above = Sum(inner.variables, below.after)
        return _then(
            before,
            [
                Rewrite(before, swapped, "sum_comm"),
                _sum(inner.variables, below),
                self.sum(above),
            ],
        )

    def _isolate(
        self, expr: Sum, name: str, reader: LeanExpr, inner: Rewrite
    ) -> Rewrite:
        """Apply ``inner``, which rewrites ``sum_{name} { reader }``, in ``expr``."""
        single = frozenset({name})
        others = [part for part in factors(expr.body) if part != reader]
        if others:
            kept = product(others)
            split = Mul(kept, reader)
            pulled = Mul(kept, Sum(single, reader))
            within = _then(
                Sum(single, expr.body),
                [
                    _sum(single, _perm(expr.body, split)),
                    Rewrite(Sum(single, split), pulled, "sum_mul"),
                    _mul(refl(kept), inner),
                    _tidy(Mul(kept, inner.after)),
                ],
            )
        else:
            within = _then(
                Sum(single, expr.body),
                [_sum(single, _perm(expr.body, reader)), inner],
            )
        rest = expr.variables - single
        if not rest:
            return within
        nested = Sum(rest, Sum(single, expr.body))
        return _then(
            expr,
            [Rewrite(expr, nested, "sum_union"), _sum(rest, within)],
        )

    def _pull(self, expr: Sum) -> Rewrite:
        """Move out of a sum the factors that do not read its variables."""
        parts = factors(expr.body)
        outside = [part for part in parts if not free(part) & expr.variables]
        inside = [part for part in parts if free(part) & expr.variables]
        if not outside or not inside:
            return refl(expr)
        kept, summand = product(outside), product(inside)
        split = Mul(kept, summand)
        pulled = Mul(kept, Sum(expr.variables, summand))
        return _then(
            expr,
            [
                _sum(expr.variables, _perm(expr.body, split)),
                Rewrite(Sum(expr.variables, split), pulled, "sum_mul"),
                _tidy(pulled),
            ],
        )

    def cancel(self, expr: Div) -> Rewrite:
        """Cancel a divisor whose factors are all factors of the dividend."""
        top, bottom = expr.numerator, expr.denominator
        rest = list(factors(top))
        for part in factors(bottom):
            if part not in rest:
                return refl(expr)
            rest.remove(part)
        if not rest:
            return _then(
                expr,
                [
                    _div(_perm(top, bottom), refl(bottom)),
                    Rewrite(Div(bottom, bottom), One(), "div_self"),
                ],
            )
        kept = product(rest)
        split = Mul(kept, bottom)
        return _then(
            expr,
            [
                _div(_perm(top, split), refl(bottom)),
                Rewrite(Div(split, bottom), kept, "cancel"),
            ],
        )


def regroup(expr: LeanExpr) -> Rewrite:
    """Reverse chain rules within each scope before topological splitting."""
    if isinstance(expr, Sum):
        return _sum(expr.variables, regroup(expr.body))
    if isinstance(expr, Div):
        return _div(regroup(expr.numerator), regroup(expr.denominator))
    if not isinstance(expr, Mul):
        return refl(expr)
    inner = _mul(regroup(expr.left), regroup(expr.right))
    parts = list(factors(inner.after))
    for i, head in enumerate(parts):
        if not isinstance(head, Prob):
            continue
        for j, tail in enumerate(parts):
            if i == j or not isinstance(tail, Prob):
                continue
            if head.inputs != tail.outputs | tail.inputs:
                continue
            names = head.outputs | head.inputs
            if len(set(map(base, names))) != len(names):
                continue
            joint = Prob(head.outputs | tail.outputs, tail.inputs)
            pair = Mul(head, tail)
            split = Rewrite(joint, pair, "chain")
            join = Rewrite(pair, joint, "symm", (split,))
            rest = [p for k, p in enumerate(parts) if k not in (i, j)]
            step = _mul(join, refl(product(rest))) if rest else join
            return _then(
                expr,
                [
                    inner,
                    _perm(inner.after, step.before),
                    step,
                    regroup(step.after),
                ],
            )
    return inner


def _reverse(step: Rewrite) -> Rewrite:
    return Rewrite(step.after, step.before, "symm", (step,))


def _flatten_sum(expr: Sum) -> Rewrite | None:
    """Bring one inner sum into the outer scope without capturing names."""
    parts = factors(expr.body)
    for i, inner in enumerate(parts):
        if not isinstance(inner, Sum):
            continue
        bound = expr.variables | inner.variables
        if (
            expr.variables & inner.variables
            or len(set(map(version, bound))) != 1
        ):
            continue
        others = parts[:i] + parts[i + 1 :]
        body = inner.body
        steps = []
        if others:
            kept = product(others)
            if free(kept) & inner.variables:
                continue
            body = Mul(kept, body)
            pair = Mul(kept, inner)
            steps.append(_perm(expr.body, pair))
            steps.append(
                _reverse(Rewrite(Sum(inner.variables, body), pair, "sum_mul"))
            )
        else:
            steps.append(_perm(expr.body, inner))
        nested = _sum(expr.variables, _then(expr.body, steps))
        merge = _reverse(Rewrite(Sum(bound, body), nested.after, "sum_union"))
        return _then(expr, [nested, merge])
    return None


def _join_readers(graph: ADMG, body: LeanExpr, name: str) -> Rewrite | None:
    """Build one joint kernel from the factors that read a bound name."""
    readers = [p for p in factors(body) if name in free(p)]
    producers = [
        p for p in readers if isinstance(p, Prob) and name in p.outputs
    ]
    if len(producers) != 1:
        return None
    joint = producers[0]
    readers.remove(joint)
    current = body
    steps = []
    while readers:
        # Prefer exact chain-rule pairs. A missing observation can be
        # inserted only with a graphical Rule 1 witness at that very step.
        given = joint.outputs | joint.inputs
        choices = [
            p for p in readers if isinstance(p, Prob) and p.inputs <= given
        ]
        for head in sorted(choices, key=lambda p: -len(p.inputs)):
            names = given | head.outputs
            if head.outputs & given or len(set(map(base, names))) != len(
                names
            ):
                continue
            expanded = head
            insertions = []
            for v in sorted(given - head.inputs):
                if not graph.d_separated(
                    set(map(base, head.outputs)),
                    {base(v)},
                    set(map(base, expanded.inputs)),
                ):
                    break
                larger = Prob(head.outputs, expanded.inputs | {v})
                insertions.append(_reverse(Rewrite(larger, expanded, "rule1")))
                expanded = larger
            else:
                break
        else:
            return None
        combined = Prob(joint.outputs | head.outputs, joint.inputs)
        pair = Mul(head, joint)
        join = _then(
            pair,
            [
                _mul(_then(head, insertions), refl(joint)),
                _reverse(Rewrite(combined, Mul(expanded, joint), "chain")),
            ],
        )
        remaining = list(factors(current))
        remaining.remove(head)
        remaining.remove(joint)
        if remaining:
            join = _mul(join, refl(product(remaining)))
        steps.extend([_perm(current, join.before), join])
        current = join.after
        joint = combined
        readers.remove(head)
    return _then(body, steps)


def eliminate(graph: ADMG, expr: LeanExpr) -> Rewrite:
    """Greedily eliminate indices, preferring the smallest factor scopes."""
    if isinstance(expr, Mul):
        return _mul(eliminate(graph, expr.left), eliminate(graph, expr.right))
    if isinstance(expr, Div):
        return _div(
            eliminate(graph, expr.numerator),
            eliminate(graph, expr.denominator),
        )
    if not isinstance(expr, Sum):
        return refl(expr)
    inner = _sum(expr.variables, eliminate(graph, expr.body))
    current = inner.after
    steps = [inner]
    reducer = Simplifier(graph, split=False)
    while isinstance(current, Sum):
        flat = _flatten_sum(current)
        if flat:
            steps.append(flat)
            current = flat.after
            continue
        scopes = [free(p) for p in factors(current.body)]
        order = sorted(
            current.variables,
            key=lambda v: (
                len(frozenset().union(*(s for s in scopes if v in s))),
                v,
            ),
        )
        for name in order:
            join = _join_readers(graph, current.body, name)
            if join is None:
                continue
            joined = _sum(current.variables, join)
            assert isinstance(joined.after, Sum)
            reduced = reducer._eliminate(joined.after, index=name)
            if reduced is not None:
                steps.extend([joined, reduced])
                current = reduced.after
                break
        else:
            break
    return _then(expr, steps)


def simplifications(graph: ADMG, expr: LeanExpr) -> list[Rewrite]:
    """Return the rewritings of ``expr`` that change it, the mildest first.

    The first keeps joint terms whole; the second also splits them by the
    chain rule.
    """
    whole = Simplifier(graph, split=False).simplify(expr)
    split = Simplifier(graph, split=True).simplify(whole.after)
    both = _then(expr, [whole, split])
    joined = regroup(expr)
    candidates = [whole, both]
    if not joined.trivial:
        reduced = Simplifier(graph, split=False).simplify(joined.after)
        reordered = Simplifier(graph, split=True).simplify(reduced.after)
        candidates.extend(
            [
                joined,
                _then(expr, [joined, reduced]),
                _then(expr, [joined, reduced, reordered]),
            ]
        )
    found = dict.fromkeys(candidates)
    return [rewrite for rewrite in found if not rewrite.trivial]
