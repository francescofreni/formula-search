"""Graphical criteria for factorization shapes, from do-calculus routes.

A shape ``sum_S prod_{V in S + {Y}} P(V | C_V)`` is derived from
``P(y | do(t))`` by the augmented library's route:

0. Weights (Rule 1): if ``Y _||_ W | T`` in ``G_{bar T}`` for summed
   ``W``, then ``P(y | do t) = sum_w P(w | C'_w) P(y | do t, w)``, with
   ``C'_w`` the part of the shape's ``C_w`` inside ``W + {t}`` (the weights
   must sum to one in some order); the steps below then run conditional on
   ``W``.
1. Chain rule along an order of a subset ``S'`` of ``S`` followed by
   ``Y``: ``P(y | do t) = sum_{S'} prod_V P(V | pre(V), do t)``. The
   factors of ``S - S'`` are added back at the end: once every other
   factor is shown not to depend on them, they sum to one (the shape's
   conditioning structure is acyclic).
2. For each factor, drop conditioning variables under the intervention:
   ``P(V | pre, do t) = P(V | C, do t)`` for ``C`` a subset of ``pre``
   when ``V _||_ pre - C | C, T`` in ``G_{bar T}``.
3. Remove ``do(t)``. Rule 2: ``P(V | C, do t) = P(V | C, t)`` when
   ``V _||_ T | C`` in ``G_{underline T}``. Rule 3: ``P(V | C, do t) =
   P(V | C)`` when ``V _||_ T | C`` in ``G_{bar T(C)}``, where ``T(C)`` is
   ``T`` unless ``T`` is an ancestor of ``C`` in ``G``.
3b. Front door (for the ``Y`` factor): ``P(y | Z, m, do t) = P(y | Z, do
   m)`` by Rule 2 on ``m`` and Rule 3 on ``t``; then ``P(y | Z, do m)``
   is chained over omitted variables and each factor loses ``do(m)``.
4. Each omitted variable either sums to one or is inserted into a factor
   (a derived one or one inserted earlier) by total probability,
   ``P(X | D) = sum_w P(w | D) P(X | D, w)``.
5. Optionally refactorize once: ``P(u | D) P(w | D, u) = P(w | D) P(u |
   D, w)``.
6. Match the shape's factors observationally: ``P(V | D) = P(V | C_V)``
   when ``V _||_ D - C_V | D & C_V`` and ``V _||_ C_V - D | D & C_V`` in
   ``G``, where ``D`` is ``C`` or ``C + {t}`` plus inserted variables.

Every step is sound by the do-calculus (Pearl 1995, Theorem 3) and the
global Markov property of the latent projection, so a graph with a route
is in the validity domain. Separation is m-separation, computed as
d-separation in the DAG with one latent parent per bidirected edge.
"""

from __future__ import annotations

import itertools
from collections.abc import Iterator
from dataclasses import dataclass

from experiments.linear_id_nontrivial.terms import Term
from linear_id.admg import ADMG


def _mutilate(
    graph: ADMG, into: set[str] | bool, out_of: set[str] | bool = False
) -> ADMG:
    """Remove edges into ``into`` (with their bidirected edges) and out of
    ``out_of``. ``True`` means ``{T}``."""
    into = {"T"} if into is True else set(into or ())
    out_of = {"T"} if out_of is True else set(out_of or ())
    directed = {
        (p, c) for p, c in graph.directed if c not in into and p not in out_of
    }
    bidirected = {e for e in graph.bidirected if not set(e) & into}
    return ADMG(graph.nodes, frozenset(directed), frozenset(bidirected))


def separated(graph: ADMG, xs: set[str], ys: set[str], zs: set[str]) -> bool:
    """m-separation of ``xs`` and ``ys`` given ``zs``."""
    xs, ys = set(xs) - set(zs), set(ys) - set(zs)
    if not xs or not ys:
        return True
    return bool(graph.library_dag().d_separated(xs, ys, zs))


def _ancestor_of(graph: ADMG, a: str, targets: set[str]) -> bool:
    return any(graph.descendant(a, z) for z in targets)


def _equal_conditionals(
    graph: ADMG, v: str, first: set[str], second: set[str]
) -> bool:
    common = first & second
    return separated(graph, {v}, first - second, common) and separated(
        graph, {v}, second - first, common
    )


@dataclass(frozen=True)
class Step:
    """How one factor ``P(V | pre, do x)`` loses ``do(x)``.

    :param variable: ``V``.
    :param before: ``pre``, the conditioning variables of the factor.
    :param kept: ``C``, the part of ``pre`` kept under the intervention.
    :param rule: 2 (condition on ``x``) or 3 (drop ``x``).
    :param treatment: ``x``: ``T``, or a mediator after a front-door step.
    """

    variable: str
    before: tuple[str, ...]
    kept: tuple[str, ...]
    rule: int
    treatment: str = "T"

    def given(self) -> set[str]:
        """The observational conditioning set ``C (+ x)``."""
        extra = {self.treatment} if self.rule == 2 else set()
        return set(self.kept) | extra


def _do_free(
    graph: ADMG, v: str, before: tuple[str, ...], treatment: str = "T"
) -> list[Step]:
    """Every way to remove ``do(x)`` from ``P(V | before, do x)``.

    With ``x`` a mediator ``M``, ``graph`` already has the edges into the
    earlier treatment removed.
    """
    bar = _mutilate(graph, {treatment})
    under = _mutilate(graph, set(), {treatment})
    pre = set(before)
    found = []
    for size in range(len(before) + 1):
        for kept in itertools.combinations(sorted(before), size):
            c = set(kept)
            if not separated(bar, {v}, pre - c, c | {treatment}):
                continue
            if separated(under, {v}, {treatment}, c):
                found.append(Step(v, before, kept, 2, treatment))
            rule3 = bar if not _ancestor_of(graph, treatment, c) else graph
            if separated(rule3, {v}, {treatment}, c):
                found.append(Step(v, before, kept, 3, treatment))
    return found


@dataclass(frozen=True)
class FrontDoor:
    """``P(y | Z, m, do t) = P(y | Z, do m)``, then a chain under ``do m``.

    :param mediator: ``m``, one of the chain variables before ``Y``.
    :param steps: The chain of ``P(y | Z, do m)`` over some omitted
        variables, each losing ``do(m)``.
    """

    mediator: str
    steps: tuple[Step, ...]


def _front_doors(
    graph: ADMG,
    before: tuple[str, ...],
    spare: tuple[str, ...],
) -> Iterator[tuple[FrontDoor, tuple[str, ...]]]:
    """Front-door rewrites of ``P(y | before, do t)``.

    Rule 2 on ``m``: ``Y _||_ M | Z, T`` in ``G_{bar T, underline M}``.
    Rule 3 on ``t``: ``Y _||_ T | Z, M`` in ``G_{bar M, bar T(Z)}``, with
    ``T(Z)`` empty when ``T`` is an ancestor of ``Z`` in ``G_{bar M}``.
    The result ``P(y | Z, do m)`` is chained over omitted variables
    ``spare`` and each factor loses ``do(m)``. Yields the rewrite and the
    omitted variables it uses.
    """
    for m in before:
        z = set(before) - {m}
        rule2 = _mutilate(graph, {"T"}, {m})
        if not separated(rule2, {"Y"}, {m}, z | {"T"}):
            continue
        bar_m = _mutilate(graph, {m})
        cut = {m} if _ancestor_of(bar_m, "T", z) else {m, "T"}
        if not separated(_mutilate(graph, cut), {"Y"}, {"T"}, z | {m}):
            continue
        for size in range(len(spare) + 1):
            for chosen in itertools.combinations(spare, size):
                for order in itertools.permutations(chosen):
                    sequence = list(order) + ["Y"]
                    zs = tuple(sorted(z))
                    options = [
                        _do_free(graph, v, zs + tuple(sequence[:i]), m)
                        for i, v in enumerate(sequence)
                    ]
                    if not all(options):
                        continue
                    for steps in itertools.product(*options):
                        yield FrontDoor(m, steps), chosen


Insertion = tuple[tuple[str, str], ...]


def _insertions(
    omitted: tuple[str, ...], sequence: list[str]
) -> list[Insertion]:
    """Ways to insert omitted variables by total probability.

    An insertion ``(w, X)`` rewrites the current factor ``P(X | D)`` as
    ``sum_w P(w | D) P(X | D, w)``, so ``X`` may also be a variable
    inserted earlier. Omitted variables not inserted sum to one.
    """
    out: list[Insertion] = []
    for size in range(len(omitted) + 1):
        for chosen in itertools.combinations(omitted, size):
            for order in itertools.permutations(chosen):
                targets: list[list[str]] = []
                for i in range(len(order)):
                    targets.append(sequence + list(order[:i]))
                for picked in itertools.product(*targets):
                    out.append(tuple(zip(order, picked, strict=True)))
    return out


Swap = tuple[str, str] | None


def _swaps(
    graph: ADMG, current: dict[str, set[str]]
) -> list[tuple[Swap, dict[str, set[str]]]]:
    """``current`` and its refactorizations by one swap.

    A swap ``(u, w)`` rewrites ``P(u | D) P(w | D, u)`` as ``P(w | D) P(u |
    D, w)`` (both are ``P(u, w | D)``), after matching ``w``'s set to
    ``D + {u}``.
    """
    out: list[tuple[Swap, dict[str, set[str]]]] = [(None, current)]
    for u, w in itertools.permutations(sorted(current), 2):
        if "Y" in (u, w):
            continue
        d = current[u]
        if w in d or not _equal_conditionals(graph, w, current[w], d | {u}):
            continue
        swapped = dict(current)
        swapped[w] = set(d)
        swapped[u] = d | {w}
        out.append(((u, w), swapped))
    return out


def _matches(
    graph: ADMG,
    given: dict[str, tuple[str, ...]],
    steps: tuple[Step, ...],
    insertion: Insertion,
    weights: dict[str, set[str]] | None = None,
) -> tuple[bool, Swap]:
    """Whether the derived factors match the shape, and the swap used."""
    current: dict[str, set[str]] = dict(weights or {})
    for step in steps:
        current[step.variable] = step.given()
    for w, target in insertion:
        current[w] = set(current[target])
        current[target] = current[target] | {w}
    for swap, final in _swaps(graph, current):
        if all(
            _equal_conditionals(graph, v, d, set(given[v]))
            for v, d in final.items()
        ):
            return True, swap
    return False, None


@dataclass(frozen=True)
class Route:
    """A derivation.

    :param weights: Summed variables ``W`` with ``P(y | do t, w) = P(y | do
        t)`` (Rule 1), whose factors in the shape are arbitrary weights.
    :param steps: The chain rule factors, each conditional on ``W``, and
        how each loses ``do(t)``.
    :param insertions: Total-probability insertions of the remaining
        summed variables.
    :param front_door: The front-door rewrite of the ``Y`` factor, if any.
    :param weight_given: The conditioning set of each weight's factor.
    :param swap: A final refactorization ``(u, w)``, if any.
    """

    weights: tuple[str, ...]
    steps: tuple[Step, ...]
    insertions: Insertion
    front_door: FrontDoor | None = None
    weight_given: tuple[tuple[str, tuple[str, ...]], ...] = ()
    swap: Swap = None


def _weights_ok(
    graph: ADMG, given: dict[str, tuple[str, ...]], weights: tuple[str, ...]
) -> dict[str, set[str]] | None:
    """Rule 1 for ``W``; returns the weight factors' conditioning sets.

    The factor of weight ``w`` conditions on the part of the shape's set
    inside ``W + {t}``, so the weights sum to one in some order.
    """
    sets = {w: set(given[w]) & (set(weights) | {"T"}) for w in weights}
    if len(weights) == 2:
        a, b = weights
        if b in sets[a] and a in sets[b]:
            return None
    if not weights:
        return sets
    bar = _mutilate(graph, into=True, out_of=False)
    if not separated(bar, {"Y"}, set(weights), {"T"}):
        return None
    return sets


def route(term: Term, graph: ADMG) -> Route | None:
    """Return a derivation of ``term`` on ``graph``, or ``None``."""
    given = dict(term.factors)
    for wsize in range(len(term.summed) + 1):
        for weights in itertools.combinations(term.summed, wsize):
            sets = _weights_ok(graph, given, weights)
            if sets is None:
                continue
            rest = tuple(w for w in term.summed if w not in weights)
            found = _chain_routes(graph, given, weights, rest, sets)
            if found is not None:
                return found
    return None


def _chain_routes(
    graph: ADMG,
    given: dict[str, tuple[str, ...]],
    weights: tuple[str, ...],
    rest: tuple[str, ...],
    sets: dict[str, set[str]],
) -> Route | None:
    weight_given = tuple((w, tuple(sorted(sets[w]))) for w in weights)
    for size in range(len(rest), -1, -1):
        for chosen in itertools.combinations(rest, size):
            omitted = tuple(w for w in rest if w not in chosen)
            for order in itertools.permutations(chosen):
                sequence = list(order) + ["Y"]
                options = [
                    _do_free(graph, v, weights + tuple(sequence[:i]))
                    for i, v in enumerate(sequence)
                ]
                if not all(options[:-1]):
                    continue
                insertions = _insertions(omitted, sequence)
                for steps in itertools.product(*options):
                    for insertion in insertions:
                        ok, swap = _matches(
                            graph, given, steps, insertion, sets
                        )
                        if ok:
                            return Route(
                                weights,
                                steps,
                                insertion,
                                None,
                                weight_given,
                                swap,
                            )
                found = _front_door_routes(
                    graph, given, weights, sequence, options, omitted, sets
                )
                if found is not None:
                    return found
    return None


def _front_door_routes(
    graph: ADMG,
    given: dict[str, tuple[str, ...]],
    weights: tuple[str, ...],
    sequence: list[str],
    options: list[list[Step]],
    omitted: tuple[str, ...],
    sets: dict[str, set[str]],
) -> Route | None:
    """Routes whose ``Y`` factor goes through a front-door rewrite."""
    weight_given = tuple((w, tuple(sorted(sets[w]))) for w in weights)
    before = weights + tuple(sequence[:-1])
    for front, used in _front_doors(graph, before, omitted):
        left = tuple(w for w in omitted if w not in used)
        chain = sequence[:-1] + [s.variable for s in front.steps]
        insertions = _insertions(left, chain)
        for steps in itertools.product(*options[:-1]):
            combined = tuple(steps) + front.steps
            for insertion in insertions:
                ok, swap = _matches(graph, given, combined, insertion, sets)
                if ok:
                    return Route(
                        weights,
                        tuple(steps),
                        insertion,
                        front,
                        weight_given,
                        swap,
                    )
    return None


def _p(v: str, given: set[str] | tuple[str, ...], do: str = "") -> str:
    names = sorted(u.lower() for u in given)
    if do:
        names.append(f"do {do.lower()}")
    return (
        f"P({v.lower()} | {', '.join(names)})" if names else f"P({v.lower()})"
    )


def _removal(s: Step) -> list[str]:
    x = s.treatment
    out = []
    if set(s.kept) != set(s.before):
        dropped = ", ".join(sorted(set(s.before) - set(s.kept)))
        out.append(
            f"{_p(s.variable, s.before, x)} = {_p(s.variable, s.kept, x)} "
            f"by Rule 1 ({s.variable} ⊥ {dropped} | {x}"
            f"{', ' if s.kept else ''}{', '.join(s.kept)} after cutting the "
            f"edges into {x})."
        )
    cond = ", ".join(s.kept) or "∅"
    if s.rule == 2:
        out.append(
            f"{_p(s.variable, s.kept, x)} = "
            f"{_p(s.variable, set(s.kept) | {x})} by Rule 2 "
            f"({s.variable} ⊥ {x} | {cond} after cutting the edges out of "
            f"{x})."
        )
    else:
        out.append(
            f"{_p(s.variable, s.kept, x)} = {_p(s.variable, s.kept)} by "
            f"Rule 3 ({s.variable} ⊥ {x} | {cond} after cutting the edges "
            f"into {x} unless {x} is an ancestor of {cond})."
        )
    return out


def _describe_chain(found: Route) -> list[str]:
    lines = []
    w = found.weights
    if w:
        lines.append(
            f"Rule 1: Y ⊥ {', '.join(w)} | T after cutting the edges into T,"
            f" so P(y | do t) = Σ_{{{', '.join(v.lower() for v in w)}}} "
            + " ".join(_p(v, c) for v, c in found.weight_given)
            + f" {_p('Y', w, 'T')}."
        )
    chain = [s.variable for s in found.steps if s.variable != "Y"]
    if chain:
        tail = ""
        if found.front_door:
            tail = f" {_p('Y', set(w) | set(chain), 'T')}"
        lines.append(
            f"Chain rule over {', '.join(chain)}: {_p('Y', w, 'T')} = "
            f"Σ_{{{', '.join(v.lower() for v in chain)}}} "
            + " ".join(_p(s.variable, s.before, "T") for s in found.steps)
            + tail
            + "."
        )
    for s in found.steps:
        lines += _removal(s)
    return lines


def _describe_front_door(found: Route) -> list[str]:
    if found.front_door is None:
        return []
    m = found.front_door.mediator
    chain = [s.variable for s in found.steps if s.variable != "Y"]
    before = set(found.weights) | set(chain)
    z = before - {m}
    lines = [
        f"Front door: {_p('Y', before, 'T')} = {_p('Y', z, m)} by Rule 2"
        f" on {m} and Rule 3 on T."
    ]
    if len(found.front_door.steps) > 1:
        lines.append(
            f"Chain rule: {_p('Y', z, m)} = Σ "
            + " ".join(
                _p(s.variable, s.before, m) for s in found.front_door.steps
            )
            + "."
        )
    for s in found.front_door.steps:
        lines += _removal(s)
    return lines


def describe(term: Term, found: Route) -> list[str]:
    """The derivation of ``term`` along ``found``, one step per line."""
    given = dict(term.factors)
    lines = _describe_chain(found) + _describe_front_door(found)
    for v, target in found.insertions:
        lines.append(
            f"Total probability: insert {v} into the factor of {target}."
        )
    present = {s.variable for s in found.steps} | set(found.weights) | {"Y"}
    if found.front_door is not None:
        present |= {s.variable for s in found.front_door.steps}
    present |= {v for v, _ in found.insertions}
    for v in term.summed:
        if v not in present:
            lines.append(f"{_p(v, given[v])} sums to one over {v.lower()}.")
    if found.swap is not None:
        u, v = found.swap
        lines.append(
            f"Refactorize: P({u.lower()} | D) P({v.lower()} | D, "
            f"{u.lower()}) = P({v.lower()} | D) P({u.lower()} | D, "
            f"{v.lower()})."
        )
    lines.append(
        "Match each factor to the formula's by conditional independences "
        "in G (global Markov property)."
    )
    return lines
