"""How much of a span solution the library formulas reach.

:func:`linear_id.span.span_solve` solves ``sum_j c_j tau_j - lambda theta =
0`` on the model. Its kernel splits like ``ker M``:

* the part with ``lambda != 0``, the valid combinations modulo the rest,
  which has dimension one when any combination is valid; and
* the part with ``lambda = 0``, the model relations. Relations that vanish
  on the whole simplex are identities and are functionally trivial.

The library formulas ``e_j`` reach the first part as soon as one is valid,
and in the second part they reach the differences ``e_i - e_j``. The gap is
the dimension of the relations, modulo identities, that no difference of
library formulas gives. It is measured within the dictionary, so it is a
lower bound on the gap in the space of all formulas.

Every rank is computed exactly over the integers. The gap examples are
chosen by echelon reduction modulo a prime; rows independent modulo a
prime are independent over the rationals, so each example is outside the
library's reach.
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass

from flint import fmpq, fmpz_mat, nmod_mat

from linear_id.factored import small_primes
from linear_id.span import Exact, SpanSolution, _echelon, _reduce


@dataclass(frozen=True)
class LibraryGap:
    """The library's reach in a span solution.

    :param contained: Whether every library formula is a valid combination,
        i.e. ``e_j - particular`` lies in the span of the relations and
        identities.
    :param library: Number of library formulas.
    :param library_distinct: Number of functionally distinct library
        formulas: the rank of the ``e_j`` modulo identities.
    :param w_dim: Dimension of the valid part, one if any combination is
        valid.
    :param w_library: Dimension of that part the library reaches.
    :param w_gap: ``w_dim - w_library``.
    :param relations: Dimension of the relations modulo identities.
    :param library_relations: Dimension of the differences of library
        formulas modulo identities.
    :param gap: ``relations - library_relations``.
    :param gap_basis: Relations independent of the identities and of the
        library differences, at most the number of examples asked for.
    """

    contained: bool
    library: int
    library_distinct: int
    w_dim: int
    w_library: int
    w_gap: int
    relations: int
    library_relations: int
    gap: int
    gap_basis: tuple[Exact, ...]


def _integer_row(row: Sequence[fmpq]) -> list[int]:
    scale = math.lcm(*(int(c.q) for c in row)) if row else 1
    return [int(c.p) * (scale // int(c.q)) for c in row]


def _rank(rows: list[list[int]], width: int) -> int:
    if not rows:
        return 0
    return int(fmpz_mat(len(rows), width, [v for r in rows for v in r]).rank())


def _unit(width: int, j: int) -> list[int]:
    row = [0] * width
    row[j] = 1
    return row


def _independent(
    fixed: list[list[int]], candidates: list[list[int]], count: int
) -> list[int]:
    """Indices of candidates independent of ``fixed`` and earlier picks.

    Uses the pivot columns of the transposed matrix modulo a prime.
    """
    if not candidates or count <= 0:
        return []
    prime = small_primes(1)[0]
    rows = fixed + candidates
    width = len(rows[0])
    transposed = [[row[i] % prime for row in rows] for i in range(width)]
    flat = [v for r in transposed for v in r]
    echelon, rank = nmod_mat(width, len(rows), flat, prime).rref()
    picked = []
    for i in range(rank):
        pivot = next(j for j in range(len(rows)) if int(echelon[i, j]))
        if pivot >= len(fixed):
            picked.append(pivot - len(fixed))
            if len(picked) == count:
                break
    return picked


def library_gap(
    solution: SpanSolution, library: Sequence[int], examples: int = 5
) -> LibraryGap:
    """Measure how much of ``solution`` the terms ``library`` reach.

    :param library: Indices of the library formulas in ``solution.terms``.
    :param examples: Most gap relations to return.
    """
    width = len(solution.terms)
    library = list(library)
    identities = [_integer_row(r) for r in solution.identities]
    relations = [_integer_row(r) for r in solution.relations]
    units = [_unit(width, j) for j in library]
    differences = [
        [a - b for a, b in zip(row, units[0], strict=True)]
        for row in units[1:]
    ]
    base = _rank(identities, width)
    contained = any_valid = False
    if solution.particular is not None and library:
        particular = _integer_row(solution.particular)
        scale = math.lcm(*(int(c.q) for c in solution.particular))
        shifted = [
            [scale * u - p for u, p in zip(row, particular, strict=True)]
            for row in units
        ]
        spanned = _rank(relations + identities, width)
        contained = _rank(relations + identities + shifted, width) == spanned
        any_valid = contained or any(
            _rank(relations + identities + [row], width) == spanned
            for row in shifted
        )
    distinct = _rank(identities + units, width) - base
    reached = _rank(identities + differences, width) - base
    w_dim = 0 if solution.particular is None else 1
    w_library = 1 if any_valid else 0
    picks = _independent(identities + differences, relations, examples)
    return LibraryGap(
        contained,
        len(library),
        distinct,
        w_dim,
        w_library,
        w_dim - w_library,
        len(relations),
        reached,
        len(relations) - reached,
        tuple(solution.relations[i] for i in picks),
    )


def functional_classes(solution: SpanSolution) -> list[int]:
    """First equivalent term for each column, as in Yahang's gap_record."""
    width = len(solution.terms)
    identities = [_integer_row(row) for row in solution.identities]
    if not identities:
        return list(range(width))

    # Screen by residues, then confirm each match by exact integer rank.
    prime = small_primes(1)[0]
    rows = _echelon(identities, width, prime)
    rank = _rank(identities, width)
    groups: dict[tuple[int, ...], list[int]] = {}
    representatives = []
    for j in range(width):
        key = tuple(_reduce(_unit(width, j), rows, prime))
        group = groups.setdefault(key, [])
        for i in group:
            difference = _unit(width, j)
            difference[i] = -1
            if _rank([*identities, difference], width) == rank:
                representatives.append(i)
                break
        else:
            group.append(j)
            representatives.append(j)
    return representatives
