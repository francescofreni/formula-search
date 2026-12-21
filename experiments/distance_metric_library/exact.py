"""Exact distances from a validity table over a fixed edge family.

Validity is monotone along chains: a formula that identifies the target on
a graph also identifies it on every subgraph, because the subgraph's models
are among the supergraph's. A table can still break this through verifier
errors, so the check below counts violations instead of assuming them away.

Three quantities are computed for each formula pair:

* ``chain_binary``: the mean over all ``m!`` chains of the Jaccard distance
  between the valid prefixes that binary search finds. This is the exact
  expectation of the estimator's per-chain score.
* ``chain_linear``: the same mean, with each chain's actual sets of valid
  positions. It equals ``chain_binary`` when the table is monotone.
* ``graph``: the Jaccard distance between the sets of valid subgraphs,
  counting every subgraph once.
"""

from __future__ import annotations

from dataclasses import dataclass
from itertools import combinations, permutations
from math import fsum

from distance_metric.estimator import _first_invalid

from .oracle import Table

Pair = tuple[int, int]


@dataclass(frozen=True)
class ExactResult:
    chain_binary: dict[Pair, float]
    chain_linear: dict[Pair, float]
    graph: dict[Pair, float]
    n_chains: int
    # Chains where some formula is valid again after its first failure.
    nonmonotone_chains: int
    # Subgraph pairs G ⊂ G + e where a formula is invalid on G only.
    nonmonotone_cells: int


def _jaccard(first: set[int], second: set[int]) -> float:
    union = first | second
    return len(first ^ second) / len(union) if union else 0.0


def exact_distances(table: Table, m: int) -> ExactResult:
    if set(table) != set(range(1 << m)):
        raise ValueError("The table must cover every subgraph")
    n = len(table[0])
    if not all(table[0]):
        raise ValueError("Every formula must be valid on the base graph")
    pairs = list(combinations(range(n), 2))

    cells = sum(
        1
        for mask in table
        for e in range(m)
        if not mask >> e & 1
        for i in range(n)
        if table[mask | 1 << e][i] and not table[mask][i]
    )

    binary = {pair: [] for pair in pairs}
    linear = {pair: [] for pair in pairs}
    bad_chains = 0
    count = 0
    for order in permutations(range(m)):
        count += 1
        masks = [0]
        for e in order:
            masks.append(masks[-1] | 1 << e)
        positions = [
            {k for k, mask in enumerate(masks) if table[mask][i]}
            for i in range(n)
        ]
        bounds = [
            _first_invalid(m, lambda k, i=i, ms=masks: table[ms[k]][i])
            for i in range(n)
        ]
        if any(
            p != set(range(b)) for p, b in zip(positions, bounds, strict=True)
        ):
            bad_chains += 1
        for i, j in pairs:
            first, second = bounds[i], bounds[j]
            binary[i, j].append(abs(first - second) / max(first, second))
            linear[i, j].append(_jaccard(positions[i], positions[j]))

    graph = {
        (i, j): _jaccard(
            {mask for mask in table if table[mask][i]},
            {mask for mask in table if table[mask][j]},
        )
        for i, j in pairs
    }
    return ExactResult(
        chain_binary={p: fsum(v) / count for p, v in binary.items()},
        chain_linear={p: fsum(v) / count for p, v in linear.items()},
        graph=graph,
        n_chains=count,
        nonmonotone_chains=bad_chains,
        nonmonotone_cells=cells,
    )
