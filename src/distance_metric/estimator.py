"""Estimate distance over uniform valid node orders and edge permutations.

Validity decreases along each chain. Binary search finds each formula's
first invalid position, hence the size of its valid prefix. HiProF answers
are probabilistic and restricted to linear-Gaussian models. No verdict
cache is used; only the base-graph checks are shared across chains.
"""

from __future__ import annotations

import random
import re
from collections.abc import Callable
from dataclasses import dataclass, field, replace
from itertools import combinations
from math import fsum
from time import perf_counter

from hiprof import HPFalsifier

from formula_search.graph import ADMG

from .config import DistanceConfig
from .edges import EdgeFamily, resolve_edges, sample_topological_order


@dataclass(frozen=True)
class DistanceResult:
    distance: float
    interval: tuple[float, float]
    n_chains: int
    verifier_calls: int
    verifier_call_budget: int
    elapsed_seconds: float
    sampling_failure_probability: float
    verifier_failure_bound: float
    total_failure_bound: float
    n_formulas: int = 2
    n_pairs: int = 1
    sampling_mode: str = "explicit_edges"
    topological_permutation_attempts: int = 0
    topological_order_counts: dict[tuple[str, ...], int] = field(
        default_factory=dict
    )
    # Mean chain distance of each formula pair (i, j), i < j. Every pair
    # uses the same chains, so the matrix is a sample mean of metrics.
    pair_distances: dict[tuple[int, int], float] = field(default_factory=dict)
    # Filled only when estimate_distance(..., record_chains=True).
    chains: tuple[ChainRecord, ...] = ()


@dataclass(frozen=True)
class ChainRecord:
    """One sampled chain: its additions in order and each formula's boundary.

    A boundary is the number of valid graphs in the chain, counting the
    base graph, under the monotonicity assumption used by binary search.
    """

    edges: tuple[str, ...]
    boundaries: tuple[int, ...]


def _validate_family(config: DistanceConfig) -> tuple[str, ...]:
    """Require distinct new edges on fixed nodes and an acyclic full graph."""
    edges = resolve_edges(config).optional_edges
    _validate_formulas(config)
    return edges


def _validate_formulas(config: DistanceConfig) -> None:
    if any(re.search(r"\bdo\s*\(", formula) for formula in config.formulas):
        raise ValueError("All candidate formulas must be observational")


def _first_invalid(m: int, valid: Callable[[int], bool]) -> int:
    """Graph 0 is known valid; m+1 is a sentinel meaning all graphs valid.

    Query only positions 1..m. The returned index also equals the number
    of valid graphs in this chain, counting the starting graph.
    """
    low, high = 0, m + 1
    while high - low > 1:
        middle = (low + high) // 2
        if valid(middle):
            low = middle
        else:
            high = middle
    return high


def _chain_boundaries(
    config: DistanceConfig,
    order: list[str],
    valid: Callable[[str, str], bool],
) -> tuple[int, ...]:
    """Binary-search each formula's boundary once per chain."""

    def boundary(formula: str) -> int:
        return _first_invalid(
            len(order),
            lambda k: valid("; ".join((config.graph, *order[:k])), formula),
        )

    return tuple(boundary(formula) for formula in config.formulas)


def _pair_distances(boundaries: tuple[int, ...]) -> tuple[float, ...]:
    """Jaccard distance of the valid prefixes, for pairs in index order."""
    return tuple(
        abs(first - second) / max(first, second)
        for first, second in combinations(boundaries, 2)
    )


def _pair_means(
    n_formulas: int, scores: list[tuple[float, ...]]
) -> dict[tuple[int, int], float]:
    """Average each pair's chain distances over all chains."""
    pairs = combinations(range(n_formulas), 2)
    columns = zip(*scores, strict=True)
    return {
        pair: fsum(column) / len(scores)
        for pair, column in zip(pairs, columns, strict=True)
    }


def _chain_distance(
    config: DistanceConfig,
    order: list[str],
    valid: Callable[[str, str], bool],
) -> float:
    pairs = _pair_distances(_chain_boundaries(config, order, valid))
    return fsum(pairs) / config.n_pairs


def _estimate(
    config: DistanceConfig, record_chains: bool = False
) -> DistanceResult:
    start = perf_counter()
    _validate_formulas(config)
    base = ADMG.parse(config.graph)
    sampled_orders = (
        config.optional_edges is None and config.topological_order is None
    )
    fixed_family = None if sampled_orders else resolve_edges(config)
    if fixed_family is None:
        # Every accepted order has n*(n-1)/2 forward pairs and includes all
        # existing directed edges. Thus the number of additions is constant.
        pairs = len(base.nodes) * (len(base.nodes) - 1) // 2
        edge_count = pairs - len(base.directed)
        if config.include_bidirected:
            edge_count += pairs - len(base.bidirected)
    else:
        edge_count = len(fixed_family.optional_edges)
    rng = random.Random(f"{config.seed}:chains")
    topo_rng = random.Random(f"{config.seed}:topological_orders")
    attempts = 0
    order_counts: dict[tuple[str, ...], int] = {}
    families: dict[tuple[str, ...], EdgeFamily] = {}
    calls = 0

    def valid(graph: str, formula: str) -> bool:
        nonlocal calls
        calls += 1
        return bool(
            HPFalsifier(graph).check(
                config.target, formula, target_bound=config.target_bound
            )
        )

    for index, formula in enumerate(config.formulas):
        if not valid(config.graph, formula):
            raise ValueError(
                f"formulas[{index}] failed verification on the base graph"
            )

    scores: list[tuple[float, ...]] = []
    records: list[ChainRecord] = []
    for _ in range(config.n_chains):
        if fixed_family is None:
            topo_order, draws = sample_topological_order(base, topo_rng)
            attempts += draws
            # Edge generation is deterministic for this config and order.
            # Still draw a fresh order and edge permutation for every chain.
            if topo_order not in families:
                families[topo_order] = resolve_edges(
                    replace(config, topological_order=topo_order)
                )
            family = families[topo_order]
            order_counts[topo_order] = order_counts.get(topo_order, 0) + 1
        else:
            family = fixed_family
        edges = family.optional_edges
        order = rng.sample(edges, len(edges))
        boundaries = _chain_boundaries(config, order, valid)
        scores.append(_pair_distances(boundaries))
        if record_chains:
            records.append(ChainRecord(tuple(order), boundaries))
    pair_distances = _pair_means(len(config.formulas), scores)
    distance = fsum(pair_distances.values()) / config.n_pairs
    call_budget = len(config.formulas) * (
        1 + config.n_chains * edge_count.bit_length()
    )
    verifier_bound = min(1.0, call_budget * config.target_bound)
    return DistanceResult(
        distance=distance,
        interval=(
            max(0.0, distance - config.epsilon),
            min(1.0, distance + config.epsilon),
        ),
        n_chains=config.n_chains,
        verifier_calls=calls,
        verifier_call_budget=call_budget,
        elapsed_seconds=perf_counter() - start,
        sampling_failure_probability=config.delta,
        verifier_failure_bound=verifier_bound,
        total_failure_bound=min(1.0, config.delta + verifier_bound),
        n_formulas=len(config.formulas),
        n_pairs=config.n_pairs,
        sampling_mode=(
            "uniform_topological_orders"
            if sampled_orders
            else (
                "explicit_edges"
                if config.optional_edges is not None
                else "fixed_topological_order"
            )
        ),
        topological_permutation_attempts=attempts,
        topological_order_counts=order_counts,
        pair_distances=pair_distances,
        chains=tuple(records),
    )


def estimate_distance(
    config: DistanceConfig, record_chains: bool = False
) -> DistanceResult:
    """Sample IID chains, binary-search validity boundaries, average distances.

    The interval targets expected chain Jaccard distance, not Jaccard over
    uniformly sampled graphs. For more than two formulas, it targets the
    mean over all distinct pairs. Every formula must pass on the base graph.
    The Hoeffding bound applies to the aggregate score, not each pair.
    Per chain, each formula's boundary is found once and shared by all pairs.
    The failure bound combines Hoeffding sampling error with a union bound
    on HiProF false acceptances, within its linear-Gaussian model family.

    By default each chain starts with rejection sampling of a uniform full
    variable permutation until it respects the base graph's arrows. Missing
    forward edges and (by default) missing bidirected edges are then shuffled.
    Explicit edge lists or an explicit order select a fixed-family experiment.

    Topological, edge-order, and verifier draws use separate seeded streams.
    The global Python RNG is restored afterward. Run sequentially: HiProF uses the global RNG,
    so concurrent threads using random would interfere with reproducibility.

    ``pair_distances`` holds each pair's own mean. With ``record_chains``,
    every chain's additions and boundaries are kept in ``chains``.
    """
    state = random.getstate()
    try:
        random.seed(f"{config.seed}:verification")
        return _estimate(config, record_chains)
    finally:
        random.setstate(state)
