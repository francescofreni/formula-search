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

from .config import DistanceConfig, NoveltyConfig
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


def _jaccard(first: int, second: int) -> float:
    """Jaccard distance of two valid prefixes, ``[0, first)`` and
    ``[0, second)``: positions where exactly one formula is valid over those
    where at least one is. Both prefixes contain the base graph."""
    return abs(first - second) / max(first, second)


def _chain_boundaries(
    config: DistanceConfig,
    order: list[str],
    valid: Callable[[str, str], bool],
) -> tuple[int, ...]:
    """Binary-search each formula's first invalid position, in order."""

    def boundary(formula: str) -> int:
        return _first_invalid(
            len(order),
            lambda k: valid("; ".join((config.graph, *order[:k])), formula),
        )

    return tuple(boundary(formula) for formula in config.formulas)


def _chain_distance(
    config: DistanceConfig,
    order: list[str],
    valid: Callable[[str, str], bool],
) -> float:
    boundaries = _chain_boundaries(config, order, valid)
    return (
        fsum(
            _jaccard(first, second)
            for first, second in combinations(boundaries, 2)
        )
        / config.n_pairs
    )


@dataclass
class _Chains:
    """Every formula's first invalid position on each sampled chain."""

    boundaries: list[tuple[int, ...]]
    verifier_calls: int
    edge_count: int
    sampling_mode: str
    topological_permutation_attempts: int
    topological_order_counts: dict[tuple[str, ...], int]


def _sample_boundaries(
    config: DistanceConfig,
    n_chains: int,
    name: Callable[[int], str] = lambda index: f"formulas[{index}]",
) -> _Chains:
    """Check every formula on the base graph, then sample ``n_chains`` chains.

    The chains depend only on the seed, graph and edge settings, never on
    the formulas, so estimates with the same settings share their chains.
    ``name`` labels a formula that fails on the base graph.
    """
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
                f"{name(index)} failed verification on the base graph"
            )

    boundaries = []
    for _ in range(n_chains):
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
        boundaries.append(_chain_boundaries(config, order, valid))
    return _Chains(
        boundaries=boundaries,
        verifier_calls=calls,
        edge_count=edge_count,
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
    )


def _estimate(config: DistanceConfig) -> DistanceResult:
    start = perf_counter()
    chains = _sample_boundaries(config, config.n_chains)
    total = 0.0
    for boundaries in chains.boundaries:
        total += (
            fsum(
                _jaccard(first, second)
                for first, second in combinations(boundaries, 2)
            )
            / config.n_pairs
        )
    distance = total / config.n_chains
    call_budget = len(config.formulas) * (
        1 + config.n_chains * chains.edge_count.bit_length()
    )
    verifier_bound = min(1.0, call_budget * config.target_bound)
    return DistanceResult(
        distance=distance,
        interval=(
            max(0.0, distance - config.epsilon),
            min(1.0, distance + config.epsilon),
        ),
        n_chains=config.n_chains,
        verifier_calls=chains.verifier_calls,
        verifier_call_budget=call_budget,
        elapsed_seconds=perf_counter() - start,
        sampling_failure_probability=config.delta,
        verifier_failure_bound=verifier_bound,
        total_failure_bound=min(1.0, config.delta + verifier_bound),
        n_formulas=len(config.formulas),
        n_pairs=config.n_pairs,
        sampling_mode=chains.sampling_mode,
        topological_permutation_attempts=(
            chains.topological_permutation_attempts
        ),
        topological_order_counts=chains.topological_order_counts,
    )


def estimate_distance(config: DistanceConfig) -> DistanceResult:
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
    """
    state = random.getstate()
    try:
        random.seed(f"{config.seed}:verification")
        return _estimate(config)
    finally:
        random.setstate(state)


@dataclass(frozen=True)
class NoveltyResult:
    """A formula's estimated distance to each reference, and the nearest.

    ``novelty`` is the smallest of ``distances``, the distance to
    ``nearest``; ``interval`` is novelty plus or minus epsilon, clipped to
    [0, 1]. Every distance is within epsilon of its expectation with
    probability at least ``1 - sampling_failure_probability``, given exact
    verdicts; ``total_failure_bound`` adds HiProF's union bound.
    """

    novelty: float
    nearest: str
    references: tuple[str, ...]
    distances: tuple[float, ...]
    interval: tuple[float, float]
    n_chains: int
    verifier_calls: int
    verifier_call_budget: int
    elapsed_seconds: float
    sampling_failure_probability: float
    verifier_failure_bound: float
    total_failure_bound: float
    sampling_mode: str
    topological_permutation_attempts: int
    topological_order_counts: dict[tuple[str, ...], int]


def _novelty(config: NoveltyConfig) -> NoveltyResult:
    start = perf_counter()
    pairwise = config.pairwise()
    references = tuple(config.references)
    chains = _sample_boundaries(
        pairwise,
        config.n_chains,
        name=lambda i: (
            "formula"
            if i == 0
            else f"references[{i - 1}] {references[i - 1]!r}"
        ),
    )
    totals = [0.0] * len(references)
    for boundaries in chains.boundaries:
        own = boundaries[0]
        for i, other in enumerate(boundaries[1:]):
            totals[i] += _jaccard(own, other)
    distances = tuple(total / config.n_chains for total in totals)
    novelty = min(distances)
    call_budget = len(pairwise.formulas) * (
        1 + config.n_chains * chains.edge_count.bit_length()
    )
    verifier_bound = min(1.0, call_budget * config.target_bound)
    return NoveltyResult(
        novelty=novelty,
        nearest=references[distances.index(novelty)],
        references=references,
        distances=distances,
        interval=(
            max(0.0, novelty - config.epsilon),
            min(1.0, novelty + config.epsilon),
        ),
        n_chains=config.n_chains,
        verifier_calls=chains.verifier_calls,
        verifier_call_budget=call_budget,
        elapsed_seconds=perf_counter() - start,
        sampling_failure_probability=config.delta,
        verifier_failure_bound=verifier_bound,
        total_failure_bound=min(1.0, config.delta + verifier_bound),
        sampling_mode=chains.sampling_mode,
        topological_permutation_attempts=(
            chains.topological_permutation_attempts
        ),
        topological_order_counts=chains.topological_order_counts,
    )


def estimate_novelty(config: NoveltyConfig) -> NoveltyResult:
    """Distance of one formula to the nearest of its references.

    Section 3.4 ("Binary Searching") of the note on verifier-guided search:
    the formula and every reference must hold on the base graph, and along
    each chain binary search finds where each first fails, once per chain
    for every formula. The chain distance to a reference is the Jaccard
    distance of the two valid prefixes; the distance is its mean over the
    chains, and the novelty is the smallest distance.

    The chains are those of :func:`estimate_distance` for the same seed and
    edge settings, so with one reference the novelty equals the distance of
    the pair, verdict for verdict. With ``r`` references this costs
    ``r + 1`` binary searches per chain, rather than ``2 r`` for ``r``
    separate pairwise estimates, on ``ceil(log(2 r / delta) / (2 eps^2))``
    chains, so that the minimum carries the guarantee too.

    Run sequentially: as in :func:`estimate_distance`, HiProF draws from the
    global RNG, which is seeded for the call and restored afterward.
    """
    state = random.getstate()
    try:
        random.seed(f"{config.seed}:verification")
        return _novelty(config)
    finally:
        random.setstate(state)
