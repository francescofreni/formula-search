"""Estimate mean chain Jaccard distance between identifying formulas."""

from __future__ import annotations

import random
import re
import sys
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from dataclasses import dataclass, field, replace
from functools import lru_cache
from itertools import combinations
from math import fsum
from time import perf_counter

import numpy as np
from hiprof import HPFalsifier

from formula_search.graph import ADMG

from .config import DistanceConfig
from .edges import EdgeFamily, resolve_edges, sample_topological_order


@dataclass(frozen=True)
class ChainRecord:
    edges: tuple[str, ...]
    boundaries: tuple[int, ...]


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

    chains: tuple[ChainRecord, ...] = ()


def _validate_family(config: DistanceConfig) -> tuple[str, ...]:
    edges = resolve_edges(config).optional_edges
    _validate_formulas(config)
    return edges


def _validate_formulas(config: DistanceConfig) -> None:
    if any(re.search(r"\bdo\s*\(", formula) for formula in config.formulas):
        raise ValueError("All candidate formulas must be observational")


def _first_invalid(m: int, valid: Callable[[int], bool]) -> int:
    """Validity is a prefix starting at graph 0. Its length is the first
    invalid index, or m + 1 if the entire chain is valid."""
    low, high = 0, m + 1
    while high - low > 1:
        middle = (low + high) // 2
        if valid(middle):
            low = middle
        else:
            high = middle
    return high


def _print_chain(chain: int, total: int, graph: str, order: list[str]) -> None:
    if chain > 1:
        print("\n" + "=" * 64, file=sys.stderr)
    print(f"Chain {chain}/{total}", file=sys.stderr)
    print(f"  G0: {graph}", file=sys.stderr)
    for position, edge in enumerate(order, 1):
        print(f"  G{position}: + {edge}", file=sys.stderr)


def _boundaries(
    config: DistanceConfig,
    order: list[str],
    valid: Callable[[str, str], bool],
) -> list[int]:
    def boundary(index: int, formula: str) -> int:
        if config.verbose:
            print(f"  Formula {index}: {formula}", file=sys.stderr)
            print("    Binary search:", file=sys.stderr)

        def probe(k: int) -> bool:
            passed = valid("; ".join((config.graph, *order[:k])), formula)
            if config.verbose:
                verdict = "valid" if passed else "invalid"
                print(f"      G{k}: {verdict}", file=sys.stderr)
            return passed

        first_invalid = _first_invalid(len(order), probe)
        if config.verbose:
            outcome = (
                f"first invalid: G{first_invalid}"
                if first_invalid <= len(order)
                else "valid throughout"
            )
            print(
                f"    Valid prefix: {first_invalid}/{len(order) + 1} graphs"
                f" ({outcome})",
                file=sys.stderr,
            )
        return first_invalid

    return [
        boundary(index, formula)
        for index, formula in enumerate(config.formulas, 1)
    ]


def _prefix_distance(first: int, second: int) -> float:
    return abs(first - second) / max(first, second)


def _chain_distance(
    config: DistanceConfig,
    order: list[str],
    valid: Callable[[str, str], bool],
    records: list[ChainRecord] | None = None,
) -> float:
    boundaries = _boundaries(config, order, valid)
    if records is not None:
        records.append(ChainRecord(tuple(order), tuple(boundaries)))
    distance = (
        fsum(
            _prefix_distance(first, second)
            for first, second in combinations(boundaries, 2)
        )
        / config.n_pairs
    )
    if config.verbose:
        detail = f"mean of {config.n_pairs} pairwise distances"
        if len(boundaries) == 2:
            first, second = boundaries
            detail = (
                f"|{first} - {second}| / max({first}, {second})"
                f" = {abs(first - second)}/{max(first, second)}"
            )
        print(f"  Chain distance: {detail} = {distance:g}", file=sys.stderr)
    return distance


def _fixed_family(config: DistanceConfig) -> EdgeFamily | None:
    if config.optional_edges is None and config.topological_order is None:
        return None
    return resolve_edges(config)


def _chains(
    config: DistanceConfig,
    base: ADMG,
    fixed_family: EdgeFamily | None,
) -> Iterator[tuple[list[str], tuple[str, ...], int]]:
    rng = random.Random(f"{config.seed}:chains")
    topo_rng = random.Random(f"{config.seed}:topological_orders")
    families: dict[tuple[str, ...], EdgeFamily] = {}
    for chain in range(1, config.n_chains + 1):
        if fixed_family is None:
            topo_order, draws = sample_topological_order(base, topo_rng)
            if topo_order not in families:
                families[topo_order] = resolve_edges(
                    replace(config, topological_order=topo_order)
                )
            family = families[topo_order]
        else:
            family = fixed_family
            draws = 0
        edges = family.optional_edges
        order = rng.sample(edges, len(edges))
        if config.verbose:
            _print_chain(chain, config.n_chains, config.graph, order)
        yield order, family.topological_order, draws


@contextmanager
def _verifier(
    config: DistanceConfig,
) -> Iterator[Callable[[str, str], bool]]:
    _validate_formulas(config)

    def valid(graph: str, formula: str) -> bool:
        return bool(
            HPFalsifier(graph).check(
                config.target, formula, target_bound=config.target_bound
            )
        )

    state = random.getstate()
    try:
        random.seed(f"{config.seed}:verification")
        for index, formula in enumerate(config.formulas):
            if not valid(config.graph, formula):
                raise ValueError(
                    f"formulas[{index}] failed verification on the base graph"
                )
        yield valid
    finally:
        random.setstate(state)


def estimate_profiles(config: DistanceConfig) -> dict[str, np.ndarray]:
    """Keep each formula's valid prefix length on each shared chain."""
    base = ADMG.parse(config.graph)
    fixed = _fixed_family(config)
    profiles = np.empty(
        (len(config.formulas), config.n_chains), dtype=np.int64
    )
    with _verifier(config) as check:
        valid = lru_cache(maxsize=32768)(check)
        for i, (order, _, _) in enumerate(_chains(config, base, fixed)):
            profiles[:, i] = _boundaries(config, order, valid)
    return dict(zip(config.formulas, profiles, strict=True))


def profile_distance(a: np.ndarray, b: np.ndarray) -> float:
    return float(np.mean(np.abs(a - b) / np.maximum(a, b)))


def mean_pairwise(profiles: list[np.ndarray]) -> float:
    """Sum pair distances on each chain without building a pair matrix."""
    n = len(profiles)
    if n < 2:
        return 0.0
    lengths = np.sort(profiles, axis=0)
    # For sorted prefixes, the distance to every earlier prefix has the
    # same denominator. Sum their differences using one running total.
    gaps = np.arange(1, n + 1)[:, None] * lengths - lengths.cumsum(axis=0)
    return float(
        (gaps / lengths).sum() / (lengths.shape[1] * n * (n - 1) // 2)
    )


def estimate_pairwise_distances(
    config: DistanceConfig,
) -> dict[tuple[str, str], float]:
    """Score each distinct pair on shared chains, reusing graph verdicts."""
    profiles = estimate_profiles(config)
    return {
        (a, b): profile_distance(profiles[a], profiles[b])
        for a, b in combinations(config.formulas, 2)
    }


def estimate_distance(
    config: DistanceConfig, *, record_chains: bool = False
) -> DistanceResult:
    """Estimate the expected pairwise Jaccard distance between valid prefixes.

    All formulas must pass on the base graph. The bounds apply to the mean
    over chains and formula pairs within HiProF's linear-Gaussian model
    family. Run sequentially because HiProF uses Python's global RNG.
    """
    start = perf_counter()
    base = ADMG.parse(config.graph)
    fixed_family = _fixed_family(config)
    if fixed_family is None:
        # All topological orders admit the same number of edge additions.
        pairs = len(base.nodes) * (len(base.nodes) - 1) // 2
        edge_count = pairs - len(base.directed)
        if config.include_bidirected:
            edge_count += pairs - len(base.bidirected)
    else:
        edge_count = len(fixed_family.optional_edges)
    attempts = 0
    order_counts: dict[tuple[str, ...], int] = {}
    calls = len(config.formulas)

    def valid(graph: str, formula: str) -> bool:
        nonlocal calls
        calls += 1
        return check(graph, formula)

    records: list[ChainRecord] = []
    total = 0.0
    n_chains = config.n_chains
    with _verifier(config) as check:
        for order, topo_order, draws in _chains(config, base, fixed_family):
            if fixed_family is None:
                attempts += draws
                order_counts[topo_order] = order_counts.get(topo_order, 0) + 1
            if record_chains:
                total += _chain_distance(config, order, valid, records)
            else:
                total += _chain_distance(config, order, valid)
    distance = total / n_chains
    call_budget = len(config.formulas) * (
        1 + n_chains * edge_count.bit_length()
    )
    verifier_bound = min(1.0, call_budget * config.target_bound)
    return DistanceResult(
        distance=distance,
        interval=(
            max(0.0, distance - config.epsilon),
            min(1.0, distance + config.epsilon),
        ),
        n_chains=n_chains,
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
            if fixed_family is None
            else (
                "explicit_edges"
                if config.optional_edges is not None
                else "fixed_topological_order"
            )
        ),
        topological_permutation_attempts=attempts,
        topological_order_counts=order_counts,
        chains=tuple(records),
    )
