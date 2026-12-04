"""Verify agent proposals and compare their validity domains to the ID baseline."""

import re
from itertools import combinations
from operator import itemgetter
from statistics import fmean
from typing import Any

from hiprof import HPFalsifier
from hiprof.formula import parse_and_validate

from distance_metric import DistanceConfig, estimate_distance

from ..baselines import identify
from ..docalculus import Query
from ..graph import ADMG


def verify_proposal(
    item: Any, query: Query, verifier: HPFalsifier
) -> dict[str, Any]:
    """Keep a verdict for every proposal, including malformed entries."""
    item = item if isinstance(item, dict) else {}
    formula = item.get("formula")
    report = {"formula": formula, "derivation": item.get("derivation")}
    try:
        if not isinstance(formula, str) or not formula.strip():
            raise ValueError("Expected a nonempty formula string.")
        if re.search(r"\bdo\s*\(", formula):
            raise ValueError("The right-hand side must be observational.")
        signature = parse_and_validate(formula).signature
        if not set(map(str, signature.inputs)) <= query.inputs:
            raise ValueError("Formula has free inputs outside the query.")
        accepted = verifier.check(str(query), formula)
    except ValueError as exc:
        return {**report, "status": "malformed", "reason": str(exc)}
    return {**report, "status": "accepted" if accepted else "falsified"}


def check_distances(
    graph: ADMG, query: Query, formulas: list[str]
) -> dict[str, Any]:
    """Compare verified proposals to each other and to ID on DAG extensions."""
    baseline = identify(
        str(graph), query.treatments, query.outcomes, query.conditions
    )
    if baseline is None:
        raise ValueError(f"ID could not identify {query} on {graph}")

    # The baseline can also be a proposal. Estimate each distinct pair once.
    unique = sorted({*formulas, baseline})
    distances = {(f, f): 0.0 for f in unique}
    for a, b in combinations(unique, 2):
        config = DistanceConfig(
            graph=str(graph),
            target=str(query),
            formulas=(a, b),
            include_bidirected=False,
        )
        distances[a, b] = distances[b, a] = estimate_distance(config).distance

    def mean_pairwise(group: list[str]) -> float:
        if len(group) < 2:
            return 0.0
        return fmean(distances[pair] for pair in combinations(group, 2))

    baseline_distances = [
        {"formula": f, "distance": distances[f, baseline]} for f in formulas
    ]
    return {
        "baseline_formula": baseline,
        "mean_pairwise_distance": mean_pairwise(formulas),
        "mean_pairwise_distance_with_baseline": mean_pairwise(
            [*formulas, baseline]
        ),
        "pairwise_distances": [
            {"formula_a": a, "formula_b": b, "distance": distances[a, b]}
            for a, b in combinations(formulas, 2)
        ],
        "baseline_distances": baseline_distances,
        "farthest_from_baseline": max(
            baseline_distances, key=itemgetter("distance"), default=None
        ),
    }
