"""Propose identifying formulas, verify them, and compare their validity domains."""

import argparse
import json
import re
from itertools import combinations
from operator import itemgetter
from statistics import fmean
from typing import Any

from hiprof import HPFalsifier
from hiprof.formula import parse_and_validate

from distance_metric import DistanceConfig, estimate_distance

from ...baselines import identify
from ...docalculus import Query
from ...graph import ADMG
from ..chatgpt import ChatGPT
from . import parse_problem
from .prompts import PROMPTS, render_prompt


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--graph", required=True, help='e.g. "Z -> X; Z -> Y; X -> Y"'
    )
    parser.add_argument("--query", required=True, help='e.g. "p(Y | do(X))"')
    parser.add_argument("--prompt", choices=PROMPTS, default="basic")
    args = parser.parse_args()
    graph, query = parse_problem(args.graph, args.query)
    report = run(graph, query, args.prompt)
    report.update(check_distances(graph, query, report["verified_formulas"]))
    print(json.dumps(report, indent=2))


def run(graph: ADMG, query: Query, version: str) -> dict[str, Any]:
    """Return the proposals with their verdicts and the formulas accepted on the DAG."""
    prompt = render_prompt(graph, query, variant=version)
    model = ChatGPT(max_retries=0)
    proposals = json.loads(model.complete(prompt))
    if not isinstance(proposals, list):
        raise ValueError(
            "Expected ChatGPT to return a JSON array of proposals."
        )

    verifier = HPFalsifier(str(graph))
    verdicts = [verify_proposal(item, query, verifier) for item in proposals]
    return {
        "proposals": verdicts,
        "verified_formulas": [
            v["formula"] for v in verdicts if v["status"] == "accepted"
        ],
    }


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
    unique = sorted({*formulas, baseline}) # Put in a set to remove duplicates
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


if __name__ == "__main__":
    main()
