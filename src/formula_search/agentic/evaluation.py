"""Verify agent proposals and compare their validity domains to the library."""

import re
from dataclasses import asdict, dataclass, field
from itertools import combinations
from operator import itemgetter
from statistics import fmean
from typing import Any, Literal, TypedDict

from causalforge import EnumerationLimitError
from hiprof import HPFalsifier
from hiprof.formula import parse_and_validate

from distance_metric import DistanceConfig, estimate_pairwise_distances

from ..baselines import identify
from ..baselines.library import library_formulas
from ..docalculus import Query
from ..graph import ADMG


class CheckedProposal(TypedDict):
    formula: str
    derivation: object
    status: Literal["accepted", "falsified"]


class MalformedProposal(TypedDict):
    formula: object
    derivation: object
    status: Literal["malformed"]
    reason: str


ProposalVerdict = CheckedProposal | MalformedProposal


@dataclass
class RunResult:
    """Proposals in submission order, including repeated formulas."""

    proposals: list[ProposalVerdict] = field(default_factory=list)
    verified_formulas: list[str] = field(default_factory=list)

    def record(self, verdict: ProposalVerdict) -> None:
        self.proposals.append(verdict)
        if verdict["status"] == "accepted":
            self.verified_formulas.append(verdict["formula"])


def verify_proposal(
    item: object, query: Query, verifier: HPFalsifier
) -> ProposalVerdict:
    """Keep a verdict for every proposal, including malformed entries."""
    item = item if isinstance(item, dict) else {}
    formula = item.get("formula")
    derivation = item.get("derivation")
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
        return {
            "formula": formula,
            "derivation": derivation,
            "status": "malformed",
            "reason": str(exc),
        }
    return {
        "formula": formula,
        "derivation": derivation,
        "status": "accepted" if accepted else "falsified",
    }


def check_distances(
    graph: ADMG, query: Query, formulas: list[str]
) -> dict[str, Any]:
    """Compare verified proposals to each other, ID and the full library."""
    baseline = identify(
        str(graph), query.treatments, query.outcomes, query.conditions
    )
    if baseline is None:
        raise ValueError(f"ID could not identify {query} on {graph}")

    try:
        library = library_formulas(graph, query)
        library_status = "ok" if library else "unsupported_query"
    except EnumerationLimitError:
        library = []
        library_status = "enumeration_limit"
    references = [record.formula for record in library]
    # Share verification work, but count repeated submissions in every mean.
    unique = sorted({*formulas, baseline, *references})
    distances = {(f, f): 0.0 for f in unique}
    if formulas and len(unique) > 1:
        config = DistanceConfig(
            graph=str(graph),
            target=str(query),
            formulas=unique,
            include_bidirected=False,
        )
        for (a, b), value in estimate_pairwise_distances(config).items():
            distances[a, b] = distances[b, a] = value

    def mean_pairwise(group: list[str]) -> float:
        if len(group) < 2:
            return 0.0
        return fmean(distances[pair] for pair in combinations(group, 2))

    baseline_distances = [
        {"formula": f, "distance": distances[f, baseline]} for f in formulas
    ]

    def compare_to_library(formula: str) -> dict[str, Any]:
        scores = {
            record.formula_id: distances[formula, record.formula]
            for record in library
        }
        nearest = min(scores.values())
        return {
            "formula": formula,
            "distances": scores,
            "nearest_distance": nearest,
            "nearest_formula_ids": [
                fid for fid, score in scores.items() if score == nearest
            ],
        }

    return {
        "baseline_formula": baseline,
        "library_status": library_status,
        "library_formulas": [asdict(record) for record in library],
        "library_distances": (
            [compare_to_library(f) for f in formulas] if library else []
        ),
        "mean_pairwise_distance_with_library": (
            mean_pairwise([*formulas, *references])
            if formulas and library
            else None
        ),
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
