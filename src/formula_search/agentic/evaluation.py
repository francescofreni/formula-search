"""Verify agent proposals and record their verdicts."""

import re
from dataclasses import dataclass, field
from typing import Any, Literal, TypedDict

from hiprof import HPFalsifier
from hiprof.formula import parse_and_validate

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
    """Preserve the previous import path for standalone comparisons."""
    from ..pipeline import check_distances as score

    return score(graph, query, formulas)
