"""Propose identifying formulas, verify them, and compare their validity domains."""

import json

from hiprof import HPFalsifier

from ...cli import run_agent_cli
from ...docalculus import Query
from ...graph import ADMG
from ...problem import SearchMethod
from ..evaluation import RunResult, verify_proposal
from ..model import Model
from .prompts import render_prompt


def main() -> None:
    run_agent_cli(SearchMethod.ONE_STEP, __doc__)


def run(
    graph: ADMG,
    query: Query,
    version: str,
    *,
    model: Model,
) -> RunResult:
    """Return the proposals with their verdicts and the formulas accepted on the DAG."""
    graph.require_dag()
    prompt = render_prompt(graph, query, variant=version)
    proposals = json.loads(model.complete(prompt))
    if not isinstance(proposals, list):
        raise ValueError("Expected a JSON array of proposals.")

    verifier = HPFalsifier(str(graph))
    result = RunResult()
    for proposal in proposals:
        result.record(verify_proposal(proposal, query, verifier))
    return result


if __name__ == "__main__":
    main()
