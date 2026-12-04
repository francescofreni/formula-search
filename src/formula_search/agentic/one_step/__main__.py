"""Propose identifying formulas, verify them, and compare their validity domains."""

import argparse
import json
from dataclasses import asdict

from hiprof import HPFalsifier

from ...docalculus import Query
from ...graph import ADMG
from ..chatgpt import ChatGPT
from ..evaluation import RunResult, check_distances, verify_proposal
from ..problem import parse_problem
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
    result = run(graph, query, args.prompt)
    distances = check_distances(graph, query, result.verified_formulas)
    report = {**asdict(result), **distances}
    print(json.dumps(report, indent=2))


def run(graph: ADMG, query: Query, version: str) -> RunResult:
    """Return the proposals with their verdicts and the formulas accepted on the DAG."""
    prompt = render_prompt(graph, query, variant=version)
    model = ChatGPT(max_retries=0)
    proposals = json.loads(model.complete(prompt))
    if not isinstance(proposals, list):
        raise ValueError(
            "Expected ChatGPT to return a JSON array of proposals."
        )

    verifier = HPFalsifier(str(graph))
    result = RunResult()
    for proposal in proposals:
        result.record(verify_proposal(proposal, query, verifier))
    return result


if __name__ == "__main__":
    main()
