"""Propose identifying formulas, verify them, and compare their validity domains."""

import argparse
import json

from hiprof import HPFalsifier

from ...cli import agent_args
from ...docalculus import Query
from ...graph import ADMG
from ...pipeline import run as run_pipeline
from ...problem import PipelineInput, SearchMethod
from ..chatgpt import ChatGPT
from ..evaluation import RunResult, verify_proposal
from ..model import Model
from .prompts import PROMPTS, render_prompt


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prompt", choices=PROMPTS, default="basic")
    problem, args = agent_args(parser, SearchMethod.ONE_STEP)

    config = PipelineInput(
        problem,
        SearchMethod.ONE_STEP,
        prompt=args.prompt,
        reasoning=args.reasoning,
        library=args.library,
    )
    result = run_pipeline(config)
    report = {
        "config": result.to_dict()["config"],
        "proposals": result.proposals,
        "verified_formulas": result.verified_formulas,
        **result.distances,
    }
    print(json.dumps(report, indent=2))


def run(
    graph: ADMG,
    query: Query,
    version: str,
    *,
    model: Model | None = None,
    reasoning: str | None = None,
) -> RunResult:
    """Return the proposals with their verdicts and the formulas accepted on the DAG."""
    graph.require_dag()
    prompt = render_prompt(graph, query, variant=version)
    if model is None:
        model = ChatGPT(
            max_retries=0,
            reasoning_effort=reasoning or "medium",
            timeout=600 if reasoning == "xhigh" else 300,
        )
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
