"""Propose identifying formulas in one ChatGPT call and score them with HiProF."""

import argparse
import json
import re
from typing import Any

from hiprof import HPFalsifier
from hiprof.formula import parse_and_validate

from distance_metric import DistanceConfig, estimate_distance

from ...docalculus import Query
from ...graph import ADMG
from ..chatgpt import ChatGPT
from . import parse_problem
from .prompts import PROMPTS, render_prompt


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


def run(graph: str | ADMG, query: str | Query, version: str) -> dict[str, Any]:
    """Generate the collection once, verify each formula, and score the set."""
    graph, query = parse_problem(graph, query)
    prompt = render_prompt(graph, query, variant=version)
    model = ChatGPT(max_retries=0)
    reply = model.complete(prompt).strip()
    if reply.startswith("```") and reply.endswith("```"):
        reply = "\n".join(reply.splitlines()[1:-1])
    try:
        proposals = json.loads(reply)
    except json.JSONDecodeError as exc:
        raise ValueError(f"Invalid JSON in ChatGPT reply: {exc}") from exc
    if not isinstance(proposals, list):
        raise ValueError(
            "Expected ChatGPT to return a JSON array of proposals."
        )

    verifier = HPFalsifier(str(graph))
    verdicts = [verify_proposal(item, query, verifier) for item in proposals]
    accepted = {v["formula"] for v in verdicts if v["status"] == "accepted"}

    # On a complete DAG, observational equivalence does not depend on the
    # original graph's independences. Score one representative per class.
    complete = HPFalsifier(str(graph.complete()))
    distinct: list[str] = []
    for formula in sorted(accepted):
        if not any(complete.check(formula, other) for other in distinct):
            distinct.append(formula)

    distance = 0.0
    if len(distinct) >= 2:
        config = DistanceConfig(
            graph=str(graph),
            target=str(query),
            formulas=distinct,
            include_bidirected=False,
        )
        distance = estimate_distance(config).distance

    return {
        "graph": str(graph),
        "query": str(query),
        "prompt_version": version,
        "model": model.model,
        "proposals": verdicts,
        "scored_formulas": distinct,
        "mean_pairwise_distance": distance,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--graph", required=True, help='e.g. "Z -> X; Z -> Y; X -> Y"'
    )
    parser.add_argument("--query", required=True, help='e.g. "p(Y | do(X))"')
    parser.add_argument(
        "--prompt", choices=PROMPTS, help="Prompt version to preview or run."
    )
    parser.add_argument(
        "--run",
        action="store_true",
        help="Call ChatGPT once, verify, and score (default prompt: basic).",
    )
    args = parser.parse_args()
    try:
        if args.run:
            report = run(args.graph, args.query, args.prompt or "basic")
            print(json.dumps(report, indent=2))
        elif args.prompt:
            print(render_prompt(args.graph, args.query, variant=args.prompt))
        else:
            graph, query = parse_problem(args.graph, args.query)
            print(json.dumps({"graph": str(graph), "query": str(query)}))
    except ValueError as exc:
        parser.error(str(exc))
    except OSError as exc:
        parser.exit(1, f"one_step: {exc}\n")


if __name__ == "__main__":
    main()
