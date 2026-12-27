"""Discover identifying formulas with agent-guided best-first search."""

import argparse
import json
import os
from collections.abc import Iterator
from itertools import count
from random import Random
from typing import Any

from hiprof import HPFalsifier

from ...astar import _Plan, _Search
from ...cli import agent_args
from ...derivation import Derivation
from ...docalculus import Query
from ...graph import ADMG
from ...pipeline import run as run_pipeline
from ...problem import PipelineInput, SearchMethod
from ..chatgpt import ChatGPT
from ..evaluation import RunResult, verify_proposal
from ..model import Model
from .moves import legal_moves, partial_formula
from .prompts import render_prompt
from .selection import choose_move


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--max-steps", type=int, default=20, help="Move budget (default: 20)"
    )
    parser.add_argument(
        "--option-seed", type=int, help="Seed for option order"
    )
    problem, args = agent_args(parser, SearchMethod.BEST_FIRST)
    if args.max_steps < 1:
        parser.error("--max-steps must be positive")

    config = PipelineInput(
        problem,
        SearchMethod.BEST_FIRST,
        seed=args.option_seed,
        reasoning=args.reasoning,
        library=args.library,
        max_steps=args.max_steps,
    )
    result = run_pipeline(config)
    report = {
        "config": result.to_dict()["config"],
        "graph": str(problem.graph),
        "query": str(problem.query),
        "max_steps": args.max_steps,
        "proposals": result.proposals,
        "verified_formulas": result.verified_formulas,
        **result.distances,
    }
    print(json.dumps(report, indent=2))


def run(
    graph: ADMG,
    query: Query,
    max_steps: int = 20,
    *,
    model: Model | None = None,
    reasoning: str | None = None,
    option_seed: int | None = None,
) -> RunResult:
    """Apply up to max_steps legal moves and return verified submission results."""
    if type(max_steps) is not int or max_steps < 1:
        raise ValueError("max_steps must be an integer >= 1")
    graph.require_dag()
    if model is None:
        rpm = os.getenv("FORMULA_SEARCH_OPENAI_RPM") or "2"
        model = ChatGPT(
            reasoning_effort=reasoning,
            retry_rate_limits_only=True,
            requests_per_minute=float(rpm),
        )
    verifier = HPFalsifier(str(graph))  # Check proposed formulas on this DAG.
    result = RunResult()  # Collect all verdicts and the accepted formulas.

    search = _Search(graph)  # Generate legal expansions of partial formulas.
    rng = Random(option_seed)  # Shuffle the options shown at each move.
    ids = count(1)  # Assign each new move a unique ID across all branches.
    frontier = _expand(search, _Plan(query), 0, ids)
    for remaining in range(max_steps, 0, -1):
        if not frontier:
            break  # Every branch is out of moves, stop early
        options = [option for _, option in frontier.values()]
        rng.shuffle(options)
        prompt = render_prompt(
            graph, query, remaining, result.verified_formulas, options
        )
        move_id = choose_move(model, prompt, [o["id"] for o in options])
        item, _ = frontier.pop(move_id)
        if isinstance(item, Derivation):
            proposal = {
                "formula": item.formula,
                "derivation": "\n".join(_proof_steps(item)),
            }
            result.record(verify_proposal(proposal, query, verifier))
        elif remaining > 1:
            frontier.update(_expand(search, item, move_id, ids))

    return result


def _expand(
    search: _Search, plan: _Plan, parent_id: int, ids: Iterator[int]
) -> dict[int, tuple[_Plan | Derivation, dict[str, Any]]]:
    """Build the legal next moves from one partial formula."""
    options = {}
    parent_equation = f"{plan.query} = {partial_formula(plan)}"
    for child, description in legal_moves(search, plan):
        move_id = next(ids)
        rhs = (
            child.formula
            if isinstance(child, Derivation)
            else partial_formula(child)
        )
        options[move_id] = child, {
            "id": move_id,
            "parent_id": parent_id,
            "from_equation": parent_equation,
            **description,
            "resulting_equation": f"{plan.query} = {rhs}",
        }
    return options


def _proof_steps(proof: Derivation) -> Iterator[str]:
    for premise in proof.premises:
        yield from _proof_steps(premise)
    path = " -> ".join(str(query) for query in proof.path)
    rule = f"{proof.rule} via {path}" if path else proof.rule
    yield f"{proof.query} = {proof.formula} ({rule})"


if __name__ == "__main__":
    main()
