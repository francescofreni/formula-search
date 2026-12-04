"""Let the agent spend each move on any open derivation."""

import json
from collections.abc import Iterator
from itertools import count
from random import Random
from typing import Any

from hiprof import HPFalsifier

from ...astar import _Plan, _Search
from ...derivation import Derivation
from ...docalculus import Query
from ...graph import ADMG
from ..chatgpt import ChatGPT
from ..evaluation import RunResult, verify_proposal
from ..model import Model
from ..search.common import _integer, _partial, legal_moves
from ..search.selection import DecisionModel, selected_move_id

INSTRUCTIONS = (
    "Discover as many distinct valid identifying formulas as you can. Aim for "
    "formulas that stay valid under different changes to the graph. Each "
    "option shows a partial formula and one legal next move. Choose one move "
    "from any open branch. UNRESOLVED marks a term that still needs a proof. "
    "A submit move records a completed formula. All other options remain "
    "available after each move. The remaining budget includes this move and "
    'is shared across branches. Return only the chosen ID as {"move": ID}.'
)


def run(
    graph: ADMG,
    query: Query,
    max_steps: int = 20,
    *,
    model: Model | None = None,
    option_seed: int | None = None,
) -> RunResult:
    """Apply up to max_steps legal moves and return verified submission results."""
    _integer(max_steps, "max_steps", 1)
    if graph.bidirected:
        raise ValueError("Best-first search requires a fully observed DAG")
    search = _Search(graph)
    verifier = HPFalsifier(str(graph))
    choose = DecisionModel(ChatGPT(max_retries=0) if model is None else model)
    rng = Random(option_seed)
    ids = count(1)
    frontier: dict[int, tuple[_Plan | Derivation, dict[str, Any]]] = {}
    result = RunResult()

    def expand(plan: _Plan, parent_id: int) -> None:
        parent_equation = f"{query} = {_partial(plan)}"
        for _, child, description in legal_moves(search, plan):
            move_id = next(ids)
            rhs = (
                child.formula
                if isinstance(child, Derivation)
                else _partial(child)
            )
            frontier[move_id] = child, {
                "id": move_id,
                "parent_id": parent_id,
                "from_equation": parent_equation,
                **description,
                "resulting_equation": f"{query} = {rhs}",
            }

    expand(_Plan(query), parent_id=0)
    for remaining in range(max_steps, 0, -1):
        if not frontier:
            break
        options = [option for _, option in frontier.values()]
        rng.shuffle(options)
        prompt = json.dumps(
            {
                "instructions": INSTRUCTIONS,
                "graph": str(graph),
                "target": str(query),
                "moves_remaining": remaining,
                "known_formulas": result.verified_formulas,
                "options": options,
            }
        )
        move_id = selected_move_id(choose(prompt))
        if move_id not in frontier:
            raise ValueError(f"Move {move_id} is not offered")
        item, _ = frontier.pop(move_id)
        if isinstance(item, Derivation):
            proposal = {
                "formula": item.formula,
                "derivation": "\n".join(_proof_steps(item)),
            }
            result.record(verify_proposal(proposal, query, verifier))
        elif remaining > 1:
            expand(item, parent_id=move_id)

    return result


def _proof_steps(proof: Derivation) -> Iterator[str]:
    for premise in proof.premises:
        yield from _proof_steps(premise)
    path = " -> ".join(str(query) for query in proof.path)
    rule = f"{proof.rule} via {path}" if path else proof.rule
    yield f"{proof.query} = {proof.formula} ({rule})"
