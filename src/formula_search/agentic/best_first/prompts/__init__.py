"""Render the next best-first decision prompt."""

import json
from typing import Any

from ....docalculus import Query
from ....graph import ADMG
from .default import INSTRUCTIONS


def render_prompt(
    graph: ADMG,
    query: Query,
    moves_remaining: int,
    known_formulas: list[str],
    options: list[dict[str, Any]],
) -> str:
    unit = "move" if moves_remaining == 1 else "moves"
    budget = f"You have {moves_remaining} {unit} left in this run, including this one."
    return json.dumps(
        {
            "instructions": f"{budget}\n\n{INSTRUCTIONS}",
            "graph": str(graph),
            "target": str(query),
            "moves_remaining": moves_remaining,
            "known_formulas": known_formulas,
            "options": options,
        }
    )
