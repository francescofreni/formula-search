"""Adapt any model to deterministic depth-first/beam decision schemas."""

import json
from typing import Any

from ..model import Model
from .common import _integer


def selected_move_id(response: str) -> int:
    """Read the single move ID returned by a branch-selection model."""
    action = json.loads(response)
    if not isinstance(action, dict) or set(action) != {"move"}:
        raise ValueError('Expected {"move": INTEGER_ID}')
    return _integer(action["move"], "move", 0)


class DecisionModel:
    """Wrap prompt completion with the schema derived from offered options."""

    def __init__(self, model: Model) -> None:
        self.model = model

    def __call__(self, prompt: str) -> str:
        state = json.loads(prompt)
        options = state["options"]
        if not options:
            raise ValueError("No legal moves to choose from")
        ids = [option["id"] for option in options]
        field = "keep" if state.get("strategy") == "beam" else "move"
        choice: dict[str, Any] = {"type": "integer", "enum": ids}
        if field == "keep":
            count = state["selection_count"]
            choice = {
                "type": "array",
                "items": choice,
                "minItems": count,
                "maxItems": count,
                "uniqueItems": True,
            }
        return self.model.complete(
            prompt,
            response_format={
                "type": "json_schema",
                "json_schema": {
                    "name": "BeamSelection" if field == "keep" else "Move",
                    "schema": {
                        "type": "object",
                        "properties": {field: choice},
                        "required": [field],
                        "additionalProperties": False,
                    },
                },
            },
        )
