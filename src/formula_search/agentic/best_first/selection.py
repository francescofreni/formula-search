"""Ask the model to select one offered move."""

import json

from ..model import Model


def choose_move(model: Model, prompt: str, ids: list[int]) -> int:
    response = model.complete(
        prompt,
        response_format={
            "type": "json_schema",
            "json_schema": {
                "name": "Move",
                "schema": {
                    "type": "object",
                    "properties": {"move": {"type": "integer", "enum": ids}},
                    "required": ["move"],
                    "additionalProperties": False,
                },
            },
        },
    )
    action = json.loads(response)
    if not isinstance(action, dict) or set(action) != {"move"}:
        raise ValueError('Expected {"move": INTEGER_ID}')
    move = action["move"]
    if type(move) is not int or move not in ids:
        raise ValueError(f"Move {move!r} is not offered")
    return move
