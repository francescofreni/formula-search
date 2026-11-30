"""TRL-compatible GRPO prompts with untouched reward metadata."""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Any


@dataclass(frozen=True)
class TrainingData:
    rows: list[dict[str, Any]]
    sha256: str


def valid_prompt(prompt: Any) -> bool:
    if isinstance(prompt, str):
        return bool(prompt.strip())
    return (
        isinstance(prompt, list)
        and bool(prompt)
        and all(
            isinstance(message, dict)
            and set(message) == {"role", "content"}
            and message["role"] in ("system", "user", "assistant")
            and isinstance(message["content"], str)
            and bool(message["content"].strip())
            for message in prompt
        )
        and prompt[-1]["role"] == "user"
    )


def load_data(path: Path) -> TrainingData:
    """Hash and validate the same JSONL bytes; never drop malformed rows.

    Each row has a prompt (text or chat messages). Other columns, such as
    answer, graph, or target, are retained for TRL to pass to reward functions.
    """
    raw = path.read_bytes()
    rows: list[dict[str, Any]] = []
    for number, line in enumerate(raw.decode("utf-8").splitlines(), 1):
        if not line.strip():
            continue
        try:
            row = json.loads(line)
        except json.JSONDecodeError as exc:
            raise ValueError(f"{path}:{number}: invalid JSON") from exc
        if not isinstance(row, dict) or not valid_prompt(row.get("prompt")):
            raise ValueError(
                f"{path}:{number}: expected a nonempty text or chat prompt ending in a user message"
            )
        if set(row) & {
            "completion",
            "completions",
            "prompts",
            "completion_ids",
            "trainer_state",
            "log_extra",
            "log_metric",
            "environments",
        }:
            raise ValueError(
                f"{path}:{number}: reserved TRL reward argument as dataset column"
            )
        if rows and (
            set(row) != set(rows[0])
            or type(row["prompt"]) is not type(rows[0]["prompt"])
        ):
            raise ValueError(
                f"{path}:{number}: all rows must have the same columns and prompt format"
            )
        rows.append(row)
    if not rows:
        raise ValueError(f"{path}: no training examples")
    return TrainingData(rows, hashlib.sha256(raw).hexdigest())


def check_prompt_lengths(
    rows: list[dict[str, Any]], tokenizer: Any, maximum: int
) -> None:
    """Reject oversized prompts instead of silently truncating the task."""
    for index, row in enumerate(rows, 1):
        prompt = row["prompt"]
        conversational = isinstance(prompt, list)
        if conversational:
            prompt = tokenizer.apply_chat_template(
                prompt, tokenize=False, add_generation_prompt=True
            )
        # Chat templates already contain their special tokens. Plain-text
        # generation in current TRL uses the tokenizer's special tokens.
        # Counting them is also conservative for older TRL versions.
        ids = tokenizer(prompt, add_special_tokens=not conversational)[
            "input_ids"
        ]
        if len(ids) > maximum:
            raise ValueError(
                f"Prompt {index} has {len(ids)} tokens, exceeding "
                f"max_prompt_length={maximum}; shorten it explicitly"
            )
