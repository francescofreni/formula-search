"""Replaceable TRL reward callbacks; included rewards are toy examples."""

from __future__ import annotations

import importlib
import math
import re
from collections.abc import Callable
from functools import wraps
from typing import Any

RewardFunction = Callable[..., list[float]]


def load_rewards(names: tuple[str, ...]) -> list[RewardFunction]:
    rewards = []
    for name in names:
        module, attribute = name.split(":")
        function = getattr(importlib.import_module(module), attribute)
        if not callable(function):
            raise ValueError(f"Reward is not callable: {name}")
        rewards.append(function)
    return rewards


def checked_reward(function: RewardFunction) -> RewardFunction:
    """Catch alignment bugs and invalid scores before they affect gradients."""

    @wraps(function)
    def reward(*args: Any, **kwargs: Any) -> list[float]:
        scores = function(*args, **kwargs)
        if not isinstance(scores, list) or len(scores) != len(
            kwargs["completions"]
        ):
            raise ValueError(
                f"{function.__name__}: expected one reward per completion"
            )
        if any(
            isinstance(s, bool)
            or not isinstance(s, (int, float))
            or not math.isfinite(s)
            for s in scores
        ):
            raise ValueError(
                f"{function.__name__}: rewards must be finite numbers"
            )
        return [float(score) for score in scores]

    return reward


def completion_text(completion: Any) -> str:
    if isinstance(completion, str):
        return completion
    if (
        isinstance(completion, list)
        and len(completion) == 1
        and isinstance(completion[0], dict)
        and isinstance(completion[0].get("content"), str)
    ):
        return str(completion[0]["content"])
    raise ValueError("Expected a text completion or one assistant message")


def extract_answer(completion: Any) -> str | None:
    matches = re.findall(
        r"<answer>(.*?)</answer>", completion_text(completion), re.DOTALL
    )
    return matches[0].strip() if len(matches) == 1 else None


def exact_answer(
    completions: list[Any], answer: list[str], **kwargs: Any
) -> list[float]:
    """Toy correctness reward: match one answer tag to the reference column."""
    if len(answer) != len(completions):
        raise ValueError("Reference answers and completions must align")
    if not all(
        isinstance(reference, str) and reference for reference in answer
    ):
        raise ValueError("Reference answers must be nonempty strings")
    return [
        1.0 if extract_answer(completion) == reference else 0.0
        for completion, reference in zip(completions, answer, strict=True)
    ]


def answer_format(completions: list[Any], **kwargs: Any) -> list[float]:
    """Toy format reward, not a causal-validity or novelty reward."""
    return [0.1 if extract_answer(c) else 0.0 for c in completions]
