"""Agentic methods for discovering identifying formulas."""

from typing import TYPE_CHECKING, Any

from .chatgpt import ChatGPT
from .fireworks import Fireworks
from .model import IncompleteResponse, Model
from .openrouter import OpenRouter
from .providers import create_model

if TYPE_CHECKING:
    from .search import BeamSession, DecisionModel, DepthFirstSession, Session


def __getattr__(name: str) -> Any:
    """Load the original search exports only when a caller requests them."""
    if name in {
        "BeamSession",
        "DecisionModel",
        "DepthFirstSession",
        "Session",
    }:
        from . import search

        return getattr(search, name)
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


__all__ = [
    "BeamSession",
    "ChatGPT",
    "DecisionModel",
    "DepthFirstSession",
    "Fireworks",
    "IncompleteResponse",
    "Model",
    "OpenRouter",
    "Session",
    "create_model",
]
