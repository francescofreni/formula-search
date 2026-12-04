"""Agent-guided best-first formula search."""

from typing import TYPE_CHECKING, Any

from ..problem import parse_problem as parse_problem

__all__ = ["parse_problem", "run"]

if TYPE_CHECKING:
    from .__main__ import run as run


def __getattr__(name: str) -> Any:
    """Expose run without importing the CLI before python -m starts it."""
    if name == "run":
        from .__main__ import run

        return run
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
