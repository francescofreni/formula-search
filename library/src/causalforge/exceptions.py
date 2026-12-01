"""Exception hierarchy for causalforge."""

from __future__ import annotations


class CausalForgeError(Exception):
    """Base class for all errors raised by causalforge."""


class GraphError(CausalForgeError, ValueError):
    """The input graph is malformed (bad node names, dangling edges, ...)."""


class CycleError(GraphError):
    """The input graph contains a directed cycle."""

    def __init__(self, cycle: list[str]):
        self.cycle = list(cycle)
        super().__init__("graph contains a directed cycle: " + " -> ".join(self.cycle))


class InvalidQueryError(CausalForgeError, ValueError):
    """The (treatment, outcome) query is not well formed for the given graph."""


class EnumerationLimitError(CausalForgeError, ValueError):
    """Subset enumeration would exceed the configured size guard."""


class ValidationError(CausalForgeError, RuntimeError):
    """A generated formula failed one of its correctness checks (indicates a bug)."""


class PositivityError(CausalForgeError, ValueError):
    """A conditional probability was requested on a zero-probability event."""
