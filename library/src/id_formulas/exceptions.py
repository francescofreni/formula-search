"""Exception hierarchy for id_formulas."""

from __future__ import annotations


class IdFormulasError(Exception):
    """Base class for all errors raised by id_formulas."""


class GraphError(IdFormulasError, ValueError):
    """The input graph is malformed (bad node names, dangling edges, ...)."""


class CycleError(GraphError):
    """The input graph contains a directed cycle."""

    def __init__(self, cycle: list[str]):
        self.cycle = list(cycle)
        super().__init__("graph contains a directed cycle: " + " -> ".join(self.cycle))


class InvalidQueryError(IdFormulasError, ValueError):
    """The (treatment, outcome) query is not well formed for the given graph."""


class EnumerationLimitError(IdFormulasError, ValueError):
    """Subset enumeration would exceed the configured size guard."""


class ValidationError(IdFormulasError, RuntimeError):
    """A generated formula failed one of its correctness checks (indicates a bug)."""


class PositivityError(IdFormulasError, ValueError):
    """A conditional probability was requested on a zero-probability event."""
