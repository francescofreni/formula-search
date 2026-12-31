"""Reference graphs and their library formulas, written for HiProF.

Tier A is small enough that every subgraph of its edge family can be
checked, so its distances are known exactly. Tier B is a realistic graph
with a confounder, an instrument, a mediator and an outcome cause, where
the library returns 19 distinct formulas.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from functools import cached_property

from id_formulas import DAG, FormulaRegistry, identify
from id_formulas.expressions import Expr

from .convert import formula_string, graph_string, target_string

TREATMENT, OUTCOME = "T", "Y"


@dataclass(frozen=True)
class Reference:
    name: str
    edges: tuple[tuple[str, str], ...]
    treatment: str = TREATMENT
    outcome: str = OUTCOME

    @cached_property
    def registry(self) -> FormulaRegistry:
        # This benchmark predates the last four baseline procedures.
        return identify(
            DAG(self.edges),
            self.treatment,
            self.outcome,
            procedures=[
                "g_formula",
                "backdoor_adjustment",
                "complete_adjustment",
                "frontdoor_adjustment",
                "id_projection",
            ],
        )

    @property
    def graph(self) -> str:
        return graph_string(DAG(self.edges))

    @property
    def target(self) -> str:
        return target_string(self.treatment, self.outcome)

    @property
    def expressions(self) -> tuple[Expr, ...]:
        return tuple(record.formula_ast for record in self.registry)

    @property
    def formulas(self) -> tuple[str, ...]:
        return tuple(
            formula_string(expr, self.treatment) for expr in self.expressions
        )

    @property
    def procedures(self) -> tuple[tuple[str, ...], ...]:
        return tuple(tuple(r.procedures) for r in self.registry)

    @property
    def labels(self) -> tuple[str, ...]:
        """Short names: G, AD{W}, FD{M} or ID{W} (observed covariates)."""
        raw = [_label(record, self) for record in self.registry]
        seen: Counter[str] = Counter()
        totals = Counter(raw)
        labels = []
        for label in raw:
            seen[label] += 1
            labels.append(
                f"{label}#{seen[label]}" if totals[label] > 1 else label
            )
        return tuple(labels)


def _label(record, reference: Reference) -> str:
    first = record.derivations[0]
    details = first.details
    if first.procedure == "g_formula":
        return "G"
    if first.procedure in ("backdoor_adjustment", "complete_adjustment"):
        prefix = "AD" if first.procedure == "backdoor_adjustment" else "CA"
        return f"{prefix}{{{','.join(details['adjustment_set'])}}}"
    if first.procedure == "frontdoor_adjustment":
        return f"FD{{{','.join(details['frontdoor_set'])}}}"
    observed = set(details["observed_set"])
    observed -= {reference.treatment, reference.outcome}
    return f"ID{{{','.join(sorted(observed))}}}"


TIER_A = Reference(
    "tier_a",
    (("W", "T"), ("W", "Y"), ("T", "M"), ("M", "Y")),
)

TIER_B = Reference(
    "tier_b",
    (
        ("W", "T"),
        ("W", "Y"),
        ("Z", "T"),
        ("T", "M"),
        ("M", "Y"),
        ("C", "Y"),
    ),
)

# The only topological order of Tier A, so its edge family is fixed.
TIER_A_ORDER = ("W", "T", "M", "Y")
