"""Procedures added to the library by the discovery loop.

A discovered procedure is a formula shape over the roles ``T, Y`` and
summed roles ``A, B, ...`` together with a graphical criterion. On a DAG or
an ADMG it returns the shape bound to every choice of distinct observed
variables (other than ``T`` and ``Y``) for the summed roles on which the
criterion holds, as back-door adjustment returns one formula per admissible
set. The criterion is supplied as a predicate, so this module does not
depend on the language it is written in; its sufficiency is a Lean theorem
recorded in the procedure's reference.

On an ADMG the predicate reads the canonical DAG, whose latents are
exogenous. The criterion only asks about d-separation and ancestry among
observed nodes after cutting edges at observed nodes, which agree in every
DAG with exogenous latents whose latent projection is the ADMG (such as
the DAG with one latent per maximal bidirected clique, on which the Lean
corollaries are stated).
"""

from __future__ import annotations

import itertools
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from typing import Any, Optional

from .admg import ADMG
from .api import PROCEDURE_RUNNERS, RunnerResult
from .expressions import Expr, Prob, marginalize, product, rename
from .graph import DAG
from .references import PROCEDURES, Procedure, Reference
from .registry import Derivation

#: ``holds(parents, binding)``: the criterion on a DAG given by its parent
#: sets, with roles (``"t"``, ``"y"``, ``"a"``, ...) bound to variables.
Predicate = Callable[[Mapping[str, frozenset[str]], Mapping[str, str]], bool]

ROLE_NAMES = ("A", "B", "C", "D")


@dataclass(frozen=True)
class DiscoveredProcedure:
    """A shape with its criterion.

    ``summed`` and ``factors`` use the role variables ``T, Y, A, B, ...``.
    ``theorems`` names the Lean theorems and their status per direction
    (``sufficient``, ``necessary``). A shape that is not a sum of a product
    of conditionals is given by ``expression`` over the role variables; its
    ``factors`` are empty.
    """

    id: str
    name: str
    summed: tuple[str, ...]
    factors: tuple[tuple[str, tuple[str, ...]], ...]
    criterion: str
    holds: Predicate
    theorems: Mapping[str, str]
    expression: Optional[Expr] = None

    def formula(self, binding: Mapping[str, str]) -> Expr:
        """The shape with the roles replaced by variables."""
        name = {"T": "T", "Y": "Y", **binding}
        if self.expression is not None:
            return rename(self.expression, name)
        return marginalize(
            [name[v] for v in self.summed],
            product(
                [
                    Prob(frozenset({name[v]}), frozenset(name[u] for u in c))
                    for v, c in self.factors
                ]
            ),
        )


def runner(procedure: DiscoveredProcedure) -> Any:
    """The library runner of a discovered procedure."""

    def run(
        dag: DAG | ADMG, t: str, y: str, validate: bool, limits: dict[str, Any]
    ) -> RunnerResult:
        del validate, limits
        if isinstance(dag, ADMG):
            realized, _ = dag.canonical_dag()
        else:
            realized = dag
        parents = {v: realized.parents(v) for v in realized.nodes}
        others = [v for v in dag.nodes if v not in (t, y)]
        roles = sorted(procedure.summed)
        out = []
        for chosen in itertools.permutations(others, len(roles)):
            binding = dict(zip(roles, chosen, strict=True))
            lower = {
                "t": t,
                "y": y,
                **{r.lower(): v for r, v in binding.items()},
            }
            if not procedure.holds(parents, lower):
                continue
            renamed = {"T": t, "Y": y, **binding}
            details = {
                "binding": binding,
                "criterion": procedure.criterion,
                "theorems": dict(procedure.theorems),
            }
            out.append(
                (procedure.formula(renamed), Derivation(procedure.id, details))
            )
        return out, (procedure.id, {"formulas": len(out)})

    return run


def register(procedure: DiscoveredProcedure) -> None:
    """Add a discovered procedure to the library."""
    PROCEDURE_RUNNERS[procedure.id] = runner(procedure)
    PROCEDURES[procedure.id] = Procedure(
        id=procedure.id,
        name=procedure.name,
        description=f"For roles with {procedure.criterion}: the shape {procedure.name}.",
        references=(
            Reference(
                key=procedure.id,
                authors=("Discovery loop",),
                year=2026,
                title=f"Discovered procedure {procedure.name}",
                venue="Lean theorems: "
                + ", ".join(f"{d} {s}" for d, s in procedure.theorems.items()),
            ),
        ),
    )


def registered(ids: Optional[Sequence[str]] = None) -> list[str]:
    """The ids of the registered discovered procedures."""
    found = [p for p in PROCEDURE_RUNNERS if p.startswith("discovered_")]
    return found if ids is None else [p for p in found if p in ids]
