"""Procedures added to the library by the discovery loop.

A discovered procedure is a formula shape over the roles ``T, Y`` and
summed roles ``A, B, ...`` together with a graphical criterion. On a DAG or
an ADMG it returns the shape bound to every choice of distinct observed
variables (other than ``T`` and ``Y``) for the summed roles on which the
criterion holds, as back-door adjustment returns one formula per admissible
set. A procedure with ``sets`` binds every summed role to a non-empty set of
variables instead, all sets disjoint. The criterion is supplied as a
predicate, so this module does not depend on the language it is written in;
its sufficiency is a Lean theorem recorded in the procedure's reference.

On an ADMG the predicate reads the canonical DAG, whose latents are
exogenous. The criterion only asks about d-separation and ancestry among
observed nodes after cutting edges at observed nodes, which agree in every
DAG with exogenous latents whose latent projection is the ADMG (such as
the DAG with one latent per maximal bidirected clique, on which the Lean
corollaries are stated).
"""

from __future__ import annotations

import itertools
from collections.abc import Callable, Iterator, Mapping, Sequence
from dataclasses import dataclass, replace
from typing import Any, Optional

from .admg import ADMG
from .api import PROCEDURE_RUNNERS, REGISTRY_LOCK, RunnerResult
from .backdoor import DEFAULT_MAX_ELIGIBLE
from .exceptions import EnumerationLimitError
from .expressions import Expr, Prob, bind_sets, marginalize, product, rename
from .graph import DAG
from .references import PROCEDURES, Procedure, Reference
from .registry import Derivation

#: ``holds(parents, binding)``: the criterion on a DAG given by its parent
#: sets, with roles (``"t"``, ``"y"``, ``"a"``, ...) bound to variables, or
#: to tuples of variables for a procedure with ``sets``.
Predicate = Callable[[Mapping[str, frozenset[str]], Mapping[str, Any]], bool]

ROLE_NAMES = ("A", "B", "C", "D")


@dataclass(frozen=True)
class DiscoveredProcedure:
    """A shape with its criterion.

    ``summed`` and ``factors`` use the role variables ``T, Y, A, B, ...``.
    ``theorems`` names the Lean theorems and their status per direction
    (``sufficient``, ``necessary``). A shape that is not a sum of a product
    of conditionals is given by ``expression`` over the role variables; its
    ``factors`` are empty. With ``sets`` the summed roles are bound to
    non-empty disjoint sets of variables.
    """

    id: str
    name: str
    summed: tuple[str, ...]
    factors: tuple[tuple[str, tuple[str, ...]], ...]
    criterion: str
    holds: Predicate
    theorems: Mapping[str, str]
    expression: Optional[Expr] = None
    sets: bool = False

    def formula(self, binding: Mapping[str, Any]) -> Expr:
        """The shape with the roles replaced by variables, or by sets of
        variables for a procedure with ``sets``."""
        if self.sets:
            shape = replace(self, sets=False).formula(
                {r: r for r in self.summed}
            )
            return bind_sets(
                shape,
                {
                    r: (v,) if isinstance(v, str) else v
                    for r, v in binding.items()
                },
            )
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


def set_bindings(
    variables: Sequence[str], roles: Sequence[str]
) -> Iterator[dict[str, tuple[str, ...]]]:
    """Every choice of non-empty disjoint sets of ``variables`` for ``roles``,
    ordered by the number of variables used."""
    found = []
    for labels in itertools.product(
        range(len(roles) + 1), repeat=len(variables)
    ):
        sets = {
            r: tuple(
                v for v, k in zip(variables, labels, strict=True) if k == i
            )
            for i, r in enumerate(roles, 1)
        }
        if all(sets.values()):
            found.append(sets)
    yield from sorted(found, key=lambda sets: sum(map(len, sets.values())))


def runner(procedure: DiscoveredProcedure) -> Any:
    """The library runner of a discovered procedure."""

    def run(
        dag: DAG | ADMG, t: str, y: str, validate: bool, limits: dict[str, Any]
    ) -> RunnerResult:
        del validate
        if isinstance(dag, ADMG):
            realized, _ = dag.canonical_dag()
        else:
            realized = dag
        parents = {v: realized.parents(v) for v in realized.nodes}
        others = [v for v in dag.nodes if v not in (t, y)]
        roles = sorted(procedure.summed)
        out = []
        bindings: Iterator[dict[str, Any]]
        if procedure.sets:
            most = limits.get("max_eligible", DEFAULT_MAX_ELIGIBLE)
            if most is not None and len(others) > most:
                raise EnumerationLimitError(
                    f"{len(others)} variables means about {len(roles) + 1}^{len(others)} choices of sets to test; "
                    f"raise max_eligible (currently {most}) or pass max_eligible=None to proceed"
                )
            bindings = set_bindings(others, roles)
        else:
            bindings = (
                dict(zip(roles, chosen, strict=True))
                for chosen in itertools.permutations(others, len(roles))
            )
        given: dict[str, Any] = (
            {"t": (t,), "y": (y,)} if procedure.sets else {"t": t, "y": y}
        )
        for binding in bindings:
            lower = {**given, **{r.lower(): v for r, v in binding.items()}}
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
    metadata = Procedure(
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
    with REGISTRY_LOCK:
        PROCEDURE_RUNNERS[procedure.id] = runner(procedure)
        PROCEDURES[procedure.id] = metadata


def registered(ids: Optional[Sequence[str]] = None) -> list[str]:
    """The ids of the registered discovered procedures."""
    with REGISTRY_LOCK:
        found = [p for p in PROCEDURE_RUNNERS if p.startswith("discovered_")]
    return found if ids is None else [p for p in found if p in ids]
