"""The augmented library L+: discovered procedures registered in the
identification library (:mod:`id_formulas.discovered`)."""

from __future__ import annotations

import json
from collections.abc import Iterator, Mapping
from contextlib import contextmanager
from pathlib import Path
from typing import Any

from id_formulas.api import PROCEDURE_RUNNERS, REGISTRY_LOCK
from id_formulas.discovered import DiscoveredProcedure, Predicate, register
from id_formulas.references import PROCEDURES

from discovery.loop import criterion_lang, lean
from discovery.terms import formula, summed_roles

CONDITION = ("criterion", "drops", "cancel", "via", "joint")
_BUNDLED = Path(__file__).with_name("exact_sets.jsonl")


def _single(crit: dict[str, Any]) -> Predicate:
    """The predicate of a criterion about one variable per role."""

    def holds(
        parents: Mapping[str, frozenset[str]], binding: Mapping[str, str]
    ) -> bool:
        return criterion_lang.holds(crit, parents, binding)

    return holds


def _sets(condition: dict[str, Any]) -> Predicate:
    """The predicate of a condition about sets. The answers for one graph
    are kept until the next graph, because removing variables from one
    choice of sets leads to others."""
    last: list[Any] = [None, {}]

    def holds(
        parents: Mapping[str, frozenset[str]],
        binding: Mapping[str, tuple[str, ...]],
    ) -> bool:
        query = (dict(parents), binding["t"], binding["y"])
        if last[0] != query:
            last[:] = [query, {}]
        return criterion_lang.holds_condition(
            condition, parents, binding, last[1]
        )

    return holds


def rendered(condition: Mapping[str, Any]) -> str:
    """The parts of a set condition in one text."""
    text = condition["rendered"]
    parts = [text["C"]]
    for role, drop in zip("AB", text["D"], strict=False):
        parts.append(f"a variable may leave {role} if {drop}")
    for step in text.get("via", ()):
        parts.append(f"or if {step['when']}, as for {step['then']}")
    return "; ".join(parts)


def procedure(record: dict[str, Any]) -> DiscoveredProcedure:
    """The procedure of a library record. With ``"sets": true`` its roles
    are sets, and the record holds ``drops`` and the other parts of a
    condition for :func:`criterion_lang.holds_condition`."""
    sets = record.get("sets", False)
    if sets:
        holds = _sets(record)
    else:
        holds = _single(record["criterion"])
    term = record["term"]
    nested = "type" in term
    return DiscoveredProcedure(
        id=record["id"],
        name=record["name"],
        summed=tuple(summed_roles(term) if nested else term["summed"]),
        factors=(
            () if nested else tuple((v, tuple(c)) for v, c in term["factors"])
        ),
        criterion=record["rendered"],
        holds=holds,
        theorems=record["theorems"],
        expression=formula(term) if nested else None,
        sets=sets,
    )


def _records(
    directory: str | Path | None, *, bundled: bool = True
) -> Iterator[dict[str, Any]]:
    if bundled:
        with _BUNDLED.open(encoding="utf-8") as source:
            for line in source:
                yield json.loads(line)
    if directory is not None:
        yield from library_records(directory)


def library_records(directory: str | Path) -> Iterator[dict[str, Any]]:
    files = sorted(Path(directory).glob("discovered_*.json"))
    if not files:
        raise ValueError(f"No discovered procedures in {directory}")
    for path in files:
        record = json.loads(path.read_text())
        if record["id"] != path.stem:
            raise ValueError(f"Invalid procedure ID in {path}")
        if any(record["theorems"].get(d) != "proved" for d in lean.DIRECTIONS):
            raise ValueError(f"Missing proof in {path}")
        yield record


@contextmanager
def using_library(
    directory: str | Path | None, *, bundled: bool = True
) -> Iterator[None]:
    """Scope Yahang's process-wide registration to one identification call."""
    with REGISTRY_LOCK:
        added = []
        try:
            for record in _records(directory, bundled=bundled):
                name = record["id"]
                if name in PROCEDURE_RUNNERS or name in PROCEDURES:
                    raise ValueError(f"Duplicate procedure ID: {name}")
                added.append(name)
                register(procedure(record))
            yield
        finally:
            for name in added:
                PROCEDURE_RUNNERS.pop(name, None)
                PROCEDURES.pop(name, None)
