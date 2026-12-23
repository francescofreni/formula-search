"""The augmented library L+: discovered procedures registered in the
identification library (:mod:`id_formulas.discovered`)."""

from __future__ import annotations

import json
from collections.abc import Mapping
from pathlib import Path
from typing import Any

from id_formulas.discovered import DiscoveredProcedure, register

from discovery.loop import criterion_lang
from experiments.linear_id_nontrivial.terms import formula, summed_roles


def procedure(record: dict[str, Any]) -> DiscoveredProcedure:
    crit = record["criterion"]

    def holds(
        parents: Mapping[str, frozenset[str]], binding: Mapping[str, str]
    ) -> bool:
        return criterion_lang.holds(crit, parents, binding)

    term = record["term"]
    nested = "type" in term
    return DiscoveredProcedure(
        id=record["id"],
        name=record["name"],
        summed=tuple(summed_roles(term) if nested else term["summed"]),
        factors=(
            ()
            if nested
            else tuple((v, tuple(c)) for v, c in term["factors"])
        ),
        criterion=record["rendered"],
        holds=holds,
        theorems=record["theorems"],
        expression=formula(term) if nested else None,
    )


def load_library(directory: Path | None) -> list[str]:
    """Register every library record in ``directory`` (none if ``None``);
    return their ids."""
    if directory is None or not directory.exists():
        return []
    ids = []
    for path in sorted(directory.glob("discovered_*.json")):
        record = json.loads(path.read_text())
        register(procedure(record))
        ids.append(record["id"])
    return ids
