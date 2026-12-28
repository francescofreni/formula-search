"""Exact checks behind the reasoning model's answers.

* Conjecture: a criterion is compared with the shape's validity on every
  labeled ADMG over its roles. The criterion is evaluated on the ADMG's
  hidden-variable DAG, with one latent parent per maximal bidirected clique
  (:func:`realize`), so its d-separations among the
  roles are m-separations in the ADMG. It is also evaluated on stretched
  realizations (edges replaced by paths through extra nodes), which have
  the same validity; a criterion whose value changes there depends on the
  particular graph (``unstable``).

Graphs exchanged with the reasoning model are JSON objects ``{"nodes",
"edges": [{"parent", "child"}], "bidirected": [{"a", "b"}]}``; a missing
``bidirected`` means a DAG.
"""

from __future__ import annotations

import random
from collections.abc import Iterable, Iterator, Mapping
from dataclasses import dataclass, field
from hashlib import sha256
from pathlib import Path
from typing import Any

from id_formulas.admg import ADMG as Mixed

from discovery.loop import criterion_lang, lean
from discovery.loop.library import CONDITION
from experiments._runner.storage import read_json
from linear_id.admg import ADMG
from linear_id.latent import clique_dag

Parents = dict[str, frozenset[str]]


def parents_of(
    nodes: Iterable[str], edges: Iterable[tuple[str, str]]
) -> Parents:
    out: dict[str, set[str]] = {v: set() for v in nodes}
    for p, c in edges:
        out[c].add(p)
    return {v: frozenset(ps) for v, ps in out.items()}


def edges_of(parents: Mapping[str, frozenset[str]]) -> list[tuple[str, str]]:
    return sorted((p, c) for c, ps in parents.items() for p in ps)


def mixed(graph: ADMG | Mixed) -> Mixed:
    """The ADMG as an :class:`id_formulas.admg.ADMG`."""
    if isinstance(graph, Mixed):
        return graph
    return graph.mixed()


def realize(graph: ADMG | Mixed) -> Parents:
    """The parent sets of the ADMG's hidden-variable DAG: one latent
    parent per maximal bidirected clique."""
    dag = clique_dag(mixed(graph)).dag
    return parents_of(dag.nodes, dag.edges)


def stretch(graph: ADMG, rng: random.Random) -> Parents:
    """A larger DAG with the same latent projection onto the roles: each
    directed edge may pass through an extra node, and each clique latent
    may reach each of its children through an extra node."""
    nodes = list(graph.nodes)
    edges: list[tuple[str, str]] = []
    for p, c in sorted(graph.directed):
        if rng.random() < 0.5:
            m = f"M{p}{c}"
            nodes.append(m)
            edges += [(p, m), (m, c)]
        else:
            edges.append((p, c))
    realization = clique_dag(mixed(graph))
    for u, clique in zip(
        realization.latents, realization.cliques, strict=True
    ):
        nodes.append(u)
        for child in clique:
            if rng.random() < 0.5:
                w = f"W{u}{child}"
                nodes.append(w)
                edges += [(u, w), (w, child)]
            else:
                edges.append((u, child))
    return parents_of(nodes, edges)


def graph_from_json(
    nodes: Iterable[str],
    edges: Iterable[Mapping[str, str]],
    bidirected: Iterable[Mapping[str, str]] | None = None,
) -> Mixed:
    """An ADMG from the JSON edge lists; raises ``ValueError`` when it is
    not well formed (unknown node, self-loop, directed cycle)."""
    return Mixed(
        list(nodes),
        [(e["parent"], e["child"]) for e in edges],
        [(e["a"], e["b"]) for e in bidirected or []],
    )


def graph_json(graph: Mixed) -> dict[str, Any]:
    return {
        "nodes": list(graph.nodes),
        "edges": [{"parent": p, "child": c} for p, c in graph.directed],
        "bidirected": [{"a": a, "b": b} for a, b in graph.bidirected],
    }


def binding(k: int) -> dict[str, str]:
    """Roles to the role variables ``T, Y, A, B, ...``."""
    names = ("T", "Y", "A", "B", "C", "D")
    return {criterion_lang.ROLES[i]: names[i] for i in range(k)}


def dag_json(parents: Mapping[str, frozenset[str]]) -> dict[str, Any]:
    return {
        "nodes": sorted(parents),
        "edges": [{"parent": p, "child": c} for p, c in edges_of(parents)],
    }


@dataclass
class Falsification:
    """The comparison of a criterion with the truth table."""

    graphs: int = 0
    false_positive: list[dict[str, Any]] = field(default_factory=list)
    false_negative: list[dict[str, Any]] = field(default_factory=list)
    unstable: list[dict[str, Any]] = field(default_factory=list)

    @property
    def exact(self) -> bool:
        return not (
            self.false_positive or self.false_negative or self.unstable
        )

    @property
    def sufficient(self) -> bool:
        return not (self.false_positive or self.unstable)

    def summary(self) -> dict[str, int]:
        return {
            "graphs": self.graphs,
            "false_positive": len(self.false_positive),
            "false_negative": len(self.false_negative),
            "unstable": len(self.unstable),
        }

    def counterexamples(self, limit: int = 10) -> list[dict[str, Any]]:
        """Up to ``limit`` mismatches, spread over the three kinds."""
        kinds = [
            ("false_positive", self.false_positive),
            ("false_negative", self.false_negative),
            ("unstable", self.unstable),
        ]
        out: list[dict[str, Any]] = []
        while len(out) < limit and any(items for _, items in kinds):
            for kind, items in kinds:
                if items and len(out) < limit:
                    out.append({"kind": kind, **items.pop(0)})
        return out


class Table:
    """A shape's validity on every labeled ADMG over its roles."""

    def __init__(self, path: Path) -> None:
        data = read_json(path)
        self.nodes: list[str] = data["nodes"]
        self.shape: str = data["shape"]
        self.term: dict[str, Any] = data["term"]
        self.valid = {
            key: bool(e["valid"]) for key, e in data["table"].items()
        }

    def graph(self, key: str) -> ADMG:
        return ADMG.from_key(self.nodes, key)

    def falsify(
        self, crit: dict[str, Any], *, stretched: int = 2000, seed: int = 0
    ) -> Falsification:
        """Compare ``crit`` with the table on every ADMG, and on
        ``stretched`` random stretched realizations."""
        k = len(self.nodes)
        criterion_lang.check(crit, k)
        roles = binding(k)
        out = Falsification()
        keys = sorted(self.valid)
        for key in keys:
            graph = self.graph(key)
            holds = criterion_lang.holds(crit, realize(graph), roles)
            out.graphs += 1
            if holds == self.valid[key]:
                continue
            record = {
                "admg": key,
                "valid": self.valid[key],
                **graph_json(mixed(graph)),
            }
            if holds:
                out.false_positive.append(record)
            else:
                out.false_negative.append(record)
        rng = random.Random(seed)
        for key in rng.sample(keys, min(stretched, len(keys))):
            graph = self.graph(key)
            parents = stretch(graph, rng)
            if criterion_lang.holds(
                crit, parents, roles
            ) != criterion_lang.holds(crit, realize(graph), roles):
                out.unstable.append(
                    {
                        "admg": key,
                        "valid": self.valid[key],
                        **dag_json(parents),
                    }
                )
        return out


def procedure_id(index: int) -> str:
    return f"discovered_shape{index:02d}"


def matches_shape(entry: dict[str, Any], data: dict[str, Any]) -> bool:
    """Older selections recorded the shape label without the term."""
    return entry["shape"] == data.get("shape", data.get("name")) and (
        "term" not in entry or entry["term"] == data["term"]
    )


def selected_records(
    directory: Path, files: Iterable[Path]
) -> Iterator[tuple[Path, dict[str, Any]]]:
    """Only use criteria and library entries from the current selection."""
    path = directory / "selection.json"
    selected = None
    if path.exists():
        selected = {procedure_id(s["index"]): s for s in read_json(path)}
    for file in sorted(files):
        data = read_json(file)
        if selected is not None:
            name = data.get("id") or procedure_id(data["index"])
            if name not in selected or not matches_shape(selected[name], data):
                continue
        yield file, data


def proof_spec(data: dict[str, Any], direction: str) -> dict[str, Any]:
    """Identify the exact statement proved, even when shape numbers repeat."""
    return {
        "name": f"Shape{data['index']:02d}",
        "term": data["term"],
        "direction": direction,
        **{k: data[k] for k in CONDITION if k in data},
    }


def proof_filename(spec: dict[str, Any], attempt: int) -> str:
    return f"{spec['name']}_{spec['direction']}_{attempt:02d}.lean"


def matching_proofs(
    directory: Path, data: dict[str, Any]
) -> Iterator[tuple[str, dict[str, Any], tuple[Path, Path]]]:
    """Match proof records to a statement and its checked Lean source."""
    for direction in lean.DIRECTIONS:
        path = directory / f"prove_{data['index']:02d}_{direction}.json"
        if not path.is_file():
            continue
        proof = read_json(path)
        if proof.get("spec") != proof_spec(data, direction):
            continue
        source = (
            directory
            / "proofs"
            / proof_filename(proof["spec"], len(proof["attempts"]))
        )
        if proof["status"] == "proved" and (
            not source.is_file()
            or sha256(source.read_bytes()).hexdigest() != proof.get("sha256")
        ):
            continue
        yield direction, proof, (path, source)
