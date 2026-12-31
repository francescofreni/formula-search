"""The gap on the graphs where the effect is not simply ``P(y | t)``.

A graph is kept when ``P(y | t)`` is not valid on it, that is, when ``T``
and ``Y`` are not m-separated once the edges out of ``T`` are removed.

The input is a complete ``exhaustive`` run with all grammars, one directory
for the base library (``lonly``) and one for the library with the earlier
new procedures (``lplus``). The gap of the larger library ``--library-new``
consists of the recorded classes that hold no formula it returns, so the
search is not repeated. Two formulas count as one *distinct* formula when
they are equal for every distribution, or become so after swapping the two
summed variables.

A library formula *covers* a formula ``F`` on a set of graphs when it is
returned on every graph of the set where ``F`` is valid (``main_test``).

Usage, from the repository root::

    python -m experiments.linear_id_nontrivial.filtered_gap --run DIR \\
        --library DIR --library-new DIR --out DIR \\
        [--base DIR --tables DIR]

With ``--base``, the formulas that remain on the filtered graphs are
appended to the shapes of ``--base`` in ``TABLES/shapes.json`` (the earlier
tables are linked), with example graphs in ``TABLES/evidence_XX.json``.
"""

from __future__ import annotations

import argparse
import json
import os
from collections import Counter, defaultdict
from collections.abc import Iterable, Mapping
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from id_formulas.admg import ADMG
from id_formulas.expressions import Expr, Prob, rename, render

from discovery.loop.library import library_records
from discovery.terms import formula
from experiments.linear_id_nontrivial.__main__ import _fingerprint
from experiments.linear_id_nontrivial.main_test import (
    Print,
    _evidence,
    _load,
    _read,
    _role_form,
    complete_model,
    graph_of,
)
from linear_id.dictionary import library_terms

SWAP = {"A": "B", "B": "A"}
FAMILIES = {"g0": "(i)", "g1": "(ii)", "g2": "(iii)"}


def unconfounded(graph: ADMG) -> bool:
    """Whether ``P(y | t)`` is valid: ``T`` and ``Y`` are m-separated in
    the graph without the edges out of ``T``."""
    cut = ADMG(
        graph.nodes,
        [e for e in graph.directed if e[0] != "T"],
        graph.bidirected,
    )
    return bool(cut.m_separated(["T"], ["Y"]))


@dataclass
class Formulas:
    """Formulas identified by their values on the complete graph."""

    pair: dict[Print, Print] = field(default_factory=dict)
    text: dict[Print, str] = field(default_factory=dict)
    seen: dict[str, Print] = field(default_factory=dict)

    def add(self, data: Mapping[str, Any]) -> Print:
        """The fingerprint of a recorded term; ``pair`` maps it to the
        fingerprint shared with the swapped formula."""
        key = json.dumps(data, sort_keys=True)
        if key not in self.seen:
            expr, model = formula(data), complete_model()
            own = _fingerprint(model, expr)
            self.seen[key] = own
            self.pair[own] = min(own, _fingerprint(model, rename(expr, SWAP)))
            self._name(own, expr)
        return self.seen[key]

    def _name(self, own: Print, expr: Expr) -> None:
        text = render(expr)
        old = self.text.get(own)
        if old is None or (len(text), text) < (len(old), old):
            self.text[own] = text


def _library(record: dict[str, Any]) -> tuple[int, dict[Print, str]]:
    model = complete_model()
    out: dict[Print, str] = {}
    for term in library_terms(graph_of(record), "T", "Y"):
        own, text = _fingerprint(model, term), render(term)
        old = out.get(own, text)
        out[own] = min(old, text, key=lambda s: (len(s), s))
    return record["index"], out


def returned(
    records: Mapping[int, dict[str, Any]], library: Path
) -> dict[int, dict[Print, str]]:
    """The formulas that ``library`` returns on each graph."""
    with ProcessPoolExecutor(
        max_workers=os.cpu_count(), initializer=_load, initargs=(str(library),)
    ) as pool:
        return dict(pool.map(_library, records.values(), chunksize=40))


Class = tuple[Print, str, str]


def count(
    gap: Mapping[int, list[Class]],
    graphs: Iterable[int],
    pair: Mapping[Print, Print],
) -> dict[str, Any]:
    """Classes, graphs, shapes and distinct formulas, in total and by
    family."""
    classes: Counter[str] = Counter()
    sets: dict[tuple[str, str], set[Any]] = defaultdict(set)
    for index in graphs:
        for own, family, shape in gap[index]:
            for name in ("all", family):
                classes[name] += 1
                sets[name, "graphs"].add(index)
                sets[name, "shapes"].add(shape)
                sets[name, "distinct"].add(pair[own])
    return {
        name: {
            "classes": classes[name],
            **{
                k: len(sets[name, k]) for k in ("graphs", "shapes", "distinct")
            },
        }
        for name in ("all", *FAMILIES)
    }


def cover(
    valid: set[int],
    where: Mapping[Print, set[int]],
    text: Mapping[Print, str],
) -> Print | None:
    """The simplest library formula returned on all of ``valid``."""
    found = [p for p, graphs in where.items() if valid <= graphs]
    return min(found, key=lambda p: (len(text[p]), text[p]), default=None)


@dataclass
class Validity:
    """Where the gap formulas of ``L+13`` are valid and where the formulas
    of its library are returned."""

    gap: Mapping[int, list[Class]]
    formulas: Formulas
    where: dict[Print, set[int]]
    text: dict[Print, str]
    valid: dict[Print, set[int]]
    family: dict[Print, str]
    newest: set[Print]

    def row(self, members: list[Print], graphs: set[int]) -> dict[str, Any]:
        """One distinct formula, given by its members, on ``graphs``."""
        covers = {
            q: cover(self.valid[q] & graphs, self.where, self.text)
            for q in members
        }
        p = min(members, key=lambda q: self.formulas.text[q])
        if len({c is None for c in covers.values()}) != 1:
            raise RuntimeError(f"{self.formulas.text[p]}: not symmetric.")
        best = covers[p]
        return {
            "formula": self.formulas.text[p],
            "family": self.family[p],
            "valid": sorted(self.valid[p] & graphs),
            "classes": sum(
                c[0] in members for i in graphs for c in self.gap[i]
            ),
            "covered_by": None if best is None else self.text[best],
        }

    def rows(self, graphs: set[int], newest: bool) -> list[dict[str, Any]]:
        """The distinct formulas in the gap on ``graphs``: the newest ones,
        or those that remain."""
        groups: dict[Print, set[Print]] = defaultdict(set)
        for i in graphs:
            for p, _, _ in self.gap[i]:
                pair = self.formulas.pair[p]
                if (pair in self.newest) == newest:
                    groups[pair].add(p)
        return sorted(
            (self.row(list(members), graphs) for members in groups.values()),
            key=lambda r: (r["family"], -r["classes"], r["formula"]),
        )


def _classes(
    records: Mapping[int, dict[str, Any]], formulas: Formulas
) -> dict[int, list[Class]]:
    return {
        i: [
            (formulas.add(t), g, s)
            for t, g, s in zip(
                r["representative_terms"],
                r["representative_grammars"],
                r["representative_shapes"],
                strict=True,
            )
        ]
        for i, r in records.items()
    }


def _validity(
    gap: Mapping[int, list[Class]],
    formulas: Formulas,
    old: Mapping[int, dict[Print, str]],
    new: Mapping[int, dict[Print, str]],
) -> Validity:
    where: dict[Print, set[int]] = defaultdict(set)
    text: dict[Print, str] = {}
    for i, terms in old.items():
        for p, name in terms.items():
            where[p].add(i)
            text[p] = min(text.get(p, name), name, key=lambda s: (len(s), s))
    valid: dict[Print, set[int]] = defaultdict(set)
    family: dict[Print, str] = {}
    newest: set[Print] = set()
    for i, cs in gap.items():
        for p, g, _ in cs:
            valid[p].add(i)
            family[p] = g
            if p in new[i]:  # Returned by the expanded library only.
                newest.add(formulas.pair[p])
    for p, graphs in valid.items():
        graphs |= where.get(p, set())
    return Validity(gap, formulas, where, text, valid, family, newest)


def kept(
    records: Mapping[int, dict[str, Any]],
    library: Mapping[int, dict[Print, str]],
) -> set[int]:
    """The graphs on which ``P(y | t)`` is not valid. The library returns
    ``P(y | t)`` wherever it is valid, which must agree with the graphs."""
    simple = _fingerprint(complete_model(), Prob({"Y"}, {"T"}))
    removed = {i for i, r in records.items() if unconfounded(graph_of(r))}
    if removed != {i for i in records if simple in library[i]}:
        raise RuntimeError("The two ways to compute the filter differ.")
    return set(records) - removed


def analyse(run: Path, library: Path, library_new: Path) -> dict[str, Any]:
    base, plus = _read(run / "lonly"), _read(run / "lplus")
    if base.keys() != plus.keys() or any(
        graph_of(base[i]) != graph_of(plus[i]) for i in base
    ):
        raise ValueError("The two runs cover different graphs.")
    formulas = Formulas()

    def procedures(path: Path) -> dict[str, Any]:
        return {r["id"]: r for r in library_records(path)}

    previous, current = procedures(library), procedures(library_new)
    if not previous.keys() < current.keys() or any(
        current[k] != v for k, v in previous.items()
    ):
        raise ValueError("The new library must extend the earlier library.")
    earlier, expanded = f"L+{len(previous)}", f"L+{len(current)}"
    old, new = returned(plus, library), returned(plus, library_new)
    gaps = {"L": _classes(base, formulas), earlier: _classes(plus, formulas)}
    gaps[expanded] = {
        i: [c for c in cs if c[0] not in new[i]]
        for i, cs in gaps[earlier].items()
    }
    sets = {"all": set(plus), "filtered": kept(plus, old)}
    found = _validity(gaps[earlier], formulas, old, new)
    return {
        "run": run.name,
        "graphs": {n: len(s) for n, s in sets.items()},
        "counts": {
            n: {lib: count(gap, s, formulas.pair) for lib, gap in gaps.items()}
            for n, s in sets.items()
        },
        "remaining": {n: found.rows(s, False) for n, s in sets.items()},
        "newest": {n: found.rows(s, True) for n, s in sets.items()},
    }


def export(
    records: Mapping[int, dict[str, Any]],
    rows: Iterable[Mapping[str, Any]],
    base: Path,
    out: Path,
) -> list[dict[str, Any]]:
    """Append the formulas of ``rows`` to the shapes of ``base``, with
    example graphs among those on which each formula is in the gap."""
    out.mkdir(parents=True, exist_ok=True)
    for path in sorted(base.glob("table_*.json")):
        link = out / path.name
        if not link.exists():
            link.symlink_to(path.resolve())
    shapes: list[dict[str, Any]] = json.loads(
        (base / "shapes.json").read_text()
    )
    forms: dict[str, tuple[str, Expr, dict[str, str]]] = {}
    for row in rows:
        found = []
        for i in row["valid"]:
            r = records[i]
            for name, data in zip(
                r["representatives"], r["representative_terms"], strict=True
            ):
                if name not in forms:
                    forms[name] = _role_form(formula(data))
                if name == row["formula"]:
                    found.append((r, forms[name][2]))
        text, roles, _ = forms[row["formula"]]
        (out / f"evidence_{len(shapes):02d}.json").write_text(
            json.dumps(_evidence(found), indent=1) + "\n"
        )
        shapes.append(
            {
                "shape": text,
                "term": roles.to_dict(),
                "graphs": ["four variables"],
                "terms": row["classes"],
            }
        )
    (out / "shapes.json").write_text(json.dumps(shapes, indent=2) + "\n")
    return shapes


def _table(rows: Iterable[Mapping[str, Any]]) -> list[str]:
    def cell(text: str) -> str:
        return text.replace("|", "\\|")

    lines = [
        "| # | Family | Formula | Valid on | Classes | Covered by |",
        "|---|---|---|---|---|---|",
    ]
    for n, r in enumerate(rows, 1):
        by = "none" if r["covered_by"] is None else cell(r["covered_by"])
        lines.append(
            f"| {n} | {FAMILIES[r['family']]} | {cell(r['formula'])} | "
            f"{len(r['valid'])} | {r['classes']} | {by} |"
        )
    return lines


def markdown(data: Mapping[str, Any]) -> str:
    lines = [
        "# Gap on the graphs where the effect is not simply P(y|t)",
        "",
        f"Computed from the recorded run `{data['run']}`. A graph is kept "
        "when P(y|t) is not valid on it: "
        f"{data['graphs']['filtered']:,} of {data['graphs']['all']:,} graphs.",
        "Families: (i) sums of products, (ii) sums with a copy of the "
        "treatment, (iii) normalized ratios. Distinct formulas: formulas "
        "equal for every distribution, or after swapping A and B, count once.",
        "",
        "## Counts",
        "",
        "| Graphs | Library | Family | Classes | Graphs with a gap | Shapes "
        "| Distinct formulas |",
        "|---|---|---|---|---|---|---|",
    ]
    for n, by_library in data["counts"].items():
        for lib, by_family in by_library.items():
            for f, c in by_family.items():
                lines.append(
                    f"| {n} | {lib} | {FAMILIES.get(f, 'all')} | "
                    f"{c['classes']:,} | {c['graphs']:,} | {c['shapes']} | "
                    f"{c['distinct']} |"
                )
    note = (
        '"Covered by" is one formula of the earlier library that is returned on every '
        'graph of the set where the listed formula is valid; "none" means '
        'that no single formula of that library is. "Valid on" counts graphs for the '
        'formula as written; "Classes" also counts it with A and B swapped.'
    )
    lines += ["", note]
    for title, part, n in (
        ("Remaining formulas, filtered graphs", "remaining", "filtered"),
        ("Newly covered formulas, filtered graphs", "newest", "filtered"),
        ("Newly covered formulas, all graphs", "newest", "all"),
        ("Remaining formulas, all graphs", "remaining", "all"),
    ):
        lines += ["", f"## {title}", "", *_table(data[part][n])]
    return "\n".join(lines) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(prog="filtered_gap")
    parser.add_argument("--run", type=Path, required=True)
    parser.add_argument("--library", type=Path, required=True)
    parser.add_argument("--library-new", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--base", type=Path)
    parser.add_argument("--tables", type=Path)
    args = parser.parse_args()
    if (args.base is None) != (args.tables is None):
        parser.error("--base and --tables go together.")
    data = analyse(args.run, args.library, args.library_new)
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "filtered_gap.json").write_text(
        json.dumps(data, indent=1, ensure_ascii=False) + "\n"
    )
    (args.out / "filtered_gap.md").write_text(markdown(data))
    if args.base is not None:
        rows = data["remaining"]["filtered"]
        export(_read(args.run / "lplus"), rows, args.base, args.tables)
    for n, by_library in data["counts"].items():
        for lib, c in by_library.items():
            print(n, lib, c)
        for part in ("remaining", "newest"):
            rows = data[part][n]
            free = sum(r["covered_by"] is None for r in rows)
            print(n, part, len(rows), "not covered", free)


if __name__ == "__main__":
    main()
