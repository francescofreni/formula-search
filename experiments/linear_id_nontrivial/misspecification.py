"""Which formulas stay valid when the assumed graph is wrong by one edge.

The graphs are the four-variable ADMGs of a recorded ``exhaustive`` run:
``T`` is an ancestor of ``Y`` and the effect is identified. An *error* is a
pair ``(G, H)`` of these graphs that differ in one edge, ``G`` being the
assumed graph and ``H`` the true one. A formula *survives* the error when it
is valid on both.

Validity is exact. A formula of the existing procedures is tested on every
graph with :func:`linear_id.admg.oracle_for`, with enough latent states to
decide it. A new procedure returns its formula exactly where it is valid,
because its criterion is proved necessary and sufficient.

Usage, from ``code/``::

    python -m experiments.linear_id_nontrivial.misspecification \\
        --run DIR --library DIR --out DIR
"""

from __future__ import annotations

import argparse
import itertools
import json
import os
from collections import Counter, defaultdict
from collections.abc import Iterable, Iterator, Mapping, Sequence
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import Any

from id_formulas.api import identify
from id_formulas.discovered import registered
from id_formulas.expressions import (
    Expr,
    Prob,
    from_dict,
    marginalize,
    product,
    rename,
    render,
)

from experiments.linear_id_nontrivial.__main__ import _fingerprint
from experiments.linear_id_nontrivial.main_test import (
    NODES,
    Print,
    _load,
    _read,
    complete_model,
    graph_of,
)
from linear_id.admg import ADMG, latent_states, oracle_for
from linear_id.dictionary import PROCEDURES
from linear_id.states import deciding_states

SWAP = {"A": "B", "B": "A"}
Graphs = frozenset[int]


def graph(record: Mapping[str, Any]) -> ADMG:
    return ADMG(
        NODES,
        frozenset((a, b) for a, b in record["directed"]),
        frozenset((min(e), max(e)) for e in record["bidirected"]),
    )


def changes(g: ADMG) -> Iterator[tuple[str, ADMG]]:
    """The graphs that ``g`` becomes when one edge is added, removed or
    reversed, named by the error made when ``g`` is assumed instead."""
    for e in itertools.permutations(g.nodes, 2):
        if e not in g.directed:
            yield (
                "missing",
                ADMG(g.nodes, g.directed | {e}, g.bidirected),
            )
    for a, b in itertools.combinations(sorted(g.nodes), 2):
        if (a, b) not in g.bidirected:
            yield (
                "missing",
                ADMG(g.nodes, g.directed, g.bidirected | {(a, b)}),
            )
    for sub in g.deletions():
        yield "extra", sub
    for a, b in sorted(g.directed):
        yield (
            "reversed",
            ADMG(g.nodes, g.directed - {(a, b)} | {(b, a)}, g.bidirected),
        )


def errors(graphs: Mapping[int, ADMG]) -> list[tuple[str, int, int]]:
    index = {g.key(): i for i, g in graphs.items()}
    return [
        (kind, i, index[h.key()])
        for i, g in graphs.items()
        for kind, h in changes(g)
        if h.key() in index
    ]


def classical() -> dict[str, list[Expr]]:
    """Every back-door and front-door formula over ``NODES``."""
    y, t = frozenset({"Y"}), frozenset({"T"})
    sets = [frozenset(s) for s in ((), ("A",), ("B",), ("A", "B"))]
    back = [
        marginalize(z, product([Prob(z), Prob(y, t | z)])) if z else Prob(y, t)
        for z in sets
    ]
    front = [
        marginalize(
            m,
            product(
                [
                    Prob(m, t),
                    marginalize(t, product([Prob(t), Prob(y, t | m)])),
                ]
            ),
        )
        for m in sets[1:]
    ]
    return {"back-door": back, "front-door": front}


def _returned(record: dict[str, Any]) -> tuple[int, Any, Any]:
    """The formulas of the existing and of the new procedures."""
    model = complete_model()
    found: list[dict[Print, dict[str, Any]]] = []
    for names in (PROCEDURES, registered()):
        terms: dict[Print, dict[str, Any]] = {}
        for name in names:
            for r in identify(
                graph_of(record), "T", "Y", procedures=[name]
            ):
                expr = r.formula_ast
                terms.setdefault(_fingerprint(model, expr), expr.to_dict())
        found.append(terms)
    return record["index"], found[0], found[1]


_GRAPHS: dict[int, ADMG] = {}


def _set_graphs(graphs: dict[int, ADMG]) -> None:
    _GRAPHS.update(graphs)


def _valid_on(term: dict[str, Any]) -> list[int]:
    """The graphs on which a formula is valid. Adding an edge never makes a
    formula valid, so a graph with an invalid subgraph is skipped."""
    expr = from_dict(term)
    oracle = oracle_for(expr, "T", "Y")
    verdict: dict[str, bool] = {}
    valid = []
    for i, g in sorted(_GRAPHS.items(), key=lambda x: x[1].edges()):
        ok = all(verdict.get(s.key(), True) for s in g.deletions())
        if ok:
            ok, _ = oracle(g, 2)
        if ok and g.bidirected:
            needed = latent_states(expr, g, "T", "Y")
            if needed > 2:
                ok, _ = oracle(g, needed)
        verdict[g.key()] = ok
        if ok:
            valid.append(i)
    return valid


def check_identified(graphs: Mapping[int, ADMG]) -> None:
    for g in graphs.values():
        if g.bidirected and deciding_states(g.mixed(), "T", "Y") is None:
            raise ValueError(f"{g.key()}: the effect is not identified.")


def uncovered(
    valid: Mapping[Print, Graphs], existing: Iterable[Graphs]
) -> list[Print]:
    """The formulas whose graphs no single existing formula covers."""
    sets = list(existing)
    return [p for p, v in valid.items() if not any(v <= e for e in sets)]


def survivors(
    pairs: Sequence[tuple[str, int, int]],
    given: Iterable[Graphs],
    valid: Iterable[Graphs],
) -> list[bool]:
    """Whether some formula with ``G`` in ``given`` has ``H`` in ``valid``,
    for every error ``(G, H)``."""
    out: dict[tuple[int, int], bool] = {}
    sets = list(zip(given, valid, strict=True))
    for _, i, j in pairs:
        if (i, j) not in out:
            out[i, j] = any(i in g and j in v for g, v in sets)
    return [out[i, j] for _, i, j in pairs]


def analyse(run: Path, library: Path) -> dict[str, Any]:
    records = _read(run / "lonly")
    graphs = {i: graph(r) for i, r in records.items()}
    check_identified(graphs)
    with ProcessPoolExecutor(
        os.cpu_count(), initializer=_load, initargs=(str(library),)
    ) as pool:
        found = list(pool.map(_returned, records.values(), chunksize=40))
    given: dict[Print, set[int]] = defaultdict(set)
    terms: dict[Print, dict[str, Any]] = {}
    new: dict[Print, set[int]] = defaultdict(set)
    new_terms: dict[Print, dict[str, Any]] = {}
    for i, old, fresh in found:
        for p, d in old.items():
            given[p].add(i)
            terms.setdefault(p, d)
        for p, d in fresh.items():
            new[p].add(i)
            new_terms.setdefault(p, d)
    model = complete_model()
    named = {
        name: {_fingerprint(model, e): e.to_dict() for e in formulas}
        for name, formulas in classical().items()
    }
    for formulas in named.values():
        for p, d in formulas.items():
            terms.setdefault(p, d)
    with ProcessPoolExecutor(
        os.cpu_count(), initializer=_set_graphs, initargs=(graphs,)
    ) as pool:
        lists = list(pool.map(_valid_on, terms.values(), chunksize=1))
    valid = {p: frozenset(v) for p, v in zip(terms, lists, strict=True)}
    for p, where in given.items():
        if not where <= valid[p]:
            raise RuntimeError(f"{terms[p]}: returned where it is invalid.")
    for p in new.keys() & valid.keys():
        if valid[p] != new[p]:
            raise RuntimeError(f"{terms[p]}: the criterion is not exact.")
    return report(
        records, graphs, given, valid, terms, new, new_terms, named
    )


def report(
    records: Mapping[int, dict[str, Any]],
    graphs: Mapping[int, ADMG],
    given: Mapping[Print, set[int]],
    valid: Mapping[Print, Graphs],
    terms: Mapping[Print, dict[str, Any]],
    new: Mapping[Print, set[int]],
    new_terms: Mapping[Print, dict[str, Any]],
    named: Mapping[str, Mapping[Print, Any]],
) -> dict[str, Any]:
    pairs = errors(graphs)
    fresh = {p: frozenset(v) for p, v in new.items()}
    old_given = [frozenset(given.get(p, ())) for p in valid]
    old_valid = list(valid.values())
    before = survivors(pairs, old_given, old_valid)
    ours = survivors(pairs, fresh.values(), fresh.values())
    after = [a or b for a, b in zip(before, ours, strict=True)]
    kinds = Counter(k for k, _, _ in pairs)
    out: dict[str, Any] = {
        "graphs": len(graphs),
        "existing_formulas": len(valid),
        "new_formulas": len(fresh),
        "errors": {"all": len(pairs), **kinds},
        "survived": {
            name: {
                "all": sum(ok),
                **Counter(
                    p[0] for p, o in zip(pairs, ok, strict=True) if o
                ),
            }
            for name, ok in (("existing", before), ("with new", after))
        },
    }
    # Back-door and front-door adjustment, wherever a formula is valid.
    missing = [p for p in pairs if p[0] == "missing"]
    ours = survivors(missing, fresh.values(), fresh.values())
    both = {**named["back-door"], **named["front-door"]}
    out["missing_edge"] = {}
    broken_both: list[tuple[int, int]] = []
    for name, formulas in (*named.items(), ("both", both)):
        sets = [valid[p] for p in formulas]
        applies = [any(i in s for s in sets) for _, i, _ in missing]
        stays = survivors(missing, sets, sets)
        broken = [
            n
            for n, (a, s) in enumerate(zip(applies, stays, strict=True))
            if a and not s
        ]
        without = set(graphs) - frozenset().union(*sets)
        out["missing_edge"][name] = {
            "errors": len(missing),
            "applies": sum(applies),
            "breaks_all": len(broken),
            "new_survives": sum(ours[n] for n in broken),
            "graphs_without": len(without),
            "new_valid_there": len(
                without & frozenset().union(*fresh.values())
            ),
        }
        if name == "both":
            broken_both = [missing[n][1:] for n in broken]
    out["examples"] = examples(
        broken_both, graphs, valid, both, fresh, new_terms
    )
    model = complete_model()
    free = uncovered(fresh, old_valid)
    groups: dict[Print, list[Print]] = defaultdict(list)
    for p in free:
        swapped = _fingerprint(model, rename(from_dict(new_terms[p]), SWAP))
        groups[min(p, swapped)].append(p)
    out["uncovered"] = [
        {
            "formula": render(from_dict(new_terms[p[0]])),
            "valid": len(fresh[p[0]]),
            "best_existing": max(len(fresh[p[0]] & v) for v in old_valid),
        }
        for p in groups.values()
    ]
    return out


def examples(
    broken: Iterable[tuple[int, int]],
    graphs: Mapping[int, ADMG],
    valid: Mapping[Print, Graphs],
    both: Mapping[Print, dict[str, Any]],
    fresh: Mapping[Print, Graphs],
    new_terms: Mapping[Print, dict[str, Any]],
) -> list[dict[str, Any]]:
    """The errors that break every back-door and front-door formula, with
    the formulas that applied and the new ones that survive."""
    out = [
        {
            "assumed": graphs[i].key(),
            "true": graphs[j].key(),
            "applied": [
                render(from_dict(d)) for p, d in both.items() if i in valid[p]
            ],
            "new": sorted(
                (
                    render(from_dict(new_terms[p]))
                    for p, v in fresh.items()
                    if i in v and j in v
                ),
                key=lambda s: (len(s), s),
            ),
        }
        for i, j in broken
    ]
    return sorted(out, key=lambda e: (len(e["true"]), e["assumed"]))


def main() -> None:
    parser = argparse.ArgumentParser(prog="misspecification")
    parser.add_argument("--run", type=Path, required=True)
    parser.add_argument("--library", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    data = analyse(args.run, args.library)
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "misspecification.json").write_text(
        json.dumps(data, indent=1, ensure_ascii=False) + "\n"
    )
    for key, value in data.items():
        if key != "examples":
            print(key, json.dumps(value, indent=1, ensure_ascii=False))


if __name__ == "__main__":
    main()
