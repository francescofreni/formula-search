"""Formulas whose summed roles A and B are sets of variables.

A formula of a stored shape is bound to a set of observed variables per
role: ``P(a | b, t)`` becomes ``P(a1, a2 | b1, t)`` and the sum runs over
every member. Its validity is decided exactly as for single variables.

table  Validity of shapes on sampled or enumerated graphs over ``T``, ``Y``
       and the members of A and B, one file per shape, split and graph set:
       ``dags`` (every DAG), ``admgs`` (random ADMGs with a bidirected
       edge) or ``all`` (every ADMG). Graphs that differ by renaming
       the members of one role are tabulated once.
check  Compare criteria, read with sets
       (:func:`discovery.loop.criterion_lang.holds_sets`), with the tables;
       with ``--exact``, after removing variables one at a time
       (:func:`discovery.loop.criterion_lang.holds_condition`).

Usage, from the repository root::

    python -m experiments.linear_id_nontrivial.set_check table \\
        --library DIR --shapes 06 08 --sizes 2,1 --graphs dags --out DIR
    python -m experiments.linear_id_nontrivial.set_check check \\
        --library DIR --shapes 06 08 --tables DIR
"""

from __future__ import annotations

import argparse
import itertools
import json
import random
from collections.abc import Iterable, Iterator, Mapping
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from pathlib import Path
from typing import Any

from id_formulas.expressions import Expr, bind_sets

from discovery.loop import criterion_lang
from discovery.terms import formula
from linear_id.admg import ADMG, admgs, dags, latent_states, oracle_for
from linear_id.latent import clique_dag
from linear_id.states import deciding_states

Sizes = tuple[int, int]
Sets = dict[str, tuple[str, ...]]
CHUNK = 200
MAX_PARAMETERS = 10_000


def members(sizes: Sizes) -> Sets:
    """The variables of the roles ``A`` and ``B``."""
    return {
        role: tuple(f"{role}{i + 1}" for i in range(size))
        for role, size in zip("AB", sizes, strict=True)
    }


def latent_parents(graph: ADMG) -> dict[str, frozenset[str]]:
    """The parents in the DAG with one latent per bidirected edge."""
    dag, _ = graph.latent_dag()
    found: dict[str, set[str]] = {v: set() for v in dag.nodes}
    for p, c in dag.edges:
        found[c].add(p)
    return {v: frozenset(ps) for v, ps in found.items()}


def _rename(graph: ADMG, names: Mapping[str, str]) -> ADMG:
    def name(v: str) -> str:
        return names.get(v, v)

    return ADMG(
        graph.nodes,
        frozenset((name(p), name(c)) for p, c in graph.directed),
        frozenset(
            (min(name(a), name(b)), max(name(a), name(b)))
            for a, b in graph.bidirected
        ),
    )


def canonical(graph: ADMG, sizes: Sizes) -> str:
    """The least key of the graph over renamings within A and within B."""
    sets = members(sizes)
    keys = []
    for pa in itertools.permutations(sets["A"]):
        for pb in itertools.permutations(sets["B"]):
            names = dict(zip(sets["A"] + sets["B"], pa + pb, strict=True))
            keys.append(_rename(graph, names).key())
    return min(keys)


def random_admgs(
    nodes: tuple[str, ...], count: int, seed: int
) -> Iterator[ADMG]:
    """Random ADMGs with at least one bidirected edge, mostly sparse."""
    rng = random.Random(seed)
    made = 0
    while made < count:
        order = list(nodes)
        rng.shuffle(order)
        p = rng.choice((0.15, 0.25, 0.35, 0.5))
        q = rng.choice((0.08, 0.15, 0.25))
        pairs = list(itertools.combinations(order, 2))
        directed = frozenset(e for e in pairs if rng.random() < p)
        bidirected = frozenset(
            (min(e), max(e)) for e in pairs if rng.random() < q
        )
        if bidirected:
            made += 1
            yield ADMG(nodes, directed, bidirected)


def graph_keys(kind: str, sizes: Sizes, count: int, seed: int) -> list[str]:
    """The graphs of a table, one per class of renamings."""
    sets = members(sizes)
    nodes = ("T", "Y", *sets["A"], *sets["B"])
    graphs: Iterable[ADMG]
    if kind == "dags":
        graphs = (ADMG(nodes, e, frozenset()) for e in dags(nodes))
    elif kind == "all":
        graphs = admgs(nodes)
    else:
        graphs = random_admgs(nodes, count, seed)
    return sorted({canonical(g, sizes) for g in graphs})


@lru_cache(maxsize=4096)
def _deciding(nodes: tuple[str, ...], key: str) -> int | None:
    return deciding_states(ADMG.from_key(nodes, key).mixed(), "T", "Y")


def parameters(graph: ADMG, states: int) -> int:
    """The number of parameters of the model of ``graph`` with ``states``
    states per hidden variable, counted without building the model, whose
    memory grows with the square of this number."""
    realization = clique_dag(graph.mixed())
    cards = dict.fromkeys(realization.dag.nodes, 2)
    cards.update(dict.fromkeys(realization.latents, states))
    count = {v: card - 1 for v, card in cards.items()}
    for parent, child in realization.dag.edges:
        count[child] *= cards[parent]
    return sum(count.values())


def valid(expr: Expr, graph: ADMG) -> bool | None:
    """Whether ``expr`` identifies ``P(y | do t)`` on ``graph`` for binary
    observed variables and hidden variables of any state space; ``None``
    when two hidden states do not refute it and the deciding model has more
    than :data:`MAX_PARAMETERS` parameters."""
    oracle = oracle_for(expr, "T", "Y")
    if not oracle(graph, 2)[0]:
        return False
    if not graph.bidirected:
        return True
    if _deciding(graph.nodes, graph.key()) is None:
        return False
    needed = latent_states(expr, graph, "T", "Y")
    if needed <= 2:
        return True
    if parameters(graph, needed) > MAX_PARAMETERS:
        return None
    return oracle(graph, needed)[0]


def _verdicts(
    task: tuple[Expr, tuple[str, ...], list[str]],
) -> list[tuple[str, bool | None]]:
    expr, nodes, keys = task
    return [(k, valid(expr, ADMG.from_key(nodes, k))) for k in keys]


def record(library: Path, shape: str) -> dict[str, Any]:
    path = library / f"discovered_shape{shape}.json"
    data: dict[str, Any] = json.loads(path.read_text())
    return data


def table(args: argparse.Namespace) -> None:
    sizes = args.sizes
    sets = members(sizes)
    nodes = ("T", "Y", *sets["A"], *sets["B"])
    keys = graph_keys(args.graphs, sizes, args.count, args.seed)
    args.out.mkdir(parents=True, exist_ok=True)
    with ProcessPoolExecutor(args.jobs) as pool:
        for shape in args.shapes:
            name = f"set_{shape}_{sizes[0]}{sizes[1]}_{args.graphs}.json"
            if (args.out / name).exists():
                continue
            term = record(args.library, shape)["term"]
            expr = bind_sets(formula(term), sets)
            tasks = [
                (expr, nodes, keys[i :: max(1, len(keys) // CHUNK)])
                for i in range(max(1, len(keys) // CHUNK))
            ]
            verdicts = dict(v for r in pool.map(_verdicts, tasks) for v in r)
            found = sorted(k for k, v in verdicts.items() if v)
            undecided = sorted(k for k, v in verdicts.items() if v is None)
            data = {
                "shape": shape,
                "sizes": list(sizes),
                "nodes": list(nodes),
                "graphs": args.graphs,
                "seed": args.seed,
                "keys": [k for k in keys if verdicts[k] is not None],
                "undecided": undecided,
                "valid": found,
            }
            (args.out / name).write_text(json.dumps(data))
            print(
                name,
                f"graphs {len(keys)} valid {len(found)}",
                f"undecided {len(undecided)}",
                flush=True,
            )


def _compare(
    task: tuple[Path, dict[str, Any], dict[str, Any] | None],
) -> dict[str, Any]:
    path, crit, exact = task
    data = json.loads(path.read_text())
    sets = members((data["sizes"][0], data["sizes"][1]))
    binding = {"t": ("T",), "y": ("Y",), "a": sets["A"], "b": sets["B"]}
    known = set(data["valid"])
    wrong, missed = [], []
    for key in data["keys"]:
        parents = latent_parents(ADMG.from_key(data["nodes"], key))
        holds = (
            criterion_lang.holds_sets(crit, parents, binding)
            if exact is None
            else criterion_lang.holds_condition(exact, parents, binding)
        )
        if holds and key not in known:
            wrong.append(key)
        if not holds and key in known:
            missed.append(key)
    return {
        "table": path.name,
        "graphs": len(data["keys"]),
        "valid": len(known),
        "wrong": wrong,
        "missed": missed,
    }


def _condition(
    args: argparse.Namespace, shape: str
) -> tuple[dict[str, Any], dict[str, Any] | None]:
    if args.exact is None:
        return record(args.library, shape)["criterion"], None
    data = json.loads((args.exact / f"exact_{shape}.json").read_text())
    return data["criterion"], data


def check(args: argparse.Namespace) -> int:
    tasks = []
    for shape in args.shapes:
        paths = sorted(args.tables.glob(f"set_{shape}_*.json"))
        if not paths:
            raise ValueError(f"No tables for shape {shape} in {args.tables}")
        condition = _condition(args, shape)
        tasks.extend((path, *condition) for path in paths)
    failed = False
    with ProcessPoolExecutor(args.jobs) as pool:
        for r in pool.map(_compare, tasks):
            failed |= bool(r["wrong"] or (args.exact and r["missed"]))
            print(
                r["table"],
                f"graphs {r['graphs']} valid {r['valid']}",
                f"wrongly accepted {len(r['wrong'])} missed {len(r['missed'])}",
                flush=True,
            )
    return 1 if failed else 0


def _sizes(text: str) -> Sizes:
    a, b = text.split(",")
    return int(a), int(b)


def main() -> int:
    parser = argparse.ArgumentParser(prog="set_check")
    sub = parser.add_subparsers(dest="command", required=True)
    for name in ("table", "check"):
        p = sub.add_parser(name)
        p.add_argument("--library", type=Path, required=True)
        p.add_argument("--shapes", nargs="+", required=True)
        p.add_argument("--jobs", type=int, default=8)
        if name == "table":
            p.add_argument("--sizes", type=_sizes, required=True)
            p.add_argument(
                "--graphs", choices=("dags", "admgs", "all"), required=True
            )
            p.add_argument("--count", type=int, default=20000)
            p.add_argument("--seed", type=int, default=0)
            p.add_argument("--out", type=Path, required=True)
        else:
            p.add_argument("--tables", type=Path, required=True)
            p.add_argument(
                "--exact",
                type=Path,
                help="directory of exact_*.json: allow removing variables",
            )
    args = parser.parse_args()
    if args.command == "table":
        table(args)
        return 0
    return check(args)


if __name__ == "__main__":
    raise SystemExit(main())
