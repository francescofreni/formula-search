"""Time the closed form, the validity oracle and the span solver at d = 10.

One task is one 10-variable binary DAG; the query is P(Y=1 | do(T=1)).

Graphs:
    complete  V0, ..., V7, T, Y in this order, with every forward edge.
    chain     T -> V0 -> ... -> V7 -> Y.
    random0..random2
              A random order of the 10 variables with T before Y, then each
              forward edge present independently with probability 0.25
              (seeds 0, 1, 2). Edges are redrawn, keeping the order, until
              there is a directed path from T to Y; the edge T -> Y itself
              is not forced.
    admg<seed>
              An ADMG (returned by :func:`graph`, used by the discovery
              loop, not by ``run``): the directed edges are drawn as for
              ``random<seed>``, and each pair of variables is also joined
              by a bidirected edge independently with probability 0.1.
              Both are redrawn, keeping the order, until there is a
              directed path from T to Y and the ID algorithm identifies
              P(y | do(t)).

Phases, each timed:
    characterize  the closed form F_g + h / E with h in I_local(G) : p^inf.
    oracle        is_valid on every library formula.
    dictionary    library formulas plus factorization terms (s_max = 2,
                  c_max = 3), deduplicated and cut at 5000 terms.
    span          span_solve on the dictionary.
    gap           whether every library formula is in the solution, and the
                  relations that no difference of library formulas gives
                  (see linear_id.gap).

Usage, from ``code/``::

    python -m experiments.linear_id_closed_form run --task INDEX --out DIR
    python -m experiments.linear_id_closed_form list
    python -m experiments.linear_id_closed_form summarize --out DIR

``run`` rewrites ``DIR/task_INDEX.json`` before and after every phase, so a
task stopped for time or memory still records the phase it was in.
"""

from __future__ import annotations

import argparse
import itertools
import json
import random
import resource
import time
from pathlib import Path
from typing import Any

from id_formulas.admg import ADMG
from id_formulas.api import identify
from id_formulas.expressions import render
from id_formulas.graph import DAG

from discovery.dag import Dag
from linear_id import DiscreteModel, characterize, library_gap, span_solve
from linear_id.dictionary import factorization_terms, library_terms, unique
from linear_id.oracle import is_valid

D = 10
KINDS = ("complete", "chain", "random0", "random1", "random2")
EDGE_PROBABILITY = 0.25
BIDIRECTED_PROBABILITY = 0.1
S_MAX = 2
C_MAX = 3
MAX_TERMS = 5000
MAX_REDRAWS = 10_000


def graph(kind: str) -> Dag | ADMG:
    """Return the 10-variable graph of one kind (an ADMG for
    ``admg<seed>``, a DAG otherwise)."""
    middle = [f"V{i}" for i in range(D - 2)]
    if kind.startswith("admg"):
        return _random_admg(int(kind.removeprefix("admg")), middle)
    if kind == "complete":
        order = middle + ["T", "Y"]
        edges = [(a, b) for i, a in enumerate(order) for b in order[i + 1 :]]
    elif kind == "chain":
        order = ["T"] + middle + ["Y"]
        edges = list(itertools.pairwise(order))
    elif kind.startswith("random"):
        return _random_graph(int(kind.removeprefix("random")), middle)
    else:
        raise ValueError(f"Unknown graph kind {kind!r}.")
    return Dag.build(order, edges)


def _random_graph(seed: int, middle: list[str]) -> Dag:
    """Draw an order with T before Y, then edges until T reaches Y."""
    rng = random.Random(seed)
    order = middle + ["T", "Y"]
    rng.shuffle(order)
    t, y = order.index("T"), order.index("Y")
    if y < t:
        order[t], order[y] = order[y], order[t]
    for _ in range(MAX_REDRAWS):
        edges = [
            (a, b)
            for i, a in enumerate(order)
            for b in order[i + 1 :]
            if rng.random() < EDGE_PROBABILITY
        ]
        if "Y" in DAG(edges, order).descendants("T"):
            return Dag.build(order, edges)
    raise RuntimeError(f"No path from T to Y in {MAX_REDRAWS} draws.")


def _random_admg(seed: int, middle: list[str]) -> ADMG:
    """Draw an order with T before Y, then directed and bidirected edges
    until T reaches Y and the effect is identifiable."""
    rng = random.Random(seed)
    order = middle + ["T", "Y"]
    rng.shuffle(order)
    t, y = order.index("T"), order.index("Y")
    if y < t:
        order[t], order[y] = order[y], order[t]
    pairs = list(itertools.combinations(sorted(order), 2))
    for _ in range(MAX_REDRAWS):
        edges = [
            (a, b)
            for i, a in enumerate(order)
            for b in order[i + 1 :]
            if rng.random() < EDGE_PROBABILITY
        ]
        bidirected = [
            p for p in pairs if rng.random() < BIDIRECTED_PROBABILITY
        ]
        admg = ADMG(order, edges, bidirected)
        if "Y" in admg.descendants("T") and len(
            identify(admg, "T", "Y", procedures=["id_projection"])
        ):
            return admg
    raise RuntimeError(f"No identifiable effect in {MAX_REDRAWS} draws.")


def _peak_mb() -> float:
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024


def run(index: int, out: Path, max_terms: int) -> None:
    kind = KINDS[index]
    dag = graph(kind)
    path = out / f"task_{index:03d}.json"
    record: dict[str, Any] = {
        "task": index,
        "kind": kind,
        "d": D,
        "edges": [list(e) for e in dag.edges],
        "s_max": S_MAX,
        "c_max": C_MAX,
        "max_terms": max_terms,
        "seconds": {},
        "phase": None,
        "done": False,
    }

    def save() -> None:
        record["peak_mb"] = round(_peak_mb(), 1)
        path.write_text(json.dumps(record, indent=2) + "\n")

    def phase(name: str) -> float:
        record["phase"] = name
        save()
        return time.perf_counter()

    start = phase("characterize")
    closed = characterize(dag, "T", "Y", 1, 1)
    record["seconds"]["characterize"] = time.perf_counter() - start
    record["g_formula"] = render(closed.g_formula)
    record["local_markov"] = [str(s) for s in closed.local_markov]
    record["generators"] = closed.generators

    start = phase("oracle")
    model = DiscreteModel(dag)
    library = library_terms(dag, "T", "Y")
    verdicts = [is_valid(model, "T", "Y", 1, 1, f) for f in library]
    record["seconds"]["oracle"] = time.perf_counter() - start
    record["library"] = len(library)
    record["library_valid"] = sum(v.valid for v in verdicts)
    record["oracle_error_max"] = max((v.error for v in verdicts), default=0)

    start = phase("dictionary")
    found, cut = factorization_terms(
        model.nodes, "T", "Y", S_MAX, C_MAX, max_terms
    )
    terms = unique(library + found)
    record["dictionary_cut"] = cut or len(terms) > max_terms
    terms = terms[:max_terms]
    record["seconds"]["dictionary"] = time.perf_counter() - start
    record["factorization_terms"] = len(found)
    record["terms"] = len(terms)

    start = phase("span")
    solution = span_solve(model, "T", "Y", 1, 1, terms)
    record["seconds"]["span"] = time.perf_counter() - start
    record["particular"] = solution.particular is not None
    if solution.particular is not None:
        record["particular_formula"] = [
            [str(c), render(terms[j])]
            for j, c in enumerate(solution.particular)
            if c
        ]
    record["relations"] = len(solution.relations)
    record["identities"] = len(solution.identities)
    record["primes"] = solution.primes
    record["points"] = solution.points
    record["span_error"] = solution.error

    start = phase("gap")
    if len(library) > max_terms:
        raise ValueError("The dictionary cut drops library formulas.")
    gap = library_gap(solution, range(len(library)))
    record["seconds"]["gap"] = time.perf_counter() - start
    record["library_contained"] = gap.contained
    record["library_distinct"] = gap.library_distinct
    record["w_dim"] = gap.w_dim
    record["w_library"] = gap.w_library
    record["w_gap"] = gap.w_gap
    record["library_relations"] = gap.library_relations
    record["gap"] = gap.gap
    record["gap_examples"] = [
        [[str(c), render(terms[j])] for j, c in enumerate(row) if c]
        for row in gap.gap_basis
    ]

    record["seconds"]["total"] = sum(record["seconds"].values())
    record["phase"] = None
    record["done"] = True
    save()


def summarize(out: Path) -> None:
    print(
        f"{'kind':9s}{'gens':>9s}{'lib':>5s}{'ok':>5s}{'terms':>7s}"
        f"{'rel':>6s}{'ident':>7s}{'in?':>5s}{'lib!=':>6s}{'librel':>7s}"
        f"{'gap':>6s}{'char s':>8s}{'oracle s':>10s}"
        f"{'span s':>9s}{'total s':>9s}{'peak MB':>9s}  status"
    )
    nan = float("nan")
    for path in sorted(out.glob("task_*.json")):
        r = json.loads(path.read_text())
        s = r["seconds"]
        status = "done" if r["done"] else f"stopped in {r['phase']}"
        print(
            f"{r['kind']:9s}{r.get('generators', 0):9,d}"
            f"{r.get('library', 0):5d}{r.get('library_valid', 0):5d}"
            f"{r.get('terms', 0):7d}{r.get('relations', 0):6d}"
            f"{r.get('identities', 0):7d}"
            f"{str(r.get('library_contained', '-'))[0]:>5s}"
            f"{r.get('library_distinct', 0):6d}"
            f"{r.get('library_relations', 0):7d}{r.get('gap', 0):6d}"
            f"{s.get('characterize', nan):8.2f}{s.get('oracle', nan):10.2f}"
            f"{s.get('span', nan):9.1f}{s.get('total', nan):9.1f}"
            f"{r.get('peak_mb', 0):9.0f}  {status}"
        )


def main() -> None:
    parser = argparse.ArgumentParser(prog="linear_id_closed_form")
    sub = parser.add_subparsers(dest="command", required=True)
    run_parser = sub.add_parser("run")
    run_parser.add_argument("--task", type=int, required=True)
    run_parser.add_argument("--out", type=Path, required=True)
    run_parser.add_argument("--max-terms", type=int, default=MAX_TERMS)
    sub.add_parser("list")
    summary = sub.add_parser("summarize")
    summary.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    if args.command == "run":
        args.out.mkdir(parents=True, exist_ok=True)
        run(args.task, args.out, args.max_terms)
    elif args.command == "list":
        for i, kind in enumerate(KINDS):
            dag = graph(kind)
            lib = DAG(dag.edges, dag.nodes)
            reach = "Y" in lib.descendants("T")
            direct = ("T", "Y") in set(dag.edges)
            print(
                i,
                kind,
                len(dag.edges),
                "edges | order",
                " ".join(lib.topological_order),
                f"| T reaches Y: {reach} | edge T->Y: {direct}",
            )
    else:
        summarize(args.out)


if __name__ == "__main__":
    main()
