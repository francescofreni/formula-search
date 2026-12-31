"""Non-trivial formulas from the 10-node candidate span.

Steps (one subcommand each):

candidates  For one benchmark graph, find the candidate terms that are valid
            and not functionally equivalent to any library formula, group
            them into functional classes, and record each term's shape over
            ``{T, Y, A, B}``.
exhaustive  Step I on every ADMG over a few nodes (default four) with T
            reaching Y and an identified effect, split into shards.
shapes      Collect the shapes of every class from the candidate files.
table       For one shape, tabulate its validity on every labeled ADMG over
            its variables (``linear_id.admg``), with the exact witness of
            every minimal invalid graph.
separate    For each class F, search DAGs over the same variables for
            graphs where F is valid and a library formula F' is not, for
            every F' in the pool: one formula per functional class of the
            library on G0, plus formulas the library returns on visited
            graphs that are valid on every F-valid graph seen so far. A
            class is non-trivial when every F' is separated; each
            separation carries an exact counterexample model for F'.

Validity uses :func:`linear_id.oracle.is_valid`. Functional equivalence
(``e_j - e_l`` in the span of the identities found by ``span_solve``) is
screened modulo a prime and every claimed equivalence is confirmed by an
exact integer rank.

Usage, from the repository root::

    python -m experiments.linear_id_nontrivial candidates --task I --out DIR
    python -m experiments.linear_id_nontrivial shapes --out DIR
    python -m experiments.linear_id_nontrivial table --task I --out DIR
    python -m experiments.linear_id_nontrivial separate --task I --out DIR --candidates DIR
"""

from __future__ import annotations

import argparse
import json
import random
import time
from pathlib import Path
from typing import Any

from id_formulas.admg import ADMG as Mixed
from id_formulas.expressions import (
    Expr,
    rename,
    render,
)

from discovery.dag import Dag
from discovery.loop.library import using_library
from discovery.terms import (
    Term,
    roles_term,
    shape_of,
    term_json,
)
from experiments.discovery_loop import tables
from experiments.linear_id_closed_form.__main__ import (
    C_MAX,
    MAX_TERMS,
    S_MAX,
    graph,
)
from experiments.linear_id_nontrivial.criteria import route
from linear_id import (
    DiscreteModel,
    bidirected_cliques,
    latent_model,
    span_solve,
)
from linear_id.admg import (
    ADMG,
    Entry,
    admgs,
    check_graph,
    latent_states,
    oracle_for,
)
from linear_id.api import is_valid as is_valid_on
from linear_id.dictionary import (
    GRAMMARS,
    grammar_terms,
    library_terms,
    unique,
)
from linear_id.factored import (
    elimination_order,
    generic_points,
    model_batch,
    model_batch_at,
    small_primes,
)
from linear_id.gap import functional_classes
from linear_id.oracle import Verdict, is_valid

KINDS = ("chain", "random0", "random1", "random2")
SCREEN_POINTS = 8


def _directed_part(g: Dag | Mixed) -> Dag:
    """The graph itself for a DAG, its directed part for an ADMG.

    On an ADMG the span is solved on the directed part, for the identities
    only: they vanish on the whole simplex, whatever the graph. Validity on
    the ADMG implies validity on the directed part (a subgraph), and on its
    model with two-state latents (a submodel); both screen the terms
    before the latent model with enough states decides (:func:`_check`).
    """
    if isinstance(g, Mixed):
        return Dag.build(list(g.nodes), list(g.directed))
    return g


def _check(
    model: DiscreteModel,
    g: Dag | Mixed,
    term: Expr,
    cards: dict[str, int] | None = None,
) -> tuple[bool, dict[str, int], bool]:
    """Whether ``term`` is valid on ``g`` (``model`` is that of its
    directed part); on an ADMG with bidirected edges, also the latent
    states that decide it (``{"latent_states": r}``, else empty) and
    whether two-state latents already gave a witness. ``cards`` gives the
    states of the observed variables (binary by default)."""
    if not is_valid(model, "T", "Y", 1, 1, term).valid:
        return False, {}, False
    if not isinstance(g, Mixed) or not g.bidirected:
        return True, {}, False
    states = latent_states(term, g, "T", "Y", cards)
    screen = is_valid_on(
        g,
        "T",
        "Y",
        1,
        1,
        term,
        cards=cards,
        latent_states=2,
        allow_small_latents=True,
    )
    if screen.witness is not None:
        return False, {"latent_states": states}, True
    if states == 2:
        # The screen already decided.
        return screen.valid, {"latent_states": states}, False
    verdict = is_valid_on(
        g, "T", "Y", 1, 1, term, cards=cards, latent_states=states
    )
    return verdict.valid, {"latent_states": states}, False


def _admg_record(
    g: Dag | Mixed, extras: dict[int, dict[str, int]], screened: int
) -> dict[str, Any]:
    """The ADMG fields of a candidates file (none for a DAG)."""
    if not isinstance(g, Mixed):
        return {}
    states = [e["latent_states"] for e in extras.values() if e]
    record: dict[str, Any] = {
        "nodes": list(g.nodes),
        "bidirected": [list(e) for e in g.bidirected],
        "cliques": [list(c) for c in bidirected_cliques(g)],
        "invalid_with_two_states": screened,
        "decided_with_more_states": len(states) - screened,
    }
    if states:
        largest = latent_model(g, latent_states=max(states))
        record["largest_table_cells"] = elimination_order(largest)[1]
    return record


def candidates(index: int, out: Path, kind: str | None = None) -> None:
    """``kind`` (such as ``random5``) overrides the benchmark graph
    ``KINDS[index]``."""
    kind = kind or KINDS[index]
    result = gap_record(graph(kind), kind)
    path = out / f"candidates_{kind}.json"
    path.write_text(json.dumps(result, indent=2) + "\n")
    print(
        kind,
        "valid",
        result["valid_terms"],
        "library-equivalent",
        result["equivalent_to_library"],
        "novel classes",
        len(result["classes"]),
        "shapes",
        len(result["shapes"]),
        f"{result['seconds']:.0f}s",
    )


def gap_record(
    g: Dag | Mixed,
    kind: str,
    states: int = 2,
    grammars: tuple[str, ...] = ("g0",),
) -> dict[str, Any]:
    """The candidates record of one graph: its valid terms of the
    ``grammars`` (:func:`linear_id.dictionary.grammar_terms`) that are not
    functionally equivalent to a library formula, grouped into functional
    classes. Every observed variable has ``states`` states."""
    cards = None if states == 2 else {v: states for v in g.nodes}
    model = DiscreteModel(_directed_part(g), cards=cards)
    start = time.perf_counter()
    library = library_terms(g, "T", "Y")
    tagged = grammar_terms(model.nodes, "T", "Y", S_MAX, C_MAX, grammars)
    found = [e for _, e in tagged]
    grammar_of = {e.canonical_key(): name for name, e in tagged}
    terms = unique(library + found)
    if len(terms) > MAX_TERMS:
        raise RuntimeError(f"{len(terms)} terms exceed {MAX_TERMS}.")
    # Validity first; the span is solved over the library and the valid
    # candidates only. Equivalence of two terms depends only on the two
    # terms, so the classes are the same as over all candidates.
    extras: dict[int, dict[str, int]] = {}
    screened = 0
    valid_candidates: list[int] = []
    for j in range(len(library), len(terms)):
        valid, extras[j], by_screen = _check(model, g, terms[j], cards)
        screened += by_screen
        if valid:
            valid_candidates.append(j)
    candidate_count = len(terms)
    original = list(range(len(library))) + valid_candidates
    terms = [terms[j] for j in original]
    all_extras = extras
    extras = {k: extras[j] for k, j in enumerate(original) if j in extras}
    solution = span_solve(model, "T", "Y", 1, 1, terms)
    width = len(terms)
    representatives = functional_classes(solution)
    classes: dict[int, list[int]] = {}
    valid_terms = 0
    equivalent_to_library = 0
    matches: list[dict[str, Any]] = []
    for j in range(len(library), width):
        valid_terms += 1
        match = representatives[j]
        if match < len(library):
            equivalent_to_library += 1
            matches.append(
                {
                    "formula": render(terms[j]),
                    "grammar": grammar_of[terms[j].canonical_key()],
                    "term": term_json(terms[j]),
                    "library": render(terms[match]),
                    "library_index": match,
                }
            )
            continue
        classes.setdefault(match, []).append(j)
    records: list[dict[str, Any]] = []
    for members in classes.values():
        entries = []
        for j in members:
            text, binding = shape_of(terms[j])
            entries.append(
                {
                    "index": original[j],
                    "formula": render(terms[j]),
                    "grammar": grammar_of[terms[j].canonical_key()],
                    "term": term_json(terms[j]),
                    "shape": text,
                    "binding": binding,
                    **extras[j],
                }
            )
        records.append({"members": entries})
    shapes = sorted({e["shape"] for r in records for e in r["members"]})
    result: dict[str, Any] = {
        "kind": kind,
        "edges": [list(e) for e in model.dag.edges],
    }
    result |= _admg_record(g, all_extras, screened)
    result |= {
        "library": [render(f) for f in library],
        "terms": candidate_count,
        "factorization_terms": candidate_count - len(library),
        "spanned_terms": width,
        "valid_terms": valid_terms,
        "equivalent_to_library": equivalent_to_library,
        "matches": matches,
        "classes": records,
        "shapes": shapes,
        "seconds": time.perf_counter() - start,
    }
    return result


def small_graphs(nodes: list[str]) -> list[Mixed]:
    """Every labeled ADMG over ``nodes`` (which contain T and Y) on which ``Y`` is a
    descendant of ``T`` and ID identifies the effect, the filter used for
    the sampled graphs."""
    from id_formulas.api import identify

    graphs = []
    for g in admgs(nodes):
        m = Mixed(list(g.nodes), sorted(g.directed), sorted(g.bidirected))
        if "Y" in m.descendants("T") and len(
            identify(m, "T", "Y", procedures=["id_projection"])
        ):
            graphs.append(m)
    return graphs


def exhaustive(
    shard: int,
    shards: int,
    out: Path,
    nodes: list[str],
    states: int = 2,
    grammars: tuple[str, ...] = ("g0",),
    first: int = 0,
    last: int | None = None,
) -> None:
    """Step I on every ``shards``-th graph over ``nodes`` from ``shard``,
    with ``states`` states per observed variable and candidate terms of
    ``grammars``, one JSON line per graph. Only graph indices in
    ``[first, last)`` are run (all by default)."""
    graphs = small_graphs(nodes)
    path = out / f"shard_{shard}.jsonl"
    with path.open("w") as handle:
        stop = len(graphs) if last is None else min(last, len(graphs))
        for index in range(first + shard, stop, shards):
            g = graphs[index]
            result = gap_record(g, f"four{index}", states, grammars)
            line = {
                "index": index,
                "directed": [list(e) for e in sorted(g.directed)],
                "bidirected": [list(e) for e in sorted(g.bidirected)],
                "library_formulas": len(result["library"]),
                "valid_terms": result["valid_terms"],
                "equivalent_to_library": result["equivalent_to_library"],
                "novel_classes": len(result["classes"]),
                "shapes": result["shapes"],
                "representatives": [
                    r["members"][0]["formula"] for r in result["classes"]
                ],
                "representative_grammars": [
                    r["members"][0]["grammar"] for r in result["classes"]
                ],
                "representative_shapes": [
                    r["members"][0]["shape"] for r in result["classes"]
                ],
                "representative_terms": [
                    r["members"][0]["term"] for r in result["classes"]
                ],
                "terms": result["terms"],
                "matches": result["matches"],
                "seconds": result["seconds"],
            }
            handle.write(json.dumps(line) + "\n")
            handle.flush()
    print("shard", shard, "done")


def shapes(
    out: Path,
    kinds: tuple[str, ...] = KINDS,
    candidates_dir: Path | None = None,
    base: Path | None = None,
) -> None:
    """List the shapes of the candidate classes of ``kinds`` (read from
    ``candidates_dir``, default ``out``). With ``base``, the shapes of
    ``base/shapes.json`` keep their indices, new shapes are appended, and
    the existing tables of ``base`` are linked into ``out``."""
    source = candidates_dir or out
    listed: list[dict[str, Any]] = []
    if base is not None:
        listed = json.loads((base / "shapes.json").read_text())
        for path in sorted(base.glob("table_*.json")):
            link = out / path.name
            if not link.exists():
                link.symlink_to(path.resolve())
    index = {entry["shape"]: entry for entry in listed}
    found: dict[str, dict[str, Any]] = {}
    for kind in kinds:
        data = json.loads((source / f"candidates_{kind}.json").read_text())
        for record in data["classes"]:
            for member in record["members"]:
                term = Term.from_json(member["term"])
                roles, _ = roles_term(term)
                entry = index.get(member["shape"]) or found.setdefault(
                    member["shape"],
                    {"shape": member["shape"], "term": roles.to_json()},
                )
                graphs = set(entry.get("graphs", []))
                graphs.add(kind)
                entry["graphs"] = sorted(graphs)
                entry["terms"] = entry.get("terms", 0) + 1
    listed += [found[text] for text in sorted(found)]
    (out / "shapes.json").write_text(json.dumps(listed, indent=2) + "\n")
    for i, entry in enumerate(listed):
        print(i, entry["shape"], entry["terms"], entry["graphs"])


def table(index: int, out: Path) -> None:
    entry = json.loads((out / "shapes.json").read_text())[index]
    data = tables.table(entry)
    (out / f"table_{index:02d}.json").write_text(json.dumps(data) + "\n")
    print(
        index,
        entry["shape"],
        "valid",
        data["valid"],
        "checked",
        data["checked"],
    )


SEPARATION_SECONDS = 120
FINGERPRINT_POINTS = 3


def _fingerprint(model: DiscreteModel, formula: Expr) -> tuple[int, ...]:
    """Values at fixed generic points modulo primes; equal for equal
    functions, and unequal otherwise with high probability."""
    rng = random.Random(7)
    values = []
    for prime in small_primes(FINGERPRINT_POINTS):
        points = generic_points(model, 1, rng, prime)
        value, ok = points.evaluate(formula, {"T": 1, "Y": 1})
        values.append(int(value[0]) if ok[0] else -1)
    return tuple(values)


class _Oracle:
    """Cache models, verdicts and counterexample screens on DAGs and ADMGs."""

    def __init__(self) -> None:
        self.models: dict[Dag | Mixed, DiscreteModel] = {}
        self.cache: dict[
            tuple[Dag | ADMG | Mixed, object], Entry | Verdict
        ] = {}
        self.batches: dict[Dag | Mixed, Any] = {}

    def model(self, graph: Dag | Mixed) -> DiscreteModel:
        if graph not in self.models:
            self.models[graph] = (
                latent_model(graph, latent_states=2)
                if isinstance(graph, Mixed)
                else DiscreteModel(graph)
            )
        return self.models[graph]

    def check(
        self, graph: Dag | Mixed | ADMG, formula: Expr
    ) -> Entry | Verdict:
        key = (graph, formula.canonical_key())
        if key not in self.cache:
            if isinstance(graph, Dag):
                self.cache[key] = is_valid(
                    self.model(graph), "T", "Y", 1, 1, formula
                )
            else:
                if isinstance(graph, Mixed):
                    graph = ADMG(
                        graph.nodes,
                        frozenset(graph.directed),
                        frozenset(graph.bidirected),
                    )
                self.cache[key] = check_graph(
                    graph, oracle_for(formula, "T", "Y"), formula
                )
        return self.cache[key]

    def refute(
        self, graph: Dag | Mixed, formula: Expr
    ) -> tuple[int, ...] | None:
        """Confirm a screened witness exactly. No witness leaves the result open."""
        model = self.model(graph)
        if graph not in self.batches:
            prime = small_primes(1)[0]
            rng = random.Random(0)
            self.batches[graph] = model_batch(
                model, "T", "Y", 1, 1, SCREEN_POINTS, rng, prime
            )
        batch = self.batches[graph]
        values, ok = batch.points.evaluate(formula, {"T": 1, "Y": 1})
        for i in range(SCREEN_POINTS):
            if ok[i] and values[i] != batch.theta[i]:
                eta = batch.eta[i]
                exact = model_batch_at(model, "T", "Y", 1, 1, [eta], None)
                value, fine = exact.points.evaluate(formula, {"T": 1, "Y": 1})
                if fine[0] and value[0] != exact.theta[0]:
                    return tuple(eta)
        return None


class _Fingerprints:
    """Fingerprints on the complete DAG, whose observed law is
    unconstrained, so equal fingerprints mean functional equivalence (with
    high probability)."""

    def __init__(self) -> None:
        self.model = DiscreteModel(graph("complete"))
        self.cache: dict[object, tuple[int, ...]] = {}

    def __call__(self, formula: Expr) -> tuple[int, ...]:
        key = formula.canonical_key()
        if key not in self.cache:
            self.cache[key] = _fingerprint(self.model, formula)
        return self.cache[key]

    def pool(self, formulas: list[Expr]) -> list[Expr]:
        seen: set[tuple[int, ...]] = set()
        out = []
        for formula in formulas:
            key = self(formula)
            if key not in seen:
                seen.add(key)
                out.append(formula)
        return out


def realize(graph: ADMG, binding: dict[str, str], nodes: list[str]) -> Dag:
    """Embed an ADMG over roles into a DAG over ``nodes``.

    Roles map to variables by ``binding`` (``T`` and ``Y`` to themselves);
    each bidirected edge becomes a distinct unused variable that is a
    parent of both endpoints; all other variables are isolated.
    """
    name = {"T": "T", "Y": "Y", **binding}
    used = set(name.values())
    spare = [v for v in nodes if v not in used]
    edges = [(name[p], name[c]) for p, c in sorted(graph.directed)]
    for latent, (a, b) in zip(spare, sorted(graph.bidirected), strict=False):
        edges += [(latent, name[a]), (latent, name[b])]
    if len(graph.bidirected) > len(spare):
        raise ValueError("Not enough spare variables for the confounders.")
    return Dag.build(nodes, edges)


def _maximal(graphs: list[ADMG]) -> list[ADMG]:
    """Graphs in the list with no one-edge supergraph in the list."""
    keys = {g.key() for g in graphs}
    covered: set[str] = set()
    for g in graphs:
        for sub in g.deletions():
            if sub.key() in keys:
                covered.add(sub.key())
    return [g for g in graphs if g.key() not in covered]


class _Tables:
    """Validity of formulas over roles on ADMGs, cached."""

    def __init__(self, candidates_dir: Path) -> None:
        self.dir = candidates_dir
        listed = json.loads((candidates_dir / "shapes.json").read_text())
        self.index = {e["shape"]: i for i, e in enumerate(listed)}
        self.valid: dict[str, list[ADMG]] = {}
        self.oracle = _Oracle()

    def valid_graphs(self, text: str) -> list[ADMG]:
        if text not in self.valid:
            path = self.dir / f"table_{self.index[text]:02d}.json"
            data = json.loads(path.read_text())
            self.valid[text] = sorted(
                (
                    ADMG.from_key(data["nodes"], key)
                    for key, e in data["table"].items()
                    if e["valid"]
                ),
                key=lambda g: (-g.edges(), g.key()),
            )
        return self.valid[text]


def _separator(
    dag: Dag, library_formula: Expr, witness: tuple[int, ...], admg: ADMG
) -> dict[str, Any]:
    return {
        "library_formula": render(library_formula),
        "admg": admg.key(),
        "edges": [list(e) for e in dag.edges],
        "witness": list(witness),
    }


def _against(
    formula: Expr,
    library_formula: Expr,
    member: dict[str, Any],
    graphs: list[ADMG],
    nodes: list[str],
    oracle: _Oracle,
    tables: _Tables,
) -> tuple[str, dict[str, Any] | None]:
    """Separate one library formula from F.

    Returns ``("separated", separator)`` with a 10-node DAG and an exact
    witness; ``("contains", None)`` when ``F'`` is valid on every ADMG over
    ``W`` where ``F`` is (only decided when ``F'`` uses variables of ``W``
    only); otherwise ``("undecided", None)``, including when ``F'`` fails
    on an ADMG but not on its realization with binary variables.
    """
    binding = member["binding"]
    inverse = {v: r for r, v in binding.items()}
    inside = (
        library_formula.free_variables() | library_formula.bound_variables()
    ) <= {"T", "Y", *binding.values()}
    roles = rename(library_formula, inverse) if inside else None
    candidates = 0
    for admg in graphs:
        if roles is not None and tables.oracle.check(admg, roles).valid:
            continue
        candidates += 1
        dag = realize(admg, binding, nodes)
        witness = oracle.refute(dag, library_formula)
        if witness is None:
            continue
        if not oracle.check(dag, formula).valid:
            raise RuntimeError(f"{render(formula)} invalid on {admg.key()}.")
        return "separated", _separator(dag, library_formula, witness, admg)
    if roles is not None and candidates == 0:
        return "contains", None
    return "undecided", None


def separate(
    index: int,
    out: Path,
    candidates_dir: Path,
    seconds: float = SEPARATION_SECONDS,
    limit: int | None = None,
) -> None:
    """Decide non-triviality of every class of one graph.

    The pool for a class is the library on ``G0`` and on realizations of
    the maximal ADMGs where F is valid, one formula per functional class
    (compared on the complete DAG). A library formula functionally
    equivalent to F contains its validity domain.
    A library formula that uses only ``T``, ``Y`` and the class's summed
    variables is compared exactly on every ADMG over them; any other is
    searched for on realizations of the ADMGs where F is valid.
    """
    del seconds  # The exact comparison needs no time budget.
    kind = KINDS[index]
    data = json.loads((candidates_dir / f"candidates_{kind}.json").read_text())
    dag0 = graph(kind)
    nodes = list(dag0.nodes)
    fingerprint = _Fingerprints()
    base = library_terms(dag0, "T", "Y")
    tables = _Tables(candidates_dir)
    results = []
    for number, record in enumerate(data["classes"][:limit]):
        start = time.perf_counter()
        oracle = _Oracle()  # Realizations differ between bindings.
        seen: set[Dag] = set()
        member = record["members"][0]
        formula = Term.from_json(member["term"]).expr()
        graphs = tables.valid_graphs(member["shape"])
        extra: list[Expr] = []
        for g in _maximal(graphs):
            dag = realize(g, member["binding"], nodes)
            if dag not in seen:
                seen.add(dag)
                extra += library_terms(dag, "T", "Y")
        pool = fingerprint.pool(base + extra)
        separators = []
        contains = []
        undecided = []
        own = fingerprint(formula)
        for library_formula in pool:
            if fingerprint(library_formula) == own:
                contains.append(render(library_formula))
                continue
            status, found = _against(
                formula, library_formula, member, graphs, nodes, oracle, tables
            )
            if status == "separated":
                separators.append(found)
            elif status == "contains":
                contains.append(render(library_formula))
            else:
                undecided.append(render(library_formula))
        if contains:
            verdict = "trivial"
        elif undecided:
            verdict = "undecided"
        else:
            verdict = "non-trivial"
        results.append(
            {
                "class": number,
                "formula": member["formula"],
                "shape": member["shape"],
                "binding": member["binding"],
                "status": verdict,
                "pool": len(pool),
                "separators": separators,
                "contained_in": contains,
                "undecided": undecided,
                "seconds": time.perf_counter() - start,
            }
        )
        print(
            kind,
            number,
            verdict,
            "pool",
            len(pool),
            "separated",
            len(separators),
            "contains",
            len(contains),
            "undecided",
            len(undecided),
            f"{time.perf_counter() - start:.0f}s",
            flush=True,
        )
        (out / f"separation_{kind}.json").write_text(
            json.dumps({"kind": kind, "classes": results}, indent=2) + "\n"
        )


def criterion(index: int, out: Path, tables_dir: Path) -> None:
    """Compare the route criterion with the truth table of shape ``index``
    on every ADMG."""
    data = json.loads((tables_dir / f"table_{index:02d}.json").read_text())
    term = Term.from_json(data["term"])
    nodes = data["nodes"]
    start = time.perf_counter()
    counts = {"graphs": 0, "valid": 0, "route": 0}
    false_positive = []
    false_negative = []
    for key, entry in data["table"].items():
        found = route(term, ADMG.from_key(nodes, key)) is not None
        counts["graphs"] += 1
        counts["valid"] += entry["valid"]
        counts["route"] += found
        if found and not entry["valid"]:
            false_positive.append(key)
        if entry["valid"] and not found:
            false_negative.append(key)
    result = {
        "shape": data["shape"],
        **counts,
        "false_positive": false_positive,
        "false_negative": false_negative,
        "seconds": time.perf_counter() - start,
    }
    print(
        index,
        data["shape"],
        counts,
        "false+",
        len(false_positive),
        "false-",
        len(false_negative),
        flush=True,
    )
    (out / f"criterion_{index:02d}.json").write_text(
        json.dumps(result, indent=2) + "\n"
    )


def main() -> None:
    parser = argparse.ArgumentParser(prog="linear_id_nontrivial")
    sub = parser.add_subparsers(dest="command", required=True)
    step = sub.add_parser("candidates")
    step.add_argument("--task", type=int, required=True)
    step.add_argument("--out", type=Path, required=True)
    step.add_argument("--kind", default=None)
    step.add_argument(
        "--library",
        type=Path,
        default=None,
        help="directory of discovered procedures to add to the library",
    )
    step = sub.add_parser("exhaustive")
    step.add_argument("--shard", type=int, required=True)
    step.add_argument("--shards", type=int, required=True)
    step.add_argument("--nodes", nargs="+", default=["A", "B", "T", "Y"])
    step.add_argument("--states", type=int, default=2)
    step.add_argument("--grammar", nargs="+", choices=GRAMMARS, default=["g0"])
    step.add_argument("--first", type=int, default=0)
    step.add_argument("--last", type=int, default=None)
    step.add_argument("--out", type=Path, required=True)
    step.add_argument(
        "--library",
        type=Path,
        default=None,
        help="directory of discovered procedures to add to the library",
    )
    step = sub.add_parser("shapes")
    step.add_argument("--out", type=Path, required=True)
    step.add_argument("--kinds", nargs="+", default=list(KINDS))
    step.add_argument(
        "--candidates",
        type=Path,
        default=None,
        help="directory of candidates_<kind>.json (default: --out)",
    )
    step.add_argument(
        "--base",
        type=Path,
        default=None,
        help="directory whose shapes.json indices and tables are kept",
    )
    step = sub.add_parser("table")
    step.add_argument("--task", type=int, required=True)
    step.add_argument("--out", type=Path, required=True)
    step = sub.add_parser("separate")
    step.add_argument("--task", type=int, required=True)
    step.add_argument("--out", type=Path, required=True)
    step.add_argument("--candidates", type=Path, required=True)
    step.add_argument("--seconds", type=float, default=SEPARATION_SECONDS)
    step.add_argument("--limit", type=int, default=None)
    step = sub.add_parser("criterion")
    step.add_argument("--task", type=int, required=True)
    step.add_argument("--out", type=Path, required=True)
    step.add_argument("--tables", type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    if args.command in ("candidates", "exhaustive"):
        with using_library(args.library, bundled=False):
            if args.command == "candidates":
                candidates(args.task, args.out, args.kind)
            else:
                exhaustive(
                    args.shard,
                    args.shards,
                    args.out,
                    args.nodes,
                    args.states,
                    tuple(args.grammar),
                    args.first,
                    args.last,
                )
    elif args.command == "shapes":
        shapes(args.out, tuple(args.kinds), args.candidates, args.base)
    elif args.command == "table":
        table(args.task, args.out)
    elif args.command == "separate":
        separate(
            args.task, args.out, args.candidates, args.seconds, args.limit
        )
    elif args.command == "criterion":
        criterion(args.task, args.out, args.tables)


if __name__ == "__main__":
    main()
