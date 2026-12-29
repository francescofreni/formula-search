"""How far a formula is from the true effect when the assumed graph is wrong.

For an assumed graph, the analyst makes one mistake: a hidden common cause is
overlooked, a direct effect is overlooked, or two variables are put in the
wrong time order. The *true graph* is the assumed graph with that mistake
corrected. Random models of the true graph give the observed distribution
and the true effect, both exactly, and every formula that is valid on the
assumed graph is applied to the observed distribution. Its error is the
absolute distance to ``P(Y=1 | do(T=1)) - P(Y=1 | do(T=0))``.

The score of a formula is its mean error divided by the mean error of the
formulas that the existing procedures return for the same assumed graphs, on
the same cases, with equal weight on the three mistakes. Below 1 is better.

The assumed graphs are those of a recorded ``exhaustive`` run on which
``P(y | t)`` is not valid.

Usage, from ``code/``::

    python -m experiments.linear_id_nontrivial.formula_robustness \\
        --run DIR --library DIR --out DIR
"""

from __future__ import annotations

import argparse
import itertools
import json
import os
from collections import defaultdict
from collections.abc import Iterable, Mapping, Sequence
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import numpy as np
from id_formulas.expressions import Expr, from_dict, rename, render

from discovery.loop.criterion_lang import ancestors, d_separated, holds
from experiments.linear_id_nontrivial.__main__ import _fingerprint
from experiments.linear_id_nontrivial.filtered_gap import unconfounded
from experiments.linear_id_nontrivial.main_test import (
    Print,
    _read,
    complete_model,
)
from experiments.linear_id_nontrivial.misspecification import (
    SWAP,
    _returned,
    _set_graphs,
    _valid_on,
    classical,
    graph,
)
from experiments.linear_id_nontrivial.positivity import NODES, evaluate
from experiments.linear_id_nontrivial.terms import formula
from linear_id.admg import ADMG

Edge = tuple[str, str]
Parents = dict[str, frozenset[str]]

MISTAKES = ("hidden cause", "direct effect", "time order")
SITUATIONS = ("not tested", "missed")
# The largest effect of one variable on another, in log-odds.
STRENGTHS = {"weak": 0.75, "medium": 1.5, "strong": 3.0}
SEEDS = (0, 1)
DRAWS = 25
OBSERVATIONS = 1000
# The noncentrality at which a chi-square test at level 0.05 has power 0.8,
# by degrees of freedom.
DETECTED = {1: 7.849, 2: 9.635, 4: 11.935}
RESAMPLES = 1000


# --- Graphs and mistakes ---------------------------------------------------


def parents(directed: Iterable[Edge], bidirected: Iterable[Edge]) -> Parents:
    """The DAG with one hidden node for every bidirected edge."""
    out: dict[str, set[str]] = {v: set() for v in NODES}
    for a, b in directed:
        out[b].add(a)
    for a, b in bidirected:
        hidden = f"U{a}{b}"
        out[hidden] = set()
        out[a].add(hidden)
        out[b].add(hidden)
    return {v: frozenset(ps) for v, ps in out.items()}


def _possible(directed: Iterable[Edge]) -> bool:
    """Acyclic, and the outcome does not cause the treatment."""
    pa = parents(directed, ())
    return not any(
        v in ancestors(pa, pa[v]) for v in NODES
    ) and "Y" not in ancestors(pa, ["T"])


def true_graphs(g: ADMG) -> list[tuple[int, Parents]]:
    """The graphs that are true when ``g`` is assumed by one mistake, with
    the index of the mistake. The order of ``T`` and ``Y`` is known."""
    out = []
    for e in itertools.combinations(sorted(NODES), 2):
        if e not in g.bidirected:
            out.append((0, parents(g.directed, g.bidirected | {e})))
    for a, b in itertools.permutations(NODES, 2):
        if (a, b) not in g.directed and (b, a) not in g.directed:
            directed = g.directed | {(a, b)}
            if _possible(directed):
                out.append((1, parents(directed, g.bidirected)))
    for a, b in sorted(g.directed):
        directed = g.directed - {(a, b)} | {(b, a)}
        if {a, b} != {"T", "Y"} and _possible(directed):
            out.append((2, parents(directed, g.bidirected)))
    return out


def independences(pa: Parents) -> list[tuple[str, str, frozenset[str]]]:
    """The independences between two observed variables that hold."""
    out = []
    for u, v in itertools.combinations(NODES, 2):
        rest = [w for w in NODES if w not in (u, v)]
        for k in range(len(rest) + 1):
            for s in itertools.combinations(rest, k):
                if d_separated(pa, [u], [v], s):
                    out.append((u, v, frozenset(s)))
    return out


# --- Models ----------------------------------------------------------------


def models(
    pa: Parents, strength: float, draws: int, rng: np.random.Generator
) -> tuple[np.ndarray, np.ndarray]:
    """Random binary models: the observed distributions, with the axes
    ``(draw, *NODES)``, and the effects of ``T`` on ``Y``."""
    names = sorted(pa)
    column = {v: i for i, v in enumerate(names)}
    states = np.array(list(itertools.product((0, 1), repeat=len(names))))
    joint = np.ones((draws, len(states)))
    done = np.ones((draws, len(states)))
    for v in names:
        if v not in NODES:
            joint, done = joint * 0.5, done * 0.5
            continue
        odds = rng.uniform(-1, 1, (draws, 1)) * np.ones(len(states))
        for p in sorted(pa[v]):
            size = rng.uniform(0, strength, (draws, 1))
            sign = rng.choice((-1, 1), (draws, 1))
            odds = odds + size * sign * (2 * states[:, column[p]] - 1)
        one = 1 / (1 + np.exp(-odds))
        factor = np.where(states[:, column[v]] == 1, one, 1 - one)
        joint = joint * factor
        if v != "T":
            done = done * factor
    cell = np.zeros(len(states), dtype=int)
    for v in NODES:
        cell = 2 * cell + states[:, column[v]]
    shape = (draws, 2, 2, 2, 2)
    law, cut = (
        np.stack([p[:, cell == c].sum(1) for c in range(16)], 1).reshape(shape)
        for p in (joint, done)
    )
    y = cut.sum(axis=(3, 4))[:, :, 1]
    return law, y[:, 1] - y[:, 0]


def contrast(expr: Expr, law: np.ndarray) -> np.ndarray:
    """The effect that a formula gives on every distribution."""
    value = np.broadcast_to(evaluate(expr, law)[0], (len(law), 2, 2, 1, 1))
    return np.asarray(value[:, 1, 1, 0, 0] - value[:, 0, 1, 0, 0])


def _entropy(law: np.ndarray, names: frozenset[str]) -> np.ndarray:
    axes = tuple(i + 1 for i, v in enumerate(NODES) if v not in names)
    p = law.sum(axis=axes).reshape(len(law), -1)
    return np.asarray(-(p * np.log(p)).sum(1))


def detected(
    law: np.ndarray, claims: Iterable[tuple[str, str, frozenset[str]]]
) -> np.ndarray:
    """Whether a test of one of the claimed independences would find it
    violated, with power 0.8 or more."""
    found = np.zeros(len(law), dtype=bool)
    for u, v, s in claims:
        information = (
            _entropy(law, s | {u})
            + _entropy(law, s | {v})
            - _entropy(law, s | {u, v})
            - (_entropy(law, s) if s else 0.0)
        )
        found |= 2 * OBSERVATIONS * information >= DETECTED[2 ** len(s)]
    return found


# --- Formulas --------------------------------------------------------------


@dataclass
class Formula:
    term: dict[str, Any]
    group: Print  # the same for a formula and its A/B swap
    valid: frozenset[int]
    returned: frozenset[int] = frozenset()  # by the existing procedures
    shapes: set[str] = field(default_factory=set)
    label: str = ""

    def __post_init__(self) -> None:
        self.expr = from_dict(self.term)


_GRAPHS: dict[int, ADMG] = {}
_FORMULAS: list[Formula] = []


def _start(graphs: dict[int, ADMG], formulas: list[Formula]) -> None:
    _GRAPHS.update(graphs)
    _FORMULAS[:] = formulas
    _set_graphs(graphs)


def _discovered(
    path: Path,
) -> list[tuple[str, dict[str, Any], frozenset[int]]]:
    """A new formula and its A/B swap, with the graphs that satisfy the
    proved condition."""
    record = json.loads(path.read_text())
    number = path.stem[-2:]
    out = []
    for a, b in (("A", "B"), ("B", "A")):
        roles = {"t": "T", "y": "Y", "a": a, "b": b}
        expr = formula(record["term"])
        if a == "B":
            expr = rename(expr, SWAP)
        valid = frozenset(
            i
            for i, g in _GRAPHS.items()
            if holds(
                record["criterion"], parents(g.directed, g.bidirected), roles
            )
        )
        out.append((number, expr.to_dict(), valid))
    return out


def _named() -> dict[str, list[Expr]]:
    names = ("P(y|t)", "A", "B", "{A, B}")
    old = classical()
    out = {
        f"back-door on {n}": [e]
        for n, e in zip(names[1:], old["back-door"][1:], strict=True)
    }
    out |= {
        f"front-door on {n}": [e]
        for n, e in zip(names[1:], old["front-door"], strict=True)
    }
    return out


def load(
    records: Mapping[int, dict[str, Any]],
    graphs: dict[int, ADMG],
    library: Path,
) -> list[Formula]:
    """Every formula of the existing and of the new procedures. The proved
    condition of a new formula must agree with the exact validity test
    wherever an existing procedure returns the same formula."""
    model = complete_model()
    paths = sorted(library.glob("discovered_*.json"))
    returned: dict[Print, set[int]] = defaultdict(set)
    terms: dict[Print, dict[str, Any]] = {}
    with ProcessPoolExecutor(
        os.cpu_count(), initializer=_start, initargs=(graphs, [])
    ) as pool:
        fresh = [x for xs in pool.map(_discovered, paths) for x in xs]
        for i, old, _ in pool.map(_returned, records.values(), chunksize=20):
            for p, d in old.items():
                returned[p].add(i)
                terms.setdefault(p, d)
        valid = list(pool.map(_valid_on, terms.values()))

    def group(p: Print, term: dict[str, Any]) -> Print:
        swapped = _fingerprint(model, rename(from_dict(term), SWAP))
        return min(p, swapped)

    out = {
        p: Formula(d, group(p, d), frozenset(v), frozenset(returned[p]))
        for (p, d), v in zip(terms.items(), valid, strict=True)
    }
    for number, term, where in fresh:
        p = _fingerprint(model, from_dict(term))
        if p not in out:
            out[p] = Formula(term, group(p, term), where)
        if out[p].valid != where:
            raise RuntimeError(f"{number}: the condition is not exact.")
        out[p].shapes.add(number)
    for name, exprs in _named().items():
        for e in exprs:
            p = _fingerprint(model, e)
            if p in out:
                out[p].label = name
    return list(out.values())


# --- Errors ----------------------------------------------------------------


@dataclass
class Errors:
    """Summed errors on one assumed graph, by mistake and situation."""

    graph: int
    cases: np.ndarray  # (mistake, situation)
    errors: dict[int, np.ndarray]  # formula -> (mistake, situation)
    spread: np.ndarray  # largest minus smallest error, (mistake, situation)
    testable: bool
    widest: float  # the largest spread of any case


def errors(task: tuple[int, float, int]) -> Errors:
    i, strength, seed = task
    rng = np.random.default_rng((i, round(100 * strength), seed))
    assumed = parents(_GRAPHS[i].directed, _GRAPHS[i].bidirected)
    claims = independences(assumed)
    here = [k for k, f in enumerate(_FORMULAS) if i in f.valid]
    # Without a mistake every formula is exact.
    law, effect = models(assumed, strength, 4, rng)
    for k in here:
        off = np.abs(contrast(_FORMULAS[k].expr, law) - effect).max()
        if off > 1e-9:
            raise RuntimeError(f"graph {i}: {_FORMULAS[k].term} is wrong.")
    true = true_graphs(_GRAPHS[i])
    drawn = [models(pa, strength, DRAWS, rng) for _, pa in true]
    law = np.concatenate([x[0] for x in drawn])
    effect = np.concatenate([x[1] for x in drawn])
    kind = np.repeat([m for m, _ in true], DRAWS)
    error = np.array(
        [np.abs(contrast(_FORMULAS[k].expr, law) - effect) for k in here]
    )
    missed = ~detected(law, claims)
    width = np.ptp(error, axis=0)
    masks = np.array(
        [[kind == m, (kind == m) & missed] for m in range(len(MISTAKES))],
        dtype=float,
    )
    return Errors(
        graph=i,
        cases=masks.sum(-1),
        errors=dict(
            zip(here, np.einsum("fc,msc->fms", error, masks), strict=True)
        ),
        spread=masks @ width,
        testable=bool(claims),
        widest=float(width.max()),
    )


# --- Scores ----------------------------------------------------------------


def _mean(total: np.ndarray, cases: np.ndarray) -> np.ndarray:
    """Mean error by mistake; not a number where there are no cases."""
    with np.errstate(invalid="ignore", divide="ignore"):
        return np.asarray(total / cases)


def ratio(
    total: np.ndarray, base: np.ndarray, cases: np.ndarray
) -> np.ndarray:
    """Mean error over the mistakes, relative to a baseline. The mistake is
    the last axis, and mistakes without cases are left out."""
    top = np.nansum(_mean(total, cases), axis=-1)
    low = np.nansum(_mean(base, cases), axis=-1)
    with np.errstate(invalid="ignore", divide="ignore"):
        return np.asarray(top / low)


def _baselines(e: Errors, formulas: Sequence[Formula]) -> tuple[Any, Any]:
    """The average error of the formulas that the existing procedures
    return, and the error of the best single one."""
    old = [x for k, x in e.errors.items() if e.graph in formulas[k].returned]
    best = min(
        old, key=lambda x: float(np.nansum(_mean(x[:, 0], e.cases[:, 0])))
    )
    return np.mean(old, axis=0), best


def scores(
    found: Sequence[Errors],
    formulas: Sequence[Formula],
    orbit: Mapping[int, int],
    rng: np.random.Generator,
) -> dict[Print, dict[str, Any]]:
    """The scores of every formula, with an interval from resampling the
    assumed graphs. Graphs that differ by swapping A and B go together."""
    rows: dict[Print, dict[int, np.ndarray]] = defaultdict(dict)
    for e in found:
        average, best = _baselines(e, formulas)
        for k, x in e.errors.items():
            entry = np.stack([e.cases, x, average, best])
            by_orbit = rows[formulas[k].group]
            o = orbit[e.graph]
            by_orbit[o] = by_orbit.get(o, 0) + entry
    out = {}
    for group, by_orbit in rows.items():
        # (orbit, quantity, mistake, situation)
        data = np.stack(list(by_orbit.values()))
        n, x, average, best = data.sum(0)
        weight = rng.multinomial(
            len(data), np.full(len(data), 1 / len(data)), RESAMPLES
        )
        again = np.einsum("ro,oqm->rqm", weight, data[..., 0])
        low, high = np.nanquantile(
            ratio(again[:, 1], again[:, 2], again[:, 0]), (0.025, 0.975)
        )
        out[group] = {
            "score": float(ratio(x[:, 0], average[:, 0], n[:, 0])),
            "interval": [float(low), float(high)],
            "by_mistake": {
                m: float(x[j, 0] / average[j, 0]) if n[j, 0] else None
                for j, m in enumerate(MISTAKES)
            },
            "missed": float(ratio(x[:, 1], average[:, 1], n[:, 1])),
            "against_best": float(ratio(x[:, 0], best[:, 0], n[:, 0])),
            "error": float(np.nanmean(_mean(x[:, 0], n[:, 0]))),
            "cases": int(n[:, 0].sum()),
        }
    return out


def pooled(
    found: Iterable[Errors],
) -> dict[int, tuple[np.ndarray, dict[int, np.ndarray]]]:
    """The cases and the summed errors on every graph, by mistake, when the
    graph is not tested."""
    out: dict[int, tuple[np.ndarray, dict[int, np.ndarray]]] = {}
    for e in found:
        cases, total = out.get(e.graph, (np.zeros(len(MISTAKES)), {}))
        out[e.graph] = (
            cases + e.cases[:, 0],
            {k: total.get(k, 0) + x[:, 0] for k, x in e.errors.items()},
        )
    return out


def head_to_head(
    k: int,
    formulas: Sequence[Formula],
    pool: Mapping[int, tuple[np.ndarray, dict[int, np.ndarray]]],
) -> dict[str, dict[str, Any]]:
    """The mean error of a formula relative to that of every back-door and
    front-door formula, on the graphs where both are valid."""
    out = {}
    for j, f in enumerate(formulas):
        both = sorted(formulas[k].valid & f.valid)
        if f.label and j != k and both:
            cases, own, other = (
                np.sum(x, axis=0)
                for x in zip(
                    *(
                        (pool[i][0], pool[i][1][k], pool[i][1][j])
                        for i in both
                    ),
                    strict=True,
                )
            )
            out[f.label] = {
                "ratio": float(ratio(own, other, cases)),
                "graphs": len(both),
            }
    return dict(sorted(out.items()))


def wins(
    formulas: Sequence[Formula],
    pool: Mapping[int, tuple[np.ndarray, dict[int, np.ndarray]]],
    margin: float = 0.02,
) -> dict[int, list[str]]:
    """The graphs on which a new formula has a smaller error, by more than
    the margin, than every formula that an existing procedure returns."""
    out = {}
    for i, (cases, total) in pool.items():
        size = {k: float(np.nansum(_mean(x, cases))) for k, x in total.items()}
        best = min(v for k, v in size.items() if i in formulas[k].returned)
        better = [
            n
            for k, v in size.items()
            if v < (1 - margin) * best
            for n in formulas[k].shapes
        ]
        if better:
            out[i] = sorted(better)
    return out


def _ranks(values: Sequence[float]) -> np.ndarray:
    return np.argsort(np.argsort(values)).astype(float)


def agreement(
    a: Mapping[Print, dict[str, Any]],
    b: Mapping[Print, dict[str, Any]],
    groups: Sequence[Print],
) -> float:
    """The rank correlation of two sets of scores."""
    x, y = (_ranks([s[g]["score"] for g in groups]) for s in (a, b))
    return float(np.corrcoef(x, y)[0, 1])


def orbits(graphs: Mapping[int, ADMG]) -> dict[int, int]:
    """The smallest index among a graph and its A/B swap."""

    def key(g: ADMG, names: Mapping[str, str]) -> Any:
        return (
            frozenset(
                (names.get(a, a), names.get(b, b)) for a, b in g.directed
            ),
            frozenset(
                frozenset((names.get(a, a), names.get(b, b)))
                for a, b in g.bidirected
            ),
        )

    index = {key(g, {}): i for i, g in graphs.items()}
    return {i: min(i, index[key(g, SWAP)]) for i, g in graphs.items()}


def analyse(run: Path, library: Path) -> dict[str, Any]:
    records = {
        i: r
        for i, r in _read(run / "lonly").items()
        if not unconfounded(graph(r))
    }
    graphs = {i: graph(r) for i, r in records.items()}
    formulas = load(records, graphs, library)
    runs = list(itertools.product(STRENGTHS, SEEDS))
    tasks = [(i, STRENGTHS[s], seed) for s, seed in runs for i in graphs]
    with ProcessPoolExecutor(
        os.cpu_count(), initializer=_start, initargs=(graphs, formulas)
    ) as pool:
        flat = list(pool.map(errors, tasks, chunksize=20))
    size = len(graphs)
    found = {r: flat[k * size : (k + 1) * size] for k, r in enumerate(runs)}
    orbit = orbits(graphs)
    rng = np.random.default_rng(0)
    by_strength = {
        s: scores(
            [e for seed in SEEDS for e in found[s, seed]], formulas, orbit, rng
        )
        for s in STRENGTHS
    }
    by_seed = [
        scores(found["medium", seed], formulas, orbit, rng) for seed in SEEDS
    ]
    main_scores = by_strength["medium"]
    shapes: dict[Print, set[str]] = defaultdict(set)
    members: dict[Print, list[Formula]] = defaultdict(list)
    for f in formulas:
        shapes[f.group] |= f.shapes
        members[f.group].append(f)
    medium = [e for seed in SEEDS for e in found["medium", seed]]
    pool_medium = pooled(medium)
    position = {id(f): k for k, f in enumerate(formulas)}
    rows = []
    for g, s in main_scores.items():
        first = min(members[g], key=lambda f: (not f.label, f.label))
        rows.append(
            {
                "shapes": sorted(shapes[g]),
                "existing": any(f.returned for f in members[g]),
                "label": first.label,
                "formula": render(first.expr),
                "valid_graphs": len(first.valid),
                **s,
                "head_to_head": head_to_head(
                    position[id(first)], formulas, pool_medium
                ),
                "weak": by_strength["weak"][g]["score"],
                "strong": by_strength["strong"][g]["score"],
            }
        )
    rows.sort(key=lambda r: r["score"])
    new = [g for g in main_scores if shapes[g]]
    cases = sum(e.cases for e in medium)
    spread = sum(e.spread for e in medium)
    average = sum(_baselines(e, formulas)[0] for e in medium)
    ranked = {n for r in rows for n in r["shapes"]}
    numbers = {p.stem[-2:] for p in library.glob("discovered_*.json")}
    return {
        "graphs": size,
        "cases": int(np.sum(np.asarray(cases)[:, 0])),
        "missed_share": float(
            np.sum(np.asarray(cases)[:, 1]) / np.sum(np.asarray(cases)[:, 0])
        ),
        "situations": {
            name: {
                "library_error": float(
                    np.mean(
                        _mean(np.asarray(average), np.asarray(cases))[:, j]
                    )
                ),
                "spread": float(
                    np.mean(_mean(np.asarray(spread), np.asarray(cases))[:, j])
                ),
            }
            for j, name in enumerate(SITUATIONS)
        },
        "untestable_graphs": {
            "graphs": len({e.graph for e in flat if not e.testable}),
            "spread_over_1e-9": sorted(
                {
                    graphs[e.graph].key()
                    for e in flat
                    if not e.testable and e.widest > 1e-9
                }
            ),
        },
        "rank_agreement": {
            "seeds": agreement(by_seed[0], by_seed[1], new),
            "weak": agreement(main_scores, by_strength["weak"], new),
            "strong": agreement(main_scores, by_strength["strong"], new),
        },
        "new_beats_all_returned": {
            graphs[i].key(): n for i, n in wins(formulas, pool_medium).items()
        },
        "unranked": sorted(numbers - ranked),
        "formulas": rows,
    }


# --- Report ----------------------------------------------------------------


def _number(value: float | None) -> str:
    return "–" if value is None else f"{value:.2f}"


def markdown(data: Mapping[str, Any]) -> str:
    lines = [
        "# Error of each formula under realistic graph mistakes",
        "",
        "Score: mean error of the formula divided by the mean error of the "
        "formulas that the existing procedures return for the same assumed "
        "graphs, on the same cases. Below 1 is better than their average. "
        "The three mistakes have equal weight.",
        "",
        "The average includes weak formulas, so a score below 1 does not mean "
        "better than back-door adjustment. *Against best* compares with the "
        "best formula that the existing procedures return on each graph, "
        "and the last column with back-door and front-door adjustment on "
        "the graphs where both are valid. Intervals resample the assumed "
        "graphs and mean little for formulas valid on a few graphs.",
        "",
        f"{data['graphs']:,} assumed graphs on which P(y|t) is not valid, "
        f"{data['cases']:,} cases, medium effect strength. Unranked, because "
        "they are valid on none of these graphs: "
        f"{', '.join(data['unranked'])}.",
        "",
        "| Rank | No. | Origin | Formula | Score | 95% interval | "
        + " | ".join(m.capitalize() for m in MISTAKES)
        + " | Missed by testing | Against best | Error | Valid graphs "
        "| Weak | Strong | Against back-door and front-door (shared graphs) |",
        "|" + "---|" * 16,
    ]
    for k, r in enumerate(data["formulas"], 1):
        origin = "new" if r["shapes"] else "library"
        if r["shapes"] and r["existing"]:
            origin = "both"
        text = r["formula"].replace("|", "∣")
        if r["label"]:
            text = f"{r['label']}: {text}"
        low, high = r["interval"]
        cells = [
            str(k),
            ", ".join(r["shapes"]) or "–",
            origin,
            text,
            _number(r["score"]),
            f"{low:.2f}–{high:.2f}",
            *(_number(r["by_mistake"][m]) for m in MISTAKES),
            _number(r["missed"]),
            _number(r["against_best"]),
            f"{100 * r['error']:.1f}",
            str(r["valid_graphs"]),
            _number(r["weak"]),
            _number(r["strong"]),
            "; ".join(
                f"{name}: {x['ratio']:.2f} ({x['graphs']})"
                for name, x in r["head_to_head"].items()
            )
            or "–",
        ]
        lines.append("| " + " | ".join(cells) + " |")
    return "\n".join(lines) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(prog="formula_robustness")
    parser.add_argument("--run", type=Path, required=True)
    parser.add_argument("--library", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    data = analyse(args.run, args.library)
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "robustness.json").write_text(
        json.dumps(data, indent=1, ensure_ascii=False) + "\n"
    )
    (args.out / "robustness.md").write_text(markdown(data))
    for key, value in data.items():
        if key != "formulas":
            print(key, json.dumps(value, ensure_ascii=False))


if __name__ == "__main__":
    main()
