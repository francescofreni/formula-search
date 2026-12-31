"""Rescore saved paper runs against the current library without model calls."""

import argparse
import csv
import json
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from dataclasses import replace
from functools import partial
from pathlib import Path
from typing import Any

import numpy as np

from distance_metric import DistanceConfig
from distance_metric.estimator import estimate_profiles
from experiments._runner.storage import read_json, write_json
from experiments.established_papers import DISTANCE_COLUMNS
from formula_search.baselines.library import load_library
from formula_search.pipeline import Problem, score_runs


def _profiles(
    config: DistanceConfig, *, workers: int, path: Path
) -> dict[str, np.ndarray]:
    # Every batch samples the same chains from config.seed.
    batches = max(1, len(config.formulas) // 64)
    configs = [
        replace(config, formulas=config.formulas[i::batches])
        for i in range(batches)
    ]
    profiles = {}
    with ProcessPoolExecutor(max_workers=min(workers, batches)) as pool:
        with path.open("x") as stream:
            for i, batch in enumerate(pool.map(estimate_profiles, configs), 1):
                for formula, lengths in batch.items():
                    print(json.dumps([formula, lengths.tolist()]), file=stream)
                stream.flush()
                profiles.update(batch)
                print(f"{path.stem} batch {i}/{batches}", flush=True)
    return profiles


def _outside(
    scores: dict[str, Any], ids: set[str] | None = None
) -> int | None:
    """Count distinct sampled profiles with positive nearest distance."""
    if scores.get("library_status") != "ok":
        return None
    outside = {
        row["formula"]
        for row in scores["library_distances"]
        if (
            row["nearest_distance"] > 0
            if ids is None
            else all(row["distances"][i] > 0 for i in ids)
        )
    }
    for pair in scores["pairwise_distances"]:
        a, b = pair["formula_a"], pair["formula_b"]
        if a != b and a in outside and pair["distance"] == 0:
            outside.discard(b)
    return len(outside)


def rescore(paths: list[Path], out: Path, workers: int) -> None:
    if len({f"{p.parent.name}-{p.name}" for p in paths}) != len(paths):
        raise ValueError("Rescored filenames must be unique")
    groups = defaultdict(list)
    for path in paths:
        data = read_json(path)
        problem = Problem.parse(**data["config"]["problem"])
        groups[path.stem, problem].append((path, data))
    if len({case for case, _ in groups}) != len(groups):
        raise ValueError("Each case name must refer to one graph and query")

    out.mkdir(parents=True, exist_ok=False)
    with (out / "summary.csv").open("w", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(
            [
                "case",
                "run",
                "prompt",
                "verified",
                "library_status",
                "saved_library",
                "built_in_library",
                "expanded_library",
                "saved_outside_profiles",
                "built_in_outside_profiles",
                "expanded_outside_profiles",
                *DISTANCE_COLUMNS,
            ]
        )
        for (case, problem), inputs in groups.items():
            runs = [data["verified_formulas"] for _, data in inputs]
            print(f"{case}: scoring {len(runs)} runs", flush=True)
            estimate = partial(
                _profiles, workers=workers, path=out / f"{case}.jsonl"
            )
            results = score_runs(
                problem.graph,
                problem.query,
                runs,
                library=load_library(
                    problem.graph, problem.query, expanded=True
                ),
                estimate=estimate,
            )
            for (path, data), scores in zip(inputs, results, strict=True):
                available = scores["library_status"] == "ok"
                # Agent CLIs put the same score fields at the top level.
                old = data.get("distances") or {
                    key: data.pop(key) for key in scores if key in data
                }
                built_in = {
                    r["formula_id"]
                    for r in scores["library_formulas"]
                    if any(
                        not p.startswith("discovered_")
                        for p in r["procedures"]
                    )
                }
                data["config"]["library"] = None
                data["distances"] = {
                    **scores,
                    "library_scope": "built_in_and_bundled",
                }
                write_json(out / f"{path.parent.name}-{path.name}", data)
                writer.writerow(
                    [
                        case,
                        path.parent.name,
                        data["config"].get("prompt", ""),
                        len(data["verified_formulas"]),
                        scores["library_status"],
                        (
                            len(old["library_formulas"])
                            if old.get("library_status") == "ok"
                            else None
                        ),
                        len(built_in) if available else None,
                        len(scores["library_formulas"]) if available else None,
                        _outside(old),
                        _outside(scores, built_in),
                        _outside(scores),
                        *(scores[key] for key in DISTANCE_COLUMNS),
                    ]
                )
                stream.flush()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", type=Path, nargs="+")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()
    rescore(args.paths, args.out, args.workers)
