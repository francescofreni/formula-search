"""Build reproducible graph prompts with ID baselines and a held-out split."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

from formula_search.baselines.id import identify
from formula_search.evaluator import Task
from formula_search.suite import CURATED

TRAIN = [
    Task("A -> B; B -> X; A -> Y; X -> Y", "X", "Y"),
    Task("T -> M; M -> Y", "T", "Y"),
    CURATED["two adjustment sets"],
]
HELD_OUT = [CURATED["napkin"], CURATED["collider and mediator"]]


def row(
    task: Task,
    mode: str,
    seed: int = 0,
    epsilon: float = 0.15,
    delta: float = 0.1,
    max_cost: int = 2,
) -> dict[str, Any]:
    baseline = identify(*task)
    if baseline is None:
        raise ValueError(f"Unidentifiable target: {task}")
    instruction = (
        "Return one observational formula inside <answer>...</answer>. "
        "Use HiProF syntax, for example sum_{Z} { p(Z) p(Y | X, Z) }. "
        "Prefer a valid formula that behaves differently from the baseline under added edges."
        if mode == "formula"
        else "Use the choose tool to construct an alternative proof. Choose an offered index, "
        "read the next list, then choose again until Finished or Dead end."
    )
    prompt = f"{instruction}\nGraph: {task.graph}\nTarget: {task.target}\nBaseline: {baseline}"
    return {
        **task._asdict(),
        "baselines": [baseline],
        "distance_seed": seed,
        "epsilon": epsilon,
        "delta": delta,
        "max_cost": max_cost,
        "prompt": [{"role": "user", "content": prompt}],
    }


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path)
    args = p.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    for split, tasks in [("train", TRAIN), ("heldout", HELD_OUT)]:
        for mode in ["formula", "branch"]:
            path = args.directory / f"{mode}.{split}.jsonl"
            rows = [
                row(
                    task,
                    mode,
                    seed=101 if split == "heldout" else 0,
                    epsilon=0.05 if split == "heldout" else 0.15,
                    delta=0.01 if split == "heldout" else 0.1,
                    max_cost=3 if task == CURATED["napkin"] else 2,
                )
                for task in tasks
            ]
            path.write_text("".join(json.dumps(r) + "\n" for r in rows))


if __name__ == "__main__":
    main()
