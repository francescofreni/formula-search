"""Evaluate a saved causal policy on held-out tasks with a fresh archive."""

from __future__ import annotations

import argparse
import json
from dataclasses import replace
from pathlib import Path
from statistics import fmean
from typing import Any

from formula_search.evaluator import Task

from .backend import build_trainer
from .branch import BRANCH_EVAL_GOAL, BRANCH_GOAL
from .causal import (
    GRAPH_FAMILY,
    CausalReward,
    canonical_task,
    score_collection,
    validate_rows,
)
from .config import TrainingConfig
from .data import TrainingData, load_data
from .run import write_json


def _tasks(data: TrainingData) -> set[Task]:
    return {
        canonical_task(r["graph"], r["treatment"], r["outcome"])
        for r in data.rows
    }


def load_adapter(model: Any, directory: Path) -> None:
    from peft.utils.save_and_load import (
        load_peft_weights,
        set_peft_model_state_dict,
    )

    weights = load_peft_weights(str(directory), device="cpu")
    result = set_peft_model_state_dict(model, weights)
    if result.unexpected_keys or any(
        "lora_" in k for k in result.missing_keys
    ):
        raise ValueError(
            "Adapter parameters do not match the configured policy"
        )


def evaluate(run: Path, heldout: Path, output: Path) -> None:
    original = TrainingConfig.from_file(run / "config.json")
    if original.mode not in {"formula", "branch"}:
        raise ValueError("Expected a causal training run")
    data = load_data(heldout)
    validate_rows(data.rows, original.mode)

    train = load_data(original.train_file)
    manifest = json.loads((run / "manifest.json").read_text())
    if (
        manifest.get("graph_family") != GRAPH_FAMILY
        or manifest["data_sha256"] != train.sha256
    ):
        raise ValueError(
            "Expected an adapter trained and scored on fully observed DAGs with this training split"
        )
    if _tasks(data) & _tasks(train):
        raise ValueError("A held-out task occurs in the training data")
    output.mkdir(parents=True, exist_ok=False)
    cfg = replace(
        original, output_dir=output, train_file=heldout, dp_warmup_steps=0
    )
    if cfg.mode == "branch":
        # Keep custom instructions while updating the standard training objective.
        for row in data.rows:
            for message in row["prompt"]:
                if message["role"] == "user":
                    message["content"] = message["content"].replace(
                        BRANCH_GOAL, BRANCH_EVAL_GOAL
                    )
    returned: dict[Task, set[str]] = {}
    trainer = build_trainer(
        cfg, data, causal_reward=CausalReward(output, returned=returned)
    )
    from datasets import Dataset

    load_adapter(trainer.model, run / "adapter")
    metrics = trainer.evaluate(eval_dataset=Dataset.from_list(data.rows))
    collections = []
    tasks = {
        canonical_task(r["graph"], r["treatment"], r["outcome"]): r
        for r in data.rows
    }
    for task, row in tasks.items():
        collections.append(
            {
                **task._asdict(),
                **score_collection(row, returned.get(task, set())),
            }
        )
    write_json(
        output / "evaluation.json",
        {
            "graph_family": GRAPH_FAMILY,
            "heldout_data_sha256": data.sha256,
            "training_run": str(run),
            "mean_pairwise_distance": fmean(
                c["mean_pairwise_distance"] for c in collections
            ),
            "collections": collections,
            "metrics": metrics,
        },
    )


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ["run", "heldout", "output"]:
        p.add_argument(arg, type=Path)
    args = p.parse_args()
    evaluate(args.run.resolve(), args.heldout.resolve(), args.output.resolve())


if __name__ == "__main__":
    main()
