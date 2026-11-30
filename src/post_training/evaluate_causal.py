"""Evaluate a saved causal policy on held-out tasks with a fresh archive."""

from __future__ import annotations

import argparse
from dataclasses import replace
from pathlib import Path
from typing import Any

from formula_search.evaluator import Task

from .backend import build_trainer
from .causal import canonical_task, validate_rows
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

    if _tasks(data) & _tasks(load_data(original.train_file)):
        raise ValueError("A held-out task occurs in the training data")
    output.mkdir(parents=True, exist_ok=False)
    cfg = replace(
        original, output_dir=output, train_file=heldout, dp_warmup_steps=0
    )
    trainer = build_trainer(cfg, data)
    from datasets import Dataset

    load_adapter(trainer.model, run / "adapter")
    metrics = trainer.evaluate(eval_dataset=Dataset.from_list(data.rows))
    write_json(
        output / "evaluation.json",
        {
            "heldout_data_sha256": data.sha256,
            "training_run": str(run),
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
