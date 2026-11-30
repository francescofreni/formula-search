"""Compare instructions on fully observed DAG policies at test time."""

import argparse
import json
from contextlib import nullcontext
from dataclasses import replace
from pathlib import Path
from statistics import fmean

from post_training.backend import build_trainer
from post_training.branch import BRANCH_EVAL_GOAL
from post_training.causal import GRAPH_FAMILY, validate_rows
from post_training.config import TrainingConfig
from post_training.data import load_data
from post_training.evaluate_causal import _tasks, load_adapter
from post_training.run import write_json

from .branch_comparison import evaluate

PROMPTS = {
    "plain": BRANCH_EVAL_GOAL,
    "rubric": (
        "Goal: find a diverse set of useful observational formulas for the target.\n"
        "Validity: each formula must identify the target on the starting graph.\n"
        "Comparison: take each pair of distinct valid formulas you return. "
        "The evaluator adds directed edges in random order, one at a time. Divide "
        "the number where exactly one works by the number where at least "
        "one works. Average over sequences.\n"
        "Final score: average over all pairs in your collection. With fewer "
        "than two distinct valid formulas the score is zero."
    ),
    "worked_example": (
        "Find diverse, useful observational formulas that identify the target "
        "on the given graph. Take two distinct valid formulas you returned. "
        "The evaluator starts with the given graph "
        "and adds directed edges in random order. Suppose that along one sequence "
        "both formulas work on two graphs, exactly one works on three, "
        "and neither works on the rest. The score is 3/5: three graphs "
        "where they differ out of five where at least one works. Average "
        "over many sequences for that pair. Your final score is the mean "
        "of these averages over all pairs of distinct valid formulas you "
        "return. With fewer than two, the score is zero."
    ),
    "diversity_only": (
        "Find diverse, useful formulas that identify the target effect on this "
        "graph using only observational probabilities. You will be graded on "
        "the diversity of the formulas you find."
    ),
    "collection": (
        "Across attempts, build a collection of useful alternative formulas "
        "for the target effect. Each formula must identify the effect on the "
        "given graph using only observational probabilities. Your collection "
        "will be graded on its diversity."
    ),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scale_run", type=Path, help="DAG-only run directory")
    parser.add_argument("output", type=Path, help="fresh results directory")
    parser.add_argument("--attempts", type=int, default=20)
    args = parser.parse_args()
    if args.attempts < 1:
        parser.error("Use at least one attempt per task.")
    run = args.scale_run.resolve()
    cfg = TrainingConfig.from_file(run / "ds/config-11.json")
    train, test = load_data(cfg.train_file), load_data(run / "ds/test.jsonl")
    if _tasks(train) & _tasks(test):
        parser.error("Training and evaluation tasks overlap.")
    for dataset in (train, test):
        validate_rows(dataset.rows, "branch")
    for seed in (11, 29):
        saved = json.loads((run / f"run-{seed}/settings.json").read_text())
        if (
            saved.get("graph_family"),
            saved["train_sha256"],
            saved["test_sha256"],
        ) != (
            GRAPH_FAMILY,
            train.sha256,
            test.sha256,
        ):
            parser.error(
                f"Adapter {seed} must come from this DAG-only experiment and split."
            )

    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    write_json(
        out / "settings.json",
        dict(
            graph_family=GRAPH_FAMILY,
            scale_run=str(run),
            config=cfg.to_dict(),
            test_sha256=test.sha256,
            attempts=args.attempts,
            prompts=PROMPTS,
            primary_metric="mean_pairwise_distance",
            adapter_seeds=[11, 29],
        ),
    )
    trainer = build_trainer(replace(cfg, output_dir=out), test)
    model, tok = trainer.model, trainer.processing_class
    for policy in ("frozen", "run-11", "run-29"):
        if policy != "frozen":
            load_adapter(model, run / policy / "adapter")
        directory = out / policy
        directory.mkdir()
        reference = []
        summary = {}
        with model.disable_adapter() if policy == "frozen" else nullcontext():
            for name, goal in PROMPTS.items():
                results = evaluate(
                    model,
                    tok,
                    test.rows,
                    args.attempts,
                    cfg.temperature,
                    directory / name,
                    goal=goal,
                )
                write_json(directory / name / "trials.json", results)
                scores = [row["mean_pairwise_distance"] for row in results]
                if name == "plain":
                    reference = scores
                changes = [
                    v - b for v, b in zip(scores, reference, strict=True)
                ]
                summary[name] = dict(
                    mean_pairwise_distance=fmean(scores),
                    mean_distinct_formulas=fmean(
                        r["distinct_formulas"] for r in results
                    ),
                    mean_total_novelty=fmean(
                        r["total_novelty"] for r in results
                    ),
                    paired_change_from_plain=fmean(changes),
                    graphs_higher=sum(x > 0 for x in changes),
                    graphs_tied=sum(x == 0 for x in changes),
                    graphs_lower=sum(x < 0 for x in changes),
                    valid_fraction=fmean(
                        r["valid"] / args.attempts for r in results
                    ),
                )
        write_json(directory / "summary.json", summary)


if __name__ == "__main__":
    main()
