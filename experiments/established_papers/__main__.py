"""Run the shared pipeline on examples from the CausalLean paper shortlist."""

import argparse
import csv
import json
import os
from pathlib import Path
from tempfile import mkdtemp
from time import perf_counter

from hiprof import HPFalsifier

from formula_search.agentic.chatgpt import ChatGPT
from formula_search.agentic.one_step.prompts import PROMPTS
from formula_search.cli import add_library, add_reasoning, read_case
from formula_search.pipeline import PipelineInput, Problem, SearchMethod, run

ROOT = Path(__file__).parent
CASES = {
    path.stem: json.loads(path.read_text())
    for path in sorted((ROOT / "cases").glob("*.json"))
}
RESULTS = ROOT / "results"
DISTANCE_COLUMNS = (
    "mean_pairwise_distance",
    "mean_pairwise_distance_with_baseline",
    "mean_pairwise_distance_with_library",
)


def json_case(filename: str) -> dict:
    path = Path(filename)
    if path.name == filename and not path.exists():
        path = ROOT / "cases" / filename
    return {path.stem: read_case(str(path))}


def parse_args(argv: list[str] | None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    methods = parser.add_subparsers(dest="method", required=True)
    for method in SearchMethod:
        cmd = methods.add_parser(method.value)
        add_library(cmd)
        source = cmd.add_mutually_exclusive_group()
        source.add_argument(
            "--json",
            type=json_case,
            metavar="FILE",
            help="Path or filename in the cases directory",
        )
        source.add_argument(
            "--case", action="extend", nargs="+", choices=CASES
        )
        if method in (SearchMethod.ONE_STEP, SearchMethod.BEST_FIRST):
            add_reasoning(cmd, method)
        if method == SearchMethod.ONE_STEP:
            cmd.add_argument("--prompt", choices=PROMPTS, default="basic")
        elif method == SearchMethod.BEST_FIRST:
            cmd.add_argument("--max-steps", type=int, required=True)
            cmd.add_argument("--seed", type=int, default=0)
        else:
            cmd.add_argument("--bound", type=int, required=True)

    args = parser.parse_args(argv)
    if getattr(args, "bound", 0) < 0:
        parser.error("--bound must be nonnegative")
    if getattr(args, "max_steps", 1) < 1:
        parser.error("--max-steps must be positive")
    return args


def main(argv: list[str] | None = None) -> Path:
    options = vars(parse_args(argv))
    method = SearchMethod(options.pop("method"))
    selected = options.pop("case") or CASES
    cases = options.pop("json") or {name: CASES[name] for name in selected}
    agent = method in (SearchMethod.ONE_STEP, SearchMethod.BEST_FIRST)
    model = (
        (os.getenv(ChatGPT.model_env) or ChatGPT.default_model)
        if agent
        else ""
    )

    RESULTS.mkdir(parents=True, exist_ok=True)
    folder = Path(mkdtemp(prefix=f"{method}-", dir=RESULTS))
    # variables_by_dataset is paper metadata only. The pipeline ignores it.
    snapshot = "inputs.json" if "cases" in cases else "cases.json"
    (folder / snapshot).write_text(json.dumps(cases, indent=2) + "\n")
    print(f"Results: {folder}", flush=True)
    with (folder / "summary.csv").open("w", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(
            [
                "case",
                "method",
                "model",
                "status",
                "seconds",
                "verified",
                "hiprof_reference_matches",
                "matching_positions",
                *DISTANCE_COLUMNS,
            ]
        )
        for name, case in cases.items():
            problem = Problem.parse(case["graph"], case["query"])
            if agent and problem.graph.bidirected:
                print(f"{name}: skipped (agent requires a DAG)")
                writer.writerow(
                    [name, method, model, "skipped_admg", "", "", "", ""]
                    + [""] * len(DISTANCE_COLUMNS)
                )
                continue

            print(f"Running {name}", flush=True)
            config = PipelineInput(problem, method, **options)
            start = perf_counter()
            result = run(config)
            elapsed = perf_counter() - start
            (folder / f"{name}.json").write_text(
                result.to_json(indent=2) + "\n"
            )

            # On the paper graph, different identifying formulas already agree.
            reference = case.get("paper_formula")
            matches = []
            if reference:
                verifier = HPFalsifier(str(problem.graph.complete()))
                matches = [
                    i
                    for i, formula in enumerate(result.verified_formulas, 1)
                    if verifier.check(reference, formula)
                ]
            writer.writerow(
                [
                    name,
                    method,
                    model,
                    "ok",
                    round(elapsed, 6),
                    len(result.verified_formulas),
                    len(matches) if reference else "",
                    json.dumps(matches) if reference else "",
                    *(result.distances[key] for key in DISTANCE_COLUMNS),
                ]
            )
            stream.flush()
    return folder


if __name__ == "__main__":
    main()
