"""Run the shared pipeline on examples from the CausalLean paper shortlist."""

import argparse
import csv
import json
from pathlib import Path
from tempfile import mkdtemp
from time import perf_counter

from hiprof import HPFalsifier

from experiments._runner.storage import read_json, write_json
from experiments.established_papers import DISTANCE_COLUMNS
from formula_search.cli import add_search_options, pipeline_input, read_config
from formula_search.pipeline import PipelineInput, SearchMethod, run

ROOT = Path(__file__).parent
PARAMETERS = ROOT / "parameters"
CASE_FILES = {
    p.stem.removesuffix("_enumeration"): p
    for p in sorted(PARAMETERS.glob("*_enumeration.json"))
}
RESULTS = ROOT / "results"


def json_case(filename: str) -> dict[str, dict]:
    """Read exactly one experiment without loading other cases."""
    path = Path(filename)
    if path.name == filename and not path.exists():
        path = PARAMETERS / filename
    return {path.stem: read_config(path)}


def parse_args(
    argv: list[str] | None,
) -> tuple[dict[str, dict], dict[str, PipelineInput]]:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "method",
        nargs="?",
        choices=list(SearchMethod),
        help="Search method for --case runs",
    )
    source = parser.add_mutually_exclusive_group()
    source.add_argument(
        "--json",
        type=json_case,
        metavar="FILE",
        help="Run one self-contained experiment",
    )
    source.add_argument(
        "--case", action="extend", nargs="+", choices=CASE_FILES
    )
    add_search_options(parser)
    options = vars(parser.parse_args(argv))
    selected = options.pop("case") or CASE_FILES
    cases = options.pop("json")
    if cases is None:
        if options["method"] is None:
            parser.error("Supply --json FILE or a method for a batch run.")
        cases = {name: read_json(CASE_FILES[name]) for name in selected}
    elif any(value is not None for value in options.values()):
        parser.error("With --json, put all experiment settings in the file.")
    try:
        configs = {
            name: pipeline_input(case, **options)
            for name, case in cases.items()
        }
    except (TypeError, ValueError) as exc:
        parser.error(str(exc))
    return cases, configs


def main(argv: list[str] | None = None) -> Path:
    cases, configs = parse_args(argv)
    method = next(iter(configs.values())).method
    agent = method in (SearchMethod.ONE_STEP, SearchMethod.BEST_FIRST)

    RESULTS.mkdir(parents=True, exist_ok=True)
    folder = Path(mkdtemp(prefix=f"{method}-", dir=RESULTS))
    # variables_by_dataset is paper metadata only. The pipeline ignores it.
    snapshot = "inputs.json" if "cases" in cases else "cases.json"
    write_json(folder / snapshot, cases)
    print(f"Results: {folder}", flush=True)
    with (folder / "summary.csv").open("w", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(
            [
                "case",
                "method",
                "provider",
                "model",
                "status",
                "seconds",
                "verified",
                "novel_classes",
                "unchecked",
                "hiprof_reference_matches",
                "matching_positions",
                *DISTANCE_COLUMNS,
            ]
        )
        for name, case in cases.items():
            config = configs[name]
            problem = config.problem
            provider = config.provider or ""
            model = (config.model or "default") if agent else ""
            if agent and problem.graph.bidirected:
                print(f"{name}: skipped (agent requires a DAG)")
                writer.writerow(
                    [
                        name,
                        method,
                        provider,
                        model,
                        "skipped_admg",
                        "",
                        "",
                        "",
                        "",
                        "",
                        "",
                    ]
                    + [""] * len(DISTANCE_COLUMNS)
                )
                continue

            print(f"Running {name}", flush=True)
            start = perf_counter()
            result = run(config)
            elapsed = perf_counter() - start
            write_json(folder / f"{name}.json", result.to_dict())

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
                    provider,
                    model,
                    "ok",
                    round(elapsed, 6),
                    len(result.verified_formulas),
                    len(result.novelty.novel_classes),
                    len(result.novelty.unchecked_formulas),
                    len(matches) if reference else "",
                    json.dumps(matches) if reference else "",
                    *(result.distances[key] for key in DISTANCE_COLUMNS),
                ]
            )
            stream.flush()
    return folder


if __name__ == "__main__":
    main()
