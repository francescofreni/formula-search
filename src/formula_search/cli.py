"""Shared command-line inputs for formula search."""

import argparse
import json
import os
from pathlib import Path
from typing import Any

from .agentic.one_step.prompts import PROMPTS
from .agentic.providers import DEFAULT_PROVIDER, PROVIDERS
from .pipeline import PipelineInput, Problem, SearchMethod, run

REASONING = ("low", "medium", "high", "xhigh")
AGENT_FIELDS = {"provider", "model", "reasoning"}
METHOD_FIELDS = {
    SearchMethod.ENUMERATION: set(),
    SearchMethod.COMPLETE: {"bound"},
    SearchMethod.ASTAR: {"bound"},
    SearchMethod.ONE_STEP: AGENT_FIELDS | {"prompt"},
    SearchMethod.BEST_FIRST: AGENT_FIELDS | {"max_steps", "seed"},
}
PAPER_FIELDS = {
    "graph_type",
    "paper",
    "url",
    "paper_formula",
    "variables_by_dataset",
}


def read_config(filename: str | Path) -> dict[str, Any]:
    """Read a self-contained experiment for a single graph and query."""
    try:
        config = json.loads(Path(filename).read_text())
    except (OSError, ValueError) as exc:
        raise argparse.ArgumentTypeError(str(exc)) from exc
    if not isinstance(config, dict) or "cases" in config:
        raise argparse.ArgumentTypeError(
            "Expected one experiment per JSON file."
        )
    required = {"graph", "query", "method"}
    method = config.get("method")
    if method in (SearchMethod.ONE_STEP, SearchMethod.BEST_FIRST):
        required.update(AGENT_FIELDS)
    if method == SearchMethod.ONE_STEP:
        required.add("prompt")
    missing = sorted(key for key in required if not config.get(key))
    if missing:
        raise argparse.ArgumentTypeError(
            f"Missing settings: {', '.join(missing)}"
        )
    return config


def _agent_settings(method: SearchMethod, settings: dict[str, Any]) -> None:
    provider = settings.setdefault("provider", DEFAULT_PROVIDER)
    if provider not in PROVIDERS:
        raise ValueError(f"Unknown provider: {provider}")
    client = PROVIDERS[provider]
    model = settings.get("model")
    if model is None:
        settings["model"] = (
            os.getenv(client.model_env) or client.default_model or None
        )
    elif not isinstance(model, str) or not model.strip():
        raise ValueError("model must be a nonempty string.")

    if method == SearchMethod.ONE_STEP:
        if settings.get("reasoning") is None:
            settings["reasoning"] = "medium"
        if settings.get("prompt", PipelineInput.prompt) not in PROMPTS:
            raise ValueError(f"Unknown prompt: {settings['prompt']}")
    else:
        steps = settings.get("max_steps")
        if type(steps) is not int or steps < 1:
            raise ValueError("best_first needs a positive integer max_steps.")
        seed = settings.get("seed")
        if seed is not None and type(seed) is not int:
            raise ValueError("seed must be an integer.")
    effort = settings.get("reasoning")
    if effort is not None and effort not in REASONING:
        raise ValueError(f"Unknown reasoning effort: {effort}")


def pipeline_input(case: dict[str, Any], **overrides: Any) -> PipelineInput:
    """Build one run from a JSON case and any explicit CLI overrides."""
    settings = {k: v for k, v in case.items() if k not in PAPER_FIELDS}
    settings.update({k: v for k, v in overrides.items() if v is not None})
    if not all(isinstance(settings.get(k), str) for k in ("graph", "query")):
        raise ValueError("Expected graph and query strings.")
    problem = Problem.parse(settings.pop("graph"), settings.pop("query"))
    if "method" not in settings:
        raise ValueError("Specify method in the JSON file.")
    method = SearchMethod(settings.pop("method"))

    extra = settings.keys() - METHOD_FIELDS[method] - {"library"}
    if extra:
        raise ValueError(f"Unexpected settings for {method}: {sorted(extra)}")
    if method in (SearchMethod.ONE_STEP, SearchMethod.BEST_FIRST):
        _agent_settings(method, settings)
    elif method in (SearchMethod.COMPLETE, SearchMethod.ASTAR):
        bound = settings.get("bound")
        if type(bound) is not int or bound < 0:
            raise ValueError(f"{method} requires a nonnegative integer bound.")
    library = settings.get("library")
    if library is not None and not any(
        Path(library).glob("discovered_*.json")
    ):
        raise ValueError(f"No discovered procedures in {library}")
    return PipelineInput(problem, method, **settings)


def add_search_options(
    parser: argparse.ArgumentParser, method: SearchMethod | None = None
) -> None:
    """Search options for commands without --json."""
    parser.add_argument("--library", metavar="DIR")
    parser.add_argument("--provider", choices=PROVIDERS)
    parser.add_argument(
        "--model", help="Override the provider's default model"
    )
    parser.add_argument("--reasoning", choices=REASONING)
    if method != SearchMethod.BEST_FIRST:
        parser.add_argument("--prompt", choices=PROMPTS)
    if method != SearchMethod.ONE_STEP:
        parser.add_argument("--max-steps", type=int)
        parser.add_argument("--seed", "--option-seed", type=int)
    if method is None:
        parser.add_argument("--bound", type=int)


def run_agent_cli(method: SearchMethod, description: str | None) -> None:
    """Run an agent with the shared inputs and print its flat CLI report."""
    parser = argparse.ArgumentParser(description=description)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--json", type=read_config, metavar="FILE")
    source.add_argument("--graph", help='e.g. "Z -> X; Z -> Y; X -> Y"')
    parser.add_argument("--query", help='e.g. "p(Y | do(X))"')
    add_search_options(parser, method)
    options = vars(parser.parse_args())
    case = options.pop("json")
    graph = options.pop("graph")
    query = options.pop("query")
    if case is None:
        if query is None:
            parser.error("--graph requires --query")
        case = {"graph": graph, "query": query, "method": method}
        if method == SearchMethod.BEST_FIRST:
            case["max_steps"] = PipelineInput.max_steps
    elif case["method"] != method:
        parser.error(f"This command requires method {method}.")
    elif query is not None or any(v is not None for v in options.values()):
        parser.error("With --json, put all experiment settings in the file.")
    try:
        config = pipeline_input(case, **options)
    except (TypeError, ValueError) as exc:
        parser.error(str(exc))
    report = run(config).to_dict()
    report.pop("derivations")
    report.update(report.pop("distances"))
    if method == SearchMethod.BEST_FIRST:
        report.update(
            graph=str(config.problem.graph),
            query=str(config.problem.query),
            max_steps=config.max_steps,
        )
    print(json.dumps(report, indent=2))
