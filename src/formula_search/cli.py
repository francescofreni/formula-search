"""Shared command-line inputs for formula search."""

import argparse
import json
from pathlib import Path
from typing import Any

from .problem import Problem, SearchMethod


def read_case(filename: str) -> dict[str, Any]:
    """Read a single graph and query, keeping optional paper metadata."""
    try:
        case = json.loads(Path(filename).read_text())
    except (OSError, ValueError) as exc:
        raise argparse.ArgumentTypeError(str(exc)) from exc
    if not isinstance(case, dict) or not all(
        isinstance(case.get(key), str) for key in ("graph", "query")
    ):
        raise argparse.ArgumentTypeError("Expected graph and query strings.")
    return case


def _library_dir(directory: str) -> str:
    if not any(Path(directory).glob("discovered_*.json")):
        raise argparse.ArgumentTypeError(
            f"No discovered procedures in {directory}"
        )
    return directory


def add_library(parser: argparse.ArgumentParser) -> None:
    parser.add_argument(
        "--library",
        type=_library_dir,
        metavar="DIR",
        help="Include proved discovery procedures in baseline comparisons",
    )


def add_reasoning(
    parser: argparse.ArgumentParser, method: SearchMethod
) -> None:
    parser.add_argument(
        "--reasoning",
        choices=("low", "medium", "high", "xhigh"),
        default="medium" if method == SearchMethod.ONE_STEP else None,
        help="Reasoning effort for each model call",
    )


def agent_args(
    parser: argparse.ArgumentParser, method: SearchMethod
) -> tuple[Problem, argparse.Namespace]:
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument(
        "--json",
        type=read_case,
        metavar="FILE",
        help="File with graph and query",
    )
    source.add_argument("--graph", help='e.g. "Z -> X; Z -> Y; X -> Y"')
    parser.add_argument("--query", help='e.g. "p(Y | do(X))"')
    add_library(parser)
    add_reasoning(parser, method)
    args = parser.parse_args()
    if args.json is not None:
        if args.query is not None:
            parser.error("--json already supplies the query")
        return Problem.parse(args.json["graph"], args.json["query"]), args
    if args.query is None:
        parser.error("--graph requires --query")
    return Problem.parse(args.graph, args.query), args
