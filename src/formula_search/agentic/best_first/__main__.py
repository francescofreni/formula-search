"""Discover identifying formulas with agent-guided best-first search."""

import argparse
import json
from dataclasses import asdict

from ..problem import parse_problem
from . import run


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--graph", required=True, help='e.g. "Z -> X; Z -> Y; X -> Y"'
    )
    parser.add_argument("--query", required=True, help='e.g. "p(Y | do(X))"')
    parser.add_argument(
        "--max-steps", type=int, default=20, help="Move budget (default: 20)"
    )
    parser.add_argument(
        "--option-seed", type=int, help="Seed for option order"
    )
    args = parser.parse_args()
    if args.max_steps < 1:
        parser.error("--max-steps must be positive")
    graph, query = parse_problem(args.graph, args.query)
    result = run(graph, query, args.max_steps, option_seed=args.option_seed)
    report = {
        "graph": str(graph),
        "query": str(query),
        "max_steps": args.max_steps,
        **asdict(result),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
