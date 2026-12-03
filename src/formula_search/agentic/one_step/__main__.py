"""Read a DAG and interventional query in HiProF syntax."""

import argparse
import json

from . import parse_problem
from .prompts import PROMPTS, render_prompt


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--graph", required=True, help='e.g. "Z -> X; Z -> Y; X -> Y"'
    )
    parser.add_argument("--query", required=True, help='e.g. "p(Y | do(X))"')
    parser.add_argument(
        "--prompt",
        choices=PROMPTS,
        help="Print this one-step prompt for the given task.",
    )
    args = parser.parse_args()
    try:
        if args.prompt:
            print(render_prompt(args.graph, args.query, variant=args.prompt))
            return
        graph, query = parse_problem(args.graph, args.query)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps({"graph": str(graph), "query": str(query)}))


if __name__ == "__main__":
    main()
