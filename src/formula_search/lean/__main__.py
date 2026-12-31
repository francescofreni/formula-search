"""Command line: certify one formula with a Lean proof."""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

from ..agentic import providers
from .certify import certify
from .checker import ENVIRONMENT_VARIABLE, LeanProject


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="python -m formula_search.lean",
        description="Prove in Lean that a formula identifies a causal query.",
    )
    parser.add_argument("--graph", required=True, help="e.g. 'Z -> X; X -> Y'")
    parser.add_argument("--query", required=True, help="e.g. 'p(Y | do(X))'")
    parser.add_argument("--formula", required=True, help="hiprof syntax")
    parser.add_argument(
        "--lean-project",
        help=f"built PearlDoCalculus checkout (default: ${ENVIRONMENT_VARIABLE})",
    )
    parser.add_argument(
        "--provider",
        choices=sorted(providers.PROVIDERS),
        help="model provider for the fallback; without it there is none",
    )
    parser.add_argument("--model", help="model for the fallback")
    parser.add_argument("--attempts", type=int, default=3)
    parser.add_argument("--out", type=Path, help="write the Lean file here")
    args = parser.parse_args(argv)

    project = LeanProject.find(args.lean_project)
    if project is None:
        print(
            "No Lean project: proofs will not be checked. Set "
            f"{ENVIRONMENT_VARIABLE} or pass --lean-project.",
            file=sys.stderr,
        )
    model = (
        providers.create_model(args.provider, args.model)
        if args.provider
        else None
    )
    result = certify(
        args.graph,
        args.query,
        args.formula,
        project=project,
        model=model,
        attempts=args.attempts,
    )
    print(f"status: {result.status}")
    if result.method:
        print(f"method: {result.method}")
    if result.detail:
        print(result.detail)
    if result.lean and args.out:
        args.out.write_text(result.lean)
        print(f"Lean file: {args.out}")
    return 0 if result.verified else 1


if __name__ == "__main__":
    sys.exit(main())
