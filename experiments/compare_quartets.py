"""Compare the best four one-step submissions with four best-first submissions."""

import json
import sys
from itertools import combinations
from math import isclose
from pathlib import Path
from statistics import mean


def main(one_step_path: Path, best_first_path: Path) -> None:
    one_step = json.loads(one_step_path.read_text())
    best_first = json.loads(best_first_path.read_text())
    formulas = dict(enumerate(one_step["verified_formulas"], start=1))
    distances = {
        frozenset((row["formula_a"], row["formula_b"])): row["distance"]
        for row in one_step["pairwise_distances"]
    }
    scores = {
        quartet: mean(
            distances[frozenset((formulas[a], formulas[b]))]
            for a, b in combinations(quartet, 2)
        )
        for quartet in combinations(formulas, 4)
    }
    if len(best_first["verified_formulas"]) != 4:
        raise ValueError(
            "Expected four verified formulas in the best-first report."
        )
    best = max(scores.values())
    reference = mean(
        row["distance"] for row in best_first["pairwise_distances"]
    )
    winners = [
        ids
        for ids, score in scores.items()
        if isclose(score, best, rel_tol=0, abs_tol=1e-12)
    ]
    print(
        f"One-step, all {len(formulas)}: {one_step['mean_pairwise_distance']:.6f}"
    )
    print(f"One-step, best four: {best:.6f}")
    print(f"Best-first, all four: {reference:.6f}")
    print(f"Maximizing quartets ({len(winners)}/{len(scores)}):")
    for ids in winners:
        print(*ids)


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
