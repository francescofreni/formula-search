"""Small helpers for the Tier B analysis: no third-party dependencies."""

from __future__ import annotations

import random
from collections.abc import Sequence
from html import escape
from itertools import combinations, product
from math import isclose

from id_formulas import DAG
from id_formulas.expressions import Expr, Prob, Product, Ratio, Sum
from id_formulas.numeric import CausalBayesNet, evaluate

Matrix = list[list[float]]


def to_matrix(pairs: dict[tuple[int, int], float], n: int) -> Matrix:
    matrix = [[0.0] * n for _ in range(n)]
    for (i, j), value in pairs.items():
        matrix[i][j] = matrix[j][i] = value
    return matrix


def mean_matrix(matrices: Sequence[Matrix]) -> Matrix:
    n = len(matrices[0])
    return [
        [sum(m[i][j] for m in matrices) / len(matrices) for j in range(n)]
        for i in range(n)
    ]


def triangle_violations(matrix: Matrix, tolerance: float = 1e-12) -> int:
    n = len(matrix)
    return sum(
        1
        for i, j, k in product(range(n), repeat=3)
        if matrix[i][k] > matrix[i][j] + matrix[j][k] + tolerance
    )


def factors(expr: Expr) -> frozenset[tuple[frozenset, frozenset]]:
    """Every ``P(target | given)`` factor, as a set."""
    if isinstance(expr, Prob):
        return frozenset({(expr.target, expr.given)})
    if isinstance(expr, Product):
        return frozenset().union(*(factors(f) for f in expr.factors))
    if isinstance(expr, Sum):
        return factors(expr.body)
    if isinstance(expr, Ratio):
        return factors(expr.numerator) | factors(expr.denominator)
    raise TypeError(expr)


def factor_jaccard(first: Expr, second: Expr) -> float:
    a, b = factors(first), factors(second)
    return len(a ^ b) / len(a | b)


def equal_functionals(
    expressions: Sequence[Expr],
    variables: Sequence[str],
    treatment: str,
    outcome: str,
    trials: int = 3,
    seed: int = 0,
) -> set[tuple[int, int]]:
    """Pairs that agree on random positive laws with no independences.

    The laws come from complete DAGs in random orders, so agreement means
    the two formulas are the same function of the observational law, not
    just equal under the graph's independences.
    """
    rng = random.Random(seed)
    values: list[list[float]] = [[] for _ in expressions]
    for _ in range(trials):
        order = rng.sample(list(variables), len(variables))
        dag = DAG(list(combinations(order, 2)))
        joint = CausalBayesNet.random(dag, 2, seed=rng.getrandbits(32)).joint()
        for t, y in product((0, 1), repeat=2):
            for i, expr in enumerate(expressions):
                values[i].append(
                    evaluate(expr, joint, {treatment: t, outcome: y})
                )
    return {
        (i, j)
        for i, j in combinations(range(len(expressions)), 2)
        if all(
            isclose(a, b, rel_tol=1e-9, abs_tol=1e-12)
            for a, b in zip(values[i], values[j], strict=True)
        )
    }


def _ranks(values: Sequence[float]) -> list[float]:
    order = sorted(range(len(values)), key=values.__getitem__)
    ranks = [0.0] * len(values)
    start = 0
    while start < len(order):
        end = start
        while (
            end + 1 < len(order)
            and values[order[end + 1]] == values[order[start]]
        ):
            end += 1
        for index in order[start : end + 1]:
            ranks[index] = (start + end) / 2
        start = end + 1
    return ranks


def spearman(xs: Sequence[float], ys: Sequence[float]) -> float:
    rx, ry = _ranks(xs), _ranks(ys)
    mx, my = sum(rx) / len(rx), sum(ry) / len(ry)
    cov = sum((a - mx) * (b - my) for a, b in zip(rx, ry, strict=True))
    vx = sum((a - mx) ** 2 for a in rx)
    vy = sum((b - my) ** 2 for b in ry)
    return cov / (vx * vy) ** 0.5


def average_linkage_order(matrix: Matrix) -> list[int]:
    """Leaf order of average-linkage clustering, for the heatmap."""
    clusters: list[list[int]] = [[i] for i in range(len(matrix))]

    def link(a: list[int], b: list[int]) -> float:
        return sum(matrix[i][j] for i in a for j in b) / (len(a) * len(b))

    while len(clusters) > 1:
        i, j = min(
            combinations(range(len(clusters)), 2),
            key=lambda p: (link(clusters[p[0]], clusters[p[1]]), p),
        )
        merged = clusters[i] + clusters[j]
        clusters = [c for k, c in enumerate(clusters) if k not in (i, j)]
        clusters.append(merged)
    return clusters[0]


def heatmap_svg(matrix: Matrix, labels: Sequence[str], title: str) -> str:
    """A self-contained SVG heatmap, white (0) to dark blue (1)."""
    n, cell, left, top = len(labels), 28, 110, 120
    size_x, size_y = left + n * cell + 20, top + n * cell + 40
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{size_x}" '
        f'height="{size_y}" font-family="sans-serif" font-size="10">',
        '<rect width="100%" height="100%" fill="white"/>',
        f'<text x="{left}" y="16" font-size="13">{escape(title)}</text>',
    ]
    for i, label in enumerate(labels):
        y = top + i * cell + cell / 2 + 3
        parts.append(
            f'<text x="{left - 4}" y="{y}" text-anchor="end">'
            f"{escape(label)}</text>"
        )
        x = left + i * cell + cell / 2
        parts.append(
            f'<text transform="translate({x + 3},{top - 4}) rotate(-60)">'
            f"{escape(label)}</text>"
        )
    for i, j in product(range(n), repeat=2):
        v = matrix[i][j]
        shade = (
            round(255 - 205 * v),
            round(255 - 160 * v),
            round(255 - 60 * v),
        )
        x, y = left + j * cell, top + i * cell
        color = "white" if v > 0.55 else "black"
        parts.append(
            f'<rect x="{x}" y="{y}" width="{cell}" height="{cell}" '
            f'fill="rgb{shade}" stroke="#ddd"/>'
            f'<text x="{x + cell / 2}" y="{y + cell / 2 + 3}" '
            f'text-anchor="middle" font-size="8" fill="{color}">'
            f"{v:.2f}</text>"
        )
    parts.append("</svg>")
    return "\n".join(parts)
