"""The filter and the covering test of the filtered gap counts."""

from __future__ import annotations

import pytest
from id_formulas.admg import ADMG

from experiments.linear_id_nontrivial.filtered_gap import (
    cover,
    unconfounded,
)

NODES = ["A", "B", "T", "Y"]


@pytest.mark.parametrize(
    ("directed", "bidirected", "simple"),
    [
        ([("T", "Y")], [], True),
        ([("T", "A"), ("A", "Y")], [], True),
        ([("A", "T"), ("A", "Y"), ("T", "Y")], [], False),
        ([("T", "A"), ("A", "Y")], [("T", "Y")], False),
        (
            [("B", "A"), ("A", "T"), ("T", "Y")],
            [("B", "T"), ("B", "Y")],
            False,
        ),
    ],
)
def test_filter(
    directed: list[tuple[str, str]],
    bidirected: list[tuple[str, str]],
    simple: bool,
) -> None:
    assert unconfounded(ADMG(NODES, directed, bidirected)) is simple


def test_cover_needs_one_formula_on_every_graph() -> None:
    text: dict[tuple[int, ...], str] = {(1,): "long", (2,): "ab", (3,): "a"}
    where: dict[tuple[int, ...], set[int]] = {
        (1,): {1, 2, 3},
        (2,): {1, 2},
        (3,): {3},
    }
    assert cover({1, 2}, where, text) == (2,)
    assert cover({2, 3}, where, text) == (1,)
    assert cover({1, 4}, where, text) is None
