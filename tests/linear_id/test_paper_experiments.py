"""Regression checks for the paper experiments and the local proof archive."""

import json
from pathlib import Path

import pytest
from id_formulas.admg import ADMG
from id_formulas.api import identify
from id_formulas.discovered import registered
from id_formulas.expressions import Prob

from discovery.loop.library import _records, library_records, using_library
from experiments.discovery_loop.checks import proof_spec
from experiments.discovery_loop.import_sets import PROOFS, generate
from experiments.lean.recheck import body_of
from experiments.linear_id_nontrivial.__main__ import _Oracle, gap_record
from experiments.linear_id_nontrivial.main_test import _read, uncovered
from experiments.linear_id_nontrivial.prepare import prepare
from linear_id import latent_model
from linear_id.factored import model_batch_at


def test_paper_libraries(tmp_path: Path) -> None:
    assert generate() == list(_records(None))
    root = tmp_path / "libraries"
    prepare(root)
    for size in (13, 32, 66):
        assert len(list(library_records(root / f"scalar{size}"))) == size
    assert len(list((root / "exact").glob("exact_*.json"))) == 66

    for path in (root / "exact").glob("exact_*.json"):
        data = json.loads(path.read_text())
        for direction in ("necessary", "sufficient"):
            spec = proof_spec(data, direction)
            proof = (
                PROOFS
                / f"Set{spec['name']}"
                / f"{direction.capitalize()}.lean"
            )
            body, _ = body_of(proof.read_text(), spec)
            assert body.strip()

    graph = ADMG(
        list("ABTY"), [("A", "T"), ("A", "Y"), ("T", "B"), ("B", "Y")], []
    )
    for directory, expected in [
        (None, 13),
        (root / "scalar13", 11),
        (root / "scalar66", 0),
    ]:
        with using_library(directory, bundled=False):
            result = gap_record(graph, "fixture", grammars=("g0", "g1", "g2"))
            assert len(result["classes"]) == expected
        assert not registered()


def test_uncovered_needs_one_containing_set() -> None:
    valid = {"split": {1, 2}, "inside": {1}, "new": {9}}
    assert uncovered(valid, [{1, 3}, {2, 4}]) == ["split", "new"]


def test_incomplete_inputs(tmp_path: Path) -> None:
    with pytest.raises(ValueError, match="No graph records"):
        _read(tmp_path)
    (tmp_path / "shard_0.jsonl").write_text(
        '{"matches": [], "index": 0}\n' * 2
    )
    with pytest.raises(ValueError, match="Duplicate graph"):
        _read(tmp_path)


FRONTDOOR = ADMG(["M", "T", "Y"], [("T", "M"), ("M", "Y")], [("T", "Y")])


def test_oracle_on_frontdoor_admg() -> None:
    oracle = _Oracle()
    frontdoor = next(
        iter(
            identify(FRONTDOOR, "T", "Y", procedures=["frontdoor_adjustment"])
        )
    ).formula_ast
    assert oracle.check(FRONTDOOR, frontdoor).valid
    naive = Prob(frozenset({"Y"}), frozenset({"T"}))
    assert not oracle.check(FRONTDOOR, naive).valid
    witness = oracle.refute(FRONTDOOR, naive)
    assert witness is not None
    model = latent_model(FRONTDOOR, latent_states=2)
    exact = model_batch_at(model, "T", "Y", 1, 1, [witness], None)
    value, ok = exact.points.evaluate(naive, {"T": 1, "Y": 1})
    assert ok[0] and value[0] != exact.theta[0]
    assert oracle.refute(FRONTDOOR, frontdoor) is None
