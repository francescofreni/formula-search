"""The search-to-discovery handoff needs no model calls."""

import asyncio
import json

import pytest

from experiments._runner.storage import read_json, write_json
from experiments.discovery_loop.checks import Table
from experiments.discovery_loop.tables import main
from experiments.established_papers.extract_shapes import extract_run


@pytest.mark.parametrize("source_type", ["raw", "extracted"])
def test_saved_run_to_discovery_table(tmp_path, source_type):
    run = {
        "config": {
            "problem": {
                "graph": "Z -> X; W -> X; B -> X; X -> Y",
                "query": "p(Y | do(X))",
            }
        },
        "novel_classes": [[1], [2], [3], [4], [5]],
        "verified_formulas": [
            "sum_{Z} { p(Z) p(Y | X, Z) }",
            "sum_{W} { p(W) p(Y | X, W) }",
            "sum_{W, Z, B} { p(W, Z, B) p(Y | X, W, Z, B) }",
            "sum_{W, Z, B} { p(W) p(Z) p(B) p(Y | X, W, Z, B) }",
            "sum_{W, Z, B} { p(W, Z) p(B | W, Z) p(Y | X, W, B) }",
        ],
    }
    source = tmp_path / "run.json"
    data = run if source_type == "raw" else extract_run(run)
    write_json(source, data)
    out = tmp_path / "tables"
    main(["--json", str(source), "--out", str(out)])

    [shape] = read_json(out / "shapes.json")
    assert shape["indices"] == [1, 2, 3]
    skipped = read_json(out / "skipped.json")
    assert [r["index"] for r in skipped] == [4, 5]
    assert "Needs 3 roles" in skipped[0]["error"]
    assert "Table" in skipped[1]["error"]

    table = Table(out / "table_00.json")
    assert table.shape == shape["shape"]
    assert table.term == shape["term"]
    assert table.nodes == ["T", "Y", "A"]
    assert len(table.valid) == 200
    assert table.valid["A>T,A>Y,T>Y|"]
    assert not table.valid["A>Y,T>A|"]
    result = table.falsify({"op": "true"}, stretched=0)
    assert len(result.false_positive) == 200 - sum(table.valid.values())


def test_legacy_shapes_are_filtered_before_building_tables(tmp_path):
    source = tmp_path / "legacy.json"
    write_json(
        source,
        {
            "problem": {"graph": "X -> Y", "query": "p(Y | do(X))"},
            "formulas": [
                {"index": 3, "formula": "p(Y | X)"},
                {"index": 7, "formula": "p(Y | X')"},
            ],
        },
    )
    out = tmp_path / "tables"
    main(["--json", str(source), "--out", str(out)])
    assert read_json(out / "shapes.json") == []
    [skipped] = read_json(out / "skipped.json")
    assert skipped["index"] == 7
    assert "primed" in skipped["error"]


def test_discovery_tool_checks_a_nested_shape():
    pytest.importorskip("mcp")
    from experiments.discovery_loop.tools import build_server
    from experiments.established_papers.extract_shapes import extract

    frontdoor = "sum_{M, X'} { p(M | X) p(X') p(Y | M, X') }"
    term = extract(frontdoor, "X", "Y")["template"]
    server = build_server({"term": term})
    graph = {
        "nodes": ["T", "Y", "A"],
        "edges": [
            {"parent": "T", "child": "A"},
            {"parent": "A", "child": "Y"},
        ],
        "bidirected": [{"a": "T", "b": "Y"}],
    }
    reply = asyncio.run(server.call_tool("shape_validity", graph))
    assert json.loads(reply.content[0].text) == {"valid": True}
