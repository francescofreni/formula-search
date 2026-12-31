import json

from id_formulas.expressions import bind_sets, from_dict

from discovery.loop.lean import shape_from_json
from discovery.terms import formula
from experiments.established_papers.extract_shapes import extract, main


def test_saved_shapes(tmp_path, capsys):
    saved = tmp_path / "run.json"
    problem = {
        "graph": "A -> Y; W -> A; Z -> A; B -> A; C -> A; D -> A",
        "query": "p(Y | do(A))",
    }
    formulas = [
        "sum_{W} { p(W) p(Y | A, W) }",
        "sum_{W, Z, B, C, D} { p(W, Z, B, C, D) p(Y | A, W, Z, B, C, D) }",
        "sum_{W, Z, B} { p(W) p(Z) p(B) p(Y | A, W, Z, B) }",
    ]
    saved.write_text(
        json.dumps(
            {
                "config": {"problem": problem},
                "verified_formulas": formulas,
                "novel_classes": [[1], [2], [3]],
            }
        )
    )
    main(["--json", str(saved)])
    data = json.loads(capsys.readouterr().out)
    assert data["T"] == "A"
    first, second, third = data["formulas"]
    assert first["shape"] == second["shape"] == "Σ_{a} P(a) P(y | a, t)"
    assert first["binding"] == {"A": ["W"]}
    assert second["binding"] == {"A": ["B", "C", "D", "W", "Z"]}
    assert third["error"] == "Needs 3 roles, limit is 2."
    assert "shape" not in third and "expr" in third

    for record in (first, second):
        assert shape_from_json(record["template"]).summed == ("A",)
        bindings = {**record["binding"], "T": [data["T"]], "Y": [data["Y"]]}
        restored = bind_sets(formula(record["template"]), bindings)
        assert (
            restored.canonical_key()
            == from_dict(record["expr"]).canonical_key()
        )


def test_treatment_copy_uses_nested_template():
    record = extract("sum_{M, X'} { p(M | X) p(X') p(Y | M, X') }", "X", "Y")
    assert record["binding"] == {"A": ["M"]}
    assert shape_from_json(record["template"]).summed == ("A",)
    assert formula(record["template"]).free_variables() == {"T", "Y"}


def test_summed_treatment_does_not_consume_a_role():
    record = extract(
        "sum_{X', Z, W} { p(Z) p(W) p(X') p(Y | X', Z, W) }", "X", "Y"
    )
    assert set(record["binding"]) == {"A", "B"}
    assert formula(record["template"]).bound_variables() == {"T", "A", "B"}
