"""Regression tests for the two formalizations and the offline pipeline."""

import json

import pytest

from experiments.discovery_loop.certificates import certify_run
from experiments.lean_proofs.archive import (
    MODULES,
    archive,
    expanded,
    match,
    specialize,
)
from experiments.lean_proofs.criteria import candidate
from experiments.lean_proofs.explain import application
from experiments.lean_proofs.shapes import case, reverse
from formula_search.graph import ADMG
from formula_search.lean import (
    LeanProject,
    certify,
    check,
    find_proof,
    find_simplified,
    from_hiprof,
)
from formula_search.lean.explain import derivation
from formula_search.lean.simplify import regroup
from formula_search.problem import Problem

QUERY = "p(Y|do(T))"
CHAIN = "T -> A; A -> Y"
MEDIATOR = "sum_{A}{p(A|T) p(Y|A)}"
DETOUR = "A -> Y; B -> A; B -> T; T -> Y"
REORDERED = "sum_{B}{p(B) icd_{T|B}{sum_{A}{p(A) p(Y|A,B) p(T|Y,A,B)}}}"
G49 = "A -> Y; Y -> B; B -> T"
F49 = "sum_{A,B}{p(A|B,T) p(B) sum_{T'}{p(T'|A,B) p(Y|A,T')}}"
PROJECT = LeanProject.find()
BRIDGE = MODULES / "Bridge.olean"


def test_coverage_and_bindings():
    assert len(archive()) == 66
    for shape in archive():
        for mixed in (False, True):
            graph, binding = case(shape, mixed, 42)
            assert shape.holds(expanded(graph), binding)
            found = match(graph, "T", "Y", reverse(shape.expr))
            assert found is not None
            assert shape.name in application(graph, shape, binding)
    assert (
        match(ADMG.parse("T -> A; T -> Y"), "T", "Y", from_hiprof(MEDIATOR))
        is None
    )


def test_identity_is_lazy_and_available_to_both_entry_points(monkeypatch):
    task = Problem.parse("T -> Y", QUERY)
    expr = from_hiprof("p(Y|T)")
    args = task.graph, task.query, expr
    assert find_proof(*args, rewrites_only=True) is None

    def unexpected(*args):
        pytest.fail("identity succeeded; no rewrites should be generated")

    monkeypatch.setattr(
        "formula_search.lean.search.simplifications", unexpected
    )
    witness = find_simplified(*args)
    assert witness.rewrite.trivial
    assert witness.premise == find_proof(*args)


def test_budget_and_rewrite_route():
    result = certify(CHAIN, QUERY, MEDIATOR, budget=0)
    assert result.status == "unproved" and "budget" in result.detail
    result = certify(DETOUR, QUERY, REORDERED, generalize=True)
    assert result.route == "rewrite" and result.status == "unchecked"
    assert "theorem generalizes" in result.lean
    assert "SetSound.DSeparatedSet" in result.lean
    text = derivation(ADMG.parse(DETOUR), result.proof)
    assert "Join the two factors" in text
    assert "Cancel the common positive factor" in text
    assert "T ⟂ A | B" in text
    assert "Rule 2" in text and "Rule 3" in text
    assert "Sum the joint law over `A`" in text
    assert (
        candidate(Problem.parse(DETOUR, QUERY), result.proof)["criterion"][
            "op"
        ]
        == "and"
    )
    assert regroup(from_hiprof("p(A|T) p(Y|A)")).trivial
    assert not regroup(from_hiprof("p(A|T) p(Y|A,T)")).trivial


def test_elimination_and_archive_agree():
    result = certify(G49, QUERY, F49, generalize=True)
    assert result.route == "rewrite"
    text = derivation(ADMG.parse(G49), result.proof)
    assert "Combine the nested sums" in text
    assert "insert an observation" in text
    assert "The expression to derive is `p(Y)`" in text
    assert certify(G49 + "; A -> T", QUERY, F49).status == "unproved"
    shape, binding = match(ADMG.parse(G49), "T", "Y", from_hiprof(F49))
    assert shape.name == "Shape49"
    assert binding == ("T", "Y", "A", "B")


@pytest.mark.skipif(not PROJECT, reason="needs PearlDoCalculus")
@pytest.mark.parametrize(
    "graph, formula",
    [
        (CHAIN, MEDIATOR),
        (DETOUR, REORDERED),
        (G49, F49),
        (
            "A -> B; A -> T; A -> Y",
            "sum_{A}{p(A) icd_{T|A}{sum_{B}{p(B|A) p(T|A,B,Y) p(Y|B)}}}",
        ),
        (
            "A -> T; A -> Y; A <-> B",
            "sum_{A}{p(A) icd_{T|A}{sum_{B}{p(B|A) p(T|A,B,Y) p(Y|B)}}}",
        ),
        (
            "B; Y -> A; Y -> T; A <-> Y",
            "sum_{A,B}{p(A|B) p(B|T) sum_{T'}{p(T'|A) p(Y|B,T')}}",
        ),
        (
            "Z -> T; Z -> Y; T -> M; M -> Y",
            "sum_{M,T',Z,Z'}{p(T',Z) p(Z'|T') p(M|T,Z') p(Y|T,M,Z)}",
        ),
    ],
)
def test_symbolic_specialization(graph, formula):
    result = certify(graph, QUERY, formula, generalize=True, project=PROJECT)
    assert result.verified, result.detail


@pytest.mark.skipif(
    not PROJECT or not BRIDGE.exists(), reason="needs bridge.sh"
)
def test_checked_archive_and_negative_controls(tmp_path):
    data = {
        "config": {"problem": {"graph": G49, "query": QUERY}},
        "verified_formulas": [F49, "p(Y)", "p(Y|T)"],
    }
    path = tmp_path / "run.json"
    path.write_text(json.dumps(data))
    out = tmp_path / "certificates"
    certify_run(path, out)
    rows = json.loads((out / "certificates.json").read_text())["formulas"]
    assert [r["status"] for r in rows] == ["verified", "verified", "unproved"]
    assert [r["route"] for r in rows] == ["archive", "direct", None]
    index = (out / "proofs.md").read_text()
    assert "Formula0001.md" in index and "Formula0002.md" in index
    assert "proof" not in rows[2] and not (out / "Formula0003.md").exists()
    first, second = [(out / r["proof"]).read_text() for r in rows[:2]]
    assert "T ⟂ A | B" in first and "Shape49.sufficient" in first
    assert (out / "Shape49_Sufficient.lean").is_file()
    assert "Rule 3" in second and "Formula0002.lean" in second
    shape = next(s for s in archive() if s.name == "Shape14")
    bad = specialize(ADMG.parse("T -> A; T -> Y"), shape, tuple("TYA"))
    assert not check(bad, PROJECT, modules=MODULES).accepted
    bad = specialize(
        ADMG.parse(CHAIN), shape, tuple("TYA"), from_hiprof("p(Y)")
    )
    assert not check(bad, PROJECT, modules=MODULES).accepted
