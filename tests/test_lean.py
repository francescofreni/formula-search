from __future__ import annotations

import subprocess
from pathlib import Path
from typing import Any

import pytest

from formula_search.baselines import identify
from formula_search.docalculus import Query
from formula_search.expression import ICD, Product, Term, render
from formula_search.expression import Sum as ExpressionSum
from formula_search.graph import ADMG
from formula_search.lean import (
    LeanProject,
    Problem,
    UnsupportedFormula,
    certify,
    check,
    find_proof,
    from_expression,
    from_hiprof,
    lean_file,
    llm,
)
from formula_search.lean.checker import Check
from formula_search.lean.ir import (
    Div,
    Mul,
    One,
    Prob,
    Sum,
    has_versions,
    lowered,
    nestings,
    pulled,
    signature,
    to_hiprof,
    to_lean,
    to_lean_versions,
)
from formula_search.lean.search import (
    Average,
    Base,
    Chain,
    Marginal,
    Nested,
    Pulled,
    Simplified,
)
from formula_search.lean.simplify import Rewrite, simplifications

PROJECT = LeanProject.find()
needs_lean = pytest.mark.skipif(
    PROJECT is None, reason="needs PEARL_DOCALCULUS_DIR and lake"
)

QUERY = Query(frozenset({"Y"}), frozenset({"X"}))
BACK_DOOR = "Z -> X; Z -> Y; X -> Y"
MEDIATOR = "Z -> X; Z -> Y; X -> M; M -> Y; X -> Y"
F1 = "sum_{Z,M}{p(Z) p(M|X) p(Y|X,M,Z)}"
FOUR_NODES = "Z -> X; Z -> Y; X -> M; M -> Y"
COLLIDER = "A -> B; A -> Y; X -> B; X -> Y"
JOINT_COPY = "sum_{M,X',Z}{p(X',Z) p(M|X,Z) p(Y|M,X',Z)}"
# Its first two terms need Z and its copy at once, wherever the sums are.
TWO_VERSIONS = "sum_{M,X',Z,Z'}{p(X',Z) p(Z'|X') p(M|X,Z') p(Y|X,M,Z)}"
# The summand of the inner sum equals no causal query: it is p(X | B) times
# a back-door formula, and the division cancels p(X | B).
DETOUR = "sum_{B}{p(B) icd_{X|B}{sum_{A}{p(A) p(X,Y|A,B)}}}"
DETOUR_GRAPH = "A -> Y; B -> A; B -> X; X -> Y"

# Valid formulas, each with the graph in which it identifies p(Y | do(X)).
VALID = {
    "back-door": (BACK_DOOR, "sum_{Z}{p(Y|X,Z) p(Z)}"),
    "no summation": ("X -> Y", "p(Y|X)"),
    "extra conditioning (F1)": (MEDIATOR, F1),
    "dropped treatment (F2)": (
        "Z -> X; Z -> Y; X -> M; M -> Y",
        "sum_{Z,M}{p(Z) p(M|X,Z) p(Y|M,Z)}",
    ),
    "front-door": (
        "X -> M; M -> Y; X <-> Y",
        "sum_{M}{p(M|X) sum_{X'}{p(Y|X',M) p(X')}}",
    ),
    "joint term": ("X -> Z; Z -> Y; X -> Y", "sum_{Z}{p(Y,Z|X)}"),
    "weight by the chain rule": ("Z -> X; X -> Y", "sum_{Z}{p(Z|X) p(Y|X,Z)}"),
    # The weight p(Z) is not the law of Z given X, so only averaging applies.
    "average": ("X -> Z; X -> Y", "sum_{Z}{p(Z) p(Y|X,Z)}"),
    "average with inner sum": (
        "X -> Z; X -> M; M -> Y",
        "sum_{Z,M}{p(Z) p(M|X,Z) p(Y|M)}",
    ),
    "quotient": (BACK_DOOR, "sum_{Z}{(p(Y,X|Z)/p(X|Z)) p(Z)}"),
    "napkin": (
        "W -> Z; Z -> X; X -> Y; W <-> X; W <-> Y",
        "icd_{X|Z}{sum_{W}{p(X,Y|Z,W) p(W)}}",
    ),
    "copy in a flat sum": (FOUR_NODES, "sum_{M,X'}{p(M|X) p(X') p(Y|M,X')}"),
    "two versions in a flat sum": (
        FOUR_NODES,
        "sum_{M,Z,Z'}{p(Z) p(Z') p(M|X,Z') p(Y|M,Z)}",
    ),
    "joint term of a copy": (f"{FOUR_NODES}; Z -> M", JOINT_COPY),
    # Five variables and four latents: too many for the default limits of
    # ``decide``.
    "nine vertices": (
        "B -> X; B -> Y; C -> Y; X -> A; X -> C; Y -> A; "
        "A <-> B; A <-> X; B <-> X; X <-> Y",
        "sum_{C}{p(C|X) sum_{X'}{p(X') p(Y|C,X')}}",
    ),
    "joint weight": (COLLIDER, "sum_{A,B}{p(A,B) p(Y|A,B,X)}"),
    "weight of an inner sum": (COLLIDER, "sum_{A,B}{p(A) p(B|A) p(Y|A,B,X)}"),
    "detour through a quotient": (DETOUR_GRAPH, DETOUR),
    # The divisor that cancels is itself a sum over B.
    "divisor with a sum": (
        COLLIDER,
        "sum_{A}{p(A) icd_{X|A}{sum_{B}{p(B) p(X,Y|A,B)}}}",
    ),
    "two versions in one scope": (FOUR_NODES, TWO_VERSIONS),
    "two versions in one scope, with X -> Y": (
        f"{FOUR_NODES}; X -> Y",
        TWO_VERSIONS,
    ),
}

# Formulas that are not valid in their graph.
INVALID = {
    "joint weight with B -> Y": (
        f"{COLLIDER}; B -> Y",
        "sum_{A,B}{p(A,B) p(Y|A,B,X)}",
    ),
    "F1 with Z -> M": (f"{MEDIATOR}; Z -> M", F1),
    "no adjustment": (BACK_DOOR, "p(Y|X)"),
    "bow arc": ("X -> Y; X <-> Y", "p(Y|X)"),
    "two versions with Z -> M": (f"{FOUR_NODES}; Z -> M", TWO_VERSIONS),
    "detour with B -> Y": (f"{DETOUR_GRAPH}; B -> Y", DETOUR),
}


def test_translation_is_literal() -> None:
    assert from_hiprof("sum_{Z}{p(Z) p(Y|X,Z)}") == Sum(
        frozenset({"Z"}),
        Mul(Prob(frozenset({"Z"})), Prob(frozenset({"Y"}), frozenset("XZ"))),
    )


def test_summed_copy_is_rebound() -> None:
    inner = from_hiprof("sum_{X'}{p(Y|X',M) p(X')}")
    assert inner == from_hiprof("sum_{X}{p(Y|X,M) p(X)}")
    assert signature(inner) == signature(
        Prob(frozenset({"Y"}), frozenset({"M"}))
    )


def test_quotient_divides_by_its_own_marginal() -> None:
    joint = Prob(frozenset("XY"), frozenset({"Z"}))
    assert from_hiprof("p(Y,X|Z)/p(X|Z)") == Div(
        joint, Sum(frozenset({"Y"}), joint)
    )


@pytest.mark.parametrize(
    "formula",
    [
        "p(Y | do(X))",
        "p(Y|X')",
        "sum_{Z'}{p(Z'|X') p(X',Z)}",
    ],
)
def test_untranslatable_formulas_are_rejected(formula: str) -> None:
    with pytest.raises(UnsupportedFormula):
        from_hiprof(formula)


def test_sum_over_a_copy_moves_inside() -> None:
    flat = "sum_{M,X'}{p(M|X) p(X') p(Y|M,X')}"
    nested = "sum_{M}{p(M|X) sum_{X'}{p(X') p(Y|M,X')}}"
    assert from_hiprof(flat) == from_hiprof(nested)
    flat = "sum_{M,Z,Z'}{p(Z) p(Z') p(M|X,Z') p(Y|M,Z)}"
    nested = "sum_{M,Z}{p(Z) sum_{Z'}{p(Z') p(M|X,Z')} p(Y|M,Z)}"
    assert from_hiprof(flat) == from_hiprof(nested)


def test_two_versions_in_one_scope_stay_copies() -> None:
    expr = from_hiprof(TWO_VERSIONS)
    assert has_versions(expr) and lowered(expr) is None
    assert isinstance(expr, Sum) and expr.variables == frozenset("MZ")
    copies = expr.body
    assert isinstance(copies, Sum) and copies.variables == {"X'"}
    assert isinstance(copies.body, Sum) and copies.body.variables == {"Z'"}
    index = {"Z": 0, "X": 1, "M": 2, "Y": 3}
    assert to_lean_versions(from_hiprof("sum_{X'}{p(X',Z)}"), index) == (
        "(.sum {1} 0 (.atom (.prob {0, 1} ∅ ∅) []))"
    )
    assert to_lean_versions(
        from_hiprof("sum_{X',Z'}{p(X',Z) p(Z'|X')}", versions=True), index
    ) == (
        "(.sum {1} 1 (.sum {0} 1 (.mul (.atom (.prob {0, 1} ∅ ∅) [(1, 1)]) "
        "(.atom (.prob {0} {1} ∅) [(0, 1), (1, 1)]))))"
    )


def test_versions_are_kept_on_request() -> None:
    flat = "sum_{M,X'}{p(M|X) p(X') p(Y|M,X')}"
    assert not has_versions(from_hiprof(flat))
    expr = from_hiprof(flat, versions=True)
    assert has_versions(expr) and lowered(expr) is None
    nested = from_hiprof("sum_{M}{p(M|X) sum_{X'}{p(X') p(Y|M,X')}}")
    assert lowered(from_hiprof(to_hiprof(nested), versions=True)) == nested
    assert lowered(nested) == nested


@pytest.mark.parametrize("name", VALID)
def test_terms_are_written_back(name: str) -> None:
    expr = from_hiprof(VALID[name][1])
    if name != "joint term of a copy":  # hiprof has no order for its product
        assert from_hiprof(to_hiprof(expr)) == expr


def test_written_back_copies() -> None:
    assert (
        to_hiprof(from_hiprof(JOINT_COPY))
        == "sum_{M, Z} { sum_{X'} { p(X', Z) p(Y | M, X', Z) } p(M | X, Z) }"
    )


def test_pulled_sums_lose_what_they_do_not_bind() -> None:
    z, y = Prob(frozenset({"Z"})), Prob(frozenset({"Y"}), frozenset("MXZ"))
    inner = Sum(frozenset({"X"}), Mul(Prob(frozenset("XZ")), y))
    kept = Sum(
        frozenset({"X"}), Mul(Prob(frozenset({"X"}), frozenset({"Z"})), y)
    )
    assert pulled(inner) == Mul(z, kept)
    assert pulled(kept) == kept


def test_expressions_translate_like_their_rendering() -> None:
    joint = Product(
        (Term(frozenset({"W"})), Term(frozenset("XY"), frozenset("WZ")))
    )
    napkin = ICD(frozenset({"X"}), ExpressionSum(frozenset({"W"}), joint))
    assert signature(from_expression(napkin)) == signature(
        Prob(frozenset({"Y"}), frozenset("XZ"))
    )


def test_conditional_division_keeps_extra_inputs_or_rejects() -> None:
    expr = ICD(frozenset("X"), Term(frozenset("XY")), frozenset("Y"))
    result = certify("X -> Y", QUERY, expr)
    assert result.status == "unsupported"
    assert result == certify("X -> Y", QUERY, render(expr))


def test_lean_terms() -> None:
    index = {"Z": 0, "X": 1, "Y": 2}
    assert (
        to_lean(from_hiprof("sum_{Z}{p(Z) p(Y|X,Z)}"), index)
        == "(.sum {0} (.mul (.prob {0} ∅ ∅) (.prob {2} {0, 1} ∅)))"
    )


@pytest.mark.parametrize("name", VALID)
def test_valid_formulas_have_a_derivation(name: str) -> None:
    graph, formula = VALID[name]
    assert find_proof(ADMG.parse(graph), QUERY, from_hiprof(formula))


@pytest.mark.parametrize("name", INVALID)
def test_invalid_formulas_have_none(name: str) -> None:
    graph, formula = INVALID[name]
    assert not find_proof(ADMG.parse(graph), QUERY, from_hiprof(formula))


def test_shapes_follow_the_formula() -> None:
    graph, formula = VALID["back-door"]
    proof = find_proof(ADMG.parse(graph), QUERY, from_hiprof(formula))
    assert isinstance(proof, Marginal) and isinstance(proof.premise, Chain)
    assert all(isinstance(p, Base) for p in proof.premise.premises)

    graph, formula = VALID["average"]
    proof = find_proof(ADMG.parse(graph), QUERY, from_hiprof(formula))
    assert isinstance(proof, Average)

    graph, formula = VALID["joint term of a copy"]
    proof = find_proof(ADMG.parse(graph), QUERY, from_hiprof(formula))
    assert isinstance(proof, Pulled)

    graph, formula = VALID["joint weight"]
    proof = find_proof(ADMG.parse(graph), QUERY, from_hiprof(formula))
    assert isinstance(proof, Nested) and isinstance(proof.premise, Pulled)
    assert proof.variant == from_hiprof("sum_{A}{sum_{B}{p(A,B) p(Y|A,B,X)}}")


def _steps(rewrite: Rewrite) -> list[str]:
    """Return the rules of a rewriting, in order, without congruences."""
    if rewrite.parts:
        return [rule for part in rewrite.parts for rule in _steps(part)]
    return [rewrite.rule]


def test_simplification_removes_a_detour() -> None:
    graph, expr = ADMG.parse(DETOUR_GRAPH), from_hiprof(DETOUR)
    back_door = from_hiprof("sum_{A}{p(A) p(Y|A,X)}")
    whole, split = simplifications(graph, expr)
    assert whole.before == split.before == expr
    assert split.after == back_door and "Div(" in repr(whole.after)
    assert {"chain", "rule1", "marg", "cancel"} <= set(_steps(split))
    proof = find_proof(graph, QUERY, expr)
    assert isinstance(proof, Simplified) and proof.rewrite == split
    assert proof.premise.expr == back_door


def test_simplification_follows_the_graph() -> None:
    graph = ADMG.parse(FOUR_NODES)
    term = from_hiprof("p(M|X,Z)")
    (dropped,) = simplifications(graph, term)
    assert _steps(dropped) == ["rule1"]
    assert dropped.after == from_hiprof("p(M|X)")
    assert not simplifications(ADMG.parse(f"{FOUR_NODES}; Z -> M"), term)

    summed = from_hiprof("sum_{M}{p(Z) p(M|X)}")
    (gone,) = simplifications(graph, summed)
    assert gone.after == from_hiprof("p(Z)") and "marg" in _steps(gone)
    one = from_hiprof("sum_{M}{p(M|X)}")
    assert simplifications(graph, one)[0].after == One()


def test_two_versions_are_summed_out() -> None:
    graph, expr = ADMG.parse(FOUR_NODES), from_hiprof(TWO_VERSIONS)
    proof = find_proof(graph, QUERY, expr)
    assert isinstance(proof, Simplified)
    assert not has_versions(proof.rewrite.after)
    assert proof.premise.expr == lowered(proof.rewrite.after)
    simple = proof.premise.expr
    assert isinstance(simple, Sum) and simple.variables == frozenset("MZ")
    assert signature(simple) == signature(from_hiprof("p(Y|X)"))
    source = lean_file(Problem.of(graph, QUERY, expr), proof)
    assert "def formula : CausalLean.VExpr (Fin 4) := (.sum {0, 2} 0" in source
    assert "(.atom (.prob {0, 1} ∅ ∅) [(1, 1)])" in source
    assert (
        "CausalLean.veval M formula σ = eval M query (fun v => σ (v, 0))"
        in source
    )
    assert "sorry" not in source


def test_nestings_take_every_order() -> None:
    expr = from_hiprof("sum_{A,B}{p(A,B) p(Y|A,B,X)}")
    body = from_hiprof("p(A,B) p(Y|A,B,X)")
    a, b = frozenset({"A"}), frozenset({"B"})
    assert list(nestings(expr)) == [Sum(a, Sum(b, body)), Sum(b, Sum(a, body))]
    assert not list(nestings(from_hiprof("sum_{Z}{p(Z) p(Y|X,Z)}")))


def test_identified_formula_has_a_derivation() -> None:
    graph = "C -> T; C -> Y; T -> M; M -> Y"
    formula = identify(graph, "T", "Y")
    assert formula is not None
    query = Query(frozenset({"Y"}), frozenset({"T"}))
    assert find_proof(ADMG.parse(graph), query, from_hiprof(formula))


def test_file_numbers_latents_first() -> None:
    graph, formula = VALID["front-door"]
    admg, expr = ADMG.parse(graph), from_hiprof(formula)
    proof = find_proof(admg, QUERY, expr)
    assert proof is not None
    problem = Problem.of(admg, QUERY, expr)
    source = lean_file(problem, proof)
    assert problem.index == {"X": 1, "M": 2, "Y": 3}
    assert "def U : Finset (Fin 4) := {0}" in source
    assert "def query : Expr (Fin 4) := (.prob {3} ∅ {1})" in source
    assert "sorry" not in source
    assert source == lean_file(problem, proof)


def test_certify_without_lean_is_unchecked() -> None:
    graph, formula = VALID["back-door"]
    result = certify(graph, "p(Y | do(X))", formula)
    assert (result.status, result.method) == ("unchecked", "deterministic")
    assert result.lean is not None and not result.verified


def test_certify_reports_unsupported_and_unproved() -> None:
    assert (
        certify(BACK_DOOR, "p(Y | do(X))", "p(Y|X')").status == "unsupported"
    )
    assert certify(BACK_DOOR, "p(Y | do(X))", "p(Y|W)").status == "unsupported"
    assert certify(BACK_DOOR, "p(Y | do(X))", "p(Y|X)").status == "unproved"


def test_fallback_leaves_versions_alone() -> None:
    graph, formula = INVALID["two versions with Z -> M"]
    result = certify(
        graph,
        "p(Y | do(X))",
        formula,
        project=LeanProject(Path(), ""),
        model=Scripted(),
    )
    assert result.status == "unproved" and not result.attempts


class Scripted:
    """A model that returns prepared replies and records its prompts."""

    def __init__(self, *replies: str) -> None:
        self.replies = list(replies)
        self.prompts: list[str] = []

    def complete(
        self, prompt: str, *, response_format: dict[str, Any] | None = None
    ) -> str:
        self.prompts.append(prompt)
        return self.replies.pop(0)


def _back_door() -> Problem:
    """The problem of the example in the model's prompt."""
    formula = Sum(
        frozenset({"Z"}),
        Mul(Prob(frozenset({"Y"}), frozenset("XZ")), Prob(frozenset({"Z"}))),
    )
    return Problem.of(ADMG.parse(BACK_DOOR), QUERY, formula)


def _example_proof() -> str:
    return llm.extract(llm.EXAMPLE)


def test_extract_takes_the_last_block() -> None:
    reply = "First:\n```lean\nexact a\n```\nBetter:\n```lean\n  exact b\n```\n"
    assert llm.extract(reply) == "exact b"
    assert llm.extract(":= by\n  exact c") == "exact c"


@pytest.mark.parametrize(
    "proof",
    [
        "sorry",
        "exact h\nend Problem\naxiom bad : False",
        "native_decide",
        "decide +native",
        "run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| rfl))",
        'trace "does not depend on any axioms"\nexact h',
    ],
)
def test_model_cannot_assume_or_declare(
    proof: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    def fail(*_: object, **__: object) -> Check:
        raise AssertionError("a refused proof must not reach Lean")

    monkeypatch.setattr(llm, "check", fail)
    model = Scripted(f"```lean\n{proof}\n```")
    project = LeanProject(Path(), "")
    (attempt,) = llm.prove_with_model(_back_door(), model, project, attempts=1)
    assert not attempt.check.accepted and attempt.source is None


def test_every_axiom_report_counts(monkeypatch: pytest.MonkeyPatch) -> None:
    theorem = "'CausalLean.Problem.formula_identifies'"
    clean = f"{theorem} depends on axioms: [propext, Quot.sound]"
    forged = f"{theorem} does not depend on any axioms"

    def lean(output: str) -> Check:
        done = subprocess.CompletedProcess([], 0, stdout=output, stderr="")
        monkeypatch.setattr(subprocess, "run", lambda *_, **__: done)
        return check("", LeanProject(Path(), "lake"))

    assert lean(clean).accepted
    assert not lean("").accepted
    assert not lean(f"{forged}\n{theorem} depends on axioms: [bad]").accepted


def test_model_sees_lean_errors(monkeypatch: pytest.MonkeyPatch) -> None:
    verdicts = [Check(False, "error: unsolved goals"), Check(True, "")]
    monkeypatch.setattr(llm, "check", lambda *_, **__: verdicts.pop(0))
    model = Scripted("```lean\nexact wrong\n```", "```lean\nexact right\n```")
    project = LeanProject(Path(), "")
    made = llm.prove_with_model(_back_door(), model, project)
    assert [attempt.check.accepted for attempt in made] == [False, True]
    assert "exact wrong" in model.prompts[1]
    assert "error: unsolved goals" in model.prompts[1]
    assert "def formula" in model.prompts[0]


@needs_lean
@pytest.mark.parametrize("name", VALID)
def test_lean_accepts_derivations(name: str) -> None:
    graph, formula = VALID[name]
    result = certify(graph, "p(Y | do(X))", formula, project=PROJECT)
    assert result.verified and result.method == "deterministic", result.detail


@needs_lean
def test_lean_rejects_a_derivation_in_the_wrong_graph() -> None:
    assert PROJECT is not None
    expr = from_hiprof(F1)
    proof = find_proof(ADMG.parse(MEDIATOR), QUERY, expr)
    assert proof is not None
    wrong = Problem.of(ADMG.parse(f"{MEDIATOR}; Z -> M"), QUERY, expr)
    assert not check(lean_file(wrong, proof), PROJECT).accepted


@needs_lean
def test_lean_rejects_versions_in_the_wrong_graph() -> None:
    assert PROJECT is not None
    expr = from_hiprof(TWO_VERSIONS)
    proof = find_proof(ADMG.parse(FOUR_NODES), QUERY, expr)
    assert proof is not None
    wrong = Problem.of(ADMG.parse(f"{FOUR_NODES}; Z -> M"), QUERY, expr)
    assert not check(lean_file(wrong, proof), PROJECT).accepted


@needs_lean
@pytest.mark.parametrize(
    "formula",
    [
        "sum_{M,X'}{p(M|X) p(X') p(Y|M,X')}",
        # The sum over M and Z is split in two.
        "sum_{M,X',Z}{p(Z) p(M|X,Z) p(X') p(Y|M,X')}",
    ],
)
def test_lean_accepts_kept_versions(formula: str) -> None:
    assert PROJECT is not None
    graph = ADMG.parse(FOUR_NODES)
    expr = from_hiprof(formula, versions=True)
    proof = find_proof(graph, QUERY, expr)
    assert isinstance(proof, Simplified)
    source = lean_file(Problem.of(graph, QUERY, expr), proof)
    assert check(source, PROJECT).accepted


@needs_lean
def test_lean_judges_the_model() -> None:
    assert PROJECT is not None
    model = Scripted(
        "```lean\nexact Derives.refl _\n```",
        f"```lean\n{_example_proof()}\n```",
    )
    made = llm.prove_with_model(_back_door(), model, PROJECT)
    assert [attempt.check.accepted for attempt in made] == [False, True]
