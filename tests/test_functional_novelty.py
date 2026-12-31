import json
from unittest.mock import Mock, patch

import pytest
from id_formulas import EnumerationLimitError

from experiments.established_papers.extract_shapes import extract_run
from formula_search.agentic.evaluation import RunResult
from formula_search.baselines.library import load_library
from formula_search.hiprof_to_expr import to_expr
from formula_search.novelty import filter_novel
from formula_search.pipeline import PipelineInput, Problem, SearchMethod, run
from linear_id.dictionary import PROCEDURES

GRAPH = "Z -> X; Z -> Y; X -> M; M -> Y"
TARGET = "p(Y | do(X))"
KNOWN = "sum_{Z} { p(Y | X, Z) p(Z) }"
NEW = "sum_{M, Z} { p(Y | M, X, Z) p(M | X) p(Z) }"
REWRITE = "sum_{M, X', Z} { p(Y | M, X, Z) p(M | X) p(X') p(Z | X') }"


def test_bayes_rewrite_of_library_formula_is_filtered():
    problem = Problem.parse("X -> Y", TARGET)
    result = run(PipelineInput(problem, SearchMethod.ENUMERATION))
    assert result.verified_formulas == [
        "p(Y | X)",
        "icd_{X |} { p(X | Y) p(Y) }",
    ]
    assert result.novelty.library_matches == [1, 2]
    assert not result.novelty.novel_classes
    assert extract_run(result.to_dict())["formulas"] == []


@pytest.mark.parametrize(
    "method", [SearchMethod.ONE_STEP, SearchMethod.BEST_FIRST]
)
def test_both_agents_use_one_filter_and_preserve_every_submission(method):
    problem = Problem.parse(GRAPH, TARGET)
    formulas = [KNOWN, NEW, REWRITE, NEW]
    model = Mock()
    model.complete.return_value = json.dumps(
        [{"formula": f} for f in formulas]
    )
    with patch(
        "formula_search.agentic.best_first.__main__.run",
        return_value=RunResult(verified_formulas=formulas),
    ):
        result = run(PipelineInput(problem, method), model=model)
    saved = json.loads(result.to_json())
    assert saved["verified_formulas"] == formulas
    assert saved["functional_baseline"] == list(PROCEDURES)
    assert len(PROCEDURES) == 9
    assert saved["library_matches"] == [1]
    assert saved["novel_classes"] == [[2, 3, 4]]
    assert saved["unchecked_formulas"] == []
    assert len(saved["distances"]["pairwise_distances"]) == 6
    shapes = extract_run(saved)["formulas"]
    assert [r["index"] for r in shapes] == [2, 3, 4]
    assert len({r["shape"] for r in shapes}) == 2


def test_legacy_search_is_filtered_on_read():
    saved = {
        "config": {"problem": {"graph": GRAPH, "query": TARGET}},
        "verified_formulas": [NEW, KNOWN],
    }
    assert [r["index"] for r in extract_run(saved)["formulas"]] == [1]


def test_unavailable_library_does_not_make_candidates_novel():
    problem = Problem.parse("X -> Y", TARGET)
    with patch("id_formulas.identify", side_effect=EnumerationLimitError):
        result = run(PipelineInput(problem, SearchMethod.ENUMERATION))
    assert not result.novelty.novel_classes
    assert not result.novelty.library_matches
    assert len(result.novelty.unchecked_formulas) == 2
    assert extract_run(result.to_dict())["formulas"] == []


def test_unsupported_copies_do_not_hide_other_candidates():
    problem = Problem.parse(GRAPH, TARGET)
    library = load_library(problem.graph, problem.query)
    with patch(
        "formula_search.novelty.to_expr",
        side_effect=[ValueError("overlap"), to_expr(NEW)],
    ):
        result = filter_novel(problem, [(1, "unsupported"), (2, NEW)], library)
    assert result.unchecked_formulas == [{"index": 1, "reason": "overlap"}]
    assert result.novel_classes == [[2]]


@pytest.mark.parametrize("failure", [RuntimeError, ArithmeticError])
def test_failed_solver_preserves_direct_matches_and_reports_unknowns(failure):
    problem = Problem.parse(GRAPH, TARGET)
    library = load_library(problem.graph, problem.query)
    with patch(
        "formula_search.novelty.span_solve", side_effect=failure("solver")
    ):
        result = filter_novel(problem, [(1, NEW), (2, KNOWN)], library)
    assert result.library_matches == [2]
    assert result.unchecked_formulas == [{"index": 1, "reason": "solver"}]
    assert not result.novel_classes
