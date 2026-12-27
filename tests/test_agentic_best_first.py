import json
import sys
from dataclasses import asdict
from unittest.mock import Mock

import pytest

from formula_search.agentic.best_first import __main__ as best_first
from formula_search.agentic.best_first import run
from formula_search.agentic.evaluation import RunResult
from formula_search.agentic.problem import parse_problem


def test_switch_branches_submit_twice_and_keep_every_other_move():
    graph, query = parse_problem("Z -> X; X -> Y", "p(Y | do(X))")
    crude = "p(Y | X)"
    adjusted = "sum_{Z} { p(Z) p(Y | X, Z) }"
    states = []
    choices = []

    def complete(prompt, *, response_format):
        state = json.loads(prompt)
        states.append(state)
        options = state["options"]
        ids = [o["id"] for o in options]
        schema = response_format["json_schema"]["schema"]
        assert ids == schema["properties"]["move"]["enum"]
        if choices:
            old = {o["id"] for o in states[-2]["options"]}
            assert old - {choices[-1]} <= set(ids)
            assert choices[-1] not in ids

        # Open both root branches before submitting the first one's proof.
        if len(states) <= 2:
            target = (crude, "p(Y | X, Z)")[len(states) - 1]
            chosen = next(
                o
                for o in options
                if o["parent_id"] == 0
                and o["rule"] == "base"
                and o["equivalent_query"] == target
            )
        else:
            which = len(states) - 3
            chosen = next(
                o
                for o in options
                if o["parent_id"] == choices[which]
                and o["rule"] == "submit"
                and o["formula"] == (crude, adjusted)[which]
            )
        choices.append(chosen["id"])
        return json.dumps({"move": chosen["id"]})

    model = Mock()
    model.complete.side_effect = complete
    result = run(graph, query, 4, model=model, option_seed=3)
    assert isinstance(result, RunResult)
    assert [s["moves_remaining"] for s in states] == [4, 3, 2, 1]
    assert [s["known_formulas"] for s in states] == [[], [], [], [crude]]
    assert result.verified_formulas == [crude, adjusted]
    assert [p["status"] for p in result.proposals] == ["accepted", "accepted"]
    for verdict in result.proposals:
        assert verdict["formula"] in verdict["derivation"]
    assert set(asdict(result)) == {"proposals", "verified_formulas"}


def test_displayed_partial_formula_preserves_unresolved_interventions():
    graph, query = parse_problem(
        "Z -> X; Z -> Y; X -> M; M -> Y", "p(Y | do(X))"
    )
    route = iter(
        [
            ("marginalization", ["p(Y, Z | do(X))"]),
            ("chain rule", ["p(Y | do(X))", "p(Z | do(X), Y)"]),
        ]
    )
    equations = []

    def complete(prompt, **kwargs):
        rule, premises = next(route)
        move = next(
            option
            for option in json.loads(prompt)["options"]
            if option["rule"] == rule and option["premises"] == premises
        )
        equations.append(move["resulting_equation"])
        return json.dumps({"move": move["id"]})

    model = Mock()
    model.complete.side_effect = complete
    run(graph, query, 2, model=model, option_seed=0)
    assert equations == [
        "p(Y | do(X)) = Marginalize[Z](UNRESOLVED[p(Y, Z | do(X))])",
        "p(Y | do(X)) = Marginalize[Z]((UNRESOLVED[p(Y | do(X))]) * "
        "(UNRESOLVED[p(Z | do(X), Y)]))",
    ]


def test_seeded_menu_order_and_budget_before_submission():
    graph, query = parse_problem("X -> Y; Z -> Y", "p(Y | do(X))")
    menus = []

    def choose(prompt, **kwargs):
        options = json.loads(prompt)["options"]
        menus.append([o["id"] for o in options])
        return json.dumps({"move": options[0]["id"]})

    model = Mock()
    model.complete.side_effect = choose
    for seed in (1, 2, 1):
        assert (
            run(graph, query, 1, model=model, option_seed=seed) == RunResult()
        )
    assert menus[0] == menus[2]
    assert menus[0] != menus[1]
    assert set(menus[0]) == set(menus[1])


def test_model_cannot_select_an_unoffered_move():
    graph, query = parse_problem("X -> Y", "p(Y | do(X))")
    model = Mock()
    model.complete.return_value = '{"move": 999}'
    with pytest.raises(ValueError, match="not offered"):
        run(graph, query, 1, model=model)


@pytest.mark.parametrize(
    "reply", ['{"move": true}', '{"move": "1"}', '{"keep": [1]}']
)
def test_model_must_return_one_integer_move(reply):
    graph, query = parse_problem("X -> Y", "p(Y | do(X))")
    model = Mock()
    model.complete.return_value = reply
    with pytest.raises(ValueError):
        run(graph, query, 1, model=model)


def test_cli_scores_only_verified_formulas(monkeypatch, capsys):
    graph = "X -> Y; Z -> Y"
    query = "p(Y | do(X))"
    crude = "p(Y | X)"
    adjusted = "sum_{Z} { p(Z) p(Y | X, Z) }"
    result = RunResult()
    for formula in (crude, adjusted):
        result.record(
            {"formula": formula, "status": "accepted", "derivation": ""}
        )
    result.record({"formula": "p(Y)", "status": "falsified", "derivation": ""})
    monkeypatch.setattr(best_first, "run", lambda *args, **kwargs: result)
    monkeypatch.setattr(
        sys, "argv", ["best_first", "--graph", graph, "--query", query]
    )

    best_first.main()

    report = json.loads(capsys.readouterr().out)
    assert report["config"]["problem"]["query"] == "p(Y | do(X))"
    assert report["config"]["problem"]["graph"]
    assert report["verified_formulas"] == [crude, adjusted]
    assert report["baseline_formula"] == adjusted
    assert len(report["library_formulas"]) == 4
    assert [r["formula"] for r in report["library_distances"]] == [
        crude,
        adjusted,
    ]
    assert all(
        sorted(r["distances"].values()) == [0.0, 0.0, 0.5, 0.5]
        for r in report["library_distances"]
    )
    assert report["mean_pairwise_distance"] == 0.5
    assert report["mean_pairwise_distance_with_baseline"] == pytest.approx(
        1 / 3
    )
