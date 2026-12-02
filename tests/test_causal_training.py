import json

import pytest

from post_training.branch import BranchEnvironment
from post_training.causal import CausalReward
from post_training.prepare_causal import TRAIN, row


def inputs(data, count):
    return {k: [v] * count for k, v in data.items() if k != "prompt"}


def test_reward_uses_batch_snapshot_then_updates(tmp_path):
    r = row(TRAIN[0], "formula")
    score = CausalReward(tmp_path).score
    baseline = r["baselines"][0]
    other = "sum_{B} { p(B) p(Y | B, X) }"
    answers = [baseline, other, other, "p(Y | X)", "bad syntax"]
    rewards = score([f"<answer>{x}</answer>" for x in answers], **inputs(r, 5))
    assert rewards[0] == 0
    assert rewards[1] == rewards[2] > 0
    assert rewards[3:] == [-1, -1]
    assert score([f"<answer>{other}</answer>"], **inputs(r, 1)) == [0]
    assert (
        json.loads((tmp_path / "discoveries.jsonl").read_text())["formula"]
        == other
    )


def test_minimum_distance_and_invalid_baseline(tmp_path):
    r = row(TRAIN[0], "formula")
    other = "sum_{B} { p(B) p(Y | B, X) }"
    r["baselines"].append(other)
    score = CausalReward(tmp_path).score
    assert score([f"<answer>{other}</answer>"], **inputs(r, 1)) == [0]
    r["baselines"] = ["p(Y | X)"]
    with pytest.raises(ValueError, match="baseline"):
        score(["<answer>bad</answer>"], **inputs(r, 1))


def test_branch_actions_lead_to_certified_terminal_reward(tmp_path):
    reward = CausalReward(tmp_path)
    env = BranchEnvironment(reward)
    r = row(TRAIN[0], "branch", max_cost=2)
    observation = env.reset(**r)
    assert "Completed attempts on this task: 0" in observation
    assert r["baselines"][0] in observation
    assert "Formulas discovered beyond the baselines:\nNone" in observation
    assert "p(B, Y | do(X)) cost 1" in observation
    index = next(
        int(line.split(":")[0])
        for line in observation.splitlines()
        if "marginalization at p(Y | do(X)); p(B, Y | do(X)) cost 1" in line
    )
    assert "Invalid" in env.choose(-1)
    premise = env.choose(index)
    assert "Selected rule: marginalization at p(Y | do(X))" in premise
    assert "Choose a formula for premise 1 of 1: p(B, Y | do(X))" in premise
    final = env.choose(0)
    assert "p(B, Y | do(X)) = " in final
    assert "Choose a final formula for p(Y | do(X))" in final
    assert "Finished" in env.choose(0)
    assert env.formula == "sum_{B} { p(B) p(Y | B, X) }"
    score = reward.score
    assert score([""], environments=[env], **inputs(r, 1))[0] > 0
    next_attempt = env.reset(**r)
    assert "Completed attempts on this task: 1" in next_attempt
    assert (
        "Formulas discovered beyond the baselines:\nsum_{B} { p(B) p(Y | B, X) }"
        in next_attempt
    )
    other_task = env.reset(**row(TRAIN[1], "branch"))
    assert "Completed attempts on this task: 0" in other_task
    assert "Formulas discovered beyond the baselines:\nNone" in other_task
    env.reset(**r)
    assert env.formula is None
    assert score([""], environments=[env], **inputs(r, 1)) == [-1]


def test_archive_registers_all_batch_baselines_before_scoring(tmp_path):
    r = row(TRAIN[0], "formula")
    a = r["baselines"][0]
    b = "sum_{B} { p(B) p(Y | B, X) }"
    args = inputs(r, 2)
    args["baselines"] = [[a], [b]]
    args["graph"][1] = "; ".join(reversed(r["graph"].split("; ")))
    answers = [f"<answer>{v}</answer>" for v in [b, a]]
    assert CausalReward(tmp_path).score(answers, **args) == [0, 0]


def test_causal_preflight_rejects_arithmetic_data():
    from post_training.causal import validate_rows

    with pytest.raises(ValueError, match="Missing causal"):
        validate_rows([{"prompt": "2+3"}], "formula")


def test_pilot_graphs_have_multiple_reachable_proofs():
    from formula_search.derivation import derive
    from post_training.prepare_causal import HELD_OUT

    for task in TRAIN + HELD_OUT:
        assert len(derive(*task, 2)) >= 2


def test_dp_supervision_uses_verified_rollouts_and_masks_as_chat():
    from post_training.demonstrations import examples

    for t in TRAIN:
        demos = examples(row(t, "branch"), "branch")
        assert demos and all(d["messages"][-1]["tool_calls"] for d in demos)
        assert any(
            any(m["role"] == "tool" for m in d["messages"]) for d in demos
        )


def test_branch_preflight_counts_initial_tool_observations(tmp_path):
    from post_training.backend import _check_lengths
    from post_training.config import ModelConfig, TrainingConfig
    from post_training.data import TrainingData

    class Tokenizer:
        def apply_chat_template(self, messages, *, tokenize, **kwargs):
            return [0] * 200 if tokenize and kwargs.get("tools") else "short"

        def __call__(self, *args, **kwargs):
            return {"input_ids": [1]}

    cfg = TrainingConfig(
        ModelConfig("example"),
        tmp_path / "train",
        tmp_path / "run",
        mode="branch",
        max_prompt_length=150,
    )
    with pytest.raises(ValueError, match="Branch options"):
        _check_lengths(
            cfg, TrainingData([row(TRAIN[0], "branch")], "hash"), Tokenizer()
        )


def test_supervised_formula_preflight_requires_chat_and_budget():
    from post_training.causal import validate_rows

    data = row(TRAIN[0], "formula")
    del data["max_cost"]
    with pytest.raises(ValueError, match="max_cost"):
        validate_rows([data], "formula", warmup=True)
    data["prompt"] = "Give a formula"
    with pytest.raises(ValueError, match="chat"):
        validate_rows([data], "formula", warmup=True)
    validate_rows([data], "formula")


def test_final_collection_is_order_independent_and_weights_each_pair_once():
    from itertools import combinations
    from statistics import fmean

    from distance_metric import DistanceConfig, estimate_distance
    from formula_search.evaluator import Task
    from post_training.causal import score_collection

    task = Task("A -> Y; T -> Y; Y -> B", "T", "Y")
    r = row(task, "branch", seed=101, epsilon=0.25, delta=0.1)
    formulas = [
        "p(Y | T)",
        "sum_{A} { p(A) p(Y | A, T) }",
        "icd_{T |} { p(Y) sum_{B} { p(B) p(T | B, Y) } }",
    ]
    with_repeats = [
        None,
        *formulas,
        formulas[0],
        "sum_{B} { p(B, Y | T) }",
        "bad syntax",
    ]
    score = score_collection(r, with_repeats)
    assert score == score_collection(r, reversed(with_repeats))
    assert score == score_collection(r, formulas)
    assert score["distinct_formulas"] == 3
    pair_distances = [
        estimate_distance(
            DistanceConfig(
                include_bidirected=False,
                graph=task.graph,
                target=task.target,
                formulas=pair,
                seed=r["distance_seed"],
                epsilon=r["epsilon"],
                delta=r["delta"],
            )
        ).distance
        for pair in combinations(formulas, 2)
    ]
    assert score["mean_pairwise_distance"] == pytest.approx(
        fmean(pair_distances)
    )
    assert score_collection(r, [None, "bad syntax"])["distinct_formulas"] == 0
    singleton = score_collection(r, [formulas[0], formulas[0]])
    assert singleton["scored_formulas"] == [formulas[0]]
    assert singleton["mean_pairwise_distance"] == 0.0


def test_hidden_common_cause_rejected_before_search_and_scoring(tmp_path):
    from formula_search.evaluator import Task
    from post_training.causal import score_collection, validate_rows

    task = Task("T -> Y; T <-> Y", "T", "Y")
    with pytest.raises(ValueError, match="fully observed DAG"):
        row(task, "branch")
    r = dict(row(TRAIN[0], "branch"), **task._asdict())
    with pytest.raises(ValueError, match="fully observed DAG"):
        validate_rows([r], "branch")
    with pytest.raises(ValueError, match="fully observed DAG"):
        BranchEnvironment().reset(**r)
    with pytest.raises(ValueError, match="fully observed DAG"):
        CausalReward(tmp_path).score([""], **inputs(r, 1))
    with pytest.raises(ValueError, match="fully observed DAG"):
        score_collection(r, [])


def test_reward_and_evaluation_verify_only_observed_dags(
    monkeypatch, tmp_path
):
    from hiprof import HPFalsifier

    from distance_metric import estimator
    from formula_search import evaluator
    from formula_search.graph import ADMG
    from post_training.causal import score_collection

    r = row(TRAIN[0], "branch", epsilon=0.2)
    nodes = ADMG.parse_dag(r["graph"]).nodes
    calls = set()

    def check_dag(graph):
        assert ADMG.parse_dag(graph).nodes == nodes
        calls.add(graph)
        return HPFalsifier(graph)

    monkeypatch.setattr(estimator, "HPFalsifier", check_dag)
    monkeypatch.setattr(evaluator, "HPFalsifier", check_dag)
    alternative = "sum_{B} { p(B) p(Y | B, X) }"
    score = CausalReward(tmp_path).score(
        [f"<answer>{alternative}</answer>"], **inputs(r, 1)
    )[0]
    assert score > 0
    assert score_collection(r, [*r["baselines"], alternative])[
        "mean_pairwise_distance"
    ] == pytest.approx(score)
    assert len(calls) > 1


def test_scale_training_sizes_and_fixed_heldout():
    from collections import Counter

    from experiments.post_training.branch_graphs import (
        FOUR_NODE_SPLIT,
        structure,
    )
    from formula_search.evaluator import Task
    from formula_search.graph import ADMG
    from post_training.data import load_data
    from post_training.prepare_causal import HELD_OUT

    data = FOUR_NODE_SPLIT.parents[1] / "branch-dag-v2/ds"
    train = load_data(data / "train.jsonl").rows
    assert Counter(len(ADMG.parse_dag(r["graph"]).nodes) for r in train) == {
        3: 4,
        4: 16,
        5: 16,
        6: 4,
    }
    assert (data / "test.jsonl").read_bytes() == (
        FOUR_NODE_SPLIT / "test.jsonl"
    ).read_bytes()
    tasks = [
        Task(r["graph"], r["treatment"], r["outcome"])
        for r in train + load_data(data / "test.jsonl").rows
    ]
    structures = {structure(t) for t in tasks}
    assert len(structures) == 52
    assert structures.isdisjoint(structure(t) for t in TRAIN + HELD_OUT)
