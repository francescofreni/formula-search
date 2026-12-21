"""Offline contracts for the optional Unsloth/TRL training integration."""

import json
import sys
from dataclasses import replace
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import Mock

import pytest

from post_training import ModelConfig, TrainingConfig, train, validate
from post_training.backend import build_trainer
from post_training.data import check_prompt_lengths, load_data
from post_training.rewards import checked_reward, exact_answer, load_rewards


@pytest.fixture
def config(tmp_path):
    data = tmp_path / "train.jsonl"
    data.write_text(json.dumps({"prompt": "2+3?", "answer": "5"}) + "\n")
    return TrainingConfig(
        ModelConfig("organization/model"),
        data,
        tmp_path / "output",
        reward_functions=("post_training.rewards:exact_answer",),
    )


def test_config_paths_and_offline_validation(config, tmp_path):
    raw = config.to_dict()
    raw.update(train_file="train.jsonl", output_dir="output")
    raw["model"]["name_or_path"] = "./downloaded-model"
    path = tmp_path / "config.json"
    path.write_text(json.dumps(raw))
    loaded = TrainingConfig.from_file(path)
    assert loaded.model.name_or_path == str(tmp_path / "downloaded-model")
    assert loaded.train_file == config.train_file
    report = validate(loaded)
    assert report["training_examples"] == 1
    assert report["method"] == "grpo"
    assert report["effective_batch_size"] == 4
    assert report["token_lengths_checked"] is False
    assert not loaded.output_dir.exists()
    raw["model"]["name_or_path"] = "organization/model"
    path.write_text(json.dumps(raw))
    assert (
        TrainingConfig.from_file(path).model.name_or_path
        == "organization/model"
    )
    raw["typo"] = 1
    path.write_text(json.dumps(raw))
    with pytest.raises(ValueError, match="Invalid config fields"):
        TrainingConfig.from_file(path)


@pytest.mark.parametrize(
    "changes",
    [
        {"max_steps": True},
        {"warmup_steps": -1},
        {"warmup_steps": 0.1},
        {"learning_rate": float("nan")},
        {"temperature": 0},
        {"beta": -1},
        {"num_generations": 1},
        {"num_generations": 3},
        {"max_prompt_length": 2048},
        {"reward_functions": ("missing_colon",)},
        {"reward_functions": ("a:b", "a:b")},
    ],
)
def test_invalid_training_settings(config, changes):
    with pytest.raises(ValueError):
        replace(config, **changes)


def test_metadata_is_preserved_and_schema_must_match(config):
    row = {"prompt": "Find a formula", "graph": "X -> Y", "target": "Y"}
    config.train_file.write_text(json.dumps(row) + "\n")
    assert load_data(config.train_file).rows == [row]
    with config.train_file.open("a") as stream:
        stream.write(json.dumps({"prompt": "Other", "answer": "5"}))
    with pytest.raises(ValueError, match="same columns"):
        load_data(config.train_file)


@pytest.mark.parametrize(
    "row",
    [
        {"prompt": ""},
        {"prompt": [{"role": "assistant", "content": "answer"}]},
        {"prompt": "valid", "completions": []},
        {"prompt": "valid", "completion": "would be dropped"},
        {"prompt": "valid", "log_metric": "would be overwritten"},
        {"prompt": "valid", "log_extra": "would be overwritten"},
        {"prompt": [{"role": "user", "content": 42}]},
    ],
)
def test_bad_rows_are_not_silently_dropped(config, row):
    config.train_file.write_text(json.dumps(row))
    with pytest.raises(ValueError):
        load_data(config.train_file)


def test_reward_alignment_and_text_or_chat_completions():
    reward = checked_reward(
        load_rewards(("post_training.rewards:exact_answer",))[0]
    )
    assert reward(
        completions=[
            "<answer>5</answer>",
            [{"role": "assistant", "content": "<answer>4</answer>"}],
        ],
        answer=["5", "5"],
        prompts=["question"] * 2,
    ) == [1.0, 0.0]
    with pytest.raises(ValueError, match="nonempty strings"):
        exact_answer(["no answer"], [None])
    with pytest.raises(ValueError, match="align"):
        exact_answer(["<answer>5</answer>"], [])


@pytest.mark.parametrize(
    "scores", [[], [1, 2], [float("nan")], [True], [None]]
)
def test_reward_wrapper_rejects_invalid_scores(scores):
    def invalid(**kwargs):
        return scores

    with pytest.raises(ValueError):
        checked_reward(invalid)(completions=["text"])


@pytest.fixture
def training_libraries(monkeypatch):
    """Fakes record actual backend arguments without CUDA/model downloads."""
    monkeypatch.setenv("WORLD_SIZE", "1")
    tokenizer = Mock(pad_token=None, eos_token="<eos>")
    tokenizer.return_value = {"input_ids": [1, 2, 3]}
    tokenizer.apply_chat_template.return_value = "templated prompt"
    model = SimpleNamespace(config=SimpleNamespace(_commit_hash="abc123"))
    loader = Mock()
    loader.from_pretrained.return_value = model, tokenizer
    loader.get_peft_model.return_value = model
    monkeypatch.setitem(
        sys.modules,
        "unsloth",
        SimpleNamespace(
            FastLanguageModel=loader,
            is_bfloat16_supported=lambda: True,
        ),
    )
    monkeypatch.setitem(
        sys.modules,
        "torch",
        SimpleNamespace(
            cuda=SimpleNamespace(is_available=lambda: True),
        ),
    )
    monkeypatch.setitem(
        sys.modules,
        "datasets",
        SimpleNamespace(
            Dataset=SimpleNamespace(from_list=lambda rows: rows),
        ),
    )
    monkeypatch.setitem(
        sys.modules, "transformers", SimpleNamespace(set_seed=Mock())
    )

    class Args(SimpleNamespace):
        __dataclass_fields__ = {"max_prompt_length": None}

    def make_trainer(**kwargs):
        trainer = SimpleNamespace(**kwargs)
        trainer.train = Mock(
            return_value=SimpleNamespace(metrics={"train_loss": 0.25})
        )
        trainer.save_model = Mock(side_effect=lambda path: Path(path).mkdir())
        trainer.save_state = Mock()
        return trainer

    factory = Mock(side_effect=make_trainer)
    monkeypatch.setitem(
        sys.modules,
        "trl",
        SimpleNamespace(
            GRPOConfig=Args,
            GRPOTrainer=factory,
        ),
    )
    return SimpleNamespace(
        loader=loader, tokenizer=tokenizer, factory=factory, Args=Args
    )


@pytest.mark.parametrize("warmup_steps", [0, 10])
def test_grpo_wiring_preserves_metadata_and_explicit_objective(
    config, training_libraries, warmup_steps
):
    config = replace(config, warmup_steps=warmup_steps)
    trainer = build_trainer(config, load_data(config.train_file))
    assert trainer.args.loss_type == "grpo"
    assert trainer.args.warmup_steps == warmup_steps
    assert trainer.args.scale_rewards == "group"
    assert trainer.args.num_generations == 4
    assert trainer.args.max_prompt_length == 1024
    assert trainer.args.use_vllm is True
    assert trainer.args.remove_unused_columns is False
    assert trainer.train_dataset[0]["answer"] == "5"
    assert trainer.reward_funcs[0](
        completions=["<answer>5</answer>"], answer=["5"]
    ) == [1.0]
    assert (
        training_libraries.loader.from_pretrained.call_args.kwargs[
            "fast_inference"
        ]
        is True
    )
    assert training_libraries.tokenizer.pad_token == "<eos>"
    assert training_libraries.tokenizer.padding_side == "left"
    trainer.train.assert_not_called()


def test_new_trl_prompt_limit_and_non_vllm_path(config, training_libraries):
    training_libraries.Args.__dataclass_fields__ = {}
    config = replace(config, model=replace(config.model, fast_inference=False))
    trainer = build_trainer(config, load_data(config.train_file))
    assert not hasattr(trainer.args, "max_prompt_length")
    assert trainer.args.use_vllm is False
    training_libraries.tokenizer.return_value = {"input_ids": [1] * 1025}
    with pytest.raises(ValueError, match="shorten it explicitly"):
        build_trainer(config, load_data(config.train_file))


def test_chat_length_check_includes_generation_prefix(training_libraries):
    tokenizer = training_libraries.tokenizer
    messages = [{"role": "user", "content": "question"}]
    check_prompt_lengths([{"prompt": messages}], tokenizer, 10)
    tokenizer.apply_chat_template.assert_called_once_with(
        messages,
        tokenize=False,
        add_generation_prompt=True,
    )
    tokenizer.assert_called_once_with(
        "templated prompt", add_special_tokens=False
    )


def test_run_saves_artifacts_and_refuses_overwrite(config, training_libraries):
    result = train(config)
    assert result.adapter_dir.is_dir()
    manifest = json.loads((result.output_dir / "manifest.json").read_text())
    assert manifest["resolved_model_revision"] == "abc123"
    assert manifest["reward_functions"] == [
        "post_training.rewards:exact_answer"
    ]
    assert manifest["data_sha256"] == load_data(config.train_file).sha256
    assert json.loads((result.output_dir / "metrics.json").read_text()) == {
        "train_loss": 0.25
    }
    assert json.loads((result.output_dir / "status.json").read_text()) == {
        "status": "complete"
    }
    training_libraries.tokenizer.save_pretrained.assert_called_once_with(
        str(result.adapter_dir)
    )
    with pytest.raises(FileExistsError):
        train(config)


def test_failure_is_recorded_without_hiding_cause(config, training_libraries):
    training_libraries.factory.side_effect = RuntimeError("training failed")
    with pytest.raises(RuntimeError, match="training failed"):
        train(config)
    assert json.loads((config.output_dir / "status.json").read_text()) == {
        "status": "failed",
        "error_type": "RuntimeError",
    }
    assert not (config.output_dir / "adapter").exists()


def test_direct_rewards_replace_config_callbacks(config, training_libraries):
    def custom(completions, **kwargs):
        return [0.5] * len(completions)

    config = replace(config, reward_functions=("nonexistent:reward",))
    result = train(config, reward_funcs=[custom])
    manifest = json.loads((result.output_dir / "manifest.json").read_text())
    assert manifest["reward_functions"][0].endswith("<locals>.custom")


def test_missing_reward_rejected_before_creating_output(config):
    with pytest.raises(ValueError, match="Supply reward"):
        train(replace(config, reward_functions=()))
    assert not config.output_dir.exists()


def test_plain_prompt_length_counts_special_tokens():
    def tokenize(prompt, *, add_special_tokens):
        return {"input_ids": [1, 2, 3] if add_special_tokens else [2, 3]}

    with pytest.raises(ValueError, match="has 3 tokens"):
        check_prompt_lengths([{"prompt": "two tokens"}], tokenize, 2)
