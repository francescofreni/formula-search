"""Unsloth model/LoRA loading and TRL GRPO wiring, following the HF course."""

from __future__ import annotations

import os
from collections.abc import Sequence
from functools import partial
from typing import TYPE_CHECKING, Any

from .config import TrainingConfig
from .data import TrainingData, check_prompt_lengths
from .rewards import RewardFunction, checked_reward, load_rewards

if TYPE_CHECKING:
    from .causal import CausalReward


def _model_path(config: TrainingConfig) -> str:
    model_path = config.model.name_or_path
    if (
        config.mode != "custom"
        and config.model.revision
        and not os.path.isdir(model_path)
    ):
        # Pin the actual source snapshot before Unsloth can redirect a Hub identifier.
        from huggingface_hub import snapshot_download

        model_path = snapshot_download(
            repo_id=model_path,
            revision=config.model.revision,
            local_files_only=config.model.local_files_only,
            allow_patterns=[
                "*.json",
                "*.safetensors",
                "*.txt",
                "*.jinja",
                "*.model",
                "*.tiktoken",
                "*.py",
            ],
        )
    return str(model_path)


def _check_lengths(
    config: TrainingConfig, data: TrainingData, tokenizer: Any
) -> None:
    check_prompt_lengths(data.rows, tokenizer, config.max_prompt_length)
    if config.mode != "branch":
        return
    from .branch import BranchEnvironment

    for row in data.rows:
        env = BranchEnvironment()
        observation = env.reset(**row)
        messages = list(row["prompt"])
        messages[-1] = {
            **messages[-1],
            "content": messages[-1]["content"] + observation,
        }
        ids = tokenizer.apply_chat_template(
            messages,
            tools=[env.choose],
            tokenize=True,
            add_generation_prompt=True,
            return_dict=False,
        )
        if len(ids) > config.max_prompt_length:
            raise ValueError(
                "Branch options and tool schema exceed max_prompt_length"
            )


def build_trainer(
    config: TrainingConfig,
    data: TrainingData,
    reward_funcs: Sequence[RewardFunction] | None = None,
    *,
    causal_reward: CausalReward | None = None,
) -> Any:
    """Import Unsloth first; keep GPU dependencies out of offline validation."""
    if int(os.environ.get("WORLD_SIZE", "1")) != 1:
        raise ValueError("Training supports one process/GPU")
    try:
        # Unsloth must patch transformers/TRL before their first import.
        from unsloth import FastLanguageModel, is_bfloat16_supported
    except ImportError as exc:
        raise RuntimeError(
            "Install Unsloth and its training dependencies in the GPU checkout's "
            ".venv (see experiments/post_training/README.md)"
        ) from exc
    import torch
    from datasets import Dataset
    from transformers import set_seed
    from trl import GRPOConfig, GRPOTrainer

    if not torch.cuda.is_available():
        raise RuntimeError("Training requires an allocated CUDA GPU")
    rewards = (
        list(reward_funcs)
        if reward_funcs is not None
        else load_rewards(config.reward_functions)
    )
    environment_options = {}
    branch_args = {}
    if config.mode in {"formula", "branch"}:
        if reward_funcs is not None:
            raise ValueError("Causal modes supply their own novelty reward")
        from .causal import CausalReward

        archive = causal_reward or CausalReward(config.output_dir)
        rewards = [archive.score]
        if config.mode == "branch":
            from .branch import BranchEnvironment

            environment_options["environment_factory"] = partial(
                BranchEnvironment, archive
            )
            branch_args["max_tool_calling_iterations"] = 6
    if not rewards or not all(callable(f) for f in rewards):
        raise ValueError("Supply at least one callable reward function")
    set_seed(config.seed)
    model, tokenizer = FastLanguageModel.from_pretrained(
        model_name=_model_path(config),
        revision=config.model.revision,
        max_seq_length=config.model.max_seq_length,
        load_in_4bit=config.model.load_in_4bit,
        local_files_only=config.model.local_files_only,
        trust_remote_code=False,
        dtype=None,
        device_map={"": 0},
        fast_inference=config.model.fast_inference,
        max_lora_rank=config.model.lora_rank,
        gpu_memory_utilization=config.model.gpu_memory_utilization,
    )
    tokenizer.padding_side = "left"
    if tokenizer.pad_token is None:
        if tokenizer.eos_token is None:
            raise ValueError("Tokenizer needs a pad or EOS token")
        tokenizer.pad_token = tokenizer.eos_token
    _check_lengths(config, data, tokenizer)
    model = FastLanguageModel.get_peft_model(
        model,
        r=config.model.lora_rank,
        lora_alpha=config.model.lora_alpha,
        target_modules=list(config.model.target_modules),
        lora_dropout=0,
        bias="none",
        use_gradient_checkpointing="unsloth",
        random_state=config.seed,
    )
    bf16 = is_bfloat16_supported()
    # Recent TRL removed this argument; our preflight enforces the same
    # prompt limit in either version, without throwing away input tokens.
    lengths = (
        {"max_prompt_length": config.max_prompt_length}
        if "max_prompt_length"
        in getattr(GRPOConfig, "__dataclass_fields__", {})
        else {}
    )
    args = GRPOConfig(
        output_dir=str(config.output_dir / "checkpoints"),
        per_device_train_batch_size=config.batch_size,
        gradient_accumulation_steps=config.gradient_accumulation_steps,
        learning_rate=config.learning_rate,
        # Unsloth changes the upstream warmup default; make it explicit.
        warmup_steps=config.warmup_steps,
        max_steps=config.max_steps,
        num_generations=config.num_generations,
        max_completion_length=config.max_completion_length,
        temperature=config.temperature,
        beta=config.beta,
        loss_type="grpo",
        scale_rewards="group",
        use_vllm=config.model.fast_inference,
        vllm_mode="colocate",
        vllm_gpu_memory_utilization=config.model.gpu_memory_utilization,
        save_strategy="steps",
        save_steps=config.save_steps,
        save_total_limit=2,
        logging_steps=config.logging_steps,
        seed=config.seed,
        data_seed=config.seed,
        optim="adamw_torch",
        bf16=bf16,
        fp16=not bf16,
        report_to="none",
        push_to_hub=False,
        remove_unused_columns=False,
        **branch_args,
        **lengths,
    )
    return GRPOTrainer(
        model=model,
        processing_class=tokenizer,
        train_dataset=Dataset.from_list(data.rows),
        reward_funcs=[checked_reward(reward) for reward in rewards],
        args=args,
        **environment_options,
    )
