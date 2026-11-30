"""Unsloth model/LoRA loading and TRL GRPO wiring, following the HF course."""

from __future__ import annotations

import os
from collections.abc import Sequence
from typing import Any

from .config import TrainingConfig
from .data import TrainingData, check_prompt_lengths
from .rewards import RewardFunction, checked_reward, load_rewards


def build_trainer(
    config: TrainingConfig,
    data: TrainingData,
    reward_funcs: Sequence[RewardFunction] | None = None,
) -> Any:
    """Import Unsloth first; keep GPU dependencies out of offline validation."""
    if int(os.environ.get("WORLD_SIZE", "1")) != 1:
        raise ValueError("This skeleton supports one training process/GPU")
    try:
        # Unsloth must patch transformers/TRL before their first import.
        from unsloth import FastLanguageModel, is_bfloat16_supported
    except ImportError as exc:
        raise RuntimeError(
            "Install Unsloth and its compatible training dependencies in a "
            "separate environment; see post_training/README.md"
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
    if not rewards or not all(callable(f) for f in rewards):
        raise ValueError("Supply at least one callable reward function")
    set_seed(config.seed)
    model, tokenizer = FastLanguageModel.from_pretrained(
        model_name=config.model.name_or_path,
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
    check_prompt_lengths(data.rows, tokenizer, config.max_prompt_length)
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
        **lengths,
    )
    return GRPOTrainer(
        model=model,
        processing_class=tokenizer,
        train_dataset=Dataset.from_list(data.rows),
        reward_funcs=[checked_reward(reward) for reward in rewards],
        args=args,
    )
