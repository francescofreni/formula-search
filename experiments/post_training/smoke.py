"""One real GRPO update on a tiny random model; no pretrained download."""

from __future__ import annotations

import argparse
import json
import math
import time
from pathlib import Path
from typing import Any


def smoke_reward(completions: list[Any], **kwargs: Any) -> list[float]:
    """Artificial nonconstant scores exercise GRPO, not answer quality."""
    return [float(index % 2) for index in range(len(completions))]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run_dir", type=Path)
    args = parser.parse_args()
    root = args.run_dir.resolve()
    root.mkdir(parents=True, exist_ok=True)
    started = time.perf_counter()

    # Import Unsloth before Transformers so its patches are installed.
    import torch
    import unsloth  # noqa: F401
    from safetensors.torch import load_file
    from tokenizers import Tokenizer
    from tokenizers.models import WordLevel
    from tokenizers.pre_tokenizers import Whitespace
    from transformers import (
        LlamaConfig,
        LlamaForCausalLM,
        PreTrainedTokenizerFast,
    )

    from post_training import ModelConfig, TrainingConfig, train

    torch.manual_seed(0)
    vocabulary = {"<pad>": 0, "<unk>": 1, "<bos>": 2, "<eos>": 3}
    vocabulary.update({f"w{i}": i + 4 for i in range(252)})
    raw_tokenizer = Tokenizer(WordLevel(vocabulary, unk_token="<unk>"))
    raw_tokenizer.pre_tokenizer = Whitespace()
    tokenizer = PreTrainedTokenizerFast(
        tokenizer_object=raw_tokenizer,
        pad_token="<pad>",
        unk_token="<unk>",
        bos_token="<bos>",
        eos_token="<eos>",
    )
    model = LlamaForCausalLM(
        LlamaConfig(
            vocab_size=256,
            hidden_size=128,
            intermediate_size=256,
            num_hidden_layers=2,
            num_attention_heads=4,
            num_key_value_heads=2,
            max_position_embeddings=128,
            pad_token_id=0,
            bos_token_id=2,
            eos_token_id=3,
        )
    )
    parameter_count = sum(
        parameter.numel() for parameter in model.parameters()
    )
    model_dir = root / "tiny-model"
    model.save_pretrained(model_dir)
    tokenizer.save_pretrained(model_dir)
    del model
    data = root / "train.jsonl"
    data.write_text(json.dumps({"prompt": "w5 w6 w7"}) + "\n")
    config = TrainingConfig(
        model=ModelConfig(
            str(model_dir),
            max_seq_length=64,
            load_in_4bit=False,
            local_files_only=True,
            fast_inference=False,
            lora_rank=4,
            lora_alpha=4,
        ),
        train_file=data,
        output_dir=root / "training",
        max_steps=1,
        batch_size=2,
        gradient_accumulation_steps=1,
        num_generations=2,
        max_prompt_length=32,
        max_completion_length=8,
        learning_rate=1e-3,
        save_steps=1,
        seed=0,
    )
    result = train(config, reward_funcs=[smoke_reward])
    weights = load_file(str(result.adapter_dir / "adapter_model.safetensors"))
    lora_b = [value for key, value in weights.items() if "lora_B" in key]
    if not lora_b or not any(torch.count_nonzero(value) for value in lora_b):
        raise RuntimeError("LoRA B weights did not change from initialization")
    if not all(torch.isfinite(value).all() for value in weights.values()):
        raise RuntimeError("Adapter has nonfinite weights")
    state = json.loads(
        (result.output_dir / "checkpoints" / "trainer_state.json").read_text()
    )
    if state["global_step"] != 1:
        raise RuntimeError("Expected exactly one optimizer update")
    if not math.isfinite(result.metrics["train_loss"]):
        raise RuntimeError("Training loss is nonfinite")
    summary = {
        "status": "passed",
        "model_parameters": parameter_count,
        "optimizer_steps": state["global_step"],
        "num_generations": 2,
        "max_completion_tokens": 8,
        "adapter_updated": True,
        "elapsed_seconds": time.perf_counter() - started,
        "peak_gpu_memory_mib": torch.cuda.max_memory_allocated() / 2**20,
        "metrics": result.metrics,
    }
    (root / "smoke-result.json").write_text(
        json.dumps(summary, indent=2) + "\n"
    )
    print(json.dumps(summary, indent=2), flush=True)


if __name__ == "__main__":
    main()
