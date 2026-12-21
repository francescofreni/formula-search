"""One A100 integration update with real sampled formula rewards.

A tiny local LM samples whole formula tokens. This controls the output grammar
so a one-step integration test can distinguish a working gradient from a
completed step where every untrained response was invalid.
"""

import argparse
import json
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    root = parser.parse_args().directory.resolve()
    root.mkdir(parents=True, exist_ok=False)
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
    from post_training.prepare_causal import TRAIN, row

    torch.manual_seed(0)
    example = row(TRAIN[0], "formula")
    example["prompt"] = "formula"
    baseline = example["baselines"][0]
    alternative = "sum_{B} { p(B) p(Y | B, X) }"
    tokens = [
        "<pad>",
        "<unk>",
        "<bos>",
        "<eos>",
        "formula",
        f"<answer>{baseline}</answer>",
        f"<answer>{alternative}</answer>",
    ]
    raw = Tokenizer(
        WordLevel({s: i for i, s in enumerate(tokens)}, unk_token="<unk>")
    )
    raw.pre_tokenizer = Whitespace()
    tok = PreTrainedTokenizerFast(
        tokenizer_object=raw,
        pad_token=tokens[0],
        unk_token=tokens[1],
        bos_token=tokens[2],
        eos_token=tokens[3],
    )
    model = LlamaForCausalLM(
        LlamaConfig(
            vocab_size=len(tokens),
            hidden_size=128,
            intermediate_size=256,
            num_hidden_layers=2,
            num_attention_heads=4,
            num_key_value_heads=2,
            pad_token_id=0,
            bos_token_id=2,
            eos_token_id=3,
            max_position_embeddings=128,
        )
    )
    model_dir = root / "model"
    model.save_pretrained(model_dir)
    tok.save_pretrained(model_dir)
    del model
    data = root / "data.jsonl"
    data.write_text(json.dumps(example) + "\n")
    cfg = TrainingConfig(
        model=ModelConfig(
            str(model_dir),
            max_seq_length=64,
            load_in_4bit=False,
            fast_inference=False,
            lora_rank=4,
            lora_alpha=4,
        ),
        mode="formula",
        train_file=data,
        output_dir=root / "train",
        max_steps=1,
        batch_size=32,
        gradient_accumulation_steps=1,
        num_generations=32,
        max_prompt_length=16,
        max_completion_length=1,
        learning_rate=1e-3,
        save_steps=1,
        logging_steps=1,
    )
    result = train(cfg)
    weights = load_file(str(result.adapter_dir / "adapter_model.safetensors"))
    if not all(torch.isfinite(v).all() for v in weights.values()) or not any(
        torch.count_nonzero(v) for k, v in weights.items() if "lora_B" in k
    ):
        raise RuntimeError("Expected finite, changed LoRA weights")
    discoveries = (
        (result.output_dir / "discoveries.jsonl").read_text().splitlines()
    )
    if not any(
        json.loads(line)["formula"] == alternative for line in discoveries
    ):
        raise RuntimeError(
            "The sampled group did not discover the alternative"
        )
    print("PASS: real novelty reward, discovered alternative, changed adapter")


if __name__ == "__main__":
    main()
