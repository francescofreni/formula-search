"""Supervised warm start from successful bounded-DP proofs on training tasks."""

from __future__ import annotations

import json
import random
from typing import Any

from formula_search.derivation import Derivation, derive

from .branch import BranchEnvironment
from .config import TrainingConfig


def _cost(proof: Derivation) -> int:
    return int(proof.rule not in {"base", "do-calculus"}) + sum(
        _cost(child) for child in proof.premises
    )


def examples(row: dict[str, Any], mode: str) -> list[dict[str, Any]]:
    """Return one prompt/assistant label per distinct demonstrated decision."""
    result: dict[str, dict[str, Any]] = {}
    for proof in derive(
        row["graph"], row["treatment"], row["outcome"], row["max_cost"]
    ):
        if mode == "formula":
            messages = [
                *row["prompt"],
                {
                    "role": "assistant",
                    "content": f"<answer>{proof.formula}</answer>",
                },
            ]
            result[proof.formula] = {"messages": messages, "tools": None}
            continue
        env = BranchEnvironment()
        obs = env.reset(**row)
        direct = proof.premises[0] if proof.rule == "do-calculus" else proof
        path = proof.path if proof.rule == "do-calculus" else (proof.query,)
        root = (
            direct.query,
            path,
            direct.rule,
            tuple(p.query for p in direct.premises),
            tuple(_cost(p) for p in direct.premises),
        )
        messages = list(row["prompt"])
        messages[-1] = {
            **messages[-1],
            "content": messages[-1]["content"] + obs,
        }
        index = env.branches.index(root)
        for expected in [*direct.premises, proof, None]:
            call = {
                "role": "assistant",
                "tool_calls": [
                    {
                        "type": "function",
                        "function": {
                            "name": "choose",
                            "arguments": {"index": index},
                        },
                    }
                ],
            }
            messages = [*messages, call]
            result[json.dumps(messages, sort_keys=True)] = {
                "messages": messages,
                "tools": [env.choose],
            }
            obs = env.choose(index)
            if expected is None:
                if env.formula != proof.formula:
                    raise RuntimeError(
                        "DP demonstration did not reproduce its proof"
                    )
                break
            index = env.candidates.index(expected)
            messages = [
                *messages,
                {"role": "tool", "name": "choose", "content": obs},
            ]
    return list(result.values())


def warm_start(
    trainer: Any, config: TrainingConfig, rows: list[dict[str, Any]]
) -> dict[str, Any]:
    """Train only on demonstrated assistant tokens before starting GRPO."""
    import torch

    tok = trainer.processing_class
    samples = []
    for row in rows:
        for example in examples(row, config.mode):
            messages = example["messages"]
            opts = dict(
                tokenize=True, tools=example["tools"], return_dict=False
            )
            prefix = tok.apply_chat_template(
                messages[:-1], add_generation_prompt=True, **opts
            )
            sequence = tok.apply_chat_template(
                messages, add_generation_prompt=False, **opts
            )
            if sequence[: len(prefix)] != prefix or len(sequence) <= len(
                prefix
            ):
                raise ValueError(
                    "Tokenizer does not preserve the assistant prefix for DP demonstrations"
                )
            if len(sequence) <= config.model.max_seq_length:
                samples.append((sequence, len(prefix)))
    if not samples:
        raise ValueError(
            "No DP demonstrations fit the configured context length"
        )
    model = trainer.model
    model.train()
    rng = random.Random(config.seed)
    optimizer = torch.optim.AdamW(
        (p for p in model.parameters() if p.requires_grad), lr=1e-4
    )
    losses = []
    for i in range(config.dp_warmup_steps):
        if i % len(samples) == 0:
            rng.shuffle(samples)
        seq, skip = samples[i % len(samples)]
        ids = torch.tensor([seq], device=model.device)
        labels = ids.clone()
        labels[:, :skip] = -100
        optimizer.zero_grad(set_to_none=True)
        with trainer.accelerator.autocast():
            loss = model(input_ids=ids, labels=labels, use_cache=False).loss
        if not torch.isfinite(loss):
            raise RuntimeError("Nonfinite DP demonstration loss")
        loss.backward()
        torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
        optimizer.step()
        losses.append(float(loss.detach()))
    optimizer.zero_grad(set_to_none=True)
    return {"steps": len(losses), "examples": len(samples), "losses": losses}
