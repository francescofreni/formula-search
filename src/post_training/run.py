"""Run orchestration and explicit, local training artifacts."""

from __future__ import annotations

import json
import platform
from collections.abc import Sequence
from dataclasses import dataclass
from datetime import datetime, timezone
from importlib.metadata import PackageNotFoundError, version
from pathlib import Path
from typing import Any

from .backend import build_trainer
from .causal import GRAPH_FAMILY
from .config import TrainingConfig
from .data import TrainingData, load_data
from .rewards import RewardFunction


@dataclass(frozen=True)
class TrainingResult:
    output_dir: Path
    adapter_dir: Path
    metrics: dict[str, Any]


def write_json(path: Path, data: Any) -> None:
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(data, indent=2, allow_nan=False) + "\n")
    temporary.replace(path)


def _validated_data(config: TrainingConfig) -> TrainingData:
    data = load_data(config.train_file)
    if config.mode != "custom":
        from .causal import validate_rows

        validate_rows(
            data.rows, config.mode, warmup=bool(config.dp_warmup_steps)
        )
    return data


def validate(config: TrainingConfig) -> dict[str, Any]:
    """Offline preflight: no model downloads, GPU allocation, or file writes."""
    data = _validated_data(config)
    return {
        "config": config.to_dict(),
        "training_examples": len(data.rows),
        "data_sha256": data.sha256,
        "method": "grpo",
        "reward_functions": list(config.reward_functions),
        "effective_batch_size": config.batch_size
        * config.gradient_accumulation_steps,
        "output_exists": config.output_dir.exists(),
        "token_lengths_checked": False,
    }


def train(
    config: TrainingConfig,
    *,
    reward_funcs: Sequence[RewardFunction] | None = None,
) -> TrainingResult:
    """Create a fresh run; never overwrite an earlier run or upload weights."""
    if (
        config.mode == "custom"
        and not config.reward_functions
        and not reward_funcs
    ):
        raise ValueError(
            "Supply reward_functions in config or reward_funcs in Python"
        )
    data = _validated_data(config)
    config.output_dir.mkdir(parents=True, exist_ok=False)
    write_json(config.output_dir / "config.json", config.to_dict())
    write_json(config.output_dir / "status.json", {"status": "running"})
    try:
        trainer = build_trainer(config, data, reward_funcs)
        packages = {}
        for name in (
            "unsloth",
            "unsloth_zoo",
            "torch",
            "trl",
            "transformers",
            "datasets",
            "peft",
            "vllm",
        ):
            try:
                packages[name] = version(name)
            except PackageNotFoundError:
                packages[name] = "not installed"
        write_json(
            config.output_dir / "manifest.json",
            {
                "created_utc": datetime.now(timezone.utc).isoformat(),
                "python": platform.python_version(),
                "packages": packages,
                **(
                    {"graph_family": GRAPH_FAMILY}
                    if config.mode != "custom"
                    else {}
                ),
                "training_examples": len(data.rows),
                "data_sha256": data.sha256,
                "method": "grpo",
                "reward_functions": [
                    f"{f.__module__}:{f.__qualname__}"
                    for f in trainer.reward_funcs
                ],
                "resolved_model_revision": getattr(
                    trainer.model.config, "_commit_hash", None
                ),
            },
        )
        if config.dp_warmup_steps:
            from .demonstrations import warm_start

            write_json(
                config.output_dir / "dp-warmup.json",
                warm_start(trainer, config, data.rows),
            )
        result = trainer.train()
        adapter_dir = config.output_dir / "adapter"
        trainer.save_model(str(adapter_dir))
        trainer.processing_class.save_pretrained(str(adapter_dir))
        trainer.save_state()
        metrics = dict(result.metrics)
        write_json(config.output_dir / "metrics.json", metrics)
        write_json(config.output_dir / "status.json", {"status": "complete"})
        return TrainingResult(config.output_dir, adapter_dir, metrics)
    except BaseException as exc:
        write_json(
            config.output_dir / "status.json",
            {
                "status": "failed",
                "error_type": type(exc).__name__,
            },
        )
        raise
