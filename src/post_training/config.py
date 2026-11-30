"""Explicit, serializable settings for a single-GPU Unsloth GRPO run."""

from __future__ import annotations

import json
import math
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any


@dataclass(frozen=True)
class ModelConfig:
    name_or_path: str
    revision: str | None = None
    max_seq_length: int = 2048
    load_in_4bit: bool = True
    local_files_only: bool = False
    fast_inference: bool = True
    gpu_memory_utilization: float = 0.6
    lora_rank: int = 16
    lora_alpha: int = 16
    target_modules: tuple[str, ...] = (
        "q_proj",
        "k_proj",
        "v_proj",
        "o_proj",
        "gate_proj",
        "up_proj",
        "down_proj",
    )

    def __post_init__(self) -> None:
        if (
            not isinstance(self.name_or_path, str)
            or not self.name_or_path.strip()
        ):
            raise ValueError("model.name_or_path must be nonempty")
        if self.revision is not None and (
            not isinstance(self.revision, str) or not self.revision.strip()
        ):
            raise ValueError("model.revision must be nonempty or null")
        for name in ("max_seq_length", "lora_rank", "lora_alpha"):
            positive_integer(getattr(self, name), f"model.{name}")
        for name in ("load_in_4bit", "local_files_only", "fast_inference"):
            if type(getattr(self, name)) is not bool:
                raise ValueError(f"model.{name} must be a boolean")
        if (
            isinstance(self.gpu_memory_utilization, bool)
            or not isinstance(self.gpu_memory_utilization, (int, float))
            or not math.isfinite(self.gpu_memory_utilization)
            or not 0 < self.gpu_memory_utilization < 1
        ):
            raise ValueError("gpu_memory_utilization must be between 0 and 1")
        if (
            not isinstance(self.target_modules, (tuple, list))
            or not self.target_modules
            or not all(
                isinstance(m, str) and m.strip() for m in self.target_modules
            )
            or len(set(self.target_modules)) != len(self.target_modules)
        ):
            raise ValueError(
                "model.target_modules must contain unique module names"
            )
        object.__setattr__(self, "target_modules", tuple(self.target_modules))


@dataclass(frozen=True)
class TrainingConfig:
    model: ModelConfig
    train_file: Path
    output_dir: Path
    max_steps: int = 100
    batch_size: int = 1
    gradient_accumulation_steps: int = 4
    learning_rate: float = 5e-6
    warmup_steps: int = 0
    num_generations: int = 4
    max_prompt_length: int = 1024
    max_completion_length: int = 1024
    beta: float = 0.04
    temperature: float = 0.8
    reward_functions: tuple[str, ...] = ()
    save_steps: int = 25
    logging_steps: int = 1
    seed: int = 0

    mode: str = "custom"
    dp_warmup_steps: int = 0

    def __post_init__(self) -> None:
        if type(self.dp_warmup_steps) is not int or self.dp_warmup_steps < 0:
            raise ValueError("dp_warmup_steps must be a nonnegative integer")
        if self.dp_warmup_steps and self.mode == "custom":
            raise ValueError("DP warmup requires a causal mode")
        if self.mode not in {"custom", "formula", "branch"}:
            raise ValueError("mode must be custom, formula, or branch")
        if self.mode != "custom" and self.reward_functions:
            raise ValueError("Causal modes supply their own novelty reward")
        if not isinstance(self.model, ModelConfig):
            raise ValueError("model must be a ModelConfig")
        object.__setattr__(
            self, "train_file", Path(self.train_file).expanduser().resolve()
        )
        object.__setattr__(
            self, "output_dir", Path(self.output_dir).expanduser().resolve()
        )
        for name in (
            "max_steps",
            "batch_size",
            "gradient_accumulation_steps",
            "save_steps",
            "logging_steps",
            "num_generations",
            "max_prompt_length",
            "max_completion_length",
        ):
            positive_integer(getattr(self, name), name)
        if type(self.seed) is not int or self.seed < 0:
            raise ValueError("seed must be a nonnegative integer")
        if type(self.warmup_steps) is not int or self.warmup_steps < 0:
            raise ValueError("warmup_steps must be a nonnegative integer")
        if (
            isinstance(self.learning_rate, bool)
            or not isinstance(self.learning_rate, (int, float))
            or not math.isfinite(self.learning_rate)
            or self.learning_rate <= 0
        ):
            raise ValueError("learning_rate must be finite and positive")
        self._validate_grpo()
        self._validate_rewards()

    def _validate_grpo(self) -> None:
        if self.num_generations < 2:
            raise ValueError(
                "GRPO requires at least two generations per prompt"
            )
        effective_batch = self.batch_size * self.gradient_accumulation_steps
        if effective_batch % self.num_generations:
            raise ValueError(
                "batch_size * gradient_accumulation_steps must be divisible by num_generations"
            )
        if (
            self.max_prompt_length + self.max_completion_length
            > self.model.max_seq_length
        ):
            raise ValueError(
                "Prompt + completion limits exceed model.max_seq_length"
            )
        for name in ("beta", "temperature"):
            value = getattr(self, name)
            if (
                isinstance(value, bool)
                or not isinstance(value, (int, float))
                or not math.isfinite(value)
                or value < 0
            ):
                raise ValueError(f"{name} must be finite and nonnegative")
        if self.temperature == 0:
            raise ValueError("temperature must be positive for GRPO sampling")

    def _validate_rewards(self) -> None:
        if not isinstance(self.reward_functions, (list, tuple)) or not all(
            isinstance(f, str) and len(f.split(":")) == 2 and all(f.split(":"))
            for f in self.reward_functions
        ):
            raise ValueError(
                "reward_functions must contain module:function names"
            )
        if len(set(self.reward_functions)) != len(self.reward_functions):
            raise ValueError(
                "Duplicate reward functions would double-count rewards"
            )
        object.__setattr__(
            self, "reward_functions", tuple(self.reward_functions)
        )

    def to_dict(self) -> dict[str, Any]:
        data = asdict(self)
        data["train_file"] = str(self.train_file)
        data["output_dir"] = str(self.output_dir)
        return data

    @classmethod
    def from_file(cls, path: Path) -> TrainingConfig:
        """Resolve data/output/local model paths relative to the config file.

        Local model paths must be absolute or start with ./, ../, or ~.
        Other names are Hugging Face model IDs, kept verbatim.
        """
        path = path.expanduser().resolve()
        data = json.loads(path.read_text())
        if not isinstance(data, dict) or not isinstance(
            data.get("model"), dict
        ):
            raise ValueError("Config must be an object with a model object")
        model = dict(data.pop("model"))
        name = model.get("name_or_path")
        if isinstance(name, str) and name.startswith(("/", "./", "../", "~")):
            model["name_or_path"] = str(_relative_path(name, path.parent))
        for key in ("train_file", "output_dir"):
            if (
                key not in data
                or not isinstance(data[key], str)
                or not data[key].strip()
            ):
                raise ValueError(f"{key} must be a nonempty path")
            data[key] = _relative_path(data[key], path.parent)
        try:
            return cls(model=ModelConfig(**model), **data)
        except TypeError as exc:
            raise ValueError(f"Invalid config fields: {exc}") from exc


def _relative_path(value: str, parent: Path) -> Path:
    path = Path(value).expanduser()
    return (path if path.is_absolute() else parent / path).resolve()


def positive_integer(value: object, name: str) -> None:
    if type(value) is not int or value < 1:
        raise ValueError(f"{name} must be a positive integer")
