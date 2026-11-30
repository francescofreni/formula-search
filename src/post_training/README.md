# Post-training with Unsloth and GRPO

This is a small, single-GPU implementation of the machinery in the
[Hugging Face GRPO tutorial](https://huggingface.co/learn/llm-course/en/chapter12/6):
Unsloth loads a causal language model, attaches LoRA adapters, and TRL's
`GRPOTrainer` generates several responses to each prompt and trains from
custom reward functions. It is reward-based post-training, not supervised
fine-tuning on reference responses.

## Layout

- `config.py`: serializable model and training settings.
- `data.py`: JSONL prompts, reward metadata, and prompt-length checks.
- `rewards.py`: callback loading, reward validation, and toy examples.
- `backend.py`: Unsloth and TRL integration; GPU imports happen here.
- `run.py`: orchestration, adapter saving, and run metadata.
- `__main__.py`: a short config-to-training command.

Experiment configs, datasets, and any future Slurm scripts belong in
[`experiments/post_training`](../../experiments/post_training), not here.

## Environment and running

Use a separate training environment with CUDA PyTorch, Unsloth, TRL,
Transformers, Datasets, PEFT, and vLLM. Follow the current
[Unsloth installation instructions](https://unsloth.ai/docs/get-started/install)
for the allocated GPU/CUDA environment. Install this repository into that
environment with `pip install -e . --no-deps`; training does not import
HiProF. This avoids changing the search environment. Run `pip check` after
installation and save `pip freeze` with your experiment.

The training stack is optional: importing this package and validating JSON
requires only Python. A real one-update GPU smoke test passed on an L40S
with a tiny random Llama model, Unsloth 2026.11.9, TRL 1.15.0, Transformers
5.17.0, and PyTorch 2.14.1+cu130. It verified finite, changed adapter weights
and saved artifacts. This used unquantized loading, standard generation,
and PyTorch attention (xformers could not load in that environment).
vLLM, 4-bit loading, and a full-size pretrained model still need their own
smoke tests. See the experiment folder for the runner and results summary.

Copy and edit `experiments/post_training/grpo.example.json`. Set the model
to a downloaded Hugging Face directory, or set a Hub model ID and
`local_files_only: false`. Pin `revision` for Hub models when reproducibility
matters. For a relative local model path, use `./` or `../`; otherwise a name
such as `organization/model` is interpreted as a Hub ID.

From the repository root:

```bash
python -m post_training experiments/post_training/grpo.example.json --validate-only
# Run the following inside an allocated GPU job:
python -m post_training experiments/post_training/grpo.example.json
```

Validation checks settings and data without loading a tokenizer or importing
reward callbacks. It reports whether the output directory exists. It does
not establish model availability, dependency compatibility, reward
correctness, or token lengths; those are checked when building the trainer.
The example model path is a placeholder that must be changed before training.

## Prompts and rewards

Each JSONL row contains a `prompt`: either a string or chat messages ending
in a user message. Extra columns are passed through to reward callbacks.
All rows must have the same columns and prompt format. Reserved TRL columns
are rejected so metadata is never silently dropped or replaced. For example:

```json
{"prompt": [{"role": "user", "content": "What is 2+3? Use <answer>...</answer>."}], "answer": "5"}
```

List importable functions in the config's `reward_functions`:

```json
["post_training.rewards:exact_answer", "post_training.rewards:answer_format"]
```

These example functions reward a matching reference answer and answer tags.
They are toy arithmetic rewards, not formula validity or novelty checks.
Replace them with your own importable callbacks:

```python
from typing import Any


def formula_reward(completions: list[Any], graph: list[str], **kwargs: Any) -> list[float]:
    # Parse and score each completion against its corresponding graph.
    # Implement this using your validity/novelty criterion.
    raise NotImplementedError
```

TRL passes completions and matching dataset columns as keyword arguments.
A chat completion is a list of assistant messages; a text completion is a
string. `completion_text()` handles the single-message/text case. Each
callback must return a list with one finite numeric reward per completion,
accept `**kwargs`, and preserve response order. This skeleton rejects
`None` scores instead of silently excluding examples. Multiple callbacks
are summed with equal weights; scale scores in the callbacks deliberately.
See the [TRL reward interface](https://huggingface.co/docs/trl/grpo_trainer#using-a-custom-reward-function).

Python callers may supply callbacks directly:

```python
from pathlib import Path
from post_training import TrainingConfig, train
from post_training.rewards import exact_answer

config = TrainingConfig.from_file(Path("experiments/post_training/grpo.example.json"))
result = train(config, reward_funcs=[exact_answer])
```

Direct callbacks replace the config's list. The manifest records the actual
callback names, but not their source code. Version your custom reward code
and data alongside the experiment.

## Training behavior and artifacts

`max_steps` counts optimizer updates, not search moves or generated tokens.
`num_generations` controls responses per prompt. On one GPU,
`batch_size * gradient_accumulation_steps` must be divisible by
`num_generations`. Defaults are 1 × 4 with 4 generations.

`warmup_steps` is an explicit nonnegative integer, defaulting to zero.
Set it to a positive number when a run needs learning-rate warmup. Unsloth
otherwise overrides the upstream default, which can consume an entire
one-update smoke test with a zero learning rate.

GRPO loss and within-group reward scaling are explicit (`loss_type="grpo"`,
`scale_rewards="group"`), so newer TRL defaults do not silently switch the
objective. `fast_inference: true` uses Unsloth's vLLM integration; false uses
TRL's model generation path. Only one process/GPU is supported. LoRA target
modules must match the selected model architecture.

Chat prompts use the model tokenizer's chat template, including its
assistant generation prefix. Plain text is counted with tokenizer special
tokens; this matches current TRL and is conservative for older versions.
Prompts exceeding `max_prompt_length` are rejected before training rather
than silently shortened. Prompt plus
completion limits must fit `max_seq_length`. Older TRL versions also receive
`max_prompt_length`; newer versions removed that argument, so the same limit
is enforced by our tokenizer check.

Each run requires a new output directory. It contains:

- `config.json`: resolved settings and paths.
- `manifest.json`: dependency versions, data hash/count, callback names,
  and resolved model revision when available.
- `checkpoints/`: periodic trainer checkpoints (latest two retained).
- `adapter/`: final LoRA adapter and tokenizer, requiring the original base
  model for inference; this is not a merged model.
- `metrics.json`: trainer metrics.
- `status.json`: running, complete, or failed.

The manifest is written after successful trainer construction. Failed runs
retain their status and resolved config. No Hub upload is performed. There
is no evaluation suite, checkpoint-resume CLI, formula reward implementation,
or search-to-training data conversion yet. Seeded training is not a promise
of bit-for-bit GPU reproducibility.
