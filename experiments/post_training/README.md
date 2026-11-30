# GRPO experiments

Reusable training code lives in [`src/post_training`](../../src/post_training).
This folder holds experiment settings/data and is where Slurm scripts belong.

1. Copy `grpo.example.json` to a run-specific config.
2. Set `model.name_or_path` to a downloaded Hugging Face model directory.
3. Set a fresh `output_dir`, replace the two arithmetic examples with your
   dataset, and choose your reward callbacks.
4. Validate locally, then train in an allocated GPU job:

```bash
python -m post_training experiments/post_training/grpo.example.json --validate-only
python -m post_training experiments/post_training/grpo.example.json
```

Data and output paths are relative to the config file. The provided example
uses two toy rewards to demonstrate the Hugging Face tutorial's GRPO flow;
it is not an experiment on causal formula discovery. Generated results and
local experiment configs are ignored by Git; the `.example.json` and
`.example.jsonl` templates are tracked. Preserve the config, data, reward
source, package versions, and base model revision with any real experiment.

## Tiny GPU smoke test

`smoke.py` creates a random 361,088-parameter Llama model locally and calls
our real training entry point for one optimizer update. It samples two
responses of at most eight tokens, uses artificial different rewards to
exercise the gradient, and checks that finite LoRA adapter weights changed.
It tests integration, not model quality. It deliberately disables 4-bit
loading and vLLM; those paths require separate smoke tests.

`smoke.slurm` requests one L40S for at most 15 minutes and uses the isolated
`.venv-smoke` training environment. After installing Unsloth and compatible
training dependencies into that environment:

```bash
run_dir="$PWD/experiments/post_training/results/$(date -u +%Y%m%dT%H%M%SZ)_smoke"
mkdir -p "$run_dir"
sbatch --output="$run_dir/slurm.out" --error="$run_dir/slurm.err" \
  experiments/post_training/smoke.slurm "$PWD" "$run_dir"
```

The result folder includes `smoke-result.json`, training artifacts, model,
data, and installed package versions. Always use a fresh result folder.

### Verified run: 2026-11-21

Job **7886185** passed on one L40S. Script runtime was 74.5 seconds,
including 40.9 seconds in training, excluding dependency installation.
Peak PyTorch-allocated GPU memory was 114.1 MiB (not total device memory).
Exactly one optimizer update completed and the saved adapter contained
finite, changed LoRA weights. Results are in
`results/20261121T183130Z_smoke_no_warmup/`.

The initial run, **7886143**, caught Unsloth's implicit warmup giving the
only update a zero learning rate. Its artifacts are retained in
`results/20261121T182658Z_smoke/`. The framework now explicitly exposes
`warmup_steps`, defaulting to zero, rather than inheriting that behavior.
The isolated `.venv-smoke` environment leaves the search `.venv` unchanged.
