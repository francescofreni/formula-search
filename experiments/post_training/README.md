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

## Causal pilot on a single RunPod GPU

Use the checkout's own `.venv`. The pilot configs pin the public
Qwen2.5-0.5B-Instruct revision and use ordinary generation and LoRA.
For the A100 configuration use Python 3.12, CUDA 13.0-compatible drivers,
and these package versions (install PyTorch first):

```bash
python3.12 -m venv .venv
.venv/bin/python -m pip install torch==2.14.1 --index-url https://download.pytorch.org/whl/cu130
.venv/bin/python -m pip install unsloth==2026.11.9 trl==1.15.0 transformers==5.17.0
# With access to the research verifier fork (or install its wheel):
.venv/bin/python -m pip install 'hiprof @ git+https://github.com/francescofreni/hiprof-eq.git@0fbc068273e5a8c973ee7584eb4d3bf1da7b7a02'
.venv/bin/python -m pip install -e .
.venv/bin/python -m pip check
export HF_HOME=/workspace/hf-cache
.venv/bin/python -m post_training.prepare_causal experiments/post_training/data
.venv/bin/python -m post_training experiments/post_training/formula.example.json
.venv/bin/python -m post_training experiments/post_training/branch.example.json
```

Each command trains a separate policy. The output directory must be fresh.
Formula mode reads a single tagged observational expression. Branch mode
uses TRL tool rollouts: an action selects a DP rule and subquery cost split,
then chooses among the actual memoized subproofs for each premise and
selects a final transport. A terminal proof must replay on the target graph.
Each rollout starts from the same task with isolated search state. Increase
the small training cost bound only after checking the number of offered moves.
The two modes can share the same graph tasks and metric.

The reward is -1 for invalid or unfinished answers, 0 for an archived
duplicate, and otherwise the minimum estimated chain distance to an
archived formula. Each task starts with its ID formula. Siblings are scored
against the archive at the start of their reward batch; discoveries enter
the archive afterwards. A syntactically different valid candidate can earn
zero distance. Discoveries are written under the run directory.
The training pilot uses a cheaper sampling budget. Generated held-out rows
use separate graphs, a fresh seed and the tighter 0.05/0.01 budget. Use a
fresh archive when evaluating a trained policy. A single control with a
tiny vocabulary can exercise the real reward and verify a nonzero update:

```bash
.venv/bin/python experiments/post_training/causal_smoke.py /workspace/formula-runs/causal-control
```

The formula config takes 32 supervised updates on successful bounded-DP
demonstrations from the training graphs. The branch config starts with zero. In branch mode the demonstrated
actions replay a proof in the same tool environment used by GRPO; tool
responses and user tokens are masked in the supervised loss. In formula
mode the labels are the verified derivation expressions. Set
`dp_warmup_steps` to zero for the cold-start ablation. The small default
model, three training graphs and two held-out tasks are integration pilots.
After training, evaluate the saved adapter on a fresh archive:

```bash
.venv/bin/python -m post_training.evaluate_causal experiments/post_training/results/branch-pilot experiments/post_training/data/branch.heldout.jsonl experiments/post_training/results/branch-eval
```

### Frozen vs distance-trained branch policy

Run both arms from the same checkpoint on the same held-out tasks:

```bash
HF_HOME=/workspace/hf-cache UNSLOTH_RETURN_LOGITS=1 .venv/bin/python experiments/post_training/branch_comparison.py \
  experiments/post_training/branch.example.json experiments/post_training/data/branch.heldout.jsonl \
  experiments/post_training/results/branch-cold-comparison
```

The runner masks each decision to the legal menu indices in both arms.
The frozen base model gets no updates. The other arm updates LoRA with
on-policy REINFORCE, using the distance to the nearest formula in its graph's
archive as the terminal reward. Each archive starts with the ID formula.
The agent sees earlier discoveries. Repeats and dead ends earn zero.
Each test arm starts with fresh archives, matched action-sampling seeds and
10 attempts per graph. The runner records every move, formula and reward,
the cumulative discovery reward, and the best distance to ID on each graph.
Its primary held-out score is the final collection's mean pairwise distance.

### Larger branch comparison and proof-length audit

The scale experiment uses 40 training DAGs. Four have three nodes, 16 have
four, 16 have five, and four have six. Node counts include the treatment
and outcome. The four-node examples are drawn from the original training set.
The 12 held-out graphs are the original four-node DAGs, so their scores
measure performance at that size. All 52 graph structures differ even
after renaming the covariates. Every variable is observed.
Common causes can be included as measured nodes. The training reward, final
test score and proof-length audit add only acyclic directed edges between
these same variables. Each graph admits a bounded proof whose validity differs
from ID after adding a single directed edge. These
selected tasks measure discovery where novelty is possible. The largest
proof uses three probability rules. DP subproofs can compress several rules
into one menu selection. Training graphs have at most 4,400 characters in
the opening rule menu and at most 24,000 characters across that menu and
any one first response, leaving room for the archive and later choices.

The prepared split and both seed configs are in `results/branch-dag-v2/ds`
relative to this directory. The earlier `branch-scale-v2` splits, scores, and
adapters used hidden confounding and are historical. To reproduce the inputs
in a fresh directory and run a comparison from the repository root:

```bash
out=experiments/post_training/results/branch-dag-reproduction
.venv/bin/python experiments/post_training/branch_graphs.py experiments/post_training/branch.example.json "$out/ds"
for seed in 11 29; do
  PYTHONHASHSEED=0 UNSLOTH_RETURN_LOGITS=1 .venv/bin/python experiments/post_training/branch_comparison.py "$out/ds/config-$seed.json" "$out/ds/test.jsonl" "$out/run-$seed" --attempts 20
done
.venv/bin/python experiments/post_training/branch_lengths.py "$out/ds/test.jsonl" "$out/lengths.jsonl"
.venv/bin/python experiments/post_training/branch_summary.py "$out"
```

The audit enumerates terminal paths, verifies and groups formulas, and
records their shortest proof cost and fewest non-forced choices. It also
computes discovery probabilities under uniform legal moves. For comparing
formula quality across lengths, it estimates distance from ID on the same
1,060 sampled chains per graph. The training reward still uses the nearest
formula in the expanding archive.

### Test-time prompt comparison

The runner compares five prompts. Three explain how diversity is scored
using plain language, a rubric, or a worked numerical example. Two disclose
only that diversity is graded. One asks directly for diverse formulas, and
one asks the agent to build a collection across attempts. All five use the
same evaluator. The frozen base model and both saved RL adapters (seeds 11
and 29) each get 20 attempts on each of the 12 held-out fully observed
graphs. Each condition starts with a fresh archive and uses matched action
and distance-sampling seeds. The archive and legal moves then reflect the
choices that policy makes.

For each graph, the primary outcome is the mean distance over all unordered
pairs of distinct valid formula classes returned by the agent. A supplied
baseline counts only if the agent returns it (or an equivalent formula).
Repeats and algebraic rewrites count once. With fewer than two classes the
score is zero. All graphs have equal weight in the overall average. The
runner also records the distinct class count and cumulative discovery
reward. The latter is the sum of per-attempt rewards during search.
The runner records
paired changes against the plain prompt on the same graphs, graph win/tie/loss
counts, valid completion rates, and individual trials. Prompt selection on
these evaluation graphs is exploratory.
The module entry point is `experiments.post_training.branch_prompt_comparison`.
It takes a DAG-only comparison directory containing both trained adapters and a fresh output directory as arguments.
