# Established papers

Run the same graph and intervention through any of the four search methods.
The search receives only the `graph` and `query` from [cases.jsonc](cases.jsonc).
The `query` is the causal effect we want to identify. The `paper_formula`
is one way the paper computes that effect from observed data, written in
HiProF syntax. We withhold it during search and compare the results afterward.

From the repository root, try the two three-node DAGs first.

```bash
.venv/bin/python -m experiments.established_papers derivation --bound 2 --case shpitser_1a shpitser_1b
.venv/bin/python -m experiments.established_papers astar --bound 2 --case guo_2b
```

Omit `--case` to select the full collection. Both symbolic methods require
a proof-cost bound. Large bounds can get expensive, especially on the eight-node DAG.

The following commands call the configured OpenAI model. One-step makes one
request per DAG. Best-first has a separate move budget per DAG. Both agents
skip the two ADMGs and record `skipped_admg` in the summary.

```bash
.venv/bin/python -m experiments.established_papers one_step --prompt validity-domain --case guo_2b
.venv/bin/python -m experiments.established_papers best_first --max-steps 10 --seed 42 --case guo_2b
```

## Cases

| ID | Source | What the reference formula does |
| --- | --- | --- |
| `guo_1a` | [Guo et al., Fig. 1(a)](https://arxiv.org/pdf/2202.11994#page=3) | Drops W1, W4 and I1 from the eight-node example. |
| `guo_2b` | [Guo et al., Fig. 2(b)](https://arxiv.org/pdf/2202.11994#page=8) | Uses Eq. (11) with A renamed X and O renamed Z, as in our earlier experiments. |
| `tikka_1` | [Tikka et al., Fig. 1](https://arxiv.org/pdf/1902.01073#page=3) | Combines the survey and registry without linking individual records. |
| `shpitser_1a` | [Shpitser et al., Fig. 1(a)](https://arxiv.org/pdf/1203.3515#page=3) | Adjusts for a common cause of X and Y. |
| `shpitser_1b` | [Shpitser et al., Fig. 1(b)](https://arxiv.org/pdf/1203.3515#page=3) | Uses the same adjustment when Z is a child of X. |
| `gorbach_1c` | [Gorbach et al., Fig. 1(c)](https://jmlr.org/papers/volume24/21-1392/21-1392.pdf#page=6) | Two-door adjustment. We represent the hidden common cause U by A ↔ Y. |
| `wu_3a` | [Wu and Robeva, Example 3.2](https://arxiv.org/pdf/2604.15288#page=9) | Uses both mediators in the front-door formula despite hidden confounding. |

For Guo and Gorbach the benchmark targets the distribution under each
intervention. The papers study means or contrasts derived from these distributions.

### Reading the Tikka example

The question is how job performance (X) affects salary (Y). The two datasets
cannot be linked by employee. `variables_by_dataset` lists what each records.

- The survey records attitude (A), bonus (B) and performance (X).
- The registry records bonus (B), education (E), performance (X) and salary (Y).

In the paper's formula, the survey supplies `p(A)` and `p(B | X, A)`.
The registry supplies `p(E)` and `p(Y | X, B, E)`. A term like `p(Y | X, A)`
would need salary and attitude together. Neither dataset contains both.
The runner saves these measurement details for analysis. It does not enforce
them during search or scoring.

## Outputs

Each invocation prints a new folder under `experiments/established_papers/results/`.
It contains a snapshot of the selected cases, a `PipelineOutput` JSON file
per completed case and a `summary.csv`. The JSON `distances` field holds
the pairwise scores and comparisons to ID and the baseline library.
The CSV reports three mean pairwise distances for the verified formulas
alone, with ID and with the library. Unavailable comparisons are blank.
The `seconds` column includes search and scoring, excluding the paper check.
`matching_positions` uses one-based positions in `verified_formulas`, including
repeated submissions. A run with zero formulas differs from a skipped case.

`hiprof_reference_matches` counts verified formulas that HiProF accepts
as equal to `paper_formula` on a complete DAG
over the same variables. This removes the original graph's independence
constraints, under which all valid formulas agree. A match supports functional
equality in HiProF's linear Gaussian family. The paper formula is separate
from the distance comparisons. Statistical efficiency and feasibility with
Tikka's two studies require separate checks.
