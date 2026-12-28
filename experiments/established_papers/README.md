# Established papers

Run the same graph and intervention through any of the four search methods.
Each JSON file in [cases/](cases/) defines one graph and query. The runner
uses the filename without `.json` as the case ID.

Pass a filename such as `--json guo_1a.json` or a path to your own JSON file.
The runner looks for a bare filename in the current directory first, then in
[cases/](cases/). A custom file needs just two fields.

```json
{"graph": "Z -> X; Z -> Y; X -> Y", "query": "p(Y | do(X))"}
```

The search receives only the `graph` and `query`.
The `query` is the causal effect we want to identify. The optional `paper_formula`
is one way the paper computes that effect from observed data, written in
HiProF syntax. We withhold it during search and compare the results afterward.
Without a reference, the two paper comparison columns stay blank.

From the repository root, run one file with `--json` or several case IDs with `--case`.

```bash
.venv/bin/python -m experiments.established_papers derivation --bound 2 --case shpitser_1a shpitser_1b
.venv/bin/python -m experiments.established_papers astar --bound 2 --json guo_2b.json
```

Omit both flags to select the full collection. Both symbolic methods require
a proof-cost bound. Large bounds can get expensive, especially on the eight-node DAG.

The following commands call the configured OpenAI model. One-step makes one
request per DAG. Best-first has a separate move budget per DAG. Both agents
skip the two ADMGs and record `skipped_admg` in the summary.

```bash
.venv/bin/python -m experiments.established_papers one_step --json guo_1a.json --prompt count-only --reasoning xhigh
.venv/bin/python -m experiments.established_papers best_first --json guo_2b.json --max-steps 10 --seed 42 --reasoning medium
```

Both agents accept `--reasoning low`, `medium`, `high` or `xhigh`. One-step
defaults to `medium` and uses a 10-minute API timeout at `xhigh` (5 minutes
otherwise). Best-first uses the model's default effort when the flag is
omitted. The saved JSON records the setting under `config.reasoning`.

## Cases

| ID | Source | What the reference formula does |
| --- | --- | --- |
| [`guo_1a`](cases/guo_1a.json) | [Guo et al., Fig. 1(a)](https://arxiv.org/pdf/2202.11994#page=3) | Drops W1, W4 and I1 from the eight-node example. |
| [`guo_2b`](cases/guo_2b.json) | [Guo et al., Fig. 2(b)](https://arxiv.org/pdf/2202.11994#page=8) | Uses Eq. (11) with A renamed X and O renamed Z, as in our earlier experiments. |
| [`tikka_1`](cases/tikka_1.json) | [Tikka et al., Fig. 1](https://arxiv.org/pdf/1902.01073#page=3) | Combines the survey and registry without linking individual records. |
| [`shpitser_1a`](cases/shpitser_1a.json) | [Shpitser et al., Fig. 1(a)](https://arxiv.org/pdf/1203.3515#page=3) | Adjusts for a common cause of X and Y. |
| [`shpitser_1b`](cases/shpitser_1b.json) | [Shpitser et al., Fig. 1(b)](https://arxiv.org/pdf/1203.3515#page=3) | Uses the same adjustment when Z is a child of X. |
| [`gorbach_1c`](cases/gorbach_1c.json) | [Gorbach et al., Fig. 1(c)](https://jmlr.org/papers/volume24/21-1392/21-1392.pdf#page=6) | Two-door adjustment. We represent the hidden common cause U by A ↔ Y. |
| [`wu_3a`](cases/wu_3a.json) | [Wu and Robeva, Example 3.2](https://arxiv.org/pdf/2604.15288#page=9) | Uses both mediators in the front-door formula despite hidden confounding. |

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

## Extract shapes from a saved run

This reads `verified_formulas` in order without calling the model or rerunning
search. It uses this repository's `id_formulas` and `discovery.terms` packages.
If your editable install predates these packages, refresh it once with
`.venv/bin/python -m pip install -e .`.

```bash
RUN=experiments/established_papers/results/one_step-gzszsqok
.venv/bin/python -m experiments.established_papers.extract_shapes \
  --json "$RUN/guo_1a.json" > "$RUN/guo_1a_shapes.json"
```

`expr` is the converted formula. `shape` is Yahang's rendering of the
`template`, and `binding` maps each summed role back to a list of graph nodes.
`T` and `Y` identify the treatment and outcome for the whole run.

We try individual variables first. If the formula exceeds the two roles
supported by the tables, variables that always occur together in sums,
targets and conditioning sets can share a role. We check that expanding the
bindings recovers the original expression. Unsupported formulas keep their
index and an `error` explaining what failed.

## Build validity tables offline

Run this on a saved pipeline result or the JSON from `extract_shapes`.
Choose a new output directory so tables from different runs stay separate.

```bash
RUN=experiments/established_papers/results/one_step-gzszsqok
.venv/bin/python -m experiments.discovery_loop.tables \
  --json "$RUN/guo_1a.json" --out "$RUN/guo_1a_tables"
```

The command groups identical shapes and runs Yahang's discrete verifier on
labeled ADMGs over `T`, `Y` and up to two summed roles. A grouped role counts
as one node here. These tables alone do not establish a criterion for
arbitrary sets of variables.

- `shapes.json` lists each template and its one-based positions in
  `verified_formulas`. Its zero-based position selects the table.
- `table_00.json`, `table_01.json`, etc. record each graph's verdict.
  `checked` counts graphs tested directly. Other graphs inherit invalidity
  from a smaller graph.
- `skipped.json` records the original formula index and reason for each skip.

The separate `experiments.discovery_loop conjecture` command reads one
table using `--tables DIR --shape INDEX`. It calls Codex and needs the
optional tools installed with `.venv/bin/python -m pip install -e '.[discovery]'`.
Generating tables never starts it.

See the [discovery loop](../discovery_loop/README.md) for selection, Lean
proofs and library updates. Pass `--library DIR` to any method in this runner
to include proved procedures in the baseline comparison.
