# Established papers

Each input JSON describes one experiment on one graph. From the repository
root, run [Guo 1a with one-step search](parameters/guo_1a_one_step.json) with

```bash
.venv/bin/python -m experiments.established_papers --json guo_1a_one_step.json
```

The following is a complete one-step input.

```json
{
  "graph": "W1 -> W2; W2 -> W4; W3 -> W4; W4 -> I1; W4 -> O1; I1 -> A; A -> Y; O1 -> Y",
  "query": "p(Y | do(A))",
  "method": "one_step",
  "provider": "codex",
  "model": "gpt-6.3-astra",
  "reasoning": "medium",
  "prompt": "validity-domain-library"
}
```

Name each bundled input `<paper>_<figure>_<method>.json`. For example,
[guo_1a_enumeration.json](parameters/guo_1a_enumeration.json) runs enumeration
on the same graph as [guo_1a_one_step.json](parameters/guo_1a_one_step.json).

Pass a path or a filename to `--json`. The runner checks the current directory
first, then [parameters/](parameters/). The output keeps the input filename.
JSON runs reject case lists and command-line overrides. The separate
`--case` command still supports batches.

## Run settings

Every input includes `graph`, `query` and `method`.

| Method | Additional JSON settings |
| --- | --- |
| [Enumeration](parameters/guo_2b_enumeration.json) | `"method": "enumeration"` searches three bounded families without a model. |
| [One-step](parameters/guo_1a_one_step.json) | `provider`, `model`, `reasoning`, [`prompt`](../../src/formula_search/agentic/one_step/README.md) |
| [Best-first](parameters/guo_2b_best_first.json) | `provider`, `model`, `reasoning`, positive `max_steps` and optional shuffle `seed` (default 0). Uses its own fixed prompt. |
| [Derivation](parameters/shpitser_1a_derivation.json), [A*](parameters/shpitser_1a_astar.json) | A nonnegative integer `bound` on proof cost. |

Agent runs require a DAG. Use `low`, `medium`, `high` or `xhigh` for `reasoning`.
Local Codex uses ChatGPT sign-in. The `chatgpt` provider uses the paid OpenAI
API. Keep credentials outside the JSON. One-step times out after 5 minutes,
or 10 minutes for `xhigh`.

The bundled examples include the paper metadata and `paper_formula` in the
same file. The reference stays hidden from the model until scoring. Omit it
to leave the paper comparison columns blank. An optional `library` directory
adds proved procedures to distance scoring.

## Cases

The links below open the enumeration experiment for each graph.

| ID | Source | What the reference formula does |
| --- | --- | --- |
| [`guo_1a`](parameters/guo_1a_enumeration.json) | [Guo et al., Fig. 1(a)](https://arxiv.org/pdf/2202.11994#page=3) | Drops W1, W4 and I1 from the eight-node example. |
| [`guo_2b`](parameters/guo_2b_enumeration.json) | [Guo et al., Fig. 2(b)](https://arxiv.org/pdf/2202.11994#page=8) | Uses Eq. (11) with A renamed X and O renamed Z, as in our earlier experiments. |
| [`tikka_1`](parameters/tikka_1_enumeration.json) | [Tikka et al., Fig. 1](https://arxiv.org/pdf/1902.01073#page=3) | Combines the survey and registry without linking individual records. |
| [`shpitser_1a`](parameters/shpitser_1a_enumeration.json) | [Shpitser et al., Fig. 1(a)](https://arxiv.org/pdf/1203.3515#page=3) | Adjusts for a common cause of X and Y. |
| [`shpitser_1b`](parameters/shpitser_1b_enumeration.json) | [Shpitser et al., Fig. 1(b)](https://arxiv.org/pdf/1203.3515#page=3) | Uses the same adjustment when Z is a child of X. |
| [`gorbach_1c`](parameters/gorbach_1c_enumeration.json) | [Gorbach et al., Fig. 1(c)](https://jmlr.org/papers/volume24/21-1392/21-1392.pdf#page=6) | Two-door adjustment. We represent the hidden common cause U by A ↔ Y. |
| [`wu_3a`](parameters/wu_3a_enumeration.json) | [Wu and Robeva, Example 3.2](https://arxiv.org/pdf/2604.15288#page=9) | Uses both mediators in the front-door formula despite hidden confounding. |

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
The CSV counts `novel_classes` and `unchecked` submissions separately. In
the JSON, `novel_classes` groups the one-based indices of verified formulas
with no functional match among the original nine procedures. `library_matches`
lists covered indices and `unchecked_formulas` records comparison failures.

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

## Rescore saved runs

Use a fresh output directory to compare saved formulas without calling the model.

```bash
R=experiments/established_papers/results
.venv/bin/python -m experiments.established_papers.rescore \
  --out "$R/guo-rescored" "$R"/one_step-*/guo_??_one_step.json
```

The CSV separates the original scores, the current nine built-ins and all
75 procedures. The last two use the same sampled chains. Each outside count
is the number of distinct sampled validity profiles missing from that library.
Rescoring uses the bundled procedures only. The new JSON records
`distances.library_scope = "built_in_and_bundled"`. The functional filter
always uses the original nine. If a comparison is unavailable, the CSV records
`library_status` and leaves the unavailable counts blank. Sampled prefix
lengths go into a JSONL file for each case that needs them. The original
runs stay unchanged.

## Extract shapes from a saved run

In the examples below, replace `one_step-XXXXXX` with the run directory printed by the runner.

This reads only members of novel classes in submission order. Older runs
without `novel_classes` go through the same filter offline.
If your editable install predates these packages, refresh it once with
`.venv/bin/python -m pip install -e .`.

```bash
RUN=experiments/established_papers/results/one_step-XXXXXX
.venv/bin/python -m experiments.established_papers.extract_shapes \
  --json "$RUN/guo_1a_one_step.json" > "$RUN/guo_1a_one_step_shapes.json"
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
RUN=experiments/established_papers/results/one_step-XXXXXX
.venv/bin/python -m experiments.discovery_loop.tables \
  --json "$RUN/guo_1a_one_step.json" --out "$RUN/guo_1a_one_step_tables"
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
proofs and library updates. Set `"library": "DIR"` in the experiment JSON
to include proved procedures in distance comparisons.
