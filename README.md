![](https://img.shields.io/badge/python-≥3.11-blue)

# Verifier-guided formula search

Code for the verifier-guided discovery of causal identifying formulas. The
project plan lives in the `formula-search-docs` repository; formulas are
written in the grammar of, and checked with,
[`hiprof`](https://github.com/francescofreni/hiprof-eq).

See [Known limitations and TODOs](LIMITATIONS.md) for open work across the pipeline.

To certify the original formulas in a saved run, see
[offline Lean certification](experiments/discovery_loop/README.md#certify-a-saved-run).
The [Lean bridge](lean/BRIDGE.md) proves `IdTheory.DoCalculusAll` using
PearlDoCalculus and lets discovery reuse the archived sufficiency proofs.

## Experiments

For the paper's cross-graph comparisons, set-valued criteria, robustness
checks and figures, see [Reproducing the paper experiments](experiments/linear_id_nontrivial/README.md).

Each [experiment JSON](experiments/established_papers/parameters/) contains
one graph, one query, and all settings for one search. From the repository
root, run the Guo 2b enumeration example without a model call.

```bash
.venv/bin/python -m experiments.established_papers --json guo_2b_enumeration.json
```

Use [guo_1a_one_step.json](experiments/established_papers/parameters/guo_1a_one_step.json)
for Guo 1a with local Codex. See the [experiment guide](experiments/established_papers/README.md)
for custom graphs and method-specific settings.

Run bounded derivation or A* with the shared
[experiment runner](experiments/README.md). Each run saves its settings,
source snapshot, equations, and a readable comparison table in a fresh folder.
Profiling harnesses and all Slurm scripts belong under `experiments/`; see
[HiProF profiling](experiments/hiprof_profiling/README.md) and
[distance profiling](experiments/distance_metric_profiling/README.md).

## ⚙️ Installation

`formula-search` needs `hiprof` as developed in `hiprof-eq`. The `hiprof`
release on PyPI is an earlier version with a different falsifier interface,
so install `hiprof-eq` first, from a clone next to this repository:

```bash
pip install -e ../hiprof-eq
pip install -e ".[dev]"
```

or directly from GitHub:

```bash
pip install "hiprof @ git+https://github.com/francescofreni/hiprof-eq.git"
pip install -e ".[dev]"
```

## Formula discovery

After the package rename, refresh an existing editable install once with
`.venv/bin/python -m pip install -e ".[dev]"`.

This checkout includes the Python modules from Yahang Qi's `yahang/set-formulas`
(`41fdd40`) and the procedures, proofs and experiments from
`yahang/exact-set-formulas` (`433a1de`).
You can [extract shapes and bindings from a saved run](experiments/established_papers/README.md#extract-shapes-from-a-saved-run)
without switching branches.

- [`id_formulas`](library/src/id_formulas/) generates formulas for DAGs and
  ADMGs with nine built-in procedures. The [66 set-valued
  procedures](experiments/discovery_loop/README.md#bundled-procedures) are
  available for expanded distance comparisons.
- [`linear_id`](src/linear_id/) tests identification and searches bounded
  families of rational expressions.
- [`discovery`](src/discovery/) provides shape extraction, graphical criteria
  and Python helpers for Lean. The extractor from Yahang's
  `linear_id_nontrivial` experiment lives in [`discovery.terms`](src/discovery/terms.py).
- [Discovery loop](experiments/discovery_loop/README.md) takes saved search
  results through criterion discovery, Lean proof checking and library updates.
  Set `"library": "DIR"` in the input JSON to score against added procedures.

## Shared search input and output

Parse the problem once, then reuse it across methods.

```python
from formula_search.pipeline import PipelineInput, Problem, SearchMethod, run

problem = Problem.parse("Z -> X; X -> M; M -> Y; Z -> Y", "p(Y | do(X))")
result = run(PipelineInput(problem, SearchMethod.ENUMERATION))
print(result.verified_formulas)
print(result.distances["mean_pairwise_distance"])
print(result.to_json(indent=2))
```

All methods return a `PipelineOutput`. Use `result.config` for the input
and `result.verified_formulas` for the formulas in discovery order, including
repeats. Each call to `run` scores the verified formulas once. The full report
is available in `result.distances` and under `distances` in the saved JSON.
`result.to_dict()` returns a JSON-ready dictionary.

Every search method uses the same [functional filter](src/formula_search/novelty.py).
It groups formulas that agree on unrestricted binary joint distributions
using Yahang's simplex identities. A class is novel if no formula returned
by the original nine procedures for this query belongs to it. Only members
of novel classes proceed to shape extraction.

`result.novelty` stores one-based positions in `verified_formulas`. The JSON
lists them under `novel_classes` (grouped), `library_matches` and
`unchecked_formulas` (with reasons). Distance scores still use all submissions
that passed verification.

- `SearchMethod.ENUMERATION` runs Yahang's three families on binary DAGs and
  ADMGs for one treatment and one outcome without conditioning. It enumerates
  sums of products, treatment copies and normalized ratios with up to two
  summed covariates and three conditioning variables per factor. The search
  is exhaustive within these bounds. The validity check uses a randomized
  polynomial identity test. All passing expressions, including library matches,
  enter the usual HiProF distance scoring. No model or proof-cost bound is needed.
- Complete search and A* accept DAGs and ADMGs. Supply a nonnegative proof-cost
  `bound`. Each formula has a replayable proof in `result.derivations`.
- One-step and best-first require a fully observed DAG. `result.proposals`
  includes every submission and its HiProF verdict, including rejected and
  malformed proposals. Only accepted formulas enter `verified_formulas`.

Existing suite tasks expose `task.problem`. Search, discovery, and the optional
Lean fallback use [`providers.create_model()`](src/formula_search/agentic/providers.py)
and call `model.complete()`. Both search agents default to the
[local Codex CLI](src/formula_search/agentic/codex.py). Sign in with
`codex login` using ChatGPT. Set `CODEX_MODEL` to choose a model, or
leave it unset for the CLI default. Each call uses a fresh session.

Use `--provider chatgpt` or `PipelineInput(..., provider="chatgpt")` for the
paid OpenAI API. The pipeline builds the client once per search. Pass
`model=` to supply your own client. Both low-level agent functions require
`model=` and leave scoring to the pipeline.

```python
config = PipelineInput(
    problem, SearchMethod.ONE_STEP, prompt="validity-domain", reasoning="medium"
)
result = run(config)

config = PipelineInput(problem, SearchMethod.BEST_FIRST, seed=42, max_steps=10)
result = run(config)
```

Best-first takes a move budget (`max_steps`, default 20). The seed controls
the order of the options shown to the agent.
The agent CLIs print the same scores as top-level JSON fields.

## 🚀 Baselines

### Agent comparisons

All methods compare verified formulas with the [identification library](library/README.md)
for single-treatment, single-outcome queries such as `p(Y | do(X))`. The
symbolic searches support DAGs and ADMGs. Agent searches still require a DAG.

The pipeline defaults to the original nine procedures. The optional
`library` field expands distance scoring only.
A formula returned by several procedures keeps one ID and all its sources.
If a nested-fixing formula combines several conditional divisions into one
fraction, the translator can recover them from the recorded fixing steps. Scoring adds only
directed arrows and keeps any existing bidirected edges.

- `library_formulas` lists each formula in HiProF syntax, its stable ID and
  all procedures that generated it.
- `library_distances` has one row per accepted submission, including repeats.
  Each row maps every library ID to its estimated distance and reports the
  minimum and all tied nearest IDs. Zero means the formulas agreed on the
  sampled chains. It does not establish functional equivalence.
- `mean_pairwise_distance_with_library` scores the accepted submissions and
  one copy of each library record together, including library-library pairs.
  It is null when there are no accepted submissions or no library comparison.

`library_status` is `ok` for a complete comparison. Conditional and joint
queries return `unsupported_query`. An empty registry returns `no_formulas`.
If enumeration exceeds its limits (`enumeration_limit`) or HiProF cannot
represent a returned formula (`unsupported_formula`), the pipeline keeps
the proposals, pairwise scores and ID/IDC scores. It omits the library
comparison to avoid scoring against a partial library.

### ID and templates

`identify` runs the ID algorithm of Shpitser and Pearl (2006) and returns an
identifying formula in hiprof's grammar, or `None` if the target is not
identifiable:

```python
from hiprof import HPFalsifier
from formula_search.baselines import identify

graph = "T -> M; M -> Y; T <-> Y"
formula = identify(graph, treatments="T", outcomes="Y")
# sum_{M} { p(M | T) sum_{T'} { p(T') p(Y | M, T') } }

HPFalsifier(graph).check("p(Y | do(T))", formula)
# True
# False-acceptance bound: 5.421e-18

identify("T -> Y; T <-> Y", treatments="T", outcomes="Y")
# None
```

ID can return expressions outside the grammar (Freni et al., 2026,
Example 7). `identify` rebuilds them as in the proof of their Proposition 1,
so that every formula it returns is admissible. With `conditions`, it runs
the IDC algorithm of Shpitser and Pearl (2008) instead:

```python
identify(graph, treatments="T", outcomes="Y", conditions="M")
# sum_{T'} { p(T') p(Y | M, T') }
```

`identify_equivalent` implements the method of Yvernes et al. (2026): it
applies IDC to every query that do-calculus proves equal to the target, and
returns the resulting formulas for the target, keyed by the query:

```python
from formula_search.baselines import identify_equivalent

identify_equivalent("W -> Z; Z -> X; X -> Y; W <-> Y", ["W", "Z"], "Y")
# {'p(Y | do(W, Z))': "sum_{X} { p(X | W, Z) sum_{W'} { p(W') p(Y | W', X, Z) } }",
#  'p(Y | do(Z))': "sum_{X} { p(X | Z) sum_{W'} { p(W') p(Y | W', X, Z) } }",
#  'p(Y | do(W), Z)': "sum_{X} { p(X | W, Z) sum_{W'} { p(W') p(Y | W', X, Z) } }"}
```

`template_formulas` fills the slots of the adjustment, front-door,
front-door with adjustment, and napkin formulas with disjoint sets of the
other variables, in every way, and returns each formula with the template
and slots that give it:

```python
from formula_search.baselines import template_formulas

template_formulas("T -> M; M -> Y; T <-> Y", "T", "Y")
# {'p(Y | T)': 'adjustment: S = {}',
#  'sum_{M} { p(M) p(Y | M, T) }': 'adjustment: S = {M}',
#  'p(Y)': 'front-door: S = {}',
#  "sum_{M} { p(M | T) sum_{T'} { p(T') p(Y | M, T') } }": 'front-door: S = {M}'}
```

## ⚖️ Evaluator

An `Archive` keeps the distinct valid formulas for a task, one per class.
It checks with HiProF that each formula submitted identifies the target, and
whether it is a function of the observed law already archived, by checking
it on the complete DAG, whose model imposes no constraint, against the
classes with the same fingerprint: its value on a fixed model of that DAG.
A new class records the single edges whose addition to the graph breaks it,
how its formula was found, and the formula's features:

```python
from formula_search.evaluator import Archive, Task

task = Task("Z1 -> T; Z1 -> Y; T -> Y; Z2 -> Y", treatment="T", outcome="Y")
archive = Archive(task)
for formula, source in template_formulas(*task).items():
    archive.submit(formula, source)

[(known.formula, sorted(known.broken_by)) for known in archive.classes][:2]
# [('sum_{Z1} { p(Z1) p(Y | T, Z1) }', ['T <-> Y', 'T <-> Z2', 'Z2 -> T']),
#  ('sum_{Z1, Z2} { p(Z1, Z2) p(Y | T, Z1, Z2) }', ['T -> Z2', 'T <-> Y'])]

archive.classes[0].source
# 'adjustment: S = {Z1}'
archive.classes[0].features
# Features(kernels=2, summed=('Z1',), largest_conditioning_set=2, quotient=False, icd=False)

archive.submit("p(Y | T)").outcome
# 'falsified'
```

`archive.save(path)` writes the task, the number of HiProF checks, the
classes, and the verdict on every formula submitted, as JSON.

`suite.CURATED` holds the curated tasks of the plan, and
`suite.random_tasks` draws random ones from a seed.

## 🌳 Derivation search

`derive` searches derivations of the target with Rules 2 and 3 of
do-calculus and the rules of probability, breadth-first in the number of
rules of probability, and keeps one derivation per class. Each derivation can
be checked again step by step, and makes its formula derivation-certified in
an archive:

```python
from formula_search.derivation import derive

napkin = Task("W -> Z; Z -> X; X -> Y; W <-> X; W <-> Y", "X", "Y")
archive = Archive(napkin)
for derivation in derive(*napkin, bound=3):
    archive.submit(derivation.formula, derivation)
    print(derivation.formula)
# sum_{Z} { p(Z) icd_{X | Z} { sum_{W} { p(W) p(X, Y | W, Z) } } }
# sum_{Z} { p(Z | X) icd_{X | Z} { sum_{W} { p(W) p(X, Y | W, Z) } } }
```

Probability rules cost one by default; base terms and do-calculus are free.
Pass, for example, `costs={"marginalization": 2, "conditioning": 3}` to
`derive` to override individual rule costs. Costs must be positive integers;
omitted rules still cost one. `bound` limits the total weighted cost.

A separate A* engine explores unfinished proof trees by their committed cost
plus a heuristic estimate for each unresolved query:

```python
from formula_search.astar import derive as derive_astar

# Zero heuristic by default: uniform-cost search; stop at the first class.
derivations = derive_astar(*napkin, bound=3, limit=1)
```

It accepts the same `costs` mapping and an optional `heuristic(query)`
callback. To guarantee minimum-cost discovery, estimates must be admissible:
nonnegative lower bounds on the cost of deriving the query, accounting for
free do-calculus steps. The default zero estimate satisfies this requirement.
Without `limit`, it explores the full bound. It deduplicates completed
formulas but does not cache subproof classes; use small graphs and bounds.


Heuristics and tie-breakers can be mixed independently:

```python
from formula_search.heuristics import (
    conditioning_size,
    free_proof_bound,
    lookahead_bound,
    max_of,
    summation_count,
    term_count,
)

costs = {"marginalization": 2}
derivations = derive_astar(
    *napkin,
    bound=4,
    costs=costs,
    heuristic=max_of(
        free_proof_bound(napkin.graph, costs=costs),
        lookahead_bound(napkin.graph, depth=2, costs=costs),
    ),
    tiebreaker=[
        term_count(),
        summation_count(weight=2),
        conditioning_size(),
    ],
)
```

`max_of` takes the largest bound, preserving admissibility when its inputs
are admissible. Use the same graph and rule costs in the factories and the
search. Remove bounds to exclude them; `max_of()` is zero. Tie-breaker
scores are summed, with smaller scores preferred only at equal A* priority.
Remove scorers, set their weights to zero, or use `tiebreaker=[]` to disable
all tie-breakers. `expression_size()` counts all expression nodes, and
`conditioning_count()` counts ICD operations.

A custom tie-breaker is a callable receiving a read-only `SearchState` with
`query`, committed `cost`, `pending` queries, an `expression`, and an optional
completed `derivation`. Unfinished expressions use kernel placeholders and
provisional transport weights; they estimate size and are not formulas.
Completed candidates use their actual simplified expressions. Tie-breaking
guides discovery; it does not guarantee globally smallest formulas.

Two optional discovery-oriented tiebreakers use the current search's history:

```python
from formula_search.astar import derive
from formula_search.heuristics import new_terms, less_explored

proofs = derive(
    "Z -> X; Z -> Y; X -> M; M -> Y", "X", "Y",
    bound=None, max_pops=200,
    tiebreaker=[new_terms(), less_explored()],
)
```

- `new_terms()` favors the fraction of distinct probability terms absent from
  formulas already discovered by this A* run. It does not reward simply
  repeating terms or making the expression longer.
- `less_explored()` favors a next unresolved query expanded fewer times
  so far. Completed candidates score zero.

Use either alone, combine them as above, or adjust their `weight=` values.
They only break equal A* priorities; they are not remaining-cost heuristics
and do not promise new formula classes. Partial expressions contain provisional
terms, so novelty is only a hint. HiProF still decides formula-class equality.

The engine refreshes history-dependent queue scores before each pop, retaining
stable insertion order for ties. This adds work proportional to frontier size,
but no extra pops. Ordinary tiebreakers retain their existing queue behavior.
History is local to each search, so scorer objects can be reused across runs.
`SearchState.discovered_terms` and `expansion_counts` are read-only snapshots
provided to these scorers; no external archive or provider is needed.

For controlled best-first experiments, `derive(..., priority=score)` replaces
`g+h` with a finite score of the same `SearchState`. The snapshot includes
`estimated_remaining_cost`, so custom scores can combine cost, lookahead and
novelty explicitly. Lower primary score wins; tiebreakers and insertion order
follow. Custom priorities refresh before each pop and **do not promise minimum
proof cost**. Leaving `priority=None` retains ordinary A* behavior. The CPU-only
fleet in `experiments/tree_search/astar/FLEET.md` compares these alternatives.

## Lean proofs

[`formula_search.lean`](src/formula_search/lean/README.md) turns a formula
that HiProF accepts into a Lean 4 theorem over
[PearlDoCalculus](https://github.com/Johaan70/PearlDoCalculus): the formula
equals the query in every finite causal model on the graph with a positive
observed law. A deterministic search writes the proof, a language model is
an optional fallback, and in both cases only Lean decides.

```python
from formula_search.lean import LeanProject, certify

certify(
    "Z -> X; Z -> Y; X -> M; M -> Y; X -> Y",
    "p(Y | do(X))",
    "sum_{Z,M}{p(Z) p(M|X) p(Y|X,M,Z)}",
    project=LeanProject.find(),  # a built PearlDoCalculus checkout
).status
# 'verified'
```

## Post-training

The optional [`post_training` package](src/post_training/README.md) provides
a single-GPU Unsloth/LoRA + TRL GRPO scaffold with replaceable reward
functions. Settings and example data live in
[`experiments/post_training`](experiments/post_training). Config validation
works without the GPU training libraries:

```bash
python -m post_training experiments/post_training/grpo.example.json --validate-only
```

The included rewards are toy examples; formula-specific training rewards
are still needed. A one-update GPU smoke test passed with a tiny random
model, standard generation, and unquantized loading.

## 🗂️ Layout

```
src/formula_search/
├── graph.py                     acyclic directed mixed graphs
├── docalculus.py                rules 2 and 3 of do-calculus
├── expression.py                kernel expressions in hiprof's grammar
├── fingerprints.py              values of formulas on a fixed model
├── evaluator.py                 archives of distinct valid formulas
├── suite.py                     curated and random tasks
├── derivation.py                derivation search
├── astar.py                     A* over unfinished derivations
├── heuristics.py                cost bounds and expression tie-breakers
├── baselines/
│   ├── id.py                    the ID and IDC algorithms
│   ├── equivalent_queries.py    ID applied to equivalent queries
│   └── templates.py             formulas from templates
└── lean/
    ├── ir.py                    formulas as terms of PearlDoCalculus
    ├── search.py                deterministic search for a derivation
    ├── simplify.py              rewriting a formula into a simpler one
    ├── emit.py                  derivations as Lean files
    ├── checker.py               the verdict of Lean on a file
    ├── llm.py                   proofs by a language model, as a fallback
    ├── certify.py               the whole pipeline
    ├── support.lean             lemmas included in every file
    └── versions.lean            formulas that read copies of a variable
tests/
```

## 🛠️ Development

```bash
pytest
black --check src tests
ruff check src tests
mypy src
```

### Pull request review

Opening a pull request triggers an advisory OpenAI review of the code and
mathematics. The Action posts findings on the PR with the reviewed commit.
For causal claims it asks for the graph assumptions and a counterexample or
failed condition wherever the reviewer claims a formula is wrong. A human
reviewer can use those findings to decide what to check in a proof or test.

Set the repository Actions secret `OPENAI_API_KEY` under **Settings →
Secrets and variables → Actions**. Requests use the associated OpenAI
project's API billing. The PR review workflow sets `OPENAI_REVIEW_MODEL`
to `gpt-6.2-sol`.

The workflow reads Git objects from the opening commit. It sends text diffs
with full-file context when they fit, then tries eight context lines for
larger files. Each PR uses up to two requests of 256,000 diff bytes each.
The comment reports skipped files, including binaries and common credential
files. Each request allows up to 16,000 output tokens, including reasoning.
A token-limited response with written findings is posted as a partial review.
If the API returns an incomplete response without usable findings, the job log
includes the reason and token usage when supplied.

To review an existing PR with the current reviewer, open **Actions → Review
code and causal mathematics → Run workflow**, select `main`, and enter the
PR number. The comment names the head commit used for that review.
