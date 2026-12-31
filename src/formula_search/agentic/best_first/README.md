# Best-first formula discovery

Sign in to the local Codex CLI with ChatGPT using `codex login`. To use
the OpenAI API instead, pass `--provider chatgpt` and set `OPENAI_API_KEY`.

```bash
.venv/bin/python -m formula_search.agentic.best_first \
  --graph 'X -> Y; Z -> Y' \
  --query 'p(Y | do(X))' \
  --max-steps 12 \
  --option-seed 42
```

For a self-contained experiment, use
`--json experiments/established_papers/parameters/guo_2b_best_first.json` on its
own. Set `graph`, `query`, `method`, `provider`, `model`, `reasoning`,
`max_steps` and optionally `seed` in the file. Best-first uses a fixed prompt.

The command above with `--graph` gives the agent 12 moves across all open branches. Each move expands a partial
formula or submits a completed formula to HiProF. The agent sees the remaining
budget and the formulas already accepted. The optional `--option-seed`
reproduces the order of the shuffled choices along the same search path.

Best-first makes one model decision per move. With `--provider chatgpt`,
the API client defaults to 2 requests per minute. Requests start at least 30 seconds apart
across local best-first workers sharing the same user and cache directory.
Override the rate with `FORMULA_SEARCH_OPENAI_RPM` (for example,
`export FORMULA_SEARCH_OPENAI_RPM=4` for a 15-second interval). Choose
a rate that fits both your request limit and your tokens-per-minute limit
divided by the estimated tokens in a large move. Best-first retries
temporary HTTP 429s up to five times, respecting `Retry-After`.

The JSON report includes each proposal, its derivation, and its HiProF verdict.
`mean_pairwise_distance` scores the accepted formulas together.
`mean_pairwise_distance_with_baseline` also includes the ID algorithm's formula.
`farthest_from_baseline` gives the most distant accepted formula and its
distance, or `null` if none were accepted.

For a single treatment and outcome without conditioning, `library_distances`
also compares each accepted formula to every entry in `library_formulas`.
See [Agent comparisons](../../../../README.md#agent-comparisons) for the fields.
