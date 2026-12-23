# Best-first formula discovery

With `OPENAI_API_KEY` configured, run this example from the repository root.

```bash
.venv/bin/python -m formula_search.agentic.best_first \
  --graph 'X -> Y; Z -> Y' \
  --query 'p(Y | do(X))' \
  --max-steps 12 \
  --option-seed 42
```

You can replace `--graph` and `--query` with a path such as
`--json experiments/established_papers/cases/guo_2b.json`. Use `--reasoning`
to set `low`, `medium`, `high` or `xhigh` for every move. Omitting it keeps
the model's default effort.

The agent has 12 moves across all open branches. Each move expands a partial
formula or submits a completed formula to HiProF. The agent sees the remaining
budget and the formulas already accepted. The optional `--option-seed`
reproduces the order of the shuffled choices along the same search path.

Best-first makes one model decision per move. Its OpenAI client defaults to
2 requests per minute, spacing request starts at least 30 seconds apart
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
