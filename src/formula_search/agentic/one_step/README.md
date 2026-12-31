# One-step formula discovery

Sign in to the local Codex CLI with ChatGPT using `codex login`. To use
the OpenAI API instead, pass `--provider chatgpt` and set `OPENAI_API_KEY`.
To keep Codex logs and replies for debugging, set `FORMULA_SEARCH_CODEX_LOG_DIR`
to an existing private directory. By default, each call's files are temporary.

```bash
.venv/bin/python -m formula_search.agentic.one_step \
  --graph 'X -> Y; Z -> Y' \
  --query 'p(Y | do(X))' \
  --prompt validity-domain
```

To run one self-contained experiment, set `graph`, `query`, `method`,
`provider`, `model`, `reasoning` and `prompt` in the same JSON file.

```bash
.venv/bin/python -m formula_search.agentic.one_step \
  --json experiments/established_papers/parameters/guo_1a_one_step.json
```

Use `"method": "one_step"`. The timeout is 10 minutes at `xhigh` and
5 minutes at `low`, `medium` or `high`. Choose a prompt in the file.

| Prompt | What it adds |
| --- | --- |
| `basic` (default) | Asks for distinct valid formulas in HiProF syntax. |
| `count-only` | Asks for as many distinct valid formulas as possible without mentioning the distance metric. |
| `validity-domain` | Explains the count and mean pairwise distance objectives. |
| `validity-domain-guided` | Asks which graph changes separate candidates and when adding one raises the mean. |
| `validity-domain-library` | Explains robustness, redundancy, and distance to the nearest library formula. |

The prompt changes only the instructions. The established papers runner
accepts the same prompts, saves the scores under `distances` in each case's
JSON file and checks for matches to the paper's formula separately.

The JSON output includes the proposals, HiProF verdicts, ID baseline, and mean
pairwise distances for the accepted proposals alone and with the baseline.
`farthest_from_baseline` gives the accepted formula with the largest estimated
distance to the ID baseline and its distance. Ties use the first accepted
proposal at that distance. If none were accepted, the field is `null`.

For a single treatment and outcome without conditioning, `library_distances`
also compares each accepted formula to every entry in `library_formulas`.
See [Agent comparisons](../../../../README.md#agent-comparisons) for the fields.
