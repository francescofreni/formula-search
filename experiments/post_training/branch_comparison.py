"""Compare cold-start distance-reward RL with its frozen base model on legal moves."""

import argparse
import json
from dataclasses import replace
from functools import cache
from pathlib import Path
from statistics import fmean

from distance_metric import DistanceConfig, estimate_distance
from post_training.backend import build_trainer
from post_training.branch import (
    BRANCH_EVAL_GOAL,
    BRANCH_GOAL,
    BranchEnvironment,
    branch_prompt,
)
from post_training.causal import (
    GRAPH_FAMILY,
    CausalReward,
    score_collection,
    validate_rows,
)
from post_training.config import TrainingConfig
from post_training.data import load_data
from post_training.demonstrations import _cost
from post_training.evaluate_causal import _tasks
from post_training.run import write_json


@cache
def distance(graph, target, reference, formula, seed, epsilon, delta):
    if formula is None or formula == reference:
        return 0.0
    return estimate_distance(
        DistanceConfig(
            include_bidirected=False,
            graph=graph,
            target=target,
            formulas=(reference, formula),
            seed=seed,
            epsilon=epsilon,
            delta=delta,
        )
    ).distance


def baseline_distance(row, formula):
    return distance(
        row["graph"],
        f'p({row["outcome"]} | do({row["treatment"]}))',
        row["baselines"][0],
        formula,
        row["distance_seed"],
        row["epsilon"],
        row["delta"],
    )


def select(model, tok, messages, count, rng, temperature):
    """Decode a menu index, masking out every token that cannot lead to an offered index."""
    import torch

    if count == 1:
        return 0, []
    ids = tok.apply_chat_template(
        messages, tokenize=True, add_generation_prompt=True, return_dict=False
    )
    # A delimiter makes index 1 distinguishable from indices 10, 11, ...
    options = {
        tuple(tok.encode(f"{i}\n", add_special_tokens=False)): i
        for i in range(count)
    }
    log_probs = []
    while len(options) > 1:
        legal = sorted({suffix[0] for suffix in options})
        token = legal[0]
        if len(legal) > 1:
            if len(ids) > model.max_seq_length:
                raise ValueError(
                    f"Decision prompt of {len(ids)} tokens exceeds {model.max_seq_length}"
                )
            inputs = torch.tensor([ids], device=model.device)
            logits = model(
                input_ids=inputs, use_cache=False, logits_to_keep=1
            ).logits
            lp = (logits[0, -1, legal].float() / temperature).log_softmax(0)
            choice = int(
                torch.multinomial(lp.detach().exp().cpu(), 1, generator=rng)
            )
            token = legal[choice]
            log_probs.append(lp[choice])
        ids.append(token)
        options = {s[1:]: i for s, i in options.items() if s[0] == token}
    return next(iter(options.values())), log_probs


def rollout(model, tok, row, seed, temperature, reward, *, goal=BRANCH_GOAL):
    import torch

    env = BranchEnvironment(reward)
    menu = env.reset(**row)
    messages = [
        {
            "role": "user",
            "content": branch_prompt(env.task, tool=False, goal=goal) + menu,
        }
    ]
    rng = torch.Generator().manual_seed(seed)
    log_probs, moves, menu_sizes = [], [], []
    while env.phase != "done":
        menu_sizes.append(env.count)
        index, terms = select(
            model, tok, messages, env.count, rng, temperature
        )
        log_probs.extend(terms)
        moves.append(index)
        menu = env.choose(index)
        messages.extend(
            [
                {"role": "assistant", "content": str(index)},
                {"role": "user", "content": menu},
            ]
        )
    # Submit in generation order, so a repeated discovery earns zero even
    # within an optimizer batch. Dead ends also contribute zero distance.
    metadata = {k: [v] for k, v in row.items() if k != "prompt"}
    score = max(0.0, reward.score([""], environments=[env], **metadata)[0])
    return (
        dict(
            seed=seed,
            moves=moves,
            menu_sizes=menu_sizes,
            formula=env.formula,
            reward=score,
            proof_cost=(
                _cost(env.candidates[moves[-1]]) if env.formula else None
            ),
        ),
        log_probs,
    )


def evaluate(
    model, tok, rows, attempts, temperature, output, *, goal=BRANCH_EVAL_GOAL
):
    import torch

    model.eval()
    output.mkdir()
    archive = CausalReward(output)
    results = []
    with torch.no_grad():
        for graph_index, row in enumerate(rows):
            trials = []
            for k in range(attempts):
                seed = 1_000_000 + graph_index * attempts + k
                trial, _ = rollout(
                    model, tok, row, seed, temperature, archive, goal=goal
                )
                trial["distance_to_id"] = baseline_distance(
                    row, trial["formula"]
                )
                trials.append(trial)
            results.append(
                dict(
                    graph=row["graph"],
                    trials=trials,
                    **score_collection(row, (t["formula"] for t in trials)),
                    valid=sum(t["formula"] is not None for t in trials),
                    total_novelty=sum(t["reward"] for t in trials),
                    best_distance=max(t["distance_to_id"] for t in trials),
                )
            )
    return results


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("config", type=Path)
    p.add_argument("heldout", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--attempts", type=int, default=10)
    args = p.parse_args()
    cfg = TrainingConfig.from_file(args.config)
    if cfg.mode != "branch" or cfg.dp_warmup_steps or args.attempts < 1:
        p.error(
            "Use branch mode, zero DP warmup, and at least one test attempt."
        )
    train, test = load_data(cfg.train_file), load_data(args.heldout)
    for dataset in (train, test):
        validate_rows(dataset.rows, "branch")
    if _tasks(train) & _tasks(test):
        p.error("Test tasks must be held out.")
    output = args.output.resolve()
    cfg = replace(cfg, output_dir=output)
    output.mkdir(parents=True, exist_ok=False)
    write_json(
        output / "settings.json",
        dict(
            config=cfg.to_dict(),
            graph_family=GRAPH_FAMILY,
            attempts=args.attempts,
            branch_goal=BRANCH_GOAL,
            evaluation_goal=BRANCH_EVAL_GOAL,
            train_sha256=train.sha256,
            test_sha256=test.sha256,
        ),
    )
    trainer = build_trainer(cfg, train)
    import torch

    model, tok = trainer.model, trainer.processing_class
    with model.disable_adapter():
        frozen = evaluate(
            model,
            tok,
            test.rows,
            args.attempts,
            cfg.temperature,
            output / "frozen",
        )
    write_json(output / "frozen.json", frozen)

    parameters = [p for p in model.parameters() if p.requires_grad]
    optimizer = torch.optim.AdamW(
        parameters, lr=cfg.learning_rate, weight_decay=0
    )
    reward_dir = output / "train"
    reward_dir.mkdir()
    reward = CausalReward(reward_dir)
    model.train()
    for step in range(cfg.max_steps):
        row = train.rows[step % len(train.rows)]
        optimizer.zero_grad(set_to_none=True)
        trials = []
        for i in range(cfg.num_generations):
            seed = cfg.seed + step * cfg.num_generations + i
            trial, terms = rollout(
                model, tok, row, seed, cfg.temperature, reward
            )
            # On-policy REINFORCE for the current proposal's discovery reward.
            if terms and trial["reward"] > 0:
                loss = (
                    -torch.stack(terms).sum()
                    * trial["reward"]
                    / cfg.num_generations
                )
                loss.backward()
            trials.append(trial)
        grad_norm = float(
            torch.nn.utils.clip_grad_norm_(
                parameters, 1.0, error_if_nonfinite=True
            )
        )
        if grad_norm:
            optimizer.step()
        with (reward_dir / "steps.jsonl").open("a") as stream:
            stream.write(
                json.dumps(
                    dict(
                        step=step + 1,
                        graph=row["graph"],
                        grad_norm=grad_norm,
                        trials=trials,
                    )
                )
                + "\n"
            )
        print(f"Step {step + 1}: {grad_norm=:.4f}", flush=True)
    model.save_pretrained(output / "adapter")
    trained = evaluate(
        model,
        tok,
        test.rows,
        args.attempts,
        cfg.temperature,
        output / "trained",
    )
    write_json(output / "trained.json", trained)
    summary = {
        arm: {
            key: fmean(r[key] for r in rows)
            for key in (
                "mean_pairwise_distance",
                "distinct_formulas",
                "total_novelty",
                "best_distance",
                "valid",
            )
        }
        for arm, rows in [("frozen", frozen), ("trained", trained)]
    }
    write_json(output / "comparison.json", summary)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
