"""Summarize discovery-loop iterations as ``loop.json`` and ``report.md``.

Usage, from the repository root::

    python -m experiments.discovery_loop.report --out DIR \
        --iteration NAME=RESULTS_DIR [--iteration ...]

Each ``RESULTS_DIR`` is one iteration's results folder, holding
``shapes/`` and ``library/`` (either may be missing).
"""

from __future__ import annotations

import argparse
from pathlib import Path
from typing import Any

from discovery.loop.library import rendered
from experiments._runner.storage import write_json
from experiments.discovery_loop.checks import (
    matching_proofs,
    selected_records,
)

USAGE = ("input_tokens", "output_tokens", "reasoning_output_tokens")


def _usage(calls: list[dict[str, Any]]) -> dict[str, float]:
    total = dict.fromkeys(USAGE, 0.0) | {"calls": 0.0, "seconds": 0.0}
    for call in calls:
        if "usage" not in call:
            continue
        total["calls"] += 1
        total["seconds"] += call.get("seconds", 0.0)
        for key in USAGE:
            total[key] += call["usage"].get(key, 0)
    return total


def iteration(path: Path) -> dict[str, Any]:
    out: dict[str, Any] = {"shapes": {}}
    calls: list[dict[str, Any]] = []
    shapes = path / "shapes"
    criteria = [
        *shapes.glob("conjecture_*.json"),
        *shapes.glob("exact_*.json"),
    ]
    for _, data in selected_records(shapes, criteria):
        rounds = data.get("rounds", [])
        answer = data.get("answer") or {}
        shape = {
            "shape": data["shape"],
            "status": data["status"],
            "criterion": (
                rendered(data) if "drops" in data else data["rendered"]
            ),
            "falsification": data.get("falsification"),
            "rounds": len(rounds),
            "derivations": answer.get("derivations"),
            "counterexamples": answer.get("counterexamples"),
            "proofs": {},
        }
        calls += [r["call"] for r in rounds]
        for direction, p, _ in matching_proofs(shapes, data):
            shape["proofs"][direction] = {
                "status": p["status"],
                "theorem": p["theorem"],
                "axioms": p["axioms"],
                "attempts": len(p["attempts"]),
            }
            calls += [a["call"] for a in p["attempts"]]
        out["shapes"][str(data["index"])] = shape
    library = (path / "library").glob("discovered_*.json")
    out["library"] = [
        record for _, record in selected_records(shapes, library)
    ]
    out["usage"] = _usage(calls)
    return out


def _markdown(data: dict[str, Any]) -> str:
    lines = ["# Discovery loop", ""]
    for name, it in data.items():
        lines += [f"## Iteration {name}", ""]
        u = it["usage"]
        lines.append(
            f"Codex: {u['calls']:.0f} calls, {u['seconds'] / 3600:.1f} h, "
            f"{u['output_tokens']:.0f} output tokens."
        )
        for index, s in it["shapes"].items():
            lines += [
                "",
                f"### Shape {index}: {s['shape']}",
                "",
                f"- Criterion ({s['status']}, {s['rounds']} rounds): "
                f"{s['criterion']}",
                f"- Falsification: {s['falsification']}",
            ]
            for direction, p in s["proofs"].items():
                lines.append(
                    f"- {direction}: {p['status']} (`{p['theorem']}`, "
                    f"axioms {p['axioms']}, {p['attempts']} attempts)"
                )
            for d in s["derivations"] or []:
                lines.append(f"- Derivation, case {d['case']}:")
                lines += [
                    f"  - {st['rule']}: {st['result']} ({st['condition']})"
                    for st in d["steps"]
                ]
        if it["library"]:
            lines += ["", "Added to the library:", ""]
            lines += [
                f"- `{r['id']}`: {r['name']} when {r['rendered']} "
                f"({r['theorems']})"
                for r in it["library"]
            ]
        lines.append("")
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(prog="report")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--iteration", action="append", default=[])
    args = parser.parse_args()
    data = {}
    for spec in args.iteration:
        name, path = spec.split("=", 1)
        data[name] = iteration(Path(path))
    args.out.mkdir(parents=True, exist_ok=True)
    write_json(args.out / "loop.json", data)
    (args.out / "report.md").write_text(_markdown(data))


if __name__ == "__main__":
    main()
