"""Resolve human-written experiment definitions into explicit independent cases."""

from __future__ import annotations

import json
import re
from dataclasses import asdict
from pathlib import Path
from typing import Any

from formula_search.baselines.id import parse_query
from formula_search.graph import ADMG
from formula_search.problem import SearchMethod

from .profiles import COSTS, PROFILES, TASKS

PROFILES_BY_NAME = {p.name: p for p in PROFILES}
METHODS = (SearchMethod.COMPLETE.value, SearchMethod.ASTAR.value)


def slug(value: Any) -> str:
    if not isinstance(value, str) or not re.fullmatch(
        r"[a-z0-9][a-z0-9_-]*", value
    ):
        raise ValueError(
            f"Use lowercase letters, digits, '-' or '_' in names: {value!r}"
        )
    return value


def keys(data: dict[str, Any], allowed: set[str], context: str) -> None:
    if not isinstance(data, dict):
        raise ValueError(f"{context} must be a JSON object")
    extra = data.keys() - allowed
    if extra:
        raise ValueError(f"Unknown {context} settings: {sorted(extra)}")


def integer(value: Any, name: str, minimum: int = 1) -> int:
    if type(value) is not int or value < minimum:
        raise ValueError(f"{name} must be an integer >= {minimum}")
    return value


def task_spec(value: Any) -> dict[str, str]:
    if isinstance(value, str):
        if value not in TASKS:
            raise ValueError(f"Unknown task {value}; choose {list(TASKS)}")
        task = TASKS[value]
        return {
            "name": value,
            "graph": task.graph,
            "treatment": task.treatment,
            "outcome": task.outcome,
        }
    keys(value, {"name", "graph", "treatment", "outcome"}, "task")
    slug(value["name"])
    graph = ADMG.parse(value["graph"])
    for field in ("treatment", "outcome"):
        if (
            not isinstance(value[field], str)
            or value[field] not in graph.nodes
        ):
            raise ValueError(f"{field} must name a single graph variable")
    parse_query(graph, value["treatment"], value["outcome"])
    return dict(value)


def strategy_spec(raw: dict[str, Any]) -> dict[str, Any]:
    method = raw["method"]
    if method not in METHODS:
        raise ValueError(f"Unknown method {method}; choose {METHODS}")
    allowed = {
        SearchMethod.COMPLETE: {"bound"},
        SearchMethod.ASTAR: {"profile", "max_pops"},
    }[method]
    keys(raw, allowed | {"name", "method", "repeats"}, "strategy")
    spec = {
        "name": slug(raw.get("name", method)),
        "method": method,
        "repeats": integer(raw.get("repeats", 1), "repeats"),
    }
    if method == SearchMethod.COMPLETE:
        spec["bound"] = integer(raw.get("bound", 4), "bound", 0)
    else:
        profile = raw.get("profile", "lookahead")
        if profile not in PROFILES_BY_NAME:
            raise ValueError(f"Unknown A* profile {profile}")
        spec.update(
            profile=asdict(PROFILES_BY_NAME[profile]),
            max_pops=integer(raw.get("max_pops", 1000), "max_pops"),
        )
    return spec


def load(path: Path) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    raw = json.loads(path.read_text())
    keys(
        raw,
        {
            "name",
            "description",
            "tasks",
            "strategies",
            "verifier_seed",
            "slurm",
        },
        "experiment",
    )
    tasks = [task_spec(t) for t in raw["tasks"]]
    strategies = [strategy_spec(s) for s in raw["strategies"]]
    for kind, items in (("task", tasks), ("strategy", strategies)):
        if not items or len({x["name"] for x in items}) != len(items):
            raise ValueError(f"Supply nonempty, uniquely named {kind}s")
    scheduler = {
        "concurrency": 2,
        "time": "7-00:00:00",
        "memory": "8G",
        **raw.get("slurm", {}),
    }
    keys(scheduler, {"concurrency", "time", "memory"}, "Slurm")
    integer(scheduler["concurrency"], "concurrency")
    if not re.fullmatch(r"(?:\d+-)?\d+:\d{2}:\d{2}", scheduler["time"]):
        raise ValueError("Slurm time must be [days-]hours:minutes:seconds")
    if not re.fullmatch(r"[1-9]\d*[MG]", scheduler["memory"]):
        raise ValueError("Slurm memory must be e.g. 8G or 512M")
    spec = {
        "name": slug(raw["name"]),
        "description": raw.get("description", ""),
        "tasks": tasks,
        "strategies": strategies,
        "verifier_seed": integer(
            raw.get("verifier_seed", 0), "verifier_seed", 0
        ),
        "slurm": scheduler,
    }
    cases = []
    for task in tasks:
        for strategy in strategies:
            for repeat in range(1, strategy["repeats"] + 1):
                cases.append(
                    {
                        "id": len(cases),
                        "task": task,
                        "strategy": strategy,
                        "repeat": repeat,
                        "verifier_seed": spec["verifier_seed"],
                        "costs": COSTS,
                        "prune_duplicates": True,
                        "path": f"{task['name']}/{strategy['name']}/repeat-{repeat:02d}",
                    }
                )
    return spec, cases
