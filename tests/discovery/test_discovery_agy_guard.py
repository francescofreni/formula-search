"""Tests of the guard of ``agy`` calls."""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path
from typing import Any

import pytest

from discovery import agy_guard


@pytest.fixture
def policy(tmp_path: Path) -> dict[str, Any]:
    for folder in ("code/lean/IdTheory", "code/lean/reference", "results"):
        (tmp_path / folder).mkdir(parents=True)
    for name in ("code/lean/IdTheory/A.lean", "code/lean/reference/B.lean"):
        (tmp_path / name).write_text("text")
    (tmp_path / "results" / "r.json").write_text("{}")
    (tmp_path / "work" / ".agents").mkdir(parents=True)
    (tmp_path / "work" / "p.lean").write_text("text")
    (tmp_path / "work" / "link").symlink_to(tmp_path / "results")
    return {
        "workdir": str(tmp_path / "work"),
        "readable": [str(tmp_path / "code")],
        "forbidden": [
            str(tmp_path / "results"),
            str(tmp_path / "code/lean/reference"),
        ],
        "commands": [
            *([c] for c in "lean cat head tail grep ls wc diff echo".split()),
            *([c] for c in ("cp", "mv", "mkdir", "tee")),
            ["sed", "-n"],
            ["/venv/python", "-m", "discovery.loop.lean"],
        ],
        "log": str(tmp_path / "log.jsonl"),
    }


def run(policy: dict[str, Any], command: str) -> str:
    call = {"name": "run_command", "args": {"CommandLine": command}}
    return agy_guard.decide(policy, call)["decision"]


ALLOWED = [
    "lean p.lean",
    "timeout 600 lean p.lean 2>&1 | head -50",
    "cat p.lean ../code/lean/IdTheory/A.lean | tee b.lean > /dev/null",
    "lean p.lean 2>&1 | tee out.log | head -5; wc -l out.log",
    "grep -n 'theorem\\|def' p.lean | head -5",
    'grep -nE "^(private )?theorem (a|b)" ../code/lean/IdTheory/*.lean',
    'grep -n "x$" p.lean',
    "grep -rn 'a > b && c' ../code/lean/IdTheory",
    "sed -n '10,20p;30p' p.lean",
    "sed -n '/^theorem a/,/^end/p' p.lean",
    'F=../code/lean/IdTheory/A.lean; sed -n 1,3p $F; head -3 "$F"',
    "tee a.lean <<'EOF'\ntheorem x : `a` $(b) > c := by\n  simp; exact h\nEOF\nlean a.lean",
    "cd ../code/lean/IdTheory && ls && head -3 A.lean",
    "/venv/python -m discovery.loop.lean spec.json p.lean scratch",
    "cp ../code/lean/IdTheory/A.lean b.lean",
    "mkdir -p parts",
    "lean p.lean 2>/dev/null",
    "lean -o p.olean p.lean",
    "lean -DmaxHeartbeats=400000 --json p.lean",
    "lean a.lean &\nlean b.lean 2>&1 | tail -3",
]
REFUSED = [
    "cat p.lean > b.lean",
    "head -2 < p.lean",
    "cat p.lean | tee ../code/x",
    "cat p.lean | tee .agents/hooks.json",
    "python -c 'print(1)'",
    "bash x.sh",
    "PATH=/tmp lean p.lean",
    "A=b lean p.lean",
    "cat ../results/r.json",
    "cat link/r.json",
    "cat ../resul*/r.json",
    "R=../results; cat $R/r.json",
    "cd ../results",
    "cd .. && cat results/r.json",
    "head -3 < ../results/r.json",
    "cat ../code/lean/reference/B.lean",
    "grep -rn x ../code/lean",
    "grep -rn x ..",
    "ls -R ../code",
    "grep --file=../results/r.json p.lean",
    "cat /etc/passwd",
    "echo x > ../code/x",
    "echo x > .agents/hooks.json",
    "echo x > ../outside.txt",
    "cp p.lean ../code/lean/IdTheory/A.lean",
    "cp ../results/r.json r.json",
    "mv p.lean ../code/p.lean",
    "sed -i s/a/b/ p.lean",
    "sed -n 'w ../code/x' p.lean",
    "sed -n '1e id' p.lean",
    "sed -n 1p -i p.lean",
    "echo $(cat ../results/r.json)",
    "echo `id`",
    'echo "$(id)"',
    "cat <(id)",
    "for f in a b; do lean $f; done",
    "tee a <<EOF\n$(id)\nEOF",
    "lean p.lean | xargs rm",
    "echo $HOME",
    "echo 'unclosed",
    "grep -f../results/r.json p.lean",
    "grep -f ../results/r.json p.lean",
    "lean -o ../code/x.olean p.lean",
    "lean --o=../code/x.olean p.lean",
    "lean --load-dynlib=x.so p.lean",
]


@pytest.mark.parametrize("command", ALLOWED)
def test_allowed_commands(policy: dict[str, Any], command: str) -> None:
    call = {"name": "run_command", "args": {"CommandLine": command}}
    assert agy_guard.decide(policy, call) == {"decision": "allow"}


@pytest.mark.parametrize("command", REFUSED)
def test_refused_commands(policy: dict[str, Any], command: str) -> None:
    assert run(policy, command) == "deny"


def test_file_tools(policy: dict[str, Any], tmp_path: Path) -> None:
    def decision(name: str, **args: str) -> str:
        return agy_guard.decide(policy, {"name": name, "args": args})[
            "decision"
        ]

    good = str(tmp_path / "code/lean/IdTheory/A.lean")
    assert decision("view_file", AbsolutePath=good) == "allow"
    assert (
        decision("grep_search", SearchPath=str(Path(good).parent)) == "allow"
    )
    own = str(tmp_path / "work/n.lean")
    assert decision("write_to_file", TargetFile=own) == "allow"
    assert decision("replace_file_content", TargetFile=own) == "allow"
    assert decision("command_status", CommandId="1") == "allow"
    for path in (
        "results/r.json",
        "code/lean/reference/B.lean",
        "work/link/r",
    ):
        assert decision("read_file", Path=str(tmp_path / path)) == "deny"
    assert decision("grep_search", SearchPath=str(tmp_path / "code")) == "deny"
    assert decision("write_to_file", TargetFile=good) == "deny"
    hooks = str(tmp_path / "work/.agents/hooks.json")
    assert decision("write_to_file", TargetFile=hooks) == "deny"
    assert decision("view_file") == "deny"
    for name in ("search_web", "read_url_content", "invoke_subagent", "new"):
        assert decision(name, Path=good) == "deny"


def test_hook_program(policy: dict[str, Any], tmp_path: Path) -> None:
    file = tmp_path / "policy.json"
    file.write_text(json.dumps(policy))

    def hook(given: str, *arguments: str) -> dict[str, str]:
        done = subprocess.run(
            [sys.executable, agy_guard.__file__, *arguments],
            input=given,
            capture_output=True,
            text=True,
        )
        assert done.returncode == 0
        return json.loads(done.stdout)

    call = {"name": "run_command", "args": {"CommandLine": "lean p.lean"}}
    given = json.dumps({"toolCall": call, "stepIdx": 1})
    assert hook(given, str(file))["decision"] == "allow"
    entry = json.loads(Path(policy["log"]).read_text())
    assert entry == {"call": call, "decision": "allow", "reason": ""}
    # Broken input or a missing policy refuses the call.
    assert hook("nonsense", str(file))["decision"] == "deny"
    assert hook(given, str(tmp_path / "none"))["decision"] == "deny"
