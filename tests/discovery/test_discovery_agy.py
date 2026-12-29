"""Tests of the ``agy`` client against a stand-in executable."""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any

import pytest

from discovery.agy import AgyClient, AgyError
from experiments.discovery_loop import __main__ as loop

ANSWER = {"imports": [], "body": "", "notes": "done"}

# Asks the call's hook about two commands, then prints the prepared events.
FAKE = """#!{python}
import json, subprocess, sys
from pathlib import Path
here = Path({here!r})
(here / "stdin.txt").write_text(sys.stdin.read())
hooks = json.loads(Path(".agents/hooks.json").read_text())
command = hooks["guard"]["PreToolUse"][0]["hooks"][0]["command"]
for text in ("lean a.lean", "cat {here}/results/a"):
    call = {{"name": "run_command", "args": {{"CommandLine": text}}}}
    subprocess.run(command, shell=True, text=True, check=True,
                   input=json.dumps({{"toolCall": call}}))
print("warning: not an event")
print((here / "events.jsonl").read_text())
"""


def client(tmp_path: Path, model: str = "m-high", **result: Any) -> AgyClient:
    usage = {"input_tokens": 1, "cache_read_tokens": 4, "output_tokens": 8}
    events = [
        {"event": "init", "init": {"model": "m-high"}},
        {"event": "result", "result": {"usage": usage, **result}},
    ]
    (tmp_path / "events.jsonl").write_text(
        "\n".join(json.dumps(event) for event in events)
    )
    script = tmp_path / "agy"
    script.write_text(FAKE.format(python=sys.executable, here=str(tmp_path)))
    script.chmod(0o755)
    (tmp_path / "results").mkdir(exist_ok=True)
    return AgyClient(
        tmp_path / "logs",
        [],
        schemas=loop.HERE / "schemas",
        model=model,
        executable=str(script),
        forbidden=[tmp_path / "results"],
        commands=["lean", "cat"],
    )


def test_run(tmp_path: Path) -> None:
    agy = client(tmp_path, status="SUCCESS", structured_output=ANSWER)
    reply = agy.run("prove", "PROMPT\nline")
    assert reply.output == ANSWER
    assert reply.usage.input_tokens == 5 and reply.usage.output_tokens == 8
    given = json.loads((tmp_path / "stdin.txt").read_text())
    assert given["message"]["content"] == "PROMPT\nline"
    folder = tmp_path / "logs" / "00001_prove"
    settings = json.loads((folder / "settings.json").read_text())
    allowed = settings["permissions"]["allow"]
    assert "command(lean)" in allowed and "command(*)" not in allowed
    assert f"write_file({folder}/workdir)" in allowed
    assert settings["useG1Credits"] is False
    lines = (folder / "events_1.jsonl").read_text().splitlines()
    items = [json.loads(line)["item"] for line in lines]
    assert items[0] == {"type": "command_execution", "command": "lean a.lean"}
    # The refused command opened nothing, so the audit accepts the call.
    assert items[1]["type"] == "refused"
    assert loop.audit(tmp_path / "logs", reply) == []


@pytest.mark.parametrize(
    "result",
    [
        {},
        {"status": "SUCCESS"},
        {"status": "SUCCESS", "structured_output": {"wrong": 1}},
        {"status": "ERROR", "structured_output": ANSWER},
    ],
)
def test_bad_answers_fail(tmp_path: Path, result: dict[str, Any]) -> None:
    with pytest.raises(AgyError):
        client(tmp_path, **result).run("prove", "PROMPT")


def test_another_model_is_refused(tmp_path: Path) -> None:
    agy = client(tmp_path, "m-low", status="SUCCESS", structured_output=ANSWER)
    with pytest.raises(AgyError, match="m-high answered"):
        agy.run("prove", "PROMPT")


def test_usage_limit(tmp_path: Path) -> None:
    agy = client(tmp_path, status="ERROR", error="Quota limit reached")
    with pytest.raises(AgyError):
        agy.run("prove", "PROMPT")
    folder = tmp_path / "logs" / "00001_prove"
    assert '"message":"usage limit' in (folder / "events_1.jsonl").read_text()


def test_the_loop_picks_the_program_by_the_model(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    for name, program, model in (
        ("agy-gemini-x", "agy", "gemini-x"),
        ("claude-x", "claude", "claude-x"),
        ("gpt-x", "codex", "gpt-x"),
    ):
        monkeypatch.setattr(loop, "MODEL", name)
        chosen = loop.client(tmp_path, tmp_path / "context")
        assert (chosen.executable, chosen.model) == (program, model)
