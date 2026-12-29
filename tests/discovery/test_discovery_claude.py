"""Tests of the Claude client against a stand-in ``claude`` executable."""

from __future__ import annotations

import json
import os
import sys
import time
from pathlib import Path
from typing import Any

import pytest

from discovery.claude import ClaudeClient, ClaudeError, usage_limit
from experiments.discovery_loop import __main__ as loop

MODEL = "claude-some-model"
ANSWER = {"imports": [], "body": "", "notes": "done"}

# Prints the prepared events, keeps what it was given, and can wait.
FAKE = """#!{python}
import json, os, subprocess, sys, time
from pathlib import Path
here = Path({here!r})
(here / "stdin.txt").write_text(sys.stdin.read())
(here / "seen.json").write_text(json.dumps(
    {{"env": dict(os.environ), "cwd": os.getcwd()}}))
print("warning: not an event")
print((here / "events.jsonl").read_text(), flush=True)
if (here / "wait").exists():
    child = subprocess.Popen(["sleep", "60"])
    (here / "child").write_text(str(child.pid))
    time.sleep(60)
"""


def tool(key: str, name: str, output: str, error: bool = False, **given: Any):
    return [
        {
            "type": "assistant",
            "message": {
                "model": MODEL,
                "content": [
                    {"type": "tool_use", "id": key, "name": name}
                    | {"input": given}
                ],
            },
        },
        {
            "type": "user",
            "message": {
                "content": [
                    {
                        "type": "tool_result",
                        "tool_use_id": key,
                        "content": output,
                        "is_error": error,
                    }
                ]
            },
        },
    ]


def result(output: object = None, **more: Any) -> dict[str, Any]:
    return {
        "type": "result",
        "subtype": "success",
        "is_error": False,
        "structured_output": output,
        "usage": {
            "input_tokens": 1,
            "cache_creation_input_tokens": 2,
            "cache_read_input_tokens": 4,
            "output_tokens": 8,
            "output_tokens_details": {"thinking_tokens": 5},
        },
        **more,
    }


def client(tmp_path: Path, events: list[Any], **options: Any) -> ClaudeClient:
    (tmp_path / "events.jsonl").write_text(
        "\n".join(json.dumps(event) for event in events)
    )
    script = tmp_path / "claude"
    script.write_text(FAKE.format(python=sys.executable, here=str(tmp_path)))
    script.chmod(0o755)
    return ClaudeClient(
        tmp_path / "logs",
        ["python", "-m", "some.tools"],
        schemas=loop.HERE / "schemas",
        model=MODEL,
        executable=str(script),
        **options,
    )


def test_command(tmp_path: Path) -> None:
    secret = tmp_path / "secret.txt"
    secret.write_text("")
    call = client(
        tmp_path,
        [],
        reasoning_effort="xhigh",
        readable=[tmp_path / "code"],
        forbidden=[tmp_path / "results", secret],
        commands=["lean *"],
    ).command("prove", tmp_path / "call")
    at = call.index
    assert call[at("--model") + 1] == MODEL
    assert call[at("--effort") + 1] == "xhigh"
    assert call[at("--permission-mode") + 1] == "dontAsk"
    assert call[at("--setting-sources") + 1] == ""
    assert "--fallback-model" not in call
    allowed = call[at("--allowedTools") + 1 : at("--disallowedTools")]
    assert allowed == [
        f"Read(/{tmp_path}/code/**)",
        f"Read(/{tmp_path}/call/workdir/**)",
        f"Edit(/{tmp_path}/call/workdir/**)",
        "Bash(lean *)",
        "mcp__discovery",
    ]
    denied = call[at("--disallowedTools") + 1 : at("--effort")]
    assert denied == [f"Read(/{tmp_path}/results/**)", f"Read(/{secret})"]


def test_run_answers_and_records_usage(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("CLAUDE_CODE_SESSION_ID", "outer")
    events = [*tool("1", "mcp__discovery__x", "ok"), result(ANSWER)]
    prompt = "x" * 300_000  # above the 128 KiB cap on one argument
    reply = client(tmp_path, events, env={"A": "b"}).run("prove", prompt)
    assert reply.output == ANSWER and reply.attempts == 1
    assert reply.usage.input_tokens == 7
    assert reply.usage.cached_input_tokens == 4
    assert reply.usage.output_tokens == 8
    assert reply.usage.reasoning_output_tokens == 5
    assert reply.usage.tool_calls == 1
    assert (tmp_path / "stdin.txt").read_text() == prompt
    seen = json.loads((tmp_path / "seen.json").read_text())
    assert seen["cwd"].endswith("00001_prove/workdir")
    assert seen["env"]["A"] == "b"
    assert "CLAUDE_CODE_SESSION_ID" not in seen["env"]


@pytest.mark.parametrize(
    "events",
    [
        [],
        [result({"wrong": 1})],
        [result(None)],
        [result(ANSWER, is_error=True)],
        [
            {
                "type": "assistant",
                "message": {"model": "claude-other", "content": []},
            },
            result(ANSWER),
        ],
    ],
)
def test_bad_answers_fail(tmp_path: Path, events: list[Any]) -> None:
    with pytest.raises(ClaudeError):
        client(tmp_path, events).run("prove", "PROMPT")


def test_time_limit_stops_everything_and_keeps_the_events(
    tmp_path: Path,
) -> None:
    (tmp_path / "wait").write_text("")
    events = tool("1", "Read", "text", file_path="/a")
    with pytest.raises(ClaudeError, match="timed out"):
        client(tmp_path, events, timeout=2.0).run("prove", "PROMPT")
    log = tmp_path / "logs" / "00001_prove" / "events_1.jsonl"
    assert '"path":"/a"' in log.read_text()
    child = int((tmp_path / "child").read_text())
    for _ in range(50):
        state = Path(f"/proc/{child}/stat")
        if not state.exists() or state.read_text().split()[2] == "Z":
            break
        time.sleep(0.1)
    else:
        os.kill(child, 9)
        pytest.fail("a program of the call is still running")


@pytest.mark.parametrize(
    "events",
    [
        [
            {
                "type": "rate_limit_event",
                "rate_limit_info": {
                    "status": "rejected",
                    "rateLimitType": "five_hour",
                    "resetsAt": 1798377000,
                },
            },
            result(is_error=True, result="stopped"),
        ],
        [result(is_error=True, result="You've hit your session limit")],
    ],
)
def test_usage_limit(tmp_path: Path, events: list[Any]) -> None:
    with pytest.raises(ClaudeError):
        client(tmp_path, events, retries=3).run("prove", "PROMPT")
    folder = tmp_path / "logs" / "00001_prove"
    assert not (folder / "claude_2.jsonl").exists()
    assert "usage limit" in str(usage_limit(folder / "claude_1.jsonl"))
    assert '"message":"usage limit' in (folder / "events_1.jsonl").read_text()


def test_audit_reads_the_events(tmp_path: Path) -> None:
    denied = (
        "File is in a directory that is denied by your permission settings."
    )
    events = [
        *tool("1", "Read", "text", file_path="/w/code/lean/IdTheory/Set.lean"),
        *tool("2", "Read", denied, True, file_path="/w/results/a.json"),
        *tool("3", "Bash", "no", True, command="cat /w/results/b.json"),
        {"type": "system", "subtype": "permission_denied", "tool_use_id": "3"},
        *tool("4", "Glob", "/w/code/lean/reference/A.lean", pattern="*.lean"),
        result(ANSWER),
    ]
    log = tmp_path / "logs"
    assert not loop.audit(log, client(tmp_path, events).run("prove", "P"))
    for event in (
        tool("5", "Read", "text", file_path="/w/results/a.json"),
        tool("5", "Bash", "text", command="cat /w/results/a.json"),
        tool("5", "Grep", "/w/lean/reference/A.lean:3:text", pattern="x"),
    ):
        reply = client(tmp_path, [*events, *event]).run("prove", "P")
        assert loop.audit(log, reply)


def test_audit_tells_results_from_tool_results() -> None:
    def touched(path: str) -> list[str]:
        command = {"type": "command_execution", "command": f"cat {path}"}
        listed = {
            "type": "command_execution",
            "aggregated_output": f"{path}:1",
        }
        read = {"type": "file_read", "path": path}
        found = [loop._touched(item) for item in (command, listed, read)]
        assert found[0] == found[1] == found[2]
        return found[0]

    assert touched("/home/a/tool-results/b.txt") == []
    for path in ("results/a", "../results/a", "/w/results/a", "'results/a"):
        assert touched(path) == ["results/"]
    assert touched("code/lean/reference/A.lean") == ["lean/reference"]
