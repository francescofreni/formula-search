"""Tests of the Codex client against a stand-in ``codex`` executable."""

from __future__ import annotations

import json
import stat
from pathlib import Path

import pytest

from discovery.codex import CodexClient, CodexError, usage

LOOP_SCHEMAS = (
    Path(__file__).parents[2] / "experiments" / "discovery_loop" / "schemas"
)

ANSWER = {
    "criterion_description": "T is a parent of Y.",
    "criterion_python": "def criterion(g, t, y):\n    return g.has_edge(t, y)",
    "rationale": "test",
}

# Writes the answers in turn to the --output-last-message file and prints
# Codex-style JSON events; an answer of null makes the call exit 1.
FAKE_CODEX = """#!{python}
import json, sys
from pathlib import Path
args = sys.argv[1:]
if args[:2] == ["login", "status"]:
    print("Logged in using ChatGPT")
    sys.exit(0)
state = Path({state!r})
answers = json.loads(state.read_text())
if args and args[-1] == "-":
    (state.parent / "stdin.txt").write_text(sys.stdin.read())
answer = answers.pop(0)
state.write_text(json.dumps(answers))
Path(args[args.index("--output-last-message") + 1]).write_text(
    json.dumps(answer) if not isinstance(answer, str) else answer
)
print("warning: not an event")
print(json.dumps({{"type": "item.completed",
                  "item": {{"type": "mcp_tool_call"}}}}))
print(json.dumps({{"type": "turn.completed", "usage": {{
    "input_tokens": 10, "cached_input_tokens": 4, "output_tokens": 3}}}}))
sys.exit(0 if answer is not None else 1)
"""


def fake_codex(tmp_path: Path, answers: list[object]) -> str:
    import sys

    state = tmp_path / "answers.json"
    state.write_text(json.dumps(answers))
    script = tmp_path / "codex"
    script.write_text(FAKE_CODEX.format(python=sys.executable, state=str(state)))
    script.chmod(script.stat().st_mode | stat.S_IEXEC)
    return str(script)


def answer_schemas(tmp_path: Path) -> Path:
    folder = tmp_path / "schemas"
    folder.mkdir(exist_ok=True)
    (folder / "characterize.json").write_text(
        json.dumps(
            {
                "type": "object",
                "additionalProperties": False,
                "required": list(ANSWER),
                "properties": {key: {"type": "string"} for key in ANSWER},
            }
        )
    )
    return folder


def client(tmp_path: Path, answers: list[object], retries: int = 1):
    return CodexClient(
        tmp_path / "logs",
        ["python", "-m", "some.tool_server", "--context", "m"],
        schemas=answer_schemas(tmp_path),
        model="some-model",
        reasoning_effort="high",
        retries=retries,
        executable=fake_codex(tmp_path, answers),
    )


def test_command(tmp_path: Path) -> None:
    command = client(tmp_path, []).command("falsify", "PROMPT", tmp_path)
    assert command[:2] == [command[0], "exec"]
    assert command[-1] == "-"
    for flag in (
        "--ephemeral",
        "--skip-git-repo-check",
        "--json",
        "--output-schema",
        "--output-last-message",
    ):
        assert flag in command
    assert command[command.index("--sandbox") + 1] == "workspace-write"
    assert command[command.index("--model") + 1] == "some-model"
    assert 'mcp_servers.discovery.command="python"' in command
    assert (
        'mcp_servers.discovery.args=["-m", "some.tool_server", '
        '"--context", "m"]' in command
    )
    assert 'model_reasoning_effort="high"' in command
    assert (
        'mcp_servers.discovery.default_tools_approval_mode="approve"'
        in command
    )


def test_run_validates_and_records_usage(tmp_path: Path) -> None:
    codex = client(tmp_path, [ANSWER])
    codex.check_login()
    reply = codex.run("characterize", "PROMPT")
    assert reply.output == ANSWER and reply.attempts == 1
    assert reply.usage.input_tokens == 10 and reply.usage.tool_calls == 1
    call_dir = tmp_path / "logs" / reply.call_id
    assert (call_dir / "prompt.md").read_text() == "PROMPT"
    assert reply.call_id == "00001_characterize"


def test_long_prompt_goes_through_stdin(tmp_path: Path) -> None:
    prompt = "x" * 300_000  # above the 128 KiB cap on one argument
    reply = client(tmp_path, [ANSWER]).run("characterize", prompt)
    assert reply.output == ANSWER
    assert (tmp_path / "stdin.txt").read_text() == prompt


def test_run_retries_bad_answers(tmp_path: Path) -> None:
    codex = client(tmp_path, [{"wrong": 1}, ANSWER])
    reply = codex.run("characterize", "PROMPT")
    assert reply.attempts == 2


def test_run_fails_after_retries(tmp_path: Path) -> None:
    codex = client(tmp_path, [None, "not json"], retries=1)
    with pytest.raises(CodexError, match="attempt 2"):
        codex.run("characterize", "PROMPT")


def test_call_ids_continue_after_resumption(tmp_path: Path) -> None:
    client(tmp_path, [ANSWER]).run("characterize", "P")
    reply = client(tmp_path, [ANSWER]).run("characterize", "P")
    assert reply.call_id == "00002_characterize"


def test_schemas_are_strict() -> None:
    paths = sorted(LOOP_SCHEMAS.glob("*.json"))
    assert paths
    for path in paths:
        role_schema = json.loads(path.read_text())
        assert role_schema["additionalProperties"] is False
        assert set(role_schema["required"]) == set(role_schema["properties"])


def test_usage_skips_non_events(tmp_path: Path) -> None:
    events = tmp_path / "events.jsonl"
    events.write_text('noise\n[1]\n{"type": "turn.completed"}\n')
    assert usage(events).input_tokens == 0
