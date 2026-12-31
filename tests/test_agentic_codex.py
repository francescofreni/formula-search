"""Exercise the common Codex transport without launching Codex."""

import json
from pathlib import Path
from subprocess import CompletedProcess
from unittest.mock import patch

import pytest

from discovery.codex import DiscoveryCodex
from formula_search.agentic import Codex, create_model, providers
from formula_search.agentic.codex import CodexError
from formula_search.pipeline import PipelineInput, Problem, SearchMethod, run


@pytest.fixture
def connector():
    with patch.object(
        providers, "create_model", wraps=providers.create_model
    ) as create:
        yield create


@pytest.fixture
def cli(monkeypatch):
    monkeypatch.setenv("OPENAI_API_KEY", "unused")
    monkeypatch.setenv("CODEX_API_KEY", "unused")
    replies = []
    calls = []

    def execute(args, *, env, **kwargs):
        assert "CODEX_API_KEY" not in env and "OPENAI_API_KEY" not in env
        if args[1:] == ["login", "status"]:
            return CompletedProcess(args, 0, "", "Logged in using ChatGPT")
        assert args[1] == "exec" and args[-1] == "-"
        assert 'forced_login_method="chatgpt"' in args
        assert "--ephemeral" in args
        assert "--no-subagents" in args
        schema = None
        if "--output-schema" in args:
            path = Path(args[args.index("--output-schema") + 1])
            schema = json.loads(path.read_text())
        prompt = kwargs["input"].decode()
        calls.append((args, prompt, schema))
        reply = replies.pop(0)
        if callable(reply):
            reply = reply(json.loads(prompt), schema)
        Path(args[args.index("--output-last-message") + 1]).write_text(reply)
        print("CLI warning\nnull", file=kwargs["stdout"])
        print(
            '{"type":"turn.completed","usage":{"input_tokens":42}}',
            file=kwargs["stdout"],
        )
        return CompletedProcess(args, 0)

    with patch(
        "formula_search.agentic.codex.subprocess.run", side_effect=execute
    ):
        yield replies, calls


def test_smoke_test_defaults_to_codex(cli, connector, monkeypatch, capsys):
    from formula_search.agentic.smoke_test import main

    replies, calls = cli
    replies.append("Hello")
    monkeypatch.setattr("sys.argv", ["smoke_test", "Hi"])
    main()
    connector.assert_called_once_with("codex", None, max_tokens=None)
    assert capsys.readouterr().out.strip() == "Hello"
    assert calls[0][1] == "Hi"


def test_one_step_and_best_first_use_codex_by_default(cli, connector):
    replies, calls = cli
    problem = Problem.parse("X -> Y", "p(Y | do(X))")
    replies.append('[{"formula":"p(Y | X)","derivation":"No confounding"}]')
    one = run(PipelineInput(problem, SearchMethod.ONE_STEP))
    assert one.verified_formulas == ["p(Y | X)"]
    assert calls[0][2] is None
    assert "--effort" in calls[0][0] and "medium" in calls[0][0]

    def choose(prompt, schema):
        options = prompt["options"]
        assert schema["properties"]["move"]["enum"] == [
            o["id"] for o in options
        ]
        move = next(o for o in options if o["rule"] in ("base", "submit"))
        return json.dumps({"move": move["id"]})

    replies.extend([choose, choose])
    best = run(PipelineInput(problem, SearchMethod.BEST_FIRST, max_steps=2))
    assert best.verified_formulas == one.verified_formulas
    assert best.distances == one.distances
    assert connector.call_count == 2
    assert len(calls) == 3
    for args, _, _ in calls:
        assert "read-only" in args
        assert not any("mcp_servers.discovery" in arg for arg in args)


@pytest.mark.parametrize("role", ["conjecture", "prove"])
def test_discovery_uses_same_transport_with_schema_logs_and_retry(
    cli, connector, tmp_path, role
):
    replies, calls = cli
    replies.extend(["[]", '{"ok": true}'])
    (tmp_path / f"{role}.json").write_text('{"type":"object"}')
    client = DiscoveryCodex(
        tmp_path,
        ["python", "-m", "tools"],
        schemas=tmp_path,
        model="test-model",
        reasoning_effort="high",
        service_tier="priority",
        mcp_env={"PYTHONPATH": "test-src"},
    )
    reply = client.run(role, "proof prompt")
    connector.assert_called_once()
    assert connector.call_args.args == ("codex", "test-model")
    assert connector.call_args.kwargs["timeout"] == 3600
    assert reply.output == {"ok": True}
    assert reply.usage.input_tokens == 84 and reply.attempts == 2
    assert (tmp_path / reply.call_id / "events_2.jsonl").exists()
    for args, prompt, schema in calls:
        assert "workspace-write" in args
        assert args[args.index("--effort") + 1] == "high"
        assert args[args.index("--service-tier") + 1] == "priority"
        assert 'mcp_servers.discovery.command="python"' in args
        assert 'mcp_servers.discovery.env={PYTHONPATH = "test-src"}' in args
        assert prompt == "proof prompt" and schema == {"type": "object"}


def test_lean_fallback_uses_connector_only_when_requested(cli, connector):
    from formula_search.lean import __main__ as lean
    from formula_search.lean.checker import Check

    replies, calls = cli
    args = [
        "--graph",
        "X -> Y",
        "--query",
        "p(Y | do(X))",
        "--formula",
        "p(Y | X)",
    ]
    with (
        patch.object(lean.LeanProject, "find"),
        patch("formula_search.lean.certify.find_proof", return_value=None),
        patch("formula_search.lean.llm.check", return_value=Check(True, "")),
    ):
        assert lean.main(args) == 1
        connector.assert_not_called()
        replies.append("trivial")
        assert lean.main([*args, "--provider", "codex"]) == 0
    connector.assert_called_once_with("codex", None)
    assert len(calls) == 1 and "read-only" in calls[0][0]


def test_failed_discovery_retains_usage_and_previous_logs(cli, tmp_path):
    replies, _ = cli
    replies.extend(["[]", "[]"])
    (tmp_path / "prove.json").write_text('{"type":"object"}')
    (tmp_path / "00002_prove").mkdir()
    client = DiscoveryCodex(tmp_path, ["tools"], schemas=tmp_path)
    reply = client.run("prove", "proof prompt")
    assert reply.call_id == "00003_prove"
    assert reply.output is None
    assert "failed after 2" in reply.record()["error"]
    assert reply.record()["usage"]["input_tokens"] == 84


def test_codex_refuses_api_billing_and_unsupported_formats():
    with pytest.raises(ValueError, match="Codex options"):
        create_model("chatgpt", codex_options={"executable": "test"})
    with pytest.raises(ValueError, match="API key"):
        create_model("codex", api_key="unused")
    codex = create_model("codex")
    with pytest.raises(ValueError, match="json_schema"):
        codex.complete("prompt", response_format={"type": "json_object"})
    status = CompletedProcess([], 0, "Logged in using an API key", "")
    with patch(
        "formula_search.agentic.codex.subprocess.run", return_value=status
    ) as call:
        with pytest.raises(CodexError, match="ChatGPT"):
            codex.complete("prompt")
        assert call.call_count == 1


def test_codex_keeps_startup_error_and_optional_logs(tmp_path, monkeypatch):
    monkeypatch.setenv("FORMULA_SEARCH_CODEX_LOG_DIR", str(tmp_path))

    def failed_start(args, **kwargs):
        if args[1] == "login":
            return CompletedProcess(args, 0, "Logged in using ChatGPT", "")
        print("Error: Operation not permitted", file=kwargs["stdout"])
        return CompletedProcess(args, 1)

    with patch(
        "formula_search.agentic.codex.subprocess.run", side_effect=failed_start
    ):
        with pytest.raises(CodexError, match="Operation not permitted"):
            Codex().complete("test")
    (log,) = tmp_path.glob("codex-*/events_1.jsonl")
    assert "Operation not permitted" in log.read_text()
