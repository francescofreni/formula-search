"""A second reasoning model: Claude, run as ``claude -p`` (Claude Code).

:class:`ClaudeClient` has the interface of
:class:`~discovery.codex.CodexClient`: each call plays one role in a fresh
session without state, runs in its own directory, answers with JSON that must
match the role's schema, and can use the tools of the MCP server given to the
client. It uses the account that Claude Code is signed in with.

A call loads no personal settings, memory or other MCP servers. It has no
sandbox: permission rules let it read the given directories, write only in its
working directory and run only the given commands, and everything else is
refused without asking.

Claude's event stream is kept as ``claude_<attempt>.jsonl``.
``events_<attempt>.jsonl`` holds the same actions in the form of Codex's
events, so that logs of both models are read in the same way.
"""

from __future__ import annotations

import json
import os
import re
import signal
import subprocess
import time
from collections.abc import Iterator, Sequence
from datetime import UTC, datetime
from pathlib import Path
from typing import Any

import jsonschema

from discovery.codex import Reply, Usage

TOOLS = "Bash,Read,Edit,Write,Grep,Glob"
# Variables of a surrounding Claude Code session are not passed on.
KEPT = ("CLAUDE_CONFIG_DIR", "CLAUDE_CODE_OAUTH_TOKEN")
LIMIT = re.compile(r"(hit|reached) your .*limit|usage limit", re.IGNORECASE)
# How a refused read is reported.
DENIED = "denied by your permission settings"


class ClaudeError(RuntimeError):
    """A Claude call failed on every attempt."""


class ClaudeClient:
    """Runs ``claude -p`` calls.

    :param log_dir: Directory of the calls' logs and working directories.
    :param mcp_command: Command that starts the MCP tool server.
    :param schemas: Directory of the roles' answer schemas
        (``<role>.json``).
    :param model: The full model name; an answer of another model is refused.
    :param reasoning_effort: The effort, or ``None`` for Claude's default.
    :param timeout: Seconds allowed per attempt.
    :param retries: Further attempts after a failed one.
    :param executable: The program, by default ``claude``.
    :param mcp_env: Environment variables of the MCP tool server.
    :param env: Further environment variables of the call.
    :param readable: Directories the call may read, besides its own.
    :param forbidden: Files and directories the call may not read.
    :param commands: Shell commands the call may run, as permission patterns
        such as ``"lean *"``.
    """

    name = "Claude"
    error: type[ClaudeError] = ClaudeError

    def __init__(
        self,
        log_dir: str | Path,
        mcp_command: Sequence[str],
        *,
        schemas: str | Path,
        model: str,
        reasoning_effort: str | None = None,
        timeout: float = 3600.0,
        retries: int = 0,
        executable: str | None = None,
        mcp_env: dict[str, str] | None = None,
        env: dict[str, str] | None = None,
        readable: Sequence[str | Path] = (),
        forbidden: Sequence[str | Path] = (),
        commands: Sequence[str] = (),
    ) -> None:
        self.log_dir = Path(log_dir)
        self.mcp_command = list(mcp_command)
        self.schemas = Path(schemas)
        self.model = model
        self.reasoning_effort = reasoning_effort
        self.timeout = timeout
        self.retries = retries
        self.executable = executable or self.name.lower()
        self.mcp_env = dict(mcp_env or {})
        self.env = dict(env or {})
        self.readable = [Path(p) for p in readable]
        self.forbidden = [Path(p) for p in forbidden]
        self.commands = list(commands)
        self._calls = len(list(self.log_dir.glob("[0-9]*_*")))

    def command(self, role: str, call_dir: Path) -> list[str]:
        """Return the ``claude -p`` command of a call; the prompt is read
        from stdin."""
        server, *arguments = self.mcp_command
        servers = {
            "discovery": {
                "command": server,
                "args": arguments,
                "env": self.mcp_env,
            }
        }
        workdir = call_dir / "workdir"
        allowed = [
            *(_rule("Read", p) for p in (*self.readable, workdir)),
            _rule("Edit", workdir),
            *(f"Bash({c})" for c in self.commands),
            "mcp__discovery",
        ]
        command = [
            self.executable,
            "-p",
            "--model",
            self.model,
            "--output-format",
            "stream-json",
            "--verbose",
            "--no-session-persistence",
            "--setting-sources",
            "",
            "--strict-mcp-config",
            "--mcp-config",
            json.dumps({"mcpServers": servers}),
            "--json-schema",
            (self.schemas / f"{role}.json").read_text(),
            "--tools",
            TOOLS,
            "--permission-mode",
            "dontAsk",
            "--permission-prompts",
            "none",
            "--allowedTools",
            *allowed,
        ]
        if self.forbidden:
            command += [
                "--disallowedTools",
                *(_rule("Read", p) for p in self.forbidden),
            ]
        if self.reasoning_effort:
            command += ["--effort", self.reasoning_effort]
        return command

    def environment(self) -> dict[str, str]:
        """The environment of a call."""
        kept = {
            key: value
            for key, value in os.environ.items()
            if not key.startswith("CLAUDE") or key in KEPT
        }
        return {
            **kept,
            "CLAUDE_CODE_DISABLE_AUTO_MEMORY": "1",
            "BASH_DEFAULT_TIMEOUT_MS": "600000",
            "BASH_MAX_TIMEOUT_MS": "1800000",
            **self.env,
        }

    def run(self, role: str, prompt: str) -> Reply:
        """Run a call, retrying a failed attempt.

        An attempt fails if Claude reports an error or times out, if another
        model answered, or if the answer is not valid for the role's schema.
        No attempt follows one that met the usage limit.

        :raises ClaudeError: If every attempt fails.
        """
        role_schema = json.loads((self.schemas / f"{role}.json").read_text())
        self._calls += 1
        call_id = f"{self._calls:05d}_{role}"
        call_dir = (self.log_dir / call_id).resolve()
        (call_dir / "workdir").mkdir(parents=True, exist_ok=True)
        (call_dir / "prompt.md").write_text(prompt)
        self.prepare(call_dir)

        start = time.perf_counter()
        failures: list[str] = []
        for attempt in range(1, self.retries + 2):
            raw = call_dir / f"{self.name.lower()}_{attempt}.jsonl"
            events = call_dir / f"events_{attempt}.jsonl"
            try:
                try:
                    self._execute(role, prompt, call_dir, raw)
                finally:
                    # Also for a stopped call: its actions are audited.
                    self.convert(raw, events)
                output = self.answer(raw)
                jsonschema.validate(output, role_schema)
            except (
                ClaudeError,
                OSError,
                ValueError,
                subprocess.TimeoutExpired,
                jsonschema.ValidationError,
            ) as error:
                failures.append(f"attempt {attempt}: {str(error)[:2000]}")
                if self.usage_limit(raw):
                    break
                continue
            (call_dir / "last_message.json").write_text(json.dumps(output))
            return Reply(
                call_id,
                output,
                self.usage(raw),
                time.perf_counter() - start,
                attempt,
            )
        raise self.error(
            f"{self.name} call {call_id} failed; see {call_dir}: "
            + "; ".join(failures)
        )

    def prepare(self, call_dir: Path) -> None:
        """Write what a call needs besides its prompt: nothing here."""

    def stdin(self, prompt: str) -> bytes:
        """What the program reads from stdin."""
        return prompt.encode()

    def convert(self, raw: Path, events: Path) -> None:
        """Write the log ``raw`` as Codex-style events."""
        convert(raw, events)

    def answer(self, raw: Path) -> dict[str, Any]:
        """The answer in the log ``raw``."""
        return answer(raw, self.model)

    def usage(self, raw: Path) -> Usage:
        """The effort recorded in the log ``raw``."""
        return usage(raw)

    def usage_limit(self, raw: Path) -> str | None:
        """The usage limit that ended the call, if one did."""
        return usage_limit(raw)

    def _execute(
        self, role: str, prompt: str, call_dir: Path, raw: Path
    ) -> None:
        """Run one attempt. At the time limit the programs that the call
        started are stopped with it."""
        with raw.open("w") as stream:
            process = subprocess.Popen(
                self.command(role, call_dir),
                cwd=call_dir / "workdir",
                env=self.environment(),
                stdin=subprocess.PIPE,
                stdout=stream,
                stderr=subprocess.STDOUT,
                start_new_session=True,
            )
            try:
                process.communicate(self.stdin(prompt), timeout=self.timeout)
            except BaseException:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
                raise


def _rule(tool: str, path: Path) -> str:
    """The permission rule of ``tool`` for a file or everything in a
    directory. An absolute path starts with two slashes."""
    pattern = f"/{path.resolve()}"
    return f"{tool}({pattern})" if path.is_file() else f"{tool}({pattern}/**)"


def _events(raw: Path) -> Iterator[dict[str, Any]]:
    """The JSON events of a log; other lines, such as warnings, are
    skipped."""
    if not raw.exists():
        return
    for line in raw.read_text(errors="replace").splitlines():
        try:
            event = json.loads(line)
        except ValueError:
            continue
        if isinstance(event, dict):
            yield event


def _result(raw: Path) -> dict[str, Any] | None:
    found = None
    for event in _events(raw):
        if event.get("type") == "result":
            found = event
    return found


def answer(raw: Path, model: str) -> dict[str, Any]:
    """The structured answer of a call.

    :raises ClaudeError: If there is none or another model took part.
    """
    for event in _events(raw):
        if event.get("type") == "assistant":
            used = event["message"].get("model")
            if used not in (model, "<synthetic>", None):
                raise ClaudeError(f"{used} answered instead of {model}")
    result = _result(raw)
    if result is None:
        raise ClaudeError("Claude ended without a result")
    output = result.get("structured_output")
    if result.get("is_error") or not isinstance(output, dict):
        raise ClaudeError(
            f"{result.get('subtype')}: {result.get('result') or 'no answer'}"
        )
    return output


def usage(raw: Path) -> Usage:
    """The effort of a call, with cached tokens counted as input."""
    counts = (_result(raw) or {}).get("usage") or {}
    cached = counts.get("cache_read_input_tokens") or 0
    details = counts.get("output_tokens_details") or {}
    return Usage(
        input_tokens=(counts.get("input_tokens") or 0)
        + (counts.get("cache_creation_input_tokens") or 0)
        + cached,
        cached_input_tokens=cached,
        output_tokens=counts.get("output_tokens") or 0,
        reasoning_output_tokens=details.get("thinking_tokens") or 0,
        tool_calls=sum(
            block["name"].startswith("mcp__")
            for event in _events(raw)
            if event.get("type") == "assistant"
            for block in _blocks(event)
            if block.get("type") == "tool_use"
        ),
    )


def usage_limit(raw: Path) -> str | None:
    """What a call says about the usage limit that ended it, else
    ``None``."""
    result = _result(raw)
    if result is not None and not result.get("is_error"):
        return None
    for event in _events(raw):
        info = event.get("rate_limit_info") or {}
        if info.get("status") == "rejected":
            until = info.get("resetsAt")
            when = datetime.fromtimestamp(until, UTC) if until else "unknown"
            return f"usage limit ({info.get('rateLimitType')}), reset: {when}"
    text = str((result or {}).get("result") or "")
    return f"usage limit: {text}" if LIMIT.search(text) else None


def _blocks(event: dict[str, Any]) -> list[dict[str, Any]]:
    content = event["message"].get("content")
    if not isinstance(content, list):
        return []
    return [block for block in content if isinstance(block, dict)]


def _text(content: object) -> str:
    if isinstance(content, list):
        return "\n".join(
            str(part.get("text", "")) if isinstance(part, dict) else str(part)
            for part in content
        )
    return str(content or "")


def _item(name: str, given: dict[str, Any], output: str) -> dict[str, Any]:
    """A tool call as an item of Codex's events. A search counts as a
    command, because its output can show lines of files."""
    if name == "Bash":
        command = str(given.get("command", ""))
    elif name in ("Grep", "Glob"):
        command = f"{name} {json.dumps(given)}"
    elif name == "Read":
        return {"type": "file_read", "path": given.get("file_path")}
    elif name in ("Edit", "Write"):
        return {"type": "file_change", "path": given.get("file_path")}
    else:
        return {"type": "mcp_tool_call", "tool": name, "arguments": given}
    return {
        "type": "command_execution",
        "command": command,
        "aggregated_output": output,
    }


def _tool_calls(
    raw: Path,
) -> Iterator[tuple[str, dict[str, Any], str, bool]]:
    """The tool calls of a log: name, input, output, and whether the
    permission rules refused the call."""
    calls: dict[str, dict[str, Any]] = {}
    outputs: dict[str, str] = {}
    refused: set[str] = set()
    for event in _events(raw):
        if event.get("subtype") == "permission_denied":
            refused.add(str(event.get("tool_use_id")))
        if event.get("type") not in ("assistant", "user"):
            continue
        for block in _blocks(event):
            if block.get("type") == "tool_use":
                calls[block["id"]] = block
            elif block.get("type") == "tool_result":
                key = block["tool_use_id"]
                outputs[key] = _text(block.get("content"))
                if block.get("is_error") and DENIED in outputs[key]:
                    refused.add(key)
    for key, block in calls.items():
        output = outputs.get(key, "")
        yield block["name"], block.get("input") or {}, output, key in refused


def convert(raw: Path, events: Path) -> None:
    """Write the tool calls of the log ``raw`` as Codex-style events. A call
    that the permission rules refused did nothing and has the type
    ``refused``. A usage limit becomes an ``error`` event."""
    lines: list[dict[str, Any]] = []
    for name, given, output, refused in _tool_calls(raw):
        if name == "StructuredOutput":
            continue
        item = _item(name, given, output)
        if refused:
            item = {"type": "refused", "call": item}
        lines.append({"type": "item.completed", "item": item})
    limit = usage_limit(raw)
    if limit is not None:
        lines.append({"type": "error", "message": limit})
    events.write_text(
        "".join(
            json.dumps(line, separators=(",", ":"), ensure_ascii=False) + "\n"
            for line in lines
        )
    )
