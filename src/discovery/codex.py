"""The reasoning model: OpenAI Codex CLI, run as ``codex exec``.

Each call plays one role, such as ``conjecture`` or ``prove``, in a fresh,
ephemeral Codex session: no state is carried between calls. Codex signs in
with the account stored in ``CODEX_HOME`` (``~/.codex`` by default);
:meth:`CodexClient.check_login` requires a ChatGPT sign-in, so that calls
use the ChatGPT subscription.

A call runs in its own directory with Codex's ``workspace-write`` sandbox,
answers with JSON that must match the role's schema (``--output-schema``),
and can use the tools of the MCP server given to the client. Codex's event
stream (``--json``) is kept as the call's log, and its token counts are
recorded as the effort of the call.
"""

from __future__ import annotations

import json
import subprocess
import time
from collections.abc import Sequence
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, Protocol

import jsonschema


class CodexError(RuntimeError):
    """A Codex call failed on every attempt."""


@dataclass(frozen=True)
class Usage:
    """The effort of one call, as Codex reports it.

    :param input_tokens: Input tokens, cached ones included.
    :param cached_input_tokens: Input tokens read from Codex's cache.
    :param output_tokens: Output tokens, reasoning included.
    :param reasoning_output_tokens: Reasoning tokens, when reported.
    :param tool_calls: Calls of MCP tools.
    """

    input_tokens: int = 0
    cached_input_tokens: int = 0
    output_tokens: int = 0
    reasoning_output_tokens: int = 0
    tool_calls: int = 0


@dataclass(frozen=True)
class Reply:
    """The answer of one call.

    :param call_id: The call's id, also the name of its log directory.
    :param output: The JSON answer, valid for the role's schema.
    :param usage: The call's effort.
    :param seconds: Wall-clock time of the call, retries included.
    :param attempts: The number of attempts made.
    """

    call_id: str
    output: dict[str, Any]
    usage: Usage
    seconds: float
    attempts: int

    def record(self) -> dict[str, Any]:
        """Return the call as a ``codex_calls`` memory record."""
        return {
            "call_id": self.call_id,
            "usage": asdict(self.usage),
            "seconds": self.seconds,
            "attempts": self.attempts,
        }


class ReasoningModel(Protocol):
    """Anything that answers a role's prompt with JSON."""

    def run(self, role: str, prompt: str) -> Reply: ...


class CodexClient:
    """Runs ``codex exec`` calls.

    :param log_dir: Directory of the calls' logs and working directories.
    :param mcp_command: Command that starts the MCP tool server, such as
        ``[python, "-m", "some.tool_server", "--context", file]``.
    :param model: The model, or ``None`` for Codex's default.
    :param reasoning_effort: The effort, or ``None`` for Codex's default.
    :param service_tier: The service tier (``"priority"`` is fast mode),
        or ``None`` for Codex's default.
    :param timeout: Seconds allowed per attempt.
    :param retries: Further attempts after a failed one.
    :param executable: The Codex executable.
    :param schemas: Directory of the roles' answer schemas
        (``<role>.json``).
    :param mcp_env: Environment variables of the MCP tool server.
    """

    def __init__(
        self,
        log_dir: str | Path,
        mcp_command: Sequence[str],
        *,
        schemas: str | Path,
        model: str | None = None,
        reasoning_effort: str | None = None,
        service_tier: str | None = None,
        timeout: float = 3600.0,
        retries: int = 1,
        executable: str = "codex",
        mcp_env: dict[str, str] | None = None,
    ) -> None:
        self.log_dir = Path(log_dir)
        self.mcp_command = list(mcp_command)
        self.model = model
        self.reasoning_effort = reasoning_effort
        self.service_tier = service_tier
        self.timeout = timeout
        self.retries = retries
        self.executable = executable
        self.schemas = Path(schemas)
        self.mcp_env = dict(mcp_env or {})
        # Call ids continue after the calls already logged, on resumption.
        self._calls = len(list(self.log_dir.glob("[0-9]*_*")))

    def check_login(self) -> None:
        """Check that Codex is signed in with a ChatGPT account.

        :raises CodexError: If it is not.
        """
        status = subprocess.run(
            [self.executable, "login", "status"],
            capture_output=True,
            text=True,
            timeout=60,
        )
        text = status.stdout + status.stderr
        if status.returncode != 0 or "ChatGPT" not in text:
            raise CodexError(
                f"Codex is not signed in with ChatGPT: {text.strip()}"
            )

    def command(self, role: str, prompt: str, call_dir: Path) -> list[str]:
        """Return the ``codex exec`` command of a call.

        The prompt is read from stdin (``-``): Linux caps a single argument
        at 128 KiB, which a long prompt exceeds. ``prompt`` is unused and
        kept for callers that build the command.
        """
        del prompt
        server, *arguments = self.mcp_command
        command = [
            self.executable,
            "exec",
            "--skip-git-repo-check",
            "--ephemeral",
            "--cd",
            str(call_dir / "workdir"),
            "--sandbox",
            "workspace-write",
            "--config",
            f"mcp_servers.discovery.command={json.dumps(server)}",
            "--config",
            f"mcp_servers.discovery.args={json.dumps(arguments)}",
            "--config",
            "mcp_servers.discovery.tool_timeout_sec=3600",
            # codex exec never asks for approval, so a tool that needs it
            # fails; the discovery tools only read and check.
            "--config",
            'mcp_servers.discovery.default_tools_approval_mode="approve"',
            "--output-schema",
            str(self.schemas / f"{role}.json"),
            "--output-last-message",
            str(call_dir / "last_message.json"),
            "--json",
        ]
        if self.mcp_env:
            table = ", ".join(
                f"{key} = {json.dumps(value)}"
                for key, value in sorted(self.mcp_env.items())
            )
            command += ["--config", f"mcp_servers.discovery.env={{{table}}}"]
        if self.model:
            command += ["--model", self.model]
        if self.reasoning_effort:
            command += [
                "--config",
                f"model_reasoning_effort={json.dumps(self.reasoning_effort)}",
            ]
        if self.service_tier:
            command += [
                "--config",
                f"service_tier={json.dumps(self.service_tier)}",
            ]
        return [*command, "-"]

    def run(self, role: str, prompt: str) -> Reply:
        """Run a call, retrying a failed attempt.

        An attempt fails if Codex exits with an error or times out, or its
        answer is not JSON valid for the role's schema.

        :raises CodexError: If every attempt fails.
        """
        role_schema: dict[str, Any] = json.loads(
            (self.schemas / f"{role}.json").read_text()
        )
        self._calls += 1
        call_id = f"{self._calls:05d}_{role}"
        call_dir = self.log_dir / call_id
        (call_dir / "workdir").mkdir(parents=True, exist_ok=True)
        (call_dir / "prompt.md").write_text(prompt)

        start = time.perf_counter()
        failures: list[str] = []
        for attempt in range(1, self.retries + 2):
            events = call_dir / f"events_{attempt}.jsonl"
            answer = call_dir / "last_message.json"
            answer.unlink(missing_ok=True)
            try:
                with events.open("w") as stream:
                    completed = subprocess.run(
                        self.command(role, prompt, call_dir),
                        stdout=stream,
                        stderr=subprocess.STDOUT,
                        input=prompt.encode(),
                        timeout=self.timeout,
                    )
                if completed.returncode != 0:
                    raise CodexError(f"codex exited {completed.returncode}")
                output = json.loads(answer.read_text())
                jsonschema.validate(output, role_schema)
            except (
                CodexError,
                OSError,
                ValueError,
                subprocess.TimeoutExpired,
                jsonschema.ValidationError,
            ) as error:
                failures.append(f"attempt {attempt}: {error}")
                continue
            return Reply(
                call_id,
                output,
                usage(events),
                time.perf_counter() - start,
                attempt,
            )
        raise CodexError(
            f"Codex call {call_id} failed; see {call_dir}: "
            + "; ".join(failures)
        )


def usage(events: Path) -> Usage:
    """Return the effort recorded in a Codex event stream.

    Token counts are summed over the ``turn.completed`` events, and tool
    calls counted over the completed ``mcp_tool_call`` items. Lines that
    are not JSON events, such as warnings, are skipped.
    """
    totals = dict.fromkeys(
        (
            "input_tokens",
            "cached_input_tokens",
            "output_tokens",
            "reasoning_output_tokens",
        ),
        0,
    )
    tool_calls = 0
    for line in events.read_text().splitlines():
        try:
            event = json.loads(line)
        except ValueError:
            continue
        if not isinstance(event, dict):
            continue
        if event.get("type") == "turn.completed":
            for key, value in (event.get("usage") or {}).items():
                if key in totals and isinstance(value, int):
                    totals[key] += value
        item = event.get("item")
        if (
            event.get("type") == "item.completed"
            and isinstance(item, dict)
            and item.get("type") == "mcp_tool_call"
        ):
            tool_calls += 1
    return Usage(**totals, tool_calls=tool_calls)
