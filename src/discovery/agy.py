"""A third reasoning model: Google's Antigravity CLI, run as ``agy``.

:class:`AgyClient` runs a call as :class:`~discovery.claude.ClaudeClient`
does, with a model that the user's Antigravity account offers. Without a
terminal ``agy`` ends a call at the first tool call that needs a permission,
and its event stream does not hold the output of commands. Therefore the hook
:mod:`~discovery.agy_guard` decides before every tool call: it refuses with a
reason, after which the call goes on, and it keeps every call in
``guard.jsonl``. The settings of the call grant only the given commands and
directories, so that they also hold if the hook should fail. The MCP tools are not available, since ``agy``
takes MCP servers only from the user's own configuration.
"""

from __future__ import annotations

import json
import re
import shlex
import sys
from pathlib import Path
from typing import Any

from discovery import agy_guard
from discovery.claude import ClaudeClient, ClaudeError, _events
from discovery.codex import Usage

LIMIT = re.compile(
    r"quota|out of (AI )?credits|RESOURCE_EXHAUSTED|usage limit", re.IGNORECASE
)


# Harmless words of the shell that the guard understands.
PLAIN = ("cd", "timeout", "time", "nice")
# Where agy keeps long outputs; the guard opens only those of the call.
OUTPUTS = Path.home() / ".gemini" / "antigravity-cli" / "brain"


class AgyError(ClaudeError):
    """An ``agy`` call failed on every attempt."""


class AgyClient(ClaudeClient):
    """Runs ``agy`` calls; ``model`` is an id that ``agy models`` lists,
    which includes the effort. ``commands`` holds the first words of the
    commands that a call may run, such as ``"sed -n"``."""

    name = "Agy"
    error = AgyError

    def command(self, role: str, call_dir: Path) -> list[str]:
        return [
            self.executable,
            "--input-format",
            "stream-json",
            "--output-format",
            "stream-json",
            "--model",
            self.model,
            "--settings",
            str(call_dir / "settings.json"),
            "--json-schema",
            str(self.schemas.resolve() / f"{role}.json"),
            "--no-server",
        ]

    def stdin(self, prompt: str) -> bytes:
        message = {"role": "user", "content": prompt}
        return (
            json.dumps({"event": "user", "message": message}) + "\n"
        ).encode()

    def prepare(self, call_dir: Path) -> None:
        workdir = call_dir / "workdir"
        (workdir / ".agents").mkdir(exist_ok=True)
        policy = {
            "workdir": str(workdir),
            "readable": [str(p.resolve()) for p in self.readable],
            "forbidden": [str(p.resolve()) for p in self.forbidden],
            "commands": [shlex.split(c) for c in self.commands],
            "log": str(call_dir / "guard.jsonl"),
        }
        (call_dir / "policy.json").write_text(json.dumps(policy, indent=1))
        guard = shlex.join(
            [sys.executable, agy_guard.__file__, str(call_dir / "policy.json")]
        )
        hook = {
            "matcher": "*",
            "hooks": [{"type": "command", "command": guard}],
        }
        (workdir / ".agents" / "hooks.json").write_text(
            json.dumps({"guard": {"PreToolUse": [hook]}}, indent=1)
        )
        settings = {
            "agentMode": "accept-edits",
            # Never buy anything beyond the subscription.
            "useG1Credits": False,
            "permissions": {
                "allow": [
                    *(f"command({c})" for c in (*self.commands, *PLAIN)),
                    *(f"read_file({p})" for p in policy["readable"]),
                    f"read_file({OUTPUTS})",
                    f"read_file({workdir})",
                    f"write_file({workdir})",
                ],
                "deny": [f"read_file({p})" for p in policy["forbidden"]],
            },
        }
        (call_dir / "settings.json").write_text(json.dumps(settings, indent=1))

    def convert(self, raw: Path, events: Path) -> None:
        """The calls that the guard kept, as Codex-style events."""
        lines: list[dict[str, Any]] = []
        for entry in _events(raw.parent / "guard.jsonl"):
            item = _item(entry["call"])
            if entry["decision"] != "allow":
                item = {"type": "refused", "call": item}
            lines.append({"type": "item.completed", "item": item})
        limit = self.usage_limit(raw)
        if limit is not None:
            lines.append({"type": "error", "message": limit})
        events.write_text(
            "".join(json.dumps(x, separators=(",", ":")) + "\n" for x in lines)
        )

    def answer(self, raw: Path) -> dict[str, Any]:
        for event in _events(raw):
            used = (event.get("init") or {}).get("model", self.model)
            if used != self.model:
                raise AgyError(f"{used} answered instead of {self.model}")
        result = _result(raw)
        output = result.get("structured_output")
        if result.get("status") != "SUCCESS" or not isinstance(output, dict):
            raise AgyError(
                f"{result.get('status', 'no result')}: "
                f"{result.get('error') or 'no answer'}"
            )
        return output

    def usage(self, raw: Path) -> Usage:
        counts = _result(raw).get("usage") or {}
        cached = counts.get("cache_read_tokens") or 0
        return Usage(
            input_tokens=(counts.get("input_tokens") or 0) + cached,
            cached_input_tokens=cached,
            output_tokens=counts.get("output_tokens") or 0,
            reasoning_output_tokens=counts.get("thinking_tokens") or 0,
        )

    def usage_limit(self, raw: Path) -> str | None:
        result = _result(raw)
        text = str(result.get("error") or "")
        if result.get("status") == "SUCCESS" or not LIMIT.search(text):
            return None
        return f"usage limit: {text}"


def _result(raw: Path) -> dict[str, Any]:
    found: dict[str, Any] = {}
    for event in _events(raw):
        if event.get("event") == "result":
            found = event["result"]
    return found


def _item(call: dict[str, Any]) -> dict[str, Any]:
    name, given = call.get("name"), call.get("args") or {}
    if name == "run_command":
        return {
            "type": "command_execution",
            "command": str(given.get("CommandLine", "")),
        }
    if name in agy_guard.SEARCH:
        command = f"{name} {json.dumps(given)}"
        return {"type": "command_execution", "command": command}
    path = next((given[k] for k in agy_guard.PATHS if given.get(k)), None)
    if name in agy_guard.READ:
        return {"type": "file_read", "path": path}
    if name in agy_guard.WRITE:
        return {"type": "file_change", "path": path}
    return {"type": "mcp_tool_call", "tool": name}
