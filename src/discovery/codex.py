"""Discovery roles, structured replies and usage for the shared Codex provider."""

from __future__ import annotations

import json
import time
from collections.abc import Iterator, Sequence
from dataclasses import KW_ONLY, asdict, dataclass, field
from itertools import chain
from pathlib import Path
from typing import Any

from formula_search.agentic import providers
from formula_search.agentic.codex import CodexError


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
    :param output: The validated JSON answer, or None on failure.
    :param usage: Reported usage across all attempts.
    :param seconds: Wall-clock time of the call, retries included.
    :param attempts: The number of attempts made.
    """

    call_id: str
    output: dict[str, Any] | None
    usage: Usage
    seconds: float
    attempts: int
    error: str | None = None

    def record(self) -> dict[str, Any]:
        """Return the call as a ``codex_calls`` memory record."""
        record = {
            "call_id": self.call_id,
            "usage": asdict(self.usage),
            "seconds": self.seconds,
            "attempts": self.attempts,
        }
        if self.error:
            record["error"] = self.error
        return record


@dataclass
class DiscoveryCodex:
    """Keep one audit directory per discovery call, including retries."""

    log_dir: Path | str
    mcp_command: Sequence[str]
    _: KW_ONLY
    schemas: Path | str
    model: str | None = None
    reasoning_effort: str | None = None
    service_tier: str | None = None
    timeout: float = 3600.0
    retries: int = 1
    executable: str = "codex"
    mcp_env: dict[str, str] = field(default_factory=dict, repr=False)

    def run(self, role: str, prompt: str) -> Reply:
        log = Path(self.log_dir).resolve()
        ids = (p.name.partition("_")[0] for p in log.glob("*_*"))
        number = max((int(i) for i in ids if i.isdecimal()), default=0) + 1
        call_id = f"{number:05d}_{role}"
        call_dir = log / call_id
        call_dir.mkdir(parents=True)
        (call_dir / "prompt.md").write_text(prompt)
        schema = json.loads((Path(self.schemas) / f"{role}.json").read_text())
        model = providers.create_model(
            "codex",
            self.model,
            reasoning_effort=self.reasoning_effort,
            timeout=self.timeout,
            max_retries=self.retries,
            codex_options={
                "executable": self.executable,
                "service_tier": self.service_tier,
                "directory": call_dir,
                "mcp_command": self.mcp_command,
                "mcp_env": self.mcp_env,
            },
        )
        start = time.perf_counter()
        output = None
        error = None
        try:
            text = model.complete(
                prompt,
                response_format={
                    "type": "json_schema",
                    "json_schema": {"name": role, "schema": schema},
                },
            )
            output = json.loads(text)
        except CodexError as exc:
            error = f"{exc} (see {call_dir})"
        logs = list(call_dir.glob("events_*.jsonl"))
        return Reply(
            call_id,
            output,
            usage(*logs),
            time.perf_counter() - start,
            len(logs),
            error,
        )


def read_events(path: Path) -> Iterator[dict[str, Any]]:
    """Read Codex events, skipping warnings mixed into the log."""
    with path.open() as stream:
        for line in stream:
            try:
                event = json.loads(line)
            except json.JSONDecodeError:
                continue
            if isinstance(event, dict):
                yield event


def usage(*logs: Path) -> Usage:
    """Sum the reported effort of every attempt, including failed retries.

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
    for event in chain.from_iterable(map(read_events, logs)):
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
