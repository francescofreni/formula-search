"""Shared Codex CLI provider. Each call starts a fresh ChatGPT session."""

from __future__ import annotations

import json
import os
import subprocess
from collections.abc import Sequence
from contextlib import AbstractContextManager, nullcontext
from dataclasses import KW_ONLY, dataclass, field
from pathlib import Path
from tempfile import TemporaryDirectory, mkdtemp
from typing import Any, TypedDict

import jsonschema


class CodexError(RuntimeError):
    """The CLI could not return a usable response."""


class CodexOptions(TypedDict, total=False):
    """Local CLI settings for calls with a dedicated workspace and tools."""

    executable: str
    service_tier: str | None
    directory: Path
    mcp_command: Sequence[str]
    mcp_env: dict[str, str]


@dataclass(eq=False)
class Codex:
    """Run local Codex with ChatGPT sign-in and no API-key fallback."""

    model_env = "CODEX_MODEL"
    default_model = ""

    model: str | None = None
    _: KW_ONLY
    reasoning_effort: str | None = None
    timeout: float = 300
    max_retries: int = 0
    executable: str = "codex"
    service_tier: str | None = None
    directory: Path | None = None
    mcp_command: Sequence[str] = ()
    mcp_env: dict[str, str] = field(default_factory=dict, repr=False)

    def __post_init__(self) -> None:
        self.model = self.model or os.getenv(self.model_env)

    @staticmethod
    def _env() -> dict[str, str]:
        env = os.environ.copy()
        env.pop("CODEX_API_KEY", None)
        env.pop("OPENAI_API_KEY", None)
        return env

    def check_login(self) -> None:
        try:
            status = subprocess.run(
                [self.executable, "login", "status"],
                capture_output=True,
                text=True,
                timeout=60,
                env=self._env(),
            )
        except (OSError, subprocess.TimeoutExpired) as error:
            raise CodexError(
                f"Unable to check Codex login: {error}"
            ) from error
        if status.returncode or "Logged in using ChatGPT" not in (
            status.stdout + status.stderr
        ):
            raise CodexError("Sign in with ChatGPT using 'codex login'.")

    def complete(
        self, prompt: str, *, response_format: dict[str, Any] | None = None
    ) -> str:
        """Return plain text or a reply matching the requested JSON schema."""
        log_dir = os.getenv("FORMULA_SEARCH_CODEX_LOG_DIR")
        workspace: AbstractContextManager[str]
        if self.directory is not None:
            workspace = nullcontext(str(self.directory))
        elif log_dir:
            workspace = nullcontext(mkdtemp(prefix="codex-", dir=log_dir))
        else:
            workspace = TemporaryDirectory(prefix="formula-search-")
        with workspace as directory:
            folder = Path(directory)
            schema = None
            if response_format is not None:
                if response_format.get("type") != "json_schema":
                    raise ValueError("Codex only supports json_schema")
                schema = folder / "schema.json"
                schema.write_text(
                    json.dumps(response_format["json_schema"]["schema"])
                )
            return self._execute(prompt, folder, schema)

    def _tool_options(self) -> list[str]:
        server, *arguments = self.mcp_command
        command = [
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
        ]
        if self.mcp_env:
            table = ", ".join(
                f"{key} = {json.dumps(value)}"
                for key, value in sorted(self.mcp_env.items())
            )
            command += ["--config", f"mcp_servers.discovery.env={{{table}}}"]
        return command

    def _options(self) -> list[str]:
        if self.mcp_command:
            return self._tool_options()
        # Keep the agent away from saved answers and discovery tools.
        return [
            "--sandbox",
            "read-only",
            "--ignore-user-config",
            "--web-search",
            "disabled",
            "--no-read-memories",
            "--disable",
            "shell_tool",
            "--disable",
            "unified_exec",
            "--disable",
            "apps",
            "--disable",
            "plugins",
        ]

    def _command(self, folder: Path, schema: Path | None) -> list[str]:
        command = [
            self.executable,
            "exec",
            "--ephemeral",
            "--no-subagents",
            "--skip-git-repo-check",
            "--cd",
            str(folder / "workdir"),
            "--json",
            "--config",
            'forced_login_method="chatgpt"',
            "--output-last-message",
            str(folder / "last_message.json"),
            *self._options(),
        ]
        if schema is not None:
            command += ["--output-schema", str(schema)]
        if self.model:
            command += ["--model", self.model]
        if self.reasoning_effort:
            command += ["--effort", self.reasoning_effort]
        if self.service_tier:
            command += ["--service-tier", self.service_tier]
        return [*command, "-"]

    def _execute(self, prompt: str, folder: Path, schema: Path | None) -> str:
        self.check_login()
        (folder / "workdir").mkdir(parents=True, exist_ok=True)
        expected = json.loads(schema.read_text()) if schema else None
        answer = folder / "last_message.json"
        command = self._command(folder, schema)
        for attempt in range(1, self.max_retries + 2):
            events = folder / f"events_{attempt}.jsonl"
            answer.unlink(missing_ok=True)
            try:
                with events.open("w") as stream:
                    completed = subprocess.run(
                        command,
                        input=prompt.encode(),
                        stdout=stream,
                        stderr=subprocess.STDOUT,
                        timeout=self.timeout,
                        env=self._env(),
                    )
                if completed.returncode:
                    detail = next(
                        (
                            line
                            for line in reversed(
                                events.read_text().splitlines()
                            )
                            if line.startswith("Error:")
                        ),
                        "",
                    )
                    raise CodexError(
                        f"codex exec exited with status {completed.returncode} {detail}".rstrip()
                    )
                text = answer.read_text().strip()
                if not text:
                    raise ValueError("Empty Codex reply")
                if expected is not None:
                    jsonschema.validate(json.loads(text), expected)
                return text
            except (
                CodexError,
                OSError,
                ValueError,
                subprocess.SubprocessError,
                jsonschema.ValidationError,
            ) as error:
                if attempt > self.max_retries:
                    raise CodexError(
                        f"Codex failed after {attempt} attempt(s): {error}"
                    ) from error
        raise ValueError("max_retries must be nonnegative")
