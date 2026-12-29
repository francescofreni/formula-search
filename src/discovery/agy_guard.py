"""The guard of an ``agy`` call: decides before every tool call if it may run.

``python agy_guard.py POLICY`` is a ``PreToolUse`` hook of Google's
Antigravity CLI. It reads the tool call as JSON from stdin and answers
``allow``, or ``deny`` with a reason that the model sees. ``POLICY`` is a JSON
file with

- ``workdir``: the one directory where files may be written;
- ``readable``: further directories that may be read;
- ``forbidden``: files and directories that may not be read, also when they
  are inside a readable one;
- ``commands``: the programs that the shell may run, each a list of the
  first words of a command, such as ``["lean"]`` or ``["sed", "-n"]``;
- ``log``: the file to which every call and its decision are appended.

Everything that is not recognized is refused, and so is a call for which the
guard itself fails. The module uses only the standard library.
"""

from __future__ import annotations

import glob
import json
import re
import shlex
import sys
from pathlib import Path
from typing import Any

READ = ("view_file", "read_file")
WRITE = (
    "write_to_file",
    "write_file",
    "replace_file_content",
    "multi_replace_file_content",
    "edit_file",
    "sed_file",
)
SEARCH = ("grep_search", "find_by_name", "list_dir")
# Tools that only wait for a command, or end the call with its answer.
HARMLESS = (
    "command_status",
    "manage_task",
    "update_steps",
    "wait",
    "wait_5_seconds",
    "finish",
)
PATHS = (
    "AbsolutePath",
    "TargetFile",
    "Path",
    "FilePath",
    "DirectoryPath",
    "SearchPath",
    "SearchDirectory",
)
SEPARATORS = {"|", "||", "&&", ";", "&", "|&", "\n"}
REDIRECTS = {">", ">>", "<", ">&", "&>", "&>>", ">|"}
# Programs that write to the files they are given.
WRITERS = ("cp", "mv", "mkdir", "touch", "rm", "tee")
HEREDOC = re.compile(r"<<-?\s*(['\"]?)(\w+)\1")


class Refused(Exception):
    """The call may not run, for the reason given."""


class Policy:
    """What a call may do; see the module's description."""

    def __init__(self, data: dict[str, Any]) -> None:
        self.workdir = Path(data["workdir"]).resolve()
        self.readable = [
            self.workdir,
            *(Path(p).resolve() for p in data["readable"]),
        ]
        self.forbidden = [Path(p).resolve() for p in data["forbidden"]]
        self.commands = [list(c) for c in data["commands"]]

    def read(self, path: Path, *, inside: bool = False) -> None:
        """Check that ``path`` may be read, and with ``inside`` everything
        in it."""
        path = path.resolve()
        for hidden in self.forbidden:
            if path.is_relative_to(hidden):
                raise Refused(f"{path} may not be read")
            if inside and hidden.is_relative_to(path):
                raise Refused(
                    f"{path} contains {hidden}, which may not be read; "
                    "name a smaller folder"
                )
        if not any(path.is_relative_to(p) for p in self.readable):
            raise Refused(f"{path} is outside the readable folders")

    def write(self, path: Path) -> None:
        path = path.resolve()
        if path == Path("/dev/null"):
            return
        if not path.is_relative_to(self.workdir):
            raise Refused(f"files may be written only in {self.workdir}")
        if path.is_relative_to(self.workdir / ".agents"):
            raise Refused("the settings of the call may not be changed")

    def tool(self, name: str, given: dict[str, Any]) -> None:
        """Check a tool call."""
        if name in HARMLESS:
            return
        if name == "run_command":
            cwd = Path(str(given.get("Cwd") or self.workdir))
            Shell(self, cwd).check(str(given["CommandLine"]))
            return
        if name not in (*READ, *WRITE, *SEARCH):
            raise Refused(f"the tool {name} is not available")
        paths = [Path(str(given[key])) for key in PATHS if given.get(key)]
        if not paths:
            raise Refused(f"{name} was called without a path")
        for path in paths:
            if name in WRITE:
                self.write(self.workdir / path)
            else:
                self.read(
                    self.workdir / path,
                    inside=name in ("grep_search", "find_by_name"),
                )


class Shell:
    """Checks a shell command: a sequence of simple commands, joined by
    ``| && || ; &``, with redirections, here-documents and plain variables.
    Loops, functions, subshells and command substitution are refused."""

    def __init__(self, policy: Policy, cwd: Path) -> None:
        self.policy = policy
        self.cwd = cwd.resolve()
        self.variables: dict[str, str] = {}

    def check(self, text: str) -> None:
        if not self.cwd.is_relative_to(self.policy.workdir):
            self.policy.read(self.cwd)
        words: list[str] = []
        for token in self._tokens(_without_heredocs(text)):
            if token in SEPARATORS:
                self._simple(words)
                words = []
            else:
                words.append(token)
        self._simple(words)

    def _tokens(self, text: str) -> list[str]:
        """The words and operators of ``text``. An operator inside quotes
        belongs to its word, which keeps its quotes here."""
        lexer = shlex.shlex(text, posix=False, punctuation_chars="|&;<>()\n")
        lexer.whitespace = " \t\r"
        lexer.whitespace_split = True
        lexer.commenters = ""
        try:
            found = list(lexer)
        except ValueError as error:
            raise Refused(f"the command was not understood: {error}") from None
        tokens: list[str] = []
        for token in found:
            if token and set(token) <= {"\n", ";"} and ";;" not in token:
                tokens.append(";")
            elif token and set(token) <= set("|&;<>()\n"):
                token = token.strip("\n")
                if token not in SEPARATORS | REDIRECTS:
                    raise Refused(f"'{token}' is not available in the shell")
                tokens.append(token)
            else:
                tokens.append(token)
        return tokens

    def _word(self, token: str) -> str:
        """The value of a word, with its variables filled in."""

        def value(match: re.Match[str]) -> str:
            name = match[1] or match[2]
            if name not in self.variables:
                raise Refused(f"the variable {name} is not set here")
            return self.variables[name]

        parts = re.findall(
            r"'[^']*'|\"(?:\\.|[^\"\\])*\"|\\.|[^'\"\\]+", token
        )
        if "".join(parts) != token:
            raise Refused(f"the word {token} was not understood")
        out = []
        for part in parts:
            if part.startswith("'"):
                out.append(part[1:-1])
                continue
            escaped = part.startswith("\\")
            if part.startswith('"'):
                part = part[1:-1]
            if escaped:
                out.append(part[1:])
                continue
            bare = re.sub(r"\\.", "", part)
            if (
                "`" in bare
                or "$(" in bare
                or "${" in re.sub(r"\$\{\w+\}", "", bare)
            ):
                raise Refused("command substitution is not available")
            # A dollar sign that names nothing, as in a pattern, stays.
            part = re.sub(
                r"(?<!\\)\$(?:\{(\w+)\}|([A-Za-z_]\w*))", value, part
            )
            out.append(re.sub(r"\\([\"\\$`])", r"\1", part))
        return "".join(out)

    def _redirect(self, operator: str, target: str) -> None:
        if operator == ">&" and target in ("1", "2"):
            return
        # ``agy`` grants no command that writes through a redirection.
        if operator == "<" or target != "/dev/null":
            raise Refused(
                "files cannot be redirected here; write with the file tool, "
                "with cp, or with: COMMAND | tee FILE > /dev/null"
            )

    def _simple(self, tokens: list[str]) -> None:
        """Check one simple command with its redirections."""
        words: list[str] = []
        at = 0
        while at < len(tokens):
            token = tokens[at]
            if token in REDIRECTS:
                at += 1
                if at == len(tokens):
                    raise Refused("a redirection has no file")
                if words and words[-1] in ("0", "1", "2"):
                    words.pop()
                self._redirect(token, self._word(tokens[at]))
            else:
                words.append(self._word(token))
            at += 1
        while words and re.fullmatch(r"[A-Za-z_]\w*=.*", words[0], re.DOTALL):
            name, content = words.pop(0).split("=", 1)
            if words or name in ("PATH", "IFS") or name.startswith("LD_"):
                raise Refused("a command may not have variables before it")
            self.variables[name] = content
        words = _unwrapped(words)
        if words:
            self._program(words)

    def _program(self, words: list[str]) -> None:
        name = words[0]
        if name == "cd":
            target = (
                self.cwd / (words[1] if len(words) > 1 else "")
            ).resolve()
            self.policy.read(target)
            self.cwd = target
            return
        if not any(words[: len(c)] == c for c in self.policy.commands):
            allowed = ", ".join(" ".join(c) for c in self.policy.commands)
            raise Refused(f"'{name}' may not run; only these may: {allowed}")
        if name == "sed":
            _check_sed(words)
        if name == "lean":
            self._lean(words)
        inside = name == "grep" or (name == "ls" and _has(words, "R"))
        for word in words[1:]:
            if word.startswith("-") and "/" not in word:
                continue
            for path in self._files(word):
                if name not in WRITERS:
                    self._reads(path, inside, word)
                elif name == "cp" and word != words[-1]:
                    self.policy.read(path, inside=True)
                else:
                    self.policy.write(path)

    def _lean(self, words: list[str]) -> None:
        """Lean's options that write files may do so in ``workdir``."""
        for option, value in zip(words[1:], [*words[2:], ""], strict=True):
            if option in ("-o", "-i", "-c", "-b"):
                self.policy.write(self.cwd / value)
            elif option.startswith("-") and not re.fullmatch(
                r"-D[\w.]+=\w+|--(json|stats|quiet|profile|deps|version)|"
                r"-[jTMtq]\d*|-R|--(root|threads|memory|timeout|tstack)(=\S+)?",
                option,
            ):
                raise Refused(f"the option {option} of lean is not available")

    def _files(self, word: str) -> list[Path]:
        """The files that a word may name; an option can hold one, as in
        ``--file=x`` and ``-fx``."""
        if word.startswith("--"):
            word = word.partition("=")[2]
        elif word.startswith("-"):
            word = word[2:]
        try:
            found = [Path(p) for p in glob.glob(str(self.cwd / word))]
        except (OSError, ValueError):
            found = []
        return found or [self.cwd / word[:4000]]

    def _reads(self, path: Path, inside: bool, word: str) -> None:
        """Check a word of a program that reads. One that names no file is
        most likely a pattern: then only a forbidden name is refused."""
        try:
            exists, folder = path.exists(), path.is_dir()
        except (OSError, ValueError):
            return
        if exists:
            self.policy.read(path, inside=inside and folder)
        elif re.fullmatch(r"[\w./~-]+", word):
            resolved = path.resolve()
            if any(resolved.is_relative_to(p) for p in self.policy.forbidden):
                raise Refused(f"{resolved} may not be read")


def _has(words: list[str], letter: str) -> bool:
    return any(
        w == "--recursive" or (re.fullmatch(r"-\w+", w) and letter in w)
        for w in words[1:]
    )


def _unwrapped(words: list[str]) -> list[str]:
    """``words`` without ``time``, ``nice`` and ``timeout N`` in front."""
    while words and words[0] in ("time", "nice", "timeout"):
        name = words.pop(0)
        if name == "timeout":
            if not words or not re.fullmatch(r"\d+[smh]?", words[0]):
                raise Refused("use timeout as: timeout SECONDS COMMAND")
            words.pop(0)
    return words


def _check_sed(words: list[str]) -> None:
    """``sed -n`` may only print: its script consists of addresses and
    ``p``, ``=`` or ``q``."""
    scripts = [w for w in words[1:] if not w.startswith("-")][:1]
    options = [w for w in words[1:] if w.startswith("-")]
    if any(o not in ("-n", "-E", "-nE", "-e", "-ne") for o in options):
        raise Refused("sed may only be used as: sed -n 'ADDRESS p' FILE")
    if options.count("-e") + options.count("-ne") > 1:
        raise Refused("give sed one script")
    address = r"(\d+|\$|/(\\.|[^/\\])*/)"
    step = rf"\s*({address}(,\s*[+]?{address})?)?\s*!?\s*[p=q]?\s*"
    if not scripts or not re.fullmatch(
        rf"{step}([;\n]{step})*", scripts[0], re.DOTALL
    ):
        raise Refused("a sed script may only print lines")


def _without_heredocs(text: str) -> str:
    """``text`` without the lines of its here-documents, which are data. The
    end mark has to be quoted, so that the shell changes nothing in them."""
    lines = text.split("\n")
    out: list[str] = []
    at = 0
    while at < len(lines):
        line = lines[at]
        at += 1
        marks = list(HEREDOC.finditer(line))
        out.append(HEREDOC.sub(" ", line))
        for mark in marks:
            if not mark[1]:
                raise Refused("quote the end mark of a here-document: <<'EOF'")
            strip = mark[0].startswith("<<-")
            while at < len(lines):
                body = lines[at].lstrip("\t") if strip else lines[at]
                at += 1
                if body == mark[2]:
                    break
            else:
                raise Refused("a here-document has no end")
    return "\n".join(out)


def decide(policy: dict[str, Any], call: dict[str, Any]) -> dict[str, str]:
    """The hook's answer for the tool call ``call``."""
    try:
        Policy(policy).tool(str(call["name"]), dict(call.get("args") or {}))
    except Refused as error:
        return {"decision": "deny", "reason": f"Refused: {error}."}
    except Exception as error:  # noqa: BLE001 - when in doubt, refuse
        return {"decision": "deny", "reason": f"Refused: {error!r}."}
    return {"decision": "allow"}


def main() -> None:
    policy: dict[str, Any] = {}
    call: dict[str, Any] = {}
    try:
        policy = json.loads(Path(sys.argv[1]).read_text())
        given = json.loads(sys.stdin.read())
        call = given["toolCall"]
        # Where ``agy`` keeps long outputs of this very call.
        own = given.get("artifactDirectoryPath")
        policy["readable"] += [own] if own else []
        verdict = decide(policy, call)
        with Path(policy["log"]).open("a") as stream:
            stream.write(
                json.dumps(
                    {
                        "call": call,
                        "decision": verdict["decision"],
                        "reason": verdict.get("reason", ""),
                    }
                )
                + "\n"
            )
    except Exception as error:  # noqa: BLE001 - when in doubt, refuse
        verdict = {"decision": "deny", "reason": f"Refused: {error!r}."}
    print(json.dumps(verdict))


if __name__ == "__main__":
    main()
