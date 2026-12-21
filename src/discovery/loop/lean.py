"""Lean statements for a shape, and the independent check of a proof.

The orchestrator writes the statement: the shape ``F`` and the criterion
``C`` as Lean definitions. The reasoning model writes only the proof body.
A check assembles

    trusted header (imports, F, C) + proof body + trusted footer

where the footer re-states the theorem's type (``example : Sufficient F C
:= sufficient``), derives the same statement for every ADMG
(``example : SufficientMixed F C := Sufficient.mixed sufficient``) and
prints the theorem's axioms. A proof is accepted only when the
file compiles, the body uses no banned construct, and the axioms are among
``propext``, ``Classical.choice`` and ``Quot.sound``. ``native_decide``
(the axiom ``Lean.ofReduceBool``) is reported as flagged, not accepted.
"""

from __future__ import annotations

import os
import re
import subprocess
from collections.abc import Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Protocol

from discovery.loop import criterion_lang


class Term(Protocol):
    """A factorization term ``sum_S prod P(V | C_V)`` over ``T, Y`` and
    the summed variables (such as
    ``experiments.linear_id_nontrivial.terms.Term``)."""

    @property
    def summed(self) -> tuple[str, ...]: ...

    @property
    def factors(self) -> tuple[tuple[str, tuple[str, ...]], ...]: ...


@dataclass(frozen=True)
class Shape:
    """A plain :class:`Term`."""

    summed: tuple[str, ...]
    factors: tuple[tuple[str, tuple[str, ...]], ...]

    @staticmethod
    def from_json(data: dict[str, Any]) -> Shape:
        return Shape(
            tuple(data["summed"]),
            tuple((v, tuple(c)) for v, c in data["factors"]),
        )


def render_term(term: Term) -> str:
    """``sum_{a} P(a) P(y | a, t)``."""
    body = " ".join(
        (
            f"P({v.lower()} | {', '.join(u.lower() for u in sorted(c))})"
            if c
            else f"P({v.lower()})"
        )
        for v, c in term.factors
    )
    if not term.summed:
        return body
    return f"sum_{{{', '.join(v.lower() for v in term.summed)}}} {body}"


DIRECTIONS = ("sufficient", "necessary")
STATEMENTS = {"sufficient": "Sufficient", "necessary": "Necessary"}
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
FLAGGED_AXIOMS = frozenset({"Lean.ofReduceBool", "Lean.trustCompiler"})
BANNED = (
    "sorry",
    "admit",
    "axiom",
    "unsafe",
    "implemented_by",
    "extern",
    "opaque",
    "macro",
    "syntax",
    "notation",
    "infix",
    "prefix",
    "postfix",
    "elab",
    "initialize",
    "debug",
    "import",
    "#exit",
    "run_cmd",
    "run_tac",
    "run_elab",
    "run_meta",
    "include_str",
    "#eval",
    "#eval!",
    "elab_rules",
    "macro_rules",
    "builtin_initialize",
    "csimp",
)
# Metaprogramming that could add declarations outside the scanned body.
BANNED_PREFIXES = ("Lean.Elab", "Lean.Parser", "Lean.Environment", "IO.")
ALLOWED_OPTIONS = (
    "maxHeartbeats",
    "maxRecDepth",
    "synthInstance.maxHeartbeats",
)
_WORD = re.compile(r"[A-Za-z_#][A-Za-z0-9_.!?']*")
_OPTION = re.compile(r"set_option\s+([A-Za-z0-9_.]+)")
_IMPORT = re.compile(r"Mathlib(\.[A-Z][A-Za-z0-9]*)+\Z")
_AXIOMS = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
_NO_AXIOMS = re.compile(r"'([^']+)' does not depend on any axioms")
_ERROR = re.compile(r":\d+:\d+: error")


def shape_roles(term: Term) -> list[str]:
    """The shape's variables in role order: ``T, Y``, then the summed."""
    return ["T", "Y", *sorted(term.summed)]


def _finset(names: Sequence[str], index: dict[str, int]) -> str:
    if not names:
        return "∅"
    return "{" + ", ".join(str(index[n]) for n in names) + "}"


def term_lean(term: Term) -> str:
    """The Lean term of type ``Term (Fin (k + 2))``."""
    index = {v: i for i, v in enumerate(shape_roles(term))}
    factors = ", ".join(
        f"({index[v]}, {_finset(sorted(c, key=index.__getitem__), index)})"
        for v, c in term.factors
    )
    summed = _finset(sorted(term.summed, key=index.__getitem__), index)
    return f"{{ summed := {summed}, factors := [{factors}] }}"


def namespace(name: str) -> str:
    return f"IdTheory.Discovered.{name}"


def header(
    name: str,
    term: Term,
    crit: dict[str, Any],
    imports: Sequence[str] = (),
) -> str:
    """The trusted header: imports and the definitions of ``F`` and ``C``."""
    k = len(term.summed)
    criterion_lang.check(crit, k + 2)
    lines = ["import IdTheory", *(f"import {m}" for m in imports), ""]
    lines += [
        f"namespace {namespace(name)}",
        "",
        "open IdTheory Finset",
        "",
        f"/-- The shape: {render_term(term)}. -/",
        f"def F : Term (Fin {k + 2}) := {term_lean(term)}",
        "",
        f"/-- The criterion: {criterion_lang.render(crit)}. -/",
        f"def C : Crit {k + 2} := {criterion_lang.to_lean(crit)}",
        "",
    ]
    return "\n".join(lines)


def footer(name: str, direction: str) -> str:
    ns = namespace(name)
    statement = STATEMENTS[direction]
    return "\n".join(
        [
            "",
            f"end {ns}",
            "",
            f"example : IdTheory.{statement} {ns}.F {ns}.C :=",
            f"  {ns}.{direction}",
            "",
            f"example : IdTheory.{statement}Mixed {ns}.F {ns}.C :=",
            f"  IdTheory.{statement}.mixed {ns}.{direction}",
            "",
            f"#print axioms {ns}.{direction}",
            "",
        ]
    )


def scan(body: str) -> list[str]:
    """The banned constructs used in a proof body."""
    text = re.sub(r"--[^\n]*", "", body)
    text = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    words = set(_WORD.findall(text))
    found = [b for b in BANNED if b in words]
    found += [w for w in words if w.startswith("debug.")]
    found += [w for w in words if w.startswith(BANNED_PREFIXES)]
    for option in _OPTION.findall(text):
        if option not in ALLOWED_OPTIONS:
            found.append(f"set_option {option}")
    if re.search(r"^\s*(namespace|end)\s+IdTheory", text, re.MULTILINE):
        found.append("namespace change")
    return sorted(set(found))


def check_imports(imports: Sequence[str]) -> list[str]:
    """Imports outside Mathlib are not allowed."""
    return [m for m in imports if not _IMPORT.match(m)]


@dataclass
class CheckResult:
    """The outcome of checking one proof.

    ``status`` is ``proved``, ``flagged`` (compiles, but uses a flagged
    axiom), ``rejected`` (banned construct or import), or ``failed``
    (does not compile, or the theorem is missing).
    """

    status: str
    axioms: list[str] = field(default_factory=list)
    problems: list[str] = field(default_factory=list)
    log: str = ""

    def to_json(self) -> dict[str, Any]:
        return {
            "status": self.status,
            "axioms": self.axioms,
            "problems": self.problems,
            "log": self.log[-20000:],
        }


def assemble(
    name: str,
    term: Term,
    crit: dict[str, Any],
    direction: str,
    body: str,
    imports: Sequence[str] = (),
) -> str:
    return header(name, term, crit, imports) + body + footer(name, direction)


def _axioms(log: str, theorem: str) -> list[str] | None:
    for match in _AXIOMS.finditer(log):
        if match.group(1) == theorem:
            return [a.strip() for a in match.group(2).split(",") if a.strip()]
    for match in _NO_AXIOMS.finditer(log):
        if match.group(1) == theorem:
            return []
    return None


def check(
    name: str,
    term: Term,
    crit: dict[str, Any],
    direction: str,
    body: str,
    workdir: Path,
    *,
    imports: Sequence[str] = (),
    lean_path: str | None = None,
    timeout: float = 1800.0,
) -> CheckResult:
    """Check a proof body for ``direction`` in a clean file under
    ``workdir``. ``lean_path`` is ``LEAN_PATH`` with the compiled
    ``IdTheory`` library (default: the environment's)."""
    problems = scan(body) + [f"import {m}" for m in check_imports(imports)]
    if problems:
        return CheckResult("rejected", problems=problems)
    workdir.mkdir(parents=True, exist_ok=True)
    file = workdir / f"Check_{name}_{direction}.lean"
    file.write_text(assemble(name, term, crit, direction, body, imports))
    env = dict(os.environ)
    if lean_path is not None:
        env["LEAN_PATH"] = lean_path
    try:
        done = subprocess.run(
            ["lean", "-DrelaxedAutoImplicit=false", str(file)],
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return CheckResult("failed", problems=["timeout"])
    log = done.stdout + done.stderr
    theorem = f"{namespace(name)}.{direction}"
    axioms = _axioms(log, theorem)
    if done.returncode != 0 or axioms is None or _ERROR.search(log):
        return CheckResult("failed", problems=["compile"], log=log)
    extra = [a for a in axioms if a not in ALLOWED_AXIOMS]
    if not extra:
        return CheckResult("proved", axioms=axioms, log=log)
    if set(extra) <= FLAGGED_AXIOMS:
        return CheckResult("flagged", axioms=axioms, problems=extra, log=log)
    return CheckResult("rejected", axioms=axioms, problems=extra, log=log)


def main(argv: Sequence[str] | None = None) -> int:
    """``python -m discovery.loop.lean SPEC BODY WORKDIR``: check a proof.

    ``SPEC`` is a JSON file with ``name``, ``term``, ``criterion``,
    ``direction`` and optional ``imports``; ``BODY`` is the proof body.
    Prints the result as JSON and exits 0 only for ``proved``.
    """
    import json
    import sys

    args = list(sys.argv[1:] if argv is None else argv)
    spec = json.loads(Path(args[0]).read_text())
    result = check(
        spec["name"],
        Shape.from_json(spec["term"]),
        spec["criterion"],
        spec["direction"],
        Path(args[1]).read_text(),
        Path(args[2]),
        imports=spec.get("imports", ()),
    )
    print(json.dumps(result.to_json(), indent=2))
    return 0 if result.status == "proved" else 1


if __name__ == "__main__":
    raise SystemExit(main())
