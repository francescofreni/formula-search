"""Check a generated proof with Lean.

A proof counts only if Lean accepts the whole file and the final theorem
depends on nothing but Lean's three standard axioms, so that it has no
``sorry`` and no added assumption. The check needs a built checkout of
PearlDoCalculus, named by ``PEARL_DOCALCULUS_DIR`` (see ``README.md`` in
this package).
"""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path

ENVIRONMENT_VARIABLE = "PEARL_DOCALCULUS_DIR"
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
_AXIOMS = re.compile(
    r"'CausalLean\.Problem\.formula_identifies' "
    r"(?:depends on axioms: \[(?P<axioms>[^\]]*)\]"
    r"|does not depend on any axioms)"
)


@dataclass(frozen=True)
class LeanProject:
    """A checkout of PearlDoCalculus whose library is built.

    :param root: The directory with its ``lakefile``.
    :param lake: The ``lake`` executable.
    """

    root: Path
    lake: str

    @classmethod
    def find(cls, root: str | Path | None = None) -> LeanProject | None:
        """Return the project at ``root`` or ``$PEARL_DOCALCULUS_DIR``.

        :returns: ``None`` if neither is given, the directory has no
            lakefile, or ``lake`` is not installed.
        """
        root = root or os.environ.get(ENVIRONMENT_VARIABLE)
        lake = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
        if not root or not Path(lake).is_file():
            return None
        path = Path(root).expanduser()
        if not any((path / name).is_file() for name in _LAKEFILES):
            return None
        return cls(path, lake)


_LAKEFILES = ("lakefile.lean", "lakefile.toml")


@dataclass(frozen=True)
class Check:
    """Lean's verdict on a file.

    :param accepted: Whether Lean accepts the file and ``formula_identifies``
        depends on standard axioms only.
    :param output: What Lean printed.
    """

    accepted: bool
    output: str


def check(
    source: str,
    project: LeanProject,
    *,
    timeout: float = 900,
    modules: Path | None = None,
) -> Check:
    """Run Lean on ``source`` in the environment of ``project``."""
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "Proof.lean"
        path.write_text(source)
        try:
            run = subprocess.run(
                [project.lake, "env", "lean", str(path)],
                cwd=project.root,
                env=(
                    None
                    if modules is None
                    else {**os.environ, "LEAN_PATH": str(modules.resolve())}
                ),
                capture_output=True,
                text=True,
                timeout=timeout,
            )
        except subprocess.TimeoutExpired:
            return Check(False, f"Lean did not finish in {timeout} seconds.")
    output = (run.stdout + run.stderr).replace(str(path), "Proof.lean")
    # Every report counts, so that a line printed by the proof cannot stand
    # in for the one that Lean prints.
    reports = [match["axioms"] or "" for match in _AXIOMS.finditer(output)]
    axioms = frozenset(re.findall(r"[^,\s]+", ", ".join(reports)))
    accepted = (
        run.returncode == 0
        and bool(reports)
        and axioms <= STANDARD_AXIOMS
        and "error" not in output
        and "sorry" not in output
    )
    return Check(accepted, output.strip())
