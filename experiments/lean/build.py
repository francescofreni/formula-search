"""Compile Lean modules with ``lean`` directly, without ``lake``.

Usage: ``python build.py SRC OUT [MODULE ...]``. ``SRC`` is a directory
holding ``<Lib>.lean`` files and ``<Lib>/`` folders; each module is compiled
to ``OUT/<path>.olean`` after the modules it imports from ``SRC``. Lean
options come from the project's ``lakefile.toml`` conventions below.
``LEAN_PATH`` must already list the dependencies (see ``env.sh``).
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
import time
from pathlib import Path

OPTIONS = ("-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3")
IMPORT = re.compile(r"^import\s+(\S+)", re.MULTILINE)


def _path(src: Path, module: str) -> Path:
    return src / (module.replace(".", "/") + ".lean")


def _local_imports(src: Path, module: str) -> list[str]:
    text = _path(src, module).read_text()
    return [m for m in IMPORT.findall(text) if _path(src, m).exists()]


def _order(src: Path, roots: list[str]) -> list[str]:
    done: list[str] = []
    seen: set[str] = set()

    def visit(module: str) -> None:
        if module in seen:
            return
        seen.add(module)
        for dep in _local_imports(src, module):
            visit(dep)
        done.append(module)

    for root in roots:
        visit(root)
    return done


def build(src: Path, out: Path, roots: list[str]) -> int:
    env = dict(os.environ)
    env["LEAN_PATH"] = f"{out}:{env.get('LEAN_PATH', '')}"
    for module in _order(src, roots):
        file = _path(src, module)
        olean = out / (module.replace(".", "/") + ".olean")
        deps = [
            out / (d.replace(".", "/") + ".olean")
            for d in _local_imports(src, module)
        ]
        if olean.exists() and all(
            olean.stat().st_mtime >= p.stat().st_mtime for p in [file, *deps]
        ):
            continue
        olean.parent.mkdir(parents=True, exist_ok=True)
        start = time.time()
        done = subprocess.run(
            ["lean", *OPTIONS, "-o", str(olean), str(file)],
            env=env,
            check=False,
        )
        print(
            f"{module}: exit {done.returncode}, {time.time() - start:.0f}s",
            flush=True,
        )
        if done.returncode != 0:
            olean.unlink(missing_ok=True)
            return done.returncode
    return 0


if __name__ == "__main__":
    sys.exit(
        build(
            Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3:] or ["IdTheory"]
        )
    )
