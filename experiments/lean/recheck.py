"""Re-check proved shape theorems with the current trusted footer.

Usage: ``python -m experiments.lean.recheck SHAPES OUT [RECHECKS]``.
``SHAPES`` is a directory of the discovery loop's ``prove_*.json`` and
``proofs/``. For every theorem recorded as proved, the proof body is cut
from its last assembled file and written to ``OUT`` with a spec for
``python -m discovery.loop.lean``. A theorem proved by a later re-check
instead has its spec and body in ``RECHECKS/shape_XX/recheck/``, which
are used when present for its direction. The pairs to check are listed in
``OUT/checks.txt`` (``spec.json:body.lean``, one per line), as
``sbatch/lean_check.sbatch`` reads them from ``CHECKS``.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path
from typing import Any

from discovery.loop import lean

_IMPORT = re.compile(r"^import (\S+)$", re.MULTILINE)


def body_of(
    text: str, name: str, term: lean.Shape | lean.Nested, crit: dict[str, Any]
) -> tuple[str, list[str]]:
    """The proof body and the extra imports of an assembled file."""
    imports = [m for m in _IMPORT.findall(text) if m not in ("IdTheory", lean.NESTED_MODULE)]
    head = lean.header(name, term, crit, imports)
    if not text.startswith(head):
        raise ValueError(f"{name}: the header does not match.")
    end = text.index(f"\nend {lean.namespace(name)}\n", len(head))
    return text[len(head) : end], imports


def main(argv: list[str]) -> int:
    shapes, out = Path(argv[0]), Path(argv[1])
    rechecks = Path(argv[2]) if len(argv) > 2 else None
    out.mkdir(parents=True, exist_ok=True)
    pairs = []
    for path in sorted(shapes.glob("prove_*.json")):
        data = json.loads(path.read_text())
        if data["status"] != "proved":
            continue
        index, direction = data["index"], data["direction"]
        conjecture = json.loads(
            (shapes / f"conjecture_{index:02d}.json").read_text()
        )
        name = f"Shape{index:02d}"
        stem = f"{name}_{direction}"
        recheck = (
            None
            if rechecks is None
            else rechecks / f"shape_{index:02d}" / "recheck"
        )
        if recheck is not None and (recheck / "spec.json").exists():
            spec_data = json.loads((recheck / "spec.json").read_text())
            if spec_data["direction"] == direction:
                (out / f"{stem}.json").write_text(json.dumps(spec_data))
                body = (recheck / "body.lean").read_text()
                (out / f"{stem}.lean").write_text(body)
                pairs.append(f"{out / f'{stem}.json'}:{out / f'{stem}.lean'}")
                continue
        term = lean.shape_from_json(conjecture["term"])
        crit = conjecture["criterion"]
        attempt = len(data["attempts"])
        proof = shapes / "proofs" / f"{name}_{direction}_{attempt:02d}.lean"
        body, imports = body_of(proof.read_text(), name, term, crit)
        spec = out / f"{stem}.json"
        spec.write_text(
            json.dumps(
                {
                    "name": name,
                    "term": conjecture["term"],
                    "criterion": crit,
                    "direction": direction,
                    "imports": imports,
                }
            )
        )
        (out / f"{stem}.lean").write_text(body)
        pairs.append(f"{spec}:{out / f'{stem}.lean'}")
    (out / "checks.txt").write_text("\n".join(pairs) + "\n")
    print(len(pairs), "theorems")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
