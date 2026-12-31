"""Re-check proved shape theorems with the current trusted footer.

Usage: ``python -m experiments.lean.recheck SHAPES OUT [RECHECKS]``.
``SHAPES`` is a directory of the discovery loop's ``prove_*.json`` and
``proofs/``. For every theorem recorded as proved, the proof body is cut
from its last assembled file and written to ``OUT`` with a spec for
``python -m discovery.loop.lean``. A theorem proved by a later re-check
instead has its spec and body in ``RECHECKS/shape_XX/recheck/``, which
are used when present for its direction. The pairs to check are listed in
``OUT/checks.txt`` (``spec.json:body.lean``, one per line).
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path
from typing import Any

from discovery.loop import lean
from experiments.discovery_loop.checks import proof_filename, proof_spec

_IMPORT = re.compile(r"^import (\S+)$", re.MULTILINE)


def body_of(text: str, spec: dict[str, Any]) -> tuple[str, list[str]]:
    """Extract the proof, preserving extra imports and all set rules."""
    name = spec["name"]
    term = lean.shape_from_json(spec["term"])
    rules = {
        k: spec[k] for k in ("drops", "cancel", "via", "joint") if k in spec
    }
    header = lean.header(name, term, spec["criterion"], **rules)
    trusted = _IMPORT.findall(header)
    imports = [m for m in _IMPORT.findall(text) if m not in trusted]
    if imports:
        header = lean.header(name, term, spec["criterion"], imports, **rules)
    # The archived docstrings use different parentheses for some criteria.
    prefix = "".join(text.splitlines(keepends=True)[: header.count("\n")])
    docs = re.compile(r"^/--.*?-/\n", re.M)
    if docs.sub("", prefix) != docs.sub("", header):
        raise ValueError(f"{name}: the header does not match.")
    end = text.index(f"\nend {lean.namespace(name)}\n", len(prefix))
    return text[len(prefix) : end], imports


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
        statement = data.get("spec")
        if statement is None:
            conjecture = json.loads(
                (shapes / f"conjecture_{index:02d}.json").read_text()
            )
            statement = proof_spec(conjecture, direction)
        name = statement["name"]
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
        proof = (
            shapes
            / "proofs"
            / proof_filename(statement, len(data["attempts"]))
        )
        body, imports = body_of(proof.read_text(), statement)
        spec = out / f"{stem}.json"
        spec.write_text(json.dumps({**statement, "imports": imports}))
        (out / f"{stem}.lean").write_text(body)
        pairs.append(f"{spec}:{out / f'{stem}.lean'}")
    (out / "checks.txt").write_text("\n".join(pairs) + "\n")
    print(len(pairs), "theorems")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
