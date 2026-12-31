"""Export the paper's scalar libraries and set conditions from lean/Proofs."""

import argparse
from hashlib import sha256
from pathlib import Path
from typing import Any

from discovery.loop import criterion_lang, lean
from discovery.terms import formula
from experiments._runner.storage import write_json
from experiments.discovery_loop.import_sets import PROOFS, _term, generate
from experiments.lean_proofs.archive import Shape, archive

# The paper archive at 433a1de. A changed proof must be rechecked before it is published.
PROOF_DIGEST = (
    "357b5f025269ee3ac5a0707d6cd41c93533cb486ee7ee28497301431402d581a"
)


def scalar_record(shape: Shape) -> dict[str, Any]:
    """Recover the published scalar statement, retaining the original shape ID."""
    term = _term(shape.expr)
    sources = {}
    for direction in lean.DIRECTIONS:
        path = PROOFS / shape.name / f"{direction.capitalize()}.lean"
        sources[direction] = str(path.relative_to(PROOFS.parents[1]))
        text = path.read_text()
        footer = lean.footer(
            shape.name, direction, lean.Nested(term) if shape.nested else None
        )
        if not text.rstrip().endswith(footer.rstrip()):
            raise ValueError(f"Unexpected theorem in {path}")
        definitions = [
            line
            for line in text.splitlines()
            if line.startswith(("def F :", "def C :"))
        ]
        if direction == "sufficient":
            expected = definitions
        elif definitions != expected:
            raise ValueError(f"Different scalar declarations in {path}")
    # Preserve the archived status and sources. Rebuilding the proofs is a separate step.
    return {
        "id": f"discovered_{shape.name.lower()}",
        "name": lean.render_nested(term),
        "term": term,
        "sets": False,
        "criterion": shape.criterion,
        "rendered": criterion_lang.render(shape.criterion),
        "theorems": {d: "proved" for d in lean.DIRECTIONS},
        "sources": sources,
    }


def prepare(out: Path) -> None:
    """Write the three historical libraries separately to reproduce the comparisons."""
    digest = sha256()
    for path in sorted(PROOFS.glob("*Shape*/*.lean")):
        digest.update(path.read_bytes())
    if digest.hexdigest() != PROOF_DIGEST:
        raise ValueError(
            "The proofs differ from the paper archive at 433a1de."
        )
    sets = {row["id"][-2:]: row for row in generate()}
    scalars = archive()
    if {s.name[-2:] for s in scalars} != sets.keys():
        raise ValueError("Mismatched scalar and set proof archives")
    out.mkdir(parents=True, exist_ok=False)
    for folder in ("scalar13", "scalar32", "scalar66", "exact"):
        (out / folder).mkdir()
    for shape in scalars:
        number = shape.name[-2:]
        record = scalar_record(shape)
        lifted = sets[number]
        if (
            formula(record["term"]).canonical_key()
            != formula(lifted["term"]).canonical_key()
        ):
            raise ValueError(f"Different formulas for {shape.name}")
        for size, limit in [(13, 14), (32, 34), (66, 68)]:
            if int(number) <= limit:
                write_json(
                    out / f"scalar{size}" / f"{record['id']}.json", record
                )
        lifted.update(
            index=int(number),
            shape=lifted["name"],
            id=record["id"],
            status="exact",
            rendered={
                "C": criterion_lang.render(lifted["criterion"]),
                "D": [criterion_lang.render(d) for d in lifted["drops"]],
                "via": [
                    {
                        "when": criterion_lang.render(v["when"]),
                        "then": v["then"]["shape"],
                    }
                    for v in lifted.get("via", [])
                ],
            },
        )
        write_json(out / "exact" / f"exact_{number}.json", lifted)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    prepare(parser.parse_args().out)
