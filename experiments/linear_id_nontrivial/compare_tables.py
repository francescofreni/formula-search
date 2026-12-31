"""Compare recomputed truth tables with old ones and re-falsify the
criteria of a conjecture directory on them.

Usage, from the repository root::

    python -m experiments.linear_id_nontrivial.compare_tables OLD NEW SHAPES

Writes ``NEW/comparison.json``.
"""

import argparse
import json
from pathlib import Path

from experiments.discovery_loop.checks import Table


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("old", type=Path)
    parser.add_argument("new", type=Path)
    parser.add_argument("shapes", type=Path)
    args = parser.parse_args()
    old_dir, new_dir, shapes_dir = args.old, args.new, args.shapes
    summary = []
    for new_path in sorted(new_dir.glob("table_*.json")):
        index = int(new_path.stem.split("_")[1])
        old = json.loads((old_dir / new_path.name).read_text())
        new = json.loads(new_path.read_text())
        assert old["shape"] == new["shape"]
        flips = {"valid->invalid": [], "invalid->valid": []}
        for key, entry in old["table"].items():
            a, b = entry["valid"], new["table"][key]["valid"]
            if a and not b:
                flips["valid->invalid"].append(key)
            elif b and not a:
                flips["invalid->valid"].append(key)
        row = {
            "index": index,
            "shape": new["shape"],
            "valid_old": old["valid"],
            "valid_new": new["valid"],
            "seconds": round(new["seconds"]),
            "states": sorted(
                {e["latent_states"] for e in new["table"].values()}
            ),
            "valid->invalid": len(flips["valid->invalid"]),
            "invalid->valid": len(flips["invalid->valid"]),
            "examples": flips["valid->invalid"][:5]
            + flips["invalid->valid"][:5],
        }
        conjecture = shapes_dir / f"conjecture_{index:02d}.json"
        if conjecture.exists():
            data = json.loads(conjecture.read_text())
            if data["criterion"] is not None:
                result = Table(new_path).falsify(data["criterion"])
                row["criterion_old"] = data["falsification"]
                row["criterion_new"] = result.summary()
        summary.append(row)
        print(json.dumps(row), flush=True)
    (new_dir / "comparison.json").write_text(
        json.dumps(summary, indent=2) + "\n"
    )


if __name__ == "__main__":
    main()
