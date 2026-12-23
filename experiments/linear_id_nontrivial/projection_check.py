"""Check that validity is kept under latent projection.

Every formula of a candidates file is valid on its graph ``G``. A
factorization term reads only the margin over ``W = {T, Y} + S``, so it
must also be valid on the latent projection of ``G`` onto ``W``. This
script checks that for every member of every class in one candidates
file and writes one JSON line per member.

Usage, from ``code/``::

    python -m experiments.linear_id_nontrivial.projection_check \
        --candidates FILE --out FILE
"""

from __future__ import annotations

import argparse
import json
import time
from pathlib import Path

from id_formulas.admg import admg_projection

from experiments.linear_id_closed_form.__main__ import graph
from experiments.linear_id_nontrivial.__main__ import _check, _directed_part
from experiments.linear_id_nontrivial.terms import Term
from linear_id import DiscreteModel


def main() -> None:
    parser = argparse.ArgumentParser(prog="projection_check")
    parser.add_argument("--candidates", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    data = json.loads(args.candidates.read_text())
    g = graph(data["kind"])
    projections: dict[frozenset[str], tuple[object, DiscreteModel]] = {}
    failures = 0
    total = 0
    start = time.perf_counter()
    with args.out.open("w") as handle:
        for record in data["classes"]:
            for member in record["members"]:
                term = Term.from_json(member["term"])
                observed = frozenset({"T", "Y", *term.summed})
                if observed not in projections:
                    p = admg_projection(g, observed)
                    projections[observed] = (
                        p,
                        DiscreteModel(_directed_part(p)),
                    )
                p, model = projections[observed]
                valid, _, _ = _check(model, p, term.expr())
                total += 1
                failures += not valid
                line = {
                    "formula": member["formula"],
                    "observed": sorted(observed),
                    "valid_on_projection": valid,
                }
                handle.write(json.dumps(line) + "\n")
    print(
        data["kind"],
        "formulas",
        total,
        "invalid on projection",
        failures,
        f"{time.perf_counter() - start:.0f}s",
    )


if __name__ == "__main__":
    main()
