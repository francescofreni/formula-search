"""Select shapes, discover criteria, check Lean proofs and extend the library."""

from __future__ import annotations

import argparse
import json
import re
import shlex
import shutil
import sys
import time
from hashlib import sha256
from pathlib import Path
from typing import Any

from discovery.codex import CodexClient, CodexError, Reply
from discovery.loop import criterion_lang, lean
from discovery.loop.library import CONDITION, rendered
from experiments._runner.storage import read_json, write_json
from experiments.discovery_loop.checks import (
    Table,
    matches_shape,
    matching_proofs,
    procedure_id,
    proof_filename,
    proof_spec,
    selected_records,
)

HERE = Path(__file__).parent
CODE = HERE.parent.parent.resolve()
LEAN = lean.PROJECT
MODEL = "gpt-6.2-sol"
EFFORT = "xhigh"
# Codex service tier ("priority" is fast mode); set by --service-tier.
SERVICE_TIER: str | None = None
FORBIDDEN = ("lean/reference", "linear_id_nontrivial/criteria.py", "results/")
AUDITED = ("command_execution", "file_change", "mcp_tool_call", "file_read")


def render_prompt(role: str, **values: object) -> str:
    from string import Template

    text = (HERE / "prompts" / "preamble.md").read_text()
    text += "\n" + (HERE / "prompts" / f"{role}.md").read_text()
    return Template(text).substitute({k: str(v) for k, v in values.items()})


def client(log: Path, context: Path) -> CodexClient:
    try:
        from experiments.discovery_loop import tools
    except ImportError as error:
        raise SystemExit(
            f"{error}. Install discovery tools with "
            ".venv/bin/python -m pip install -e '.[discovery]'"
        ) from error

    return CodexClient(
        log,
        [
            sys.executable,
            "-m",
            tools.__name__,
            "--context",
            str(context.resolve()),
        ],
        model=MODEL,
        reasoning_effort=EFFORT,
        service_tier=SERVICE_TIER,
        timeout=3600.0,
        retries=1,
        schemas=HERE / "schemas",
        mcp_env={"PYTHONPATH": f"{CODE / 'src'}:{CODE}"},
    )


def _exclusions(command: str) -> str:
    """``command`` without exclusion globs (``-g '!x'``, ``--exclude=x``)."""
    return re.sub(r"""(['"]?!\S+|--exclude(-dir)?=\S+)""", " ", command)


def _touched(item: dict[str, Any]) -> list[str]:
    """Forbidden paths an event item opened. A command touches a path when
    it names it (outside an exclusion glob) or prints a line of one of its
    files (``path:...``, as ``grep`` does); a bare listing of file names
    does not count."""
    if item.get("type") != "command_execution":
        text = json.dumps(item)
        return [f for f in FORBIDDEN if f in text]
    command = _exclusions(str(item.get("command", "")))
    found = [f for f in FORBIDDEN if f in command]
    for line in str(item.get("aggregated_output", "")).splitlines():
        found += [
            f for f in FORBIDDEN if re.search(re.escape(f) + r"\S*:", line)
        ]
    return found


def audit(log: Path, reply: Reply) -> list[str]:
    """Forbidden paths opened by the call's commands and tool calls."""
    found: list[str] = []
    for events in sorted((log / reply.call_id).glob("events_*.jsonl")):
        for line in events.read_text().splitlines():
            try:
                event = json.loads(line)
            except ValueError:
                continue
            item = event.get("item") if isinstance(event, dict) else None
            if not isinstance(item, dict) or item.get("type") not in AUDITED:
                continue
            found += _touched(item)
    return sorted(set(found))


def ask(
    log: Path, context: dict[str, Any], role: str, prompt: str
) -> tuple[dict[str, Any] | None, dict[str, Any]]:
    """One Codex call; the answer is ``None`` when the call failed or read
    a forbidden file."""
    log.mkdir(parents=True, exist_ok=True)
    path = log / f"context_{time.time_ns()}.json"
    write_json(path, context)
    codex = client(log, path)
    try:
        reply = codex.run(role, prompt)
    except CodexError as error:
        return None, {"error": str(error)}
    record = reply.record()
    touched = audit(log, reply)
    if touched:
        record["forbidden"] = touched
        return None, record
    return reply.output, record


# --- Selection -------------------------------------------------------------


def graph_nodes(data: dict[str, Any]) -> list[str]:
    """The nodes of a candidates file's graph: its ``nodes`` when listed,
    else the endpoints of its edges, ``T``, ``Y``, and every variable of its
    class members' terms (a node without edges appears only there)."""
    if "nodes" in data:
        return list(data["nodes"])
    nodes = {v for e in data["edges"] for v in e} | {"T", "Y"}
    for record in data["classes"]:
        for member in record["members"]:
            term = member["term"]
            nodes |= set(term["summed"])
            for child, parents in term["factors"]:
                nodes |= {child, *parents}
    return sorted(nodes)


def _candidates(directory: Path | None) -> list[dict[str, Any]]:
    if directory is None:
        return []
    return [
        read_json(path) for path in sorted(directory.glob("candidates_*.json"))
    ]


def _proved(
    directories: list[Path], index: int, shape: dict[str, Any]
) -> list[Path]:
    """The conjecture and proved theorems of shape ``index`` in the first
    of ``directories`` that has a conjecture for it (none if none does)."""
    for directory in directories:
        conjecture = directory / f"conjecture_{index:02d}.json"
        if not conjecture.exists():
            continue
        data = read_json(conjecture)
        if data["status"] != "exact" or data["index"] != index:
            continue
        if not matches_shape(shape, data):
            continue
        found = [conjecture]
        for _, proof, files in matching_proofs(directory, data):
            if proof["status"] == "proved":
                found.extend(files)
        if len(found) > 1:
            return found
    return []


def select_shapes(args: argparse.Namespace) -> None:
    """The shapes of the gap classes on ``args.kinds`` and what remains to
    do for each: ``conjecture`` (nothing proved), ``prove necessary``
    (sufficiency proved earlier) or ``reuse`` (both directions proved
    earlier). The earlier files of a shape are copied into ``args.out``."""
    shapes = read_json(args.tables / "shapes.json")
    index = {entry["shape"]: i for i, entry in enumerate(shapes)}
    classes: dict[int, dict[str, int]] = {}
    if args.candidates is None:
        classes = {i: {} for i in range(len(shapes))}
    for data in _candidates(args.candidates):
        if args.kinds and data["kind"] not in args.kinds:
            continue
        for record in data["classes"]:
            for shape in {m["shape"] for m in record["members"]}:
                counts = classes.setdefault(index[shape], {})
                counts[data["kind"]] = counts.get(data["kind"], 0) + 1
    args.out.mkdir(parents=True, exist_ok=True)
    selection = []
    for i in sorted(classes):
        shape = shapes[i]["shape"]
        earlier = _proved(args.proved, i, shapes[i])
        proved = {p.name for p in earlier}
        if all(f"prove_{i:02d}_{d}.json" in proved for d in lean.DIRECTIONS):
            status = "reuse"
        elif f"prove_{i:02d}_sufficient.json" in proved:
            status = "prove necessary"
        else:
            status = "conjecture"
            earlier = []
        for path in earlier:
            target = args.out / (
                "proofs" if path.parent.name == "proofs" else ""
            )
            target.mkdir(parents=True, exist_ok=True)
            shutil.copy2(path, target / path.name)
        selection.append(
            {
                "index": i,
                "shape": shape,
                "term": shapes[i]["term"],
                "classes": classes[i],
                "status": status,
            }
        )
        print(f"{i:02d}", status, shape, classes[i], flush=True)
    write_json(args.out / "selection.json", selection)
    todo = [str(e["index"]) for e in selection if e["status"] != "reuse"]
    print("SHAPES=" + " ".join(todo))


# --- Conjecture ------------------------------------------------------------


def _evidence(
    candidates_dir: Path | None, shape: str, limit: int = 12
) -> list[dict[str, Any]]:
    """Step I graphs on which a formula of the shape is in the gap (valid,
    and not returned by the library), with the summed roles renamed to
    ``A, B``; one entry per graph and binding."""
    if candidates_dir is None:
        return []
    out: list[dict[str, Any]] = []
    for data in _candidates(candidates_dir):
        seen: set[str] = set()
        for record in data["classes"]:
            for member in record["members"]:
                key = json.dumps(member["binding"], sort_keys=True)
                if member["shape"] != shape or key in seen:
                    continue
                seen.add(key)
                rename = {v: r for r, v in member["binding"].items()}
                out.append(
                    {
                        "nodes": [rename.get(v, v) for v in graph_nodes(data)],
                        "edges": [
                            [rename.get(p, p), rename.get(c, c)]
                            for p, c in data["edges"]
                        ],
                        "bidirected": [
                            [rename.get(x, x), rename.get(y, y)]
                            for x, y in data.get("bidirected", [])
                        ],
                        "valid": True,
                    }
                )
                if len(out) >= limit:
                    return out
    return out


def conjecture(args: argparse.Namespace) -> None:
    table = Table(args.tables / f"table_{args.shape:02d}.json")
    k = len(table.nodes)
    roles = ", ".join(
        f"{criterion_lang.ROLES[i]} = {v}" for i, v in enumerate(table.nodes)
    )
    evidence = (
        read_json(args.evidence)
        if args.evidence is not None
        else _evidence(args.candidates, table.shape)
    )
    history: list[dict[str, Any]] = []
    rounds: list[dict[str, Any]] = []
    best: dict[str, Any] | None = None
    exact: dict[str, Any] | None = None
    for _ in range(args.rounds):
        prompt = render_prompt(
            "conjecture",
            shape=table.shape,
            roles=roles,
            evidence=(
                json.dumps(evidence, indent=1) if evidence else "(none yet)"
            ),
            history=json.dumps(history, indent=1) if history else "(none)",
        )
        answer, call = ask(
            args.log, {"term": table.term}, "conjecture", prompt
        )
        entry: dict[str, Any] = {"call": call, "answer": answer}
        rounds.append(entry)
        if answer is None:
            continue
        try:
            crit = json.loads(answer["criterion"])
            criterion_lang.check(crit, k)
        except (ValueError, criterion_lang.CriterionError) as error:
            history.append(
                {"criterion": answer["criterion"], "error": str(error)}
            )
            continue
        result = table.falsify(crit)
        entry["falsification"] = result.summary()
        entry["criterion"] = crit
        if result.exact:
            exact = entry
            break
        if result.sufficient and (
            best is None
            or result.summary()["false_negative"]
            < best["falsification"]["false_negative"]
        ):
            best = entry
        history.append(
            {
                "criterion": answer["criterion"],
                "claimed": answer["kind"],
                "mismatches": result.summary(),
                "counterexamples": result.counterexamples(),
            }
        )
    chosen = exact or best
    status = "exact" if exact else ("sufficient" if best else "open")
    out = {
        "shape": table.shape,
        "index": args.shape,
        "term": table.term,
        "nodes": table.nodes,
        "status": status,
        "criterion": None if chosen is None else chosen["criterion"],
        "rendered": (
            None
            if chosen is None
            else criterion_lang.render(chosen["criterion"])
        ),
        "answer": None if chosen is None else chosen["answer"],
        "falsification": None if chosen is None else chosen["falsification"],
        "rounds": rounds,
    }
    args.out.mkdir(parents=True, exist_ok=True)
    write_json(args.out / f"conjecture_{args.shape:02d}.json", out)
    print(args.shape, status, out["falsification"], flush=True)


# --- Prove -----------------------------------------------------------------


BODY_FILE = "proof_body.lean"


def _body(log: Path, call: dict[str, Any], answer: dict[str, Any]) -> str:
    """The proof body: ``BODY_FILE`` in the call's working directory when
    the model wrote one (long proofs exceed the answer size), else the
    answer's ``body``."""
    path = log / str(call.get("call_id")) / "workdir" / BODY_FILE
    if path.is_file():
        return path.read_text()
    return str(answer["body"])


START_FILE = "start_body.lean"


def _resume(args: argparse.Namespace) -> tuple[list[dict[str, Any]], str]:
    """The history and the starting point of a proof that continues an
    earlier one: the attempts of ``args.resume`` and the partial proof
    ``args.start_body``, copied to ``args.log``."""
    history = []
    if args.resume is not None:
        data = read_json(args.resume)
        if data["direction"] != args.direction:
            raise ValueError(f"{args.resume} is not about {args.direction}.")
        for attempt in data["attempts"]:
            result = attempt.get("result")
            if result is not None:
                history.append(_attempt_history(result, attempt["notes"]))
    if args.start_body is None:
        return history, "(none)"
    path = (args.log / START_FILE).resolve()
    path.write_text(args.start_body.read_text())
    return history, (
        f"`{path}` is the partial proof body of the last earlier attempt. "
        "Read it and continue from it: copy it and reuse its lemmas, and "
        "prove the missing cases. File paths in the earlier notes no "
        "longer exist. If you cannot finish, write the extended partial "
        "body to `proof_body.lean`, so that the next attempt continues "
        "from it."
    )


def _attempt_history(result: dict[str, Any], notes: str) -> dict[str, Any]:
    return {
        "status": result["status"],
        "problems": result["problems"],
        "log": result["log"][-4000:],
        "notes": notes,
    }


def _prove_prompt(
    drops: object, cancel: object, via: list[Any], joint: list[Any]
) -> str:
    if drops is None:
        return "prove"
    if joint:
        return "prove_joint"
    if cancel is not None:
        return "prove_cancel"
    return "prove_via" if via else "prove_sets"


def _steps(via: list[dict[str, Any]], direction: str) -> str:
    """The case of the steps, for a condition that has other cases too."""
    if not via:
        return ""
    return (
        "3. one of the steps (`GraphCond.via`, `viaTwo` or `viaWhole` of "
        f"`{LEAN}/IdTheory/SetVia.lean`) applies: parts of the roles "
        "become roles of their own, the criterion `W_i` holds, and the "
        "formula takes the value of a simpler one under its condition. The "
        "simpler formulas are\n" + _targets(via, direction) + "\n"
    )


def _targets(via: list[dict[str, Any]], direction: str) -> str:
    """The simpler formulas of the steps and their accepted proofs."""
    lines = []
    for i, step in enumerate(via, 1):
        then = step["then"]
        line = f"- step {i}: `{then['shape']}`"
        if "index" in then:
            folder = f"{LEAN}/Proofs/SetShape{then['index']:02d}"
            file = f"{folder}/{direction.capitalize()}.lean"
            if Path(file).exists():
                line += f", check whether `{file}` matches this shape"
        lines.append(line)
    return "\n".join(lines)


def prove(args: argparse.Namespace) -> None:
    data = read_json(args.conjecture)
    if data["criterion"] is None:
        print("no criterion", flush=True)
        return
    if args.direction == "necessary" and data["status"] != "exact":
        print("necessity is attempted only for an exact criterion", flush=True)
        return
    statement_data = proof_spec(data, args.direction)
    name = statement_data["name"]
    term = lean.shape_from_json(data["term"])
    crit = data["criterion"]
    drops, cancel = data.get("drops"), data.get("cancel")
    via, joint = data.get("via", []), data.get("joint", [])
    args.log.mkdir(parents=True, exist_ok=True)
    spec = (args.log / f"spec_{name}_{args.direction}.json").resolve()
    write_json(spec, statement_data)
    check_command = (
        f"cd {shlex.quote(str(CODE))} && {shlex.quote(sys.executable)} "
        f"-m discovery.loop.lean {shlex.quote(str(spec))} "
        "<body-file> <scratch-dir-in-your-workdir>"
    )
    statement = lean.statement_of(term, args.direction)
    source = (
        "Formula.lean" if isinstance(term, lean.Nested) else "Criterion.lean"
    )
    keyword = lean.STATEMENTS[args.direction]
    if drops is not None:
        source, keyword = "SetFormula.lean", f"Set{keyword}"
        statement = f"Formula.{keyword}"
    text = (LEAN / "IdTheory" / source).read_text()
    at = text.index(f"def {keyword}")
    doc = text[text.rindex("/--", 0, at) : text.index(":=", at) + 2]
    history, start = _resume(args)
    resuming = args.resume is not None or args.start_body is not None
    attempts: list[dict[str, Any]] = []
    status = "open"
    result: lean.CheckResult | None = None
    proof_file = None
    for _ in range(args.rounds):
        prompt = render_prompt(
            _prove_prompt(drops, cancel, via, joint),
            direction=args.direction,
            lean_dir=LEAN,
            header=lean.header(
                name,
                term,
                crit,
                drops=drops,
                cancel=cancel,
                via=via,
                joint=joint,
            ),
            footer=lean.footer(
                name,
                args.direction,
                term,
                drops is not None,
                cancel is not None or bool(via) or bool(joint),
            ),
            statement=statement,
            statement_file=LEAN / "IdTheory" / source,
            statement_doc="```lean\n" + doc + " ...\n```",
            conjecture=json.dumps(
                {
                    "criterion": data["rendered"],
                    "derivations": (data.get("answer") or {}).get(
                        "derivations"
                    ),
                    "counterexamples": (data.get("answer") or {}).get(
                        "counterexamples"
                    ),
                },
                indent=1,
            ),
            history=json.dumps(history, indent=1) if history else "(none)",
            check_command=check_command,
            start=start,
            cancel_formula=cancel["formula"] if cancel else "",
            cancel_proof=cancel["proof"] if cancel else "",
            targets=_targets(via, args.direction),
            steps=_steps(via, args.direction),
            joint_argument=joint[0]["argument"] if joint else "",
        )
        answer, call = ask(args.log, {"term": data["term"]}, "prove", prompt)
        attempt: dict[str, Any] = {"call": call}
        attempts.append(attempt)
        if answer is None:
            continue
        body = _body(args.log, call, answer)
        proof_file = (
            args.out / "proofs" / proof_filename(statement_data, len(attempts))
        )
        result = lean.check(
            name,
            term,
            crit,
            args.direction,
            body,
            proof_file.parent,
            filename=proof_file.name,
            imports=answer["imports"],
            drops=drops,
            cancel=cancel,
            via=via,
            joint=joint,
        )
        attempt["result"] = result.to_json()
        attempt["notes"] = answer["notes"]
        if result.status in ("proved", "flagged"):
            status = result.status
            break
        if "statement is false" in answer["notes"].lower()[:200]:
            # A counterexample is claimed: more attempts would only repeat
            # it. The statement has to be examined first.
            status = "disputed"
            break
        entry = _attempt_history(result.to_json(), answer["notes"])
        if resuming:
            entry["workdir"] = str(
                (args.log / str(call.get("call_id")) / "workdir").resolve()
            )
        history.append(entry)
    out = {
        "shape": data["shape"],
        "index": data["index"],
        "direction": args.direction,
        "spec": statement_data,
        "sha256": (
            sha256(proof_file.read_bytes()).hexdigest()
            if proof_file and status == "proved"
            else None
        ),
        "theorem": f"{lean.namespace(name)}.{args.direction}",
        "status": status,
        "axioms": None if result is None else result.axioms,
        "attempts": attempts,
    }
    args.out.mkdir(parents=True, exist_ok=True)
    write_json(
        args.out / f"prove_{data['index']:02d}_{args.direction}.json", out
    )
    print(name, args.direction, status, flush=True)


# --- Augment ---------------------------------------------------------------


def augment(args: argparse.Namespace) -> None:
    """Add exact, proved procedures, optionally extending scalar roles to sets."""
    sets = args.command == "augment-sets"
    records = {}
    if sets:
        records = {
            p.stem: read_json(p) for p in args.base.glob("discovered_*.json")
        }
    pattern = "exact_*.json" if sets else "conjecture_*.json"
    for path, data in selected_records(args.out, args.out.glob(pattern)):
        if data["status"] != "exact" or data["criterion"] is None:
            continue
        if sets != ("drops" in data):
            raise ValueError(f"Unexpected type of criterion in {path}")
        if not sets and any(
            data["falsification"].get(key)
            for key in ("false_positive", "false_negative", "unstable")
        ):
            continue
        theorems = {
            d: proof["status"]
            for d, proof, _ in matching_proofs(args.out, data)
        }
        if any(theorems.get(d) != "proved" for d in lean.DIRECTIONS):
            print(data["index"], "not added", theorems, flush=True)
            continue
        name = procedure_id(data["index"])
        if name in records and records[name]["term"] != data["term"]:
            raise ValueError(
                f"{name} refers to a different formula in the base library"
            )
        records[name] = {
            "id": name,
            "name": data["shape"],
            "term": data["term"],
            "sets": sets,
            **{k: data[k] for k in CONDITION if k in data},
            "rendered": rendered(data) if sets else data["rendered"],
            "kind": data["status"],
            "theorems": theorems,
        }
    write_library(args.library, records)


def write_library(directory: Path, records: dict[str, dict[str, Any]]) -> None:
    """Keep each directory a consistent snapshot, including after reruns."""
    for path in directory.glob("discovered_*.json"):
        if read_json(path) != records.get(path.stem):
            raise ValueError(
                f"{path} conflicts with this run. Use a fresh --library directory."
            )
    directory.mkdir(parents=True, exist_ok=True)
    for name, record in records.items():
        write_json(directory / f"{name}.json", record)
        print(name, "added", flush=True)


def main() -> None:
    global SERVICE_TIER, MODEL, EFFORT
    parser = argparse.ArgumentParser(
        prog="discovery_loop", description=__doc__
    )
    parser.add_argument(
        "--service-tier",
        default=None,
        help='Codex service tier, such as "priority" (fast mode)',
    )
    parser.add_argument("--model", default=MODEL, help="Codex model")
    parser.add_argument(
        "--effort", default=EFFORT, help="Codex reasoning effort"
    )
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser(
        "certify", help="Check the original saved formulas in Lean"
    )
    p.add_argument("--json", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--no-archive", action="store_true")
    p = sub.add_parser("select")
    p.add_argument("--tables", type=Path, required=True)
    p.add_argument("--candidates", type=Path)
    p.add_argument("--kinds", nargs="+")
    p.add_argument("--proved", type=Path, nargs="*", default=[])
    p.add_argument("--out", type=Path, required=True)
    p = sub.add_parser("conjecture")
    p.add_argument("--tables", type=Path, required=True)
    p.add_argument("--shape", type=int, required=True)
    p.add_argument("--candidates", type=Path)
    p.add_argument(
        "--evidence",
        type=Path,
        help="JSON list of evidence graphs over the roles, instead of "
        "--candidates",
    )
    p.add_argument("--rounds", type=int, default=8)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--log", type=Path, required=True)
    p = sub.add_parser("prove")
    p.add_argument("--conjecture", type=Path, required=True)
    p.add_argument("--direction", choices=lean.DIRECTIONS, required=True)
    p.add_argument("--resume", type=Path, help="earlier prove_*.json")
    p.add_argument("--start-body", type=Path, help="partial proof body")
    p.add_argument("--rounds", type=int, default=6)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--log", type=Path, required=True)
    p = sub.add_parser("augment")
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--library", type=Path, required=True)
    p = sub.add_parser("augment-sets")
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--base", type=Path, required=True)
    p.add_argument("--library", type=Path, required=True)
    args = parser.parse_args()
    if args.command == "certify":
        from .certificates import certify_run

        certify_run(args.json, args.out, reuse=not args.no_archive)
        return
    if args.command == "prove":
        try:
            lean.lean_command()
        except RuntimeError as exc:
            parser.error(str(exc))
    SERVICE_TIER = args.service_tier
    MODEL, EFFORT = args.model, args.effort
    {
        "select": select_shapes,
        "conjecture": conjecture,
        "prove": prove,
        "augment": augment,
        "augment-sets": augment,
    }[args.command](args)


if __name__ == "__main__":
    main()
