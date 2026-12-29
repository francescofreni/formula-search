"""The discovery loop with Codex or Claude as the reasoning model.

Subcommands (one per step; each writes JSON under ``--out``):

select      List the shapes of the gap classes found in Step I
            (``linear_id_nontrivial candidates``) and what remains to do
            for each; copy the conjectures and proofs of earlier iterations.
conjecture  For one shape, ask Codex for a graphical criterion and its
            derivation, falsified on every labeled ADMG over the roles.
prove       For a conjecture, ask Codex for a Lean proof of sufficiency or
            necessity and check it independently.
augment     Write the library records of the shapes whose criterion is
            exact and proved both sufficient and necessary.
augment-sets  Copy a library and put the versions for sets of variables
            that are proved both sufficient and necessary in the place of
            the versions for single variables.

Usage, from ``code/``::

    python -m experiments.discovery_loop select --tables DIR \
        --candidates DIR --kinds K [K ...] [--proved DIR ...] --out DIR
    python -m experiments.discovery_loop conjecture --tables DIR \
        --shape I --candidates DIR --out DIR --log DIR
    python -m experiments.discovery_loop prove --conjecture FILE \
        --direction D --out DIR --log DIR
    python -m experiments.discovery_loop augment --out DIR --library DIR
    python -m experiments.discovery_loop augment-sets --out DIR \
        --base DIR --library DIR
"""

from __future__ import annotations

import argparse
import json
import pickle
import re
import shutil
import sys
import time
from pathlib import Path
from typing import Any

from discovery.agy import AgyClient
from discovery.claude import ClaudeClient, ClaudeError
from discovery.codex import CodexClient, CodexError, Reply
from discovery.loop import criterion_lang, lean
from experiments.discovery_loop.checks import Table
from experiments.discovery_loop.library import CONDITION, rendered

HERE = Path(__file__).parent
CODE = HERE.parent.parent
MODEL = "gpt-6.2-sol"
EFFORT = "xhigh"
# Codex service tier ("priority" is fast mode); set by --service-tier.
SERVICE_TIER: str | None = None
# Seconds allowed per call; set by --timeout.
TIMEOUT = 3600.0
FORBIDDEN = ("lean/reference", "linear_id_nontrivial/criteria.py", "results/")
# Shell commands of a Claude or agy call: Lean, and reading files.
COMMANDS = (
    "lean",
    "cat",
    "head",
    "tail",
    "grep",
    "ls",
    "wc",
    "diff",
    "sed -n",
)
# With agy every command is checked, so some may also write in the workdir.
AGY_COMMANDS = (
    *("cp", "mv", "mkdir", "tee", "sort", "uniq", "cut", "tr", "echo"),
    *("date", "sleep", "wait", "true"),
)
# What a Claude or agy call is told about its permissions.
ENVIRONMENT = f"""
## Your environment

The folder `code/` is `{CODE}`.
You can read it and your working directory, and write only in your working
directory. $tools
The checker command given above runs exactly in that form (without `cd` or
variables before it). Everything else is refused, Python included.
For necessity the checker command imports `IdTheory.SetNecessity` for you; if
you use it, list it in `imports` of your answer all the same.

The call ends after one hour, and only what is in `proof_body.lean` is kept
then. Copy the starting point there first, and save your progress there.
"""
CLAUDE_TOOLS = """Use the Read, Grep, Glob, Edit and Write tools. In the shell
only these commands run: `lean FILE`, `cat`, `head`, `tail`, `grep`, `ls`,
`wc`, `diff`, `sed -n`. To copy a file use `cat FILE > proof_body.lean`."""
AGY_TOOLS = """Use the tools for files and the shell; web access, subagents
and the discovery tools are not available in this call. In the shell only
these programs run: `lean`, `cat`, `head`, `tail`, `grep`, `ls`, `wc`, `diff`,
`sed -n 'ADDRESSp'`, `cp`, `mv`, `mkdir`, `tee`, `sort`, `uniq`, `cut`, `tr`,
`echo`, with pipes, `;`, `&&` and plain variables, but without loops, command
substitution and `> FILE`. To write a file use the file tool, `cp`, or
`COMMAND | tee FILE > /dev/null` (for example `cat A.lean B.lean | tee
C.lean > /dev/null`). A long compilation may go on in the background: wait for
its end. Work until the proof is complete or the time is over; do not end the
call early with a plan."""
AUDITED = ("command_execution", "file_change", "mcp_tool_call", "file_read")


def render_prompt(role: str, **values: object) -> str:
    from string import Template

    text = (HERE / "prompts" / "preamble.md").read_text()
    text += "\n" + (HERE / "prompts" / f"{role}.md").read_text()
    return Template(text).substitute({k: str(v) for k, v in values.items()})


def is_claude() -> bool:
    return MODEL.startswith("claude-")


def is_agy() -> bool:
    """Whether ``MODEL`` is a model of the Antigravity CLI: ``agy-`` before
    an id that ``agy models`` lists."""
    return MODEL.startswith("agy-")


def environment_note() -> str:
    """What the prompt adds for a call with permissions of its own."""
    if not (is_claude() or is_agy()):
        return ""
    return ENVIRONMENT.replace(
        "$tools", CLAUDE_TOOLS if is_claude() else AGY_TOOLS
    )


def client(log: Path, context: Path) -> CodexClient | ClaudeClient:
    """The client of ``MODEL``: Codex, unless its name starts with
    ``claude-`` or ``agy-``."""
    server = [
        sys.executable,
        "-m",
        "experiments.discovery_loop.tools",
        "--context",
        str(context.resolve()),
    ]
    environment = {"PYTHONPATH": f"{CODE / 'src'}:{CODE}"}
    checker = f"{sys.executable} -m discovery.loop.lean"
    limits: dict[str, Any] = {
        "timeout": TIMEOUT,
        "schemas": HERE / "schemas",
        "env": environment,
        "readable": [CODE, log],
        "forbidden": [
            CODE / "lean" / "reference",
            CODE / "experiments" / "linear_id_nontrivial" / "criteria.py",
            CODE.parent / "results",
        ],
    }
    if is_claude():
        return ClaudeClient(
            log,
            server,
            model=MODEL,
            reasoning_effort=EFFORT,
            mcp_env=environment,
            commands=[f"{c} *" for c in (*COMMANDS, checker)],
            **limits,
        )
    if is_agy():
        return AgyClient(
            log,
            [],
            model=MODEL.removeprefix("agy-"),
            commands=[*COMMANDS, *AGY_COMMANDS, checker],
            **limits,
        )
    return CodexClient(
        log,
        server,
        model=MODEL,
        reasoning_effort=EFFORT,
        service_tier=SERVICE_TIER,
        timeout=TIMEOUT,
        retries=1,
        schemas=HERE / "schemas",
        mcp_env=environment,
    )


def _exclusions(command: str) -> str:
    """``command`` without exclusion globs (``-g '!x'``, ``--exclude=x``)."""
    return re.sub(r"""(['"]?!\S+|--exclude(-dir)?=\S+)""", " ", command)


def _names(text: str, after: str = "") -> list[str]:
    """The forbidden paths in ``text``, each a path of its own: the folder
    ``tool-results/``, where Claude Code keeps long outputs of a call's own
    commands, is not ``results/``."""
    return [
        f
        for f in FORBIDDEN
        if re.search(r"(?<![\w.-])" + re.escape(f) + after, text)
    ]


def _touched(item: dict[str, Any]) -> list[str]:
    """Forbidden paths an event item opened. A command touches a path when
    it names it (outside an exclusion glob) or prints a line of one of its
    files (``path:...``, as ``grep`` does); a bare listing of file names
    does not count."""
    if item.get("type") != "command_execution":
        return _names(json.dumps(item))
    found = _names(_exclusions(str(item.get("command", ""))))
    for line in str(item.get("aggregated_output", "")).splitlines():
        found += _names(line, r"\S*:")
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
    """One call of the model; the answer is ``None`` when the call failed or read
    a forbidden file."""
    log.mkdir(parents=True, exist_ok=True)
    path = log / f"context_{time.time_ns()}.pkl"
    with path.open("wb") as stream:
        pickle.dump(context, stream)
    model = client(log, path)
    try:
        reply = model.run(role, prompt)
    except (CodexError, ClaudeError) as error:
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


def _candidates(directory: Path) -> list[dict[str, Any]]:
    return [
        json.loads(path.read_text())
        for path in sorted(directory.glob("candidates_*.json"))
    ]


def _proved(directories: list[Path], index: int, shape: str) -> list[Path]:
    """The conjecture and proved theorems of shape ``index`` in the first
    of ``directories`` that has a conjecture for it (none if none does)."""
    for directory in directories:
        conjecture = directory / f"conjecture_{index:02d}.json"
        if not conjecture.exists():
            continue
        if json.loads(conjecture.read_text())["shape"] != shape:
            raise ValueError(f"{conjecture} is not the shape {shape}.")
        found = [conjecture]
        for direction in lean.DIRECTIONS:
            proof = directory / f"prove_{index:02d}_{direction}.json"
            if (
                proof.exists()
                and json.loads(proof.read_text())["status"] == "proved"
            ):
                found.append(proof)
                found += sorted(
                    (directory / "proofs").glob(
                        f"{_name(index)}_{direction}_*.lean"
                    )
                )
        return found
    return []


def select_shapes(args: argparse.Namespace) -> None:
    """The shapes of the gap classes on ``args.kinds`` and what remains to
    do for each: ``conjecture`` (nothing proved), ``prove necessary``
    (sufficiency proved earlier) or ``reuse`` (both directions proved
    earlier). The earlier files of a shape are copied into ``args.out``."""
    shapes = json.loads((args.tables / "shapes.json").read_text())
    index = {entry["shape"]: i for i, entry in enumerate(shapes)}
    classes: dict[int, dict[str, int]] = {}
    for data in _candidates(args.candidates):
        if data["kind"] not in args.kinds:
            continue
        for record in data["classes"]:
            for shape in {m["shape"] for m in record["members"]}:
                counts = classes.setdefault(index[shape], {})
                counts[data["kind"]] = counts.get(data["kind"], 0) + 1
    args.out.mkdir(parents=True, exist_ok=True)
    selection = []
    for i in sorted(classes):
        shape = shapes[i]["shape"]
        earlier = _proved(args.proved, i, shape)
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
                "classes": classes[i],
                "status": status,
            }
        )
        print(f"{i:02d}", status, shape, classes[i], flush=True)
    (args.out / "selection.json").write_text(
        json.dumps(selection, indent=2) + "\n"
    )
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
        json.loads(args.evidence.read_text())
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
    (args.out / f"conjecture_{args.shape:02d}.json").write_text(
        json.dumps(out, indent=2) + "\n"
    )
    print(args.shape, status, out["falsification"], flush=True)


# --- Prove -----------------------------------------------------------------


def _name(index: int) -> str:
    return f"Shape{index:02d}"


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
        data = json.loads(args.resume.read_text())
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
        "from it." + _drafts(args.log)
    )


def _drafts(log: Path) -> str:
    """What the prompt says about the files of a stopped attempt."""
    folder = (log / "unfinished").resolve()
    if not folder.exists():
        return ""
    return (
        f" The folder `{folder}` holds drafts of a later attempt that was "
        "stopped before it finished. They were not checked and may be "
        "incomplete; use what helps."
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
        "`code/lean/IdTheory/SetVia.lean`) applies: parts of the roles "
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
            folder = f"code/lean/Proofs/SetShape{then['index']:02d}"
            file = f"{folder}/{direction.capitalize()}.lean"
            if (CODE.parent / file).exists():
                line += f", proved for sets in `{file}`"
        lines.append(line)
    return "\n".join(lines)


def prove(args: argparse.Namespace) -> None:
    data = json.loads(args.conjecture.read_text())
    if data["criterion"] is None:
        print("no criterion", flush=True)
        return
    if args.direction == "necessary" and data["status"] != "exact":
        print("necessity is attempted only for an exact criterion", flush=True)
        return
    name = _name(data["index"])
    term = lean.shape_from_json(data["term"])
    crit = data["criterion"]
    drops, cancel = data.get("drops"), data.get("cancel")
    via, joint = data.get("via", []), data.get("joint", [])
    args.log.mkdir(parents=True, exist_ok=True)
    spec = args.log / f"spec_{name}_{args.direction}.json"
    spec.write_text(
        json.dumps(
            {
                "name": name,
                "term": data["term"],
                "criterion": crit,
                "direction": args.direction,
                # The one import besides Mathlib that a proof may use.
                "imports": ["IdTheory.SetNecessity"]
                if drops is not None and args.direction == "necessary"
                else [],
                **({} if drops is None else {"drops": drops}),
                **({} if cancel is None else {"cancel": cancel}),
                **({"via": via} if via else {}),
                **({"joint": joint} if joint else {}),
            }
        )
    )
    # Calls of Claude and agy have PYTHONPATH set, and may run exactly this command.
    setup = (
        "" if is_claude() or is_agy() else f"cd {CODE} && PYTHONPATH=src:. "
    )
    check_command = (
        f"{setup}{sys.executable} -m discovery.loop.lean "
        f"{spec} <body-file> <scratch-dir-in-your-workdir>"
    )
    statement = lean.statement_of(term, args.direction)
    source = (
        "Formula.lean" if isinstance(term, lean.Nested) else "Criterion.lean"
    )
    keyword = lean.STATEMENTS[args.direction]
    if drops is not None:
        source, keyword = "SetFormula.lean", f"Set{keyword}"
        statement = f"Formula.{keyword}"
    text = (CODE / "lean" / "IdTheory" / source).read_text()
    at = text.index(f"def {keyword}")
    doc = text[text.rindex("/--", 0, at) : text.index(":=", at) + 2]
    history, start = _resume(args)
    resuming = args.resume is not None or args.start_body is not None
    attempts: list[dict[str, Any]] = []
    status = "open"
    result: lean.CheckResult | None = None
    for _ in range(args.rounds):
        prompt = render_prompt(
            _prove_prompt(drops, cancel, via, joint),
            direction=args.direction,
            single=f"code/lean/Proofs/{name}/{keyword.removeprefix('Set')}.lean",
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
            statement_file=f"code/lean/IdTheory/{source}",
            statement_doc="```lean\n" + doc + " ...\n```",
            conjecture=json.dumps(
                {
                    "criterion": data["rendered"],
                    "derivations": (data["answer"] or {}).get("derivations"),
                    "counterexamples": (data["answer"] or {}).get(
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
        prompt += environment_note()
        answer, call = ask(args.log, {"term": data["term"]}, "prove", prompt)
        attempt: dict[str, Any] = {"call": call}
        attempts.append(attempt)
        if answer is None:
            continue
        body = _body(args.log, call, answer)
        result = lean.check(
            name,
            term,
            crit,
            args.direction,
            body,
            args.log / f"check_{len(attempts):02d}",
            imports=answer["imports"],
            drops=drops,
            cancel=cancel,
            via=via,
            joint=joint,
        )
        attempt["result"] = result.to_json()
        attempt["notes"] = answer["notes"]
        (args.out / "proofs").mkdir(parents=True, exist_ok=True)
        (
            args.out
            / "proofs"
            / f"{name}_{args.direction}_{len(attempts):02d}.lean"
        ).write_text(
            lean.assemble(
                name,
                term,
                crit,
                args.direction,
                body,
                answer["imports"],
                drops,
                cancel,
                via,
                joint,
            )
        )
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
        "theorem": f"{lean.namespace(name)}.{args.direction}",
        "status": status,
        "axioms": None if result is None else result.axioms,
        "attempts": attempts,
    }
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / f"prove_{data['index']:02d}_{args.direction}.json").write_text(
        json.dumps(out, indent=2) + "\n"
    )
    print(name, args.direction, status, flush=True)


# --- Augment ---------------------------------------------------------------


def augment(args: argparse.Namespace) -> None:
    """Add every shape whose criterion is exact and proved both sufficient
    and necessary to the library directory ``args.library``."""
    args.library.mkdir(parents=True, exist_ok=True)
    for path in sorted(args.out.glob("conjecture_*.json")):
        data = json.loads(path.read_text())
        if data["criterion"] is None:
            continue
        theorems = {}
        for direction in lean.DIRECTIONS:
            proof = args.out / f"prove_{data['index']:02d}_{direction}.json"
            theorems[direction] = (
                json.loads(proof.read_text())["status"]
                if proof.exists()
                else "open"
            )
        if (
            any(status != "proved" for status in theorems.values())
            or data["falsification"]["false_positive"]
            or data["falsification"]["false_negative"]
        ):
            print(data["index"], "not added", theorems, flush=True)
            continue
        record = {
            "id": f"discovered_shape{data['index']:02d}",
            "name": data["shape"],
            "term": data["term"],
            "criterion": data["criterion"],
            "rendered": data["rendered"],
            "kind": data["status"],
            "theorems": theorems,
        }
        (args.library / f"{record['id']}.json").write_text(
            json.dumps(record, indent=2) + "\n"
        )
        print(data["index"], "added", theorems, flush=True)


def augment_sets(args: argparse.Namespace) -> None:
    """Write ``args.library``: the records of ``args.base``, with the set
    version of every formula of ``args.out`` (``exact_*.json``) that is
    proved both sufficient and necessary and whose proofs are stored under
    ``args.proofs``. A set version replaces the record with its id."""
    records = {
        path.name: json.loads(path.read_text())
        for path in sorted(args.base.glob("discovered_*.json"))
    }
    for path in sorted(args.out.glob("exact_*.json")):
        data = json.loads(path.read_text())
        number = f"{data['index']:02d}"
        theorems = {}
        for direction in lean.DIRECTIONS:
            proof = args.out / f"prove_{number}_{direction}.json"
            stored = (
                args.proofs
                / f"SetShape{number}"
                / f"{direction.capitalize()}.lean"
            )
            theorems[direction] = (
                json.loads(proof.read_text())["status"]
                if proof.exists() and stored.exists()
                else "open"
            )
        if any(status != "proved" for status in theorems.values()):
            print(data["index"], "not added", theorems, flush=True)
            continue
        name = f"discovered_shape{number}"
        records[f"{name}.json"] = {
            "id": name,
            "name": data["shape"],
            "term": data["term"],
            "sets": True,
            **{k: data[k] for k in CONDITION if k in data},
            "rendered": rendered(data),
            "kind": data["status"],
            "theorems": theorems,
        }
        print(data["index"], "added", theorems, flush=True)
    args.library.mkdir(parents=True, exist_ok=True)
    for file, record in records.items():
        (args.library / file).write_text(json.dumps(record, indent=2) + "\n")


def main() -> None:
    global SERVICE_TIER, TIMEOUT, MODEL, EFFORT
    parser = argparse.ArgumentParser(prog="discovery_loop")
    parser.add_argument(
        "--service-tier",
        default=None,
        help='Codex service tier, such as "priority" (fast mode)',
    )
    parser.add_argument(
        "--model",
        default=MODEL,
        help="model of Codex, Claude (claude-...) or agy (agy-...)",
    )
    parser.add_argument("--effort", default=EFFORT, help="reasoning effort")
    parser.add_argument(
        "--timeout",
        type=float,
        default=TIMEOUT,
        help="seconds allowed per call",
    )
    sub = parser.add_subparsers(dest="command", required=True)
    p = sub.add_parser("select")
    p.add_argument("--tables", type=Path, required=True)
    p.add_argument("--candidates", type=Path, required=True)
    p.add_argument("--kinds", nargs="+", required=True)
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
    p.add_argument("--proofs", type=Path, default=Path("lean/Proofs"))
    p.add_argument("--library", type=Path, required=True)
    args = parser.parse_args()
    SERVICE_TIER, TIMEOUT = args.service_tier, args.timeout
    MODEL, EFFORT = args.model, args.effort
    {
        "select": select_shapes,
        "conjecture": conjecture,
        "prove": prove,
        "augment": augment,
        "augment-sets": augment_sets,
    }[args.command](args)


if __name__ == "__main__":
    main()
