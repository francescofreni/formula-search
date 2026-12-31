"""Fallback: ask a language model for the derivation, and let Lean judge it.

The deterministic search covers derivations whose rules of probability
follow the shape of the formula. For any other formula a model writes the
tactic proof of ``derives_formula``. The statement, the definitions, and the
final theorem are fixed by :mod:`formula_search.lean.emit`; the model
supplies only the tactic block, which may not declare anything. Whatever it
writes is accepted only if Lean checks the whole file, so a wrong proof is
rejected, never trusted. Lean's errors are returned to the model for a
bounded number of further attempts.
"""

from __future__ import annotations

import re
import textwrap
from dataclasses import dataclass

from ..agentic.model import Model
from .checker import Check, LeanProject, check
from .emit import STATEMENT, Problem, definitions, footer, header

# A tactic block needs none of these; each could add an assumption, a
# declaration, or a change of syntax, run code, or print a message.
FORBIDDEN = re.compile(
    r"#|\b(?:sorry|admit|axiom|native_decide|native|unsafe|implemented_by"
    r"|extern|run_tac|by_elab|trace|dbg_trace|Lean|Elab|Meta|IO|sorryAx"
    r"|opaque|macro|macro_rules|syntax|notation|infix|infixl|infixr|prefix"
    r"|postfix|elab|instance|attribute|set_option|namespace|section|end"
    r"|theorem|lemma|def|abbrev|example|open|universe|variable|import"
    r"|local|run_cmd|initialize|deriving)\b"
)
_COMMENTS = re.compile(r"/-.*?-/|--[^\n]*", re.DOTALL)
_FENCED = re.compile(r"```(?:lean4?)?\n(.*?)```", re.DOTALL)

RULES = """\
`Derives G U e₁ e₂` says that `e₁` rewrites to `e₂`. Its steps, all in namespace `Derives`:

- equality: `refl e`, `h.symm`, `h₁.trans h₂`, and congruence `mul h₁ h₂`, `div h₁ h₂`,
  `sum S h`; `of_eq (h : e₁ = e₂)`.
- `rule1 X Y Z W hY hW hO h : Derives G U (.prob Y (Z ∪ W) X) (.prob Y Z X)`, with
  `h : SetSound.DSeparatedSet (cutIn G X) (X ∪ Z) Y W`.
- `rule2 X Y Z W hYZ hXWZ hYXW hO h : Derives G U (.prob Y (Z ∪ W) X) (.prob Y W (X ∪ Z))`,
  with `h : SetSound.DSeparatedSet (cutOut (cutIn G X) Z) (X ∪ W) Y Z`.
- `CausalLean.rule3c X Y Z W hYZ hXWZ hYXW hO h :
  Derives G U (.prob Y W (X ∪ Z)) (.prob Y W X)`; use it instead of `Derives.rule3`.
- `marg Y Z X W h : Derives G U (.prob Y Z X) (.sum W (.prob (Y ∪ W) Z X))`.
- `chain Y W Z X : Derives G U (.prob (Y ∪ W) Z X) (.mul (.prob Y (W ∪ Z) X) (.prob W Z X))`.
- `mul_comm a b`, `mul_assoc a b c`, `one_mul a`, `mul_one a`, `sum_empty e`.
- `div_self e he : Derives G U (.div e e) .one` and
  `mul_div_cancel a b hb : Derives G U (.div (.mul a b) b) a`, for a divisor that is
  `Expr.Positive U`.
- `sum_mul S a e h : Derives G U (.sum S (.mul a e)) (.mul a (.sum S e))`, with
  `h : Disjoint S a.free`.
- `sum_union S T e h : Derives G U (.sum (S ∪ T) e) (.sum S (.sum T e))` and
  `sum_comm S T e h : Derives G U (.sum S (.sum T e)) (.sum T (.sum S e))`.

Helpers in namespace `CausalLean`:

- `cast h (ha : a' = a) (hb : b = b') : Derives G U a' b'` restates `h : Derives G U a b`;
  close `ha` and `hb` by `(by decide)`. Use it whenever sets differ only in how they are
  written, such as `{1} ∪ {0}` and `{0, 1}`.
- `derives_of_perm (by decide) : Derives G U e₁ e₂` for two products with the same factors.
- `conditioning A C B X hO :
  Derives G U (.prob A (C ∪ B) X) (.div (.prob (A ∪ C) B X) (.prob C B X))`.
- `average T C g hT hTC hO : Derives G U g (.sum T (.mul g (.prob T C ∅)))`, with
  `hT : Disjoint T g.free`.
- `sum_prob_one S C X hS hO : Derives G U (.sum S (.prob S C X)) .one`.

Every side condition (disjointness, `⊆ Uᶜ`, d-separation) is closed by `(by decide)`.
In a graph of nine or more vertices write `(by decide +kernel)` instead, which is faster.
An expression `sum S e` rebinds the variables of `S` inside `e`.
"""

EXAMPLE = """\
For the graph `Z -> X; Z -> Y; X -> Y`, numbered `0 = Z, 1 = X, 2 = Y`, with
`query := (.prob {2} ∅ {1})` and `formula := (.sum {0} (.mul (.prob {2} {0, 1} ∅)
(.prob {0} ∅ ∅)))`, a proof is:

```lean
have h0 : Derives G U (.prob {2} ∅ {1}) (.sum {0} (.prob {0, 2} ∅ {1})) := CausalLean.cast (Derives.marg (G := G) (U := U) {2} ∅ {1} {0} (by decide)) (by decide) (by decide)
have h1 : Derives G U (.prob {2} {0} {1}) (.prob {2} {0, 1} ∅) := CausalLean.cast ((Derives.rule2 (G := G) (U := U) ∅ {2} {1} {0} (by decide) (by decide) (by decide) (by decide) (by decide)).symm) (by decide) (by decide)
have h2 : Derives G U (.prob {0} ∅ {1}) (.prob {0} ∅ ∅) := CausalLean.cast (CausalLean.rule3c (G := G) (U := U) ∅ {0} {1} ∅ (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide)
have h3 : Derives G U (.prob {0, 2} ∅ {1}) (.mul (.prob {2} {0} {1}) (.prob {0} ∅ {1})) := CausalLean.cast (Derives.chain (G := G) (U := U) {2} {0} ∅ {1}) (by decide) (by decide)
exact h0.trans (Derives.sum {0} (h3.trans (Derives.mul h1 h2)))
```
"""


@dataclass(frozen=True)
class Attempt:
    """One proof written by the model, and Lean's verdict on it.

    :param proof: The tactic block, or the raw response if it was refused.
    :param source: The Lean file checked, or ``None`` if the block was
        refused before reaching Lean.
    :param check: Lean's verdict, or the reason for the refusal.
    """

    proof: str
    source: str | None
    check: Check


def prompt(problem: Problem, attempts: tuple[Attempt, ...] = ()) -> str:
    """Return the request for a proof, with the failed attempts so far."""
    request = f"""\
You are writing a Lean 4 proof over the PearlDoCalculus library. Prove that a causal \
query rewrites to an identifying formula by the rules of do-calculus and of probability.

{RULES}
{EXAMPLE}
The problem:

```lean{definitions(problem)}{STATEMENT}
```

The formula is known to pass numerical checks in this graph, so a derivation should \
exist. Find the steps a causal-inference textbook would use (marginalize, apply the \
chain rule, then exchange or delete interventions with Rules 2 and 3, and drop \
conditioning variables with Rule 1), then write them as `have` steps with explicit \
statements, as in the example.

Reply with one ```lean block holding only the tactic proof that follows `:= by`. \
Do not restate the theorem, and do not declare anything. `sorry` is not accepted.
"""
    for number, attempt in enumerate(attempts, start=1):
        request += (
            f"\nAttempt {number} failed.\n\n```lean\n{attempt.proof}\n```\n\n"
            f"Lean reported:\n\n{_shorten(attempt.check.output)}\n"
        )
    if attempts:
        request += "\nWrite a corrected proof.\n"
    return request


def extract(response: str) -> str:
    """Return the tactic block of a response, without indentation."""
    blocks = _FENCED.findall(response)
    block = blocks[-1] if blocks else response
    block = re.sub(r"^\s*:=\s*by\s*\n", "", block)
    return textwrap.dedent(block.strip("\n"))


def assemble(problem: Problem, proof: str) -> str:
    """Return the Lean file that proves ``derives_formula`` by ``proof``."""
    body = textwrap.indent(proof.rstrip(), "  ")
    return f"{header(problem)}{STATEMENT}\n{body}\n{footer(problem)}"


def prove_with_model(
    problem: Problem,
    model: Model,
    project: LeanProject,
    *,
    attempts: int = 3,
) -> tuple[Attempt, ...]:
    """Ask ``model`` for a proof until Lean accepts one.

    :param attempts: The largest number of proofs to request.
    :returns: Every attempt made; the last is accepted if any is.
    """
    made: tuple[Attempt, ...] = ()
    for _ in range(attempts):
        proof = extract(model.complete(prompt(problem, made)))
        forbidden = FORBIDDEN.search(_COMMENTS.sub("", proof))
        if not proof.strip() or forbidden:
            reason = (
                f"The proof may not contain `{forbidden[0]}`."
                if forbidden
                else "The reply has no proof."
            )
            made += (Attempt(proof, None, Check(False, reason)),)
            continue
        source = assemble(problem, proof)
        made += (Attempt(proof, source, check(source, project)),)
        if made[-1].check.accepted:
            break
    return made


def _shorten(output: str, limit: int = 4000) -> str:
    return output if len(output) <= limit else output[:limit] + "\n[...]"
