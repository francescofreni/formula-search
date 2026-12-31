import IdTheory.SetFormula

/-!
# Graph conditions with a cancelling factor

In a ratio, the treatment factor cancels when the outcome factor does not
depend on the variables that the two share. A part `S` of one summed role
is shared. What the outcome factor averages over the rest of that role,
given `S`, is simplified one variable at a time, without changing the other
factors. When no shared variable is left, the ratio is a simpler formula
with its own condition.

`Cancels` describes the simplification, `GraphCond.cancel` the whole case,
and `GraphCond.Pruned` removes variables from the whole formula one at a
time, as `Crit.Pruned` does, until any graph condition holds.
-/

open Finset

namespace IdTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `R` without the set `S` in the summed role `i`, and `S` as one more
role after the others. -/
def isolateSet {k : ℕ} (R : Fin (k + 2) → Finset ι) (i : Fin k)
    (S : Finset ι) : Fin (k + 1 + 2) → Finset ι :=
  Fin.snoc (α := fun _ => Finset ι)
    (Function.update R i.succ.succ (R i.succ.succ \ S)) S

/-- One of two conditions holds. -/
def GraphCond.or {k : ℕ} (c d : GraphCond k) : GraphCond k :=
  fun n G R => c n G R ∨ d n G R

/-- The outcome factor loses its shared variables, the last role of the
binding. The flag says whether it still depends on the treatment. A
variable of the `i`-th role after the treatment and the outcome leaves when
`D₁ i` (with the treatment) or `D₂ i` (without) holds, a criterion about
the remaining sets and, as its last role, the variable. The treatment
leaves when `L` holds. With no shared variable left, the condition `E₁`
(with the treatment) or `E₂` (without) has to hold. -/
inductive Cancels {k : ℕ} (L : Crit (k + 1 + 2))
    (D₁ D₂ : Fin (k + 1) → Crit (k + 1 + 2 + 1)) (E₁ E₂ : GraphCond (k + 2))
    (n : ℕ) (G : Graph (Fin n)) :
    Bool → (Fin (k + 1 + 2) → Finset (Fin n)) → Prop
  | done (b : Bool) (R : Fin (k + 1 + 2) → Finset (Fin n)) :
      R (Fin.last (k + 2)) = ∅ →
      (bif b then E₁ else E₂) n G (fun i => R i.castSucc) →
      Cancels L D₁ D₂ E₁ E₂ n G b R
  | treatment (R : Fin (k + 1 + 2) → Finset (Fin n)) :
      L.HoldsSets G R → Cancels L D₁ D₂ E₁ E₂ n G false R →
      Cancels L D₁ D₂ E₁ E₂ n G true R
  | step (b : Bool) (R : Fin (k + 1 + 2) → Finset (Fin n)) (i : Fin (k + 1))
      (v : Fin n) :
      v ∈ R i.succ.succ →
      ((bif b then D₁ else D₂) i).HoldsSets G (isolateRole R i v) →
      Cancels L D₁ D₂ E₁ E₂ n G b (remove R i v) →
      Cancels L D₁ D₂ E₁ E₂ n G b R

/-- Some part `S` of role `i` satisfies `W`, whose last role is `S`, and
the outcome factor loses the variables of `S`. -/
def GraphCond.cancel {k : ℕ} (i : Fin k) (W : Crit (k + 1 + 2))
    (L : Crit (k + 1 + 2)) (D₁ D₂ : Fin (k + 1) → Crit (k + 1 + 2 + 1))
    (E₁ E₂ : GraphCond (k + 2)) : GraphCond (k + 2) :=
  fun n G R => ∃ S ⊆ R i.succ.succ,
    W.HoldsSets G (isolateSet R i S) ∧
      Cancels L D₁ D₂ E₁ E₂ n G true (isolateSet R i S)

/-- The condition `c` holds after removing variables from the summed roles
one at a time by the rules `drop`. -/
inductive GraphCond.Pruned {k : ℕ} (c : GraphCond (k + 2))
    (drop : Fin k → Crit (k + 2 + 1)) (n : ℕ) (G : Graph (Fin n)) :
    (Fin (k + 2) → Finset (Fin n)) → Prop
  | base (R : Fin (k + 2) → Finset (Fin n)) :
      c n G R → GraphCond.Pruned c drop n G R
  | step (R : Fin (k + 2) → Finset (Fin n)) (i : Fin k) (v : Fin n) :
      v ∈ R i.succ.succ → (drop i).HoldsSets G (isolateRole R i v) →
      GraphCond.Pruned c drop n G (remove R i v) → GraphCond.Pruned c drop n G R

/-- For the condition of a criterion this is `Crit.pruned`. -/
theorem GraphCond.pruned_sets {k n : ℕ} (c : Crit (k + 2))
    (drop : Fin k → Crit (k + 2 + 1)) (G : Graph (Fin n))
    (R : Fin (k + 2) → Finset (Fin n)) :
    GraphCond.Pruned c.sets drop n G R ↔ c.pruned drop n G R := by
  constructor
  · intro h
    induction h with
    | base R h => exact Crit.Pruned.base R h
    | step R i v hv hd _ ih => exact Crit.Pruned.step R i v hv hd ih
  · intro h
    induction h with
    | base R h => exact GraphCond.Pruned.base R h
    | step R i v hv hd _ ih => exact GraphCond.Pruned.step R i v hv hd ih

/-- Sufficiency with removals contains sufficiency of the condition. -/
theorem Formula.SetSufficient.of_cond_pruned {k : ℕ}
    {F : Formula (Fin (k + 2))} {c : GraphCond (k + 2)}
    {drop : Fin k → Crit (k + 2 + 1)}
    (h : Formula.SetSufficient F (GraphCond.Pruned c drop)) :
    Formula.SetSufficient F c :=
  fun hdo n G hG R t y hR hc =>
    h hdo n G hG R t y hR (GraphCond.Pruned.base R hc)

end IdTheory
