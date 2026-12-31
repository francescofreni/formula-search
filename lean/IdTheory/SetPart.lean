import IdTheory.SetJoint

/-!
# Removal rules about parts of roles

A variable can also leave a role because of independences that hold for
*some* part of a role, for example when it is averaged out through a part
of another one. `GraphCond.somePart` and `GraphCond.someEmptied` state such
a rule, and `GraphCond.PrunedBy` is `GraphCond.Pruned` for rules that are
graph conditions instead of criteria.
-/

open Finset

namespace IdTheory

variable {k : ℕ}

/-- Some part `S` of role `i` satisfies `W`, whose last role is `S`. -/
def GraphCond.somePart (i : Fin k) (W : Crit (k + 1 + 2)) :
    GraphCond (k + 2) :=
  fun _ G R => ∃ S ⊆ R i.succ.succ, W.HoldsSets G (isolateSet R i S)

/-- Some part `S` of role `i` satisfies `W`, whose last role is `S`, and
then the variables of role `r` can leave one at a time by `O` until none is
left. -/
def GraphCond.someEmptied (i : Fin k) (W : Crit (k + 1 + 2))
    (r : Fin (k + 1)) (O : Crit (k + 1 + 2 + 1)) : GraphCond (k + 2) :=
  fun n G R => ∃ S ⊆ R i.succ.succ,
    W.HoldsSets G (isolateSet R i S) ∧ Emptied O r n G (isolateSet R i S)

/-- The condition `c` holds after removing variables from the summed roles
one at a time by the rules `drop`, each a condition on the remaining sets
and, as the last role, the variable. -/
inductive GraphCond.PrunedBy (c : GraphCond (k + 2))
    (drop : Fin k → GraphCond (k + 1 + 2)) (n : ℕ) (G : Graph (Fin n)) :
    (Fin (k + 2) → Finset (Fin n)) → Prop
  | base (R : Fin (k + 2) → Finset (Fin n)) :
      c n G R → GraphCond.PrunedBy c drop n G R
  | step (R : Fin (k + 2) → Finset (Fin n)) (i : Fin k) (v : Fin n) :
      v ∈ R i.succ.succ → drop i n G (isolateRole R i v) →
      GraphCond.PrunedBy c drop n G (remove R i v) →
      GraphCond.PrunedBy c drop n G R

/-- With criteria as rules this is `GraphCond.Pruned`. -/
theorem GraphCond.prunedBy_sets {n : ℕ} (c : GraphCond (k + 2))
    (drop : Fin k → Crit (k + 2 + 1)) (G : Graph (Fin n))
    (R : Fin (k + 2) → Finset (Fin n)) :
    GraphCond.PrunedBy c (fun i => (drop i).sets) n G R ↔
      GraphCond.Pruned c drop n G R := by
  constructor
  · intro h
    induction h with
    | base R h => exact .base R h
    | step R i v hv hd _ ih => exact .step R i v hv hd ih
  · intro h
    induction h with
    | base R h => exact .base R h
    | step R i v hv hd _ ih => exact .step R i v hv hd ih

end IdTheory
