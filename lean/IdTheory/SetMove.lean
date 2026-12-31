import IdTheory.SetJoint

/-!
# Variables that change their role

A formula can keep its value when a variable of one summed role is moved to
another one, for example from a set that is drawn given the treatment to a
set that is drawn independently of it. `GraphCond.PrunedMoves` is
`GraphCond.Pruned` with such moves, in any order with the removals and any
number of times.
-/

open Finset

namespace IdTheory

variable {k : ℕ}

/-- A change of a binding that a graph may allow: the binding before it and
the binding after it. -/
def GraphMove (k : ℕ) : Type :=
  (n : ℕ) → Graph (Fin n) → (Fin (k + 2) → Finset (Fin n)) →
    (Fin (k + 2) → Finset (Fin n)) → Prop

/-- A variable of role `i` becomes a further role that satisfies `W`, and
the new roles are the unions `U`. -/
def GraphMove.one (i : Fin k) (W : Crit (k + 2 + 1))
    (U : Fin (k + 2) → List (Fin (k + 2 + 1))) : GraphMove k :=
  fun _ G R R' => ∃ v ∈ R i.succ.succ,
    W.HoldsSets G (isolateRole R i v) ∧ R' = regroup U (isolateRole R i v)

/-- The same for a non-empty part `S` of role `i`. Moreover, for each pair
`(r, O)` in `E`, the variables of role `r` can be removed one at a time by
`O`, down to the empty set. -/
def GraphMove.part (i : Fin k) (W : Crit (k + 1 + 2))
    (E : List (Fin (k + 1) × Crit (k + 1 + 2 + 1)))
    (U : Fin (k + 2) → List (Fin (k + 1 + 2))) : GraphMove k :=
  fun n G R R' => ∃ S ⊆ R i.succ.succ, S.Nonempty ∧
    W.HoldsSets G (isolateSet R i S) ∧
    (∀ e ∈ E, Emptied e.2 e.1 n G (isolateSet R i S)) ∧
    R' = regroup U (isolateSet R i S)

/-- The condition `c` holds after changes of the summed roles, in any order:
a variable leaves role `i` by the rule `drop i`, or one of the `moves`
applies. -/
inductive GraphCond.PrunedMoves (c : GraphCond (k + 2))
    (drop : Fin k → Crit (k + 2 + 1)) (moves : List (GraphMove k)) (n : ℕ)
    (G : Graph (Fin n)) : (Fin (k + 2) → Finset (Fin n)) → Prop
  | base (R : Fin (k + 2) → Finset (Fin n)) :
      c n G R → GraphCond.PrunedMoves c drop moves n G R
  | step (R : Fin (k + 2) → Finset (Fin n)) (i : Fin k) (v : Fin n) :
      v ∈ R i.succ.succ → (drop i).HoldsSets G (isolateRole R i v) →
      GraphCond.PrunedMoves c drop moves n G (remove R i v) →
      GraphCond.PrunedMoves c drop moves n G R
  | move (R R' : Fin (k + 2) → Finset (Fin n)) (m : GraphMove k) :
      m ∈ moves → m n G R R' →
      GraphCond.PrunedMoves c drop moves n G R' →
      GraphCond.PrunedMoves c drop moves n G R

/-- Without moves this is `GraphCond.Pruned`. -/
theorem GraphCond.prunedMoves_nil {n : ℕ} (c : GraphCond (k + 2))
    (drop : Fin k → Crit (k + 2 + 1)) (G : Graph (Fin n))
    (R : Fin (k + 2) → Finset (Fin n)) :
    GraphCond.PrunedMoves c drop [] n G R ↔ GraphCond.Pruned c drop n G R := by
  constructor
  · intro h
    induction h with
    | base R h => exact .base R h
    | step R i v hv hd _ ih => exact .step R i v hv hd ih
    | move R R' m hm _ _ _ => cases hm
  · intro h
    induction h with
    | base R h => exact .base R h
    | step R i v hv hd _ ih => exact .step R i v hv hd ih

end IdTheory
