import IdTheory.SetPart

/-!
# Parts that leave together, with a condition about some part of a role

`GraphCond.PrunedJointBy` is `GraphCond.PrunedJoint` with a graph condition
instead of a criterion for the two parts that leave together, so that this
condition can hold for *some* part of a role (`GraphCond.somePart`).
-/

open Finset

namespace IdTheory

variable {k : ℕ}

/-- The condition `c` holds after removing variables from the summed roles:
one at a time by the rules `drop`, or a part `S` of role `i` and a part `S'`
of role `j` together. The binding with these two parts, as the two last
roles, has to satisfy `W`, and its role `r` has to be emptied by `O`. -/
inductive GraphCond.PrunedJointBy (c : GraphCond (k + 2))
    (drop : Fin k → Crit (k + 2 + 1)) (i j : Fin k)
    (W : GraphCond (k + 1 + 1 + 2)) (r : Fin (k + 1 + 1))
    (O : Crit (k + 1 + 1 + 2 + 1)) (n : ℕ) (G : Graph (Fin n)) :
    (Fin (k + 2) → Finset (Fin n)) → Prop
  | base (R : Fin (k + 2) → Finset (Fin n)) :
      c n G R → GraphCond.PrunedJointBy c drop i j W r O n G R
  | step (R : Fin (k + 2) → Finset (Fin n)) (l : Fin k) (v : Fin n) :
      v ∈ R l.succ.succ → (drop l).HoldsSets G (isolateRole R l v) →
      GraphCond.PrunedJointBy c drop i j W r O n G (remove R l v) →
      GraphCond.PrunedJointBy c drop i j W r O n G R
  | joint (R : Fin (k + 2) → Finset (Fin n)) (S S' : Finset (Fin n)) :
      S ⊆ R i.succ.succ → S' ⊆ isolateSet R i S j.castSucc.succ.succ →
      W n G (isolateTwo R i j S S') →
      Emptied O r n G (isolateTwo R i j S S') →
      GraphCond.PrunedJointBy c drop i j W r O n G
        (fun l => isolateTwo R i j S S' l.castSucc.castSucc) →
      GraphCond.PrunedJointBy c drop i j W r O n G R

/-- With a criterion for the two parts this is `GraphCond.PrunedJoint`. -/
theorem GraphCond.prunedJointBy_sets {n : ℕ} (c : GraphCond (k + 2))
    (drop : Fin k → Crit (k + 2 + 1)) (i j : Fin k)
    (W : Crit (k + 1 + 1 + 2)) (r : Fin (k + 1 + 1))
    (O : Crit (k + 1 + 1 + 2 + 1)) (G : Graph (Fin n))
    (R : Fin (k + 2) → Finset (Fin n)) :
    GraphCond.PrunedJointBy c drop i j W.sets r O n G R ↔
      GraphCond.PrunedJoint c drop i j W r O n G R := by
  constructor
  · intro h
    induction h with
    | base R h => exact .base R h
    | step R l v hv hd _ ih => exact .step R l v hv hd ih
    | joint R S S' hS hS' hW hO _ ih => exact .joint R S S' hS hS' hW hO ih
  · intro h
    induction h with
    | base R h => exact .base R h
    | step R l v hv hd _ ih => exact .step R l v hv hd ih
    | joint R S S' hS hS' hW hO _ ih => exact .joint R S S' hS hS' hW hO ih

end IdTheory
