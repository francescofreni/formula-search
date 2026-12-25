import IdTheory.SetVia

/-!
# Parts of the summed roles that leave together

Some variables can leave a formula only as a group, because their factors
simplify only after a rearrangement. `Emptied` states that the variables of
one role can be removed one at a time, down to the empty set.
`GraphCond.viaEmptied` is a step to a simpler formula under this condition,
and `GraphCond.PrunedJoint` is `GraphCond.Pruned` with one more way to
remove variables: a part `S` of one summed role and a part `S'` of another
leave together, any number of times.
-/

open Finset

namespace IdTheory

/-- The variables of the summed role `i` can be removed one at a time, down
to the empty set. A variable leaves when `O` holds, a criterion about the
remaining sets and, as its last role, the variable. -/
inductive Emptied {k : ℕ} (O : Crit (k + 2 + 1)) (i : Fin k) (n : ℕ)
    (G : Graph (Fin n)) : (Fin (k + 2) → Finset (Fin n)) → Prop
  | done (R : Fin (k + 2) → Finset (Fin n)) :
      R i.succ.succ = ∅ → Emptied O i n G R
  | step (R : Fin (k + 2) → Finset (Fin n)) (v : Fin n) :
      v ∈ R i.succ.succ → O.HoldsSets G (isolateRole R i v) →
      Emptied O i n G (remove R i v) → Emptied O i n G R

/-- `GraphCond.viaWhole` for a binding whose role `i` can be emptied. -/
def GraphCond.viaEmptied {k l : ℕ} (i : Fin k) (O : Crit (k + 2 + 1))
    (W : Crit (k + 2)) (U : Fin (l + 2) → List (Fin (k + 2)))
    (c : GraphCond (l + 2)) : GraphCond (k + 2) :=
  fun n G R =>
    W.HoldsSets G R ∧ Emptied O i n G R ∧ c n G (regroup U R)

/-- `R` with a part `S` of role `i` and a part `S'` of role `j` as the two
last roles, and without them in the roles `i` and `j`. -/
def isolateTwo {ι : Type*} [DecidableEq ι] {k : ℕ}
    (R : Fin (k + 2) → Finset ι) (i j : Fin k) (S S' : Finset ι) :
    Fin (k + 1 + 1 + 2) → Finset ι :=
  isolateSet (isolateSet R i S) j.castSucc S'

/-- The condition `c` holds after removing variables from the summed roles:
one at a time by the rules `drop`, or a part `S` of role `i` and a part `S'`
of role `j` together. These two parts, as the two last roles, have to satisfy
`W`, and the role `r` of the binding with them has to be emptied by `O`. -/
inductive GraphCond.PrunedJoint {k : ℕ} (c : GraphCond (k + 2))
    (drop : Fin k → Crit (k + 2 + 1)) (i j : Fin k)
    (W : Crit (k + 1 + 1 + 2)) (r : Fin (k + 1 + 1))
    (O : Crit (k + 1 + 1 + 2 + 1)) (n : ℕ) (G : Graph (Fin n)) :
    (Fin (k + 2) → Finset (Fin n)) → Prop
  | base (R : Fin (k + 2) → Finset (Fin n)) :
      c n G R → GraphCond.PrunedJoint c drop i j W r O n G R
  | step (R : Fin (k + 2) → Finset (Fin n)) (l : Fin k) (v : Fin n) :
      v ∈ R l.succ.succ → (drop l).HoldsSets G (isolateRole R l v) →
      GraphCond.PrunedJoint c drop i j W r O n G (remove R l v) →
      GraphCond.PrunedJoint c drop i j W r O n G R
  | joint (R : Fin (k + 2) → Finset (Fin n)) (S S' : Finset (Fin n)) :
      S ⊆ R i.succ.succ → S' ⊆ isolateSet R i S j.castSucc.succ.succ →
      W.HoldsSets G (isolateTwo R i j S S') →
      Emptied O r n G (isolateTwo R i j S S') →
      GraphCond.PrunedJoint c drop i j W r O n G
        (fun l => isolateTwo R i j S S' l.castSucc.castSucc) →
      GraphCond.PrunedJoint c drop i j W r O n G R

/-- Without the joint removal this is `GraphCond.Pruned`. -/
theorem GraphCond.Pruned.joint {k n : ℕ} {c : GraphCond (k + 2)}
    {drop : Fin k → Crit (k + 2 + 1)} {i j : Fin k}
    {W : Crit (k + 1 + 1 + 2)} {r : Fin (k + 1 + 1)}
    {O : Crit (k + 1 + 1 + 2 + 1)} {G : Graph (Fin n)}
    {R : Fin (k + 2) → Finset (Fin n)}
    (h : GraphCond.Pruned c drop n G R) :
    GraphCond.PrunedJoint c drop i j W r O n G R := by
  induction h with
  | base R h => exact .base R h
  | step R l v hv hd _ ih => exact .step R l v hv hd ih

end IdTheory
