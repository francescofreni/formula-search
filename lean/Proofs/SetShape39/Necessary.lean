import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetPart
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape39

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(y | a, b, t) (sum_{t} P(b | t) P(t | a))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 1 {0, 2, 3}) (.sum {0} (.mul (.prob 3 {0}) (.prob 0 {2}))))))

/-- The criterion: false. -/
def C : Crit 4 := .ff

/-- When a variable `C` may be removed, from A: ((({B} ⊥ {C} | {T, A} in G) ∧ ({T} ⊥ {C} | {A} in G)) ∨ (({B} ⊥ {C} | {T, A} in G) ∧ ({T, Y, B} ⊥ {C} | {A} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T, B} ⊥ {C} | {A} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))); from B: (({Y} ⊥ {C} | {T, A, B} in G) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [0] [4] [2])) (.or (.and (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [0, 1, 3] [4] [2])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0, 3] [4] [2])) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))), (.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3])))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): ({T} ⊥ {A} | {} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [0] [2] [])

/-- Its criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({Y} ⊥ {T} | {A} in G[under T])) ∨ (({Y} ⊥ {A} | {T, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T])) ∨ (({A} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {A, B} in G[under T]))). -/
def C_1 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [1] [0] [2]))) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [3]))) (.and (.dsep ⟨[], []⟩ [2] [3] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3])))))))

/-- Its removals: (({T, B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_1_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: (¬(T ∈ An(Y) in G) ∧ ¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_1_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_1_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the effect: P(y | a, b, do(t)) averaged: ({T} ⊥ {Y} | {A, B} in G[under T]). -/
def W_1_2 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_1_2 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: ((({C} ⊥ {B} | {A} in G[bar T]) ∧ (¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])); ((({C} ⊥ {A} | {B} in G[bar T]) ∧ (¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])). -/
def D_1_2 : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[0], []⟩ [4] [3] [2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3])), (.or (.and (.dsep ⟨[0], []⟩ [4] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_1.sets
    (GraphCond.or (GraphCond.viaWhole W_1_1 ![[0], [1], [2], [3]] (C_1_1.pruned D_1_1))
    (GraphCond.viaWhole W_1_2 ![[0], [1], [2], [3]] (C_1_2.pruned D_1_2)))) D_1

/-- A step to P(y | do(a), t, c, b) averaged with the weights of the formula: ({Y} ⊥ {A} | {B, C, T} in G[under A]). -/
def W_2 : Crit 5 := (.dsep ⟨[], [2]⟩ [1] [2] [3, 4, 0])

/-- Its criterion: ((¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G) ∧ ¬(C ∈ An(C) in G)) ∧ ({T} ⊥ {Y} | {} in G[under T])). -/
def C_2 : Crit 5 := (.and (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.not (.anc ⟨[], []⟩ 3 3)) (.not (.anc ⟨[], []⟩ 4 4)))) (.dsep ⟨[], [0]⟩ [0] [1] []))

/-- Its removals: (({Y} ⊥ {D} | {T, A, B, C} in G[bar A]) ∨ ((¬(D ∈ An(B) in G) ∧ ¬(D ∈ An(C) in G) ∧ ¬(D ∈ An(T) in G)) ∧ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,D]))); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A]) ∨ (({D} ⊥ {A} | {B, T} in G[under A]) ∧ (¬(C ∈ An(C) in G) ∨ (({T} ⊥ {C} | {} in G) ∧ ({D} ⊥ {C} | {T, A, B} in G[bar A]))))); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A]) ∨ (for some part E of A: (({D} ⊥ {T} | {C} in G) ∧ ¬(E ∈ An(C) in G) ∧ ({D} ⊥ {A, E} | {C} in G[bar E]) ∧ ({D} ⊥ {B, T} | {A, E, C} in G[bar A,E])))). -/
def D_2 : Fin 3 → GraphCond 6 := ![(GraphCond.or (Crit.sets ((.dsep ⟨[2], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (Crit.sets ((.and (.and (.not (.anc ⟨[], []⟩ 5 3)) (.and (.not (.anc ⟨[], []⟩ 5 4)) (.not (.anc ⟨[], []⟩ 5 0)))) (.dsep ⟨[2, 5], []⟩ [1] [5] [0, 2, 3, 4])) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (Crit.sets ((.and (.dsep ⟨[], [2]⟩ [5] [2] [3, 0]) (.or (.not (.anc ⟨[], []⟩ 4 4)) (.and (.dsep ⟨[], []⟩ [0] [4] []) (.dsep ⟨[2], []⟩ [5] [4] [0, 2, 3])))) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (GraphCond.somePart 0 (.and (.dsep ⟨[], []⟩ [5] [0] [4]) (.and (.not (.anc ⟨[], []⟩ 6 4)) (.and (.dsep ⟨[6], []⟩ [5] [2, 6] [4]) (.dsep ⟨[2, 6], []⟩ [5] [3, 0] [2, 6, 4]))))))]

/-- A step to P(y | do(a, t), c, b) averaged with the weights of the formula: ({Y} ⊥ {A, T} | {B, C} in G[under A,T]). -/
def W_3 : Crit 5 := (.dsep ⟨[], [2, 0]⟩ [1] [2, 0] [3, 4])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G) ∧ ¬(C ∈ An(C) in G)). -/
def C_3 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.not (.anc ⟨[], []⟩ 3 3)) (.not (.anc ⟨[], []⟩ 4 4))))

/-- Its removals: (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ ((¬(D ∈ An(B) in G) ∧ ¬(D ∈ An(C) in G)) ∧ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T,D]))); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (({D} ⊥ {A, T} | {B} in G[under A,T]) ∧ (¬(C ∈ An(C) in G) ∨ (({T} ⊥ {C} | {} in G) ∧ ({D} ⊥ {C} | {T, A, B} in G[bar A,T]))))); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (for some part E of A: (({D} ⊥ {T} | {C} in G) ∧ ¬(E ∈ An(C) in G) ∧ ({D} ⊥ {A, E} | {C} in G[bar E]) ∧ ({D} ⊥ {B, T} | {A, E, C} in G[bar A,T,E])))). -/
def D_3 : Fin 3 → GraphCond 6 := ![(GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (Crit.sets ((.and (.and (.not (.anc ⟨[], []⟩ 5 3)) (.not (.anc ⟨[], []⟩ 5 4))) (.dsep ⟨[2, 0, 5], []⟩ [1] [5] [0, 2, 3, 4])) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (Crit.sets ((.and (.dsep ⟨[], [2, 0]⟩ [5] [2, 0] [3]) (.or (.not (.anc ⟨[], []⟩ 4 4)) (.and (.dsep ⟨[], []⟩ [0] [4] []) (.dsep ⟨[2, 0], []⟩ [5] [4] [0, 2, 3])))) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (GraphCond.somePart 0 (.and (.dsep ⟨[], []⟩ [5] [0] [4]) (.and (.not (.anc ⟨[], []⟩ 6 4)) (.and (.dsep ⟨[6], []⟩ [5] [2, 6] [4]) (.dsep ⟨[2, 0, 6], []⟩ [5] [3, 0] [2, 6, 4]))))))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] H_1)
    (GraphCond.or (GraphCond.via 0 W_2 ![[0], [1], [2], [4], [3]] (GraphCond.PrunedBy C_2.sets D_2))
    (GraphCond.via 0 W_3 ![[0], [1], [2], [4], [3]] (GraphCond.PrunedBy C_3.sets D_3))))) D
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

-- Copied accepted set necessity proof for the first simpler formula.
namespace Shape13Aux

/-- The shape: (sum_{a, b} P(a) P(b) P(y | a, b, t)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.prob 1 {0, 2, 3}))))

/-- The criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({Y} ⊥ {T} | {A} in G[under T])) ∨ (({Y} ⊥ {A} | {T, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T])) ∨ (({A} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {A, B} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [1] [0] [2]))) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [3]))) (.and (.dsep ⟨[], []⟩ [2] [3] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3])))))))

/-- When a variable `C` may be removed, from A: (({T, B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); from B: (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: (¬(T ∈ An(Y) in G) ∧ ¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the effect: P(y | a, b, do(t)) averaged: ({T} ⊥ {Y} | {A, B} in G[under T]). -/
def W_2 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_2 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: ((({C} ⊥ {B} | {A} in G[bar T]) ∧ (¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])); ((({C} ⊥ {A} | {B} in G[bar T]) ∧ (¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])). -/
def D_2 : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[0], []⟩ [4] [3] [2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3])), (.or (.and (.dsep ⟨[0], []⟩ [4] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2)))) D
/-!
We first delete variables using D. For a reduced binding we prove W_2,
and prove that no remaining variable descends from the treatment.
In the graph with incoming treatment edges deleted, a second reduction
then empties both sets. Its steps give exactly the required D_2 steps.

The auxiliary arguments about ancestral margins, connected families,
interpolation and product tests are adapted from the set proofs for
shapes 06 and 12. Here the two resampling laws are both marginal.
-/

set_option maxHeartbeats 1600000
section
private def Reach {n : ℕ} (G : Graph (Fin n)) (s i : Fin n) : Prop :=
  Relation.ReflTransGen (fun p c => p ∈ G c) s i

private theorem inflate_iterate_fixed {n : ℕ}
    (step : Finset (Fin n) → Finset (Fin n))
    (hinflate : ∀ S, S ⊆ step S) (S : Finset (Fin n)) :
    step (step^[n] S) = step^[n] S := by
  classical
  let L := fun k : ℕ => step^[k] S
  have hinc (k : ℕ) : L k ⊆ L (k + 1) := by
    change _ ⊆ step^[k + 1] S
    rw [Function.iterate_succ_apply']
    exact hinflate _
  by_contra hn
  have hstrict (k : ℕ) (hk : k ≤ n) : (L k).card < (L (k + 1)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hinc k, ?_⟩
    intro he
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have hfix : step (L k) = L k := by
      simpa only [L, Function.iterate_succ_apply'] using he.symm
    have hsame : L n = L k := calc
      L n = L (d + k) := congrArg L (hd.trans (Nat.add_comm k d))
      _ = L k := by
        change step^[d + k] S = L k
        rw [Function.iterate_add_apply]
        exact Function.iterate_fixed hfix d
    apply hn
    change step (L n) = L n
    rw [hsame, hfix]
  have hsize (k : ℕ) (hk : k ≤ n + 1) : k ≤ (L k).card := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact (ih (Nat.le_of_succ_le hk)).trans_lt (hstrict k (Nat.le_of_succ_le_succ hk))
  have hmax : (L (n + 1)).card ≤ n := by simpa using Finset.card_le_univ (L (n + 1))
  exact Nat.not_succ_le_self n ((hsize (n + 1) le_rfl).trans hmax)

private theorem seed_mem_ancestors {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) : S ⊆ ancestors G S := by
  have h (k : ℕ) : S ⊆ (addParents G)^[k] S := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Finset.subset_union_left
  simpa [ancestors] using h n

private theorem ancestors_parent_closed {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) {i j : Fin n}
    (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S := by
  have hf : addParents G (ancestors G S) = ancestors G S := by
    simpa [ancestors] using
      inflate_iterate_fixed (addParents G) (fun _ => Finset.subset_union_left) S
  rw [← hf]
  simp only [addParents, mem_union, mem_filter, mem_univ, true_and]
  exact Or.inr ⟨i, hi, hj⟩

private theorem mem_ancestors_iff_reaches {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) (i : Fin n) :
    i ∈ ancestors G S ↔ ∃ j ∈ S, Reach G i j := by
  refine ⟨?_, ?_⟩
  · have h (k : ℕ) {i : Fin n} (hi : i ∈ (addParents G)^[k] S) :
        ∃ j ∈ S, Reach G i j := by
      induction k generalizing i with
      | zero => exact ⟨i, hi, .refl⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply'] at hi
        simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hi
        rcases hi with hi | ⟨j, hj, hij⟩
        · exact ih hi
        · obtain ⟨u, hu, p⟩ := ih hj
          exact ⟨u, hu, p.head hij⟩
    simpa [ancestors] using fun hi => h n hi
  · rintro ⟨j, hj, p⟩
    exact Relation.ReflTransGen.head_induction_on p (seed_mem_ancestors G S hj)
      (fun he _ ih => ancestors_parent_closed G S ih he)

private theorem mem_ancestors_singleton_iff {n : ℕ} (G : Graph (Fin n)) (i j : Fin n) :
    i ∈ ancestors G {j} ↔ Reach G i j := by
  rw [mem_ancestors_iff_reaches]
  simp

private theorem reach_rank {n : ℕ} {G : Graph (Fin n)} {rank : Fin n → ℕ}
    (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {s v : Fin n} (p : Reach G s v) : rank s ≤ rank v := by
  induction p with
  | refl => exact le_rfl
  | tail _ he ih => exact ih.trans (hRank _ _ he).le

private theorem reach_rank_strict {n : ℕ} {G : Graph (Fin n)} {rank : Fin n → ℕ}
    (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {s v : Fin n} (p : Reach G s v) (hsv : s ≠ v) : rank s < rank v := by
  cases p with
  | refl => exact (hsv rfl).elim
  | tail p he => exact (reach_rank hRank p).trans_lt (hRank _ _ he)

private theorem reach_under_or_through {n : ℕ} {G : Graph (Fin n)} (S : Finset (Fin n))
    {s v : Fin n} (p : Reach G s v) :
    Reach (under G S) s v ∨ ∃ u ∈ S, Reach G s u ∧ Reach G u v := by
  induction p with
  | refl => exact Or.inl .refl
  | @tail i j p he ih =>
    rcases ih with ph | ⟨u, hu, hp, hq⟩
    · by_cases hi : i ∈ S
      · exact Or.inr ⟨i, hi, p, .single he⟩
      · exact Or.inl (ph.tail (mem_sdiff.mpr ⟨he, hi⟩))
    · exact Or.inr ⟨u, hu, hp, hq.tail he⟩

private theorem reach_under_of_rank {n : ℕ} {G : Graph (Fin n)}
    {rank : Fin n → ℕ} (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    (S : Finset (Fin n)) {s v : Fin n} (p : Reach G s v)
    (hS : ∀ u ∈ S, rank v ≤ rank u ∨ rank u < rank s) :
    Reach (under G S) s v := by
  induction p with
  | refl => exact .refl
  | @tail i j p he ih =>
    have h := hRank j i he
    have hi : i ∉ S := by
      intro hi
      rcases hS i hi with hji | his
      · exact (not_lt_of_ge hji) h
      · exact (not_lt_of_ge (reach_rank hRank p)) his
    refine (ih (fun u hu => (hS u hu).imp_left (fun hju => h.le.trans hju))).tail ?_
    exact mem_sdiff.mpr ⟨he, hi⟩

private theorem reach_under_of_no_through {n : ℕ} {G : Graph (Fin n)}
    (S : Finset (Fin n)) {s v : Fin n} (p : Reach G s v)
    (hS : ∀ u ∈ S, ¬ (Reach G s u ∧ Reach G u v)) :
    Reach (under G S) s v := by
  rcases reach_under_or_through S p with ph | ⟨u, hu, hs, hv⟩
  · exact ph
  · exact (hS u hu ⟨hs, hv⟩).elim

private theorem reach_from_sink {n : ℕ} {G : Graph (Fin n)} {s v : Fin n}
    (hs : ∀ i, s ∉ G i) (p : Reach G s v) : s = v := by
  rcases p.cases_head with h | ⟨i, hi, _⟩
  · exact h
  · exact (hs i hi).elim

private theorem reach_mono {n : ℕ} {G H : Graph (Fin n)} (h : G.Sub H)
    {s v : Fin n} (p : Reach G s v) : Reach H s v :=
  Relation.ReflTransGen.mono (fun _ j hj => h j hj) s v p

private theorem sum_drop_nonancestors {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    {card : Fin n → ℕ} (K : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (hK : ∀ i x x', (∀ j ∈ G i, x j = x' j) → K i x = K i x')
    (hn : ∀ i x, ∑ v, K i x v = 1)
    (S D : Finset (Fin n)) (hS : ∀ i ∈ S, G i ⊆ S) (hD : D ⊆ S)
    (x : ∀ j, Fin (card j)) (U : Finset (Fin n)) (hU : Disjoint S U) :
    (∑ z ∈ off (D ∪ U) x, ∏ i ∈ S ∪ U, K i z (z i)) =
      ∑ z ∈ off D x, ∏ i ∈ S, K i z (z i) := by
  classical
  obtain ⟨rank, hrank⟩ := hG
  induction U using Finset.strongInduction with
  | H U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨m, hm, hmax⟩ := U.exists_max_image rank hne
    have hmS : m ∉ S := fun h => Finset.disjoint_left.mp hU h hm
    have hmD : m ∉ D := fun h => hmS (hD h)
    have hmfree : m ∉ D ∪ U.erase m := by simp [hmD]
    have hmprod : m ∉ S ∪ U.erase m := by simp [hmS]
    have hchild : ∀ i ∈ S ∪ U.erase m, m ∉ G i := by
      intro i hi he
      rcases mem_union.mp hi with hi | hi
      · exact hmS (hS i hi he)
      · exact (not_lt_of_ge (hmax i (mem_of_mem_erase hi))) (hrank i m he)
    have hself : m ∉ G m := fun he => (lt_irrefl _) (hrank m m he)
    have he (L : Finset (Fin n)) : L ∪ U = insert m (L ∪ U.erase m) := by
      rw [← union_insert, insert_erase hm]
    rw [he D, sum_off_insert hmfree, he S]
    have hterm (z : ∀ j, Fin (card j)) (u : Fin (card m)) :
        (∏ i ∈ insert m (S ∪ U.erase m), K i (Function.update z m u)
          (Function.update z m u i)) =
          K m z u * ∏ i ∈ S ∪ U.erase m, K i z (z i) := by
      rw [prod_insert hmprod, Function.update_self]
      congr 1
      · exact congrFun (hK m _ _ fun j hj =>
          Function.update_of_ne (show j ≠ m from fun e => hself (e ▸ hj)) u z) u
      · apply prod_congr rfl
        intro i hi
        rw [Function.update_of_ne (show i ≠ m from fun e => hmprod (e ▸ hi))]
        exact congrFun (hK i _ _ fun j hj =>
          Function.update_of_ne (show j ≠ m from fun e => hchild i hi (e ▸ hj)) u z) (z i)
    simp only [hterm, ← sum_mul, hn, one_mul]
    exact ih _ (erase_ssubset hm) (hU.mono_right (erase_subset _ _))

section Sets

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

private theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

private theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)

private theorem ancestral (hG : Acyclic G)
    (K : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (hK : ∀ i x x', (∀ j ∈ G i, x j = x' j) → K i x = K i x')
    (hn : ∀ i x, ∑ v, K i x v = 1)
    {S : Finset (Fin n)} (hS : ∀ i ∈ S, G i ⊆ S)
    (Z : Finset (Fin n)) (hz : Z ⊆ S) (x : ∀ j, Fin (card j)) :
    marg (fun z => ∏ i, K i z (z i)) Z x =
      ∑ z ∈ off (S \ Z) x, ∏ i ∈ S, K i z (z i) := by
  have hu : S \ Z ∪ (univ \ S) = univ \ Z := by
    ext i
    simp only [mem_union, mem_sdiff, mem_univ, true_and]
    have hh : i ∈ Z → i ∈ S := fun h => hz h
    tauto
  have h := sum_drop_nonancestors hG K hK hn S (S \ Z) hS sdiff_subset x (univ \ S)
    (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi)
  rw [hu, show S ∪ (univ \ S) = univ by ext; simp] at h
  rw [← h]
  unfold marg off
  apply sum_congr _ (fun _ _ => rfl)
  ext z
  simp

private theorem off_sub {S Z : Finset (Fin n)} {x z : ∀ j, Fin (card j)} :
    z ∈ off (S \ Z) x ↔ (∀ i ∉ S, z i = x i) ∧ (∀ i ∈ Z, z i = x i) := by
  simp only [off, mem_filter, mem_univ, true_and, mem_sdiff, not_and_or, not_not,
    or_imp, forall_and]

-- Sum away all factors outside the ancestral set. To cross-multiply the
-- conditional probabilities, interchange the X component between two
-- assignments that agree on Z. Each family of parents together with its
-- child is a clique, so the product of their two factors is preserved.
private theorem globalMarkov (hG : Acyclic G)
    (M : Model G (fun i => Fin (card i))) {X Y Z : Finset (Fin n)}
    (hd : DSep G X Y Z) (x : ∀ j, Fin (card j)) :
    cond M.joint X (Y ∪ Z) x = cond M.joint X Z x := by
  classical
  let S := ancestors G (X ∪ Y ∪ Z)
  let L := addNeighbours G S Z
  let R := L^[n] (X \ Z)
  have hs : X ∪ Y ∪ Z ⊆ S := seed_mem_ancestors _ _
  have hc : ∀ i ∈ S, G i ⊆ S := fun i hi j hj => ancestors_parent_closed G _ hi hj
  have hr : L R = R := inflate_iterate_fixed L (fun _ => subset_union_left) _
  have hx : X \ Z ⊆ R := by
    have hh (k : ℕ) : X \ Z ⊆ L^[k] (X \ Z) := by
      induction k with
      | zero => exact Subset.rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans subset_union_left
    exact hh n
  have hy : Disjoint R (Y \ Z) := by simpa only [DSepDir, Fintype.card_fin] using hd.1
  have closed {i j : Fin n} (hi : i ∈ R) (hj : j ∉ Z) (he : moralAdj G S i j) :
      j ∈ R := by
    rw [← hr]
    simp only [L, addNeighbours, mem_union, mem_filter, mem_univ, true_and]
    exact Or.inr ⟨hj, i, hi, he⟩
  have cell (i : Fin n) (hi : i ∈ S) :
      (∀ j ∈ insert i (G i), j ∉ Z → j ∈ R) ∨
      (∀ j ∈ insert i (G i), j ∉ Z → j ∉ R) := by
    by_cases hh : ∃ j ∈ insert i (G i), j ∉ Z ∧ j ∈ R
    · obtain ⟨j, hj, _, hjr⟩ := hh
      left
      intro k hk hkz
      by_cases he : j = k
      · exact he ▸ hjr
      apply closed hjr hkz
      have hu : insert i (G i) ⊆ S := insert_subset hi (hc i hi)
      refine ⟨hu hj, hu hk, ?_⟩
      rcases mem_insert.mp hj with rfl | hj <;> rcases mem_insert.mp hk with rfl | hk
      · exact (he rfl).elim
      · exact Or.inl hk
      · exact Or.inr (Or.inl hj)
      · exact Or.inr (Or.inr ⟨i, hi, hj, hk⟩)
    · exact Or.inr fun j hj hjz hjr => hh ⟨j, hj, hjz, hjr⟩
  have hm := fun U hu => ancestral hG M.cpt M.local_ M.norm hc U hu x
  unfold cond
  apply (div_eq_div_iff (positive_margin M _ _).ne' (positive_margin M _ _).ne').2
  rw [mul_comm (marg M.joint (X ∪ Z) x)]
  unfold Model.joint
  rw [hm _ (by rw [← union_assoc]; exact hs), hm Z (subset_union_right.trans hs),
      hm (Y ∪ Z) (by rw [union_assoc] at hs; exact subset_union_right.trans hs),
      hm (X ∪ Z) (union_subset_union (subset_union_left (s₁ := X) (s₂ := Y)) (Subset.refl Z) |>.trans hs),
      sum_mul_sum, sum_mul_sum, ← sum_product', ← sum_product']
  let mix (u v : ∀ i, Fin (card i)) (i : Fin n) := if i ∈ R then v i else u i
  let swap (p : (∀ i, Fin (card i)) × (∀ i, Fin (card i))) :=
    (mix p.1 p.2, mix p.2 p.1)
  have hinv (p : (∀ i, Fin (card i)) × (∀ i, Fin (card i))) : swap (swap p) = p := by
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ R <;> simp [swap, mix, hi]
  have same {u v : ∀ i, Fin (card i)} {i : Fin n}
      (h : u i = x i) (g : v i = x i) : mix u v i = x i := by simp [mix, h, g]
  have forX {u v : ∀ i, Fin (card i)} (hu : ∀ i ∈ Z, u i = x i)
      (hv : ∀ i ∈ X, v i = x i) (i : Fin n) (hi : i ∈ X) : mix u v i = x i := by
    by_cases hz : i ∈ Z
    · exact same (hu i hz) (hv i hi)
    · simp [mix, hx (mem_sdiff.mpr ⟨hi, hz⟩), hv i hi]
  have forY {u v : ∀ i, Fin (card i)} (hu : ∀ i ∈ Y, u i = x i)
      (hv : ∀ i ∈ Z, v i = x i) (i : Fin n) (hi : i ∈ Y) : mix u v i = x i := by
    by_cases hz : i ∈ Z
    · exact same (hu i hi) (hv i hz)
    · have h : i ∉ R := fun hr => disjoint_left.mp hy hr (mem_sdiff.mpr ⟨hi, hz⟩)
      simp [mix, h, hu i hi]
  refine Finset.sum_nbij' swap swap ?_ ?_ (fun p _ => hinv p) (fun p _ => hinv p) ?_
  · rintro ⟨u,v⟩ h
    simp only [mem_product, off_sub, mem_union, or_imp, forall_and, swap] at h ⊢
    obtain ⟨⟨hu,hux,huy,huz⟩,hv,hvz⟩ := h
    exact ⟨⟨fun i hi => same (hu i hi) (hv i hi), forY huy hvz,
      fun i hi => same (huz i hi) (hvz i hi)⟩, fun i hi => same (hv i hi) (hu i hi),
      forX hvz hux, fun i hi => same (hvz i hi) (huz i hi)⟩
  · rintro ⟨u,v⟩ h
    simp only [mem_product, off_sub, mem_union, or_imp, forall_and, swap] at h ⊢
    obtain ⟨⟨hu,huy,huz⟩,hv,hvx,hvz⟩ := h
    exact ⟨⟨fun i hi => same (hu i hi) (hv i hi), forX huz hvx, forY huy hvz,
      fun i hi => same (huz i hi) (hvz i hi)⟩, fun i hi => same (hv i hi) (hu i hi),
      fun i hi => same (hvz i hi) (huz i hi)⟩
  · rintro ⟨u,v⟩ h
    simp only [mem_product, off_sub, mem_union, or_imp, forall_and, swap] at h ⊢
    obtain ⟨⟨_,_,_,huz⟩,_,hvz⟩ := h
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have loc (u v : ∀ j, Fin (card j)) (huv : ∀ j ∈ insert i (G i), u j = v j) :
        M.cpt i u (u i) = M.cpt i v (v i) := by
      rw [M.local_ i u v (fun j hj => huv j (mem_insert_of_mem hj)), huv i (mem_insert_self _ _)]
    rcases cell i hi with hi | hi
    · rw [mul_comm]
      congr 1 <;> apply loc <;> intro j hj <;> by_cases hz : j ∈ Z
      all_goals first | simp [mix, huz j hz, hvz j hz] | simp [mix, hi j hj hz]
    · congr 1 <;> apply loc <;> intro j hj <;> by_cases hz : j ∈ Z
      all_goals first | simp [mix, huz j hz, hvz j hz] | simp [mix, hi j hj hz]

private noncomputable def score (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x,
    cond P A ∅ z * (cond P B ∅ z * cond P {y} (insert t (A ∪ B)) z)

private theorem eval_score {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = score P t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion,
    hr.treatment, hr.outcome, score, ← insert_eq]
  unfold off
  apply sum_congr _ (fun _ _ => rfl)
  ext
  simp only [mem_filter]

private theorem sum_cond_added (P : (∀ i, Fin (card i)) → ℝ)
    (S H : Finset (Fin n)) {v : Fin n} (hv : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) :
    ∑ u, cond P (insert v S) H (Function.update x v u) = cond P S H x := by
  have he (u : Fin (card v)) : marg P H (Function.update x v u) = marg P H x :=
    marg_congr _ _ fun i hi => Function.update_of_ne (by rintro rfl; exact hh hi) _ _
  simp only [cond, insert_union, he, ← sum_div]
  rw [sum_marg_insert P (by simp [hv,hh])]

private theorem chain (M : Model G (fun i => Fin (card i))) (S H : Finset (Fin n))
    (v : Fin n) (x : ∀ i, Fin (card i)) :
    cond M.joint (insert v S) H x =
      cond M.joint {v} (S ∪ H) x * cond M.joint S H x := by
  simp only [cond, ← insert_eq, insert_union]
  rw [div_mul_div_cancel₀ (positive_margin M _ x).ne']

private theorem tot (M : Model G (fun i => Fin (card i))) (S H : Finset (Fin n))
    {v : Fin n} (hs : v ∉ S) (hh : v ∉ H) (x : ∀ i, Fin (card i)) :
    ∑ u, cond M.joint S (insert v H) (Function.update x v u) *
      cond M.joint {v} H (Function.update x v u) = cond M.joint S H x := by
  rw [← sum_cond_added M.joint S H hs hh x]
  apply sum_congr rfl
  intro u _
  simp only [cond, ← insert_eq, insert_union, union_insert]
  rw [div_mul_div_cancel₀ (positive_margin M _ _).ne']

private theorem const_cond (P : (∀ i, Fin (card i)) → ℝ)
    {S H : Finset (Fin n)} {v : Fin n} (hs : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) (u : Fin (card v)) :
    cond P S H (Function.update x v u) = cond P S H x :=
  cond_congr _ _ _ fun i hi => Function.update_of_ne
    (fun e : i = v => (show v ∉ S ∪ H by simp [hs,hh]) (e ▸ hi)) _ _

private theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G (insert t B) {v} A ∨ DSep G {y} {v} (insert t (A ∪ B)))
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) B x = score M.joint t y A B x := by
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]

  have vt : v ∉ (∅ : Finset (Fin n)) := notMem_empty _
  have vn : v ∉ insert t (A ∪ B) := by simp [ht,ha,hb]
  unfold score
  rw [insert_union, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [const_cond M.joint hb (notMem_empty v), insert_comm t v]
  rcases hd with hd | hd
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {v} (A ∪ ∅) w = cond M.joint {v} (insert t (A ∪ B)) w := by
      simpa [union_comm,union_left_comm,union_assoc] using (globalMarkov hG M hd.symm w).symm
    simp only [chain M A ∅ v, he, const_cond M.joint ha vt]
    rw [← tot M {y} (insert t (A ∪ B)) hyv vn z, mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v (insert t (A ∪ B))) w =
        cond M.joint {y} (insert t (A ∪ B)) w := globalMarkov hG M hd w
    simp only [he,const_cond M.joint hyv vn, ← sum_mul]
    rw [sum_cond_added _ _ _ ha vt]

private theorem delB (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G (insert t A) {v} B ∨ DSep G {y} {v} (insert t (A ∪ B)))
    (x : ∀ i, Fin (card i)) :
    score M.joint t y A (insert v B) x = score M.joint t y A B x := by
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]

  have vt : v ∉ (∅ : Finset (Fin n)) := notMem_empty _
  have vn : v ∉ insert t (A ∪ B) := by simp [ht,ha,hb]
  unfold score
  rw [union_insert, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [const_cond M.joint ha vt, insert_comm t v]
  rcases hd with hd | hd
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {v} (B ∪ ∅) w = cond M.joint {v} (insert t (A ∪ B)) w := by
      simpa [union_comm,union_left_comm,union_assoc] using (globalMarkov hG M hd.symm w).symm
    simp only [chain M B ∅ v, he, const_cond M.joint hb (notMem_empty v)]
    rw [← tot M {y} (insert t (A ∪ B)) hyv vn z, mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v (insert t (A ∪ B))) w =
        cond M.joint {y} (insert t (A ∪ B)) w := globalMarkov hG M hd w
    simp only [he,const_cond M.joint hyv vn, ← sum_mul, ← mul_sum]
    rw [sum_cond_added _ _ _ hb (notMem_empty v)]

variable {R : Fin 4 → Finset (Fin n)}

private theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  have hh (i j : Fin 4) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_,?_,?_,hh 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.treatment] using hh 0 3 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)
  · simpa [hr.outcome] using hh 1 3 (by decide)

private theorem removed (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have hsub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases h : j = i.succ.succ
    · subst j
      simpa only [remove, Function.update_self] using
        (sdiff_subset : R i.succ.succ \ {v} ⊆ R i.succ.succ)
    · simp [remove, Function.update_of_ne h]
  refine ⟨?_,?_,fun j k hjk => (hr.disjoint j k hjk).mono (hsub j) (hsub k)⟩
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.treatment]
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.outcome]

private theorem dropA_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
    DSep G (insert t (R 3)) {v} (R 2 \ {v}) ∨ DSep G {y} {v} (insert t ((R 2 \ {v}) ∪ R 3)) := by
  have h0 : isolateRole R 0 v 0 = {t} := by
    change remove R 0 v 0 = _
    exact (removed hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (removed hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = R 3 := by
    change Function.update R 2 (R 2 \ {v}) 3 = _
    rw [Function.update_of_ne (by decide)]
  have h4 : isolateRole R 0 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

private theorem dropB_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
    DSep G (insert t (R 2)) {v} (R 3 \ {v}) ∨ DSep G {y} {v} (insert t ((R 2) ∪ (R 3 \ {v}))) := by
  have h1 : isolateRole R 1 v 1 = {y} := (removed hr 1 v).outcome
  have h0 : isolateRole R 1 v 0 = {t} := (removed hr 1 v).treatment
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

-- Both alternatives for each of the two roles give equality for every
-- model, even when the set left after deleting the variable is empty.
theorem removal_preserves (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_score hr, eval_score (removed hr i v)]
  obtain ⟨_,hta,htb,hya,hyb,hab⟩ := apart hr
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    change score _ _ _ _ _ _ =
      score _ _ _ (Function.update R 2 (R 2 \ {v}) 2) (Function.update R 2 (R 2 \ {v}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have hh := delA hG M (by simp : v ∉ R 2 \ {v}) (disjoint_left.mp hab hv)
      (ne_of_mem_of_not_mem hv hta) (ne_of_mem_of_not_mem hv hya) ((dropA_iff G hr v).mp hd) x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh
  · change v ∈ R 3 at hv
    change score _ _ _ _ _ _ =
      score _ _ _ (Function.update R 3 (R 3 \ {v}) 2) (Function.update R 3 (R 3 \ {v}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have hh := delB hG M (disjoint_left.mp hab.symm hv) (by simp : v ∉ R 3 \ {v})
      (ne_of_mem_of_not_mem hv htb) (ne_of_mem_of_not_mem hv hyb) ((dropB_iff G hr v).mp hd) x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh

def Reduced (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  (∀ v ∈ A, ¬ DSep G (insert t B) {v} (A \ {v}) ∧ ¬ DSep G {y} {v} (insert t ((A \ {v}) ∪ B))) ∧
  (∀ v ∈ B, ¬ DSep G (insert t A) {v} (B \ {v}) ∧ ¬ DSep G {y} {v} (insert t (A ∪ (B \ {v}))))

private theorem size_remove (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ) :
    (remove R i v 2).card + (remove R i v 3).card < (R 2).card + (R 3).card := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    change (Function.update R 2 (R 2 \ {v}) 2).card +
      (Function.update R 2 (R 2 \ {v}) 3).card < _
    rw [Function.update_self, Function.update_of_ne (by decide), ← erase_eq]
    exact Nat.add_lt_add_right (card_erase_lt_of_mem hv) _
  · change v ∈ R 3 at hv
    change (Function.update R 3 (R 3 \ {v}) 2).card +
      (Function.update R 3 (R 3 \ {v}) 3).card < _
    rw [Function.update_self, Function.update_of_ne (by decide), ← erase_eq]
    exact Nat.add_lt_add_left (card_erase_lt_of_mem hv) _

end Sets
private def agree {n : ℕ} {card : Fin n → ℕ} (S : Finset (Fin n))
    (z : ∀ i, Fin (card i)) : Finset (∀ i, Fin (card i)) :=
  univ.filter (fun w => ∀ i ∈ S, w i = z i)

private theorem mem_agree {n : ℕ} {card : Fin n → ℕ}
    {S : Finset (Fin n)} {z w : ∀ i, Fin (card i)} :
    w ∈ agree S z ↔ ∀ i ∈ S, w i = z i := by
  simp [agree]

private theorem marg_eq_agree {n : ℕ} {card : Fin n → ℕ}
    (P : (∀ i, Fin (card i)) → ℝ)
    (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
    marg P S z = ∑ w ∈ agree S z, P w := by
  unfold marg
  apply sum_congr ?_ (fun _ _ => rfl)
  ext w
  simp [agree]

private theorem agree_anti {n : ℕ} {card : Fin n → ℕ}
    {S D : Finset (Fin n)} (h : S ⊆ D) (z : ∀ i, Fin (card i)) :
    agree D z ⊆ agree S z :=
  fun _ hw => mem_agree.mpr (fun i hi => mem_agree.mp hw i (h hi))

section Obstacles

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

private theorem weight_sum (P : (∀ i, Fin (card i)) → ℝ) (hp : ∀ w, 0 < P w)
    (ha : t ∉ A) (hab : Disjoint A B) (z : ∀ i, Fin (card i)) :
    ∑ w ∈ off (A ∪ B) z, cond P A ∅ w * cond P B ∅ w = 1 := by
  classical
  have hpos (H : Finset (Fin n)) : 0 < marg P H z := marg_pos (fun w => (hp w).le) H (hp z)
  induction A using Finset.induction_on with
  | empty =>
    have he (w : ∀ i, Fin (card i)) : cond P ∅ ∅ w = 1 := by
      simp only [cond, empty_union]
      exact div_self (marg_pos (fun v => (hp v).le) _ (hp w)).ne'
    simp only [he, one_mul, empty_union]
    clear he hab
    induction B using Finset.induction_on with
    | empty => simp [off_empty, cond, (hpos ∅).ne']
    | @insert v B hv ih =>
      rw [sum_off_insert hv]
      simp only [sum_cond_added P B ∅ hv (notMem_empty _)]
      exact ih
  | @insert v A hv ih =>
    rw [disjoint_insert_left] at hab
    have hvt : v ≠ t := by rintro rfl; exact ha (mem_insert_self _ _)
    rw [insert_union, sum_off_insert (by simp [hv,hab.1])]
    simp only [const_cond P hab.1 (notMem_empty v), ← sum_mul,
      sum_cond_added P A ∅ hv (notMem_empty _)]
    exact ih (fun h => ha (mem_insert_of_mem h)) hab.2

private theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

private theorem sep_coloring {X Y Z : Finset (Fin n)} (P : Fin n → Prop)
    (hx : ∀ i ∈ X, P i) (hy : ∀ i ∈ Y, ¬ P i)
    (he : ∀ c ∈ ancestors G (X ∪ Y ∪ Z),
      ∀ i ∈ insert c (G c), i ∉ Z → ∀ j ∈ insert c (G c), j ∉ Z → (P i ↔ P j)) :
    DSep G X Y Z := by
  have step (A : Finset (Fin n)) (h : A = ancestors G (X ∪ Y ∪ Z))
      (i j : Fin n) (hi : i ∉ Z) (hj : j ∉ Z) (e : moralAdj G A i j) : P i ↔ P j := by
    subst A
    rcases e with ⟨iA,jA,hji|hij|⟨c,hc,hic,hjc⟩⟩
    · exact he i iA i (mem_insert_self _ _) hi j (mem_insert_of_mem hji) hj
    · exact he j jA i (mem_insert_of_mem hij) hi j (mem_insert_self _ _) hj
    · exact he c hc i (mem_insert_of_mem hic) hi j (mem_insert_of_mem hjc) hj
  have inv (U V : Finset (Fin n)) (h : U ∪ V = X ∪ Y)
      (k : ℕ) (i : Fin n)
      (hi : i ∈ (addNeighbours G (ancestors G (U ∪ V ∪ Z)) Z)^[k] (U \ Z)) :
      i ∉ Z ∧ ∃ u ∈ U, (P u ↔ P i) := by
    induction k generalizing i with
    | zero =>
      obtain ⟨hu,hz⟩ := mem_sdiff.mp hi
      exact ⟨hz, i, hu, Iff.rfl⟩
    | succ k ih =>
      simp only [Function.iterate_succ_apply', addNeighbours,mem_union,mem_filter,mem_univ,
        true_and] at hi
      rcases hi with hi | ⟨hz,j,hj,he⟩
      · exact ih i hi
      obtain ⟨hjz,u,hu,hp⟩ := ih j hj
      exact ⟨hz,u,hu,hp.trans (step _ (by rw [h]) j i hjz hz he)⟩
  constructor
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨_,u,hu,hp⟩ := inv X Y rfl _ i hi
    exact hy i (mem_sdiff.mp hj).1 (hp.mp (hx u hu))
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨_,u,hu,hp⟩ := inv Y X (union_comm _ _) _ i hi
    exact hy u hu (hp.mpr (hx i (mem_sdiff.mp hj).1))

-- Elementary interpolation on a line of conditional probability tables.
private def Degree : ℕ → (ℝ → ℝ) → Prop
  | 0, f => ∀ x y, f x = f y
  | k+1, f => ∀ a, ∃ g, Degree k g ∧ ∀ x, f x - f a = (x-a)*g x

private theorem deg_const (k : ℕ) (c : ℝ) : Degree k (fun _ => c) := by
  induction k generalizing c with
  | zero => exact fun _ _ => rfl
  | succ k ih => exact fun _ => ⟨_,ih 0,fun _ => by ring⟩

private theorem deg_succ {k : ℕ} {f : ℝ → ℝ} (h : Degree k f) : Degree (k+1) f := by
  induction k generalizing f with
  | zero =>
    exact fun a => ⟨_,deg_const 0 0,fun x => by rw [h x a]; ring⟩
  | succ k ih =>
    intro a
    obtain ⟨g,hg,e⟩ := h a
    exact ⟨g,ih hg,e⟩

private theorem deg_mono {k l : ℕ} {f : ℝ → ℝ} (h : Degree k f) (e : k ≤ l) :
    Degree l f := by
  induction e with
  | refl => exact h
  | step _ ih => exact deg_succ ih

private theorem deg_add {k : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree k g) :
    Degree k (fun x => f x + g x) := by
  induction k generalizing f g with
  | zero => exact fun x y => congrArg₂ (· + ·) (hf x y) (hg x y)
  | succ k ih =>
    intro a
    obtain ⟨p,hp,ep⟩ := hf a
    obtain ⟨q,hq,eq⟩ := hg a
    refine ⟨_,ih hp hq,fun x => ?_⟩
    rw [mul_add,← ep,← eq]
    ring

private theorem deg_scale {k : ℕ} {f : ℝ → ℝ} (hf : Degree k f) (c : ℝ) :
    Degree k (fun x => c * f x) := by
  induction k generalizing f with
  | zero => exact fun x y => congrArg (c * ·) (hf x y)
  | succ k ih =>
    intro a
    obtain ⟨g,hg,e⟩ := hf a
    refine ⟨_,ih hg,fun x => ?_⟩
    rw [← mul_sub, e]
    ring

private theorem deg_mul {k l : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree l g) :
    Degree (k+l) (fun x => f x * g x) := by
  induction k generalizing f with
  | zero =>
    rw [zero_add, show (fun x => f x * g x) = (fun x => f 0 * g x) from
      funext (fun x => congrArg (· * g x) (hf x 0))]
    exact deg_scale hg _
  | succ k ih =>
    rw [Nat.succ_add]
    intro a
    obtain ⟨p,hp,ep⟩ := hf a
    obtain ⟨q,hq,eq⟩ := deg_succ hg a
    refine ⟨_,deg_add (ih hp) (deg_mono (deg_scale hq (f a)) (by omega)),fun x => ?_⟩
    change f x * g x - f a * g a = (x-a)*(p x * g x + f a * q x)
    rw [mul_add, ← mul_assoc, ← ep, mul_left_comm (x-a) (f a), ← eq]
    ring

private theorem deg_eq {k : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree k g)
    {b : ℝ} (hb : 0 < b) (h : ∀ x, 0 < x → x < b → f x = g x) : f = g := by
  induction k generalizing f g b with
  | zero =>
    funext x
    exact (hf x (b/2)).trans ((h _ (half_pos hb) (half_lt_self hb)).trans (hg _ _))
  | succ k ih =>
    let a := b/2
    have ha := h a (half_pos hb) (half_lt_self hb)
    obtain ⟨p,hp,ep⟩ := hf a
    obtain ⟨q,hq,eq⟩ := hg a
    have he : p = q := by
      apply ih hp hq (half_pos hb)
      intro x hx hxa
      apply mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_lt hxa))
      rw [← ep,← eq,ha,h x hx (hxa.trans (half_lt_self hb))]
    funext x
    exact sub_left_inj.mp (by rw [← ha] at eq; rw [ep x, eq x, he] :
      f x - f a = g x - f a)

private def Pol (f : ℝ → ℝ) := ∃ k, Degree k f

private theorem pol_add {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g) :
    Pol (fun z => f z + g z) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨k+l,deg_add (deg_mono hk (by omega)) (deg_mono hl (by omega))⟩

private theorem pol_mul {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g) :
    Pol (fun z => f z * g z) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨_,deg_mul hk hl⟩

private theorem pol_sum {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i, Pol (f i)) :
    Pol (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (show Pol (fun _ => 0) from ⟨0,deg_const 0 0⟩)
  | insert i S hi ih => simp only [sum_insert hi]; exact pol_add (h i) ih

private theorem pol_prod {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i, Pol (f i)) :
    Pol (fun z => ∏ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (show Pol (fun _ => 1) from ⟨0,deg_const 0 1⟩)
  | insert i S hi ih => simp only [prod_insert hi]; exact pol_mul (h i) ih

private theorem interpolate_sum {ι : Type} (S : Finset ι)
    (f g : ι → ℝ → ℝ) (q : ℝ → ℝ) (hf : ∀ i, Pol (f i)) (hg : ∀ i, Pol (g i))
    (hq : Pol q) (hn : ∀ i, ∀ z, 0 < z → z ≤ 1 → 0 < g i z)
    {b : ℝ} (hb : 0 < b) (hle : b ≤ 1)
    (h : ∀ z, 0 < z → z < b → ∑ i ∈ S, f i z / g i z = q z) :
    ∑ i ∈ S, f i 1 / g i 1 = q 1 := by
  classical
  let F (z : ℝ) := ∑ i ∈ S, f i z * ∏ j ∈ S.erase i, g j z
  let G (z : ℝ) := ∏ i ∈ S, g i z
  have eq (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1) :
      F z = (∑ i ∈ S, f i z / g i z) * G z := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    unfold G
    rw [← mul_prod_erase _ _ hi, ← mul_assoc, div_mul_cancel₀ _ (hn i z hz hz').ne']
  have hp : Pol F := pol_sum S (fun i x => f i x * ∏ j ∈ S.erase i, g j x)
    (fun i => pol_mul (hf i) (pol_prod _ _ hg))
  obtain ⟨k,hk⟩ := hp
  obtain ⟨l,hl⟩ := pol_mul hq (pol_prod S g hg)
  have e : F = fun z => q z * G z := by
    apply deg_eq (deg_mono hk (show k ≤ k+l by omega)) (deg_mono hl (by omega)) hb
    intro z hz hz'
    rw [eq z hz (hz'.le.trans hle), h z hz hz']
  have hG : 0 < G 1 := prod_pos (fun i _ => hn i 1 zero_lt_one le_rfl)
  exact mul_right_cancel₀ hG.ne' ((eq 1 zero_lt_one le_rfl).symm.trans (congrFun e 1))

end Obstacles

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
-- Testing the formula against any real function of the outcome.
private theorem test_marginal (P : (∀ i, Fin (card i)) → ℝ)
    (y : Fin n) (g : Fin (card y) → ℝ) (hy : y ∉ A)
    (z : ∀ i, Fin (card i)) :
    ∑ v, g v * marg P (insert y A) (Function.update z y v) =
      marg (fun w => g (w y) * P w) A z := by
  classical
  simp only [marg, sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  have e (v : Fin (card y)) : (∀ i ∈ insert y A, w i = Function.update z y v i) ↔
      w y = v ∧ (∀ i ∈ A, w i = z i) := by
    simp only [forall_mem_insert,Function.update_self]
    exact and_congr_right fun _ => forall₂_congr fun i hi => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hy)]
  simp only [e, ite_and, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]

private theorem weighted_valid (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ) (x : ∀ i, Fin (card i)) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w y) * M.joint w) (insert t (R 2 ∪ R 3)) z / marg M.joint (insert t (R 2 ∪ R 3)) z))) =
      ∑ w, g (w y) * M.doJoint {t} x w := by
  classical
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have yu : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  have yn : y ∉ (insert t (R 2 ∪ R 3)) := by simp [yu, Ne.symm ty]
  have eq (v : Fin (card y)) :
      (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
        (cond M.joint (R 3) ∅ z *
          (marg M.joint (insert y (insert t (R 2 ∪ R 3))) (Function.update z y v) /
            marg M.joint (insert t (R 2 ∪ R 3)) z))) =
      marg (M.doJoint {t} x) (insert y ∅) (Function.update x y v) := by
    have e := hv card M (Function.update x y v)
    rw [eval_score hr,score,Model.effect,M.doJoint_congr {t} (x0' := x)
      (by simp [Function.update_of_ne ty])] at e
    rw [insert_empty,← e]
    apply sum_nbij' (fun z => Function.update z y v) (fun z => Function.update z y (x y))
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at *
      intro i hi
      by_cases h : i = y
      · subst i; simp
      simp [Function.update_of_ne h,hz i hi]
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at *
      intro i hi
      by_cases h : i = y
      · subst i; simp
      simpa [Function.update_of_ne h] using hz i hi
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at hz
      have h := hz y yu
      simp [← h]
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at hz
      have h := hz y yu
      rw [Function.update_self] at h
      simp [← h]
    · intro z _
      have cm (S H) (h : y ∉ S ∪ H) :
          cond M.joint S H (Function.update z y v) = cond M.joint S H z :=
        cond_congr _ _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi h) _ _
      rw [cm (R 2) _ (by simp [ya]),cm (R 3) _ (by simp [yb])]
      simp only [cond]
      rw [← insert_eq, marg_congr M.joint (insert t (R 2 ∪ R 3)) (z' := z)
        (z := Function.update z y v) (fun i hi => Function.update_of_ne
          (ne_of_mem_of_not_mem hi yn) _ _)]
  have e := congrArg (fun f : Fin (card y) → ℝ => ∑ v, g v * f v) (funext eq)
  rw [test_marginal _ _ _ (notMem_empty _) _,marg_empty] at e
  rw [← e]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := off _ _)]
  apply sum_congr rfl
  intro z _
  rw [← test_marginal M.joint y g yn z, sum_div, mul_sum, mul_sum]
  apply sum_congr rfl
  intro v _
  ring

private theorem test_transfer (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ)
    (x : ∀ i, Fin (card i)) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (D : Finset (Fin n))
    (hd : ∀ N : Model G (fun i => Fin (card i)),
      (∑ w, g (w y) * N.doJoint {t} x w) = ∑ w, g (w y) * N.doJoint D x w)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2 ∪ R 3)) z = 0)
    (target : ∀ S : Finset (Fin n), Disjoint S D → S ≠ H →
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (insert t (R 2 ∪ R 3)) z /
        marg M.joint (insert t (R 2 ∪ R 3)) z))) =
      if Disjoint H D then ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, L i w (w i) else 0 := by
  classical
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (insert t (R 2 ∪ R 3)) z
  let goal := if Disjoint H D then ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, f w i else 0
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) (insert t (R 2 ∪ R 3)) z = (1-s)^H.card * q z := by
    simp only [P,expn,marg,mul_sum]
    rw [sum_comm, sum_eq_single_of_mem H (mem_powerset.mpr (subset_univ _))]
    · simp only [q,marg,mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    · intro J _ ne
      have h := congrArg ((1-s)^J.card * ·) (zero J ne z)
      simp only [marg,mul_sum,mul_zero] at h
      rw [← h]
      apply sum_congr rfl
      intro w _
      change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
      ring
  have ex (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
      ∃ N : Model G (fun i => Fin (card i)), N.joint = P s ∧
        ∑ w, g (w y) * N.doJoint D x w = (1-s)^H.card * goal := by
    let N : Model G (fun i => Fin (card i)) := {
      cpt := fun i w v => M.cpt i w v * ((1-s) * L i w v + 1)
      local_ := by intro i w w' h; rw [M.local_ _ _ _ h,loc _ _ _ h]
      pos := by
        intro i w v
        apply mul_pos (M.pos _ _ _)
        linarith [mul_le_mul_of_nonneg_left (small i w v) (sub_nonneg.mpr hs')]
      norm := by
        intro i w
        simp only [mul_add,mul_one,mul_left_comm (M.cpt i w _) (1-s),sum_add_distrib,
          ← mul_sum,norm,M.norm,mul_zero,zero_add]
    }
    refine ⟨N,?_,?_⟩
    · funext w
      simp only [N, P, Model.joint,prod_mul_distrib]
      rfl
    have ed (w) : N.doJoint D x w = M.doJoint D x w * ∏ i ∈ U, K s w i := by
      simp only [Model.doJoint,N,prod_mul_distrib]
      split
      · rfl
      · rw [zero_mul]
    simp only [ed,expn,mul_sum]
    rw [sum_comm]

    by_cases ht : Disjoint H D
    case neg =>
      rw [show goal = 0 by simp [goal, ht], mul_zero]
      apply sum_eq_zero
      intro J hJ
      have dj : Disjoint J D := disjoint_left.mpr fun _ hi =>
        (mem_sdiff.mp (mem_powerset.mp hJ hi)).2
      have h := congrArg ((1-s)^J.card * ·) (target J dj (by rintro rfl; contradiction))
      simp only [mul_sum,mul_zero] at h
      rw [← h]
      apply sum_congr rfl
      intro w _
      change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
      ring
    have sub : H ⊆ U := fun i hi => mem_sdiff.mpr ⟨mem_univ _,
      disjoint_left.mp ht hi⟩
    rw [sum_eq_single_of_mem H (mem_powerset.mpr sub)]
    · simp only [goal,ite_eq_left ht,mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    intro J hJ ne
    have h := congrArg ((1-s)^J.card * ·) (target J (disjoint_left.mpr fun _ hi =>
      (mem_sdiff.mp (mem_powerset.mp hJ hi)).2) ne)
    simp only [mul_sum,mul_zero] at h
    rw [← h]
    apply sum_congr rfl
    intro w _
    change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
    ring
  let a := R 2
  let b := R 3
  let d : Finset (Fin n) := ∅
  let numer (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) (a ∪ d) z * (marg (P s) (b ∪ ∅) z * q z)
  let denom (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) d z * (marg (P s) ∅ z * marg (P s) (insert t (a ∪ b)) z)
  have pol (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
      Pol (fun s => marg (P s) S z) := by
    apply pol_sum _ (fun w s => P s w)
    intro w
    refine pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_)
    intro i
    refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
    intro s
    unfold K
    ring
  have frac (z s) :
      numer z s / denom z s = cond (P s) a d z *
        (cond (P s) b ∅ z * (q z / marg (P s) (insert t (a ∪ b)) z)) := by
    simp only [numer,denom,cond,div_mul_div_comm]
  have h : ∑ z ∈ off (a ∪ b) x, numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) ⟨0,deg_const _ _⟩))
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) (pol _ _)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le
      have eq := weighted_valid hr hv N g x
      rw [hd,he,e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [← eq,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [frac,signed]
      change _ = cond (P s) a d z * (cond (P s) b ∅ z * (_ / marg (P s) (insert t (a ∪ b)) z))
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (mul_pos (positive_margin _ _ _) (positive_margin _ _ _))
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [frac,ep] at h
  exact h

-- A set of marked tables, connected by arrows whose tails are outside
-- the conditioning set A. Each of these arrows will get an independent sign.
structure Network (G : Graph (Fin n)) (A : Finset (Fin n)) (t y : Fin n) where
  H : Finset (Fin n)
  E : Finset (Fin n × Fin n)
  start : y ∈ H
  edge : ∀ e ∈ E, e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  exit : ∀ i ∈ H, i ∉ A → i ≠ y → ∃ j, (i,j) ∈ E
  connected : ∀ S ⊆ H, y ∈ S → (∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S) → S = H

private noncomputable def signs (E : Finset (Fin n × Fin n))
    (bit : Fin n → Fin n → ℝ) (i : Fin n) :=
    ∏ e ∈ E, ((if i = e.1 then bit e.1 e.2 else (1 : ℝ)) *
               (if i = e.2 then bit e.1 e.2 else (1 : ℝ)))

private theorem signs_prod (E : Finset (Fin n × Fin n))
    (bit : Fin n → Fin n → ℝ) (S : Finset (Fin n)) :
    (∏ i ∈ S, signs E bit i) =
    ∏ e ∈ E, ((if e.1 ∈ S then bit e.1 e.2 else (1 : ℝ)) *
               (if e.2 ∈ S then bit e.1 e.2 else (1 : ℝ))) := by
  unfold signs
  rw [prod_comm]
  simp only [prod_mul_distrib,prod_ite_eq']

private theorem sign_cut {E : Finset (Fin n × Fin n)}
    {bit bit' : Fin n → Fin n → ℝ} {i j : Fin n} (S : Finset (Fin n))
    (e : (i,j) ∈ E) (cut : ¬ (i ∈ S ↔ j ∈ S))
    (diff : bit' i j = -bit i j)
    (same : ∀ a b, (a,b) ≠ (i,j) → bit' a b = bit a b) :
    (∏ k ∈ S, signs E bit' k) = -(∏ k ∈ S, signs E bit k) := by
  rw [signs_prod,signs_prod,← mul_prod_erase _ _ e,← mul_prod_erase _ _ e]
  let z (b : Fin n → Fin n → ℝ) (u : Fin n × Fin n) :=
    (if u.1 ∈ S then b u.1 u.2 else 1) * (if u.2 ∈ S then b u.1 u.2 else 1)
  have eq : ∏ u ∈ E.erase (i,j), z bit' u = ∏ u ∈ E.erase (i,j), z bit u := by
    refine prod_congr rfl fun u hu => ?_
    unfold z
    rw [same _ _ (ne_of_mem_erase hu)]
  change z bit' (i,j) * (∏ u ∈ E.erase (i,j), z bit' u) =
    -(z bit (i,j) * (∏ u ∈ E.erase (i,j), z bit u))
  rw [eq,← neg_mul]
  congr 1
  simp only [z,diff]
  split_ifs <;> first | ring1 | tauto

private abbrev Shade (n : ℕ) := Fin n → Bool
private abbrev Colors (n m : ℕ) := Fin (Fintype.card (Fin m × Shade n))

variable {m : ℕ}
private noncomputable def paint (n m : ℕ) := Fintype.equivFin (Fin m × Shade n)
private noncomputable def core (v : Colors n m) : Fin m := ((paint n m).symm v).1
private noncomputable def tint (v : Colors n m) (j : Fin n) : ℝ :=
  if ((paint n m).symm v).2 j then 1 else -1
private noncomputable def toggle (v : Colors n m) (j : Fin n) : Colors n m :=
  let z := (paint n m).symm v
  paint n m (z.1, Function.update z.2 j (!z.2 j))
private theorem toggled (v : Colors n m) (j : Fin n) :
    toggle (toggle v j) j = v ∧ core (toggle v j) = core v ∧
    tint (toggle v j) j = -tint v j ∧
    (∀ i, i ≠ j → tint (toggle v j) i = tint v i) := by
  simp only [toggle,core,tint,Equiv.symm_apply_apply,Function.update_self,
    Function.update_idem,Bool.not_not,Function.update_eq_self,Prod.mk.eta,
    Equiv.apply_symm_apply,true_and]
  constructor
  · cases ((paint n m).symm v).2 j <;> simp
  intro i hi
  rw [Function.update_of_ne hi]

private abbrev Scene (n m : ℕ) := Fin n → Colors n m

private noncomputable def reverseBit (w : Scene n m) (i j : Fin n) : Scene n m :=
  Function.update w i (toggle (w i) j)

private theorem reverse_prop (w : Scene n m) (i j : Fin n) :
    reverseBit (reverseBit w i j) i j = w ∧ core ∘ reverseBit w i j = core ∘ w ∧
    tint (reverseBit w i j i) j = -tint (w i) j ∧
    (∀ a b, (a,b) ≠ (i,j) → tint (reverseBit w i j a) b = tint (w a) b) := by
  have h := toggled (w i) j
  simp only [reverseBit,Function.update_self,Function.update_idem,h.1,Function.update_eq_self]
  refine ⟨trivial,?_,h.2.2.1,?_⟩
  · funext a
    by_cases e : a = i
    · subst a; simp [h.2.1]
    simp [e]
  intro a b ne
  by_cases e : a = i
  · subst a
    rw [Function.update_self]
    exact h.2.2.2 b (fun e => ne (by rw [e]))
  rw [Function.update_of_ne e]

private theorem vanish {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (u : ι → ι) (inv : ∀ w, u (u w) = w) (mem : ∀ w ∈ s, u w ∈ s)
    (neg : ∀ w, f (u w) = -f w) : ∑ w ∈ s, f w = 0 := by
  apply sum_involution (fun w _ => u w)
  · intro w _; rw [neg]; ring
  · intro w _ h e
    have he := neg w
    rw [e] at he
    exact h (by linarith)
  · exact mem
  · exact fun w _ => inv w

private noncomputable def marked (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (i : Fin n) (w : Scene n m) : ℝ :=
  if i ∈ N.H then K i (core ∘ w) *
    ((if i = y then tint (w y) y else 1) * signs N.E (tint ∘ w) i) else 0

private theorem marked_prod (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (S : Finset (Fin n)) (hs : S ⊆ N.H)
    (w : Scene n m) :
    (∏ i ∈ S, marked N K i w) = (∏ i ∈ S, K i (core ∘ w)) *
    ((if y ∈ S then tint (w y) y else 1) * ∏ i ∈ S, signs N.E (tint ∘ w) i) := by
  unfold marked
  rw [prod_congr rfl (fun i hi => ite_eq_left (hs hi))]
  simp only [prod_mul_distrib,prod_ite_eq']

private theorem marked_all (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (w : Scene n m) :
    tint (w y) y * (∏ i ∈ N.H, marked N K i w) = ∏ i ∈ N.H, K i (core ∘ w) := by
  have sq (a b : Fin n) : tint (w a) b * tint (w a) b = 1 := by
    unfold tint; split <;> norm_num
  rw [marked_prod N K _ Subset.rfl,ite_eq_left N.start, signs_prod]
  have eq : (∏ e ∈ N.E,
    ((if e.1 ∈ N.H then tint (w e.1) e.2 else 1) *
    (if e.2 ∈ N.H then tint (w e.1) e.2 else 1))) = 1 := by
    apply prod_eq_one
    intro e he
    rw [ite_eq_left (N.edge e he).1,ite_eq_left (N.edge e he).2.1,sq]
  simp only [Function.comp_apply,eq,mul_one]
  rw [mul_left_comm, sq, mul_one]

private theorem not_loop (hG : Acyclic G) (N : Network G A t y) (i : Fin n) :
    (i,i) ∉ N.E := by
  obtain ⟨r,hr⟩ := hG
  exact fun h => lt_irrefl _ (hr i i (N.edge _ h).2.2.2)

private theorem marked_zero (hG : Acyclic G) (hy : y ∉ A)
    (N : Network G A t y) (K : Fin n → (Fin n → Fin m) → ℝ)
    (S : Finset (Fin n)) (ne : S ≠ N.H)
    (D : Finset (Scene n m)) (P : Scene n m → ℝ)
    (hD : ∀ i ∉ A, i ∈ N.H → ∀ j w, w ∈ D → reverseBit w i j ∈ D)
    (hP : ∀ i ∉ A, i ∈ N.H → ∀ j w, P (reverseBit w i j) = P w) :
    ∑ w ∈ D, tint (w y) y * P w * ∏ i ∈ S, marked N K i w = 0 := by
  classical
  by_cases sub : S ⊆ N.H
  case neg =>
    obtain ⟨i,hi,ni⟩ := not_subset.mp sub
    exact sum_eq_zero fun w _ => by rw [prod_eq_zero hi (by simp [marked,ni]),mul_zero]
  have nt (i) (h : i ∈ N.H) := h
  by_cases ys : y ∈ S
  · have h : ∃ e ∈ N.E, ¬ (e.1 ∈ S ↔ e.2 ∈ S) := by
      by_contra hn
      exact ne (N.connected _ sub ys fun e he => by_contra fun n => hn ⟨e,he,n⟩)
    obtain ⟨⟨i,j⟩,e,cut⟩ := h
    have ia : i ∉ A := (N.edge _ e).2.2.1
    have it : i ∈ N.H := nt i (N.edge _ e).1
    apply vanish D _ (fun w => reverseBit w i j) (fun w => (reverse_prop w i j).1) (hD i ia it j)
    intro w
    have r := reverse_prop w i j
    have yy : (y,y) ≠ (i,j) := fun h => not_loop hG N y (h.symm ▸ e)
    rw [marked_prod _ _ _ sub,marked_prod N K S sub w, hP i ia it, r.2.1, r.2.2.2 _ _ yy,
      sign_cut (bit' := tint ∘ reverseBit w i j) (bit := tint ∘ w) S e cut r.2.2.1 r.2.2.2]
    ring
  · have yt := nt y N.start
    apply vanish D _ (fun w => reverseBit w y y) (fun w => (reverse_prop w y y).1) (hD y hy yt y)
    intro w
    have r := reverse_prop w y y
    rw [marked_prod _ _ _ sub,marked_prod N K S sub w, hP y hy yt, r.2.1, r.2.2.1,ite_eq_right ys]
    have eq (i : Fin n) : signs N.E (tint ∘ reverseBit w y y) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      have h : (e.1,e.2) ≠ (y,y) := fun h => not_loop hG N y (h ▸ he)
      simp only [Function.comp_apply,r.2.2.2 _ _ h]
    simp only [eq,ys,ite_false]
    ring

private theorem marked_local (N : Network G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (i : Fin n) (w w' : Scene n m) (h : ∀ j ∈ insert i (G i), w j = w' j) :
    marked N K i w = marked N K i w' := by
  have s : signs N.E (tint ∘ w) i = signs N.E (tint ∘ w') i := by
    apply prod_congr rfl
    intro e he
    by_cases ei : i = e.1
    · rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert.mpr (Or.inl ei.symm))]
    by_cases ej : i = e.2
    · subst i
      rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert_of_mem (N.edge _ he).2.2.2)]
    simp [ei,ej]
  unfold marked
  rw [s,loc i (core ∘ w) (core ∘ w') (fun j hj => congrArg core (h j hj))]
  by_cases e : i = y
  · subst i; rw [h y (mem_insert_self _ _)]
  simp [e]

private theorem marked_bound (N : Network G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
    (bound : ∀ i w, |K i w| ≤ 1) (i : Fin n) (w : Scene n m) :
    -1 ≤ marked N K i w := by
  have abs (a b : Fin n) : |tint (w a) b| = 1 := by
    unfold tint; split <;> norm_num
  apply (abs_le.mp (show |marked N K i w| ≤ 1 from ?_)).1
  unfold marked
  split
  · rw [abs_mul,abs_mul]
    have h : |signs N.E (tint ∘ w) i| = 1 := by
      unfold signs
      rw [show ∀ (s : Finset (Fin n × Fin n)) (f : Fin n × Fin n → ℝ), |∏ i ∈ s, f i| = ∏ i ∈ s, |f i| by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s h ih => rw [prod_insert h,prod_insert h,abs_mul,ih]]
      apply prod_eq_one
      intro e _
      rw [abs_mul]
      split_ifs <;> simp [abs]
    rw [h]
    split <;> simpa [abs] using bound i (core ∘ w)
  · simp

private noncomputable def wide (M : Model G (fun _ => Fin m)) :
    Model G (fun _ => Colors n m) where
  cpt i w v := M.cpt i (core ∘ w) (core v) / Fintype.card (Shade n)
  local_ i w w' h := by rw [M.local_ _ (core ∘ w) (core ∘ w') (fun j hj => congrArg core (h j hj))]
  pos i w v := div_pos (M.pos _ _ _) (Nat.cast_pos.mpr Fintype.card_pos)
  norm i w := by
    rw [← (paint n m).sum_comp, Fintype.sum_prod_type]
    have h : (Fintype.card (Shade n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    simp only [core,Equiv.symm_apply_apply,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ h,M.norm]

private theorem core_update (w : Scene n m) (i : Fin n) (v : Colors n m) :
    core ∘ Function.update w i v = Function.update (core ∘ w) i (core v) := by
  funext j
  by_cases e : j = i <;> simp [e]

private theorem marked_norm (hG : Acyclic G) (N : Network G A t y)
    (M : Model G (fun _ => Fin m)) (K : Fin n → (Fin n → Fin m) → ℝ)
    (norm : ∀ i ∈ N.H, i ∈ A → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0)
    (i : Fin n) (w : Scene n m) :
    ∑ v, (wide M).cpt i w v * marked N K i (Function.update w i v) = 0 := by
  classical
  by_cases hi : i ∈ N.H
  case neg => simp [marked,hi]
  by_cases ha : i ∈ A ∧ i ≠ y
  · have sig (v) : signs N.E (tint ∘ Function.update w i v) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      have ni : e.1 ≠ i := ne_of_mem_of_not_mem ha.1 (N.edge e he).2.2.1 |>.symm
      simp only [Function.comp_apply,Function.update_of_ne ni]
    simp only [marked,ite_eq_left hi,ite_eq_right ha.2,sig,wide,one_mul,core_update]
    rw [← (paint n m).sum_comp,Fintype.sum_prod_type]
    simp only [core,Equiv.symm_apply_apply,sum_const,card_univ,nsmul_eq_mul]
    have nn := norm i hi ha.1 (core ∘ w)
    have hs : (Fintype.card (Shade n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    rw [← zero_mul (signs N.E (tint ∘ w) i),← nn,sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hs]
  obtain ⟨j,hj⟩ : ∃ j, (i = y ∧ j = y) ∨ ((i,j) ∈ N.E ∧ i ≠ y) := by
    by_cases e : i = y
    · exact ⟨y,Or.inl ⟨e,rfl⟩⟩
    obtain ⟨j,h⟩ := N.exit i hi (fun h => ha ⟨h,e⟩) e
    exact ⟨j,Or.inr ⟨h,e⟩⟩
  apply vanish _ _ (fun v => toggle v j) (fun v => (toggled v j).1) (fun _ _ => mem_univ _)
  intro v
  let z := Function.update w i v
  have eq : Function.update w i (toggle v j) = reverseBit z i j := by simp [reverseBit,z]
  have h := reverse_prop z i j
  have wideeq : (wide M).cpt i w (toggle v j) = (wide M).cpt i w v := by
    simp only [wide,(toggled v j).2.1]
  rw [wideeq,eq]
  change _ = -(_ * marked N K i z)
  simp only [marked,ite_eq_left hi,h.2.1]
  rcases hj with ⟨rfl,rfl⟩|⟨e,iy⟩
  · have sig : signs N.E (tint ∘ reverseBit z j j) j = signs N.E (tint ∘ z) j := by
      apply prod_congr rfl
      intro a he
      have ne : (a.1,a.2) ≠ (j,j) := fun h => not_loop hG N j (h ▸ he)
      simp only [Function.comp_apply,h.2.2.2 _ _ ne]
    rw [sig]; simp [h.2.2.1]
  · have ji : j ≠ i := fun e' => not_loop hG N i (e' ▸ e)
    have sig := sign_cut (bit' := tint ∘ reverseBit z i j) (bit := tint ∘ z) {i} e
      (by simp [ji]) h.2.2.1 h.2.2.2
    rw [prod_singleton,prod_singleton] at sig
    simp [iy,sig]

private noncomputable def tagSet (S : Finset (Fin n)) : Finset (Fin n → Shade n) :=
  univ.filter fun b => ∀ i ∈ S, b i = fun _ => false

private theorem expand_sum (S : Finset (Fin n)) (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ agree S x, f (core ∘ z)) =
      ((tagSet S).card : ℝ) * marg f S (core ∘ x) := by
  classical
  let enc := paint n m
  let tag (z : Scene n m) (i : Fin n) := (enc.symm (z i)).2
  let pack (w : Fin n → Fin m) (b : Fin n → Shade n) (i : Fin n) :=
    enc (w i,if i ∈ S then tag x i else b i)
  let unpack (z : Scene n m) (i : Fin n) := if i ∈ S then (fun _ => false) else tag z i
  have cp (w b) : core ∘ pack w b = w := by funext i; simp [core,pack,enc]
  rw [marg_eq_agree,← nsmul_eq_mul,← sum_const,← sum_product']
  apply sum_nbij' (fun z => (unpack z,core ∘ z)) (fun p => pack p.2 p.1)
  · intro z hz
    refine mem_product.mpr ⟨by simp [tagSet,unpack]; intros; simp_all,?_⟩
    exact mem_agree.mpr fun i hi => congrArg core (mem_agree.mp hz i hi)
  · intro p hp
    refine mem_agree.mpr fun i hi => ?_
    have h : p.2 i = core (x i) := mem_agree.mp (mem_product.mp hp).2 _ hi
    simp [pack,h,hi,tag,core,enc]
  · intro z hz
    funext i
    by_cases h : i ∈ S
    · simp [pack,h,tag,core,enc,mem_agree.mp hz i h]
    · simp [pack,h,tag,core,enc,unpack]
  · intro p hp
    refine Prod.ext ?_ (cp _ _)
    funext i
    have ht := (mem_product.mp hp).1
    simp only [tagSet,mem_filter,mem_univ,true_and] at ht
    by_cases h : i ∈ S
    · exact (ite_eq_left h).trans (ht i h).symm
    simp [unpack,tag,pack,h]
  · intro z _; rfl

private theorem wide_marg (M : Model G (fun _ => Fin m)) (S : Finset (Fin n))
    (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    marg (fun z => (wide M).joint z * f (core ∘ z)) S x =
      ((tagSet S).card / (Fintype.card (Shade n) : ℝ)^n) *
      marg (fun z => M.joint z * f z) S (core ∘ x) := by
  rw [marg_eq_agree,div_mul_eq_mul_div,← expand_sum, sum_div]
  apply sum_congr rfl
  intro w _
  simp only [wide,Model.joint,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,div_mul_eq_mul_div]
  rfl

private theorem expand_off (S : Finset (Fin n)) (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ off S x, f (core ∘ z)) =
      ((tagSet Sᶜ).card : ℝ) * ∑ z ∈ off S (core ∘ x), f z := by
  have h := expand_sum Sᶜ x f
  simpa [agree,off,marg] using h

private theorem projected_do (hG : Acyclic G) (M : Model G (fun _ => Fin m))
    (x : Scene n m) (D : Finset (Fin n)) (f : (Fin n → Fin m) → ℝ) :
    (∑ z, (wide M).doJoint D x z * f (core ∘ z)) =
      ∑ z, M.doJoint D (core ∘ x) z * f z := by
  let W := univ \ D
  let c := (tagSet D).card / (Fintype.card (Shade n) : ℝ)^W.card
  have expand (g : (Fin n → Fin m) → ℝ) :
      (∑ z, (wide M).doJoint D x z * g (core ∘ z)) =
        c * ∑ z, M.doJoint D (core ∘ x) z * g z := by
    let h (z : Fin n → Fin m) := (∏ i ∈ W, M.cpt i z (z i)) * g z
    have eq : (∑ z, M.doJoint D (core ∘ x) z * g z) = marg h D (core ∘ x) := by
      simp only [Model.doJoint,marg,h,W,sum_filter,ite_mul,zero_mul]
    rw [eq]
    unfold c
    rw [div_mul_eq_mul_div,← expand_sum,sum_div]
    simp only [wide,Model.doJoint,prod_div_distrib,prod_const,agree,sum_filter,h,W,
      ite_mul,zero_mul,div_mul_eq_mul_div]
    rfl
  have one := expand (fun _ => 1)
  simp only [mul_one, Model.sum_doJoint _ hG] at one
  rw [expand,← one,one_mul]

private theorem projected_adjust (M : Model G (fun _ => Fin m))
    (x : Scene n m) (ha : t ∉ A) (hab : Disjoint A B) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ off (A ∪ B) x, cond (wide M).joint A ∅ z *
      (cond (wide M).joint B ∅ z * f (core ∘ z))) =
    ∑ z ∈ off (A ∪ B) (core ∘ x), cond M.joint A ∅ z *
      (cond M.joint B ∅ z * f z) := by
  let r (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n
  let c := (r (A ∪ ∅) / r ∅) * (r (B ∪ ∅) / r ∅) *
    (tagSet (A ∪ B)ᶜ).card
  have wc (z : Scene n m) (U V : Finset (Fin n)) :
      cond (wide M).joint U V z = r (U ∪ V) / r V * cond M.joint U V (core ∘ z) := by
    have e (S : Finset (Fin n)) : marg (wide M).joint S z = r S * marg M.joint S (core ∘ z) := by
      simpa only [mul_one] using wide_marg M S z (fun _ => 1)
    rw [cond,cond,e,e,div_mul_div_comm]
  have expand (g : (Fin n → Fin m) → ℝ) :
      (∑ z ∈ off (A ∪ B) x, cond (wide M).joint A ∅ z *
        (cond (wide M).joint B ∅ z * g (core ∘ z))) =
      c * ∑ z ∈ off (A ∪ B) (core ∘ x), cond M.joint A ∅ z *
        (cond M.joint B ∅ z * g z) := by
    unfold c
    rw [mul_assoc _ ((tagSet (A ∪ B)ᶜ).card : ℝ),← expand_off, mul_sum]
    apply sum_congr rfl
    intro z _
    rw [wc,wc]
    ring
  have one := expand (fun _ => 1)
  simp only [mul_one,weight_sum _ (joint_pos _) ha hab] at one
  rw [expand,← one,one_mul]

/-- A family of necessary moment identities, indexed by connected sets
of tables in the outcome component. K is arbitrary on internal nodes
and conditionally centered at the marked nodes in V. If the treatment
is marked, the corresponding term under intervention is zero. -/
theorem network_identity (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ (insert t (R 2 ∪ R 3)) → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (insert t (R 2 ∪ R 3)) z /
        marg M.joint (insert t (R 2 ∪ R 3)) z))) =

      if t ∈ N.H then 0 else ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w := by
  classical
  obtain ⟨ty,ta,_,ya',yb,ab⟩ := apart hr
  have ya : y ∉ (insert t (R 2 ∪ R 3)) := by simp [Ne.symm ty,ya',yb]
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := marked N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply marked_local N loc
    intro j hj
    by_cases e : j = i
    · subst j; simp
    rw [Function.update_of_ne e,Function.update_of_ne e,h j ((mem_insert.mp hj).resolve_left e)]
  have inv (i j : Fin n) (w : Scene n m) (a : Fin n) :
      (wide M).cpt a (reverseBit w i j) (reverseBit w i j a) = (wide M).cpt a w (w a) := by
    have e := (reverse_prop w i j).2.1
    have h : core (reverseBit w i j a) = core (w a) := congrFun e a
    simp only [wide,e,h]
  have zero (S : Finset (Fin n)) (ne : S ≠ N.H) (v : Scene n m) :
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2 ∪ R 3)) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)

  let D : Finset (Fin n) := {t}
  have hd (W : Model G (fun _ => Colors n m)) :
      (∑ w, g (w y) * W.doJoint {t} z w) = ∑ w, g (w y) * W.doJoint D z w := rfl
  have target (S : Finset (Fin n)) (_ : Disjoint S D) (ne : S ≠ N.H) :
      ∑ w, g (w y) * (wide M).doJoint D z w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S ne _ _ (fun _ _ _ _ _ _ => mem_univ _)
    intro i ni it j w
    have h : (∀ a ∈ D, reverseBit w i j a = z a) ↔ ∀ a ∈ D, w a = z a :=
      forall₂_congr fun a ha => by
        rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ D from fun h => ni (mem_insert.mpr (Or.inl (mem_singleton.mp h)))))]
    simp only [Model.doJoint,h,inv]
    split <;> rfl
  have e := test_transfer hr hv (wide M) g z N.H L ll (marked_norm hG N M K norm)
    (fun i w v => marked_bound N bound i _) D hd zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,marked_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) (insert t (R 2 ∪ R 3)) u / marg (wide M).joint (insert t (R 2 ∪ R 3)) u =
        marg (fun w => M.joint w * k w) (insert t (R 2 ∪ R 3)) (core ∘ u) / marg M.joint (insert t (R 2 ∪ R 3)) (core ∘ u) := by
    have h := wide_marg M (insert t (R 2 ∪ R 3)) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio,projected_do hG] at e
  rw [projected_adjust M z ta ab (fun v => marg (fun w => M.joint w * k w) (insert t (R 2 ∪ R 3)) v /
    marg M.joint (insert t (R 2 ∪ R 3)) v),zx] at e

  simpa only [D,disjoint_singleton_right,ite_not] using e
-- Products of tests permit a different coordinate to center each marked row.
private abbrev Vec (n m : ℕ) := Fin n → Fin m

private structure Test (G : Graph (Fin n)) where
  k : ℕ
  M : Model G (fun _ => Fin k)
  x : Vec n k
  K : Fin n → Vec n k → ℝ
  loc : ∀ i z w, (∀ j ∈ insert i (G i), z j = w j) → K i z = K i w
  bd : ∀ i z, |K i z| ≤ 1

private def Center (P : Test G) (a : Fin n) :=
  ∀ z, ∑ v, P.M.cpt a z v * P.K a (Function.update z a v) = 0

private noncomputable def lhsV (H A B : Finset (Fin n)) (t : Fin n) (P : Test G) :=
  ∑ z ∈ off (A ∪ B) P.x, cond P.M.joint A ∅ z * (cond P.M.joint B ∅ z *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) (insert t (A ∪ B)) z / marg P.M.joint (insert t (A ∪ B)) z))

private noncomputable def rhsV (H D : Finset (Fin n)) (P : Test G) :=
  ∑ w, P.M.doJoint D P.x w * ∏ i ∈ H, P.K i w

private noncomputable def zipVal (m k : ℕ) := Fintype.equivFin (Fin m × Fin k)
private abbrev Zip (m k : ℕ) := Fin (Fintype.card (Fin m × Fin k))
variable {k : ℕ}

private noncomputable def fstV (w : Fin n → Zip m k) : Vec n m :=
  fun i => ((zipVal m k).symm (w i)).1
private noncomputable def sndV (w : Fin n → Zip m k) : Vec n k :=
  fun i => ((zipVal m k).symm (w i)).2
private noncomputable def zipV (u : Vec n m) (v : Vec n k) : Fin n → Zip m k :=
  fun i => zipVal m k (u i,v i)

private theorem fz (u : Vec n m) (v : Vec n k) : fstV (zipV u v) = u := by
  funext i; simp [fstV,zipV]
private theorem sz (u : Vec n m) (v : Vec n k) : sndV (zipV u v) = v := by
  funext i; simp [sndV,zipV]

private theorem zipSum (x : Fin n → Zip m k) (S : Finset (Fin n))
    (f : Vec n m → ℝ) (g : Vec n k → ℝ) :
    marg (fun w => f (fstV w) * g (sndV w)) S x =
    marg f S (fstV x) * marg g S (sndV x) := by
  simp only [marg_eq_agree, sum_mul_sum]
  rw [← sum_product']
  symm
  apply sum_nbij' (fun z => zipV z.1 z.2) (fun w => (fstV w,sndV w))
  · rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := mem_product.mp h; dsimp only at hu hv
    refine mem_agree.mpr fun i hi => ?_
    simp only [zipV,mem_agree.mp hu i hi,mem_agree.mp hv i hi,fstV,sndV,
      Prod.mk.eta,Equiv.apply_symm_apply]
  · intro w h
    refine mem_product.mpr ⟨mem_agree.mpr ?_,mem_agree.mpr ?_⟩ <;>
      intro i hi <;> simp [fstV,sndV,mem_agree.mp h i hi]
  · rintro ⟨u,v⟩ _
    simp [fz,sz]
  · intro w _
    funext i; simp [zipV,fstV,sndV]
  · rintro ⟨u,v⟩ _
    simp [fz,sz]

private theorem zipOne (f : Fin m → ℝ) (g : Fin k → ℝ) :
    (∑ v : Zip m k, f ((zipVal m k).symm v).1 * g ((zipVal m k).symm v).2) =
    (∑ v, f v) * ∑ v, g v := by
  rw [← Equiv.sum_comp (zipVal m k)]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,← mul_sum,← sum_mul]

private noncomputable abbrev pairTest (P Q : Test G) : Test G where
  k := Fintype.card (Fin P.k × Fin Q.k)
  M := {
    cpt := fun i z v => P.M.cpt i (fstV z) ((zipVal P.k Q.k).symm v).1 *
      Q.M.cpt i (sndV z) ((zipVal P.k Q.k).symm v).2
    local_ := by
      intro i z w h
      rw [P.M.local_ i (fstV z) (fstV w) (by intro j hj; simp [fstV,h j hj]),
        Q.M.local_ i (sndV z) (sndV w) (by intro j hj; simp [sndV,h j hj])]
    pos := fun _ _ _ => mul_pos (P.M.pos _ _ _) (Q.M.pos _ _ _)
    norm := by
      intro i z
      rw [zipOne, P.M.norm,Q.M.norm,one_mul]
  }
  x := zipV P.x Q.x
  K := fun i z => P.K i (fstV z) * Q.K i (sndV z)
  loc := by
    intro i z w h
    rw [P.loc i (fstV z) (fstV w) (by intro j hj; simp [fstV,h j hj]),
      Q.loc i (sndV z) (sndV w) (by intro j hj; simp [sndV,h j hj])]
  bd := by
    intro i z
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (P.bd _ _)).trans (Q.bd _ _)

private theorem pair_center (P Q : Test G) (a) (h : Center P a ∨ Center Q a) :
    Center (pairTest P Q) a := by
  intro z
  change Fin n → Zip P.k Q.k at z
  have ef (v : Zip P.k Q.k) :
      fstV (Function.update z a v) =
      Function.update (fstV z) a ((zipVal P.k Q.k).symm v).1 := by
    funext j
    by_cases hj : j = a <;> simp [hj,fstV]
  have eg (v : Zip P.k Q.k) :
      sndV (Function.update z a v) =
      Function.update (sndV z) a ((zipVal P.k Q.k).symm v).2 := by
    funext j
    by_cases hj : j = a <;> simp [hj,sndV]
  simp only [pairTest,ef,eg]
  refine Eq.trans ?_ ((zipOne
    (fun v => P.M.cpt a (fstV z) v * P.K a (Function.update (fstV z) a v))
    (fun v => Q.M.cpt a (sndV z) v * Q.K a (Function.update (sndV z) a v))).trans ?_)
  · apply sum_congr rfl; intros; ring
  rcases h with h|h
  · rw [h,zero_mul]
  · rw [h,mul_zero]

private theorem pair_lhs (P Q : Test G) (H : Finset (Fin n)) :
    lhsV H A B t (pairTest P Q) = lhsV H A B t P * lhsV H A B t Q := by
  let f (U : Test G) (z : Vec n U.k) :=
    cond U.M.joint A ∅ z * (cond U.M.joint B ∅ z *
      (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) (insert t (A ∪ B)) z / marg U.M.joint (insert t (A ∪ B)) z))
  have e (U : Test G) : lhsV H A B t U = marg (f U) (A ∪ B)ᶜ U.x := by
    unfold lhsV marg off
    simp [f,marg]
  have val (w : Fin n → Zip P.k Q.k) :
      (pairTest P Q).M.joint w = P.M.joint (fstV w) * Q.M.joint (sndV w) := by
    simp only [Model.joint,prod_mul_distrib,fstV,sndV]
  have mv (S) (w : Fin n → Zip P.k Q.k) :
      marg (pairTest P Q).M.joint S w =
      marg P.M.joint S (fstV w) * marg Q.M.joint S (sndV w) := by
    rw [← zipSum]
    exact congrArg (fun g => marg g S w) (funext val)
  have mk (w : Fin n → Zip P.k Q.k) :
      marg (fun z => (pairTest P Q).M.joint z * ∏ i ∈ H, (pairTest P Q).K i z) (insert t (A ∪ B)) w =
      marg (fun z => P.M.joint z * ∏ i ∈ H, P.K i z) (insert t (A ∪ B)) (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) (insert t (A ∪ B)) (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g (insert t (A ∪ B)) w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib]
    ring
  have eq : f (pairTest P Q) = fun z => f P (fstV z) * f Q (sndV z) := by
    funext z
    simp only [f,cond,mv,mk,← div_mul_div_comm]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

private theorem pair_rhs (P Q : Test G) (H D : Finset (Fin n)) :
    rhsV H D (pairTest P Q) = rhsV H D P * rhsV H D Q := by
  let g (U : Test G) (z : Vec n U.k) :=
    (∏ i ∈ univ \ D, U.M.cpt i z (z i)) * ∏ i ∈ H, U.K i z
  have e (U : Test G) : rhsV H D U = marg (g U) D U.x := by
    simp only [rhsV,Model.doJoint,marg,g,sum_filter,ite_mul,zero_mul]
  have eq : g (pairTest P Q) = fun z => g P (fstV z) * g Q (sndV z) := by
    funext z
    simp only [g,pairTest,prod_mul_distrib,fstV,sndV]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

private def Muted (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → lhsV H A B t P = 0

/- Products of models let us impose each centering condition in a separate
coordinate. Unless some single marked row always gives zero, cancellation
of the product yields the identity for arbitrary tests. -/
private theorem tensor_reduction (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (hn : ∀ a ∈ N.H ∩ (insert t (R 2 ∪ R 3)), ¬ Muted G N.H (R 2) (R 3) t a)
    (P : Test G) :
    lhsV N.H (R 2) (R 3) t P =
      if t ∈ N.H then 0 else rhsV N.H {t} P := by
  let L := lhsV (G := G) N.H (R 2) (R 3) t
  let J := fun U : Test G => if t ∈ N.H then 0 else rhsV N.H {t} U
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ (insert t (R 2 ∪ R 3))) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨P.k,P.M,P.x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,?_,by simp⟩
      have eq : L Q = 1 := by
        have h (x) : marg P.M.joint (insert t (R 2 ∪ R 3)) x / marg P.M.joint (insert t (R 2 ∪ R 3)) x = 1 :=
          div_self (positive_margin _ _ _).ne'
        simp only [L,Q,lhsV,prod_const_one,mul_one,h]
        exact weight_sum _ (joint_pos _) (apart hr).2.1 (apart hr).2.2.2.2.2 P.x
      exact eq ▸ one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [pair_lhs]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl
  have ok (U : Test G) (c : ∀ a ∈ N.H ∩ (insert t (R 2 ∪ R 3)), Center U a) : L U = J U :=
    network_identity hG hr hv N U.M U.x U.K U.loc U.bd
      (fun i hi ha => c i (mem_inter.mpr ⟨hi,ha⟩))
  have e := ok (pairTest P Q) fun a ha => pair_center P Q a (Or.inr (cq a ha))
  have eq := ok Q cq
  unfold L J at e eq
  rw [pair_lhs] at e
  by_cases ht : t ∈ N.H
  · simp only [ite_eq_left ht] at eq
    exact (nq eq).elim
  simp only [ite_eq_right ht, pair_rhs] at e eq ⊢
  rw [← eq] at e
  exact mul_right_cancel₀ nq e


end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
private abbrev State (n : ℕ) := Fin n → Fin 4
private theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

private abbrev Tables (n m : ℕ) := Fin n → (Fin n → Fin m) → Fin m → ℝ

private def LocalTables (G : Graph (Fin n)) (P : Tables n m) : Prop :=
  ∀ i w w', (∀ j ∈ G i, w j = w' j) → P i w = P i w'

private noncomputable def law (P : Tables n m) (w : Fin n → Fin m) : ℝ := ∏ i, P i w (w i)

private def Normal (G : Graph (Fin n)) (P : Tables n m) : Prop :=
  LocalTables G P ∧ (∀ i z v, 0 ≤ P i z v) ∧ ∀ i z, ∑ v, P i z v = 1

private noncomputable def segment (P Q : Tables n m) (s : ℝ) : Tables n m :=
  fun i z v => (1-s) * P i z v + s * Q i z v

private def Algebraic (f : Tables n m → ℝ) :=
  ∀ P Q, Pol (fun s => f (segment P Q s))

private theorem alg_margin (S : Finset (Fin n)) (x : Vec n m) :
    Algebraic (fun P => marg (law P) S x) := by
  intro P Q
  apply pol_sum _ (fun w s => law (segment P Q s) w)
  intro w
  apply pol_prod _ (fun i s => segment P Q s i w (w i))
  intro i
  refine ⟨1,fun _ => ⟨_,deg_const 0 (Q i w (w i) - P i w (w i)),?_⟩⟩
  intro s; unfold segment; ring

private theorem alg_mul {f g : Tables n m → ℝ} (hf : Algebraic f) (hg : Algebraic g) :
    Algebraic (fun P => f P * g P) :=
  fun _ _ => pol_mul (hf _ _) (hg _ _)

private theorem alg_sub {f g : Tables n m → ℝ} (hf : Algebraic f) (hg : Algebraic g) :
    Algebraic (fun P => f P - g P) := by
  intro P Q
  simpa only [neg_one_mul,sub_eq_add_neg] using
    pol_add (hf P Q) (pol_mul (show Pol (fun _ => -1) from ⟨0,deg_const 0 _⟩) (hg P Q))

private theorem pol_zero {f : ℝ → ℝ} (h : Pol f)
    (zero : ∀ x, 0 < x → x < 1 → f x = 0) : ∀ x, f x = 0 := by
  obtain ⟨k,h⟩ := h
  exact fun x => congrFun (deg_eq h (deg_const k 0) zero_lt_one zero) x

private theorem pol_cancel {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g)
    (h : ∀ x, f x * g x = 0) (h₀ : f 0 ≠ 0) : ∀ x, g x = 0 := by
  obtain ⟨k,hk⟩ := hg
  suffices aux : ∀ (k : ℕ) (g : ℝ → ℝ), Degree k g →
      (∀ x, f x * g x = 0) → ∀ x, g x = 0 from aux k g hk h
  intro l
  induction l with
  | zero =>
    intro g d z x
    rw [d x 0]
    exact (mul_eq_zero.mp (z 0)).resolve_left h₀
  | succ l ih =>
    intro g d z x
    obtain ⟨p,hp,e⟩ := d 0
    have gz := (mul_eq_zero.mp (z 0)).resolve_left h₀
    have eq (y) : g y = y * p y := by simpa [gz] using e y
    have pp : ∀ y, f y * p y = 0 := by
      apply pol_zero (pol_mul hf ⟨l,hp⟩)
      intro y hy _
      apply mul_left_cancel₀ hy.ne'
      rw [mul_left_comm,← eq,z,mul_zero]
    rw [eq, ih p hp pp, mul_zero]

private theorem algebraic_exists (hm : 0 < m) {ι : Type} (S : Finset ι)
    (f : ι → Tables n m → ℝ) (hf : ∀ i, Algebraic (f i))
    (wit : ∀ i ∈ S, ∃ P, Normal G P ∧ f i P ≠ 0) :
    ∃ M : Model G (fun _ => Fin m), ∀ i ∈ S, f i M.cpt ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    let M : Model G (fun _ => Fin m) := {
      cpt := fun _ _ _ => 1 / m
      local_ := by intros; rfl
      pos := by intros; exact one_div_pos.mpr hp
      norm := by intros; simp [hp.ne']
    }
    exact ⟨M,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨M,ok⟩ := ih (fun j hj => wit j (mem_insert_of_mem hj))
    obtain ⟨Q,⟨lq,pq,nq⟩,nzQ⟩ := wit i (mem_insert_self _ _)
    let F (s : ℝ) := ∏ j ∈ S, f j (segment M.cpt Q s)
    let g (s : ℝ) := f i (segment M.cpt Q s)
    have pf : Pol F := pol_prod _ _ (fun j => hf j M.cpt Q)
    have pg : Pol g := hf _ M.cpt Q
    have nz : F 0 ≠ 0 := by
      have e : segment M.cpt Q 0 = M.cpt := by funext i w v; simp [segment]
      unfold F; rw [e]
      exact prod_ne_zero_iff.mpr ok
    have ng : g 1 ≠ 0 := by
      have e : segment M.cpt Q 1 = Q := by funext i w v; simp [segment]
      unfold g; rw [e]; exact nzQ
    by_contra h
    apply ng
    refine pol_cancel pf pg (pol_zero (pol_mul pf pg) ?_) nz 1
    intro s hs he
    let W : Model G (fun _ => Fin m) := {
      cpt := segment M.cpt Q s
      local_ := by intro i w z e; funext v; simp only [segment,M.local_ i w z e,lq i w z e]
      pos := fun j w v => add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr he) (M.pos _ _ _)) (mul_nonneg hs.le (pq _ _ _))
      norm := by
        intro j w
        simp only [segment,sum_add_distrib,← mul_sum,M.norm,nq]
        ring
    }
    by_contra hn
    apply h
    refine ⟨W,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact right_ne_zero_of_mul hn
    exact prod_ne_zero_iff.mp (show F s ≠ 0 from left_ne_zero_of_mul hn) _ hj

private theorem colored_support {X Y Z : Finset (Fin n)} (yz : Disjoint Y Z) (h : ¬ DSep G X Y Z)
    (x u d : Vec n m) (dv : ∀ i, d i ≠ x i ∧ d i ≠ u i)
    (dif : ∀ i ∉ Z, x i ≠ u i) :
    ∃ P : Tables n m, Normal G P ∧
      0 < law P x ∧ 0 < law P u ∧
      ∀ w, (∀ i ∈ X, w i = x i) → (∀ i ∈ Y, w i = u i) →
        (∀ i ∈ Z, w i = x i ∨ w i = u i) →
        marg (law P) (X ∪ Y ∪ Z) w = 0 := by
  classical
  let ok (i : Fin n) (w : Vec n m) (v : Fin m) :=
    v = d i ∨ (v = x i ∧ ∀ j ∈ G i, w j = x j) ∨
      (v = u i ∧ ∀ j ∈ G i, w j = u j)
  let f (i w v) : ℝ := if ok i w v then 1 else 0
  let c (i w) := ∑ v, f i w v
  let P : Tables n m := fun i w v => f i w v / c i w
  have nn (i w v) : 0 ≤ f i w v := by unfold f; split <;> simp
  have cp (i w) : 0 < c i w := by
    apply lt_of_lt_of_le _ (single_le_sum (f := f i w) (fun _ _ => nn _ _ _) (mem_univ (d i)))
    simp [f,ok]
  have norm : Normal G P := by
    refine ⟨?_,fun i w v => div_nonneg (nn _ _ _) (cp _ _).le,?_⟩
    · intro i w z he
      have e : f i w = f i z := by
        funext v
        have eq (s : Vec n m) : (∀ j ∈ G i, w j = s j) ↔ (∀ j ∈ G i, z j = s j) :=
          forall₂_congr fun j hj => by rw [he j hj]
        simp only [f,ok,eq]
      funext v
      simp only [P,c,e]
    · intro i z
      simp only [P,← sum_div]
      exact div_self (cp _ _).ne'
  have pos (w) (h : ∀ i, ok i w (w i)) : 0 < law P w :=
    prod_pos fun i _ => div_pos (by simp [f,h]) (cp _ _)
  refine ⟨P,norm,pos x (fun i => Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)),
    pos u (fun i => Or.inr (Or.inr ⟨rfl,fun _ _ => rfl⟩)),?_⟩
  intro w hx hy hz
  rw [marg_eq_agree]
  refine sum_eq_zero fun v hv => ?_
  have vw := mem_agree.mp hv
  have xx (i) (hi : i ∈ X) := (vw i (mem_union_left _ (mem_union_left _ hi))).trans (hx i hi)
  have yy (i) (hi : i ∈ Y) := (vw i (mem_union_left _ (mem_union_right _ hi))).trans (hy i hi)
  by_contra hn
  have fits (i) : ok i v (v i) := by
    by_contra he
    exact hn (prod_eq_zero (mem_univ i) (by simp [P,f,he]))
  have nd : ∀ i ∈ ancestors G (X ∪ Y ∪ Z), v i ≠ d i := by
    apply back_prop
    · intro i hi
      rcases mem_union.mp hi with h|h
      · rcases mem_union.mp h with h|h
        · rw [xx i h]; exact (dv i).1.symm
        rw [yy i h]; exact (dv i).2.symm
      rw [vw i (mem_union_right _ h)]
      exact (hz i h).elim (fun e => e.symm ▸ (dv i).1.symm) (fun e => e.symm ▸ (dv i).2.symm)
    intro i hi j hj
    rcases (fits i).resolve_left hi with h|h
    · rw [h.2 _ hj]; exact (dv j).1.symm
    rw [h.2 _ hj]; exact (dv j).2.symm
  apply h
  apply sep_coloring (fun i => i ∈ X ∨ (i ∉ Z ∧ v i = x i))
  · exact fun i hi => Or.inl hi
  · intro i hi
    rintro (hx|⟨nz,e⟩)
    · exact dif i (disjoint_left.mp yz hi) ((xx i hx).symm.trans (yy i hi))
    exact dif i nz (e.symm.trans (yy i hi))
  intro c hc i hi ni j hj nj
  have step (k) (_hk : k ∈ insert c (G c)) (nk : k ∉ Z) :
      (k ∈ X ∨ (k ∉ Z ∧ v k = x k)) ↔ v k = x k :=
    ⟨fun e => e.elim (xx k) And.right,fun e => Or.inr ⟨nk,e⟩⟩
  rw [step i hi ni,step j hj nj]
  have all (s : Vec n m) (h : v c = s c ∧ ∀ j ∈ G c, v j = s j) :
      ∀ k ∈ insert c (G c), v k = s k := by
    intro k hk
    rcases mem_insert.mp hk with rfl|e
    · exact h.1
    exact h.2 k e
  rcases (fits c).resolve_left (nd _ hc) with h|h
  · exact iff_of_true (all _ h _ hi) (all _ h _ hj)
  rw [all _ h _ hi,all _ h _ hj]
  exact iff_of_false (dif i ni).symm (dif j nj).symm

private theorem normal_law {P : Tables n m} (hn : Normal G P)
    {x : Vec n m} (hx : 0 < law P x) (S : Finset (Fin n)) :
    0 < marg (law P) S x :=
  marg_pos (fun w => prod_nonneg fun i _ => hn.2.1 i w _) S hx

private theorem contrast {X Y Z : Finset (Fin n)}
    (xy : Disjoint X Y) (_xz : Disjoint X Z) (yz : Disjoint Y Z)
    (h : ¬ DSep G X Y Z) :
    ∃ (P : Tables n 4) (w : State n), Normal G P ∧
      0 < marg (law P) (X ∪ Z) w ∧
      0 < marg (law P) (Y ∪ Z) w ∧
      marg (law P) (X ∪ Y ∪ Z) w = 0 := by
  let x : State n := fun _ => 0
  let u : State n := fun i => if i ∈ Z then 0 else 1
  let d : State n := fun _ => 3
  obtain ⟨P,np,px,pu,zero⟩ := colored_support yz h x u d
    (by intro i; simp [x,u,d]; split <;> decide)
    (by intro i ni; simp only [x,u,ite_eq_right ni]; decide)
  let w : State n := fun i => if i ∈ Y then 1 else 0
  have hx (i) (hi : i ∈ X) : w i = x i := ite_eq_right (disjoint_left.mp xy hi)
  have hy (i) (hi : i ∈ Y) : w i = u i := by simp [w,u,hi,disjoint_left.mp yz hi]
  have hz (i) (hi : i ∈ Z) : w i = x i := ite_eq_right (disjoint_right.mp yz hi)
  refine ⟨P,w,np,?_,?_,zero w hx hy (fun _ hi => Or.inl (hz _ hi))⟩
  · rw [marg_congr (law P) _ (z := w) (z' := x)
      (fun i hi => (mem_union.mp hi).elim (hx i) (hz i))]
    exact normal_law np px _
  rw [marg_congr (law P) _ (z := w) (z' := u)
    (fun i hi => (mem_union.mp hi).elim (hy i) (fun h => by simp [w,u,h,disjoint_right.mp yz h]))]
  exact normal_law np pu _

private theorem sub_ac {J : Graph (Fin n)} (hG : Acyclic G) (s : J.Sub G) : Acyclic J := by
  obtain ⟨r,h⟩ := hG
  exact ⟨r, fun i j e => h i j (s _ e)⟩

private theorem completeSep {X Y Z : Finset (Fin n)}
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (h : ∀ (M : Model G (fun _ => Fin 4)) (w : State n),
      cond M.joint X (Y ∪ Z) w = cond M.joint X Z w) : DSep G X Y Z := by
  by_contra ne
  obtain ⟨P,w,pn,l,r,z⟩ := contrast xy xz yz ne
  let f (Q : Tables n 4) :=
    marg (law Q) (X ∪ Y ∪ Z) w * marg (law Q) Z w -
    marg (law Q) (X ∪ Z) w * marg (law Q) (Y ∪ Z) w
  have a : Algebraic f :=
    alg_sub (alg_mul (alg_margin _ _) (alg_margin _ _)) (alg_mul (alg_margin _ _) (alg_margin _ _))
  obtain ⟨M,hm⟩ := algebraic_exists (G := G) (by decide : 0 < 4) ({0} : Finset ℕ)
    (fun _ => f) (fun _ => a) (fun _ _ => ⟨P,pn,by
      simp only [f,z,zero_mul,zero_sub,neg_ne_zero]; exact (mul_pos l r).ne'⟩)
  apply hm 0 (mem_singleton_self _)
  have eq := h M w
  rw [cond,cond,← union_assoc,div_eq_div_iff (positive_margin _ _ _).ne'
    (positive_margin _ _ _).ne'] at eq
  exact sub_eq_zero.mpr eq

private theorem moral_region (G : Graph (Fin n)) {X Y Z : Finset (Fin n)}
    (hd : DSep G X Y Z) :
    ∃ P : Fin n → Prop, (∀ i ∈ X, i ∉ Z → P i) ∧ (∀ i ∈ Y, i ∉ Z → ¬ P i) ∧
    (∀ c ∈ ancestors G (X ∪ Y ∪ Z),
     ∀ i ∈ insert c (G c), i ∉ Z → ∀ j ∈ insert c (G c), j ∉ Z → P i → P j) := by
  let S := ancestors G (X ∪ Y ∪ Z)
  let L := addNeighbours G S Z
  let R := L^[n] (X \ Z)
  have hr : L R = R := inflate_iterate_fixed L (fun _ => subset_union_left) _
  have hx : X \ Z ⊆ R := by
    have hh (k : ℕ) : X \ Z ⊆ L^[k] (X \ Z) := by
      induction k with
      | zero => exact Subset.rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans subset_union_left
    exact hh n
  have hy : Disjoint R (Y \ Z) := by simpa only [DSepDir, Fintype.card_fin] using hd.1
  refine ⟨fun i => i ∈ R,fun i h hz => hx (mem_sdiff.mpr ⟨h,hz⟩),
    fun i hi hz hr => disjoint_left.mp hy hr (mem_sdiff.mpr ⟨hi,hz⟩),?_⟩
  intro c hc i hi _ j hj jz hir
  by_cases he : i = j
  · exact he ▸ hir
  rw [← hr]
  simp only [L, addNeighbours, mem_union, mem_filter, mem_univ, true_and]
  have hu : insert c (G c) ⊆ S :=
    insert_subset hc (fun _ e => ancestors_parent_closed G _ hc e)
  refine Or.inr ⟨jz,i,hir,hu hi,hu hj,?_⟩
  rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
  · exact (he rfl).elim
  · exact Or.inl hj
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr ⟨c,hc,hi,hj⟩)

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}

private def scope (G : Graph (Fin n)) (H : Finset (Fin n)) :=
  H.biUnion fun c => insert c (G c)
private theorem in_scope {i : Fin n} : i ∈ scope G H ↔ ∃ c ∈ H, i ∈ insert c (G c) :=
  mem_biUnion
private theorem self_scope : H ⊆ scope G H :=
  fun i hi => in_scope.mpr ⟨i,hi,mem_insert_self _ _⟩


/- On a fixed treatment slice the density ratio is P(A) P(B) / P(T,A,B). -/
private noncomputable def bias (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (t : Fin n) (w : Vec n m) :=
  marg M.joint A w * marg M.joint B w / marg M.joint (insert t (A ∪ B)) w

private theorem mass_identity (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (P : Test G) :
    lhsV H A B t P =
    marg (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w) {t} P.x := by
  classical
  have dis : Disjoint (A ∪ B) ({t} : Finset _) := by simp [ta,tb]
  have splitM (f : Vec n P.k → ℝ) (S : Finset (Fin n)) (hs : t ∉ S) :
      ∑ z ∈ off S P.x, marg f (insert t S) z = marg f {t} P.x := by
    induction S using Finset.induction_on with
    | empty => simp [off_empty]
    | @insert a S ha ih =>
      obtain ⟨e,nt⟩ := not_or.mp (mt mem_insert.mpr hs)
      rw [sum_off_insert ha,insert_comm t a]
      simp only [sum_marg_insert f (show a ∉ insert t S by simp [ha,Ne.symm e]), ih nt]
  rw [← splitM (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w) (A ∪ B) (by simp [ta,tb]),lhsV]
  apply sum_congr rfl
  intro z hz
  let V := insert t (A ∪ B)
  have eq (w : Vec n P.k) (hw : w ∈ agree V z) : bias P.M A B t w = bias P.M A B t z := by
    have e (S : Finset (Fin n)) (s : S ⊆ V) : marg P.M.joint S w = marg P.M.joint S z :=
      marg_congr _ _ fun _ hi => mem_agree.mp hw _ (s hi)
    rw [bias,bias,e A (subset_union_left.trans (subset_insert _ _)),
      e B (subset_union_right.trans (subset_insert _ _)), e V Subset.rfl]
  have norm : marg P.M.joint ∅ z = 1 := by
    rw [marg_empty,← P.M.doJoint_empty z,P.M.sum_doJoint hG]
  rw [marg_eq_agree (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w)]
  rw [sum_congr rfl (fun w hw => congrArg ((P.M.joint w * ∏ i ∈ H, P.K i w) * ·) (eq w hw)),
    ← sum_mul,← marg_eq_agree,cond,cond,union_empty,union_empty,norm,div_one,div_one]
  unfold V bias
  ring

private theorem sep_out {X Y Z : Finset (Fin n)}
    (sub : ∀ i j, j ∈ J i → i ∈ U ∧ j ∈ U)
    (u : X ⊆ U) (v : Disjoint Y U) : DSep J X Y Z := by
  refine sep_coloring (· ∈ U) (fun _ h => u h) (fun _ h => disjoint_left.mp v h) ?_
  intro c _ i hi _ j hj _
  have step (i) (hi : i ∈ insert c (J c)) : i ∈ U ↔ c ∈ U := by
    rcases mem_insert.mp hi with rfl|e
    · rfl
    exact iff_of_true (sub _ _ e).2 (sub _ _ e).1
  exact (step _ hi).trans (step _ hj).symm

private theorem bias_congr (hJ : Acyclic J) (M : Model J (fun _ => Fin m))
    (sub : ∀ i j, j ∈ J i → i ∈ U ∧ j ∈ U) (_tu : t ∈ U)
    (ab : Disjoint A B) (_tb : t ∉ B)
    {x z : Vec n m} (e : ∀ i ∈ U, x i = z i) : bias M A B t x = bias M A B t z := by
  let L := A
  have part (S : Finset (Fin n)) (w : Vec n m) :
      marg M.joint S w = marg M.joint (S ∩ U) w * marg M.joint (S \ U) w := by
    have ds : DSep J (S ∩ U) (S \ U) ∅ := sep_out sub inter_subset_right
      (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
    have h := globalMarkov hJ M ds w
    have norm : marg M.joint ∅ w = 1 := by rw [marg_empty,← M.doJoint_empty w,M.sum_doJoint hJ]
    rw [cond,cond,union_empty,union_empty,norm,div_one,show S ∩ U ∪ S \ U = S by ext; simp] at h
    exact (div_eq_iff (positive_margin _ _ _).ne').mp h
  have red (w : Vec n m) : bias M A B t w =
      marg M.joint (L ∩ U) w * marg M.joint (B ∩ U) w / marg M.joint (insert t (L ∪ B) ∩ U) w := by
    have ds : DSep J (L \ U) (B \ U) ∅ := by
      apply sep_coloring (· ∈ L \ U) (fun _ h => h)
      · exact fun i hi hh => disjoint_left.mp ab
          (mem_sdiff.mp hh).1 (mem_sdiff.mp hi).1
      intro c _ i hi _ j hj _
      have step (i) (hi : i ∈ insert c (J c)) : i ∈ L \ U ↔ c ∈ L \ U := by
        rcases mem_insert.mp hi with rfl|h
        · rfl
        exact iff_of_false (fun h' => (mem_sdiff.mp h').2 (sub _ _ h).2)
          (fun h' => (mem_sdiff.mp h').2 (sub _ _ h).1)
      exact (step _ hi).trans (step _ hj).symm
    have h := globalMarkov hJ M ds w
    have norm : marg M.joint ∅ w = 1 := by rw [marg_empty,← M.doJoint_empty w,M.sum_doJoint hJ]
    rw [cond,cond,union_empty,union_empty,norm,div_one,← union_sdiff_distrib] at h
    change marg M.joint L w * marg M.joint B w / marg M.joint (insert t (A ∪ B)) w = _
    have seteq : insert t (L ∪ B) \ U = (L ∪ B) \ U := by
      ext i
      by_cases h : i = t
      · simp [h,_tu]
      simp [h]
    rw [part L,part B,part (insert t (L ∪ B)),seteq,(div_eq_iff (positive_margin _ _ _).ne').mp h,
      mul_mul_mul_comm, mul_div_mul_right _ _ (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)).ne']
  have f (S : Finset (Fin n)) : marg M.joint (S ∩ U) x = marg M.joint (S ∩ U) z :=
    marg_congr _ _ fun _ h => e _ (mem_inter.mp h).2
  rw [red,red,f,f,f]

private theorem pos_bias (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (t : Fin n) (x : Vec n m) : 0 < bias M A B t x :=
  div_pos (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)) (positive_margin _ _ _)

/- Pin all variables in the marked families except a, then contrast two
values of a. The two coefficients make the test centered in the row of a. -/
private theorem pinned {M : Model G (fun _ => Fin m)} {x u : Vec n m}
    (hG : Acyclic G) (ha : a ∈ H) (e : ∀ i, i ≠ a → u i = x i) :
    ∃ P : Test G, Center P a ∧
      (∀ (A B : Finset (Fin n)) (t : Fin n), t ∉ A → t ∉ B →
       lhsV H A B t P =
        marg (fun w => M.joint w * bias M A B t w)
          (insert t (scope G H)) x * M.cpt a x (u a) -
        (if u t = x t then marg (fun w => M.joint w * bias M A B t w)
          (insert t (scope G H)) u * M.cpt a x (x a) else 0)) ∧
      (∀ t, u t = x t → rhsV H {t} P =
        marg (M.doJoint {t} x) (scope G H) x * M.cpt a x (u a) -
        marg (M.doJoint {t} x) (scope G H) u * M.cpt a x (x a)) := by
  classical
  let f (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ insert i (G i), j ≠ a → w j = x j then 1 else 0
  let p := M.cpt a x
  let d (v : Fin m) := (if v = x a then p (u a) else 0) - (if v = u a then p (x a) else 0)
  let K (i : Fin n) (w : Vec n m) := f i w * (if i = a then d (w a) else 1)
  have loc (i w z) (h : ∀ j ∈ insert i (G i), w j = z j) : K i w = K i z := by
    have eq : f i w = f i z := by
      unfold f
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h _ hj])
    by_cases hi : i = a
    · subst i; simp only [K,eq,h _ (mem_insert_self _ _)]
    simp [K,hi,eq]
  have bd (i w) : |K i w| ≤ 1 := by
    have pos (v) : 0 < p v := M.pos _ _ _
    have le (v) : p v ≤ 1 := (single_le_sum (f := p) (fun _ _ => (pos _).le)
      (mem_univ v)).trans_eq (M.norm _ _)
    have b (v) : |d v| ≤ 1 := by
      rw [abs_le]; unfold d
      split_ifs <;> constructor <;> linarith [pos (x a),pos (u a),le (x a),le (u a)]
    unfold K f; split_ifs <;> simp [b]
  let P : Test G := ⟨m,M,x,K,loc,bd⟩
  have cen : Center P a := by
    intro z
    change Vec n m at z
    change (∑ v, M.cpt a z v * K a (Function.update z a v)) = 0
    have fe (v : Fin m) : f a (Function.update z a v) = f a z := by
      unfold f; congr 1
      exact propext (forall₂_congr fun j hj => forall_congr' fun h => by rw [Function.update_of_ne h])
    simp only [K,fe,ite_true,Function.update_self]
    by_cases h : ∀ j ∈ insert a (G a), j ≠ a → z j = x j
    · obtain ⟨r,hr⟩ := hG
      have he : M.cpt a z = p := M.local_ _ _ _ fun j hj =>
        h j (mem_insert_of_mem hj) (ne_of_apply_ne r (hr _ _ hj).ne)
      simp [show f a z = 1 from ite_eq_left h,he,d,mul_sub,mul_ite,sum_sub_distrib]; ring
    simp [show f a z = 0 from ite_eq_right h]
  refine ⟨P,cen,?_,?_⟩
  all_goals
    have prodK (w : Vec n m) :
        (∏ i ∈ H, K i w) =
          (if ∀ i ∈ scope G H, w i = x i then p (u a) else 0) -
          (if ∀ i ∈ scope G H, w i = u i then p (x a) else 0) := by
      simp only [K,prod_mul_distrib,prod_ite_eq',ite_eq_left ha]
      by_cases h : ∀ j ∈ scope G H, j ≠ a → w j = x j
      · have one : (∏ i ∈ H, f i w) = 1 := prod_eq_one fun i hi =>
          ite_eq_left fun j hj => h _ (in_scope.mpr ⟨_,hi,hj⟩)
        have eq (z : Vec n m) (ez : ∀ i, i ≠ a → z i = x i) :
            (∀ i ∈ scope G H, w i = z i) ↔ w a = z a := by
          refine ⟨fun k => k a (self_scope ha),fun k i hi => ?_⟩
          by_cases ne : i = a
          · exact ne.symm ▸ k
          exact (h i hi ne).trans (ez i ne).symm
        simp only [one,one_mul,eq x (fun _ _ => rfl),eq u e,d]
      obtain ⟨j,hj,nj,dj⟩ : ∃ j ∈ scope G H, j ≠ a ∧ w j ≠ x j := by
        by_contra hh; exact h (fun j hj nj => by_contra fun d => hh ⟨j,hj,nj,d⟩)
      obtain ⟨i,hi,ji⟩ := in_scope.mp hj
      rw [prod_eq_zero hi (show f i w = 0 from ite_eq_right (fun g => dj (g j ji nj))),
        zero_mul,ite_eq_right (fun g => dj (g j hj)),
        ite_eq_right (fun g => dj ((g j hj).trans (e j nj))),sub_zero]
  · intro A B t ta tb
    rw [mass_identity hG ta tb]
    change marg (fun w => (M.joint w * ∏ i ∈ H, K i w) * bias M A B t w) {t} x = _
    by_cases et : u t = x t
    · simp only [marg,sum_filter,prodK,ite_eq_left et,sum_mul,← sum_sub_distrib]
      apply sum_congr rfl
      intro w _
      simp only [forall_mem_insert,mem_singleton,forall_eq,et,p]
      split_ifs <;> first | ring1 | tauto
    simp only [marg,sum_filter,prodK,ite_eq_right et,sum_mul,sub_zero]
    apply sum_congr rfl
    intro w _
    have ne (h : w t = x t) (g : ∀ i ∈ scope G H, w i = u i) : False := by
      have eq : t = a := by_contra fun n => et (e _ n)
      exact et ((g t (eq.symm ▸ self_scope ha)).symm.trans h)
    simp only [forall_mem_insert,mem_singleton,forall_eq,p]
    split_ifs <;> first | ring1 | tauto
  · intro t _
    change (∑ w, M.doJoint {t} x w * ∏ i ∈ H, K i w) = _
    simp only [prodK,marg,sum_filter,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl; intro w _
    simp only [p]; split_ifs <;> ring

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}

private def Weak (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → lhsV H A B t P = 0 ∨
    (t ∉ H ∧ lhsV H A B t P = rhsV H {t} P)

private theorem weak_exists (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (hne : (N.H ∩ insert t (R 2 ∪ R 3)).Nonempty) :
    ∃ a ∈ N.H ∩ insert t (R 2 ∪ R 3), Weak G N.H (R 2) (R 3) t a := by
  by_contra h
  obtain ⟨a,ha⟩ := hne
  apply h
  refine ⟨a,ha,fun P _ => ?_⟩
  rw [tensor_reduction hG hr hv N (fun i hi mu => h ⟨i,hi,fun P c => Or.inl (mu P c)⟩)]
  split <;> simp_all

private theorem weak_t (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ht : t ∈ H) (weak : Weak G H A B t t) : False := by
  let x : State n := fun _ => 0
  let u := Function.update x t 1
  let M : Model G (fun _ => Fin 4) := {
    cpt := fun _ _ _ => 1 / 4
    pos := by intros; norm_num
    local_ := by intros; rfl
    norm := by intros; norm_num
  }
  obtain ⟨P,c,l,_⟩ := pinned (M := M) (x := x) (u := u) hG ht
    (fun i hi => Function.update_of_ne hi _ _)
  have eq := l A B t ta tb
  have ne : u t ≠ x t := by simp [u,x]
  rw [(weak P c).resolve_right (fun h => h.1 ht),ite_eq_right ne,sub_zero] at eq
  exact (mul_pos (marg_pos (fun w => (mul_pos (joint_pos M w) (pos_bias M A B t w)).le) _
    (mul_pos (joint_pos M x) (pos_bias M A B t x))) (M.pos _ _ _)).ne eq

private theorem sink_prop (M : Model J (fun _ => Fin m))
    (sink : ∀ i, a ∉ J i) (ha : a ∈ U) (pa : J a ⊆ U)
    (D : Finset (Fin n)) (na : a ∉ D)
    {x u : Vec n m} (e : ∀ i, i ≠ a → u i = x i) :
    marg (M.doJoint D x) U x * M.cpt a x (u a) =
    marg (M.doJoint D x) U u * M.cpt a x (x a) := by
  classical
  let f (w : Vec n m) := Function.update w a (u a)
  let g (w : Vec n m) := Function.update w a (x a)
  rw [marg_eq_agree,marg_eq_agree,sum_mul,sum_mul]
  apply sum_nbij' f g
  · intro w hw
    apply mem_agree.mpr; intro i hi
    by_cases ia : i = a
    · simp [f,ia]
    rw [e i ia]; exact (Function.update_of_ne ia _ _).trans (mem_agree.mp hw _ hi)
  · intro w hw
    apply mem_agree.mpr; intro i hi
    by_cases ia : i = a
    · simp [g,ia]
    exact (Function.update_of_ne ia _ _).trans ((mem_agree.mp hw _ hi).trans (e _ ia))
  · intro w hw; simp only [f,g,Function.update_idem,← mem_agree.mp hw _ ha,Function.update_eq_self]
  · intro w hw; simp only [f,g,Function.update_idem,← mem_agree.mp hw _ ha,Function.update_eq_self]
  intro w hw
  have ec (i) : M.cpt i (f w) = M.cpt i w :=
    M.local_ _ _ _ fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj (sink i)) _ _
  have act : (∀ i ∈ D, f w i = x i) ↔ ∀ i ∈ D, w i = x i :=
    forall₂_congr fun i hi => by rw [show f w i = w i from Function.update_of_ne (ne_of_mem_of_not_mem hi na) _ _]
  simp only [Model.doJoint,act]
  split
  · have ah : a ∈ univ \ D := by simp [na]
    have pr : (∏ i ∈ (univ \ D).erase a, M.cpt i (f w) (f w i)) =
        ∏ i ∈ (univ \ D).erase a, M.cpt i w (w i) :=
      prod_congr rfl fun i hi => by rw [ec]; unfold f; rw [Function.update_of_ne (ne_of_mem_erase hi)]
    rw [← mul_prod_erase _ _ ah,← mul_prod_erase (univ \ D) (fun i => M.cpt i (f w) (f w i)) ah,
      pr,ec,M.local_ a w x (fun j hj => mem_agree.mp hw j (pa hj)),
      mem_agree.mp hw _ ha,show f w a = u a from Function.update_self _ _ _]
    ring
  simp

/- If a has no children in the subgraph, the contrast cancels under
intervention. The observational contrast therefore forces the change
of weight to be constant as a varies. -/
private theorem weak_bias (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (at' : a ≠ t)
    (weak : Weak G H A B t a) (sub : J.Sub G)
    (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i)
    (M : Model J (fun _ => Fin m)) {x u : Vec n m} (e : ∀ i, i ≠ a → u i = x i) :
    bias M A B t x = bias M A B t u := by
  classical
  obtain ⟨P,c,l,r⟩ := pinned (M := M.lift sub) hG ha e
  let U := insert t (scope G H)
  have up : J a ⊆ scope G H := fun _ hj => in_scope.mpr ⟨_,ha,mem_insert_of_mem (sub a hj)⟩
  have et := e t at'.symm
  have hz : lhsV H A B t P = 0 := by
    rcases weak P c with h | ⟨_,h⟩
    · exact h
    rw [h,r _ et]
    exact sub_eq_zero.mpr (sink_prop M sink (self_scope ha) up {t} (by simp [at']) e)
  have q := l A B t ta tb
  rw [hz,ite_eq_left et,eq_comm,sub_eq_zero] at q
  have bb (w : Vec n m) :
      marg (fun v => M.joint v * bias M A B t v) U w = marg M.joint U w * bias M A B t w := by
    rw [marg_eq_agree,marg_eq_agree,sum_mul]
    apply sum_congr rfl; intro z hz
    congr 1
    apply bias_congr (sub_ac hG sub) M _ (mem_insert_self t (scope G H)) ab tb (mem_agree.mp hz)
    intro i j hj
    have hi := inside i j hj
    exact ⟨mem_insert_of_mem (self_scope hi),mem_insert_of_mem (in_scope.mpr ⟨_,hi,mem_insert_of_mem (sub _ hj)⟩)⟩
  have q' := sink_prop M sink (show a ∈ U from mem_insert_of_mem (self_scope ha))
    (up.trans (subset_insert _ _)) ∅ (notMem_empty _) e
  rw [M.doJoint_empty] at q'
  change marg (fun v => M.joint v * bias M A B t v) U x * M.cpt a x (u a) =
    marg (fun v => M.joint v * bias M A B t v) U u * M.cpt a x (x a) at q
  rw [bb,bb,mul_right_comm,mul_right_comm (marg M.joint U u),q'] at q
  exact mul_left_cancel₀ (mul_pos (positive_margin M _ _) (M.pos _ _ _)).ne' q

private theorem flat_sep {X Y : Finset (Fin n)} (ax : a ∈ X)
    (xy : Disjoint X Y)
    (eq : ∀ (M : Model J (fun _ => Fin 4)) (x u : State n), (∀ i, i ≠ a → u i = x i) →
      marg M.joint X x * marg M.joint Y x / marg M.joint (X ∪ Y) x =
      marg M.joint X u * marg M.joint Y u / marg M.joint (X ∪ Y) u) :
    DSep J Y {a} (X \ {a}) := by
  have ay := disjoint_left.mp xy ax
  apply DSep.symm
  apply completeSep (by simp [ay]) (by simp) (xy.symm.mono_right sdiff_subset)
  intro M w
  let p := marg M.joint
  have pos (S z) : 0 < p S z := positive_margin M _ _
  have e (v : Fin 4) :
      p X w * p (X ∪ Y) (Function.update w a v) =
      p (X ∪ Y) w * p X (Function.update w a v) := by
    have q := eq M w (Function.update w a v) (fun i ne => Function.update_of_ne ne _ _)
    rw [marg_congr M.joint Y (z := Function.update w a v) (z' := w)
        (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ay) _ _),
      div_eq_div_iff (pos _ _).ne' (pos _ _).ne',mul_right_comm,mul_right_comm (marg _ _ (Function.update _ _ _))] at q
    rw [mul_comm (p (X ∪ Y) w)]
    exact mul_right_cancel₀ (pos _ _).ne' q
  have tot (S : Finset (Fin n)) (h : a ∈ S) :
      ∑ v, p S (Function.update w a v) = p (S \ {a}) w := by
    have q := sum_marg_insert M.joint (show a ∉ S.erase a by simp) w
    rw [insert_erase h,erase_eq] at q; exact q
  have q := sum_congr (s₁ := univ) rfl (fun v _ => e v)
  rw [← mul_sum,← mul_sum,tot X ax,tot _ (mem_union_left Y ax)] at q
  have e1 : Y ∪ (X \ {a}) = (X ∪ Y) \ {a} := by
    ext i
    have : i ∈ Y → i ≠ a := fun h => ne_of_mem_of_not_mem h ay
    simp only [mem_union,mem_sdiff,mem_singleton]; tauto
  rw [cond,cond,e1,singleton_union,singleton_union,← erase_eq,← erase_eq,insert_erase ax,
    insert_erase (mem_union_left Y ax),div_eq_div_iff (pos _ _).ne' (pos _ _).ne']
  simpa only [erase_eq] using q.symm


private theorem flat_block (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (weak : Weak G H A B t a)
    (sub : J.Sub G) (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i)
    (aa : a ∈ A) : DSep J (insert t B) {a} (A \ {a}) := by
  have d := disjoint_insert_right.mpr ⟨ta,ab⟩
  apply flat_sep aa d
  intro M x u e
  have ne := ne_of_mem_of_not_mem aa ta
  have h := weak_bias hG ta tb ab ha ne weak sub inside sink M e
  have eu (S : Finset (Fin n)) (ns : a ∉ S) : marg M.joint S u = marg M.joint S x :=
    marg_congr _ _ (fun i hi => e i (ne_of_mem_of_not_mem hi ns))
  have nb := disjoint_left.mp ab aa
  rw [bias,bias,eu B nb, mul_div_right_comm, mul_div_right_comm (marg _ A u)] at h
  rw [union_insert,eu _ (disjoint_left.mp d aa),mul_div_right_comm,mul_div_right_comm (marg _ A u)]
  exact congrArg (· * marg M.joint (insert t B) x)
    (mul_right_cancel₀ (positive_margin M B x).ne' h)

private theorem weak_sep (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (weak : Weak G H A B t a)
    (sub : J.Sub G) (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i) :
    (a ∈ A → DSep J (insert t B) {a} (A \ {a})) ∧
    (a ∈ B → DSep J (insert t A) {a} (B \ {a})) := by
  refine ⟨flat_block hG ta tb ab ha weak sub inside sink,?_⟩
  have sw : Weak G H B A t a := by
    intro P c
    have eq : lhsV H B A t P = lhsV H A B t P := by
      unfold lhsV
      rw [union_comm B A]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [eq]
    exact weak P c
  exact flat_block hG tb ta ab.symm ha sw sub inside sink
end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

/- These are the nodes that can reach Y without using an arrow out of
V. A tip is a variable in V with an arrow into this set. -/
private def canopy (G : Graph (Fin n)) (V : Finset (Fin n)) (y : Fin n) :=
  ancestors (under G V) {y}

private def Tip (G : Graph (Fin n)) (V : Finset (Fin n)) (y i : Fin n) :=
  i ∈ V ∧ ∃ c ∈ canopy G V y, i ∈ G c

private theorem hidden_top (ny : y ∉ V) (hi : i ∈ canopy G V y) : i ∉ V := by
  intro iv
  have p := (mem_ancestors_singleton_iff _ _ _).mp hi
  exact ny ((reach_from_sink (fun _ e => (mem_sdiff.mp e).2 iv) p) ▸ iv)

private theorem cut_anc (G : Graph (Fin n)) (V : Finset (Fin n)) :
    ancestors (under G V) V = ancestors G V := by
  apply Subset.antisymm
  · exact back_prop _ _ _ (fun _ h => seed_mem_ancestors _ _ h)
      (fun _ hi _ h => ancestors_parent_closed _ _ hi ((sub_under _ _) _ h))
  apply back_prop
  · exact fun _ h => seed_mem_ancestors _ _ h
  intro c hc i e
  by_cases h : i ∈ V
  · exact seed_mem_ancestors _ _ h
  exact ancestors_parent_closed _ _ hc (mem_sdiff.mpr ⟨e,h⟩)

/- Two families in the ancestors of V belong to the same component
when they are joined by arrows whose tails are outside V. We express
connectivity by propagation of arbitrary predicates. -/
private def Clan (G : Graph (Fin n)) (V : Finset (Fin n)) (h i : Fin n) :=
  ∀ P : Fin n → Prop, P h →
    (∀ c ∈ ancestors G V, ∀ p ∈ G c, p ∉ V → (P p ↔ P c)) → P i

private theorem clan_self : Clan G V h h := fun _ h _ => h
private theorem clan_edge (hc : j ∈ ancestors G V) (e : i ∈ G j) (ni : i ∉ V) :
    Clan G V h i ↔ Clan G V h j :=
  ⟨fun l P a b => (b _ hc _ e ni).mp (l P a b),fun l P a b => (b _ hc _ e ni).mpr (l P a b)⟩
private theorem clan_sub (hh : h ∈ ancestors G V) (l : Clan G V h i) :
    i ∈ ancestors G V :=
  l _ hh (fun _ hc _ hp _ => iff_of_true (ancestors_parent_closed _ _ hc hp) hc)

private noncomputable def band (G : Graph (Fin n)) (V : Finset (Fin n)) (h : Fin n) : Finset (Fin n) := by
  classical
  exact (univ : Finset (Fin n)).filter (Clan G V h)

private theorem in_band : i ∈ band G V h ↔ Clan G V h i := by
  classical
  simp [band]

private theorem band_child (hh : h ∈ ancestors G V) (hi : i ∈ band G V h)
    (ni : i ∉ V) : ∃ c ∈ band G V h, i ∈ G c := by
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp (clan_sub hh (in_band.mp hi))
  rcases p.cases_head with rfl|⟨c,e,q⟩
  · exact (ni hv).elim
  have hc := (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,q⟩
  exact ⟨c,in_band.mpr ((clan_edge hc e ni).mp (in_band.mp hi)),e⟩

private theorem build_net (G : Graph (Fin n)) (V H : Finset (Fin n)) (t y : Fin n)
    (start : y ∈ H) (out : ∀ i ∈ H, i ∉ V → i ≠ y → ∃ c ∈ H, i ∈ G c)
    (conn : ∀ P : Fin n → Prop, P y →
      (∀ c ∈ H, ∀ i ∈ G c, i ∉ V → i ∈ H → (P i ↔ P c)) → ∀ i ∈ H, P i) :
    ∃ N : Network G V t y, N.H = H := by
  let E := (univ : Finset (Fin n × Fin n)).filter fun e =>
    e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ V ∧ e.1 ∈ G e.2
  refine ⟨⟨H,E,start,fun e he => (mem_filter.mp he).2,?_,?_⟩,rfl⟩
  · intro i hi ni ne
    obtain ⟨c,hc,e⟩ := out i hi ni ne
    exact ⟨c,mem_filter.mpr ⟨mem_univ _,hi,hc,ni,e⟩⟩
  intro S ss sy se
  exact Subset.antisymm ss (fun i hi => conn (· ∈ S) sy
    (fun c hc i e ni hi => se (i,c) (mem_filter.mpr ⟨mem_univ _,hi,hc,ni,e⟩)) i hi)

private theorem top_net (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (E : Finset (Fin n))
    (out : ∀ i ∈ E, i ∉ V → ∃ c ∈ E, i ∈ G c)
    (conn : ∀ P : Fin n → Prop, (∀ i ∈ canopy G V y, P i) →
      (∀ c ∈ E, ∀ i ∈ G c, i ∉ V → i ∈ E → (P i ↔ P c)) → ∀ i ∈ E, P i) :
    ∃ N : Network G V t y, N.H = canopy G V y ∪ E := by
  let L := canopy G V y
  apply build_net
  · exact mem_union_left _ (seed_mem_ancestors _ _ (mem_singleton_self _))
  · intro i hi ni ne
    rcases mem_union.mp hi with hi|hi
    · rcases ((mem_ancestors_singleton_iff _ _ _).mp hi).cases_head with e|⟨c,e,q⟩
      · exact (ne e).elim
      exact ⟨c,mem_union_left _ ((mem_ancestors_singleton_iff _ _ _).mpr q),(mem_sdiff.mp e).1⟩
    obtain ⟨c,hc,e⟩ := out _ hi ni
    exact ⟨c,mem_union_right _ hc,e⟩
  intro P py cl
  have top : ∀ i ∈ L, P i := by
    intro i hi
    have aux (i) (p : Reach (under G V) i y) : P i := by
      induction p using Relation.ReflTransGen.head_induction_on with
      | refl => exact py
      | head e q ih =>
        have hc := (mem_ancestors_singleton_iff _ _ _).mpr q
        exact (cl _ (mem_union_left _ hc) _ (mem_sdiff.mp e).1 (mem_sdiff.mp e).2
          (mem_union_left _ (ancestors_parent_closed _ _ hc e))).mpr ih
    exact aux _ ((mem_ancestors_singleton_iff _ _ _).mp hi)
  exact fun i hi => (mem_union.mp hi).elim (top i) (conn P top
    (fun _ hc _ e ni hi => cl _ (mem_union_right _ hc) _ e ni (mem_union_right _ hi)) i)

private theorem band_net (t : Fin n) (hh : h ∈ ancestors G V) (ht : h ∈ canopy G V y) :
    ∃ N : Network G V t y, N.H = canopy G V y ∪ band G V h := by
  apply top_net _ _ _ _ _ (fun _ => band_child hh)
  intro P top cl i hi
  refine (in_band.mp hi (fun j => Clan G V h j → P j) (fun _ => top h ht) ?_) (in_band.mp hi)
  -- restrict the propagation to this component
  intro c hc p e np
  by_cases b : Clan G V h c
  · have d := cl _ (in_band.mpr b) p e np (in_band.mpr ((clan_edge hc e np).mpr b))
    exact ⟨fun f _ => d.mp (f ((clan_edge hc e np).mpr b)),fun f _ => d.mpr (f b)⟩
  exact iff_of_true (fun k => (b ((clan_edge hc e np).mp k)).elim) (fun k => (b k).elim)

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

private theorem clan_ind (_hh : h ∈ ancestors G V) (P : Fin n → Prop)
    (cl : ∀ c ∈ band G V h, ∀ p ∈ G c, p ∉ V → (P p ↔ P c))
    (hi : i ∈ band G V h) (hj : j ∈ band G V h) : P i ↔ P j := by
  have eq (c) (_hc : i ∈ band G V h) (b : c ∈ band G V h) : P h ↔ P c := by
    refine in_band.mp b (fun k => Clan G V h k → (P h ↔ P k)) (fun _ => Iff.rfl) ?_ (in_band.mp b)
    intro d hd p e np
    have link : Clan G V h p ↔ Clan G V h d := clan_edge hd e np
    exact ⟨fun f l => (f (link.mpr l)).trans (cl _ (in_band.mpr l) _ e np),
      fun f l => (f (link.mp l)).trans (cl _ (in_band.mpr (link.mp l)) _ e np).symm⟩
  exact (eq _ hi hi).symm.trans (eq _ hi hj)

private theorem band_no {X Z : Finset (Fin n)} (hh : h ∈ ancestors G V)
    (ha : a ∈ band G V h) (av : a ∈ V) (az : a ∉ Z) (xz : Disjoint X Z)
    (ax : a ∉ X) (total : {a} ∪ X ∪ Z = V)
    (keep : ∀ c ∈ band G V h, ∀ p ∈ G c, p ≠ a → p ∈ J c)
    (sep : DSep J X {a} Z) : Disjoint (scope G (band G V h)) X := by
  have anc (c) (hc : c ∈ band G V h) : c ∈ ancestors J V := by
    have u := clan_sub hh (in_band.mp hc)
    rw [← cut_anc] at u
    obtain ⟨v,hv,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp u
    have step (k) (p : Reach (under G V) c k) (q : Reach (under G V) k v) :
        k ∈ band G V h ∧ Reach J c k := by
      induction p with
      | refl => exact ⟨hc,.refl⟩
      | @tail i j r e ih =>
        obtain ⟨hi,p⟩ := ih (q.head e)
        obtain ⟨g,n⟩ := mem_sdiff.mp e
        have aj := (mem_ancestors_iff_reaches G V j).mpr ⟨v,hv,reach_mono (sub_under _ _) q⟩
        have b := in_band.mpr ((clan_edge aj g n).mp (in_band.mp hi))
        exact ⟨b,p.tail (keep _ b _ g (ne_of_mem_of_not_mem av n).symm)⟩
    exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,(step v r .refl).2⟩
  obtain ⟨P,pa,px,cl⟩ := moral_region _ sep.symm
  rw [total] at cl
  let Q (c : Fin n) := ∀ k ∈ insert c (J c), k ∉ Z → P k
  have edge (c) (hc : c ∈ band G V h) (p) (hp : p ∈ G c) (nv : p ∉ V) :
      Q p ↔ Q c := by
    have e := keep _ hc _ hp (ne_of_mem_of_not_mem av nv).symm
    have nz : p ∉ Z := fun h => nv (total ▸ mem_union_right _ h)
    exact ⟨fun f k hk nk => cl c (anc _ hc) _ (mem_insert_of_mem e) nz _ hk nk
        (f p (mem_insert_self _ _) nz),
      fun f k hk nk => cl p (ancestors_parent_closed _ _ (anc _ hc) e) _ (mem_insert_self _ _) nz
        _ hk nk (f p (mem_insert_of_mem e) nz)⟩
  have qa : Q a := fun k hk nk => cl _ (anc _ ha) a (mem_insert_self _ _) az _ hk nk
    (pa a (mem_singleton_self _) az)
  refine disjoint_left.mpr ?_
  intro i hi ix
  obtain ⟨c,hc,e⟩ := in_scope.mp hi
  apply px i ix (disjoint_left.mp xz ix)
  apply (clan_ind hh Q edge ha hc).mp qa i _ (disjoint_left.mp xz ix)
  exact mem_insert.mpr ((mem_insert.mp e).imp_right fun g =>
    keep _ hc _ g (ne_of_mem_of_not_mem ix ax))

/- A component touching the outcome region can meet only one
summed set and must avoid the treatment altogether. -/
private theorem band_pure (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (hh : h ∈ ancestors G V) (ht : h ∈ canopy G V y) :
    Disjoint (scope G (band G V h)) (insert t (R 3)) ∨
    Disjoint (scope G (band G V h)) (insert t (R 2)) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨N,en⟩ := band_net t hh ht
  have non : (N.H ∩ V).Nonempty := by
    rw [← cut_anc] at hh
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hh
    have b (i) (r : Reach (under G V) h i) (q : Reach (under G V) i v) : Clan G V h i := by
      induction r with
      | refl => exact clan_self
      | tail _ e ih =>
        exact (clan_edge ((mem_ancestors_iff_reaches _ _ _).mpr
          ⟨v,hv,reach_mono (sub_under _ _) q⟩) (mem_sdiff.mp e).1 (mem_sdiff.mp e).2).mp (ih (q.head e))
    rw [en]
    exact ⟨v,mem_inter.mpr ⟨mem_union_right _ (in_band.mpr (b _ p .refl)),hv⟩⟩
  subst V
  obtain ⟨a,h1,weak⟩ := weak_exists hG hr hv N non
  obtain ⟨ah,av⟩ := mem_inter.mp h1
  have ne : a ≠ t := by rintro rfl; exact weak_t hG ta tb ah weak
  rw [en] at ah
  have ha := (mem_union.mp ah).resolve_left (fun h => hidden_top ny h av)
  let E := band G (insert t (R 2 ∪ R 3)) h
  let J : Graph (Fin n) := fun i => if i ∈ E then G i \ {a} else ∅
  have keep (i) (hi : i ∈ E) (p) (e : p ∈ G i) (n : p ≠ a) : p ∈ J i := by simp [J,hi,e,n]
  have s : J.Sub G := by intro i; unfold J; split; exact sdiff_subset; exact empty_subset _
  have d := weak_sep hG ta tb ab (by rw [en]; exact ah) weak s
    (by intro i j e; rw [en]; apply mem_union_right; by_contra ni; simp [J,show i ∉ E from ni] at e)
    (by intro i; unfold J; split <;> simp)
  rcases mem_union.mp ((mem_insert.mp av).resolve_left ne) with aa|bb
  · left
    have dj := disjoint_insert_left.mpr ⟨ta,ab.symm⟩
    refine band_no hh ha av (by simp) (dj.mono_right sdiff_subset) (disjoint_right.mp dj aa)
      ?_ keep (d.1 aa)
    ext i
    have : i = a → i ∈ R 2 := by rintro rfl; exact aa
    simp only [mem_union,mem_singleton,mem_insert,mem_sdiff]; tauto
  right
  have dj := disjoint_insert_left.mpr ⟨tb,ab⟩
  refine band_no hh ha av (by simp) (dj.mono_right sdiff_subset) (disjoint_right.mp dj bb)
    ?_ keep (d.2 bb)
  ext i
  have : i = a → i ∈ R 3 := by rintro rfl; exact bb
  simp only [mem_union,mem_singleton,mem_insert,mem_sdiff]; tauto

end

section
section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Split off the inner sum over S, including when S is empty. -/
private theorem split_sum {S R : Finset ι} (h : Disjoint S R)
    (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off (S ∪ R) x, f z = ∑ z ∈ off R x, ∑ w ∈ off S z, f w := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hiR, hSR⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_off_insert (by simp [hi, hiR]), ih hSR]
    exact sum_congr rfl fun z _ => (sum_off_insert hi z f).symm

private theorem sum_marg_set (f : (∀ i, V i) → ℝ) {S K : Finset ι}
    (h : Disjoint S K) (x : ∀ i, V i) :
    ∑ z ∈ off S x, marg f (S ∪ K) z = marg f K x := by
  induction S using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hiK, hSK⟩ := disjoint_insert_left.mp h
    have hn : i ∉ S ∪ K := by simp [hi, hiK]
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert f hn, ih hSK]
end
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
private noncomputable def restricted (P : State n → ℝ) (X : Finset (Fin n)) (x w : State n) :=
  if ∀ i ∈ X, w i = x i then P w else 0

private noncomputable def probAt (P : State n → ℝ) (X : Finset (Fin n)) (x : State n)
    (S : Finset (Fin n)) (w : State n) :=
  marg (restricted P X x) S w / marg P S w

private theorem event_product (M : Model J (fun _ => Fin 4)) (x z : State n)
    (X Y S : Finset (Fin n)) (h : X ⊆ S ∨ Y ⊆ S) :
    probAt M.joint (X ∪ Y) x S z =
      probAt M.joint X x S z * probAt M.joint Y x S z := by
  have aux (L D : Finset (Fin n)) (sub : L ⊆ S) :
      probAt M.joint (L ∪ D) x S z = probAt M.joint L x S z * probAt M.joint D x S z := by
    have eq (D : Finset (Fin n)) : probAt M.joint (L ∪ D) x S z =
        if ∀ i ∈ L, z i = x i then probAt M.joint D x S z else 0 := by
      simp only [probAt,marg_eq_agree]
      split
      · next hl =>
          congr 1
          apply sum_congr rfl
          intro w hw
          have e : ∀ i ∈ L, w i = x i := fun i hi => (mem_agree.mp hw i (sub hi)).trans (hl _ hi)
          simp only [restricted,forall_mem_union]; split_ifs <;> tauto
      next hl =>
        apply div_eq_zero_iff.mpr
        left; apply sum_eq_zero; intro w hw
        simp only [restricted,forall_mem_union]
        exact ite_eq_right fun e => hl (fun i hi => (mem_agree.mp hw _ (sub hi)).symm.trans (e.1 _ hi))
    have e := eq ∅
    have z1 : probAt M.joint ∅ x S z = 1 := by
      rw [probAt,show restricted M.joint ∅ x = M.joint by funext w; simp [restricted],div_self (positive_margin M S z).ne']
    rw [union_empty,z1] at e
    rw [eq,e]; split <;> simp
  rcases h with h|h
  · exact aux X Y h
  rw [union_comm,mul_comm]; exact aux Y X h

private theorem event_less (hJ : Acyclic J) (M : Model J (fun _ => Fin 4))
    {X S D : Finset (Fin n)} (h : X ⊆ S ∨ (Disjoint X (D ∪ S) ∧ DSep J X D S))
    (x z : State n) :
    probAt M.joint X x (D ∪ S) z = probAt M.joint X x S z := by
  classical
  rcases h with h|⟨dj,ds⟩
  · have aux (T) (sub : X ⊆ T) :
        probAt M.joint X x T z = if ∀ i ∈ X, z i = x i then 1 else 0 := by

      have m : marg (restricted M.joint X x) T z =
          if ∀ i ∈ X, z i = x i then marg M.joint T z else 0 := by
        rw [marg_eq_agree,marg_eq_agree]; split
        · next he => exact sum_congr rfl fun w hw => ite_eq_left fun i hi =>
            (mem_agree.mp hw _ (sub hi)).trans (he i hi)
        next he =>
          apply sum_eq_zero; intro w hw; unfold restricted; apply ite_eq_right; intro g; apply he
          exact fun i hi => (mem_agree.mp hw _ (sub hi)).symm.trans (g _ hi)
      rw [probAt,m]; split <;> simp [(positive_margin M _ _).ne']
    rw [aux _ (h.trans subset_union_right),aux _ h]
  let u (i : Fin n) := if i ∈ X then x i else z i
  have eq (T : Finset (Fin n)) (sub : T ⊆ D ∪ S) :
      probAt M.joint X x T z = cond M.joint X T u := by
    have eu (i) (hi : i ∈ T) : u i = z i := ite_eq_right (disjoint_right.mp dj (sub hi))
    rw [probAt,cond,marg_congr M.joint T eu]
    congr 1
    simp only [marg,sum_filter,restricted,forall_mem_union]
    apply sum_congr rfl; intro w _
    have a : (∀ i ∈ X, w i = u i) ↔ ∀ i ∈ X, w i = x i :=
      forall₂_congr fun i hi => by simp [u,hi]
    have b : (∀ i ∈ T, w i = u i) ↔ ∀ i ∈ T, w i = z i :=
      forall₂_congr fun i hi => by rw [eu _ hi]
    simp only [a,b]; split_ifs <;> tauto
  rw [eq _ Subset.rfl,eq _ subset_union_right,globalMarkov hJ M ds]

/- Mark just the ancestors reached from Y without crossing V. The two
events can then be evaluated under intervention. If their conditional
probabilities use separate groups, summing with the two weights gives
a product of ordinary probabilities. -/
private theorem top_moment (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (sj : J.Sub G)
    (M : Model J (fun _ => Fin 4)) (x : State n)
    (X Y : Finset (Fin n)) (cov : X ∪ Y ⊆ scope G (canopy G V y))
    (one : X ⊆ V ∨ Y ⊆ V)
    (hx : X ⊆ R 2 ∨ (Disjoint X V ∧ DSep J X (insert t (R 3)) (R 2)))
    (hy : Y ⊆ R 3 ∨ (Disjoint Y V ∧ DSep J Y (insert t (R 2)) (R 3))) :
    marg (M.doJoint {t} x) (X ∪ Y) x =
      marg M.joint X x * marg M.joint Y x := by
  classical
  let H := canopy G V y
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨N,en⟩ := top_net G V t y ∅ (by simp) (by simp)
  rw [union_empty] at en
  have avoid (i) (hi : i ∈ N.H) := hidden_top ny (show i ∈ canopy G V y from en ▸ hi)
  let K (i : Fin n) (w : State n) : ℝ :=
    if ∀ j ∈ X ∪ Y, j ∈ insert i (G i) → w j = x j then 1 else 0
  have loc (i w z) (h : ∀ j ∈ insert i (G i), w j = z j) : K i w = K i z := by
    unfold K; congr 1
    exact propext (forall₂_congr fun j _ => forall_congr' fun e => by rw [h _ e])
  let P : Test G := ⟨4,M.lift sj,x,K,loc,by intro i w; unfold K; split <;> simp⟩
  have pe (f : State n → ℝ) (w : State n) :
      f w * (∏ i ∈ N.H, K i w) = restricted f (X ∪ Y) x w := by
    unfold restricted
    split
    next h => rw [prod_eq_one (fun i _ => show K i w = 1 from ite_eq_left fun j hj _ => h j hj),mul_one]
    next h =>
      obtain ⟨i,hi,ne⟩ : ∃ i ∈ X ∪ Y, w i ≠ x i := by
        by_contra hn; exact h fun i hi => by_contra fun ne => hn ⟨i,hi,ne⟩
      obtain ⟨c,hc,e⟩ := in_scope.mp (cov hi)
      rw [prod_eq_zero (show c ∈ N.H by rw [en]; exact hc)
        (show K c w = 0 from ite_eq_right fun g => ne (g i hi e)),mul_zero]
  have et : t ∉ N.H := fun h => avoid _ h (by simp [ev])
  have test : (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z * probAt M.joint (X ∪ Y) x V z)) =
      marg (M.doJoint {t} x) (X ∪ Y) x := by
    subst V
    have k := tensor_reduction hG hr hv N
      (fun a ha => (avoid a (mem_inter.mp ha).1 (mem_inter.mp ha).2).elim) P
    rw [ite_eq_right et] at k
    have eq (f : State n → ℝ) : (fun w => f w * ∏ i ∈ N.H, K i w) =
        restricted f (X ∪ Y) x := funext (pe f)
    change (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z * (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w)
        (insert t (R 2 ∪ R 3)) z / _))) =
        ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w at k
    rw [eq,eq] at k
    exact k.trans (by rw [marg,sum_filter]; apply sum_congr rfl; intro w _; unfold restricted; split_ifs <;> rfl)
  have ac := sub_ac hG sj

  have u : V = insert t (R 2) ∪ R 3 := by rw [ev,insert_union]
  have v : V = insert t (R 3) ∪ R 2 := by rw [ev,insert_union,union_comm (R 3)]
  have ex (z) : probAt M.joint X x V z = probAt M.joint X x (R 2) z := by
    rw [v]; apply event_less ac _ (D := insert t (R 3))
    rwa [← v]
  have ey (z) : probAt M.joint Y x V z = probAt M.joint Y x (R 3) z := by
    rw [u]; apply event_less ac _ (D := insert t (R 2))
    rwa [← u]
  have norm (z) : marg M.joint ∅ z = 1 := by rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint ac]

  have pair (z) : cond M.joint (R 2) ∅ z * (cond M.joint (R 3) ∅ z *
      probAt M.joint (X ∪ Y) x V z) =
      marg (restricted M.joint X x) (R 2) z * marg (restricted M.joint Y x) (R 3) z := by
    rw [event_product _ _ _ _ _ _ one,ex,ey,probAt,probAt,cond,cond,union_empty,union_empty,norm,div_one,div_one]
    rw [mul_left_comm (marg M.joint (R 3) z),mul_div_cancel₀ _ (positive_margin _ _ _).ne',
      ← mul_assoc,mul_div_cancel₀ _ (positive_margin _ _ _).ne']
  have total (U S : Finset (Fin n)) :
      ∑ z ∈ off S x, marg (restricted M.joint U x) S z = marg M.joint U x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint U x) (show Disjoint S ∅ by simp) x
  rw [← test,split_sum ab,← total X (R 2),← total Y (R 3),mul_sum]
  simp only [pair]
  apply sum_congr rfl
  intro z hz
  rw [sum_mul]
  have e (w : State n) (hw : w ∈ off (R 2) z) :
      marg (restricted M.joint Y x) (R 3) w = marg (restricted M.joint Y x) (R 3) z := by
    simp only [off,mem_filter] at hw
    exact marg_congr _ _ (fun i hi => hw.2 i (disjoint_right.mp ab hi))
  rw [sum_congr rfl (fun w hw => congrArg (marg (restricted M.joint X x) (R 2) w * ·) (e w hw))]
  have zs : ∑ w ∈ off (R 2) z, marg (restricted M.joint X x) (R 2) w = marg M.joint X x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint X x) (show Disjoint (R 2) ∅ by simp) z
  rw [← sum_mul,← sum_mul,zs,total]
end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
private theorem marg_no_source (hG : Acyclic G) (M : Model G (fun _ => Fin m))
    (h : a ∉ ancestors G A) (x : Vec n m) :
    marg (M.doJoint {a} x) A x = marg M.joint A x := by
  let K (i : Fin n) (z : Vec n m) (v : Fin m) :=
    if i = a then (if v = x a then (1:ℝ) else 0) else M.cpt i z v
  have hK (i : Fin n) (z z' : Vec n m) (h : ∀ j ∈ G i, z j = z' j) :
      K i z = K i z' := by
    funext v
    simp [K, M.local_ i z z' h]
  have hn (i : Fin n) (z : Vec n m) : ∑ v, K i z v = 1 := by
    by_cases hi : i = a <;> simp [K, hi, M.norm]
  have e : M.doJoint {a} x = fun z => ∏ i, K i z (z i) := by
    funext z
    rw [Model.doJoint, ← erase_eq, ← mul_prod_erase _ _ (mem_univ a)]
    have hp : ∏ i ∈ univ.erase a, K i z (z i) = ∏ i ∈ univ.erase a, M.cpt i z (z i) :=
      prod_congr rfl (fun i hi => ite_eq_right (ne_of_mem_erase hi))
    simp only [hp,K,ite_eq_left rfl,mem_singleton,forall_eq]
    split_ifs <;> simp
  have hc : ∀ i ∈ ancestors G A, G i ⊆ ancestors G A :=
    fun _ hi _ hj => ancestors_parent_closed _ _ hi hj
  have sub := seed_mem_ancestors G A
  unfold Model.joint
  rw [e, ancestral hG K hK hn hc _ sub, ancestral hG M.cpt M.local_ M.norm hc _ sub]
  exact sum_congr rfl (fun z _ => prod_congr rfl (fun i hi =>
    ite_eq_right (show i ≠ a from fun e => h (e ▸ hi))))

private theorem action_sink (hJ : Acyclic J) (M : Model J (fun _ => Fin 4))
    (sink : ∀ i, t ∉ J i) (nt : t ∉ A) (x : State n) :
    marg (M.doJoint {t} x) A x = marg M.joint A x := by
  apply marg_no_source hJ
  intro h
  obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  exact nt ((reach_from_sink sink p).symm ▸ hj)

private theorem clash (hJ : Acyclic J) (h : ∀ (M : Model J (fun _ => Fin 4)) (x : State n),
    marg M.joint ({i} ∪ {j}) x = marg M.joint {i} x * marg M.joint {j} x)
    (ne : i ≠ j) (p : Reach J a i) (q : Reach J a j) : False := by
  have ds : DSep J {i} {j} ∅ := by
    apply completeSep (by simp [ne]) (by simp) (by simp)
    intro M x
    have norm : marg M.joint ∅ x = 1 := by rw [marg_empty,← M.doJoint_empty x,M.sum_doJoint hJ]
    rw [cond,cond,union_empty,union_empty,norm,div_one,h,mul_div_cancel_right₀ _ (positive_margin _ _ _).ne']
  obtain ⟨P,pi,pj,cl⟩ := moral_region J ds
  let S : Finset (Fin n) := {i} ∪ {j} ∪ ∅
  have aux (v) (hv : v ∈ S) (u) (r : Reach J u v) : P u ↔ P v := by
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head e r ih =>
      have m := (mem_ancestors_iff_reaches _ S _).mpr ⟨v,hv,r⟩
      exact Iff.trans ⟨cl _ m _ (mem_insert_of_mem e) (notMem_empty _)
        _ (mem_insert_self _ _) (notMem_empty _),cl _ m _ (mem_insert_self _ _) (notMem_empty _)
        _ (mem_insert_of_mem e) (notMem_empty _)⟩ ih
  exact pj j (by simp) (by simp) ((aux j (by simp [S]) _ q).mp
    ((aux i (by simp [S]) _ p).mpr (pi i (by simp) (by simp))))

private theorem tip_scope (hi : Tip G V y i) : i ∈ scope G (canopy G V y) := by
  obtain ⟨_,c,hc,e⟩ := hi
  exact in_scope.mpr ⟨_,hc,mem_insert_of_mem e⟩

private theorem tip_pre (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (bt : Tip G V y i) (bi : i ∈ R 2 ∪ R 3) :
    ¬ Reach G t i := by
  intro p
  let J := bar G {t}
  have s : J.Sub G := by intro j; unfold J bar; split; exact empty_subset _; exact Subset.rfl
  obtain ⟨r,rank⟩ := id hG
  have p' : Reach J t i := by
    clear bt bi
    induction p with
    | refl => exact .refl
    | @tail v w q e ih =>
      have ne : w ≠ t := ne_of_apply_ne r ((reach_rank rank q).trans_lt (rank _ _ e)).ne'
      exact ih.tail (by simpa [J,bar,ne] using e)

  have nt : t ∉ R 2 ∪ R 3 := by simp [(apart hr).2.1,(apart hr).2.2.1]
  apply clash (sub_ac hG s) _ (ne_of_mem_of_not_mem bi nt) p' (Relation.ReflTransGen.refl)
  intro M x
  have norm : marg M.joint ∅ x = 1 := by
    rw [marg_empty,← M.doJoint_empty x,M.sum_doJoint (sub_ac hG s)]
  have obs : marg (M.doJoint {t} x) {i} x = marg M.joint {i} x := by
    rcases mem_union.mp bi with ai|bi
    · have e := top_moment hG hr hv ev s M x {i} ∅ (by simp [tip_scope bt])
        (Or.inr (empty_subset _)) (Or.inl (singleton_subset_iff.mpr ai)) (Or.inl (empty_subset _))
      simpa only [union_empty,norm,mul_one] using e
    have e := top_moment hG hr hv ev s M x ∅ {i} (by simp [tip_scope bt])
      (Or.inl (empty_subset _)) (Or.inl (empty_subset _)) (Or.inl (singleton_subset_iff.mpr bi))
    simpa only [empty_union,norm,one_mul] using e
  have fac (w : State n) :
      (if ∀ k ∈ ({i} ∪ {t} : Finset _), w k = x k then M.joint w else 0) =
      (if ∀ k ∈ ({i} : Finset _), w k = x k then M.doJoint {t} x w else 0) * M.cpt t x (x t) := by
    have e := M.local_ t w x (by simp [J,bar])
    by_cases h : w t = x t
    · simp only [Model.doJoint,Model.joint,← erase_eq,← mul_prod_erase univ _ (mem_univ t),
        forall_mem_union,mem_singleton,forall_eq,h,e,ite_true,and_true]
      split <;> simp [mul_comm]
    simp [Model.doJoint,h]
  have ft : marg M.joint {t} x = M.cpt t x (x t) := by
    have eq (w : State n) : (if ∀ j ∈ ({t} : Finset _), w j = x j then M.joint w else 0) =
        M.doJoint {t} x w * M.cpt t x (x t) := by
      by_cases e : w t = x t
      · have et := M.local_ t w x (by simp [J,bar])
        simp [Model.doJoint,e,Model.joint,← erase_eq,← mul_prod_erase univ _ (mem_univ t),et,mul_comm]
      simp [Model.doJoint,e]
    rw [marg,sum_filter]
    simp only [mem_singleton,forall_eq] at eq ⊢
    simp only [eq,← sum_mul,M.sum_doJoint (sub_ac hG s),one_mul]
  rw [ft,← obs]
  simp only [marg,sum_filter,sum_mul]
  exact sum_congr rfl fun w _ => fac w


private theorem into_root (root : G t = ∅) (p : Reach G i t) : i = t := by
  rcases p.cases_tail with rfl|⟨j,_,e⟩
  · rfl
  simp [root] at e

private theorem top_source (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3))
    (root : G t = ∅)
    (sj : J.Sub G) (sink : ∀ i, t ∉ J i)
    (si : i ∈ scope G (canopy G V y)) (it : i ≠ t)
    (hi : i ∈ R 2 ∨ (i ∉ V ∧ DSep J {i} (insert t (R 3)) (R 2)))
    (a : Fin n) (p : Reach J a i) :
    (¬ Reach J a t) ∧
    ∀ j ∈ scope G (canopy G V y), j ≠ t → i ≠ j →
      (j ∈ R 3 ∨ (j ∉ V ∧ DSep J {j} (insert t (R 2)) (R 3))) →
      (i ∈ V ∨ j ∈ V) → ¬ Reach J a j := by
  have ac := sub_ac hG sj
  have hx : ({i} : Finset _) ⊆ R 2 ∨
      (Disjoint {i} V ∧ DSep J {i} (insert t (R 3)) (R 2)) := by
    simpa [it] using hi
  constructor
  · intro q
    have e := into_root root (reach_mono sj q)
    subst a
    exact it (reach_from_sink sink p).symm
  intro j sj' jt ij hj one r
  apply clash ac _ ij p r
  intro M x
  have q := top_moment hG hr hv ev sj M x {i} {j} (union_subset (singleton_subset_iff.mpr si) (singleton_subset_iff.mpr sj'))
    (by simpa using one) hx (by simpa using hj)
  rwa [action_sink ac M sink (by simp [jt.symm,it.symm])] at q

/- Keep the part leading from h to the first member a of V, and make
a the only exit. Paths onwards from a avoiding arrows out of T survive. -/
private theorem isolate_path (hG : Acyclic G) (tv : t ∈ V) (_av : a ∈ V)
    (_nh : h ∉ V) (p : Reach (under G V) h a) :
    ∃ J : Graph (Fin n), J.Sub G ∧ (∀ i, t ∉ J i) ∧ Reach J h a ∧
      (∀ j, Reach (under G {t}) a j → Reach J a j) ∧
      ∀ X Z, X ⊆ V → a ∉ X → a ∈ Z → DSep J {h} X Z := by
  classical
  let L := ancestors (under G V) {a}
  let J : Graph (Fin n) := fun i =>
    if i ∈ L then under G V i else under G {t} i \ (L \ {a})
  have sub : J.Sub G := by
    intro i j e
    unfold J at e; split at e
    · exact (mem_sdiff.mp e).1
    exact (mem_sdiff.mp (mem_sdiff.mp e).1).1
  have la : a ∈ L := seed_mem_ancestors _ _ (mem_singleton_self _)
  have only (i) (il : i ∈ L) (iv : i ∈ V) : i = a :=
    reach_from_sink (fun _ e => (mem_sdiff.mp e).2 iv) ((mem_ancestors_singleton_iff _ _ _).mp il)
  refine ⟨J,sub,?_,?_,?_,?_⟩
  · intro i; unfold J; split <;> simp [under,tv]
  · clear _nh; induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head e q ih =>
      exact ih.head (by simpa only [J,L,ite_eq_left ((mem_ancestors_singleton_iff _ _ _).mpr q)] using e)
  · obtain ⟨r,rank⟩ := id hG
    intro j q
    have le (i) (hi : i ∈ L) : r i ≤ r a :=
      reach_rank rank (reach_mono (sub_under _ _) ((mem_ancestors_singleton_iff _ _ _).mp hi))
    induction q with
    | refl => exact .refl
    | @tail i j q e ih =>
      have gi := reach_mono (sub_under _ _) q
      have ni : i ∉ L \ {a} := by
        intro hi
        exact (not_lt_of_ge (le i (mem_sdiff.mp hi).1))
          (reach_rank_strict rank gi (by simpa [eq_comm] using (mem_sdiff.mp hi).2))
      have nj : j ∉ L := fun hi => (not_lt_of_ge (le _ hi))
        ((reach_rank rank gi).trans_lt (rank _ _ (mem_sdiff.mp e).1))
      exact ih.tail (by rw [show J j = _ from ite_eq_right nj]; exact mem_sdiff.mpr ⟨e,ni⟩)
  intro X Z xv ax az
  apply sep_coloring (· ∈ L)
  · simpa [L,mem_ancestors_singleton_iff] using p
  · exact fun i hi il => ax (only i il (xv hi) ▸ hi)
  intro c _ i hi ni j hj nj
  have edge (i) (hi : i ∈ insert c (J c)) (ni : i ∉ Z) : i ∈ L ↔ c ∈ L := by
    rcases mem_insert.mp hi with rfl|e
    · rfl
    unfold J at e; split at e
    next hc => exact iff_of_true (ancestors_parent_closed _ _ hc e) hc
    next hc => exact iff_of_false (fun h => (mem_sdiff.mp e).2
      (mem_sdiff.mpr ⟨h,by simp [ne_of_mem_of_not_mem az ni |>.symm]⟩)) hc
  exact (edge i hi ni).trans (edge j hj nj).symm

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

private theorem anc_piece (hc : i ∈ ancestors G (insert y V)) :
    i ∈ canopy G V y ∨ i ∈ ancestors G V := by
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  rcases mem_insert.mp hv with rfl|hv
  · rcases reach_under_or_through V p with q|⟨u,hu,q,_⟩
    · exact Or.inl ((mem_ancestors_singleton_iff _ _ _).mpr q)
    exact Or.inr ((mem_ancestors_iff_reaches _ _ _).mpr ⟨u,hu,q⟩)
  exact Or.inr ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,hv,p⟩)

private def Zone (G : Graph (Fin n)) (V : Finset (Fin n)) (y i : Fin n) :=
  i ∈ canopy G V y ∨
    ∃ h ∈ canopy G V y, h ∈ ancestors G V ∧ i ∈ band G V h

private theorem zone_edge (hc : j ∈ ancestors G (insert y V)) (e : i ∈ G j)
    (ni : i ∉ V) : Zone G V y i ↔ Zone G V y j := by
  have top (h : j ∈ canopy G V y) : i ∈ canopy G V y :=
    ancestors_parent_closed _ _ h (mem_sdiff.mpr ⟨e,ni⟩)
  rcases anc_piece hc with h|h
  · exact iff_of_true (Or.inl (top h)) (Or.inl h)
  constructor
  · rintro (hi|⟨v,hv,av,bi⟩)
    · exact Or.inr ⟨i,hi,ancestors_parent_closed _ _ h e,
        in_band.mpr ((clan_edge h e ni).mp clan_self)⟩
    exact Or.inr ⟨v,hv,av,in_band.mpr ((clan_edge h e ni).mp (in_band.mp bi))⟩
  rintro (hj|⟨v,hv,av,bj⟩)
  · exact Or.inl (top hj)
  exact Or.inr ⟨v,hv,av,in_band.mpr ((clan_edge h e ni).mpr (in_band.mp bj))⟩

/- Failure of the outcome removal test places each remaining variable
in a family connected to the outcome. -/
private theorem zone_cover (ny : y ∉ V) (ha : a ∈ V)
    (sep : ¬ DSep G {y} {a} (V \ {a})) :
    ∃ c, Zone G V y c ∧ a ∈ insert c (G c) := by
  by_contra hn
  apply sep
  apply sep_coloring (fun i => Zone G V y i ∧ i ∉ V)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact ⟨Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _)),ny⟩
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact fun h => h.2 ha
  rw [union_assoc,singleton_union a,← erase_eq,insert_erase ha,singleton_union,erase_eq]
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ V \ {a}) :
      (Zone G V y k ∧ k ∉ V) ↔ Zone G V y c := by
    have f (z : Zone G V y c) : k ∉ V := by
      intro kv
      have e : k = a := by_contra fun ne => nk (mem_sdiff.mpr ⟨kv,by simp [ne]⟩)
      exact hn ⟨c,z,e ▸ hk⟩
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun z => ⟨z,f z⟩⟩
    exact ⟨fun z => (zone_edge hc e z.2).mp z.1,fun z => ⟨(zone_edge hc e (f z)).mpr z,f z⟩⟩
  exact (aux _ hi ni).trans (aux _ hj nj).symm

private theorem red_y (hr : Binding R t y) (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3)) (ha : a ∈ V) (ne : a ≠ t) :
    ¬ DSep G {y} {a} (V \ {a}) := by
  have ab := (apart hr).2.2.2.2.2
  subst V
  rcases mem_union.mp ((mem_insert.mp ha).resolve_left ne) with aa|bb
  · have e : insert t (R 2 ∪ R 3) \ {a} = insert t (R 2 \ {a} ∪ R 3) := by
      ext i; simp only [mem_sdiff,mem_insert,mem_singleton,mem_union]
      have := disjoint_left.mp ab aa
      grind
    rw [e]; exact (red.1 a aa).2
  have e : insert t (R 2 ∪ R 3) \ {a} = insert t (R 2 ∪ R 3 \ {a}) := by
    ext i; simp only [mem_sdiff,mem_insert,mem_singleton,mem_union]
    have := disjoint_right.mp ab bb
    grind
  rw [e]; exact (red.2 a bb).2

private theorem sink_block {X : Finset (Fin n)}
    (_hh : h ∈ ancestors G V) (ha : a ∈ band G V h) (av : a ∈ V)
    (sink : ∀ c ∈ ancestors G V, a ∉ G c) (xv : X ⊆ V)
    (dis : Disjoint (scope G (band G V h)) X) :
    DSep G X {a} (V \ (insert a X)) := by
  apply DSep.symm
  apply sep_coloring (fun i => i ∈ band G V h ∧ (i = a ∨ i ∉ V))
  · intro i hi; obtain rfl := mem_singleton.mp hi; exact ⟨ha,Or.inl rfl⟩
  · exact fun i hi p => disjoint_left.mp dis (self_scope p.1) hi
  have e : {a} ∪ X ∪ (V \ insert a X) = V := by
    ext i
    have x : i ∈ X → i ∈ V := fun h => xv h
    have a' : i = a → i ∈ V := by rintro rfl; exact av
    simp only [mem_union,mem_insert,mem_sdiff,mem_singleton]; tauto
  rw [e]
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ V \ insert a X) :
      (k ∈ band G V h ∧ (k = a ∨ k ∉ V)) ↔ c ∈ band G V h := by
    by_cases kv : k ∈ V
    · have vv : k = a ∨ k ∈ X := mem_insert.mp (by_contra fun e => nk (mem_sdiff.mpr ⟨kv,e⟩))
      rcases vv with rfl|x
      · have eq := (mem_insert.mp hk).resolve_right (sink _ hc)
        rw [← eq]; simp
      exact iff_of_false (fun z => disjoint_left.mp dis (self_scope z.1) x)
        (fun z => disjoint_left.mp dis (in_scope.mpr ⟨_,z,hk⟩) x)
    simp only [kv,not_false_eq_true,or_true,and_true,in_band]
    rcases mem_insert.mp hk with rfl|e
    · rfl
    exact clan_edge hc e kv
  exact (aux _ hi ni).trans (aux _ hj nj).symm

private theorem terminal_tip (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3)) (ha : a ∈ V) (ne : a ≠ t)
    (sink : ∀ c ∈ ancestors G V, a ∉ G c) : Tip G V y a := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨c,hc,ac⟩ := zone_cover ny ha (red_y hr red ev ha ne)
  rcases hc with hc|⟨h,ht,hh,bc⟩
  · exact ⟨ha,c,hc,(mem_insert.mp ac).resolve_left (ne_of_mem_of_not_mem ha (hidden_top ny hc))⟩
  have eq := (mem_insert.mp ac).resolve_right (sink c (clan_sub hh (in_band.mp bc)))
  subst c
  have pure := band_pure hG hr hv ev hh ht
  have no (X) (xv : X ⊆ V) (d : Disjoint (scope G (band G V h)) X) :=
    sink_block hh bc ha sink xv d
  exfalso
  have aa := self_scope (G := G) bc
  subst V
  rcases mem_union.mp ((mem_insert.mp ha).resolve_left ne) with h2|h3
  · apply (red.1 a h2).1
    have e : insert t (R 2 ∪ R 3) \ insert a (insert t (R 3)) = R 2 \ {a} := by
      ext i; simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
      have d : i ∈ R 2 → i ∉ R 3 := fun q => disjoint_left.mp ab q
      grind
    rw [← e]
    exact no _ (insert_subset_insert _ subset_union_right)
      (pure.resolve_right (fun d => disjoint_left.mp d aa (mem_insert_of_mem h2)))
  apply (red.2 a h3).1
  have e : insert t (R 2 ∪ R 3) \ insert a (insert t (R 2)) = R 3 \ {a} := by
    ext i; simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
    have d : i ∈ R 2 → i ∉ R 3 := fun q => disjoint_left.mp ab q
    grind
  rw [← e]
  exact no _ (insert_subset_insert _ subset_union_left)
    (pure.resolve_left (fun d => disjoint_left.mp d aa (mem_insert_of_mem h3)))

private def Leads (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (A : Finset (Fin n)) (i : Fin n) :=
  ∃ v ∈ A, Tip G V y v ∧ Reach (under G {t}) i v

private def Other (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (B : Finset (Fin n)) (i : Fin n) :=
  Reach (under G {t}) i t ∨ Leads G V t y B i

/- In a reduced binding, a latest descendant in V is either T or has
an arrow into the ancestors of Y reached without crossing V. -/
private theorem routes (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3)) (hi : i ∈ ancestors G V) :
    Leads G V t y (R 2) i ∨ Other G V t y (R 3) i := by
  classical
  obtain ⟨r,rank⟩ := id hG
  let D := V.filter (Reach G i)
  obtain ⟨k,hk,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  obtain ⟨v,hv',mx⟩ := D.exists_max_image r ⟨k,mem_filter.mpr ⟨hk,q⟩⟩
  obtain ⟨vv,p⟩ := mem_filter.mp hv'
  have sink (c) (hc : c ∈ ancestors G V) (e : v ∈ G c) : False := by
    obtain ⟨j,hj,f⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    exact (not_lt_of_ge (mx _ (mem_filter.mpr ⟨hj,(p.tail e).trans f⟩)))
      ((rank _ _ e).trans_le (reach_rank rank f))
  have tt (p : Reach G i t) : Other G V t y (R 3) i :=
    Or.inl (reach_under_of_rank rank _ p fun u hu => Or.inl (by rw [mem_singleton.mp hu]))
  by_cases ne : v = t
  · exact Or.inr (tt (ne ▸ p))
  have tip := terminal_tip hG hr hv red ev vv ne sink
  rcases reach_under_or_through {t} p with q|⟨u,hu,q,_⟩
  · rw [ev] at vv
    rcases mem_union.mp ((mem_insert.mp vv).resolve_left ne) with va|vb
    · exact Or.inl ⟨v,va,tip,q⟩
    exact Or.inr (Or.inr ⟨v,vb,tip,q⟩)
  exact Or.inr (tt (mem_singleton.mp hu ▸ q))

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
/- Classify ancestors by whether they reach an A tip in the graph
with arrows out of T removed. The moment tests exclude reaching both
an A tip and either T or a B tip. The first member of V reached from
an internal outcome ancestor must respect the same classification. -/
private def PaintOK (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (A B : Finset (Fin n)) :=
  (∀ i, Leads G V t y A i → ¬ Other G V t y B i) ∧
  (∀ h ∈ canopy G V y, ∀ i ∈ V, Reach (under G V) h i →
    (i ∈ insert t A → ¬ Other G V t y B i) ∧
    (i ∈ B → ¬ Leads G V t y A i))

private theorem lead_edge (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3))
    (ok : PaintOK G V t y (R 2) (R 3))
    (hj : j ∈ ancestors G V) (e : i ∈ G j) (nt : i ≠ t) :
    Leads G V t y (R 2) i ↔ Leads G V t y (R 2) j := by
  have e' : i ∈ under G {t} j := mem_sdiff.mpr ⟨e,by simp [nt]⟩
  constructor
  · intro hi
    apply (routes hG hr hv red ev hj).resolve_right
    rintro (p|⟨v,hv,tip,q⟩)
    · exact ok.1 _ hi (Or.inl (p.head e'))
    exact ok.1 _ hi (Or.inr ⟨_,hv,tip,q.head e'⟩)
  rintro ⟨v,hv,tip,q⟩
  exact ⟨_,hv,tip,q.head e'⟩

private theorem band_paint (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3))
    (ok : PaintOK G V t y (R 2) (R 3))
    (hh : h ∈ ancestors G V) (ht : h ∈ canopy G V y)
    (si : i ∈ scope G (band G V h)) (iv : i ∈ V) (nt : i ≠ t) :
    Leads G V t y (R 2) i ↔ i ∈ R 2 := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have tv : t ∈ V := by simp [ev]
  have u := hh
  rw [← cut_anc] at u
  obtain ⟨k,kv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp u
  have kb : k ∈ band G V h := by
    have eq (b) (r : Reach (under G V) b k) : Clan G V h b ↔ Clan G V h k := by
      induction r using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head e q ih =>
        exact (clan_edge ((mem_ancestors_iff_reaches _ _ _).mpr ⟨k,kv,reach_mono (sub_under _ _) q⟩)
          (mem_sdiff.mp e).1 (mem_sdiff.mp e).2).trans ih
    exact in_band.mpr ((eq _ p).mp clan_self)
  have parity : Leads G V t y (R 2) i ↔ Leads G V t y (R 2) k := by
    obtain ⟨c,hc,e⟩ := in_scope.mp si
    have d := clan_sub hh (in_band.mp hc)
    have first : Leads G V t y (R 2) i ↔ Leads G V t y (R 2) c := by
      rcases mem_insert.mp e with rfl|g
      · rfl
      exact lead_edge hG hr hv red ev ok d g nt
    apply first.trans
    exact clan_ind hh _ (fun _ b _ g n =>
      lead_edge hG hr hv red ev ok (clan_sub hh (in_band.mp b)) g
        (ne_of_mem_of_not_mem tv n).symm) hc kb
  obtain ⟨ca,cb⟩ := ok.2 h ht k kv p
  have iv' := iv
  rw [ev] at iv' kv
  rw [parity]
  rcases band_pure hG hr hv ev hh ht with d|d
  · have ia := (mem_union.mp ((mem_insert.mp iv').resolve_left nt)).resolve_right (fun x => disjoint_left.mp d si (mem_insert_of_mem x))
    have ka : k ∈ insert t (R 2) := mem_insert.mpr ((mem_insert.mp kv).imp_right
      (fun h => (mem_union.mp h).resolve_right (fun x => disjoint_left.mp d (self_scope kb) (mem_insert_of_mem x))))
    exact iff_of_true ((routes hG hr hv red ev (clan_sub hh (in_band.mp kb))).resolve_right (ca ka)) ia
  have nk := disjoint_left.mp d (self_scope kb)
  have bk := (mem_union.mp ((mem_insert.mp kv).resolve_left (fun e => nk (mem_insert.mpr
    (Or.inl e))))).resolve_left (fun e => nk (mem_insert_of_mem e))
  exact iff_of_false (cb bk) (fun e => disjoint_left.mp d si (mem_insert_of_mem e))

private theorem painted (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3))
    (ok : PaintOK G V t y (R 2) (R 3))
    (iv : i ∈ V) (nt : i ≠ t) :
    Leads G V t y (R 2) i ↔ i ∈ R 2 := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨c,hc,e⟩ := zone_cover ny iv (red_y hr red ev iv nt)
  rcases hc with hc|⟨h,ht,hh,b⟩
  · have tip : Tip G V y i := ⟨iv,c,hc,(mem_insert.mp e).resolve_left
      (ne_of_mem_of_not_mem iv (hidden_top ny hc))⟩
    rw [ev] at iv
    rcases mem_union.mp ((mem_insert.mp iv).resolve_left nt) with ia|ib
    · exact iff_of_true ⟨i,ia,tip,.refl⟩ ia
    exact iff_of_false (fun l => ok.1 i l (Or.inr ⟨i,ib,tip,.refl⟩)) (disjoint_right.mp ab ib)
  exact band_paint hG hr hv red ev ok hh ht (in_scope.mpr ⟨_,b,e⟩) iv nt

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

private theorem paint_ok (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (root : G t = ∅) (ev : V = insert t (R 2 ∪ R 3)) :
    PaintOK G V t y (R 2) (R 3) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have tv : t ∈ V := by simp [ev]
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  have pair := disjoint_insert_left.mpr ⟨tb,ab⟩
  constructor
  · rintro i ⟨v,va,tip,q⟩
    have r := top_source hG hr hv ev root (sub_under G {t}) (by intro i; simp [under])
      (tip_scope tip) (ne_of_mem_of_not_mem va ta) (Or.inl va) i q
    rintro (it|⟨j,jb,tj,p⟩)
    · exact r.1 it
    exact r.2 j (tip_scope tj) (ne_of_mem_of_not_mem jb tb)
      (ne_of_mem_of_not_mem va (disjoint_right.mp ab jb)) (Or.inl jb) (Or.inl tip.1) p
  intro h hh i iv p
  have nh := hidden_top ny hh
  have ht := (ne_of_mem_of_not_mem tv nh).symm
  obtain ⟨J,s,sink,q,lift,sep⟩ := isolate_path hG tv iv nh p
  have left : insert t (R 2) ⊆ V := by rw [ev]; exact insert_subset_insert _ subset_union_left
  have right : insert t (R 3) ⊆ V := by rw [ev]; exact insert_subset_insert _ subset_union_right
  constructor
  · intro ia
    have ne : i ≠ t := by
      rintro rfl
      exact ht (into_root root (reach_mono s q))
    have m := (mem_insert.mp ia).resolve_left ne
    have outside : i ∉ insert t (R 3) := by simp [ne,disjoint_left.mp ab m]
    have r := top_source hG hr hv ev root s sink (self_scope hh) ht
      (Or.inr ⟨nh,sep _ _ right outside m⟩) h .refl
    rintro (it|⟨j,jb,tj,pj⟩)
    · exact r.1 (q.trans (lift _ it))
    exact r.2 j (tip_scope tj) (ne_of_mem_of_not_mem jb tb)
      (ne_of_mem_of_not_mem tj.1 nh).symm (Or.inl jb) (Or.inr tj.1) (q.trans (lift _ pj))
  rintro ib ⟨j,ja,tj,pj⟩
  have r := top_source hG hr hv ev root s sink (tip_scope tj) (ne_of_mem_of_not_mem ja ta)
    (Or.inl ja) h (q.trans (lift _ pj))
  exact r.2 h (self_scope hh) ht (ne_of_mem_of_not_mem tj.1 nh)
    (Or.inr ⟨nh,sep _ _ left (disjoint_right.mp pair ib) ib⟩) (Or.inl tj.1) .refl


private theorem pre (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) :
    t ∉ ancestors G (R 2 ∪ R 3) := by
  intro h
  obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  have nt : t ∉ R 2 ∪ R 3 := by simp [(apart hr).2.1,(apart hr).2.2.1]
  have f (v) (m : v ∈ R 2 ∪ R 3) (tip : Tip G (insert t (R 2 ∪ R 3)) y v)
      (q : Reach (under G {t}) i v) : False :=
    tip_pre hG hr hv rfl tip m (p.trans (reach_mono (sub_under _ _) q))
  rcases routes hG hr hv red rfl (seed_mem_ancestors _ _ (mem_insert_of_mem hi)) with
      ⟨v,m,tip,q⟩|q|⟨v,m,tip,q⟩
  · exact f v (mem_union_left _ m) tip q
  · obtain ⟨rank,d⟩ := hG
    exact (not_lt_of_ge (reach_rank d (reach_mono (sub_under _ _) q)))
      (reach_rank_strict d p (ne_of_mem_of_not_mem hi nt).symm)
  exact f v (mem_union_right _ m) tip q

private theorem pre_edge (hG : Acyclic G) (pre : t ∉ ancestors G U)
    (hc : i ∈ ancestors G (insert t U)) (e : j ∈ G i) : j ≠ t := by
  rintro rfl
  obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  rcases mem_insert.mp hk with rfl|hk
  · obtain ⟨r,d⟩ := hG
    exact (not_lt_of_ge (reach_rank d p)) (d _ _ e)
  exact pre ((mem_ancestors_iff_reaches _ _ _).mpr ⟨k,hk,p.head e⟩)

/- With a root treatment, the classification separates A from the
treatment and B in the ancestral graph. -/
private theorem no_A (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (np : t ∉ ancestors G (R 2 ∪ R 3)) (ev : V = insert t (R 2 ∪ R 3)) (ok : PaintOK G V t y (R 2) (R 3)) :
    R 2 = ∅ := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro a ha
  apply (red.1 a ha).1
  have tV : t ∈ V := by simp [ev]
  have aV : a ∈ V := by simp [ev,ha]
  apply sep_coloring (fun i => ¬ Leads G V t y (R 2) i)
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact fun h => ok.1 _ h (Or.inl .refl)
    have iv : i ∈ V := by simp [ev,hi]
    exact fun h => disjoint_right.mp ab hi ((painted hG hr hv red ev ok iv
      (ne_of_mem_of_not_mem hi tb)).mp h)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact not_not.mpr ((painted hG hr hv red ev ok aV (ne_of_mem_of_not_mem ha ta)).mpr ha)
  have eq : insert t (R 3) ∪ {a} ∪ (R 2 \ {a}) = V := by
    rw [ev]; ext i
    have h : i = a → i ∈ R 2 := by rintro rfl; exact ha
    simp only [mem_union,mem_insert,mem_sdiff,mem_singleton]; tauto
  rw [eq]
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (G c)) (_nk : k ∉ (R 2 \ {a})) :
      Leads G V t y (R 2) k ↔ Leads G V t y (R 2) c := by
    rcases mem_insert.mp hk with rfl|g
    · rfl
    exact lead_edge hG hr hv red ev ok hc g (pre_edge hG np (ev ▸ hc) g)
  exact not_congr ((aux i hi ni).trans (aux j hj nj).symm)

private theorem backdoor (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (v : V = insert t (R 2 ∪ R 3)) :
    DSep (under G {t}) {t} {y} (R 2 ∪ R 3) := by
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have ny : y ∉ V := by simp [v,ty.symm,ya,yb]
  have tv : t ∈ V := by simp [v]
  have nt : ¬ Zone G V y t := by
    rintro (ht|⟨h,ht,ah,b⟩)
    · exact hidden_top ny ht tv
    rcases band_pure hG hr hv v ah ht with d|d <;>
      exact disjoint_left.mp d (self_scope b) (mem_insert_self _ _)
  apply DSep.symm
  apply sep_coloring (fun i => Zone G V y i)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))
  · simpa using nt
  intro c hc i hi ni j hj nj
  have e : {y} ∪ {t} ∪ (R 2 ∪ R 3) = insert y V := by rw [union_assoc,singleton_union,singleton_union,v]
  rw [e] at hc
  obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  have gc := (mem_ancestors_iff_reaches _ _ _).mpr ⟨_,hk,reach_mono (sub_under _ _) p⟩
  have aux (i) (hi : i ∈ insert c (under G {t} c)) (ni : i ∉ R 2 ∪ R 3) :
      Zone G V y i ↔ Zone G V y c := by
    rcases mem_insert.mp hi with rfl|g
    · rfl
    exact zone_edge gc (mem_sdiff.mp g).1 (by rw [v]; simp [ni,show i ≠ t by simpa using (mem_sdiff.mp g).2])
  exact (aux _ hi ni).trans (aux _ hj nj).symm

private theorem avoid_sub {S : Finset (Fin n)} (np : t ∉ ancestors G U)
    (sub : S ⊆ U) : t ∉ ancestors G S := by
  intro h
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  exact np ((mem_ancestors_iff_reaches _ _ _).mpr ⟨v,sub hv,p⟩)

private theorem root_sep (hG : Acyclic G) (root : G t = ∅)
    (np : t ∉ ancestors G (insert a U)) : DSep G {t} {a} U := by
  have at' : a ≠ t := by
    rintro rfl
    exact np (seed_mem_ancestors _ _ (mem_insert_self _ _))
  apply sep_coloring (· = t) (by simp) (by simp [at'])
  rw [union_assoc,singleton_union,singleton_union]
  intro c hc i hi _ j hj _
  have e (k) (hk : k ∈ insert c (G c)) : k = t ↔ c = t := by
    rcases mem_insert.mp hk with rfl|g
    · rfl
    exact iff_of_false (pre_edge hG np hc g) (by rintro rfl; simp [root] at g)
  exact (e _ hi).trans (e _ hj).symm

/- In the graph with a root treatment, summing over its values
removes it from the conditioning set of an outcome removal. -/
private theorem forget_root (hG : Acyclic G) (root : G t = ∅)
    (np : t ∉ ancestors G (insert a U)) (ty : t ≠ y)
    (ay : a ≠ y) (au : a ∉ U) (yu : y ∉ U)
    (ds : DSep G {y} {a} (insert t U)) : DSep G {a} {y} U := by
  have nt : t ∉ insert a U := fun h => np (seed_mem_ancestors _ _ h)
  obtain ⟨ta,tu⟩ := not_or.mp (mt mem_insert.mpr nt)
  apply completeSep (by simp [ay]) (by simp [au]) (by simp [yu])
  intro M w
  have he (z : State n) :
      cond M.joint {a} (insert t ({y} ∪ U)) z = cond M.joint {a} U z := by
    rw [← union_insert,globalMarkov hG M ds.symm]
    exact globalMarkov hG M (root_sep hG root np).symm z
  have tu' : t ∉ ({y} ∪ U) := by simp [ty,tu]
  have sumOne : ∑ v, cond M.joint {t} ({y} ∪ U) (Function.update w t v) = 1 := by
    have q := sum_cond_added M.joint ∅ ({y} ∪ U) (notMem_empty t) tu' w
    rw [insert_empty,show cond M.joint ∅ ({y} ∪ U) w = 1 by
      rw [cond,empty_union,div_self (positive_margin _ _ _).ne']] at q
    exact q
  rw [← tot M {a} ({y} ∪ U) (by simp [ta] : t ∉ ({a} : Finset _)) tu' w]
  simp only [he,const_cond M.joint (by simp [ta] : t ∉ ({a} : Finset _)) tu,← mul_sum,sumOne,mul_one]

private theorem decompose (ds : DSep G (insert t B) {a} A)
    (ab : Disjoint A B) (na : a ∉ A) : DSep G {a} B A := by
  obtain ⟨P,l,r,h⟩ := moral_region _ ds.symm
  apply sep_coloring P
  · exact fun _ hi => l _ hi (by rwa [mem_singleton.mp hi])
  · exact fun _ hi => r _ (mem_insert_of_mem hi) (disjoint_right.mp ab hi)
  intro c hc i hi ni j hj nj
  have mem : c ∈ ancestors G ({a} ∪ insert t B ∪ A) := by
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    have sub : {a} ∪ B ∪ A ⊆ ({a} ∪ insert t B ∪ A) :=
      union_subset_union (union_subset_union Subset.rfl (subset_insert _ _)) Subset.rfl
    exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,sub hv,p⟩
  exact ⟨h _ mem _ hi ni _ hj nj,h _ mem _ hj nj _ hi ni⟩

private theorem root_empty (hG : Acyclic G) (root : G t = ∅)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) : R 2 = ∅ ∧ R 3 = ∅ := by
  have np := pre hG hr hv red
  have e := no_A hG hr hv red np rfl (paint_ok hG hr hv root rfl)
  refine ⟨e,eq_empty_iff_forall_notMem.mpr ?_⟩
  intro b hb
  apply (red.2 _ hb).1
  rw [e,insert_empty]
  apply root_sep hG root
  rw [← erase_eq,insert_erase hb]
  exact avoid_sub np subset_union_right

private theorem cut_sub (G : Graph (Fin n)) (t : Fin n) : (bar G {t}).Sub G := by
  intro i
  unfold bar
  split
  · exact empty_subset _
  exact Subset.rfl

private theorem transfer_drop (hG : Acyclic G) (ty : t ≠ y) (ay : a ≠ y)
    (na : a ∉ A) (nb : a ∉ B) (ab : Disjoint A B) (yu : y ∉ A ∪ B)
    (np : t ∉ ancestors G (insert a (A ∪ B)))
    (hd : DSep (bar G {t}) (insert t B) {a} A ∨
          DSep (bar G {t}) {y} {a} (insert t (A ∪ B))) :
    (DSep (bar G {t}) {a} B A ∧ t ∉ ancestors G A ∧ t ∉ ancestors G {a}) ∨
      DSep (bar G {t}) {a} {y} (A ∪ B) := by
  rcases hd with d|d
  · exact Or.inl ⟨decompose d ab na,avoid_sub np (subset_union_left.trans (subset_insert _ _)),
      avoid_sub np (by simp)⟩
  right
  have s := cut_sub G t
  apply forget_root (sub_ac hG s) (by simp [bar]) _ ty ay (by simp [na,nb]) yu d
  intro h
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  exact np ((mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,reach_mono s p⟩)

private theorem dropA2_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D_2 0).HoldsSets G (isolateRole R 0 v) ↔
    (DSep (bar G {t}) {v} (R 3) (R 2 \ {v}) ∧ t ∉ ancestors G (R 2 \ {v}) ∧
      t ∉ ancestors G {v}) ∨ DSep (bar G {t}) {v} {y} ((R 2 \ {v}) ∪ R 3) := by
  have h0 : isolateRole R 0 v 0 = {t} := by
    change remove R 0 v 0 = _
    exact (removed hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (removed hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = R 3 := by
    change Function.update R 2 (R 2 \ {v}) 3 = _
    rw [Function.update_of_ne (by decide)]
  have h4 : isolateRole R 0 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D_2, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

private theorem dropB2_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D_2 1).HoldsSets G (isolateRole R 1 v) ↔
    (DSep (bar G {t}) {v} (R 2) (R 3 \ {v}) ∧ t ∉ ancestors G (R 3 \ {v}) ∧
      t ∉ ancestors G {v}) ∨ DSep (bar G {t}) {v} {y} (R 2 ∪ (R 3 \ {v})) := by
  have h1 : isolateRole R 1 v 1 = {y} := (removed hr 1 v).outcome
  have h0 : isolateRole R 1 v 0 = {t} := (removed hr 1 v).treatment
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D_2, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

private theorem cut_drop (hG : Acyclic G) (hr : Binding R t y)
    (np : t ∉ ancestors G (R 2 ∪ R 3))
    (i : Fin 2) (v : Fin n) (hin : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets (bar G {t}) (isolateRole R i v)) :
    (D_2 i).HoldsSets G (isolateRole R i v) := by
  obtain ⟨ty,_,_,ya,yb,ab⟩ := apart hr
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · change v ∈ R 2 at hin
    apply (dropA2_iff G hr _).mpr
    exact transfer_drop hG ty (ne_of_mem_of_not_mem hin ya) (by simp)
      (disjoint_left.mp ab hin) (ab.mono_left sdiff_subset) (by simp [ya,yb])
      (by rwa [← insert_union,← erase_eq,insert_erase hin]) ((dropA_iff _ hr _).mp hd)
  change v ∈ R 3 at hin
  apply (dropB2_iff G hr _).mpr
  have d := (dropB_iff _ hr _).mp hd
  rw [union_comm (R 2)] at d ⊢
  exact transfer_drop hG ty (ne_of_mem_of_not_mem hin yb) (by simp)
    (disjoint_right.mp ab hin) (ab.symm.mono_left sdiff_subset) (by simp [ya,yb])
    (by rwa [← insert_union,← erase_eq,insert_erase hin,union_comm]) d

end

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/- Run the same reduction first in G and then in the graph with
incoming arrows at t deleted. -/
private theorem reduce_valid (hG : Acyclic G) (P : (Fin 4 → Finset (Fin n)) → Prop)
    (base : ∀ R : Fin 4 → Finset (Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y →
      Reduced G t y (R 2) (R 3) → P R)
    (step : ∀ R : Fin 4 → Finset (Fin n), Binding R t y →
      ∀ (i : Fin 2) (v : Fin n), v ∈ R i.succ.succ →
        (D i).HoldsSets G (isolateRole R i v) → P (remove R i v) → P R)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    P R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply step R hr i v hin hd
      refine ih _ ((size_remove i v hin).trans_eq hm) (removed hr i v) ?_ rfl
      intro card M x
      rw [← removal_preserves hG hr i v hin hd, hv card M x]
    · refine base R hr hv ⟨?_,?_⟩
      · intro v h
        exact not_or.mp (fun hh => rem ⟨0,v,h,(dropA_iff G hr v).mpr hh⟩)
      · intro v h
        exact not_or.mp (fun hh => rem ⟨1,v,h,(dropB_iff G hr v).mpr hh⟩)

private theorem cut_pruned (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (np : t ∉ ancestors G (R 2 ∪ R 3)) : Crit.Pruned C_2 D_2 G R := by
  have s := cut_sub G t
  have ac := sub_ac hG s
  have val : SetFormula.ValidAll (bar G {t}) (F.bindSets R) t y :=
    fun card => (hv card).anti s
  refine reduce_valid ac (fun S => t ∉ ancestors G (S 2 ∪ S 3) → Crit.Pruned C_2 D_2 G S)
    ?_ ?_ hr val np
  · intro S hs vs red _
    obtain ⟨e,f⟩ := root_empty ac (by simp [bar]) hs vs red
    exact Crit.Pruned.base _ (by simp [C_2,Crit.HoldsSets,e,f])
  intro S hs i v hin hd ih nt
  have sub (j : Fin 4) : remove S i v j ⊆ S j := by
    by_cases h : j = i.succ.succ
    · subst j
      rw [remove,Function.update_self]
      exact sdiff_subset
    simp [remove, Function.update_of_ne h]
  exact Crit.Pruned.step _ i v hin (cut_drop hG hs nt i v hin hd)
    (ih (avoid_sub nt (union_subset_union (sub 2) (sub 3))))

private theorem regroup_id (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  have hs : ∀ i : Fin 4, (![[0], [1], [2], [3]] : Fin 4 → List (Fin 4)) i = [i] :=
    by decide
  funext i
  simp only [regroup, hs, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty]


theorem necessary : Formula.SetNecessary F H := by
  intro n G ac R t y hr hv
  refine reduce_valid ac (H n G) ?_ ?_ hr hv
  · intro S hs vs red
    unfold H
    apply GraphCond.Pruned.base
    refine Or.inr (Or.inr ⟨?_,?_⟩)
    · simpa [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, hs.treatment, hs.outcome]
        using backdoor ac hs vs rfl
    · rw [regroup_id]
      exact cut_pruned ac hs vs (pre ac hs vs red)
  intro S _ i v hin hd ih
  exact GraphCond.Pruned.step S i v hin hd ih
end

end Shape13Aux

private theorem ancestors_union_shape13 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S R : Finset ι) :
    ancestors G (S ∪ R) = ancestors G S ∪ ancestors G R := by
  have step (U V : Finset ι) : addParents G (U ∪ V) =
      addParents G U ∪ addParents G V := by
    ext j
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro ((hu | hv) | ⟨i, (hi | hi), hp⟩)
      · exact Or.inl (Or.inl hu)
      · exact Or.inr (Or.inl hv)
      · exact Or.inl (Or.inr ⟨i, hi, hp⟩)
      · exact Or.inr (Or.inr ⟨i, hi, hp⟩)
    · rintro ((hu | ⟨i, hi, hp⟩) | (hv | ⟨i, hi, hp⟩))
      · exact Or.inl (Or.inl hu)
      · exact Or.inr ⟨i, Or.inl hi, hp⟩
      · exact Or.inl (Or.inr hv)
      · exact Or.inr ⟨i, Or.inr hi, hp⟩
  unfold ancestors
  induction Fintype.card ι with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, step]

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Split off the inner sum over S, including when S is empty. -/
private theorem split_sum {S R : Finset ι} (h : Disjoint S R)
    (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off (S ∪ R) x, f z = ∑ z ∈ off R x, ∑ w ∈ off S z, f w := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hiR, hSR⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_off_insert (by simp [hi, hiR]), ih hSR]
    exact sum_congr rfl fun z _ => (sum_off_insert hi z f).symm

private theorem sum_marg_set (f : (∀ i, V i) → ℝ) {S K : Finset ι}
    (h : Disjoint S K) (x : ∀ i, V i) :
    ∑ z ∈ off S x, marg f (S ∪ K) z = marg f K x := by
  induction S using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hiK, hSK⟩ := disjoint_insert_left.mp h
    have hn : i ∉ S ∪ K := by simp [hi, hiK]
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert f hn, ih hSK]

private theorem agree_off {S K : Finset ι} {x z : ∀ i, V i}
    (hz : z ∈ off S x) (h : Disjoint S K) :
    ∀ i ∈ K, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (fun hs => disjoint_left.mp h hs hi)

private theorem chain (f : (∀ i, V i) → ℝ) (S A U : Finset ι)
    (z : ∀ i, V i) (hp : 0 < marg f (A ∪ U) z) :
    cond f (S ∪ A) U z = cond f A U z * cond f S (A ∪ U) z := by
  unfold cond
  rw [union_assoc, div_mul_div_comm, mul_comm (marg f U z),
    mul_div_mul_left _ _ hp.ne']

private theorem total_set (f : (∀ i, V i) → ℝ) {S Y K : Finset ι}
    (hy : Disjoint S Y) (hk : Disjoint S K) (x : ∀ i, V i)
    (hp : ∀ z ∈ off S x, 0 < marg f (S ∪ K) z) :
    ∑ z ∈ off S x, cond f S K z * cond f Y (S ∪ K) z = cond f Y K x := by
  calc
    _ = ∑ z ∈ off S x, marg f (S ∪ (Y ∪ K)) z / marg f K x := by
      refine sum_congr rfl fun z hz => ?_
      rw [← chain f Y S K z (hp z hz)]
      unfold cond
      rw [union_comm Y S, union_assoc, marg_congr f K (agree_off hz hk)]
    _ = _ := by
      rw [← Finset.sum_div, sum_marg_set f (disjoint_union_right.mpr ⟨hy, hk⟩)]
      rfl

variable {G : Graph ι} (M : Model G V)

private theorem joint_pos (K : Finset ι) (x : ∀ i, V i) :
    0 < marg M.joint K x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos _ _ _

private theorem normalized {S K : Finset ι} (h : Disjoint S K) (x : ∀ i, V i) :
    ∑ z ∈ off S x, cond M.joint S K z = 1 := by
  calc
    _ = ∑ z ∈ off S x, marg M.joint (S ∪ K) z / marg M.joint K x := by
      refine sum_congr rfl fun z hz => ?_
      unfold cond
      rw [marg_congr M.joint K (agree_off hz h)]
    _ = _ := by
      rw [← Finset.sum_div, sum_marg_set _ h, div_self (joint_pos M K x).ne']

variable (hG : Acyclic G)

include hG in
private theorem markov {Y Z K : Finset ι} (_hyz : Disjoint Y Z)
    (_hyk : Disjoint Y K) (_hzk : Disjoint Z K) (hs : DSep G Y Z K)
    (z : ∀ i, V i) :
    cond M.joint Y (Z ∪ K) z = cond M.joint Y K z :=
  SetTools.markov hG M hs z

/- The weight of S can be conditioned on L as well as K, or the
outcome can ignore S. Both allow us to sum out S. -/
include hG in
private theorem collapse {S Y K L : Finset ι} (hsk : Disjoint S K)
    (hsl : Disjoint S L) (hkl : Disjoint K L) (hsy : Disjoint S Y)
    (hy : Disjoint Y (K ∪ L))
    (hs : DSep G L S K ∨ DSep G Y S (K ∪ L)) (x : ∀ i, V i) :
    ∑ z ∈ off S x, cond M.joint S K z * cond M.joint Y (S ∪ (K ∪ L)) z =
      cond M.joint Y (K ∪ L) x := by
  have hw := disjoint_union_right.mpr ⟨hsk, hsl⟩
  rcases hs with hs | hs
  · have e (z : ∀ i, V i) : cond M.joint S (K ∪ L) z = cond M.joint S K z := by
      rw [union_comm]
      exact markov M hG hsl hsk hkl.symm hs.symm z
    simpa only [e] using total_set M.joint hsy hw x (fun z _ => joint_pos M _ z)
  · calc
      _ = ∑ z ∈ off S x, cond M.joint S K z * cond M.joint Y (K ∪ L) x := by
        refine sum_congr rfl fun z hz => ?_
        rw [markov M hG hsy.symm hy hw hs z,
          cond_congr M.joint Y (K ∪ L) (agree_off hz (disjoint_union_right.mpr ⟨hsy, hw⟩))]
      _ = _ := by rw [← Finset.sum_mul, normalized M hsk, one_mul]


end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (hG : Acyclic G)
variable {S T A B Y K Q : Finset ι}

/- Decomposition and weak union. Shrinking the ancestral set and
blocking more vertices can only shrink the sets reached at each step. -/
private theorem restrict_sep_dir {X Z U W L : Finset ι} (h : DSepDir G X Z K)
    (hu : U ⊆ X) (hw : W ⊆ Z) (hl : K ⊆ L) (he : U ∪ W ∪ L ⊆ X ∪ Z ∪ K) :
    DSepDir G U W L := by
  let E := ancestors G (U ∪ W ∪ L)
  let D := ancestors G (X ∪ Z ∪ K)
  have hed : E ⊆ D := by
    have hsub := congrArg (ancestors G) (union_eq_right.mpr he)
    rw [ancestors_union_shape13] at hsub
    exact union_eq_right.mp hsub
  have edge {i j : ι} (he' : moralAdj G E i j) : moralAdj G D i j := by
    refine ⟨hed he'.1, hed he'.2.1, ?_⟩
    rcases he'.2.2 with e | e | ⟨c,hc,hi,hj⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨c,hed hc,hi,hj⟩)
  have sub (m : ℕ) : (addNeighbours G E L)^[m] (U \ L) ⊆
      (addNeighbours G D K)^[m] (X \ K) := by
    induction m with
    | zero => exact sdiff_subset_sdiff hu hl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with hi | hi
      · exact mem_union_left _ (ih hi)
      obtain ⟨hiL,j,hj,he'⟩ := (mem_filter.mp hi).2
      exact mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _, fun hiK => hiL (hl hiK), j, ih hj, edge he'⟩)
  exact Disjoint.mono (sub _) (sdiff_subset_sdiff hw hl) h

private theorem restrict_sep {X Z U W L : Finset ι} (h : DSep G X Z K)
    (hu : U ⊆ X) (hw : W ⊆ Z) (hl : K ⊆ L) (he : U ∪ W ∪ L ⊆ X ∪ Z ∪ K) :
    DSep G U W L :=
  ⟨restrict_sep_dir h.1 hu hw hl he, restrict_sep_dir h.2 hw hu hl
    (by rw [union_comm W U, union_comm Z X]; exact he)⟩

private theorem sep_left {X Z U : Finset ι} (h : DSep G X Z K) (hu : U ⊆ X) :
    DSep G U Z K :=
  restrict_sep h hu Subset.rfl Subset.rfl
    (union_subset_union (union_subset_union hu Subset.rfl) Subset.rfl)

private theorem sep_move {X Z U : Finset ι} (h : DSep G (X ∪ U) Z K) :
    DSep G U Z (X ∪ K) :=
  restrict_sep h subset_union_right Subset.rfl subset_union_right (by
    rw [show U ∪ Z ∪ (X ∪ K) = X ∪ U ∪ Z ∪ K by ac_rfl])

/-- A sum over T preserves invariance under changing S. -/
private theorem sum_invariant (f : (∀ i, V i) → ℝ) (hst : Disjoint S T)
    (hf : ∀ x z, z ∈ off S x → f z = f x)
    {x z : ∀ i, V i} (hz : z ∈ off S x) :
    ∑ w ∈ off T z, f w = ∑ w ∈ off T x, f w := by
  induction T using Finset.induction_on generalizing f with
  | empty => simpa only [off_empty, sum_singleton] using hf x z hz
  | @insert i T hi ih =>
    rw [sum_off_insert hi, sum_off_insert hi]
    apply ih _ (disjoint_insert_right.mp hst).2
    intro a b hb
    refine sum_congr rfl fun u _ => hf _ _ ?_
    refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩
    by_cases hji : j = i
    · subst j
      simp only [Function.update_self]
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]
      exact (mem_filter.mp hb).2 j hj

private theorem fixed_cond (hs : Disjoint S (Y ∪ K))
    {x z : ∀ i, V i} (hz : z ∈ off S x) :
    cond M.joint Y K z = cond M.joint Y K x :=
  cond_congr _ _ _ (agree_off hz hs)

/-- The treatment is rebound inside this sum. -/
private noncomputable def mix (T A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ w ∈ off T x, cond M.joint B T w * cond M.joint T A w

/-- Q records the current conditioning set of the outcome factor. -/
private noncomputable def value (T Y A B Q : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A T z *
    (cond M.joint Y Q z * mix M T A B z)

private theorem mix_fixed (hst : Disjoint S T) (hsa : Disjoint S A) (hsb : Disjoint S B)
    {x z : ∀ i, V i} (hz : z ∈ off S x) :
    mix M T A B z = mix M T A B x := by
  refine sum_invariant _ hst (fun a b hb => ?_) hz
  rw [fixed_cond M (disjoint_union_right.mpr ⟨hsb,hst⟩) hb,
    fixed_cond M (disjoint_union_right.mpr ⟨hst,hsa⟩) hb]

private theorem mix_empty (hta : Disjoint T A) (x : ∀ i, V i) :
    mix M T A ∅ x = 1 := by
  have e (w : ∀ i, V i) : cond M.joint ∅ T w = 1 := by
    rw [cond, empty_union, div_self (joint_pos M _ _).ne']
  simp only [mix, e, one_mul, normalized M hta]

/-- Marginalize a subset of B by exchanging its sum with the treatment sum. -/
private theorem mix_sum (hst : Disjoint S T) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (x : ∀ i, V i) :
    ∑ z ∈ off S x, mix M T A (S ∪ B) z = mix M T A B x := by
  unfold mix
  rw [← split_sum hst.symm, union_comm T S, split_sum hst]
  refine sum_congr rfl fun z _ => ?_
  have hd := disjoint_union_right.mpr ⟨hsb,hst⟩
  rw [← mul_one (cond M.joint B T z * _), ← normalized M hd z, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [chain M.joint S B T w (joint_pos M _ _), fixed_cond M hd hw,
    fixed_cond M (disjoint_union_right.mpr ⟨hst,hsa⟩) hw]
  ac_rfl

include hG in
private theorem mix_marginal (hta : Disjoint T A) (htb : Disjoint T B)
    (h : DSep G T A ∅ ∨ DSep G T B ∅) (x : ∀ i, V i) :
    mix M T A B x = cond M.joint B ∅ x := by
  unfold mix
  rcases h with ha | hb
  · have e := markov M hG hta (by simp) (by simp) ha
    simp only [union_empty] at e
    rw [← total_set M.joint htb (disjoint_empty_right _) x (fun z _ => joint_pos M _ z)]
    refine sum_congr rfl fun z _ => ?_
    rw [union_empty, e, mul_comm]
  · have e := markov M hG htb.symm (by simp) (by simp) hb.symm
    simp only [union_empty] at e
    rw [← mul_one (cond M.joint B ∅ x), ← normalized M hta x, Finset.mul_sum]
    refine sum_congr rfl fun z hz => ?_
    rw [e, fixed_cond M (by rw [union_empty]; exact htb) hz]

include hG in
private theorem mix_forget (hst : Disjoint S T) (hsa : Disjoint S A) (hta : Disjoint T A)
    (h : DSep G T S A) (B : Finset ι) (x : ∀ i, V i) :
    mix M T (S ∪ A) B x = mix M T A B x := by
  simp only [mix, markov M hG hst.symm hta hsa h]

include hG in
private theorem mix_extend (hst : Disjoint S T) (hsb : Disjoint S B) (htb : Disjoint T B)
    (h : DSep G T S B) (A : Finset ι) (x : ∀ i, V i) :
    mix M T A (S ∪ B) x = cond M.joint S B x * mix M T A B x := by
  unfold mix
  rw [Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [chain M.joint S B T w (joint_pos M _ _), union_comm B T,
    markov M hG hst hsb htb h.symm, fixed_cond M (disjoint_union_right.mpr
      ⟨hst.symm,htb⟩) hw]
  ac_rfl
end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (hG : Acyclic G)
variable {S T A B Y K Q : Finset ι}

include hG in
private theorem forget_input (hys : Disjoint Y S) (hyq : Disjoint Y Q)
    (hsq : Disjoint S Q) (h : DSep G Y S Q) (T A B : Finset ι) (x : ∀ i, V i) :
    value M T Y A B (S ∪ Q) x = value M T Y A B Q x := by
  simp only [value, markov M hG hys hyq hsq h]

/-- With S absent from the outcome, summing over S in B just
marginalizes the inner mixture. -/
private theorem sum_B (hst : Disjoint S T) (hsa : Disjoint S A)
    (hsb : Disjoint S B) (hsy : Disjoint S Y) (hsq : Disjoint S Q) (x : ∀ i, V i) :
    value M T Y A (S ∪ B) Q x = value M T Y A B Q x := by
  unfold value
  rw [union_left_comm A S B, split_sum (disjoint_union_right.mpr ⟨hsa,hsb⟩)]
  refine sum_congr rfl fun z _ => ?_
  rw [← mix_sum M hst hsa hsb z, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [fixed_cond M (disjoint_union_right.mpr ⟨hsa,hst⟩) hw,
    fixed_cond M (disjoint_union_right.mpr ⟨hsy,hsq⟩) hw]

/- Otherwise, independence given B lets us extract P(S | B) from
the mixture and apply total probability to the outcome. -/
include hG in
private theorem chain_B (hst : Disjoint S T) (hsa : Disjoint S A)
    (hsb : Disjoint S B) (hsy : Disjoint S Y) (htb : Disjoint T B)
    (hsk : Disjoint S K) (hbk : Disjoint B K) (hy : Disjoint Y (B ∪ K))
    (ht : DSep G T S B) (hk : DSep G K S B) (x : ∀ i, V i) :
    value M T Y A (S ∪ B) (S ∪ (B ∪ K)) x = value M T Y A B (B ∪ K) x := by
  unfold value
  rw [union_left_comm A S B, split_sum (disjoint_union_right.mpr ⟨hsa,hsb⟩)]
  refine sum_congr rfl fun z _ => ?_
  rw [← collapse M hG hsb hsk hbk hsy hy (Or.inl hk) z, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [mix_extend M hG hst hsb htb ht, mix_fixed M hst hsa hsb hw,
    fixed_cond M (disjoint_union_right.mpr ⟨hsa,hst⟩) hw]
  ac_rfl

/- The treatment factor in the mixture forgets S. Only the A weight
and the outcome remain to be averaged over S. -/
include hG in
private theorem sum_A {Q' : Finset ι} (hst : Disjoint S T) (hsa : Disjoint S A)
    (hsb : Disjoint S B) (hta : Disjoint T A) (ht : DSep G T S A)
    (hy : ∀ z : ∀ i, V i, ∑ w ∈ off S z, cond M.joint S (A ∪ T) w *
      cond M.joint Y Q' w = cond M.joint Y Q z) (x : ∀ i, V i) :
    value M T Y (S ∪ A) B Q' x = value M T Y A B Q x := by
  unfold value
  rw [union_assoc S A B, split_sum (disjoint_union_right.mpr ⟨hsa,hsb⟩)]
  refine sum_congr rfl fun z _ => ?_
  rw [← hy z, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [mix_forget M hG hst hsa hta ht, mix_fixed M hst hsa hsb hw,
    chain M.joint S A T w (joint_pos M _ _),
    fixed_cond M (disjoint_union_right.mpr ⟨hsa,hst⟩) hw]
  ac_rfl

private theorem sum_unused (hsk : Disjoint S K) (hsy : Disjoint S Y)
    (hsq : Disjoint S Q) (x : ∀ i, V i) :
    ∑ z ∈ off S x, cond M.joint S K z * cond M.joint Y Q z =
      cond M.joint Y Q x := by
  rw [← one_mul (cond M.joint Y Q x), ← normalized M hsk x, Finset.sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [fixed_cond M (disjoint_union_right.mpr ⟨hsy,hsq⟩) hw]

end

private def D_out : Fin 2 → Crit 5 := ![(.dsep ⟨[], []⟩ [0] [4] [2]), (.or (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 3]))]

section
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- The flag indicates whether the outcome still reads A. -/
private noncomputable def shaped (b : Bool) (R : Fin 4 → Finset (Fin n))
    (x : ∀ i, V i) : ℝ :=
  value M (R 0) (R 1) (R 2) (R 3) (R 3 ∪ ((if b then R 2 else ∅) ∪ R 0)) x

private theorem treatment_ne : ∀ i : Fin 2, (0 : Fin 4) ≠ i.succ.succ := by decide
private theorem outcome_ne : ∀ i : Fin 2, (1 : Fin 4) ≠ i.succ.succ := by decide

private theorem binding_remove (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n) :
    Binding (k := 2) (remove R i v) t y := by
  have sub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases hj : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact sdiff_subset
    · rw [remove, Function.update_of_ne hj]
  constructor
  · rw [remove, Function.update_of_ne (treatment_ne i), hR.treatment]
  · rw [remove, Function.update_of_ne (outcome_ne i), hR.outcome]
  · intro j k hjk
    exact disjoint_of_subset_left (sub j) (disjoint_of_subset_right (sub k) (hR.disjoint j k hjk))

private theorem isolated_disjoint (hR : Binding (k := 2) R t y) {i : Fin 2} {v : Fin n}
    (hv : v ∈ R i.succ.succ) (j : Fin 4) :
    Disjoint {v} (remove R i v j) := by
  by_cases hj : j = i.succ.succ
  · subst j
    rw [remove, Function.update_self]
    exact disjoint_sdiff
  · rw [remove, Function.update_of_ne hj]
    exact disjoint_of_subset_left (singleton_subset_iff.mpr hv) (hR.disjoint _ _ (Ne.symm hj))


private theorem eval_shaped (R : Fin 4 → Finset (Fin n)) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = shaped M true R x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, shaped, ite_true,
    value, mix, off, union_comm, union_assoc]

include hG in
private theorem remove_mix (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (b : Bool)
    (hd : ((if b then D else D_out) i).HoldsSets G (isolateRole R i v))
    (x : ∀ j, V j) :
    shaped M b R x = shaped M b (remove R i v) x := by
  let P := remove R i v
  have hp : Binding (k := 2) P t y := binding_remove hR i v
  have hs : ∀ j, Disjoint {v} (P j) := isolated_disjoint hR hv
  have orig (j : Fin 4) (hj : j ≠ i.succ.succ) : R j = P j := by
    unfold P remove
    rw [Function.update_of_ne hj]
  have restore : R i.succ.succ = {v} ∪ P i.succ.succ := by
    unfold P remove
    rw [Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  have hyt := hp.disjoint 1 0 (by decide)
  have hya := hp.disjoint 1 2 (by decide)
  have hyb := hp.disjoint 1 3 (by decide)
  have hta := hp.disjoint 0 2 (by decide)
  have htb := hp.disjoint 0 3 (by decide)
  have hab := hp.disjoint 2 3 (by decide)
  have hsat := disjoint_union_right.mpr ⟨hs 2,hs 0⟩
  have hi : i = 0 ∨ i = 1 := by omega
  change shaped M b R x = shaped M b P x
  unfold shaped
  rw [orig 1 (outcome_ne i), orig 0 (treatment_ne i)]
  rcases hi with rfl | rfl
  · change R 2 = {v} ∪ P 2 at restore
    rw [restore, orig 3 (by decide)]
    cases b
    · simp only [Bool.false_eq_true, ite_false, empty_union]
      simp only [Bool.false_eq_true, ite_false, D_out, Matrix.cons_val_zero,
        Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
      exact sum_A M hG (hs 0) (hs 2) (hs 3) hta hd
        (sum_unused M hsat (hs 1) (disjoint_union_right.mpr ⟨hs 3,hs 0⟩)) x
    · simp only [ite_true]
      simp only [ite_true, D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
      change (DSep G (P 3) {v} (P 0 ∪ P 2) ∧ DSep G (P 0) {v} (P 2)) ∨
        (DSep G (P 3) {v} (P 0 ∪ P 2) ∧ DSep G (P 0 ∪ (P 1 ∪ P 3)) {v} (P 2)) ∨
        (DSep G (P 0) {v} (P 2) ∧ DSep G (P 0 ∪ P 3) {v} (P 2)) ∨
        (DSep G (P 0) {v} (P 2) ∧ DSep G (P 1) {v} (P 0 ∪ (P 2 ∪ P 3))) at hd
      have h : DSep G (P 0) {v} (P 2) ∧
          (DSep G (P 3) {v} (P 0 ∪ P 2) ∨
            DSep G (P 1) {v} (P 0 ∪ (P 2 ∪ P 3))) := by
        rcases hd with ⟨hb,ht⟩ | ⟨hb,ht⟩ | ⟨ht,hb⟩ | ⟨ht,hy⟩
        · exact ⟨ht,Or.inl hb⟩
        · exact ⟨sep_left ht subset_union_left,Or.inl hb⟩
        · exact ⟨ht,Or.inl (sep_move hb)⟩
        · exact ⟨ht,Or.inr hy⟩
      have hc := collapse M hG hsat (hs 3) (disjoint_union_left.mpr ⟨hab,htb⟩)
        (hs 1) (disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨hya,hyt⟩,hyb⟩)
        (by simpa only [union_assoc, union_comm, union_left_comm] using h.2)
      rw [union_assoc {v} (P 2) (P 0), union_left_comm (P 3) {v},
        union_comm (P 3) (P 2 ∪ P 0)]
      exact sum_A M hG (hs 0) (hs 2) (hs 3) hta h.1 hc x
  · change R 3 = {v} ∪ P 3 at restore
    rw [restore, orig 2 (by decide)]
    let K := (if b then P 2 else ∅) ∪ P 0
    have hk : K ⊆ P 2 ∪ P 0 := by
      cases b <;> simp [K]
    have hyk := disjoint_of_subset_right hk (disjoint_union_right.mpr ⟨hya,hyt⟩)
    have hbk := disjoint_of_subset_right hk (disjoint_union_right.mpr ⟨hab.symm,htb.symm⟩)
    have hsk := disjoint_of_subset_right hk hsat
    have hy := disjoint_union_right.mpr ⟨hyb,hyk⟩
    have h : DSep G (P 1) {v} (P 3 ∪ K) ∨
        (DSep G (P 0) {v} (P 3) ∧ DSep G K {v} (P 3)) := by
      cases b
      · simp only [Bool.false_eq_true, ite_false, D_out, Matrix.cons_val_one,
          Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
        change DSep G (P 0) {v} (P 3) ∨ DSep G (P 1) {v} (P 0 ∪ P 3) at hd
        simp only [K, Bool.false_eq_true, ite_false, empty_union, union_comm (P 3) (P 0)]
        exact hd.elim (fun h => Or.inr ⟨h,h⟩) Or.inl
      · simp only [ite_true, D, Matrix.cons_val_one, Matrix.cons_val_zero,
          Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
        change DSep G (P 1) {v} (P 0 ∪ (P 2 ∪ P 3)) ∨
          (DSep G (P 0) {v} (P 3) ∧ DSep G (P 0 ∪ P 2) {v} (P 3)) at hd
        simpa only [K, ite_true, union_assoc, union_comm, union_left_comm] using hd
    change value M (P 0) (P 1) (P 2) ({v} ∪ P 3) (({v} ∪ P 3) ∪ K) x =
      value M (P 0) (P 1) (P 2) (P 3) (P 3 ∪ K) x
    rw [union_assoc]
    rcases h with h | ⟨ht,hk'⟩
    · have hsq := disjoint_union_right.mpr ⟨hs 3,hsk⟩
      rw [forget_input M hG (hs 1).symm hy hsq h]
      exact sum_B M (hs 0) (hs 2) (hs 3) (hs 1) hsq x
    · exact chain_B M hG (hs 0) (hs 2) (hs 3) (hs 1) htb hsk hbk hy ht hk' x
end


section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Every listed removal preserves the formula on every model of the DAG. -/
theorem removal_preserves (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_shaped, eval_shaped]
  exact remove_mix M hG hr i v hv true hd x

private noncomputable def average13 (M : Model G V) (T Y A B : Finset (Fin n))
    (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A ∅ z *
    (cond M.joint B ∅ z * cond M.joint Y (T ∪ (A ∪ B)) z)

private theorem eval_average13 (M : Model G V) (R : Fin 4 → Finset (Fin n))
    (x : ∀ i, V i) :
    (Shape13Aux.F.bindSets R).eval M.joint x =
      average13 M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [Shape13Aux.F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, biUnion_empty,
    average13, off]

/-- The observational independence in the first step makes the formula
exactly Shape13, with the same set binding. -/
theorem step1_preserves (hG : Acyclic G) (hR : Binding R t y)
    (hw : W_1.HoldsSets G R) (M : Model G V) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = (Shape13Aux.F.bindSets R).eval M.joint x := by
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  have hta := hR.disjoint 0 2 (by decide)
  have hm := mix_marginal M hG hta (hR.disjoint 0 3 (by decide)) (Or.inl hw)
  have ha := markov M hG hta.symm (by simp) (by simp) hw.symm
  rw [union_empty] at ha
  rw [eval_shaped, eval_average13, shaped, value, average13]
  simp only [ite_true, hm, ha,
    show R 3 ∪ (R 2 ∪ R 0) = R 0 ∪ (R 2 ∪ R 3) by ac_rfl]
  exact sum_congr rfl fun _ _ => by ac_rfl

private theorem regroup_id (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  have hs : ∀ i : Fin 4, (![[0], [1], [2], [3]] : Fin 4 → List (Fin 4)) i = [i] :=
    by decide
  funext i
  simp only [regroup, hs, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty]

/-- Necessity is proved in the entire first-step branch. -/
theorem necessary_when_W1 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hw : W_1.HoldsSets G R) :
    H n G R := by
  unfold H
  apply GraphCond.Pruned.base
  refine Or.inr (Or.inl ⟨hw, ?_⟩)
  rw [regroup_id]
  apply Shape13Aux.necessary n G hG R t y hr
  intro card M x
  rw [← step1_preserves hG hr hw M x]
  exact hv card M x

private theorem size_remove (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ) :
    (remove R i v 2).card + (remove R i v 3).card < (R 2).card + (R 3).card := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    change (Function.update R 2 (R 2 \ {v}) 2).card +
      (Function.update R 2 (R 2 \ {v}) 3).card < _
    rw [Function.update_self, Function.update_of_ne (by decide), ← erase_eq]
    exact Nat.add_lt_add_right (card_erase_lt_of_mem hv) _
  · change v ∈ R 3 at hv
    change (Function.update R 3 (R 3 \ {v}) 2).card +
      (Function.update R 3 (R 3 \ {v}) 3).card < _
    rw [Function.update_self, Function.update_of_ne (by decide), ← erase_eq]
    exact Nat.add_lt_add_left (card_erase_lt_of_mem hv) _

/-- The binding has no legal removal. -/
def Reduced (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) : Prop :=
  ∀ (i : Fin 2) (v : Fin n), v ∈ R i.succ.succ →
    ¬ (D i).HoldsSets G (isolateRole R i v)

/-- The reduction induction; the remaining mathematical obligation is
necessity for reduced bindings for which the first step does not apply. -/
theorem necessary_of_reduced
    (core : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
        SetFormula.ValidAll G (F.bindSets R) t y → Reduced G R →
          ¬ W_1.HoldsSets G R → H n G R) :
    Formula.SetNecessary F H := by
  intro n G hG R t y hr hv
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases hw : W_1.HoldsSets G R
    · exact necessary_when_W1 hG hr hv hw
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply GraphCond.Pruned.step R i v hin hd
      refine ih _ ((size_remove i v hin).trans_eq hm) (remove R i v) (binding_remove hr i v) ?_ rfl
      intro card M x
      rw [← removal_preserves hG hr i v hin hd M x]
      exact hv card M x
    · exact core n G hG R t y hr hv
        (fun i v hin hd => rem ⟨i,v,hin,hd⟩) hw
end

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- When B is empty, the nested weight sums to one and total probability
makes the whole formula the observational conditional. -/
theorem eval_empty_B (hr : Binding R t y) (hB : R 3 = ∅)
    (M : Model G V) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = cond M.joint {y} {t} x := by
  have hta := hr.disjoint 0 2 (by decide)
  have hay := hr.disjoint 2 1 (by decide)
  rw [eval_shaped]
  simp only [shaped, ite_true, hB, value, union_empty, empty_union,
    mix_empty M hta, mul_one]
  rw [← hr.treatment, ← hr.outcome]
  exact total_set M.joint hay hta.symm x (fun z _ => joint_pos M _ z)

private theorem middle_drop_empty (Q : Fin 6 → Finset (Fin n))
    (hA : Q 2 = ∅) (hC : Q 4 = ∅) : D_2 1 n G Q := by
  apply Or.inr
  simp only [Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, hA, hC,
    bar_empty, under_empty]
  exact ⟨SetTools.sepEmpty G _ _, Or.inl (by simp)⟩

/-- With the action block and the original B block empty, every variable
of the middle block is removable by the second rule of step 2. -/
private theorem pruned2_empty (Q : Fin 5 → Finset (Fin n))
    (hA : Q 2 = ∅) (hC : Q 4 = ∅)
    (ht : DSep (under G (Q 0)) (Q 0) (Q 1) ∅) :
    GraphCond.PrunedBy C_2.sets D_2 n G Q := by
  classical
  induction hm : (Q 3).card using Nat.strong_induction_on generalizing Q with
  | ind m ih =>
    rcases (Q 3).eq_empty_or_nonempty with he | he
    · apply GraphCond.PrunedBy.base
      simpa [C_2, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion, hA, hC, he]
        using ht
    · obtain ⟨v,hv⟩ := he
      refine GraphCond.PrunedBy.step Q 1 v hv ?_ ?_
      · apply middle_drop_empty
        · change remove Q 1 v 2 = ∅
          simpa [remove] using hA
        · change remove Q 1 v 4 = ∅
          simpa [remove] using hC
      · have lt : (remove Q 1 v 3).card < (Q 3).card := by
          simpa [remove, ← erase_eq] using card_erase_lt_of_mem hv
        refine ih _ (lt.trans_eq hm) (remove Q 1 v) ?_ ?_ ?_ rfl
        · simpa [remove] using hA
        · simpa [remove] using hC
        · simpa [remove] using ht

/-- The graphical condition follows in the empty-B case as soon as the
observational conditional is unbiased. -/
theorem condition_empty_B (hr : Binding R t y) (hB : R 3 = ∅)
    (ht : DSep (under G {t}) {t} {y} ∅) : H n G R := by
  unfold H
  apply GraphCond.Pruned.base
  refine Or.inr (Or.inr (Or.inl ?_))
  refine ⟨R 2, Subset.rfl, ?_, ?_⟩
  · simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty]
    have h2 : isolateSet R 0 (R 2) 2 = ∅ := by simp [isolateSet]
    rw [h2, under_empty, bar_empty]
    exact SetTools.sepEmpty G _ _
  · apply pruned2_empty
    · simp [regroup, roleUnion, isolateSet]
    · simp [regroup, roleUnion, isolateSet]
      change R 3 = ∅
      exact hB
    · simpa [regroup, roleUnion, isolateSet, Fin.snoc, hr.treatment, hr.outcome] using ht

/-- Necessity for every binding with empty B. -/
theorem necessary_when_B_empty (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hB : R 3 = ∅) : H n G R := by
  apply condition_empty_B hr hB
  have ty : t ≠ y := by
    simpa [hr.treatment, hr.outcome] using hr.disjoint 0 1 (by decide)
  apply SetTools.noObsBias hG ty.symm
  intro M x
  rw [← eval_empty_B hr hB M x]
  exact hv (fun _ => 2) M x

/-- If the outcome factor ignores the entire B block, its variables can
be removed successively, reducing necessity to the empty-B case. -/
theorem necessary_when_outcome_ignores_B (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hb : DSep G (R 1) (R 3) (R 0 ∪ R 2)) : H n G R := by
  classical
  induction hm : (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    rcases (R 3).eq_empty_or_nonempty with he | he
    · exact necessary_when_B_empty hG hr hv he
    obtain ⟨v,hin⟩ := he
    have subB : {v} ∪ (R 3 \ {v}) ⊆ R 3 :=
      union_subset (singleton_subset_iff.mpr hin) sdiff_subset
    have hdsep : DSep G (R 1) {v} ((R 3 \ {v}) ∪ (R 0 ∪ R 2)) := by
      apply restrict_sep hb Subset.rfl (singleton_subset_iff.mpr hin) subset_union_right
      calc
        _ = R 1 ∪ ({v} ∪ (R 3 \ {v})) ∪ (R 0 ∪ R 2) := by ac_rfl
        _ ⊆ _ := union_subset_union (union_subset_union Subset.rfl subB) Subset.rfl
    have hd : (D 1).HoldsSets G (isolateRole R 1 v) := by
      apply Or.inl
      simp only [Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty]
      change DSep G (remove R 1 v 1) {v}
        (remove R 1 v 0 ∪ (remove R 1 v 2 ∪ remove R 1 v 3))
      simpa [remove, union_assoc, union_comm, union_left_comm] using hdsep
    apply GraphCond.Pruned.step R 1 v hin hd
    have lt : (remove R 1 v 3).card < (R 3).card := by
      simpa [remove, ← erase_eq] using card_erase_lt_of_mem hin
    refine ih _ (lt.trans_eq hm) (binding_remove hr 1 v) ?_ ?_ rfl
    · intro card M x
      rw [← removal_preserves hG hr 1 v hin hd M x]
      exact hv card M x
    · have h := (sep_left hb.symm (sdiff_subset : R 3 \ {v} ⊆ R 3)).symm
      simpa [remove] using h

end

/-- It remains to handle reduced bindings with nonempty B, failure of the
first-step independence, and a genuine B-dependence of the outcome factor. -/
theorem necessary_of_remaining
    (core : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
        SetFormula.ValidAll G (F.bindSets R) t y → Reduced G R →
          ¬ W_1.HoldsSets G R → (R 3).Nonempty →
            ¬ DSep G (R 1) (R 3) (R 0 ∪ R 2) → H n G R) :
    Formula.SetNecessary F H := by
  apply necessary_of_reduced
  intro n G hG R t y hr hv red hw
  by_cases he : R 3 = ∅
  · exact necessary_when_B_empty hG hr hv he
  by_cases hb : DSep G (R 1) (R 3) (R 0 ∪ R 2)
  · exact necessary_when_outcome_ignores_B hG hr hv hb
  exact core n G hG R t y hr hv red hw (ne_empty_iff_nonempty.mp he) hb

end

namespace Shape38Aux
/-- The shape: (sum_{a, b} P(a | t) P(y | b, t) (sum_{t} P(b | t) P(t | a))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 1 {0, 3}) (.sum {0} (.mul (.prob 3 {0}) (.prob 0 {2}))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({Y} ⊥ {B} | {T} in G) ∨ ({B} ⊥ {T} | {} in G))) ∨ (({A} ⊥ {T} | {} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [1] [3] [0]) (.dsep ⟨[], []⟩ [3] [0] []))) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))))

/-- When a variable `C` may be removed, from A: ({T} ⊥ {C} | {A} in G); from B: (({T} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.dsep ⟨[], []⟩ [0] [4] [2]), (.or (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 3]))]
-- SetShape03 supplies the finite-sum and adjustment lemmas used below.
-- In particular, adjustment forces a separation at a sink (via nullSep)
-- and a removal test at a terminal covariate (adjustLeaf).

open SetTools
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
section Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

/-- Sum out the coordinates of A one at a time, keeping the values on S. -/
theorem sum_marg_set (f : (∀ j, V j) → ℝ) {A S : Finset ι}
    (h : Disjoint A S) (x : ∀ j, V j) :
    ∑ z ∈ off A x, marg f (A ∪ S) z = marg f S x := by
  induction A using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert v A hv ih =>
    obtain ⟨hvS, hAS⟩ := disjoint_insert_left.mp h
    have hv' : v ∉ A ∪ S := by simp [hv, hvS]
    rw [sum_off_insert hv, insert_union]
    simp only [sum_marg_insert f hv']
    exact ih hAS

theorem fixed_off {A S : Finset ι} (h : Disjoint A S)
    {z x : ∀ j, V j} (hz : z ∈ off A x) :
    ∀ i ∈ S, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_left.mp h.symm hi)

theorem marg_ne (S : Finset ι) (x : ∀ j, V j) :
    marg M.joint S x ≠ 0 := by
  rw [← M.doJoint_empty x]
  exact (M.marg_doJoint_pos ∅ S x).ne'

theorem jointChain (A Y W : Finset ι) (z : ∀ j, V j) :
    cond M.joint A W z * cond M.joint Y (A ∪ W) z =
      cond M.joint (A ∪ Y) W z := by
  unfold cond
  rw [union_assoc, union_left_comm Y A W, div_mul_div_comm,
    mul_comm (marg M.joint W z), mul_div_mul_left _ _ (marg_ne M _ _)]

theorem sum_cond_set {A Y W : Finset ι}
    (hAY : Disjoint A Y) (hAW : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint (A ∪ Y) W z = cond M.joint Y W x := by
  unfold cond
  rw [union_assoc, ← sum_marg_set M.joint (disjoint_union_right.mpr ⟨hAY, hAW⟩) x,
    Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [marg_congr M.joint W (fixed_off hAW hz)]

theorem total {A Y W : Finset ι}
    (hAY : Disjoint A Y) (hAW : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A W z * cond M.joint Y (A ∪ W) z =
      cond M.joint Y W x := by
  simp only [jointChain]
  exact sum_cond_set M hAY hAW x

theorem weights_one {A W : Finset ι} (hAW : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A W z = 1 := by
  simpa [cond, div_self (marg_ne M W x)] using
    sum_cond_set M (disjoint_empty_right A) hAW x

end Probability
namespace Adjustment
open SetTools.Binary
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι} {X Y Z L : Finset ι}

theorem ofSep (h : DSep G X Y Z) :
    Painting G (ancestors G (X ∪ Y ∪ Z)) X Y Z := by
  let A := ancestors G (X ∪ Y ∪ Z)
  let R := (addNeighbours G A Z)^[Fintype.card ι] (X \ Z)
  have hR : X \ Z ⊆ R :=
    subset_iterate_finset (addNeighbours G A Z) (fun _ => subset_union_left) _ _
  have hd : Disjoint R (Y \ Z) := h.1
  have hcl : addNeighbours G A Z R = R :=
    iterate_finset_fixed _ (fun _ => subset_union_left) _
  refine ⟨fun i => i ∈ R,fun i hi he => hR (mem_sdiff.mpr ⟨hi,he⟩),
    fun j hj he u => disjoint_left.mp hd u (mem_sdiff.mpr ⟨hj,he⟩),?_⟩
  intro k hk i hi j hj a b
  have step (u) (hu : u ∈ insert k (G k)) (v) (hv : v ∈ insert k (G k))
      (hne : v ∉ Z) (hru : u ∈ R) : v ∈ R := by
    by_cases e : u = v
    · exact e ▸ hru
    rw [← hcl]
    have hs : insert k (G k) ⊆ A := insert_subset hk (paClosed G _ hk)
    refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hne,u,hru,hs hu,hs hv,?_⟩)
    rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
    · exfalso
      exact False.elim (by contradiction)
    · exact .inl hv
    · exact .inr (.inl hu)
    · exact .inr (.inr ⟨_,hk,hu,hv⟩)
  exact ⟨step i hi j hj b,step j hj i hi a⟩

theorem ancMon (h : X ⊆ ancestors G Y) : ancestors G X ⊆ ancestors G Y := by
  intro i hi
  obtain ⟨j,hj,hij⟩ := anc_iff_reaches.mp hi
  obtain ⟨k,hk,hjk⟩ := anc_iff_reaches.mp (h hj)
  exact anc_iff_reaches.mpr ⟨k,hk,hij.trans hjk⟩

theorem paintSep (h : Painting G L X Y Z) (hs : ancestors G (X ∪ Y ∪ Z) ⊆ L) :
    DSep G X Y Z := by
  obtain ⟨P,x,y,k⟩ := h
  have h' : Painting G (ancestors G (X ∪ Y ∪ Z)) X Y Z :=
    ⟨P,x,y,fun i hi => k i (hs hi)⟩
  refine ⟨paintedSep h',paintedSep ?_⟩
  rw [union_comm Y X]
  exact mirror h'

end
section
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι} {X Y Z U : Finset ι}

theorem sepPart (h : DSep G X Y Z) (hu : U ⊆ Y) : DSep G X U Z := by
  obtain ⟨P,x,y,k⟩ := ofSep h
  refine paintSep (L := ancestors G (X ∪ Y ∪ Z))
    ⟨P,x,fun j hj => y _ (hu hj),k⟩ ?_
  exact ancMon ((union_subset_union (union_subset_union Subset.rfl hu) Subset.rfl).trans (ancSelf _ _))

theorem sepContract (hg : Acyclic G) {t b : ι} (ht : t ≠ b)
    (hb : b ∉ X) (hz : b ∉ Z)
    (he : DSep G {t} X (insert b Z))
    (hv : DSep G {t} {b} Z ∨ DSep G X {b} (Z ∪ {t})) :
    DSep G {t} X Z := by
  rcases hv with hv|hv
  · apply complete hg
    intro i hi j hj M
    obtain rfl := mem_singleton.mp hi
    let z := nil ι
    let D := {j} ∪ Z
    have hjb : b ≠ j := fun e => hb (e ▸ hj)
    have hd : b ∉ D := by simp [D,hjb,hz]
    have hd' : b ∉ {i} ∪ Z := by simp [Ne.symm ht,hz]
    have p (S : Finset ι) (x : ι → Fin 2) : 0 < marg M.joint S x :=
      marg_pos (fun w => (prod_pos fun k _ => M.pos k w (w k)).le) S
        (prod_pos fun k _ => M.pos k x (x k))
    have hc (w) : cond M.joint {i} (insert b D) w = cond M.joint {i} Z w := by
      have e := SetTools.markov hg M (sepPart he (singleton_subset_iff.mpr hj)) w
      have a := SetTools.markov hg M hv w
      rw [singleton_union] at a
      rw [singleton_union,insert_comm] at e
      rw [show D = insert j Z from singleton_union _ _,e,a]
    have h := cond_total M.joint hd ht z (fun _ => p _ _)
    simp only [hc,condEq M.joint hd',← sum_mul,sum_cond_one M.joint hd z (p D z),one_mul] at h
    unfold D at h
    rw [cond,cond,div_eq_div_iff (massPos M _ _) (massPos M _ _),singleton_union,
      singleton_union,singleton_union] at h
    rw [cross,sub_eq_zero]
    exact h
  · obtain ⟨P,x,y,k⟩ := ofSep he.symm
    obtain ⟨Q,u,v,l⟩ := ofSep hv
    have e : X ∪ {b} ∪ (Z ∪ {t}) = X ∪ {t} ∪ insert b Z := by
      ext; simp; tauto
    rw [e] at l
    apply DSep.symm
    refine paintSep (L := ancestors G (X ∪ {t} ∪ insert b Z)) ⟨fun i => P i ∧ Q i,?_,?_,?_⟩ ?_
    · intro i hi hz'
      by_cases h : i = t
      · subst i
        exact (y t (mem_singleton_self _) (by simp [ht,hz'])
          (x t hi (by simp [ht,hz']))).elim
      exact ⟨x _ hi (by simp [show i ≠ b by rintro rfl; contradiction,hz']),
        u _ hi (by simp [h,hz'])⟩
    · intro i hi hz' w
      obtain rfl := mem_singleton.mp hi
      exact y i (mem_singleton_self _) (by simp [ht,hz']) w.1
    · intro c hc i hi j hj ni nj
      have step (i) (hi : i ∈ insert c (G c)) (j) (hj : j ∈ insert c (G c))
          (a : i ∉ Z) (d : j ∉ Z) (w : P i ∧ Q i) : P j ∧ Q j := by
        have it : i ≠ t := by
          rintro rfl
          exact y i (mem_singleton_self _) (by simp [ht,a]) w.1
        have ib : i ≠ b := by
          rintro rfl
          exact v i (mem_singleton_self _) (by simp [it,a]) w.2
        have jt : j ≠ t := by
          rintro rfl
          exact y j (mem_singleton_self _) (by simp [ht,d])
            ((k c hc i hi j hj (by simp [ib,a]) (by simp [ht,d])).mp w.1)
        have qq := (l c hc i hi j hj (by simp [it,a]) (by simp [jt,d])).mp w.2
        have jb : j ≠ b := by
          rintro rfl
          exact v j (mem_singleton_self _) (by simp [jt,d]) qq
        exact ⟨(k c hc i hi j hj (by simp [ib,a]) (by simp [jb,d])).mp w.1,qq⟩
      exact ⟨step i hi j hj ni nj,step j hj i hi nj ni⟩
    · exact ancMon ((union_subset_union Subset.rfl (subset_insert _ _)).trans (ancSelf _ _))

end
namespace Relay
open Lines
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {A B : Finset ι} {t v y : ι}

def Regular (f : ℝ → ℝ) : Prop :=
  ∃ p q : ℝ → ℝ, Poly p ∧ Poly q ∧ ∀ s, (0 ≤ s ∧ s ≤ 1) ∨ s = 2 →
    q s ≠ 0 ∧ f s * q s = p s

variable {f g : ℝ → ℝ}
theorem polynomial (hp : Poly f) : Regular f :=
  ⟨_,_,hp,const 1,fun _ _ => by simp⟩

theorem ratio (hp : Poly f) (hq : Poly g) (h : ∀ s, (0 ≤ s ∧ s ≤ 1) ∨ s = 2 → g s ≠ 0) :
    Regular (fun s => f s / g s) :=
  ⟨_,_,hp,hq,fun s hs => ⟨h s hs,div_mul_cancel₀ _ (h s hs)⟩⟩

theorem Regular.add (hf : Regular f) (hg : Regular g) : Regular (fun s => f s + g s) := by
  obtain ⟨p,q,hp,hq,u⟩ := hf
  obtain ⟨r,d,hr,hd,w⟩ := hg
  refine ⟨_,_,(hp.mul hd).add (hr.mul hq),hq.mul hd,fun s hs =>
    ⟨mul_ne_zero (u s hs).1 (w s hs).1,?_⟩⟩
  dsimp only
  rw [← (u s hs).2,← (w s hs).2]; ring

theorem Regular.mul (hf : Regular f) (hg : Regular g) : Regular (fun s => f s * g s) := by
  obtain ⟨p,q,hp,hq,u⟩ := hf
  obtain ⟨r,d,hr,hd,w⟩ := hg
  refine ⟨_,_,hp.mul hr,hq.mul hd,fun s hs =>
    ⟨mul_ne_zero (u s hs).1 (w s hs).1,?_⟩⟩
  dsimp only
  rw [← (u s hs).2,← (w s hs).2]; ring

theorem sumRegular {κ : Type} (S : Finset κ) (p : κ → ℝ → ℝ)
    (h : ∀ i ∈ S, Regular (p i)) : Regular (fun s => ∑ i ∈ S, p i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp; exact polynomial (const _)
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem Regular.atTwo (hf : Regular f) (hg : Poly g)
    (he : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → f s = g s) : f 2 = g 2 := by
  obtain ⟨p,q,hp,hq,u⟩ := hf
  have e := (hp.sub (hg.mul hq)).zero infiniteLine (fun s hs =>
    sub_eq_zero.mpr (by rw [← he s hs.1 hs.2]; exact (u s (.inl hs)).2.symm)) 2
  exact mul_right_cancel₀ (u 2 (.inr rfl)).1 ((u 2 (.inr rfl)).2.trans (sub_eq_zero.mp e))


open Lines
theorem affine (a b : ℝ) : Poly (fun s => a+s*b) :=
  (const a).add ((show Poly (fun s => s) from ⟨1,fun r =>
    ⟨_,dc 0 1,fun _ => by ring⟩⟩).mul (const b))

end Relay
namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

abbrev LawOn (G : Graph ι) (V : Type) [Fintype V] := Model G (fun _ => V)

structure Device (G : Graph ι) (L : Finset ι) (V : Type) [Fintype V] where
  law : LawOn G V
  mass : V → ℝ
  read : V → ℝ
  sq : ∀ u, read u * read u = 1
  positive : ∀ u, 0 < mass u
  total : ∑ u, mass u = 1
  balance : ∑ u, mass u * read u = 0
  blank : ∀ i ∉ L, ∀ z, law.cpt i z = mass
  only : ∀ i z w, (∀ j ∈ L, z j = w j) → law.cpt i z = law.cpt i w

noncomputable def base (G : Graph ι) (L : Finset ι) : Device G L (Fin 2) where
  law := fair G
  mass _ := 1/2
  read := bitSign
  sq := bitSign_sq
  positive _ := by norm_num
  total := by rw [Fin.sum_univ_two]; norm_num
  balance := by rw [Fin.sum_univ_two]; norm_num [bitSign]
  blank _ _ _ := rfl
  only _ _ _ _ := rfl

noncomputable def moment (M : LawOn G V) (Z : Finset ι) (x : ι → V)
    (f : (ι → V) → ℝ) := marg (fun w => M.joint w * f w) Z x

def Good (f : V → ℝ) := ∀ u, |f u| ≤ 1

omit [Fintype ι] [DecidableEq ι] [DecidableEq V] in
theorem goodRead (D : Device G L V) : Good D.read := by
  intro u
  have h := D.sq u
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

noncomputable def delta (M : LawOn G V) (Z : Finset ι) (i j : ι) (f g : V → ℝ)
    (x : ι → V) :=
  moment M Z x (fun w => f (w i)*g (w j)) * moment M Z x (fun _ => 1) -
  moment M Z x (fun w => f (w i)) * moment M Z x (fun w => g (w j))

def Link (G : Graph ι) (L Z : Finset ι) (i j : ι) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V)
    (D : Device G L V) (f g : V → ℝ), Good f ∧ Good g ∧
      ∀ x, 0 < delta D.law Z i j f g x

theorem reverse (h : Link G L Z i j) : Link G L Z j i := by
  obtain ⟨V,F,E,H,D,f,g,hf,hg,u⟩ := h
  refine ⟨V,F,E,H,D,g,f,hg,hf,fun x => ?_⟩
  have hx := u x
  unfold delta at hx ⊢
  simp only [mul_comm] at hx ⊢
  exact hx

def join (z : (ι → V) × (ι → W)) := fun i => (z.1 i,z.2 i)

def unzip (ι V W : Type) : ((ι → V) × (ι → W)) ≃ (ι → V × W) where
  toFun := join
  invFun z := (fun i => (z i).1,fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

def tensor (M : LawOn G V) (N : LawOn G W) : LawOn G (V × W) where
  cpt i z u := M.cpt i (fun j => (z j).1) u.1 * N.cpt i (fun j => (z j).2) u.2
  local_ i z w h := by
    funext a
    rw [M.local_ i _ (fun j => (w j).1) (fun j hj => by rw [h j hj]),
        N.local_ i _ (fun j => (w j).2) (fun j hj => by rw [h j hj])]
  pos _ _ _ := mul_pos (M.pos _ _ _) (N.pos _ _ _)
  norm i z := by rw [Fintype.sum_prod_type]; simp only [← mul_sum,N.norm i _,mul_one]; exact M.norm _ _

noncomputable def dual (D : Device G L V) (E : Device G L W) : Device G L (V × W) where
  law := tensor D.law E.law
  mass u := D.mass u.1 * E.mass u.2
  read u := D.read u.1
  sq _ := D.sq _
  positive _ := mul_pos (D.positive _) (E.positive _)
  total := by rw [Fintype.sum_prod_type]; simp [← mul_sum,D.total,E.total]
  balance := by
    rw [Fintype.sum_prod_type]
    simp only [← sum_mul,← mul_sum,E.total,mul_one,D.balance]
  blank i hi z := by funext; simp [tensor,D.blank i hi,E.blank i hi]
  only i z w h := by
    funext a
    simp only [tensor]
    rw [D.only i _ (fun j => (w j).1) (fun j hj => by rw [h j hj]),
        E.only i _ (fun j => (w j).2) (fun j hj => by rw [h j hj])]

theorem tensorM (M : LawOn G V) (N : LawOn G W) (x : ι → V × W)
    (f : (ι → V) → ℝ) (g : (ι → W) → ℝ) :
    moment (tensor M N) Z x (fun w => f (fun i => (w i).1)*g (fun i => (w i).2)) =
      moment M Z (fun i => (x i).1) f * moment N Z (fun i => (x i).2) g := by
  unfold moment marg
  simp only [sum_filter]
  rw [← (unzip ι V W).sum_comp,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  have e : (∀ i ∈ Z, unzip ι V W (z,w) i = x i) ↔
      (∀ i ∈ Z, z i = (x i).1) ∧ (∀ i ∈ Z, w i = (x i).2) := by
    rw [show unzip ι V W (z,w) = fun k => (z k,w k) from rfl]; simp [Prod.ext_iff,forall_and]
  simp only [e]
  rw [show unzip ι V W (z,w) = fun k => (z k,w k) from rfl]
  split_ifs <;> simp only [Model.joint,tensor,prod_mul_distrib,mul_zero,zero_mul] <;> first | tauto | ring

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

def Reads (L : Finset ι) (f : (ι → V) → ℝ) := ∀ w z, (∀ i ∈ L, w i = z i) → f w = f z

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] in
theorem Reads.mono {f : (ι → V) → ℝ} (h : Reads L f) (hs : L ⊆ X) :
    Reads X f := fun w z e => h w z fun _i hi => e _ (hs hi)

theorem linkExtend (hs : L ⊆ X) (h : Link G L Z i j) : Link G X Z i j := by
  obtain ⟨V,F,E,H,D,f,g,hf,hg,u⟩ := h
  exact ⟨V,F,E,H,{D with
    blank := fun k hk => D.blank k (fun e => hk (hs e))
    only := fun k z w h => D.only k z w (fun j hj => h _ (hs hj))},f,g,hf,hg,u⟩

theorem blankMoment (D : Device G L V) (hm : m ∉ L) (hn : m ∉ Z)
    (f : (ι → V) → ℝ) (hf : Reads L f) (x : ι → V) :
    moment D.law (insert m Z) x f = D.mass (x m) * moment D.law Z x f := by
  let P (w : ι → V) := D.law.joint w * f w
  have cv (w : ι → V) (a : V) :
      D.mass (x m) * P (Function.update w m a) = D.mass a * P (Function.update w m (x m)) := by
    have e (b : V) : P (Function.update w m b) = D.mass b *
        ((∏ k ∈ univ.erase m, D.law.cpt k w (w k)) * f w) := by
      have r (i) (hi : i ∈ L) : Function.update w m b i = w i :=
        Function.update_of_ne (fun e : i = m => hm (e ▸ hi)) _ _
      unfold P Model.joint
      rw [← mul_prod_erase _ _ (mem_univ m),D.blank m hm, Function.update_self, hf _ _ r,mul_assoc]
      congr 2
      exact prod_congr rfl fun k hk => by rw [D.only k _ _ r,Function.update_of_ne (ne_of_mem_erase hk)]
    rw [e,e,mul_left_comm]
  change marg P (insert m Z) x = D.mass (x m) * marg P Z x
  rw [← sum_marg_insert P hn x,mul_sum]
  have e (a : V) : D.mass (x m) * marg P (insert m Z) (Function.update x m a) =
      D.mass a * marg P (insert m Z) x := by
    rw [marg,marg,mul_sum,mul_sum]
    refine sum_nbij' (fun w => Function.update w m (x m)) (fun w => Function.update w m a)
      ?_ ?_ ?_ ?_ ?_
    · intro w hw
      refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
      by_cases hi' : i = m
      · subst i; simp
      rw [Function.update_of_ne hi',(mem_filter.mp hw).2 _ hi,Function.update_of_ne hi']
    · intro w hw
      refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
      by_cases hi' : i = m
      · subst i; simp
      rw [Function.update_of_ne hi',(mem_filter.mp hw).2 _ hi,Function.update_of_ne hi']
    · intro w hw
      have h : w m = a := by simpa using (mem_filter.mp hw).2 m (mem_insert_self _ _)
      rw [Function.update_idem,← h,Function.update_eq_self]
    · intro w hw
      rw [Function.update_idem,← (mem_filter.mp hw).2 m (mem_insert_self _ _),Function.update_eq_self]
    · intro w hw
      have h : w m = a := by simpa using (mem_filter.mp hw).2 m (mem_insert_self _ _)
      simpa only [← h,Function.update_eq_self] using cv w a
  simp only [e,← sum_mul,D.total,one_mul]

def modify (D : Device G L V) (_hm : m ∉ L) (hp : G m ⊆ L)
    (f : (ι → V) → ℝ) (hf : Reads (G m) f) (hb : ∀ z, |f z| < 1) :
    Device G (insert m L) V where
  law := {
    cpt := fun i z u => if i = m then D.mass u * (1 + D.read u * f z) else D.law.cpt i z u
    local_ := by
      intro i z w e
      funext u
      by_cases hi : i = m
      · subst i; simp [hf z w e]
      · simp [hi,D.law.local_ i z w e]
    pos := by
      intro i z u
      split
      · have a := abs_lt.mp (show |D.read u * f z| < 1 by
          rw [abs_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (goodRead D u)) (hb z))
        exact mul_pos (D.positive _) (by linarith)
      · exact D.law.pos i z u
    norm := by
      intro i z
      by_cases hi : i = m
      · simp only [hi,ite_true,mul_add,mul_one,← mul_assoc,sum_add_distrib,← sum_mul,D.total,D.balance]
        ring
      · simp only [hi,ite_false]; exact D.law.norm _ _ }
  mass := D.mass
  read := D.read
  sq := D.sq
  positive := D.positive
  total := D.total
  balance := D.balance
  blank := by
    intro i hi z
    have a := not_or.mp (mt mem_insert.mpr hi)
    simp [a.1,D.blank i a.2 z]
  only := by
    intro i z w e
    have h : ∀ j ∈ L, z j = w j := fun j hj => e _ (mem_insert_of_mem hj)
    simp only [D.only i z w h,hf z w (fun j hj => h j (hp hj))]

omit [DecidableEq V] in
theorem modifyJoint (D : Device G L V) (hm : m ∉ L) (hp : G m ⊆ L)
    (f : (ι → V) → ℝ) (hf : Reads (G m) f) (hb : ∀ z, |f z| < 1) (w) :
    (modify D hm hp f hf hb).law.joint w = D.law.joint w * (1 + D.read (w m)*f w) := by
  unfold Model.joint
  rw [← mul_prod_erase _ _ (mem_univ m),← mul_prod_erase _ (fun i => D.law.cpt i w (w i)) (mem_univ m)]
  have e : ∀ k ∈ univ.erase m, (modify D hm hp f hf hb).law.cpt k w (w k) =
      D.law.cpt k w (w k) := fun k hk => by simp [modify,ne_of_mem_erase hk]
  rw [prod_congr rfl e,D.blank m hm]
  simp [modify]; ring

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

variable (D : Device G L V) (hm : m ∉ L) (hp : G m ⊆ L)
    (f : (ι → V) → ℝ) (hf : Reads (G m) f) (hb : ∀ z, |f z| < 1)

theorem modifyAt (hz : m ∉ Z) (k : (ι → V) → ℝ) (hk : Reads L k) (x : ι → V)
    (g : V → ℝ) :
    moment (modify D hm hp f hf hb).law (insert m Z) x (fun w => g (w m)*k w) =
      D.mass (x m) * g (x m) * (moment D.law Z x k +
        D.read (x m) * moment D.law Z x (fun w => f w*k w)) := by
  have hu : Reads L (fun w => f w * k w) :=
    fun w z e => by dsimp only; rw [hf.mono hp w z e,hk w z e]
  rw [mul_comm (D.mass _),mul_assoc,mul_add (D.mass _),mul_left_comm (D.mass _) (D.read _),
    ← blankMoment D hm hz k hk x,← blankMoment D hm hz _ hu x]
  unfold moment marg
  rw [mul_sum,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun w hw => ?_
  dsimp only
  rw [modifyJoint,(mem_filter.mp hw).2 _ (mem_insert_self _ _)]
  ring

theorem modifyFree (hz : m ∉ Z) (k : (ι → V) → ℝ) (hk : Reads L k) (x : ι → V)
    (g : V → ℝ) :
    moment (modify D hm hp f hf hb).law Z x (fun w => g (w m)*k w) =
      (∑ u, D.mass u*g u) * moment D.law Z x k +
      (∑ u, D.mass u*g u*D.read u) * moment D.law Z x (fun w => f w*k w) := by
  have e (u : V) (a : (ι → V) → ℝ) :
      moment D.law Z (Function.update x m u) a = moment D.law Z x a := by
    apply marg_congr
    intro i hi
    exact Function.update_of_ne (show i ≠ m by rintro rfl; contradiction) _ _
  conv_lhs => rw [moment,← sum_marg_insert _ hz]
  rw [sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← moment,modifyAt D hm hp f hf hb hz k hk,Function.update_self,e,e]
  ring

theorem freeSimple (hz : m ∉ Z) (k : (ι → V) → ℝ) (hk : Reads L k) (x : ι → V) :
    moment (modify D hm hp f hf hb).law Z x k = moment D.law Z x k ∧
    moment (modify D hm hp f hf hb).law Z x (fun w => D.read (w m)*k w) =
      moment D.law Z x (fun w => f w*k w) := by
  constructor
  · simpa only [mul_one,one_mul,D.balance,D.total,zero_mul,add_zero] using
      modifyFree D hm hp f hf hb hz k hk x (fun _ => 1)
  · simpa only [mul_assoc,D.sq,D.balance,mul_one,D.total,zero_mul,one_mul,zero_add] using
      modifyFree D hm hp f hf hb hz k hk x D.read

theorem atSimple (hz : m ∉ Z) (k : (ι → V) → ℝ) (hk : Reads L k) (x : ι → V) :
    moment (modify D hm hp f hf hb).law (insert m Z) x k =
      D.mass (x m) * (moment D.law Z x k +
        D.read (x m) * moment D.law Z x (fun w => f w*k w)) := by
  simpa only [mul_one,one_mul] using modifyAt D hm hp f hf hb hz k hk x (fun _ => 1)

theorem selfLink (G : Graph ι) (Z L : Finset ι) (hn : m ∉ Z) : Link G L Z m m := by
  let B := base G (∅ : Finset ι)
  refine linkExtend (empty_subset L) ⟨_,inferInstance,inferInstance,inferInstance,
    B,B.read,B.read,goodRead B,goodRead B,fun x => ?_⟩
  have h : moment B.law Z x (fun w => B.read (w m)) = 0 := by
    rw [moment,← sum_marg_insert _ hn]
    have e (u : Fin 2) :
        marg (fun w => B.law.joint w * B.read (w m)) (insert m Z) (Function.update x m u) =
          B.mass u * B.read u * moment B.law Z x (fun _ => 1) := by
      have q := blankMoment B (notMem_empty m) hn (fun _ => 1) (fun _ _ _ => rfl) (Function.update x m u)
      have a : moment B.law Z (Function.update x m u) (fun _ => 1) = moment B.law Z x (fun _ => 1) :=
        marg_congr _ _ (fun i hi => Function.update_of_ne (show i ≠ m by rintro rfl; contradiction) _ _)
      rw [a,Function.update_self] at q
      rw [mul_right_comm,← q,moment,marg,marg,sum_mul]
      exact sum_congr rfl fun w hw => by
        rw [(mem_filter.mp hw).2 m (mem_insert_self _ _),Function.update_self,mul_one]
    simp only [e,← sum_mul,B.balance,zero_mul]
  have hm : moment B.law Z x (fun _ => 1) ≠ 0 := by
    simpa only [moment,mul_one] using massPos B.law Z x
  simp only [delta,B.sq,h,mul_zero,sub_zero]
  exact mul_self_pos.mpr hm

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] in
theorem readLocal (hi : i ∈ L) (a : V → ℝ) : Reads L (fun w => a (w i)) :=
  fun _ _ e => congrArg a (e _ hi)

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] in
theorem readsMul {a b : (ι → V) → ℝ} (ha : Reads L a) (hb : Reads L b) :
    Reads L (fun w => a w * b w) := fun z w e => congrArg₂ (· * ·) (ha z w e) (hb z w e)

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] in
theorem readsOne : Reads L (fun _ : ι → V => 1) := fun _ _ _ => rfl

theorem propagate (hm : m ∉ L) (hz : m ∉ Z) (hp : G m ⊆ L) (hi : i ∈ L) (hq : q ∈ G m)
    (h : Link G L Z q i) : Link G (insert m L) Z m i := by
  obtain ⟨V,F,E,H,D,f,g,hf,hg,u⟩ := h
  let k (w : ι → V) := f (w q) / 2
  have kr : Reads (G m) k := fun z w e => by simp [k,e q hq]
  have kb (w) : |k w| < 1 := by
    simp only [k,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hf (w q)]
  let R := modify D hm hp k kr kb
  refine ⟨V,F,E,H,R,D.read,g,goodRead D,hg,fun x => ?_⟩
  obtain ⟨e1,e2⟩ := freeSimple D hm hp k kr kb hz _ (readsOne) x
  obtain ⟨e3,e4⟩ := freeSimple D hm hp k kr kb hz _ (readLocal hi g) x
  simp only [mul_one] at e2
  have h1 : moment D.law Z x k = moment D.law Z x (fun w => f (w q)) / 2 := by
    unfold moment marg k
    rw [sum_div]; exact sum_congr rfl fun _ _ => by dsimp; ring
  have h2 : moment D.law Z x (fun w => k w * g (w i)) =
      moment D.law Z x (fun w => f (w q)*g (w i)) / 2 := by
    unfold moment marg k
    rw [sum_div]; exact sum_congr rfl fun _ _ => by dsimp; ring
  rw [delta,e4,e1,e2,e3,h1,h2]
  have a := u x
  unfold delta at a
  linarith only [a]

theorem subtractM (D : Device G L V) (E : Device G L W) (f a : (ι → V) → ℝ)
    (g b : (ι → W) → ℝ) (x : ι → V × W) :
    let l := fun i => (x i).1
    let r := fun i => (x i).2
    moment (dual D E).law Z x (fun w =>
      ((f (fun i => (w i).1)-g (fun i => (w i).2))/4) *
        (a (fun i => (w i).1)*b (fun i => (w i).2))) =
      (moment D.law Z l (fun w => f w*a w) * moment E.law Z r b -
       moment D.law Z l a * moment E.law Z r (fun w => g w*b w))/4 := by
  dsimp only
  rw [← tensorM,← tensorM]
  unfold moment marg
  rw [← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun w _ => ?_
  simp only [dual]
  ring

noncomputable def opp (f : V → ℝ) (g : W → ℝ) (p q : ι) (w : ι → V × W) : ℝ :=
  (f (w p).1 - g (w q).2)/4

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem oppLocal (f : V → ℝ) (g : W → ℝ) (hp : p ∈ G m) (hq : q ∈ G m) :
    Reads (G m) (opp f g p q) := fun z w e => by simp [opp,e _ hp,e _ hq]

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem oppBound {f : V → ℝ} {g : W → ℝ} (hf : Good f) (hg : Good g)
    (w : ι → V × W) : |opp f g p q w| < 1 := by
  unfold opp
  rw [abs_lt]
  constructor <;> linarith [abs_le.mp (hf (w p).1),abs_le.mp (hg (w q).2)]

theorem oppMoment (D : Device G L V) (E : Device G L W) (hm : m ∉ L)
    (hz : m ∉ Z) (hp : G m ⊆ L) (pp : p ∈ G m) (pq : q ∈ G m)
    {f : V → ℝ} {g : W → ℝ} (hf : Good f) (hg : Good g)
    (a : (ι → V) → ℝ) (b : (ι → W) → ℝ) (ha : Reads L a) (hb : Reads L b)
    (x : ι → V × W) :
    let l := fun i => (x i).1
    let r := fun i => (x i).2
    let T := modify (dual D E) hm hp _ (oppLocal f g pp pq) (oppBound hf hg)
    moment T.law (insert m Z) x (fun w => a (fun i => (w i).1)*b (fun i => (w i).2)) =
      (dual D E).mass (x m) * (moment D.law Z l a * moment E.law Z r b +
      (dual D E).read (x m) * ((moment D.law Z l (fun w => f (w p)*a w) * moment E.law Z r b -
       moment D.law Z l a * moment E.law Z r (fun w => g (w q)*b w))/4)) := by
  dsimp only
  have e : Reads L (fun w : ι → V × W => a (fun i => (w i).1)*b (fun i => (w i).2)) :=
    fun z w h => congrArg₂ (· * ·) (ha _ _ (fun i hi => by rw [h i hi]))
      (hb _ _ (fun i hi => by rw [h i hi]))
  rw [atSimple _ _ _ _ _ _ hz _ e x,← subtractM D E (fun w => f (w p)) a (fun w => g (w q)) b x]
  exact congrArg (fun u => (dual D E).mass (x m) * (u + _)) (tensorM D.law E.law x a b)

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

theorem posCross {a b c d e f g h u v : ℝ} (hs : v*v = 1) (hu : 0 < u)
    (h1 : 0 < a*d-c*b) (h2 : 0 < e*h-g*f) :
    0 < u * (b*f + v*((a*f-b*e)/4)) * (u*(d*h+v*((c*h-d*g)/4))) -
      u * (b*h + v*((a*h-b*g)/4)) * (u*(d*f+v*((c*f-d*e)/4))) := by
  have l : 0 < (v*v)*u*u*(a*d-c*b)*(e*h-g*f)/16 := by
    rw [hs]
    exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos one_pos hu) hu) h1) h2) (by norm_num)
  convert l using 1
  ring

set_option maxHeartbeats 150000 in
theorem collide (hm : m ∉ L) (hz : m ∉ Z) (hp : G m ⊆ L) (pp : p ∈ G m)
    (pq : q ∈ G m) (hi : i ∈ L) (hj : j ∈ L)
    (h1 : Link G L Z p i) (h2 : Link G L Z q j) : Link G (insert m L) (insert m Z) i j := by
  obtain ⟨V,F,DV,H,D,f,a,hf,ha,u⟩ := h1
  obtain ⟨W,E,DW,I,K,g,b,hg,hb,w⟩ := h2
  let T := modify (dual D K) hm hp _ (oppLocal f g pp pq) (oppBound hf hg)
  refine ⟨V × W,inferInstance,inferInstance,inferInstance,T,fun x => a x.1,fun x => b x.2,
    fun x => ha _,fun x => hb _,fun x => ?_⟩
  have e := oppMoment D K hm hz hp pp pq hf hg
  have e1 := e _ _ (readLocal hi a) (readLocal hj b) x
  have e2 := e _ _ (readLocal hi a) readsOne x
  have e3 := e _ _ readsOne (readLocal hj b) x
  have e4 := e _ _ readsOne readsOne x
  simp only [one_mul,mul_one] at e1 e2 e3 e4
  dsimp only [delta,T]
  rw [e1,e4,e2,e3]
  exact posCross ((dual D K).sq (x m)) ((dual D K).positive (x m)) (u (fun i => (x i).1)) (w (fun i => (x i).2))

theorem retain (hm : m ∉ L) (hz : m ∉ Z) (hi : i ∈ L) (hj : j ∈ L)
    (h : Link G L Z i j) : Link G (insert m L) (insert m Z) i j := by
  obtain ⟨V,F,E,H,D,f,g,hf,hg,u⟩ := h
  apply linkExtend (subset_insert _ _)
  refine ⟨V,F,E,H,D,f,g,hf,hg,fun x => ?_⟩
  have e := blankMoment D hm hz
  rw [delta,e _ (readsMul (readLocal hi f) (readLocal hj g)),e _ readsOne,
    e _ (readLocal hi f),e _ (readLocal hj g)]
  convert mul_pos (mul_pos (D.positive (x m)) (D.positive (x m))) (u x) using 1
  unfold delta
  ring

def Apart (G : Graph ι) (L X Y Z : Finset ι) :=
  ∀ i ∈ X, ∀ j ∈ Y, ¬ Link G L Z i j

theorem turnApart (h : Apart G L X Y Z) : Apart G L Y X Z :=
  fun _i hi _j hj u => h _ hj _ hi (reverse u)

theorem eraseLeft (ht : Tip G L m) (hy : Y ⊆ L) (hm : m ∈ X) (hz : m ∉ Z)
    (h : Apart G L X Y Z) :
    m ∉ Y ∧ Apart G (L.erase m) (X.erase m ∪ G m) (Y.erase m) (Z.erase m) := by
  have hs : G m ⊆ L.erase m := fun _ e => mem_erase.mpr
    ⟨by rintro rfl; exact ht.last _ ht.mem e,ht.closed _ ht.mem e⟩
  rw [erase_eq_of_notMem hz]
  refine ⟨fun e => h m hm m e (selfLink G _ _ hz),?_⟩
  intro i hi j hj e
  have hyj := mem_of_mem_erase hj
  rcases mem_union.mp hi with hi|hi
  · exact h _ (mem_of_mem_erase hi) _ hyj (linkExtend (erase_subset _ _) e)
  · apply h m hm j hyj
    simpa only [insert_erase ht.mem] using propagate (notMem_erase m L) hz hs
      (mem_erase.mpr ⟨ne_of_mem_erase hj,hy hyj⟩) hi e

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

theorem lower (ht : Tip G L m) (hx : X ⊆ L) (hy : Y ⊆ L) (hs : m ∈ X ∪ Y ∪ Z)
    (h : Apart G L X Y Z) :
    ((m ∉ Y ∨ m ∈ Z) ∧ Apart G (L.erase m) (X.erase m ∪ G m) (Y.erase m) (Z.erase m)) ∨
    ((m ∉ X ∨ m ∈ Z) ∧ Apart G (L.erase m) (Y.erase m ∪ G m) (X.erase m) (Z.erase m)) := by
  by_cases hz : m ∈ Z
  · have hs : G m ⊆ L.erase m := fun _ e => mem_erase.mpr
      ⟨by rintro rfl; exact ht.last _ ht.mem e,ht.closed _ ht.mem e⟩
    have hxy : Apart G (L.erase m) (X.erase m) (Y.erase m) (Z.erase m) := by
      intro i hi j hj e
      apply h i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)
      simpa only [insert_erase ht.mem,insert_erase hz] using
        retain (notMem_erase m L) (notMem_erase m Z) (erase_subset_erase m hx hi)
          (erase_subset_erase m hy hj) e
    by_cases hp : Apart G (L.erase m) (G m) (Y.erase m) (Z.erase m)
    · exact .inl ⟨.inr hz,fun i hi => (mem_union.mp hi).elim (hxy i) (hp i)⟩
    unfold Apart at hp
    push Not at hp
    obtain ⟨p,pp,j,hj,u⟩ := hp
    refine .inr ⟨.inr hz,?_⟩
    intro q hq i hi w
    rcases mem_union.mp hq with hq|hq
    · exact turnApart hxy _ hq _ hi w
    apply h _ (mem_of_mem_erase hi) _ (mem_of_mem_erase hj)
    simpa only [insert_erase ht.mem,insert_erase hz] using
      collide (notMem_erase m L) (notMem_erase m Z) hs hq pp
        (erase_subset_erase m hx hi) (erase_subset_erase m hy hj) w u
  rcases mem_union.mp ((mem_union.mp hs).resolve_right hz) with e|e
  · obtain ⟨a,b⟩ := eraseLeft ht hy e hz h
    exact .inl ⟨.inl a,b⟩
  · obtain ⟨a,b⟩ := eraseLeft ht hx e hz (turnApart h)
    exact .inr ⟨.inl a,b⟩

theorem color (hg : Acyclic G) (hL : L = ancestors G (X ∪ Y ∪ Z))
    (h : Apart G L X Y Z) : Painting G L X Y Z := by
  induction L using Finset.strongInduction generalizing X Y Z with
  | H L ih =>
    have hu : X ∪ Y ∪ Z ⊆ L := hL.symm ▸ ancSelf G _
    have hx : X ⊆ L := fun _ hi => hu (mem_union_left _ (mem_union_left _ hi))
    have hy : Y ⊆ L := fun _ hi => hu (mem_union_left _ (mem_union_right _ hi))
    have hz : Z ⊆ L := subset_union_right.trans hu
    obtain ⟨r,hr⟩ := hg
    by_cases he : L.Nonempty
    · obtain ⟨m,hm,hmax⟩ := L.exists_max_image r he
      have ht : Tip G L m := ⟨hm,fun i hi => by rw [hL] at hi ⊢; exact paClosed G _ hi,
        fun i hi hj => (not_lt_of_ge (hmax _ hi)) (hr i m hj)⟩
      obtain ⟨hs,e⟩ := ancShrink hL ht
      rcases lower ht hx hy hs h with ⟨hn,h'⟩|⟨hn,h'⟩
      · refine grow ht hn (ih _ (erase_ssubset hm) ?_ h')
        rw [e]; congr 1; ext; simp; tauto
      · refine mirror (grow ht hn (ih _ (erase_ssubset hm) ?_ h'))
        rw [e]; congr 1; ext; simp; tauto
    · exact ⟨fun _ => True,fun _ _ _ => trivial,fun i hi => (he ⟨i,hy hi⟩).elim,
        fun k hk => (he ⟨k,hk⟩).elim⟩


/-- A single strictly positive model witnesses dependence with the same
strict sign in every stratum of the conditioning variables. -/
theorem uniformWitness (hg : Acyclic G) (h : ¬ DSep G X Y Z) :
    ∃ i ∈ X, ∃ j ∈ Y, Link G (ancestors G (X ∪ Y ∪ Z)) Z i j := by
  by_contra! hn
  have e := color hg (X := X) (Y := Y) (Z := Z) rfl hn
  exact h ⟨paintedSep e,paintedSep (by rw [union_comm Y X]; exact mirror e)⟩

theorem singleton (hg : Acyclic G) (h : ¬ DSep G {i} {j} Z) :
    Link G (ancestors G ({i} ∪ {j} ∪ Z)) Z i j := by
  simpa only [mem_singleton,exists_eq_left] using uniformWitness hg h

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

def Adjust (G : Graph ι) (B : Finset ι) (t y : ι) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (M : LawOn G V) (x : ι → V),
    ∑ z ∈ off B x, marg M.joint B z * cond M.joint {y} (B ∪ {t}) z = M.effect t y x

noncomputable def mean (M : LawOn G V) (Z : Finset ι) (g : (ι → V) → ℝ) (x : ι → V) :=
  moment M Z x g / marg M.joint Z x

theorem oneMoment (M : LawOn G V) (Z : Finset ι) (x : ι → V) :
    moment M Z x (fun _ => 1) = marg M.joint Z x := by simp [moment]

theorem pos (M : LawOn G V) (Z : Finset ι) (x : ι → V) :
    0 < marg M.joint Z x :=
  marg_pos (fun w => (prod_pos fun i _ => M.pos i w (w i)).le) Z (prod_pos fun i _ => M.pos i x (x i))

theorem sumScore (P : (ι → V) → ℝ) (S : Finset ι) (hy : y ∉ S)
    (g : V → ℝ) (x : ι → V) :
    ∑ u, marg P (insert y S) (Function.update x y u) * g u =
    marg (fun w => P w*g (w y)) S x := by
  rw [← sum_marg_insert _ hy]
  refine sum_congr rfl fun u _ => ?_
  rw [marg,marg,sum_mul]
  refine sum_congr rfl fun w hw => ?_
  simp only [(mem_filter.mp hw).2 y (mem_insert_self _ _),Function.update_self]

theorem offUpdate (hy : y ∉ B) (x : ι → V) (u : V) (k : (ι → V) → ℝ) :
    ∑ z ∈ off B (Function.update x y u), k z =
    ∑ z ∈ off B x, k (Function.update z y u) := by
  symm
  refine sum_nbij' (fun w => Function.update w y u) (fun w => Function.update w y (x y))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro w hw
    refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
    by_cases e : i = y
    · subst i; simp
    rw [Function.update_of_ne e,Function.update_of_ne e,(mem_filter.mp hw).2 i hi]
  · intro w hw
    refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
    by_cases e : i = y
    · subst i; simp
    rw [Function.update_of_ne e,(mem_filter.mp hw).2 i hi,Function.update_of_ne e]
  · intro w hw
    rw [Function.update_idem,← (mem_filter.mp hw).2 _ hy,Function.update_eq_self]
  · intro w hw
    have h : w y = u := by simpa using (mem_filter.mp hw).2 _ hy
    rw [Function.update_idem,← h,Function.update_eq_self]

theorem adjScore (h : Adjust G B t y) (hy : y ∉ B) (hyt : y ≠ t)
    (M : LawOn G V) (g : V → ℝ) (x : ι → V) :
    ∑ z ∈ off B x, marg M.joint B z * mean M (B ∪ {t}) (fun w => g (w y)) z =
    ∑ u, M.effect t y (Function.update x y u) * g u := by
  have hn : y ∉ B ∪ {t} := by simp [hy,hyt]
  have e (z : ι → V) (u : V) (S : Finset ι) (a : y ∉ S) :
      marg M.joint S (Function.update z y u) = marg M.joint S z :=
    marg_congr _ _ (fun i hi => Function.update_of_ne (show i ≠ y by rintro rfl; contradiction) _ _)
  simp only [← h V M,offUpdate hy,sum_mul]
  rw [sum_comm (s := (univ : Finset V))]
  refine sum_congr rfl fun z hz => ?_
  simp only [cond,e _ _ B hy,e _ _ _ hn,singleton_union,mul_assoc,← mul_sum,div_mul_eq_mul_div,
    ← sum_div,sumScore _ _ hn]
  rfl


end Signed
namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

theorem antiAdjust {H : Graph ι} (hs : H.Sub G) (h : Adjust G B t y) : Adjust H B t y :=
  fun _ _ _ M x => h _ (M.lift hs) x

end Signed
section
open Binary Signed
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y m : Fin n}
variable {B : Finset (Fin n)}

theorem adjustBlocked (hg : Acyclic G) (h : Adjust G B t y) (ht : t ∉ B) (hy : y ≠ t)
    (hs : DSep G {t} {y} B) (p : Reaches G t y) : False := by
  let M := signalModel G t
  let x : Fin n → Fin 2 := fun _ => 0
  let w := Function.update x t (1 : Fin 2)
  have e : M.effect t y x = M.effect t y w := by
    rw [← h _ M,← h _ M,offUpdate ht]
    refine sum_congr rfl fun z hz => ?_
    have hc (u) : cond M.joint {y} (B ∪ {t}) u = cond M.joint {y} B u := by
      rw [union_comm]
      exact SetTools.markov hg M hs.symm _
    have nt : t ∉ {y} ∪ B := by simp [Ne.symm hy,ht]
    have g (i) (hi : i ∈ {y} ∪ B) : Function.update z t (1 : Fin 2) i = z i :=
      Function.update_of_ne (show i ≠ t by rintro rfl; contradiction) _ _
    rw [hc,hc,marg_congr M.joint B (fun i hi => g i (mem_union_right _ hi)),
      cond_congr M.joint {y} B g]
  have e1 : M.doJoint {t} w = doAt G t 1 := by
    funext z
    unfold M w doAt
    simp [Model.doJoint]
  unfold Model.effect at e
  rw [e1,show M.doJoint {t} x = doAt G t 0 from rfl,
    do_single G t hg 0 y hy,do_single G t hg 1 y hy,firstMoment_zero G hg,
    show w y = 0 by simp [w,hy,x],show bitSign 0 = -1 by simp [bitSign]] at e
  linarith [firstMoment_pos G hg t y p]

theorem noThrough (hg : Acyclic G) (h : Adjust G B t y) (ht : t ∉ B) (hy : y ≠ t)
    (hb : y ∉ B) (hm : m ∈ B) (p : Reaches G t m) (q : Reaches G m y) : False := by
  classical
  let W (i) := Reaches G m i ∧ i ≠ m
  let H : Graph (Fin n) := fun i => if W i then (G i).filter (Reaches G m) else G i
  have hs : H.Sub G := fun i => by unfold H; split; exact filter_subset _ _; exact Subset.rfl
  have nn : ¬ Reaches G m t := reaches_asymm_of_ne hg p (fun e => ht (e ▸ hm))
  have first {i j} (a : Reaches G i j) (b : Reaches G j m) : Reaches H i j := by
    induction a with
    | refl => exact .refl
    | @tail i j _ e ih =>
      have n : ¬ W j := fun u => reaches_asymm_of_ne hg u.1 u.2 b
      exact (ih (b.head e)).tail (by simpa [H,n] using e)
  have second {j} (a : Reaches G m j) : Reaches H m j := by
    induction a with
    | refl => exact .refl
    | @tail i j d e ih =>
      exact ih.tail (by by_cases hw : W j <;> simp [H,hw,e,d])
  apply adjustBlocked (acyclic_subgraph hg hs) (antiAdjust hs h) ht hy _
    ((first p .refl).trans (second q))
  have eq (i j) (hj : j ∈ insert i (H i)) (hn : j ∉ B) : W i ↔ W j := by
    rcases mem_insert.mp hj with rfl|e
    · rfl
    have g := hs _ e
    refine ⟨fun hi => ⟨?_,fun a => hn (a.symm ▸ hm)⟩,fun u => ⟨u.1.tail g,?_⟩⟩
    · rw [show H i = (G i).filter (Reaches G m) by simp [H,hi]] at e
      exact (mem_filter.mp e).2
    · rintro rfl; exact mem_parent_no_reverse hg g u.1
  apply DSep.symm
  exact paintSep (L := univ) ⟨W,fun i hi _ => by
      rw [mem_singleton.mp hi]
      exact ⟨q,fun e => hb (e.symm ▸ hm)⟩,
    fun i hi _ u => nn (mem_singleton.mp hi ▸ u.1),
    fun k _ i hi j hj a b => (eq _ _ hi a).symm.trans (eq _ _ hj b)⟩ (subset_univ _)

end
namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

noncomputable def gap (M : LawOn G V) (B : Finset ι) (t : ι) (f : (ι → V) → ℝ)
    (x : ι → V) := mean M B f x - mean M (B ∪ {t}) f x

noncomputable def cv (M : LawOn G V) (Z : Finset ι) (f g : (ι → V) → ℝ)
    (x : ι → V) := mean M Z (fun w => f w * g w) x - mean M Z f x * mean M Z g x

noncomputable def test (M : LawOn G V) (B : Finset ι) (t : ι) (g : (ι → V) → ℝ)
    (x : ι → V) := ∑ z ∈ off B x, marg M.joint B z * mean M (B ∪ {t}) g z

theorem cvPos (M : LawOn G V) {f g : V → ℝ} {x : ι → V}
    (h : 0 < delta M Z p y f g x) :
    0 < cv M Z (fun z => f (z p)) (fun z => g (z y)) x := by
  rw [delta,oneMoment] at h
  unfold cv mean
  dsimp only
  rw [div_mul_div_comm,div_sub_div _ _ (massPos _ _ _) (mul_ne_zero (massPos _ _ _) (massPos _ _ _))]
  apply div_pos _ (mul_pos (pos M _ _) (mul_pos (pos M _ _) (pos M _ _)))
  convert mul_pos h (pos M Z x) using 1
  ring

theorem momentScale (M : LawOn G V) (Z : Finset ι) (f : (ι → V) → ℝ) (x) (r : ℝ) :
    moment M Z x (fun w => r * f w) = r * moment M Z x f := by
  simp only [moment,marg,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem meanReads (M : LawOn G V) (S : Finset ι) (g : (ι → V) → ℝ) :
    Reads S (mean M S g) := fun x z e => by
  rw [mean,mean,moment,moment,marg_congr _ S e,marg_congr M.joint S e]

theorem meanCongr (M : LawOn G V) (Z : Finset ι) (f : (ι → V) → ℝ)
    (x : ι → V) (hn : m ∉ Z) (u : V) :
    mean M Z f (Function.update x m u) = mean M Z f x :=
  meanReads _ _ _ _ _ (fun i hi => Function.update_of_ne (show i ≠ m by rintro rfl; contradiction) _ _)

noncomputable def scaling (s : ℝ) := (2-s)/8

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] in
theorem scaleBound {f : (ι → V) → ℝ} (hf : ∀ w, |f w| ≤ 2) (s : ℝ)
    (hs : 0 ≤ s) (he : s ≤ 2) (w : ι → V) : |scaling s * f w| < 1 := by
  rw [abs_mul,abs_of_nonneg (show 0 ≤ scaling s by unfold scaling; linarith)]
  unfold scaling
  nlinarith [hf w,abs_nonneg (f w)]

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] in
theorem scaleRead {f : (ι → V) → ℝ} (hf : Reads (G m) f) (s : ℝ) :
    Reads (G m) (fun w => scaling s * f w) :=
  fun z w e => congrArg _ (hf z w e)

variable (D : Device G L V) (hm : m ∉ L) (hp : G m ⊆ L)
    {f : (ι → V) → ℝ} (hf : Reads (G m) f) (hb : ∀ w, |f w| ≤ 2)
    (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 2)

noncomputable def tune (hm : m ∉ L) (hp : G m ⊆ L)
    (hf : Reads (G m) f) (hb : ∀ w, |f w| ≤ 2) (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 2) :=
  modify D hm hp _ (scaleRead hf s) (scaleBound hb s hs he)

include hf hb in
theorem tunedMoment (hz : m ∉ Z) (x : ι → V) (u : V) (g : (ι → V) → ℝ) (hg : Reads L g) :
    moment (tune D hm hp hf hb s hs he).law (insert m Z) (Function.update x m u) g =
      D.mass u * marg D.law.joint Z x *
       (mean D.law Z g x + scaling s * D.read u * mean D.law Z (fun w => f w * g w) x) := by
  have e (k : (ι → V) → ℝ) :
      moment D.law Z (Function.update x m u) k = moment D.law Z x k :=
    marg_congr _ _ fun i hi => Function.update_of_ne (show i ≠ m by rintro rfl; contradiction) _ _
  unfold tune
  rw [atSimple _ _ _ _ _ _ hz _ hg,e,e,Function.update_self]
  simp only [mul_assoc (scaling s),momentScale]
  unfold mean
  have a := massPos D.law Z x
  rw [mul_assoc (D.mass u) (marg _ _ _),mul_add (marg _ _ _),mul_div_cancel₀ _ a,
    mul_left_comm (marg _ _ _) (scaling s),mul_left_comm (marg _ _ _) (D.read u),mul_div_cancel₀ _ a]
  ring

theorem tunedMass (hz : m ∉ Z) (x : ι → V) (u : V) :
    marg (tune D hm hp hf hb s hs he).law.joint (insert m Z) (Function.update x m u) =
      D.mass u * marg D.law.joint Z x * (1 + scaling s * D.read u * mean D.law Z f x) := by
  have e := tunedMoment D hm hp hf hb s hs he hz x u _ readsOne
  have a : mean D.law Z (fun _ => 1) x = 1 := by rw [mean,oneMoment,div_self (massPos _ _ _)]
  simpa only [oneMoment,mul_one,a] using e

include hm hp hf hb hs he in
theorem denomNe (hz : m ∉ Z) (x : ι → V) (u : V) :
    1 + scaling s * D.read u * mean D.law Z f x ≠ 0 := by
  have ne := massPos (tune D hm hp hf hb s hs he).law (insert m Z) (Function.update x m u)
  rw [tunedMass D hm hp hf hb s hs he hz] at ne
  exact right_ne_zero_of_mul ne

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

open Relay Lines
theorem splitScalar (m p r a b c d s : ℝ) (hs : r*r = 1) (_hp : p ≠ 0)
    (hne : 1+s*r*b ≠ 0) :
    m*p*(1+s*r*a)*((c+s*r*d)/(1+s*r*b)) =
    m*(p*c)+(m*r)*(p*s*(a*c+(d-b*c))) +
      s^2 * (m*(p*(a-b)*(d-b*c))/(1+s*r*b)) := by
  rw [← mul_div_assoc,← mul_div_assoc]
  symm
  rw [eq_div_iff hne,add_mul,div_mul_cancel₀ _ hne]
  symm
  have w : m*p*(1+s*r*a)*(c+s*r*d) =
      (m*(p*c)+(m*r)*(p*s*(a*c+(d-b*c))))*(1+s*r*b) + s^2*(m*(p*(a-b)*(d-b*c))) := by
    linarith only [congrArg (fun u => u*(m*p*s^2*(a-b)*(d-b*c))) hs]
  exact w

variable (D : Device G L V) (hm : m ∉ L) (hp : G m ⊆ L)
    {f : (ι → V) → ℝ} (hf : Reads (G m) f) (hb : ∀ w, |f w| ≤ 2)
    {g : (ι → V) → ℝ} (hg : Reads L g)
    (hn : m ∉ B) (ht : m ≠ t) (x : ι → V)

noncomputable def coefficient (D : Device G L V) (B : Finset ι) (t : ι)
    (f g : (ι → V) → ℝ) (_x : ι → V) (z : ι → V) (u : V) (s : ℝ) :=
  D.mass u * (marg D.law.joint B z * gap D.law B t f z *
    cv D.law (B ∪ {t}) f g z) / (1+scaling s * D.read u * mean D.law (B ∪ {t}) f z)

include hg hn ht in
theorem expansion (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 2) :
    test (tune D hm hp hf hb s hs he).law (insert m B) t g x =
    test D.law B t g x + scaling s ^ 2 *
      (∑ z ∈ off B x, ∑ u, coefficient D B t f g x z u s) := by
  have nz : m ∉ B ∪ {t} := by simp [hn,ht]
  rw [test,test,sum_off_insert hn,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  let p := marg D.law.joint B z
  let a := mean D.law B f z
  let c := mean D.law (B ∪ {t}) g z
  let b := mean D.law (B ∪ {t}) f z
  let d := mean D.law (B ∪ {t}) (fun w => f w*g w) z
  let r := scaling s
  let l (u : V) := D.mass u*(p*c)+D.mass u*D.read u*(p*r*(a*c+(d-b*c)))
  have sl : (∑ u, l u) = p*c := by
    simp only [l,sum_add_distrib,← sum_mul,D.total,D.balance,one_mul,zero_mul,add_zero]
  change _ = p*c + _
  rw [← sl,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [insert_union,mean,tunedMoment D hm hp hf hb s hs he nz z u g hg,
    tunedMass D hm hp hf hb s hs he nz,tunedMass D hm hp hf hb s hs he hn,
    mul_div_mul_left _ _ (mul_ne_zero (D.positive _).ne' (massPos _ _ _))]
  exact splitScalar _ p _ a b c d r (D.sq u) (massPos _ _ _)
    (denomNe D hm hp hf hb s hs he nz z u)

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}
open Lines Relay
def Fixed (G : Graph ι) (L B : Finset ι) (m t y : ι) :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Device G L V)
    (hm : m ∉ L) (hp : G m ⊆ L) (f : (ι → V) → ℝ) (hf : Reads (G m) f)
    (hb : ∀ w, |f w| ≤ 2) (g : V → ℝ) (_hg : Good g) (x : ι → V) (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 2),
    test (tune D hm hp hf hb s hs he).law (insert m B) t (fun w => g (w y)) x =
    test D.law B t (fun w => g (w y)) x
variable (D : Device G L V) (hm : m ∉ L) (hp : G m ⊆ L)
    {f : (ι → V) → ℝ} (hf : Reads (G m) f) (hb : ∀ w, |f w| ≤ 2)
    {g : (ι → V) → ℝ} (hg : Reads L g)
    (hn : m ∉ B) (ht : m ≠ t) (x : ι → V)

include hm hp hf hb hn ht hg in
theorem response
    (h : ∀ (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 2),
      test (tune D hm hp hf hb s hs he).law (insert m B) t g x = test D.law B t g x) :
    ∑ z ∈ off B x, marg D.law.joint B z * gap D.law B t f z * cv D.law (B ∪ {t}) f g z = 0 := by
  let a (s) := ∑ z ∈ off B x, ∑ u, coefficient D B t f g x z u s
  have ps : Poly scaling := by
    rw [show scaling = fun s => 1/4+s*(-1/8) by funext; unfold scaling; ring]
    exact affine _ _
  have pa : Regular a := by
    refine sumRegular _ (fun z s => ∑ u, coefficient D B t f g x z u s) (fun z _ =>
      sumRegular _ _ (fun u _ => ?_))
    refine ratio (const _) ((const 1).add ((ps.mul (const _)).mul (const _))) ?_
    intro s hs
    exact denomNe D hm hp hf hb s (by rcases hs with h|h; exact h.1; linarith)
      (by rcases hs with h|h; linarith [h.2]; linarith) (by simp [hn,ht]) z u
  have e : a 2 = 0 := by
    apply pa.atTwo (const 0)
    intro s hs h1
    have he : s ≤ 2 := by linarith
    have eq := h s hs he
    rw [expansion D hm hp hf hb hg hn ht x s hs he,add_eq_left] at eq
    exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (by unfold scaling; linarith))
  simpa only [a,coefficient,show scaling 2 = 0 by unfold scaling; norm_num,zero_mul,
    add_zero,div_one,← sum_mul,D.total,one_mul] using e

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

theorem doSum (M : LawOn G V) (ht : m ≠ t)
    (h : ∀ i w u, M.cpt i (Function.update w m u) = M.cpt i w)
    (w x : ι → V) :
    ∑ u, M.doJoint {t} x (Function.update w m u) =
    if w t = x t then ∏ i ∈ (univ \ {t}).erase m, M.cpt i w (w i) else 0 := by
  simp only [Model.doJoint,mem_singleton,forall_eq,Function.update_of_ne (Ne.symm ht)]
  split
  · rename_i hw
    have e (u : V) : ∏ i ∈ univ \ {t}, M.cpt i (Function.update w m u) (Function.update w m u i) =
        M.cpt m w u * ∏ i ∈ (univ \ {t}).erase m, M.cpt i w (w i) := by
      rw [← mul_prod_erase _ _ (show m ∈ univ \ {t} by simp [ht]),h,Function.update_self]
      exact congrArg _ (prod_congr rfl fun i hi => by rw [h,Function.update_of_ne (ne_of_mem_erase hi)])
    simp only [e,← sum_mul,M.norm m w,one_mul]
  · simp

theorem tipEff (M N : LawOn G V) (ht : m ≠ t) (hy : y ≠ m)
    (h : ∀ i w u, M.cpt i (Function.update w m u) = M.cpt i w)
    (k : ∀ i w u, N.cpt i (Function.update w m u) = N.cpt i w)
    (e : ∀ i, i ≠ m → M.cpt i = N.cpt i) (x : ι → V) :
    M.effect t y x = N.effect t y x := by
  have eq (R : LawOn G V) : R.effect t y x =
      ∑ w ∈ off (({y} : Finset ι)ᶜ.erase m) x, ∑ u, R.doJoint {t} x (Function.update w m u) := by
    rw [← sum_off_insert (notMem_erase _ _),insert_erase (by simp [Ne.symm hy])]
    simp [Model.effect,marg,off]
  rw [eq M,eq N]
  refine sum_congr rfl fun w _ => ?_
  rw [doSum M ht h,doSum N ht k]
  split
  · exact prod_congr rfl fun i hi => by rw [e i (ne_of_mem_erase hi)]
  · rfl

theorem sameTip (h : Adjust G (insert m B) t y) (hy : y ∉ insert m B)
    (hyt : y ≠ t) (hn : m ∉ B) (ht : m ≠ t) (hyl : y ∈ L) : Fixed G L B m t y := by
  intro V _ _ D hm hp f hf hb g _ x s hs he
  let R (r) (hr : 0 ≤ r) (hu : r ≤ 2) := tune D hm hp hf hb r hr hu
  have e (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 2) := adjScore h hy hyt (R r hr hu).law g x
  have e0 := e 2 (by norm_num) le_rfl
  have eq : ∀ w, (R s hs he).law.effect t y w =
      (R 2 (by norm_num) le_rfl).law.effect t y w := by
    have a (r hr hu i w u) : (R r hr hu).law.cpt i (Function.update w m u) = (R r hr hu).law.cpt i w := by
      have eg (j) (hj : j ∈ L) : Function.update w m u j = w j :=
        Function.update_of_ne (show j ≠ m by rintro rfl; contradiction) _ _
      funext v
      simp only [R,tune,modify,D.only i _ _ eg,hf.mono hp _ _ eg]
    intro w
    exact tipEff _ _ ht (fun e => hy (mem_insert.mpr (.inl e))) (a _ _ _) (a _ _ _)
      (fun i hi => by simp [R,tune,modify,hi]) w
  have e1 := e s hs he
  simp only [eq] at e1
  have ez := expansion D hm hp hf hb (readLocal hyl g) hn ht x 2 (by norm_num) le_rfl
  rw [show scaling 2 = 0 by unfold scaling; norm_num,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] at ez
  exact (e1.trans e0.symm).trans ez

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

theorem dualMoment (D : Device G L V) (E : Device G L W) (Z : Finset ι) (x : ι → V × W)
    (f : (ι → V) → ℝ) (g : (ι → W) → ℝ) :
    moment (dual D E).law Z x (fun w => f (fun i => (w i).1)*g (fun i => (w i).2)) =
      moment D.law Z (fun i => (x i).1) f * moment E.law Z (fun i => (x i).2) g :=
  tensorM _ _ _ _ _

theorem dualMass (D : Device G L V) (E : Device G L W) (Z : Finset ι) (x : ι → V × W) :
    marg (dual D E).law.joint Z x = marg D.law.joint Z (fun i => (x i).1) *
      marg E.law.joint Z (fun i => (x i).2) := by
  simpa only [mul_one,oneMoment] using dualMoment D E Z x (fun _ => 1) (fun _ => 1)

theorem dualMean (D : Device G L V) (E : Device G L W) (Z : Finset ι) (x : ι → V × W)
    (f : (ι → V) → ℝ) (g : (ι → W) → ℝ) :
    mean (dual D E).law Z (fun w => f (fun i => (w i).1)*g (fun i => (w i).2)) x =
      mean D.law Z f (fun i => (x i).1) * mean E.law Z g (fun i => (x i).2) := by
  rw [mean,mean,mean,dualMoment,dualMass,div_mul_div_comm]

theorem meanOne (M : LawOn G V) (Z : Finset ι) (x : ι → V) :
    mean M Z (fun _ => 1) x = 1 := by rw [mean,oneMoment,div_self (massPos _ _ _)]

theorem dualGap (D : Device G L V) (E : Device G L W) (B : Finset ι) (t : ι) (x : ι → V × W)
    (f : (ι → V) → ℝ) :
    gap (dual D E).law B t (fun w => f (fun i => (w i).1)) x =
      gap D.law B t f (fun i => (x i).1) := by
  have e (Z) := dualMean D E Z x f (fun _ => 1)
  simp only [mul_one,meanOne] at e
  rw [gap,e,e]; rfl

theorem cvLeft (D : Device G L V) (E : Device G L W) (Z : Finset ι) (x : ι → V × W)
    (f : (ι → V) → ℝ) (g : (ι → W) → ℝ) :
    cv (dual D E).law Z (fun w => f (fun i => (w i).1)) (fun w => g (fun i => (w i).2)) x = 0 := by
  have a := dualMean D E Z x f (fun _ => 1)
  have b := dualMean D E Z x (fun _ => 1) g
  simp only [mul_one,one_mul,meanOne] at a b
  rw [cv,dualMean D E Z x f g,a,b,sub_self]

theorem cvRight (D : Device G L V) (E : Device G L W) (Z : Finset ι) (x : ι → V × W)
    (f g : (ι → W) → ℝ) :
    cv (dual D E).law Z (fun w => f (fun i => (w i).2)) (fun w => g (fun i => (w i).2)) x =
    cv E.law Z f g (fun i => (x i).2) := by
  have e (k : (ι → W) → ℝ) := dualMean D E Z x (fun _ => 1) k
  simp only [one_mul,meanOne] at e
  rw [cv,cv,e (fun w => f w*g w),e f,e g]

theorem meanAdd (M : LawOn G V) (Z : Finset ι) (x : ι → V) (f g : (ι → V) → ℝ) :
    mean M Z (fun w => f w + g w) x = mean M Z f x + mean M Z g x := by
  simp only [mean,moment,marg,mul_add,sum_add_distrib,add_div]

theorem pullSum (B : Finset ι) (x : ι → V) (y : ι → W)
    (f : (ι → V) → ℝ) (g : (ι → W) → ℝ) :
    ∑ z ∈ off B (join (x,y)), f (fun i => (z i).1)*g (fun i => (z i).2) =
      (∑ z ∈ off B x, f z) * ∑ w ∈ off B y, g w := by
  rw [sum_mul]
  simp only [mul_sum]
  rw [← sum_product' (f := fun z w => f z * g w)]
  symm
  refine sum_nbij' (unzip ι V W) (unzip ι V W).symm ?_ ?_ (fun _ _ => Equiv.symm_apply_apply _ _)
    (fun _ _ => Equiv.apply_symm_apply _ _) (fun _ _ => rfl)
  · intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_univ _,fun i hi => Prod.ext ((mem_filter.mp a).2 i hi)
       ((mem_filter.mp b).2 i hi)⟩
  · intro z hz
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun i hi => congrArg Prod.fst ((mem_filter.mp hz).2 i hi)⟩,
      mem_filter.mpr ⟨mem_univ _,fun i hi => congrArg Prod.snd ((mem_filter.mp hz).2 i hi)⟩⟩

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

def Null (G : Graph ι) (L B : Finset ι) (t y : ι) :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Device G L V)
    (f : V → ℝ), Good f → ∀ x : ι → V,
    ∑ z ∈ off B x, marg D.law.joint B z * gap D.law B t (fun w => f (w y)) z = 0

theorem polar (h : Fixed G L B m t y) (hm : m ∉ L) (hp : G m ⊆ L)
    (hn : m ∉ B) (ht : m ≠ t) (hy : y ∈ L)
    (D : Device G L V) (g : V → ℝ) (hg : Good g) (x : ι → V)
    (f k : (ι → V) → ℝ) (hf : Reads (G m) f) (hk : Reads (G m) k)
    (bf : ∀ z, |f z| ≤ 1) (bk : ∀ z, |k z| ≤ 1)
    (e : ∀ z, cv D.law (B ∪ {t}) f (fun w => g (w y)) z = 0) :
    ∑ z ∈ off B x, marg D.law.joint B z * gap D.law B t f z *
      cv D.law (B ∪ {t}) k (fun w => g (w y)) z = 0 := by
  let a (w) := f w + k w
  have ha : Reads (G m) a := fun z w u => by simp [a,hf z w u,hk z w u]
  have ba (w) : |a w| ≤ 2 := by unfold a; exact (abs_add_le _ _).trans (by linarith [bf w,bk w])
  have c (u) (r : Reads (G m) u) (b : ∀ z, |u z| ≤ 2) :=
    response D hm hp r b (readLocal hy g) hn ht x (h V D hm hp _ r b g hg x)
  have u := c a ha ba
  have v := c k hk (fun z => by linarith [bk z])
  rw [← u]; conv_rhs => rw [show _ = _ - (0 : ℝ) from (sub_zero (∑ z ∈ off B x, marg D.law.joint B z * gap D.law B t a z * cv D.law (B ∪ {t}) a (fun w => g (w y)) z)).symm,← v,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  have he := e z
  unfold cv at he
  simp only [a,gap,cv,add_mul,meanAdd]
  rw [sub_eq_zero.mp he]
  ring

theorem fixedNull (h : Fixed G L B m t y) (hm : m ∉ L) (hp : G m ⊆ L)
    (hn : m ∉ B) (ht : m ≠ t) (hy : y ∈ L) (hp' : p ∈ G m) (hq : q ∈ G m)
    (w : Link G L (B ∪ {t}) q y) : Null G L B t p := by
  intro V _ _ D f hf x
  obtain ⟨W,F,E,⟨u⟩,K,k,g,hk,hg,r⟩ := w
  let l (z : ι → V) := f (z p)
  let a (z : ι → W) := k (z q)
  let b (z : ι → W) := g (z y)
  let P (z : ι → V) := marg D.law.joint B z * gap D.law B t l z
  let Q (z : ι → W) := marg K.law.joint B z * cv K.law (B ∪ {t}) a b z
  let x' : ι → W := fun _ => u
  have ne : 0 < ∑ z ∈ off B x', Q z :=
    sum_pos (fun z _ => mul_pos (pos _ _ _) (cvPos K.law (r z)))
      ⟨x',mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩⟩
  have e := polar h hm hp hn ht hy (dual D K) (fun u => g u.2) (fun x => hg _) (join (x,x'))
    (fun w => l (fun i => (w i).1)) (fun w => a (fun i => (w i).2))
    (fun z w e => by simp [l,e _ hp']) (fun z w e => by simp [a,e _ hq])
    (fun z => hf _) (fun z => hk _) (fun z => cvLeft D K _ z l b)
  apply (mul_eq_zero.mp (show (∑ z ∈ off B x, P z) * (∑ z ∈ off B x', Q z) = 0 from ?_)).resolve_right ne.ne'
  rw [← pullSum,← e]
  refine sum_congr rfl fun z _ => ?_
  rw [dualMass,dualGap D K B t z l,cvRight D K _ z a b]
  unfold P Q
  ring

theorem nullTest (h : Null G L B t y) (D : Device G L V) (f : V → ℝ) (hf : Good f)
    (x : ι → V) :
    test D.law B t (fun w => f (w y)) x = moment D.law ∅ x (fun w => f (w y)) := by
  have e := h V D f hf x
  simp only [gap,mul_sub,sum_sub_distrib,sub_eq_zero] at e
  rw [test,← e]
  have u := sumMargSet (fun w => D.law.joint w * f (w y)) (A := ∅) (B := B) (by simp) x
  rw [union_empty] at u
  rw [moment,← u]
  refine sum_congr rfl fun z _ => ?_
  exact mul_div_cancel₀ _ (massPos D.law B z)

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

theorem Null.untune (h : Null G (insert m L) (insert m B) t y) (hm : m ∉ L)
    (hp : G m ⊆ L) (_hn : m ∉ B) (_ht : m ≠ t) (hy : y ∈ L)
    (D : Device G L V) (f) (hf : Reads (G m) f) (hb : ∀ w, |f w| ≤ 2)
    (g) (hg : Good g) (x : ι → V) (s hs he) :
    test (tune D hm hp hf hb s hs he).law (insert m B) t (fun w => g (w y)) x =
    moment D.law ∅ x (fun w => g (w y)) := by
  rw [nullTest h _ g hg]
  exact (freeSimple D hm hp _ (scaleRead hf s) (scaleBound hb s hs he) (notMem_empty _)
    _ (readLocal hy g) x).1

theorem Null.shrink (h : Null G (insert m L) (insert m B) t y) (hm : m ∉ L)
    (hp : G m ⊆ L) (hn : m ∉ B) (ht : m ≠ t) (hy : y ∈ L) :
    Null G L B t y ∧ Fixed G L B m t y := by
  have id (V : Type) [Fintype V] [DecidableEq V] (D : Device G L V) (g) (hg : Good g) (x : ι → V) :
      test D.law B t (fun w => g (w y)) x = moment D.law ∅ x (fun w => g (w y)) := by
    have er : Reads (G m) (fun _ : ι → V => 0) := fun _ _ _ => rfl
    have eb (w : ι → V) : |(0 : ℝ)| ≤ 2 := by norm_num
    have u := h.untune hm hp hn ht hy D _ er eb g hg x 2 (by norm_num) le_rfl
    rw [expansion D hm hp er eb (readLocal hy g) hn ht x,show scaling 2 = 0 by unfold scaling; norm_num,
      zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] at u
    exact u
  constructor
  · intro V _ _ D g hg x
    simp only [gap,mul_sub,sum_sub_distrib,sub_eq_zero]
    rw [← test,id V D g hg]
    have u := sumMargSet (fun w => D.law.joint w * g (w y)) (A := ∅) (B := B) (by simp) x
    rw [union_empty] at u
    rw [moment,← u]
    exact sum_congr rfl fun z _ => mul_div_cancel₀ _ (massPos D.law B z)
  · intro V _ _ D hm hp f hf hb g hg x s hs he
    rw [id V D g hg]
    exact h.untune hm hp hn ht hy D f hf hb g hg x s hs he

theorem noLinkEmpty (h : Null G L ∅ t y) : ¬ Link G L ∅ t y := by
  rintro ⟨V,F,E,⟨a⟩,D,f,g,hf,hg,u⟩
  let x : ι → V := fun _ => a
  let k (w : ι → V) := g (w y)
  let M := D.law
  let P (w) := M.joint w * k w
  have h1 (b : V) := nullTest h D g hg (Function.update x t b)
  have e (b : V) : marg P {t} (Function.update x t b) * marg M.joint ∅ x =
      moment M ∅ x k * marg M.joint {t} (Function.update x t b) := by
    have c := h1 b
    rw [test,off_empty,sum_singleton,empty_union,mean,← mul_div_assoc,div_eq_iff (massPos _ _ _)] at c
    unfold moment at c
    simp only [marg_empty] at c
    rw [mul_comm,marg_empty,show moment M ∅ x k = _ from marg_empty _ _]
    exact c
  have o := sumScore M.joint ∅ (notMem_empty t) f x
  have w := sumScore P ∅ (notMem_empty t) f x
  have h0 : moment M ∅ x (fun z => f (z t)*g (z y)) =
      marg (fun z => P z * f (z t)) ∅ x := by
    refine sum_congr rfl fun z _ => ?_
    dsimp [P,k]; ring
  have z := u x
  change 0 < delta M ∅ t y f g x at z
  rw [delta,oneMoment,h0,← w,moment,← o,sum_mul,sum_mul,sub_pos] at z
  apply z.not_ge
  apply le_of_eq
  refine sum_congr rfl fun b _ => ?_
  rw [mul_right_comm,LawfulSingleton.insert_empty_eq, e b]
  change _ = _ * moment M ∅ x k
  ring

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

theorem collect (hg : Acyclic G) (hs : ∀ i ∈ X, DSep G {i} {y} Z) : DSep G X {y} Z := by
  apply complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hj
  have h := SetTools.markov hg M (hs i hi) (nil _)
  rw [cond,cond,div_eq_div_iff (massPos _ _ _) (massPos _ _ _),singleton_union,
    singleton_union,singleton_union] at h
  exact sub_eq_zero.mpr h

theorem shut (hg : Acyclic G) (h : DSep G {t} {y} B)
    (hn : m ∉ B) (ht : m ≠ t) (hy : y ≠ m)
    (hs : ∀ i ∈ ancestors G ({t} ∪ {y} ∪ insert m B), m ∉ G i)
    (hc : ∀ p ∈ G m, DSep G {p} {y} B) : DSep G {t} {y} (insert m B) := by
  let U := ancestors G ({t} ∪ {y} ∪ insert m B)
  have tip : Tip G U m := ⟨ancSelf _ _ (by simp),fun _ hi => paClosed G _ hi,hs⟩
  obtain ⟨_,e⟩ := ancShrink rfl tip
  have q : DSep G ({t} ∪ G m) {y} B := collect hg fun i hi => by
    rcases mem_union.mp hi with hi|hi
    · rwa [mem_singleton.mp hi]
    · exact hc i hi
  have u : Painting G U {t} {y} (insert m B) := by
    apply grow tip (.inr (mem_insert_self _ _))
    rw [e,erase_eq_of_notMem (show m ∉ ({t} : Finset ι) by simp [ht]),
        erase_eq_of_notMem (show m ∉ ({y} : Finset ι) by simp [Ne.symm hy]),erase_insert hn]
    rw [show ({t} ∪ {y} ∪ insert m B).erase m ∪ G m =
        ({t} ∪ G m) ∪ {y} ∪ B by
          ext i
          by_cases he : i = m
          · simp [he,ht,Ne.symm hy,hn]
          · simp [he]; tauto]
    exact ofSep q
  exact paintSep u Subset.rfl

theorem inside (hc : ∀ i ∈ L, G i ⊆ L) (hu : X ⊆ L) : ancestors G X ⊆ L := by
  intro i hi
  obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hi
  suffices ∀ {k}, Reaches G i k → k ∈ L → i ∈ L from this p (hu hj)
  intro k e
  induction e with
  | refl => exact id
  | tail _ q ih => exact fun hk => ih (hc _ hk q)

theorem useFixed (hg : Acyclic G) (hc : ∀ i ∈ L, G i ⊆ L)
    (hyl : y ∈ L) (htl : t ∈ L) (hbl : B ⊆ L)
    (hm : m ∉ L) (hp : G m ⊆ L) (f : Fixed G L B m t y) :
    (∀ p ∈ G m, Null G L B t p) ∨ (∀ q ∈ G m, DSep G {q} {y} (B ∪ {t})) := by
  by_cases h : ∀ q ∈ G m, DSep G {q} {y} (B ∪ {t})
  · exact .inr h
  push Not at h
  obtain ⟨q,hq,w⟩ := h
  have u := linkExtend (inside hc (union_subset
    (union_subset (singleton_subset_iff.mpr (hp hq)) (singleton_subset_iff.mpr hyl))
    (union_subset hbl (singleton_subset_iff.mpr htl)))) (singleton hg w)
  exact .inl fun p h' => fixedNull f hm hp (fun e => hm (hbl e))
    (fun e => hm (e.symm ▸ htl)) hyl h' hq u

theorem nullSepSink (hg : Acyclic G) (hc : ∀ i ∈ L, G i ⊆ L)
    (hyl : y ∈ L) (htl : t ∈ L) (hbl : B ⊆ L)
    (ho : ∀ m ∈ B, ∀ i ∈ L, m ∉ G i)
    (ht : t ∉ B) (h : Null G L B t y) : DSep G {t} {y} B := by
  induction B using Finset.induction_on generalizing y L with
  | empty =>
    by_contra e
    exact noLinkEmpty h (linkExtend (inside hc (by simp [insert_subset_iff,htl,hyl])) (singleton hg e))
  | @insert m B hm ih =>
    by_cases hy : y ∈ insert m B
    · exact paintSep (L := univ)
        ⟨fun _ => True,fun _ _ _ => trivial,fun i hi he =>
          (he ((mem_singleton.mp hi).symm ▸ hy)).elim,fun _ _ _ _ _ _ _ _ => Iff.rfl⟩ (subset_univ _)
    have mt : m ≠ t := fun e => ht (mem_insert.mpr (.inl e.symm))
    have my : m ≠ y := fun e => hy (mem_insert.mpr (.inl e.symm))
    have ml := hbl (mem_insert_self _ _)
    have htl' := mem_erase.mpr ⟨Ne.symm mt,htl⟩
    have hyl' := mem_erase.mpr ⟨Ne.symm my,hyl⟩
    have hbl' : B ⊆ L.erase m := fun i hi =>
      mem_erase.mpr ⟨by rintro rfl; contradiction,hbl (mem_insert_of_mem hi)⟩
    have ho' := ho m (mem_insert_self _ _)
    have incl (i) (hi : i ∈ L) : G i ⊆ L.erase m := fun j hj =>
      mem_erase.mpr ⟨by rintro rfl; exact ho' i hi hj,hc i hi hj⟩
    have hc' (i) (hi : i ∈ L.erase m) := incl _ (mem_of_mem_erase hi)
    have sn : ∀ p ∈ B, ∀ i ∈ L.erase m, p ∉ G i :=
      fun p h i hi => ho p (mem_insert_of_mem h) _ (mem_of_mem_erase hi)
    have nt : t ∉ B := fun e => ht (mem_insert_of_mem e)
    have h' : Null G (insert m (L.erase m)) (insert m B) t y := by rwa [insert_erase ml]
    obtain ⟨nh,nf⟩ := h'.shrink (notMem_erase m L) (incl _ ml) hm mt hyl'
    have old := ih hc' hyl' htl' hbl' sn nt nh
    rcases useFixed hg hc' hyl' htl' hbl' (notMem_erase m L) (incl _ ml) nf with e|e
    · have new := shut hg old.symm hm my (Ne.symm mt) (fun i hi => ho' i
        (inside hc (union_subset (by simp [insert_subset_iff,htl,hyl]) hbl) hi))
        (fun p hp => (ih hc' (incl m ml hp) htl' hbl' sn nt (e p hp)).symm)
      exact new.symm
    apply shut hg old hm mt (Ne.symm my)
      (fun i hi => ho' _ (inside hc (union_subset (by simp [insert_subset_iff,htl,hyl]) hbl) hi))
    intro p hp
    by_cases pt : p = t
    · rwa [pt]
    have ne : y ≠ t := by
      rintro rfl
      exact (noSelf (i := y) nt (fair G) (by
        have q := SetTools.markov hg (fair G) old (nil _)
        rw [cond,cond,div_eq_div_iff (massPos _ _ _) (massPos _ _ _),singleton_union,
          singleton_union] at q
        exact sub_eq_zero.mpr q)).elim
    apply DSep.symm
    apply sepContract hg ne (by simp [Ne.symm pt]) nt _ (.inl old.symm)
    rw [← singleton_union,union_comm]
    exact (e _ hp).symm

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

theorem uncutSet {U : Finset ι} (h : U ⊆ Z) (e : DSep (under G U) X Y Z) :
    DSep G X Y Z := by
  induction U using Finset.induction_on generalizing G with
  | empty => rwa [under_empty] at e
  | @insert i U hi ih =>
    have eq : under G (insert i U) = under (under G {i}) U := by
      funext k; ext j; simp [under]; tauto
    rw [eq] at e
    exact uncutCond (h (mem_insert_self _ _)) (ih ((subset_insert i U).trans h) e)

theorem nullSep (hg : Acyclic G) (hc : ∀ i ∈ L, G i ⊆ L)
    (hyl : y ∈ L) (htl : t ∈ L) (hbl : B ⊆ L)
    (ht : t ∉ B) (h : Null G L B t y) : DSep G {t} {y} B := by
  have hs : (under G B).Sub G := fun _ _ e => (mem_sdiff.mp e).1
  apply uncutSet (Subset.rfl : B ⊆ B)
  refine nullSepSink (by obtain ⟨r,hr⟩ := hg; exact ⟨r,fun i j hj => hr i j (hs i hj)⟩) (fun i hi j hj => hc i hi (hs i hj))
    hyl htl hbl (fun i hi j _ e => (mem_sdiff.mp e).2 hi) ht ?_
  intro V _ _ D f hf x
  let K : Device G L V :=
    ⟨D.law.lift hs,D.mass,D.read,D.sq,D.positive,D.total,D.balance,D.blank,D.only⟩
  exact h V K f hf x

theorem leaves (hg : Acyclic G) (hn : m ∉ Z) (hy : y ≠ m)
    (ho : ∀ i ∈ ancestors G ({m} ∪ {y} ∪ Z), m ∉ G i)
    (h : ∀ q ∈ G m, DSep G {q} {y} Z) : DSep G {m} {y} Z := by
  let U := ancestors G ({m} ∪ {y} ∪ Z)
  have tip : Tip G U m := ⟨ancSelf _ _ (by simp),fun _ hi => paClosed G _ hi,ho⟩
  obtain ⟨_,e⟩ := ancShrink rfl tip
  apply paintSep (L := U) _ Subset.rfl
  apply grow tip (.inl (by simp [Ne.symm hy]))
  rw [erase_singleton,empty_union,erase_eq_of_notMem (show m ∉ ({y} : Finset ι)
    by simp [Ne.symm hy]),erase_eq_of_notMem hn,e]
  rw [show ({m} ∪ {y} ∪ Z).erase m ∪ G m = G m ∪ {y} ∪ Z by
    ext i; by_cases hi : i = m
    · simp [hi,Ne.symm hy,hn]
    · simp [hi]; tauto]
  exact ofSep (collect hg h)

/-- In an adjustment formula a terminal covariate must be removable on
at least one side. -/
theorem adjustLeaf (hg : Acyclic G) (h : Adjust G (insert m B) t y)
    (hy : y ∉ insert m B) (hyt : y ≠ t)
    (hn : m ∉ B) (ht : m ≠ t) (hnt : t ∉ B)
    (ho : ∀ i ∈ ancestors G ({m} ∪ {y} ∪ (B ∪ {t})), m ∉ G i) :
    DSep G {t} {m} B ∨ DSep G {m} {y} (B ∪ {t}) := by
  let U := ancestors G ({m} ∪ {y} ∪ (B ∪ {t}))
  have u : {m} ∪ {y} ∪ (B ∪ {t}) ⊆ U := ancSelf G _
  have inc (i) (hi : i ∈ U) : G i ⊆ U.erase m := fun j hj =>
    mem_erase.mpr ⟨by rintro rfl; exact ho i hi hj,paClosed G _ hi hj⟩
  have hp := inc m (u (by simp))
  have hc (i) (hi : i ∈ U.erase m) : G i ⊆ U.erase m := inc _ (mem_of_mem_erase hi)
  have yl : y ∈ U.erase m :=
    mem_erase.mpr ⟨fun e => hy (mem_insert.mpr (.inl e)),u (by simp)⟩
  have tl : t ∈ U.erase m := mem_erase.mpr ⟨Ne.symm ht,u (by simp)⟩
  have bl : B ⊆ U.erase m := fun i hi =>
    mem_erase.mpr ⟨by rintro rfl; contradiction,u (by simp [hi])⟩
  have nf := sameTip h hy hyt hn ht yl
  rcases useFixed hg hc yl tl bl (notMem_erase _ _) hp nf with e|e
  · left
    apply DSep.symm
    refine leaves hg hn (Ne.symm ht) (fun i hi => ho i ?_) (fun p hp' =>
      (nullSep hg hc (hp hp') tl bl hnt (e p hp')).symm)
    apply ancMon _ hi
    exact union_subset (union_subset (singleton_subset_iff.mpr (u (by simp)))
      (singleton_subset_iff.mpr (mem_of_mem_erase tl))) (bl.trans (erase_subset _ _))
  · exact .inr (leaves hg (by simp [hn,ht]) (ne_of_mem_erase yl) ho e)

end Signed

end Adjustment
namespace Relay

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {A B : Finset ι} {t v y : ι}

variable {U : ι → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]

def changeSpace (e : ∀ i, V i ≃ U i) : (∀ i, V i) ≃ (∀ i, U i) where
  toFun x i := e i (x i)
  invFun z i := (e i).symm (z i)
  left_inv := by intro x; funext i; simp
  right_inv := by intro x; funext i; simp

def convertModel (M : Model G V) (e : ∀ i, V i ≃ U i) : Model G U where
  cpt i z u := M.cpt i ((changeSpace e).symm z) ((e i).symm u)
  local_ i z w h := by
    funext a
    rw [M.local_ i ((changeSpace e).symm z) ((changeSpace e).symm w)
      (fun j hj => congrArg (e j).symm (h j hj))]
  pos i z u := M.pos _ _ _
  norm i z := ((e i).symm.sum_comp (M.cpt i ((changeSpace e).symm z))).trans (M.norm _ _)

theorem changeValid (e : ∀ i, V i ≃ U i) (hv : SetFormula.Valid G U (.sum A (.mul (.prob A ∅) (.prob {y} (A ∪ {t})))) t y) :
    SetFormula.Valid G V (.sum A (.mul (.prob A ∅) (.prob {y} (A ∪ {t})))) t y := by
  intro M x
  let N := convertModel M e
  let E := changeSpace e
  have eq (z w : ∀ i, V i) (i) : E z i = E w i ↔ z i = w i := (e i).injective.eq_iff
  have ct (z : ∀ i, V i) (i) : N.cpt i (E z) (E z i) = M.cpt i z (z i) := by
    change M.cpt i (E.symm (E z)) ((e i).symm (e i (z i))) = _
    simp
  have mg (P : (∀ i, V i) → ℝ) (Q : (∀ i, U i) → ℝ) (h : ∀ z, Q (E z) = P z)
      (S : Finset ι) (w) : marg P S w = marg Q S (E w) := by
    rw [marg,marg,sum_filter,sum_filter,← E.sum_comp]
    exact sum_congr rfl fun z _ => by simp only [eq,h]
  have pc (S W : Finset ι) (w) : cond M.joint S W w = cond N.joint S W (E w) := by
    have hm := mg M.joint N.joint (fun z => prod_congr rfl fun i _ => ct z i)
    rw [cond,cond,hm,hm]
  have ef : M.effect t y x = N.effect t y (E x) := by
    apply mg
    intro z
    simp only [Model.doJoint,eq,ct]
  rw [ef,← hv N]
  simp only [SetFormula.eval, sum_filter]
  rw [← E.sum_comp]
  exact sum_congr rfl fun z _ => by simp only [eq,pc]

end Relay

open Adjustment Adjustment.Signed

-- Interpolate the treatment table to a point mass at a second treatment
-- value. On the original treatment slice both outer conditionals stay
-- fixed. In the inner sum only the second value survives at the endpoint.

section
open Lines Adjustment.Relay
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {A B : Finset ι} {t y : ι}

noncomputable def score (P : (∀ i, V i) → ℝ) (t y : ι) (A B : Finset ι)
    (x : ∀ i, V i) :=
  ∑ z ∈ off (A ∪ B) x, cond P A {t} z * (cond P {y} (B ∪ {t}) z *
    ∑ v, cond P B {t} (Function.update z t v) * cond P {t} A (Function.update z t v))

theorem eval_score {n : ℕ} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (hr : Binding R t y) (P : (∀ i, V i) → ℝ) (x : ∀ i, V i) :
    (F.bindSets R).eval P x = score P t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, hr.treatment, hr.outcome,
    score, union_comm {t} (R 3)]
  refine sum_congr rfl fun z _ => ?_
  congr 2
  exact (sum_off_insert (notMem_empty t) z
    (fun w => cond P (R 3) {t} w * cond P {t} (R 2) w)).trans
      (by rw [off_empty,sum_singleton])

theorem flatten (M : Model G V) (ta : t ∉ A) (ya : y ∉ A) (ab : Disjoint A B)
    (x : ∀ i, V i) (k : (∀ i, V i) → ℝ)
    (hk : ∀ z w, (∀ i ∈ B, w i = z i) → k w = k z) :
    (∑ z ∈ off (A ∪ B) x, cond M.joint A {t} z *
      (cond M.joint {y} (B ∪ {t}) z * k z)) =
    ∑ z ∈ off B x, k z * cond M.joint {y} (B ∪ {t}) z := by
  rw [union_comm A,splitSum ab.symm]
  refine sum_congr rfl fun z _ => ?_
  have ha : Disjoint A ({y} ∪ (B ∪ {t})) := by simp [ya,ab,ta]
  rw [← one_mul (k z * _), ← weights_one M (disjoint_singleton_right.mpr ta) z, sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [cond_congr M.joint {y} _ (fixed_off ha hw),hk z w (fixed_off ab hw),mul_comm (k z)]

theorem nonzeroDo (M : Model G V) {W : Finset ι} (x z : ∀ i, V i)
    (h : t ∈ W → z t = x t) : marg (M.doJoint {t} x) W z ≠ 0 := by
  let w := Function.update z t (x t)
  have e (i) (hi : i ∈ W) : z i = w i := by
    by_cases he : i = t
    · subst i; simp [w,h hi]
    · simp [w,he]
  rw [marg_congr _ _ e]
  exact (marg_pos (M.doJoint_nonneg _ _) _ (M.doJoint_pos _ (by simp [w]))).ne'

theorem rare (hg : Acyclic G) (M : Model G V) (ta : t ∉ A) (tb : t ∉ B) (ya : y ∉ A)
    (ab : Disjoint A B) (x w : ∀ i, V i) (ne : x t ≠ w t)
    (hv : ∀ N : Model G V, score N.joint t y A B x = N.effect t y x) :
    (∑ z ∈ off B x, marg (M.doJoint {t} w) B z *
      cond M.joint {y} (B ∪ {t}) z) = M.effect t y x := by
  let K := tilted M t w
  let P (s : ℝ) (u : ∀ i, V i) := blend s (M.joint u) (K.joint u)
  have law (s hs he) : (mixedTable M K t s hs he).joint = P s :=
    mixedLaw M K t s hs he (fun i hi => by simp [K,tilted,hi])
  have endp : P 2 = M.doJoint {t} w := by
    funext u; unfold P blend K; rw [tiltedLaw]; ring
  have polyM (Z) (z : ∀ i, V i) : Poly (fun s => marg (P s) Z z) := by
    simp only [P,margBlend]
    exact linear _ _
  have regC (U W) (z : ∀ i, V i) (h : t ∈ W → z t = w t) :
      Regular (fun s => cond (P s) U W z) := by
    refine ratio (polyM _ _) (polyM _ _) ?_
    rintro s (⟨hs,he⟩|rfl)
    · rw [← law _ hs he]; exact massPos _ _ _
    rw [endp]; exact nonzeroDo M _ _ h
  have keep (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1) (U W) (z : ∀ i, V i)
      (ht : t ∈ W) (hz : z t ≠ w t) : cond (P s) U W z = cond M.joint U W z := by
    have e (S) (h : t ∈ S) : marg (P s) S z = (1-s/2) * marg M.joint S z := by
      have ez : marg (M.doJoint {t} w) S z = 0 := by
        refine sum_eq_zero fun u hu => ?_
        have nu : u t ≠ w t := by rwa [(mem_filter.mp hu).2 _ h]
        simp [Model.doJoint,nu]
      unfold P K
      rw [margBlend,tiltedMarg,ez,blend]; ring
    rw [cond,cond,e _ (mem_union_right _ ht),e _ ht,mul_div_mul_left _ _ (by linarith : 1-s/2 ≠ 0)]
  let b (z : ∀ i, V i) (s : ℝ) :=
    if z t = w t then cond (P s) B {t} z else cond M.joint B {t} z
  let a (z : ∀ i, V i) (s : ℝ) :=
    ∑ v, b (Function.update z t v) s * cond (P s) {t} A (Function.update z t v)
  let f (s : ℝ) := ∑ z ∈ off (A ∪ B) x, cond M.joint A {t} z *
      (cond M.joint {y} (B ∪ {t}) z * a z s)
  have reg : Regular f := by
    apply sumRegular _ (fun z s => cond M.joint A {t} z *
      (cond M.joint {y} (B ∪ {t}) z * a z s))
    intro z _
    refine (polynomial (const _)).mul ((polynomial (const _)).mul ?_)
    apply sumRegular _ (fun v s => b (Function.update z t v) s *
      cond (P s) {t} A (Function.update z t v))
    intro v _
    refine Regular.mul ?_ (regC _ _ _ (fun h => (ta h).elim))
    unfold b
    split
    · exact regC _ _ _ (fun _ => by assumption)
    exact polynomial (const _)
  have iden : f 2 = M.effect t y x := by
    refine reg.atTwo (const _) ?_
    intro s hs he
    have h := hv (mixedTable M K t s hs he)
    rw [Model.effect,mixedDo,law] at h
    refine Eq.trans ?_ h
    unfold f score
    refine sum_congr rfl fun z hz => ?_
    have nz : z t ≠ w t := by rwa [(mem_filter.mp hz).2 _ (by simp [ta,tb])]
    rw [keep s hs he _ _ _ (mem_singleton_self t) nz,
      keep s hs he _ (B ∪ {t}) _ (by simp) nz]
    congr 2
    refine sum_congr rfl fun v _ => ?_
    unfold b; split
    · rfl
    · rw [keep s hs he B {t} _ (by simp) (by assumption)]
  have fin (z : ∀ i, V i) : a z 2 = marg (M.doJoint {t} w) B z := by
    let u := Function.update z t (w t)
    have val (S : Finset ι) (h : t ∉ S) :
        marg (M.doJoint {t} w) (insert t S) u = marg (M.doJoint {t} w) S z := by
      rw [← sum_marg_insert _ h, sum_eq_single (w t)]
      · intro v _ e
        refine sum_eq_zero fun q hq => ?_
        have nq : q t ≠ w t := by simpa using
          (show q t ≠ w t by rw [(mem_filter.mp hq).2 _ (mem_insert_self _ _),Function.update_self]; exact e)
        simp [Model.doJoint,nq]
      · simp
    have ha : marg (M.doJoint {t} w) A u = marg (M.doJoint {t} w) A z :=
      marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ta) _ _
    have h0 := val ∅ (notMem_empty _)
    rw [insert_empty_eq,marg_empty,M.sum_doJoint hg] at h0
    unfold a
    rw [sum_eq_single (w t)]
    · change b u 2 * cond (P 2) {t} A u = _
      rw [show b u 2 = cond (P 2) B {t} u by simp [b,u],endp,cond,cond,
        union_comm B,singleton_union,singleton_union,val B tb,val A ta,ha,h0,
        div_one,div_self (nonzeroDo M w z (fun h => (ta h).elim)),mul_one]
    · intro v _ e
      have ez : marg (M.doJoint {t} w) ({t} ∪ A) (Function.update z t v) = 0 := by
        refine sum_eq_zero fun q hq => ?_
        have nq : q t ≠ w t := by
          rw [(mem_filter.mp hq).2 _ (by simp),Function.update_self]; exact e
        simp [Model.doJoint,nq]
      rw [endp,cond,ez,zero_div,mul_zero]
    · simp
  unfold f at iden
  simp only [fin] at iden
  rw [flatten M ta ya ab x _ (fun _ _ h => marg_congr _ _ h)] at iden
  exact iden

end

-- Obtain ordinary adjustment when T is a root or B is unaffected by T.
-- In particular this applies to each of the two cuts at T.

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} {A B : Finset (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem noInfluence (hg : Acyclic G) (M : Model G V) (h : t ∉ ancestors G B)
    (w z : ∀ i, V i) : marg (M.doJoint {t} w) B z = marg M.joint B z := by
  have cl (i) (hi : i ∈ ancestors G B) := paClosed G B hi
  have eq : marg (tilted M t w).joint B z = marg M.joint B z := by
    rw [marginalAnc hg _ cl (ancSelf G B),marginalAnc hg M cl (ancSelf G B)]
    exact sum_congr rfl fun u _ => prod_congr rfl fun i hi =>
      ite_eq_right (ne_of_mem_of_not_mem hi h)
  rw [tiltedMarg] at eq
  linarith only [eq]

theorem mixRoot (hg : Acyclic G) (M : Model G V) (ht : t ∉ B) (yb : y ∉ B)
    (root : ∀ z w, M.cpt t z = M.cpt t w) (x : ∀ i, V i)
    (h : ∀ w : ∀ i, V i, x t ≠ w t →
      (∑ z ∈ off B x, marg (M.doJoint {t} w) B z * cond M.joint {y} (B ∪ {t}) z) =
      M.effect t y x) :
    (∑ z ∈ off B x, marg M.joint B z * cond M.joint {y} (B ∪ {t}) z) = M.effect t y x := by
  have fac (S : Finset (Fin n)) (w : ∀ i, V i) :
      marg M.joint (S ∪ {t}) w = M.cpt t x (w t) * marg (M.doJoint {t} w) S w := by
    rw [marg,marg,mul_sum,sum_filter,sum_filter]
    refine sum_congr rfl fun z _ => ?_
    by_cases e : z t = w t
    · have eq : (∀ i ∈ S ∪ {t}, z i = w i) ↔ (∀ i ∈ S, z i = w i) := by simp [e]
      simp only [eq,Model.doJoint,mem_singleton,forall_eq,e,ite_true,← erase_eq]
      split
      · rw [Model.joint,← mul_prod_erase _ _ (mem_univ t),e,root z x]
      · rfl
    · have ne : ¬ ∀ i ∈ S ∪ {t}, z i = w i := fun g => e (g _ (by simp))
      simp [Model.doJoint,e]
  have same (S : Finset (Fin n)) (w : ∀ i, V i) :
      cond M.joint S {t} w = marg (M.doJoint {t} w) S w := by
    have e := fac ∅ w
    rw [empty_union,marg_empty,M.sum_doJoint hg,mul_one] at e
    rw [cond,fac,e,mul_div_cancel_left₀ _ (M.pos _ _ _).ne']
  have full (w : ∀ i, V i) :
      (∑ z ∈ off B x, marg (M.doJoint {t} w) B z * cond M.joint {y} (B ∪ {t}) z) =
      M.effect t y x := by
    by_cases e : x t = w t
    · refine Eq.trans ?_ ((total M (disjoint_singleton_right.mpr yb)
        (disjoint_singleton_right.mpr ht) x).trans (same {y} x))
      refine sum_congr rfl fun z hz => ?_
      rw [same B z, M.doJoint_congr {t} (x0 := z) (x0' := w)
        (by simp [(fixed_off (disjoint_singleton_right.mpr ht) hz) t (mem_singleton_self _),e])]
    exact h w e
  have mix (z : ∀ i, V i) :
      marg M.joint B z = ∑ v, M.cpt t x v * marg (M.doJoint {t} (Function.update x t v)) B z := by
    rw [← sum_marg_insert _ ht z]
    refine sum_congr rfl fun v _ => ?_
    rw [← singleton_union,union_comm,fac,Function.update_self,
        M.doJoint_congr {t} (x0 := Function.update z t v) (x0' := Function.update x t v) (by simp)]
    rw [marg_congr _ B (z := Function.update z t v) (z' := z)
      (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ht) _ _)]
  simp only [mix,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,full,← sum_mul,M.norm,one_mul]

theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  have hh (i j : Fin 4) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_,?_,?_,hh 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.treatment] using hh 0 3 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)
  · simpa [hr.outcome] using hh 1 3 (by decide)

theorem removed (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have hsub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases h : j = i.succ.succ
    · subst j
      simpa only [remove, Function.update_self] using
        (sdiff_subset : R i.succ.succ \ {v} ⊆ R i.succ.succ)
    · simp [remove, Function.update_of_ne h]
  refine ⟨?_,?_,fun j k hjk => (hr.disjoint j k hjk).mono (hsub j) (hsub k)⟩
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.treatment]
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.outcome]


theorem getAdjust (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (side : G t = ∅ ∨ t ∉ ancestors G (R 3)) : Adjust G (R 3) t y := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  intro W inst dec M x
  let H : SetFormula (Fin n) := .sum (R 3) (.mul (.prob (R 3) ∅) (.prob {y} (R 3 ∪ {t})))
  have h : SetFormula.Valid G (fun _ => Fin (Fintype.card W)) H t y := by
    intro N z
    have norm (w) : cond N.joint (R 3) ∅ w = marg N.joint (R 3) w := by
      rw [cond,union_empty,marg_empty,← N.doJoint_empty w,N.sum_doJoint hg,div_one]
    simp only [H,SetFormula.eval_sum,SetFormula.eval_mul,SetFormula.eval_prob,norm]
    have h' := fun w ne => rare hg N ta tb ya ab z w ne (fun L =>
      (eval_score hr L.joint z).symm.trans (hv _ L z))
    by_cases r : ∀ u v, N.cpt t u = N.cpt t v
    · exact mixRoot hg N tb yb r z h'
    have hn := side.resolve_left (fun e => r (fun u v => N.local_ _ _ _ (by simp [e])))
    obtain ⟨w,hw⟩ : ∃ w : Fin n → Fin (Fintype.card W), z t ≠ w t := by
      by_contra! ha
      apply r
      intro u v
      have e (a : Fin (Fintype.card W)) : a = z t := by
        simpa using (ha (Function.update z t a)).symm
      have one (p : Fin n → Fin (Fintype.card W)) : N.cpt t p (z t) = 1 := by
        rw [← N.norm t p,sum_eq_single_of_mem (z t) (mem_univ _)]
        exact fun a _ d => (d (e a)).elim
      funext a
      rw [e a,one,one]
    have eq := h' w hw
    simp only [noInfluence hg N hn] at eq
    exact eq
  have e := Relay.changeValid (fun _ => Fintype.equivFin W) h M x
  refine Eq.trans ?_ e
  refine sum_congr rfl fun z _ => ?_
  have k : marg M.joint ∅ z = 1 := by rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint hg]
  simp only [SetFormula.eval_mul,SetFormula.eval_prob,cond,union_empty,k,div_one]

theorem sinkSep (hg : Acyclic G) (hb : t ∉ B) (hy : y ≠ t) (yb : y ∉ B)
    (ho : ∀ i, t ∉ G i) (h : Adjust G B t y) : DSep G {t} {y} B := by
  have n : t ∉ ancestors G {y} := by
    intro e
    obtain ⟨i,hi,p⟩ := anc_iff_reaches.mp e
    exact hy ((mem_singleton.mp hi).symm.trans (no_out_reaches ho p))
  apply nullSep hg (L := univ) (fun _ _ => subset_univ _) (mem_univ _) (mem_univ _)
    (subset_univ _) hb
  intro V _ _ K f _ x
  let M := K.law
  simp only [gap,mul_sub,sum_sub_distrib,sub_eq_zero]
  rw [adjScore h yb hy K.law f x]
  have ee (w) : K.law.effect t y w = marg K.law.joint {y} w := noInfluence hg _ n _ _
  simp only [ee]
  have u := sumMargSet (fun w => M.joint w * f (w y)) (A := ∅) (B := B) (by simp) x
  rw [union_empty] at u
  have a := sumScore M.joint ∅ (notMem_empty y) f x
  rw [insert_empty_eq] at a
  rw [a,← u]
  exact sum_congr rfl fun z _ => mul_div_cancel₀ _ (massPos M B z)
end

-- The two cuts together exclude descendants in a reduced binding.

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y m : Fin n} {B U : Finset (Fin n)}

theorem cutSub (G : Graph (Fin n)) (t : Fin n) : (under G {t}).Sub G :=
  fun _ _ h => (mem_sdiff.mp h).1

theorem rootSub (G : Graph (Fin n)) (t : Fin n) : (bar G {t}).Sub G := by
  intro i; unfold bar; split; exact empty_subset _; exact Subset.rfl

theorem ancSub {H : Graph (Fin n)} (h : H.Sub G) {U : Finset (Fin n)} :
    ancestors H U ⊆ ancestors G U := by
  intro i hi
  obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hi
  exact anc_iff_reaches.mpr ⟨_,hj,reaches_sub h p⟩

-- Combine the two moral graph colorings. Vertices lost on removing
-- arrows into t can reach t without meeting another seed.
theorem combineCuts {x : Fin n} {Z W : Finset (Fin n)}
    (a : DSep (under G {t}) {x} {t} Z) (b : DSep (bar G {t}) {x} {y} W)
    (tw : t = y ∨ t ∈ W) (tz : t ∉ Z) (xz : x ∉ Z) (zw : Z ⊆ insert y W)
    (same : {x} ∪ {t} ∪ Z = {x} ∪ {y} ∪ W) :
    DSep G {x} {y} W := by
  obtain ⟨P,px,pt,cl⟩ := ofSep a
  obtain ⟨Q,qx,qy,cr⟩ := ofSep b
  rw [← same] at cr
  let S := ({x} : Finset (Fin n)) ∪ {t} ∪ Z
  let L := ancestors (under G {t}) S
  let K := ancestors (bar G {t}) S
  have ht : t ∈ S := by simp [S]
  have inc : ancestors G S ⊆ L := ancCut (.inl ht)
  have outside (c) (hc : c ∈ ancestors G S) (hn : c ∉ K) : ¬ P c := by
    obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hc
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact (hn (ancSelf _ _ hj)).elim
    | @head c d e r ih =>
      by_cases ct : c = t
      · subst c; exact pt _ (mem_singleton_self _) tz
      by_cases dt : d = t
      · subst d
        have dl : t ∈ L := ancSelf _ _ ht
        have cn : c ∉ Z := fun v => hn (ancSelf _ _ (mem_union_right _ v))
        exact fun u => pt _ (mem_singleton_self _) tz ((cl t dl c
          (mem_insert_of_mem (by simp [under,ct,e])) t (mem_insert_self _ _) cn tz).mp u)
      have nd : d ∉ K := fun h => hn (paClosed _ _ h (by simp [bar,dt,e]))
      have dl : d ∈ L := inc (anc_iff_reaches.mpr ⟨_,hj,r⟩)
      have nz (i) (u : i ∉ K) : i ∉ Z := fun v => u (ancSelf _ _ (mem_union_right _ v))
      exact fun u => ih (anc_iff_reaches.mpr ⟨_,hj,r⟩) nd ((cl d dl c (mem_insert_of_mem (by simp [under,ct,e])) d
        (mem_insert_self _ _) (nz _ hn) (nz _ nd)).mp u)
  refine paintSep (L := ancestors G S) ⟨fun i => P i ∧ Q i,?_,?_,?_⟩ (by rw [← same])
  · intro i hi nw
    obtain rfl := mem_singleton.mp hi
    exact ⟨px _ (mem_singleton_self _) xz,qx _ (mem_singleton_self _) nw⟩
  · exact fun j hj nw h => qy _ hj nw h.2
  intro c hc i hi j hj ni nj
  have sub (i) (hi : i ∈ insert c (G c)) (it : i ≠ t) : i ∈ insert c (under G {t} c) :=
    (mem_insert.mp hi).elim (fun e => mem_insert.mpr (.inl e))
      (fun e => mem_insert_of_mem (mem_sdiff.mpr ⟨e,by simp [it]⟩))
  have step (i j) (hi : i ∈ insert c (G c)) (hj : j ∈ insert c (G c))
      (ni : i ∉ W) (nj : j ∉ W) (u : P i ∧ Q i) : P j ∧ Q j := by
    have nt (i) (p : P i) : i ≠ t := by rintro rfl; exact pt _ (mem_singleton_self _) tz p
    have nz (i) (q : Q i) (nw : i ∉ W) : i ∉ Z := by
      intro h
      exact qy _ (mem_singleton.mpr ((mem_insert.mp (zw h)).resolve_right nw)) nw q
    have e (h : c ∉ Z) : P c :=
      (cl c (inc hc) i (sub i hi (nt i u.1)) c (mem_insert_self _ _) (nz i u.2 ni) h).mp u.1
    have ct : c ≠ t := by rintro rfl; exact pt _ (mem_singleton_self _) tz (e tz)
    have ck : c ∈ K := by
      by_contra h
      exact outside _ hc h (e (fun v => h (ancSelf _ _ (mem_union_right _ v))))
    have q := (cr c ck i (by simpa [bar,ct] using hi) j (by simpa [bar,ct] using hj) ni nj).mp u.2
    have jt : j ≠ t := by
      rintro rfl
      exact qy _ (mem_singleton.mpr (tw.resolve_right nj)) nj q
    exact ⟨(cl c (inc hc) i (sub i hi (nt i u.1)) j (sub j hj jt) (nz i u.2 ni) (nz j q nj)).mp u.1,q⟩
  exact ⟨step _ _ hi hj ni nj,step _ _ hj hi nj ni⟩

def Stuck (G : Graph (Fin n)) (t y : Fin n) (B : Finset (Fin n)) :=
  ∀ m ∈ B, ¬ DSep G {t} {m} (B.erase m) ∧ ¬ DSep G {m} {y} (B.erase m ∪ {t})

theorem noDesc (hg : Acyclic G) (ty : y ≠ t) (tb : t ∉ B) (yb : y ∉ B)
    (red : Stuck G t y B)
    (asink : Adjust (under G {t}) B t y) (aroot : Adjust (bar G {t}) B t y)
    (sep : DSep (under G {t}) {t} {y} B) : t ∉ ancestors G B := by
  classical
  intro e
  obtain ⟨b,hb,p⟩ := anc_iff_reaches.mp e
  obtain ⟨r,hr⟩ := hg
  have hg : Acyclic G := ⟨r,hr⟩
  let U := B.filter (Reaches G t)
  obtain ⟨d,hd,mx⟩ := U.exists_max_image r ⟨b,mem_filter.mpr ⟨hb,p⟩⟩
  obtain ⟨db,td⟩ := mem_filter.mp hd
  have dt := ne_of_mem_of_not_mem db tb
  have nt : t ∉ B.erase d := fun h => tb (mem_of_mem_erase h)
  have rt := bar_reaches_from hg td
  have tip (i) (hi : i ∈ ancestors G ({d} ∪ {y} ∪ (B.erase d ∪ {t}))) (he : d ∈ G i) : False := by
    obtain ⟨j,hj,u⟩ := anc_iff_reaches.mp hi
    have z : r d < r j := (hr _ _ he).trans_le (rank_le_reaches hr u)
    rcases mem_union.mp hj with e|e
    · rcases mem_union.mp e with e|e
      · obtain rfl := mem_singleton.mp e
        exact (lt_irrefl _ z)
      · have lift (v) (p : Reaches G d v) : Reaches (bar G {t}) d v := by
          induction p with
          | refl => exact .refl
          | @tail k l w f ih =>
            have ne : l ≠ t := by
              intro heq
              exact reaches_asymm_of_ne hg td dt (heq ▸ w.tail f)
            exact ih.tail (by simp [bar,ne,f])
        rw [mem_singleton.mp e] at u
        exact noThrough (acyclic_subgraph hg (rootSub G t)) aroot tb ty yb db rt (lift _ (u.head he))
    · rcases mem_union.mp e with e|e
      · exact z.not_ge (mx _ (mem_filter.mpr ⟨mem_of_mem_erase e,td.trans (u.head he)⟩))
      · obtain rfl := mem_singleton.mp e
        exact z.not_ge (rank_le_reaches hr td)
  have leaf {J : Graph (Fin n)} (s : J.Sub G) (a : Adjust J B t y) :=
    adjustLeaf (acyclic_subgraph hg s) (m := d) (B := B.erase d)
      (by rwa [insert_erase db]) (by rwa [insert_erase db]) ty
      (notMem_erase _ _) dt nt (fun i hi h => tip i (ancSub s hi) (s _ h))
  have cut := (leaf (cutSub G t) asink).resolve_right (fun h =>
    (red d db).2 (uncutCond (by simp) h))
  rcases leaf (rootSub G t) aroot with h|h
  · apply (red d db).1
    exact (combineCuts cut.symm h.symm (.inl rfl) nt (notMem_erase _ _) (subset_insert _ _) rfl).symm
  apply (red d db).2
  apply DSep.symm
  refine combineCuts sep.symm h.symm (.inr (by simp)) tb yb ?_ ?_
  · intro i hi
    by_cases eq : i = d
    · simp [eq]
    exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨eq,hi⟩))
  · ext i; by_cases e : i = d
    · simp [e,db]
    · simp [e]; tauto
end

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y m : Fin n} {B : Finset (Fin n)}

-- In a graph with no marginal association, every remaining covariate
-- must be an ancestor of one of the two endpoints. The marginal
-- separation then colors the covariate on exactly one side.
theorem emptyIfSep (hg : Acyclic G) (ty : y ≠ t) (tb : t ∉ B) (yb : y ∉ B)
    (red : Stuck G t y B) (adj : Adjust G B t y) (d : DSep G {t} {y} ∅) : B = ∅ := by
  classical
  let L := ancestors G ({t} ∪ {y} ∪ ∅)
  have tl : t ∈ L := ancSelf _ _ (by simp)
  have yl : y ∈ L := ancSelf _ _ (by simp)
  have bl : B ⊆ L := by
    by_contra hn
    obtain ⟨m,hm,ne⟩ := not_subset.mp hn
    obtain ⟨r,hr⟩ := hg
    have hg : Acyclic G := ⟨r,hr⟩
    obtain ⟨a,ha,mx⟩ := (B \ L).exists_max_image r ⟨_,mem_sdiff.mpr ⟨hm,ne⟩⟩
    obtain ⟨ab,al⟩ := mem_sdiff.mp ha
    have at' := ne_of_mem_of_not_mem ab tb
    apply (not_or.mpr (red a ab))
    refine adjustLeaf hg (by rwa [insert_erase ab]) (by rwa [insert_erase ab]) ty
      (notMem_erase _ _) at' (fun e => tb (mem_of_mem_erase e)) ?_
    intro i hi e
    obtain ⟨j,hj,u⟩ := anc_iff_reaches.mp hi
    have nj : j ∉ L := fun h => al (ancMon (singleton_subset_iff.mpr h)
      (anc_iff_reaches.mpr ⟨_,mem_singleton_self _,u.head e⟩))
    have jb : j ∈ B := by
      rcases mem_union.mp hj with h|h
      · rcases mem_union.mp h with h|h
        · rwa [mem_singleton.mp h]
        · exact (nj ((mem_singleton.mp h).symm ▸ yl)).elim
      rcases mem_union.mp h with h|h
      · exact mem_of_mem_erase h
      exact (nj ((mem_singleton.mp h).symm ▸ tl)).elim
    exact ((hr _ _ e).trans_le (rank_le_reaches hr u)).not_ge (mx _ (mem_sdiff.mpr ⟨jb,nj⟩))
  obtain ⟨P,pt,py,cl⟩ := ofSep d
  apply eq_empty_of_forall_notMem
  intro m hm
  by_cases h : P m
  · apply (red m hm).2
    refine paintSep (L := L) ⟨P,fun i hi _ => (mem_singleton.mp hi).symm ▸ h,
      fun i hi _ => py _ hi (notMem_empty _),fun k hk i hi j hj _ _ =>
        cl k hk i hi j hj (notMem_empty _) (notMem_empty _)⟩ ?_
    exact ancMon (union_subset (union_subset (singleton_subset_iff.mpr (bl hm))
      (singleton_subset_iff.mpr yl)) (union_subset ((erase_subset _ _).trans bl)
        (singleton_subset_iff.mpr tl)))
  apply (red m hm).1
  refine paintSep (L := L) ⟨P,fun i hi _ => pt _ hi (notMem_empty _),
    fun i hi _ => by rwa [mem_singleton.mp hi],fun k hk i hi j hj _ _ =>
      cl k hk i hi j hj (notMem_empty _) (notMem_empty _)⟩ ?_
  exact ancMon (union_subset (union_subset (singleton_subset_iff.mpr tl)
    (singleton_subset_iff.mpr (bl hm))) ((erase_subset _ _).trans bl))

theorem keepStuck (hg : Acyclic G) (red : Stuck G t y B) (nd : t ∉ ancestors G B) :
    Stuck (under G {t}) t y B := by
  intro m hm
  refine ⟨fun h => (red m hm).1 (uncutTreatment hg ?_ h),
    fun h => (red m hm).2 (uncutCond (by simp) h)⟩
  rwa [singleton_union,insert_erase hm]
end

-- For binary T, compare the nested formula with adjustment. If the
-- observational conditional differs from the effect, the conditional
-- probability of treatment given A has zero variance. Polynomial
-- interpolation then gives independence of A and T on the graph.

section
open Binary Lines
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {t y a : ι} {A B : Finset ι}

theorem blendBit (hg : Acyclic G) (M : Net G) (ta : t ∉ A) (tb : t ∉ B)
    (w : ι → Fin 2) :
    (1 - marg M.joint {t} w) * (∑ v, cond M.joint B {t} (Function.update w t v) *
       cond M.joint {t} A (Function.update w t v)) =
    (cond M.joint {t} A w - marg M.joint {t} w) * cond M.joint B {t} w +
    (1 - cond M.joint {t} A w) * marg M.joint B w := by
  let u := Function.update w t (flipBit (w t))
  have two (k : (ι → Fin 2) → ℝ) : ∑ v, k (Function.update w t v) = k w + k u := by
    rw [Fin.sum_univ_two]
    have e := Function.update_eq_self t w
    unfold u
    rcases (show ∀ v : Fin 2, v = 0 ∨ v = 1 by decide) (w t) with h|h <;>
      rw [h] at e ⊢ <;> simp [flipBit,e,add_comm]
  have h := sum_cond_one M.joint ta w (pos M A w)
  have n := sum_marg_insert M.joint (notMem_empty t) w
  have b := sum_marg_insert M.joint tb w
  rw [two (cond M.joint {t} A)] at h
  rw [two (marg M.joint _),insert_empty_eq,marg_empty,← M.doJoint_empty w,M.sum_doJoint hg,M.doJoint_empty] at n
  rw [two (marg M.joint _)] at b
  have fac (z) : marg M.joint (insert t B) z = marg M.joint {t} z * cond M.joint B {t} z := by
    rw [cond,union_comm B,singleton_union,mul_div_cancel₀ _ (massPos _ _ _)]
  rw [fac,fac] at b
  rw [two (fun z => cond M.joint B {t} z * cond M.joint {t} A z)]
  rw [← b,show cond M.joint {t} A u = 1 - cond M.joint {t} A w from by linarith only [h],
      show marg M.joint {t} u = 1 - marg M.joint {t} w from by linarith only [n]]
  ring

theorem matchBit (hg : Acyclic G) (M : Net G) (ta : t ∉ A) (tb : t ∉ B)
    (yb : y ∉ B) (ab : Disjoint A B) (adj : Adjust G B t y) (z : ι → Fin 2) :
    (1 - marg M.joint {t} z) *
      (∑ w ∈ off B z, cond M.joint A {t} w * (cond M.joint {y} (B ∪ {t}) w *
        (∑ v, cond M.joint B {t} (Function.update w t v) *
              cond M.joint {t} A (Function.update w t v)))) =
    cond M.joint A {t} z *
      ((cond M.joint {t} A z - marg M.joint {t} z) * cond M.joint {y} {t} z +
        (1 - cond M.joint {t} A z) * M.effect t y z) := by
  rw [← total M (disjoint_singleton_right.mpr yb) (disjoint_singleton_right.mpr tb),
    ← adj _ M z,mul_sum,mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have e := blendBit hg M ta tb w
  have f := fixed_off (disjoint_union_right.mpr
    ⟨ab.symm,disjoint_singleton_right.mpr tb⟩) hw
  have g := fixed_off (disjoint_singleton_right.mpr tb) hw
  rw [cond_congr _ _ _ f,← marg_congr M.joint _ g]
  rw [cond_congr M.joint {t} A (fixed_off (disjoint_union_right.mpr
    ⟨disjoint_singleton_right.mpr tb,ab.symm⟩) hw)] at e
  rw [mul_left_comm, mul_left_comm (1 - _),e]
  ring

theorem posteriorFlat (hg : Acyclic G) (M : Net G) (ta : t ∉ A) (tb : t ∉ B)
    (ya : y ∉ A) (yb : y ∉ B) (ab : Disjoint A B) (adj : Adjust G B t y) (x : ι → Fin 2)
    (valid : score M.joint t y A B x = M.effect t y x)
    (bias : cond M.joint {y} {t} x ≠ M.effect t y x) :
    ∀ z ∈ off A x, marg M.joint (A ∪ {t}) z = marg M.joint A z * marg M.joint {t} x := by
  let p := marg M.joint {t} x
  let L := off A x
  let f (z) := cond M.joint {t} A z
  let g (z) := cond M.joint A {t} z
  let m (z) := marg M.joint A z
  let o := cond M.joint {y} {t} x
  let d := M.effect t y x
  have eq : (1-p)*d = ∑ z ∈ L, g z * ((f z-p)*o+(1-f z)*d) := by
    dsimp only [d,o,p]
    conv_lhs => rw [← valid, score,splitSum ab,mul_sum]
    refine sum_congr rfl fun z hz => ?_
    have ht := fixed_off (disjoint_singleton_right.mpr ta) hz
    have hy := fixed_off (disjoint_singleton_right.mpr ya) hz
    have e := matchBit hg M ta tb yb ab adj z
    rw [marg_congr M.joint _ ht, cond_congr M.joint {y} {t}
      (fixed_off (disjoint_union_right.mpr
        ⟨disjoint_singleton_right.mpr ya,disjoint_singleton_right.mpr ta⟩) hz),
      Model.effect,M.doJoint_congr _ ht,marg_congr _ {y} hy] at e
    exact e
  have g1 : ∑ z ∈ L, g z = 1 := weights_one M (disjoint_singleton_right.mpr ta) x
  have m1 : ∑ z ∈ L, m z = 1 := by
    have e := sumMargSet M.joint (B := A) (A := ∅) (by simp) x
    rw [union_empty,marg_empty,← M.doJoint_empty x,M.sum_doJoint hg,M.doJoint_empty] at e
    exact e
  have q : ∑ z ∈ L, g z * f z = p := by
    have u (z) : g z * ((f z-p)*o+(1-f z)*d) =
        g z * f z * (o-d) + g z * (d-p*o) := by ring
    simp only [u,sum_add_distrib,← sum_mul,g1] at eq
    apply mul_right_cancel₀ (sub_ne_zero.mpr (show o ≠ d from bias))
    linarith only [eq]
  have bay (z) (hz : z ∈ L) : m z * f z = g z * p := by
    unfold m f g p
    rw [cond,cond,union_comm {t},marg_congr M.joint {t}
      (fixed_off (disjoint_singleton_right.mpr ta) hz),
      mul_div_cancel₀ _ (massPos _ _ _),div_mul_cancel₀ _ (massPos _ _ _)]
  have zero : ∑ z ∈ L, m z * (f z - p)^2 = 0 := by
    have u (z) (hz : z ∈ L) : m z * (f z - p)^2 =
        g z * f z * p - g z * (2*p^2) + m z * p^2 := by
      rw [show m z * (f z - p)^2 = m z*f z * (f z-2*p) + m z*p^2 by ring,bay _ hz]
      ring
    rw [sum_congr rfl u,sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,← sum_mul,
      q,g1,m1]
    ring
  intro z hz
  have h := (sum_eq_zero_iff_of_nonneg (s := L)
    (f := fun w => m w * (f w - p)^2) (fun w _ => mul_nonneg (pos M A w).le (sq_nonneg _))).mp zero z hz
  have e := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (massPos _ _ _)))
  change f z = p at e
  unfold f cond at e
  rw [union_comm {t},div_eq_iff (massPos _ _ _)] at e
  rw [e,mul_comm]

theorem posteriorCross (hg : Acyclic G) (M : Net G) (ta : t ∉ A) (ha : a ∈ A)
    (flat : ∀ z ∈ off A (nil ι), marg M.joint (A ∪ {t}) z =
      marg M.joint A z * marg M.joint {t} (nil ι)) : cross M.joint ∅ a t = 0 := by
  let x := nil ι
  have dis : Disjoint (A.erase a) ({a} ∪ {t}) :=
    disjoint_union_right.mpr ⟨by simp, disjoint_singleton_right.mpr
      (fun e => ta (mem_of_mem_erase e))⟩
  have e := sumMargSet M.joint dis x
  have u := sumMargSet M.joint (B := A.erase a) (A := {a}) (by simp) x
  have k : A.erase a ∪ {a} = A := by rw [union_comm,singleton_union,insert_erase ha]
  rw [← union_assoc,k] at e
  rw [k] at u
  have z : marg M.joint ({a} ∪ {t}) x = marg M.joint {a} x * marg M.joint {t} x := by
    rw [← e,← u,sum_mul]
    refine sum_congr rfl fun w hw => flat w ?_
    exact mem_filter.mpr ⟨mem_univ _,fun i hi => (mem_filter.mp hw).2 i
      (fun h => hi (mem_of_mem_erase h))⟩
  have n : marg M.joint ∅ x = 1 := by rw [marg_empty,← M.doJoint_empty x,M.sum_doJoint hg]
  rw [singleton_union] at z
  unfold cross mass
  simp only [insert_empty_eq,show nil ι = (fun _ : ι => (0 : Fin 2)) from rfl] at *
  change marg M.joint (insert a {t}) x * marg M.joint ∅ x -
    marg M.joint {a} x * marg M.joint {t} x = 0
  rw [n,mul_one,z,sub_self]
end

section
open Binary Lines
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

-- The selection witness of SetTools.noObsBias is at the all-zero cell.
theorem noBiasCell (hG : Acyclic G) (hy : y ≠ t)
    (hv : ∀ (M : Model G fun _ => Fin 2),
      cond M.joint {y} {t} (nil _) = M.effect t y (nil _)) :
    DSep (under G {t}) {t} {y} ∅ := by
  by_contra hn
  let K := under G {t}
  have hK : K.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hk := acyclic_subgraph hG hK
  have ho (i) : t ∉ K i := by simp [K, under]
  obtain ⟨q,ht,hq⟩ := common_source_of_not_sep_empty K t y hn
  have hp := selectMoment_of_source K hk t y q hy ho ht hq
  let x : Fin n → Fin 2 := fun _ => 0
  have h1 : |(1:ℝ)| ≤ 1 := by norm_num
  let M := selecting K t 1 h1
  have h := hv (M.lift hK)
  change cond M.joint {y} {t} x = M.effect t y x at h
  have heff : M.effect t y x = 1/2 := by
    change marg (M.doJoint {t} x) {y} x = _
    have he : M.doJoint {t} x = (signalModel K t).doJoint {t} x :=
      funext fun w => selecting_do K t 1 h1 x w
    rw [he]
    change marg (doAt K t 0) {y} x = _
    rw [do_single K t hk 0 y hy, firstMoment_zero K hk]
    ring
  have he (v : Fin 2) :
      marg M.joint (insert y {t}) (Function.update x y v) =
      (1 / 2) * ((1 + bitSign v * (1 * selectMoment K t y)) / 2) := by
    rw [Finset.pair_comm, selectedMarg K t 1 h1 _ _ (by simp [Function.update_of_ne hy.symm, x])]
    simp only [mem_singleton, forall_eq]
    rw [selectedOdds K t hk 1 y hy, Function.update_self]
  have hmass := sum_marg_insert M.joint (show y ∉ ({t} : Finset _) by simp [hy]) x
  simp only [Fin.sum_univ_two, he] at hmass
  have hz := he 0
  rw [show Function.update x y 0 = x from Function.update_eq_self _ _] at hz
  rw [heff, cond, singleton_union, hz, ← hmass] at h
  norm_num [bitSign] at h
  have hd : (1 / 2 : ℝ) * ((1 + -selectMoment K t y) / 2) +
      1 / 2 * ((1 + selectMoment K t y) / 2) = 1 / 2 := by ring
  rw [hd] at h
  linarith

theorem biasedIndependent (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (adj : Adjust G (R 3) t y)
    (bias : ¬ DSep (under G {t}) {t} {y} ∅) : DSep G (R 2) {t} ∅ := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let x := nil (Fin n)
  obtain ⟨M,hM⟩ : ∃ M : Net G, cond M.joint {y} {t} x ≠ M.effect t y x := by
    by_contra! h
    exact bias (noBiasCell hg ty.symm h)
  apply complete hg
  intro a ha j hj N
  rw [mem_singleton.mp hj]
  let effectLine (s : ℝ) := marg (fun z : Fin n → Fin 2 =>
    if ∀ i ∈ ({t} : Finset (Fin n)), z i = x i then
      ∏ i ∈ univ \ {t}, blend s (M.cpt i z (z i)) (N.cpt i z (z i)) else 0) {y} x
  have hp : Poly effectLine := by
    unfold effectLine marg
    apply sumP _ (fun z s =>
      if ∀ i ∈ ({t} : Finset (Fin n)), z i = x i then
        ∏ i ∈ univ \ {t}, blend s (M.cpt i z (z i)) (N.cpt i z (z i)) else 0)
    intro z _
    split
    · exact prodP _ (fun i s => blend s (M.cpt i z (z i)) (N.cpt i z (z i))) (fun _ _ => linear _ _)
    exact const _
  have e (s hs he) : effectLine s = (along M N s hs he).effect t y x := by
    unfold effectLine Model.effect Model.doJoint
    simp only [mem_singleton, forall_eq, along]
  have z := splitZero ((margPoly M N ({y} ∪ {t}) x).sub (hp.mul (margPoly M N {t} x)))
    (crossPoly M N ∅ a t) (by
      intro s hs he
      let L := along M N s hs he
      by_cases h : cond L.joint {y} {t} x = L.effect t y x
      · left
        rw [cond,div_eq_iff (massPos _ _ _)] at h
        rw [e s hs he]
        exact sub_eq_zero.mpr h
      right
      have v := hv (fun _ => 2) L x
      rw [eval_score hr] at v
      exact posteriorCross hg L ta ha (posteriorFlat hg L ta tb ya yb ab adj x v h))
  have u : line M N 0 = M.joint := by funext w; simp [line,blend,Model.joint]
  have v : line M N 1 = N.joint := by funext w; simp [line,blend,Model.joint]
  have w : effectLine 0 = M.effect t y x := by
    unfold effectLine Model.effect Model.doJoint
    simp [blend]
  rw [u,v,w] at z
  exact z.resolve_left (fun a => hM (by rw [cond,div_eq_iff (massPos _ _ _)]; exact sub_eq_zero.mp a))
end

-- Remove a variable from B, preserving the value with both bindings
-- of the treatment. Then use induction on the size of B.

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {A B : Finset ι} {v t y : ι}

-- The values of t in the two factors may differ. Independence of v
-- from t given B makes the conditional of v the same in both.
theorem erasePair (hg : Acyclic G) (M : Model G V)
    (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y) (tb : t ∉ B)
    (hd : DSep G {t} {v} B ∨ DSep G {y} {v} (B ∪ {t}))
    (z : ∀ i, V i) (u : V t) :
    (∑ c, cond M.joint {y} (insert v (B ∪ {t})) (Function.update z v c) *
       cond M.joint (insert v B) {t} (Function.update (Function.update z t u) v c)) =
    cond M.joint {y} (B ∪ {t}) z * cond M.joint B {t} (Function.update z t u) := by
  have hc : v ∉ B ∪ {t} := by simp [hb,ht]
  rcases hd with h|h
  · have eq (w : ∀ i, V i) :
        cond M.joint (insert v B) {t} (Function.update w t u) =
        cond M.joint B {t} (Function.update w t u) * cond M.joint {v} (B ∪ {t}) w := by
      rw [← singleton_union,condChain,union_comm B,SetTools.markov hg M h.symm,
        SetTools.markov hg M h.symm,condEq M.joint (show t ∉ {v} ∪ B from by simp [Ne.symm ht,tb])]
    have k (w : ∀ i, V i) : cond M.joint {y} (insert v (B ∪ {t})) w *
          cond M.joint (insert v B) {t} (Function.update w t u) =
          cond M.joint (insert v {y}) (B ∪ {t}) w * cond M.joint B {t} (Function.update w t u) := by
      rw [eq,← singleton_union,← singleton_union,union_comm {v} {y},condChain]; ring
    have e (c : V v) :
        cond M.joint {y} (insert v (B ∪ {t})) (Function.update z v c) *
          cond M.joint (insert v B) {t} (Function.update (Function.update z t u) v c) =
          cond M.joint (insert v {y}) (B ∪ {t}) (Function.update z v c) *
            cond M.joint B {t} (Function.update z t u) := by
      rw [Function.update_comm (Ne.symm ht),k,Function.update_comm ht,condEq M.joint hc]
    simp only [e,← sum_mul,sumCond M (show v ∉ {y} ∪ (B ∪ {t}) by simp [hy,hb,ht])]
  · have e (w : ∀ i, V i) :
        cond M.joint {y} (insert v (B ∪ {t})) w = cond M.joint {y} (B ∪ {t}) w := by
      rw [← singleton_union,SetTools.markov hg M h]
    simp only [e,condEq M.joint (show v ∉ {y} ∪ (B ∪ {t}) by simp [hy,hb,ht]),
      ← mul_sum,sumCond M hc]

theorem dropScore (hg : Acyclic G) (M : Model G V)
    (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y) (tb : t ∉ B)
    (hd : DSep G {t} {v} B ∨ DSep G {y} {v} (B ∪ {t})) (x : ∀ i, V i) :
    score M.joint t y A (insert v B) x = score M.joint t y A B x := by
  unfold score
  rw [union_insert,sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [insert_union,condEq M.joint (show v ∉ A ∪ {t} by simp [ht,ha]) z,
    Function.update_comm ht,condEq M.joint (show v ∉ {t} ∪ A by simp [ht,ha]),← mul_sum]
  congr 1
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,erasePair hg M hb ht hy tb hd]

end

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
private theorem dropB_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
    DSep G {t} {v} (R 3 \ {v}) ∨ DSep G {y} {v} ((R 3 \ {v}) ∪ {t}) := by
  have h1 : isolateRole R 1 v 1 = {y} := (removed hr 1 v).outcome
  have h0 : isolateRole R 1 v 0 = {t} := (removed hr 1 v).treatment
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D,union_comm (R 3 \ {v}) {t}, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h3,h4]

theorem reduced (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Stuck G t y (R 3)) :
    C.HoldsSets G R := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have sub {J : Graph (Fin n)} (s : J.Sub G) : SetFormula.ValidAll J (F.bindSets R) t y :=
    fun card => SetFormula.Valid.anti s (hv card)
  have ho (i) : t ∉ under G {t} i := by simp [under]
  have n : t ∉ ancestors (under G {t}) (R 3) := by
    intro h
    obtain ⟨i,hi,p⟩ := anc_iff_reaches.mp h
    exact tb (no_out_reaches ho p ▸ hi)
  have hk := acyclic_subgraph hg (cutSub G t)
  have sink := getAdjust hk hr (sub (cutSub G t)) (.inr n)
  have root := getAdjust (acyclic_subgraph hg (rootSub G t)) hr (sub (rootSub G t))
    (.inl (by simp [bar]))
  have sep := sinkSep hk tb ty.symm yb ho sink
  have nd := noDesc hg ty.symm tb yb red sink root sep
  simp [C,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome]
  by_cases h : DSep (under G {t}) {t} {y} ∅
  · have e := emptyIfSep hk ty.symm tb yb (keepStuck hg red nd) sink h
    exact .inl ⟨h,.inl (by rw [e]; exact sepEmpty _ _ _)⟩
  exact .inr ⟨biasedIndependent hg hr hv (getAdjust hg hr hv (.inr nd)) h,nd,sep⟩

-- Only removals from B are needed.
theorem necessary : Formula.SetNecessary F (C.pruned D) := by
  intro n G hg R t y hr hv
  change Crit.Pruned C D G R
  induction hm : (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases h : Stuck G t y (R 3)
    · exact .base _ (reduced hg hr hv h)
    unfold Stuck at h
    push Not at h
    obtain ⟨v,hvB,hh⟩ := h
    have hd : DSep G {t} {v} (R 3 \ {v}) ∨ DSep G {y} {v} ((R 3 \ {v}) ∪ {t}) := by
      rw [← erase_eq]
      by_cases d : DSep G {t} {v} ((R 3).erase v)
      · exact .inl d
      exact .inr (hh d).symm
    apply Crit.Pruned.step R 1 v hvB ((dropB_iff G hr v).mpr hd)
    have r := removed hr 1 v
    have a : remove R 1 v 2 = R 2 := by
      change Function.update R 3 (R 3 \ {v}) 2 = _
      rw [Function.update_of_ne (by decide)]
    have b : remove R 1 v 3 = R 3 \ {v} := by
      change Function.update R 3 (R 3 \ {v}) 3 = _
      rw [Function.update_self]
    refine ih _ ?_ _ r ?_ rfl
    · rw [b,← erase_eq]
      exact (card_erase_lt_of_mem hvB).trans_eq hm
    intro card M x
    obtain ⟨_,_,tb,_,yb,ab⟩ := apart hr
    rw [← hv card M x,eval_score hr,eval_score r,a,b]
    have e := dropScore hg M (disjoint_left.mp ab.symm hvB)
      (by simp : v ∉ R 3 \ {v}) (ne_of_mem_of_not_mem hvB tb)
      (ne_of_mem_of_not_mem hvB yb) (by simp [tb]) hd x
    rw [← erase_eq,insert_erase hvB,erase_eq] at e
    exact e.symm
end

end Shape38Aux

noncomputable section
section StepTwo
variable {n : ℕ} {G J : Graph (Fin n)}

private theorem snoc4_values (R : Fin 4 → Finset (Fin n)) (S : Finset (Fin n)) :
    (Fin.snoc R S : Fin 5 → Finset (Fin n)) = ![R 0, R 1, R 2, R 3, S] := by
  funext j
  rcases (show ∀ v : Fin 5, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 by decide) j with rfl | rfl | rfl | rfl | rfl
  · exact Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) S R (0 : Fin 4)
  · exact Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) S R (1 : Fin 4)
  · exact Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) S R (2 : Fin 4)
  · exact Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) S R (3 : Fin 4)
  · exact Fin.snoc_last (α := fun _ => Finset (Fin n)) S R

private theorem snoc5_values (R : Fin 5 → Finset (Fin n)) (S : Finset (Fin n)) :
    (Fin.snoc R S : Fin 6 → Finset (Fin n)) = ![R 0, R 1, R 2, R 3, R 4, S] := by
  funext j
  rcases (show ∀ v : Fin 6, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 by decide) j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) S R (0 : Fin 5)
  · exact Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) S R (1 : Fin 5)
  · exact Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) S R (2 : Fin 5)
  · exact Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) S R (3 : Fin 5)
  · exact Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) S R (4 : Fin 5)
  · exact Fin.snoc_last (α := fun _ => Finset (Fin n)) S R

private theorem snoc6_values (R : Fin 6 → Finset (Fin n)) (S : Finset (Fin n)) :
    (Fin.snoc R S : Fin 7 → Finset (Fin n)) = ![R 0, R 1, R 2, R 3, R 4, R 5, S] := by
  funext j
  rcases (show ∀ v : Fin 7, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 by decide) j with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) S R (0 : Fin 6)
  · exact Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) S R (1 : Fin 6)
  · exact Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) S R (2 : Fin 6)
  · exact Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) S R (3 : Fin 6)
  · exact Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) S R (4 : Fin 6)
  · exact Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) S R (5 : Fin 6)
  · exact Fin.snoc_last (α := fun _ => Finset (Fin n)) S R

/-- Separation is preserved when arrows are deleted. -/
private theorem sep_subgraph (hsub : J.Sub G)
    {X Y Z : Finset (Fin n)} (h : DSep G X Y Z) : DSep J X Y Z := by
  apply SetTools.transferSep h
  have ancsub (S : Finset (Fin n)) : ancestors J S ⊆ ancestors G S := by
    intro i hi
    obtain ⟨v,hv,p⟩ := SetTools.anc_iff_reaches.mp hi
    exact SetTools.anc_iff_reaches.mpr ⟨v,hv,SetTools.reaches_sub hsub p⟩
  intro i j _ _ e
  refine ⟨ancsub _ e.1, ancsub _ e.2.1, ?_⟩
  rcases e.2.2 with e | e | ⟨c,hc,hi,hj⟩
  · exact Or.inl (hsub i e)
  · exact Or.inr (Or.inl (hsub j e))
  · exact Or.inr (Or.inr ⟨c,ancsub _ hc,hsub c hi,hsub c hj⟩)

private theorem bar_subgraph (S : Finset (Fin n)) : (bar G S).Sub G := by
  intro i
  by_cases hi : i ∈ S <;> simp [bar,hi]

private theorem under_subgraph (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

/-- At an empty action block, an independent variable of the last block
can be eliminated by the empty-part instance of the third rule. -/
private theorem last_drop2 (Q : Fin 6 → Finset (Fin n))
    (hA : Q 2 = ∅) (hM : Q 3 = ∅)
    (ht : DSep G (Q 5) (Q 0) (Q 4)) : D_2 2 n G Q := by
  apply Or.inr
  refine ⟨∅, empty_subset _, ?_⟩
  simp only [Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty]
  have hi (j : Fin 6) : isolateSet Q 0 ∅ j.castSucc = Q j := by
    simp [isolateSet]
  have hl : isolateSet Q 0 ∅ 6 = ∅ := by simp [isolateSet, snoc6_values]
  simp only [show (0 : Fin 7) = (0 : Fin 6).castSucc from rfl,
    show (2 : Fin 7) = (2 : Fin 6).castSucc from rfl,
    show (3 : Fin 7) = (3 : Fin 6).castSucc from rfl,
    show (4 : Fin 7) = (4 : Fin 6).castSucc from rfl,
    show (5 : Fin 7) = (5 : Fin 6).castSucc from rfl,
    hi, hl, hA, hM, empty_union, union_empty, bar_empty, under_empty]
  exact ⟨ht, by simp, SetTools.sepEmpty G _ _, ht⟩

private theorem pruned2_last (Q : Fin 5 → Finset (Fin n))
    (hA : Q 2 = ∅) (hM : Q 3 = ∅)
    (hb : DSep G (Q 0) (Q 4) ∅)
    (ht : DSep (under G (Q 0)) (Q 0) (Q 1) ∅) :
    GraphCond.PrunedBy C_2.sets D_2 n G Q := by
  classical
  induction hm : (Q 4).card using Nat.strong_induction_on generalizing Q with
  | ind m ih =>
    rcases (Q 4).eq_empty_or_nonempty with he | he
    · apply GraphCond.PrunedBy.base
      simpa [C_2, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion, hA, hM, he]
        using ht
    obtain ⟨v,hv⟩ := he
    have hs : DSep G {v} (Q 0) (Q 4 \ {v}) := by
      apply restrict_sep hb.symm (singleton_subset_iff.mpr hv) Subset.rfl (empty_subset _)
      simpa [union_assoc, union_comm, union_left_comm] using
        union_subset_union (union_subset (singleton_subset_iff.mpr hv) sdiff_subset)
          (Subset.rfl : Q 0 ⊆ Q 0)
    apply GraphCond.PrunedBy.step Q 2 v hv
    · apply last_drop2
      · change remove Q 2 v 2 = ∅
        simpa [remove] using hA
      · change remove Q 2 v 3 = ∅
        simpa [remove] using hM
      · simpa [isolateRole, remove, snoc4_values, snoc5_values, snoc6_values] using hs
    · have lt : (remove Q 2 v 4).card < (Q 4).card := by
        simpa [remove, ← erase_eq] using card_erase_lt_of_mem hv
      refine ih _ (lt.trans_eq hm) (remove Q 2 v) ?_ ?_ ?_ ?_ rfl
      · simpa [remove] using hA
      · simpa [remove] using hM
      · simpa [remove] using (sep_left hb.symm sdiff_subset).symm
      · simpa [remove] using ht

/-- With an empty middle block and an independent last block, the action
block can first leave through the outcome-independence removal. -/
private theorem pruned2_action_tail (Q : Fin 5 → Finset (Fin n))
    (hM : Q 3 = ∅) (ha : DSep G (Q 1) (Q 2) (Q 0 ∪ Q 4))
    (tail : ∀ S : Fin 5 → Finset (Fin n),
      S 0 = Q 0 → S 1 = Q 1 → S 3 = ∅ → S 4 = Q 4 → S 2 = ∅ →
      GraphCond.PrunedBy C_2.sets D_2 n G S) :
    GraphCond.PrunedBy C_2.sets D_2 n G Q := by
  classical
  induction hm : (Q 2).card using Nat.strong_induction_on generalizing Q with
  | ind m ih =>
    rcases (Q 2).eq_empty_or_nonempty with he | he
    · exact tail Q rfl rfl hM rfl he
    obtain ⟨v,hv⟩ := he
    have hs : DSep G (Q 1) {v} (Q 0 ∪ ((Q 2 \ {v}) ∪ Q 4)) := by
      apply restrict_sep ha Subset.rfl (singleton_subset_iff.mpr hv)
        (union_subset_union Subset.rfl subset_union_right)
      calc
        _ = Q 1 ∪ ({v} ∪ (Q 2 \ {v})) ∪ (Q 0 ∪ Q 4) := by ac_rfl
        _ ⊆ _ := union_subset_union
          (union_subset_union Subset.rfl
            (union_subset (singleton_subset_iff.mpr hv) sdiff_subset)) Subset.rfl
    apply GraphCond.PrunedBy.step Q 0 v hv
    · apply Or.inl
      simp only [Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty]
      change DSep (under (bar G (remove Q 0 v 2)) ∅)
        (remove Q 0 v 1) {v}
        (remove Q 0 v 0 ∪ (remove Q 0 v 2 ∪ (remove Q 0 v 3 ∪ remove Q 0 v 4)))
      simpa [remove, hM] using sep_subgraph (bar_subgraph (Q 2 \ {v})) hs
    · have lt : (remove Q 0 v 2).card < (Q 2).card := by
        simpa [remove, ← erase_eq] using card_erase_lt_of_mem hv
      refine ih _ (lt.trans_eq hm) (remove Q 0 v) ?_ ?_ ?_ rfl
      · simpa [remove] using hM
      · simpa [remove] using (sep_left ha.symm sdiff_subset).symm
      · simpa [remove] using tail

private theorem pruned2_ignored_action (Q : Fin 5 → Finset (Fin n))
    (hM : Q 3 = ∅) (ha : DSep G (Q 1) (Q 2) (Q 0 ∪ Q 4))
    (hb : DSep G (Q 0) (Q 4) ∅)
    (ht : DSep (under G (Q 0)) (Q 0) (Q 1) ∅) :
    GraphCond.PrunedBy C_2.sets D_2 n G Q := by
  classical
  induction hm : (Q 2).card using Nat.strong_induction_on generalizing Q with
  | ind m ih =>
    rcases (Q 2).eq_empty_or_nonempty with he | he
    · exact pruned2_last Q he hM hb ht
    obtain ⟨v,hv⟩ := he
    have hs : DSep G (Q 1) {v} (Q 0 ∪ ((Q 2 \ {v}) ∪ Q 4)) := by
      apply restrict_sep ha Subset.rfl (singleton_subset_iff.mpr hv)
        (union_subset_union Subset.rfl subset_union_right)
      calc
        _ = Q 1 ∪ ({v} ∪ (Q 2 \ {v})) ∪ (Q 0 ∪ Q 4) := by ac_rfl
        _ ⊆ _ := union_subset_union
          (union_subset_union Subset.rfl
            (union_subset (singleton_subset_iff.mpr hv) sdiff_subset)) Subset.rfl
    apply GraphCond.PrunedBy.step Q 0 v hv
    · apply Or.inl
      simp only [Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty]
      change DSep (under (bar G (remove Q 0 v 2)) ∅)
        (remove Q 0 v 1) {v}
        (remove Q 0 v 0 ∪ (remove Q 0 v 2 ∪ (remove Q 0 v 3 ∪ remove Q 0 v 4)))
      simpa [remove, hM] using sep_subgraph (bar_subgraph (Q 2 \ {v})) hs
    · have lt : (remove Q 0 v 2).card < (Q 2).card := by
        simpa [remove, ← erase_eq] using card_erase_lt_of_mem hv
      refine ih _ (lt.trans_eq hm) (remove Q 0 v) ?_ ?_ ?_ ?_ rfl
      · simpa [remove] using hM
      · simpa [remove] using (sep_left ha.symm sdiff_subset).symm
      · simpa [remove] using hb
      · simpa [remove] using ht

variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- A graphical branch using step 2 with the entire original A as its
action block, and the original B as its last block. -/
theorem condition_ignored_A_independent_B (hr : Binding R t y)
    (ha : DSep G (R 1) (R 2) (R 0 ∪ R 3))
    (hb : DSep G (R 0) (R 3) ∅)
    (ht : DSep (under G {t}) {t} {y} ∅) : H n G R := by
  unfold H
  apply GraphCond.Pruned.base
  refine Or.inr (Or.inr (Or.inl ?_))
  refine ⟨∅, empty_subset _, ?_, ?_⟩
  · simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty]
    simpa [isolateSet, snoc4_values, snoc5_values, snoc6_values, union_comm, union_left_comm, union_assoc] using
      sep_subgraph (under_subgraph (R 2)) ha
  · apply pruned2_ignored_action
    · simp [regroup, roleUnion, isolateSet, snoc4_values]
    · simpa [regroup, roleUnion, isolateSet, snoc4_values, snoc5_values, snoc6_values] using ha
    · simpa [regroup, roleUnion, isolateSet, snoc4_values, snoc5_values, snoc6_values] using hb
    · simpa [regroup, roleUnion, isolateSet, snoc4_values, snoc5_values, snoc6_values, hr.treatment, hr.outcome] using ht

variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Here the mixture is P(B), and A leaves the outcome factor. The
remaining sum is P(Y | T). -/
theorem eval_ignored_A_independent_B (hG : Acyclic G) (hr : Binding R t y)
    (ha : DSep G (R 1) (R 2) (R 0 ∪ R 3))
    (hb : DSep G (R 0) (R 3) ∅)
    (M : Model G V) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = cond M.joint {y} {t} x := by
  have hta := hr.disjoint 0 2 (by decide)
  have htb := hr.disjoint 0 3 (by decide)
  have hay := hr.disjoint 2 1 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  have hy := SetTools.markov hG M ha
  have hB := SetTools.markov hG M hb.symm
  simp only [union_empty] at hB
  rw [eval_shaped]
  simp only [shaped, ite_true, value, mix_marginal M hG hta htb (Or.inr hb)]
  have hy' (z : ∀ i, V i) :
      cond M.joint (R 1) (R 3 ∪ (R 2 ∪ R 0)) z =
        cond M.joint (R 1) (R 0 ∪ R 3) z := by
    rw [show R 3 ∪ (R 2 ∪ R 0) = R 2 ∪ (R 0 ∪ R 3) by ac_rfl]
    exact hy z
  simp only [hy']
  rw [split_sum hab]
  have inner (z : ∀ i, V i) :
      ∑ w ∈ off (R 2) z, cond M.joint (R 2) (R 0) w *
        (cond M.joint (R 1) (R 0 ∪ R 3) w * cond M.joint (R 3) ∅ w) =
      cond M.joint (R 1) (R 0 ∪ R 3) z * cond M.joint (R 3) ∅ z := by
    calc
      _ = (∑ w ∈ off (R 2) z, cond M.joint (R 2) (R 0) w) *
          (cond M.joint (R 1) (R 0 ∪ R 3) z * cond M.joint (R 3) ∅ z) := by
        rw [Finset.sum_mul]
        exact sum_congr rfl fun w hw => by
          rw [fixed_cond M (disjoint_union_right.mpr
            ⟨hay, disjoint_union_right.mpr ⟨hta.symm,hab⟩⟩) hw,
            fixed_cond M (show Disjoint (R 2) (R 3 ∪ ∅) by simpa using hab) hw]
      _ = _ := by rw [normalized M hta.symm, one_mul]
  simp only [inner]
  rw [← hr.treatment, ← hr.outcome]
  have e := total_set M.joint (hr.disjoint 3 1 (by decide)) htb.symm x
    (fun z _ => joint_pos M _ z)
  rw [union_comm (R 3) (R 0)] at e
  simp only [hB] at e
  convert e using 1
  exact sum_congr rfl fun z _ => mul_comm _ _

/-- Necessity in a further branch of the reduced case. -/
theorem necessary_when_ignored_A_independent_B (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ha : DSep G (R 1) (R 2) (R 0 ∪ R 3))
    (hb : DSep G (R 0) (R 3) ∅) : H n G R := by
  apply condition_ignored_A_independent_B hr ha hb
  have ty : t ≠ y := by
    simpa [hr.treatment, hr.outcome] using hr.disjoint 0 1 (by decide)
  apply SetTools.noObsBias hG ty.symm
  intro M x
  rw [← eval_ignored_A_independent_B hG hr ha hb M x]
  exact hv (fun _ => 2) M x

end StepTwo
end

noncomputable section
section IgnoredA
variable {n : ℕ} {G : Graph (Fin n)}

/-- A last block ignored by the outcome can be removed inside step 2. -/
private theorem pruned2_last_outcome (Q : Fin 5 → Finset (Fin n))
    (hA : Q 2 = ∅) (hM : Q 3 = ∅)
    (hb : DSep G (Q 1) (Q 4) (Q 0))
    (ht : DSep (under G (Q 0)) (Q 0) (Q 1) ∅) :
    GraphCond.PrunedBy C_2.sets D_2 n G Q := by
  classical
  induction hm : (Q 4).card using Nat.strong_induction_on generalizing Q with
  | ind m ih =>
    rcases (Q 4).eq_empty_or_nonempty with he | he
    · apply GraphCond.PrunedBy.base
      simpa [C_2, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion, hA, hM, he]
        using ht
    obtain ⟨v,hv⟩ := he
    have hs : DSep G (Q 1) {v} (Q 0 ∪ (Q 4 \ {v})) := by
      apply restrict_sep hb Subset.rfl (singleton_subset_iff.mpr hv) subset_union_left
      calc
        _ = Q 1 ∪ ({v} ∪ (Q 4 \ {v})) ∪ Q 0 := by ac_rfl
        _ ⊆ _ := union_subset_union
          (union_subset_union Subset.rfl
            (union_subset (singleton_subset_iff.mpr hv) sdiff_subset)) Subset.rfl
    apply GraphCond.PrunedBy.step Q 2 v hv
    · apply Or.inl
      simpa [Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion, isolateRole,
        remove, snoc5_values, hA, hM] using hs
    · have lt : (remove Q 2 v 4).card < (Q 4).card := by
        simpa [remove, ← erase_eq] using card_erase_lt_of_mem hv
      refine ih _ (lt.trans_eq hm) (remove Q 2 v) ?_ ?_ ?_ ?_ rfl
      · simpa [remove] using hA
      · simpa [remove] using hM
      · simpa [remove] using (sep_left hb.symm sdiff_subset).symm
      · simpa [remove] using ht

private def action_free (R : Fin 4 → Finset (Fin n)) : Fin 5 → Finset (Fin n) :=
  ![R 0, R 1, ∅, ∅, R 3]

variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- After the A action block has left, the accepted necessity proof of
Shape38 gives exactly the required removals of the last block. -/
private theorem shape38_tail (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape38Aux.F.bindSets R) t y)
    (nw : ¬ W_1.HoldsSets G R) :
    GraphCond.PrunedBy C_2.sets D_2 n G (action_free R) := by
  classical
  induction hm : (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases h : Shape38Aux.Stuck G t y (R 3)
    · have hc := Shape38Aux.reduced hG hr hv h
      simp only [Shape38Aux.C, Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, bar_empty, under_empty] at hc
      rcases hc with ⟨ht,hb | hb⟩ | ⟨hw,_⟩
      · apply pruned2_last_outcome
        · rfl
        · rfl
        · simpa [action_free, hr.treatment, hr.outcome] using hb
        · simpa [action_free, hr.treatment, hr.outcome] using ht
      · apply pruned2_last
        · rfl
        · rfl
        · simpa [action_free] using hb.symm
        · simpa [action_free] using ht
      · exact (nw (by
          simpa [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion] using hw.symm)).elim
    unfold Shape38Aux.Stuck at h
    push Not at h
    obtain ⟨v,hvB,hh⟩ := h
    have hd : DSep G {t} {v} (R 3 \ {v}) ∨
        DSep G {y} {v} ((R 3 \ {v}) ∪ {t}) := by
      rw [← erase_eq]
      by_cases d : DSep G {t} {v} ((R 3).erase v)
      · exact Or.inl d
      · exact Or.inr (hh d).symm
    have hin : v ∈ action_free R (2 : Fin 3).succ.succ := hvB
    apply GraphCond.PrunedBy.step (action_free R) 2 v hin
    · rcases hd with ht | hy
      · apply last_drop2
        · simp [isolateRole, remove, action_free, snoc5_values]
        · simp [isolateRole, remove, action_free, snoc5_values]
        · simpa [isolateRole, remove, action_free, snoc5_values, hr.treatment] using ht.symm
      · apply Or.inl
        simpa [Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion,
          isolateRole, remove, action_free, snoc5_values, hr.treatment, hr.outcome,
          union_comm] using hy
    · have r := Shape38Aux.removed hr 1 v
      have a : remove R 1 v 2 = R 2 := by simp [remove]
      have b : remove R 1 v 3 = R 3 \ {v} := by simp [remove]
      have e : action_free (remove R 1 v) = remove (action_free R) 2 v := by
        funext j
        rcases (show ∀ v : Fin 5, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 by decide) j with rfl | rfl | rfl | rfl | rfl <;> simp [action_free, remove]
      rw [← e]
      refine ih (R := remove R 1 v) _ ?_ r ?_ ?_ rfl
      · rw [b, ← erase_eq]
        exact (card_erase_lt_of_mem hvB).trans_eq hm
      · intro card M x
        obtain ⟨_,_,tb,_,yb,ab⟩ := Shape38Aux.apart hr
        rw [← hv card M x, Shape38Aux.eval_score hr, Shape38Aux.eval_score r,a,b]
        have e := Shape38Aux.dropScore hG M (disjoint_left.mp ab.symm hvB)
          (by simp : v ∉ R 3 \ {v}) (ne_of_mem_of_not_mem hvB tb)
          (ne_of_mem_of_not_mem hvB yb) (by simp [tb]) hd x
        rw [← erase_eq,insert_erase hvB,erase_eq] at e
        exact e.symm
      · intro hw
        apply nw
        simpa [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, remove] using hw

variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Removing A from the outcome factor gives Shape38 on the same binding. -/
theorem eval_to_shape38 (hG : Acyclic G)
    (ha : DSep G (R 1) (R 2) (R 0 ∪ R 3))
    (M : Model G V) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = (Shape38Aux.F.bindSets R).eval M.joint x := by
  have e (z : ∀ i, V i) :
      cond M.joint (R 1) (R 0 ∪ (R 2 ∪ R 3)) z =
        cond M.joint (R 1) (R 0 ∪ R 3) z := by
    rw [show R 0 ∪ (R 2 ∪ R 3) = R 2 ∪ (R 0 ∪ R 3) by ac_rfl]
    exact SetTools.markov hG M ha z
  simp only [F, Shape38Aux.F, Formula.bindSets, SetFormula.eval_sum,
    SetFormula.eval_mul, SetFormula.eval_prob, biUnion_insert, singleton_biUnion,
    e]

/-- Necessity holds whenever the outcome factor ignores A, with no
restriction on the dependence of T and B. -/
theorem necessary_when_outcome_ignores_A (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ha : DSep G (R 1) (R 2) (R 0 ∪ R 3)) : H n G R := by
  by_cases hw : W_1.HoldsSets G R
  · exact necessary_when_W1 hG hr hv hw
  have hv38 : SetFormula.ValidAll G (Shape38Aux.F.bindSets R) t y := by
    intro card M x
    rw [← eval_to_shape38 hG ha M x]
    exact hv card M x
  unfold H
  apply GraphCond.Pruned.base
  refine Or.inr (Or.inr (Or.inl ?_))
  refine ⟨∅, empty_subset _, ?_, ?_⟩
  · simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty]
    simpa [isolateSet, snoc4_values, union_comm, union_left_comm, union_assoc] using
      sep_subgraph (under_subgraph (R 2)) ha
  · apply pruned2_action_tail
    · simp [regroup, roleUnion, isolateSet, snoc4_values]
    · simpa [regroup, roleUnion, isolateSet, snoc4_values] using ha
    · intro S h0 h1 h3 h4 h2
      have he : S = action_free R := by
        funext j
        rcases (show ∀ v : Fin 5, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 by decide) j with rfl | rfl | rfl | rfl | rfl
        · simpa [regroup, roleUnion, isolateSet, snoc4_values, action_free] using h0
        · simpa [regroup, roleUnion, isolateSet, snoc4_values, action_free] using h1
        · simpa [action_free] using h2
        · simpa [action_free] using h3
        · simpa [regroup, roleUnion, isolateSet, snoc4_values, action_free] using h4
      rw [he]
      exact shape38_tail hG hr hv38 hw

end IgnoredA
end

/-- The outstanding core now has nonempty A and B, and the outcome
factor genuinely reads both blocks. All other cases are proved above. -/
theorem necessary_of_remaining_both
    (core : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
        SetFormula.ValidAll G (F.bindSets R) t y → Reduced G R →
          ¬ W_1.HoldsSets G R → (R 2).Nonempty → (R 3).Nonempty →
            ¬ DSep G (R 1) (R 3) (R 0 ∪ R 2) →
              ¬ DSep G (R 1) (R 2) (R 0 ∪ R 3) → H n G R) :
    Formula.SetNecessary F H := by
  apply necessary_of_remaining
  intro n G hG R t y hr hv red hw hB hb
  by_cases ha : DSep G (R 1) (R 2) (R 0 ∪ R 3)
  · exact necessary_when_outcome_ignores_A hG hr hv ha
  have hA : (R 2).Nonempty := by
    by_contra hn
    have he : R 2 = ∅ := not_nonempty_iff_eq_empty.mp hn
    apply hw
    simpa [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, he] using
      SetTools.sepEmpty G (R 0) ∅
  exact core n G hG R t y hr hv red hw hA hB hb ha


namespace Shape12Aux

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) P(y | a, b, t)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.prob 1 {0, 2, 3}))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {A, T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({Y} ⊥ {A} | {B, T} in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [3] [2, 0])) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [2] [3] [0]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])))))

/-- When a variable `C` may be removed, from A: (({B} ⊥ {C} | {T, A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); from B: (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]
/-!
## Necessity for Shape 12

Write V for the union of the treatment and both summed sets.
The proof reduces to a binding in which every remaining variable fails
both removal tests. We will show that A is then empty and B satisfies
the back-door condition.

The global Markov proof, polynomial interpolation, tests with independent
signs and finite-state witnesses are adapted from SetShape06. Here the
weights of assignments of A and B factor as P(A | t) P(B), while the
conditional tested by the outcome uses all of V.
-/

set_option maxHeartbeats 1600000
section
private def Reach {n : ℕ} (G : Graph (Fin n)) (s i : Fin n) : Prop :=
  Relation.ReflTransGen (fun p c => p ∈ G c) s i

private theorem inflate_iterate_fixed {n : ℕ}
    (step : Finset (Fin n) → Finset (Fin n))
    (hinflate : ∀ S, S ⊆ step S) (S : Finset (Fin n)) :
    step (step^[n] S) = step^[n] S := by
  classical
  let L := fun k : ℕ => step^[k] S
  have hinc (k : ℕ) : L k ⊆ L (k + 1) := by
    change _ ⊆ step^[k + 1] S
    rw [Function.iterate_succ_apply']
    exact hinflate _
  by_contra hn
  have hstrict (k : ℕ) (hk : k ≤ n) : (L k).card < (L (k + 1)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hinc k, ?_⟩
    intro he
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have hfix : step (L k) = L k := by
      simpa only [L, Function.iterate_succ_apply'] using he.symm
    have hsame : L n = L k := calc
      L n = L (d + k) := congrArg L (hd.trans (Nat.add_comm k d))
      _ = L k := by
        change step^[d + k] S = L k
        rw [Function.iterate_add_apply]
        exact Function.iterate_fixed hfix d
    apply hn
    change step (L n) = L n
    rw [hsame, hfix]
  have hsize (k : ℕ) (hk : k ≤ n + 1) : k ≤ (L k).card := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact (ih (Nat.le_of_succ_le hk)).trans_lt (hstrict k (Nat.le_of_succ_le_succ hk))
  have hmax : (L (n + 1)).card ≤ n := by simpa using Finset.card_le_univ (L (n + 1))
  exact Nat.not_succ_le_self n ((hsize (n + 1) le_rfl).trans hmax)

private theorem seed_mem_ancestors {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) : S ⊆ ancestors G S := by
  have h (k : ℕ) : S ⊆ (addParents G)^[k] S := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Finset.subset_union_left
  simpa [ancestors] using h n

private theorem ancestors_parent_closed {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) {i j : Fin n}
    (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S := by
  have hf : addParents G (ancestors G S) = ancestors G S := by
    simpa [ancestors] using
      inflate_iterate_fixed (addParents G) (fun _ => Finset.subset_union_left) S
  rw [← hf]
  simp only [addParents, mem_union, mem_filter, mem_univ, true_and]
  exact Or.inr ⟨i, hi, hj⟩

private theorem mem_ancestors_iff_reaches {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) (i : Fin n) :
    i ∈ ancestors G S ↔ ∃ j ∈ S, Reach G i j := by
  refine ⟨?_, ?_⟩
  · have h (k : ℕ) {i : Fin n} (hi : i ∈ (addParents G)^[k] S) :
        ∃ j ∈ S, Reach G i j := by
      induction k generalizing i with
      | zero => exact ⟨i, hi, .refl⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply'] at hi
        simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hi
        rcases hi with hi | ⟨j, hj, hij⟩
        · exact ih hi
        · obtain ⟨u, hu, p⟩ := ih hj
          exact ⟨u, hu, p.head hij⟩
    simpa [ancestors] using fun hi => h n hi
  · rintro ⟨j, hj, p⟩
    exact Relation.ReflTransGen.head_induction_on p (seed_mem_ancestors G S hj)
      (fun he _ ih => ancestors_parent_closed G S ih he)

private theorem mem_ancestors_singleton_iff {n : ℕ} (G : Graph (Fin n)) (i j : Fin n) :
    i ∈ ancestors G {j} ↔ Reach G i j := by
  rw [mem_ancestors_iff_reaches]
  simp

private theorem reach_rank {n : ℕ} {G : Graph (Fin n)} {rank : Fin n → ℕ}
    (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {s v : Fin n} (p : Reach G s v) : rank s ≤ rank v := by
  induction p with
  | refl => exact le_rfl
  | tail _ he ih => exact ih.trans (hRank _ _ he).le

private theorem reach_rank_strict {n : ℕ} {G : Graph (Fin n)} {rank : Fin n → ℕ}
    (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {s v : Fin n} (p : Reach G s v) (hsv : s ≠ v) : rank s < rank v := by
  cases p with
  | refl => exact (hsv rfl).elim
  | tail p he => exact (reach_rank hRank p).trans_lt (hRank _ _ he)

private theorem reach_under_or_through {n : ℕ} {G : Graph (Fin n)} (S : Finset (Fin n))
    {s v : Fin n} (p : Reach G s v) :
    Reach (under G S) s v ∨ ∃ u ∈ S, Reach G s u ∧ Reach G u v := by
  induction p with
  | refl => exact Or.inl .refl
  | @tail i j p he ih =>
    rcases ih with ph | ⟨u, hu, hp, hq⟩
    · by_cases hi : i ∈ S
      · exact Or.inr ⟨i, hi, p, .single he⟩
      · exact Or.inl (ph.tail (mem_sdiff.mpr ⟨he, hi⟩))
    · exact Or.inr ⟨u, hu, hp, hq.tail he⟩

private theorem reach_under_of_rank {n : ℕ} {G : Graph (Fin n)}
    {rank : Fin n → ℕ} (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    (S : Finset (Fin n)) {s v : Fin n} (p : Reach G s v)
    (hS : ∀ u ∈ S, rank v ≤ rank u ∨ rank u < rank s) :
    Reach (under G S) s v := by
  induction p with
  | refl => exact .refl
  | @tail i j p he ih =>
    have h := hRank j i he
    have hi : i ∉ S := by
      intro hi
      rcases hS i hi with hji | his
      · exact (not_lt_of_ge hji) h
      · exact (not_lt_of_ge (reach_rank hRank p)) his
    refine (ih (fun u hu => (hS u hu).imp_left (fun hju => h.le.trans hju))).tail ?_
    exact mem_sdiff.mpr ⟨he, hi⟩

private theorem reach_under_of_no_through {n : ℕ} {G : Graph (Fin n)}
    (S : Finset (Fin n)) {s v : Fin n} (p : Reach G s v)
    (hS : ∀ u ∈ S, ¬ (Reach G s u ∧ Reach G u v)) :
    Reach (under G S) s v := by
  rcases reach_under_or_through S p with ph | ⟨u, hu, hs, hv⟩
  · exact ph
  · exact (hS u hu ⟨hs, hv⟩).elim

private theorem reach_from_sink {n : ℕ} {G : Graph (Fin n)} {s v : Fin n}
    (hs : ∀ i, s ∉ G i) (p : Reach G s v) : s = v := by
  rcases p.cases_head with h | ⟨i, hi, _⟩
  · exact h
  · exact (hs i hi).elim

private theorem reach_mono {n : ℕ} {G H : Graph (Fin n)} (h : G.Sub H)
    {s v : Fin n} (p : Reach G s v) : Reach H s v :=
  Relation.ReflTransGen.mono (fun _ j hj => h j hj) s v p

private theorem sum_drop_nonancestors {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    {card : Fin n → ℕ} (K : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (hK : ∀ i x x', (∀ j ∈ G i, x j = x' j) → K i x = K i x')
    (hn : ∀ i x, ∑ v, K i x v = 1)
    (S D : Finset (Fin n)) (hS : ∀ i ∈ S, G i ⊆ S) (hD : D ⊆ S)
    (x : ∀ j, Fin (card j)) (U : Finset (Fin n)) (hU : Disjoint S U) :
    (∑ z ∈ off (D ∪ U) x, ∏ i ∈ S ∪ U, K i z (z i)) =
      ∑ z ∈ off D x, ∏ i ∈ S, K i z (z i) := by
  classical
  obtain ⟨rank, hrank⟩ := hG
  induction U using Finset.strongInduction with
  | H U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨m, hm, hmax⟩ := U.exists_max_image rank hne
    have hmS : m ∉ S := fun h => Finset.disjoint_left.mp hU h hm
    have hmD : m ∉ D := fun h => hmS (hD h)
    have hmfree : m ∉ D ∪ U.erase m := by simp [hmD]
    have hmprod : m ∉ S ∪ U.erase m := by simp [hmS]
    have hchild : ∀ i ∈ S ∪ U.erase m, m ∉ G i := by
      intro i hi he
      rcases mem_union.mp hi with hi | hi
      · exact hmS (hS i hi he)
      · exact (not_lt_of_ge (hmax i (mem_of_mem_erase hi))) (hrank i m he)
    have hself : m ∉ G m := fun he => (lt_irrefl _) (hrank m m he)
    have he (L : Finset (Fin n)) : L ∪ U = insert m (L ∪ U.erase m) := by
      rw [← union_insert, insert_erase hm]
    rw [he D, sum_off_insert hmfree, he S]
    have hterm (z : ∀ j, Fin (card j)) (u : Fin (card m)) :
        (∏ i ∈ insert m (S ∪ U.erase m), K i (Function.update z m u)
          (Function.update z m u i)) =
          K m z u * ∏ i ∈ S ∪ U.erase m, K i z (z i) := by
      rw [prod_insert hmprod, Function.update_self]
      congr 1
      · exact congrFun (hK m _ _ fun j hj =>
          Function.update_of_ne (show j ≠ m from fun e => hself (e ▸ hj)) u z) u
      · apply prod_congr rfl
        intro i hi
        rw [Function.update_of_ne (show i ≠ m from fun e => hmprod (e ▸ hi))]
        exact congrFun (hK i _ _ fun j hj =>
          Function.update_of_ne (show j ≠ m from fun e => hchild i hi (e ▸ hj)) u z) (z i)
    simp only [hterm, ← sum_mul, hn, one_mul]
    exact ih _ (erase_ssubset hm) (hU.mono_right (erase_subset _ _))

section Sets

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

private theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

private theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)

private theorem ancestral (hG : Acyclic G)
    (K : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (hK : ∀ i x x', (∀ j ∈ G i, x j = x' j) → K i x = K i x')
    (hn : ∀ i x, ∑ v, K i x v = 1)
    {S : Finset (Fin n)} (hS : ∀ i ∈ S, G i ⊆ S)
    (Z : Finset (Fin n)) (hz : Z ⊆ S) (x : ∀ j, Fin (card j)) :
    marg (fun z => ∏ i, K i z (z i)) Z x =
      ∑ z ∈ off (S \ Z) x, ∏ i ∈ S, K i z (z i) := by
  have hu : S \ Z ∪ (univ \ S) = univ \ Z := by
    ext i
    simp only [mem_union, mem_sdiff, mem_univ, true_and]
    have hh : i ∈ Z → i ∈ S := fun h => hz h
    tauto
  have h := sum_drop_nonancestors hG K hK hn S (S \ Z) hS sdiff_subset x (univ \ S)
    (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi)
  rw [hu, show S ∪ (univ \ S) = univ by ext; simp] at h
  rw [← h]
  unfold marg off
  apply sum_congr _ (fun _ _ => rfl)
  ext z
  simp

private theorem off_sub {S Z : Finset (Fin n)} {x z : ∀ j, Fin (card j)} :
    z ∈ off (S \ Z) x ↔ (∀ i ∉ S, z i = x i) ∧ (∀ i ∈ Z, z i = x i) := by
  simp only [off, mem_filter, mem_univ, true_and, mem_sdiff, not_and_or, not_not,
    or_imp, forall_and]

-- Sum away all factors outside the ancestral set. To cross-multiply the
-- conditional probabilities, interchange the X component between two
-- assignments that agree on Z. Each family of parents together with its
-- child is a clique, so the product of their two factors is preserved.
private theorem globalMarkov (hG : Acyclic G)
    (M : Model G (fun i => Fin (card i))) {X Y Z : Finset (Fin n)}
    (hd : DSep G X Y Z) (x : ∀ j, Fin (card j)) :
    cond M.joint X (Y ∪ Z) x = cond M.joint X Z x := by
  classical
  let S := ancestors G (X ∪ Y ∪ Z)
  let L := addNeighbours G S Z
  let R := L^[n] (X \ Z)
  have hs : X ∪ Y ∪ Z ⊆ S := seed_mem_ancestors _ _
  have hc : ∀ i ∈ S, G i ⊆ S := fun i hi j hj => ancestors_parent_closed G _ hi hj
  have hr : L R = R := inflate_iterate_fixed L (fun _ => subset_union_left) _
  have hx : X \ Z ⊆ R := by
    have hh (k : ℕ) : X \ Z ⊆ L^[k] (X \ Z) := by
      induction k with
      | zero => exact Subset.rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans subset_union_left
    exact hh n
  have hy : Disjoint R (Y \ Z) := by simpa only [DSepDir, Fintype.card_fin] using hd.1
  have closed {i j : Fin n} (hi : i ∈ R) (hj : j ∉ Z) (he : moralAdj G S i j) :
      j ∈ R := by
    rw [← hr]
    simp only [L, addNeighbours, mem_union, mem_filter, mem_univ, true_and]
    exact Or.inr ⟨hj, i, hi, he⟩
  have cell (i : Fin n) (hi : i ∈ S) :
      (∀ j ∈ insert i (G i), j ∉ Z → j ∈ R) ∨
      (∀ j ∈ insert i (G i), j ∉ Z → j ∉ R) := by
    by_cases hh : ∃ j ∈ insert i (G i), j ∉ Z ∧ j ∈ R
    · obtain ⟨j, hj, _, hjr⟩ := hh
      left
      intro k hk hkz
      by_cases he : j = k
      · exact he ▸ hjr
      apply closed hjr hkz
      have hu : insert i (G i) ⊆ S := insert_subset hi (hc i hi)
      refine ⟨hu hj, hu hk, ?_⟩
      rcases mem_insert.mp hj with rfl | hj <;> rcases mem_insert.mp hk with rfl | hk
      · exact (he rfl).elim
      · exact Or.inl hk
      · exact Or.inr (Or.inl hj)
      · exact Or.inr (Or.inr ⟨i, hi, hj, hk⟩)
    · exact Or.inr fun j hj hjz hjr => hh ⟨j, hj, hjz, hjr⟩
  have hm := fun U hu => ancestral hG M.cpt M.local_ M.norm hc U hu x
  unfold cond
  apply (div_eq_div_iff (positive_margin M _ _).ne' (positive_margin M _ _).ne').2
  rw [mul_comm (marg M.joint (X ∪ Z) x)]
  unfold Model.joint
  rw [hm _ (by rw [← union_assoc]; exact hs), hm Z (subset_union_right.trans hs),
      hm (Y ∪ Z) (by rw [union_assoc] at hs; exact subset_union_right.trans hs),
      hm (X ∪ Z) (union_subset_union (subset_union_left (s₁ := X) (s₂ := Y)) (Subset.refl Z) |>.trans hs),
      sum_mul_sum, sum_mul_sum, ← sum_product', ← sum_product']
  let mix (u v : ∀ i, Fin (card i)) (i : Fin n) := if i ∈ R then v i else u i
  let swap (p : (∀ i, Fin (card i)) × (∀ i, Fin (card i))) :=
    (mix p.1 p.2, mix p.2 p.1)
  have hinv (p : (∀ i, Fin (card i)) × (∀ i, Fin (card i))) : swap (swap p) = p := by
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ R <;> simp [swap, mix, hi]
  have same {u v : ∀ i, Fin (card i)} {i : Fin n}
      (h : u i = x i) (g : v i = x i) : mix u v i = x i := by simp [mix, h, g]
  have forX {u v : ∀ i, Fin (card i)} (hu : ∀ i ∈ Z, u i = x i)
      (hv : ∀ i ∈ X, v i = x i) (i : Fin n) (hi : i ∈ X) : mix u v i = x i := by
    by_cases hz : i ∈ Z
    · exact same (hu i hz) (hv i hi)
    · simp [mix, hx (mem_sdiff.mpr ⟨hi, hz⟩), hv i hi]
  have forY {u v : ∀ i, Fin (card i)} (hu : ∀ i ∈ Y, u i = x i)
      (hv : ∀ i ∈ Z, v i = x i) (i : Fin n) (hi : i ∈ Y) : mix u v i = x i := by
    by_cases hz : i ∈ Z
    · exact same (hu i hi) (hv i hz)
    · have h : i ∉ R := fun hr => disjoint_left.mp hy hr (mem_sdiff.mpr ⟨hi, hz⟩)
      simp [mix, h, hu i hi]
  refine Finset.sum_nbij' swap swap ?_ ?_ (fun p _ => hinv p) (fun p _ => hinv p) ?_
  · rintro ⟨u,v⟩ h
    simp only [mem_product, off_sub, mem_union, or_imp, forall_and, swap] at h ⊢
    obtain ⟨⟨hu,hux,huy,huz⟩,hv,hvz⟩ := h
    exact ⟨⟨fun i hi => same (hu i hi) (hv i hi), forY huy hvz,
      fun i hi => same (huz i hi) (hvz i hi)⟩, fun i hi => same (hv i hi) (hu i hi),
      forX hvz hux, fun i hi => same (hvz i hi) (huz i hi)⟩
  · rintro ⟨u,v⟩ h
    simp only [mem_product, off_sub, mem_union, or_imp, forall_and, swap] at h ⊢
    obtain ⟨⟨hu,huy,huz⟩,hv,hvx,hvz⟩ := h
    exact ⟨⟨fun i hi => same (hu i hi) (hv i hi), forX huz hvx, forY huy hvz,
      fun i hi => same (huz i hi) (hvz i hi)⟩, fun i hi => same (hv i hi) (hu i hi),
      fun i hi => same (hvz i hi) (huz i hi)⟩
  · rintro ⟨u,v⟩ h
    simp only [mem_product, off_sub, mem_union, or_imp, forall_and, swap] at h ⊢
    obtain ⟨⟨_,_,_,huz⟩,_,hvz⟩ := h
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have loc (u v : ∀ j, Fin (card j)) (huv : ∀ j ∈ insert i (G i), u j = v j) :
        M.cpt i u (u i) = M.cpt i v (v i) := by
      rw [M.local_ i u v (fun j hj => huv j (mem_insert_of_mem hj)), huv i (mem_insert_self _ _)]
    rcases cell i hi with hi | hi
    · rw [mul_comm]
      congr 1 <;> apply loc <;> intro j hj <;> by_cases hz : j ∈ Z
      all_goals first | simp [mix, huz j hz, hvz j hz] | simp [mix, hi j hj hz]
    · congr 1 <;> apply loc <;> intro j hj <;> by_cases hz : j ∈ Z
      all_goals first | simp [mix, huz j hz, hvz j hz] | simp [mix, hi j hj hz]

private noncomputable def score (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x,
    cond P A {t} z * (cond P B ∅ z * cond P {y} (insert t (A ∪ B)) z)

private theorem eval_score {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = score P t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion,
    hr.treatment, hr.outcome, score, ← insert_eq]
  unfold off
  apply sum_congr _ (fun _ _ => rfl)
  ext
  simp only [mem_filter]

private theorem sum_cond_added (P : (∀ i, Fin (card i)) → ℝ)
    (S H : Finset (Fin n)) {v : Fin n} (hv : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) :
    ∑ u, cond P (insert v S) H (Function.update x v u) = cond P S H x := by
  have he (u : Fin (card v)) : marg P H (Function.update x v u) = marg P H x :=
    marg_congr _ _ fun i hi => Function.update_of_ne (by rintro rfl; exact hh hi) _ _
  simp only [cond, insert_union, he, ← sum_div]
  rw [sum_marg_insert P (by simp [hv,hh])]

private theorem chain (M : Model G (fun i => Fin (card i))) (S H : Finset (Fin n))
    (v : Fin n) (x : ∀ i, Fin (card i)) :
    cond M.joint (insert v S) H x =
      cond M.joint {v} (S ∪ H) x * cond M.joint S H x := by
  simp only [cond, ← insert_eq, insert_union]
  rw [div_mul_div_cancel₀ (positive_margin M _ x).ne']

private theorem tot (M : Model G (fun i => Fin (card i))) (S H : Finset (Fin n))
    {v : Fin n} (hs : v ∉ S) (hh : v ∉ H) (x : ∀ i, Fin (card i)) :
    ∑ u, cond M.joint S (insert v H) (Function.update x v u) *
      cond M.joint {v} H (Function.update x v u) = cond M.joint S H x := by
  rw [← sum_cond_added M.joint S H hs hh x]
  apply sum_congr rfl
  intro u _
  simp only [cond, ← insert_eq, insert_union, union_insert]
  rw [div_mul_div_cancel₀ (positive_margin M _ _).ne']

private theorem const_cond (P : (∀ i, Fin (card i)) → ℝ)
    {S H : Finset (Fin n)} {v : Fin n} (hs : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) (u : Fin (card v)) :
    cond P S H (Function.update x v u) = cond P S H x :=
  cond_congr _ _ _ fun i hi => Function.update_of_ne
    (fun e : i = v => (show v ∉ S ∪ H by simp [hs,hh]) (e ▸ hi)) _ _

private theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G B {v} (insert t A) ∨ DSep G {y} {v} (insert t (A ∪ B)))
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) B x = score M.joint t y A B x := by
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]

  have vt : v ∉ ({t} : Finset _) := by simp [ht]
  have vn : v ∉ insert t (A ∪ B) := by simp [ht,ha,hb]
  unfold score
  rw [insert_union, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [const_cond M.joint hb (notMem_empty v), insert_comm t v]
  rcases hd with hd | hd
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {v} (A ∪ {t}) w = cond M.joint {v} (insert t (A ∪ B)) w := by
      simpa [union_comm,union_left_comm,union_assoc] using (globalMarkov hG M hd.symm w).symm
    simp only [chain M A {t} v, he, const_cond M.joint ha vt]
    rw [← tot M {y} (insert t (A ∪ B)) hyv vn z, mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v (insert t (A ∪ B))) w =
        cond M.joint {y} (insert t (A ∪ B)) w := globalMarkov hG M hd w
    simp only [he,const_cond M.joint hyv vn, ← sum_mul]
    rw [sum_cond_added _ _ _ ha vt]

private theorem delB (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G (insert t A) {v} B ∨ DSep G {y} {v} (insert t (A ∪ B)))
    (x : ∀ i, Fin (card i)) :
    score M.joint t y A (insert v B) x = score M.joint t y A B x := by
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]

  have vt : v ∉ ({t} : Finset _) := by simp [ht]
  have vn : v ∉ insert t (A ∪ B) := by simp [ht,ha,hb]
  unfold score
  rw [union_insert, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [const_cond M.joint ha vt, insert_comm t v]
  rcases hd with hd | hd
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {v} (B ∪ ∅) w = cond M.joint {v} (insert t (A ∪ B)) w := by
      simpa [union_comm,union_left_comm,union_assoc] using (globalMarkov hG M hd.symm w).symm
    simp only [chain M B ∅ v, he, const_cond M.joint hb (notMem_empty v)]
    rw [← tot M {y} (insert t (A ∪ B)) hyv vn z, mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v (insert t (A ∪ B))) w =
        cond M.joint {y} (insert t (A ∪ B)) w := globalMarkov hG M hd w
    simp only [he,const_cond M.joint hyv vn, ← sum_mul, ← mul_sum]
    rw [sum_cond_added _ _ _ hb (notMem_empty v)]

variable {R : Fin 4 → Finset (Fin n)}

private theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  have hh (i j : Fin 4) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_,?_,?_,hh 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.treatment] using hh 0 3 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)
  · simpa [hr.outcome] using hh 1 3 (by decide)

private theorem removed (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have hsub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases h : j = i.succ.succ
    · subst j
      simpa only [remove, Function.update_self] using
        (sdiff_subset : R i.succ.succ \ {v} ⊆ R i.succ.succ)
    · simp [remove, Function.update_of_ne h]
  refine ⟨?_,?_,fun j k hjk => (hr.disjoint j k hjk).mono (hsub j) (hsub k)⟩
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.treatment]
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.outcome]

private theorem dropA_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
    DSep G (R 3) {v} (insert t (R 2 \ {v})) ∨ DSep G {y} {v} (insert t ((R 2 \ {v}) ∪ R 3)) := by
  have h0 : isolateRole R 0 v 0 = {t} := by
    change remove R 0 v 0 = _
    exact (removed hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (removed hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = R 3 := by
    change Function.update R 2 (R 2 \ {v}) 3 = _
    rw [Function.update_of_ne (by decide)]
  have h4 : isolateRole R 0 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

private theorem dropB_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
    DSep G (insert t (R 2)) {v} (R 3 \ {v}) ∨ DSep G {y} {v} (insert t ((R 2) ∪ (R 3 \ {v}))) := by
  have h1 : isolateRole R 1 v 1 = {y} := (removed hr 1 v).outcome
  have h0 : isolateRole R 1 v 0 = {t} := (removed hr 1 v).treatment
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

-- Both alternatives for each of the two roles give equality for every
-- model, even when the set left after deleting the variable is empty.
theorem removal_preserves (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_score hr, eval_score (removed hr i v)]
  obtain ⟨_,hta,htb,hya,hyb,hab⟩ := apart hr
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    change score _ _ _ _ _ _ =
      score _ _ _ (Function.update R 2 (R 2 \ {v}) 2) (Function.update R 2 (R 2 \ {v}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have hh := delA hG M (by simp : v ∉ R 2 \ {v}) (disjoint_left.mp hab hv)
      (ne_of_mem_of_not_mem hv hta) (ne_of_mem_of_not_mem hv hya) ((dropA_iff G hr v).mp hd) x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh
  · change v ∈ R 3 at hv
    change score _ _ _ _ _ _ =
      score _ _ _ (Function.update R 3 (R 3 \ {v}) 2) (Function.update R 3 (R 3 \ {v}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have hh := delB hG M (disjoint_left.mp hab.symm hv) (by simp : v ∉ R 3 \ {v})
      (ne_of_mem_of_not_mem hv htb) (ne_of_mem_of_not_mem hv hyb) ((dropB_iff G hr v).mp hd) x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh

def Reduced (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  (∀ v ∈ A, ¬ DSep G B {v} (insert t (A \ {v})) ∧ ¬ DSep G {y} {v} (insert t ((A \ {v}) ∪ B))) ∧
  (∀ v ∈ B, ¬ DSep G (insert t A) {v} (B \ {v}) ∧ ¬ DSep G {y} {v} (insert t (A ∪ (B \ {v}))))

private theorem size_remove (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ) :
    (remove R i v 2).card + (remove R i v 3).card < (R 2).card + (R 3).card := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    change (Function.update R 2 (R 2 \ {v}) 2).card +
      (Function.update R 2 (R 2 \ {v}) 3).card < _
    rw [Function.update_self, Function.update_of_ne (by decide), ← erase_eq]
    exact Nat.add_lt_add_right (card_erase_lt_of_mem hv) _
  · change v ∈ R 3 at hv
    change (Function.update R 3 (R 3 \ {v}) 2).card +
      (Function.update R 3 (R 3 \ {v}) 3).card < _
    rw [Function.update_self, Function.update_of_ne (by decide), ← erase_eq]
    exact Nat.add_lt_add_left (card_erase_lt_of_mem hv) _

theorem reduce_necessary (hG : Acyclic G)
    (base : ∀ R : Fin 4 → Finset (Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y →
      Reduced G t y (R 2) (R 3) → C.HoldsSets G R)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    Crit.Pruned C D G R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply Crit.Pruned.step R i v hin hd
      refine ih _ ((size_remove i v hin).trans_eq hm) (removed hr i v) ?_ rfl
      intro card M x
      rw [← removal_preserves hG hr i v hin hd, hv card M x]
    · apply Crit.Pruned.base
      refine base R hr hv ⟨?_,?_⟩
      · intro v h
        exact not_or.mp (fun hh => rem ⟨0,v,h,(dropA_iff G hr v).mpr hh⟩)
      · intro v h
        exact not_or.mp (fun hh => rem ⟨1,v,h,(dropB_iff G hr v).mpr hh⟩)

theorem criterion_iff (G : Graph (Fin n)) (hr : Binding R t y) :
    C.HoldsSets G R ↔

    (DSep (under G {t}) {t} {y} ∅ ∧ DSep G {y} (R 3) (insert t (R 2))) ∨
    (t ∉ ancestors G (R 3) ∧ DSep (under G {t}) {t} {y} (R 3) ∧ DSep G (R 2) (R 3) {t}) ∨
    (t ∉ ancestors G (R 3) ∧ DSep (under G {t}) {t} {y} (R 3) ∧ DSep G {y} (R 2) (insert t (R 3))) := by
  simp [C, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment, hr.outcome]
end Sets
private def agree {n : ℕ} {card : Fin n → ℕ} (S : Finset (Fin n))
    (z : ∀ i, Fin (card i)) : Finset (∀ i, Fin (card i)) :=
  univ.filter (fun w => ∀ i ∈ S, w i = z i)

private theorem mem_agree {n : ℕ} {card : Fin n → ℕ}
    {S : Finset (Fin n)} {z w : ∀ i, Fin (card i)} :
    w ∈ agree S z ↔ ∀ i ∈ S, w i = z i := by
  simp [agree]

private theorem marg_eq_agree {n : ℕ} {card : Fin n → ℕ}
    (P : (∀ i, Fin (card i)) → ℝ)
    (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
    marg P S z = ∑ w ∈ agree S z, P w := by
  unfold marg
  apply sum_congr ?_ (fun _ _ => rfl)
  ext w
  simp [agree]

private theorem agree_anti {n : ℕ} {card : Fin n → ℕ}
    {S D : Finset (Fin n)} (h : S ⊆ D) (z : ∀ i, Fin (card i)) :
    agree D z ⊆ agree S z :=
  fun _ hw => mem_agree.mpr (fun i hi => mem_agree.mp hw i (h hi))

section Obstacles

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

private theorem weight_sum (P : (∀ i, Fin (card i)) → ℝ) (hp : ∀ w, 0 < P w)
    (ha : t ∉ A) (hab : Disjoint A B) (z : ∀ i, Fin (card i)) :
    ∑ w ∈ off (A ∪ B) z, cond P A {t} w * cond P B ∅ w = 1 := by
  classical
  have hpos (H : Finset (Fin n)) : 0 < marg P H z := marg_pos (fun w => (hp w).le) H (hp z)
  induction A using Finset.induction_on with
  | empty =>
    have he (w : ∀ i, Fin (card i)) : cond P ∅ {t} w = 1 := by
      simp only [cond, empty_union]
      exact div_self (marg_pos (fun v => (hp v).le) _ (hp w)).ne'
    simp only [he, one_mul, empty_union]
    clear he hab
    induction B using Finset.induction_on with
    | empty => simp [off_empty, cond, (hpos ∅).ne']
    | @insert v B hv ih =>
      rw [sum_off_insert hv]
      simp only [sum_cond_added P B ∅ hv (notMem_empty _)]
      exact ih
  | @insert v A hv ih =>
    rw [disjoint_insert_left] at hab
    have hvt : v ≠ t := by rintro rfl; exact ha (mem_insert_self _ _)
    rw [insert_union, sum_off_insert (by simp [hv,hab.1])]
    simp only [const_cond P hab.1 (notMem_empty v), ← sum_mul,
      sum_cond_added P A {t} hv (by simp [hvt])]
    exact ih (fun h => ha (mem_insert_of_mem h)) hab.2

private theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

private theorem sep_coloring {X Y Z : Finset (Fin n)} (P : Fin n → Prop)
    (hx : ∀ i ∈ X, P i) (hy : ∀ i ∈ Y, ¬ P i)
    (he : ∀ c ∈ ancestors G (X ∪ Y ∪ Z),
      ∀ i ∈ insert c (G c), i ∉ Z → ∀ j ∈ insert c (G c), j ∉ Z → (P i ↔ P j)) :
    DSep G X Y Z := by
  have step (A : Finset (Fin n)) (h : A = ancestors G (X ∪ Y ∪ Z))
      (i j : Fin n) (hi : i ∉ Z) (hj : j ∉ Z) (e : moralAdj G A i j) : P i ↔ P j := by
    subst A
    rcases e with ⟨iA,jA,hji|hij|⟨c,hc,hic,hjc⟩⟩
    · exact he i iA i (mem_insert_self _ _) hi j (mem_insert_of_mem hji) hj
    · exact he j jA i (mem_insert_of_mem hij) hi j (mem_insert_self _ _) hj
    · exact he c hc i (mem_insert_of_mem hic) hi j (mem_insert_of_mem hjc) hj
  have inv (U V : Finset (Fin n)) (h : U ∪ V = X ∪ Y)
      (k : ℕ) (i : Fin n)
      (hi : i ∈ (addNeighbours G (ancestors G (U ∪ V ∪ Z)) Z)^[k] (U \ Z)) :
      i ∉ Z ∧ ∃ u ∈ U, (P u ↔ P i) := by
    induction k generalizing i with
    | zero =>
      obtain ⟨hu,hz⟩ := mem_sdiff.mp hi
      exact ⟨hz, i, hu, Iff.rfl⟩
    | succ k ih =>
      simp only [Function.iterate_succ_apply', addNeighbours,mem_union,mem_filter,mem_univ,
        true_and] at hi
      rcases hi with hi | ⟨hz,j,hj,he⟩
      · exact ih i hi
      obtain ⟨hjz,u,hu,hp⟩ := ih j hj
      exact ⟨hz,u,hu,hp.trans (step _ (by rw [h]) j i hjz hz he)⟩
  constructor
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨_,u,hu,hp⟩ := inv X Y rfl _ i hi
    exact hy i (mem_sdiff.mp hj).1 (hp.mp (hx u hu))
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨_,u,hu,hp⟩ := inv Y X (union_comm _ _) _ i hi
    exact hy u hu (hp.mpr (hx i (mem_sdiff.mp hj).1))

-- Elementary interpolation on a line of conditional probability tables.
private def Degree : ℕ → (ℝ → ℝ) → Prop
  | 0, f => ∀ x y, f x = f y
  | k+1, f => ∀ a, ∃ g, Degree k g ∧ ∀ x, f x - f a = (x-a)*g x

private theorem deg_const (k : ℕ) (c : ℝ) : Degree k (fun _ => c) := by
  induction k generalizing c with
  | zero => exact fun _ _ => rfl
  | succ k ih => exact fun _ => ⟨_,ih 0,fun _ => by ring⟩

private theorem deg_succ {k : ℕ} {f : ℝ → ℝ} (h : Degree k f) : Degree (k+1) f := by
  induction k generalizing f with
  | zero =>
    exact fun a => ⟨_,deg_const 0 0,fun x => by rw [h x a]; ring⟩
  | succ k ih =>
    intro a
    obtain ⟨g,hg,e⟩ := h a
    exact ⟨g,ih hg,e⟩

private theorem deg_mono {k l : ℕ} {f : ℝ → ℝ} (h : Degree k f) (e : k ≤ l) :
    Degree l f := by
  induction e with
  | refl => exact h
  | step _ ih => exact deg_succ ih

private theorem deg_add {k : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree k g) :
    Degree k (fun x => f x + g x) := by
  induction k generalizing f g with
  | zero => exact fun x y => congrArg₂ (· + ·) (hf x y) (hg x y)
  | succ k ih =>
    intro a
    obtain ⟨p,hp,ep⟩ := hf a
    obtain ⟨q,hq,eq⟩ := hg a
    refine ⟨_,ih hp hq,fun x => ?_⟩
    rw [mul_add,← ep,← eq]
    ring

private theorem deg_scale {k : ℕ} {f : ℝ → ℝ} (hf : Degree k f) (c : ℝ) :
    Degree k (fun x => c * f x) := by
  induction k generalizing f with
  | zero => exact fun x y => congrArg (c * ·) (hf x y)
  | succ k ih =>
    intro a
    obtain ⟨g,hg,e⟩ := hf a
    refine ⟨_,ih hg,fun x => ?_⟩
    rw [← mul_sub, e]
    ring

private theorem deg_mul {k l : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree l g) :
    Degree (k+l) (fun x => f x * g x) := by
  induction k generalizing f with
  | zero =>
    rw [zero_add, show (fun x => f x * g x) = (fun x => f 0 * g x) from
      funext (fun x => congrArg (· * g x) (hf x 0))]
    exact deg_scale hg _
  | succ k ih =>
    rw [Nat.succ_add]
    intro a
    obtain ⟨p,hp,ep⟩ := hf a
    obtain ⟨q,hq,eq⟩ := deg_succ hg a
    refine ⟨_,deg_add (ih hp) (deg_mono (deg_scale hq (f a)) (by omega)),fun x => ?_⟩
    change f x * g x - f a * g a = (x-a)*(p x * g x + f a * q x)
    rw [mul_add, ← mul_assoc, ← ep, mul_left_comm (x-a) (f a), ← eq]
    ring

private theorem deg_eq {k : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree k g)
    {b : ℝ} (hb : 0 < b) (h : ∀ x, 0 < x → x < b → f x = g x) : f = g := by
  induction k generalizing f g b with
  | zero =>
    funext x
    exact (hf x (b/2)).trans ((h _ (half_pos hb) (half_lt_self hb)).trans (hg _ _))
  | succ k ih =>
    let a := b/2
    have ha := h a (half_pos hb) (half_lt_self hb)
    obtain ⟨p,hp,ep⟩ := hf a
    obtain ⟨q,hq,eq⟩ := hg a
    have he : p = q := by
      apply ih hp hq (half_pos hb)
      intro x hx hxa
      apply mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_lt hxa))
      rw [← ep,← eq,ha,h x hx (hxa.trans (half_lt_self hb))]
    funext x
    exact sub_left_inj.mp (by rw [← ha] at eq; rw [ep x, eq x, he] :
      f x - f a = g x - f a)

private def Pol (f : ℝ → ℝ) := ∃ k, Degree k f

private theorem pol_add {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g) :
    Pol (fun z => f z + g z) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨k+l,deg_add (deg_mono hk (by omega)) (deg_mono hl (by omega))⟩

private theorem pol_mul {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g) :
    Pol (fun z => f z * g z) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨_,deg_mul hk hl⟩

private theorem pol_sum {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i, Pol (f i)) :
    Pol (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (show Pol (fun _ => 0) from ⟨0,deg_const 0 0⟩)
  | insert i S hi ih => simp only [sum_insert hi]; exact pol_add (h i) ih

private theorem pol_prod {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i, Pol (f i)) :
    Pol (fun z => ∏ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (show Pol (fun _ => 1) from ⟨0,deg_const 0 1⟩)
  | insert i S hi ih => simp only [prod_insert hi]; exact pol_mul (h i) ih

private theorem interpolate_sum {ι : Type} (S : Finset ι)
    (f g : ι → ℝ → ℝ) (q : ℝ → ℝ) (hf : ∀ i, Pol (f i)) (hg : ∀ i, Pol (g i))
    (hq : Pol q) (hn : ∀ i, ∀ z, 0 < z → z ≤ 1 → 0 < g i z)
    {b : ℝ} (hb : 0 < b) (hle : b ≤ 1)
    (h : ∀ z, 0 < z → z < b → ∑ i ∈ S, f i z / g i z = q z) :
    ∑ i ∈ S, f i 1 / g i 1 = q 1 := by
  classical
  let F (z : ℝ) := ∑ i ∈ S, f i z * ∏ j ∈ S.erase i, g j z
  let G (z : ℝ) := ∏ i ∈ S, g i z
  have eq (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1) :
      F z = (∑ i ∈ S, f i z / g i z) * G z := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    unfold G
    rw [← mul_prod_erase _ _ hi, ← mul_assoc, div_mul_cancel₀ _ (hn i z hz hz').ne']
  have hp : Pol F := pol_sum S (fun i x => f i x * ∏ j ∈ S.erase i, g j x)
    (fun i => pol_mul (hf i) (pol_prod _ _ hg))
  obtain ⟨k,hk⟩ := hp
  obtain ⟨l,hl⟩ := pol_mul hq (pol_prod S g hg)
  have e : F = fun z => q z * G z := by
    apply deg_eq (deg_mono hk (show k ≤ k+l by omega)) (deg_mono hl (by omega)) hb
    intro z hz hz'
    rw [eq z hz (hz'.le.trans hle), h z hz hz']
  have hG : 0 < G 1 := prod_pos (fun i _ => hn i 1 zero_lt_one le_rfl)
  exact mul_right_cancel₀ hG.ne' ((eq 1 zero_lt_one le_rfl).symm.trans (congrFun e 1))

end Obstacles

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
-- Testing the formula against any real function of the outcome.
private theorem test_marginal (P : (∀ i, Fin (card i)) → ℝ)
    (y : Fin n) (g : Fin (card y) → ℝ) (hy : y ∉ A)
    (z : ∀ i, Fin (card i)) :
    ∑ v, g v * marg P (insert y A) (Function.update z y v) =
      marg (fun w => g (w y) * P w) A z := by
  classical
  simp only [marg, sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  have e (v : Fin (card y)) : (∀ i ∈ insert y A, w i = Function.update z y v i) ↔
      w y = v ∧ (∀ i ∈ A, w i = z i) := by
    simp only [forall_mem_insert,Function.update_self]
    exact and_congr_right fun _ => forall₂_congr fun i hi => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hy)]
  simp only [e, ite_and, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]

private theorem weighted_valid (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ) (x : ∀ i, Fin (card i)) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) {t} z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w y) * M.joint w) (insert t (R 2 ∪ R 3)) z / marg M.joint (insert t (R 2 ∪ R 3)) z))) =
      ∑ w, g (w y) * M.doJoint {t} x w := by
  classical
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have yu : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  have yn : y ∉ (insert t (R 2 ∪ R 3)) := by simp [yu, Ne.symm ty]
  have eq (v : Fin (card y)) :
      (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) {t} z *
        (cond M.joint (R 3) ∅ z *
          (marg M.joint (insert y (insert t (R 2 ∪ R 3))) (Function.update z y v) /
            marg M.joint (insert t (R 2 ∪ R 3)) z))) =
      marg (M.doJoint {t} x) (insert y ∅) (Function.update x y v) := by
    have e := hv card M (Function.update x y v)
    rw [eval_score hr,score,Model.effect,M.doJoint_congr {t} (x0' := x)
      (by simp [Function.update_of_ne ty])] at e
    rw [insert_empty,← e]
    apply sum_nbij' (fun z => Function.update z y v) (fun z => Function.update z y (x y))
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at *
      intro i hi
      by_cases h : i = y
      · subst i; simp
      simp [Function.update_of_ne h,hz i hi]
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at *
      intro i hi
      by_cases h : i = y
      · subst i; simp
      simpa [Function.update_of_ne h] using hz i hi
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at hz
      have h := hz y yu
      simp [← h]
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at hz
      have h := hz y yu
      rw [Function.update_self] at h
      simp [← h]
    · intro z _
      have cm (S H) (h : y ∉ S ∪ H) :
          cond M.joint S H (Function.update z y v) = cond M.joint S H z :=
        cond_congr _ _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi h) _ _
      rw [cm (R 2) _ (by simp [ya,Ne.symm ty]),cm (R 3) _ (by simp [yb])]
      simp only [cond]
      rw [← insert_eq, marg_congr M.joint (insert t (R 2 ∪ R 3)) (z' := z)
        (z := Function.update z y v) (fun i hi => Function.update_of_ne
          (ne_of_mem_of_not_mem hi yn) _ _)]
  have e := congrArg (fun f : Fin (card y) → ℝ => ∑ v, g v * f v) (funext eq)
  rw [test_marginal _ _ _ (notMem_empty _) _,marg_empty] at e
  rw [← e]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := off _ _)]
  apply sum_congr rfl
  intro z _
  rw [← test_marginal M.joint y g yn z, sum_div, mul_sum, mul_sum]
  apply sum_congr rfl
  intro v _
  ring

private theorem test_transfer (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ)
    (x : ∀ i, Fin (card i)) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (D : Finset (Fin n))
    (hd : ∀ N : Model G (fun i => Fin (card i)),
      (∑ w, g (w y) * N.doJoint {t} x w) = ∑ w, g (w y) * N.doJoint D x w)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2 ∪ R 3)) z = 0)
    (target : ∀ S : Finset (Fin n), Disjoint S D → S ≠ H →
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) {t} z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (insert t (R 2 ∪ R 3)) z /
        marg M.joint (insert t (R 2 ∪ R 3)) z))) =
      if Disjoint H D then ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, L i w (w i) else 0 := by
  classical
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (insert t (R 2 ∪ R 3)) z
  let goal := if Disjoint H D then ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, f w i else 0
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) (insert t (R 2 ∪ R 3)) z = (1-s)^H.card * q z := by
    simp only [P,expn,marg,mul_sum]
    rw [sum_comm, sum_eq_single_of_mem H (mem_powerset.mpr (subset_univ _))]
    · simp only [q,marg,mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    · intro J _ ne
      have h := congrArg ((1-s)^J.card * ·) (zero J ne z)
      simp only [marg,mul_sum,mul_zero] at h
      rw [← h]
      apply sum_congr rfl
      intro w _
      change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
      ring
  have ex (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
      ∃ N : Model G (fun i => Fin (card i)), N.joint = P s ∧
        ∑ w, g (w y) * N.doJoint D x w = (1-s)^H.card * goal := by
    let N : Model G (fun i => Fin (card i)) := {
      cpt := fun i w v => M.cpt i w v * ((1-s) * L i w v + 1)
      local_ := by intro i w w' h; rw [M.local_ _ _ _ h,loc _ _ _ h]
      pos := by
        intro i w v
        apply mul_pos (M.pos _ _ _)
        linarith [mul_le_mul_of_nonneg_left (small i w v) (sub_nonneg.mpr hs')]
      norm := by
        intro i w
        simp only [mul_add,mul_one,mul_left_comm (M.cpt i w _) (1-s),sum_add_distrib,
          ← mul_sum,norm,M.norm,mul_zero,zero_add]
    }
    refine ⟨N,?_,?_⟩
    · funext w
      simp only [N, P, Model.joint,prod_mul_distrib]
      rfl
    have ed (w) : N.doJoint D x w = M.doJoint D x w * ∏ i ∈ U, K s w i := by
      simp only [Model.doJoint,N,prod_mul_distrib]
      split
      · rfl
      · rw [zero_mul]
    simp only [ed,expn,mul_sum]
    rw [sum_comm]

    by_cases ht : Disjoint H D
    case neg =>
      rw [show goal = 0 by simp [goal, ht], mul_zero]
      apply sum_eq_zero
      intro J hJ
      have dj : Disjoint J D := disjoint_left.mpr fun _ hi =>
        (mem_sdiff.mp (mem_powerset.mp hJ hi)).2
      have h := congrArg ((1-s)^J.card * ·) (target J dj (by rintro rfl; contradiction))
      simp only [mul_sum,mul_zero] at h
      rw [← h]
      apply sum_congr rfl
      intro w _
      change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
      ring
    have sub : H ⊆ U := fun i hi => mem_sdiff.mpr ⟨mem_univ _,
      disjoint_left.mp ht hi⟩
    rw [sum_eq_single_of_mem H (mem_powerset.mpr sub)]
    · simp only [goal,ite_eq_left ht,mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    intro J hJ ne
    have h := congrArg ((1-s)^J.card * ·) (target J (disjoint_left.mpr fun _ hi =>
      (mem_sdiff.mp (mem_powerset.mp hJ hi)).2) ne)
    simp only [mul_sum,mul_zero] at h
    rw [← h]
    apply sum_congr rfl
    intro w _
    change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
    ring
  let a := R 2
  let b := R 3
  let d : Finset (Fin n) := {t}
  let numer (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) (a ∪ d) z * (marg (P s) (b ∪ ∅) z * q z)
  let denom (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) d z * (marg (P s) ∅ z * marg (P s) (insert t (a ∪ b)) z)
  have pol (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
      Pol (fun s => marg (P s) S z) := by
    apply pol_sum _ (fun w s => P s w)
    intro w
    refine pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_)
    intro i
    refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
    intro s
    unfold K
    ring
  have frac (z s) :
      numer z s / denom z s = cond (P s) a d z *
        (cond (P s) b ∅ z * (q z / marg (P s) (insert t (a ∪ b)) z)) := by
    simp only [numer,denom,cond,div_mul_div_comm]
  have h : ∑ z ∈ off (a ∪ b) x, numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) ⟨0,deg_const _ _⟩))
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) (pol _ _)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le
      have eq := weighted_valid hr hv N g x
      rw [hd,he,e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [← eq,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [frac,signed]
      change _ = cond (P s) a d z * (cond (P s) b ∅ z * (_ / marg (P s) (insert t (a ∪ b)) z))
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (mul_pos (positive_margin _ _ _) (positive_margin _ _ _))
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [frac,ep] at h
  exact h

-- A set of marked tables, connected by arrows whose tails are outside
-- the conditioning set A. Each of these arrows will get an independent sign.
structure Network (G : Graph (Fin n)) (A : Finset (Fin n)) (t y : Fin n) where
  H : Finset (Fin n)
  E : Finset (Fin n × Fin n)
  start : y ∈ H
  edge : ∀ e ∈ E, e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  exit : ∀ i ∈ H, i ∉ A → i ≠ y → ∃ j, (i,j) ∈ E
  connected : ∀ S ⊆ H, y ∈ S → (∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S) → S = H

private noncomputable def signs (E : Finset (Fin n × Fin n))
    (bit : Fin n → Fin n → ℝ) (i : Fin n) :=
    ∏ e ∈ E, ((if i = e.1 then bit e.1 e.2 else (1 : ℝ)) *
               (if i = e.2 then bit e.1 e.2 else (1 : ℝ)))

private theorem signs_prod (E : Finset (Fin n × Fin n))
    (bit : Fin n → Fin n → ℝ) (S : Finset (Fin n)) :
    (∏ i ∈ S, signs E bit i) =
    ∏ e ∈ E, ((if e.1 ∈ S then bit e.1 e.2 else (1 : ℝ)) *
               (if e.2 ∈ S then bit e.1 e.2 else (1 : ℝ))) := by
  unfold signs
  rw [prod_comm]
  simp only [prod_mul_distrib,prod_ite_eq']

private theorem sign_cut {E : Finset (Fin n × Fin n)}
    {bit bit' : Fin n → Fin n → ℝ} {i j : Fin n} (S : Finset (Fin n))
    (e : (i,j) ∈ E) (cut : ¬ (i ∈ S ↔ j ∈ S))
    (diff : bit' i j = -bit i j)
    (same : ∀ a b, (a,b) ≠ (i,j) → bit' a b = bit a b) :
    (∏ k ∈ S, signs E bit' k) = -(∏ k ∈ S, signs E bit k) := by
  rw [signs_prod,signs_prod,← mul_prod_erase _ _ e,← mul_prod_erase _ _ e]
  let z (b : Fin n → Fin n → ℝ) (u : Fin n × Fin n) :=
    (if u.1 ∈ S then b u.1 u.2 else 1) * (if u.2 ∈ S then b u.1 u.2 else 1)
  have eq : ∏ u ∈ E.erase (i,j), z bit' u = ∏ u ∈ E.erase (i,j), z bit u := by
    refine prod_congr rfl fun u hu => ?_
    unfold z
    rw [same _ _ (ne_of_mem_erase hu)]
  change z bit' (i,j) * (∏ u ∈ E.erase (i,j), z bit' u) =
    -(z bit (i,j) * (∏ u ∈ E.erase (i,j), z bit u))
  rw [eq,← neg_mul]
  congr 1
  simp only [z,diff]
  split_ifs <;> first | ring1 | tauto

private abbrev Shade (n : ℕ) := Fin n → Bool
private abbrev Colors (n m : ℕ) := Fin (Fintype.card (Fin m × Shade n))

variable {m : ℕ}
private noncomputable def paint (n m : ℕ) := Fintype.equivFin (Fin m × Shade n)
private noncomputable def core (v : Colors n m) : Fin m := ((paint n m).symm v).1
private noncomputable def tint (v : Colors n m) (j : Fin n) : ℝ :=
  if ((paint n m).symm v).2 j then 1 else -1
private noncomputable def toggle (v : Colors n m) (j : Fin n) : Colors n m :=
  let z := (paint n m).symm v
  paint n m (z.1, Function.update z.2 j (!z.2 j))
private theorem toggled (v : Colors n m) (j : Fin n) :
    toggle (toggle v j) j = v ∧ core (toggle v j) = core v ∧
    tint (toggle v j) j = -tint v j ∧
    (∀ i, i ≠ j → tint (toggle v j) i = tint v i) := by
  simp only [toggle,core,tint,Equiv.symm_apply_apply,Function.update_self,
    Function.update_idem,Bool.not_not,Function.update_eq_self,Prod.mk.eta,
    Equiv.apply_symm_apply,true_and]
  constructor
  · cases ((paint n m).symm v).2 j <;> simp
  intro i hi
  rw [Function.update_of_ne hi]

private abbrev Scene (n m : ℕ) := Fin n → Colors n m

private noncomputable def reverseBit (w : Scene n m) (i j : Fin n) : Scene n m :=
  Function.update w i (toggle (w i) j)

private theorem reverse_prop (w : Scene n m) (i j : Fin n) :
    reverseBit (reverseBit w i j) i j = w ∧ core ∘ reverseBit w i j = core ∘ w ∧
    tint (reverseBit w i j i) j = -tint (w i) j ∧
    (∀ a b, (a,b) ≠ (i,j) → tint (reverseBit w i j a) b = tint (w a) b) := by
  have h := toggled (w i) j
  simp only [reverseBit,Function.update_self,Function.update_idem,h.1,Function.update_eq_self]
  refine ⟨trivial,?_,h.2.2.1,?_⟩
  · funext a
    by_cases e : a = i
    · subst a; simp [h.2.1]
    simp [e]
  intro a b ne
  by_cases e : a = i
  · subst a
    rw [Function.update_self]
    exact h.2.2.2 b (fun e => ne (by rw [e]))
  rw [Function.update_of_ne e]

private theorem vanish {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (u : ι → ι) (inv : ∀ w, u (u w) = w) (mem : ∀ w ∈ s, u w ∈ s)
    (neg : ∀ w, f (u w) = -f w) : ∑ w ∈ s, f w = 0 := by
  apply sum_involution (fun w _ => u w)
  · intro w _; rw [neg]; ring
  · intro w _ h e
    have he := neg w
    rw [e] at he
    exact h (by linarith)
  · exact mem
  · exact fun w _ => inv w

private noncomputable def marked (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (i : Fin n) (w : Scene n m) : ℝ :=
  if i ∈ N.H then K i (core ∘ w) *
    ((if i = y then tint (w y) y else 1) * signs N.E (tint ∘ w) i) else 0

private theorem marked_prod (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (S : Finset (Fin n)) (hs : S ⊆ N.H)
    (w : Scene n m) :
    (∏ i ∈ S, marked N K i w) = (∏ i ∈ S, K i (core ∘ w)) *
    ((if y ∈ S then tint (w y) y else 1) * ∏ i ∈ S, signs N.E (tint ∘ w) i) := by
  unfold marked
  rw [prod_congr rfl (fun i hi => ite_eq_left (hs hi))]
  simp only [prod_mul_distrib,prod_ite_eq']

private theorem marked_all (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (w : Scene n m) :
    tint (w y) y * (∏ i ∈ N.H, marked N K i w) = ∏ i ∈ N.H, K i (core ∘ w) := by
  have sq (a b : Fin n) : tint (w a) b * tint (w a) b = 1 := by
    unfold tint; split <;> norm_num
  rw [marked_prod N K _ Subset.rfl,ite_eq_left N.start, signs_prod]
  have eq : (∏ e ∈ N.E,
    ((if e.1 ∈ N.H then tint (w e.1) e.2 else 1) *
    (if e.2 ∈ N.H then tint (w e.1) e.2 else 1))) = 1 := by
    apply prod_eq_one
    intro e he
    rw [ite_eq_left (N.edge e he).1,ite_eq_left (N.edge e he).2.1,sq]
  simp only [Function.comp_apply,eq,mul_one]
  rw [mul_left_comm, sq, mul_one]

private theorem not_loop (hG : Acyclic G) (N : Network G A t y) (i : Fin n) :
    (i,i) ∉ N.E := by
  obtain ⟨r,hr⟩ := hG
  exact fun h => lt_irrefl _ (hr i i (N.edge _ h).2.2.2)

private theorem marked_zero (hG : Acyclic G) (hy : y ∉ A)
    (N : Network G A t y) (K : Fin n → (Fin n → Fin m) → ℝ)
    (S : Finset (Fin n)) (ne : S ≠ N.H)
    (D : Finset (Scene n m)) (P : Scene n m → ℝ)
    (hD : ∀ i ∉ A, i ∈ N.H → ∀ j w, w ∈ D → reverseBit w i j ∈ D)
    (hP : ∀ i ∉ A, i ∈ N.H → ∀ j w, P (reverseBit w i j) = P w) :
    ∑ w ∈ D, tint (w y) y * P w * ∏ i ∈ S, marked N K i w = 0 := by
  classical
  by_cases sub : S ⊆ N.H
  case neg =>
    obtain ⟨i,hi,ni⟩ := not_subset.mp sub
    exact sum_eq_zero fun w _ => by rw [prod_eq_zero hi (by simp [marked,ni]),mul_zero]
  have nt (i) (h : i ∈ N.H) := h
  by_cases ys : y ∈ S
  · have h : ∃ e ∈ N.E, ¬ (e.1 ∈ S ↔ e.2 ∈ S) := by
      by_contra hn
      exact ne (N.connected _ sub ys fun e he => by_contra fun n => hn ⟨e,he,n⟩)
    obtain ⟨⟨i,j⟩,e,cut⟩ := h
    have ia : i ∉ A := (N.edge _ e).2.2.1
    have it : i ∈ N.H := nt i (N.edge _ e).1
    apply vanish D _ (fun w => reverseBit w i j) (fun w => (reverse_prop w i j).1) (hD i ia it j)
    intro w
    have r := reverse_prop w i j
    have yy : (y,y) ≠ (i,j) := fun h => not_loop hG N y (h.symm ▸ e)
    rw [marked_prod _ _ _ sub,marked_prod N K S sub w, hP i ia it, r.2.1, r.2.2.2 _ _ yy,
      sign_cut (bit' := tint ∘ reverseBit w i j) (bit := tint ∘ w) S e cut r.2.2.1 r.2.2.2]
    ring
  · have yt := nt y N.start
    apply vanish D _ (fun w => reverseBit w y y) (fun w => (reverse_prop w y y).1) (hD y hy yt y)
    intro w
    have r := reverse_prop w y y
    rw [marked_prod _ _ _ sub,marked_prod N K S sub w, hP y hy yt, r.2.1, r.2.2.1,ite_eq_right ys]
    have eq (i : Fin n) : signs N.E (tint ∘ reverseBit w y y) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      have h : (e.1,e.2) ≠ (y,y) := fun h => not_loop hG N y (h ▸ he)
      simp only [Function.comp_apply,r.2.2.2 _ _ h]
    simp only [eq,ys,ite_false]
    ring

private theorem marked_local (N : Network G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (i : Fin n) (w w' : Scene n m) (h : ∀ j ∈ insert i (G i), w j = w' j) :
    marked N K i w = marked N K i w' := by
  have s : signs N.E (tint ∘ w) i = signs N.E (tint ∘ w') i := by
    apply prod_congr rfl
    intro e he
    by_cases ei : i = e.1
    · rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert.mpr (Or.inl ei.symm))]
    by_cases ej : i = e.2
    · subst i
      rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert_of_mem (N.edge _ he).2.2.2)]
    simp [ei,ej]
  unfold marked
  rw [s,loc i (core ∘ w) (core ∘ w') (fun j hj => congrArg core (h j hj))]
  by_cases e : i = y
  · subst i; rw [h y (mem_insert_self _ _)]
  simp [e]

private theorem marked_bound (N : Network G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
    (bound : ∀ i w, |K i w| ≤ 1) (i : Fin n) (w : Scene n m) :
    -1 ≤ marked N K i w := by
  have abs (a b : Fin n) : |tint (w a) b| = 1 := by
    unfold tint; split <;> norm_num
  apply (abs_le.mp (show |marked N K i w| ≤ 1 from ?_)).1
  unfold marked
  split
  · rw [abs_mul,abs_mul]
    have h : |signs N.E (tint ∘ w) i| = 1 := by
      unfold signs
      rw [show ∀ (s : Finset (Fin n × Fin n)) (f : Fin n × Fin n → ℝ), |∏ i ∈ s, f i| = ∏ i ∈ s, |f i| by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s h ih => rw [prod_insert h,prod_insert h,abs_mul,ih]]
      apply prod_eq_one
      intro e _
      rw [abs_mul]
      split_ifs <;> simp [abs]
    rw [h]
    split <;> simpa [abs] using bound i (core ∘ w)
  · simp

private noncomputable def wide (M : Model G (fun _ => Fin m)) :
    Model G (fun _ => Colors n m) where
  cpt i w v := M.cpt i (core ∘ w) (core v) / Fintype.card (Shade n)
  local_ i w w' h := by rw [M.local_ _ (core ∘ w) (core ∘ w') (fun j hj => congrArg core (h j hj))]
  pos i w v := div_pos (M.pos _ _ _) (Nat.cast_pos.mpr Fintype.card_pos)
  norm i w := by
    rw [← (paint n m).sum_comp, Fintype.sum_prod_type]
    have h : (Fintype.card (Shade n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    simp only [core,Equiv.symm_apply_apply,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ h,M.norm]

private theorem core_update (w : Scene n m) (i : Fin n) (v : Colors n m) :
    core ∘ Function.update w i v = Function.update (core ∘ w) i (core v) := by
  funext j
  by_cases e : j = i <;> simp [e]

private theorem marked_norm (hG : Acyclic G) (N : Network G A t y)
    (M : Model G (fun _ => Fin m)) (K : Fin n → (Fin n → Fin m) → ℝ)
    (norm : ∀ i ∈ N.H, i ∈ A → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0)
    (i : Fin n) (w : Scene n m) :
    ∑ v, (wide M).cpt i w v * marked N K i (Function.update w i v) = 0 := by
  classical
  by_cases hi : i ∈ N.H
  case neg => simp [marked,hi]
  by_cases ha : i ∈ A ∧ i ≠ y
  · have sig (v) : signs N.E (tint ∘ Function.update w i v) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      have ni : e.1 ≠ i := ne_of_mem_of_not_mem ha.1 (N.edge e he).2.2.1 |>.symm
      simp only [Function.comp_apply,Function.update_of_ne ni]
    simp only [marked,ite_eq_left hi,ite_eq_right ha.2,sig,wide,one_mul,core_update]
    rw [← (paint n m).sum_comp,Fintype.sum_prod_type]
    simp only [core,Equiv.symm_apply_apply,sum_const,card_univ,nsmul_eq_mul]
    have nn := norm i hi ha.1 (core ∘ w)
    have hs : (Fintype.card (Shade n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    rw [← zero_mul (signs N.E (tint ∘ w) i),← nn,sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hs]
  obtain ⟨j,hj⟩ : ∃ j, (i = y ∧ j = y) ∨ ((i,j) ∈ N.E ∧ i ≠ y) := by
    by_cases e : i = y
    · exact ⟨y,Or.inl ⟨e,rfl⟩⟩
    obtain ⟨j,h⟩ := N.exit i hi (fun h => ha ⟨h,e⟩) e
    exact ⟨j,Or.inr ⟨h,e⟩⟩
  apply vanish _ _ (fun v => toggle v j) (fun v => (toggled v j).1) (fun _ _ => mem_univ _)
  intro v
  let z := Function.update w i v
  have eq : Function.update w i (toggle v j) = reverseBit z i j := by simp [reverseBit,z]
  have h := reverse_prop z i j
  have wideeq : (wide M).cpt i w (toggle v j) = (wide M).cpt i w v := by
    simp only [wide,(toggled v j).2.1]
  rw [wideeq,eq]
  change _ = -(_ * marked N K i z)
  simp only [marked,ite_eq_left hi,h.2.1]
  rcases hj with ⟨rfl,rfl⟩|⟨e,iy⟩
  · have sig : signs N.E (tint ∘ reverseBit z j j) j = signs N.E (tint ∘ z) j := by
      apply prod_congr rfl
      intro a he
      have ne : (a.1,a.2) ≠ (j,j) := fun h => not_loop hG N j (h ▸ he)
      simp only [Function.comp_apply,h.2.2.2 _ _ ne]
    rw [sig]; simp [h.2.2.1]
  · have ji : j ≠ i := fun e' => not_loop hG N i (e' ▸ e)
    have sig := sign_cut (bit' := tint ∘ reverseBit z i j) (bit := tint ∘ z) {i} e
      (by simp [ji]) h.2.2.1 h.2.2.2
    rw [prod_singleton,prod_singleton] at sig
    simp [iy,sig]

private noncomputable def tagSet (S : Finset (Fin n)) : Finset (Fin n → Shade n) :=
  univ.filter fun b => ∀ i ∈ S, b i = fun _ => false

private theorem expand_sum (S : Finset (Fin n)) (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ agree S x, f (core ∘ z)) =
      ((tagSet S).card : ℝ) * marg f S (core ∘ x) := by
  classical
  let enc := paint n m
  let tag (z : Scene n m) (i : Fin n) := (enc.symm (z i)).2
  let pack (w : Fin n → Fin m) (b : Fin n → Shade n) (i : Fin n) :=
    enc (w i,if i ∈ S then tag x i else b i)
  let unpack (z : Scene n m) (i : Fin n) := if i ∈ S then (fun _ => false) else tag z i
  have cp (w b) : core ∘ pack w b = w := by funext i; simp [core,pack,enc]
  rw [marg_eq_agree,← nsmul_eq_mul,← sum_const,← sum_product']
  apply sum_nbij' (fun z => (unpack z,core ∘ z)) (fun p => pack p.2 p.1)
  · intro z hz
    refine mem_product.mpr ⟨by simp [tagSet,unpack]; intros; simp_all,?_⟩
    exact mem_agree.mpr fun i hi => congrArg core (mem_agree.mp hz i hi)
  · intro p hp
    refine mem_agree.mpr fun i hi => ?_
    have h : p.2 i = core (x i) := mem_agree.mp (mem_product.mp hp).2 _ hi
    simp [pack,h,hi,tag,core,enc]
  · intro z hz
    funext i
    by_cases h : i ∈ S
    · simp [pack,h,tag,core,enc,mem_agree.mp hz i h]
    · simp [pack,h,tag,core,enc,unpack]
  · intro p hp
    refine Prod.ext ?_ (cp _ _)
    funext i
    have ht := (mem_product.mp hp).1
    simp only [tagSet,mem_filter,mem_univ,true_and] at ht
    by_cases h : i ∈ S
    · exact (ite_eq_left h).trans (ht i h).symm
    simp [unpack,tag,pack,h]
  · intro z _; rfl

private theorem wide_marg (M : Model G (fun _ => Fin m)) (S : Finset (Fin n))
    (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    marg (fun z => (wide M).joint z * f (core ∘ z)) S x =
      ((tagSet S).card / (Fintype.card (Shade n) : ℝ)^n) *
      marg (fun z => M.joint z * f z) S (core ∘ x) := by
  rw [marg_eq_agree,div_mul_eq_mul_div,← expand_sum, sum_div]
  apply sum_congr rfl
  intro w _
  simp only [wide,Model.joint,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,div_mul_eq_mul_div]
  rfl

private theorem expand_off (S : Finset (Fin n)) (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ off S x, f (core ∘ z)) =
      ((tagSet Sᶜ).card : ℝ) * ∑ z ∈ off S (core ∘ x), f z := by
  have h := expand_sum Sᶜ x f
  simpa [agree,off,marg] using h

private theorem projected_do (hG : Acyclic G) (M : Model G (fun _ => Fin m))
    (x : Scene n m) (D : Finset (Fin n)) (f : (Fin n → Fin m) → ℝ) :
    (∑ z, (wide M).doJoint D x z * f (core ∘ z)) =
      ∑ z, M.doJoint D (core ∘ x) z * f z := by
  let W := univ \ D
  let c := (tagSet D).card / (Fintype.card (Shade n) : ℝ)^W.card
  have expand (g : (Fin n → Fin m) → ℝ) :
      (∑ z, (wide M).doJoint D x z * g (core ∘ z)) =
        c * ∑ z, M.doJoint D (core ∘ x) z * g z := by
    let h (z : Fin n → Fin m) := (∏ i ∈ W, M.cpt i z (z i)) * g z
    have eq : (∑ z, M.doJoint D (core ∘ x) z * g z) = marg h D (core ∘ x) := by
      simp only [Model.doJoint,marg,h,W,sum_filter,ite_mul,zero_mul]
    rw [eq]
    unfold c
    rw [div_mul_eq_mul_div,← expand_sum,sum_div]
    simp only [wide,Model.doJoint,prod_div_distrib,prod_const,agree,sum_filter,h,W,
      ite_mul,zero_mul,div_mul_eq_mul_div]
    rfl
  have one := expand (fun _ => 1)
  simp only [mul_one, Model.sum_doJoint _ hG] at one
  rw [expand,← one,one_mul]

private theorem projected_adjust (M : Model G (fun _ => Fin m))
    (x : Scene n m) (ha : t ∉ A) (hab : Disjoint A B) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ off (A ∪ B) x, cond (wide M).joint A {t} z *
      (cond (wide M).joint B ∅ z * f (core ∘ z))) =
    ∑ z ∈ off (A ∪ B) (core ∘ x), cond M.joint A {t} z *
      (cond M.joint B ∅ z * f z) := by
  let r (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n
  let c := (r (A ∪ {t}) / r {t}) * (r (B ∪ ∅) / r ∅) *
    (tagSet (A ∪ B)ᶜ).card
  have wc (z : Scene n m) (U V : Finset (Fin n)) :
      cond (wide M).joint U V z = r (U ∪ V) / r V * cond M.joint U V (core ∘ z) := by
    have e (S : Finset (Fin n)) : marg (wide M).joint S z = r S * marg M.joint S (core ∘ z) := by
      simpa only [mul_one] using wide_marg M S z (fun _ => 1)
    rw [cond,cond,e,e,div_mul_div_comm]
  have expand (g : (Fin n → Fin m) → ℝ) :
      (∑ z ∈ off (A ∪ B) x, cond (wide M).joint A {t} z *
        (cond (wide M).joint B ∅ z * g (core ∘ z))) =
      c * ∑ z ∈ off (A ∪ B) (core ∘ x), cond M.joint A {t} z *
        (cond M.joint B ∅ z * g z) := by
    unfold c
    rw [mul_assoc _ ((tagSet (A ∪ B)ᶜ).card : ℝ),← expand_off, mul_sum]
    apply sum_congr rfl
    intro z _
    rw [wc,wc]
    ring
  have one := expand (fun _ => 1)
  simp only [mul_one,weight_sum _ (joint_pos _) ha hab] at one
  rw [expand,← one,one_mul]

/-- A family of necessary moment identities, indexed by connected sets
of tables in the outcome component. K is arbitrary on internal nodes
and conditionally centered at the marked nodes in V. If the treatment
is marked, the corresponding term under intervention is zero. -/
theorem network_identity (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ (insert t (R 2 ∪ R 3)) → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) {t} z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (insert t (R 2 ∪ R 3)) z /
        marg M.joint (insert t (R 2 ∪ R 3)) z))) =

      if t ∈ N.H then 0 else ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w := by
  classical
  obtain ⟨ty,ta,_,ya',yb,ab⟩ := apart hr
  have ya : y ∉ (insert t (R 2 ∪ R 3)) := by simp [Ne.symm ty,ya',yb]
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := marked N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply marked_local N loc
    intro j hj
    by_cases e : j = i
    · subst j; simp
    rw [Function.update_of_ne e,Function.update_of_ne e,h j ((mem_insert.mp hj).resolve_left e)]
  have inv (i j : Fin n) (w : Scene n m) (a : Fin n) :
      (wide M).cpt a (reverseBit w i j) (reverseBit w i j a) = (wide M).cpt a w (w a) := by
    have e := (reverse_prop w i j).2.1
    have h : core (reverseBit w i j a) = core (w a) := congrFun e a
    simp only [wide,e,h]
  have zero (S : Finset (Fin n)) (ne : S ≠ N.H) (v : Scene n m) :
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2 ∪ R 3)) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)

  let D : Finset (Fin n) := {t}
  have hd (W : Model G (fun _ => Colors n m)) :
      (∑ w, g (w y) * W.doJoint {t} z w) = ∑ w, g (w y) * W.doJoint D z w := rfl
  have target (S : Finset (Fin n)) (_ : Disjoint S D) (ne : S ≠ N.H) :
      ∑ w, g (w y) * (wide M).doJoint D z w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S ne _ _ (fun _ _ _ _ _ _ => mem_univ _)
    intro i ni it j w
    have h : (∀ a ∈ D, reverseBit w i j a = z a) ↔ ∀ a ∈ D, w a = z a :=
      forall₂_congr fun a ha => by
        rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ D from fun h => ni (mem_insert.mpr (Or.inl (mem_singleton.mp h)))))]
    simp only [Model.doJoint,h,inv]
    split <;> rfl
  have e := test_transfer hr hv (wide M) g z N.H L ll (marked_norm hG N M K norm)
    (fun i w v => marked_bound N bound i _) D hd zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,marked_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) (insert t (R 2 ∪ R 3)) u / marg (wide M).joint (insert t (R 2 ∪ R 3)) u =
        marg (fun w => M.joint w * k w) (insert t (R 2 ∪ R 3)) (core ∘ u) / marg M.joint (insert t (R 2 ∪ R 3)) (core ∘ u) := by
    have h := wide_marg M (insert t (R 2 ∪ R 3)) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio,projected_do hG] at e
  rw [projected_adjust M z ta ab (fun v => marg (fun w => M.joint w * k w) (insert t (R 2 ∪ R 3)) v /
    marg M.joint (insert t (R 2 ∪ R 3)) v),zx] at e

  simpa only [D,disjoint_singleton_right,ite_not] using e
-- Products of tests permit a different coordinate to center each marked row.
private abbrev Vec (n m : ℕ) := Fin n → Fin m

private structure Test (G : Graph (Fin n)) where
  k : ℕ
  M : Model G (fun _ => Fin k)
  x : Vec n k
  K : Fin n → Vec n k → ℝ
  loc : ∀ i z w, (∀ j ∈ insert i (G i), z j = w j) → K i z = K i w
  bd : ∀ i z, |K i z| ≤ 1

private def Center (P : Test G) (a : Fin n) :=
  ∀ z, ∑ v, P.M.cpt a z v * P.K a (Function.update z a v) = 0

private noncomputable def lhsV (H A B : Finset (Fin n)) (t : Fin n) (P : Test G) :=
  ∑ z ∈ off (A ∪ B) P.x, cond P.M.joint A {t} z * (cond P.M.joint B ∅ z *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) (insert t (A ∪ B)) z / marg P.M.joint (insert t (A ∪ B)) z))

private noncomputable def rhsV (H D : Finset (Fin n)) (P : Test G) :=
  ∑ w, P.M.doJoint D P.x w * ∏ i ∈ H, P.K i w

private noncomputable def zipVal (m k : ℕ) := Fintype.equivFin (Fin m × Fin k)
private abbrev Zip (m k : ℕ) := Fin (Fintype.card (Fin m × Fin k))
variable {k : ℕ}

private noncomputable def fstV (w : Fin n → Zip m k) : Vec n m :=
  fun i => ((zipVal m k).symm (w i)).1
private noncomputable def sndV (w : Fin n → Zip m k) : Vec n k :=
  fun i => ((zipVal m k).symm (w i)).2
private noncomputable def zipV (u : Vec n m) (v : Vec n k) : Fin n → Zip m k :=
  fun i => zipVal m k (u i,v i)

private theorem fz (u : Vec n m) (v : Vec n k) : fstV (zipV u v) = u := by
  funext i; simp [fstV,zipV]
private theorem sz (u : Vec n m) (v : Vec n k) : sndV (zipV u v) = v := by
  funext i; simp [sndV,zipV]

private theorem zipSum (x : Fin n → Zip m k) (S : Finset (Fin n))
    (f : Vec n m → ℝ) (g : Vec n k → ℝ) :
    marg (fun w => f (fstV w) * g (sndV w)) S x =
    marg f S (fstV x) * marg g S (sndV x) := by
  simp only [marg_eq_agree, sum_mul_sum]
  rw [← sum_product']
  symm
  apply sum_nbij' (fun z => zipV z.1 z.2) (fun w => (fstV w,sndV w))
  · rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := mem_product.mp h; dsimp only at hu hv
    refine mem_agree.mpr fun i hi => ?_
    simp only [zipV,mem_agree.mp hu i hi,mem_agree.mp hv i hi,fstV,sndV,
      Prod.mk.eta,Equiv.apply_symm_apply]
  · intro w h
    refine mem_product.mpr ⟨mem_agree.mpr ?_,mem_agree.mpr ?_⟩ <;>
      intro i hi <;> simp [fstV,sndV,mem_agree.mp h i hi]
  · rintro ⟨u,v⟩ _
    simp [fz,sz]
  · intro w _
    funext i; simp [zipV,fstV,sndV]
  · rintro ⟨u,v⟩ _
    simp [fz,sz]

private theorem zipOne (f : Fin m → ℝ) (g : Fin k → ℝ) :
    (∑ v : Zip m k, f ((zipVal m k).symm v).1 * g ((zipVal m k).symm v).2) =
    (∑ v, f v) * ∑ v, g v := by
  rw [← Equiv.sum_comp (zipVal m k)]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,← mul_sum,← sum_mul]

private noncomputable abbrev pairTest (P Q : Test G) : Test G where
  k := Fintype.card (Fin P.k × Fin Q.k)
  M := {
    cpt := fun i z v => P.M.cpt i (fstV z) ((zipVal P.k Q.k).symm v).1 *
      Q.M.cpt i (sndV z) ((zipVal P.k Q.k).symm v).2
    local_ := by
      intro i z w h
      rw [P.M.local_ i (fstV z) (fstV w) (by intro j hj; simp [fstV,h j hj]),
        Q.M.local_ i (sndV z) (sndV w) (by intro j hj; simp [sndV,h j hj])]
    pos := fun _ _ _ => mul_pos (P.M.pos _ _ _) (Q.M.pos _ _ _)
    norm := by
      intro i z
      rw [zipOne, P.M.norm,Q.M.norm,one_mul]
  }
  x := zipV P.x Q.x
  K := fun i z => P.K i (fstV z) * Q.K i (sndV z)
  loc := by
    intro i z w h
    rw [P.loc i (fstV z) (fstV w) (by intro j hj; simp [fstV,h j hj]),
      Q.loc i (sndV z) (sndV w) (by intro j hj; simp [sndV,h j hj])]
  bd := by
    intro i z
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (P.bd _ _)).trans (Q.bd _ _)

private theorem pair_center (P Q : Test G) (a) (h : Center P a ∨ Center Q a) :
    Center (pairTest P Q) a := by
  intro z
  change Fin n → Zip P.k Q.k at z
  have ef (v : Zip P.k Q.k) :
      fstV (Function.update z a v) =
      Function.update (fstV z) a ((zipVal P.k Q.k).symm v).1 := by
    funext j
    by_cases hj : j = a <;> simp [hj,fstV]
  have eg (v : Zip P.k Q.k) :
      sndV (Function.update z a v) =
      Function.update (sndV z) a ((zipVal P.k Q.k).symm v).2 := by
    funext j
    by_cases hj : j = a <;> simp [hj,sndV]
  simp only [pairTest,ef,eg]
  refine Eq.trans ?_ ((zipOne
    (fun v => P.M.cpt a (fstV z) v * P.K a (Function.update (fstV z) a v))
    (fun v => Q.M.cpt a (sndV z) v * Q.K a (Function.update (sndV z) a v))).trans ?_)
  · apply sum_congr rfl; intros; ring
  rcases h with h|h
  · rw [h,zero_mul]
  · rw [h,mul_zero]

private theorem pair_lhs (P Q : Test G) (H : Finset (Fin n)) :
    lhsV H A B t (pairTest P Q) = lhsV H A B t P * lhsV H A B t Q := by
  let f (U : Test G) (z : Vec n U.k) :=
    cond U.M.joint A {t} z * (cond U.M.joint B ∅ z *
      (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) (insert t (A ∪ B)) z / marg U.M.joint (insert t (A ∪ B)) z))
  have e (U : Test G) : lhsV H A B t U = marg (f U) (A ∪ B)ᶜ U.x := by
    unfold lhsV marg off
    simp [f,marg]
  have val (w : Fin n → Zip P.k Q.k) :
      (pairTest P Q).M.joint w = P.M.joint (fstV w) * Q.M.joint (sndV w) := by
    simp only [Model.joint,prod_mul_distrib,fstV,sndV]
  have mv (S) (w : Fin n → Zip P.k Q.k) :
      marg (pairTest P Q).M.joint S w =
      marg P.M.joint S (fstV w) * marg Q.M.joint S (sndV w) := by
    rw [← zipSum]
    exact congrArg (fun g => marg g S w) (funext val)
  have mk (w : Fin n → Zip P.k Q.k) :
      marg (fun z => (pairTest P Q).M.joint z * ∏ i ∈ H, (pairTest P Q).K i z) (insert t (A ∪ B)) w =
      marg (fun z => P.M.joint z * ∏ i ∈ H, P.K i z) (insert t (A ∪ B)) (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) (insert t (A ∪ B)) (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g (insert t (A ∪ B)) w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib]
    ring
  have eq : f (pairTest P Q) = fun z => f P (fstV z) * f Q (sndV z) := by
    funext z
    simp only [f,cond,mv,mk,← div_mul_div_comm]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

private theorem pair_rhs (P Q : Test G) (H D : Finset (Fin n)) :
    rhsV H D (pairTest P Q) = rhsV H D P * rhsV H D Q := by
  let g (U : Test G) (z : Vec n U.k) :=
    (∏ i ∈ univ \ D, U.M.cpt i z (z i)) * ∏ i ∈ H, U.K i z
  have e (U : Test G) : rhsV H D U = marg (g U) D U.x := by
    simp only [rhsV,Model.doJoint,marg,g,sum_filter,ite_mul,zero_mul]
  have eq : g (pairTest P Q) = fun z => g P (fstV z) * g Q (sndV z) := by
    funext z
    simp only [g,pairTest,prod_mul_distrib,fstV,sndV]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

private def Muted (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → lhsV H A B t P = 0

/- Products of models let us impose each centering condition in a separate
coordinate. Unless some single marked row always gives zero, cancellation
of the product yields the identity for arbitrary tests. -/
private theorem tensor_reduction (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (hn : ∀ a ∈ N.H ∩ (insert t (R 2 ∪ R 3)), ¬ Muted G N.H (R 2) (R 3) t a)
    (P : Test G) :
    lhsV N.H (R 2) (R 3) t P =
      if t ∈ N.H then 0 else rhsV N.H {t} P := by
  let L := lhsV (G := G) N.H (R 2) (R 3) t
  let J := fun U : Test G => if t ∈ N.H then 0 else rhsV N.H {t} U
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ (insert t (R 2 ∪ R 3))) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨P.k,P.M,P.x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,?_,by simp⟩
      have eq : L Q = 1 := by
        have h (x) : marg P.M.joint (insert t (R 2 ∪ R 3)) x / marg P.M.joint (insert t (R 2 ∪ R 3)) x = 1 :=
          div_self (positive_margin _ _ _).ne'
        simp only [L,Q,lhsV,prod_const_one,mul_one,h]
        exact weight_sum _ (joint_pos _) (apart hr).2.1 (apart hr).2.2.2.2.2 P.x
      exact eq ▸ one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [pair_lhs]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl
  have ok (U : Test G) (c : ∀ a ∈ N.H ∩ (insert t (R 2 ∪ R 3)), Center U a) : L U = J U :=
    network_identity hG hr hv N U.M U.x U.K U.loc U.bd
      (fun i hi ha => c i (mem_inter.mpr ⟨hi,ha⟩))
  have e := ok (pairTest P Q) fun a ha => pair_center P Q a (Or.inr (cq a ha))
  have eq := ok Q cq
  unfold L J at e eq
  rw [pair_lhs] at e
  by_cases ht : t ∈ N.H
  · simp only [ite_eq_left ht] at eq
    exact (nq eq).elim
  simp only [ite_eq_right ht, pair_rhs] at e eq ⊢
  rw [← eq] at e
  exact mul_right_cancel₀ nq e


end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
private abbrev State (n : ℕ) := Fin n → Fin 4
private theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

private abbrev Tables (n m : ℕ) := Fin n → (Fin n → Fin m) → Fin m → ℝ

private def LocalTables (G : Graph (Fin n)) (P : Tables n m) : Prop :=
  ∀ i w w', (∀ j ∈ G i, w j = w' j) → P i w = P i w'

private noncomputable def law (P : Tables n m) (w : Fin n → Fin m) : ℝ := ∏ i, P i w (w i)

private def Normal (G : Graph (Fin n)) (P : Tables n m) : Prop :=
  LocalTables G P ∧ (∀ i z v, 0 ≤ P i z v) ∧ ∀ i z, ∑ v, P i z v = 1

private noncomputable def segment (P Q : Tables n m) (s : ℝ) : Tables n m :=
  fun i z v => (1-s) * P i z v + s * Q i z v

private def Algebraic (f : Tables n m → ℝ) :=
  ∀ P Q, Pol (fun s => f (segment P Q s))

private theorem alg_margin (S : Finset (Fin n)) (x : Vec n m) :
    Algebraic (fun P => marg (law P) S x) := by
  intro P Q
  apply pol_sum _ (fun w s => law (segment P Q s) w)
  intro w
  apply pol_prod _ (fun i s => segment P Q s i w (w i))
  intro i
  refine ⟨1,fun _ => ⟨_,deg_const 0 (Q i w (w i) - P i w (w i)),?_⟩⟩
  intro s; unfold segment; ring

private theorem alg_mul {f g : Tables n m → ℝ} (hf : Algebraic f) (hg : Algebraic g) :
    Algebraic (fun P => f P * g P) :=
  fun _ _ => pol_mul (hf _ _) (hg _ _)

private theorem alg_sub {f g : Tables n m → ℝ} (hf : Algebraic f) (hg : Algebraic g) :
    Algebraic (fun P => f P - g P) := by
  intro P Q
  simpa only [neg_one_mul,sub_eq_add_neg] using
    pol_add (hf P Q) (pol_mul (show Pol (fun _ => -1) from ⟨0,deg_const 0 _⟩) (hg P Q))

private theorem pol_zero {f : ℝ → ℝ} (h : Pol f)
    (zero : ∀ x, 0 < x → x < 1 → f x = 0) : ∀ x, f x = 0 := by
  obtain ⟨k,h⟩ := h
  exact fun x => congrFun (deg_eq h (deg_const k 0) zero_lt_one zero) x

private theorem pol_cancel {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g)
    (h : ∀ x, f x * g x = 0) (h₀ : f 0 ≠ 0) : ∀ x, g x = 0 := by
  obtain ⟨k,hk⟩ := hg
  suffices aux : ∀ (k : ℕ) (g : ℝ → ℝ), Degree k g →
      (∀ x, f x * g x = 0) → ∀ x, g x = 0 from aux k g hk h
  intro l
  induction l with
  | zero =>
    intro g d z x
    rw [d x 0]
    exact (mul_eq_zero.mp (z 0)).resolve_left h₀
  | succ l ih =>
    intro g d z x
    obtain ⟨p,hp,e⟩ := d 0
    have gz := (mul_eq_zero.mp (z 0)).resolve_left h₀
    have eq (y) : g y = y * p y := by simpa [gz] using e y
    have pp : ∀ y, f y * p y = 0 := by
      apply pol_zero (pol_mul hf ⟨l,hp⟩)
      intro y hy _
      apply mul_left_cancel₀ hy.ne'
      rw [mul_left_comm,← eq,z,mul_zero]
    rw [eq, ih p hp pp, mul_zero]

private theorem algebraic_exists (hm : 0 < m) {ι : Type} (S : Finset ι)
    (f : ι → Tables n m → ℝ) (hf : ∀ i, Algebraic (f i))
    (wit : ∀ i ∈ S, ∃ P, Normal G P ∧ f i P ≠ 0) :
    ∃ M : Model G (fun _ => Fin m), ∀ i ∈ S, f i M.cpt ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    let M : Model G (fun _ => Fin m) := {
      cpt := fun _ _ _ => 1 / m
      local_ := by intros; rfl
      pos := by intros; exact one_div_pos.mpr hp
      norm := by intros; simp [hp.ne']
    }
    exact ⟨M,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨M,ok⟩ := ih (fun j hj => wit j (mem_insert_of_mem hj))
    obtain ⟨Q,⟨lq,pq,nq⟩,nzQ⟩ := wit i (mem_insert_self _ _)
    let F (s : ℝ) := ∏ j ∈ S, f j (segment M.cpt Q s)
    let g (s : ℝ) := f i (segment M.cpt Q s)
    have pf : Pol F := pol_prod _ _ (fun j => hf j M.cpt Q)
    have pg : Pol g := hf _ M.cpt Q
    have nz : F 0 ≠ 0 := by
      have e : segment M.cpt Q 0 = M.cpt := by funext i w v; simp [segment]
      unfold F; rw [e]
      exact prod_ne_zero_iff.mpr ok
    have ng : g 1 ≠ 0 := by
      have e : segment M.cpt Q 1 = Q := by funext i w v; simp [segment]
      unfold g; rw [e]; exact nzQ
    by_contra h
    apply ng
    refine pol_cancel pf pg (pol_zero (pol_mul pf pg) ?_) nz 1
    intro s hs he
    let W : Model G (fun _ => Fin m) := {
      cpt := segment M.cpt Q s
      local_ := by intro i w z e; funext v; simp only [segment,M.local_ i w z e,lq i w z e]
      pos := fun j w v => add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr he) (M.pos _ _ _)) (mul_nonneg hs.le (pq _ _ _))
      norm := by
        intro j w
        simp only [segment,sum_add_distrib,← mul_sum,M.norm,nq]
        ring
    }
    by_contra hn
    apply h
    refine ⟨W,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact right_ne_zero_of_mul hn
    exact prod_ne_zero_iff.mp (show F s ≠ 0 from left_ne_zero_of_mul hn) _ hj

private theorem colored_support {X Y Z : Finset (Fin n)} (yz : Disjoint Y Z) (h : ¬ DSep G X Y Z)
    (x u d : Vec n m) (dv : ∀ i, d i ≠ x i ∧ d i ≠ u i)
    (dif : ∀ i ∉ Z, x i ≠ u i) :
    ∃ P : Tables n m, Normal G P ∧
      0 < law P x ∧ 0 < law P u ∧
      ∀ w, (∀ i ∈ X, w i = x i) → (∀ i ∈ Y, w i = u i) →
        (∀ i ∈ Z, w i = x i ∨ w i = u i) →
        marg (law P) (X ∪ Y ∪ Z) w = 0 := by
  classical
  let ok (i : Fin n) (w : Vec n m) (v : Fin m) :=
    v = d i ∨ (v = x i ∧ ∀ j ∈ G i, w j = x j) ∨
      (v = u i ∧ ∀ j ∈ G i, w j = u j)
  let f (i w v) : ℝ := if ok i w v then 1 else 0
  let c (i w) := ∑ v, f i w v
  let P : Tables n m := fun i w v => f i w v / c i w
  have nn (i w v) : 0 ≤ f i w v := by unfold f; split <;> simp
  have cp (i w) : 0 < c i w := by
    apply lt_of_lt_of_le _ (single_le_sum (f := f i w) (fun _ _ => nn _ _ _) (mem_univ (d i)))
    simp [f,ok]
  have norm : Normal G P := by
    refine ⟨?_,fun i w v => div_nonneg (nn _ _ _) (cp _ _).le,?_⟩
    · intro i w z he
      have e : f i w = f i z := by
        funext v
        have eq (s : Vec n m) : (∀ j ∈ G i, w j = s j) ↔ (∀ j ∈ G i, z j = s j) :=
          forall₂_congr fun j hj => by rw [he j hj]
        simp only [f,ok,eq]
      funext v
      simp only [P,c,e]
    · intro i z
      simp only [P,← sum_div]
      exact div_self (cp _ _).ne'
  have pos (w) (h : ∀ i, ok i w (w i)) : 0 < law P w :=
    prod_pos fun i _ => div_pos (by simp [f,h]) (cp _ _)
  refine ⟨P,norm,pos x (fun i => Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)),
    pos u (fun i => Or.inr (Or.inr ⟨rfl,fun _ _ => rfl⟩)),?_⟩
  intro w hx hy hz
  rw [marg_eq_agree]
  refine sum_eq_zero fun v hv => ?_
  have vw := mem_agree.mp hv
  have xx (i) (hi : i ∈ X) := (vw i (mem_union_left _ (mem_union_left _ hi))).trans (hx i hi)
  have yy (i) (hi : i ∈ Y) := (vw i (mem_union_left _ (mem_union_right _ hi))).trans (hy i hi)
  by_contra hn
  have fits (i) : ok i v (v i) := by
    by_contra he
    exact hn (prod_eq_zero (mem_univ i) (by simp [P,f,he]))
  have nd : ∀ i ∈ ancestors G (X ∪ Y ∪ Z), v i ≠ d i := by
    apply back_prop
    · intro i hi
      rcases mem_union.mp hi with h|h
      · rcases mem_union.mp h with h|h
        · rw [xx i h]; exact (dv i).1.symm
        rw [yy i h]; exact (dv i).2.symm
      rw [vw i (mem_union_right _ h)]
      exact (hz i h).elim (fun e => e.symm ▸ (dv i).1.symm) (fun e => e.symm ▸ (dv i).2.symm)
    intro i hi j hj
    rcases (fits i).resolve_left hi with h|h
    · rw [h.2 _ hj]; exact (dv j).1.symm
    rw [h.2 _ hj]; exact (dv j).2.symm
  apply h
  apply sep_coloring (fun i => i ∈ X ∨ (i ∉ Z ∧ v i = x i))
  · exact fun i hi => Or.inl hi
  · intro i hi
    rintro (hx|⟨nz,e⟩)
    · exact dif i (disjoint_left.mp yz hi) ((xx i hx).symm.trans (yy i hi))
    exact dif i nz (e.symm.trans (yy i hi))
  intro c hc i hi ni j hj nj
  have step (k) (_hk : k ∈ insert c (G c)) (nk : k ∉ Z) :
      (k ∈ X ∨ (k ∉ Z ∧ v k = x k)) ↔ v k = x k :=
    ⟨fun e => e.elim (xx k) And.right,fun e => Or.inr ⟨nk,e⟩⟩
  rw [step i hi ni,step j hj nj]
  have all (s : Vec n m) (h : v c = s c ∧ ∀ j ∈ G c, v j = s j) :
      ∀ k ∈ insert c (G c), v k = s k := by
    intro k hk
    rcases mem_insert.mp hk with rfl|e
    · exact h.1
    exact h.2 k e
  rcases (fits c).resolve_left (nd _ hc) with h|h
  · exact iff_of_true (all _ h _ hi) (all _ h _ hj)
  rw [all _ h _ hi,all _ h _ hj]
  exact iff_of_false (dif i ni).symm (dif j nj).symm

private theorem normal_law {P : Tables n m} (hn : Normal G P)
    {x : Vec n m} (hx : 0 < law P x) (S : Finset (Fin n)) :
    0 < marg (law P) S x :=
  marg_pos (fun w => prod_nonneg fun i _ => hn.2.1 i w _) S hx

private theorem contrast {X Y Z : Finset (Fin n)}
    (xy : Disjoint X Y) (_xz : Disjoint X Z) (yz : Disjoint Y Z)
    (h : ¬ DSep G X Y Z) :
    ∃ (P : Tables n 4) (w : State n), Normal G P ∧
      0 < marg (law P) (X ∪ Z) w ∧
      0 < marg (law P) (Y ∪ Z) w ∧
      marg (law P) (X ∪ Y ∪ Z) w = 0 := by
  let x : State n := fun _ => 0
  let u : State n := fun i => if i ∈ Z then 0 else 1
  let d : State n := fun _ => 3
  obtain ⟨P,np,px,pu,zero⟩ := colored_support yz h x u d
    (by intro i; simp [x,u,d]; split <;> decide)
    (by intro i ni; simp only [x,u,ite_eq_right ni]; decide)
  let w : State n := fun i => if i ∈ Y then 1 else 0
  have hx (i) (hi : i ∈ X) : w i = x i := ite_eq_right (disjoint_left.mp xy hi)
  have hy (i) (hi : i ∈ Y) : w i = u i := by simp [w,u,hi,disjoint_left.mp yz hi]
  have hz (i) (hi : i ∈ Z) : w i = x i := ite_eq_right (disjoint_right.mp yz hi)
  refine ⟨P,w,np,?_,?_,zero w hx hy (fun _ hi => Or.inl (hz _ hi))⟩
  · rw [marg_congr (law P) _ (z := w) (z' := x)
      (fun i hi => (mem_union.mp hi).elim (hx i) (hz i))]
    exact normal_law np px _
  rw [marg_congr (law P) _ (z := w) (z' := u)
    (fun i hi => (mem_union.mp hi).elim (hy i) (fun h => by simp [w,u,h,disjoint_right.mp yz h]))]
  exact normal_law np pu _

private theorem sub_ac {J : Graph (Fin n)} (hG : Acyclic G) (s : J.Sub G) : Acyclic J := by
  obtain ⟨r,h⟩ := hG
  exact ⟨r, fun i j e => h i j (s _ e)⟩

private theorem completeSep {X Y Z : Finset (Fin n)}
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (h : ∀ (M : Model G (fun _ => Fin 4)) (w : State n),
      cond M.joint X (Y ∪ Z) w = cond M.joint X Z w) : DSep G X Y Z := by
  by_contra ne
  obtain ⟨P,w,pn,l,r,z⟩ := contrast xy xz yz ne
  let f (Q : Tables n 4) :=
    marg (law Q) (X ∪ Y ∪ Z) w * marg (law Q) Z w -
    marg (law Q) (X ∪ Z) w * marg (law Q) (Y ∪ Z) w
  have a : Algebraic f :=
    alg_sub (alg_mul (alg_margin _ _) (alg_margin _ _)) (alg_mul (alg_margin _ _) (alg_margin _ _))
  obtain ⟨M,hm⟩ := algebraic_exists (G := G) (by decide : 0 < 4) ({0} : Finset ℕ)
    (fun _ => f) (fun _ => a) (fun _ _ => ⟨P,pn,by
      simp only [f,z,zero_mul,zero_sub,neg_ne_zero]; exact (mul_pos l r).ne'⟩)
  apply hm 0 (mem_singleton_self _)
  have eq := h M w
  rw [cond,cond,← union_assoc,div_eq_div_iff (positive_margin _ _ _).ne'
    (positive_margin _ _ _).ne'] at eq
  exact sub_eq_zero.mpr eq

private theorem moral_region (G : Graph (Fin n)) {X Y Z : Finset (Fin n)}
    (hd : DSep G X Y Z) :
    ∃ P : Fin n → Prop, (∀ i ∈ X, i ∉ Z → P i) ∧ (∀ i ∈ Y, i ∉ Z → ¬ P i) ∧
    (∀ c ∈ ancestors G (X ∪ Y ∪ Z),
     ∀ i ∈ insert c (G c), i ∉ Z → ∀ j ∈ insert c (G c), j ∉ Z → P i → P j) := by
  let S := ancestors G (X ∪ Y ∪ Z)
  let L := addNeighbours G S Z
  let R := L^[n] (X \ Z)
  have hr : L R = R := inflate_iterate_fixed L (fun _ => subset_union_left) _
  have hx : X \ Z ⊆ R := by
    have hh (k : ℕ) : X \ Z ⊆ L^[k] (X \ Z) := by
      induction k with
      | zero => exact Subset.rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans subset_union_left
    exact hh n
  have hy : Disjoint R (Y \ Z) := by simpa only [DSepDir, Fintype.card_fin] using hd.1
  refine ⟨fun i => i ∈ R,fun i h hz => hx (mem_sdiff.mpr ⟨h,hz⟩),
    fun i hi hz hr => disjoint_left.mp hy hr (mem_sdiff.mpr ⟨hi,hz⟩),?_⟩
  intro c hc i hi _ j hj jz hir
  by_cases he : i = j
  · exact he ▸ hir
  rw [← hr]
  simp only [L, addNeighbours, mem_union, mem_filter, mem_univ, true_and]
  have hu : insert c (G c) ⊆ S :=
    insert_subset hc (fun _ e => ancestors_parent_closed G _ hc e)
  refine Or.inr ⟨jz,i,hir,hu hi,hu hj,?_⟩
  rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
  · exact (he rfl).elim
  · exact Or.inl hj
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr ⟨c,hc,hi,hj⟩)

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}

private def scope (G : Graph (Fin n)) (H : Finset (Fin n)) :=
  H.biUnion fun c => insert c (G c)
private theorem in_scope {i : Fin n} : i ∈ scope G H ↔ ∃ c ∈ H, i ∈ insert c (G c) :=
  mem_biUnion
private theorem self_scope : H ⊆ scope G H :=
  fun i hi => in_scope.mpr ⟨i,hi,mem_insert_self _ _⟩

/- After multiplication by P(t), the change of weight from the joint
law to the formula is P(t,A) P(B) / P(V) on the slice with T fixed. -/
private noncomputable def bias (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (t : Fin n) (w : Vec n m) :=
  marg M.joint (insert t A) w * marg M.joint B w / marg M.joint (insert t (A ∪ B)) w

private theorem mass_identity (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (P : Test G) :
    marg P.M.joint {t} P.x * lhsV H A B t P =
    marg (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w) {t} P.x := by
  classical
  have dis : Disjoint (A ∪ B) ({t} : Finset _) := by simp [ta,tb]
  have splitM (f : Vec n P.k → ℝ) (S : Finset (Fin n)) (hs : t ∉ S) :
      ∑ z ∈ off S P.x, marg f (insert t S) z = marg f {t} P.x := by
    induction S using Finset.induction_on with
    | empty => simp [off_empty]
    | @insert a S ha ih =>
      obtain ⟨e,nt⟩ := not_or.mp (mt mem_insert.mpr hs)
      rw [sum_off_insert ha,insert_comm t a]
      simp only [sum_marg_insert f (show a ∉ insert t S by simp [ha,Ne.symm e]), ih nt]
  rw [← splitM (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w) (A ∪ B) (by simp [ta,tb]),lhsV,mul_sum]
  apply sum_congr rfl
  intro z hz
  let V := insert t (A ∪ B)
  have eq (w : Vec n P.k) (hw : w ∈ agree V z) : bias P.M A B t w = bias P.M A B t z := by
    have e (S : Finset (Fin n)) (s : S ⊆ V) : marg P.M.joint S w = marg P.M.joint S z :=
      marg_congr _ _ fun _ hi => mem_agree.mp hw _ (s hi)
    rw [bias,bias,e _ (insert_subset_insert _ subset_union_left),
      e B (subset_union_right.trans (subset_insert _ _)), e V Subset.rfl]
  have te : marg P.M.joint {t} P.x = marg P.M.joint {t} z :=
    marg_congr _ _ (by simp only [off,mem_filter] at hz; simpa using (hz.2 t (by simp [ta,tb])).symm)
  have norm : marg P.M.joint ∅ z = 1 := by
    rw [marg_empty,← P.M.doJoint_empty z,P.M.sum_doJoint hG]
  rw [marg_eq_agree (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w)]
  rw [sum_congr rfl (fun w hw => congrArg ((P.M.joint w * ∏ i ∈ H, P.K i w) * ·) (eq w hw)),
    ← sum_mul,← marg_eq_agree,te,cond,cond,union_empty,norm,div_one,union_comm A,singleton_union,
    ← mul_assoc,mul_div_cancel₀ _ (positive_margin _ _ _).ne']
  unfold V bias
  ring

private theorem sep_out {X Y Z : Finset (Fin n)}
    (sub : ∀ i j, j ∈ J i → i ∈ U ∧ j ∈ U)
    (u : X ⊆ U) (v : Disjoint Y U) : DSep J X Y Z := by
  refine sep_coloring (· ∈ U) (fun _ h => u h) (fun _ h => disjoint_left.mp v h) ?_
  intro c _ i hi _ j hj _
  have step (i) (hi : i ∈ insert c (J c)) : i ∈ U ↔ c ∈ U := by
    rcases mem_insert.mp hi with rfl|e
    · rfl
    exact iff_of_true (sub _ _ e).2 (sub _ _ e).1
  exact (step _ hi).trans (step _ hj).symm

private theorem bias_congr (hJ : Acyclic J) (M : Model J (fun _ => Fin m))
    (sub : ∀ i j, j ∈ J i → i ∈ U ∧ j ∈ U) (_tu : t ∈ U)
    (ab : Disjoint A B) (tb : t ∉ B)
    {x z : Vec n m} (e : ∀ i ∈ U, x i = z i) : bias M A B t x = bias M A B t z := by
  let L := insert t A
  have part (S : Finset (Fin n)) (w : Vec n m) :
      marg M.joint S w = marg M.joint (S ∩ U) w * marg M.joint (S \ U) w := by
    have ds : DSep J (S ∩ U) (S \ U) ∅ := sep_out sub inter_subset_right
      (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
    have h := globalMarkov hJ M ds w
    have norm : marg M.joint ∅ w = 1 := by rw [marg_empty,← M.doJoint_empty w,M.sum_doJoint hJ]
    rw [cond,cond,union_empty,union_empty,norm,div_one,show S ∩ U ∪ S \ U = S by ext; simp] at h
    exact (div_eq_iff (positive_margin _ _ _).ne').mp h
  have red (w : Vec n m) : bias M A B t w =
      marg M.joint (L ∩ U) w * marg M.joint (B ∩ U) w / marg M.joint ((L ∪ B) ∩ U) w := by
    have ds : DSep J (L \ U) (B \ U) ∅ := by
      apply sep_coloring (· ∈ L \ U) (fun _ h => h)
      · exact fun i hi hh => disjoint_left.mp (disjoint_insert_left.mpr ⟨tb,ab⟩)
          (mem_sdiff.mp hh).1 (mem_sdiff.mp hi).1
      intro c _ i hi _ j hj _
      have step (i) (hi : i ∈ insert c (J c)) : i ∈ L \ U ↔ c ∈ L \ U := by
        rcases mem_insert.mp hi with rfl|h
        · rfl
        exact iff_of_false (fun h' => (mem_sdiff.mp h').2 (sub _ _ h).2)
          (fun h' => (mem_sdiff.mp h').2 (sub _ _ h).1)
      exact (step _ hi).trans (step _ hj).symm
    have h := globalMarkov hJ M ds w
    have norm : marg M.joint ∅ w = 1 := by rw [marg_empty,← M.doJoint_empty w,M.sum_doJoint hJ]
    rw [cond,cond,union_empty,union_empty,norm,div_one,← union_sdiff_distrib] at h
    change marg M.joint L w * marg M.joint B w / marg M.joint (insert t (A ∪ B)) w = _
    rw [← insert_union,part L,part B,part (L ∪ B),(div_eq_iff (positive_margin _ _ _).ne').mp h,
      mul_mul_mul_comm, mul_div_mul_right _ _ (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)).ne']
  have f (S : Finset (Fin n)) : marg M.joint (S ∩ U) x = marg M.joint (S ∩ U) z :=
    marg_congr _ _ fun _ h => e _ (mem_inter.mp h).2
  rw [red,red,f,f,f]

private theorem pos_bias (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (t : Fin n) (x : Vec n m) : 0 < bias M A B t x :=
  div_pos (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)) (positive_margin _ _ _)

/- Pin all variables in the marked families except a, then contrast two
values of a. The two coefficients make the test centered in the row of a. -/
private theorem pinned {M : Model G (fun _ => Fin m)} {x u : Vec n m}
    (hG : Acyclic G) (ha : a ∈ H) (e : ∀ i, i ≠ a → u i = x i) :
    ∃ P : Test G, Center P a ∧
      (∀ (A B : Finset (Fin n)) (t : Fin n), t ∉ A → t ∉ B →
       marg P.M.joint {t} P.x * lhsV H A B t P =
        marg (fun w => M.joint w * bias M A B t w)
          (insert t (scope G H)) x * M.cpt a x (u a) -
        (if u t = x t then marg (fun w => M.joint w * bias M A B t w)
          (insert t (scope G H)) u * M.cpt a x (x a) else 0)) ∧
      (∀ t, u t = x t → rhsV H {t} P =
        marg (M.doJoint {t} x) (scope G H) x * M.cpt a x (u a) -
        marg (M.doJoint {t} x) (scope G H) u * M.cpt a x (x a)) := by
  classical
  let f (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ insert i (G i), j ≠ a → w j = x j then 1 else 0
  let p := M.cpt a x
  let d (v : Fin m) := (if v = x a then p (u a) else 0) - (if v = u a then p (x a) else 0)
  let K (i : Fin n) (w : Vec n m) := f i w * (if i = a then d (w a) else 1)
  have loc (i w z) (h : ∀ j ∈ insert i (G i), w j = z j) : K i w = K i z := by
    have eq : f i w = f i z := by
      unfold f
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h _ hj])
    by_cases hi : i = a
    · subst i; simp only [K,eq,h _ (mem_insert_self _ _)]
    simp [K,hi,eq]
  have bd (i w) : |K i w| ≤ 1 := by
    have pos (v) : 0 < p v := M.pos _ _ _
    have le (v) : p v ≤ 1 := (single_le_sum (f := p) (fun _ _ => (pos _).le)
      (mem_univ v)).trans_eq (M.norm _ _)
    have b (v) : |d v| ≤ 1 := by
      rw [abs_le]; unfold d
      split_ifs <;> constructor <;> linarith [pos (x a),pos (u a),le (x a),le (u a)]
    unfold K f; split_ifs <;> simp [b]
  let P : Test G := ⟨m,M,x,K,loc,bd⟩
  have cen : Center P a := by
    intro z
    change Vec n m at z
    change (∑ v, M.cpt a z v * K a (Function.update z a v)) = 0
    have fe (v : Fin m) : f a (Function.update z a v) = f a z := by
      unfold f; congr 1
      exact propext (forall₂_congr fun j hj => forall_congr' fun h => by rw [Function.update_of_ne h])
    simp only [K,fe,ite_true,Function.update_self]
    by_cases h : ∀ j ∈ insert a (G a), j ≠ a → z j = x j
    · obtain ⟨r,hr⟩ := hG
      have he : M.cpt a z = p := M.local_ _ _ _ fun j hj =>
        h j (mem_insert_of_mem hj) (ne_of_apply_ne r (hr _ _ hj).ne)
      simp [show f a z = 1 from ite_eq_left h,he,d,mul_sub,mul_ite,sum_sub_distrib]; ring
    simp [show f a z = 0 from ite_eq_right h]
  refine ⟨P,cen,?_,?_⟩
  all_goals
    have prodK (w : Vec n m) :
        (∏ i ∈ H, K i w) =
          (if ∀ i ∈ scope G H, w i = x i then p (u a) else 0) -
          (if ∀ i ∈ scope G H, w i = u i then p (x a) else 0) := by
      simp only [K,prod_mul_distrib,prod_ite_eq',ite_eq_left ha]
      by_cases h : ∀ j ∈ scope G H, j ≠ a → w j = x j
      · have one : (∏ i ∈ H, f i w) = 1 := prod_eq_one fun i hi =>
          ite_eq_left fun j hj => h _ (in_scope.mpr ⟨_,hi,hj⟩)
        have eq (z : Vec n m) (ez : ∀ i, i ≠ a → z i = x i) :
            (∀ i ∈ scope G H, w i = z i) ↔ w a = z a := by
          refine ⟨fun k => k a (self_scope ha),fun k i hi => ?_⟩
          by_cases ne : i = a
          · exact ne.symm ▸ k
          exact (h i hi ne).trans (ez i ne).symm
        simp only [one,one_mul,eq x (fun _ _ => rfl),eq u e,d]
      obtain ⟨j,hj,nj,dj⟩ : ∃ j ∈ scope G H, j ≠ a ∧ w j ≠ x j := by
        by_contra hh; exact h (fun j hj nj => by_contra fun d => hh ⟨j,hj,nj,d⟩)
      obtain ⟨i,hi,ji⟩ := in_scope.mp hj
      rw [prod_eq_zero hi (show f i w = 0 from ite_eq_right (fun g => dj (g j ji nj))),
        zero_mul,ite_eq_right (fun g => dj (g j hj)),
        ite_eq_right (fun g => dj ((g j hj).trans (e j nj))),sub_zero]
  · intro A B t ta tb
    rw [mass_identity hG ta tb]
    change marg (fun w => (M.joint w * ∏ i ∈ H, K i w) * bias M A B t w) {t} x = _
    by_cases et : u t = x t
    · simp only [marg,sum_filter,prodK,ite_eq_left et,sum_mul,← sum_sub_distrib]
      apply sum_congr rfl
      intro w _
      simp only [forall_mem_insert,mem_singleton,forall_eq,et,p]
      split_ifs <;> first | ring1 | tauto
    simp only [marg,sum_filter,prodK,ite_eq_right et,sum_mul,sub_zero]
    apply sum_congr rfl
    intro w _
    have ne (h : w t = x t) (g : ∀ i ∈ scope G H, w i = u i) : False := by
      have eq : t = a := by_contra fun n => et (e _ n)
      exact et ((g t (eq.symm ▸ self_scope ha)).symm.trans h)
    simp only [forall_mem_insert,mem_singleton,forall_eq,p]
    split_ifs <;> first | ring1 | tauto
  · intro t _
    change (∑ w, M.doJoint {t} x w * ∏ i ∈ H, K i w) = _
    simp only [prodK,marg,sum_filter,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl; intro w _
    simp only [p]; split_ifs <;> ring

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}

private def Weak (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → lhsV H A B t P = 0 ∨
    (t ∉ H ∧ lhsV H A B t P = rhsV H {t} P)

private theorem weak_exists (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (hne : (N.H ∩ insert t (R 2 ∪ R 3)).Nonempty) :
    ∃ a ∈ N.H ∩ insert t (R 2 ∪ R 3), Weak G N.H (R 2) (R 3) t a := by
  by_contra h
  obtain ⟨a,ha⟩ := hne
  apply h
  refine ⟨a,ha,fun P _ => ?_⟩
  rw [tensor_reduction hG hr hv N (fun i hi mu => h ⟨i,hi,fun P c => Or.inl (mu P c)⟩)]
  split <;> simp_all

private theorem weak_t (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ht : t ∈ H) (weak : Weak G H A B t t) : False := by
  let x : State n := fun _ => 0
  let u := Function.update x t 1
  let M : Model G (fun _ => Fin 4) := {
    cpt := fun _ _ _ => 1 / 4
    pos := by intros; norm_num
    local_ := by intros; rfl
    norm := by intros; norm_num
  }
  obtain ⟨P,c,l,_⟩ := pinned (M := M) (x := x) (u := u) hG ht
    (fun i hi => Function.update_of_ne hi _ _)
  have eq := l A B t ta tb
  have ne : u t ≠ x t := by simp [u,x]
  rw [(weak P c).resolve_right (fun h => h.1 ht),mul_zero,ite_eq_right ne,sub_zero] at eq
  exact (mul_pos (marg_pos (fun w => (mul_pos (joint_pos M w) (pos_bias M A B t w)).le) _
    (mul_pos (joint_pos M x) (pos_bias M A B t x))) (M.pos _ _ _)).ne eq

private theorem sink_prop (M : Model J (fun _ => Fin m))
    (sink : ∀ i, a ∉ J i) (ha : a ∈ U) (pa : J a ⊆ U)
    (D : Finset (Fin n)) (na : a ∉ D)
    {x u : Vec n m} (e : ∀ i, i ≠ a → u i = x i) :
    marg (M.doJoint D x) U x * M.cpt a x (u a) =
    marg (M.doJoint D x) U u * M.cpt a x (x a) := by
  classical
  let f (w : Vec n m) := Function.update w a (u a)
  let g (w : Vec n m) := Function.update w a (x a)
  rw [marg_eq_agree,marg_eq_agree,sum_mul,sum_mul]
  apply sum_nbij' f g
  · intro w hw
    apply mem_agree.mpr; intro i hi
    by_cases ia : i = a
    · simp [f,ia]
    rw [e i ia]; exact (Function.update_of_ne ia _ _).trans (mem_agree.mp hw _ hi)
  · intro w hw
    apply mem_agree.mpr; intro i hi
    by_cases ia : i = a
    · simp [g,ia]
    exact (Function.update_of_ne ia _ _).trans ((mem_agree.mp hw _ hi).trans (e _ ia))
  · intro w hw; simp only [f,g,Function.update_idem,← mem_agree.mp hw _ ha,Function.update_eq_self]
  · intro w hw; simp only [f,g,Function.update_idem,← mem_agree.mp hw _ ha,Function.update_eq_self]
  intro w hw
  have ec (i) : M.cpt i (f w) = M.cpt i w :=
    M.local_ _ _ _ fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj (sink i)) _ _
  have act : (∀ i ∈ D, f w i = x i) ↔ ∀ i ∈ D, w i = x i :=
    forall₂_congr fun i hi => by rw [show f w i = w i from Function.update_of_ne (ne_of_mem_of_not_mem hi na) _ _]
  simp only [Model.doJoint,act]
  split
  · have ah : a ∈ univ \ D := by simp [na]
    have pr : (∏ i ∈ (univ \ D).erase a, M.cpt i (f w) (f w i)) =
        ∏ i ∈ (univ \ D).erase a, M.cpt i w (w i) :=
      prod_congr rfl fun i hi => by rw [ec]; unfold f; rw [Function.update_of_ne (ne_of_mem_erase hi)]
    rw [← mul_prod_erase _ _ ah,← mul_prod_erase (univ \ D) (fun i => M.cpt i (f w) (f w i)) ah,
      pr,ec,M.local_ a w x (fun j hj => mem_agree.mp hw j (pa hj)),
      mem_agree.mp hw _ ha,show f w a = u a from Function.update_self _ _ _]
    ring
  simp

/- If a has no children in the subgraph, the contrast cancels under
intervention. The observational contrast therefore forces the change
of weight to be constant as a varies. -/
private theorem weak_bias (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (at' : a ≠ t)
    (weak : Weak G H A B t a) (sub : J.Sub G)
    (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i)
    (M : Model J (fun _ => Fin m)) {x u : Vec n m} (e : ∀ i, i ≠ a → u i = x i) :
    bias M A B t x = bias M A B t u := by
  classical
  obtain ⟨P,c,l,r⟩ := pinned (M := M.lift sub) hG ha e
  let U := insert t (scope G H)
  have up : J a ⊆ scope G H := fun _ hj => in_scope.mpr ⟨_,ha,mem_insert_of_mem (sub a hj)⟩
  have et := e t at'.symm
  have hz : lhsV H A B t P = 0 := by
    rcases weak P c with h | ⟨_,h⟩
    · exact h
    rw [h,r _ et]
    exact sub_eq_zero.mpr (sink_prop M sink (self_scope ha) up {t} (by simp [at']) e)
  have q := l A B t ta tb
  rw [hz,mul_zero,ite_eq_left et,eq_comm,sub_eq_zero] at q
  have bb (w : Vec n m) :
      marg (fun v => M.joint v * bias M A B t v) U w = marg M.joint U w * bias M A B t w := by
    rw [marg_eq_agree,marg_eq_agree,sum_mul]
    apply sum_congr rfl; intro z hz
    congr 1
    apply bias_congr (sub_ac hG sub) M _ (mem_insert_self t (scope G H)) ab tb (mem_agree.mp hz)
    intro i j hj
    have hi := inside i j hj
    exact ⟨mem_insert_of_mem (self_scope hi),mem_insert_of_mem (in_scope.mpr ⟨_,hi,mem_insert_of_mem (sub _ hj)⟩)⟩
  have q' := sink_prop M sink (show a ∈ U from mem_insert_of_mem (self_scope ha))
    (up.trans (subset_insert _ _)) ∅ (notMem_empty _) e
  rw [M.doJoint_empty] at q'
  change marg (fun v => M.joint v * bias M A B t v) U x * M.cpt a x (u a) =
    marg (fun v => M.joint v * bias M A B t v) U u * M.cpt a x (x a) at q
  rw [bb,bb,mul_right_comm,mul_right_comm (marg M.joint U u),q'] at q
  exact mul_left_cancel₀ (mul_pos (positive_margin M _ _) (M.pos _ _ _)).ne' q

private theorem flat_sep {X Y : Finset (Fin n)} (ax : a ∈ X)
    (xy : Disjoint X Y)
    (eq : ∀ (M : Model J (fun _ => Fin 4)) (x u : State n), (∀ i, i ≠ a → u i = x i) →
      marg M.joint X x * marg M.joint Y x / marg M.joint (X ∪ Y) x =
      marg M.joint X u * marg M.joint Y u / marg M.joint (X ∪ Y) u) :
    DSep J Y {a} (X \ {a}) := by
  have ay := disjoint_left.mp xy ax
  apply DSep.symm
  apply completeSep (by simp [ay]) (by simp) (xy.symm.mono_right sdiff_subset)
  intro M w
  let p := marg M.joint
  have pos (S z) : 0 < p S z := positive_margin M _ _
  have e (v : Fin 4) :
      p X w * p (X ∪ Y) (Function.update w a v) =
      p (X ∪ Y) w * p X (Function.update w a v) := by
    have q := eq M w (Function.update w a v) (fun i ne => Function.update_of_ne ne _ _)
    rw [marg_congr M.joint Y (z := Function.update w a v) (z' := w)
        (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ay) _ _),
      div_eq_div_iff (pos _ _).ne' (pos _ _).ne',mul_right_comm,mul_right_comm (marg _ _ (Function.update _ _ _))] at q
    rw [mul_comm (p (X ∪ Y) w)]
    exact mul_right_cancel₀ (pos _ _).ne' q
  have tot (S : Finset (Fin n)) (h : a ∈ S) :
      ∑ v, p S (Function.update w a v) = p (S \ {a}) w := by
    have q := sum_marg_insert M.joint (show a ∉ S.erase a by simp) w
    rw [insert_erase h,erase_eq] at q; exact q
  have q := sum_congr (s₁ := univ) rfl (fun v _ => e v)
  rw [← mul_sum,← mul_sum,tot X ax,tot _ (mem_union_left Y ax)] at q
  have e1 : Y ∪ (X \ {a}) = (X ∪ Y) \ {a} := by
    ext i
    have : i ∈ Y → i ≠ a := fun h => ne_of_mem_of_not_mem h ay
    simp only [mem_union,mem_sdiff,mem_singleton]; tauto
  rw [cond,cond,e1,singleton_union,singleton_union,← erase_eq,← erase_eq,insert_erase ax,
    insert_erase (mem_union_left Y ax),div_eq_div_iff (pos _ _).ne' (pos _ _).ne']
  simpa only [erase_eq] using q.symm

private theorem weak_sep (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (weak : Weak G H A B t a)
    (sub : J.Sub G) (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i) :
    (a ∈ A → DSep J B {a} (insert t (A \ {a}))) ∧
    (a ∈ B → DSep J (insert t A) {a} (B \ {a})) := by
  have d := disjoint_insert_left.mpr ⟨tb,ab⟩
  constructor
  · intro h
    have ne := ne_of_mem_of_not_mem h ta
    have e : insert t (A \ {a}) = insert t A \ {a} := by
      ext i; simp only [mem_insert,mem_sdiff,mem_singleton]; grind
    rw [e]
    apply flat_sep (mem_insert_of_mem h) d
    intro M x u eq
    simpa only [bias,insert_union] using weak_bias hG ta tb ab ha ne weak sub inside sink M eq
  · intro h
    apply flat_sep h d.symm
    intro M x u eq
    rw [union_comm B,mul_comm,mul_comm (marg _ B u),insert_union]
    exact weak_bias hG ta tb ab ha (ne_of_mem_of_not_mem h tb) weak sub inside sink M eq

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

/- These are the nodes that can reach Y without using an arrow out of
V. A tip is a variable in V with an arrow into this set. -/
private def canopy (G : Graph (Fin n)) (V : Finset (Fin n)) (y : Fin n) :=
  ancestors (under G V) {y}

private def Tip (G : Graph (Fin n)) (V : Finset (Fin n)) (y i : Fin n) :=
  i ∈ V ∧ ∃ c ∈ canopy G V y, i ∈ G c

private theorem hidden_top (ny : y ∉ V) (hi : i ∈ canopy G V y) : i ∉ V := by
  intro iv
  have p := (mem_ancestors_singleton_iff _ _ _).mp hi
  exact ny ((reach_from_sink (fun _ e => (mem_sdiff.mp e).2 iv) p) ▸ iv)

private theorem cut_anc (G : Graph (Fin n)) (V : Finset (Fin n)) :
    ancestors (under G V) V = ancestors G V := by
  apply Subset.antisymm
  · exact back_prop _ _ _ (fun _ h => seed_mem_ancestors _ _ h)
      (fun _ hi _ h => ancestors_parent_closed _ _ hi ((sub_under _ _) _ h))
  apply back_prop
  · exact fun _ h => seed_mem_ancestors _ _ h
  intro c hc i e
  by_cases h : i ∈ V
  · exact seed_mem_ancestors _ _ h
  exact ancestors_parent_closed _ _ hc (mem_sdiff.mpr ⟨e,h⟩)

/- Two families in the ancestors of V belong to the same component
when they are joined by arrows whose tails are outside V. We express
connectivity by propagation of arbitrary predicates. -/
private def Clan (G : Graph (Fin n)) (V : Finset (Fin n)) (h i : Fin n) :=
  ∀ P : Fin n → Prop, P h →
    (∀ c ∈ ancestors G V, ∀ p ∈ G c, p ∉ V → (P p ↔ P c)) → P i

private theorem clan_self : Clan G V h h := fun _ h _ => h
private theorem clan_edge (hc : j ∈ ancestors G V) (e : i ∈ G j) (ni : i ∉ V) :
    Clan G V h i ↔ Clan G V h j :=
  ⟨fun l P a b => (b _ hc _ e ni).mp (l P a b),fun l P a b => (b _ hc _ e ni).mpr (l P a b)⟩
private theorem clan_sub (hh : h ∈ ancestors G V) (l : Clan G V h i) :
    i ∈ ancestors G V :=
  l _ hh (fun _ hc _ hp _ => iff_of_true (ancestors_parent_closed _ _ hc hp) hc)

private noncomputable def band (G : Graph (Fin n)) (V : Finset (Fin n)) (h : Fin n) : Finset (Fin n) := by
  classical
  exact (univ : Finset (Fin n)).filter (Clan G V h)

private theorem in_band : i ∈ band G V h ↔ Clan G V h i := by
  classical
  simp [band]

private theorem band_child (hh : h ∈ ancestors G V) (hi : i ∈ band G V h)
    (ni : i ∉ V) : ∃ c ∈ band G V h, i ∈ G c := by
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp (clan_sub hh (in_band.mp hi))
  rcases p.cases_head with rfl|⟨c,e,q⟩
  · exact (ni hv).elim
  have hc := (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,q⟩
  exact ⟨c,in_band.mpr ((clan_edge hc e ni).mp (in_band.mp hi)),e⟩

private theorem build_net (G : Graph (Fin n)) (V H : Finset (Fin n)) (t y : Fin n)
    (start : y ∈ H) (out : ∀ i ∈ H, i ∉ V → i ≠ y → ∃ c ∈ H, i ∈ G c)
    (conn : ∀ P : Fin n → Prop, P y →
      (∀ c ∈ H, ∀ i ∈ G c, i ∉ V → i ∈ H → (P i ↔ P c)) → ∀ i ∈ H, P i) :
    ∃ N : Network G V t y, N.H = H := by
  let E := (univ : Finset (Fin n × Fin n)).filter fun e =>
    e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ V ∧ e.1 ∈ G e.2
  refine ⟨⟨H,E,start,fun e he => (mem_filter.mp he).2,?_,?_⟩,rfl⟩
  · intro i hi ni ne
    obtain ⟨c,hc,e⟩ := out i hi ni ne
    exact ⟨c,mem_filter.mpr ⟨mem_univ _,hi,hc,ni,e⟩⟩
  intro S ss sy se
  exact Subset.antisymm ss (fun i hi => conn (· ∈ S) sy
    (fun c hc i e ni hi => se (i,c) (mem_filter.mpr ⟨mem_univ _,hi,hc,ni,e⟩)) i hi)

private theorem top_net (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (E : Finset (Fin n))
    (out : ∀ i ∈ E, i ∉ V → ∃ c ∈ E, i ∈ G c)
    (conn : ∀ P : Fin n → Prop, (∀ i ∈ canopy G V y, P i) →
      (∀ c ∈ E, ∀ i ∈ G c, i ∉ V → i ∈ E → (P i ↔ P c)) → ∀ i ∈ E, P i) :
    ∃ N : Network G V t y, N.H = canopy G V y ∪ E := by
  let L := canopy G V y
  apply build_net
  · exact mem_union_left _ (seed_mem_ancestors _ _ (mem_singleton_self _))
  · intro i hi ni ne
    rcases mem_union.mp hi with hi|hi
    · rcases ((mem_ancestors_singleton_iff _ _ _).mp hi).cases_head with e|⟨c,e,q⟩
      · exact (ne e).elim
      exact ⟨c,mem_union_left _ ((mem_ancestors_singleton_iff _ _ _).mpr q),(mem_sdiff.mp e).1⟩
    obtain ⟨c,hc,e⟩ := out _ hi ni
    exact ⟨c,mem_union_right _ hc,e⟩
  intro P py cl
  have top : ∀ i ∈ L, P i := by
    intro i hi
    have aux (i) (p : Reach (under G V) i y) : P i := by
      induction p using Relation.ReflTransGen.head_induction_on with
      | refl => exact py
      | head e q ih =>
        have hc := (mem_ancestors_singleton_iff _ _ _).mpr q
        exact (cl _ (mem_union_left _ hc) _ (mem_sdiff.mp e).1 (mem_sdiff.mp e).2
          (mem_union_left _ (ancestors_parent_closed _ _ hc e))).mpr ih
    exact aux _ ((mem_ancestors_singleton_iff _ _ _).mp hi)
  exact fun i hi => (mem_union.mp hi).elim (top i) (conn P top
    (fun _ hc _ e ni hi => cl _ (mem_union_right _ hc) _ e ni (mem_union_right _ hi)) i)

private theorem band_net (t : Fin n) (hh : h ∈ ancestors G V) (ht : h ∈ canopy G V y) :
    ∃ N : Network G V t y, N.H = canopy G V y ∪ band G V h := by
  apply top_net _ _ _ _ _ (fun _ => band_child hh)
  intro P top cl i hi
  refine (in_band.mp hi (fun j => Clan G V h j → P j) (fun _ => top h ht) ?_) (in_band.mp hi)
  -- restrict the propagation to this component
  intro c hc p e np
  by_cases b : Clan G V h c
  · have d := cl _ (in_band.mpr b) p e np (in_band.mpr ((clan_edge hc e np).mpr b))
    exact ⟨fun f _ => d.mp (f ((clan_edge hc e np).mpr b)),fun f _ => d.mpr (f b)⟩
  exact iff_of_true (fun k => (b ((clan_edge hc e np).mp k)).elim) (fun k => (b k).elim)

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

private theorem clan_ind (_hh : h ∈ ancestors G V) (P : Fin n → Prop)
    (cl : ∀ c ∈ band G V h, ∀ p ∈ G c, p ∉ V → (P p ↔ P c))
    (hi : i ∈ band G V h) (hj : j ∈ band G V h) : P i ↔ P j := by
  have eq (c) (_hc : i ∈ band G V h) (b : c ∈ band G V h) : P h ↔ P c := by
    refine in_band.mp b (fun k => Clan G V h k → (P h ↔ P k)) (fun _ => Iff.rfl) ?_ (in_band.mp b)
    intro d hd p e np
    have link : Clan G V h p ↔ Clan G V h d := clan_edge hd e np
    exact ⟨fun f l => (f (link.mpr l)).trans (cl _ (in_band.mpr l) _ e np),
      fun f l => (f (link.mp l)).trans (cl _ (in_band.mpr (link.mp l)) _ e np).symm⟩
  exact (eq _ hi hi).symm.trans (eq _ hi hj)

private theorem band_no {X Z : Finset (Fin n)} (hh : h ∈ ancestors G V)
    (ha : a ∈ band G V h) (av : a ∈ V) (az : a ∉ Z) (xz : Disjoint X Z)
    (ax : a ∉ X) (total : {a} ∪ X ∪ Z = V)
    (keep : ∀ c ∈ band G V h, ∀ p ∈ G c, p ≠ a → p ∈ J c)
    (sep : DSep J X {a} Z) : Disjoint (scope G (band G V h)) X := by
  have anc (c) (hc : c ∈ band G V h) : c ∈ ancestors J V := by
    have u := clan_sub hh (in_band.mp hc)
    rw [← cut_anc] at u
    obtain ⟨v,hv,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp u
    have step (k) (p : Reach (under G V) c k) (q : Reach (under G V) k v) :
        k ∈ band G V h ∧ Reach J c k := by
      induction p with
      | refl => exact ⟨hc,.refl⟩
      | @tail i j r e ih =>
        obtain ⟨hi,p⟩ := ih (q.head e)
        obtain ⟨g,n⟩ := mem_sdiff.mp e
        have aj := (mem_ancestors_iff_reaches G V j).mpr ⟨v,hv,reach_mono (sub_under _ _) q⟩
        have b := in_band.mpr ((clan_edge aj g n).mp (in_band.mp hi))
        exact ⟨b,p.tail (keep _ b _ g (ne_of_mem_of_not_mem av n).symm)⟩
    exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,(step v r .refl).2⟩
  obtain ⟨P,pa,px,cl⟩ := moral_region _ sep.symm
  rw [total] at cl
  let Q (c : Fin n) := ∀ k ∈ insert c (J c), k ∉ Z → P k
  have edge (c) (hc : c ∈ band G V h) (p) (hp : p ∈ G c) (nv : p ∉ V) :
      Q p ↔ Q c := by
    have e := keep _ hc _ hp (ne_of_mem_of_not_mem av nv).symm
    have nz : p ∉ Z := fun h => nv (total ▸ mem_union_right _ h)
    exact ⟨fun f k hk nk => cl c (anc _ hc) _ (mem_insert_of_mem e) nz _ hk nk
        (f p (mem_insert_self _ _) nz),
      fun f k hk nk => cl p (ancestors_parent_closed _ _ (anc _ hc) e) _ (mem_insert_self _ _) nz
        _ hk nk (f p (mem_insert_of_mem e) nz)⟩
  have qa : Q a := fun k hk nk => cl _ (anc _ ha) a (mem_insert_self _ _) az _ hk nk
    (pa a (mem_singleton_self _) az)
  refine disjoint_left.mpr ?_
  intro i hi ix
  obtain ⟨c,hc,e⟩ := in_scope.mp hi
  apply px i ix (disjoint_left.mp xz ix)
  apply (clan_ind hh Q edge ha hc).mp qa i _ (disjoint_left.mp xz ix)
  exact mem_insert.mpr ((mem_insert.mp e).imp_right fun g =>
    keep _ hc _ g (ne_of_mem_of_not_mem ix ax))

/- A component meeting the ancestors of Y reached without crossing V
cannot have both B and the other group (T or A) in its families. Mark
the whole component together with the paths to Y. In the subgraph
retaining its families and cutting the outgoing arrows of the selected
variable, the separation from weak_sep excludes the opposite group. -/
private theorem band_pure (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (hh : h ∈ ancestors G V) (ht : h ∈ canopy G V y) :
    Disjoint (scope G (band G V h)) (R 3) ∨
    Disjoint (scope G (band G V h)) (insert t (R 2)) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨N,en⟩ := band_net t hh ht
  have non : (N.H ∩ V).Nonempty := by
    rw [← cut_anc] at hh
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hh
    have b (i) (r : Reach (under G V) h i) (q : Reach (under G V) i v) : Clan G V h i := by
      induction r with
      | refl => exact clan_self
      | tail _ e ih =>
        exact (clan_edge ((mem_ancestors_iff_reaches _ _ _).mpr
          ⟨v,hv,reach_mono (sub_under _ _) q⟩) (mem_sdiff.mp e).1 (mem_sdiff.mp e).2).mp (ih (q.head e))
    rw [en]
    exact ⟨v,mem_inter.mpr ⟨mem_union_right _ (in_band.mpr (b _ p .refl)),hv⟩⟩
  subst V
  obtain ⟨a,h1,weak⟩ := weak_exists hG hr hv N non
  obtain ⟨ah,av⟩ := mem_inter.mp h1
  have ne : a ≠ t := by rintro rfl; exact weak_t hG ta tb ah weak
  rw [en] at ah
  have ha := (mem_union.mp ah).resolve_left (fun h => hidden_top ny h av)
  let E := band G (insert t (R 2 ∪ R 3)) h
  let J : Graph (Fin n) := fun i => if i ∈ E then G i \ {a} else ∅
  have keep (i) (hi : i ∈ E) (p) (e : p ∈ G i) (n : p ≠ a) : p ∈ J i := by simp [J,hi,e,n]
  have s : J.Sub G := by intro i; unfold J; split; exact sdiff_subset; exact empty_subset _
  have d := weak_sep hG ta tb ab (by rw [en]; exact ah) weak s
    (by intro i j e; rw [en]; apply mem_union_right; by_contra ni; simp [J,show i ∉ E from ni] at e)
    (by intro i; unfold J; split <;> simp)
  rcases mem_union.mp ((mem_insert.mp av).resolve_left ne) with aa|bb
  · left
    refine band_no hh ha av (by simp [ne]) (disjoint_insert_right.mpr
      ⟨tb,ab.symm.mono_right sdiff_subset⟩) (disjoint_left.mp ab aa) ?_ keep (d.1 aa)
    ext i
    have : i = a → i ∈ R 2 := by rintro rfl; exact aa
    simp only [mem_union,mem_singleton,mem_insert,mem_sdiff]; tauto
  right
  have dj := disjoint_insert_left.mpr ⟨tb,ab⟩
  refine band_no hh ha av (by simp) (dj.mono_right sdiff_subset) (disjoint_right.mp dj bb)
    ?_ keep (d.2 bb)
  ext i
  have : i = a → i ∈ R 3 := by rintro rfl; exact bb
  simp only [mem_union,mem_singleton,mem_insert,mem_sdiff]; tauto

end

section
section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Split off the inner sum over S, including when S is empty. -/
private theorem split_sum {S R : Finset ι} (h : Disjoint S R)
    (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off (S ∪ R) x, f z = ∑ z ∈ off R x, ∑ w ∈ off S z, f w := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hiR, hSR⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_off_insert (by simp [hi, hiR]), ih hSR]
    exact sum_congr rfl fun z _ => (sum_off_insert hi z f).symm

private theorem sum_marg_set (f : (∀ i, V i) → ℝ) {S K : Finset ι}
    (h : Disjoint S K) (x : ∀ i, V i) :
    ∑ z ∈ off S x, marg f (S ∪ K) z = marg f K x := by
  induction S using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hiK, hSK⟩ := disjoint_insert_left.mp h
    have hn : i ∉ S ∪ K := by simp [hi, hiK]
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert f hn, ih hSK]
end
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
private noncomputable def restricted (P : State n → ℝ) (X : Finset (Fin n)) (x w : State n) :=
  if ∀ i ∈ X, w i = x i then P w else 0

private noncomputable def probAt (P : State n → ℝ) (X : Finset (Fin n)) (x : State n)
    (S : Finset (Fin n)) (w : State n) :=
  marg (restricted P X x) S w / marg P S w

private theorem event_product (M : Model J (fun _ => Fin 4)) (x z : State n)
    (X Y S : Finset (Fin n)) (h : X ⊆ S ∨ Y ⊆ S) :
    probAt M.joint (X ∪ Y) x S z =
      probAt M.joint X x S z * probAt M.joint Y x S z := by
  have aux (L D : Finset (Fin n)) (sub : L ⊆ S) :
      probAt M.joint (L ∪ D) x S z = probAt M.joint L x S z * probAt M.joint D x S z := by
    have eq (D : Finset (Fin n)) : probAt M.joint (L ∪ D) x S z =
        if ∀ i ∈ L, z i = x i then probAt M.joint D x S z else 0 := by
      simp only [probAt,marg_eq_agree]
      split
      · next hl =>
          congr 1
          apply sum_congr rfl
          intro w hw
          have e : ∀ i ∈ L, w i = x i := fun i hi => (mem_agree.mp hw i (sub hi)).trans (hl _ hi)
          simp only [restricted,forall_mem_union]; split_ifs <;> tauto
      next hl =>
        apply div_eq_zero_iff.mpr
        left; apply sum_eq_zero; intro w hw
        simp only [restricted,forall_mem_union]
        exact ite_eq_right fun e => hl (fun i hi => (mem_agree.mp hw _ (sub hi)).symm.trans (e.1 _ hi))
    have e := eq ∅
    have z1 : probAt M.joint ∅ x S z = 1 := by
      rw [probAt,show restricted M.joint ∅ x = M.joint by funext w; simp [restricted],div_self (positive_margin M S z).ne']
    rw [union_empty,z1] at e
    rw [eq,e]; split <;> simp
  rcases h with h|h
  · exact aux X Y h
  rw [union_comm,mul_comm]; exact aux Y X h

private theorem event_less (hJ : Acyclic J) (M : Model J (fun _ => Fin 4))
    {X S D : Finset (Fin n)} (h : X ⊆ S ∨ (Disjoint X (D ∪ S) ∧ DSep J X D S))
    (x z : State n) :
    probAt M.joint X x (D ∪ S) z = probAt M.joint X x S z := by
  classical
  rcases h with h|⟨dj,ds⟩
  · have aux (T) (sub : X ⊆ T) :
        probAt M.joint X x T z = if ∀ i ∈ X, z i = x i then 1 else 0 := by

      have m : marg (restricted M.joint X x) T z =
          if ∀ i ∈ X, z i = x i then marg M.joint T z else 0 := by
        rw [marg_eq_agree,marg_eq_agree]; split
        · next he => exact sum_congr rfl fun w hw => ite_eq_left fun i hi =>
            (mem_agree.mp hw _ (sub hi)).trans (he i hi)
        next he =>
          apply sum_eq_zero; intro w hw; unfold restricted; apply ite_eq_right; intro g; apply he
          exact fun i hi => (mem_agree.mp hw _ (sub hi)).symm.trans (g _ hi)
      rw [probAt,m]; split <;> simp [(positive_margin M _ _).ne']
    rw [aux _ (h.trans subset_union_right),aux _ h]
  let u (i : Fin n) := if i ∈ X then x i else z i
  have eq (T : Finset (Fin n)) (sub : T ⊆ D ∪ S) :
      probAt M.joint X x T z = cond M.joint X T u := by
    have eu (i) (hi : i ∈ T) : u i = z i := ite_eq_right (disjoint_right.mp dj (sub hi))
    rw [probAt,cond,marg_congr M.joint T eu]
    congr 1
    simp only [marg,sum_filter,restricted,forall_mem_union]
    apply sum_congr rfl; intro w _
    have a : (∀ i ∈ X, w i = u i) ↔ ∀ i ∈ X, w i = x i :=
      forall₂_congr fun i hi => by simp [u,hi]
    have b : (∀ i ∈ T, w i = u i) ↔ ∀ i ∈ T, w i = z i :=
      forall₂_congr fun i hi => by rw [eu _ hi]
    simp only [a,b]; split_ifs <;> tauto
  rw [eq _ Subset.rfl,eq _ subset_union_right,globalMarkov hJ M ds]

/- Mark just the ancestors reached from Y without crossing V. The two
events can then be evaluated under intervention. If their conditional
probabilities use separate groups, summing with the two weights gives
a product of ordinary probabilities. -/
private theorem top_moment (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (sj : J.Sub G)
    (M : Model J (fun _ => Fin 4)) (x : State n)
    (X Y : Finset (Fin n)) (cov : X ∪ Y ⊆ scope G (canopy G V y))
    (one : X ⊆ V ∨ Y ⊆ V)
    (hx : X ⊆ insert t (R 2) ∨ (Disjoint X V ∧ DSep J X (R 3) (insert t (R 2))))
    (hy : Y ⊆ R 3 ∨ (Disjoint Y V ∧ DSep J Y (insert t (R 2)) (R 3))) :
    marg (M.doJoint {t} x) (X ∪ Y) x =
      cond M.joint X {t} x * marg M.joint Y x := by
  classical
  let H := canopy G V y
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨N,en⟩ := top_net G V t y ∅ (by simp) (by simp)
  rw [union_empty] at en
  have avoid (i) (hi : i ∈ N.H) := hidden_top ny (show i ∈ canopy G V y from en ▸ hi)
  let K (i : Fin n) (w : State n) : ℝ :=
    if ∀ j ∈ X ∪ Y, j ∈ insert i (G i) → w j = x j then 1 else 0
  have loc (i w z) (h : ∀ j ∈ insert i (G i), w j = z j) : K i w = K i z := by
    unfold K; congr 1
    exact propext (forall₂_congr fun j _ => forall_congr' fun e => by rw [h _ e])
  let P : Test G := ⟨4,M.lift sj,x,K,loc,by intro i w; unfold K; split <;> simp⟩
  have pe (f : State n → ℝ) (w : State n) :
      f w * (∏ i ∈ N.H, K i w) = restricted f (X ∪ Y) x w := by
    unfold restricted
    split
    next h => rw [prod_eq_one (fun i _ => show K i w = 1 from ite_eq_left fun j hj _ => h j hj),mul_one]
    next h =>
      obtain ⟨i,hi,ne⟩ : ∃ i ∈ X ∪ Y, w i ≠ x i := by
        by_contra hn; exact h fun i hi => by_contra fun ne => hn ⟨i,hi,ne⟩
      obtain ⟨c,hc,e⟩ := in_scope.mp (cov hi)
      rw [prod_eq_zero (show c ∈ N.H by rw [en]; exact hc)
        (show K c w = 0 from ite_eq_right fun g => ne (g i hi e)),mul_zero]
  have et : t ∉ N.H := fun h => avoid _ h (by simp [ev])
  have test : (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) {t} z *
      (cond M.joint (R 3) ∅ z * probAt M.joint (X ∪ Y) x V z)) =
      marg (M.doJoint {t} x) (X ∪ Y) x := by
    subst V
    have k := tensor_reduction hG hr hv N
      (fun a ha => (avoid a (mem_inter.mp ha).1 (mem_inter.mp ha).2).elim) P
    rw [ite_eq_right et] at k
    have eq (f : State n → ℝ) : (fun w => f w * ∏ i ∈ N.H, K i w) =
        restricted f (X ∪ Y) x := funext (pe f)
    change (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) {t} z *
      (cond M.joint (R 3) ∅ z * (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w)
        (insert t (R 2 ∪ R 3)) z / _))) =
        ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w at k
    rw [eq,eq] at k
    exact k.trans (by rw [marg,sum_filter]; apply sum_congr rfl; intro w _; unfold restricted; split_ifs <;> rfl)
  have ac := sub_ac hG sj
  have u : V = insert t (R 2) ∪ R 3 := by rw [ev,insert_union]
  have ex (z) : probAt M.joint X x V z = probAt M.joint X x (insert t (R 2)) z := by
    rw [u,union_comm]; apply event_less ac _ (D := R 3)
    simpa only [← union_comm (insert t (R 2)), ← u] using hx
  have ey (z) : probAt M.joint Y x V z = probAt M.joint Y x (R 3) z := by
    rw [u]; apply event_less ac _ (D := insert t (R 2))
    rwa [← u]
  have norm (z) : marg M.joint ∅ z = 1 := by rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint ac]
  have pair (z) : cond M.joint (R 2) {t} z * (cond M.joint (R 3) ∅ z *
      probAt M.joint (X ∪ Y) x V z) =
      marg (restricted M.joint X x) (R 2 ∪ {t}) z / marg M.joint {t} z *
      marg (restricted M.joint Y x) (R 3) z := by
    rw [event_product _ _ _ _ _ _ one,ex,ey,probAt,probAt,cond,cond,union_empty,norm,div_one,
      union_comm (R 2),singleton_union]
    rw [mul_left_comm (marg M.joint (R 3) z),mul_div_cancel₀ _ (positive_margin _ _ _).ne',← mul_assoc,mul_comm (_ / _) (_ / _),div_mul_div_cancel₀ (positive_margin _ _ _).ne']
  rw [← test,split_sum ab]
  simp only [pair]
  have eq (z : State n) :
      (∑ w ∈ off (R 2) z, marg (restricted M.joint X x) (R 2 ∪ {t}) w /
        marg M.joint {t} w * marg (restricted M.joint Y x) (R 3) w) =
      marg (restricted M.joint X x) {t} z / marg M.joint {t} z * marg (restricted M.joint Y x) (R 3) z := by
    rw [← sum_marg_set (restricted M.joint X x) (show Disjoint (R 2) {t} by simp [ta]) z,
      sum_div,sum_mul]
    apply sum_congr rfl
    intro w hw
    simp only [off,mem_filter] at hw
    rw [marg_congr M.joint {t} (z := w) (z' := z) (by simpa using hw.2 _ ta),
      marg_congr (restricted M.joint Y x) (R 3) (z := w) (z' := z)
        (fun i hi => hw.2 i (disjoint_right.mp ab hi))]
  simp only [eq]
  have ex' : marg (restricted M.joint X x) {t} x = marg M.joint (X ∪ {t}) x := by
    simp only [marg,sum_filter,restricted,forall_mem_union]; apply sum_congr rfl; intro w _
    split_ifs <;> tauto
  have sy : ∑ z ∈ off (R 3) x, marg (restricted M.joint Y x) (R 3) z = marg M.joint Y x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint Y x) (show Disjoint (R 3) ∅ by simp) x
  rw [cond,← ex',← sy,mul_sum]
  apply sum_congr rfl; intro z hz
  simp only [off,mem_filter] at hz
  have zt : ∀ i ∈ ({t} : Finset _), z i = x i := by simpa using hz.2 _ tb
  rw [marg_congr _ _ zt,marg_congr M.joint {t} zt]

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
private theorem marg_no_source (hG : Acyclic G) (M : Model G (fun _ => Fin m))
    (h : a ∉ ancestors G A) (x : Vec n m) :
    marg (M.doJoint {a} x) A x = marg M.joint A x := by
  let K (i : Fin n) (z : Vec n m) (v : Fin m) :=
    if i = a then (if v = x a then (1:ℝ) else 0) else M.cpt i z v
  have hK (i : Fin n) (z z' : Vec n m) (h : ∀ j ∈ G i, z j = z' j) :
      K i z = K i z' := by
    funext v
    simp [K, M.local_ i z z' h]
  have hn (i : Fin n) (z : Vec n m) : ∑ v, K i z v = 1 := by
    by_cases hi : i = a <;> simp [K, hi, M.norm]
  have e : M.doJoint {a} x = fun z => ∏ i, K i z (z i) := by
    funext z
    rw [Model.doJoint, ← erase_eq, ← mul_prod_erase _ _ (mem_univ a)]
    have hp : ∏ i ∈ univ.erase a, K i z (z i) = ∏ i ∈ univ.erase a, M.cpt i z (z i) :=
      prod_congr rfl (fun i hi => ite_eq_right (ne_of_mem_erase hi))
    simp only [hp,K,ite_eq_left rfl,mem_singleton,forall_eq]
    split_ifs <;> simp
  have hc : ∀ i ∈ ancestors G A, G i ⊆ ancestors G A :=
    fun _ hi _ hj => ancestors_parent_closed _ _ hi hj
  have sub := seed_mem_ancestors G A
  unfold Model.joint
  rw [e, ancestral hG K hK hn hc _ sub, ancestral hG M.cpt M.local_ M.norm hc _ sub]
  exact sum_congr rfl (fun z _ => prod_congr rfl (fun i hi =>
    ite_eq_right (show i ≠ a from fun e => h (e ▸ hi))))

private theorem action_sink (hJ : Acyclic J) (M : Model J (fun _ => Fin 4))
    (sink : ∀ i, t ∉ J i) (nt : t ∉ A) (x : State n) :
    marg (M.doJoint {t} x) A x = marg M.joint A x := by
  apply marg_no_source hJ
  intro h
  obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  exact nt ((reach_from_sink sink p).symm ▸ hj)

private theorem clash (hJ : Acyclic J) (h : ∀ (M : Model J (fun _ => Fin 4)) (x : State n),
    marg M.joint ({i} ∪ {j}) x = marg M.joint {i} x * marg M.joint {j} x)
    (ne : i ≠ j) (p : Reach J a i) (q : Reach J a j) : False := by
  have ds : DSep J {i} {j} ∅ := by
    apply completeSep (by simp [ne]) (by simp) (by simp)
    intro M x
    have norm : marg M.joint ∅ x = 1 := by rw [marg_empty,← M.doJoint_empty x,M.sum_doJoint hJ]
    rw [cond,cond,union_empty,union_empty,norm,div_one,h,mul_div_cancel_right₀ _ (positive_margin _ _ _).ne']
  obtain ⟨P,pi,pj,cl⟩ := moral_region J ds
  let S : Finset (Fin n) := {i} ∪ {j} ∪ ∅
  have aux (v) (hv : v ∈ S) (u) (r : Reach J u v) : P u ↔ P v := by
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head e r ih =>
      have m := (mem_ancestors_iff_reaches _ S _).mpr ⟨v,hv,r⟩
      exact Iff.trans ⟨cl _ m _ (mem_insert_of_mem e) (notMem_empty _)
        _ (mem_insert_self _ _) (notMem_empty _),cl _ m _ (mem_insert_self _ _) (notMem_empty _)
        _ (mem_insert_of_mem e) (notMem_empty _)⟩ ih
  exact pj j (by simp) (by simp) ((aux j (by simp [S]) _ q).mp
    ((aux i (by simp [S]) _ p).mpr (pi i (by simp) (by simp))))

private theorem tip_scope (hi : Tip G V y i) : i ∈ scope G (canopy G V y) := by
  obtain ⟨_,c,hc,e⟩ := hi
  exact in_scope.mpr ⟨_,hc,mem_insert_of_mem e⟩

private theorem tipB_pre (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (bt : Tip G V y i) (bi : i ∈ R 3) :
    ¬ Reach G t i := by
  intro p
  let J := bar G {t}
  have s : J.Sub G := by intro j; unfold J bar; split; exact empty_subset _; exact Subset.rfl
  obtain ⟨r,rank⟩ := id hG
  have p' : Reach J t i := by
    clear bt bi
    induction p with
    | refl => exact .refl
    | @tail v w q e ih =>
      have ne : w ≠ t := ne_of_apply_ne r ((reach_rank rank q).trans_lt (rank _ _ e)).ne'
      exact ih.tail (by simpa [J,bar,ne] using e)
  have nt := (apart hr).2.2.1
  apply clash (sub_ac hG s) _ (ne_of_mem_of_not_mem bi nt) p' (Relation.ReflTransGen.refl)
  intro M x
  have obs := top_moment hG hr hv ev s M x ∅ {i} (by simp [tip_scope bt])
    (Or.inl (empty_subset _)) (Or.inl (empty_subset _)) (Or.inl (by simpa))
  rw [empty_union,cond,empty_union,div_self (positive_margin _ _ _).ne',one_mul] at obs
  have fac (w : State n) :
      (if ∀ k ∈ ({i} ∪ {t} : Finset _), w k = x k then M.joint w else 0) =
      (if ∀ k ∈ ({i} : Finset _), w k = x k then M.doJoint {t} x w else 0) * M.cpt t x (x t) := by
    have e := M.local_ t w x (by simp [J,bar])
    by_cases h : w t = x t
    · simp only [Model.doJoint,Model.joint,← erase_eq,← mul_prod_erase univ _ (mem_univ t),
        forall_mem_union,mem_singleton,forall_eq,h,e,ite_true,and_true]
      split <;> simp [mul_comm]
    simp [Model.doJoint,h]
  have ft : marg M.joint {t} x = M.cpt t x (x t) := by
    have eq (w : State n) : (if ∀ j ∈ ({t} : Finset _), w j = x j then M.joint w else 0) =
        M.doJoint {t} x w * M.cpt t x (x t) := by
      by_cases e : w t = x t
      · have et := M.local_ t w x (by simp [J,bar])
        simp [Model.doJoint,e,Model.joint,← erase_eq,← mul_prod_erase univ _ (mem_univ t),et,mul_comm]
      simp [Model.doJoint,e]
    rw [marg,sum_filter]
    simp only [mem_singleton,forall_eq] at eq ⊢
    simp only [eq,← sum_mul,M.sum_doJoint (sub_ac hG s),one_mul]
  rw [ft,← obs]
  simp only [marg,sum_filter,sum_mul]
  exact sum_congr rfl fun w _ => fac w

private theorem top_source (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3))
    (sj : J.Sub G) (sink : ∀ i, t ∉ J i)
    (si : i ∈ scope G (canopy G V y)) (it : i ≠ t)
    (hi : i ∈ R 2 ∨ (i ∉ V ∧ DSep J {i} (R 3) (insert t (R 2))))
    (a : Fin n) (p : Reach J a i) :
    (¬ Reach J a t) ∧
    ∀ j ∈ scope G (canopy G V y), j ≠ t → i ≠ j →
      (j ∈ R 3 ∨ (j ∉ V ∧ DSep J {j} (insert t (R 2)) (R 3))) →
      (i ∈ V ∨ j ∈ V) → ¬ Reach J a j := by
  have ac := sub_ac hG sj
  have hx : ({i} : Finset _) ⊆ insert t (R 2) ∨
      (Disjoint {i} V ∧ DSep J {i} (R 3) (insert t (R 2))) := by
    simpa [it] using hi
  have e (M : Model J (fun _ => Fin 4)) (x : State n) :
      marg M.joint {i} x = cond M.joint {i} {t} x := by
    have q := top_moment hG hr hv ev sj M x {i} ∅ (by simp [si])
      (Or.inr (empty_subset _)) hx (Or.inl (empty_subset _))
    have norm : marg M.joint ∅ x = 1 := by rw [marg_empty,← M.doJoint_empty x,M.sum_doJoint ac]
    rwa [union_empty,action_sink ac M sink (by simp [it.symm]),norm,mul_one] at q
  constructor
  · intro q
    apply clash ac _ it p q
    intro M x
    rw [e,cond,div_mul_cancel₀ _ (positive_margin _ _ _).ne']
  intro j sj' jt ij hj one r
  apply clash ac _ ij p r
  intro M x
  have q := top_moment hG hr hv ev sj M x {i} {j} (union_subset (singleton_subset_iff.mpr si) (singleton_subset_iff.mpr sj'))
    (by simpa using one) hx (by simpa using hj)
  rwa [action_sink ac M sink (by simp [jt.symm,it.symm]),← e] at q

/- Keep the part leading from h to the first member a of V, and make
a the only exit. Paths onwards from a avoiding arrows out of T survive. -/
private theorem isolate_path (hG : Acyclic G) (tv : t ∈ V) (_av : a ∈ V)
    (_nh : h ∉ V) (p : Reach (under G V) h a) :
    ∃ J : Graph (Fin n), J.Sub G ∧ (∀ i, t ∉ J i) ∧ Reach J h a ∧
      (∀ j, Reach (under G {t}) a j → Reach J a j) ∧
      ∀ X Z, X ⊆ V → a ∉ X → a ∈ Z → DSep J {h} X Z := by
  classical
  let L := ancestors (under G V) {a}
  let J : Graph (Fin n) := fun i =>
    if i ∈ L then under G V i else under G {t} i \ (L \ {a})
  have sub : J.Sub G := by
    intro i j e
    unfold J at e; split at e
    · exact (mem_sdiff.mp e).1
    exact (mem_sdiff.mp (mem_sdiff.mp e).1).1
  have la : a ∈ L := seed_mem_ancestors _ _ (mem_singleton_self _)
  have only (i) (il : i ∈ L) (iv : i ∈ V) : i = a :=
    reach_from_sink (fun _ e => (mem_sdiff.mp e).2 iv) ((mem_ancestors_singleton_iff _ _ _).mp il)
  refine ⟨J,sub,?_,?_,?_,?_⟩
  · intro i; unfold J; split <;> simp [under,tv]
  · clear _nh; induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head e q ih =>
      exact ih.head (by simpa only [J,L,ite_eq_left ((mem_ancestors_singleton_iff _ _ _).mpr q)] using e)
  · obtain ⟨r,rank⟩ := id hG
    intro j q
    have le (i) (hi : i ∈ L) : r i ≤ r a :=
      reach_rank rank (reach_mono (sub_under _ _) ((mem_ancestors_singleton_iff _ _ _).mp hi))
    induction q with
    | refl => exact .refl
    | @tail i j q e ih =>
      have gi := reach_mono (sub_under _ _) q
      have ni : i ∉ L \ {a} := by
        intro hi
        exact (not_lt_of_ge (le i (mem_sdiff.mp hi).1))
          (reach_rank_strict rank gi (by simpa [eq_comm] using (mem_sdiff.mp hi).2))
      have nj : j ∉ L := fun hi => (not_lt_of_ge (le _ hi))
        ((reach_rank rank gi).trans_lt (rank _ _ (mem_sdiff.mp e).1))
      exact ih.tail (by rw [show J j = _ from ite_eq_right nj]; exact mem_sdiff.mpr ⟨e,ni⟩)
  intro X Z xv ax az
  apply sep_coloring (· ∈ L)
  · simpa [L,mem_ancestors_singleton_iff] using p
  · exact fun i hi il => ax (only i il (xv hi) ▸ hi)
  intro c _ i hi ni j hj nj
  have edge (i) (hi : i ∈ insert c (J c)) (ni : i ∉ Z) : i ∈ L ↔ c ∈ L := by
    rcases mem_insert.mp hi with rfl|e
    · rfl
    unfold J at e; split at e
    next hc => exact iff_of_true (ancestors_parent_closed _ _ hc e) hc
    next hc => exact iff_of_false (fun h => (mem_sdiff.mp e).2
      (mem_sdiff.mpr ⟨h,by simp [ne_of_mem_of_not_mem az ni |>.symm]⟩)) hc
  exact (edge i hi ni).trans (edge j hj nj).symm

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

private theorem anc_piece (hc : i ∈ ancestors G (insert y V)) :
    i ∈ canopy G V y ∨ i ∈ ancestors G V := by
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  rcases mem_insert.mp hv with rfl|hv
  · rcases reach_under_or_through V p with q|⟨u,hu,q,_⟩
    · exact Or.inl ((mem_ancestors_singleton_iff _ _ _).mpr q)
    exact Or.inr ((mem_ancestors_iff_reaches _ _ _).mpr ⟨u,hu,q⟩)
  exact Or.inr ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,hv,p⟩)

private def Zone (G : Graph (Fin n)) (V : Finset (Fin n)) (y i : Fin n) :=
  i ∈ canopy G V y ∨
    ∃ h ∈ canopy G V y, h ∈ ancestors G V ∧ i ∈ band G V h

private theorem zone_edge (hc : j ∈ ancestors G (insert y V)) (e : i ∈ G j)
    (ni : i ∉ V) : Zone G V y i ↔ Zone G V y j := by
  have top (h : j ∈ canopy G V y) : i ∈ canopy G V y :=
    ancestors_parent_closed _ _ h (mem_sdiff.mpr ⟨e,ni⟩)
  rcases anc_piece hc with h|h
  · exact iff_of_true (Or.inl (top h)) (Or.inl h)
  constructor
  · rintro (hi|⟨v,hv,av,bi⟩)
    · exact Or.inr ⟨i,hi,ancestors_parent_closed _ _ h e,
        in_band.mpr ((clan_edge h e ni).mp clan_self)⟩
    exact Or.inr ⟨v,hv,av,in_band.mpr ((clan_edge h e ni).mp (in_band.mp bi))⟩
  rintro (hj|⟨v,hv,av,bj⟩)
  · exact Or.inl (top hj)
  exact Or.inr ⟨v,hv,av,in_band.mpr ((clan_edge h e ni).mpr (in_band.mp bj))⟩

/- Failure of the outcome removal test places each remaining variable
in a family connected to the outcome. -/
private theorem zone_cover (ny : y ∉ V) (ha : a ∈ V)
    (sep : ¬ DSep G {y} {a} (V \ {a})) :
    ∃ c, Zone G V y c ∧ a ∈ insert c (G c) := by
  by_contra hn
  apply sep
  apply sep_coloring (fun i => Zone G V y i ∧ i ∉ V)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact ⟨Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _)),ny⟩
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact fun h => h.2 ha
  rw [union_assoc,singleton_union a,← erase_eq,insert_erase ha,singleton_union,erase_eq]
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ V \ {a}) :
      (Zone G V y k ∧ k ∉ V) ↔ Zone G V y c := by
    have f (z : Zone G V y c) : k ∉ V := by
      intro kv
      have e : k = a := by_contra fun ne => nk (mem_sdiff.mpr ⟨kv,by simp [ne]⟩)
      exact hn ⟨c,z,e ▸ hk⟩
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun z => ⟨z,f z⟩⟩
    exact ⟨fun z => (zone_edge hc e z.2).mp z.1,fun z => ⟨(zone_edge hc e (f z)).mpr z,f z⟩⟩
  exact (aux _ hi ni).trans (aux _ hj nj).symm

private theorem red_y (hr : Binding R t y) (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3)) (ha : a ∈ V) (ne : a ≠ t) :
    ¬ DSep G {y} {a} (V \ {a}) := by
  have ab := (apart hr).2.2.2.2.2
  subst V
  rcases mem_union.mp ((mem_insert.mp ha).resolve_left ne) with aa|bb
  · have e : insert t (R 2 ∪ R 3) \ {a} = insert t (R 2 \ {a} ∪ R 3) := by
      ext i; simp only [mem_sdiff,mem_insert,mem_singleton,mem_union]
      have := disjoint_left.mp ab aa
      grind
    rw [e]; exact (red.1 a aa).2
  have e : insert t (R 2 ∪ R 3) \ {a} = insert t (R 2 ∪ R 3 \ {a}) := by
    ext i; simp only [mem_sdiff,mem_insert,mem_singleton,mem_union]
    have := disjoint_right.mp ab bb
    grind
  rw [e]; exact (red.2 a bb).2

private theorem sink_block {X : Finset (Fin n)}
    (_hh : h ∈ ancestors G V) (ha : a ∈ band G V h) (av : a ∈ V)
    (sink : ∀ c ∈ ancestors G V, a ∉ G c) (xv : X ⊆ V)
    (dis : Disjoint (scope G (band G V h)) X) :
    DSep G X {a} (V \ (insert a X)) := by
  apply DSep.symm
  apply sep_coloring (fun i => i ∈ band G V h ∧ (i = a ∨ i ∉ V))
  · intro i hi; obtain rfl := mem_singleton.mp hi; exact ⟨ha,Or.inl rfl⟩
  · exact fun i hi p => disjoint_left.mp dis (self_scope p.1) hi
  have e : {a} ∪ X ∪ (V \ insert a X) = V := by
    ext i
    have x : i ∈ X → i ∈ V := fun h => xv h
    have a' : i = a → i ∈ V := by rintro rfl; exact av
    simp only [mem_union,mem_insert,mem_sdiff,mem_singleton]; tauto
  rw [e]
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ V \ insert a X) :
      (k ∈ band G V h ∧ (k = a ∨ k ∉ V)) ↔ c ∈ band G V h := by
    by_cases kv : k ∈ V
    · have vv : k = a ∨ k ∈ X := mem_insert.mp (by_contra fun e => nk (mem_sdiff.mpr ⟨kv,e⟩))
      rcases vv with rfl|x
      · have eq := (mem_insert.mp hk).resolve_right (sink _ hc)
        rw [← eq]; simp
      exact iff_of_false (fun z => disjoint_left.mp dis (self_scope z.1) x)
        (fun z => disjoint_left.mp dis (in_scope.mpr ⟨_,z,hk⟩) x)
    simp only [kv,not_false_eq_true,or_true,and_true,in_band]
    rcases mem_insert.mp hk with rfl|e
    · rfl
    exact clan_edge hc e kv
  exact (aux _ hi ni).trans (aux _ hj nj).symm

private theorem terminal_tip (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3)) (ha : a ∈ V) (ne : a ≠ t)
    (sink : ∀ c ∈ ancestors G V, a ∉ G c) : Tip G V y a := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨c,hc,ac⟩ := zone_cover ny ha (red_y hr red ev ha ne)
  rcases hc with hc|⟨h,ht,hh,bc⟩
  · exact ⟨ha,c,hc,(mem_insert.mp ac).resolve_left (ne_of_mem_of_not_mem ha (hidden_top ny hc))⟩
  have eq := (mem_insert.mp ac).resolve_right (sink c (clan_sub hh (in_band.mp bc)))
  subst c
  have pure := band_pure hG hr hv ev hh ht
  have no (X) (xv : X ⊆ V) (d : Disjoint (scope G (band G V h)) X) :=
    sink_block hh bc ha sink xv d
  exfalso
  have aa := self_scope (G := G) bc
  subst V
  rcases mem_union.mp ((mem_insert.mp ha).resolve_left ne) with h2|h3
  · apply (red.1 a h2).1
    have e : insert t (R 2 ∪ R 3) \ insert a (R 3) = insert t (R 2 \ {a}) := by
      ext i; simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
      have d : i ∈ R 2 → i ∉ R 3 := fun q => disjoint_left.mp ab q
      grind
    rw [← e]
    exact no _ (subset_union_right.trans (subset_insert _ _))
      (pure.resolve_right (fun d => disjoint_left.mp d aa (mem_insert_of_mem h2)))
  apply (red.2 a h3).1
  have e : insert t (R 2 ∪ R 3) \ insert a (insert t (R 2)) = R 3 \ {a} := by
    ext i; simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
    have d : i ∈ R 2 → i ∉ R 3 := fun q => disjoint_left.mp ab q
    grind
  rw [← e]
  exact no _ (insert_subset_insert _ subset_union_left)
    (pure.resolve_left (fun d => disjoint_left.mp d aa h3))

private def Leads (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (A : Finset (Fin n)) (i : Fin n) :=
  ∃ v ∈ A, Tip G V y v ∧ Reach (under G {t}) i v

private def Other (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (B : Finset (Fin n)) (i : Fin n) :=
  Reach (under G {t}) i t ∨ Leads G V t y B i

/- In a reduced binding, a latest descendant in V is either T or has
an arrow into the ancestors of Y reached without crossing V. -/
private theorem routes (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3)) (hi : i ∈ ancestors G V) :
    Leads G V t y (R 2) i ∨ Other G V t y (R 3) i := by
  classical
  obtain ⟨r,rank⟩ := id hG
  let D := V.filter (Reach G i)
  obtain ⟨k,hk,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  obtain ⟨v,hv',mx⟩ := D.exists_max_image r ⟨k,mem_filter.mpr ⟨hk,q⟩⟩
  obtain ⟨vv,p⟩ := mem_filter.mp hv'
  have sink (c) (hc : c ∈ ancestors G V) (e : v ∈ G c) : False := by
    obtain ⟨j,hj,f⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    exact (not_lt_of_ge (mx _ (mem_filter.mpr ⟨hj,(p.tail e).trans f⟩)))
      ((rank _ _ e).trans_le (reach_rank rank f))
  have tt (p : Reach G i t) : Other G V t y (R 3) i :=
    Or.inl (reach_under_of_rank rank _ p fun u hu => Or.inl (by rw [mem_singleton.mp hu]))
  by_cases ne : v = t
  · exact Or.inr (tt (ne ▸ p))
  have tip := terminal_tip hG hr hv red ev vv ne sink
  rcases reach_under_or_through {t} p with q|⟨u,hu,q,_⟩
  · rw [ev] at vv
    rcases mem_union.mp ((mem_insert.mp vv).resolve_left ne) with va|vb
    · exact Or.inl ⟨v,va,tip,q⟩
    exact Or.inr (Or.inr ⟨v,vb,tip,q⟩)
  exact Or.inr (tt (mem_singleton.mp hu ▸ q))

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
/- Classify ancestors by whether they reach an A tip in the graph
with arrows out of T removed. The moment tests exclude reaching both
an A tip and either T or a B tip. The first member of V reached from
an internal outcome ancestor must respect the same classification. -/
private def PaintOK (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (A B : Finset (Fin n)) :=
  (∀ i, Leads G V t y A i → ¬ Other G V t y B i) ∧
  (∀ h ∈ canopy G V y, ∀ i ∈ V, Reach (under G V) h i →
    (i ∈ insert t A → ¬ Other G V t y B i) ∧
    (i ∈ B → ¬ Leads G V t y A i))

private theorem lead_edge (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3))
    (ok : PaintOK G V t y (R 2) (R 3))
    (hj : j ∈ ancestors G V) (e : i ∈ G j) (nt : i ≠ t) :
    Leads G V t y (R 2) i ↔ Leads G V t y (R 2) j := by
  have e' : i ∈ under G {t} j := mem_sdiff.mpr ⟨e,by simp [nt]⟩
  constructor
  · intro hi
    apply (routes hG hr hv red ev hj).resolve_right
    rintro (p|⟨v,hv,tip,q⟩)
    · exact ok.1 _ hi (Or.inl (p.head e'))
    exact ok.1 _ hi (Or.inr ⟨_,hv,tip,q.head e'⟩)
  rintro ⟨v,hv,tip,q⟩
  exact ⟨_,hv,tip,q.head e'⟩

private theorem band_paint (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3))
    (ok : PaintOK G V t y (R 2) (R 3))
    (hh : h ∈ ancestors G V) (ht : h ∈ canopy G V y)
    (si : i ∈ scope G (band G V h)) (iv : i ∈ V) (nt : i ≠ t) :
    Leads G V t y (R 2) i ↔ i ∈ R 2 := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have tv : t ∈ V := by simp [ev]
  have u := hh
  rw [← cut_anc] at u
  obtain ⟨k,kv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp u
  have kb : k ∈ band G V h := by
    have eq (b) (r : Reach (under G V) b k) : Clan G V h b ↔ Clan G V h k := by
      induction r using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head e q ih =>
        exact (clan_edge ((mem_ancestors_iff_reaches _ _ _).mpr ⟨k,kv,reach_mono (sub_under _ _) q⟩)
          (mem_sdiff.mp e).1 (mem_sdiff.mp e).2).trans ih
    exact in_band.mpr ((eq _ p).mp clan_self)
  have parity : Leads G V t y (R 2) i ↔ Leads G V t y (R 2) k := by
    obtain ⟨c,hc,e⟩ := in_scope.mp si
    have d := clan_sub hh (in_band.mp hc)
    have first : Leads G V t y (R 2) i ↔ Leads G V t y (R 2) c := by
      rcases mem_insert.mp e with rfl|g
      · rfl
      exact lead_edge hG hr hv red ev ok d g nt
    apply first.trans
    exact clan_ind hh _ (fun _ b _ g n =>
      lead_edge hG hr hv red ev ok (clan_sub hh (in_band.mp b)) g
        (ne_of_mem_of_not_mem tv n).symm) hc kb
  obtain ⟨ca,cb⟩ := ok.2 h ht k kv p
  have iv' := iv
  rw [ev] at iv' kv
  rw [parity]
  rcases band_pure hG hr hv ev hh ht with d|d
  · have ia := (mem_union.mp ((mem_insert.mp iv').resolve_left nt)).resolve_right (disjoint_left.mp d si)
    have ka : k ∈ insert t (R 2) := mem_insert.mpr ((mem_insert.mp kv).imp_right
      (fun h => (mem_union.mp h).resolve_right (disjoint_left.mp d (self_scope kb))))
    exact iff_of_true ((routes hG hr hv red ev (clan_sub hh (in_band.mp kb))).resolve_right (ca ka)) ia
  have nk := disjoint_left.mp d (self_scope kb)
  have bk := (mem_union.mp ((mem_insert.mp kv).resolve_left (fun e => nk (mem_insert.mpr
    (Or.inl e))))).resolve_left (fun e => nk (mem_insert_of_mem e))
  exact iff_of_false (cb bk) (fun e => disjoint_left.mp d si (mem_insert_of_mem e))

private theorem painted (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3))
    (ok : PaintOK G V t y (R 2) (R 3))
    (iv : i ∈ V) (nt : i ≠ t) :
    Leads G V t y (R 2) i ↔ i ∈ R 2 := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨c,hc,e⟩ := zone_cover ny iv (red_y hr red ev iv nt)
  rcases hc with hc|⟨h,ht,hh,b⟩
  · have tip : Tip G V y i := ⟨iv,c,hc,(mem_insert.mp e).resolve_left
      (ne_of_mem_of_not_mem iv (hidden_top ny hc))⟩
    rw [ev] at iv
    rcases mem_union.mp ((mem_insert.mp iv).resolve_left nt) with ia|ib
    · exact iff_of_true ⟨i,ia,tip,.refl⟩ ia
    exact iff_of_false (fun l => ok.1 i l (Or.inr ⟨i,ib,tip,.refl⟩)) (disjoint_right.mp ab ib)
  exact band_paint hG hr hv red ev ok hh ht (in_scope.mpr ⟨_,b,e⟩) iv nt

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

private theorem paint_ok (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) :
    PaintOK G V t y (R 2) (R 3) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have tv : t ∈ V := by simp [ev]
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  have pair := disjoint_insert_left.mpr ⟨tb,ab⟩
  constructor
  · rintro i ⟨v,va,tip,q⟩
    have r := top_source hG hr hv ev (sub_under G {t}) (by intro i; simp [under])
      (tip_scope tip) (ne_of_mem_of_not_mem va ta) (Or.inl va) i q
    rintro (it|⟨j,jb,tj,p⟩)
    · exact r.1 it
    exact r.2 j (tip_scope tj) (ne_of_mem_of_not_mem jb tb)
      (ne_of_mem_of_not_mem va (disjoint_right.mp ab jb)) (Or.inl jb) (Or.inl tip.1) p
  intro h hh i iv p
  have nh := hidden_top ny hh
  have ht := (ne_of_mem_of_not_mem tv nh).symm
  obtain ⟨J,s,sink,q,lift,sep⟩ := isolate_path hG tv iv nh p
  have left : insert t (R 2) ⊆ V := by rw [ev]; exact insert_subset_insert _ subset_union_left
  have right : R 3 ⊆ V := by rw [ev]; exact subset_union_right.trans (subset_insert _ _)
  constructor
  · intro ia
    have r := top_source hG hr hv ev s sink (self_scope hh) ht
      (Or.inr ⟨nh,sep _ _ right (disjoint_left.mp pair ia) ia⟩) h .refl
    rintro (it|⟨j,jb,tj,pj⟩)
    · exact r.1 (q.trans (lift _ it))
    exact r.2 j (tip_scope tj) (ne_of_mem_of_not_mem jb tb)
      (ne_of_mem_of_not_mem tj.1 nh).symm (Or.inl jb) (Or.inr tj.1) (q.trans (lift _ pj))
  rintro ib ⟨j,ja,tj,pj⟩
  have r := top_source hG hr hv ev s sink (tip_scope tj) (ne_of_mem_of_not_mem ja ta)
    (Or.inl ja) h (q.trans (lift _ pj))
  exact r.2 h (self_scope hh) ht (ne_of_mem_of_not_mem tj.1 nh)
    (Or.inr ⟨nh,sep _ _ left (disjoint_right.mp pair ib) ib⟩) (Or.inl tj.1) .refl

/- The classification is constant across each ancestral family off T.
It separates every remaining A variable from B given T and the rest
of A, contradicting the failure of its first removal test. -/
private theorem no_A (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3)) (ok : PaintOK G V t y (R 2) (R 3)) :
    R 2 = ∅ := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro a ha
  apply (red.1 a ha).1
  have tV : t ∈ V := by simp [ev]
  have aV : a ∈ V := by simp [ev,ha]
  apply sep_coloring (fun i => ¬ Leads G V t y (R 2) i)
  · intro i hi
    have iv : i ∈ V := by simp [ev,hi]
    exact fun h => disjoint_right.mp ab hi ((painted hG hr hv red ev ok iv
      (ne_of_mem_of_not_mem hi tb)).mp h)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact not_not.mpr ((painted hG hr hv red ev ok aV (ne_of_mem_of_not_mem ha ta)).mpr ha)
  have eq : R 3 ∪ {a} ∪ insert t (R 2 \ {a}) = V := by
    rw [ev]; ext i
    have h : i = a → i ∈ R 2 := by rintro rfl; exact ha
    simp only [mem_union,mem_insert,mem_sdiff,mem_singleton]; tauto
  rw [eq]
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ insert t (R 2 \ {a})) :
      Leads G V t y (R 2) k ↔ Leads G V t y (R 2) c := by
    rcases mem_insert.mp hk with rfl|g
    · rfl
    exact lead_edge hG hr hv red ev ok hc g (fun e => nk (mem_insert.mpr (Or.inl e)))
  exact not_congr ((aux i hi ni).trans (aux j hj nj).symm)

private theorem backdoor (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (ok : PaintOK G V t y (R 2) (R 3))
    (empty : R 2 = ∅) :
    DSep (under G {t}) {t} {y} (R 3) := by
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  have v : V = insert t (R 3) := by rw [ev,empty,empty_union]
  have tv : t ∈ V := by simp [v]
  have nt : ¬ Zone G V y t := by
    rintro (ht|⟨h,ht,ah,b⟩)
    · exact hidden_top ny ht tv
    have d := (band_pure hG hr hv ev ah ht).resolve_right (fun e =>
      disjoint_left.mp e (self_scope b) (mem_insert_self _ _))
    rw [← cut_anc] at ah
    obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ah
    have bk : k ∈ band G V h := by
      have aux (i) (q : Reach (under G V) i k) : Clan G V h i ↔ Clan G V h k := by
        induction q using Relation.ReflTransGen.head_induction_on with
        | refl => rfl
        | head e r ih =>
          exact (clan_edge ((mem_ancestors_iff_reaches _ _ _).mpr ⟨k,hk,reach_mono (sub_under _ _) r⟩)
            (mem_sdiff.mp e).1 (mem_sdiff.mp e).2).trans ih
      exact in_band.mpr ((aux _ p).mp clan_self)
    have eq : k = t := (mem_insert.mp (v ▸ hk : k ∈ insert t (R 3))).resolve_right
      (disjoint_left.mp d (self_scope bk))
    subst k
    exact (ok.2 _ ht _ tv p).1 (mem_insert_self _ _) (Or.inl .refl)
  apply DSep.symm
  apply sep_coloring (fun i => Zone G V y i)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))
  · simpa using nt
  intro c hc i hi ni j hj nj
  have e : {y} ∪ {t} ∪ R 3 = insert y V := by rw [union_assoc,singleton_union,singleton_union,v]
  rw [e] at hc
  obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  have gc := (mem_ancestors_iff_reaches _ _ _).mpr ⟨_,hk,reach_mono (sub_under _ _) p⟩
  have aux (i) (hi : i ∈ insert c (under G {t} c)) (ni : i ∉ R 3) :
      Zone G V y i ↔ Zone G V y c := by
    rcases mem_insert.mp hi with rfl|g
    · rfl
    exact zone_edge gc (mem_sdiff.mp g).1 (by rw [v]; simp [ni,show i ≠ t by simpa using (mem_sdiff.mp g).2])
  exact (aux _ hi ni).trans (aux _ hj nj).symm

private theorem reduced_case (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) : C.HoldsSets G R := by
  let V := insert t (R 2 ∪ R 3)
  have ev : V = insert t (R 2 ∪ R 3) := rfl
  have ok := paint_ok hG hr hv ev
  have empty := no_A hG hr hv red ev ok
  apply (criterion_iff _ hr).mpr
  refine Or.inr (Or.inl ⟨?_,backdoor hG hr hv ev ok empty,?_⟩)
  · intro h
    obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    have iv : i ∈ V := by simp [ev,hi]
    rcases routes hG hr hv red ev (seed_mem_ancestors G V iv) with
      ⟨v,hv',_⟩|q|⟨v,bv,tip,r⟩
    · simp [empty] at hv'
    · obtain ⟨rank,h⟩ := hG
      exact (not_lt_of_ge (reach_rank h (reach_mono (sub_under _ _) q)))
        (reach_rank_strict h p (ne_of_mem_of_not_mem hi (apart hr).2.2.1).symm)
    exact tipB_pre hG hr hv ev tip bv (p.trans (reach_mono (sub_under _ _) r))
  rw [empty]
  exact sep_coloring (fun _ => False) (by simp) (by simp) (by simp)

theorem necessary : Formula.SetNecessary F (C.pruned D) := by
  intro n G hG R t y hr hv
  exact reduce_necessary hG (fun _ h v r => reduced_case hG h v r) hr hv

end



end Shape12Aux

/-! The marginally independent B branch reduces to Shape12. Its removals
are performed inside step 2, with the whole A block in the middle role. -/
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
section IndependentB
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private def passive (R : Fin 4 → Finset (Fin n)) : Fin 5 → Finset (Fin n) :=
  ![R 0, R 1, ∅, R 2, R 3]

private theorem uncondition_backdoor (hG : Acyclic G) (hr : Binding R t y)
    (hb : DSep G (R 0) (R 3) ∅)
    (ht : DSep (under G {t}) {t} {y} (R 3)) :
    DSep (under G {t}) {t} {y} ∅ := by
  let J := under G {t}
  have hJ : Acyclic J := SetTools.acyclic_subgraph hG (under_subgraph {t})
  have hb' : DSep J {t} (R 3) ∅ := by
    rw [hr.treatment] at hb
    exact sep_subgraph (under_subgraph {t}) hb
  apply SetTools.Binary.complete hJ
  intro i hi j hj M
  have hi' : i = t := mem_singleton.mp hi
  have hj' : j = y := mem_singleton.mp hj
  subst i
  subst j
  have h1 := SetTools.markov hJ M ht
  have h2 := SetTools.markov hJ M hb'
  simp only [union_empty] at h2
  have hd : Disjoint (R 3) {t} := by
    rw [← hr.treatment]
    exact hr.disjoint 3 0 (by decide)
  have hy : Disjoint (R 3) {y} := by
    rw [← hr.outcome]
    exact hr.disjoint 3 1 (by decide)
  let z : Fin n → Fin 2 := fun _ => 0
  have total := total_set M.joint hd hy z (fun w _ => joint_pos M _ w)
  have e : cond M.joint {t} {y} z = cond M.joint {t} ∅ z := by
    rw [← total]
    have e' (w : Fin n → Fin 2) :
        cond M.joint {t} (R 3 ∪ {y}) w = cond M.joint {t} ∅ w := by
      rw [union_comm, h1, h2]
    simp only [e']
    have fixed (w : Fin n → Fin 2) (hw : w ∈ off (R 3) z) :
        cond M.joint {t} ∅ w = cond M.joint {t} ∅ z := by
      exact fixed_cond M (by simpa using hd) hw
    calc
      _ = (∑ w ∈ off (R 3) z, cond M.joint (R 3) {y} w) *
          cond M.joint {t} ∅ z := by
        rw [Finset.sum_mul]
        exact sum_congr rfl fun w hw => by rw [fixed w hw]
      _ = _ := by rw [normalized M hy, one_mul]
  unfold cond at e
  have ec := (div_eq_div_iff (SetTools.massPos M {y} z)
    (SetTools.massPos M ∅ z)).mp e
  simpa [SetTools.Binary.cross, SetTools.Binary.mass, z, singleton_union,
    insert_comm] using sub_eq_zero.mpr ec

private theorem middle_drop2_passive (Q : Fin 6 → Finset (Fin n))
    (ha : Q 2 = ∅) (hb : DSep G (Q 0) (Q 4) ∅)
    (hd : DSep G (Q 5) (Q 4) (Q 0 ∪ Q 3)) : D_2 1 n G Q := by
  apply Or.inr
  simp only [Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, ha, empty_union,
    bar_empty, under_empty]
  exact ⟨SetTools.sepEmpty G _ _, Or.inr ⟨hb, hd⟩⟩

private theorem last_drop2_passive (Q : Fin 6 → Finset (Fin n))
    (ha : Q 2 = ∅) (hd : DSep G (Q 5) (Q 3 ∪ Q 0) (Q 4)) : D_2 2 n G Q := by
  apply Or.inr
  refine ⟨∅, empty_subset _, ?_⟩
  simp only [Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty]
  have hi (j : Fin 6) : isolateSet Q 0 ∅ j.castSucc = Q j := by simp [isolateSet]
  have hl : isolateSet Q 0 ∅ 6 = ∅ := by simp [isolateSet, snoc6_values]
  simp only [show (0 : Fin 7) = (0 : Fin 6).castSucc from rfl,
    show (2 : Fin 7) = (2 : Fin 6).castSucc from rfl,
    show (3 : Fin 7) = (3 : Fin 6).castSucc from rfl,
    show (4 : Fin 7) = (4 : Fin 6).castSucc from rfl,
    show (5 : Fin 7) = (5 : Fin 6).castSucc from rfl,
    hi, hl, ha, empty_union, union_empty, bar_empty, under_empty]
  exact ⟨(sep_left hd.symm subset_union_right).symm, by simp,
    SetTools.sepEmpty G _ _, hd⟩

private theorem pruned2_passive_middle (Q : Fin 5 → Finset (Fin n))
    (ha : Q 2 = ∅) (hb : DSep G (Q 0) (Q 4) ∅)
    (hm : DSep G (Q 3) (Q 4) (Q 0) ∨ DSep G (Q 1) (Q 3) (Q 0 ∪ Q 4))
    (ht : DSep (under G (Q 0)) (Q 0) (Q 1) ∅) :
    GraphCond.PrunedBy C_2.sets D_2 n G Q := by
  classical
  induction he : (Q 3).card using Nat.strong_induction_on generalizing Q with
  | ind m ih =>
    rcases (Q 3).eq_empty_or_nonempty with h0 | hn
    · exact pruned2_last Q ha h0 hb ht
    obtain ⟨v,hv⟩ := hn
    apply GraphCond.PrunedBy.step Q 1 v hv
    · rcases hm with hm | hm
      · apply middle_drop2_passive
        · simpa [isolateRole, remove, snoc5_values] using ha
        · simpa [isolateRole, remove, snoc5_values] using hb
        · have hs := SetTools.sepMove hm.symm hv
          simpa [isolateRole, remove, snoc5_values, erase_eq,
            union_assoc, union_comm, union_left_comm] using hs.symm
      · apply Or.inl
        have hs := SetTools.sepMove hm hv
        simpa [Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion, isolateRole,
          remove, snoc5_values, ha, erase_eq, union_assoc, union_comm,
          union_left_comm] using hs
    · have lt : (remove Q 1 v 3).card < (Q 3).card := by
        simpa [remove, ← erase_eq] using card_erase_lt_of_mem hv
      refine ih _ (lt.trans_eq he) (remove Q 1 v) ?_ ?_ ?_ ?_ rfl
      · simpa [remove] using ha
      · simpa [remove] using hb
      · rcases hm with hm | hm
        · exact Or.inl (by simpa [remove] using sep_left hm sdiff_subset)
        · exact Or.inr (by simpa [remove] using (sep_left hm.symm sdiff_subset).symm)
      · simpa [remove] using ht

private theorem pruned2_passive_last (Q : Fin 5 → Finset (Fin n))
    (ha : Q 2 = ∅) (hy : DSep G (Q 1) (Q 4) (Q 0 ∪ Q 3))
    (ht : DSep (under G (Q 0)) (Q 0) (Q 1) ∅) :
    GraphCond.PrunedBy C_2.sets D_2 n G Q := by
  classical
  induction he : (Q 4).card using Nat.strong_induction_on generalizing Q with
  | ind m ih =>
    rcases (Q 4).eq_empty_or_nonempty with h0 | hn
    · exact pruned2_empty Q ha h0 ht
    obtain ⟨v,hv⟩ := hn
    apply GraphCond.PrunedBy.step Q 2 v hv
    · apply Or.inl
      have hs := SetTools.sepMove hy hv
      simpa [Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion, isolateRole,
        remove, snoc5_values, ha, erase_eq, union_assoc, union_comm,
        union_left_comm] using hs
    · have lt : (remove Q 2 v 4).card < (Q 4).card := by
        simpa [remove, ← erase_eq] using card_erase_lt_of_mem hv
      refine ih _ (lt.trans_eq he) (remove Q 2 v) ?_ ?_ ?_ rfl
      · simpa [remove] using ha
      · simpa [remove] using (sep_left hy.symm sdiff_subset).symm
      · simpa [remove] using ht
end IndependentB

section IndependentBTransfer
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem passive_base (hG : Acyclic G) (hr : Binding R t y)
    (hb : DSep G (R 0) (R 3) ∅) (hc : Shape12Aux.C.HoldsSets G R) :
    GraphCond.PrunedBy C_2.sets D_2 n G (passive R) := by
  rcases (Shape12Aux.criterion_iff G hr).mp hc with ⟨ht,hy⟩ | ⟨_,ht,ha⟩ | ⟨_,ht,ha⟩
  · apply pruned2_passive_last
    · rfl
    · simpa [passive, hr.treatment, hr.outcome] using hy
    · simpa [passive, hr.treatment, hr.outcome] using ht
  · have ht' := uncondition_backdoor hG hr hb ht
    apply pruned2_passive_middle
    · rfl
    · exact hb
    · exact Or.inl (by simpa [passive, hr.treatment] using ha)
    · simpa [passive, hr.treatment, hr.outcome] using ht'
  · have ht' := uncondition_backdoor hG hr hb ht
    apply pruned2_passive_middle
    · rfl
    · exact hb
    · exact Or.inr (by simpa [passive, hr.treatment, hr.outcome] using ha)
    · simpa [passive, hr.treatment, hr.outcome] using ht'

/-- Every Shape12 removal is a removal inside the second step, when B
is marginally independent of the treatment. -/
private theorem passive_pruned (hG : Acyclic G)
    (hp : Crit.Pruned Shape12Aux.C Shape12Aux.D G R) :
    ∀ t y, Binding R t y → DSep G (R 0) (R 3) ∅ →
      GraphCond.PrunedBy C_2.sets D_2 n G (passive R) := by
  induction hp with
  | base R hc =>
    intro t y hr hb
    exact passive_base hG hr hb hc
  | step R i v hv hd _ ih =>
    intro t y hr hb
    rcases (show ∀ v : Fin 2, v = 0 ∨ v = 1 by decide) i with rfl | rfl
    · change v ∈ R 2 at hv
      have he : passive (remove R 0 v) = remove (passive R) 1 v := by
        funext j
        rcases (show ∀ v : Fin 5, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 by decide) j with rfl | rfl | rfl | rfl | rfl <;> simp [passive, remove]
      apply GraphCond.PrunedBy.step (passive R) 1 v hv
      · change (Shape12Aux.D 0).HoldsSets G (isolateRole R 0 v) at hd
        simp [Shape12Aux.D, Crit.HoldsSets, Mut.graphSets, roleUnion,
          isolateRole, remove, snoc4_values] at hd
        rcases hd with hd | hd
        · apply middle_drop2_passive
          · simp [passive, isolateRole, remove, snoc5_values]
          · simpa [passive, isolateRole, remove, snoc5_values] using hb
          · simpa [passive, isolateRole, remove, snoc5_values, union_comm] using hd.symm
        · apply Or.inl
          simpa [Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion, passive,
            isolateRole, remove, snoc5_values, union_assoc, union_comm,
            union_left_comm] using hd
      · rw [← he]
        exact ih t y (binding_remove hr 0 v) (by simpa [remove] using hb)
    · change v ∈ R 3 at hv
      have he : passive (remove R 1 v) = remove (passive R) 2 v := by
        funext j
        rcases (show ∀ v : Fin 5, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 by decide) j with rfl | rfl | rfl | rfl | rfl <;> simp [passive, remove]
      apply GraphCond.PrunedBy.step (passive R) 2 v hv
      · change (Shape12Aux.D 1).HoldsSets G (isolateRole R 1 v) at hd
        simp [Shape12Aux.D, Crit.HoldsSets, Mut.graphSets, roleUnion,
          isolateRole, remove, snoc4_values] at hd
        rcases hd with hd | hd
        · apply last_drop2_passive
          · simp [passive, isolateRole, remove, snoc5_values]
          · simpa [passive, isolateRole, remove, snoc5_values, union_comm] using hd.symm
        · apply Or.inl
          simpa [Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion, passive,
            isolateRole, remove, snoc5_values, union_assoc, union_comm,
            union_left_comm] using hd
      · rw [← he]
        apply ih t y (binding_remove hr 1 v)
        simpa [remove] using (sep_left hb.symm sdiff_subset).symm

variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- With independent T and B, the nested mixture is the B marginal. -/
theorem eval_to_shape12 (hG : Acyclic G) (hr : Binding R t y)
    (hb : DSep G (R 0) (R 3) ∅) (M : Model G V) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = (Shape12Aux.F.bindSets R).eval M.joint x := by
  rw [eval_shaped]
  simp only [shaped, ite_true, value,
    mix_marginal M hG (hr.disjoint 0 2 (by decide))
      (hr.disjoint 0 3 (by decide)) (Or.inr hb)]
  simp only [Shape12Aux.F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, biUnion_empty, off]
  apply sum_congr rfl
  intro z _
  rw [show R 3 ∪ (R 2 ∪ R 0) = R 0 ∪ (R 2 ∪ R 3) by ac_rfl]
  ring

/-- Necessity holds for the whole marginally independent B branch. -/
theorem necessary_when_B_independent (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hb : DSep G (R 0) (R 3) ∅) : H n G R := by
  have hp := Shape12Aux.necessary n G hG R t y hr (by
    intro card M x
    rw [← eval_to_shape12 hG hr hb M x]
    exact hv card M x)
  unfold H
  apply GraphCond.Pruned.base
  refine Or.inr (Or.inr (Or.inl ?_))
  refine ⟨R 2, Subset.rfl, ?_, ?_⟩
  · simp [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, isolateSet, snoc4_values,
      SetTools.sepEmpty]
  · have he : regroup ![[0], [1], [2], [4], [3]] (isolateSet R 0 (R 2)) = passive R := by
      funext j
      rcases (show ∀ v : Fin 5, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 by decide) j with rfl | rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion, isolateSet, snoc4_values, passive]
    rw [he]
    exact passive_pruned hG hp t y hr hb
end IndependentBTransfer

/-- After all established reductions, a remaining binding must also
have marginal association between T and B. -/
theorem necessary_of_remaining_associated
    (core : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
        SetFormula.ValidAll G (F.bindSets R) t y → Reduced G R →
          ¬ W_1.HoldsSets G R → (R 2).Nonempty → (R 3).Nonempty →
            ¬ DSep G (R 1) (R 3) (R 0 ∪ R 2) →
              ¬ DSep G (R 1) (R 2) (R 0 ∪ R 3) →
                ¬ DSep G (R 0) (R 3) ∅ → H n G R) :
    Formula.SetNecessary F H := by
  apply necessary_of_remaining_both
  intro n G hG R t y hr hv red hw hA hB hyB hyA
  by_cases hb : DSep G (R 0) (R 3) ∅
  · exact necessary_when_B_independent hG hr hv hb
  exact core n G hG R t y hr hv red hw hA hB hyB hyA hb

/-! Averaging the external treatment supplies a constraint which also
applies when both summed blocks are associated with treatment. -/
section TreatmentAverage
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T A B Y Q : Finset ι}

private theorem off_same {S : Finset ι} {x z : ∀ i, V i}
    (hz : z ∈ off S x) : off S z = off S x := by
  ext w
  simp only [off, mem_filter, mem_univ, true_and] at hz ⊢
  exact ⟨fun h i hi => (h i hi).trans (hz i hi),
    fun h i hi => (h i hi).trans (hz i hi).symm⟩

/-- Rebinding a summed treatment leaves the whole inner mixture fixed. -/
private theorem mix_rebound {x z : ∀ i, V i} (hz : z ∈ off T x) :
    mix M T A B z = mix M T A B x := by
  unfold mix
  rw [off_same hz]

/-- Marginalizing the external treatment changes just the outer A weight
when the outcome conditional no longer reads treatment. -/
private theorem treatment_average_value (hta : Disjoint T A) (htb : Disjoint T B)
    (hty : Disjoint T Y) (htq : Disjoint T Q) (x : ∀ i, V i) :
    (∑ u ∈ off T x, cond M.joint T ∅ u * value M T Y A B Q u) =
    ∑ z ∈ off (A ∪ B) x, cond M.joint A ∅ z *
      (cond M.joint Y Q z * mix M T A B z) := by
  have htd := disjoint_union_right.mpr ⟨hta, htb⟩
  unfold value
  calc
    _ = ∑ u ∈ off T x, ∑ z ∈ off (A ∪ B) u,
        cond M.joint T ∅ z * (cond M.joint A T z *
          (cond M.joint Y Q z * mix M T A B z)) := by
      refine sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun z hz => ?_
      rw [fixed_cond M (Y := T) (K := ∅) (by simpa using htd.symm) hz]
    _ = ∑ z ∈ off (A ∪ B) x, ∑ u ∈ off T z,
        cond M.joint T ∅ u * (cond M.joint A T u *
          (cond M.joint Y Q u * mix M T A B u)) := by
      rw [← split_sum htd.symm, union_comm (A ∪ B) T, split_sum htd]
    _ = _ := by
      refine sum_congr rfl fun z _ => ?_
      calc
        _ = (∑ u ∈ off T z, cond M.joint T ∅ u * cond M.joint A T u) *
            (cond M.joint Y Q z * mix M T A B z) := by
          rw [Finset.sum_mul]
          refine sum_congr rfl fun u hu => ?_
          rw [fixed_cond M (disjoint_union_right.mpr ⟨hty, htq⟩) hu, mix_rebound M hu]
          ring
        _ = _ := by
          have h := total_set M.joint hta (disjoint_empty_right T) z
            (fun w _ => joint_pos M _ w)
          simpa only [union_empty] using congrArg
            (fun v : ℝ => v * (cond M.joint Y Q z * mix M T A B z)) h
end TreatmentAverage

namespace Shape36Aux
open IdTheory Finset

/-- The shape: (sum_{a, b} P(a) P(y | a, b, t) (sum_{t} P(b | t) P(t | a))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 1 {0, 2, 3}) (.sum {0} (.mul (.prob 3 {0}) (.prob 0 {2}))))))

/-- The criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ ({T} ⊥ {Y} | {A} in G[under T]) ∧ ({T} ⊥ {A} | {} in G[bar T])) ∨ (({Y} ⊥ {A} | {T, B} in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({T} ⊥ {B} | {} in G[bar T])) ∨ (({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A, B} in G[under T]) ∧ ({T} ⊥ {A, B} | {} in G[bar T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2]) (.dsep ⟨[0], []⟩ [0] [2] []))) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[0], []⟩ [0] [3] []))) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2, 3]) (.dsep ⟨[0], []⟩ [0] [2, 3] []))))))

/-- When a variable `C` may be removed, from A: (({Y} ⊥ {C} | {T, A, B} in G) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T, B} ⊥ {C} | {A} in G)) ∨ (({T, B} ⊥ {C} | {A} in G) ∧ ({T, Y, B} ⊥ {C} | {A} in G))); from B: (({Y} ⊥ {C} | {T, A, B} in G) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0, 3] [4] [2])) (.and (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [0, 1, 3] [4] [2])))), (.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3])))]
/- The treatment in the inner sum is averaged out. The resulting weight
is the mixture of two independent conditional draws given a common treatment.
The proof uses the connected table tests from SetShape13.

1. Induct on the total size of the two blocks using removal_preserves.
2. Apply the tests to families connected to the outcome. The density ratio
   in a centered test has a numerator independent of the outer treatment.
   Summing over that treatment excludes it from the component (flat_t).
   The mixture then factors on the restricted graph (band_pure).
3. In a reduced binding, terminal variables have arrows into the outcome
   region. A test of each one rules out descendants of t. The component
   restriction also gives backdoor separation given both blocks.
4. In the graph without arrows out of t, a binary test on each pair of
   boundary variables gives separation given t (mix_sink). Propagate
   this separation through the ancestral families to obtain blocks_sep.
   The fourth disjunct of C now holds, including for empty blocks. -/

open IdTheory.SetTools
set_option maxHeartbeats 1600000
section
private def Reach {n : ℕ} (G : Graph (Fin n)) (s i : Fin n) : Prop :=
  Relation.ReflTransGen (fun p c => p ∈ G c) s i

private theorem inflate_iterate_fixed {n : ℕ}
    (step : Finset (Fin n) → Finset (Fin n))
    (hinflate : ∀ S, S ⊆ step S) (S : Finset (Fin n)) :
    step (step^[n] S) = step^[n] S := by
  classical
  let L := fun k : ℕ => step^[k] S
  have hinc (k : ℕ) : L k ⊆ L (k + 1) := by
    change _ ⊆ step^[k + 1] S
    rw [Function.iterate_succ_apply']
    exact hinflate _
  by_contra hn
  have hstrict (k : ℕ) (hk : k ≤ n) : (L k).card < (L (k + 1)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hinc k, ?_⟩
    intro he
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have hfix : step (L k) = L k := by
      simpa only [L, Function.iterate_succ_apply'] using he.symm
    have hsame : L n = L k := calc
      L n = L (d + k) := congrArg L (hd.trans (Nat.add_comm k d))
      _ = L k := by
        change step^[d + k] S = L k
        rw [Function.iterate_add_apply]
        exact Function.iterate_fixed hfix d
    apply hn
    change step (L n) = L n
    rw [hsame, hfix]
  have hsize (k : ℕ) (hk : k ≤ n + 1) : k ≤ (L k).card := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact (ih (Nat.le_of_succ_le hk)).trans_lt (hstrict k (Nat.le_of_succ_le_succ hk))
  have hmax : (L (n + 1)).card ≤ n := by simpa using Finset.card_le_univ (L (n + 1))
  exact Nat.not_succ_le_self n ((hsize (n + 1) le_rfl).trans hmax)

private theorem seed_mem_ancestors {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) : S ⊆ ancestors G S := by
  have h (k : ℕ) : S ⊆ (addParents G)^[k] S := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Finset.subset_union_left
  simpa [ancestors] using h n

private theorem ancestors_parent_closed {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) {i j : Fin n}
    (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S := by
  have hf : addParents G (ancestors G S) = ancestors G S := by
    simpa [ancestors] using
      inflate_iterate_fixed (addParents G) (fun _ => Finset.subset_union_left) S
  rw [← hf]
  simp only [addParents, mem_union, mem_filter, mem_univ, true_and]
  exact Or.inr ⟨i, hi, hj⟩

private theorem mem_ancestors_iff_reaches {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) (i : Fin n) :
    i ∈ ancestors G S ↔ ∃ j ∈ S, Reach G i j := by
  refine ⟨?_, ?_⟩
  · have h (k : ℕ) {i : Fin n} (hi : i ∈ (addParents G)^[k] S) :
        ∃ j ∈ S, Reach G i j := by
      induction k generalizing i with
      | zero => exact ⟨i, hi, .refl⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply'] at hi
        simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hi
        rcases hi with hi | ⟨j, hj, hij⟩
        · exact ih hi
        · obtain ⟨u, hu, p⟩ := ih hj
          exact ⟨u, hu, p.head hij⟩
    simpa [ancestors] using fun hi => h n hi
  · rintro ⟨j, hj, p⟩
    exact Relation.ReflTransGen.head_induction_on p (seed_mem_ancestors G S hj)
      (fun he _ ih => ancestors_parent_closed G S ih he)

private theorem mem_ancestors_singleton_iff {n : ℕ} (G : Graph (Fin n)) (i j : Fin n) :
    i ∈ ancestors G {j} ↔ Reach G i j := by
  rw [mem_ancestors_iff_reaches]
  simp

private theorem reach_rank {n : ℕ} {G : Graph (Fin n)} {rank : Fin n → ℕ}
    (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {s v : Fin n} (p : Reach G s v) : rank s ≤ rank v := by
  induction p with
  | refl => exact le_rfl
  | tail _ he ih => exact ih.trans (hRank _ _ he).le

private theorem reach_rank_strict {n : ℕ} {G : Graph (Fin n)} {rank : Fin n → ℕ}
    (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {s v : Fin n} (p : Reach G s v) (hsv : s ≠ v) : rank s < rank v := by
  cases p with
  | refl => exact (hsv rfl).elim
  | tail p he => exact (reach_rank hRank p).trans_lt (hRank _ _ he)

private theorem reach_under_or_through {n : ℕ} {G : Graph (Fin n)} (S : Finset (Fin n))
    {s v : Fin n} (p : Reach G s v) :
    Reach (under G S) s v ∨ ∃ u ∈ S, Reach G s u ∧ Reach G u v := by
  induction p with
  | refl => exact Or.inl .refl
  | @tail i j p he ih =>
    rcases ih with ph | ⟨u, hu, hp, hq⟩
    · by_cases hi : i ∈ S
      · exact Or.inr ⟨i, hi, p, .single he⟩
      · exact Or.inl (ph.tail (mem_sdiff.mpr ⟨he, hi⟩))
    · exact Or.inr ⟨u, hu, hp, hq.tail he⟩

private theorem reach_under_of_rank {n : ℕ} {G : Graph (Fin n)}
    {rank : Fin n → ℕ} (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    (S : Finset (Fin n)) {s v : Fin n} (p : Reach G s v)
    (hS : ∀ u ∈ S, rank v ≤ rank u ∨ rank u < rank s) :
    Reach (under G S) s v := by
  induction p with
  | refl => exact .refl
  | @tail i j p he ih =>
    have h := hRank j i he
    have hi : i ∉ S := by
      intro hi
      rcases hS i hi with hji | his
      · exact (not_lt_of_ge hji) h
      · exact (not_lt_of_ge (reach_rank hRank p)) his
    refine (ih (fun u hu => (hS u hu).imp_left (fun hju => h.le.trans hju))).tail ?_
    exact mem_sdiff.mpr ⟨he, hi⟩

private theorem reach_from_sink {n : ℕ} {G : Graph (Fin n)} {s v : Fin n}
    (hs : ∀ i, s ∉ G i) (p : Reach G s v) : s = v := by
  rcases p.cases_head with h | ⟨i, hi, _⟩
  · exact h
  · exact (hs i hi).elim

private theorem reach_mono {n : ℕ} {G H : Graph (Fin n)} (h : G.Sub H)
    {s v : Fin n} (p : Reach G s v) : Reach H s v :=
  Relation.ReflTransGen.mono (fun _ j hj => h j hj) s v p

private theorem sum_drop_nonancestors {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    {card : Fin n → ℕ} (K : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (hK : ∀ i x x', (∀ j ∈ G i, x j = x' j) → K i x = K i x')
    (hn : ∀ i x, ∑ v, K i x v = 1)
    (S D : Finset (Fin n)) (hS : ∀ i ∈ S, G i ⊆ S) (hD : D ⊆ S)
    (x : ∀ j, Fin (card j)) (U : Finset (Fin n)) (hU : Disjoint S U) :
    (∑ z ∈ off (D ∪ U) x, ∏ i ∈ S ∪ U, K i z (z i)) =
      ∑ z ∈ off D x, ∏ i ∈ S, K i z (z i) := by
  classical
  obtain ⟨rank, hrank⟩ := hG
  induction U using Finset.strongInduction with
  | H U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨m, hm, hmax⟩ := U.exists_max_image rank hne
    have hmS : m ∉ S := fun h => Finset.disjoint_left.mp hU h hm
    have hmD : m ∉ D := fun h => hmS (hD h)
    have hmfree : m ∉ D ∪ U.erase m := by simp [hmD]
    have hmprod : m ∉ S ∪ U.erase m := by simp [hmS]
    have hchild : ∀ i ∈ S ∪ U.erase m, m ∉ G i := by
      intro i hi he
      rcases mem_union.mp hi with hi | hi
      · exact hmS (hS i hi he)
      · exact (not_lt_of_ge (hmax i (mem_of_mem_erase hi))) (hrank i m he)
    have hself : m ∉ G m := fun he => (lt_irrefl _) (hrank m m he)
    have he (L : Finset (Fin n)) : L ∪ U = insert m (L ∪ U.erase m) := by
      rw [← union_insert, insert_erase hm]
    rw [he D, sum_off_insert hmfree, he S]
    have hterm (z : ∀ j, Fin (card j)) (u : Fin (card m)) :
        (∏ i ∈ insert m (S ∪ U.erase m), K i (Function.update z m u)
          (Function.update z m u i)) =
          K m z u * ∏ i ∈ S ∪ U.erase m, K i z (z i) := by
      rw [prod_insert hmprod, Function.update_self]
      congr 1
      · exact congrFun (hK m _ _ fun j hj =>
          Function.update_of_ne (show j ≠ m from fun e => hself (e ▸ hj)) u z) u
      · apply prod_congr rfl
        intro i hi
        rw [Function.update_of_ne (show i ≠ m from fun e => hmprod (e ▸ hi))]
        exact congrFun (hK i _ _ fun j hj =>
          Function.update_of_ne (show j ≠ m from fun e => hchild i hi (e ▸ hj)) u z) (z i)
    simp only [hterm, ← sum_mul, hn, one_mul]
    exact ih _ (erase_ssubset hm) (hU.mono_right (erase_subset _ _))

section Sets

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

private theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

private theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)

private theorem ancestral (hG : Acyclic G)
    (K : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (hK : ∀ i x x', (∀ j ∈ G i, x j = x' j) → K i x = K i x')
    (hn : ∀ i x, ∑ v, K i x v = 1)
    {S : Finset (Fin n)} (hS : ∀ i ∈ S, G i ⊆ S)
    (Z : Finset (Fin n)) (hz : Z ⊆ S) (x : ∀ j, Fin (card j)) :
    marg (fun z => ∏ i, K i z (z i)) Z x =
      ∑ z ∈ off (S \ Z) x, ∏ i ∈ S, K i z (z i) := by
  have hu : S \ Z ∪ (univ \ S) = univ \ Z := by
    ext i
    simp only [mem_union, mem_sdiff, mem_univ, true_and]
    have hh : i ∈ Z → i ∈ S := fun h => hz h
    tauto
  have h := sum_drop_nonancestors hG K hK hn S (S \ Z) hS sdiff_subset x (univ \ S)
    (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi)
  rw [hu, show S ∪ (univ \ S) = univ by ext; simp] at h
  rw [← h]
  unfold marg off
  apply sum_congr _ (fun _ _ => rfl)
  ext z
  simp

private theorem globalMarkov (hG : Acyclic G)
    (M : Model G (fun i => Fin (card i))) {X Y Z : Finset (Fin n)}
    (hd : DSep G X Y Z) (x : ∀ j, Fin (card j)) :
    cond M.joint X (Y ∪ Z) x = cond M.joint X Z x := by
  exact SetTools.markov hG M hd x

private theorem sum_cond_added (P : (∀ i, Fin (card i)) → ℝ)
    (S H : Finset (Fin n)) {v : Fin n} (hv : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) :
    ∑ u, cond P (insert v S) H (Function.update x v u) = cond P S H x := by
  have he (u : Fin (card v)) : marg P H (Function.update x v u) = marg P H x :=
    marg_congr _ _ fun i hi => Function.update_of_ne (by rintro rfl; exact hh hi) _ _
  simp only [cond, insert_union, he, ← sum_div]
  rw [sum_marg_insert P (by simp [hv,hh])]

private theorem tot (M : Model G (fun i => Fin (card i))) (S H : Finset (Fin n))
    {v : Fin n} (hs : v ∉ S) (hh : v ∉ H) (x : ∀ i, Fin (card i)) :
    ∑ u, cond M.joint S (insert v H) (Function.update x v u) *
      cond M.joint {v} H (Function.update x v u) = cond M.joint S H x := by
  rw [← sum_cond_added M.joint S H hs hh x]
  apply sum_congr rfl
  intro u _
  simp only [cond, ← insert_eq, insert_union, union_insert]
  rw [div_mul_div_cancel₀ (positive_margin M _ _).ne']

private theorem const_cond (P : (∀ i, Fin (card i)) → ℝ)
    {S H : Finset (Fin n)} {v : Fin n} (hs : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) (u : Fin (card v)) :
    cond P S H (Function.update x v u) = cond P S H x :=
  cond_congr _ _ _ fun i hi => Function.update_of_ne
    (fun e : i = v => (show v ∉ S ∪ H by simp [hs,hh]) (e ▸ hi)) _ _

variable {R : Fin 4 → Finset (Fin n)}

private theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  have hh (i j : Fin 4) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_,?_,?_,hh 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.treatment] using hh 0 3 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)
  · simpa [hr.outcome] using hh 1 3 (by decide)

private theorem removed (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have hsub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases h : j = i.succ.succ
    · subst j
      simpa only [remove, Function.update_self] using
        (sdiff_subset : R i.succ.succ \ {v} ⊆ R i.succ.succ)
    · simp [remove, Function.update_of_ne h]
  refine ⟨?_,?_,fun j k hjk => (hr.disjoint j k hjk).mono (hsub j) (hsub k)⟩
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.treatment]
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.outcome]

private theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

private theorem sep_coloring {X Y Z : Finset (Fin n)} (P : Fin n → Prop)
    (hx : ∀ i ∈ X, P i) (hy : ∀ i ∈ Y, ¬ P i)
    (he : ∀ c ∈ ancestors G (X ∪ Y ∪ Z),
      ∀ i ∈ insert c (G c), i ∉ Z → ∀ j ∈ insert c (G c), j ∉ Z → (P i ↔ P j)) :
    DSep G X Y Z := by
  have step (A : Finset (Fin n)) (h : A = ancestors G (X ∪ Y ∪ Z))
      (i j : Fin n) (hi : i ∉ Z) (hj : j ∉ Z) (e : moralAdj G A i j) : P i ↔ P j := by
    subst A
    rcases e with ⟨iA,jA,hji|hij|⟨c,hc,hic,hjc⟩⟩
    · exact he i iA i (mem_insert_self _ _) hi j (mem_insert_of_mem hji) hj
    · exact he j jA i (mem_insert_of_mem hij) hi j (mem_insert_self _ _) hj
    · exact he c hc i (mem_insert_of_mem hic) hi j (mem_insert_of_mem hjc) hj
  have inv (U V : Finset (Fin n)) (h : U ∪ V = X ∪ Y)
      (k : ℕ) (i : Fin n)
      (hi : i ∈ (addNeighbours G (ancestors G (U ∪ V ∪ Z)) Z)^[k] (U \ Z)) :
      i ∉ Z ∧ ∃ u ∈ U, (P u ↔ P i) := by
    induction k generalizing i with
    | zero =>
      obtain ⟨hu,hz⟩ := mem_sdiff.mp hi
      exact ⟨hz, i, hu, Iff.rfl⟩
    | succ k ih =>
      simp only [Function.iterate_succ_apply', addNeighbours,mem_union,mem_filter,mem_univ,
        true_and] at hi
      rcases hi with hi | ⟨hz,j,hj,he⟩
      · exact ih i hi
      obtain ⟨hjz,u,hu,hp⟩ := ih j hj
      exact ⟨hz,u,hu,hp.trans (step _ (by rw [h]) j i hjz hz he)⟩
  constructor
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨_,u,hu,hp⟩ := inv X Y rfl _ i hi
    exact hy i (mem_sdiff.mp hj).1 (hp.mp (hx u hu))
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨_,u,hu,hp⟩ := inv Y X (union_comm _ _) _ i hi
    exact hy u hu (hp.mpr (hx i (mem_sdiff.mp hj).1))

private theorem moral_region (G : Graph (Fin n)) {X Y Z : Finset (Fin n)}
    (hd : DSep G X Y Z) :
    ∃ P : Fin n → Prop, (∀ i ∈ X, i ∉ Z → P i) ∧ (∀ i ∈ Y, i ∉ Z → ¬ P i) ∧
    (∀ c ∈ ancestors G (X ∪ Y ∪ Z),
     ∀ i ∈ insert c (G c), i ∉ Z → ∀ j ∈ insert c (G c), j ∉ Z → P i → P j) := by
  let S := ancestors G (X ∪ Y ∪ Z)
  let L := addNeighbours G S Z
  let R := L^[n] (X \ Z)
  have hr : L R = R := inflate_iterate_fixed L (fun _ => subset_union_left) _
  have hx : X \ Z ⊆ R := by
    have hh (k : ℕ) : X \ Z ⊆ L^[k] (X \ Z) := by
      induction k with
      | zero => exact Subset.rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans subset_union_left
    exact hh n
  have hy : Disjoint R (Y \ Z) := by simpa only [DSepDir, Fintype.card_fin] using hd.1
  refine ⟨fun i => i ∈ R,fun i h hz => hx (mem_sdiff.mpr ⟨h,hz⟩),
    fun i hi hz hr => disjoint_left.mp hy hr (mem_sdiff.mpr ⟨hi,hz⟩),?_⟩
  intro c hc i hi _ j hj jz hir
  by_cases he : i = j
  · exact he ▸ hir
  rw [← hr]
  simp only [L, addNeighbours, mem_union, mem_filter, mem_univ, true_and]
  have hu : insert c (G c) ⊆ S :=
    insert_subset hc (fun _ e => ancestors_parent_closed G _ hc e)
  refine Or.inr ⟨jz,i,hir,hu hi,hu hj,?_⟩
  rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
  · exact (he rfl).elim
  · exact Or.inl hj
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr ⟨c,hc,hi,hj⟩)

private theorem smaller_sep {X Y Z W : Finset (Fin n)} (h : DSep G X Y Z)
    (sub : W ⊆ Y) (dz : Disjoint W Z) (dx : Disjoint X Z) : DSep G X W Z := by
  obtain ⟨P,l,r,c⟩ := moral_region _ h
  apply sep_coloring P (fun _ m => l _ m (disjoint_left.mp dx m))
    (fun _ m => r _ (sub m) (disjoint_left.mp dz m))
  intro i hi p hp np q hq nq
  obtain ⟨v,hv,e⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  have m := (mem_ancestors_iff_reaches G (X ∪ Y ∪ Z) i).mpr
    ⟨v,union_subset_union (union_subset_union Subset.rfl sub) Subset.rfl hv,e⟩
  exact ⟨c i m p hp np q hq nq,c i m q hq nq p hp np⟩

-- Each term is P(t′, A) P(t′, B) / P(t′).
private noncomputable def row (P : (∀ i, Fin (card i)) → ℝ) (A B : Finset (Fin n))
    (t : Fin n) (z : ∀ i, Fin (card i)) :=
  marg P (insert t A) z * marg P (insert t B) z / marg P {t} z

private noncomputable def mixW (P : (∀ i, Fin (card i)) → ℝ) (A B : Finset (Fin n))
    (t : Fin n) (z : ∀ i, Fin (card i)) :=
  ∑ v, row P A B t (Function.update z t v)

private theorem mix_congr (P : (∀ i, Fin (card i)) → ℝ) (t : Fin n)
    {x z : ∀ i, Fin (card i)} (e : ∀ i ∈ A ∪ B, x i = z i) :
    mixW P A B t x = mixW P A B t z := by
  have aux (v : Fin (card t)) (S : Finset (Fin n)) (hs : S ⊆ insert t (A ∪ B)) :
      marg P S (Function.update x t v) = marg P S (Function.update z t v) := by
    apply marg_congr
    intro i hi
    by_cases h : i = t
    · subst i; simp
    rw [Function.update_of_ne h,Function.update_of_ne h,e _ ((mem_insert.mp (hs hi)).resolve_left h)]
  exact sum_congr rfl fun v _ => by
    rw [row,row,aux v _ (insert_subset_insert t subset_union_left),
      aux v _ (insert_subset_insert t subset_union_right),aux v _ (by simp)]

private theorem mix_swap (P : (∀ i, Fin (card i)) → ℝ) (A B : Finset (Fin n))
    (t : Fin n) (x : ∀ i, Fin (card i)) : mixW P B A t x = mixW P A B t x := by
  exact sum_congr rfl fun _ _ => by rw [row,row,mul_comm]

private noncomputable def score (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, mixW P A B t z * cond P {y} (insert t (A ∪ B)) z

private theorem normM (hg : Acyclic G) (M : Model G (fun i => Fin (card i)))
    (x : ∀ i, Fin (card i)) : marg M.joint ∅ x = 1 := by
  rw [marg_empty,← M.doJoint_empty x,M.sum_doJoint hg]

private theorem eval_score (hG : Acyclic G) (hr : Binding R t y)
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = score M.joint t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion,
    hr.treatment, hr.outcome, score, ← insert_eq]
  change (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
    (cond M.joint {y} (insert t (R 2 ∪ R 3)) z * ∑ w ∈ off {t} z,
       cond M.joint (R 3) {t} w * cond M.joint {t} (R 2) w)) = _
  apply sum_congr rfl
  intro z _
  rw [← insert_empty_eq t, sum_off_insert (notMem_empty t),off_empty,sum_singleton,
    mixW, sum_mul,mul_sum,mul_sum]
  apply sum_congr rfl
  intro v _
  have a := marg_congr M.joint (R 2) (z := Function.update z t v) (z' := z)
    (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi (apart hr).2.1) _ _)
  simp only [cond,row,insert_empty,union_empty,normM hG,div_one,union_comm (R 3) {t},singleton_union,a]
  rw [mul_left_comm,← mul_assoc (marg M.joint (R 2) z),mul_right_comm (marg M.joint (R 2) z),
    mul_div_cancel₀ _ (positive_margin M _ _).ne']
  ring

private theorem row_sum (P : (∀ i, Fin (card i)) → ℝ) {v : Fin n}
    (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (x : ∀ i, Fin (card i)) :
    ∑ u, mixW P (insert v A) B t (Function.update x v u) = mixW P A B t x := by
  unfold mixW
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  have aux (S : Finset (Fin n)) (ns : v ∉ S) (u : Fin (card v)) :
      marg P S (Function.update (Function.update x t b) v u) = marg P S (Function.update x t b) :=
    marg_congr _ _ fun _ h => Function.update_of_ne (ne_of_mem_of_not_mem h ns) _ _
  simp only [Function.update_comm ht,row,insert_comm t v,
    aux (insert t B) (by simp [ht,hb]),aux {t} (by simp [ht]),← sum_div,← sum_mul]
  rw [sum_marg_insert P (by simp [ht,ha])]

private theorem weight_sum (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (x : ∀ i, Fin (card i)) :
    ∑ w ∈ off (A ∪ B) x, mixW M.joint A B t w = 1 := by
  induction A using Finset.induction_on with
  | @insert v A hv ih =>
    obtain ⟨nb,d⟩ := disjoint_insert_left.mp ab
    rw [insert_union,sum_off_insert (by simp [hv,nb])]
    simp only [row_sum _ hv nb (ne_of_mem_of_not_mem (mem_insert_self v A) ta)]
    exact ih (fun h => ta (mem_insert_of_mem h)) d
  | empty =>
    simp only [empty_union,mix_swap _ B ∅]
    induction B using Finset.induction_on with
    | @insert v B hv ih =>
      rw [sum_off_insert hv]
      simp only [row_sum _ hv (notMem_empty v) (ne_of_mem_of_not_mem (mem_insert_self v B) tb)]
      exact ih (fun h => tb (mem_insert_of_mem h)) (by simp)
    | empty =>
      simp only [off_empty,sum_singleton,mixW,row,insert_empty,
        mul_div_cancel_right₀ _ (positive_margin M _ _).ne']
      exact (sum_marg_insert M.joint (notMem_empty t) x).trans (normM hG _ _)

private theorem mix_chain (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (ht : v ≠ t) (ta : t ∉ A)
    (hd : DSep G (insert t B) {v} A) (x : ∀ i, Fin (card i)) :
    mixW M.joint (insert v A) B t x =
      mixW M.joint A B t x * cond M.joint {v} (insert t (A ∪ B)) x := by
  have ds := smaller_sep hd.symm (by simp : ({t} : Finset _) ⊆ insert t B)
    (by simp [ta]) (by simp [ha])
  have he : cond M.joint {v} (insert t (A ∪ B)) x = cond M.joint {v} A x := by
    simpa [union_comm] using globalMarkov hG M hd.symm x
  rw [he,mixW,mixW,sum_mul]
  apply sum_congr rfl
  intro b _
  let z := Function.update x t b
  have eq : marg M.joint (insert t (insert v A)) z = cond M.joint {v} A x * marg M.joint (insert t A) z := by
    have h := globalMarkov hG M ds z
    rw [singleton_union,const_cond _ (by simp [ht.symm] : t ∉ ({v} : Finset _)) ta] at h
    rw [← h,cond,singleton_union,insert_comm t v,div_mul_cancel₀ _ (positive_margin M _ _).ne']
  rw [row,row,eq]
  ring

private theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    (ta : t ∉ A) {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G (insert t B) {v} A ∨ DSep G {y} {v} (insert t (A ∪ B)))
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) B x = score M.joint t y A B x := by
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]
  have vn : v ∉ insert t (A ∪ B) := by simp [ht,ha,hb]
  unfold score
  rw [insert_union, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [insert_comm t v]
  rcases hd with hd | hd
  · have e (u : Fin (card v)) : mixW M.joint A B t (Function.update z v u) = mixW M.joint A B t z :=
      mix_congr _ _ (fun _ hi => Function.update_of_ne
        (ne_of_mem_of_not_mem hi (by simp [ha,hb] : v ∉ A ∪ B)) _ _)
    simp only [mix_chain hG M ha ht ta hd,e]
    rw [← tot M {y} (insert t (A ∪ B)) hyv vn z, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v (insert t (A ∪ B))) w =
        cond M.joint {y} (insert t (A ∪ B)) w := globalMarkov hG M hd w
    simp only [he,const_cond M.joint hyv vn, ← sum_mul]
    rw [row_sum _ ha hb ht]

private theorem swap_score (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) :
    score P t y A B x = score P t y B A x := by
  unfold score
  rw [union_comm]
  exact sum_congr rfl fun z _ => by rw [mix_swap P A B]

private theorem delB (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    (tb : t ∉ B) {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G (insert t A) {v} B ∨ DSep G {y} {v} (insert t (A ∪ B)))
    (x : ∀ i, Fin (card i)) :
    score M.joint t y A (insert v B) x = score M.joint t y A B x := by
  rw [swap_score,swap_score _ _ _ A B]
  rw [union_comm] at hd
  exact delA hG M tb hb ha ht hy hd x

-- In D the separation from the larger set implies separation from t.
private theorem dropA_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
    DSep G (insert t (R 3)) {v} (R 2 \ {v}) ∨ DSep G {y} {v} (insert t ((R 2 \ {v}) ∪ R 3)) := by
  have h0 : isolateRole R 0 v 0 = {t} := by
    change remove R 0 v 0 = _
    exact (removed hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (removed hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = R 3 := by
    change Function.update R 2 (R 2 \ {v}) 3 = _
    rw [Function.update_of_ne (by decide)]
  have h4 : isolateRole R 0 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]
  have hsub := fun (B A : Finset (Fin n)) (h : DSep G (insert t B) {v} A)
    (nt : t ∉ A) (nv : v ∉ A) => smaller_sep h.symm (by simp : ({t} : Finset _) ⊆ insert t B)
      (by simp [nt]) (by simp [nv])
  have ha := (apart hr).2.1
  have u := hsub (R 3) (R 2 \ {v})
  have u' := fun h => (u h (by simp [ha]) (by simp)).symm
  constructor
  · exact fun e => e.elim Or.inr (fun q => q.elim (fun f => Or.inl f.2) (fun f => Or.inl f.1))
  · rintro (h|h)
    · exact Or.inr (Or.inl ⟨u' h,h⟩)
    exact Or.inl h

private theorem dropB_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
    DSep G (insert t (R 2)) {v} (R 3 \ {v}) ∨ DSep G {y} {v} (insert t ((R 2) ∪ (R 3 \ {v}))) := by
  have h1 : isolateRole R 1 v 1 = {y} := (removed hr 1 v).outcome
  have h0 : isolateRole R 1 v 0 = {t} := (removed hr 1 v).treatment
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]
  have hsub := fun (B A : Finset (Fin n)) (h : DSep G (insert t B) {v} A)
    (nt : t ∉ A) (nv : v ∉ A) => smaller_sep h.symm (by simp : ({t} : Finset _) ⊆ insert t B)
      (by simp [nt]) (by simp [nv])
  have hb := (apart hr).2.2.1
  have w := hsub (R 2) (R 3 \ {v})
  have w' := fun h => (w h (by simp [hb]) (by simp)).symm
  constructor
  · exact fun e => e.elim Or.inr (fun q => Or.inl q.2)
  · rintro (h|h)
    · exact Or.inr ⟨w' h,h⟩
    exact Or.inl h

-- Both alternatives for each of the two roles give equality for every
-- model, even when the set left after deleting the variable is empty.
theorem removal_preserves (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_score hG hr, eval_score hG (removed hr i v)]
  obtain ⟨_,hta,htb,hya,hyb,hab⟩ := apart hr
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    change score _ _ _ _ _ _ =
      score _ _ _ (Function.update R 2 (R 2 \ {v}) 2) (Function.update R 2 (R 2 \ {v}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have hh := delA hG M (by simp [hta]) (by simp : v ∉ R 2 \ {v}) (disjoint_left.mp hab hv)
      (ne_of_mem_of_not_mem hv hta) (ne_of_mem_of_not_mem hv hya) ((dropA_iff G hr v).mp hd) x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh
  · change v ∈ R 3 at hv
    change score _ _ _ _ _ _ =
      score _ _ _ (Function.update R 3 (R 3 \ {v}) 2) (Function.update R 3 (R 3 \ {v}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have hh := delB hG M (by simp [htb]) (disjoint_left.mp hab.symm hv) (by simp : v ∉ R 3 \ {v})
      (ne_of_mem_of_not_mem hv htb) (ne_of_mem_of_not_mem hv hyb) ((dropB_iff G hr v).mp hd) x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh

def Reduced (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  (∀ v ∈ A, ¬ DSep G (insert t B) {v} (A \ {v}) ∧ ¬ DSep G {y} {v} (insert t ((A \ {v}) ∪ B))) ∧
  (∀ v ∈ B, ¬ DSep G (insert t A) {v} (B \ {v}) ∧ ¬ DSep G {y} {v} (insert t (A ∪ (B \ {v}))))

private theorem size_remove (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ) :
    (remove R i v 2).card + (remove R i v 3).card < (R 2).card + (R 3).card := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    change (Function.update R 2 (R 2 \ {v}) 2).card +
      (Function.update R 2 (R 2 \ {v}) 3).card < _
    rw [Function.update_self, Function.update_of_ne (by decide), ← erase_eq]
    exact Nat.add_lt_add_right (card_erase_lt_of_mem hv) _
  · change v ∈ R 3 at hv
    change (Function.update R 3 (R 3 \ {v}) 2).card +
      (Function.update R 3 (R 3 \ {v}) 3).card < _
    rw [Function.update_self, Function.update_of_ne (by decide), ← erase_eq]
    exact Nat.add_lt_add_left (card_erase_lt_of_mem hv) _

theorem reduce_necessary (hG : Acyclic G)
    (base : ∀ R : Fin 4 → Finset (Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y →
      Reduced G t y (R 2) (R 3) → C.HoldsSets G R)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    Crit.Pruned C D G R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply Crit.Pruned.step R i v hin hd
      refine ih _ ((size_remove i v hin).trans_eq hm) (removed hr i v) ?_ rfl
      intro card M x
      rw [← removal_preserves hG hr i v hin hd, hv card M x]
    · apply Crit.Pruned.base
      refine base R hr hv ⟨?_,?_⟩
      · intro v h
        exact not_or.mp (fun hh => rem ⟨0,v,h,(dropA_iff G hr v).mpr hh⟩)
      · intro v h
        exact not_or.mp (fun hh => rem ⟨1,v,h,(dropB_iff G hr v).mpr hh⟩)

end Sets
private def agree {n : ℕ} {card : Fin n → ℕ} (S : Finset (Fin n))
    (z : ∀ i, Fin (card i)) : Finset (∀ i, Fin (card i)) :=
  univ.filter (fun w => ∀ i ∈ S, w i = z i)

private theorem mem_agree {n : ℕ} {card : Fin n → ℕ}
    {S : Finset (Fin n)} {z w : ∀ i, Fin (card i)} :
    w ∈ agree S z ↔ ∀ i ∈ S, w i = z i := by
  simp [agree]

private theorem marg_eq_agree {n : ℕ} {card : Fin n → ℕ}
    (P : (∀ i, Fin (card i)) → ℝ)
    (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
    marg P S z = ∑ w ∈ agree S z, P w := by
  unfold marg
  apply sum_congr ?_ (fun _ _ => rfl)
  ext w
  simp [agree]

section Obstacles

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

-- Elementary interpolation on a line of conditional probability tables.
private def Degree : ℕ → (ℝ → ℝ) → Prop
  | 0, f => ∀ x y, f x = f y
  | k+1, f => ∀ a, ∃ g, Degree k g ∧ ∀ x, f x - f a = (x-a)*g x

private theorem deg_const (k : ℕ) (c : ℝ) : Degree k (fun _ => c) := by
  induction k generalizing c with
  | zero => exact fun _ _ => rfl
  | succ k ih => exact fun _ => ⟨_,ih 0,fun _ => by ring⟩

private theorem deg_succ {k : ℕ} {f : ℝ → ℝ} (h : Degree k f) : Degree (k+1) f := by
  induction k generalizing f with
  | zero =>
    exact fun a => ⟨_,deg_const 0 0,fun x => by rw [h x a]; ring⟩
  | succ k ih =>
    intro a
    obtain ⟨g,hg,e⟩ := h a
    exact ⟨g,ih hg,e⟩

private theorem deg_mono {k l : ℕ} {f : ℝ → ℝ} (h : Degree k f) (e : k ≤ l) :
    Degree l f := by
  induction e with
  | refl => exact h
  | step _ ih => exact deg_succ ih

private theorem deg_add {k : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree k g) :
    Degree k (fun x => f x + g x) := by
  induction k generalizing f g with
  | zero => exact fun x y => congrArg₂ (· + ·) (hf x y) (hg x y)
  | succ k ih =>
    intro a
    obtain ⟨p,hp,ep⟩ := hf a
    obtain ⟨q,hq,eq⟩ := hg a
    refine ⟨_,ih hp hq,fun x => ?_⟩
    rw [mul_add,← ep,← eq]
    ring

private theorem deg_scale {k : ℕ} {f : ℝ → ℝ} (hf : Degree k f) (c : ℝ) :
    Degree k (fun x => c * f x) := by
  induction k generalizing f with
  | zero => exact fun x y => congrArg (c * ·) (hf x y)
  | succ k ih =>
    intro a
    obtain ⟨g,hg,e⟩ := hf a
    refine ⟨_,ih hg,fun x => ?_⟩
    rw [← mul_sub, e]
    ring

private theorem deg_mul {k l : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree l g) :
    Degree (k+l) (fun x => f x * g x) := by
  induction k generalizing f with
  | zero =>
    rw [zero_add, show (fun x => f x * g x) = (fun x => f 0 * g x) from
      funext (fun x => congrArg (· * g x) (hf x 0))]
    exact deg_scale hg _
  | succ k ih =>
    rw [Nat.succ_add]
    intro a
    obtain ⟨p,hp,ep⟩ := hf a
    obtain ⟨q,hq,eq⟩ := deg_succ hg a
    refine ⟨_,deg_add (ih hp) (deg_mono (deg_scale hq (f a)) (by omega)),fun x => ?_⟩
    change f x * g x - f a * g a = (x-a)*(p x * g x + f a * q x)
    rw [mul_add, ← mul_assoc, ← ep, mul_left_comm (x-a) (f a), ← eq]
    ring

private theorem deg_eq {k : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree k g)
    {b : ℝ} (hb : 0 < b) (h : ∀ x, 0 < x → x < b → f x = g x) : f = g := by
  induction k generalizing f g b with
  | zero =>
    funext x
    exact (hf x (b/2)).trans ((h _ (half_pos hb) (half_lt_self hb)).trans (hg _ _))
  | succ k ih =>
    let a := b/2
    have ha := h a (half_pos hb) (half_lt_self hb)
    obtain ⟨p,hp,ep⟩ := hf a
    obtain ⟨q,hq,eq⟩ := hg a
    have he : p = q := by
      apply ih hp hq (half_pos hb)
      intro x hx hxa
      apply mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_lt hxa))
      rw [← ep,← eq,ha,h x hx (hxa.trans (half_lt_self hb))]
    funext x
    exact sub_left_inj.mp (by rw [← ha] at eq; rw [ep x, eq x, he] :
      f x - f a = g x - f a)

private def Pol (f : ℝ → ℝ) := ∃ k, Degree k f

private theorem pol_add {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g) :
    Pol (fun z => f z + g z) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨k+l,deg_add (deg_mono hk (by omega)) (deg_mono hl (by omega))⟩

private theorem pol_mul {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g) :
    Pol (fun z => f z * g z) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨_,deg_mul hk hl⟩

private theorem pol_sum {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i, Pol (f i)) :
    Pol (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (show Pol (fun _ => 0) from ⟨0,deg_const 0 0⟩)
  | insert i S hi ih => simp only [sum_insert hi]; exact pol_add (h i) ih

private theorem pol_prod {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i, Pol (f i)) :
    Pol (fun z => ∏ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (show Pol (fun _ => 1) from ⟨0,deg_const 0 1⟩)
  | insert i S hi ih => simp only [prod_insert hi]; exact pol_mul (h i) ih

private theorem interpolate_sum {ι : Type} (S : Finset ι)
    (f g : ι → ℝ → ℝ) (q : ℝ → ℝ) (hf : ∀ i, Pol (f i)) (hg : ∀ i, Pol (g i))
    (hq : Pol q) (hn : ∀ i, ∀ z, 0 < z → z ≤ 1 → 0 < g i z)
    {b : ℝ} (hb : 0 < b) (hle : b ≤ 1)
    (h : ∀ z, 0 < z → z < b → ∑ i ∈ S, f i z / g i z = q z) :
    ∑ i ∈ S, f i 1 / g i 1 = q 1 := by
  classical
  let F (z : ℝ) := ∑ i ∈ S, f i z * ∏ j ∈ S.erase i, g j z
  let G (z : ℝ) := ∏ i ∈ S, g i z
  have eq (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1) :
      F z = (∑ i ∈ S, f i z / g i z) * G z := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    unfold G
    rw [← mul_prod_erase _ _ hi, ← mul_assoc, div_mul_cancel₀ _ (hn i z hz hz').ne']
  have hp : Pol F := pol_sum S (fun i x => f i x * ∏ j ∈ S.erase i, g j x)
    (fun i => pol_mul (hf i) (pol_prod _ _ hg))
  obtain ⟨k,hk⟩ := hp
  obtain ⟨l,hl⟩ := pol_mul hq (pol_prod S g hg)
  have e : F = fun z => q z * G z := by
    apply deg_eq (deg_mono hk (show k ≤ k+l by omega)) (deg_mono hl (by omega)) hb
    intro z hz hz'
    rw [eq z hz (hz'.le.trans hle), h z hz hz']
  have hG : 0 < G 1 := prod_pos (fun i _ => hn i 1 zero_lt_one le_rfl)
  exact mul_right_cancel₀ hG.ne' ((eq 1 zero_lt_one le_rfl).symm.trans (congrFun e 1))

end Obstacles

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
-- Testing the formula against any real function of the outcome.
private theorem test_marginal (P : (∀ i, Fin (card i)) → ℝ)
    (y : Fin n) (g : Fin (card y) → ℝ) (hy : y ∉ A)
    (z : ∀ i, Fin (card i)) :
    ∑ v, g v * marg P (insert y A) (Function.update z y v) =
      marg (fun w => g (w y) * P w) A z := by
  classical
  simp only [marg, sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  have e (v : Fin (card y)) : (∀ i ∈ insert y A, w i = Function.update z y v i) ↔
      w y = v ∧ (∀ i ∈ A, w i = z i) := by
    simp only [forall_mem_insert,Function.update_self]
    exact and_congr_right fun _ => forall₂_congr fun i hi => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hy)]
  simp only [e, ite_and, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]

private theorem weighted_valid (hG : Acyclic G) (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ) (x : ∀ i, Fin (card i)) :
    (∑ z ∈ off (R 2 ∪ R 3) x, mixW M.joint (R 2) (R 3) t z *
      (marg (fun w => g (w y) * M.joint w) (insert t (R 2 ∪ R 3)) z / marg M.joint (insert t (R 2 ∪ R 3)) z)) =
      ∑ w, g (w y) * M.doJoint {t} x w := by
  classical
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have yu : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  have yn : y ∉ (insert t (R 2 ∪ R 3)) := by simp [yu, Ne.symm ty]
  have eq (v : Fin (card y)) :
      (∑ z ∈ off (R 2 ∪ R 3) x, mixW M.joint (R 2) (R 3) t z *
          (marg M.joint (insert y (insert t (R 2 ∪ R 3))) (Function.update z y v) /
            marg M.joint (insert t (R 2 ∪ R 3)) z)) =
      marg (M.doJoint {t} x) (insert y ∅) (Function.update x y v) := by
    have e := hv card M (Function.update x y v)
    rw [eval_score hG hr,score,Model.effect,M.doJoint_congr {t} (x0' := x)
      (by simp [Function.update_of_ne ty])] at e
    rw [insert_empty,← e]
    apply sum_nbij' (fun z => Function.update z y v) (fun z => Function.update z y (x y))
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at *
      intro i hi
      by_cases h : i = y
      · subst i; simp
      simp [Function.update_of_ne h,hz i hi]
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at *
      intro i hi
      by_cases h : i = y
      · subst i; simp
      simpa [Function.update_of_ne h] using hz i hi
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at hz
      have h := hz y yu
      simp [← h]
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at hz
      have h := hz y yu
      rw [Function.update_self] at h
      simp [← h]
    · intro z _
      rw [mix_congr _ _ (A := R 2) (B := R 3) (x := Function.update z y v) (z := z)
        (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi yu) _ _)]
      simp only [cond]
      rw [← insert_eq, marg_congr M.joint (insert t (R 2 ∪ R 3)) (z' := z)
        (z := Function.update z y v) (fun i hi => Function.update_of_ne
          (ne_of_mem_of_not_mem hi yn) _ _)]
  have e := congrArg (fun f : Fin (card y) → ℝ => ∑ v, g v * f v) (funext eq)
  rw [test_marginal _ _ _ (notMem_empty _) _,marg_empty] at e
  rw [← e]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := off _ _)]
  apply sum_congr rfl
  intro z _
  rw [← test_marginal M.joint y g yn z, sum_div, mul_sum]
  apply sum_congr rfl
  intro v _
  ring

private theorem test_transfer (hG : Acyclic G) (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ)
    (x : ∀ i, Fin (card i)) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (D : Finset (Fin n))
    (hd : ∀ N : Model G (fun i => Fin (card i)),
      (∑ w, g (w y) * N.doJoint {t} x w) = ∑ w, g (w y) * N.doJoint D x w)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2 ∪ R 3)) z = 0)
    (target : ∀ S : Finset (Fin n), Disjoint S D → S ≠ H →
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, mixW M.joint (R 2) (R 3) t z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (insert t (R 2 ∪ R 3)) z /
        marg M.joint (insert t (R 2 ∪ R 3)) z)) =
      if Disjoint H D then ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, L i w (w i) else 0 := by
  classical
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (insert t (R 2 ∪ R 3)) z
  let goal := if Disjoint H D then ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, f w i else 0
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) (insert t (R 2 ∪ R 3)) z = (1-s)^H.card * q z := by
    simp only [P,expn,marg,mul_sum]
    rw [sum_comm, sum_eq_single_of_mem H (mem_powerset.mpr (subset_univ _))]
    · simp only [q,marg,mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    · intro J _ ne
      have h := congrArg ((1-s)^J.card * ·) (zero J ne z)
      simp only [marg,mul_sum,mul_zero] at h
      rw [← h]
      apply sum_congr rfl
      intro w _
      change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
      ring
  have ex (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
      ∃ N : Model G (fun i => Fin (card i)), N.joint = P s ∧
        ∑ w, g (w y) * N.doJoint D x w = (1-s)^H.card * goal := by
    let N : Model G (fun i => Fin (card i)) := {
      cpt := fun i w v => M.cpt i w v * ((1-s) * L i w v + 1)
      local_ := by intro i w w' h; rw [M.local_ _ _ _ h,loc _ _ _ h]
      pos := by
        intro i w v
        apply mul_pos (M.pos _ _ _)
        linarith [mul_le_mul_of_nonneg_left (small i w v) (sub_nonneg.mpr hs')]
      norm := by
        intro i w
        simp only [mul_add,mul_one,mul_left_comm (M.cpt i w _) (1-s),sum_add_distrib,
          ← mul_sum,norm,M.norm,mul_zero,zero_add]
    }
    refine ⟨N,?_,?_⟩
    · funext w
      simp only [N, P, Model.joint,prod_mul_distrib]
      rfl
    have ed (w) : N.doJoint D x w = M.doJoint D x w * ∏ i ∈ U, K s w i := by
      simp only [Model.doJoint,N,prod_mul_distrib]
      split
      · rfl
      · rw [zero_mul]
    simp only [ed,expn,mul_sum]
    rw [sum_comm]

    by_cases ht : Disjoint H D
    case neg =>
      rw [show goal = 0 by simp [goal, ht], mul_zero]
      apply sum_eq_zero
      intro J hJ
      have dj : Disjoint J D := disjoint_left.mpr fun _ hi =>
        (mem_sdiff.mp (mem_powerset.mp hJ hi)).2
      have h := congrArg ((1-s)^J.card * ·) (target J dj (by rintro rfl; contradiction))
      simp only [mul_sum,mul_zero] at h
      rw [← h]
      apply sum_congr rfl
      intro w _
      change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
      ring
    have sub : H ⊆ U := fun i hi => mem_sdiff.mpr ⟨mem_univ _,
      disjoint_left.mp ht hi⟩
    rw [sum_eq_single_of_mem H (mem_powerset.mpr sub)]
    · simp only [goal,ite_eq_left ht,mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    intro J hJ ne
    have h := congrArg ((1-s)^J.card * ·) (target J (disjoint_left.mpr fun _ hi =>
      (mem_sdiff.mp (mem_powerset.mp hJ hi)).2) ne)
    simp only [mul_sum,mul_zero] at h
    rw [← h]
    apply sum_congr rfl
    intro w _
    change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
    ring
  let a := R 2
  let b := R 3
  let numer (p : (∀ i, Fin (card i)) × Fin (card t)) (s : ℝ) :=
    let u := Function.update p.1 t p.2
    marg (P s) (insert t a) u * marg (P s) (insert t b) u * q p.1
  let denom (p : (∀ i, Fin (card i)) × Fin (card t)) (s : ℝ) :=
    marg (P s) {t} (Function.update p.1 t p.2) * marg (P s) (insert t (a ∪ b)) p.1
  have pol (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
      Pol (fun s => marg (P s) S z) := by
    apply pol_sum _ (fun w s => P s w)
    intro w
    refine pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_)
    intro i
    refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
    intro s
    unfold K
    ring
  let T := off (a ∪ b) x ×ˢ (univ : Finset (Fin (card t)))
  have frac (s : ℝ) : (∑ p ∈ T, numer p s / denom p s) =
      ∑ z ∈ off (a ∪ b) x, mixW (P s) a b t z * (q z / marg (P s) (insert t (a ∪ b)) z) := by
    simp only [T,sum_product,mixW,row,sum_mul,div_mul_div_comm,numer,denom]
  have h : ∑ z ∈ T, numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol_mul (pol _ _) (pol _ _)) ⟨0,deg_const _ _⟩)
      (fun z => pol_mul (pol _ _) (pol _ _))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le
      have eq := weighted_valid hG hr hv N g x
      rw [hd,he,e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [frac,← eq,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [signed]
      change _ = mixW (P s) a b t z * (_ / marg (P s) (insert t (a ∪ b)) z)
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (positive_margin _ _ _)
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [frac,ep] at h
  exact h

-- A set of marked tables, connected by arrows whose tails are outside
-- the conditioning set A. Each of these arrows will get an independent sign.
structure Network (G : Graph (Fin n)) (A : Finset (Fin n)) (t y : Fin n) where
  H : Finset (Fin n)
  E : Finset (Fin n × Fin n)
  start : y ∈ H
  edge : ∀ e ∈ E, e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  exit : ∀ i ∈ H, i ∉ A → i ≠ y → ∃ j, (i,j) ∈ E
  connected : ∀ S ⊆ H, y ∈ S → (∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S) → S = H

private noncomputable def signs (E : Finset (Fin n × Fin n))
    (bit : Fin n → Fin n → ℝ) (i : Fin n) :=
    ∏ e ∈ E, ((if i = e.1 then bit e.1 e.2 else (1 : ℝ)) *
               (if i = e.2 then bit e.1 e.2 else (1 : ℝ)))

private theorem signs_prod (E : Finset (Fin n × Fin n))
    (bit : Fin n → Fin n → ℝ) (S : Finset (Fin n)) :
    (∏ i ∈ S, signs E bit i) =
    ∏ e ∈ E, ((if e.1 ∈ S then bit e.1 e.2 else (1 : ℝ)) *
               (if e.2 ∈ S then bit e.1 e.2 else (1 : ℝ))) := by
  unfold signs
  rw [prod_comm]
  simp only [prod_mul_distrib,prod_ite_eq']

private theorem sign_cut {E : Finset (Fin n × Fin n)}
    {bit bit' : Fin n → Fin n → ℝ} {i j : Fin n} (S : Finset (Fin n))
    (e : (i,j) ∈ E) (cut : ¬ (i ∈ S ↔ j ∈ S))
    (diff : bit' i j = -bit i j)
    (same : ∀ a b, (a,b) ≠ (i,j) → bit' a b = bit a b) :
    (∏ k ∈ S, signs E bit' k) = -(∏ k ∈ S, signs E bit k) := by
  rw [signs_prod,signs_prod,← mul_prod_erase _ _ e,← mul_prod_erase _ _ e]
  let z (b : Fin n → Fin n → ℝ) (u : Fin n × Fin n) :=
    (if u.1 ∈ S then b u.1 u.2 else 1) * (if u.2 ∈ S then b u.1 u.2 else 1)
  have eq : ∏ u ∈ E.erase (i,j), z bit' u = ∏ u ∈ E.erase (i,j), z bit u := by
    refine prod_congr rfl fun u hu => ?_
    unfold z
    rw [same _ _ (ne_of_mem_erase hu)]
  change z bit' (i,j) * (∏ u ∈ E.erase (i,j), z bit' u) =
    -(z bit (i,j) * (∏ u ∈ E.erase (i,j), z bit u))
  rw [eq,← neg_mul]
  congr 1
  simp only [z,diff]
  split_ifs <;> first | ring1 | tauto

private abbrev Shade (n : ℕ) := Fin n → Bool
private abbrev Colors (n m : ℕ) := Fin (Fintype.card (Fin m × Shade n))

variable {m : ℕ}
private noncomputable def paint (n m : ℕ) := Fintype.equivFin (Fin m × Shade n)
private noncomputable def core (v : Colors n m) : Fin m := ((paint n m).symm v).1
private noncomputable def tint (v : Colors n m) (j : Fin n) : ℝ :=
  if ((paint n m).symm v).2 j then 1 else -1
private noncomputable def toggle (v : Colors n m) (j : Fin n) : Colors n m :=
  let z := (paint n m).symm v
  paint n m (z.1, Function.update z.2 j (!z.2 j))
private theorem toggled (v : Colors n m) (j : Fin n) :
    toggle (toggle v j) j = v ∧ core (toggle v j) = core v ∧
    tint (toggle v j) j = -tint v j ∧
    (∀ i, i ≠ j → tint (toggle v j) i = tint v i) := by
  simp only [toggle,core,tint,Equiv.symm_apply_apply,Function.update_self,
    Function.update_idem,Bool.not_not,Function.update_eq_self,Prod.mk.eta,
    Equiv.apply_symm_apply,true_and]
  constructor
  · cases ((paint n m).symm v).2 j <;> simp
  intro i hi
  rw [Function.update_of_ne hi]

private abbrev Scene (n m : ℕ) := Fin n → Colors n m

private noncomputable def reverseBit (w : Scene n m) (i j : Fin n) : Scene n m :=
  Function.update w i (toggle (w i) j)

private theorem reverse_prop (w : Scene n m) (i j : Fin n) :
    reverseBit (reverseBit w i j) i j = w ∧ core ∘ reverseBit w i j = core ∘ w ∧
    tint (reverseBit w i j i) j = -tint (w i) j ∧
    (∀ a b, (a,b) ≠ (i,j) → tint (reverseBit w i j a) b = tint (w a) b) := by
  have h := toggled (w i) j
  simp only [reverseBit,Function.update_self,Function.update_idem,h.1,Function.update_eq_self]
  refine ⟨trivial,?_,h.2.2.1,?_⟩
  · funext a
    by_cases e : a = i
    · subst a; simp [h.2.1]
    simp [e]
  intro a b ne
  by_cases e : a = i
  · subst a
    rw [Function.update_self]
    exact h.2.2.2 b (fun e => ne (by rw [e]))
  rw [Function.update_of_ne e]

private theorem vanish {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (u : ι → ι) (inv : ∀ w, u (u w) = w) (mem : ∀ w ∈ s, u w ∈ s)
    (neg : ∀ w, f (u w) = -f w) : ∑ w ∈ s, f w = 0 := by
  apply sum_involution (fun w _ => u w)
  · intro w _; rw [neg]; ring
  · intro w _ h e
    have he := neg w
    rw [e] at he
    exact h (by linarith)
  · exact mem
  · exact fun w _ => inv w

private noncomputable def marked (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (i : Fin n) (w : Scene n m) : ℝ :=
  if i ∈ N.H then K i (core ∘ w) *
    ((if i = y then tint (w y) y else 1) * signs N.E (tint ∘ w) i) else 0

private theorem marked_prod (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (S : Finset (Fin n)) (hs : S ⊆ N.H)
    (w : Scene n m) :
    (∏ i ∈ S, marked N K i w) = (∏ i ∈ S, K i (core ∘ w)) *
    ((if y ∈ S then tint (w y) y else 1) * ∏ i ∈ S, signs N.E (tint ∘ w) i) := by
  unfold marked
  rw [prod_congr rfl (fun i hi => ite_eq_left (hs hi))]
  simp only [prod_mul_distrib,prod_ite_eq']

private theorem marked_all (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (w : Scene n m) :
    tint (w y) y * (∏ i ∈ N.H, marked N K i w) = ∏ i ∈ N.H, K i (core ∘ w) := by
  have sq (a b : Fin n) : tint (w a) b * tint (w a) b = 1 := by
    unfold tint; split <;> norm_num
  rw [marked_prod N K _ Subset.rfl,ite_eq_left N.start, signs_prod]
  have eq : (∏ e ∈ N.E,
    ((if e.1 ∈ N.H then tint (w e.1) e.2 else 1) *
    (if e.2 ∈ N.H then tint (w e.1) e.2 else 1))) = 1 := by
    apply prod_eq_one
    intro e he
    rw [ite_eq_left (N.edge e he).1,ite_eq_left (N.edge e he).2.1,sq]
  simp only [Function.comp_apply,eq,mul_one]
  rw [mul_left_comm, sq, mul_one]

private theorem not_loop (hG : Acyclic G) (N : Network G A t y) (i : Fin n) :
    (i,i) ∉ N.E := by
  obtain ⟨r,hr⟩ := hG
  exact fun h => lt_irrefl _ (hr i i (N.edge _ h).2.2.2)

private theorem marked_zero (hG : Acyclic G) (hy : y ∉ A)
    (N : Network G A t y) (K : Fin n → (Fin n → Fin m) → ℝ)
    (S : Finset (Fin n)) (ne : S ≠ N.H)
    (D : Finset (Scene n m)) (P : Scene n m → ℝ)
    (hD : ∀ i ∉ A, i ∈ N.H → ∀ j w, w ∈ D → reverseBit w i j ∈ D)
    (hP : ∀ i ∉ A, i ∈ N.H → ∀ j w, P (reverseBit w i j) = P w) :
    ∑ w ∈ D, tint (w y) y * P w * ∏ i ∈ S, marked N K i w = 0 := by
  classical
  by_cases sub : S ⊆ N.H
  case neg =>
    obtain ⟨i,hi,ni⟩ := not_subset.mp sub
    exact sum_eq_zero fun w _ => by rw [prod_eq_zero hi (by simp [marked,ni]),mul_zero]
  have nt (i) (h : i ∈ N.H) := h
  by_cases ys : y ∈ S
  · have h : ∃ e ∈ N.E, ¬ (e.1 ∈ S ↔ e.2 ∈ S) := by
      by_contra hn
      exact ne (N.connected _ sub ys fun e he => by_contra fun n => hn ⟨e,he,n⟩)
    obtain ⟨⟨i,j⟩,e,cut⟩ := h
    have ia : i ∉ A := (N.edge _ e).2.2.1
    have it : i ∈ N.H := nt i (N.edge _ e).1
    apply vanish D _ (fun w => reverseBit w i j) (fun w => (reverse_prop w i j).1) (hD i ia it j)
    intro w
    have r := reverse_prop w i j
    have yy : (y,y) ≠ (i,j) := fun h => not_loop hG N y (h.symm ▸ e)
    rw [marked_prod _ _ _ sub,marked_prod N K S sub w, hP i ia it, r.2.1, r.2.2.2 _ _ yy,
      sign_cut (bit' := tint ∘ reverseBit w i j) (bit := tint ∘ w) S e cut r.2.2.1 r.2.2.2]
    ring
  · have yt := nt y N.start
    apply vanish D _ (fun w => reverseBit w y y) (fun w => (reverse_prop w y y).1) (hD y hy yt y)
    intro w
    have r := reverse_prop w y y
    rw [marked_prod _ _ _ sub,marked_prod N K S sub w, hP y hy yt, r.2.1, r.2.2.1,ite_eq_right ys]
    have eq (i : Fin n) : signs N.E (tint ∘ reverseBit w y y) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      have h : (e.1,e.2) ≠ (y,y) := fun h => not_loop hG N y (h ▸ he)
      simp only [Function.comp_apply,r.2.2.2 _ _ h]
    simp only [eq,ys,ite_false]
    ring

private theorem marked_local (N : Network G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (i : Fin n) (w w' : Scene n m) (h : ∀ j ∈ insert i (G i), w j = w' j) :
    marked N K i w = marked N K i w' := by
  have s : signs N.E (tint ∘ w) i = signs N.E (tint ∘ w') i := by
    apply prod_congr rfl
    intro e he
    by_cases ei : i = e.1
    · rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert.mpr (Or.inl ei.symm))]
    by_cases ej : i = e.2
    · subst i
      rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert_of_mem (N.edge _ he).2.2.2)]
    simp [ei,ej]
  unfold marked
  rw [s,loc i (core ∘ w) (core ∘ w') (fun j hj => congrArg core (h j hj))]
  by_cases e : i = y
  · subst i; rw [h y (mem_insert_self _ _)]
  simp [e]

private theorem marked_bound (N : Network G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
    (bound : ∀ i w, |K i w| ≤ 1) (i : Fin n) (w : Scene n m) :
    -1 ≤ marked N K i w := by
  have abs (a b : Fin n) : |tint (w a) b| = 1 := by
    unfold tint; split <;> norm_num
  apply (abs_le.mp (show |marked N K i w| ≤ 1 from ?_)).1
  unfold marked
  split
  · rw [abs_mul,abs_mul]
    have h : |signs N.E (tint ∘ w) i| = 1 := by
      unfold signs
      rw [show ∀ (s : Finset (Fin n × Fin n)) (f : Fin n × Fin n → ℝ), |∏ i ∈ s, f i| = ∏ i ∈ s, |f i| by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s h ih => rw [prod_insert h,prod_insert h,abs_mul,ih]]
      apply prod_eq_one
      intro e _
      rw [abs_mul]
      split_ifs <;> simp [abs]
    rw [h]
    split <;> simpa [abs] using bound i (core ∘ w)
  · simp

private noncomputable def wide (M : Model G (fun _ => Fin m)) :
    Model G (fun _ => Colors n m) where
  cpt i w v := M.cpt i (core ∘ w) (core v) / Fintype.card (Shade n)
  local_ i w w' h := by rw [M.local_ _ (core ∘ w) (core ∘ w') (fun j hj => congrArg core (h j hj))]
  pos i w v := div_pos (M.pos _ _ _) (Nat.cast_pos.mpr Fintype.card_pos)
  norm i w := by
    rw [← (paint n m).sum_comp, Fintype.sum_prod_type]
    have h : (Fintype.card (Shade n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    simp only [core,Equiv.symm_apply_apply,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ h,M.norm]

private theorem core_update (w : Scene n m) (i : Fin n) (v : Colors n m) :
    core ∘ Function.update w i v = Function.update (core ∘ w) i (core v) := by
  funext j
  by_cases e : j = i <;> simp [e]

private theorem marked_norm (hG : Acyclic G) (N : Network G A t y)
    (M : Model G (fun _ => Fin m)) (K : Fin n → (Fin n → Fin m) → ℝ)
    (norm : ∀ i ∈ N.H, i ∈ A → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0)
    (i : Fin n) (w : Scene n m) :
    ∑ v, (wide M).cpt i w v * marked N K i (Function.update w i v) = 0 := by
  classical
  by_cases hi : i ∈ N.H
  case neg => simp [marked,hi]
  by_cases ha : i ∈ A ∧ i ≠ y
  · have sig (v) : signs N.E (tint ∘ Function.update w i v) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      have ni : e.1 ≠ i := ne_of_mem_of_not_mem ha.1 (N.edge e he).2.2.1 |>.symm
      simp only [Function.comp_apply,Function.update_of_ne ni]
    simp only [marked,ite_eq_left hi,ite_eq_right ha.2,sig,wide,one_mul,core_update]
    rw [← (paint n m).sum_comp,Fintype.sum_prod_type]
    simp only [core,Equiv.symm_apply_apply,sum_const,card_univ,nsmul_eq_mul]
    have nn := norm i hi ha.1 (core ∘ w)
    have hs : (Fintype.card (Shade n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    rw [← zero_mul (signs N.E (tint ∘ w) i),← nn,sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hs]
  obtain ⟨j,hj⟩ : ∃ j, (i = y ∧ j = y) ∨ ((i,j) ∈ N.E ∧ i ≠ y) := by
    by_cases e : i = y
    · exact ⟨y,Or.inl ⟨e,rfl⟩⟩
    obtain ⟨j,h⟩ := N.exit i hi (fun h => ha ⟨h,e⟩) e
    exact ⟨j,Or.inr ⟨h,e⟩⟩
  apply vanish _ _ (fun v => toggle v j) (fun v => (toggled v j).1) (fun _ _ => mem_univ _)
  intro v
  let z := Function.update w i v
  have eq : Function.update w i (toggle v j) = reverseBit z i j := by simp [reverseBit,z]
  have h := reverse_prop z i j
  have wideeq : (wide M).cpt i w (toggle v j) = (wide M).cpt i w v := by
    simp only [wide,(toggled v j).2.1]
  rw [wideeq,eq]
  change _ = -(_ * marked N K i z)
  simp only [marked,ite_eq_left hi,h.2.1]
  rcases hj with ⟨rfl,rfl⟩|⟨e,iy⟩
  · have sig : signs N.E (tint ∘ reverseBit z j j) j = signs N.E (tint ∘ z) j := by
      apply prod_congr rfl
      intro a he
      have ne : (a.1,a.2) ≠ (j,j) := fun h => not_loop hG N j (h ▸ he)
      simp only [Function.comp_apply,h.2.2.2 _ _ ne]
    rw [sig]; simp [h.2.2.1]
  · have ji : j ≠ i := fun e' => not_loop hG N i (e' ▸ e)
    have sig := sign_cut (bit' := tint ∘ reverseBit z i j) (bit := tint ∘ z) {i} e
      (by simp [ji]) h.2.2.1 h.2.2.2
    rw [prod_singleton,prod_singleton] at sig
    simp [iy,sig]

private noncomputable def tagSet (S : Finset (Fin n)) : Finset (Fin n → Shade n) :=
  univ.filter fun b => ∀ i ∈ S, b i = fun _ => false

private theorem expand_sum (S : Finset (Fin n)) (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ agree S x, f (core ∘ z)) =
      ((tagSet S).card : ℝ) * marg f S (core ∘ x) := by
  classical
  let enc := paint n m
  let tag (z : Scene n m) (i : Fin n) := (enc.symm (z i)).2
  let pack (w : Fin n → Fin m) (b : Fin n → Shade n) (i : Fin n) :=
    enc (w i,if i ∈ S then tag x i else b i)
  let unpack (z : Scene n m) (i : Fin n) := if i ∈ S then (fun _ => false) else tag z i
  have cp (w b) : core ∘ pack w b = w := by funext i; simp [core,pack,enc]
  rw [marg_eq_agree,← nsmul_eq_mul,← sum_const,← sum_product']
  apply sum_nbij' (fun z => (unpack z,core ∘ z)) (fun p => pack p.2 p.1)
  · intro z hz
    refine mem_product.mpr ⟨by simp [tagSet,unpack]; intros; simp_all,?_⟩
    exact mem_agree.mpr fun i hi => congrArg core (mem_agree.mp hz i hi)
  · intro p hp
    refine mem_agree.mpr fun i hi => ?_
    have h : p.2 i = core (x i) := mem_agree.mp (mem_product.mp hp).2 _ hi
    simp [pack,h,hi,tag,core,enc]
  · intro z hz
    funext i
    by_cases h : i ∈ S
    · simp [pack,h,tag,core,enc,mem_agree.mp hz i h]
    · simp [pack,h,tag,core,enc,unpack]
  · intro p hp
    refine Prod.ext ?_ (cp _ _)
    funext i
    have ht := (mem_product.mp hp).1
    simp only [tagSet,mem_filter,mem_univ,true_and] at ht
    by_cases h : i ∈ S
    · exact (ite_eq_left h).trans (ht i h).symm
    simp [unpack,tag,pack,h]
  · intro z _; rfl

private theorem wide_marg (M : Model G (fun _ => Fin m)) (S : Finset (Fin n))
    (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    marg (fun z => (wide M).joint z * f (core ∘ z)) S x =
      ((tagSet S).card / (Fintype.card (Shade n) : ℝ)^n) *
      marg (fun z => M.joint z * f z) S (core ∘ x) := by
  rw [marg_eq_agree,div_mul_eq_mul_div,← expand_sum, sum_div]
  apply sum_congr rfl
  intro w _
  simp only [wide,Model.joint,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,div_mul_eq_mul_div]
  rfl

private theorem expand_off (S : Finset (Fin n)) (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ off S x, f (core ∘ z)) =
      ((tagSet Sᶜ).card : ℝ) * ∑ z ∈ off S (core ∘ x), f z := by
  have h := expand_sum Sᶜ x f
  simpa [agree,off,marg] using h

private theorem projected_do (hG : Acyclic G) (M : Model G (fun _ => Fin m))
    (x : Scene n m) (D : Finset (Fin n)) (f : (Fin n → Fin m) → ℝ) :
    (∑ z, (wide M).doJoint D x z * f (core ∘ z)) =
      ∑ z, M.doJoint D (core ∘ x) z * f z := by
  let W := univ \ D
  let c := (tagSet D).card / (Fintype.card (Shade n) : ℝ)^W.card
  have expand (g : (Fin n → Fin m) → ℝ) :
      (∑ z, (wide M).doJoint D x z * g (core ∘ z)) =
        c * ∑ z, M.doJoint D (core ∘ x) z * g z := by
    let h (z : Fin n → Fin m) := (∏ i ∈ W, M.cpt i z (z i)) * g z
    have eq : (∑ z, M.doJoint D (core ∘ x) z * g z) = marg h D (core ∘ x) := by
      simp only [Model.doJoint,marg,h,W,sum_filter,ite_mul,zero_mul]
    rw [eq]
    unfold c
    rw [div_mul_eq_mul_div,← expand_sum,sum_div]
    simp only [wide,Model.doJoint,prod_div_distrib,prod_const,agree,sum_filter,h,W,
      ite_mul,zero_mul,div_mul_eq_mul_div]
    rfl
  have one := expand (fun _ => 1)
  simp only [mul_one, Model.sum_doJoint _ hG] at one
  rw [expand,← one,one_mul]

private theorem mix_off {n : ℕ} {card : Fin n → ℕ} (P : (∀ i, Fin (card i)) → ℝ)
    (A B : Finset (Fin n)) (t : Fin n) (x : ∀ i, Fin (card i)) :
    mixW P A B t x = ∑ w ∈ off {t} x, row P A B t w := by
  rw [← insert_empty_eq t,sum_off_insert (notMem_empty t),off_empty,sum_singleton]
  rfl

private theorem mix_marg {n : ℕ} {card : Fin n → ℕ} (P : (∀ i, Fin (card i)) → ℝ)
    (A B : Finset (Fin n)) (t : Fin n) (x : ∀ i, Fin (card i)) :
    mixW P A B t x = marg (row P A B t) ({t} : Finset _)ᶜ x := by
  simp [mix_off,marg,off]

private theorem projected_adjust (hG : Acyclic G) (M : Model G (fun _ => Fin m))
    (x : Scene n m) (ha : t ∉ A) (hb : t ∉ B) (hab : Disjoint A B) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ off (A ∪ B) x, mixW (wide M).joint A B t z * f (core ∘ z)) =
    ∑ z ∈ off (A ∪ B) (core ∘ x), mixW M.joint A B t z * f z := by
  let r (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n
  let d := r (insert t A) * r (insert t B) / r {t}
  let c := (d * (tagSet ({t} : Finset _)ᶜ).card) * (tagSet (A ∪ B)ᶜ).card
  have wc (z : Scene n m) : row (wide M).joint A B t z = d * row M.joint A B t (core ∘ z) := by
    have e (S : Finset (Fin n)) : marg (wide M).joint S z = r S * marg M.joint S (core ∘ z) := by
      simpa only [mul_one] using wide_marg M S z (fun _ => 1)
    rw [row,row,e,e,e,mul_mul_mul_comm,← div_mul_div_comm]
  have expand (g : (Fin n → Fin m) → ℝ) :
      (∑ z ∈ off (A ∪ B) x, mixW (wide M).joint A B t z * g (core ∘ z)) =
      c * ∑ z ∈ off (A ∪ B) (core ∘ x), mixW M.joint A B t z * g z := by
    unfold c
    rw [mul_assoc _ ((tagSet (A ∪ B)ᶜ).card : ℝ),← expand_off, mul_sum]
    apply sum_congr rfl
    intro z _
    simp only [mix_off,wc,← mul_sum,expand_off]
    ring
  have one := expand (fun _ => 1)
  simp only [mul_one,weight_sum hG _ ha hb hab] at one
  rw [expand,← one,one_mul]

/-- A family of necessary moment identities, indexed by connected sets
of tables in the outcome component. K is arbitrary on internal nodes
and conditionally centered at the marked nodes in V. If the treatment
is marked, the corresponding term under intervention is zero. -/
theorem network_identity (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ (insert t (R 2 ∪ R 3)) → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, mixW M.joint (R 2) (R 3) t z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (insert t (R 2 ∪ R 3)) z /
        marg M.joint (insert t (R 2 ∪ R 3)) z)) =

      if t ∈ N.H then 0 else ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w := by
  classical
  obtain ⟨ty,ta,tb,ya',yb,ab⟩ := apart hr
  have ya : y ∉ (insert t (R 2 ∪ R 3)) := by simp [Ne.symm ty,ya',yb]
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := marked N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply marked_local N loc
    intro j hj
    by_cases e : j = i
    · subst j; simp
    rw [Function.update_of_ne e,Function.update_of_ne e,h j ((mem_insert.mp hj).resolve_left e)]
  have inv (i j : Fin n) (w : Scene n m) (a : Fin n) :
      (wide M).cpt a (reverseBit w i j) (reverseBit w i j a) = (wide M).cpt a w (w a) := by
    have e := (reverse_prop w i j).2.1
    have h : core (reverseBit w i j a) = core (w a) := congrFun e a
    simp only [wide,e,h]
  have zero (S : Finset (Fin n)) (ne : S ≠ N.H) (v : Scene n m) :
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2 ∪ R 3)) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)

  let D : Finset (Fin n) := {t}
  have hd (W : Model G (fun _ => Colors n m)) :
      (∑ w, g (w y) * W.doJoint {t} z w) = ∑ w, g (w y) * W.doJoint D z w := rfl
  have target (S : Finset (Fin n)) (_ : Disjoint S D) (ne : S ≠ N.H) :
      ∑ w, g (w y) * (wide M).doJoint D z w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S ne _ _ (fun _ _ _ _ _ _ => mem_univ _)
    intro i ni it j w
    have h : (∀ a ∈ D, reverseBit w i j a = z a) ↔ ∀ a ∈ D, w a = z a :=
      forall₂_congr fun a ha => by
        rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ D from fun h => ni (mem_insert.mpr (Or.inl (mem_singleton.mp h)))))]
    simp only [Model.doJoint,h,inv]
    split <;> rfl
  have e := test_transfer hG hr hv (wide M) g z N.H L ll (marked_norm hG N M K norm)
    (fun i w v => marked_bound N bound i _) D hd zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,marked_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) (insert t (R 2 ∪ R 3)) u / marg (wide M).joint (insert t (R 2 ∪ R 3)) u =
        marg (fun w => M.joint w * k w) (insert t (R 2 ∪ R 3)) (core ∘ u) / marg M.joint (insert t (R 2 ∪ R 3)) (core ∘ u) := by
    have h := wide_marg M (insert t (R 2 ∪ R 3)) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio,projected_do hG] at e
  rw [projected_adjust hG M z ta tb ab (fun v => marg (fun w => M.joint w * k w) (insert t (R 2 ∪ R 3)) v /
    marg M.joint (insert t (R 2 ∪ R 3)) v),zx] at e

  simpa only [D,disjoint_singleton_right,ite_not] using e
-- Products of tests permit a different coordinate to center each marked row.
private abbrev Vec (n m : ℕ) := Fin n → Fin m

private structure Test (G : Graph (Fin n)) where
  k : ℕ
  M : Model G (fun _ => Fin k)
  x : Vec n k
  K : Fin n → Vec n k → ℝ
  loc : ∀ i z w, (∀ j ∈ insert i (G i), z j = w j) → K i z = K i w
  bd : ∀ i z, |K i z| ≤ 1

private def Center (P : Test G) (a : Fin n) :=
  ∀ z, ∑ v, P.M.cpt a z v * P.K a (Function.update z a v) = 0

private noncomputable def lhsV (H A B : Finset (Fin n)) (t : Fin n) (P : Test G) :=
  ∑ z ∈ off (A ∪ B) P.x, mixW P.M.joint A B t z *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) (insert t (A ∪ B)) z / marg P.M.joint (insert t (A ∪ B)) z)

private noncomputable def rhsV (H D : Finset (Fin n)) (P : Test G) :=
  ∑ w, P.M.doJoint D P.x w * ∏ i ∈ H, P.K i w

private noncomputable def zipVal (m k : ℕ) := Fintype.equivFin (Fin m × Fin k)
private abbrev Zip (m k : ℕ) := Fin (Fintype.card (Fin m × Fin k))
variable {k : ℕ}

private noncomputable def fstV (w : Fin n → Zip m k) : Vec n m :=
  fun i => ((zipVal m k).symm (w i)).1
private noncomputable def sndV (w : Fin n → Zip m k) : Vec n k :=
  fun i => ((zipVal m k).symm (w i)).2
private noncomputable def zipV (u : Vec n m) (v : Vec n k) : Fin n → Zip m k :=
  fun i => zipVal m k (u i,v i)

private theorem fz (u : Vec n m) (v : Vec n k) : fstV (zipV u v) = u := by
  funext i; simp [fstV,zipV]
private theorem sz (u : Vec n m) (v : Vec n k) : sndV (zipV u v) = v := by
  funext i; simp [sndV,zipV]

private theorem zipSum (x : Fin n → Zip m k) (S : Finset (Fin n))
    (f : Vec n m → ℝ) (g : Vec n k → ℝ) :
    marg (fun w => f (fstV w) * g (sndV w)) S x =
    marg f S (fstV x) * marg g S (sndV x) := by
  simp only [marg_eq_agree, sum_mul_sum]
  rw [← sum_product']
  symm
  apply sum_nbij' (fun z => zipV z.1 z.2) (fun w => (fstV w,sndV w))
  · rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := mem_product.mp h; dsimp only at hu hv
    refine mem_agree.mpr fun i hi => ?_
    simp only [zipV,mem_agree.mp hu i hi,mem_agree.mp hv i hi,fstV,sndV,
      Prod.mk.eta,Equiv.apply_symm_apply]
  · intro w h
    refine mem_product.mpr ⟨mem_agree.mpr ?_,mem_agree.mpr ?_⟩ <;>
      intro i hi <;> simp [fstV,sndV,mem_agree.mp h i hi]
  · rintro ⟨u,v⟩ _
    simp [fz,sz]
  · intro w _
    funext i; simp [zipV,fstV,sndV]
  · rintro ⟨u,v⟩ _
    simp [fz,sz]

private theorem zipOne (f : Fin m → ℝ) (g : Fin k → ℝ) :
    (∑ v : Zip m k, f ((zipVal m k).symm v).1 * g ((zipVal m k).symm v).2) =
    (∑ v, f v) * ∑ v, g v := by
  rw [← Equiv.sum_comp (zipVal m k)]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,← mul_sum,← sum_mul]

private noncomputable abbrev pairTest (P Q : Test G) : Test G where
  k := Fintype.card (Fin P.k × Fin Q.k)
  M := {
    cpt := fun i z v => P.M.cpt i (fstV z) ((zipVal P.k Q.k).symm v).1 *
      Q.M.cpt i (sndV z) ((zipVal P.k Q.k).symm v).2
    local_ := by
      intro i z w h
      rw [P.M.local_ i (fstV z) (fstV w) (by intro j hj; simp [fstV,h j hj]),
        Q.M.local_ i (sndV z) (sndV w) (by intro j hj; simp [sndV,h j hj])]
    pos := fun _ _ _ => mul_pos (P.M.pos _ _ _) (Q.M.pos _ _ _)
    norm := by
      intro i z
      rw [zipOne, P.M.norm,Q.M.norm,one_mul]
  }
  x := zipV P.x Q.x
  K := fun i z => P.K i (fstV z) * Q.K i (sndV z)
  loc := by
    intro i z w h
    rw [P.loc i (fstV z) (fstV w) (by intro j hj; simp [fstV,h j hj]),
      Q.loc i (sndV z) (sndV w) (by intro j hj; simp [sndV,h j hj])]
  bd := by
    intro i z
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (P.bd _ _)).trans (Q.bd _ _)

private theorem pair_center (P Q : Test G) (a) (h : Center P a ∨ Center Q a) :
    Center (pairTest P Q) a := by
  intro z
  change Fin n → Zip P.k Q.k at z
  have ef (v : Zip P.k Q.k) :
      fstV (Function.update z a v) =
      Function.update (fstV z) a ((zipVal P.k Q.k).symm v).1 := by
    funext j
    by_cases hj : j = a <;> simp [hj,fstV]
  have eg (v : Zip P.k Q.k) :
      sndV (Function.update z a v) =
      Function.update (sndV z) a ((zipVal P.k Q.k).symm v).2 := by
    funext j
    by_cases hj : j = a <;> simp [hj,sndV]
  simp only [pairTest,ef,eg]
  refine Eq.trans ?_ ((zipOne
    (fun v => P.M.cpt a (fstV z) v * P.K a (Function.update (fstV z) a v))
    (fun v => Q.M.cpt a (sndV z) v * Q.K a (Function.update (sndV z) a v))).trans ?_)
  · apply sum_congr rfl; intros; ring
  rcases h with h|h
  · rw [h,zero_mul]
  · rw [h,mul_zero]

private theorem pair_lhs (P Q : Test G) (H : Finset (Fin n)) :
    lhsV H A B t (pairTest P Q) = lhsV H A B t P * lhsV H A B t Q := by
  let f (U : Test G) (z : Vec n U.k) :=
    mixW U.M.joint A B t z *
      (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) (insert t (A ∪ B)) z / marg U.M.joint (insert t (A ∪ B)) z)
  have e (U : Test G) : lhsV H A B t U = marg (f U) (A ∪ B)ᶜ U.x := by
    unfold lhsV marg off
    simp [f,marg]
  have val (w : Fin n → Zip P.k Q.k) :
      (pairTest P Q).M.joint w = P.M.joint (fstV w) * Q.M.joint (sndV w) := by
    simp only [Model.joint,prod_mul_distrib,fstV,sndV]
  have mv (S) (w : Fin n → Zip P.k Q.k) :
      marg (pairTest P Q).M.joint S w =
      marg P.M.joint S (fstV w) * marg Q.M.joint S (sndV w) := by
    rw [← zipSum]
    exact congrArg (fun g => marg g S w) (funext val)
  have mk (w : Fin n → Zip P.k Q.k) :
      marg (fun z => (pairTest P Q).M.joint z * ∏ i ∈ H, (pairTest P Q).K i z) (insert t (A ∪ B)) w =
      marg (fun z => P.M.joint z * ∏ i ∈ H, P.K i z) (insert t (A ∪ B)) (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) (insert t (A ∪ B)) (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g (insert t (A ∪ B)) w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib]
    ring
  have mw (w : Fin n → Zip P.k Q.k) :
      mixW (pairTest P Q).M.joint A B t w =
      mixW P.M.joint A B t (fstV w) * mixW Q.M.joint A B t (sndV w) := by
    rw [mix_marg,mix_marg,mix_marg,← zipSum]
    refine congrArg (fun g => marg g _ w) (funext fun z => ?_)
    rw [row,row,row,mv,mv,mv,mul_mul_mul_comm,← div_mul_div_comm]
  have eq : f (pairTest P Q) = fun z => f P (fstV z) * f Q (sndV z) := by
    funext z
    simp only [f,mw,mv,mk,← div_mul_div_comm]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

private theorem pair_rhs (P Q : Test G) (H D : Finset (Fin n)) :
    rhsV H D (pairTest P Q) = rhsV H D P * rhsV H D Q := by
  let g (U : Test G) (z : Vec n U.k) :=
    (∏ i ∈ univ \ D, U.M.cpt i z (z i)) * ∏ i ∈ H, U.K i z
  have e (U : Test G) : rhsV H D U = marg (g U) D U.x := by
    simp only [rhsV,Model.doJoint,marg,g,sum_filter,ite_mul,zero_mul]
  have eq : g (pairTest P Q) = fun z => g P (fstV z) * g Q (sndV z) := by
    funext z
    simp only [g,pairTest,prod_mul_distrib,fstV,sndV]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

private def Muted (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → lhsV H A B t P = 0

/- Products of models let us impose each centering condition in a separate
coordinate. Unless some single marked row always gives zero, cancellation
of the product yields the identity for arbitrary tests. -/
private theorem tensor_reduction (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (hn : ∀ a ∈ N.H ∩ (insert t (R 2 ∪ R 3)), ¬ Muted G N.H (R 2) (R 3) t a)
    (P : Test G) :
    lhsV N.H (R 2) (R 3) t P =
      if t ∈ N.H then 0 else rhsV N.H {t} P := by
  let L := lhsV (G := G) N.H (R 2) (R 3) t
  let J := fun U : Test G => if t ∈ N.H then 0 else rhsV N.H {t} U
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ (insert t (R 2 ∪ R 3))) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨P.k,P.M,P.x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,?_,by simp⟩
      have eq : L Q = 1 := by
        have h (x) : marg P.M.joint (insert t (R 2 ∪ R 3)) x / marg P.M.joint (insert t (R 2 ∪ R 3)) x = 1 :=
          div_self (positive_margin _ _ _).ne'
        simp only [L,Q,lhsV,prod_const_one,mul_one,h]
        exact weight_sum hG _ (apart hr).2.1 (apart hr).2.2.1 (apart hr).2.2.2.2.2 P.x
      exact eq ▸ one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [pair_lhs]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl
  have ok (U : Test G) (c : ∀ a ∈ N.H ∩ (insert t (R 2 ∪ R 3)), Center U a) : L U = J U :=
    network_identity hG hr hv N U.M U.x U.K U.loc U.bd
      (fun i hi ha => c i (mem_inter.mpr ⟨hi,ha⟩))
  have e := ok (pairTest P Q) fun a ha => pair_center P Q a (Or.inr (cq a ha))
  have eq := ok Q cq
  unfold L J at e eq
  rw [pair_lhs] at e
  by_cases ht : t ∈ N.H
  · simp only [ite_eq_left ht] at eq
    exact (nq eq).elim
  simp only [ite_eq_right ht, pair_rhs] at e eq ⊢
  rw [← eq] at e
  exact mul_right_cancel₀ nq e

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
private abbrev State (n : ℕ) := Fin n → Fin 4
private theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

private theorem sub_ac {J : Graph (Fin n)} (hG : Acyclic G) (s : J.Sub G) : Acyclic J := by
  obtain ⟨r,h⟩ := hG
  exact ⟨r, fun i j e => h i j (s _ e)⟩

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}

private def scope (G : Graph (Fin n)) (H : Finset (Fin n)) :=
  H.biUnion fun c => insert c (G c)
private theorem in_scope {i : Fin n} : i ∈ scope G H ↔ ∃ c ∈ H, i ∈ insert c (G c) :=
  mem_biUnion
private theorem self_scope : H ⊆ scope G H :=
  fun i hi => in_scope.mpr ⟨i,hi,mem_insert_self _ _⟩

private noncomputable def bias (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (t : Fin n) (w : Vec n m) :=
  mixW M.joint A B t w / marg M.joint (insert t (A ∪ B)) w

private theorem mass_identity (ta : t ∉ A) (tb : t ∉ B)
    (P : Test G) :
    lhsV H A B t P =
    marg (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w) {t} P.x := by
  classical
  have splitM (f : Vec n P.k → ℝ) (S : Finset (Fin n)) (hs : t ∉ S) :
      ∑ z ∈ off S P.x, marg f (insert t S) z = marg f {t} P.x := by
    induction S using Finset.induction_on with
    | empty => simp [off_empty]
    | @insert a S ha ih =>
      obtain ⟨e,nt⟩ := not_or.mp (mt mem_insert.mpr hs)
      rw [sum_off_insert ha,insert_comm t a]
      simp only [sum_marg_insert f (show a ∉ insert t S by simp [ha,Ne.symm e]), ih nt]
  rw [← splitM (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w) (A ∪ B) (by simp [ta,tb]),lhsV]
  apply sum_congr rfl
  intro z hz
  let V := insert t (A ∪ B)
  have eq (w : Vec n P.k) (hw : w ∈ agree V z) : bias P.M A B t w = bias P.M A B t z := by
    have e (S : Finset (Fin n)) (s : S ⊆ V) : marg P.M.joint S w = marg P.M.joint S z :=
      marg_congr _ _ fun _ hi => mem_agree.mp hw _ (s hi)
    rw [bias,bias,e V Subset.rfl,mix_congr _ t (x := w) (z := z) (A := A) (B := B)
      (fun i hi => mem_agree.mp hw _ (mem_insert_of_mem hi))]
  rw [marg_eq_agree (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w)]
  rw [sum_congr rfl (fun w hw => congrArg ((P.M.joint w * ∏ i ∈ H, P.K i w) * ·) (eq w hw)),
    ← sum_mul,← marg_eq_agree]
  unfold V bias
  ring

private theorem sep_out {X Y Z : Finset (Fin n)}
    (sub : ∀ i j, j ∈ J i → i ∈ U ∧ j ∈ U)
    (u : X ⊆ U) (v : Disjoint Y U) : DSep J X Y Z := by
  refine sep_coloring (· ∈ U) (fun _ h => u h) (fun _ h => disjoint_left.mp v h) ?_
  intro c _ i hi _ j hj _
  have step (i) (hi : i ∈ insert c (J c)) : i ∈ U ↔ c ∈ U := by
    rcases mem_insert.mp hi with rfl|e
    · rfl
    exact iff_of_true (sub _ _ e).2 (sub _ _ e).1
  exact (step _ hi).trans (step _ hj).symm

private theorem bias_congr (hJ : Acyclic J) (M : Model J (fun _ => Fin m))
    (sub : ∀ i j, j ∈ J i → i ∈ U ∧ j ∈ U) (_tu : t ∈ U)
    (ab : Disjoint A B) (_tb : t ∉ B)
    {x z : Vec n m} (e : ∀ i ∈ U, x i = z i) : bias M A B t x = bias M A B t z := by
  let L := A
  have part (S : Finset (Fin n)) (w : Vec n m) :
      marg M.joint S w = marg M.joint (S ∩ U) w * marg M.joint (S \ U) w := by
    have ds : DSep J (S ∩ U) (S \ U) ∅ := sep_out sub inter_subset_right
      (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
    have h := globalMarkov hJ M ds w
    have norm : marg M.joint ∅ w = 1 := by rw [marg_empty,← M.doJoint_empty w,M.sum_doJoint hJ]
    rw [cond,cond,union_empty,union_empty,norm,div_one,show S ∩ U ∪ S \ U = S by ext; simp] at h
    exact (div_eq_iff (positive_margin _ _ _).ne').mp h
  have red (w : Vec n m) : bias M A B t w =
      mixW M.joint (A ∩ U) (B ∩ U) t w / marg M.joint (insert t (A ∪ B) ∩ U) w := by
    have ds : DSep J (L \ U) (B \ U) ∅ := by
      apply sep_coloring (· ∈ L \ U) (fun _ h => h)
      · exact fun i hi hh => disjoint_left.mp ab
          (mem_sdiff.mp hh).1 (mem_sdiff.mp hi).1
      intro c _ i hi _ j hj _
      have step (i) (hi : i ∈ insert c (J c)) : i ∈ L \ U ↔ c ∈ L \ U := by
        rcases mem_insert.mp hi with rfl|h
        · rfl
        exact iff_of_false (fun h' => (mem_sdiff.mp h').2 (sub _ _ h).2)
          (fun h' => (mem_sdiff.mp h').2 (sub _ _ h).1)
      exact (step _ hi).trans (step _ hj).symm
    have h := globalMarkov hJ M ds w
    have norm : marg M.joint ∅ w = 1 := by rw [marg_empty,← M.doJoint_empty w,M.sum_doJoint hJ]
    rw [cond,cond,union_empty,union_empty,norm,div_one,← union_sdiff_distrib] at h
    have part' (D : Finset (Fin n)) (v : Fin m) :
        marg M.joint (insert t D) (Function.update w t v) =
        marg M.joint (insert t (D ∩ U)) (Function.update w t v) * marg M.joint (D \ U) w := by
      have eq : insert t D \ U = D \ U := by
        ext i; by_cases hi : i = t <;> simp [hi,_tu]
      have ei : insert t D ∩ U = insert t (D ∩ U) := by
        ext i; by_cases hi : i = t <;> simp [hi,_tu]
      rw [part,eq,ei,marg_congr M.joint (D \ U) (z := Function.update w t v) (z' := w)
        (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem _tu (mem_sdiff.mp hi).2).symm _ _)]
    have mw : mixW M.joint A B t w =
        mixW M.joint (A ∩ U) (B ∩ U) t w * marg M.joint ((L ∪ B) \ U) w := by
      rw [mixW,mixW,sum_mul,(div_eq_iff (positive_margin _ _ _).ne').mp h]
      exact sum_congr rfl fun _ _ => by rw [row,row,part' A,part' B]; unfold L; ring
    have seteq : insert t (L ∪ B) \ U = (L ∪ B) \ U := by
      ext i; by_cases hi : i = t <;> simp [hi,_tu]
    rw [bias,mw,part (insert t (L ∪ B)),seteq,mul_div_mul_right _ _ (positive_margin M _ _).ne']
  rw [red,red,marg_congr M.joint (insert t (A ∪ B) ∩ U) (z := x) (z' := z)
    (fun _ h => e _ (mem_inter.mp h).2)]
  congr 1
  exact mix_congr _ _ fun i hi => e _ ((mem_union.mp hi).elim
    (fun h => (mem_inter.mp h).2) (fun h => (mem_inter.mp h).2))

private theorem mix_pos (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (t : Fin n) (x : Vec n m) : 0 < mixW M.joint A B t x :=
  sum_pos (fun _ _ => div_pos (mul_pos (positive_margin M _ _) (positive_margin M _ _))
    (positive_margin M _ _)) ⟨x t,mem_univ _⟩

private theorem pos_bias (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (t : Fin n) (x : Vec n m) : 0 < bias M A B t x :=
  div_pos (mix_pos M A B t x) (positive_margin M _ _)

/- Pin all variables in the marked families except a, then contrast two
values of a. The two coefficients make the test centered in the row of a. -/
private theorem pinned {M : Model G (fun _ => Fin m)} {x u : Vec n m}
    (hG : Acyclic G) (ha : a ∈ H) (e : ∀ i, i ≠ a → u i = x i) :
    ∃ P : Test G, Center P a ∧
      (∀ (A B : Finset (Fin n)) (t : Fin n), t ∉ A → t ∉ B →
       lhsV H A B t P =
        marg (fun w => M.joint w * bias M A B t w)
          (insert t (scope G H)) x * M.cpt a x (u a) -
        (if u t = x t then marg (fun w => M.joint w * bias M A B t w)
          (insert t (scope G H)) u * M.cpt a x (x a) else 0)) ∧
      (∀ t, u t = x t → rhsV H {t} P =
        marg (M.doJoint {t} x) (scope G H) x * M.cpt a x (u a) -
        marg (M.doJoint {t} x) (scope G H) u * M.cpt a x (x a)) := by
  classical
  let f (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ insert i (G i), j ≠ a → w j = x j then 1 else 0
  let p := M.cpt a x
  let d (v : Fin m) := (if v = x a then p (u a) else 0) - (if v = u a then p (x a) else 0)
  let K (i : Fin n) (w : Vec n m) := f i w * (if i = a then d (w a) else 1)
  have loc (i w z) (h : ∀ j ∈ insert i (G i), w j = z j) : K i w = K i z := by
    have eq : f i w = f i z := by
      unfold f
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h _ hj])
    by_cases hi : i = a
    · subst i; simp only [K,eq,h _ (mem_insert_self _ _)]
    simp [K,hi,eq]
  have bd (i w) : |K i w| ≤ 1 := by
    have pos (v) : 0 < p v := M.pos _ _ _
    have le (v) : p v ≤ 1 := (single_le_sum (f := p) (fun _ _ => (pos _).le)
      (mem_univ v)).trans_eq (M.norm _ _)
    have b (v) : |d v| ≤ 1 := by
      rw [abs_le]; unfold d
      split_ifs <;> constructor <;> linarith [pos (x a),pos (u a),le (x a),le (u a)]
    unfold K f; split_ifs <;> simp [b]
  let P : Test G := ⟨m,M,x,K,loc,bd⟩
  have cen : Center P a := by
    intro z
    change Vec n m at z
    change (∑ v, M.cpt a z v * K a (Function.update z a v)) = 0
    have fe (v : Fin m) : f a (Function.update z a v) = f a z := by
      unfold f; congr 1
      exact propext (forall₂_congr fun j hj => forall_congr' fun h => by rw [Function.update_of_ne h])
    simp only [K,fe,ite_true,Function.update_self]
    by_cases h : ∀ j ∈ insert a (G a), j ≠ a → z j = x j
    · obtain ⟨r,hr⟩ := hG
      have he : M.cpt a z = p := M.local_ _ _ _ fun j hj =>
        h j (mem_insert_of_mem hj) (ne_of_apply_ne r (hr _ _ hj).ne)
      simp [show f a z = 1 from ite_eq_left h,he,d,mul_sub,mul_ite,sum_sub_distrib]; ring
    simp [show f a z = 0 from ite_eq_right h]
  refine ⟨P,cen,?_,?_⟩
  all_goals
    have prodK (w : Vec n m) :
        (∏ i ∈ H, K i w) =
          (if ∀ i ∈ scope G H, w i = x i then p (u a) else 0) -
          (if ∀ i ∈ scope G H, w i = u i then p (x a) else 0) := by
      simp only [K,prod_mul_distrib,prod_ite_eq',ite_eq_left ha]
      by_cases h : ∀ j ∈ scope G H, j ≠ a → w j = x j
      · have one : (∏ i ∈ H, f i w) = 1 := prod_eq_one fun i hi =>
          ite_eq_left fun j hj => h _ (in_scope.mpr ⟨_,hi,hj⟩)
        have eq (z : Vec n m) (ez : ∀ i, i ≠ a → z i = x i) :
            (∀ i ∈ scope G H, w i = z i) ↔ w a = z a := by
          refine ⟨fun k => k a (self_scope ha),fun k i hi => ?_⟩
          by_cases ne : i = a
          · exact ne.symm ▸ k
          exact (h i hi ne).trans (ez i ne).symm
        simp only [one,one_mul,eq x (fun _ _ => rfl),eq u e,d]
      obtain ⟨j,hj,nj,dj⟩ : ∃ j ∈ scope G H, j ≠ a ∧ w j ≠ x j := by
        by_contra hh; exact h (fun j hj nj => by_contra fun d => hh ⟨j,hj,nj,d⟩)
      obtain ⟨i,hi,ji⟩ := in_scope.mp hj
      rw [prod_eq_zero hi (show f i w = 0 from ite_eq_right (fun g => dj (g j ji nj))),
        zero_mul,ite_eq_right (fun g => dj (g j hj)),
        ite_eq_right (fun g => dj ((g j hj).trans (e j nj))),sub_zero]
  · intro A B t ta tb
    rw [mass_identity ta tb]
    change marg (fun w => (M.joint w * ∏ i ∈ H, K i w) * bias M A B t w) {t} x = _
    by_cases et : u t = x t
    · simp only [marg,sum_filter,prodK,ite_eq_left et,sum_mul,← sum_sub_distrib]
      apply sum_congr rfl
      intro w _
      simp only [forall_mem_insert,mem_singleton,forall_eq,et,p]
      split_ifs <;> first | ring1 | tauto
    simp only [marg,sum_filter,prodK,ite_eq_right et,sum_mul,sub_zero]
    apply sum_congr rfl
    intro w _
    have ne (h : w t = x t) (g : ∀ i ∈ scope G H, w i = u i) : False := by
      have eq : t = a := by_contra fun n => et (e _ n)
      exact et ((g t (eq.symm ▸ self_scope ha)).symm.trans h)
    simp only [forall_mem_insert,mem_singleton,forall_eq,p]
    split_ifs <;> first | ring1 | tauto
  · intro t _
    change (∑ w, M.doJoint {t} x w * ∏ i ∈ H, K i w) = _
    simp only [prodK,marg,sum_filter,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl; intro w _
    simp only [p]; split_ifs <;> ring

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}

private def Weak (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → lhsV H A B t P = 0 ∨
    (t ∉ H ∧ lhsV H A B t P = rhsV H {t} P)

private theorem weak_exists (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (hne : (N.H ∩ insert t (R 2 ∪ R 3)).Nonempty) :
    ∃ a ∈ N.H ∩ insert t (R 2 ∪ R 3), Weak G N.H (R 2) (R 3) t a := by
  by_contra h
  obtain ⟨a,ha⟩ := hne
  apply h
  refine ⟨a,ha,fun P _ => ?_⟩
  rw [tensor_reduction hG hr hv N (fun i hi mu => h ⟨i,hi,fun P c => Or.inl (mu P c)⟩)]
  split <;> simp_all

private theorem weak_t (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ht : t ∈ H) (weak : Weak G H A B t t) : False := by
  let x : State n := fun _ => 0
  let u := Function.update x t 1
  let M : Model G (fun _ => Fin 4) := {
    cpt := fun _ _ _ => 1 / 4
    pos := by intros; norm_num
    local_ := by intros; rfl
    norm := by intros; norm_num
  }
  obtain ⟨P,c,l,_⟩ := pinned (M := M) (x := x) (u := u) hG ht
    (fun i hi => Function.update_of_ne hi _ _)
  have eq := l A B t ta tb
  have ne : u t ≠ x t := by simp [u,x]
  rw [(weak P c).resolve_right (fun h => h.1 ht),ite_eq_right ne,sub_zero] at eq
  exact (mul_pos (marg_pos (fun w => (mul_pos (joint_pos M w) (pos_bias M A B t w)).le) _
    (mul_pos (joint_pos M x) (pos_bias M A B t x))) (M.pos _ _ _)).ne eq

private theorem sink_prop (M : Model J (fun _ => Fin m))
    (sink : ∀ i, a ∉ J i) (ha : a ∈ U) (pa : J a ⊆ U)
    (D : Finset (Fin n)) (na : a ∉ D)
    {x u : Vec n m} (e : ∀ i, i ≠ a → u i = x i) :
    marg (M.doJoint D x) U x * M.cpt a x (u a) =
    marg (M.doJoint D x) U u * M.cpt a x (x a) := by
  classical
  let f (w : Vec n m) := Function.update w a (u a)
  let g (w : Vec n m) := Function.update w a (x a)
  rw [marg_eq_agree,marg_eq_agree,sum_mul,sum_mul]
  apply sum_nbij' f g
  · intro w hw
    apply mem_agree.mpr; intro i hi
    by_cases ia : i = a
    · simp [f,ia]
    rw [e i ia]; exact (Function.update_of_ne ia _ _).trans (mem_agree.mp hw _ hi)
  · intro w hw
    apply mem_agree.mpr; intro i hi
    by_cases ia : i = a
    · simp [g,ia]
    exact (Function.update_of_ne ia _ _).trans ((mem_agree.mp hw _ hi).trans (e _ ia))
  · intro w hw; simp only [f,g,Function.update_idem,← mem_agree.mp hw _ ha,Function.update_eq_self]
  · intro w hw; simp only [f,g,Function.update_idem,← mem_agree.mp hw _ ha,Function.update_eq_self]
  intro w hw
  have ec (i) : M.cpt i (f w) = M.cpt i w :=
    M.local_ _ _ _ fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj (sink i)) _ _
  have act : (∀ i ∈ D, f w i = x i) ↔ ∀ i ∈ D, w i = x i :=
    forall₂_congr fun i hi => by rw [show f w i = w i from Function.update_of_ne (ne_of_mem_of_not_mem hi na) _ _]
  simp only [Model.doJoint,act]
  split
  · have ah : a ∈ univ \ D := by simp [na]
    have pr : (∏ i ∈ (univ \ D).erase a, M.cpt i (f w) (f w i)) =
        ∏ i ∈ (univ \ D).erase a, M.cpt i w (w i) :=
      prod_congr rfl fun i hi => by rw [ec]; unfold f; rw [Function.update_of_ne (ne_of_mem_erase hi)]
    rw [← mul_prod_erase _ _ ah,← mul_prod_erase (univ \ D) (fun i => M.cpt i (f w) (f w i)) ah,
      pr,ec,M.local_ a w x (fun j hj => mem_agree.mp hw j (pa hj)),
      mem_agree.mp hw _ ha,show f w a = u a from Function.update_self _ _ _]
    ring
  simp

/- If a has no children in the subgraph, the contrast cancels under
intervention. The observational contrast therefore forces the change
of weight to be constant as a varies. -/
private theorem weak_bias (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (at' : a ≠ t)
    (weak : Weak G H A B t a) (sub : J.Sub G)
    (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i)
    (M : Model J (fun _ => Fin m)) {x u : Vec n m} (e : ∀ i, i ≠ a → u i = x i) :
    bias M A B t x = bias M A B t u := by
  classical
  obtain ⟨P,c,l,r⟩ := pinned (M := M.lift sub) hG ha e
  let U := insert t (scope G H)
  have up : J a ⊆ scope G H := fun _ hj => in_scope.mpr ⟨_,ha,mem_insert_of_mem (sub a hj)⟩
  have et := e t at'.symm
  have hz : lhsV H A B t P = 0 := by
    rcases weak P c with h | ⟨_,h⟩
    · exact h
    rw [h,r _ et]
    exact sub_eq_zero.mpr (sink_prop M sink (self_scope ha) up {t} (by simp [at']) e)
  have q := l A B t ta tb
  rw [hz,ite_eq_left et,eq_comm,sub_eq_zero] at q
  have bb (w : Vec n m) :
      marg (fun v => M.joint v * bias M A B t v) U w = marg M.joint U w * bias M A B t w := by
    rw [marg_eq_agree,marg_eq_agree,sum_mul]
    apply sum_congr rfl; intro z hz
    congr 1
    apply bias_congr (sub_ac hG sub) M _ (mem_insert_self t (scope G H)) ab tb (mem_agree.mp hz)
    intro i j hj
    have hi := inside i j hj
    exact ⟨mem_insert_of_mem (self_scope hi),mem_insert_of_mem (in_scope.mpr ⟨_,hi,mem_insert_of_mem (sub _ hj)⟩)⟩
  have q' := sink_prop M sink (show a ∈ U from mem_insert_of_mem (self_scope ha))
    (up.trans (subset_insert _ _)) ∅ (notMem_empty _) e
  rw [M.doJoint_empty] at q'
  change marg (fun v => M.joint v * bias M A B t v) U x * M.cpt a x (u a) =
    marg (fun v => M.joint v * bias M A B t v) U u * M.cpt a x (x a) at q
  rw [bb,bb,mul_right_comm,mul_right_comm (marg M.joint U u),q'] at q
  exact mul_left_cancel₀ (mul_pos (positive_margin M _ _) (M.pos _ _ _)).ne' q

private abbrev Tables (n m : ℕ) := Fin n → (Fin n → Fin m) → Fin m → ℝ

private def LocalTables (G : Graph (Fin n)) (P : Tables n m) : Prop :=
  ∀ i w w', (∀ j ∈ G i, w j = w' j) → P i w = P i w'

private noncomputable def law (P : Tables n m) (w : Fin n → Fin m) : ℝ := ∏ i, P i w (w i)

private def Normal (G : Graph (Fin n)) (P : Tables n m) : Prop :=
  LocalTables G P ∧ (∀ i z v, 0 ≤ P i z v) ∧ ∀ i z, ∑ v, P i z v = 1

private noncomputable def segment (P Q : Tables n m) (s : ℝ) : Tables n m :=
  fun i z v => (1-s) * P i z v + s * Q i z v

private def Algebraic (f : Tables n m → ℝ) :=
  ∀ P Q, Pol (fun s => f (segment P Q s))

private theorem alg_margin (S : Finset (Fin n)) (x : Vec n m) :
    Algebraic (fun P => marg (law P) S x) := by
  intro P Q
  apply pol_sum _ (fun w s => law (segment P Q s) w)
  intro w
  apply pol_prod _ (fun i s => segment P Q s i w (w i))
  intro i
  refine ⟨1,fun _ => ⟨_,deg_const 0 (Q i w (w i) - P i w (w i)),?_⟩⟩
  intro s; unfold segment; ring

private theorem alg_mul {f g : Tables n m → ℝ} (hf : Algebraic f) (hg : Algebraic g) :
    Algebraic (fun P => f P * g P) :=
  fun _ _ => pol_mul (hf _ _) (hg _ _)

private theorem alg_sub {f g : Tables n m → ℝ} (hf : Algebraic f) (hg : Algebraic g) :
    Algebraic (fun P => f P - g P) := by
  intro P Q
  simpa only [neg_one_mul,sub_eq_add_neg] using
    pol_add (hf P Q) (pol_mul (show Pol (fun _ => -1) from ⟨0,deg_const 0 _⟩) (hg P Q))

private theorem pol_zero {f : ℝ → ℝ} (h : Pol f)
    (zero : ∀ x, 0 < x → x < 1 → f x = 0) : ∀ x, f x = 0 := by
  obtain ⟨k,h⟩ := h
  exact fun x => congrFun (deg_eq h (deg_const k 0) zero_lt_one zero) x

private theorem pol_cancel {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g)
    (h : ∀ x, f x * g x = 0) (h₀ : f 0 ≠ 0) : ∀ x, g x = 0 := by
  obtain ⟨k,hk⟩ := hg
  suffices aux : ∀ (k : ℕ) (g : ℝ → ℝ), Degree k g →
      (∀ x, f x * g x = 0) → ∀ x, g x = 0 from aux k g hk h
  intro l
  induction l with
  | zero =>
    intro g d z x
    rw [d x 0]
    exact (mul_eq_zero.mp (z 0)).resolve_left h₀
  | succ l ih =>
    intro g d z x
    obtain ⟨p,hp,e⟩ := d 0
    have gz := (mul_eq_zero.mp (z 0)).resolve_left h₀
    have eq (y) : g y = y * p y := by simpa [gz] using e y
    have pp : ∀ y, f y * p y = 0 := by
      apply pol_zero (pol_mul hf ⟨l,hp⟩)
      intro y hy _
      apply mul_left_cancel₀ hy.ne'
      rw [mul_left_comm,← eq,z,mul_zero]
    rw [eq, ih p hp pp, mul_zero]

private theorem algebraic_exists (hm : 0 < m) {ι : Type} (S : Finset ι)
    (f : ι → Tables n m → ℝ) (hf : ∀ i, Algebraic (f i))
    (wit : ∀ i ∈ S, ∃ P, Normal G P ∧ f i P ≠ 0) :
    ∃ M : Model G (fun _ => Fin m), ∀ i ∈ S, f i M.cpt ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    let M : Model G (fun _ => Fin m) := {
      cpt := fun _ _ _ => 1 / m
      local_ := by intros; rfl
      pos := by intros; exact one_div_pos.mpr hp
      norm := by intros; simp [hp.ne']
    }
    exact ⟨M,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨M,ok⟩ := ih (fun j hj => wit j (mem_insert_of_mem hj))
    obtain ⟨Q,⟨lq,pq,nq⟩,nzQ⟩ := wit i (mem_insert_self _ _)
    let F (s : ℝ) := ∏ j ∈ S, f j (segment M.cpt Q s)
    let g (s : ℝ) := f i (segment M.cpt Q s)
    have pf : Pol F := pol_prod _ _ (fun j => hf j M.cpt Q)
    have pg : Pol g := hf _ M.cpt Q
    have nz : F 0 ≠ 0 := by
      have e : segment M.cpt Q 0 = M.cpt := by funext i w v; simp [segment]
      unfold F; rw [e]
      exact prod_ne_zero_iff.mpr ok
    have ng : g 1 ≠ 0 := by
      have e : segment M.cpt Q 1 = Q := by funext i w v; simp [segment]
      unfold g; rw [e]; exact nzQ
    by_contra h
    apply ng
    refine pol_cancel pf pg (pol_zero (pol_mul pf pg) ?_) nz 1
    intro s hs he
    let W : Model G (fun _ => Fin m) := {
      cpt := segment M.cpt Q s
      local_ := by intro i w z e; funext v; simp only [segment,M.local_ i w z e,lq i w z e]
      pos := fun j w v => add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr he) (M.pos _ _ _)) (mul_nonneg hs.le (pq _ _ _))
      norm := by
        intro j w
        simp only [segment,sum_add_distrib,← mul_sum,M.norm,nq]
        ring
    }
    by_contra hn
    apply h
    refine ⟨W,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact right_ne_zero_of_mul hn
    exact prod_ne_zero_iff.mp (show F s ≠ 0 from left_ne_zero_of_mul hn) _ hj

private theorem colored_support {X Y Z : Finset (Fin n)} (yz : Disjoint Y Z) (h : ¬ DSep G X Y Z)
    (x u d : Vec n m) (dv : ∀ i, d i ≠ x i ∧ d i ≠ u i)
    (dif : ∀ i ∉ Z, x i ≠ u i) :
    ∃ P : Tables n m, Normal G P ∧
      0 < law P x ∧ 0 < law P u ∧
      ∀ w, (∀ i ∈ X, w i = x i) → (∀ i ∈ Y, w i = u i) →
        (∀ i ∈ Z, w i = x i ∨ w i = u i) →
        marg (law P) (X ∪ Y ∪ Z) w = 0 := by
  classical
  let ok (i : Fin n) (w : Vec n m) (v : Fin m) :=
    v = d i ∨ (v = x i ∧ ∀ j ∈ G i, w j = x j) ∨
      (v = u i ∧ ∀ j ∈ G i, w j = u j)
  let f (i w v) : ℝ := if ok i w v then 1 else 0
  let c (i w) := ∑ v, f i w v
  let P : Tables n m := fun i w v => f i w v / c i w
  have nn (i w v) : 0 ≤ f i w v := by unfold f; split <;> simp
  have cp (i w) : 0 < c i w := by
    apply lt_of_lt_of_le _ (single_le_sum (f := f i w) (fun _ _ => nn _ _ _) (mem_univ (d i)))
    simp [f,ok]
  have norm : Normal G P := by
    refine ⟨?_,fun i w v => div_nonneg (nn _ _ _) (cp _ _).le,?_⟩
    · intro i w z he
      have e : f i w = f i z := by
        funext v
        have eq (s : Vec n m) : (∀ j ∈ G i, w j = s j) ↔ (∀ j ∈ G i, z j = s j) :=
          forall₂_congr fun j hj => by rw [he j hj]
        simp only [f,ok,eq]
      funext v
      simp only [P,c,e]
    · intro i z
      simp only [P,← sum_div]
      exact div_self (cp _ _).ne'
  have pos (w) (h : ∀ i, ok i w (w i)) : 0 < law P w :=
    prod_pos fun i _ => div_pos (by simp [f,h]) (cp _ _)
  refine ⟨P,norm,pos x (fun i => Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)),
    pos u (fun i => Or.inr (Or.inr ⟨rfl,fun _ _ => rfl⟩)),?_⟩
  intro w hx hy hz
  rw [marg_eq_agree]
  refine sum_eq_zero fun v hv => ?_
  have vw := mem_agree.mp hv
  have xx (i) (hi : i ∈ X) := (vw i (mem_union_left _ (mem_union_left _ hi))).trans (hx i hi)
  have yy (i) (hi : i ∈ Y) := (vw i (mem_union_left _ (mem_union_right _ hi))).trans (hy i hi)
  by_contra hn
  have fits (i) : ok i v (v i) := by
    by_contra he
    exact hn (prod_eq_zero (mem_univ i) (by simp [P,f,he]))
  have nd : ∀ i ∈ ancestors G (X ∪ Y ∪ Z), v i ≠ d i := by
    apply back_prop
    · intro i hi
      rcases mem_union.mp hi with h|h
      · rcases mem_union.mp h with h|h
        · rw [xx i h]; exact (dv i).1.symm
        rw [yy i h]; exact (dv i).2.symm
      rw [vw i (mem_union_right _ h)]
      exact (hz i h).elim (fun e => e.symm ▸ (dv i).1.symm) (fun e => e.symm ▸ (dv i).2.symm)
    intro i hi j hj
    rcases (fits i).resolve_left hi with h|h
    · rw [h.2 _ hj]; exact (dv j).1.symm
    rw [h.2 _ hj]; exact (dv j).2.symm
  apply h
  apply sep_coloring (fun i => i ∈ X ∨ (i ∉ Z ∧ v i = x i))
  · exact fun i hi => Or.inl hi
  · intro i hi
    rintro (hx|⟨nz,e⟩)
    · exact dif i (disjoint_left.mp yz hi) ((xx i hx).symm.trans (yy i hi))
    exact dif i nz (e.symm.trans (yy i hi))
  intro c hc i hi ni j hj nj
  have step (k) (_hk : k ∈ insert c (G c)) (nk : k ∉ Z) :
      (k ∈ X ∨ (k ∉ Z ∧ v k = x k)) ↔ v k = x k :=
    ⟨fun e => e.elim (xx k) And.right,fun e => Or.inr ⟨nk,e⟩⟩
  rw [step i hi ni,step j hj nj]
  have all (s : Vec n m) (h : v c = s c ∧ ∀ j ∈ G c, v j = s j) :
      ∀ k ∈ insert c (G c), v k = s k := by
    intro k hk
    rcases mem_insert.mp hk with rfl|e
    · exact h.1
    exact h.2 k e
  rcases (fits c).resolve_left (nd _ hc) with h|h
  · exact iff_of_true (all _ h _ hi) (all _ h _ hj)
  rw [all _ h _ hi,all _ h _ hj]
  exact iff_of_false (dif i ni).symm (dif j nj).symm

private theorem normal_law {P : Tables n m} (hn : Normal G P)
    {x : Vec n m} (hx : 0 < law P x) (S : Finset (Fin n)) :
    0 < marg (law P) S x :=
  marg_pos (fun w => prod_nonneg fun i _ => hn.2.1 i w _) S hx

private theorem contrast {X Y Z : Finset (Fin n)}
    (xy : Disjoint X Y) (_xz : Disjoint X Z) (yz : Disjoint Y Z)
    (h : ¬ DSep G X Y Z) :
    ∃ (P : Tables n 4) (w : State n), Normal G P ∧
      0 < marg (law P) (X ∪ Z) w ∧
      0 < marg (law P) (Y ∪ Z) w ∧
      marg (law P) (X ∪ Y ∪ Z) w = 0 := by
  let x : State n := fun _ => 0
  let u : State n := fun i => if i ∈ Z then 0 else 1
  let d : State n := fun _ => 3
  obtain ⟨P,np,px,pu,zero⟩ := colored_support yz h x u d
    (by intro i; simp [x,u,d]; split <;> decide)
    (by intro i ni; simp only [x,u,ite_eq_right ni]; decide)
  let w : State n := fun i => if i ∈ Y then 1 else 0
  have hx (i) (hi : i ∈ X) : w i = x i := ite_eq_right (disjoint_left.mp xy hi)
  have hy (i) (hi : i ∈ Y) : w i = u i := by simp [w,u,hi,disjoint_left.mp yz hi]
  have hz (i) (hi : i ∈ Z) : w i = x i := ite_eq_right (disjoint_right.mp yz hi)
  refine ⟨P,w,np,?_,?_,zero w hx hy (fun _ hi => Or.inl (hz _ hi))⟩
  · rw [marg_congr (law P) _ (z := w) (z' := x)
      (fun i hi => (mem_union.mp hi).elim (hx i) (hz i))]
    exact normal_law np px _
  rw [marg_congr (law P) _ (z := w) (z' := u)
    (fun i hi => (mem_union.mp hi).elim (hy i) (fun h => by simp [w,u,h,disjoint_right.mp yz h]))]
  exact normal_law np pu _

private theorem completeSep {X Y Z : Finset (Fin n)}
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (h : ∀ (M : Model G (fun _ => Fin 4)) (w : State n),
      cond M.joint X (Y ∪ Z) w = cond M.joint X Z w) : DSep G X Y Z := by
  by_contra ne
  obtain ⟨P,w,pn,l,r,z⟩ := contrast xy xz yz ne
  let f (Q : Tables n 4) :=
    marg (law Q) (X ∪ Y ∪ Z) w * marg (law Q) Z w -
    marg (law Q) (X ∪ Z) w * marg (law Q) (Y ∪ Z) w
  have a : Algebraic f :=
    alg_sub (alg_mul (alg_margin _ _) (alg_margin _ _)) (alg_mul (alg_margin _ _) (alg_margin _ _))
  obtain ⟨M,hm⟩ := algebraic_exists (G := G) (by decide : 0 < 4) ({0} : Finset ℕ)
    (fun _ => f) (fun _ => a) (fun _ _ => ⟨P,pn,by
      simp only [f,z,zero_mul,zero_sub,neg_ne_zero]; exact (mul_pos l r).ne'⟩)
  apply hm 0 (mem_singleton_self _)
  have eq := h M w
  rw [cond,cond,← union_assoc,div_eq_div_iff (positive_margin _ _ _).ne'
    (positive_margin _ _ _).ne'] at eq
  exact sub_eq_zero.mpr eq

private theorem flat_sep {X Y : Finset (Fin n)} (ax : a ∈ X)
    (xy : Disjoint X Y)
    (eq : ∀ (M : Model J (fun _ => Fin 4)) (x u : State n), (∀ i, i ≠ a → u i = x i) →
      marg M.joint X x * marg M.joint Y x / marg M.joint (X ∪ Y) x =
      marg M.joint X u * marg M.joint Y u / marg M.joint (X ∪ Y) u) :
    DSep J Y {a} (X \ {a}) := by
  have ay := disjoint_left.mp xy ax
  apply DSep.symm
  apply completeSep (by simp [ay]) (by simp) (xy.symm.mono_right sdiff_subset)
  intro M w
  let p := marg M.joint
  have pos (S z) : 0 < p S z := positive_margin M _ _
  have e (v : Fin 4) :
      p X w * p (X ∪ Y) (Function.update w a v) =
      p (X ∪ Y) w * p X (Function.update w a v) := by
    have q := eq M w (Function.update w a v) (fun i ne => Function.update_of_ne ne _ _)
    rw [marg_congr M.joint Y (z := Function.update w a v) (z' := w)
        (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ay) _ _),
      div_eq_div_iff (pos _ _).ne' (pos _ _).ne',mul_right_comm,mul_right_comm (marg _ _ (Function.update _ _ _))] at q
    rw [mul_comm (p (X ∪ Y) w)]
    exact mul_right_cancel₀ (pos _ _).ne' q
  have tot (S : Finset (Fin n)) (h : a ∈ S) :
      ∑ v, p S (Function.update w a v) = p (S \ {a}) w := by
    have q := sum_marg_insert M.joint (show a ∉ S.erase a by simp) w
    rw [insert_erase h,erase_eq] at q; exact q
  have q := sum_congr (s₁ := univ) rfl (fun v _ => e v)
  rw [← mul_sum,← mul_sum,tot X ax,tot _ (mem_union_left Y ax)] at q
  have e1 : Y ∪ (X \ {a}) = (X ∪ Y) \ {a} := by
    ext i
    have : i ∈ Y → i ≠ a := fun h => ne_of_mem_of_not_mem h ay
    simp only [mem_union,mem_sdiff,mem_singleton]; tauto
  rw [cond,cond,e1,singleton_union,singleton_union,← erase_eq,← erase_eq,insert_erase ax,
    insert_erase (mem_union_left Y ax),div_eq_div_iff (pos _ _).ne' (pos _ _).ne']
  simpa only [erase_eq] using q.symm

/- Fix all but one variable in the mixture. Its numerator is unchanged
by changing t. Summing the cross product over t therefore gives the
corresponding ordinary conditional independence from the treatment. -/
private theorem flat_t (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (weak : Weak G H A B t a)
    (sub : J.Sub G) (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i)
    (aa : a ∈ A ∪ B) : DSep J {t} {a} ((A ∪ B) \ {a}) := by
  have nt : t ∉ A ∪ B := by simp [ta,tb]
  have ne := ne_of_mem_of_not_mem aa nt
  apply flat_sep aa (by simp [ta,tb])
  intro M x u e
  rw [mul_div_right_comm,mul_div_right_comm (marg _ _ u),marg_congr M.joint {t} (z := u) (z' := x) (by simpa using e t (ne.symm))]
  apply congrArg (· * marg M.joint {t} x)
  let W := mixW M.joint A B t
  let P := marg M.joint (insert t (A ∪ B))
  have f {x u : State n} (he : ∀ i, i ≠ a → u i = x i) := weak_bias hG ta tb ab ha ne weak sub inside sink M he
  have r : W x / P x = W u / P u := f e
  have l (v : Fin 4) : W x * P (Function.update u t v) = W u * P (Function.update x t v) := by
    have eq := f (x := Function.update x t v) (u := Function.update u t v) (by
      intro i hi
      by_cases it : i = t
      · subst i; simp
      rw [Function.update_of_ne it,Function.update_of_ne it,e _ hi])
    have g (z : State n) : mixW M.joint A B t (Function.update z t v) = W z :=
      mix_congr _ _ (fun _ hi => Function.update_of_ne (ne_of_mem_of_not_mem hi nt) _ _)
    rw [bias,bias,g,g] at eq
    exact (div_eq_div_iff (positive_margin _ _ _).ne' (positive_margin _ _ _).ne').mp eq
  have q := sum_congr (s₁ := univ) rfl (fun v _ => l v)
  unfold P at q
  rw [← mul_sum,← mul_sum,sum_marg_insert M.joint nt,sum_marg_insert M.joint nt] at q
  rw [union_comm _ {t},singleton_union,div_eq_div_iff (positive_margin _ _ _).ne' (positive_margin _ _ _).ne']
  rw [div_eq_div_iff (positive_margin _ _ _).ne' (positive_margin _ _ _).ne'] at r
  apply mul_left_cancel₀ (mix_pos M A B t x).ne'
  change W x * (_ * P u) = W x * (_ * P x)
  rw [← mul_assoc, mul_right_comm, r, mul_right_comm,← q,mul_assoc]

private theorem isolated_mix (hj : Acyclic J) (sink : ∀ i, t ∉ J i) (root : J t = ∅)
    (M : Model J (fun _ => Fin m)) (ta : t ∉ A) (tb : t ∉ B) (x : Vec n m) :
    mixW M.joint A B t x = marg M.joint A x * marg M.joint B x := by
  have r (v : Fin m) : marg M.joint (insert t B) (Function.update x t v) =
      marg M.joint B x * marg M.joint {t} (Function.update x t v) := by
    have k := globalMarkov hj M (sepIsolated sink root tb) (Function.update x t v)
    rw [cond,cond,union_empty,union_empty,normM hj M,div_one,union_comm B {t},singleton_union,
      marg_congr M.joint B (z := Function.update x t v) (z' := x)
      (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi tb) _ _)] at k
    exact (div_eq_iff (positive_margin _ _ _).ne').mp k
  unfold mixW row
  simp only [r,← mul_assoc,mul_div_cancel_right₀ _ (positive_margin M {t} _).ne',← sum_mul]
  rw [sum_marg_insert M.joint ta]

private theorem flat_block (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (weak : Weak G H A B t a)
    (sub : J.Sub G) (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i) (ts : ∀ i, t ∉ J i) (tr : J t = ∅)
    (aa : a ∈ A) : DSep J (insert t B) {a} (A \ {a}) := by
  have d := disjoint_insert_right.mpr ⟨ta,ab⟩
  apply flat_sep aa d
  intro M x u e
  have ne := ne_of_mem_of_not_mem aa ta
  have h := weak_bias hG ta tb ab ha ne weak sub inside sink M e
  have eu (S : Finset (Fin n)) (ns : a ∉ S) : marg M.joint S u = marg M.joint S x :=
    marg_congr _ _ (fun i hi => e i (ne_of_mem_of_not_mem hi ns))
  have nb := disjoint_left.mp ab aa
  rw [bias,bias,isolated_mix (sub_ac hG sub) ts tr M ta tb,isolated_mix (sub_ac hG sub) ts tr M ta tb,eu B nb, mul_div_right_comm, mul_div_right_comm (marg _ A u)] at h
  rw [union_insert,eu _ (disjoint_left.mp d aa),mul_div_right_comm,mul_div_right_comm (marg _ A u)]
  exact congrArg (· * marg M.joint (insert t B) x)
    (mul_right_cancel₀ (positive_margin M B x).ne' h)

private theorem weak_sep (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (weak : Weak G H A B t a)
    (sub : J.Sub G) (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i) (ts : ∀ i, t ∉ J i) (tr : J t = ∅) :
    (a ∈ A → DSep J (insert t B) {a} (A \ {a})) ∧
    (a ∈ B → DSep J (insert t A) {a} (B \ {a})) := by
  refine ⟨flat_block hG ta tb ab ha weak sub inside sink ts tr,?_⟩
  have sw : Weak G H B A t a := by
    intro P c
    have eq : lhsV H B A t P = lhsV H A B t P := by
      unfold lhsV
      rw [union_comm B A]
      exact sum_congr rfl fun z _ => by rw [mix_swap P.M.joint A B]
    rw [eq]
    exact weak P c
  exact flat_block hG tb ta ab.symm ha sw sub inside sink ts tr
end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

/- These are the nodes that can reach Y without using an arrow out of
V. A tip is a variable in V with an arrow into this set. -/
private def canopy (G : Graph (Fin n)) (V : Finset (Fin n)) (y : Fin n) :=
  ancestors (under G V) {y}

private def Tip (G : Graph (Fin n)) (V : Finset (Fin n)) (y i : Fin n) :=
  i ∈ V ∧ ∃ c ∈ canopy G V y, i ∈ G c

private theorem hidden_top (ny : y ∉ V) (hi : i ∈ canopy G V y) : i ∉ V := by
  intro iv
  have p := (mem_ancestors_singleton_iff _ _ _).mp hi
  exact ny ((reach_from_sink (fun _ e => (mem_sdiff.mp e).2 iv) p) ▸ iv)

private theorem cut_anc (G : Graph (Fin n)) (V : Finset (Fin n)) :
    ancestors (under G V) V = ancestors G V := by
  apply Subset.antisymm
  · exact back_prop _ _ _ (fun _ h => seed_mem_ancestors _ _ h)
      (fun _ hi _ h => ancestors_parent_closed _ _ hi ((sub_under _ _) _ h))
  apply back_prop
  · exact fun _ h => seed_mem_ancestors _ _ h
  intro c hc i e
  by_cases h : i ∈ V
  · exact seed_mem_ancestors _ _ h
  exact ancestors_parent_closed _ _ hc (mem_sdiff.mpr ⟨e,h⟩)

/- Two families in the ancestors of V belong to the same component
when they are joined by arrows whose tails are outside V. We express
connectivity by propagation of arbitrary predicates. -/
private def Clan (G : Graph (Fin n)) (V : Finset (Fin n)) (h i : Fin n) :=
  ∀ P : Fin n → Prop, P h →
    (∀ c ∈ ancestors G V, ∀ p ∈ G c, p ∉ V → (P p ↔ P c)) → P i

private theorem clan_self : Clan G V h h := fun _ h _ => h
private theorem clan_edge (hc : j ∈ ancestors G V) (e : i ∈ G j) (ni : i ∉ V) :
    Clan G V h i ↔ Clan G V h j :=
  ⟨fun l P a b => (b _ hc _ e ni).mp (l P a b),fun l P a b => (b _ hc _ e ni).mpr (l P a b)⟩
private theorem clan_sub (hh : h ∈ ancestors G V) (l : Clan G V h i) :
    i ∈ ancestors G V :=
  l _ hh (fun _ hc _ hp _ => iff_of_true (ancestors_parent_closed _ _ hc hp) hc)

private noncomputable def band (G : Graph (Fin n)) (V : Finset (Fin n)) (h : Fin n) : Finset (Fin n) := by
  classical
  exact (univ : Finset (Fin n)).filter (Clan G V h)

private theorem in_band : i ∈ band G V h ↔ Clan G V h i := by
  classical
  simp [band]

private theorem band_child (hh : h ∈ ancestors G V) (hi : i ∈ band G V h)
    (ni : i ∉ V) : ∃ c ∈ band G V h, i ∈ G c := by
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp (clan_sub hh (in_band.mp hi))
  rcases p.cases_head with rfl|⟨c,e,q⟩
  · exact (ni hv).elim
  have hc := (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,q⟩
  exact ⟨c,in_band.mpr ((clan_edge hc e ni).mp (in_band.mp hi)),e⟩

private theorem build_net (G : Graph (Fin n)) (V H : Finset (Fin n)) (t y : Fin n)
    (start : y ∈ H) (out : ∀ i ∈ H, i ∉ V → i ≠ y → ∃ c ∈ H, i ∈ G c)
    (conn : ∀ P : Fin n → Prop, P y →
      (∀ c ∈ H, ∀ i ∈ G c, i ∉ V → i ∈ H → (P i ↔ P c)) → ∀ i ∈ H, P i) :
    ∃ N : Network G V t y, N.H = H := by
  let E := (univ : Finset (Fin n × Fin n)).filter fun e =>
    e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ V ∧ e.1 ∈ G e.2
  refine ⟨⟨H,E,start,fun e he => (mem_filter.mp he).2,?_,?_⟩,rfl⟩
  · intro i hi ni ne
    obtain ⟨c,hc,e⟩ := out i hi ni ne
    exact ⟨c,mem_filter.mpr ⟨mem_univ _,hi,hc,ni,e⟩⟩
  intro S ss sy se
  exact Subset.antisymm ss (fun i hi => conn (· ∈ S) sy
    (fun c hc i e ni hi => se (i,c) (mem_filter.mpr ⟨mem_univ _,hi,hc,ni,e⟩)) i hi)

private theorem top_net (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (E : Finset (Fin n))
    (out : ∀ i ∈ E, i ∉ V → ∃ c ∈ E, i ∈ G c)
    (conn : ∀ P : Fin n → Prop, (∀ i ∈ canopy G V y, P i) →
      (∀ c ∈ E, ∀ i ∈ G c, i ∉ V → i ∈ E → (P i ↔ P c)) → ∀ i ∈ E, P i) :
    ∃ N : Network G V t y, N.H = canopy G V y ∪ E := by
  let L := canopy G V y
  apply build_net
  · exact mem_union_left _ (seed_mem_ancestors _ _ (mem_singleton_self _))
  · intro i hi ni ne
    rcases mem_union.mp hi with hi|hi
    · rcases ((mem_ancestors_singleton_iff _ _ _).mp hi).cases_head with e|⟨c,e,q⟩
      · exact (ne e).elim
      exact ⟨c,mem_union_left _ ((mem_ancestors_singleton_iff _ _ _).mpr q),(mem_sdiff.mp e).1⟩
    obtain ⟨c,hc,e⟩ := out _ hi ni
    exact ⟨c,mem_union_right _ hc,e⟩
  intro P py cl
  have top : ∀ i ∈ L, P i := by
    intro i hi
    have aux (i) (p : Reach (under G V) i y) : P i := by
      induction p using Relation.ReflTransGen.head_induction_on with
      | refl => exact py
      | head e q ih =>
        have hc := (mem_ancestors_singleton_iff _ _ _).mpr q
        exact (cl _ (mem_union_left _ hc) _ (mem_sdiff.mp e).1 (mem_sdiff.mp e).2
          (mem_union_left _ (ancestors_parent_closed _ _ hc e))).mpr ih
    exact aux _ ((mem_ancestors_singleton_iff _ _ _).mp hi)
  exact fun i hi => (mem_union.mp hi).elim (top i) (conn P top
    (fun _ hc _ e ni hi => cl _ (mem_union_right _ hc) _ e ni (mem_union_right _ hi)) i)

private theorem band_net (t : Fin n) (hh : h ∈ ancestors G V) (ht : h ∈ canopy G V y) :
    ∃ N : Network G V t y, N.H = canopy G V y ∪ band G V h := by
  apply top_net _ _ _ _ _ (fun _ => band_child hh)
  intro P top cl i hi
  refine (in_band.mp hi (fun j => Clan G V h j → P j) (fun _ => top h ht) ?_) (in_band.mp hi)
  -- restrict the propagation to this component
  intro c hc p e np
  by_cases b : Clan G V h c
  · have d := cl _ (in_band.mpr b) p e np (in_band.mpr ((clan_edge hc e np).mpr b))
    exact ⟨fun f _ => d.mp (f ((clan_edge hc e np).mpr b)),fun f _ => d.mpr (f b)⟩
  exact iff_of_true (fun k => (b ((clan_edge hc e np).mp k)).elim) (fun k => (b k).elim)

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

private theorem clan_ind (_hh : h ∈ ancestors G V) (P : Fin n → Prop)
    (cl : ∀ c ∈ band G V h, ∀ p ∈ G c, p ∉ V → (P p ↔ P c))
    (hi : i ∈ band G V h) (hj : j ∈ band G V h) : P i ↔ P j := by
  have eq (c) (_hc : i ∈ band G V h) (b : c ∈ band G V h) : P h ↔ P c := by
    refine in_band.mp b (fun k => Clan G V h k → (P h ↔ P k)) (fun _ => Iff.rfl) ?_ (in_band.mp b)
    intro d hd p e np
    have link : Clan G V h p ↔ Clan G V h d := clan_edge hd e np
    exact ⟨fun f l => (f (link.mpr l)).trans (cl _ (in_band.mpr l) _ e np),
      fun f l => (f (link.mp l)).trans (cl _ (in_band.mpr (link.mp l)) _ e np).symm⟩
  exact (eq _ hi hi).symm.trans (eq _ hi hj)

private theorem band_no {X Z : Finset (Fin n)} (hh : h ∈ ancestors G V)
    (ha : a ∈ band G V h) (av : a ∈ V) (az : a ∉ Z) (xz : Disjoint X Z)
    (ax : a ∉ X) (total : {a} ∪ X ∪ Z = V)
    (keep : ∀ c ∈ band G V h, ∀ p ∈ G c, p ≠ a → p ∈ J c)
    (sep : DSep J X {a} Z) : Disjoint (scope G (band G V h)) X := by
  have anc (c) (hc : c ∈ band G V h) : c ∈ ancestors J V := by
    have u := clan_sub hh (in_band.mp hc)
    rw [← cut_anc] at u
    obtain ⟨v,hv,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp u
    have step (k) (p : Reach (under G V) c k) (q : Reach (under G V) k v) :
        k ∈ band G V h ∧ Reach J c k := by
      induction p with
      | refl => exact ⟨hc,.refl⟩
      | @tail i j r e ih =>
        obtain ⟨hi,p⟩ := ih (q.head e)
        obtain ⟨g,n⟩ := mem_sdiff.mp e
        have aj := (mem_ancestors_iff_reaches G V j).mpr ⟨v,hv,reach_mono (sub_under _ _) q⟩
        have b := in_band.mpr ((clan_edge aj g n).mp (in_band.mp hi))
        exact ⟨b,p.tail (keep _ b _ g (ne_of_mem_of_not_mem av n).symm)⟩
    exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,(step v r .refl).2⟩
  obtain ⟨P,pa,px,cl⟩ := moral_region _ sep.symm
  rw [total] at cl
  let Q (c : Fin n) := ∀ k ∈ insert c (J c), k ∉ Z → P k
  have edge (c) (hc : c ∈ band G V h) (p) (hp : p ∈ G c) (nv : p ∉ V) :
      Q p ↔ Q c := by
    have e := keep _ hc _ hp (ne_of_mem_of_not_mem av nv).symm
    have nz : p ∉ Z := fun h => nv (total ▸ mem_union_right _ h)
    exact ⟨fun f k hk nk => cl c (anc _ hc) _ (mem_insert_of_mem e) nz _ hk nk
        (f p (mem_insert_self _ _) nz),
      fun f k hk nk => cl p (ancestors_parent_closed _ _ (anc _ hc) e) _ (mem_insert_self _ _) nz
        _ hk nk (f p (mem_insert_of_mem e) nz)⟩
  have qa : Q a := fun k hk nk => cl _ (anc _ ha) a (mem_insert_self _ _) az _ hk nk
    (pa a (mem_singleton_self _) az)
  refine disjoint_left.mpr ?_
  intro i hi ix
  obtain ⟨c,hc,e⟩ := in_scope.mp hi
  apply px i ix (disjoint_left.mp xz ix)
  apply (clan_ind hh Q edge ha hc).mp qa i _ (disjoint_left.mp xz ix)
  exact mem_insert.mpr ((mem_insert.mp e).imp_right fun g =>
    keep _ hc _ g (ne_of_mem_of_not_mem ix ax))

/- A component touching the outcome region can meet only one
summed set and must avoid the treatment altogether. -/
private theorem band_pure (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (hh : h ∈ ancestors G V) (ht : h ∈ canopy G V y) :
    Disjoint (scope G (band G V h)) (insert t (R 3)) ∨
    Disjoint (scope G (band G V h)) (insert t (R 2)) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨N,en⟩ := band_net t hh ht
  have non : (N.H ∩ V).Nonempty := by
    rw [← cut_anc] at hh
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hh
    have b (i) (r : Reach (under G V) h i) (q : Reach (under G V) i v) : Clan G V h i := by
      induction r with
      | refl => exact clan_self
      | tail _ e ih =>
        exact (clan_edge ((mem_ancestors_iff_reaches _ _ _).mpr
          ⟨v,hv,reach_mono (sub_under _ _) q⟩) (mem_sdiff.mp e).1 (mem_sdiff.mp e).2).mp (ih (q.head e))
    rw [en]
    exact ⟨v,mem_inter.mpr ⟨mem_union_right _ (in_band.mpr (b _ p .refl)),hv⟩⟩
  subst V
  obtain ⟨a,h1,weak⟩ := weak_exists hG hr hv N non
  obtain ⟨ah,av⟩ := mem_inter.mp h1
  have ne : a ≠ t := by rintro rfl; exact weak_t hG ta tb ah weak
  rw [en] at ah
  have ha := (mem_union.mp ah).resolve_left (fun h => hidden_top ny h av)
  let E := band G (insert t (R 2 ∪ R 3)) h
  let J : Graph (Fin n) := fun i => if i ∈ E then G i \ {a} else ∅
  have keep (i) (hi : i ∈ E) (p) (e : p ∈ G i) (n : p ≠ a) : p ∈ J i := by simp [J,hi,e,n]
  have s : J.Sub G := by intro i; unfold J; split; exact sdiff_subset; exact empty_subset _
  have ins : ∀ i j, j ∈ J i → i ∈ N.H := by
    intro i j e; rw [en]; apply mem_union_right; by_contra ni; simp [J,show i ∉ E from ni] at e
  have sink : ∀ i, a ∉ J i := by intro i; unfold J; split <;> simp
  have ah' : a ∈ N.H := by rw [en]; exact ah
  have aa := (mem_insert.mp av).resolve_left ne
  have ft := flat_t hG ta tb ab ah' weak s ins sink aa
  have ds : Disjoint (scope G E) {t} := by
    refine band_no hh ha av (by simp) (by simp [ta,tb]) (by simp [ne]) ?_ keep ft
    ext i
    have : i = a → i ∈ R 2 ∪ R 3 := by rintro rfl; exact aa
    clear * - this t
    simp only [mem_union,mem_singleton,mem_insert,mem_sdiff] at this ⊢
    tauto
  have nt : t ∉ scope G E := disjoint_singleton_right.mp ds
  have ts (i) : t ∉ J i := by
    intro h
    have hi : i ∈ E := by by_contra k; simp [J,k] at h
    exact nt (in_scope.mpr ⟨i,hi,mem_insert_of_mem (s i h)⟩)
  have tr : J t = ∅ := ite_eq_right (fun h => nt (self_scope h))
  have d := weak_sep hG ta tb ab ah' weak s ins sink ts tr
  rcases mem_union.mp ((mem_insert.mp av).resolve_left ne) with aa|bb
  · left
    have dj := disjoint_insert_left.mpr ⟨ta,ab.symm⟩
    refine band_no hh ha av (by simp) (dj.mono_right sdiff_subset) (disjoint_right.mp dj aa)
      ?_ keep (d.1 aa)
    ext i
    have : i = a → i ∈ R 2 := by rintro rfl; exact aa
    simp only [mem_union,mem_singleton,mem_insert,mem_sdiff]; clear * - this t; tauto
  right
  have dj := disjoint_insert_left.mpr ⟨tb,ab⟩
  refine band_no hh ha av (by simp) (dj.mono_right sdiff_subset) (disjoint_right.mp dj bb)
    ?_ keep (d.2 bb)
  ext i
  have : i = a → i ∈ R 3 := by rintro rfl; exact bb
  simp only [mem_union,mem_singleton,mem_insert,mem_sdiff]; clear * - this t; tauto

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
private noncomputable def restricted (P : Vec n m → ℝ) (X : Finset (Fin n)) (x w : Vec n m) :=
  if ∀ i ∈ X, w i = x i then P w else 0

private noncomputable def probAt (P : Vec n m → ℝ) (X : Finset (Fin n)) (x : Vec n m)
    (S : Finset (Fin n)) (w : Vec n m) :=
  marg (restricted P X x) S w / marg P S w

private theorem event_product (M : Model J (fun _ => Fin m)) (x z : Vec n m)
    (X Y S : Finset (Fin n)) (h : X ⊆ S ∨ Y ⊆ S) :
    probAt M.joint (X ∪ Y) x S z =
      probAt M.joint X x S z * probAt M.joint Y x S z := by
  have aux (L D : Finset (Fin n)) (sub : L ⊆ S) :
      probAt M.joint (L ∪ D) x S z = probAt M.joint L x S z * probAt M.joint D x S z := by
    have eq (D : Finset (Fin n)) : probAt M.joint (L ∪ D) x S z =
        if ∀ i ∈ L, z i = x i then probAt M.joint D x S z else 0 := by
      simp only [probAt,marg_eq_agree]
      split
      · next hl =>
          congr 1
          apply sum_congr rfl
          intro w hw
          have e : ∀ i ∈ L, w i = x i := fun i hi => (mem_agree.mp hw i (sub hi)).trans (hl _ hi)
          simp only [restricted,forall_mem_union]; split_ifs <;> tauto
      next hl =>
        apply div_eq_zero_iff.mpr
        left; apply sum_eq_zero; intro w hw
        simp only [restricted,forall_mem_union]
        exact ite_eq_right fun e => hl (fun i hi => (mem_agree.mp hw _ (sub hi)).symm.trans (e.1 _ hi))
    have e := eq ∅
    have z1 : probAt M.joint ∅ x S z = 1 := by
      rw [probAt,show restricted M.joint ∅ x = M.joint by funext w; simp [restricted],div_self (positive_margin M S z).ne']
    rw [union_empty,z1] at e
    rw [eq,e]; split <;> simp
  rcases h with h|h
  · exact aux X Y h
  rw [union_comm,mul_comm]; exact aux Y X h

private theorem event_less (hJ : Acyclic J) (M : Model J (fun _ => Fin m))
    {X S D : Finset (Fin n)} (h : X ⊆ S ∨ (Disjoint X (D ∪ S) ∧ DSep J X D S))
    (x z : Vec n m) :
    probAt M.joint X x (D ∪ S) z = probAt M.joint X x S z := by
  classical
  rcases h with h|⟨dj,ds⟩
  · have aux (T) (sub : X ⊆ T) :
        probAt M.joint X x T z = if ∀ i ∈ X, z i = x i then 1 else 0 := by

      have m : marg (restricted M.joint X x) T z =
          if ∀ i ∈ X, z i = x i then marg M.joint T z else 0 := by
        rw [marg_eq_agree,marg_eq_agree]; split
        · next he => exact sum_congr rfl fun w hw => ite_eq_left fun i hi =>
            (mem_agree.mp hw _ (sub hi)).trans (he i hi)
        next he =>
          apply sum_eq_zero; intro w hw; unfold restricted; apply ite_eq_right; intro g; apply he
          exact fun i hi => (mem_agree.mp hw _ (sub hi)).symm.trans (g _ hi)
      rw [probAt,m]; split <;> simp [(positive_margin M _ _).ne']
    rw [aux _ (h.trans subset_union_right),aux _ h]
  let u (i : Fin n) := if i ∈ X then x i else z i
  have eq (T : Finset (Fin n)) (sub : T ⊆ D ∪ S) :
      probAt M.joint X x T z = cond M.joint X T u := by
    have eu (i) (hi : i ∈ T) : u i = z i := ite_eq_right (disjoint_right.mp dj (sub hi))
    rw [probAt,cond,marg_congr M.joint T eu]
    congr 1
    simp only [marg,sum_filter,restricted,forall_mem_union]
    apply sum_congr rfl; intro w _
    have a : (∀ i ∈ X, w i = u i) ↔ ∀ i ∈ X, w i = x i :=
      forall₂_congr fun i hi => by simp [u,hi]
    have b : (∀ i ∈ T, w i = u i) ↔ ∀ i ∈ T, w i = z i :=
      forall₂_congr fun i hi => by rw [eu _ hi]
    simp only [a,b]; split_ifs <;> tauto
  rw [eq _ Subset.rfl,eq _ subset_union_right,globalMarkov hJ M ds]

private theorem event_both (ac : Acyclic J) (M : Model J (fun _ => Fin m)) (x z : Vec n m)
    (X Y S : Finset (Fin n))
    (h : X ⊆ S ∨ Y ⊆ S ∨ (Disjoint X (Y ∪ S) ∧ Disjoint Y S ∧ DSep J X Y S)) :
    probAt M.joint (X ∪ Y) x S z =
      probAt M.joint X x S z * probAt M.joint Y x S z := by
  rcases h with hx|hy|⟨dx,dy,d⟩
  · exact event_product M x z X Y S (Or.inl hx)
  · exact event_product M x z X Y S (Or.inr hy)
  let u := fun i => if i ∈ Y then x i else z i
  have us (i) (hi : i ∈ S) : u i = z i := ite_eq_right (disjoint_right.mp dy hi)
  have eq (P : Vec n m → ℝ) : marg P (Y ∪ S) u = marg (restricted P Y x) S z := by
    simp only [marg,sum_filter,restricted,forall_mem_union]
    apply sum_congr rfl
    intro w _
    have ey : (∀ i ∈ Y, w i = u i) ↔ ∀ i ∈ Y, w i = x i :=
      forall₂_congr fun i hi => by simp [u,hi]
    have es : (∀ i ∈ S, w i = u i) ↔ ∀ i ∈ S, w i = z i :=
      forall₂_congr fun i hi => by rw [us _ hi]
    simp only [es,ey]; split_ifs <;> tauto
  have q := event_less ac M (Or.inr ⟨dx,d⟩) x u
  have he : probAt M.joint X x S z = probAt M.joint X x (Y ∪ S) u := by
    rw [q,probAt,probAt,marg_congr _ _ us,marg_congr M.joint S us]
  have ep : restricted M.joint (X ∪ Y) x = restricted (restricted M.joint X x) Y x := by
    funext w; simp only [restricted,forall_mem_union]; split_ifs <;> tauto
  rw [he,probAt,probAt,probAt,ep,← eq,← eq,div_mul_div_cancel₀ (positive_margin M _ _).ne']

private theorem restore (ac : Acyclic J) (M : Model J (fun _ => Fin m))
    (x z : Vec n m) (v : Fin m) (ta : t ∉ A)
    (X : Finset (Fin n)) (h : X ⊆ A ∨ (Disjoint X (insert t A) ∧ DSep J X {t} A)) :
    marg M.joint (insert t A) (Function.update z t v) * probAt M.joint X x A z =
      marg (restricted M.joint X x) (insert t A) (Function.update z t v) := by
  let w := Function.update z t v
  have ez (i) (hi : i ∈ A) : w i = z i :=
    Function.update_of_ne (ne_of_mem_of_not_mem hi ta) _ _
  have he : probAt M.joint X x A z = probAt M.joint X x (insert t A) w := by
    rw [← singleton_union,event_less ac M (by rwa [singleton_union]),probAt,probAt,
      marg_congr _ _ ez,marg_congr M.joint A ez]
  rw [he,probAt,mul_div_cancel₀ _ (positive_margin _ _ _).ne']

private theorem row_total (P : Vec n m → ℝ) (X : Finset (Fin n)) (x z : Vec n m)
    (v : Fin m) (ta : t ∉ A) (tx : t ∉ X) :
    (∑ w ∈ off A z, marg (restricted P X x) (insert t A) (Function.update w t v)) =
      marg P (insert t X) (Function.update x t v) := by
  let Q := restricted (restricted P X x) {t} (Function.update x t v)
  have eq (w : Vec n m) :
      marg (restricted P X x) (insert t A) (Function.update w t v) = marg Q A w := by
    simp only [marg,sum_filter,Q,restricted,forall_mem_insert,Function.update_self,mem_singleton,forall_eq]
    apply sum_congr rfl
    intro u _
    have e : (∀ i ∈ A, u i = Function.update w t v i) ↔ ∀ i ∈ A, u i = w i :=
      forall₂_congr fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ta)]
    simp only [e]; split_ifs <;> tauto
  have h := sumMargSet Q (show Disjoint A ∅ by simp) z
  rw [union_empty,marg_empty] at h
  simp only [eq,h]
  simp only [marg,sum_filter,Q,restricted,forall_mem_insert,Function.update_self,mem_singleton,forall_eq]
  apply sum_congr rfl
  intro u _
  have e : (∀ i ∈ X, u i = Function.update x t v i) ↔ ∀ i ∈ X, u i = x i :=
    forall₂_congr fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi tx)]
  simp only [e,ite_and]

/- Testing events in two separate parts of the outcome region reduces
the resampling identity to a mixture on those two events alone. -/
private theorem top_moment (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (sj : J.Sub G)
    (M : Model J (fun _ => Fin m)) (x : Vec n m)
    (X Y : Finset (Fin n)) (cov : X ∪ Y ⊆ scope G (canopy G V y))
    (one : X ⊆ V ∨ Y ⊆ V ∨ (Disjoint X (Y ∪ V) ∧ Disjoint Y V ∧ DSep J X Y V))
    (hx : X ⊆ R 2 ∨ (Disjoint X V ∧ DSep J X (insert t (R 3)) (R 2)))
    (hy : Y ⊆ R 3 ∨ (Disjoint Y V ∧ DSep J Y (insert t (R 2)) (R 3))) :
    marg (M.doJoint {t} x) (X ∪ Y) x =
      mixW M.joint X Y t x := by
  classical
  let H := canopy G V y
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨N,en⟩ := top_net G V t y ∅ (by simp) (by simp)
  rw [union_empty] at en
  have avoid (i) (hi : i ∈ N.H) := hidden_top ny (show i ∈ canopy G V y from en ▸ hi)
  let K (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ X ∪ Y, j ∈ insert i (G i) → w j = x j then 1 else 0
  have loc (i w z) (h : ∀ j ∈ insert i (G i), w j = z j) : K i w = K i z := by
    unfold K; congr 1
    exact propext (forall₂_congr fun j _ => forall_congr' fun e => by rw [h _ e])
  let P : Test G := ⟨m,M.lift sj,x,K,loc,by intro i w; unfold K; split <;> simp⟩
  have pe (f : Vec n m → ℝ) (w : Vec n m) :
      f w * (∏ i ∈ N.H, K i w) = restricted f (X ∪ Y) x w := by
    unfold restricted
    split
    next h => rw [prod_eq_one (fun i _ => show K i w = 1 from ite_eq_left fun j hj _ => h j hj),mul_one]
    next h =>
      obtain ⟨i,hi,ne⟩ : ∃ i ∈ X ∪ Y, w i ≠ x i := by
        by_contra hn; exact h fun i hi => by_contra fun ne => hn ⟨i,hi,ne⟩
      obtain ⟨c,hc,e⟩ := in_scope.mp (cov hi)
      rw [prod_eq_zero (show c ∈ N.H by rw [en]; exact hc)
        (show K c w = 0 from ite_eq_right fun g => ne (g i hi e)),mul_zero]
  have et : t ∉ N.H := fun h => avoid _ h (by simp [ev])
  have test : (∑ z ∈ off (R 2 ∪ R 3) x, mixW M.joint (R 2) (R 3) t z * probAt M.joint (X ∪ Y) x V z) =
      marg (M.doJoint {t} x) (X ∪ Y) x := by
    subst V
    have k := tensor_reduction hG hr hv N
      (fun a ha => (avoid a (mem_inter.mp ha).1 (mem_inter.mp ha).2).elim) P
    rw [ite_eq_right et] at k
    have eq (f : Vec n m → ℝ) : (fun w => f w * ∏ i ∈ N.H, K i w) =
        restricted f (X ∪ Y) x := funext (pe f)
    change (∑ z ∈ off (R 2 ∪ R 3) x, mixW M.joint (R 2) (R 3) t z * (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w)
        (insert t (R 2 ∪ R 3)) z / _)) =
        ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w at k
    rw [eq,eq] at k
    exact k.trans (by rw [marg,sum_filter]; apply sum_congr rfl; intro w _; unfold restricted; split_ifs <;> rfl)
  have ac := sub_ac hG sj

  have u : V = insert t (R 2) ∪ R 3 := by rw [ev,insert_union]
  have v : V = insert t (R 3) ∪ R 2 := by rw [ev,insert_union,union_comm (R 3)]
  have ex (z) : probAt M.joint X x V z = probAt M.joint X x (R 2) z := by
    rw [v]; apply event_less ac _ (D := insert t (R 3))
    rwa [← v]
  have ey (z) : probAt M.joint Y x V z = probAt M.joint Y x (R 3) z := by
    rw [u]; apply event_less ac _ (D := insert t (R 2))
    rwa [← u]
  have tx : t ∉ X := by
    rcases hx with h|⟨d,_⟩
    · exact fun e => ta (h e)
    exact disjoint_right.mp d (by simp [ev])
  have ty' : t ∉ Y := by
    rcases hy with h|⟨d,_⟩
    · exact fun e => tb (h e)
    exact disjoint_right.mp d (by simp [ev])
  have dx : X ⊆ R 2 ∨ (Disjoint X (insert t (R 2)) ∧ DSep J X {t} (R 2)) := by
    refine hx.imp_right fun h => ⟨h.1.mono_right ?_, smaller_sep h.2 (by simp) (by simp [ta])
      (h.1.mono_right ?_)⟩
    · rw [ev]; exact insert_subset_insert t subset_union_left
    rw [ev]; exact subset_union_left.trans (subset_insert _ _)
  have dy : Y ⊆ R 3 ∨ (Disjoint Y (insert t (R 3)) ∧ DSep J Y {t} (R 3)) := by
    refine hy.imp_right fun h => ⟨h.1.mono_right ?_, smaller_sep h.2 (by simp) (by simp [tb])
      (h.1.mono_right ?_)⟩
    · rw [ev]; exact insert_subset_insert t subset_union_right
    rw [ev]; exact subset_union_right.trans (subset_insert _ _)
  let Q := restricted M.joint X x
  let U := restricted M.joint Y x
  have pair (z : Vec n m) (b : Fin m) :
      row M.joint (R 2) (R 3) t (Function.update z t b) * probAt M.joint (X ∪ Y) x V z =
        marg Q (insert t (R 2)) (Function.update z t b) *
        marg U (insert t (R 3)) (Function.update z t b) / marg M.joint {t} (Function.update x t b) := by
    have eq : marg M.joint {t} (Function.update z t b) = marg M.joint {t} (Function.update x t b) :=
      marg_congr _ _ (by simp)
    rw [event_both ac M x z X Y V one,ex,ey,row,eq]
    unfold Q U
    rw [← restore ac M x z b ta X dx,← restore ac M x z b tb Y dy]
    ring
  rw [← test]
  simp only [mixW,sum_mul,pair]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [← sum_div,row,union_comm (R 2) (R 3),splitSum ab.symm]
  congr 1
  have step (z : Vec n m) :
      (∑ w ∈ off (R 2) z, marg Q (insert t (R 2)) (Function.update w t b) *
        marg U (insert t (R 3)) (Function.update w t b)) =
      marg M.joint (insert t X) (Function.update x t b) *
        marg U (insert t (R 3)) (Function.update z t b) := by
    rw [← row_total M.joint X x z b ta tx,sum_mul]
    apply sum_congr rfl
    intro w hw
    congr 1
    apply marg_congr
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · simp
    have n := ne_of_mem_of_not_mem hi tb
    rw [Function.update_of_ne n,Function.update_of_ne n]
    simp only [off,mem_filter] at hw
    exact hw.2 i (disjoint_right.mp ab hi)
  simp only [step,← mul_sum]
  rw [row_total M.joint Y x x b tb ty']
end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
private theorem marg_no_source (hG : Acyclic G) (M : Model G (fun _ => Fin m))
    (h : a ∉ ancestors G A) (x : Vec n m) :
    marg (M.doJoint {a} x) A x = marg M.joint A x := by
  let K (i : Fin n) (z : Vec n m) (v : Fin m) :=
    if i = a then (if v = x a then (1:ℝ) else 0) else M.cpt i z v
  have hK (i : Fin n) (z z' : Vec n m) (h : ∀ j ∈ G i, z j = z' j) :
      K i z = K i z' := by
    funext v
    simp [K, M.local_ i z z' h]
  have hn (i : Fin n) (z : Vec n m) : ∑ v, K i z v = 1 := by
    by_cases hi : i = a <;> simp [K, hi, M.norm]
  have e : M.doJoint {a} x = fun z => ∏ i, K i z (z i) := by
    funext z
    rw [Model.doJoint, ← erase_eq, ← mul_prod_erase _ _ (mem_univ a)]
    have hp : ∏ i ∈ univ.erase a, K i z (z i) = ∏ i ∈ univ.erase a, M.cpt i z (z i) :=
      prod_congr rfl (fun i hi => ite_eq_right (ne_of_mem_erase hi))
    simp only [hp,K,ite_eq_left rfl,mem_singleton,forall_eq]
    split_ifs <;> simp
  have hc : ∀ i ∈ ancestors G A, G i ⊆ ancestors G A :=
    fun _ hi _ hj => ancestors_parent_closed _ _ hi hj
  have sub := seed_mem_ancestors G A
  unfold Model.joint
  rw [e, ancestral hG K hK hn hc _ sub, ancestral hG M.cpt M.local_ M.norm hc _ sub]
  exact sum_congr rfl (fun z _ => prod_congr rfl (fun i hi =>
    ite_eq_right (show i ≠ a from fun e => h (e ▸ hi))))

private theorem action_sink (hJ : Acyclic J) (M : Model J (fun _ => Fin m))
    (sink : ∀ i, t ∉ J i) (nt : t ∉ A) (x : Vec n m) :
    marg (M.doJoint {t} x) A x = marg M.joint A x := by
  apply marg_no_source hJ
  intro h
  obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  exact nt ((reach_from_sink sink p).symm ▸ hj)

private theorem clash (hJ : Acyclic J) (h : ∀ (M : Model J (fun _ => Fin 4)) (x : State n),
    marg M.joint ({i} ∪ {j}) x = marg M.joint {i} x * marg M.joint {j} x)
    (ne : i ≠ j) (p : Reach J a i) (q : Reach J a j) : False := by
  have ds : DSep J {i} {j} ∅ := by
    apply completeSep (by simp [ne]) (by simp) (by simp)
    intro M x
    have norm : marg M.joint ∅ x = 1 := by rw [marg_empty,← M.doJoint_empty x,M.sum_doJoint hJ]
    rw [cond,cond,union_empty,union_empty,norm,div_one,h,mul_div_cancel_right₀ _ (positive_margin _ _ _).ne']
  obtain ⟨P,pi,pj,cl⟩ := moral_region J ds
  let S : Finset (Fin n) := {i} ∪ {j} ∪ ∅
  have aux (v) (hv : v ∈ S) (u) (r : Reach J u v) : P u ↔ P v := by
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head e r ih =>
      have m := (mem_ancestors_iff_reaches _ S _).mpr ⟨v,hv,r⟩
      exact Iff.trans ⟨cl _ m _ (mem_insert_of_mem e) (notMem_empty _)
        _ (mem_insert_self _ _) (notMem_empty _),cl _ m _ (mem_insert_self _ _) (notMem_empty _)
        _ (mem_insert_of_mem e) (notMem_empty _)⟩ ih
  exact pj j (by simp) (by simp) ((aux j (by simp [S]) _ q).mp
    ((aux i (by simp [S]) _ p).mpr (pi i (by simp) (by simp))))

private theorem tip_scope (hi : Tip G V y i) : i ∈ scope G (canopy G V y) := by
  obtain ⟨_,c,hc,e⟩ := hi
  exact in_scope.mpr ⟨_,hc,mem_insert_of_mem e⟩

private theorem mix_empty (M : Model G (fun _ => Fin m)) (ta : t ∉ A) (x : Vec n m) :
    mixW M.joint A ∅ t x = marg M.joint A x := by
  simp only [mixW,row,insert_empty,mul_div_cancel_right₀ _ (positive_margin M _ _).ne']
  exact sum_marg_insert M.joint ta x

private theorem tip_pre (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (bt : Tip G V y i) (bi : i ∈ R 2 ∪ R 3) :
    ¬ Reach G t i := by
  intro p
  let J := bar G {t}
  have s : J.Sub G := by intro j; unfold J bar; split; exact empty_subset _; exact Subset.rfl
  obtain ⟨r,rank⟩ := id hG
  have p' : Reach J t i := by
    clear bt bi
    induction p with
    | refl => exact .refl
    | @tail v w q e ih =>
      have ne : w ≠ t := ne_of_apply_ne r ((reach_rank rank q).trans_lt (rank _ _ e)).ne'
      exact ih.tail (by simpa [J,bar,ne] using e)

  have nt : t ∉ R 2 ∪ R 3 := by simp [(apart hr).2.1,(apart hr).2.2.1]
  apply clash (sub_ac hG s) _ (ne_of_mem_of_not_mem bi nt) p' (Relation.ReflTransGen.refl)
  intro M x
  have norm : marg M.joint ∅ x = 1 := by
    rw [marg_empty,← M.doJoint_empty x,M.sum_doJoint (sub_ac hG s)]
  have obs : marg (M.doJoint {t} x) {i} x = marg M.joint {i} x := by
    rcases mem_union.mp bi with ai|bi
    · have e := top_moment hG hr hv ev s M x {i} ∅ (by simp [tip_scope bt])
        (Or.inr (Or.inl (empty_subset _))) (Or.inl (singleton_subset_iff.mpr ai)) (Or.inl (empty_subset _))
      rw [union_empty,mix_empty M (by simp [ne_of_mem_of_not_mem (mem_union_left (R 3) ai) nt |>.symm])] at e; exact e
    have e := top_moment hG hr hv ev s M x ∅ {i} (by simp [tip_scope bt])
      (Or.inl (empty_subset _)) (Or.inl (empty_subset _)) (Or.inl (singleton_subset_iff.mpr bi))
    rw [empty_union,mix_swap _ {i} ∅,mix_empty M (by simp [ne_of_mem_of_not_mem (mem_union_right (R 2) bi) nt |>.symm])] at e; exact e
  have fac (w : State n) :
      (if ∀ k ∈ ({i} ∪ {t} : Finset _), w k = x k then M.joint w else 0) =
      (if ∀ k ∈ ({i} : Finset _), w k = x k then M.doJoint {t} x w else 0) * M.cpt t x (x t) := by
    have e := M.local_ t w x (by simp [J,bar])
    by_cases h : w t = x t
    · simp only [Model.doJoint,Model.joint,← erase_eq,← mul_prod_erase univ _ (mem_univ t),
        forall_mem_union,mem_singleton,forall_eq,h,e,ite_true,and_true]
      split <;> simp [mul_comm]
    simp [Model.doJoint,h]
  have ft : marg M.joint {t} x = M.cpt t x (x t) := by
    have eq (w : State n) : (if ∀ j ∈ ({t} : Finset _), w j = x j then M.joint w else 0) =
        M.doJoint {t} x w * M.cpt t x (x t) := by
      by_cases e : w t = x t
      · have et := M.local_ t w x (by simp [J,bar])
        simp [Model.doJoint,e,Model.joint,← erase_eq,← mul_prod_erase univ _ (mem_univ t),et,mul_comm]
      simp [Model.doJoint,e]
    rw [marg,sum_filter]
    simp only [mem_singleton,forall_eq] at eq ⊢
    simp only [eq,← sum_mul,M.sum_doJoint (sub_ac hG s),one_mul]
  rw [ft,← obs]
  simp only [marg,sum_filter,sum_mul]
  exact sum_congr rfl fun w _ => fac w

end
section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

private theorem anc_piece (hc : i ∈ ancestors G (insert y V)) :
    i ∈ canopy G V y ∨ i ∈ ancestors G V := by
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  rcases mem_insert.mp hv with rfl|hv
  · rcases reach_under_or_through V p with q|⟨u,hu,q,_⟩
    · exact Or.inl ((mem_ancestors_singleton_iff _ _ _).mpr q)
    exact Or.inr ((mem_ancestors_iff_reaches _ _ _).mpr ⟨u,hu,q⟩)
  exact Or.inr ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,hv,p⟩)

private def Zone (G : Graph (Fin n)) (V : Finset (Fin n)) (y i : Fin n) :=
  i ∈ canopy G V y ∨
    ∃ h ∈ canopy G V y, h ∈ ancestors G V ∧ i ∈ band G V h

private theorem zone_edge (hc : j ∈ ancestors G (insert y V)) (e : i ∈ G j)
    (ni : i ∉ V) : Zone G V y i ↔ Zone G V y j := by
  have top (h : j ∈ canopy G V y) : i ∈ canopy G V y :=
    ancestors_parent_closed _ _ h (mem_sdiff.mpr ⟨e,ni⟩)
  rcases anc_piece hc with h|h
  · exact iff_of_true (Or.inl (top h)) (Or.inl h)
  constructor
  · rintro (hi|⟨v,hv,av,bi⟩)
    · exact Or.inr ⟨i,hi,ancestors_parent_closed _ _ h e,
        in_band.mpr ((clan_edge h e ni).mp clan_self)⟩
    exact Or.inr ⟨v,hv,av,in_band.mpr ((clan_edge h e ni).mp (in_band.mp bi))⟩
  rintro (hj|⟨v,hv,av,bj⟩)
  · exact Or.inl (top hj)
  exact Or.inr ⟨v,hv,av,in_band.mpr ((clan_edge h e ni).mpr (in_band.mp bj))⟩

/- Failure of the outcome removal test places each remaining variable
in a family connected to the outcome. -/
private theorem zone_cover (ny : y ∉ V) (ha : a ∈ V)
    (sep : ¬ DSep G {y} {a} (V \ {a})) :
    ∃ c, Zone G V y c ∧ a ∈ insert c (G c) := by
  by_contra hn
  apply sep
  apply sep_coloring (fun i => Zone G V y i ∧ i ∉ V)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact ⟨Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _)),ny⟩
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact fun h => h.2 ha
  rw [union_assoc,singleton_union a,← erase_eq,insert_erase ha,singleton_union,erase_eq]
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ V \ {a}) :
      (Zone G V y k ∧ k ∉ V) ↔ Zone G V y c := by
    have f (z : Zone G V y c) : k ∉ V := by
      intro kv
      have e : k = a := by_contra fun ne => nk (mem_sdiff.mpr ⟨kv,by simp [ne]⟩)
      exact hn ⟨c,z,e ▸ hk⟩
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun z => ⟨z,f z⟩⟩
    exact ⟨fun z => (zone_edge hc e z.2).mp z.1,fun z => ⟨(zone_edge hc e (f z)).mpr z,f z⟩⟩
  exact (aux _ hi ni).trans (aux _ hj nj).symm

private theorem red_y (hr : Binding R t y) (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3)) (ha : a ∈ V) (ne : a ≠ t) :
    ¬ DSep G {y} {a} (V \ {a}) := by
  have ab := (apart hr).2.2.2.2.2
  subst V
  rcases mem_union.mp ((mem_insert.mp ha).resolve_left ne) with aa|bb
  · have e : insert t (R 2 ∪ R 3) \ {a} = insert t (R 2 \ {a} ∪ R 3) := by
      ext i; simp only [mem_sdiff,mem_insert,mem_singleton,mem_union]
      have := disjoint_left.mp ab aa
      grind
    rw [e]; exact (red.1 a aa).2
  have e : insert t (R 2 ∪ R 3) \ {a} = insert t (R 2 ∪ R 3 \ {a}) := by
    ext i; simp only [mem_sdiff,mem_insert,mem_singleton,mem_union]
    have := disjoint_right.mp ab bb
    grind
  rw [e]; exact (red.2 a bb).2

private theorem sink_block {X : Finset (Fin n)}
    (_hh : h ∈ ancestors G V) (ha : a ∈ band G V h) (av : a ∈ V)
    (sink : ∀ c ∈ ancestors G V, a ∉ G c) (xv : X ⊆ V)
    (dis : Disjoint (scope G (band G V h)) X) :
    DSep G X {a} (V \ (insert a X)) := by
  apply DSep.symm
  apply sep_coloring (fun i => i ∈ band G V h ∧ (i = a ∨ i ∉ V))
  · intro i hi; obtain rfl := mem_singleton.mp hi; exact ⟨ha,Or.inl rfl⟩
  · exact fun i hi p => disjoint_left.mp dis (self_scope p.1) hi
  have e : {a} ∪ X ∪ (V \ insert a X) = V := by
    ext i
    have x : i ∈ X → i ∈ V := fun h => xv h
    have a' : i = a → i ∈ V := by rintro rfl; exact av
    simp only [mem_union,mem_insert,mem_sdiff,mem_singleton]; tauto
  rw [e]
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ V \ insert a X) :
      (k ∈ band G V h ∧ (k = a ∨ k ∉ V)) ↔ c ∈ band G V h := by
    by_cases kv : k ∈ V
    · have vv : k = a ∨ k ∈ X := mem_insert.mp (by_contra fun e => nk (mem_sdiff.mpr ⟨kv,e⟩))
      rcases vv with rfl|x
      · have eq := (mem_insert.mp hk).resolve_right (sink _ hc)
        rw [← eq]; simp
      exact iff_of_false (fun z => disjoint_left.mp dis (self_scope z.1) x)
        (fun z => disjoint_left.mp dis (in_scope.mpr ⟨_,z,hk⟩) x)
    simp only [kv,not_false_eq_true,or_true,and_true,in_band]
    rcases mem_insert.mp hk with rfl|e
    · rfl
    exact clan_edge hc e kv
  exact (aux _ hi ni).trans (aux _ hj nj).symm

private theorem terminal_tip (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3)) (ha : a ∈ V) (ne : a ≠ t)
    (sink : ∀ c ∈ ancestors G V, a ∉ G c) : Tip G V y a := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨c,hc,ac⟩ := zone_cover ny ha (red_y hr red ev ha ne)
  rcases hc with hc|⟨h,ht,hh,bc⟩
  · exact ⟨ha,c,hc,(mem_insert.mp ac).resolve_left (ne_of_mem_of_not_mem ha (hidden_top ny hc))⟩
  have eq := (mem_insert.mp ac).resolve_right (sink c (clan_sub hh (in_band.mp bc)))
  subst c
  have pure := band_pure hG hr hv ev hh ht
  have no (X) (xv : X ⊆ V) (d : Disjoint (scope G (band G V h)) X) :=
    sink_block hh bc ha sink xv d
  exfalso
  have aa := self_scope (G := G) bc
  subst V
  rcases mem_union.mp ((mem_insert.mp ha).resolve_left ne) with h2|h3
  · apply (red.1 a h2).1
    have e : insert t (R 2 ∪ R 3) \ insert a (insert t (R 3)) = R 2 \ {a} := by
      ext i; simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
      have d : i ∈ R 2 → i ∉ R 3 := fun q => disjoint_left.mp ab q
      grind
    rw [← e]
    exact no _ (insert_subset_insert _ subset_union_right)
      (pure.resolve_right (fun d => disjoint_left.mp d aa (mem_insert_of_mem h2)))
  apply (red.2 a h3).1
  have e : insert t (R 2 ∪ R 3) \ insert a (insert t (R 2)) = R 3 \ {a} := by
    ext i; simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
    have d : i ∈ R 2 → i ∉ R 3 := fun q => disjoint_left.mp ab q
    grind
  rw [← e]
  exact no _ (insert_subset_insert _ subset_union_left)
    (pure.resolve_left (fun d => disjoint_left.mp d aa (mem_insert_of_mem h3)))

private def Leads (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (A : Finset (Fin n)) (i : Fin n) :=
  ∃ v ∈ A, Tip G V y v ∧ Reach (under G {t}) i v

private def Other (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (B : Finset (Fin n)) (i : Fin n) :=
  Reach (under G {t}) i t ∨ Leads G V t y B i

/- In a reduced binding, a latest descendant in V is either T or has
an arrow into the ancestors of Y reached without crossing V. -/
private theorem routes (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3)) (hi : i ∈ ancestors G V) :
    Leads G V t y (R 2) i ∨ Other G V t y (R 3) i := by
  classical
  obtain ⟨r,rank⟩ := id hG
  let D := V.filter (Reach G i)
  obtain ⟨k,hk,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  obtain ⟨v,hv',mx⟩ := D.exists_max_image r ⟨k,mem_filter.mpr ⟨hk,q⟩⟩
  obtain ⟨vv,p⟩ := mem_filter.mp hv'
  have sink (c) (hc : c ∈ ancestors G V) (e : v ∈ G c) : False := by
    obtain ⟨j,hj,f⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    exact (not_lt_of_ge (mx _ (mem_filter.mpr ⟨hj,(p.tail e).trans f⟩)))
      ((rank _ _ e).trans_le (reach_rank rank f))
  have tt (p : Reach G i t) : Other G V t y (R 3) i :=
    Or.inl (reach_under_of_rank rank _ p fun u hu => Or.inl (by rw [mem_singleton.mp hu]))
  by_cases ne : v = t
  · exact Or.inr (tt (ne ▸ p))
  have tip := terminal_tip hG hr hv red ev vv ne sink
  rcases reach_under_or_through {t} p with q|⟨u,hu,q,_⟩
  · rw [ev] at vv
    rcases mem_union.mp ((mem_insert.mp vv).resolve_left ne) with va|vb
    · exact Or.inl ⟨v,va,tip,q⟩
    exact Or.inr (Or.inr ⟨v,vb,tip,q⟩)
  exact Or.inr (tt (mem_singleton.mp hu ▸ q))

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
private theorem pre (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) :
    t ∉ ancestors G (R 2 ∪ R 3) := by
  intro h
  obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  have nt : t ∉ R 2 ∪ R 3 := by simp [(apart hr).2.1,(apart hr).2.2.1]
  have f (v) (m : v ∈ R 2 ∪ R 3) (tip : Tip G (insert t (R 2 ∪ R 3)) y v)
      (q : Reach (under G {t}) i v) : False :=
    tip_pre hG hr hv rfl tip m (p.trans (reach_mono (sub_under _ _) q))
  rcases routes hG hr hv red rfl (seed_mem_ancestors _ _ (mem_insert_of_mem hi)) with
      ⟨v,m,tip,q⟩|q|⟨v,m,tip,q⟩
  · exact f v (mem_union_left _ m) tip q
  · obtain ⟨rank,d⟩ := hG
    exact (not_lt_of_ge (reach_rank d (reach_mono (sub_under _ _) q)))
      (reach_rank_strict d p (ne_of_mem_of_not_mem hi nt).symm)
  exact f v (mem_union_right _ m) tip q

private theorem pre_edge (hG : Acyclic G) (pre : t ∉ ancestors G U)
    (hc : i ∈ ancestors G (insert t U)) (e : j ∈ G i) : j ≠ t := by
  rintro rfl
  obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  rcases mem_insert.mp hk with rfl|hk
  · obtain ⟨r,d⟩ := hG
    exact (not_lt_of_ge (reach_rank d p)) (d _ _ e)
  exact pre ((mem_ancestors_iff_reaches _ _ _).mpr ⟨k,hk,p.head e⟩)

private theorem backdoor (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (v : V = insert t (R 2 ∪ R 3)) :
    DSep (under G {t}) {t} {y} (R 2 ∪ R 3) := by
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have ny : y ∉ V := by simp [v,ty.symm,ya,yb]
  have tv : t ∈ V := by simp [v]
  have nt : ¬ Zone G V y t := by
    rintro (ht|⟨h,ht,ah,b⟩)
    · exact hidden_top ny ht tv
    rcases band_pure hG hr hv v ah ht with d|d <;>
      exact disjoint_left.mp d (self_scope b) (mem_insert_self _ _)
  apply DSep.symm
  apply sep_coloring (fun i => Zone G V y i)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))
  · simpa using nt
  intro c hc i hi ni j hj nj
  have e : {y} ∪ {t} ∪ (R 2 ∪ R 3) = insert y V := by rw [union_assoc,singleton_union,singleton_union,v]
  rw [e] at hc
  obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  have gc := (mem_ancestors_iff_reaches _ _ _).mpr ⟨_,hk,reach_mono (sub_under _ _) p⟩
  have aux (i) (hi : i ∈ insert c (under G {t} c)) (ni : i ∉ R 2 ∪ R 3) :
      Zone G V y i ↔ Zone G V y c := by
    rcases mem_insert.mp hi with rfl|g
    · rfl
    exact zone_edge gc (mem_sdiff.mp g).1 (by rw [v]; simp [ni,show i ≠ t by simpa using (mem_sdiff.mp g).2])
  exact (aux _ hi ni).trans (aux _ hj nj).symm

end
section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

private theorem sep_cross (ac : Acyclic J) {Z : Finset (Fin n)}
    (ds : DSep J {i} {j} Z) (M : Binary.Net J) : Binary.cross M.joint Z i j = 0 := by
  have e := globalMarkov ac M ds (fun _ => 0)
  rw [cond,cond,singleton_union,singleton_union,singleton_union,
    div_eq_div_iff (positive_margin M _ _).ne' (positive_margin M _ _).ne'] at e
  exact sub_eq_zero.mpr e

private theorem join_one (ac : Acyclic J) (tj : t ≠ j)
    (p : ∀ M : Binary.Net J, Binary.cross M.joint ∅ i j = 0)
    (q : ∀ M : Binary.Net J, Binary.cross M.joint ∅ i t = 0) :
    DSep J {i} {j} {t} := by
  have d : DSep J {i} {j,t} ∅ := by
    apply Binary.complete ac
    intro k hk l hl M
    obtain rfl := mem_singleton.mp hk
    rcases mem_insert.mp hl with rfl|h
    · exact p M
    obtain rfl := mem_singleton.mp h
    exact q M
  simpa [tj.symm] using sepMove d (mem_insert_self j _)

private theorem balance {a b c d p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (s : p + q = 1) (e : (a+b)*(c+d) = a*c/p + b*d/q) :
    (a - (a+b)*p) * (c - (c+d)*p) = 0 := by
  rw [div_add_div _ _ hp.ne' hq.ne',eq_div_iff (mul_pos hp hq).ne'] at e
  rw [show q = 1-p by linarith only [s]] at e
  linarith only [e]

/- With no arrows out of t, its table may first be set to an independent
coin. For binary t, comparing that case with an arbitrary table gives
a product of two covariances equal to zero. -/
private theorem mix_sink (ac : Acyclic J) (sink : ∀ k, t ∉ J k) (ti : t ≠ i) (tj : t ≠ j)
    (h : ∀ M : Binary.Net J, ∀ x, marg M.joint ({i} ∪ {j}) x = mixW M.joint {i} {j} t x) :
    DSep J {i} {j} {t} := by
  let x : Fin n → Fin 2 := fun _ => 0
  have prod (M : Binary.Net J) :
      marg M.joint ({i} ∪ {j}) x = marg M.joint {i} x * marg M.joint {j} x := by
    let K := bar J {t}
    have sj : K.Sub J := by intro k; unfold K bar; split; exact empty_subset _; exact Subset.rfl
    let N : Binary.Net K := {
      cpt := (Binary.reset M t).cpt
      local_ := by
        intro k z w e
        by_cases kt : k = t
        · simp [Binary.reset,Binary.toss,kt]
        have u := M.local_ k z w (by simpa [K,bar,kt] using e)
        simp [Binary.reset,Binary.toss,kt,u]
      pos := (Binary.reset M t).pos
      norm := (Binary.reset M t).norm
    }
    have same (S : Finset (Fin n)) (st : t ∉ S) :
        marg M.joint S x = marg (N.lift sj).joint S x := by
      apply sameMarginSink ac sink _ _ _ S st x
      intro k kt
      simp [N,Model.lift,Binary.reset,Binary.toss,kt]
    rw [same _ (by simp [ti,tj]),same {i} (by simp [ti]),same {j} (by simp [tj]),h]
    exact isolated_mix (sub_ac ac sj) (fun k e => sink k (sj _ e))
      (by simp [K,bar]) N (by simp [ti]) (by simp [tj]) x
  have p (M : Binary.Net J) : Binary.cross M.joint ∅ i j = 0 := by
    unfold Binary.cross Binary.mass
    rw [normM ac M, mul_one,insert_empty,← singleton_union,prod]
    exact sub_self _
  have fac (M : Binary.Net J) :
      Binary.cross M.joint ∅ i t = 0 ∨ Binary.cross M.joint ∅ j t = 0 := by
    let u := Function.update x t 1
    have e := (prod M).symm.trans (h M x)
    have sm (S : Finset (Fin n)) (st : t ∉ S) :
        marg M.joint (insert t S) x + marg M.joint (insert t S) u = marg M.joint S x := by
      have z := sum_marg_insert M.joint st x
      rw [Fin.sum_univ_two,show Function.update x t 0 = x from Function.update_eq_self _ _] at z
      exact z
    have s := sm ∅ (notMem_empty t)
    rw [insert_empty,normM ac M] at s
    have a := sm {i} (by simp [ti])
    have b := sm {j} (by simp [tj])
    rw [← a,← b,mixW,Fin.sum_univ_two,show Function.update x t 0 = x from Function.update_eq_self _ _,
      row,row] at e
    have z := balance (positive_margin M {t} x) (positive_margin M {t} u) s e
    rw [a,b] at z
    simp only [Binary.cross,Binary.mass,normM ac M,mul_one,insert_empty,
      ← mul_eq_zero]
    rw [pair_comm i t,pair_comm j t]
    exact z
  by_cases hi : ∀ M : Binary.Net J, Binary.cross M.joint ∅ i t = 0
  · exact join_one ac tj p hi
  obtain ⟨M,hm⟩ := not_forall.mp hi
  have hj (N : Binary.Net J) := (Binary.crossOr fac M N).resolve_left hm
  apply DSep.symm
  apply join_one ac ti _ hj
  intro N
  unfold Binary.cross
  rw [insert_comm, mul_comm (Binary.mass _ (insert j ∅))]
  exact p N

/- The boundary on each side consists of tips and those internal
ancestors of the outcome whose component meets that side. -/
private noncomputable def side (G : Graph (Fin n)) (V : Finset (Fin n))
    (y : Fin n) (A : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact univ.filter fun i => (i ∈ A ∧ Tip G V y i) ∨
    (i ∈ canopy G V y ∧ i ∈ ancestors G V ∧ ∃ a ∈ A, a ∈ scope G (band G V i))

private theorem side_iff : i ∈ side G V y A ↔ (i ∈ A ∧ Tip G V y i) ∨
    (i ∈ canopy G V y ∧ i ∈ ancestors G V ∧ ∃ a ∈ A, a ∈ scope G (band G V i)) := by
  classical
  simp only [side,mem_filter,mem_univ,true_and]

private theorem aside {X Z : Finset (Fin n)} (sub : J.Sub G)
    (hn : h ∉ V) (ha : h ∈ ancestors G V)
    (xs : ∀ i ∈ X, i ∉ band G V h)
    (keep : ∀ i ∈ scope G (band G V h), i ∈ V → i ∈ Z)
    (cov : X ∪ Z ⊆ ancestors G V) : DSep J {h} X Z := by
  apply sep_coloring (fun i => i ∈ band G V h ∧ i ∉ V)
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨in_band.mpr clan_self,hn⟩
  · exact fun i hi e => xs _ hi e.1
  rw [union_assoc,singleton_union]
  intro c hc i hi ni j hj nj
  have ca : c ∈ ancestors G V := back_prop J _ (fun k => k ∈ ancestors G V)
    (fun k hk => (mem_insert.mp hk).elim (fun e => e.symm ▸ ha) (fun d => cov d))
    (fun _ m _ e => ancestors_parent_closed _ _ m (sub _ e)) c hc
  have aux (k) (hk : k ∈ insert c (J c)) (nk : k ∉ Z) :
      (k ∈ band G V h ∧ k ∉ V) ↔ c ∈ band G V h := by
    have e : k ∈ insert c (G c) := insert_subset_insert _ (sub _) hk
    have nv (b : c ∈ band G V h) : k ∉ V := fun kv =>
      nk (keep k (in_scope.mpr ⟨c,b,e⟩) kv)
    rcases mem_insert.mp e with rfl|g
    · exact ⟨And.left,fun b => ⟨b,nv b⟩⟩
    simp only [in_band]
    exact ⟨fun f => (clan_edge ca g f.2).mp f.1,
      fun b => ⟨(clan_edge ca g (nv (in_band.mpr b))).mpr b,nv (in_band.mpr b)⟩⟩
  exact (aux _ hi ni).trans (aux _ hj nj).symm

private theorem band_nested (e : j ∈ band G V i) :
    scope G (band G V j) ⊆ scope G (band G V i) := by
  intro a ha
  obtain ⟨c,hc,f⟩ := in_scope.mp ha
  exact in_scope.mpr ⟨c,in_band.mpr (fun P u v =>
    in_band.mp hc P (in_band.mp e P u v) v),f⟩

private theorem side_one (ev : V = insert t (A ∪ B)) (ny : y ∉ V)
    (ta : t ∉ A) (sj : J.Sub G)
    (pure : ∀ h ∈ ancestors G V, h ∈ canopy G V y →
      Disjoint (scope G (band G V h)) (insert t B) ∨
      Disjoint (scope G (band G V h)) (insert t A))
    (hi : i ∈ side G V y A) :
    t ≠ i ∧ i ∈ scope G (canopy G V y) ∧
    (({i} : Finset _) ⊆ A ∨ (Disjoint {i} V ∧ DSep J {i} (insert t B) A)) := by
  rcases side_iff.mp hi with ⟨ai,tip⟩|⟨ic,ia,a,aa,e⟩
  · exact ⟨(ne_of_mem_of_not_mem ai ta).symm,tip_scope tip,Or.inl (singleton_subset_iff.mpr ai)⟩
  have hn := hidden_top ny ic
  have ds := (pure i ia ic).resolve_right fun d =>
    disjoint_left.mp d e (mem_insert_of_mem aa)
  refine ⟨ne_of_mem_of_not_mem (show t ∈ V by simp [ev]) hn,self_scope ic,
    Or.inr ⟨disjoint_singleton_left.mpr hn,aside sj hn ia
      (fun _ h b => disjoint_left.mp ds (self_scope b) h) ?_ ?_⟩⟩
  · intro k hk kv
    rw [ev] at kv
    have no := disjoint_left.mp ds hk
    exact (mem_union.mp ((mem_insert.mp kv).resolve_left (fun e => no (mem_insert.mpr
      (Or.inl e))))).resolve_right (fun e => no (mem_insert_of_mem e))
  rw [insert_union,union_comm B A,← ev]
  exact seed_mem_ancestors _ _

private theorem side_pair (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (ev : V = insert t (R 2 ∪ R 3))
    (hi : i ∈ side G V y (R 2)) (hj : j ∈ side G V y (R 3)) :
    DSep (under G {t}) {i} {j} {t} := by
  let J := under G {t}
  have s := sub_under G {t}
  have sn (k) : t ∉ J k := by simp [J,under]
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  have pure (h) (ha : h ∈ ancestors G V) (hc : h ∈ canopy G V y) := band_pure hG hr hv ev ha hc
  obtain ⟨ti,ci,si⟩ := side_one ev ny ta s pure hi
  obtain ⟨tj,cj,sj⟩ := side_one (show V = insert t (R 3 ∪ R 2) by rw [ev,union_comm])
    ny tb s (fun h ha hc => (pure h ha hc).symm) hj
  have one : ({i} : Finset _) ⊆ V ∨ ({j} : Finset _) ⊆ V ∨
      (Disjoint {i} ({j} ∪ V) ∧ Disjoint {j} V ∧ DSep J {i} {j} V) := by
    rcases side_iff.mp hi with ⟨_,ti⟩|⟨ic,ia,a,aa,e⟩
    · exact Or.inl (singleton_subset_iff.mpr ti.1)
    rcases side_iff.mp hj with ⟨_,tj⟩|⟨jc,ja,b,bb,f⟩
    · exact Or.inr (Or.inl (singleton_subset_iff.mpr tj.1))
    have ds := (pure i ia ic).resolve_right fun d =>
      disjoint_left.mp d e (mem_insert_of_mem aa)
    have ne : j ∉ band G V i := fun u =>
      disjoint_left.mp ds (band_nested u f) (mem_insert_of_mem bb)
    have ij : i ≠ j := by rintro rfl; exact ne (in_band.mpr clan_self)
    have n := hidden_top ny ic
    refine Or.inr (Or.inr ⟨by simp [ij,n],disjoint_singleton_left.mpr (hidden_top ny jc),
      aside s n ia (by simpa using ne) (fun _ _ v => v) ?_⟩)
    exact union_subset (singleton_subset_iff.mpr ja) (seed_mem_ancestors _ _)
  apply mix_sink (sub_ac hG s) sn ti tj
  intro M x
  rw [← top_moment hG hr hv ev s M x {i} {j} (union_subset (singleton_subset_iff.mpr ci) (singleton_subset_iff.mpr cj)) one si sj,
      action_sink (sub_ac hG s) M sn (by simp [ti,tj])]

/- Propagate the separating colors of the boundary back through the
families joined along arrows outside V. -/
private theorem transport (tv : t ∈ V) (ny : y ∉ V) (av : A ⊆ V) (ta : t ∉ A)
    (cover : ∀ a ∈ A, ¬ DSep G {y} {a} (V \ {a}))
    (P : Fin n → Prop) (start : ∀ i ∈ side G V y A, i ∉ ({t} : Finset _) → P i)
    (cl : ∀ c ∈ ancestors G V, ∀ i ∈ insert c (G c), i ∉ ({t} : Finset _) →
      ∀ j ∈ insert c (G c), j ∉ ({t} : Finset _) → P i → P j) :
    ∀ i ∈ A, P i := by
  intro a aa
  have va := av aa
  have at' : a ∉ ({t} : Finset _) := by simp [ne_of_mem_of_not_mem aa ta]
  obtain ⟨c,hc,e⟩ := zone_cover ny va (cover a aa)
  rcases hc with hc|⟨h,ht,ha,b⟩
  · exact start a (side_iff.mpr (Or.inl ⟨aa,va,c,hc,(mem_insert.mp e).resolve_left
      (ne_of_mem_of_not_mem va (hidden_top ny hc))⟩)) at'
  have ph := start h (side_iff.mpr (Or.inr ⟨ht,ha,a,aa,in_scope.mpr ⟨c,b,e⟩⟩))
    (by simp [(ne_of_mem_of_not_mem tv (hidden_top ny ht)).symm])
  let Q (k : Fin n) := ∀ j ∈ insert k (G k), j ∉ ({t} : Finset _) → P j
  have edge (k) (bk : k ∈ band G V h) (p) (g : p ∈ G k) (nv : p ∉ V) :
      Q p ↔ Q k := by
    have ak := clan_sub ha (in_band.mp bk)
    have np : p ∉ ({t} : Finset _) := by simp [(ne_of_mem_of_not_mem tv nv).symm]
    exact ⟨fun q j hj nj => cl _ ak _ (mem_insert_of_mem g) np _ hj nj (q p (mem_insert_self _ _) np),
      fun q j hj nj => cl _ (ancestors_parent_closed _ _ ak g) _ (mem_insert_self _ _) np
        _ hj nj (q p (mem_insert_of_mem g) np)⟩
  have qh : Q h := fun j hj nj => cl _ ha h (mem_insert_self _ _)
    (by simp [(ne_of_mem_of_not_mem tv (hidden_top ny ht)).symm]) j hj nj ph
  exact (clan_ind ha Q edge (in_band.mpr clan_self) b).mp qh a e at'

private theorem blocks_sep (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (ev : V = insert t (R 2 ∪ R 3)) :
    DSep G (R 2) (R 3) {t} := by
  let X := side G V y (R 2)
  let Z := side G V y (R 3)
  have d : DSep G X Z {t} := by
    apply uncutCond (mem_singleton_self t)
    have ac := sub_ac hG (sub_under G {t})
    apply Binary.complete ac
    intro i hi j hj
    exact sep_cross ac (side_pair hG hr hv ev hi hj)
  obtain ⟨P,px,pz,cl⟩ := moral_region _ d
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  have tv : t ∈ V := by simp [ev]
  have va : R 2 ⊆ V := by rw [ev]; exact subset_union_left.trans (subset_insert _ _)
  have vb : R 3 ⊆ V := by rw [ev]; exact subset_union_right.trans (subset_insert _ _)
  have cov : ancestors G V ⊆ ancestors G (X ∪ Z ∪ {t}) := by
    intro i hi
    apply (mem_ancestors_iff_reaches _ _ _).mpr
    rcases routes hG hr hv red ev hi with ⟨v,m,tip,q⟩|q|⟨v,m,tip,q⟩
    · exact ⟨v,mem_union_left _ (mem_union_left _ (side_iff.mpr (Or.inl ⟨m,tip⟩))),
        reach_mono (sub_under _ _) q⟩
    · exact ⟨t,by simp,reach_mono (sub_under _ _) q⟩
    exact ⟨v,mem_union_left _ (mem_union_right _ (side_iff.mpr (Or.inl ⟨m,tip⟩))),
      reach_mono (sub_under _ _) q⟩
  apply sep_coloring P
  · exact transport tv ny va ta (fun _ h => red_y hr red ev (va h) (ne_of_mem_of_not_mem h ta))
      P px (fun c h => cl c (cov h))
  · exact transport tv ny vb tb (fun _ h => red_y hr red ev (vb h) (ne_of_mem_of_not_mem h tb))
      (fun k => ¬ P k) pz (fun c h i hi ni j hj nj => mt (cl c (cov h) j hj nj i hi ni))
  rw [union_comm _ {t},singleton_union,← ev]
  intro c hc i hi ni j hj nj
  exact ⟨cl c (cov hc) i hi ni j hj nj,cl c (cov hc) j hj nj i hi ni⟩

private theorem no_desc (hG : Acyclic G) (np : t ∉ ancestors G U) :
    DSep (bar G {t}) {t} U ∅ := by
  have nt : t ∉ U := fun h => np (seed_mem_ancestors _ _ h)
  apply sep_coloring (· = t) (by simp) (fun _ h => ne_of_mem_of_not_mem h nt)
  rw [union_empty,singleton_union]
  intro c hc i hi _ j hj _
  have s : (bar G {t}).Sub G := by intro k; unfold bar; split; exact empty_subset _; exact Subset.rfl
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  have a := (mem_ancestors_iff_reaches G (insert t U) c).mpr ⟨v,hv,reach_mono s p⟩
  have e (k) (hk : k ∈ insert c (bar G {t} c)) : k = t ↔ c = t := by
    rcases mem_insert.mp hk with rfl|g
    · rfl
    exact iff_of_false (pre_edge hG np a (s _ g)) (by rintro rfl; simp [bar] at g)
  exact (e _ hi).trans (e _ hj).symm

theorem necessary : Formula.SetNecessary F (C.pruned D) := by
  intro n G hG R t y hr hv
  refine reduce_necessary hG ?_ hr hv
  intro Q hq valid red
  simp only [C,Crit.HoldsSets]
  right; right; right
  have bs := blocks_sep hG hq valid red rfl
  have bd := backdoor hG hq valid rfl
  have nd := no_desc hG (pre hG hq valid red)
  simpa [Mut.graphSets,roleUnion,hq.treatment,hq.outcome] using And.intro bs (And.intro bd nd)

end



end Shape36Aux

section AverageTransfer
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- When the outcome conditional is treatment free, averaging Shape39
against the observational treatment marginal gives Shape36 exactly. -/
theorem eval_treatment_average (hG : Acyclic G) (hr : Binding R t y)
    (ht : DSep G (R 1) (R 0) (R 2 ∪ R 3))
    (M : Model G V) (x : ∀ i, V i) :
    (∑ u ∈ off (R 0) x, cond M.joint (R 0) ∅ u *
      (F.bindSets R).eval M.joint u) =
      (Shape36Aux.F.bindSets R).eval M.joint x := by
  have hy (z : ∀ i, V i) := SetTools.markov hG M ht z
  have e := treatment_average_value M
    (hr.disjoint 0 2 (by decide)) (hr.disjoint 0 3 (by decide))
    (hr.disjoint 0 1 (by decide))
    (disjoint_union_right.mpr ⟨hr.disjoint 0 2 (by decide),
      hr.disjoint 0 3 (by decide)⟩) x
  simp only [value, mix] at e
  simpa only [F, Shape36Aux.F, Formula.bindSets, SetFormula.eval_sum,
    SetFormula.eval_mul, SetFormula.eval_prob, biUnion_insert, singleton_biUnion,
    biUnion_empty, hy, off] using e

/-- If T has no causal effect on Y, the treatment average of any
identifying expression still identifies the same effect. -/
theorem valid_marginalized_shape36 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ht : DSep G (R 1) (R 0) (R 2 ∪ R 3))
    (hn : t ∉ ancestors G {y}) :
    SetFormula.ValidAll G (Shape36Aux.F.bindSets R) t y := by
  intro card M x
  rw [← eval_treatment_average hG hr ht M x]
  have eff (w : ∀ i, Fin (card i)) :
      M.effect t y w = marg M.joint {y} w :=
    Shape38Aux.noInfluence hG M hn w w
  simp only [hv card M, eff]
  have hy : Disjoint (R 0) {y} := by
    rw [← hr.outcome]
    exact hr.disjoint 0 1 (by decide)
  calc
    _ = (∑ u ∈ off (R 0) x, cond M.joint (R 0) ∅ u) *
        marg M.joint {y} x := by
      rw [Finset.sum_mul]
      refine sum_congr rfl fun u hu => ?_
      rw [marg_congr M.joint {y} (agree_off hu hy)]
    _ = _ := by rw [normalized M (disjoint_empty_right _) x, one_mul]

/-- A further necessary condition in the associated case, obtained
without any do-calculus hypothesis. The copied Shape36 proof supplies
its complete removal induction. -/
theorem necessary_marginalized_shape36 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ht : DSep G (R 1) (R 0) (R 2 ∪ R 3))
    (hn : t ∉ ancestors G {y}) :
    Crit.Pruned Shape36Aux.C Shape36Aux.D G R :=
  Shape36Aux.necessary n G hG R t y hr
    (valid_marginalized_shape36 hG hr hv ht hn)
end AverageTransfer

section BinaryResidual
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem mix_binary (hG : Acyclic G) (M : Model G (fun _ => Fin 2))
    {A B : Finset (Fin n)} (ta : t ∉ A) (tb : t ∉ B) (x : Fin n → Fin 2) :
    (1 - marg M.joint {t} x) * mix M {t} A B x =
      (cond M.joint {t} A x - marg M.joint {t} x) * cond M.joint B {t} x +
        (1 - cond M.joint {t} A x) * marg M.joint B x := by
  have e := sum_off_insert (V := fun _ : Fin n => Fin 2)
    (notMem_empty t) x
    (fun z => cond M.joint B {t} z * cond M.joint {t} A z)
  simp only [off_empty, sum_singleton, insert_empty_eq] at e
  simpa only [mix, e] using Shape38Aux.blendBit hG M ta tb x

/-- A binary decomposition that retains the full dependence of the
outcome on both sets. No observational independence is required. -/
theorem eval_binary_decomposition (hG : Acyclic G) (hr : Binding R t y)
    (M : Model G (fun _ => Fin 2)) (x : Fin n → Fin 2) :
    (1 - marg M.joint {t} x) * (F.bindSets R).eval M.joint x =
      ∑ z ∈ off (R 2 ∪ R 3) x,
        cond M.joint (R 2) {t} z *
          (cond M.joint {y} ({t} ∪ (R 2 ∪ R 3)) z *
            ((cond M.joint {t} (R 2) z - marg M.joint {t} x) *
              cond M.joint (R 3) {t} z +
              (1 - cond M.joint {t} (R 2) z) * marg M.joint (R 3) z)) := by
  obtain ⟨_,ta,tb,_,_,_⟩ := Shape38Aux.apart hr
  rw [eval_shaped]
  simp only [shaped, ite_true, value, hr.treatment, hr.outcome]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have fixed : marg M.joint {t} z = marg M.joint {t} x :=
    marg_congr M.joint {t} (agree_off hz
      (disjoint_singleton_right.mpr (by simp [ta,tb])))
  have e := mix_binary hG M ta tb z
  rw [fixed] at e
  rw [show R 3 ∪ (R 2 ∪ {t}) = {t} ∪ (R 2 ∪ R 3) by ac_rfl]
  calc
    _ = cond M.joint (R 2) {t} z *
        (cond M.joint {y} ({t} ∪ (R 2 ∪ R 3)) z *
          ((1 - marg M.joint {t} x) * mix M {t} (R 2) (R 3) z)) := by ring
    _ = _ := by rw [e]

/-- The residual identity forced by validity, before reducing either
summed set or suppressing either outcome input. -/
theorem valid_binary_residual (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun _ => Fin 2)) (x : Fin n → Fin 2) :
    (1 - marg M.joint {t} x) * M.effect t y x =
      ∑ z ∈ off (R 2 ∪ R 3) x,
        cond M.joint (R 2) {t} z *
          (cond M.joint {y} ({t} ∪ (R 2 ∪ R 3)) z *
            ((cond M.joint {t} (R 2) z - marg M.joint {t} x) *
              cond M.joint (R 3) {t} z +
              (1 - cond M.joint {t} (R 2) z) * marg M.joint (R 3) z)) := by
  rw [← hv (fun _ => 2) M x]
  exact eval_binary_decomposition hG hr M x
end BinaryResidual

section CompactRemovals
variable {n : ℕ} {G : Graph (Fin n)}

/-- The extra clauses in the displayed A rule are redundant by
weak union and decomposition of d-separation. -/
theorem dropA_compact (Q : Fin 5 → Finset (Fin n)) :
    (D 0).HoldsSets G Q ↔
      DSep G (Q 0) (Q 4) (Q 2) ∧
        (DSep G (Q 3) (Q 4) (Q 0 ∪ Q 2) ∨
          DSep G (Q 1) (Q 4) (Q 0 ∪ (Q 2 ∪ Q 3))) := by
  simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
    roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
    biUnion_empty, union_empty, bar_empty, under_empty]
  constructor
  · rintro (⟨hb,ht⟩ | ⟨hb,htyb⟩ | ⟨ht,htb⟩ | ⟨ht,hy⟩)
    · exact ⟨ht, Or.inl hb⟩
    · exact ⟨sep_left htyb subset_union_left, Or.inl hb⟩
    · refine ⟨ht, Or.inl ?_⟩
      exact sep_move htb
    · exact ⟨ht, Or.inr hy⟩
  · rintro ⟨ht,hb | hy⟩
    · exact Or.inl ⟨hb,ht⟩
    · exact Or.inr (Or.inr (Or.inr ⟨ht,hy⟩))

/-- The separate T clause in the displayed B rule follows from the
T,A clause by decomposition. -/
theorem dropB_compact (Q : Fin 5 → Finset (Fin n)) :
    (D 1).HoldsSets G Q ↔
      DSep G (Q 1) (Q 4) (Q 0 ∪ (Q 2 ∪ Q 3)) ∨
        DSep G (Q 0 ∪ Q 2) (Q 4) (Q 3) := by
  simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero,
    Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty]
  exact ⟨fun h => h.elim Or.inl (fun h => Or.inr h.2),
    fun h => h.elim Or.inl (fun h => Or.inr ⟨sep_left h subset_union_left,h⟩)⟩

/-- Every surviving B variable has both an outcome connection given
the other inputs and a T,A connection given the rest of B. -/
theorem reduced_B_obstructions {R : Fin 4 → Finset (Fin n)}
    (red : Reduced G R) (v : Fin n) (hv : v ∈ R 3) :
    (¬ DSep G (R 1) {v} (R 0 ∪ (R 2 ∪ (R 3 \ {v})))) ∧
      ¬ DSep G (R 0 ∪ R 2) {v} (R 3 \ {v}) := by
  have h := red 1 v hv
  rw [dropB_compact] at h
  simpa [isolateRole, remove, snoc4_values, not_or] using h

/-- A surviving A variable is either associated with T given the rest
of A, or is connected to both the other summed block and the outcome
under the relevant conditionings. -/
theorem reduced_A_obstructions {R : Fin 4 → Finset (Fin n)}
    (red : Reduced G R) (v : Fin n) (hv : v ∈ R 2) :
    (¬ DSep G (R 0) {v} (R 2 \ {v})) ∨
      ((¬ DSep G (R 3) {v} (R 0 ∪ (R 2 \ {v}))) ∧
        ¬ DSep G (R 1) {v} (R 0 ∪ ((R 2 \ {v}) ∪ R 3))) := by
  classical
  have h := red 0 v hv
  rw [dropA_compact] at h
  simp only [isolateRole, remove, snoc4_values, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    ] at h
  by_cases ht : DSep G (R 0) {v} (R 2 \ {v})
  · exact Or.inr (not_or.mp (fun hh => h ⟨ht,hh⟩))
  exact Or.inl ht
end CompactRemovals

section SubgraphConstraints
variable {n : ℕ} {G J : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- The averaged necessary condition is available on every subgraph,
not only on the graph where validity was originally assumed. -/
theorem necessary_marginalized_subgraph (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hs : J.Sub G)
    (ht : DSep J (R 1) (R 0) (R 2 ∪ R 3))
    (hn : t ∉ ancestors J {y}) :
    Crit.Pruned Shape36Aux.C Shape36Aux.D J R :=
  necessary_marginalized_shape36 (SetTools.acyclic_subgraph hG hs) hr
    (fun card => SetFormula.Valid.anti hs (hv card)) ht hn

/-- On the outgoing-treatment cut, the no-effect hypothesis is automatic. -/
theorem necessary_marginalized_under (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ht : DSep (under G {t}) (R 1) (R 0) (R 2 ∪ R 3)) :
    Crit.Pruned Shape36Aux.C Shape36Aux.D (under G {t}) R := by
  have hs : (under G {t}).Sub G := fun _ _ h => (mem_sdiff.mp h).1
  apply necessary_marginalized_subgraph hG hr hv hs ht
  intro h
  obtain ⟨v,hv,p⟩ := SetTools.anc_iff_reaches.mp h
  obtain rfl := mem_singleton.mp hv
  have he := SetTools.no_out_reaches (K := under G {t}) (t := t)
    (fun i => by simp [under]) p
  exact (Shape38Aux.apart hr).1 he.symm
end SubgraphConstraints

section MarginalMixtureRigidity
open SetTools SetTools.Binary SetTools.Lines
variable {n : ℕ} {G : Graph (Fin n)} {t : Fin n} {A B : Finset (Fin n)}

/-- The difference between the nested mixture and the B marginal
factors into a treatment-posterior difference and a B difference. -/
theorem mixture_marginal_residual (hG : Acyclic G) (M : Net G)
    (ta : t ∉ A) (tb : t ∉ B) (x : Fin n → Fin 2) :
    (1 - marg M.joint {t} x) *
      ((∑ v, cond M.joint B {t} (Function.update x t v) *
        cond M.joint {t} A (Function.update x t v)) - marg M.joint B x) =
      (cond M.joint {t} A x - marg M.joint {t} x) *
        (cond M.joint B {t} x - marg M.joint B x) := by
  have e := Shape38Aux.blendBit hG M ta tb x
  nlinarith only [e]

private theorem posterior_zero_extends (hG : Acyclic G) (M : Net G)
    (ta : t ∉ A)
    (h : ∀ x : Fin n → Fin 2, x t = 0 →
      cond M.joint {t} A x = marg M.joint {t} x) (x : Fin n → Fin 2) :
    cond M.joint {t} A x = marg M.joint {t} x := by
  by_cases hx : x t = 0
  · exact h x hx
  have h1 : x t = 1 := by omega
  have c := sum_cond_one M.joint ta x (joint_pos M A x)
  have p := sum_marg_insert M.joint (notMem_empty t) x
  have pnorm : marg M.joint ∅ x = 1 := by
    rw [marg_empty, ← M.doJoint_empty x, M.sum_doJoint hG]
  rw [Fin.sum_univ_two] at c p
  simp only [insert_empty_eq, pnorm] at p
  have upd : Function.update x t 1 = x := by
    rw [← h1, Function.update_eq_self]
  rw [upd] at c p
  have he := h (Function.update x t 0) (by simp)
  linarith

/-- The binary completeness theorem also applies when the independence
is supplied as equality of an entire treatment-posterior table. -/
private theorem sep_of_posterior_flat (hG : Acyclic G) (ta : t ∉ A)
    (h : ∀ (M : Net G) (x : Fin n → Fin 2),
      cond M.joint {t} A x = marg M.joint {t} x) : DSep G {t} A ∅ := by
  apply Binary.complete hG
  intro i hi a ha M
  have it : i = t := mem_singleton.mp hi
  subst i
  let x : Fin n → Fin 2 := fun _ => 0
  have hs : Disjoint (A \ {a}) {a} := disjoint_sdiff_self_left
  have ht : Disjoint (A \ {a}) {t} :=
    disjoint_singleton_right.mpr (fun hh => ta (mem_sdiff.mp hh).1)
  have e := total_set M.joint ht hs x (fun w _ =>
    show 0 < marg M.joint ((A \ {a}) ∪ {a}) w from joint_pos M _ _)
  have ea : (A \ {a}) ∪ {a} = A := sdiff_union_of_subset (singleton_subset_iff.mpr ha)
  rw [ea] at e
  simp only [h M] at e
  have fixed (w : Fin n → Fin 2) (hw : w ∈ off (A \ {a}) x) :
      marg M.joint {t} w = marg M.joint {t} x :=
    marg_congr M.joint {t} (agree_off hw ht)
  have e' : cond M.joint {t} {a} x = marg M.joint {t} x := by
    rw [← e]
    calc
      _ = (∑ w ∈ off (A \ {a}) x, cond M.joint (A \ {a}) {a} w) *
          marg M.joint {t} x := by
        rw [Finset.sum_mul]
        exact sum_congr rfl fun w hw => by rw [fixed w hw]
      _ = _ := by rw [normalized M hs, one_mul]
  have mt : marg M.joint ∅ x = 1 := by
    rw [marg_empty, ← M.doJoint_empty x, M.sum_doJoint hG]
  have ec := (div_eq_iff (massPos M {a} x)).mp e'
  simpa [Binary.cross, Binary.mass, x, mt, cond, singleton_union, mul_comm]
    using sub_eq_zero.mpr ec

private theorem posterior_nonflat_generic (x : Fin n → Fin 2) :
    Generic G (fun M => cond M.joint {t} A x ≠ marg M.joint {t} x) := by
  apply genLaw _ (fun P => marg P ({t} ∪ A) x - marg P {t} x * marg P A x)
  · intro M
    rw [ne_eq, cond, div_eq_iff (massPos M A x), ← sub_eq_zero, ne_eq]
  · intro M N
    exact (margPoly M N _ _).sub ((margPoly M N _ _).mul (margPoly M N _ _))

private theorem block_nonflat_generic (x : Fin n → Fin 2) :
    Generic G (fun M => cond M.joint B {t} x ≠ marg M.joint B x) := by
  apply genLaw _ (fun P => marg P (B ∪ {t}) x - marg P B x * marg P {t} x)
  · intro M
    rw [ne_eq, cond, div_eq_iff (massPos M {t} x), ← sub_eq_zero, ne_eq]
  · intro M N
    exact (margPoly M N _ _).sub ((margPoly M N _ _).mul (margPoly M N _ _))

end MarginalMixtureRigidity

section MarginalMixtureConsequence
open SetTools SetTools.Binary SetTools.Lines
variable {n : ℕ} {G : Graph (Fin n)} {t : Fin n} {A B : Finset (Fin n)}

/-- Pointwise collapse of the inner mixture on every binary model
forces one of the two whole blocks to be independent of treatment. -/
theorem mixture_marginal_forces_separation (hG : Acyclic G)
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hm : ∀ (M : Net G) (x : Fin n → Fin 2),
      (∑ v, cond M.joint B {t} (Function.update x t v) *
        cond M.joint {t} A (Function.update x t v)) = marg M.joint B x) :
    DSep G {t} A ∅ ∨ DSep G {t} B ∅ := by
  classical
  by_contra! hn
  have wa : ∃ (M : Net G) (x : Fin n → Fin 2), x t = 0 ∧
      cond M.joint {t} A x ≠ marg M.joint {t} x := by
    by_contra! h
    exact hn.1 (sep_of_posterior_flat hG ta (fun M =>
      posterior_zero_extends hG M ta (h M)))
  have wb : ∃ (M : Net G) (x : Fin n → Fin 2), x t = 0 ∧
      cond M.joint B {t} x ≠ marg M.joint B x := by
    by_contra! h
    apply hn.2
    apply sep_of_posterior_flat hG tb
    intro M
    apply posterior_zero_extends hG M tb
    intro x hx
    have e := (div_eq_iff (massPos M {t} x)).mp (h M x hx)
    apply (div_eq_iff (massPos M B x)).mpr
    simpa [cond, union_comm, mul_comm] using e
  obtain ⟨M,x,hx,ex⟩ := wa
  obtain ⟨N,z,hz,ez⟩ := wb
  obtain ⟨L,hl,kl⟩ := meet (posterior_nonflat_generic (G := G) (t := t) (A := A) x)
    (block_nonflat_generic (G := G) (t := t) (B := B) z) ⟨M,ex⟩ ⟨N,ez⟩
  let w : Fin n → Fin 2 := fun i => if i ∈ B then z i else x i
  have wx (i : Fin n) (hi : i ∈ {t} ∪ A) : w i = x i := by
    have nb : i ∉ B := by
      rcases mem_union.mp hi with hi | hi
      · simpa [mem_singleton.mp hi] using tb
      · exact disjoint_left.mp ab hi
    simp [w, nb]
  have wz (i : Fin n) (hi : i ∈ B ∪ {t}) : w i = z i := by
    by_cases ib : i ∈ B
    · simp [w, ib]
    have it : i = t := mem_singleton.mp ((mem_union.mp hi).resolve_left ib)
    subst i
    simpa [w, tb] using hx.trans hz.symm
  have pw : cond L.joint {t} A w = cond L.joint {t} A x :=
    cond_congr L.joint {t} A wx
  have mtw : marg L.joint {t} w = marg L.joint {t} x :=
    marg_congr L.joint {t} (fun i hi => wx i (mem_union_left _ hi))
  have bw : cond L.joint B {t} w = cond L.joint B {t} z :=
    cond_congr L.joint B {t} wz
  have mbw : marg L.joint B w = marg L.joint B z :=
    marg_congr L.joint B (fun i hi => wz i (mem_union_left _ hi))
  have e := mixture_marginal_residual hG L ta tb w
  rw [hm L w, sub_self, mul_zero, pw, mtw, bw, mbw] at e
  exact (mul_ne_zero (sub_ne_zero.mpr hl) (sub_ne_zero.mpr kl)) e.symm

end MarginalMixtureConsequence

section MixtureNecessityTransfer
open SetTools SetTools.Binary
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- A pointwise marginal mixture cannot belong to the outstanding case:
it is covered by the first step or the independent-B argument. -/
theorem necessary_when_mixture_marginal (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hm : ∀ (M : Net G) (x : Fin n → Fin 2),
      (∑ v, cond M.joint (R 3) {t} (Function.update x t v) *
        cond M.joint {t} (R 2) (Function.update x t v)) = marg M.joint (R 3) x) :
    H n G R := by
  have ta : t ∉ R 2 := by
    simpa [hr.treatment] using hr.disjoint 0 2 (by decide)
  have tb : t ∉ R 3 := by
    simpa [hr.treatment] using hr.disjoint 0 3 (by decide)
  rcases mixture_marginal_forces_separation hG ta tb
    (hr.disjoint 2 3 (by decide)) hm with ha | hb
  · apply necessary_when_W1 hG hr hv
    simpa [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment] using ha
  · apply necessary_when_B_independent hG hr hv
    simpa [hr.treatment] using hb

/-- Both graphical associations have a simultaneous binary witness:
the inner mixture differs from the B marginal at some cell. -/
theorem associated_blocks_mixture_witness (hG : Acyclic G)
    (hr : Binding R t y) (ha : ¬ DSep G (R 0) (R 2) ∅)
    (hb : ¬ DSep G (R 0) (R 3) ∅) :
    ∃ (M : Net G) (x : Fin n → Fin 2),
      (∑ v, cond M.joint (R 3) {t} (Function.update x t v) *
        cond M.joint {t} (R 2) (Function.update x t v)) ≠ marg M.joint (R 3) x := by
  classical
  by_contra! hm
  have ta : t ∉ R 2 := by
    simpa [hr.treatment] using hr.disjoint 0 2 (by decide)
  have tb : t ∉ R 3 := by
    simpa [hr.treatment] using hr.disjoint 0 3 (by decide)
  rcases mixture_marginal_forces_separation hG ta tb
    (hr.disjoint 2 3 (by decide)) hm with h | h
  · exact ha (by simpa [hr.treatment] using h)
  · exact hb (by simpa [hr.treatment] using h)

end MixtureNecessityTransfer

section FactorizedFormulaResidual
open SetTools.Binary
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- The full formula differs from Shape12 by an explicit product of
the two treatment associations. Both outcome inputs are retained. -/
theorem eval_shape12_residual (hG : Acyclic G) (hr : Binding R t y)
    (M : Net G) (x : Fin n → Fin 2) :
    (1 - marg M.joint {t} x) *
      ((F.bindSets R).eval M.joint x - (Shape12Aux.F.bindSets R).eval M.joint x) =
      ∑ z ∈ off (R 2 ∪ R 3) x,
        cond M.joint (R 2) {t} z * cond M.joint {y} ({t} ∪ (R 2 ∪ R 3)) z *
          (cond M.joint {t} (R 2) z - marg M.joint {t} z) *
          (cond M.joint (R 3) {t} z - marg M.joint (R 3) z) := by
  have base : (Shape12Aux.F.bindSets R).eval M.joint x =
      ∑ z ∈ off (R 2 ∪ R 3) x,
        cond M.joint (R 2) {t} z * marg M.joint (R 3) z *
          cond M.joint {y} ({t} ∪ (R 2 ∪ R 3)) z := by
    have hb (z : Fin n → Fin 2) : cond M.joint (R 3) ∅ z = marg M.joint (R 3) z := by
      rw [cond, union_empty, marg_empty, ← M.doJoint_empty z, M.sum_doJoint hG, div_one]
    simp only [Shape12Aux.F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
      SetFormula.eval_prob, biUnion_insert, singleton_biUnion, biUnion_empty,
      hr.treatment, hr.outcome, hb]
    apply sum_congr rfl
    intro z _
    ring
  rw [mul_sub, eval_binary_decomposition hG hr M x, base, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro z hz
  have ht : Disjoint (R 2 ∪ R 3) {t} := by
    rw [← hr.treatment]
    exact disjoint_union_left.mpr ⟨hr.disjoint 2 0 (by decide),
      hr.disjoint 3 0 (by decide)⟩
  have ep : marg M.joint {t} z = marg M.joint {t} x :=
    marg_congr M.joint {t} (agree_off hz ht)
  rw [← ep]
  ring

/-- If the usual Shape12 adjustment is also valid, the factorized
residual has zero average on every binary model. -/
theorem valid_shape12_orthogonality (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (h12 : SetFormula.ValidAll G (Shape12Aux.F.bindSets R) t y)
    (M : Net G) (x : Fin n → Fin 2) :
    (∑ z ∈ off (R 2 ∪ R 3) x,
      cond M.joint (R 2) {t} z * cond M.joint {y} ({t} ∪ (R 2 ∪ R 3)) z *
        (cond M.joint {t} (R 2) z - marg M.joint {t} z) *
        (cond M.joint (R 3) {t} z - marg M.joint (R 3) z)) = 0 := by
  rw [← eval_shape12_residual hG hr M x, hv (fun _ => 2) M x,
    h12 (fun _ => 2) M x, sub_self, mul_zero]

end FactorizedFormulaResidual

section ObservationalMixtureRigidity
open SetTools SetTools.Binary
variable {n : ℕ} {G : Graph (Fin n)} {t : Fin n} {A B : Finset (Fin n)}

/-- Strict positivity prevents a posterior treatment mixture from
reproducing the treatment-specific B law unless T and B are separated. -/
theorem mixture_observational_forces_separation (hG : Acyclic G)
    (ta : t ∉ A) (tb : t ∉ B)
    (hm : ∀ (M : Net G) (x : Fin n → Fin 2),
      (∑ v, cond M.joint B {t} (Function.update x t v) *
        cond M.joint {t} A (Function.update x t v)) = cond M.joint B {t} x) :
    DSep G {t} B ∅ := by
  apply sep_of_posterior_flat hG tb
  intro M
  apply posterior_zero_extends hG M tb
  intro x hx
  have upd : Function.update x t 0 = x := by
    rw [← hx, Function.update_eq_self]
  have norm := sum_cond_one M.joint ta x (joint_pos M A x)
  rw [Fin.sum_univ_two, upd] at norm
  have other : 0 < cond M.joint {t} A (Function.update x t 1) :=
    div_pos (joint_pos M _ _) (joint_pos M _ _)
  have positive : 0 < 1 - cond M.joint {t} A x := by linarith only [norm, other]
  have e := Shape38Aux.blendBit hG M ta tb x
  rw [hm M x] at e
  have prod : (1 - cond M.joint {t} A x) *
      (cond M.joint B {t} x - marg M.joint B x) = 0 := by
    nlinarith only [e]
  have flat := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left positive.ne')
  have ec := (div_eq_iff (massPos M {t} x)).mp flat
  apply (div_eq_iff (massPos M B x)).mpr
  simpa [cond, union_comm, mul_comm] using ec

variable {R : Fin 4 → Finset (Fin n)} {y : Fin n}

/-- The corresponding pointwise observational-kernel case is covered
by the already established independent-B necessity theorem. -/
theorem necessary_when_mixture_observational (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hm : ∀ (M : Net G) (x : Fin n → Fin 2),
      (∑ v, cond M.joint (R 3) {t} (Function.update x t v) *
        cond M.joint {t} (R 2) (Function.update x t v)) = cond M.joint (R 3) {t} x) :
    H n G R := by
  have ta : t ∉ R 2 := by
    simpa [hr.treatment] using hr.disjoint 0 2 (by decide)
  have tb : t ∉ R 3 := by
    simpa [hr.treatment] using hr.disjoint 0 3 (by decide)
  apply necessary_when_B_independent hG hr hv
  simpa [hr.treatment] using mixture_observational_forces_separation hG ta tb hm

end ObservationalMixtureRigidity

section SimultaneousBinaryObstructions
open SetTools SetTools.Binary
variable {n : ℕ} {G : Graph (Fin n)} {t : Fin n} {A B : Finset (Fin n)}

private theorem binary_posterior_lt_one (M : Net G) (ta : t ∉ A)
    (x : Fin n → Fin 2) : cond M.joint {t} A x < 1 := by
  have e := sum_cond_one M.joint ta x (joint_pos M A x)
  rw [Fin.sum_univ_two] at e
  rcases (show x t = 0 ∨ x t = 1 by omega) with h | h
  · have he : Function.update x t 0 = x := by rw [← h, Function.update_eq_self]
    rw [he] at e
    have hp : 0 < cond M.joint {t} A (Function.update x t 1) :=
      div_pos (joint_pos M _ _) (joint_pos M _ _)
    linarith only [e,hp]
  · have he : Function.update x t 1 = x := by rw [← h, Function.update_eq_self]
    rw [he] at e
    have hp : 0 < cond M.joint {t} A (Function.update x t 0) :=
      div_pos (joint_pos M _ _) (joint_pos M _ _)
    linarith only [e,hp]

/-- In the doubly associated case, one binary model witnesses both
posterior nonflatness and a treatment-specific B law, at the same cell.
Its inner mixture matches neither the B marginal nor the B conditional. -/
theorem associated_blocks_simultaneous_witness (hG : Acyclic G)
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (ha : ¬ DSep G {t} A ∅) (hb : ¬ DSep G {t} B ∅) :
    ∃ (M : Net G) (x : Fin n → Fin 2),
      cond M.joint {t} A x ≠ marg M.joint {t} x ∧
      cond M.joint B {t} x ≠ marg M.joint B x ∧
      (∑ v, cond M.joint B {t} (Function.update x t v) *
        cond M.joint {t} A (Function.update x t v)) ≠ marg M.joint B x ∧
      (∑ v, cond M.joint B {t} (Function.update x t v) *
        cond M.joint {t} A (Function.update x t v)) ≠ cond M.joint B {t} x := by
  classical
  have witness : ∃ (M : Net G) (x : Fin n → Fin 2),
      (∑ v, cond M.joint B {t} (Function.update x t v) *
        cond M.joint {t} A (Function.update x t v)) ≠ marg M.joint B x := by
    by_contra! h
    exact (mixture_marginal_forces_separation hG ta tb ab h).elim ha hb
  obtain ⟨M,x,hx⟩ := witness
  have mt : marg M.joint {t} x < 1 := by
    have e := binary_posterior_lt_one M (notMem_empty t) x
    have norm : cond M.joint {t} ∅ x = marg M.joint {t} x := by
      rw [cond, union_empty, marg_empty, ← M.doJoint_empty x,
        M.sum_doJoint hG, div_one]
    rwa [norm] at e
  have e := mixture_marginal_residual hG M ta tb x
  have neprod : (cond M.joint {t} A x - marg M.joint {t} x) *
      (cond M.joint B {t} x - marg M.joint B x) ≠ 0 := by
    rw [← e]
    exact mul_ne_zero (sub_pos.mpr mt).ne' (sub_ne_zero.mpr hx)
  obtain ⟨qa,cb⟩ := mul_ne_zero_iff.mp neprod
  refine ⟨M,x,sub_ne_zero.mp qa,sub_ne_zero.mp cb,hx,?_⟩
  intro he
  have f := Shape38Aux.blendBit hG M ta tb x
  rw [he] at f
  have bad : (1 - cond M.joint {t} A x) *
      (cond M.joint B {t} x - marg M.joint B x) = 0 := by
    nlinarith only [f]
  exact (mul_ne_zero (sub_pos.mpr (binary_posterior_lt_one M ta x)).ne' cb) bad

end SimultaneousBinaryObstructions

/-- A sharpened form of the outstanding core. It suffices to treat
bindings with a simultaneous binary obstruction to both simple mixture
collapses, in addition to the established graphical obstructions. -/
theorem necessary_of_remaining_binary_obstruction
    (core : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
        SetFormula.ValidAll G (F.bindSets R) t y → Reduced G R →
          ¬ W_1.HoldsSets G R → (R 2).Nonempty → (R 3).Nonempty →
            ¬ DSep G (R 1) (R 3) (R 0 ∪ R 2) →
              ¬ DSep G (R 1) (R 2) (R 0 ∪ R 3) →
                ¬ DSep G (R 0) (R 3) ∅ →
                  (∃ (M : SetTools.Binary.Net G) (x : Fin n → Fin 2),
                    cond M.joint {t} (R 2) x ≠ marg M.joint {t} x ∧
                    cond M.joint (R 3) {t} x ≠ marg M.joint (R 3) x ∧
                    (∑ v, cond M.joint (R 3) {t} (Function.update x t v) *
                      cond M.joint {t} (R 2) (Function.update x t v)) ≠ marg M.joint (R 3) x ∧
                    (∑ v, cond M.joint (R 3) {t} (Function.update x t v) *
                      cond M.joint {t} (R 2) (Function.update x t v)) ≠
                        cond M.joint (R 3) {t} x) → H n G R) :
    Formula.SetNecessary F H := by
  apply necessary_of_remaining_associated
  intro n G hG R t y hr hv red hw hA hB hyB hyA hb
  apply core n G hG R t y hr hv red hw hA hB hyB hyA hb
  have ta : t ∉ R 2 := by simpa [hr.treatment] using hr.disjoint 0 2 (by decide)
  have tb : t ∉ R 3 := by simpa [hr.treatment] using hr.disjoint 0 3 (by decide)
  apply associated_blocks_simultaneous_witness hG ta tb (hr.disjoint 2 3 (by decide))
  · simpa [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment] using hw
  · simpa [hr.treatment] using hb

section OutsideSummedBlocks
open SetTools
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem sep_isolated_block (hG : Acyclic G) {S K : Finset (Fin n)}
    (root : ∀ c ∈ S, G c = ∅) (sink : ∀ c ∈ S, ∀ i, c ∉ G i)
    (ys : y ∉ S) (sk : Disjoint S K) : DSep G {y} S K := by
  apply DSep.symm
  apply Shape38Aux.Adjustment.Signed.collect hG
  intro c hc
  apply DSep.symm
  have sep := SetTools.sepIsolated (sink c hc) (root c hc)
    (B := {y} ∪ K) (by
      intro h
      rcases mem_union.mp h with h | h
      · exact ys ((mem_singleton.mp h) ▸ hc)
      · exact disjoint_left.mp sk hc h)
  apply restrict_sep sep subset_union_left Subset.rfl (empty_subset K)
  rw [show {y} ∪ {c} ∪ K = ({y} ∪ K) ∪ {c} ∪ ∅ by
    simp only [union_empty]; ac_rfl]

/-- Any back-door connection that avoids both summed blocks must be
absent. Isolating the two blocks makes the expression P(Y | T), so the
binary no-observational-bias test applies on that subgraph. -/
theorem necessary_outside_backdoor (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    DSep (under (bar (under G (R 2 ∪ R 3)) (R 2 ∪ R 3)) {t}) {t} {y} ∅ := by
  let S := R 2 ∪ R 3
  let J := bar (under G S) S
  have hs : J.Sub G := by
    intro c p hp
    by_cases hc : c ∈ S
    · simp [J, bar, hc] at hp
    · exact (mem_sdiff.mp (show p ∈ under G S c from by simpa [J, bar, hc] using hp)).1
  have hj := SetTools.acyclic_subgraph hG hs
  have root (c) (hc : c ∈ S) : J c = ∅ := by simp [J, bar, hc]
  have sink (c) (hc : c ∈ S) (i) : c ∉ J i := by
    by_cases hi : i ∈ S <;> simp [J, bar, under, hi, hc]
  have ta : t ∉ R 2 := by simpa [hr.treatment] using hr.disjoint 0 2 (by decide)
  have tb : t ∉ R 3 := by simpa [hr.treatment] using hr.disjoint 0 3 (by decide)
  have ya : y ∉ R 2 := by simpa [hr.outcome] using hr.disjoint 1 2 (by decide)
  have hyA : DSep J (R 1) (R 2) (R 0 ∪ R 3) := by
    rw [hr.outcome]
    apply sep_isolated_block hj (fun c hc => root c (mem_union_left _ hc))
      (fun c hc => sink c (mem_union_left _ hc)) ya
    exact disjoint_union_right.mpr ⟨hr.disjoint 2 0 (by decide), hr.disjoint 2 3 (by decide)⟩
  have hb : DSep J (R 0) (R 3) ∅ := by
    rw [hr.treatment]
    exact sep_isolated_block hj (fun c hc => root c (mem_union_right _ hc))
      (fun c hc => sink c (mem_union_right _ hc)) tb (disjoint_empty_right _)
  have ty : t ≠ y := by simpa [hr.treatment, hr.outcome] using hr.disjoint 0 1 (by decide)
  apply SetTools.noObsBias hj ty.symm
  intro M x
  rw [← eval_ignored_A_independent_B hj hr hyA hb M x]
  exact hv (fun _ => 2) (M.lift hs) x

end OutsideSummedBlocks
noncomputable section

/-! Tests of the entire nested expression. We adapt the sign and
product constructions of Shape36Aux to the outer conditional of A.
The test function is allowed to read every marked family, including
variables outside the four roles. -/
namespace Shape36Aux.Nested
open IdTheory.SetTools
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

def wt (P : (∀ i, Fin (card i)) → ℝ) (A B : Finset (Fin n))
    (t : Fin n) (z : ∀ i, Fin (card i)) :=
  cond P A {t} z * ∑ v, cond P B {t} (Function.update z t v) *
    cond P {t} A (Function.update z t v)

theorem wt_mix (M : Model G (fun i => Fin (card i))) (A B : Finset (Fin n))
    (t : Fin n) (z : ∀ i, Fin (card i)) :
    wt M.joint A B t z = cond M.joint A {t} z * mix M {t} A B z := by
  unfold wt mix
  rw [← insert_empty_eq t, sum_off_insert (notMem_empty t),off_empty,sum_singleton]

theorem wt_sumB (M : Model G (fun i => Fin (card i)))
    (tb : t ∉ B) (ab : Disjoint A B) (ta : t ∉ A) (x : ∀ i, Fin (card i)) :
    ∑ w ∈ off B x, wt M.joint A B t w = cond M.joint A {t} x := by
  have e := mix_sum M (disjoint_singleton_right.mpr tb) ab.symm (disjoint_empty_right _) x
  rw [union_empty, IdTheory.Discovered.Shape39.mix_empty M (disjoint_singleton_left.mpr ta)] at e
  rw [← mul_one (cond M.joint A {t} x), ← e, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [wt_mix, fixed_cond M (disjoint_union_right.mpr ⟨ab.symm,disjoint_singleton_right.mpr tb⟩) hw]

theorem wt_sum (_hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (x : ∀ i, Fin (card i)) :
    ∑ w ∈ off (A ∪ B) x, wt M.joint A B t w = 1 := by
  rw [union_comm, IdTheory.Discovered.Shape39.split_sum ab.symm]
  simp only [wt_sumB M tb ab ta, normalized M (disjoint_singleton_right.mpr ta)]

theorem wt_congr (P : (∀ i, Fin (card i)) → ℝ) (t : Fin n)
    {x z : ∀ i, Fin (card i)} (e : ∀ i ∈ insert t (A ∪ B), x i = z i) :
    wt P A B t x = wt P A B t z := by
  unfold wt
  rw [cond_congr P A {t} (z := x) (z' := z) (fun i hi => e i (by
    simp only [mem_union,mem_singleton,mem_insert] at *; tauto))]
  congr 1
  apply sum_congr rfl
  intro v _
  have h (i) (hi : i ∈ insert t (A ∪ B)) :
      Function.update x t v i = Function.update z t v i := by
    by_cases a : i = t
    · subst i; simp
    rw [Function.update_of_ne a,Function.update_of_ne a,e i hi]
  exact congrArg₂ (· * ·)
    (cond_congr P B {t} fun i hi => h i (by
      simp only [mem_union,mem_singleton,mem_insert] at *; tauto))
    (cond_congr P {t} A fun i hi => h i (by
      simp only [mem_union,mem_singleton,mem_insert] at *; tauto))

def expr (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, wt P A B t z * cond P {y} (insert t (A ∪ B)) z

theorem eval_expr (_hG : Acyclic G) (hr : Binding R t y)
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (Shape39.F.bindSets R).eval M.joint x = expr M.joint t y (R 2) (R 3) x := by
  simp only [Shape39.F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion,
    hr.treatment, hr.outcome, expr, ← insert_eq]
  apply sum_congr rfl
  intro z _
  rw [wt_mix]
  unfold mix off
  ac_rfl

private theorem weighted_valid (hG : Acyclic G) (hr : Binding R t y) (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ) (x : ∀ i, Fin (card i)) :
    (∑ z ∈ off (R 2 ∪ R 3) x, wt M.joint (R 2) (R 3) t z *
      (marg (fun w => g (w y) * M.joint w) (insert t (R 2 ∪ R 3)) z / marg M.joint (insert t (R 2 ∪ R 3)) z)) =
      ∑ w, g (w y) * M.doJoint {t} x w := by
  classical
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have yu : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  have yn : y ∉ (insert t (R 2 ∪ R 3)) := by simp [yu, Ne.symm ty]
  have eq (v : Fin (card y)) :
      (∑ z ∈ off (R 2 ∪ R 3) x, wt M.joint (R 2) (R 3) t z *
          (marg M.joint (insert y (insert t (R 2 ∪ R 3))) (Function.update z y v) /
            marg M.joint (insert t (R 2 ∪ R 3)) z)) =
      marg (M.doJoint {t} x) (insert y ∅) (Function.update x y v) := by
    have e := hv card M (Function.update x y v)
    rw [eval_expr hG hr,expr,Model.effect,M.doJoint_congr {t} (x0' := x)
      (by simp [Function.update_of_ne ty])] at e
    rw [insert_empty,← e]
    apply sum_nbij' (fun z => Function.update z y v) (fun z => Function.update z y (x y))
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at *
      intro i hi
      by_cases h : i = y
      · subst i; simp
      simp [Function.update_of_ne h,hz i hi]
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at *
      intro i hi
      by_cases h : i = y
      · subst i; simp
      simpa [Function.update_of_ne h] using hz i hi
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at hz
      have h := hz y yu
      simp [← h]
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at hz
      have h := hz y yu
      rw [Function.update_self] at h
      simp [← h]
    · intro z _
      rw [wt_congr _ _ (A := R 2) (B := R 3) (x := Function.update z y v) (z := z)
        (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi yn) _ _)]
      simp only [cond]
      rw [← insert_eq, marg_congr M.joint (insert t (R 2 ∪ R 3)) (z' := z)
        (z := Function.update z y v) (fun i hi => Function.update_of_ne
          (ne_of_mem_of_not_mem hi yn) _ _)]
  have e := congrArg (fun f : Fin (card y) → ℝ => ∑ v, g v * f v) (funext eq)
  rw [test_marginal _ _ _ (notMem_empty _) _,marg_empty] at e
  rw [← e]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := off _ _)]
  apply sum_congr rfl
  intro z _
  rw [← test_marginal M.joint y g yn z, sum_div, mul_sum]
  apply sum_congr rfl
  intro v _
  ring

private theorem test_transfer (hG : Acyclic G) (hr : Binding R t y) (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ)
    (x : ∀ i, Fin (card i)) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (D : Finset (Fin n))
    (hd : ∀ N : Model G (fun i => Fin (card i)),
      (∑ w, g (w y) * N.doJoint {t} x w) = ∑ w, g (w y) * N.doJoint D x w)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2 ∪ R 3)) z = 0)
    (target : ∀ S : Finset (Fin n), Disjoint S D → S ≠ H →
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, wt M.joint (R 2) (R 3) t z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (insert t (R 2 ∪ R 3)) z /
        marg M.joint (insert t (R 2 ∪ R 3)) z)) =
      if Disjoint H D then ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, L i w (w i) else 0 := by
  classical
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (insert t (R 2 ∪ R 3)) z
  let goal := if Disjoint H D then ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, f w i else 0
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) (insert t (R 2 ∪ R 3)) z = (1-s)^H.card * q z := by
    simp only [P,expn,marg,mul_sum]
    rw [sum_comm, sum_eq_single_of_mem H (mem_powerset.mpr (subset_univ _))]
    · simp only [q,marg,mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    · intro J _ ne
      have h := congrArg ((1-s)^J.card * ·) (zero J ne z)
      simp only [marg,mul_sum,mul_zero] at h
      rw [← h]
      apply sum_congr rfl
      intro w _
      change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
      ring
  have ex (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
      ∃ N : Model G (fun i => Fin (card i)), N.joint = P s ∧
        ∑ w, g (w y) * N.doJoint D x w = (1-s)^H.card * goal := by
    let N : Model G (fun i => Fin (card i)) := {
      cpt := fun i w v => M.cpt i w v * ((1-s) * L i w v + 1)
      local_ := by intro i w w' h; rw [M.local_ _ _ _ h,loc _ _ _ h]
      pos := by
        intro i w v
        apply mul_pos (M.pos _ _ _)
        linarith [mul_le_mul_of_nonneg_left (small i w v) (sub_nonneg.mpr hs')]
      norm := by
        intro i w
        simp only [mul_add,mul_one,mul_left_comm (M.cpt i w _) (1-s),sum_add_distrib,
          ← mul_sum,norm,M.norm,mul_zero,zero_add]
    }
    refine ⟨N,?_,?_⟩
    · funext w
      simp only [N, P, Model.joint,prod_mul_distrib]
      rfl
    have ed (w) : N.doJoint D x w = M.doJoint D x w * ∏ i ∈ U, K s w i := by
      simp only [Model.doJoint,N,prod_mul_distrib]
      split
      · rfl
      · rw [zero_mul]
    simp only [ed,expn,mul_sum]
    rw [sum_comm]

    by_cases ht : Disjoint H D
    case neg =>
      rw [show goal = 0 by simp [goal, ht], mul_zero]
      apply sum_eq_zero
      intro J hJ
      have dj : Disjoint J D := disjoint_left.mpr fun _ hi =>
        (mem_sdiff.mp (mem_powerset.mp hJ hi)).2
      have h := congrArg ((1-s)^J.card * ·) (target J dj (by rintro rfl; contradiction))
      simp only [mul_sum,mul_zero] at h
      rw [← h]
      apply sum_congr rfl
      intro w _
      change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
      ring
    have sub : H ⊆ U := fun i hi => mem_sdiff.mpr ⟨mem_univ _,
      disjoint_left.mp ht hi⟩
    rw [sum_eq_single_of_mem H (mem_powerset.mpr sub)]
    · simp only [goal,ite_eq_left ht,mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    intro J hJ ne
    have h := congrArg ((1-s)^J.card * ·) (target J (disjoint_left.mpr fun _ hi =>
      (mem_sdiff.mp (mem_powerset.mp hJ hi)).2) ne)
    simp only [mul_sum,mul_zero] at h
    rw [← h]
    apply sum_congr rfl
    intro w _
    change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
    ring
  let a := R 2
  let b := R 3
  let numer (p : (∀ i, Fin (card i)) × Fin (card t)) (s : ℝ) :=
    let u := Function.update p.1 t p.2
    marg (P s) (a ∪ {t}) p.1 * (marg (P s) (b ∪ {t}) u * marg (P s) ({t} ∪ a) u) * q p.1
  let denom (p : (∀ i, Fin (card i)) × Fin (card t)) (s : ℝ) :=
    marg (P s) {t} p.1 * (marg (P s) {t} (Function.update p.1 t p.2) * marg (P s) a (Function.update p.1 t p.2)) * marg (P s) (insert t (a ∪ b)) p.1
  have pol (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
      Pol (fun s => marg (P s) S z) := by
    apply pol_sum _ (fun w s => P s w)
    intro w
    refine pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_)
    intro i
    refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
    intro s
    unfold K
    ring
  let T := off (a ∪ b) x ×ˢ (univ : Finset (Fin (card t)))
  have frac (s : ℝ) : (∑ p ∈ T, numer p s / denom p s) =
      ∑ z ∈ off (a ∪ b) x, wt (P s) a b t z * (q z / marg (P s) (insert t (a ∪ b)) z) := by
    simp only [T,sum_product,wt,cond,mul_sum,sum_mul,div_mul_div_comm,numer,denom]
  have h : ∑ z ∈ T, numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol_mul (pol _ _) (pol_mul (pol _ _) (pol _ _))) ⟨0,deg_const _ _⟩)
      (fun z => pol_mul (pol_mul (pol _ _) (pol_mul (pol _ _) (pol _ _))) (pol _ _))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le
      have eq := weighted_valid hG hr hv N g x
      rw [hd,he,e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [frac,← eq,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [signed]
      change _ = wt (P s) a b t z * (_ / marg (P s) (insert t (a ∪ b)) z)
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (mul_pos (positive_margin _ _ _) (mul_pos (positive_margin _ _ _) (positive_margin _ _ _))) (positive_margin _ _ _)
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [frac,ep] at h
  exact h

variable {m : ℕ}
theorem wt_off (P : (∀ i, Fin (card i)) → ℝ) (A B : Finset (Fin n))
    (t : Fin n) (x : ∀ i, Fin (card i)) :
    wt P A B t x = cond P A {t} x * marg (fun w => cond P B {t} w * cond P {t} A w) {t}ᶜ x := by
  have h (f : (∀ i, Fin (card i)) → ℝ) :
      marg f {t}ᶜ x = ∑ w ∈ off {t} x, f w := by simp [marg,off]
  rw [wt,h,← insert_empty_eq t,sum_off_insert (notMem_empty t),off_empty,sum_singleton]

private theorem projected_adjust (hG : Acyclic G) (M : Model G (fun _ => Fin m))
    (x : Scene n m) (ha : t ∉ A) (hb : t ∉ B) (hab : Disjoint A B) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ off (A ∪ B) x, wt (wide M).joint A B t z * f (core ∘ z)) =
    ∑ z ∈ off (A ∪ B) (core ∘ x), wt M.joint A B t z * f z := by
  let r (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n

  let b := r (B ∪ {t}) / r {t}
  let a := r ({t} ∪ A) / r A
  let d := r (A ∪ {t}) / r {t} * (b * a * (tagSet ({t} : Finset _)ᶜ).card)
  let c := d * (tagSet (A ∪ B)ᶜ).card
  have wc (z : Scene n m) : wt (wide M).joint A B t z = d * wt M.joint A B t (core ∘ z) := by
    have h (U D : Finset (Fin n)) (w : Scene n m) :
        cond (wide M).joint U D w = r (U ∪ D) / r D * cond M.joint U D (core ∘ w) := by
      have e (S : Finset (Fin n)) : marg (wide M).joint S w = r S * marg M.joint S (core ∘ w) := by
        simpa only [mul_one] using wide_marg M S w (fun _ => 1)
      rw [cond,cond,e,e,div_mul_div_comm]
    have h' (P : Scene n m → ℝ) (u : Scene n m) :
        marg P {t}ᶜ u = ∑ w ∈ off {t} u, P w := by simp [marg,off]
    have h'' (P : Vec n m → ℝ) (u : Vec n m) :
        marg P {t}ᶜ u = ∑ w ∈ off {t} u, P w := by simp [marg,off]
    rw [wt_off,wt_off,h',h'',h]
    simp only [h, mul_mul_mul_comm (r (B ∪ {t}) / r {t}) _ (r ({t} ∪ A) / r A), ← mul_sum]
    rw [expand_off {t} z (fun w => cond M.joint B {t} w * cond M.joint {t} A w)]
    unfold d b a
    ring
  have expand (g : (Fin n → Fin m) → ℝ) :
      (∑ z ∈ off (A ∪ B) x, wt (wide M).joint A B t z * g (core ∘ z)) =
      c * ∑ z ∈ off (A ∪ B) (core ∘ x), wt M.joint A B t z * g z := by
    unfold c
    rw [mul_assoc,← expand_off,mul_sum]
    exact sum_congr rfl fun z _ => by rw [wc,mul_assoc]
  have one := expand (fun _ => 1)
  simp only [mul_one,wt_sum hG _ ha hb hab] at one
  rw [expand,← one,one_mul]

/-- A family of necessary moment identities, indexed by connected sets
of tables in the outcome component. K is arbitrary on internal nodes
and conditionally centered at the marked nodes in V. If the treatment
is marked, the corresponding term under intervention is zero. -/
theorem network_identity (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ (insert t (R 2 ∪ R 3)) → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, wt M.joint (R 2) (R 3) t z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (insert t (R 2 ∪ R 3)) z /
        marg M.joint (insert t (R 2 ∪ R 3)) z)) =

      if t ∈ N.H then 0 else ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w := by
  classical
  obtain ⟨ty,ta,tb,ya',yb,ab⟩ := apart hr
  have ya : y ∉ (insert t (R 2 ∪ R 3)) := by simp [Ne.symm ty,ya',yb]
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := marked N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply marked_local N loc
    intro j hj
    by_cases e : j = i
    · subst j; simp
    rw [Function.update_of_ne e,Function.update_of_ne e,h j ((mem_insert.mp hj).resolve_left e)]
  have inv (i j : Fin n) (w : Scene n m) (a : Fin n) :
      (wide M).cpt a (reverseBit w i j) (reverseBit w i j a) = (wide M).cpt a w (w a) := by
    have e := (reverse_prop w i j).2.1
    have h : core (reverseBit w i j a) = core (w a) := congrFun e a
    simp only [wide,e,h]
  have zero (S : Finset (Fin n)) (ne : S ≠ N.H) (v : Scene n m) :
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2 ∪ R 3)) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)

  let D : Finset (Fin n) := {t}
  have hd (W : Model G (fun _ => Colors n m)) :
      (∑ w, g (w y) * W.doJoint {t} z w) = ∑ w, g (w y) * W.doJoint D z w := rfl
  have target (S : Finset (Fin n)) (_ : Disjoint S D) (ne : S ≠ N.H) :
      ∑ w, g (w y) * (wide M).doJoint D z w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S ne _ _ (fun _ _ _ _ _ _ => mem_univ _)
    intro i ni it j w
    have h : (∀ a ∈ D, reverseBit w i j a = z a) ↔ ∀ a ∈ D, w a = z a :=
      forall₂_congr fun a ha => by
        rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ D from fun h => ni (mem_insert.mpr (Or.inl (mem_singleton.mp h)))))]
    simp only [Model.doJoint,h,inv]
    split <;> rfl
  have e := test_transfer hG hr hv (wide M) g z N.H L ll (marked_norm hG N M K norm)
    (fun i w v => marked_bound N bound i _) D hd zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,marked_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) (insert t (R 2 ∪ R 3)) u / marg (wide M).joint (insert t (R 2 ∪ R 3)) u =
        marg (fun w => M.joint w * k w) (insert t (R 2 ∪ R 3)) (core ∘ u) / marg M.joint (insert t (R 2 ∪ R 3)) (core ∘ u) := by
    have h := wide_marg M (insert t (R 2 ∪ R 3)) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio,projected_do hG] at e
  rw [projected_adjust hG M z ta tb ab (fun v => marg (fun w => M.joint w * k w) (insert t (R 2 ∪ R 3)) v /
    marg M.joint (insert t (R 2 ∪ R 3)) v),zx] at e

  simpa only [D,disjoint_singleton_right,ite_not] using e
-- Products of tests permit a different coordinate to center each marked row.

private noncomputable def lhsV (H A B : Finset (Fin n)) (t : Fin n) (P : Test G) :=
  ∑ z ∈ off (A ∪ B) P.x, wt P.M.joint A B t z *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) (insert t (A ∪ B)) z / marg P.M.joint (insert t (A ∪ B)) z)

private theorem pair_lhs (P Q : Test G) (H : Finset (Fin n)) :
    lhsV H A B t (pairTest P Q) = lhsV H A B t P * lhsV H A B t Q := by
  let f (U : Test G) (z : Vec n U.k) :=
    wt U.M.joint A B t z *
      (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) (insert t (A ∪ B)) z / marg U.M.joint (insert t (A ∪ B)) z)
  have e (U : Test G) : lhsV H A B t U = marg (f U) (A ∪ B)ᶜ U.x := by
    unfold lhsV marg off
    simp [f,marg]
  have val (w : Fin n → Zip P.k Q.k) :
      (pairTest P Q).M.joint w = P.M.joint (fstV w) * Q.M.joint (sndV w) := by
    simp only [Model.joint,prod_mul_distrib,fstV,sndV]
  have mv (S) (w : Fin n → Zip P.k Q.k) :
      marg (pairTest P Q).M.joint S w =
      marg P.M.joint S (fstV w) * marg Q.M.joint S (sndV w) := by
    rw [← zipSum]
    exact congrArg (fun g => marg g S w) (funext val)
  have mk (w : Fin n → Zip P.k Q.k) :
      marg (fun z => (pairTest P Q).M.joint z * ∏ i ∈ H, (pairTest P Q).K i z) (insert t (A ∪ B)) w =
      marg (fun z => P.M.joint z * ∏ i ∈ H, P.K i z) (insert t (A ∪ B)) (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) (insert t (A ∪ B)) (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g (insert t (A ∪ B)) w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib]
    ring
  have mw (w : Fin n → Zip P.k Q.k) :
      wt (pairTest P Q).M.joint A B t w =
      wt P.M.joint A B t (fstV w) * wt Q.M.joint A B t (sndV w) := by
    rw [wt_off,wt_off,wt_off]
    have ce (S D : Finset (Fin n)) (u : Fin n → Zip P.k Q.k) :
        cond (pairTest P Q).M.joint S D u =
          cond P.M.joint S D (fstV u) * cond Q.M.joint S D (sndV u) := by
      rw [cond,cond,cond,mv,mv,div_mul_div_comm]
    rw [ce,mul_mul_mul_comm (cond P.M.joint A {t} _) _ (cond Q.M.joint A {t} _),← zipSum]
    congr 1
    refine congrArg (fun g => marg g _ w) (funext fun z => ?_)
    rw [ce,ce,mul_mul_mul_comm]
  have eq : f (pairTest P Q) = fun z => f P (fstV z) * f Q (sndV z) := by
    funext z
    simp only [f,mw,mv,mk,← div_mul_div_comm]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

private theorem pair_rhs (P Q : Test G) (H D : Finset (Fin n)) :
    rhsV H D (pairTest P Q) = rhsV H D P * rhsV H D Q := by
  let g (U : Test G) (z : Vec n U.k) :=
    (∏ i ∈ univ \ D, U.M.cpt i z (z i)) * ∏ i ∈ H, U.K i z
  have e (U : Test G) : rhsV H D U = marg (g U) D U.x := by
    simp only [rhsV,Model.doJoint,marg,g,sum_filter,ite_mul,zero_mul]
  have eq : g (pairTest P Q) = fun z => g P (fstV z) * g Q (sndV z) := by
    funext z
    simp only [g,pairTest,prod_mul_distrib,fstV,sndV]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

private def Muted (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → lhsV H A B t P = 0

/- Products of models let us impose each centering condition in a separate
coordinate. Unless some single marked row always gives zero, cancellation
of the product yields the identity for arbitrary tests. -/
private theorem tensor_reduction (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (hn : ∀ a ∈ N.H ∩ (insert t (R 2 ∪ R 3)), ¬ Muted G N.H (R 2) (R 3) t a)
    (P : Test G) :
    lhsV N.H (R 2) (R 3) t P =
      if t ∈ N.H then 0 else rhsV N.H {t} P := by
  let L := lhsV (G := G) N.H (R 2) (R 3) t
  let J := fun U : Test G => if t ∈ N.H then 0 else rhsV N.H {t} U
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ (insert t (R 2 ∪ R 3))) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨P.k,P.M,P.x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,?_,by simp⟩
      have eq : L Q = 1 := by
        have h (x) : marg P.M.joint (insert t (R 2 ∪ R 3)) x / marg P.M.joint (insert t (R 2 ∪ R 3)) x = 1 :=
          div_self (positive_margin _ _ _).ne'
        simp only [L,Q,lhsV,prod_const_one,mul_one,h]
        exact wt_sum hG _ (apart hr).2.1 (apart hr).2.2.1 (apart hr).2.2.2.2.2 P.x
      exact eq ▸ one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [pair_lhs]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl
  have ok (U : Test G) (c : ∀ a ∈ N.H ∩ (insert t (R 2 ∪ R 3)), Center U a) : L U = J U :=
    network_identity hG hr hv N U.M U.x U.K U.loc U.bd
      (fun i hi ha => c i (mem_inter.mpr ⟨hi,ha⟩))
  have e := ok (pairTest P Q) fun a ha => pair_center P Q a (Or.inr (cq a ha))
  have eq := ok Q cq
  unfold L J at e eq
  rw [pair_lhs] at e
  by_cases ht : t ∈ N.H
  · simp only [ite_eq_left ht] at eq
    exact (nq eq).elim
  simp only [ite_eq_right ht, pair_rhs] at e eq ⊢
  rw [← eq] at e
  exact mul_right_cancel₀ nq e

end

section
variable {n m : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y b : Fin n} {A B X : Finset (Fin n)}

private theorem no_marked_t (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (hn : ∀ a ∈ N.H ∩ insert t (R 2 ∪ R 3), ¬ Muted G N.H (R 2) (R 3) t a) :
    t ∉ N.H := by
  intro ht
  let M : Model G (fun _ => Fin 2) := {
    cpt := fun _ _ _ => 1 / 2
    pos := by intros; norm_num
    local_ := by intros; rfl
    norm := by intros; norm_num
  }
  let P : Test G := ⟨2,M,fun _ => 0,fun _ _ => 1,by intros; rfl,by intros; simp⟩
  have e := tensor_reduction hG hr hv N hn P
  rw [ite_eq_left ht] at e
  have d (z : Vec n 2) : marg M.joint (insert t (R 2 ∪ R 3)) z /
      marg M.joint (insert t (R 2 ∪ R 3)) z = 1 := div_self (massPos M _ _)
  simp only [P,lhsV,prod_const_one,mul_one,d] at e
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  exact one_ne_zero ((wt_sum hG M ta tb ab _).symm.trans e)

private theorem scope_event (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (hn : ∀ a ∈ N.H ∩ insert t (R 2 ∪ R 3), ¬ Muted G N.H (R 2) (R 3) t a)
    (M : Model G (fun _ => Fin m)) (x : Vec n m)
    (cov : X ⊆ scope G N.H) (sub : X ⊆ R 2 ∪ R 3) :
    (∑ z ∈ off (R 2 ∪ R 3) x, wt M.joint (R 2) (R 3) t z *
      (if ∀ i ∈ X, z i = x i then 1 else 0)) = marg (M.doJoint {t} x) X x := by
  classical
  let K (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ X, j ∈ insert i (G i) → w j = x j then 1 else 0
  have loc (i w z) (h : ∀ j ∈ insert i (G i), w j = z j) : K i w = K i z := by
    unfold K; congr 1
    exact propext (forall₂_congr fun j _ => forall_congr' fun e => by rw [h _ e])
  let P : Test G := ⟨m,M,x,K,loc,by intro i w; unfold K; split <;> simp⟩
  have pe (f : Vec n m → ℝ) (w : Vec n m) :
      f w * (∏ i ∈ N.H, K i w) = restricted f (X) x w := by
    unfold restricted
    split
    next h => rw [prod_eq_one (fun i _ => show K i w = 1 from ite_eq_left fun j hj _ => h j hj),mul_one]
    next h =>
      obtain ⟨i,hi,ne⟩ : ∃ i ∈ X, w i ≠ x i := by
        by_contra hn; exact h fun i hi => by_contra fun ne => hn ⟨i,hi,ne⟩
      obtain ⟨c,hc,e⟩ := in_scope.mp (cov hi)
      rw [prod_eq_zero (show c ∈ N.H from hc)
        (show K c w = 0 from ite_eq_right fun g => ne (g i hi e)),mul_zero]
  have k := tensor_reduction hG hr hv N hn P
  rw [ite_eq_right (no_marked_t hG hr hv N hn)] at k
  let V := insert t (R 2 ∪ R 3)
  have event (z : Vec n m) :
      marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) V z / marg M.joint V z =
        if ∀ i ∈ X, z i = x i then 1 else 0 := by
    have e (w : Vec n m) (hw : w ∈ agree V z) :
        M.joint w * ∏ i ∈ N.H, K i w =
          (if ∀ i ∈ X, z i = x i then M.joint w else 0) := by
      rw [pe,restricted]
      have eq (i) (hi : i ∈ X) := mem_agree.mp hw i (mem_insert_of_mem (sub hi))
      have ex : (∀ i ∈ X, w i = x i) ↔ ∀ i ∈ X, z i = x i :=
        forall₂_congr fun i hi => by rw [eq i hi]
      simp only [ex]
    rw [marg_eq_agree, sum_congr rfl e]
    split
    next h =>
      simp only [← marg_eq_agree,div_self (massPos _ _ _)]
    next h => simp
  change (∑ z ∈ off (R 2 ∪ R 3) x, wt M.joint (R 2) (R 3) t z *
    (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) V z / marg M.joint V z)) =
      ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w at k
  simp only [event,pe (M.doJoint {t} x)] at k
  exact k.trans (by simp [restricted,marg,sum_filter])

private theorem scope_B (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (hn : ∀ a ∈ N.H ∩ insert t (R 2 ∪ R 3), ¬ Muted G N.H (R 2) (R 3) t a)
    (M : Model G (fun _ => Fin m)) (x : Vec n m)
    (cov : X ⊆ scope G N.H) (sub : X ⊆ R 3) :
    (∑ z ∈ off (R 2) x, wt M.joint (R 2) X t z) = marg (M.doJoint {t} x) X x := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  rw [← scope_event hG hr hv N hn M x cov (sub.trans subset_union_right)]
  let U := R 3 \ X
  have ut : Disjoint U {t} := (disjoint_singleton_right.mpr tb).mono_left sdiff_subset
  have ua : Disjoint U (R 2) := ab.symm.mono_left sdiff_subset
  have ux : Disjoint U X := disjoint_sdiff_self_left
  have bu : R 3 = U ∪ X := (sdiff_union_of_subset sub).symm
  rw [bu,union_left_comm,IdTheory.Discovered.Shape39.split_sum (disjoint_union_right.mpr ⟨ua,ux⟩),
    union_comm (R 2), IdTheory.Discovered.Shape39.split_sum (ab.symm.mono_left sub)]
  apply sum_congr rfl
  intro z hz
  rw [sum_eq_single z]
  · rw [wt_mix, ← mix_sum M ut ua ux, mul_sum]
    apply sum_congr rfl
    intro w hw
    have h (i) (hi : i ∈ X) : w i = x i :=
      (agree_off hw ux i hi).trans (agree_off hz (ab.mono_right sub) i hi)
    rw [ite_eq_left h,mul_one,wt_mix,fixed_cond M (disjoint_union_right.mpr ⟨ua,ut⟩) hw]
  · intro w hw ne
    have h : ¬ ∀ i ∈ X, w i = x i := by
      intro he
      apply ne
      funext i
      by_cases hi : i ∈ X
      · exact (he i hi).trans (agree_off hz (ab.mono_right sub) i hi).symm
      exact agree_off hw (disjoint_singleton_right.mpr hi) i (mem_singleton_self i)
    apply sum_eq_zero
    intro u hu
    rw [ite_eq_right (fun e => h (fun i hi => (agree_off hu ux i hi).symm.trans (e i hi))),mul_zero]
  · intro h
    exact (h (by simp [off])).elim

open SetTools.Binary

/-- After averaging A the difference is controlled by a posterior mean. -/
theorem average_residual (hg : Acyclic G) (M : Net G) (ta : t ∉ A)
    (tb : t ∉ B) (ab : Disjoint A B) (x : Vec n 2) :
    (1 - marg M.joint {t} x) *
        ((∑ z ∈ off A x, wt M.joint A B t z) - marg M.joint B x) =
      ((∑ z ∈ off A x, cond M.joint A {t} z * cond M.joint {t} A z) -
        marg M.joint {t} x) * (cond M.joint B {t} x - marg M.joint B x) := by
  have ht := disjoint_singleton_right.mpr ta
  have e (z : Vec n 2) (hz : z ∈ off A x) :
      (1 - marg M.joint {t} x) * wt M.joint A B t z =
        cond M.joint A {t} z * cond M.joint {t} A z *
          (cond M.joint B {t} x - marg M.joint B x) +
        cond M.joint A {t} z * (marg M.joint B x - marg M.joint {t} x * cond M.joint B {t} x) := by
    have r := mixture_marginal_residual hg M ta tb z
    rw [marg_congr M.joint _ (agree_off hz ht),marg_congr M.joint B (agree_off hz ab),
      fixed_cond M (disjoint_union_right.mpr ⟨ab,ht⟩) hz] at r
    unfold wt
    have e := congrArg (cond M.joint A {t} z * ·) r
    linarith only [e]
  rw [mul_sub, mul_sum, sum_congr rfl e, sum_add_distrib,← sum_mul,← sum_mul, normalized M ht]
  ring

private theorem average_nonflat (hg : Acyclic G) (M : Net G) (ta : t ∉ A)
    (x : Vec n 2) (h : cond M.joint {t} A x ≠ marg M.joint {t} x) :
    (∑ z ∈ off A x, cond M.joint A {t} z * cond M.joint {t} A z) ≠ marg M.joint {t} x := by
  intro q
  let p := marg M.joint {t} x
  let L := off A x
  let f (z) := cond M.joint {t} A z
  let g (z) := cond M.joint A {t} z
  let m (z) := marg M.joint A z
  have g1 : ∑ z ∈ L, g z = 1 := normalized M (disjoint_singleton_right.mpr ta) x
  have m1 : ∑ z ∈ L, m z = 1 := by
    have e := IdTheory.Discovered.Shape39.sum_marg_set M.joint (S := A) (K := ∅) (by simp) x
    rw [union_empty,marg_empty,← M.doJoint_empty x,M.sum_doJoint hg,M.doJoint_empty] at e
    exact e
  have bay (z) (hz : z ∈ L) : m z * f z = g z * p := by
    unfold m f g p
    rw [cond,cond,union_comm {t},marg_congr M.joint {t}
      (agree_off hz (disjoint_singleton_right.mpr ta)),
      mul_div_cancel₀ _ (massPos _ _ _),div_mul_cancel₀ _ (massPos _ _ _)]
  have zero : ∑ z ∈ L, m z * (f z - p)^2 = 0 := by
    have u (z) (hz : z ∈ L) : m z * (f z - p)^2 =
        g z * f z * p - g z * (2*p^2) + m z * p^2 := by
      rw [show m z * (f z - p)^2 = m z*f z * (f z-2*p) + m z*p^2 by ring,bay _ hz]
      ring
    rw [sum_congr rfl u,sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,← sum_mul,
      q,g1,m1]
    ring
  have u := (sum_eq_zero_iff_of_nonneg (s := L)
    (f := fun w => m w * (f w - p)^2) (fun w _ => mul_nonneg (positive_margin M A w).le (sq_nonneg _))).mp
    zero x (by simp [L,off])
  exact h (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp u).resolve_left (massPos _ _ _))))

private theorem average_lt_one (M : Net G) (ta : t ∉ A) (x : Vec n 2) :
    (∑ z ∈ off A x, cond M.joint A {t} z * cond M.joint {t} A z) < 1 := by
  calc
    _ < ∑ z ∈ off A x, cond M.joint A {t} z := by
      have e (z : Vec n 2) :
          cond M.joint A {t} z * cond M.joint {t} A z < cond M.joint A {t} z :=
        mul_lt_of_lt_one_right (div_pos (positive_margin M _ _) (positive_margin M _ _)) (binary_posterior_lt_one M ta z)
      exact sum_lt_sum (fun z _ => (e z).le)
        ⟨x,by simp [off],e x⟩
    _ = 1 := normalized M (disjoint_singleton_right.mpr ta) x

private theorem root_cond (hg : Acyclic G) (M : Net G) (ht : G t = ∅) (x : Vec n 2) :
    cond M.joint B {t} x = marg (M.doJoint {t} x) B x := by
  have root (z w : Vec n 2) : M.cpt t z = M.cpt t w := M.local_ _ _ _ (by simp [ht])
  have fac (S : Finset (Fin n)) (w : Vec n 2) :
      marg M.joint (S ∪ {t}) w = M.cpt t x (w t) * marg (M.doJoint {t} w) S w := by
    rw [marg,marg,mul_sum,sum_filter,sum_filter]
    refine sum_congr rfl fun z _ => ?_
    by_cases e : z t = w t
    · have eq : (∀ i ∈ S ∪ {t}, z i = w i) ↔ (∀ i ∈ S, z i = w i) := by simp [e]
      simp only [eq,Model.doJoint,mem_singleton,forall_eq,e,ite_true,← erase_eq]
      split
      · rw [Model.joint,← mul_prod_erase _ _ (mem_univ t),e,root z x]
      · rfl
    · have ne : ¬ ∀ i ∈ S ∪ {t}, z i = w i := fun g => e (g _ (by simp))
      simp [Model.doJoint,e]
  have same (S : Finset (Fin n)) (w : Vec n 2) :
      cond M.joint S {t} w = marg (M.doJoint {t} w) S w := by
    have e := fac ∅ w
    rw [empty_union,marg_empty,M.sum_doJoint hg,mul_one] at e
    rw [cond,fac,e,mul_div_cancel_left₀ _ (M.pos _ _ _).ne']
  exact same B x

/-- The averaged law of a subset of B cannot agree with its interventional
marginal for all models if both it and A are associated with treatment. -/
theorem average_separation (hg : Acyclic G)
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (ha : ¬ DSep G {t} A ∅)
    (law : ∀ (M : Net G) (x : Vec n 2),
      (∑ z ∈ off A x, wt M.joint A B t z) = marg (M.doJoint {t} x) B x) :
    DSep G {t} B ∅ := by
  let J := bar G {t}
  have sub : J.Sub G := by
    intro i
    by_cases e : i = t <;> simp [J,bar,e]
  have hj := acyclic_subgraph hg sub
  have sep : DSep J {t} B ∅ := by
    apply sep_of_posterior_flat hj tb
    intro M x
    have r := average_residual hj M ta tb ab x
    have lm : (∑ z ∈ off A x, wt M.joint A B t z) = cond M.joint B {t} x :=
      (law (M.lift sub) x).trans (root_cond hj M (by simp [J,bar]) x).symm
    rw [lm] at r
    have c : cond M.joint B {t} x = marg M.joint B x := by
      by_contra ne
      have w := mul_right_cancel₀ (sub_ne_zero.mpr ne) r
      linarith only [w,average_lt_one M ta x]
    have e := (div_eq_iff (massPos M {t} x)).mp c
    apply (div_eq_iff (massPos M B x)).mpr
    simpa [union_comm,mul_comm] using e
  have nd : t ∉ ancestors G B := by
    intro anc
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp anc
    have s : DSep J {t} {v} ∅ := by
      exact (sep_left sep.symm (singleton_subset_iff.mpr hv)).symm
    exact not_sep_of_common_source J J (fun _ => Subset.rfl) t v ∅
      (notMem_empty _) (notMem_empty _) (fun _ _ _ => notMem_empty _) t .refl (bar_reaches_from hg p) s
  by_contra hb
  obtain ⟨M,x,hp,hb',_⟩ := associated_blocks_simultaneous_witness hg ta tb ab ha hb
  have r := average_residual hg M ta tb ab x
  rw [law M x,Shape38Aux.noInfluence hg M nd,sub_self,mul_zero] at r
  exact mul_ne_zero (sub_ne_zero.mpr (average_nonflat hg M ta x hp)) (sub_ne_zero.mpr hb') r.symm


/-- For a network in which no single observed row always gives zero,
its entire B input must be independent of treatment if A is associated. -/
private theorem scope_separation (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (ha : ¬ DSep G {t} (R 2) ∅)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (hn : ∀ a ∈ N.H ∩ insert t (R 2 ∪ R 3), ¬ Muted G N.H (R 2) (R 3) t a)
    (cov : X ⊆ scope G N.H) (sub : X ⊆ R 3) : DSep G {t} X ∅ := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  exact average_separation hg ta (fun h => tb (sub h)) (ab.mono_right sub) ha
    (fun M x => scope_B hg hr hv N hn M x cov sub)

/-- Every B variable which reaches the outcome without passing through
another input is independent of treatment, jointly with all such B variables. -/
theorem boundary_separation (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (ha : ¬ DSep G {t} (R 2) ∅) (sub : X ⊆ R 3)
    (cov : ∀ i ∈ X, ∃ c ∈ ancestors (under G (insert t (R 2 ∪ R 3))) {y}, i ∈ G c) :
    DSep G {t} X ∅ := by
  let V := insert t (R 2 ∪ R 3)
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have ny : y ∉ V := by simp [V,ty.symm,ya,yb]
  obtain ⟨N,en⟩ := top_net G V t y ∅ (by simp) (by simp)
  rw [union_empty] at en
  apply scope_separation hg hr hv ha N _ _ sub
  · intro i hi
    obtain ⟨ih,iv⟩ := mem_inter.mp hi
    rw [en] at ih
    exact (hidden_top ny ih iv).elim
  intro i hi
  obtain ⟨c,hc,e⟩ := cov i hi
  exact in_scope.mpr ⟨c,by rw [en]; exact hc,mem_insert_of_mem e⟩

end
section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}

private noncomputable def bias (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (t : Fin n) (w : Vec n m) :=
  wt M.joint A B t w / marg M.joint (insert t (A ∪ B)) w

private theorem mass_identity (ta : t ∉ A) (tb : t ∉ B)
    (P : Test G) :
    lhsV H A B t P =
    marg (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w) {t} P.x := by
  classical
  have splitM (f : Vec n P.k → ℝ) (S : Finset (Fin n)) (hs : t ∉ S) :
      ∑ z ∈ off S P.x, marg f (insert t S) z = marg f {t} P.x := by
    induction S using Finset.induction_on with
    | empty => simp [off_empty]
    | @insert a S ha ih =>
      obtain ⟨e,nt⟩ := not_or.mp (mt mem_insert.mpr hs)
      rw [sum_off_insert ha,insert_comm t a]
      simp only [sum_marg_insert f (show a ∉ insert t S by simp [ha,Ne.symm e]), ih nt]
  rw [← splitM (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w) (A ∪ B) (by simp [ta,tb]),lhsV]
  apply sum_congr rfl
  intro z hz
  let V := insert t (A ∪ B)
  have eq (w : Vec n P.k) (hw : w ∈ agree V z) : bias P.M A B t w = bias P.M A B t z := by
    have e (S : Finset (Fin n)) (s : S ⊆ V) : marg P.M.joint S w = marg P.M.joint S z :=
      marg_congr _ _ fun _ hi => mem_agree.mp hw _ (s hi)
    rw [bias,bias,e V Subset.rfl,wt_congr _ t (x := w) (z := z) (A := A) (B := B)
      (fun i hi => mem_agree.mp hw _ hi)]
  rw [marg_eq_agree (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w)]
  rw [sum_congr rfl (fun w hw => congrArg ((P.M.joint w * ∏ i ∈ H, P.K i w) * ·) (eq w hw)),
    ← sum_mul,← marg_eq_agree]
  unfold V bias
  ring


private theorem bias_link (M : Model G (fun _ => Fin m)) (ta : t ∉ A)
    (B : Finset (Fin n)) (x : Vec n m) :
    bias M A B t x = (cond M.joint A {t} x / marg M.joint A x) * Shape36Aux.bias M A B t x := by
  have h : mixW M.joint A B t x =
      (∑ v, cond M.joint B {t} (Function.update x t v) *
        cond M.joint {t} A (Function.update x t v)) * marg M.joint A x := by
    rw [mixW,sum_mul]
    refine sum_congr rfl fun v _ => ?_
    have e := marg_congr M.joint A (z := Function.update x t v) (z' := x)
      (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ta) _ _)
    rw [row, mul_assoc,cond,cond,e,union_comm B,singleton_union,singleton_union,
      div_mul_cancel₀ _ (massPos _ _ _)]
    ring
  rw [bias,Shape36Aux.bias,h,wt,← mul_div_assoc,← mul_assoc,mul_right_comm _ _ (marg _ A x),
    div_mul_cancel₀ _ (massPos _ _ _)]

private theorem bias_congr (hJ : Acyclic J) (M : Model J (fun _ => Fin m))
    (sub : ∀ i j, j ∈ J i → i ∈ U ∧ j ∈ U) (tu : t ∈ U)
    (ab : Disjoint A B) (tb : t ∉ B) (ta : t ∉ A)
    {x z : Vec n m} (e : ∀ i ∈ U, x i = z i) : bias M A B t x = bias M A B t z := by
  have ds : DSep J {t} (A \ U) (A ∩ U) :=
    sep_out sub (singleton_subset_iff.mpr tu) disjoint_sdiff_self_left
  have post (w : Vec n m) : cond M.joint A {t} w / marg M.joint A w =
      cond M.joint {t} (A ∩ U) w / marg M.joint {t} w := by
    have q := globalMarkov hJ M ds w
    rw [show (A \ U) ∪ (A ∩ U) = A by ext; simp] at q
    rw [← q,cond,cond,union_comm {t},div_right_comm]
  rw [bias_link M ta, bias_link M ta, Shape36Aux.bias_congr hJ M sub tu ab tb e,
    post,post,cond_congr M.joint {t} (A ∩ U) (z := x) (z' := z)
      (fun i hi => e i ((union_subset (singleton_subset_iff.mpr tu) inter_subset_right) hi)),
    marg_congr M.joint {t} (z := x) (z' := z) (fun i hi => e i ((singleton_subset_iff.mpr tu) hi))]

private theorem pos_bias (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (t : Fin n) (x : Vec n m) : 0 < bias M A B t x := by
  have c (X Y : Finset (Fin n)) (z : Vec n m) : 0 < cond M.joint X Y z :=
    div_pos (positive_margin M _ _) (positive_margin M _ _)
  exact div_pos (mul_pos (c _ _ _) (sum_pos (fun _ _ => mul_pos (c _ _ _) (c _ _ _))
    ⟨x t,mem_univ _⟩)) (positive_margin M _ _)

/- Pin all variables in the marked families except a, then contrast two
values of a. The two coefficients make the test centered in the row of a. -/
private theorem pinned {M : Model G (fun _ => Fin m)} {x u : Vec n m}
    (hG : Acyclic G) (ha : a ∈ H) (e : ∀ i, i ≠ a → u i = x i) :
    ∃ P : Test G, Center P a ∧
      (∀ (A B : Finset (Fin n)) (t : Fin n), t ∉ A → t ∉ B →
       lhsV H A B t P =
        marg (fun w => M.joint w * bias M A B t w)
          (insert t (scope G H)) x * M.cpt a x (u a) -
        (if u t = x t then marg (fun w => M.joint w * bias M A B t w)
          (insert t (scope G H)) u * M.cpt a x (x a) else 0)) ∧
      (∀ t, u t = x t → rhsV H {t} P =
        marg (M.doJoint {t} x) (scope G H) x * M.cpt a x (u a) -
        marg (M.doJoint {t} x) (scope G H) u * M.cpt a x (x a)) := by
  classical
  let f (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ insert i (G i), j ≠ a → w j = x j then 1 else 0
  let p := M.cpt a x
  let d (v : Fin m) := (if v = x a then p (u a) else 0) - (if v = u a then p (x a) else 0)
  let K (i : Fin n) (w : Vec n m) := f i w * (if i = a then d (w a) else 1)
  have loc (i w z) (h : ∀ j ∈ insert i (G i), w j = z j) : K i w = K i z := by
    have eq : f i w = f i z := by
      unfold f
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h _ hj])
    by_cases hi : i = a
    · subst i; simp only [K,eq,h _ (mem_insert_self _ _)]
    simp [K,hi,eq]
  have bd (i w) : |K i w| ≤ 1 := by
    have pos (v) : 0 < p v := M.pos _ _ _
    have le (v) : p v ≤ 1 := (single_le_sum (f := p) (fun _ _ => (pos _).le)
      (mem_univ v)).trans_eq (M.norm _ _)
    have b (v) : |d v| ≤ 1 := by
      rw [abs_le]; unfold d
      split_ifs <;> constructor <;> linarith [pos (x a),pos (u a),le (x a),le (u a)]
    unfold K f; split_ifs <;> simp [b]
  let P : Test G := ⟨m,M,x,K,loc,bd⟩
  have cen : Center P a := by
    intro z
    change Vec n m at z
    change (∑ v, M.cpt a z v * K a (Function.update z a v)) = 0
    have fe (v : Fin m) : f a (Function.update z a v) = f a z := by
      unfold f; congr 1
      exact propext (forall₂_congr fun j hj => forall_congr' fun h => by rw [Function.update_of_ne h])
    simp only [K,fe,ite_true,Function.update_self]
    by_cases h : ∀ j ∈ insert a (G a), j ≠ a → z j = x j
    · obtain ⟨r,hr⟩ := hG
      have he : M.cpt a z = p := M.local_ _ _ _ fun j hj =>
        h j (mem_insert_of_mem hj) (ne_of_apply_ne r (hr _ _ hj).ne)
      simp [show f a z = 1 from ite_eq_left h,he,d,mul_sub,mul_ite,sum_sub_distrib]; ring
    simp [show f a z = 0 from ite_eq_right h]
  refine ⟨P,cen,?_,?_⟩
  all_goals
    have prodK (w : Vec n m) :
        (∏ i ∈ H, K i w) =
          (if ∀ i ∈ scope G H, w i = x i then p (u a) else 0) -
          (if ∀ i ∈ scope G H, w i = u i then p (x a) else 0) := by
      simp only [K,prod_mul_distrib,prod_ite_eq',ite_eq_left ha]
      by_cases h : ∀ j ∈ scope G H, j ≠ a → w j = x j
      · have one : (∏ i ∈ H, f i w) = 1 := prod_eq_one fun i hi =>
          ite_eq_left fun j hj => h _ (in_scope.mpr ⟨_,hi,hj⟩)
        have eq (z : Vec n m) (ez : ∀ i, i ≠ a → z i = x i) :
            (∀ i ∈ scope G H, w i = z i) ↔ w a = z a := by
          refine ⟨fun k => k a (self_scope ha),fun k i hi => ?_⟩
          by_cases ne : i = a
          · exact ne.symm ▸ k
          exact (h i hi ne).trans (ez i ne).symm
        simp only [one,one_mul,eq x (fun _ _ => rfl),eq u e,d]
      obtain ⟨j,hj,nj,dj⟩ : ∃ j ∈ scope G H, j ≠ a ∧ w j ≠ x j := by
        by_contra hh; exact h (fun j hj nj => by_contra fun d => hh ⟨j,hj,nj,d⟩)
      obtain ⟨i,hi,ji⟩ := in_scope.mp hj
      rw [prod_eq_zero hi (show f i w = 0 from ite_eq_right (fun g => dj (g j ji nj))),
        zero_mul,ite_eq_right (fun g => dj (g j hj)),
        ite_eq_right (fun g => dj ((g j hj).trans (e j nj))),sub_zero]
  · intro A B t ta tb
    rw [mass_identity ta tb]
    change marg (fun w => (M.joint w * ∏ i ∈ H, K i w) * bias M A B t w) {t} x = _
    by_cases et : u t = x t
    · simp only [marg,sum_filter,prodK,ite_eq_left et,sum_mul,← sum_sub_distrib]
      apply sum_congr rfl
      intro w _
      simp only [forall_mem_insert,mem_singleton,forall_eq,et,p]
      split_ifs <;> first | ring1 | tauto
    simp only [marg,sum_filter,prodK,ite_eq_right et,sum_mul,sub_zero]
    apply sum_congr rfl
    intro w _
    have ne (h : w t = x t) (g : ∀ i ∈ scope G H, w i = u i) : False := by
      have eq : t = a := by_contra fun n => et (e _ n)
      exact et ((g t (eq.symm ▸ self_scope ha)).symm.trans h)
    simp only [forall_mem_insert,mem_singleton,forall_eq,p]
    split_ifs <;> first | ring1 | tauto
  · intro t _
    change (∑ w, M.doJoint {t} x w * ∏ i ∈ H, K i w) = _
    simp only [prodK,marg,sum_filter,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl; intro w _
    simp only [p]; split_ifs <;> ring

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}

private def Weak (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → lhsV H A B t P = 0 ∨
    (t ∉ H ∧ lhsV H A B t P = rhsV H {t} P)

private theorem weak_exists (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (hne : (N.H ∩ insert t (R 2 ∪ R 3)).Nonempty) :
    ∃ a ∈ N.H ∩ insert t (R 2 ∪ R 3), Weak G N.H (R 2) (R 3) t a := by
  by_contra h
  obtain ⟨a,ha⟩ := hne
  apply h
  refine ⟨a,ha,fun P _ => ?_⟩
  rw [tensor_reduction hG hr hv N (fun i hi mu => h ⟨i,hi,fun P c => Or.inl (mu P c)⟩)]
  split <;> simp_all

private theorem weak_t (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ht : t ∈ H) (weak : Weak G H A B t t) : False := by
  let x : State n := fun _ => 0
  let u := Function.update x t 1
  let M : Model G (fun _ => Fin 4) := {
    cpt := fun _ _ _ => 1 / 4
    pos := by intros; norm_num
    local_ := by intros; rfl
    norm := by intros; norm_num
  }
  obtain ⟨P,c,l,_⟩ := pinned (M := M) (x := x) (u := u) hG ht
    (fun i hi => Function.update_of_ne hi _ _)
  have eq := l A B t ta tb
  have ne : u t ≠ x t := by simp [u,x]
  rw [(weak P c).resolve_right (fun h => h.1 ht),ite_eq_right ne,sub_zero] at eq
  exact (mul_pos (marg_pos (fun w => (mul_pos (joint_pos M w) (pos_bias M A B t w)).le) _
    (mul_pos (joint_pos M x) (pos_bias M A B t x))) (M.pos _ _ _)).ne eq

/- If a has no children in the subgraph, the contrast cancels under
intervention. The observational contrast therefore forces the change
of weight to be constant as a varies. -/
private theorem weak_bias (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (at' : a ≠ t)
    (weak : Weak G H A B t a) (sub : J.Sub G)
    (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i)
    (M : Model J (fun _ => Fin m)) {x u : Vec n m} (e : ∀ i, i ≠ a → u i = x i) :
    bias M A B t x = bias M A B t u := by
  classical
  obtain ⟨P,c,l,r⟩ := pinned (M := M.lift sub) hG ha e
  let U := insert t (scope G H)
  have up : J a ⊆ scope G H := fun _ hj => in_scope.mpr ⟨_,ha,mem_insert_of_mem (sub a hj)⟩
  have et := e t at'.symm
  have hz : lhsV H A B t P = 0 := by
    rcases weak P c with h | ⟨_,h⟩
    · exact h
    rw [h,r _ et]
    exact sub_eq_zero.mpr (sink_prop M sink (self_scope ha) up {t} (by simp [at']) e)
  have q := l A B t ta tb
  rw [hz,ite_eq_left et,eq_comm,sub_eq_zero] at q
  have bb (w : Vec n m) :
      marg (fun v => M.joint v * bias M A B t v) U w = marg M.joint U w * bias M A B t w := by
    rw [marg_eq_agree,marg_eq_agree,sum_mul]
    apply sum_congr rfl; intro z hz
    congr 1
    apply bias_congr (sub_ac hG sub) M _ (mem_insert_self t (scope G H)) ab tb ta (mem_agree.mp hz)
    intro i j hj
    have hi := inside i j hj
    exact ⟨mem_insert_of_mem (self_scope hi),mem_insert_of_mem (in_scope.mpr ⟨_,hi,mem_insert_of_mem (sub _ hj)⟩)⟩
  have q' := sink_prop M sink (show a ∈ U from mem_insert_of_mem (self_scope ha))
    (up.trans (subset_insert _ _)) ∅ (notMem_empty _) e
  rw [M.doJoint_empty] at q'
  change marg (fun v => M.joint v * bias M A B t v) U x * M.cpt a x (u a) =
    marg (fun v => M.joint v * bias M A B t v) U u * M.cpt a x (x a) at q
  rw [bb,bb,mul_right_comm,mul_right_comm (marg M.joint U u),q'] at q
  exact mul_left_cancel₀ (mul_pos (positive_margin M _ _) (M.pos _ _ _)).ne' q


private theorem flat_b (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (weak : Weak G H A B t a)
    (sub : J.Sub G) (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i)
    (bb : a ∈ B) (M : Model J (fun _ => Fin m)) {x u : Vec n m}
    (e : ∀ i, i ≠ a → u i = x i) :
    Shape36Aux.bias M A B t x = Shape36Aux.bias M A B t u := by
  have ne := ne_of_mem_of_not_mem bb tb
  have na := disjoint_right.mp ab bb
  have eq := weak_bias hG ta tb ab ha ne weak sub inside sink M e
  have de (i) (hi : i ∈ A) : u i = x i := e i (ne_of_mem_of_not_mem hi na)
  rw [bias_link M ta,bias_link M ta,
    cond_congr M.joint A {t} (z := u) (z' := x) (by simp only [forall_mem_union]; exact ⟨de,by simpa using e t ne.symm⟩),
    marg_congr M.joint A de] at eq
  exact mul_left_cancel₀ (div_pos (div_pos (positive_margin M _ _)
    (positive_margin M _ _)) (positive_margin M _ _)).ne' eq


/- Fix all but one variable in the mixture. Its numerator is unchanged
by changing t. Summing the cross product over t therefore gives the
corresponding ordinary conditional independence from the treatment. -/
private theorem flat_t (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (weak : Weak G H A B t a)
    (sub : J.Sub G) (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i)
    (bb : a ∈ B) : DSep J {t} {a} ((A ∪ B) \ {a}) := by
  have aa := mem_union_right A bb
  have nt : t ∉ A ∪ B := by simp [ta,tb]
  have ne := ne_of_mem_of_not_mem aa nt
  apply flat_sep aa (by simp [ta,tb])
  intro M x u e
  rw [mul_div_right_comm,mul_div_right_comm (marg _ _ u),marg_congr M.joint {t} (z := u) (z' := x) (by simpa using e t (ne.symm))]
  apply congrArg (· * marg M.joint {t} x)
  let W := mixW M.joint A B t
  let P := marg M.joint (insert t (A ∪ B))
  have f {x u : State n} (he : ∀ i, i ≠ a → u i = x i) := flat_b hG ta tb ab ha weak sub inside sink bb M he
  have r : W x / P x = W u / P u := f e
  have l (v : Fin 4) : W x * P (Function.update u t v) = W u * P (Function.update x t v) := by
    have eq := f (x := Function.update x t v) (u := Function.update u t v) (by
      intro i hi
      by_cases it : i = t
      · subst i; simp
      rw [Function.update_of_ne it,Function.update_of_ne it,e _ hi])
    have g (z : State n) : mixW M.joint A B t (Function.update z t v) = W z :=
      mix_congr _ _ (fun _ hi => Function.update_of_ne (ne_of_mem_of_not_mem hi nt) _ _)
    rw [Shape36Aux.bias,Shape36Aux.bias,g,g] at eq
    exact (div_eq_div_iff (positive_margin _ _ _).ne' (positive_margin _ _ _).ne').mp eq
  have q := sum_congr (s₁ := univ) rfl (fun v _ => l v)
  unfold P at q
  rw [← mul_sum,← mul_sum,sum_marg_insert M.joint nt,sum_marg_insert M.joint nt] at q
  rw [union_comm _ {t},singleton_union,div_eq_div_iff (positive_margin _ _ _).ne' (positive_margin _ _ _).ne']
  rw [div_eq_div_iff (positive_margin _ _ _).ne' (positive_margin _ _ _).ne'] at r
  apply mul_left_cancel₀ (mix_pos M A B t x).ne'
  change W x * (_ * P u) = W x * (_ * P x)
  change W x * P u = W u * P x at r
  rw [mul_left_comm,r,mul_left_comm,← mul_assoc,← q,mul_assoc]

private theorem flat_both (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (weak : Weak G H A B t a)
    (sub : J.Sub G) (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i)
    (bb : a ∈ B) (ts : ∀ i, t ∉ J i) (tr : J t = ∅) :
    DSep J (insert t A) {a} (B \ {a}) := by
  have d := disjoint_insert_right.mpr ⟨tb,ab.symm⟩
  apply flat_sep bb d
  intro M x u e
  have h := flat_b hG ta tb ab ha weak sub inside sink bb M e
  have eu (S : Finset (Fin n)) (ns : a ∉ S) : marg M.joint S u = marg M.joint S x :=
    marg_congr _ _ fun i hi => e i (ne_of_mem_of_not_mem hi ns)
  have nb := disjoint_right.mp ab bb
  rw [Shape36Aux.bias,Shape36Aux.bias,isolated_mix (sub_ac hG sub) ts tr M ta tb,
    isolated_mix (sub_ac hG sub) ts tr M ta tb,eu A nb, mul_comm (marg _ A x),
    mul_comm (marg _ A x), mul_div_right_comm, mul_div_right_comm (marg _ B u)] at h
  rw [union_insert,union_comm B A,eu _ (disjoint_left.mp d bb),mul_div_right_comm,mul_div_right_comm (marg _ B u)]
  exact congrArg (· * marg M.joint (insert t A) x)
    (mul_right_cancel₀ (positive_margin M A x).ne' h)

open Shape38Aux.Adjustment.Relay Lines

private theorem rare_flat {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
    {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {A B : Finset ι} {t : ι} (hg : Acyclic G) (M : Model G V)
    (ta : t ∉ A) (tb : t ∉ B) (x z w : ∀ i, V i) (ne : x t ≠ w t)
    (et : z t = x t) (eb : ∀ i ∈ B, z i = x i)
    (flat : ∀ L : Model G V,
      mix L {t} A B x * cond L.joint B (insert t A) z =
      mix L {t} A B z * cond L.joint B (insert t A) x) :
    cond M.joint B (insert t A) z = cond M.joint B (insert t A) x := by
  let K := tilted M t w
  let P (s : ℝ) (u : ∀ i, V i) := blend s (M.joint u) (K.joint u)
  have law (s hs he) : (mixedTable M K t s hs he).joint = P s :=
    mixedLaw M K t s hs he (fun i hi => by simp [K,tilted,hi])
  have endp : P 2 = M.doJoint {t} w := by
    funext u; unfold P blend K; rw [tiltedLaw]; ring
  have polyM (Z) (z : ∀ i, V i) : Poly (fun s => marg (P s) Z z) := by
    simp only [P,margBlend]
    exact linear _ _
  have regC (U W) (z : ∀ i, V i) (h : t ∈ W → z t = w t) :
      Regular (fun s => cond (P s) U W z) := by
    refine ratio (polyM _ _) (polyM _ _) ?_
    rintro s (⟨hs,he⟩|rfl)
    · rw [← law _ hs he]; exact massPos _ _ _
    rw [endp]; exact Shape38Aux.nonzeroDo M _ _ h
  have keep (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1) (U W) (z : ∀ i, V i)
      (ht : t ∈ W) (hz : z t ≠ w t) : cond (P s) U W z = cond M.joint U W z := by
    have e (S) (h : t ∈ S) : marg (P s) S z = (1-s/2) * marg M.joint S z := by
      have ez : marg (M.doJoint {t} w) S z = 0 := by
        refine sum_eq_zero fun u hu => ?_
        have nu : u t ≠ w t := by rwa [(mem_filter.mp hu).2 _ h]
        simp [Model.doJoint,nu]
      unfold P K
      rw [margBlend,tiltedMarg,ez,blend]; ring
    rw [cond,cond,e _ (mem_union_right _ ht),e _ ht,mul_div_mul_left _ _ (by linarith : 1-s/2 ≠ 0)]
  let b (z : ∀ i, V i) (s : ℝ) :=
    if z t = w t then cond (P s) B {t} z else cond M.joint B {t} z
  let a (z : ∀ i, V i) (s : ℝ) :=
    ∑ v, b (Function.update z t v) s * cond (P s) {t} A (Function.update z t v)
  have reg (z : ∀ i, V i) : Regular (a z) := by
    apply sumRegular _ (fun v s => b (Function.update z t v) s *
      cond (P s) {t} A (Function.update z t v))
    intro v _
    refine Regular.mul ?_ (regC _ _ _ (fun h => (ta h).elim))
    unfold b
    split
    · exact regC _ _ _ (fun _ => by assumption)
    exact polynomial (const _)
  have fin (z : ∀ i, V i) : a z 2 = marg (M.doJoint {t} w) B z := by
    let u := Function.update z t (w t)
    have val (S : Finset ι) (h : t ∉ S) :
        marg (M.doJoint {t} w) (insert t S) u = marg (M.doJoint {t} w) S z := by
      rw [← sum_marg_insert _ h, sum_eq_single (w t)]
      · intro v _ e
        refine sum_eq_zero fun q hq => ?_
        have nq : q t ≠ w t := by simpa using
          (show q t ≠ w t by rw [(mem_filter.mp hq).2 _ (mem_insert_self _ _),Function.update_self]; exact e)
        simp [Model.doJoint,nq]
      · simp
    have ha : marg (M.doJoint {t} w) A u = marg (M.doJoint {t} w) A z :=
      marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ta) _ _
    have h0 := val ∅ (notMem_empty _)
    rw [insert_empty_eq,marg_empty,M.sum_doJoint hg] at h0
    unfold a
    rw [sum_eq_single (w t)]
    · change b u 2 * cond (P 2) {t} A u = _
      rw [show b u 2 = cond (P 2) B {t} u by simp [b,u],endp,cond,cond,
        union_comm B,singleton_union,singleton_union,val B tb,val A ta,ha,h0,
        div_one,div_self (Shape38Aux.nonzeroDo M w z (fun h => (ta h).elim)),mul_one]
    · intro v _ e
      have ez : marg (M.doJoint {t} w) ({t} ∪ A) (Function.update z t v) = 0 := by
        refine sum_eq_zero fun q hq => ?_
        have nq : q t ≠ w t := by
          rw [(mem_filter.mp hq).2 _ (by simp),Function.update_self]; exact e
        simp [Model.doJoint,nq]
      rw [endp,cond,ez,zero_div,mul_zero]
    · simp

  let d := cond M.joint B (insert t A)
  have e : a x 2 * d z + a z 2 * (-d x) = 0 := by
    refine (((reg x).mul (polynomial (const (d z)))).add
      ((reg z).mul (polynomial (const (-d x))))).atTwo (const 0) ?_
    intro s hs he
    have h := flat (mixedTable M K t s hs he)
    have av (u : ∀ i, V i) : mix (mixedTable M K t s hs he) {t} A B u = a u s := by
      unfold mix a
      rw [← insert_empty_eq t,sum_off_insert (notMem_empty t),off_empty,sum_singleton,law]
      apply sum_congr rfl
      intro v _
      unfold b
      split
      · rfl
      · rw [insert_empty_eq,keep s hs he B {t} _ (by simp) (by assumption)]
    rw [av,av,law,keep s hs he B (insert t A) z (by simp) (by rwa [et]),
      keep s hs he B (insert t A) x (by simp) ne] at h
    change a x s * d z + a z s * (-d x) = 0
    rw [mul_neg,← sub_eq_add_neg]
    exact sub_eq_zero.mpr h
  rw [fin,fin,marg_congr _ B eb,mul_neg,← sub_eq_add_neg] at e
  exact mul_left_cancel₀ (Shape38Aux.nonzeroDo M w x (W := B) (fun h => (tb h).elim))
    (sub_eq_zero.mp e)

private theorem flat_a (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (weak : Weak G H A B t a)
    (sub : J.Sub G) (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i)
    (aa : a ∈ A) : DSep J B {a} (insert t A \ {a}) := by
  have d := disjoint_insert_left.mpr ⟨tb,ab⟩
  apply flat_sep (mem_insert_of_mem aa) d
  intro M x u e
  have ne := ne_of_mem_of_not_mem aa ta
  have et := e t ne.symm
  have eb (i) (hi : i ∈ B) := e i (ne_of_mem_of_not_mem hi (disjoint_left.mp ab aa))
  let w := Function.update x t (if x t = 0 then (1 : Fin 4) else 0)
  have nw : x t ≠ w t := by simp [w]; split <;> omega
  have eq : cond M.joint B (insert t A) u = cond M.joint B (insert t A) x := by
    apply rare_flat (sub_ac hG sub) M ta tb x u w nw et eb
    intro L
    have h := weak_bias hG ta tb ab ha ne weak sub inside sink L e
    have f (x : State n) : bias L A B t x =
        (mix L {t} A B x / cond L.joint B (insert t A) x) / marg L.joint {t} x := by
      rw [bias, wt_mix, cond,cond,union_comm A {t},singleton_union,union_insert,union_comm B A]
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring
    rw [f,f,marg_congr L.joint {t} (z := u) (z' := x) (by simpa using et)] at h
    exact (div_eq_div_iff
      (div_pos (positive_margin _ _ _) (positive_margin _ _ _)).ne'
      (div_pos (positive_margin _ _ _) (positive_margin _ _ _)).ne').mp
        (by
          rw [div_eq_mul_inv,div_eq_mul_inv _ (marg L.joint {t} x)] at h
          exact mul_right_cancel₀ (inv_ne_zero (massPos L _ _)) h)
  rw [cond,union_insert,union_comm B A] at eq
  rw [cond,union_insert,union_comm B A] at eq
  rw [marg_congr _ B eb, mul_div_right_comm, mul_div_right_comm (marg _ _ u)]
  congr 1
  simpa only [inv_div,insert_union] using (congrArg Inv.inv eq).symm
end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

/-- A connected component of ancestral families meeting the outcome
region cannot contain inputs from both A and B. A B component also
cannot read the treatment. -/
private theorem band_pure (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (hh : h ∈ ancestors G V) (ht : h ∈ canopy G V y) :
    Disjoint (scope G (band G V h)) (R 3) ∨
    Disjoint (scope G (band G V h)) (insert t (R 2)) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨N,en⟩ := band_net t hh ht
  have non : (N.H ∩ V).Nonempty := by
    rw [← cut_anc] at hh
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hh
    have b (i) (r : Reach (under G V) h i) (q : Reach (under G V) i v) : Clan G V h i := by
      induction r with
      | refl => exact clan_self
      | tail _ e ih =>
        exact (clan_edge ((mem_ancestors_iff_reaches _ _ _).mpr
          ⟨v,hv,reach_mono (sub_under _ _) q⟩) (mem_sdiff.mp e).1 (mem_sdiff.mp e).2).mp (ih (q.head e))
    rw [en]
    exact ⟨v,mem_inter.mpr ⟨mem_union_right _ (in_band.mpr (b _ p .refl)),hv⟩⟩
  subst V
  obtain ⟨a,h1,weak⟩ := weak_exists hG hr hv N non
  obtain ⟨ah,av⟩ := mem_inter.mp h1
  have ne : a ≠ t := by rintro rfl; exact weak_t hG ta tb ah weak
  rw [en] at ah
  have ha := (mem_union.mp ah).resolve_left (fun h => hidden_top ny h av)
  let E := band G (insert t (R 2 ∪ R 3)) h
  let J : Graph (Fin n) := fun i => if i ∈ E then G i \ {a} else ∅
  have keep (i) (hi : i ∈ E) (p) (e : p ∈ G i) (n : p ≠ a) : p ∈ J i := by simp [J,hi,e,n]
  have s : J.Sub G := by intro i; unfold J; split; exact sdiff_subset; exact empty_subset _
  have ins : ∀ i j, j ∈ J i → i ∈ N.H := by
    intro i j e; rw [en]; apply mem_union_right; by_contra ni; simp [J,show i ∉ E from ni] at e
  have sink : ∀ i, a ∉ J i := by intro i; unfold J; split <;> simp
  have ah' : a ∈ N.H := by rw [en]; exact ah
  have aa := (mem_insert.mp av).resolve_left ne

  rcases mem_union.mp aa with ia|bb
  · left
    have dj := disjoint_insert_left.mpr ⟨tb,ab⟩
    refine band_no hh ha av (by simp) (dj.symm.mono_right sdiff_subset)
      (disjoint_left.mp ab ia) ?_ keep (flat_a hG ta tb ab ah' weak s ins sink ia)
    ext i
    have : i = a → i ∈ R 2 := by rintro rfl; exact ia
    simp only [mem_union,mem_singleton,mem_insert,mem_sdiff]; clear * - this t; tauto
  right
  have aa : a ∈ R 2 ∪ R 3 := mem_union_right _ bb
  have ft := flat_t hG ta tb ab ah' weak s ins sink bb
  have ds : Disjoint (scope G E) {t} := by
    refine band_no hh ha av (by simp) (by simp [ta,tb]) (by simp [ne]) ?_ keep ft
    ext i
    have : i = a → i ∈ R 2 ∪ R 3 := by rintro rfl; exact aa
    clear * - this t
    simp only [mem_union,mem_singleton,mem_insert,mem_sdiff] at this ⊢
    tauto
  have nt : t ∉ scope G E := disjoint_singleton_right.mp ds
  have ts (i) : t ∉ J i := by
    intro h
    have hi : i ∈ E := by by_contra k; simp [J,k] at h
    exact nt (in_scope.mpr ⟨i,hi,mem_insert_of_mem (s i h)⟩)
  have tr : J t = ∅ := ite_eq_right (fun h => nt (self_scope h))
  have dj := disjoint_insert_left.mpr ⟨tb,ab⟩
  refine band_no hh ha av (by simp) (dj.mono_right sdiff_subset) (disjoint_right.mp dj bb)
    ?_ keep (flat_both hG ta tb ab ah' weak s ins sink bb ts tr)
  ext i
  have : i = a → i ∈ R 3 := by rintro rfl; exact bb
  simp only [mem_union,mem_singleton,mem_insert,mem_sdiff]; clear * - this t; tauto

end

section
open SetTools.Binary
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y b : Fin n} {A B H X Z S : Finset (Fin n)}

private def mean (M : Net G) (A : Finset (Fin n)) (t : Fin n) (x : Vec n 2) :=
  ∑ z ∈ off A x, cond M.joint A {t} z * cond M.joint {t} A z

private theorem mean_eq (M : Net G) (ta : t ∉ A) {x u : Vec n 2} (e : u t = x t) :
    mean M A t u = mean M A t x := by
  have aux (S : Finset (Fin n)) (s : S ⊆ A) (f : Vec n 2 → ℝ)
      (h : ∀ x z : Vec n 2, (∀ i ∈ insert t S, x i = z i) → f x = f z)
      (x z : Vec n 2) (eq : ∀ i ∈ insert t S \ S, x i = z i) :
      ∑ w ∈ off S x, f w = ∑ w ∈ off S z, f w := by
    induction S using Finset.induction_on generalizing x z f with
    | empty => simpa only [sdiff_empty,off_empty,sum_singleton] using h x z (by simpa using eq)
    | @insert i U hi ih =>
      rw [sum_off_insert hi,sum_off_insert hi]
      rw [sum_comm,sum_comm (s := off U z)]
      refine sum_congr rfl fun v _ => ih ((subset_insert _ _).trans s)
        (fun w => f (Function.update w i v)) ?_ _ _ ?_
      · intro l r he
        apply h
        intro j hj
        by_cases ji : j = i
        · subst j; simp
        rw [Function.update_of_ne ji,Function.update_of_ne ji,he j (by simpa [ji] using hj)]
      intro j hj
      by_cases ji : j = i
      · subst j
        have : i = t := (mem_insert.mp (mem_sdiff.mp hj).1).resolve_right hi
        exact (ta (this ▸ s (mem_insert_self _ _))).elim
      exact eq j (by simpa [ji] using hj)
  apply aux A Subset.rfl _ _ _ _ (by simpa [ta] using e)
  intro x z he
  rw [cond_congr M.joint A {t} (z := x) (z' := z) (by rwa [union_comm,singleton_union]),
    cond_congr M.joint {t} A (z := x) (z' := z) (by rwa [singleton_union])]

private theorem mean_ge (hg : Acyclic G) (M : Net G) (ta : t ∉ A)
    (x : Vec n 2) :
    marg M.joint {t} x ≤ mean M A t x := by
  let p := marg M.joint {t} x
  let L := off A x
  let f (z) := cond M.joint {t} A z
  let g (z) := cond M.joint A {t} z
  let m (z) := marg M.joint A z
  have g1 : ∑ z ∈ L, g z = 1 := normalized M (disjoint_singleton_right.mpr ta) x
  have m1 : ∑ z ∈ L, m z = 1 := by
    have e := IdTheory.Discovered.Shape39.sum_marg_set M.joint (S := A) (K := ∅) (by simp) x
    rw [union_empty,marg_empty,← M.doJoint_empty x,M.sum_doJoint hg,M.doJoint_empty] at e
    exact e
  have bay (z) (hz : z ∈ L) : m z * f z = g z * p := by
    unfold m f g p
    rw [cond,cond,union_comm {t},marg_congr M.joint {t}
      (agree_off hz (disjoint_singleton_right.mpr ta)),
      mul_div_cancel₀ _ (massPos _ _ _),div_mul_cancel₀ _ (massPos _ _ _)]
  have zero : 0 ≤ (∑ z ∈ L, m z * (f z - p)^2) := sum_nonneg fun z _ =>
    mul_nonneg (positive_margin M _ _).le (sq_nonneg _)
  have eq : (∑ z ∈ L, m z * (f z - p)^2) = (mean M A t x - p) * p := by
    have u (z) (hz : z ∈ L) : m z * (f z - p)^2 =
        g z * f z * p - g z * (2*p^2) + m z * p^2 := by
      rw [show m z * (f z - p)^2 = m z*f z * (f z-2*p) + m z*p^2 by ring,bay _ hz]
      ring
    rw [sum_congr rfl u,sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,← sum_mul,
      g1,m1]
    change mean M A t x * p - _ + _ = _
    ring
  rw [eq] at zero
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left zero (positive_margin M _ _))

/-- On the B side the hidden parents of a marked B variable can be
retained in the test. The resulting law is a convex combination of
the ordinary marginal and the conditional given treatment. -/
private theorem residual_hidden (hg : Acyclic G) (M : Net G)
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (dz : Disjoint Z (insert t (A ∪ B)))
    (sep : DSep G Z (insert t A) B) (xb : X ⊆ B) (x : Vec n 2) :
    (1 - marg M.joint {t} x) *
      marg (fun w => M.joint w * bias M A B t w) (insert t (Z ∪ X)) x =
    (1 - mean M A t x) * marg M.joint (Z ∪ X) x +
      (mean M A t x - marg M.joint {t} x) * cond M.joint (Z ∪ X) {t} x := by
  let V := insert t (A ∪ B)
  let L := B \ X
  have lb : L ⊆ B := sdiff_subset
  have lx : Disjoint L X := disjoint_sdiff_self_left
  have lz := (dz.symm.mono_left (show B ⊆ V from subset_union_right.trans (subset_insert _ _))).mono_left lb
  have lt : t ∉ L := fun h => tb (lb h)
  have d : Disjoint L (Z ∪ X) := disjoint_union_right.mpr ⟨lz,lx⟩
  have da : Disjoint A (insert t (Z ∪ B)) :=
    disjoint_insert_right.mpr ⟨ta,disjoint_union_right.mpr ⟨dz.symm.mono_left
      (subset_union_left.trans (subset_insert _ _)),ab⟩⟩
  have e : L ∪ (Z ∪ X) = Z ∪ B := by rw [union_left_comm,sdiff_union_of_subset xb]
  have et : L ∪ insert t (Z ∪ X) = insert t (Z ∪ B) := by rw [union_insert,e]
  have ea : A ∪ insert t (Z ∪ B) = Z ∪ V := by rw [union_insert,union_left_comm,union_insert]
  have ev : insert t A ∪ B = V := insert_union _ _ _
  have mk := globalMarkov hg M sep
  rw [ev] at mk
  have mt := globalMarkov hg M (sep_left sep.symm (singleton_subset_iff.mpr (mem_insert_self _ _))).symm
  have reduce (z : Vec n 2) :
      marg (fun w => M.joint w * bias M A B t w) (Z ∪ V) z =
        cond M.joint Z B z * wt M.joint A B t z := by
    rw [← mk,cond]
    rw [marg_eq_agree,sum_congr rfl (fun w hw => congrArg (M.joint w * ·)
      (show bias M A B t w = bias M A B t z from by
        have g (i) (hi : i ∈ V) := mem_agree.mp hw i (mem_union_right Z hi)
        rw [bias,bias,wt_congr _ t g,marg_congr M.joint V g])),← sum_mul,← marg_eq_agree]
    unfold bias V
    ring
  have inner (z : Vec n 2) :
      marg (fun w => M.joint w * bias M A B t w) (insert t (Z ∪ B)) z =
        cond M.joint Z B z * ∑ w ∈ off A z, wt M.joint A B t w := by
    rw [← Shape39.sum_marg_set _ da,ea,mul_sum]
    exact sum_congr rfl fun w hw => by
      rw [reduce,fixed_cond M (disjoint_of_subset_right (subset_insert _ _) da) hw]
  have eq (z : Vec n 2) (hz : z ∈ off L x) :
      (1 - marg M.joint {t} x) *
        marg (fun w => M.joint w * bias M A B t w) (insert t (Z ∪ B)) z =
      (1 - mean M A t x) * marg M.joint (Z ∪ B) z +
        (mean M A t x - marg M.joint {t} x) *
          (marg M.joint (insert t (Z ∪ B)) z / marg M.joint {t} x) := by
    have g := agree_off hz (disjoint_singleton_right.mpr lt)
    rw [inner,← mean_eq M ta (g t (mem_singleton_self t)),← marg_congr M.joint {t} g]
    have r := average_residual hg M ta tb ab z
    have p : cond M.joint Z B z * marg M.joint B z = marg M.joint (Z ∪ B) z :=
      div_mul_cancel₀ _ (massPos _ _ _)
    have q : cond M.joint Z B z * cond M.joint B {t} z =
        marg M.joint (insert t (Z ∪ B)) z / marg M.joint {t} z := by
      rw [← mt,cond,cond,union_comm B {t},div_mul_div_cancel₀ (massPos _ _ _),
        singleton_union,union_insert]
    rw [← p,← q]
    unfold mean
    linarith only [congrArg (cond M.joint Z B z * ·) r]
  rw [← Shape39.sum_marg_set _ (disjoint_insert_right.mpr ⟨lt,d⟩),et,mul_sum,
    sum_congr rfl eq,sum_add_distrib,← mul_sum,← mul_sum,← sum_div,← et,← e,
    Shape39.sum_marg_set _ d,Shape39.sum_marg_set _ (disjoint_insert_right.mpr ⟨lt,d⟩),
    cond,union_comm _ {t},singleton_union]

end

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y b j h p c : Fin n} {A B X V : Finset (Fin n)}

private theorem anc_mono {J : Graph (Fin n)} {S U : Finset (Fin n)}
    (s : J.Sub G) (e : S ⊆ U) : ancestors J S ⊆ ancestors G U := by
  intro i hi
  obtain ⟨v,hv,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,e hv,reach_mono s r⟩

private def RootB (G : Graph (Fin n)) (V : Finset (Fin n)) (y t : Fin n)
    (A : Finset (Fin n)) (h : Fin n) :=
  h ∈ canopy G V y ∧ h ∈ ancestors G V ∧
    Disjoint (scope G (band G V h)) (insert t A)

private def Fixed (G : Graph (Fin n)) (V : Finset (Fin n)) (y : Fin n)
    (B : Finset (Fin n)) (c : Fin n) :=
  ∃ h ∈ canopy G V y, h ∈ ancestors G V ∧
    Disjoint (scope G (band G V h)) B ∧ c ∈ band G V h

end

section
variable {n : ℕ} {G J : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y b j h p c : Fin n} {A B X V D U : Finset (Fin n)}

private theorem fixed_free (f : Fixed G V y B c) (e : p ∈ insert c (G c)) : p ∉ B := by
  obtain ⟨_,_,_,d,hc⟩ := f
  exact disjoint_left.mp d (in_scope.mpr ⟨_,hc,e⟩)

private theorem fixed_edge (hc : c ∈ ancestors G V) (e : p ∈ G c) (nv : p ∉ V) :
    Fixed G V y B p ↔ Fixed G V y B c := by
  unfold Fixed; simp only [in_band,clan_edge hc e nv]

end
section
variable {n m : ℕ} {G J : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y b i j a : Fin n} {A B X V D U : Finset (Fin n)}
private theorem raw_moment (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (sj : J.Sub G)
    (M : Model J (fun _ => Fin m)) (x : Vec n m)
    (S : Finset (Fin n)) (cov : S ⊆ scope G (canopy G V y)) :
    (∑ z ∈ off (R 2 ∪ R 3) x, wt M.joint (R 2) (R 3) t z * probAt M.joint S x V z) =
      marg (M.doJoint {t} x) S x := by
  classical
  let H := canopy G V y
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨N,en⟩ := top_net G V t y ∅ (by simp) (by simp)
  rw [union_empty] at en
  have avoid (i) (hi : i ∈ N.H) := hidden_top ny (show i ∈ canopy G V y from en ▸ hi)
  let K (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ S, j ∈ insert i (G i) → w j = x j then 1 else 0
  have loc (i w z) (h : ∀ j ∈ insert i (G i), w j = z j) : K i w = K i z := by
    unfold K; congr 1
    exact propext (forall₂_congr fun j _ => forall_congr' fun e => by rw [h _ e])
  let P : Test G := ⟨m,M.lift sj,x,K,loc,by intro i w; unfold K; split <;> simp⟩
  have pe (f : Vec n m → ℝ) (w : Vec n m) :
      f w * (∏ i ∈ N.H, K i w) = restricted f (S) x w := by
    unfold restricted
    split
    next h => rw [prod_eq_one (fun i _ => show K i w = 1 from ite_eq_left fun j hj _ => h j hj),mul_one]
    next h =>
      obtain ⟨i,hi,ne⟩ : ∃ i ∈ S, w i ≠ x i := by
        by_contra hn; exact h fun i hi => by_contra fun ne => hn ⟨i,hi,ne⟩
      obtain ⟨c,hc,e⟩ := in_scope.mp (cov hi)
      rw [prod_eq_zero (show c ∈ N.H by rw [en]; exact hc)
        (show K c w = 0 from ite_eq_right fun g => ne (g i hi e)),mul_zero]
  have et : t ∉ N.H := fun h => avoid _ h (by simp [ev])
  subst V
  have k := tensor_reduction hG hr hv N
    (fun a ha => (avoid a (mem_inter.mp ha).1 (mem_inter.mp ha).2).elim) P
  rw [ite_eq_right et] at k
  have eq (f : Vec n m → ℝ) : (fun w => f w * ∏ i ∈ N.H, K i w) =
      restricted f S x := funext (pe f)
  change (∑ z ∈ off (R 2 ∪ R 3) x, wt M.joint (R 2) (R 3) t z *
    (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w)
      (insert t (R 2 ∪ R 3)) z / _)) =
      ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w at k
  rw [eq,eq] at k
  exact k.trans (by rw [marg,sum_filter]; apply sum_congr rfl; intro w _; unfold restricted; split_ifs <;> rfl)

private theorem pair_moment (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (sj : J.Sub G)
    (M : Model J (fun _ => Fin 4)) (x : State n)
    (X Y : Finset (Fin n)) (cov : X ∪ Y ⊆ scope G (canopy G V y))
    (isot : DSep J {t} (R 3) ∅)
    (one : X ⊆ V ∨ Y ⊆ V)
    (hx : X ⊆ insert t (R 2) ∨ (Disjoint X V ∧ DSep J X (R 3) (insert t (R 2))))
    (hy : Y ⊆ R 3 ∨ (Disjoint Y V ∧ DSep J Y (insert t (R 2)) (R 3))) :
    marg (M.doJoint {t} x) (X ∪ Y) x =
      cond M.joint X {t} x * marg M.joint Y x := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have test : (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) {t} z *
      (cond M.joint (R 3) ∅ z * probAt M.joint (X ∪ Y) x V z)) =
      marg (M.doJoint {t} x) (X ∪ Y) x := by
    rw [← raw_moment hG hr hv ev sj M x _ cov]
    apply sum_congr rfl
    intro z _
    rw [wt_mix,mix_marginal M (sub_ac hG sj) (disjoint_singleton_left.mpr ta)
      (disjoint_singleton_left.mpr tb) (Or.inr isot),mul_assoc]
  have ac := sub_ac hG sj
  have u : V = insert t (R 2) ∪ R 3 := by rw [ev,insert_union]
  have ex (z) : probAt M.joint X x V z = probAt M.joint X x (insert t (R 2)) z := by
    rw [u,union_comm]; apply event_less ac _ (D := R 3)
    simpa only [← union_comm (insert t (R 2)), ← u] using hx
  have ey (z) : probAt M.joint Y x V z = probAt M.joint Y x (R 3) z := by
    rw [u]; apply event_less ac _ (D := insert t (R 2))
    rwa [← u]
  have norm (z) : marg M.joint ∅ z = 1 := by rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint ac]
  have pair (z) : cond M.joint (R 2) {t} z * (cond M.joint (R 3) ∅ z *
      probAt M.joint (X ∪ Y) x V z) =
      marg (restricted M.joint X x) (R 2 ∪ {t}) z / marg M.joint {t} z *
      marg (restricted M.joint Y x) (R 3) z := by
    rw [event_product _ _ _ _ _ _ one,ex,ey,probAt,probAt,cond,cond,union_empty,norm,div_one,
      union_comm (R 2),singleton_union]
    rw [mul_left_comm (marg M.joint (R 3) z),mul_div_cancel₀ _ (positive_margin _ _ _).ne',← mul_assoc,mul_comm (_ / _) (_ / _),div_mul_div_cancel₀ (positive_margin _ _ _).ne']
  rw [← test,split_sum ab]
  simp only [pair]
  have eq (z : State n) :
      (∑ w ∈ off (R 2) z, marg (restricted M.joint X x) (R 2 ∪ {t}) w /
        marg M.joint {t} w * marg (restricted M.joint Y x) (R 3) w) =
      marg (restricted M.joint X x) {t} z / marg M.joint {t} z * marg (restricted M.joint Y x) (R 3) z := by
    rw [← sum_marg_set (restricted M.joint X x) (show Disjoint (R 2) {t} by simp [ta]) z,
      sum_div,sum_mul]
    apply sum_congr rfl
    intro w hw
    simp only [off,mem_filter] at hw
    rw [marg_congr M.joint {t} (z := w) (z' := z) (by simpa using hw.2 _ ta),
      marg_congr (restricted M.joint Y x) (R 3) (z := w) (z' := z)
        (fun i hi => hw.2 i (disjoint_right.mp ab hi))]
  simp only [eq]
  have ex' : marg (restricted M.joint X x) {t} x = marg M.joint (X ∪ {t}) x := by
    simp only [marg,sum_filter,restricted,forall_mem_union]; apply sum_congr rfl; intro w _
    split_ifs <;> tauto
  have sy : ∑ z ∈ off (R 3) x, marg (restricted M.joint Y x) (R 3) z = marg M.joint Y x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint Y x) (show Disjoint (R 3) ∅ by simp) x
  rw [cond,← ex',← sy,mul_sum]
  apply sum_congr rfl; intro z hz
  simp only [off,mem_filter] at hz
  have zt : ∀ i ∈ ({t} : Finset _), z i = x i := by simpa using hz.2 _ tb
  rw [marg_congr _ _ zt,marg_congr M.joint {t} zt]


private theorem a_moment (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (sj : J.Sub G)
    (M : Model J (fun _ => Fin 4)) (x : State n)
    (cov : X ⊆ scope G (canopy G V y))
    (hx : X ⊆ insert t (R 2) ∨ (Disjoint X V ∧ DSep J X (R 3) (insert t (R 2)))) :
    marg (M.doJoint {t} x) X x = cond M.joint X {t} x := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  have e (z) : probAt M.joint X x V z = probAt M.joint X x (insert t (R 2)) z := by
    have u : V = insert t (R 2) ∪ R 3 := by rw [ev,insert_union]
    rw [u,union_comm]; apply event_less (sub_ac hg sj) _ (D := R 3)
    simpa only [← union_comm (insert t (R 2)), ← u] using hx
  rw [← raw_moment hg hr hv ev sj M x X cov,union_comm (R 2),Shape39.split_sum ab.symm]
  have ex : marg (restricted M.joint X x) {t} x = marg M.joint (X ∪ {t}) x := by
    simp only [marg,sum_filter,restricted,forall_mem_union]; apply sum_congr rfl; intro w _
    split_ifs <;> tauto
  rw [cond,← ex,← Shape39.sum_marg_set _ (disjoint_singleton_right.mpr ta),sum_div]
  apply sum_congr rfl
  intro z hz
  have ad : Disjoint (R 3) (insert t (R 2)) := disjoint_insert_right.mpr ⟨tb,ab.symm⟩
  have f (w) (hw : w ∈ off (R 3) z) : probAt M.joint X x V w =
      probAt M.joint X x (insert t (R 2)) z := by
    rw [e,probAt,probAt,marg_congr _ _ (agree_off hw ad),marg_congr M.joint _ (agree_off hw ad)]
  rw [sum_congr rfl (fun w hw => congrArg (wt M.joint (R 2) (R 3) t w * ·) (f _ hw)),
    ← sum_mul,wt_sumB M tb ab ta,cond,probAt,union_comm (R 2) {t},singleton_union,
    ← marg_congr M.joint _ (agree_off hz (disjoint_singleton_right.mpr ta)),
    mul_comm,div_mul_div_cancel₀ (massPos M _ _)]

open SetTools.Binary
private theorem b_moment (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (ha : ¬ DSep G {t} (R 2) ∅)
    (ev : V = insert t (R 2 ∪ R 3))
    (cov : X ⊆ scope G (canopy G V y))
    (dx : Disjoint X V) (sx : DSep G X (insert t (R 2)) (R 3)) :
    DSep G {t} X ∅ := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  have tx : t ∉ X := disjoint_right.mp dx (by simp [ev])
  have ax : Disjoint (R 2) X := dx.symm.mono_left (by rw [ev]; exact subset_union_left.trans (subset_insert _ _))
  apply average_separation hg ta tx ax ha
  intro M x
  have r := average_residual hg M ta tx ax x
  have q := residual_hidden hg M ta tb ab (ev ▸ dx) sx (empty_subset _) x
  rw [union_empty] at q
  have e : marg (fun w => M.joint w * bias M (R 2) (R 3) t w) (insert t X) x =
      marg (M.doJoint {t} x) X x := by
    rw [← raw_moment hg hr hv ev (fun _ => Subset.rfl) M x X cov]
    let P := fun w => M.joint w * bias M (R 2) (R 3) t w
    have u : marg (restricted P X x) {t} x = marg P (insert t X) x := by
      simp only [marg,sum_filter,restricted,forall_mem_insert,mem_singleton,forall_eq]
      apply sum_congr rfl; intro w _; split_ifs <;> tauto
    change marg P _ _ = _
    rw [← u,← Shape39.sum_marg_set _ (disjoint_singleton_right.mpr (by simp [ta,tb] : t ∉ R 2 ∪ R 3)),
      union_comm _ {t},singleton_union,← ev]
    apply sum_congr rfl
    intro z hz
    rw [probAt,marg_eq_agree,sum_congr rfl (fun w hw =>
       show restricted P X x w = restricted M.joint X x w * bias M (R 2) (R 3) t z from by
         have f (i) (hi : i ∈ V) := mem_agree.mp hw i hi
         unfold restricted P; split
         · rw [ev] at f
           rw [bias,bias,wt_congr _ t f,marg_congr M.joint _ f]
         rw [zero_mul]),← sum_mul,← marg_eq_agree,ev,bias]
    ring
  rw [e] at q
  have l : marg M.joint {t} x < 1 := by
    have a := binary_posterior_lt_one M (notMem_empty t) x
    rw [cond,union_empty,marg_empty,← M.doJoint_empty x,M.sum_doJoint hg,div_one,M.doJoint_empty] at a
    exact a
  apply mul_left_cancel₀ (sub_ne_zero.mpr l.ne')
  unfold mean at q
  linarith only [r,q]
end
section
variable {n : ℕ} {G J : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y b i j a h : Fin n} {A B X V D U : Finset (Fin n)}

private theorem side_sep {Y Z : Finset (Fin n)}
    (ev : V = Y ∪ Z) (hh : h ∈ ancestors G V) (hi : i ∈ band G V h)
    (nv : i ∉ V) (d : Disjoint (scope G (band G V h)) Y) :
    DSep G {i} Y Z := by
  apply sep_coloring (fun p => p ∈ band G V h ∧ p ∉ V)
  · intro p hp; obtain rfl := mem_singleton.mp hp; exact ⟨hi,nv⟩
  · exact fun p hp f => disjoint_left.mp d (self_scope f.1) hp
  rw [union_assoc,← ev]
  intro c hc p hp np q hq nq
  have ac : c ∈ ancestors G V := by
    obtain ⟨v,hv,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    rcases mem_union.mp hv with s|s
    · obtain rfl := mem_singleton.mp s
      obtain ⟨z,hz,l⟩ := (mem_ancestors_iff_reaches _ _ _).mp (clan_sub hh (in_band.mp hi))
      exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨z,hz,r.trans l⟩
    exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,s,r⟩
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ Z) :
      (k ∈ band G V h ∧ k ∉ V) ↔ c ∈ band G V h := by
    have f (z : c ∈ band G V h) : k ∉ V := by
      rw [ev]; exact fun kv => disjoint_left.mp d (in_scope.mpr ⟨_,z,hk⟩)
        ((mem_union.mp kv).resolve_right nk)
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun z => ⟨z,f z⟩⟩
    simp only [in_band] at f ⊢
    exact ⟨fun z => (clan_edge ac e z.2).mp z.1,fun z => ⟨(clan_edge ac e (f z)).mpr z,f z⟩⟩
  exact (aux _ hp np).trans (aux _ hq nq).symm

private def Red (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (A : Finset (Fin n)) (i : Fin n) :=
  ∃ v ∈ A, Tip G V y v ∧ Reach (under G {t}) i v
private def Blue (G : Graph (Fin n)) (V : Finset (Fin n)) (y : Fin n)
    (B : Finset (Fin n)) (i : Fin n) :=
  ∃ v ∈ B, Tip G V y v ∧ Reach G i v
private def Core (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (A B : Finset (Fin n)) (i : Fin n) :=
  Reach G i t ∨ Red G V t y A i ∨ Blue G V y B i

private structure Colors (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (A B : Finset (Fin n)) : Prop where
  ra : ∀ i, Red G V t y A i → ¬ Reach G i t ∧ ¬ Blue G V y B i
  bt : ∀ i, Blue G V y B i → ¬ Reach G i t
  top : ∀ i ∈ canopy G V y, ¬ Reach G i t
  fix : ∀ i ∈ canopy G V y, Fixed G V y B i → ¬ Blue G V y B i
  root : ∀ i, RootB G V y t A i → ¬ Red G V t y A i

private theorem a_clean (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3))
    (cov : i ∈ scope G (canopy G V y)) (it : i ≠ t)
    (hx : i ∈ R 2 ∨ (i ∉ V ∧ DSep G {i} (R 3) (insert t (R 2))))
    (p : Reach (under G {t}) a i) : ¬ Reach G a t := by
  let J := under G {t}
  have sj := sub_under G {t}
  have ac := sub_ac hg sj
  intro q
  obtain ⟨r,rank⟩ := id hg
  have u := reach_under_of_rank rank {t} q (fun j hj => Or.inl (by rw [mem_singleton.mp hj]))
  apply clash ac _ it p u
  intro M x
  have e := a_moment hg hr hv ev sj M x (singleton_subset_iff.mpr cov)
    (hx.imp (fun h => singleton_subset_iff.mpr (mem_insert_of_mem h))
      (fun h => ⟨disjoint_singleton_left.mpr h.1,sep_subgraph sj h.2⟩))
  rw [action_sink ac M (by intro i; simp [under]) (by simp [it.symm])] at e
  rw [e,cond,div_mul_cancel₀ _ (massPos M _ _)]

private theorem apart_sources (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3))
    (ci : i ∈ scope G (canopy G V y)) (it : i ≠ t)
    (cj : j ∈ scope G (canopy G V y)) (jt : j ≠ t) (ne : i ≠ j)
    (one : i ∈ V ∨ j ∈ V)
    (hx : i ∈ R 2 ∨ (i ∉ V ∧ DSep G {i} (R 3) (insert t (R 2))))
    (hy : j ∈ R 3 ∨ (j ∉ V ∧ DSep G {j} (insert t (R 2)) (R 3)))
    (p : Reach (under G {t}) a i) (q : Reach (under G {t}) a j) : False := by
  let J := bar (under G {t}) {t}
  have sj : J.Sub G := fun k => (bar_subgraph _ k).trans (sub_under G _ k)
  have ac := sub_ac hg sj
  have sink (i) : t ∉ J i := fun h => (mem_sdiff.mp (bar_subgraph (G := under G {t}) {t} _ h)).2 (mem_singleton_self _)
  have iso (S) (h : t ∉ S) : DSep J {t} S ∅ := by
    apply sep_coloring (· = t)
    · exact fun _ he => mem_singleton.mp he
    · exact fun _ he => ne_of_mem_of_not_mem he h
    intro c _ i hi _ j hj _
    have f (u) (hu : u ∈ insert c (J c)) : u = t ↔ c = t := by
      rcases mem_insert.mp hu with rfl|e
      · rfl
      exact iff_of_false (ne_of_mem_of_not_mem e (sink c)) (by rintro rfl; simp [J,bar] at e)
    exact (f _ hi).trans (f _ hj).symm
  have lift {u v} (nv : v ≠ t) (r : Reach (under G {t}) u v) : Reach J u v := by
    induction r with
    | refl => exact .refl
    | @tail k l _ e ih =>
      exact (ih (fun h => (mem_sdiff.mp e).2 (by simp [h]))).tail (by simpa [J,bar,nv] using e)
  apply clash ac _ ne (lift it p) (lift jt q)
  intro M x
  have g := pair_moment hg hr hv ev sj M x {i} {j} (union_subset (singleton_subset_iff.mpr ci) (singleton_subset_iff.mpr cj))
    (iso _ (apart hr).2.2.1) (by simpa using one)
    (hx.imp (fun h => singleton_subset_iff.mpr (mem_insert_of_mem h))
      (fun h => ⟨disjoint_singleton_left.mpr h.1,sep_subgraph sj h.2⟩))
    (hy.imp singleton_subset_iff.mpr (fun h => ⟨disjoint_singleton_left.mpr h.1,sep_subgraph sj h.2⟩))
  have z := globalMarkov ac M (iso {i} (by simp [it.symm])).symm x
  rw [union_empty,cond,cond,union_empty,marg_empty,← M.doJoint_empty x,M.sum_doJoint ac,div_one,M.doJoint_empty] at z
  rwa [action_sink ac M sink (by simp [it.symm,jt.symm]),cond,z] at g
end
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y b i j a h : Fin n} {A B X V D U : Finset (Fin n)}

private theorem get_colors (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (ha : ¬ DSep G {t} (R 2) ∅)
    (ev : V = insert t (R 2 ∪ R 3)) : Colors G V t y (R 2) (R 3) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  have tv : t ∈ V := by simp [ev]
  have bs (j) (jb : j ∈ R 3) (tj : Tip G V y j) : DSep G {t} {j} ∅ := by
    apply boundary_separation hg hr hv ha (singleton_subset_iff.mpr jb)
    intro i hi
    obtain rfl := mem_singleton.mp hi
    rw [← ev]; exact tj.2
  have nt (i) (u : Blue G V y (R 3) i) : ¬ Reach G i t := by
    obtain ⟨j,jb,tj,q⟩ := u
    exact fun p => not_sep_of_common_source G G (fun _ => Subset.rfl) t j ∅
      (notMem_empty _) (notMem_empty _) (fun _ _ _ => notMem_empty _) i p q (bs _ jb tj)
  have pair (i) (si : i ∈ scope G (canopy G V y)) (it : i ≠ t)
      (hx : i ∈ R 2 ∨ (i ∉ V ∧ DSep G {i} (R 3) (insert t (R 2))))
      (a) (p : Reach (under G {t}) a i) : ¬ Blue G V y (R 3) a := by
    rintro ⟨j,jb,tj,q⟩
    have ne : i ≠ j := hx.elim (fun m => ne_of_mem_of_not_mem m (disjoint_right.mp ab jb))
      (fun m => (ne_of_mem_of_not_mem tj.1 m.1).symm)
    rcases reach_under_or_through {t} q with r|⟨u,hu,r,_⟩
    · exact apart_sources hg hr hv ev si it (tip_scope tj) (ne_of_mem_of_not_mem jb tb)
        ne (Or.inr tj.1) hx (Or.inl jb) p r
    exact nt _ ⟨j,jb,tj,q⟩ (mem_singleton.mp hu ▸ r)
  have fx (i) (hi : i ∈ canopy G V y) (f : Fixed G V y (R 3) i) :
      i ∉ V ∧ DSep G {i} (R 3) (insert t (R 2)) := by
    obtain ⟨_,_,hh,d,u⟩ := f
    exact ⟨hidden_top ny hi,side_sep (by rw [ev,union_insert,union_comm (R 3)]) hh u (hidden_top ny hi) d⟩
  have bx (i) (r : RootB G V y t (R 2) i) :
      i ∉ V ∧ DSep G {i} (insert t (R 2)) (R 3) := by
    exact ⟨hidden_top ny r.1,side_sep (by rw [ev,insert_union]) r.2.1 (in_band.mpr clan_self)
      (hidden_top ny r.1) r.2.2⟩
  refine ⟨?_,nt,?_,?_,?_⟩
  · rintro a ⟨i,ia,ti,p⟩
    have ne := ne_of_mem_of_not_mem ia ta
    exact ⟨a_clean hg hr hv ev (tip_scope ti) ne (Or.inl ia) p,
      pair i (tip_scope ti) ne (Or.inl ia) _ p⟩
  · intro i hi p
    have c := (mem_ancestors_iff_reaches G V i).mpr ⟨t,tv,p⟩
    rcases band_pure hg hr hv ev c hi with d|d
    · exact a_clean hg hr hv ev (self_scope hi) (ne_of_mem_of_not_mem tv (hidden_top ny hi)).symm
        (Or.inr (fx i hi ⟨i,hi,c,d,in_band.mpr clan_self⟩)) .refl p
    have z := bx i ⟨hi,c,d⟩
    have s := b_moment hg hr hv ha ev (singleton_subset_iff.mpr (self_scope hi))
      (disjoint_singleton_left.mpr z.1) z.2
    exact not_sep_of_common_source G G (fun _ => Subset.rfl) t i ∅
      (notMem_empty _) (notMem_empty _) (fun _ _ _ => notMem_empty _) i p .refl s
  · exact fun i hi f => pair i (self_scope hi) (ne_of_mem_of_not_mem tv (hidden_top ny hi)).symm
      (Or.inr (fx i hi f)) _ .refl
  rintro i r ⟨j,ja,tj,p⟩
  have z := bx i r
  exact apart_sources hg hr hv ev (tip_scope tj) (ne_of_mem_of_not_mem ja ta)
    (self_scope r.1) (ne_of_mem_of_not_mem tv z.1).symm (ne_of_mem_of_not_mem tj.1 z.1)
    (Or.inl tj.1) (Or.inl ja) (Or.inr z) p .refl
end
section
variable {n : ℕ} {G J : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y b i j a h p c : Fin n} {A B X V D U K Z : Finset (Fin n)}

private def RightSide (G : Graph (Fin n)) (V : Finset (Fin n)) (y t : Fin n)
    (A : Finset (Fin n)) (c : Fin n) :=
  ∃ h, RootB G V y t A h ∧ c ∈ band G V h

private theorem right_free (f : RightSide G V y t A c) (e : p ∈ insert c (G c)) :
    p ∉ insert t A := by
  obtain ⟨_,r,hc⟩ := f
  exact disjoint_left.mp r.2.2 (in_scope.mpr ⟨_,hc,e⟩)

private theorem right_edge (hc : c ∈ ancestors G V) (e : p ∈ G c) (nv : p ∉ V) :
    RightSide G V y t A p ↔ RightSide G V y t A c := by
  unfold RightSide; simp only [in_band,clan_edge hc e nv]

private theorem separate_sides (ev : V = insert t (A ∪ B)) (f : Fixed G V y B c)
    (r : RightSide G V y t A c) : False := by
  have a : c ∈ ancestors G V := by
    obtain ⟨_,_,hh,_,b⟩ := f
    exact clan_sub hh (in_band.mp b)
  rw [← cut_anc] at a
  obtain ⟨v,hv,z⟩ := (mem_ancestors_iff_reaches _ _ _).mp a
  have work (u) (p : Reach (under G V) u v) (l : Fixed G V y B u)
      (k : RightSide G V y t A u) : False := by
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rw [ev,← insert_union] at hv
      exact (mem_union.mp hv).elim (right_free k (mem_insert_self _ _)) (fixed_free l (mem_insert_self _ _))
    | head e q ih =>
      have ac := (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,reach_mono (sub_under G V) q⟩
      obtain ⟨g,nv⟩ := mem_sdiff.mp e
      exact ih ((fixed_edge ac g nv).mp l) ((right_edge ac g nv).mp k)
  exact work _ z f r

private theorem core_pull (e : p ∈ G c) (k : Core G V t y A B c) : Core G V t y A B p := by
  rcases k with m|⟨v,va,l,q⟩|⟨v,vb,l,q⟩
  · exact Or.inl (m.head e)
  · by_cases eq : p = t
    · subst p; exact Or.inl .refl
    exact Or.inr (Or.inl ⟨v,va,l,q.head (mem_sdiff.mpr ⟨e,by simp [eq]⟩)⟩)
  exact Or.inr (Or.inr ⟨v,vb,l,q.head e⟩)

private theorem core_anc (s : J.Sub G) (k : ∀ i ∈ K, Core G V t y A B i) :
    ∀ i ∈ ancestors J K, Core G V t y A B i :=
  back_prop _ _ _ k (fun c hc _ e => core_pull (s c e) hc)

private theorem color_edge (co : Colors G V t y A B) (e : p ∈ G c)
    (np : p ≠ t) (k : Core G V t y A B c) :
    (Red G V t y A p ↔ Red G V t y A c) ∧
    (Blue G V y B p ↔ Blue G V y B c) := by
  have r : Red G V t y A c → Red G V t y A p := fun ⟨v,va,h,q⟩ =>
    ⟨v,va,h,q.head (mem_sdiff.mpr ⟨e,by simp [np]⟩)⟩
  have b : Blue G V y B c → Blue G V y B p := fun ⟨v,vb,h,q⟩ => ⟨v,vb,h,q.head e⟩
  refine ⟨⟨fun h => ?_,r⟩,⟨fun h => ?_,b⟩⟩
  · rcases k with m|l|u
    · exact ((co.ra _ h).1 (m.head e)).elim
    · exact l
    exact ((co.ra _ h).2 (b u)).elim
  rcases k with m|l|u
  · exact (co.bt _ h (m.head e)).elim
  · exact ((co.ra _ (r l)).2 h).elim
  exact u

private theorem top_split (_ev : V = insert t (A ∪ B))
    (s : J.Sub G) (_tv : t ∈ K)
    (tips : ∀ i, Tip G V y i → i ∈ K)
    (c) (hc : c ∈ ancestors J (insert y K)) :
    c ∈ canopy G V y ∨ c ∈ ancestors J K := by
  apply back_prop J _ (fun i => i ∈ canopy G V y ∨ i ∈ ancestors J K) _ _ _ hc
  · intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))
    exact Or.inr (seed_mem_ancestors _ _ h)
  intro i hi j e
  rcases hi with h|h
  · by_cases jv : j ∈ V
    · exact Or.inr (seed_mem_ancestors _ _ (tips _ ⟨jv,_,h,s _ e⟩))
    exact Or.inl (ancestors_parent_closed _ _ h (mem_sdiff.mpr ⟨s _ e,jv⟩))
  exact Or.inr (ancestors_parent_closed _ _ h e)

private theorem plain_bd (_hg : Acyclic G) (_hr : Binding R t y)
    (ev : V = insert t (R 2 ∪ R 3)) (co : Colors G V t y (R 2) (R 3)) :
    DSep (under G {t}) {t} {y} ∅ := by
  by_contra no
  obtain ⟨i,it,iy⟩ := common_source_of_not_sep_empty _ _ _ no
  have n := reach_mono (sub_under G {t}) it
  have aux (j) (p : Reach (under G {t}) j y) :
      j ∈ canopy G V y ∨ Red G V t y (R 2) j ∨ Blue G V y (R 3) j := by
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))
    | @head u v e _ ih =>
      have g := (mem_sdiff.mp e).1
      rcases ih with h|⟨w,wa,l,q⟩|⟨w,wb,l,q⟩
      · by_cases uv : u ∈ V
        · have tip : Tip G V y u := ⟨uv,v,h,g⟩
          rw [ev] at uv
          rcases mem_union.mp ((mem_insert.mp uv).resolve_left
            (fun f => (mem_sdiff.mp e).2 (by simp [f]))) with m|m
          · exact Or.inr (Or.inl ⟨_,m,tip,.refl⟩)
          exact Or.inr (Or.inr ⟨_,m,tip,.refl⟩)
        exact Or.inl (ancestors_parent_closed _ _ h (mem_sdiff.mpr ⟨g,uv⟩))
      · exact Or.inr (Or.inl ⟨_,wa,l,q.head e⟩)
      exact Or.inr (Or.inr ⟨_,wb,l,q.head g⟩)
  rcases aux _ iy with h|h|h
  · exact co.top _ h n
  · exact (co.ra _ h).1 n
  exact co.bt _ h n

private theorem end_sep (_ev : V = insert t (A ∪ B))
    (co : Colors G V t y A B) (ar : ∀ i ∈ U, Red G V t y A i)
    (bb : ∀ j ∈ X, Blue G V y B j) :
    DSep G {t} X ∅ ∧ DSep G U X {t} := by
  have gen (Y Z) (hy : ∀ i ∈ Y, ¬ Blue G V y B i ∧ Core G V t y A B i)
      (z : ∀ i ∈ Z, i = t) (_tz : t ∈ Z ∨ Y = {t}) :
      DSep G Y X Z := by
    apply sep_coloring (fun i => ¬ Blue G V y B i) (fun i hi => (hy i hi).1)
      (fun j hj => not_not.mpr (bb j hj))
    intro c hc i hi ni j hj nj
    have k : Core G V t y A B c := by
      apply core_anc (fun _ => Subset.rfl) _ c hc
      intro v hv
      rcases mem_union.mp hv with h|h
      · exact (mem_union.mp h).elim (fun e => (hy _ e).2) (fun e => Or.inr (Or.inr (bb _ e)))
      rw [z _ h]; exact Or.inl .refl
    have aux (u) (hu : u ∈ insert c (G c)) (_nu : u ∉ Z) :
        Blue G V y B u ↔ Blue G V y B c := by
      rcases mem_insert.mp hu with rfl|e
      · rfl
      by_cases ut : u = t
      · subst u
        exact iff_of_false (fun h => co.bt _ h .refl)
          (fun ⟨v,m,l,r⟩ => co.bt _ ⟨v,m,l,r.head e⟩ .refl)
      exact (color_edge co e ut k).2
    exact not_congr ((aux _ hi ni).trans (aux _ hj nj).symm)
  exact ⟨gen _ _ (by intro i hi; obtain rfl := mem_singleton.mp hi; exact ⟨fun u => co.bt _ u .refl,Or.inl .refl⟩)
      (by simp) (Or.inr rfl), gen _ _ (fun _ h => ⟨(co.ra _ (ar _ h)).2,Or.inr (Or.inl (ar _ h))⟩)
        (by simp) (Or.inl (mem_singleton_self _))⟩
end
section
variable {n : ℕ} {G J : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y b i j a h p c : Fin n} {A B X V D U K Z : Finset (Fin n)}

private def Watch (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (A B : Finset (Fin n)) (r q : Prop) (i : Fin n) :=
  i ∈ canopy G V y ∨
    (Fixed G V y B i ∧ (r ∨ Red G V t y A i)) ∨
    (RightSide G V y t A i ∧ (q ∨ Blue G V y B i))

private theorem watch_sep (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (co : Colors G V t y (R 2) (R 3))
    (sj : J.Sub G) (r q : Prop)
    (eq : X ∪ Z = K) (kv : K ⊆ V)
    (tz : t ∈ Z) (tips : ∀ i, Tip G V y i → i ∈ Z)
    (rc : ∀ i ∈ ancestors J K, Fixed G V y (R 3) i → r ∨ Core G V t y (R 2) (R 3) i)
    (bc : ∀ i ∈ ancestors J K, RightSide G V y t (R 2) i → q ∨ Core G V t y (R 2) (R 3) i)
    (obs : ∀ c ∈ ancestors J K, Watch G V t y (R 2) (R 3) r q c →
      ∀ k ∈ insert c (J c), k ∈ V → k ∈ Z) :
    DSep J {y} X Z := by
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  have tv : t ∈ V := by simp [ev]
  have zk : Z ⊆ K := by rw [← eq]; exact subset_union_right
  let W := Watch G V t y (R 2) (R 3) r q
  have edge (c) (a : c ∈ ancestors J K) (p) (e : p ∈ J c) (nv : p ∉ V) : W p ↔ W c := by
    have g := sj _ e
    have av := anc_mono sj kv a
    have nt := (ne_of_mem_of_not_mem tv nv).symm
    have fe := fixed_edge (B := R 3) (y := y) av g nv
    have be := right_edge (A := R 2) (y := y) (t := t) av g nv
    have red (f : Fixed G V y (R 3) c) :
        (r ∨ Red G V t y (R 2) p) ↔ r ∨ Red G V t y (R 2) c := by
      rcases rc c a f with w|l
      · simp [w]
      rw [(color_edge co g nt l).1]
    have blue (f : RightSide G V y t (R 2) c) :
        (q ∨ Blue G V y (R 3) p) ↔ q ∨ Blue G V y (R 3) c := by
      rcases bc c a f with w|l
      · simp [w]
      rw [(color_edge co g nt l).2]
    constructor
    · rintro (ph|⟨pf,l⟩|⟨pf,l⟩)
      · have ap := ancestors_parent_closed _ _ av g
        rcases band_pure hg hr hv ev ap ph with d|d
        · have fp : Fixed G V y (R 3) p := ⟨p,ph,ap,d,in_band.mpr clan_self⟩
          have f := fe.mp fp
          refine Or.inr (Or.inl ⟨f, (red f).mp ?_⟩)
          refine (rc c a f).imp_right fun l => ?_
          exact ((core_pull g l).resolve_left (co.top _ ph)).resolve_right (co.fix _ ph fp)
        have rp : RootB G V y t (R 2) p := ⟨ph,ap,d⟩
        have f := be.mp ⟨p,rp,in_band.mpr clan_self⟩
        refine Or.inr (Or.inr ⟨f,(blue f).mp ?_⟩)
        refine (bc c a f).imp_right fun l => ?_
        exact ((core_pull g l).resolve_left (co.top _ ph)).resolve_left (co.root _ rp)
      · exact Or.inr (Or.inl ⟨fe.mp pf,(red (fe.mp pf)).mp l⟩)
      exact Or.inr (Or.inr ⟨be.mp pf,(blue (be.mp pf)).mp l⟩)
    rintro (h|⟨f,l⟩|⟨f,l⟩)
    · exact Or.inl (ancestors_parent_closed _ _ h (mem_sdiff.mpr ⟨g,nv⟩))
    · exact Or.inr (Or.inl ⟨fe.mpr f,(red f).mpr l⟩)
    exact Or.inr (Or.inr ⟨be.mpr f,(blue f).mpr l⟩)
  apply sep_coloring (fun i => W i ∧ i ∉ V)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact ⟨Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _)),ny⟩
  · intro i hi f
    exact f.2 (kv (by rw [← eq]; exact mem_union_left _ hi))
  rw [union_assoc,eq,singleton_union]
  intro c hc i hi ni j hj nj
  have h := top_split ev sj (zk tz) (fun _ u => zk (tips _ u)) c hc
  have aux (k) (hk : k ∈ insert c (J c)) (nk : k ∉ Z) :
      (W k ∧ k ∉ V) ↔ W c := by
    rcases h with u|a
    · refine iff_of_true ?_ (Or.inl u)
      rcases mem_insert.mp hk with rfl|e
      · exact ⟨Or.inl u,hidden_top ny u⟩
      have nv : k ∉ V := fun v => nk (tips _ ⟨v,c,u,sj _ e⟩)
      exact ⟨Or.inl (ancestors_parent_closed _ _ u (mem_sdiff.mpr ⟨sj _ e,nv⟩)),nv⟩
    have nv (w : W c) : k ∉ V := fun v => nk (obs _ a w k hk v)
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun l => ⟨l,nv l⟩⟩
    exact ⟨fun l => (edge _ a _ e l.2).mp l.1,fun l => ⟨(edge _ a _ e (nv l)).mpr l,nv l⟩⟩
  exact (aux _ hi ni).trans (aux _ hj nj).symm
end
section
variable {n : ℕ} {G J : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y b i j a h p c : Fin n} {A B X V D U K Z Y : Finset (Fin n)}

private theorem cut_component (sj : J.Sub G) (ha : a ∈ band G V h)
    (yv : {a} ∪ Y ∪ Z ⊆ V) (dy : Disjoint (band G V h) Y)
    (sink : ∀ c ∈ ancestors J ({a} ∪ Y ∪ Z), a ∉ J c)
    (readable : ∀ c ∈ ancestors J ({a} ∪ Y ∪ Z), c ∈ band G V h →
       ∀ p ∈ insert c (J c), p ∈ V → p ≠ a → p ∈ Z) : DSep J {a} Y Z := by
  apply sep_coloring (· ∈ band G V h)
  · intro i hi; obtain rfl := mem_singleton.mp hi; exact ha
  · exact fun _ hi l => disjoint_left.mp dy l hi
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (J c)) (nk : k ∉ Z) :
      k ∈ band G V h ↔ c ∈ band G V h := by
    rcases mem_insert.mp hk with rfl|e
    · rfl
    by_cases kv : k ∈ V
    · have ne := ne_of_mem_of_not_mem e (sink c hc)
      have ak := ancestors_parent_closed _ _ hc e
      exact iff_of_false (fun q => nk (readable _ ak q _ (mem_insert_self _ _) kv ne))
        (fun q => nk (readable _ hc q _ (mem_insert_of_mem e) kv ne))
    exact in_band.trans ((clan_edge (anc_mono sj yv hc) (sj _ e) kv).trans in_band.symm)
  exact (aux _ hi ni).trans (aux _ hj nj).symm

private def Actions (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (A B D : Finset (Fin n)) :=
  ∀ a, a ∈ D ↔ a ∈ A ∧ ¬ Fixed G V y B a ∧ ¬ Red G V t y A a

private def Remaining (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (A B X : Finset (Fin n)) :=
  X ⊆ B ∧ (∀ b ∈ B, Core G V t y A B b → b ∈ X) ∧
  ∀ b ∈ B, b ∈ ancestors G X → b ∈ X

private theorem choose_last (hg : Acyclic G)
    (_x : X ⊆ V) (nc : ∃ i ∈ X, ¬ Core G V t y A B i) :
    ∃ i ∈ X, ¬ Core G V t y A B i ∧
      ∀ c ∈ ancestors G X, i ∉ G c := by
  classical
  obtain ⟨r,rk⟩ := hg
  obtain ⟨j,hj,nj⟩ := nc
  let S := X.filter (fun i => ¬ Core G V t y A B i)
  obtain ⟨i,hi,m⟩ := S.exists_max_image r ⟨j,mem_filter.mpr ⟨hj,nj⟩⟩
  obtain ⟨u,v⟩ := mem_filter.mp hi
  refine ⟨i,u,v,?_⟩
  intro c hc e
  obtain ⟨l,hl,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  have nl : ¬ Core G V t y A B l := fun g => v (core_pull e (core_anc (G := G)
    (fun _ => Subset.rfl) (K := {l}) (by intro i hi; rwa [mem_singleton.mp hi]) _
     ((mem_ancestors_singleton_iff _ _ _).mpr q)))
  exact (not_lt_of_ge (m l (mem_filter.mpr ⟨hl,nl⟩))) ((rk _ _ e).trans_le (reach_rank rk q))

private theorem b_class (ev : V = insert t (A ∪ B)) (cut : Actions G V t y A B D)
    (c : Fin n) (hc : c ∈ ancestors (bar G D) (insert t (A ∪ X))) :
    c ∈ ancestors G X ∨ Core G V t y A B c ∨ Fixed G V y B c ∨ c ∈ D := by
  apply back_prop (bar G D) (insert t (A ∪ X))
    (fun i => i ∈ ancestors G X ∨ Core G V t y A B i ∨ Fixed G V y B i ∨ i ∈ D) _ _ c hc
  · intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact Or.inr (Or.inl (Or.inl .refl))
    rcases mem_union.mp h with h|h
    · by_cases r : Red G V t y A i
      · exact Or.inr (Or.inl (Or.inr (Or.inl r)))
      exact Or.inr (Or.inr (or_iff_not_imp_left.mpr fun f => (cut _).mpr ⟨h,f,r⟩))
    exact Or.inl (seed_mem_ancestors _ _ h)
  intro i hi j e
  have g := bar_subgraph (G := G) D i e
  rcases hi with a|u|f|d
  · exact Or.inl (ancestors_parent_closed _ _ a g)
  · exact Or.inr (Or.inl (core_pull g u))
  · by_cases jv : j ∈ V
    · rw [ev] at jv
      rcases mem_insert.mp jv with rfl|jm
      · exact Or.inr (Or.inl (Or.inl .refl))
      have ja := (mem_union.mp jm).resolve_right (fixed_free f (mem_insert_of_mem g))
      by_cases r : Red G V t y A j
      · exact Or.inr (Or.inl (Or.inr (Or.inl r)))
      exact Or.inr (Or.inr (or_iff_not_imp_left.mpr fun nf => (cut _).mpr ⟨ja,nf,r⟩))
    have ai : i ∈ ancestors G V := by
      obtain ⟨_,_,a,_,u⟩ := f; exact clan_sub a (in_band.mp u)
    exact Or.inr (Or.inr (Or.inl ((fixed_edge ai g jv).mpr f)))
  simp [bar,d] at e

private theorem b_special (hr : Binding R t y)
    (ev : V = insert t (R 2 ∪ R 3)) (cut : Actions G V t y (R 2) (R 3) D)
    (rem : Remaining G V t y (R 2) (R 3) X)
    (bx : b ∈ X) (nc : ¬ Core G V t y (R 2) (R 3) b)
    (last : ∀ c ∈ ancestors G X, b ∉ G c)
    (r : RightSide G V y t (R 2) b) (pass : U = R 2 \ D) :
    ∃ E ⊆ D, DSep G {b} {t} (X \ {b}) ∧
      Disjoint E (ancestors G (X \ {b})) ∧
      DSep (bar G E) {b} D (X \ {b}) ∧
      DSep (bar G D) {b} (U ∪ {t}) (D ∪ (X \ {b})) := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  obtain ⟨h,r,l⟩ := r
  let W := insert t (R 2 ∪ X)
  have av : insert t (R 2) ⊆ W := insert_subset_insert _ subset_union_left
  have ax : X ⊆ W := subset_union_right.trans (subset_insert _ _)
  have da : D ⊆ R 2 := fun i hi => ((cut _).mp hi).1
  have wv : W ⊆ V := by rw [ev]; exact insert_subset_insert _ (union_subset_union Subset.rfl rem.1)
  have a (i) (h : i ∈ R 2) : i ∈ W := av (mem_insert_of_mem h)
  let E := D \ ancestors G (X \ {b})
  have dd := (da.trans (subset_insert t _))
  have gen {J : Graph (Fin n)} (sj : J.Sub G) {Y Z : Finset (Fin n)}
      (ya : Y ⊆ insert t (R 2)) (xz : X \ {b} ⊆ Z) (zw : Z ⊆ W)
      (cl : ∀ i ∈ ancestors J ({b} ∪ Y ∪ Z), i ∈ ancestors G X ∨
        Core G V t y (R 2) (R 3) i ∨ Fixed G V y (R 3) i ∨ (i ∈ D ∧ J i = ∅)) :
      DSep J {b} Y Z := by
    apply cut_component sj l ((union_subset (union_subset (singleton_subset_iff.mpr (ax bx))
      (ya.trans av)) zw).trans wv) ((r.2.2.mono_left self_scope).mono_right ya)
    · intro c hc e
      have g := sj _ e
      rcases cl _ hc with z|z|z|⟨_,z⟩
      · exact last _ z g
      · exact nc (core_pull g z)
      · exact fixed_free z (mem_insert_of_mem g) (rem.1 bx)
      simp [z] at e
    intro c hc bc p hp pv ne
    have pb : p ∈ R 3 := by
      rw [ev,← insert_union] at pv
      exact (mem_union.mp pv).resolve_left (disjoint_left.mp r.2.2
        (in_scope.mpr ⟨c,bc,(insert_subset_insert _ (sj _)) hp⟩))
    apply xz
    refine mem_sdiff.mpr ⟨?_,by simp [ne]⟩
    have ap : p ∈ ancestors J ({b} ∪ Y ∪ Z) := (mem_insert.mp hp).elim (fun e => e.symm ▸ hc) (ancestors_parent_closed _ _ hc)

    rcases cl _ ap with z|z|z|⟨z,_⟩
    · exact rem.2.2 p pb z
    · exact rem.2.1 p pb z
    · exact (fixed_free z (mem_insert_self _ _) pb).elim
    exact (disjoint_right.mp ab pb (da z)).elim
  have bi : {b} ⊆ X := singleton_subset_iff.mpr bx
  refine ⟨E,sdiff_subset,gen (fun _ => Subset.rfl) (by simp) Subset.rfl (sdiff_subset.trans ax) ?_,
    disjoint_sdiff_self_left,gen (bar_subgraph E) dd Subset.rfl (sdiff_subset.trans ax) ?_,
    gen (bar_subgraph D) (union_subset (by rw [pass]; exact sdiff_subset.trans (subset_insert _ _))
      (by simp)) subset_union_right (union_subset (dd.trans av) (sdiff_subset.trans ax)) ?_⟩
  · suffices aux : ∀ i ∈ ancestors G ({b} ∪ {t} ∪ (X \ {b})),
        i ∈ ancestors G X ∨ Core G V t y (R 2) (R 3) i from
      fun _ hi => (aux _ hi).imp_right Or.inl
    apply back_prop
    · intro i hi
      rcases mem_union.mp hi with u|u
      · rcases mem_union.mp u with v|v
        · exact Or.inl (seed_mem_ancestors _ _ (bi v))
        rw [mem_singleton.mp v]; exact Or.inr (Or.inl .refl)
      exact Or.inl (seed_mem_ancestors _ _ (mem_sdiff.mp u).1)
    intro c hc p e
    exact hc.imp (fun z => ancestors_parent_closed _ _ z e) (core_pull e)
  · suffices aux : ∀ i ∈ ancestors (bar G E) ({b} ∪ D ∪ (X \ {b})),
        i ∈ ancestors G X ∨ (i ∈ D ∧ bar G E i = ∅) from
      fun _ hi => (aux _ hi).imp_right (fun h => Or.inr (Or.inr h))
    apply back_prop
    · intro i hi
      by_cases ie : i ∈ E
      · exact Or.inr ⟨(mem_sdiff.mp ie).1,by simp [bar,ie]⟩
      left
      rcases mem_union.mp hi with u|u
      · rcases mem_union.mp u with v|v
        · exact seed_mem_ancestors _ _ (bi v)
        exact anc_mono (fun _ => Subset.rfl) sdiff_subset
          (by by_contra e; exact ie (mem_sdiff.mpr ⟨v,e⟩))
      exact seed_mem_ancestors _ _ (mem_sdiff.mp u).1
    intro i hi j e
    rcases hi with h|⟨_,h⟩
    · exact Or.inl (ancestors_parent_closed _ _ h (bar_subgraph E i e))
    simp [h] at e
  intro i hi
  have u : U ⊆ R 2 := by rw [pass]; exact sdiff_subset
  have w : i ∈ ancestors (bar G D) W := anc_mono (fun _ => Subset.rfl)
    (union_subset (union_subset (bi.trans ax)
    (union_subset (u.trans (subset_insert t _) |>.trans av) (by simp [W])))
    (union_subset (dd.trans av) (sdiff_subset.trans ax))) hi
  exact (b_class ev cut i w).imp_right (fun s => s.imp_right
    (fun q => q.imp_right (fun z => ⟨z,by simp [bar,z]⟩)))
end
private def state5 {n : ℕ} (t y : Fin n) (D U X : Finset (Fin n)) : Fin 5 → Finset (Fin n) :=
  ![{t}, {y}, D, U, X]
section
variable {n : ℕ} {G J : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y b i j a h p c : Fin n} {A B X V D U K Z Y : Finset (Fin n)}

private theorem b_ignore (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (co : Colors G V t y (R 2) (R 3))
    (cut : Actions G V t y (R 2) (R 3) D)
    (rem : Remaining G V t y (R 2) (R 3) X)
    (L : Finset (Fin n)) (sub : L ⊆ X)
    (mode : (∃ b, L = {b} ∧ ¬ Core G V t y (R 2) (R 3) b ∧
      (∀ c ∈ ancestors G X, b ∉ G c) ∧ ¬ RightSide G V y t (R 2) b) ∨
      ((∀ i ∈ X, Core G V t y (R 2) (R 3) i) ∧ ∀ i ∈ L, ¬ Blue G V y (R 3) i)) :
    DSep (bar G D) {y} L (insert t (R 2 ∪ (X \ L))) := by
  obtain ⟨_,_,tb,_,_,ab⟩ := apart hr
  let W := insert t (R 2 ∪ X)
  let q := ¬ ∀ i ∈ X, Core G V t y (R 2) (R 3) i
  have tips (i) (l : Tip G V y i) : i ∈ insert t (R 2 ∪ (X \ L)) := by
    have iv := l.1
    rw [ev] at iv
    refine mem_insert.mpr ((mem_insert.mp iv).imp_right (fun u => mem_union.mpr
      ((mem_union.mp u).imp_right (fun ib => ?_))))
    have z : Blue G V y (R 3) i := ⟨i,ib,l,.refl⟩
    have k : Core G V t y (R 2) (R 3) i := Or.inr (Or.inr z)
    refine mem_sdiff.mpr ⟨rem.2.1 _ ib k,fun il => ?_⟩
    rcases mode with ⟨b,rfl,n,_⟩|m
    · exact n (mem_singleton.mp il ▸ k)
    exact m.2 _ il z
  have caseB (i) (ih : i ∈ ancestors (bar G D) W) (s : RightSide G V y t (R 2) i) :
      i ∈ ancestors G X ∨ Core G V t y (R 2) (R 3) i := by
    rcases b_class ev cut i ih with h|h|f|d
    · exact Or.inl h
    · exact Or.inr h
    · exact (separate_sides ev f s).elim
    exact (right_free s (mem_insert_self _ _) (mem_insert_of_mem ((cut _).mp d).1)).elim
  apply watch_sep hg hr hv ev co (bar_subgraph D) True q (K := W) _
    (by rw [ev]; exact insert_subset_insert _ (union_subset_union Subset.rfl rem.1))
    (mem_insert_self _ _) tips (fun _ _ _ => Or.inl trivial)
  · intro i ih f
    apply or_iff_not_imp_left.mpr
    intro no
    exact (caseB _ ih f).elim (core_anc (fun _ => Subset.rfl) (not_not.mp no) i) id
  · intro c hc w k hk kv
    have g := insert_subset_insert c (bar_subgraph (G := G) D c) hk
    rw [ev,← insert_union] at kv
    rw [← insert_union]
    rcases mem_union.mp kv with d|kb
    · exact mem_union_left _ d
    apply mem_union_right
    have kc : k ∈ ancestors (bar G D) W :=
      (mem_insert.mp hk).elim (fun e => e.symm ▸ hc) (ancestors_parent_closed _ _ hc)
    have u : k ∈ X := by
      rcases b_class ev cut k kc with u|u|f|a
      · exact rem.2.2 _ kb u
      · exact rem.2.1 _ kb u
      · exact (fixed_free f (mem_insert_self _ _) kb).elim
      exact (disjoint_right.mp ab kb ((cut _).mp a).1).elim
    refine mem_sdiff.mpr ⟨u,fun kl => ?_⟩
    have kv' : k ∈ V := by simp [ev,kb]
    rcases w with h|⟨f,_⟩|⟨f,s⟩
    · have tip : Tip G V y k := ⟨kv',c,h,(mem_insert.mp g).resolve_left
        (ne_of_mem_of_not_mem kv' (hidden_top (by
          obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr; simp [ev,ty.symm,ya,yb]) h))⟩
      have z := tips k tip
      exact (mem_sdiff.mp ((mem_union.mp ((mem_insert.mp z).resolve_left
        (ne_of_mem_of_not_mem kb tb))).resolve_left (disjoint_right.mp ab kb))).2 kl
    · exact fixed_free f g kb
    rcases mode with ⟨b,rfl,n,last,nr⟩|m
    · obtain rfl := mem_singleton.mp kl
      have e := (mem_insert.mp g).resolve_left (fun h => nr (h.symm ▸ f))
      exact (caseB _ hc f).elim (fun a => last _ a e) (fun l => n (core_pull e l))
    obtain ⟨v,vb,l,r⟩ := s.resolve_left (fun h => h m.1)
    apply m.2 _ kl
    exact ⟨v,vb,l,(mem_insert.mp g).elim (fun h => h.symm ▸ r) (fun e => r.head e)⟩
  ext i
  have u : i ∈ L → i ∈ X := fun h => sub h
  simp only [W,mem_insert,mem_union,mem_sdiff]; tauto

private theorem b_rule (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (co : Colors G V t y (R 2) (R 3))
    (cut : Actions G V t y (R 2) (R 3) D)
    (pass : U = R 2 \ D) (rem : Remaining G V t y (R 2) (R 3) X)
    (bx : b ∈ X) (nc : ¬ Core G V t y (R 2) (R 3) b)
    (last : ∀ c ∈ ancestors G X, b ∉ G c) :
    D_2 2 n G (isolateRole (state5 t y D U X) 2 b) := by
  have sub : D ⊆ R 2 := fun _ h => ((cut _).mp h).1
  have eq : D ∪ U = R 2 := by rw [pass,union_sdiff_of_subset sub]
  by_cases f : RightSide G V y t (R 2) b
  · obtain ⟨E,de,bt,pre,ba,bp⟩ := b_special hr ev cut rem bx nc last f pass
    apply Or.inr
    refine ⟨E,?_,?_⟩
    · simpa [isolateRole,remove,snoc5_values,state5] using de
    have r : D \ E ∪ E = D := sdiff_union_of_subset de
    simp only [Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,
      List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,under_empty,bar_empty]
    simp [isolateSet,isolateRole,remove,snoc5_values,snoc6_values,state5,
      ← union_assoc (D \ E) E,r]
    exact ⟨bt,fun i hi => disjoint_left.mp pre hi,ba,by simpa using bp⟩
  apply Or.inl
  have s := b_ignore hg hr hv ev co cut rem _ (singleton_subset_iff.mpr bx)
    (Or.inl ⟨b,rfl,nc,last,f⟩)
  simp only [Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,
    List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,under_empty]
  simpa [isolateRole,remove,snoc5_values,state5,← union_assoc D U,eq] using s
end
section
variable {n : ℕ} {G J : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y b i j a h p c : Fin n} {A B X V D U K Z Y : Finset (Fin n)}

private def Target (G : Graph (Fin n)) (V : Finset (Fin n)) (y : Fin n)
    (B X : Finset (Fin n)) := ∀ i, i ∈ X ↔ i ∈ B ∧ Blue G V y B i

private theorem all_tips (ev : V = insert t (A ∪ B))
    (x : Target G V y B X) (r : ∀ i ∈ A, Red G V t y A i → i ∈ K)
    (i) (ti : Tip G V y i) : i ∈ insert t (K ∪ X) := by
  have v := ti.1
  rw [ev] at v
  rcases mem_insert.mp v with e|m
  · simp [e]
  apply mem_insert_of_mem
  rcases mem_union.mp m with m|m
  · exact mem_union_left _ (r _ m ⟨_,m,ti,.refl⟩)
  exact mem_union_right _ ((x _).mpr ⟨m,_,m,ti,.refl⟩)

private theorem a_pass (hr : Binding R t y)
    (ev : V = insert t (R 2 ∪ R 3))
    (x : Target G V y (R 3) X)
    (ka : D ∪ U ⊆ R 2)
    (cl : ∀ j ∈ R 2, j ∈ ancestors G (insert t (D ∪ U ∪ X)) → j ∈ D ∪ U)
    (nd : ∀ j ∈ D, ¬ Fixed G V y (R 3) j)
    (au : a ∈ U) (_ad : a ∉ D) (f : Fixed G V y (R 3) a)
    (last : ∀ c ∈ ancestors G (insert t (D ∪ U ∪ X)), a ∉ G c) :
    DSep (under G D) {a} D ((U \ {a}) ∪ {t}) ∧
    DSep (bar G D) {a} X (insert t (D ∪ (U \ {a}))) := by
  obtain ⟨_,_,_,_,_,ab⟩ := apart hr
  obtain ⟨h,ht,hh,d,l⟩ := f
  let W := insert t (D ∪ U ∪ X)
  have xb : X ⊆ R 3 := fun i hi => ((x _).mp hi).1
  have wv : W ⊆ V := by rw [ev]; exact insert_subset_insert _ (union_subset_union ka xb)
  have gen {J : Graph (Fin n)} (sj : J.Sub G) {Y Z : Finset (Fin n)}
      (ys : Disjoint (band G V h) Y) (s : {a} ∪ Y ∪ Z ⊆ W)
      (tz : t ∈ Z) (uz : U \ {a} ⊆ Z) (dcut : D ⊆ Z ∨ ∀ i j, j ∈ J i → j ∉ D) :
      DSep J {a} Y Z := by
    apply cut_component sj l (s.trans wv) ys (fun c hc e => last _ (anc_mono sj s hc) (sj _ e))
    intro c hc bc p hp pv ne
    have pa : p ∈ ancestors J ({a} ∪ Y ∪ Z) :=
      (mem_insert.mp hp).elim (fun e => e.symm ▸ hc) (ancestors_parent_closed _ _ hc)
    have ns := disjoint_left.mp d (in_scope.mpr ⟨_,bc,insert_subset_insert c (sj c) hp⟩)
    rw [ev,← insert_union] at pv
    rcases mem_insert.mp ((mem_union.mp pv).resolve_right ns) with e|u
    · rwa [e]
    rcases mem_union.mp (cl p u (anc_mono sj s pa)) with pd|pu
    · rcases dcut with z|z
      · exact z pd
      rcases mem_insert.mp hp with rfl|e
      · exact (nd _ pd ⟨h,ht,hh,d,bc⟩).elim
      exact (z _ _ e pd).elim
    exact uz (mem_sdiff.mpr ⟨pu,by simp [ne]⟩)
  have z : D ⊆ W := fun j hj => by simp [W,hj]
  have u : U ⊆ W := fun j hj => by simp [W,hj]
  have q : {a} ⊆ W := singleton_subset_iff.mpr (u au)
  have tw : {t} ⊆ W := by simp [W]
  constructor
  · refine gen (sub_under G D) ?_ ?_ ?_ ?_ ?_
    · exact disjoint_left.mpr fun i hi m => nd _ m ⟨h,ht,hh,d,hi⟩
    · exact union_subset (union_subset q z) (union_subset (sdiff_subset.trans u) tw)
    · simp
    · exact subset_union_left
    exact Or.inr (fun _ _ e => (mem_sdiff.mp e).2)
  apply gen (bar_subgraph D) ((d.mono_left self_scope).mono_right xb)
  · exact union_subset (union_subset q (subset_union_right.trans (subset_insert _ _)))
      (insert_subset (by simp [W]) (union_subset z (sdiff_subset.trans u)))
  · simp
  · exact subset_union_right.trans (subset_insert _ _)
  exact Or.inl (subset_union_left.trans (subset_insert _ _))

private theorem a_action (hr : Binding R t y)
    (ev : V = insert t (R 2 ∪ R 3))
    (x : Target G V y (R 3) X)
    (r : ∀ i ∈ R 2, Red G V t y (R 2) i → i ∈ D ∪ U)
    (ar : a ∈ R 2) (ad : a ∈ D) (au : a ∉ U) (nc : ¬ Core G V t y (R 2) (R 3) a)
    (last : ∀ c ∈ ancestors G (insert t (D ∪ U ∪ X)), a ∉ G c) :
    D_2 0 n G (isolateRole (state5 t y D U X) 0 a) := by
  have nt : a ≠ t := by rintro rfl; exact nc (Or.inl .refl)
  have nn {S : Finset (Fin n)} (s : S ⊆ insert t (D ∪ U ∪ X)) (an : a ∉ S) :
      a ∉ ancestors G S := by
    intro z
    obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp z
    rcases p.cases_head with eq|⟨j,e,q⟩
    · exact an (eq.symm ▸ hi)
    exact last _ ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,s hi,q⟩) e
  have ax : a ∉ X := fun h => nc (Or.inr (Or.inr ((x _).mp h).2))
  have aa : a ∉ ancestors G U := nn
    ((subset_union_right.trans subset_union_left).trans (subset_insert _ _)) au
  have ab : a ∉ ancestors G X := nn (subset_union_right.trans (subset_insert _ _)) ax
  have at' : a ∉ ancestors G {t} := nn (by simp) (by simp [nt])
  have sep : DSep (bar G D) {y} {a} (insert t (D \ {a} ∪ (U ∪ X))) := by
    apply DSep.symm
    apply sep_coloring (· = a)
    · exact fun _ h => mem_singleton.mp h
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      intro eq
      exact (apart hr).2.2.2.1 (eq.symm ▸ ar)
    have eq : {a} ∪ {y} ∪ insert t (D \ {a} ∪ (U ∪ X)) = insert y (insert t (D ∪ U ∪ X)) := by
      ext i; have m : i = a → i ∈ D := by rintro rfl; exact ad
      simp only [mem_union,mem_insert,mem_singleton,mem_sdiff]; clear * - m y t U X; tauto
    rw [eq]
    intro c hc i hi _ j hj _
    have q (k) (hk : k ∈ insert c (bar G D c)) : k = a ↔ c = a := by
      rcases mem_insert.mp hk with rfl|e
      · rfl
      refine iff_of_false ?_ (by rintro rfl; simp [bar,ad] at e)
      intro ka
      subst k
      have g := bar_subgraph (G := G) D _ e
      rcases top_split ev (bar_subgraph D) (mem_insert_self _ _) (all_tips ev x r) _ hc with u|u
      · have l : Tip G V y a := ⟨by simp [ev,ar],c,u,g⟩
        exact nc (Or.inr (Or.inl ⟨a,ar,l,.refl⟩))
      exact last _ (anc_mono (bar_subgraph D) Subset.rfl u) g
    exact (q _ hi).trans (q _ hj).symm
  apply Or.inr
  have de : D \ {a} ∪ {a} = D := sdiff_union_of_subset (singleton_subset_iff.mpr ad)
  simp [Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,isolateRole,remove,snoc5_values,state5,de]
  exact ⟨⟨aa,ab,at'⟩,sep⟩
end
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y a : Fin n} {X V D U K : Finset (Fin n)}

private theorem a_ignore (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (co : Colors G V t y (R 2) (R 3))
    (x : Target G V y (R 3) X)
    (ka : K ⊆ R 2) (r : ∀ i ∈ R 2, Red G V t y (R 2) i → i ∈ K)
    (k : ∀ i ∈ K, Core G V t y (R 2) (R 3) i)
    (ak : a ∈ K) (nr : ¬ Red G V t y (R 2) a) :
    DSep G {y} {a} (insert t (K \ {a} ∪ X)) := by
  have xb : X ⊆ R 3 := fun i hi => ((x _).mp hi).1
  have g (i) (hi : i ∈ R 2) (l : Red G V t y (R 2) i) :
      i ∈ K \ {a} := mem_sdiff.mpr ⟨r _ hi l,fun e => nr (mem_singleton.mp e ▸ l)⟩
  let W := insert t (K ∪ X)
  have a : ∀ c ∈ ancestors G W, Core G V t y (R 2) (R 3) c := by
    apply core_anc (fun _ => Subset.rfl)
    intro i hi
    rcases mem_insert.mp hi with rfl|m
    · exact Or.inl .refl
    exact (mem_union.mp m).elim (k _) fun h => Or.inr (Or.inr ((x _).mp h).2)
  have tv : t ∈ V := by simp [ev]
  have ny : y ∉ V := by
    obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
    simp [ev,ty.symm,ya,yb]
  have tips := all_tips ev x g
  refine watch_sep hg hr hv ev co (fun _ => Subset.rfl) False False (K := W) ?_
    (by rw [ev]; exact insert_subset_insert _ (union_subset_union ka xb))
    (mem_insert_self _ _) tips (fun i hi _ => Or.inr (a i hi)) (fun i hi _ => Or.inr (a i hi)) ?_
  · ext i; simp only [W,mem_union,mem_insert,mem_sdiff,mem_singleton]; grind
  intro c hc w i hi iv
  by_cases it : i = t
  · simp [it]
  have u := iv
  rw [ev] at u
  have m := mem_union.mp ((mem_insert.mp u).resolve_left it)
  rcases w with h|⟨f,l⟩|⟨f,l⟩
  · exact tips _ ⟨iv,c,h,(mem_insert.mp hi).resolve_left (ne_of_mem_of_not_mem iv (hidden_top ny h))⟩
  · apply mem_insert_of_mem
    apply mem_union_left
    apply g _ (m.resolve_right (fixed_free f hi))
    rcases mem_insert.mp hi with rfl|e
    · exact l.resolve_left id
    exact (color_edge co e it (a c hc)).1.mpr (l.resolve_left id)
  apply mem_insert_of_mem
  apply mem_union_right
  refine (x _).mpr ⟨m.resolve_left (fun h => right_free f hi (mem_insert_of_mem h)),?_⟩
  rcases mem_insert.mp hi with rfl|e
  · exact l.resolve_left id
  exact (color_edge co e it (a c hc)).2.mpr (l.resolve_left id)

private abbrev Done (G : Graph (Fin n)) (t y : Fin n) (D U X : Finset (Fin n)) :=
  GraphCond.PrunedBy C_2.sets D_2 n G (state5 t y D U X)

private theorem do_action (ad : a ∈ D)
    (e : D_2 0 n G (isolateRole (state5 t y D U X) 0 a))
    (next : Done G t y (D \ {a}) U X) : Done G t y D U X := by
  apply GraphCond.PrunedBy.step _ 0 a ad e
  have z : remove (state5 t y D U X) 0 a = state5 t y (D \ {a}) U X := by
    funext i
    rcases (show ∀ v : Fin 5, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 by decide) i with
      rfl|rfl|rfl|rfl|rfl <;> simp [remove,state5]
  rw [z]; exact next

private theorem do_middle (au : a ∈ U)
    (e : D_2 1 n G (isolateRole (state5 t y D U X) 1 a))
    (next : Done G t y D (U \ {a}) X) : Done G t y D U X := by
  apply GraphCond.PrunedBy.step _ 1 a au e
  have z : remove (state5 t y D U X) 1 a = state5 t y D (U \ {a}) X := by
    funext i
    rcases (show ∀ v : Fin 5, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 by decide) i with
      rfl|rfl|rfl|rfl|rfl <;> simp [remove,state5]
  rw [z]; exact next

private theorem do_last (ax : a ∈ X)
    (e : D_2 2 n G (isolateRole (state5 t y D U X) 2 a))
    (next : Done G t y D U (X \ {a})) : Done G t y D U X := by
  apply GraphCond.PrunedBy.step _ 2 a ax e
  have z : remove (state5 t y D U X) 2 a = state5 t y D U (X \ {a}) := by
    funext i
    rcases (show ∀ v : Fin 5, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 by decide) i with
      rfl|rfl|rfl|rfl|rfl <;> simp [remove,state5]
  rw [z]; exact next

private theorem a_end (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (co : Colors G V t y (R 2) (R 3))
    (x : Target G V y (R 3) X)
    (ka : D ∪ U ⊆ R 2) (r : ∀ i ∈ R 2, Red G V t y (R 2) i → i ∈ U)
    (du : Disjoint D U)
    (k : ∀ i ∈ D ∪ U, Core G V t y (R 2) (R 3) i) : Done G t y D U X := by
  classical
  induction he : D.card + U.card using Nat.strong_induction_on generalizing D U with
  | ind m ih =>
    have red (i) (hi : i ∈ R 2) (z : Red G V t y (R 2) i) := mem_union_right D (r _ hi z)
    rcases D.eq_empty_or_nonempty with de|⟨a,ad⟩
    · subst D
      by_cases all : ∀ i ∈ U, Red G V t y (R 2) i
      · obtain ⟨bt,s⟩ := end_sep ev co all (X := X) (fun j h => ((x _).mp h).2)
        exact pruned2_passive_middle (state5 t y ∅ U X) rfl bt (Or.inl s) (plain_bd hg hr ev co)
      push Not at all
      obtain ⟨a,au,nr⟩ := all
      have s := a_ignore hg hr hv ev co x ka red k (mem_union_right _ au) nr
      apply do_middle au
      · apply Or.inl
        simpa [Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,isolateRole,remove,snoc5_values,state5] using s
      have lt : (∅ : Finset (Fin n)).card + (U \ {a}).card < m := by
        rw [← he,← erase_eq]; exact Nat.add_lt_add_left (card_erase_lt_of_mem au) _
      have sub := union_subset_union (Subset.rfl : (∅ : Finset (Fin n)) ⊆ ∅)
        (sdiff_subset : U \ {a} ⊆ U)
      exact ih _ lt (sub.trans ka)
        (fun i hi z => mem_sdiff.mpr ⟨r i hi z,fun eq => nr (mem_singleton.mp eq ▸ z)⟩)
        (by simp) (fun i h => k i (sub h)) rfl
    have nr : ¬ Red G V t y (R 2) a := fun z =>
      disjoint_left.mp du ad (r _ (ka (mem_union_left _ ad)) z)
    have s := a_ignore hg hr hv ev co x ka red k (mem_union_left _ ad) nr
    apply do_action ad
    · apply Or.inl
      have e : (D ∪ U) \ {a} = (D \ {a}) ∪ U := by
        have := disjoint_left.mp du ad
        ext i; simp only [mem_union,mem_singleton,mem_sdiff]; clear * - this D i; grind
      rw [e] at s
      simpa [Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,isolateRole,remove,snoc5_values,
        state5,union_assoc] using sep_subgraph (bar_subgraph (D \ {a})) s
    have lt : (D \ {a}).card + U.card < m := by
      rw [← he,← erase_eq]; exact Nat.add_lt_add_right (card_erase_lt_of_mem ad) _
    have sub := union_subset_union (sdiff_subset : D \ {a} ⊆ D) (Subset.rfl : U ⊆ U)
    exact ih _ lt (sub.trans ka) r (du.mono_left sdiff_subset) (fun i h => k i (sub h)) rfl
end
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y a : Fin n} {X V D U K : Finset (Fin n)}

private theorem a_start (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (co : Colors G V t y (R 2) (R 3))
    (x : Target G V y (R 3) X)
    (cut : Actions G V t y (R 2) (R 3) D)
    (ka : K ⊆ R 2)
    (r : ∀ i ∈ R 2, Red G V t y (R 2) i → i ∈ K)
    (cl : ∀ i ∈ R 2, i ∈ ancestors G (insert t (K ∪ X)) → i ∈ K) :
    Done G t y (K ∩ D) (K \ D) X := by
  classical
  induction he : K.card using Nat.strong_induction_on generalizing K with
  | ind m ih =>
    let L := K ∩ D
    let U := K \ D
    have lk : L ∪ U = K := by ext j; simp only [L,U,mem_inter,mem_union,mem_sdiff]; clear * - j K D; tauto
    have red (i) (hi : i ∈ R 2) (l : Red G V t y (R 2) i) : i ∈ U :=
      mem_sdiff.mpr ⟨r _ hi l,fun d => ((cut i).mp d).2.2 l⟩
    by_cases all : ∀ i ∈ K, Core G V t y (R 2) (R 3) i
    · apply a_end hg hr hv ev co x (D := L) (U := U) (by rwa [lk]) red
      · exact disjoint_left.mpr fun _ m e => (mem_sdiff.mp e).2 (mem_inter.mp m).2
      rwa [lk]
    push Not at all
    obtain ⟨i,ik,nc,sink⟩ := choose_last hg
      (ka.trans (show R 2 ⊆ V by rw [ev]; exact subset_union_left.trans (subset_insert _ _))) all
    have last (c) (hc : c ∈ ancestors G (insert t (K ∪ X))) (e : i ∈ G c) : False := by
      obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      rcases mem_insert.mp hv with vt|h
      · subst v; exact nc (Or.inl (p.head e))
      rcases mem_union.mp h with h|h
      · exact sink _ ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,h,p⟩) e
      obtain ⟨j,jb,tj,q⟩ := ((x _).mp h).2
      exact nc (Or.inr (Or.inr ⟨_,jb,tj,(p.head e).trans q⟩))
    have nt : i ≠ t := by rintro rfl; exact nc (Or.inl .refl)
    have ni : i ∉ X := fun h => nc (Or.inr (Or.inr ((x _).mp h).2))
    have s : insert t (K \ {i} ∪ X) ⊆ insert t (K ∪ X) :=
      insert_subset_insert _ (union_subset_union sdiff_subset Subset.rfl)
    have lt : (K \ {i}).card < m := by rw [← he,← erase_eq]; exact card_erase_lt_of_mem ik
    have recur : Done G t y ((K \ {i}) ∩ D) ((K \ {i}) \ D) X := by
      refine ih _ lt (sdiff_subset.trans ka) ?_ ?_ rfl
      · intro j hj g
        exact mem_sdiff.mpr ⟨r _ hj g,fun e => nc (Or.inr (Or.inl (mem_singleton.mp e ▸ g)))⟩
      intro j hj h
      refine mem_sdiff.mpr ⟨cl _ hj (anc_mono (fun _ => Subset.rfl) s h),?_⟩
      intro eq
      obtain rfl := mem_singleton.mp eq
      obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
      rcases p.cases_head with e|⟨b,e,q⟩
      · subst v; simp [nt,ni] at hv
      exact last _ ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,s hv,q⟩) e
    by_cases id' : i ∈ D
    · have il := mem_inter.mpr ⟨ik,id'⟩
      have iu : i ∉ U := fun h => (mem_sdiff.mp h).2 id'
      refine do_action (D := L) (U := U) il
        (a_action hr ev x (by rwa [lk]) (ka ik) il iu nc (by rwa [lk])) ?_
      have l : (K \ {i}) ∩ D = L \ {i} := by ext j; simp only [L,mem_inter,mem_sdiff,mem_singleton]; clear * - i j K D; tauto
      have u : (K \ {i}) \ D = U := by ext j; simp only [U,mem_sdiff,mem_singleton]; clear * - j K id'; grind
      rwa [l,u] at recur
    have iu : i ∈ U := mem_sdiff.mpr ⟨ik,id'⟩
    have il : i ∉ L := fun h => id' (mem_inter.mp h).2
    have f : Fixed G V y (R 3) i := by
      by_contra no
      exact id' ((cut _).mpr ⟨ka ik,no,fun r => nc (Or.inr (Or.inl r))⟩)
    obtain ⟨s₁,s₂⟩ := a_pass hr ev x (D := L) (U := U) (by rwa [lk]) (by rwa [lk])
      (fun j h => ((cut j).mp (mem_inter.mp h).2).2.1) iu il f (by rwa [lk])
    refine do_middle (D := L) iu ?_ ?_
    · apply Or.inr
      simp only [Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,
        List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty]
      have bt := (end_sep ev co (U := ∅) (X := X) (by simp) (fun j h => ((x _).mp h).2)).1
      simpa [isolateRole,remove,snoc5_values,state5] using
        (show DSep (under G L) {i} L ((U \ {i}) ∪ {t}) ∧
          (¬ (∃ j ∈ X, j ∈ ancestors G X) ∨
          DSep G {t} X ∅ ∧ DSep (bar G L) {i} X (insert t (L ∪ (U \ {i})))) from
          ⟨s₁,Or.inr ⟨bt,s₂⟩⟩)
    have l : (K \ {i}) ∩ D = L := by ext j; simp only [L,mem_inter,mem_sdiff,mem_singleton]; clear * - j K id'; grind
    have u : (K \ {i}) \ D = U \ {i} := by ext j; simp only [U,mem_sdiff,mem_singleton]; clear * - i j K D; tauto
    rwa [l,u] at recur
end
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y b : Fin n} {X V D U K : Finset (Fin n)}

private theorem remove_group (sub : K ⊆ X)
    (sep : DSep (bar G D) {y} (X \ K) (insert t ((D ∪ U) ∪ K)))
    (done : Done G t y D U K) : Done G t y D U X := by
  induction he : X.card using Nat.strong_induction_on generalizing X with
  | ind m ih =>
    by_cases xk : X ⊆ K
    · rw [Subset.antisymm xk sub]; exact done
    obtain ⟨b,bx,bk⟩ := not_subset.mp xk
    have sk : K ⊆ X \ {b} := fun i hi =>
      mem_sdiff.mpr ⟨sub hi,fun e => bk (mem_singleton.mp e ▸ hi)⟩
    apply do_last bx
    · apply Or.inl
      have s := sepMove sep (mem_sdiff.mpr ⟨bx,bk⟩)
      have eq : (X \ K).erase b ∪ insert t ((D ∪ U) ∪ K) =
          insert t (D ∪ (U ∪ (X \ {b}))) := by
        ext i
        have v : i ∈ K → i ∈ X := fun h => sub h
        have w : i = b → i ∉ K := by rintro rfl; exact bk
        simp only [mem_erase,mem_union,mem_insert,mem_sdiff,mem_singleton]; clear * - v w t D U; tauto
      rw [eq] at s
      simpa [Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,isolateRole,remove,snoc5_values,state5] using s
    have lt : (X \ {b}).card < m := by rw [← he,← erase_eq]; exact card_erase_lt_of_mem bx
    exact ih _ lt sk (sep_left sep.symm (sdiff_subset_sdiff sdiff_subset Subset.rfl)).symm rfl

private theorem b_start (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (co : Colors G V t y (R 2) (R 3))
    (cut : Actions G V t y (R 2) (R 3) D)
    (rem : Remaining G V t y (R 2) (R 3) X) :
    Done G t y D (R 2 \ D) X := by
  classical
  induction he : X.card using Nat.strong_induction_on generalizing X with
  | ind m ih =>
    by_cases all : ∀ i ∈ X, Core G V t y (R 2) (R 3) i
    · let K := (R 3).filter (Blue G V y (R 3))
      have x : Target G V y (R 3) K := fun _ => mem_filter
      have sub : K ⊆ X := fun i h =>
        rem.2.1 _ (mem_filter.mp h).1 (Or.inr (Or.inr (mem_filter.mp h).2))
      have da : D ⊆ R 2 := fun _ h => ((cut _).mp h).1
      apply remove_group sub
      · have s := b_ignore hg hr hv ev co cut rem (X \ K) sdiff_subset
          (Or.inr ⟨all,fun i h l => (mem_sdiff.mp h).2
            (mem_filter.mpr ⟨rem.1 (mem_sdiff.mp h).1,l⟩)⟩)
        rw [union_sdiff_of_subset da]
        rwa [Finset.sdiff_sdiff_eq_self sub] at s
      have q := a_start hg hr hv ev co x cut (Subset.rfl : R 2 ⊆ R 2)
        (fun _ h _ => h) (fun _ h _ => h)
      rwa [inter_eq_right.mpr da] at q
    push Not at all
    obtain ⟨b,bx,nc,last⟩ := choose_last hg (rem.1.trans
      (show R 3 ⊆ V by rw [ev]; exact subset_union_right.trans (subset_insert _ _))) all
    apply do_last bx (b_rule hg hr hv ev co cut rfl rem bx nc last)
    have lt : (X \ {b}).card < m := by rw [← he,← erase_eq]; exact card_erase_lt_of_mem bx
    refine ih _ lt ⟨sdiff_subset.trans rem.1,?_,?_⟩ rfl
    · intro i hi u
      exact mem_sdiff.mpr ⟨rem.2.1 _ hi u,fun e => nc (mem_singleton.mp e ▸ u)⟩
    intro i hi h
    refine mem_sdiff.mpr ⟨rem.2.2 _ hi (anc_mono (fun _ => Subset.rfl) sdiff_subset h),?_⟩
    intro e
    obtain rfl := mem_singleton.mp e
    obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    rcases p.cases_head with eq|⟨c,g,q⟩
    · exact (mem_sdiff.mp hj).2 (by simp [eq])
    exact last _ ((mem_ancestors_iff_reaches _ _ _).mpr ⟨j,(mem_sdiff.mp hj).1,q⟩) g
private theorem refined_action (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3))
    (cut : ∀ a, a ∈ D ↔ a ∈ R 2 ∧ ¬ Fixed G V y (R 3) a ∧ ¬ Red G V t y (R 2) a)
    (pass : U = R 2 \ D) :
    DSep (under G D) {y} D (R 3 ∪ (U ∪ {t})) := by
  obtain ⟨ty,_,_,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  have da : D ⊆ R 2 := fun _ h => ((cut _).mp h).1
  apply sep_coloring (fun i => Zone G V y i ∧ i ∉ V)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact ⟨Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _)),ny⟩
  · exact fun i hi h => h.2 (by simp [ev,da hi])
  have eq : {y} ∪ D ∪ (R 3 ∪ (U ∪ {t})) = insert y V := by
    rw [pass,ev]; ext i
    have z : i ∈ D → i ∈ R 2 := fun h => da h
    simp only [mem_union,mem_insert,mem_singleton,mem_sdiff]; clear * - z t y i; tauto
  rw [eq]
  intro c hc i hi ni j hj nj
  have ac := anc_mono (sub_under G D) Subset.rfl hc
  have aux (k) (hk : k ∈ insert c (under G D c)) (nk : k ∉ R 3 ∪ (U ∪ {t})) :
      (Zone G V y k ∧ k ∉ V) ↔ Zone G V y c := by
    have kd (kv : k ∈ V) : k ∈ D := by
      rw [pass] at nk; rw [ev] at kv
      simp only [mem_union,mem_insert,mem_singleton,mem_sdiff] at nk kv; clear * - nk kv; tauto
    rcases mem_insert.mp hk with rfl|e
    · refine ⟨And.left,fun z => ⟨z,fun kv => ?_⟩⟩
      obtain ⟨ka,nf,_⟩ := (cut _).mp (kd kv)
      rcases z with u|⟨h,ht,hh,u⟩
      · exact hidden_top ny u kv
      have d := (band_pure hg hr hv ev hh ht).resolve_right
        (fun d => disjoint_left.mp d (self_scope u) (mem_insert_of_mem ka))
      exact nf ⟨h,ht,hh,d,u⟩
    have nv : k ∉ V := fun kv => (mem_sdiff.mp e).2 (kd kv)
    rw [and_iff_left nv,zone_edge ac (mem_sdiff.mp e).1 nv]
  exact (aux _ hi ni).trans (aux _ hj nj).symm
theorem associated_case (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape39.F.bindSets R) t y)
    (ha : ¬ DSep G {t} (R 2) ∅) : Shape39.H n G R := by
  classical
  let V := insert t (R 2 ∪ R 3)
  let D := (R 2).filter (fun i => ¬ Fixed G V y (R 3) i ∧ ¬ Red G V t y (R 2) i)
  have cut : Actions G V t y (R 2) (R 3) D := fun _ => mem_filter
  have da : D ⊆ R 2 := filter_subset _ _
  have co := get_colors hg hr hv ha (V := V) rfl
  have s := b_start hg hr hv rfl co cut (X := R 3) ⟨Subset.rfl,fun _ h _ => h,fun _ h _ => h⟩
  let U := R 2 \ D
  have eq : R 2 \ U = D := Finset.sdiff_sdiff_eq_self da
  unfold Shape39.H
  apply GraphCond.Pruned.base
  refine Or.inr (Or.inr (Or.inl ⟨U,sdiff_subset,?_,?_⟩))
  · have w := refined_action hg hr hv (V := V) rfl (D := D) cut (U := U) rfl
    simpa [W_2,Crit.HoldsSets,Mut.graphSets,roleUnion,isolateSet,snoc4_values,eq,
      hr.treatment,hr.outcome] using w
  have q : regroup ![[0],[1],[2],[4],[3]] (isolateSet R 0 U) = state5 t y D U (R 3) := by
    funext i
    rcases (show ∀ v : Fin 5, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 by decide) i with
      rfl|rfl|rfl|rfl|rfl <;> simp [regroup,roleUnion,isolateSet,snoc4_values,state5,
        hr.treatment,hr.outcome,eq]
  rw [q]
  exact s
end
end Shape36Aux.Nested
end

theorem necessary : Formula.SetNecessary F H := by
  intro n G hg R t y hr hv
  by_cases hw : W_1.HoldsSets G R
  · exact necessary_when_W1 hg hr hv hw
  apply Shape36Aux.Nested.associated_case hg hr hv
  simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment] using hw

end IdTheory.Discovered.Shape39

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape39.F IdTheory.Discovered.Shape39.H :=
  IdTheory.Discovered.Shape39.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape39.F IdTheory.Discovered.Shape39.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape39.necessary

#print axioms IdTheory.Discovered.Shape39.necessary
