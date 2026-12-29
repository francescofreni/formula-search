import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetNecessity
import Mathlib.Tactic.FieldSimp

namespace IdTheory.Discovered.Shape31

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b | a) P(t | b) P(y | a, b, t))) / ((sum_{b, y} P(b | a) P(t | b) P(y | a, b, t)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 {2}) (.mul (.prob 0 {3}) (.prob 1 {0, 2, 3})))) (.sum {1, 3} (.mul (.prob 3 {2}) (.mul (.prob 0 {3}) (.prob 1 {0, 2, 3})))))))

/-- The criterion: (((({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {B} | {T, A} in G)) ∧ ¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({Y} ⊥ {A, B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A, B} in G[under T])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({Y} ⊥ {A} | {T, B} in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [3] [0, 2])) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2]))) (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [3]))))))

/-- When a variable `C` may be removed, from A: (({B} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {A, B, T} in G)); from B: ((({T} ⊥ {C} | {B} in G) ∧ (({Y} ⊥ {C} | {A, B, T} in G) ∨ ({T} ⊥ {C} | {A, B} in G))) ∨ (({Y} ⊥ {C} | {A, B, T} in G) ∧ ({A} ⊥ {C} | {B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [2, 3, 0])), (.or (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3, 0]) (.dsep ⟨[], []⟩ [0] [4] [2, 3]))) (.and (.dsep ⟨[], []⟩ [1] [4] [2, 3, 0]) (.dsep ⟨[], []⟩ [2] [4] [3])))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): ({T} ⊥ {A} | {B} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [0] [2] [3])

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

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): (({B} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {B} | {C} in G) ∧ ({Y} ⊥ {C} | {A, B, T} in G)). -/
def W_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.and (.dsep ⟨[], []⟩ [0] [3] [4]) (.dsep ⟨[], []⟩ [1] [4] [2, 3, 0])))

/-- Its criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({Y} ⊥ {T} | {A} in G[under T])) ∨ (({Y} ⊥ {A} | {T, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T])) ∨ (({A} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {A, B} in G[under T]))). -/
def C_2 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [1] [0] [2]))) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [3]))) (.and (.dsep ⟨[], []⟩ [2] [3] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3])))))))

/-- Its removals: (({T, B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_2_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: (¬(T ∈ An(Y) in G) ∧ ¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_2_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the effect: P(y | a, b, do(t)) averaged: ({T} ⊥ {Y} | {A, B} in G[under T]). -/
def W_2_2 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_2_2 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: ((({C} ⊥ {B} | {A} in G[bar T]) ∧ (¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])); ((({C} ⊥ {A} | {B} in G[bar T]) ∧ (¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])). -/
def D_2_2 : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[0], []⟩ [4] [3] [2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3])), (.or (.and (.dsep ⟨[0], []⟩ [4] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2.sets
    (GraphCond.or (GraphCond.viaWhole W_2_1 ![[0], [1], [2], [3]] (C_2_1.pruned D_2_1))
    (GraphCond.viaWhole W_2_2 ![[0], [1], [2], [3]] (C_2_2.pruned D_2_2)))) D_2

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], []] H_1)
    (GraphCond.via 1 W_2 ![[0], [1], [2, 3], []] H_2))) D
/-
Guide to the set necessity proof for Shape31

1. ProductAverage is the accepted SetShape13 proof. Facts contains
   graph and Markov lemmas from SetNecessity. The calculations through
   prune_shape are adapted from SetShape31/Sufficient, with the proved
   observational Markov property replacing the do-calculus hypothesis.
   whole_step and part_step transport universal validity to the
   product-average theorem. reduce_necessary implements removal.

2. one_term bounds a single contribution using the probability of
   treatment. rare_obstruction and mask_obstruction are positive
   four-state witness constructions. inner_test, common_test and
   select_test give restrictions on the ancestral moral graph.

3. Screen, screen_case and reduction turn exclusion of certain paths
   to the outcome into a valid partition for part_step. In particular
   it suffices to consider b in B dependent on t given B minus b,
   and the component of b in the ancestors of A and b after deleting A.

4. Relay.shortcut_any and canonical_failure reduce a hypothetical
   failure to a DAG where every unbound vertex is a root and the
   parents of Y also point directly to every child of Y.

5. Trials.twin augments two independent binary models with a bit at
   one vertex of B. By varying its law we obtain moment identities
   from universal validity. Trials.proxy and Trials.full_proxy turn
   these identities into separations using binary completeness.

6. Trials.no_ancestor_B rules out descendants of treatment in B.
   Trials.late forces a descendant in A. The final path argument
   restricts the parents of treatment and applies the separations
   in each remaining case. Trials.canonical_impossible completes
   the contradiction.
-/
/- The product-average theorem from SetShape13. -/
namespace ProductAverage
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

end ProductAverage

/- Ancestral graph lemmas and global Markov property from SetNecessity. -/
namespace Facts
section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Reaches (G : Graph ι) (a b : ι) : Prop :=
  Relation.ReflTransGen (fun i j => i ∈ G j) a b

theorem reaches_of_iterate_addParents (G : Graph ι) (U : Finset ι) (k : ℕ) :
    ∀ i ∈ (addParents G)^[k] U, ∃ j ∈ U, Reaches G i j := by
  induction k with
  | zero =>
    intro i hi
    exact ⟨i, hi, .refl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    rcases mem_union.mp hi with hprev | hparent
    · exact ih i hprev
    · obtain ⟨j, hj, hij⟩ := (mem_filter.mp hparent).2
      obtain ⟨l, hl, hjl⟩ := ih j hj
      exact ⟨l, hl, hjl.head hij⟩

theorem iterate_finset_fixed (f : Finset ι → Finset ι)
    (hf : ∀ U, U ⊆ f U) (U : Finset ι) :
    f (f^[Fintype.card ι] U) = f^[Fintype.card ι] U := by
  let S (k : ℕ) := f^[k] U
  have hstep (k : ℕ) : S (k + 1) = f (S k) := Function.iterate_succ_apply' f k U
  have hconstant {k : ℕ} (he : f (S k) = S k) (j : ℕ) : S (k + j) = S k := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.add_succ, hstep, ih, he]
  change f (S (Fintype.card ι)) = S (Fintype.card ι)
  by_contra hne
  have hlt (k : ℕ) (hk : k ≤ Fintype.card ι) : (S k).card < (S (k + 1)).card := by
    rw [hstep]
    apply card_lt_card
    refine ssubset_of_subset_of_ne (hf _) ?_
    intro he
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
    exact hne (by rw [hj, hconstant he.symm]; exact he.symm)
  have hlower (k : ℕ) (hk : k ≤ Fintype.card ι + 1) : k ≤ (S k).card := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h₁ := ih (by omega)
      have h₂ := hlt k (by omega)
      omega
  exact (Nat.not_succ_le_self _) ((hlower _ le_rfl).trans (card_le_univ _))

omit [Fintype ι] [DecidableEq ι] in
theorem subset_iterate_finset (f : Finset ι → Finset ι)
    (hf : ∀ U, U ⊆ f U) (U : Finset ι) (n : ℕ) :
    U ⊆ f^[n] U := by
  induction n with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hf _)

theorem anc_iff_reaches {G : Graph ι} {S : Finset ι} {q : ι} :
    q ∈ ancestors G S ↔ ∃ w ∈ S, Reaches G q w := by
  constructor
  · exact reaches_of_iterate_addParents G S _ q
  · rintro ⟨w, hw, h⟩
    have hbase : S ⊆ ancestors G S :=
      subset_iterate_finset (addParents G) (fun _ => subset_union_left) S _
    have hclosed : addParents G (ancestors G S) = ancestors G S :=
      iterate_finset_fixed (addParents G) (fun _ => subset_union_left) S
    have aux {i j : ι} (p : Reaches G i j) : j ∈ ancestors G S → i ∈ ancestors G S := by
      induction p with
      | refl => exact id
      | @tail u j _ huj ih =>
        intro hj
        apply ih
        rw [← hclosed]
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, j, hj, huj⟩)
    exact aux h (hbase hw)

end

section

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
theorem parent_on_path {G : Graph ι} {u v : ι} (h : Reaches G u v) (hne : v ≠ u) :
    ∃ p, Reaches G u p ∧ p ∈ G v := by
  rcases h.cases_tail with h | ⟨p, hup, hpv⟩
  · exact (hne h).elim
  · exact ⟨p, hup, hpv⟩

omit [DecidableEq ι] in
theorem rank_le_reaches {G : Graph ι} {rank : ι → ℕ}
    (hrank : ∀ i, ∀ j ∈ G i, rank j < rank i) {u v : ι} (p : Reaches G u v) :
    rank u ≤ rank v := by
  induction p with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (hrank _ _ h).le

omit [DecidableEq ι] in
theorem mem_parent_no_reverse {G : Graph ι} (hG : Acyclic G)
    {u v : ι} (hp : u ∈ G v) : ¬ Reaches G v u := by
  intro h
  obtain ⟨rank, hrank⟩ := hG
  exact (Nat.not_lt_of_ge (rank_le_reaches hrank h)) (hrank _ _ hp)

omit [DecidableEq ι] in
theorem reaches_asymm_of_ne {G : Graph ι} (hG : Acyclic G)
    {u v : ι} (h : Reaches G u v) (hne : v ≠ u) : ¬ Reaches G v u := by
  intro p
  obtain ⟨w, huw, hwv⟩ := parent_on_path h hne
  exact mem_parent_no_reverse hG hwv (p.trans huw)

omit [DecidableEq ι] in
theorem reaches_sub {G H : Graph ι} (hsub : H.Sub G)
    {u v : ι} (p : Reaches H u v) : Reaches G u v := by
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (hsub _ h)

end
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

theorem paClosed (G : Graph ι) (S : Finset ι)
    {i : ι} (hi : i ∈ ancestors G S) : G i ⊆ ancestors G S := by
  intro j hj
  have h : addParents G (ancestors G S) = ancestors G S :=
    iterate_finset_fixed _ (fun _ => subset_union_left) _
  rw [← h]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

theorem ancSelf (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S :=
  subset_iterate_finset (addParents G) (fun _ => subset_union_left) _ _

theorem marginalAnc (hG : Acyclic G) (M : Model G V) {A : Finset ι}
    (hA : ∀ i ∈ A, G i ⊆ A) {S : Finset ι} (hs : S ⊆ A) (x : ∀ i, V i) :
    marg M.joint S x = ∑ z ∈ off (A \ S) x, ∏ i ∈ A, M.cpt i z (z i) := by
  obtain ⟨r, hr⟩ := hG
  have drop (U : Finset ι) (hu : A ⊆ U) :
      (∑ z ∈ off (U \ S) x, ∏ i ∈ U, M.cpt i z (z i)) =
      ∑ z ∈ off (A \ S) x, ∏ i ∈ A, M.cpt i z (z i) := by
    induction U using Finset.strongInduction with
    | H U ih =>
      by_cases he : U = A
      · rw [he]
      obtain ⟨i, hi, hi'⟩ := (ssubset_iff_of_subset hu).mp (ssubset_of_subset_of_ne hu (Ne.symm he))
      obtain ⟨m, hm, hmax⟩ := (U \ A).exists_max_image r ⟨i, mem_sdiff.mpr ⟨hi, hi'⟩⟩
      obtain ⟨hmU, hmA⟩ := mem_sdiff.mp hm
      have hchild (j) (hj : j ∈ U) : m ∉ G j := by
        intro h
        have hjA : j ∉ A := fun e => hmA (hA j e h)
        exact (not_lt_of_ge (hmax j (mem_sdiff.mpr ⟨hj,hjA⟩))) (hr j m h)
      have hsub : A ⊆ U.erase m := fun j hj =>
        mem_erase.mpr ⟨fun e => hmA (e ▸ hj), hu hj⟩
      have hmem : m ∈ U \ S := mem_sdiff.mpr ⟨hmU,fun h => hmA (hs h)⟩
      have her : (U \ S).erase m = U.erase m \ S := by
        ext; simp [and_assoc]
      rw [← ih _ (erase_ssubset hmU) hsub, ← insert_erase hmem,
        sum_off_insert (notMem_erase _ _), her]
      refine sum_congr rfl fun z _ => ?_
      calc
        _ = ∑ u : V m, M.cpt m z u * ∏ j ∈ U.erase m, M.cpt j z (z j) := by
          refine sum_congr rfl fun u _ => ?_
          have localEq (j) (hj : j ∈ U) : M.cpt j (Function.update z m u) = M.cpt j z :=
            M.local_ j _ _ fun k hk =>
              Function.update_of_ne (by rintro rfl; exact hchild j hj hk) _ _
          conv_lhs => arg 1; rw [← insert_erase hmU]
          rw [prod_insert (notMem_erase _ _), Function.update_self, localEq m hmU]
          congr 1
          exact prod_congr rfl fun j hj => by
            rw [Function.update_of_ne (ne_of_mem_erase hj), localEq j (mem_of_mem_erase hj)]
        _ = _ := by rw [← sum_mul, M.norm, one_mul]
  rw [← drop univ (subset_univ A)]
  unfold marg Model.joint
  congr 1
  ext; simp [off]

theorem massPos (M : Model G V) (S : Finset ι) (x : ∀ i, V i) :
    marg M.joint S x ≠ 0 := by
  have h (z : ∀ i, V i) : 0 < M.joint z := prod_pos fun i _ => M.pos i z _
  exact (marg_pos (fun z => (h z).le) S (h x)).ne'

set_option maxHeartbeats 1000000 in
theorem markov (hG : Acyclic G) (M : Model G V) {X Y Z : Finset ι}
    (h : DSep G X Y Z) (x : ∀ i, V i) :
    cond M.joint X (Y ∪ Z) x = cond M.joint X Z x := by
  let A := ancestors G (X ∪ Y ∪ Z)
  let R := (addNeighbours G A Z)^[Fintype.card ι] (X \ Z)
  have hR : X \ Z ⊆ R :=
    subset_iterate_finset (addNeighbours G A Z) (fun _ => subset_union_left) _ _
  have hd : Disjoint R (Y \ Z) := h.1
  have hcl : addNeighbours G A Z R = R :=
    iterate_finset_fixed _ (fun _ => subset_union_left) _
  have hpa : ∀ i ∈ A, G i ⊆ A := fun _ => paClosed G _
  have hadj {i j : ι} (hi : i ∈ R) (hj : j ∉ Z) (e : moralAdj G A i j) : j ∈ R := by
    rw [← hcl]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hj, i, hi, e⟩)
  let mix (u v : ∀ i, V i) := fun i => if i ∈ R then u i else v i
  let sw (p : (∀ i, V i) × (∀ i, V i)) := (mix p.1 p.2, mix p.2 p.1)
  have inv (p) : sw (sw p) = p := by
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ R <;> simp [sw, mix, hi]
  have he {S} {u : ∀ i, V i} (hu : u ∈ off (A \ S) x) (i) (hi : i ∉ A ∨ i ∈ S) :
      u i = x i := (mem_filter.mp hu).2 i (by simp only [mem_sdiff]; tauto)
  have hsub : X ∪ Y ∪ Z ⊆ A := ancSelf _ _
  unfold cond
  rw [div_eq_div_iff (massPos M _ _) (massPos M _ _), ← union_assoc,
    marginalAnc hG M hpa hsub, marginalAnc hG M hpa (show Z ⊆ A from subset_union_right.trans hsub),
    marginalAnc hG M hpa (show X ∪ Z ⊆ A from union_subset
      (subset_union_left.trans (subset_union_left.trans hsub)) (subset_union_right.trans hsub)),
    marginalAnc hG M hpa (show Y ∪ Z ⊆ A from union_subset
      (subset_union_right.trans (subset_union_left.trans hsub)) (subset_union_right.trans hsub)),
    sum_mul_sum, sum_mul_sum, ← sum_product', ← sum_product']
  refine sum_nbij' sw sw ?_ ?_ (fun p _ => inv p) (fun p _ => inv p) ?_
  · rintro ⟨u,v⟩ hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    apply mem_product.mpr
    constructor <;> refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    · change mix u v i = _
      simp only [mix, mem_sdiff, mem_union] at hi ⊢
      split
      · apply he hu; simp only [mem_union]; tauto
      · apply he hv
        by_contra hn
        exact ‹i ∉ R› (hR (mem_sdiff.mpr (by tauto)))
    · change mix v u i = _
      simp only [mix, mem_sdiff, mem_union] at hi ⊢
      split
      · apply he hv
        by_contra hn
        exact disjoint_left.mp hd ‹i ∈ R› (mem_sdiff.mpr (by tauto))
      · apply he hu; simp only [mem_union]; tauto
  · rintro ⟨u,v⟩ hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    apply mem_product.mpr
    constructor <;> refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    · change mix u v i = _
      simp only [mix, mem_sdiff, mem_union] at hi ⊢
      split
      · apply he hu
        by_contra hn
        simp only [mem_union] at hn
        exact disjoint_left.mp hd ‹i ∈ R› (mem_sdiff.mpr (by tauto))
      · apply he hv
        by_contra hn
        simp only [mem_union] at hn
        exact ‹i ∉ R› (hR (mem_sdiff.mpr (by tauto)))
    · change mix v u i = _
      simp only [mix, mem_sdiff, mem_union] at hi ⊢
      split
      · apply he hv; simp only [mem_union]; tauto
      · apply he hu; simp only [mem_union]; tauto
  · rintro ⟨u,v⟩ hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    have hz (i) (hi : i ∈ Z) : u i = v i :=
      (he hu i (Or.inr (mem_union_right _ hi))).trans (he hv i (Or.inr hi)).symm
    dsimp only [sw]
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have eq (a b c : ∀ i, V i) (e : ∀ j ∈ insert i (G i), mix a b j = c j) :
        M.cpt i (mix a b) (mix a b i) = M.cpt i c (c i) := by
      rw [e i (mem_insert_self _ _), M.local_ i _ c (fun j hj => e j (mem_insert_of_mem hj))]
    by_cases hl : ∃ j ∈ insert i (G i), j ∈ R ∧ j ∉ Z
    · obtain ⟨j,hj,hjr,_⟩ := hl
      have reach (k) (hk : k ∈ insert i (G i)) (hkz : k ∉ Z) : k ∈ R := by
        rcases mem_insert.mp hj with rfl | hj
        · rcases mem_insert.mp hk with rfl | hk
          · exact hjr
          · exact hadj hjr hkz ⟨hi,hpa _ hi hk,Or.inl hk⟩
        · rcases mem_insert.mp hk with rfl | hk
          · exact hadj hjr hkz ⟨hpa _ hi hj,hi,Or.inr (Or.inl hj)⟩
          · exact hadj hjr hkz ⟨hpa _ hi hj,hpa _ hi hk,Or.inr (Or.inr ⟨i,hi,hj,hk⟩)⟩
      rw [eq u v u, eq v u v] <;> intro k hk <;> by_cases h : k ∈ Z
      all_goals first | simp [mix, hz _ h] | simp [mix, reach k hk h]
    · rw [eq u v v, eq v u u, mul_comm] <;> intro k hk <;> by_cases h : k ∈ Z
      all_goals first | simp [mix, hz _ h] | simp [mix, show k ∉ R from fun h' => hl ⟨k,hk,h',h⟩]

end

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem sepEmpty (G : Graph (Fin n)) (X Z : Finset (Fin n)) :
    DSep G X ∅ Z := by
  constructor
  · simp [DSepDir]
  · have hh (A) : (addNeighbours G A Z)^[n] ∅ = ∅ :=
      Function.iterate_fixed (by simp [addNeighbours]) _
    simp [DSepDir, hh]

end

end Facts

/- Calculation of the normalized average, adapted from SetShape31.
Only the observational Markov property is needed. -/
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
private theorem markov {Y Z K : Finset ι} (hyz : Disjoint Y Z)
    (hyk : Disjoint Y K) (hzk : Disjoint Z K) (hs : DSep G Y Z K)
    (z : ∀ i, V i) :
    cond M.joint Y (Z ∪ K) z = cond M.joint Y K z := by
  exact Facts.markov hG M hs z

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
/- Function-valued sums and conditional averages, adapted from SetShape32.
Free S f says that varying the values of S leaves f unchanged. -/
noncomputable section
set_option maxHeartbeats 500000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

abbrev Fn (V : ι → Type) := (∀ j, V j) → ℝ

def total (A : Finset ι) (f : Fn V) : Fn V := fun x => ∑ z ∈ off A x, f z

def Free (A : Finset ι) (f : Fn V) : Prop :=
  ∀ x, ∀ z ∈ off A x, f z = f x

variable {A B S U Z X Y T J K : Finset ι} {f g : Fn V}

theorem free_cond (p : Fn V) (h : Disjoint A (B ∪ S)) :
    Free A (cond p B S) :=
  fun _ _ hz => cond_congr p B S (agree_off hz h)

theorem Free.mul (hf : Free A f) (hg : Free A g) : Free A (f * g) :=
  fun x z hz => congrArg₂ (· * ·) (hf x z hz) (hg x z hz)

theorem Free.div (hf : Free A f) (hg : Free A g) : Free A (f / g) :=
  fun x z hz => congrArg₂ (· / ·) (hf x z hz) (hg x z hz)

theorem total_empty (f : Fn V) : total ∅ f = f := by
  funext x
  simp [total, off_empty]

theorem total_union (h : Disjoint A B) (f : Fn V) :
    total (A ∪ B) f = total A (total B f) := by
  rw [union_comm]
  exact funext fun x => split_sum h.symm x f

theorem total_comm (h : Disjoint A B) (f : Fn V) :
    total A (total B f) = total B (total A f) := by
  rw [← total_union h, union_comm, total_union h.symm]

theorem Free.totalOf (hf : Free A f) (h : Disjoint A B) : Free A (total B f) := by
  induction B using Finset.induction_on generalizing f with
  | empty => simpa [total_empty] using hf
  | @insert i B hi ih =>
    rw [disjoint_insert_right] at h
    have e : total (insert i B) f =
        total B (fun z => ∑ u : V i, f (Function.update z i u)) :=
      funext fun x => sum_off_insert hi x f
    rw [e]
    apply ih _ h.2
    intro x z hz
    refine sum_congr rfl fun u _ => hf _ _ ?_
    rw [off, mem_filter]
    refine ⟨mem_univ _, fun j hj => ?_⟩
    by_cases e : j = i
    · subst j; simp
    · rw [Function.update_of_ne e, Function.update_of_ne e]
      exact (mem_filter.mp hz).2 _ hj

theorem total_mul (h : Free A f) (g : Fn V) :
    total A (f * g) = f * total A g := by
  funext x
  simp only [total, Pi.mul_apply, mul_sum]
  exact sum_congr rfl fun z hz => congrArg (· * g z) (h x z hz)

variable (M : Model G V)

def P (A S : Finset ι) : Fn V := cond M.joint A S

def av (A S : Finset ι) (f : Fn V) := total A (P M A S * f)

theorem Ppos (A S : Finset ι) (x : ∀ j, V j) : 0 < P M A S x :=
  div_pos (joint_pos M _ _) (joint_pos M _ _)

theorem Pfree (h : Disjoint A (B ∪ S)) : Free A (P M B S) :=
  free_cond M.joint h

theorem Pchain (A B S : Finset ι) :
    P M (A ∪ B) S = P M A S * P M B (A ∪ S) := by
  rw [union_comm]
  exact funext fun z => chain _ _ _ _ z (joint_pos M _ _)

theorem av_total (h : Disjoint A (B ∪ S)) :
    av M A S (P M B (A ∪ S)) = P M B S := by
  obtain ⟨hab, has⟩ := disjoint_union_right.mp h
  exact funext fun x => total_set M.joint hab has x (fun _ _ => joint_pos M _ _)

theorem av_mul (h : Free A f) (S : Finset ι) (g : Fn V) :
    av M A S (f * g) = f * av M A S g := by
  unfold av
  rw [mul_left_comm, total_mul h]

theorem total_P (h : Disjoint A S) : total A (P M A S) = 1 :=
  funext fun x => normalized M h x

theorem av_const (h : Disjoint A S) (hf : Free A f) : av M A S f = f := by
  rw [av, mul_comm, total_mul hf, total_P M h, mul_one]

theorem av_pos (A S : Finset ι) (hf : ∀ z, 0 < f z) (x : ∀ j, V j) :
    0 < av M A S f x :=
  sum_pos (fun z _ => mul_pos (Ppos M _ _ z) (hf z)) ⟨x, by simp [off]⟩

theorem av_free (h : Disjoint A (B ∪ S)) (hf : Free A f) : Free A (av M B S f) :=
  ((Pfree M h).mul hf).totalOf (disjoint_union_right.mp h).1

theorem av_split (h : Disjoint B (A ∪ S)) (f : Fn V) :
    av M (A ∪ B) S f = av M A S (av M B (A ∪ S) f) := by
  unfold av
  rw [total_union (disjoint_union_right.mp h).1.symm, Pchain, mul_assoc, total_mul (Pfree M h)]

theorem av_split0 (h : Disjoint A B) (f : Fn V) :
    av M (A ∪ B) ∅ f = av M A ∅ (av M B A f) := by
  rw [av_split M (by simpa using h.symm), union_empty]

omit [Fintype ι] in
theorem dj (h : Disjoint A B) (k : Disjoint A S) : Disjoint A (B ∪ S) :=
  disjoint_union_right.mpr ⟨h,k⟩

theorem av_change (h : P M A S = P M A Z) (f : Fn V) :
    av M A S f = av M A Z f := by rw [av, av, h]

theorem av_marg (h : Disjoint A B) (hf : Free A f) :
    av M A ∅ (av M B A f) = av M B ∅ f := by
  rw [← av_split0 M h, union_comm, av_split0 M h.symm, av_const M h hf]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem div_cancel (f g : Fn V) (h : ∀ x, 0 < f x) : f * g / f = g := by
  funext x
  exact mul_div_cancel_left₀ _ (h x).ne'

/- Normalization of the inner average. -/
def num (T Y A B : Finset ι) : Fn V :=
  av M B A (P M T B * P M Y (T ∪ (A ∪ B)))

def ratio (T Y A B : Finset ι) : Fn V :=
  num M T Y A B / av M B A (P M T B)

def shape (T Y A B : Finset ι) : Fn V := av M A ∅ (ratio M T Y A B)

theorem denom (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B) :
    total Y (num M T Y A B) = av M B A (P M T B) := by
  unfold num av
  rw [total_comm hyb, total_mul (Pfree M (dj hyb hya)), total_mul (Pfree M (dj hyt hyb)),
    total_P M (dj hyt (dj hya hyb)), mul_one]

theorem eval_shape {n : ℕ} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} (hr : Binding (k := 2) R t y)
    {G' : Graph (Fin n)} {V' : Fin n → Type} [∀ i, Fintype (V' i)] [∀ i, DecidableEq (V' i)]
    (N : Model G' V') (x : ∀ j, V' j) :
    (F.bindSets R).eval N.joint x = shape N (R 0) (R 1) (R 2) (R 3) x := by
  have h := hr.disjoint 1 3 (by decide)
  have den := denom N (hr.disjoint 1 0 (by decide)) (hr.disjoint 1 2 (by decide)) h
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, SetFormula.eval_div]
  let f := P N (R 3) (R 2) * (P N (R 0) (R 3) * P N (R 1) (R 0 ∪ (R 2 ∪ R 3)))
  change av N (R 2) ∅ (total (R 3) f / total (R 1 ∪ R 3) f) x = _
  rw [total_union h, shape, ratio, ← den]
  rfl

theorem ratio_fixed (e : P M Y (T ∪ (A ∪ B)) = f) (hf : Free B f) :
    ratio M T Y A B = f := by
  rw [ratio, num, e, mul_comm, av_mul M hf, mul_comm,
    div_cancel _ _ (av_pos M _ _ (Ppos M _ _))]

section
variable (hG : Acyclic G)
include hG

theorem obs (hs : DSep G Y X S) (hyx : Disjoint Y X)
    (hy : Disjoint Y S) (hx : Disjoint X S) :
    P M Y (X ∪ S) = P M Y S :=
  funext (markov M hG hyx hy hx hs)

theorem indep (hs : DSep G Y X ∅) (h : Disjoint Y X) :
    P M Y X = P M Y ∅ := by
  simpa only [union_empty] using obs M hG hs h (by simp) (by simp)

/- Under the first step the numerator is P(t,y | a). -/
theorem ratio_A (hta : Disjoint T A) (htb : Disjoint T B)
    (hyb : Disjoint Y B) (hab : Disjoint A B) (h : DSep G T A B) :
    ratio M T Y A B = P M Y (T ∪ A) := by
  have e := obs M hG h hta htb hab
  rw [union_comm A B] at e
  rw [ratio, num, union_comm A B, ← e, ← Pchain,
    av_total M (dj (dj htb.symm hyb.symm) hab.symm),
    av_total M (dj htb.symm hab.symm), Pchain, div_cancel _ _ (Ppos M _ _)]

theorem ratio_ignore_B (hyt : Disjoint Y T) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (htb : Disjoint T B) (hab : Disjoint A B)
    (h : DSep G Y B (T ∪ A)) :
    ratio M T Y A B = P M Y (T ∪ A) := by
  apply ratio_fixed M _ (Pfree M (dj hyb.symm (dj htb.symm hab.symm)))
  rw [show T ∪ (A ∪ B) = B ∪ (T ∪ A) by ac_rfl]
  exact obs M hG h hyb (dj hyt hya) (dj htb.symm hab.symm)

theorem shape_ignore (hyt : Disjoint Y T) (hys : Disjoint Y (A ∪ B))
    (hts : Disjoint T (A ∪ B)) (h : DSep G Y (A ∪ B) T) :
    shape M T Y A B = P M Y T := by
  obtain ⟨hya,hyb⟩ := disjoint_union_right.mp hys
  obtain ⟨hta,htb⟩ := disjoint_union_right.mp hts
  have e := obs M hG h hys hyt hts.symm
  rw [union_comm (A ∪ B) T] at e
  rw [shape, ratio_fixed M e (Pfree M (dj hyb.symm htb.symm)),
    av_const M (by simp) (Pfree M (dj hya.symm hta.symm))]

/- If the treatment is independent of B its factor cancels. -/
theorem shape_joint (htb : Disjoint T B) (hab : Disjoint A B)
    (hi : DSep G T B ∅) :
    shape M T Y A B = av M (A ∪ B) ∅ (P M Y (T ∪ (A ∪ B))) := by
  have ht : Free B (P M T ∅) := Pfree M (by simpa using htb.symm)
  rw [shape, ratio, num, indep M hG hi htb, av_mul M ht, av_const M hab.symm ht,
    div_cancel _ _ (Ppos M _ _), av_split0 M hab]

theorem shape_B (hyt : Disjoint Y T) (hyb : Disjoint Y B)
    (hya : Disjoint Y A) (hta : Disjoint T A) (htb : Disjoint T B)
    (hab : Disjoint A B) (hi : DSep G T B ∅) (hy : DSep G Y A (T ∪ B)) :
    shape M T Y A B = av M B ∅ (P M Y (T ∪ B)) := by
  rw [shape_joint M hG htb hab hi, union_left_comm T A B,
    obs M hG hy hya (dj hyt hyb) (dj hta.symm hab), av_split0 M hab,
    av_marg M hab (Pfree M (dj hya.symm (dj hta.symm hab)))]

/- An extra part S of A can be summed out if neither conditional
reading A needs S. The entire ratio then stays fixed as S varies. -/
theorem remove_A (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hab : Disjoint A B) (hst : Disjoint S T) (hsy : Disjoint S Y)
    (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hb : DSep G B S A) (hy : DSep G Y S (T ∪ (A ∪ B))) :
    shape M T Y (A ∪ S) B = shape M T Y A B := by
  have hs := dj hst (dj hsa hsb)
  have e : ratio M T Y (A ∪ S) B = ratio M T Y A B := by
    have eb := obs M hG hb hsb.symm hab.symm hsa
    have ey := obs M hG hy hsy.symm (dj hyt (dj hya hyb)) hs
    unfold ratio num
    rw [union_comm A S, union_assoc S A B, union_left_comm T S, ey,
      av_change M eb, av_change M eb]
  have fr : Free S (ratio M T Y A B) := by
    have ft := Pfree M (dj hst hsb)
    exact (av_free M (dj hsb hsa) (ft.mul (Pfree M (dj hsy hs)))).div
      (av_free M (dj hsb hsa) ft)
  rw [shape, av_split0 M hsa.symm, e, av_const M hsa fr]
  rfl

/- For removals from B we first compare numerators. Summing over Y
then gives the equality of the denominators. -/
theorem remove_B (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hst : Disjoint S T) (hsy : Disjoint S Y) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hd : (DSep G T S B ∧ (DSep G Y S (T ∪ (A ∪ B)) ∨ DSep G T S (A ∪ B))) ∨
      (DSep G Y S (T ∪ (A ∪ B)) ∧ DSep G A S B)) :
    shape M T Y A (B ∪ S) = shape M T Y A B := by
  have hsk := dj hsb hsa
  have hy := dj hyt (dj hya hyb)
  have shift : T ∪ (A ∪ (B ∪ S)) = S ∪ (T ∪ (A ∪ B)) := by ac_rfl
  have eq : num M T Y A (B ∪ S) = num M T Y A B := by
    unfold num
    rw [av_split M hsk, shift, union_comm B S]
    rcases hd with ⟨ht, hi⟩ | ⟨hey, ha⟩
    · have move : T ∪ (A ∪ B) = (B ∪ A) ∪ T := by ac_rfl
      have hci : DSep G T S (B ∪ A) ∨ DSep G Y S ((B ∪ A) ∪ T) := by
        rw [← move, union_comm B A, or_comm]
        exact hi
      rw [move] at hy
      have ey : av M S (B ∪ A) (P M Y (S ∪ ((B ∪ A) ∪ T))) =
          P M Y ((B ∪ A) ∪ T) :=
        funext (collapse M hG hsk hst (dj htb hta).symm hsy hy hci)
      rw [obs M hG ht hst.symm htb hsb, av_mul M (Pfree M (dj hst hsb)),
        move, ey]
    · have ey := obs M hG hey hsy.symm hy (dj hst (dj hsa hsb))
      have es := obs M hG ha.symm hsa hsb hab
      rw [union_comm A B] at es
      have fy := Pfree M (dj hsy (dj hst (dj hsa hsb)))
      rw [ey, av_change M es, mul_comm, av_mul M fy, av_total M (dj hst hsb), mul_comm]
  rw [shape, shape, ratio, ratio, ← denom M hyt hya (dj hyb hsy.symm),
    eq, denom M hyt hya hyb]

/- In the split step the extra part S contributes the same positive
factor to both sums. The remaining B is averaged with its law given A. -/
theorem split_step (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (htb : Disjoint T B) (hab : Disjoint A B)
    (hst : Disjoint S T) (hsy : Disjoint S Y) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hb : DSep G B S A) (ht : DSep G T B S) (hy : DSep G Y S (T ∪ (A ∪ B))) :
    shape M T Y A (B ∪ S) = av M (A ∪ B) ∅ (P M Y (T ∪ (A ∪ B))) := by
  have es := obs M hG hb.symm hsb hsa hab.symm
  have et := obs M hG ht htb hst.symm hsb.symm
  have ey := obs M hG hy hsy.symm (dj hyt (dj hya hyb)) (dj hst (dj hsa hsb))
  have fy := Pfree M (dj hsy (dj hst (dj hsa hsb)))
  have ft := av_free M (dj hsb.symm hab.symm) (Pfree M (dj htb.symm hsb.symm))
  have shift : T ∪ (A ∪ (B ∪ S)) = S ∪ (T ∪ (A ∪ B)) := by ac_rfl
  have den : av M (B ∪ S) A (P M T (B ∪ S)) = av M S A (P M T S) := by
    rw [av_split M (dj hsb hsa), et, av_change M es, av_const M hab.symm ft]
  rw [shape, ratio, den, num, av_split M (dj hsb hsa), shift, ey, et,
    av_change M es, mul_comm, av_mul M fy, mul_comm, av_mul M ft,
    div_cancel _ _ (av_pos M _ _ (Ppos M _ _)), av_split0 M hab]
end
end
section
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
private theorem treatment_ne : ∀ i : Fin 2, (0 : Fin 4) ≠ i.succ.succ := by decide
private theorem outcome_ne : ∀ i : Fin 2, (1 : Fin 4) ≠ i.succ.succ := by decide

theorem binding_remove (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n) :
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

include hG in
theorem prune_shape (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (hd : (D i).HoldsSets G (isolateRole R i v)) :
    shape M (R 0) (R 1) (R 2) (R 3) =
      shape M (remove R i v 0) (remove R i v 1) (remove R i v 2) (remove R i v 3) := by
  let Q := remove R i v
  have hp : Binding (k := 2) Q t y := binding_remove hR i v
  have hs : ∀ j, Disjoint {v} (Q j) := isolated_disjoint hR hv
  have orig (j : Fin 4) (hj : j ≠ i.succ.succ) : R j = Q j := by
    unfold Q remove
    rw [Function.update_of_ne hj]
  have restore : R i.succ.succ = Q i.succ.succ ∪ {v} := by
    unfold Q remove
    rw [Function.update_self, sdiff_union_of_subset (singleton_subset_iff.mpr hv)]
  have hyt := hp.disjoint 1 0 (by decide)
  have hya := hp.disjoint 1 2 (by decide)
  have hyb := hp.disjoint 1 3 (by decide)
  have hta := hp.disjoint 0 2 (by decide)
  have htb := hp.disjoint 0 3 (by decide)
  have hab := hp.disjoint 2 3 (by decide)
  have shift : Q 0 ∪ (Q 2 ∪ Q 3) = Q 2 ∪ (Q 3 ∪ Q 0) := by ac_rfl
  rw [orig 0 (treatment_ne i), orig 1 (outcome_ne i)]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · change R 2 = Q 2 ∪ {v} at restore
    rw [restore, orig 3 (by decide)]
    simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    refine remove_A M hG hyt hya hyb hab (hs 0) (hs 1) (hs 2) (hs 3) hd.1 ?_
    rw [shift]
    exact hd.2
  · change R 3 = Q 3 ∪ {v} at restore
    rw [restore, orig 2 (by decide)]
    simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
    refine remove_B M hG hyt hya hyb hta htb hab (hs 0) (hs 1) (hs 2) (hs 3) ?_
    rw [shift]
    exact hd
end
set_option maxHeartbeats 1400000
open Facts

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
private theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  have hh (i j : Fin 4) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_,?_,?_,hh 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.treatment] using hh 0 3 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)
  · simpa [hr.outcome] using hh 1 3 (by decide)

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

/-- With a single adjustment set either regrouping has precisely the
product-average condition. -/
theorem one_group (hG : Acyclic G) (hR : Binding R t y) {Z : Finset (Fin n)}
    (ht : Disjoint (R 0) Z) (hy : Disjoint (R 1) Z)
    {Q : Fin 4 → Finset (Fin n)}
    (h0 : Q 0 = R 0) (h1 : Q 1 = R 1) (h2 : Q 2 = Z) (h3 : Q 3 = ∅)
    (hv : ∀ (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))) x,
        av M Z ∅ (P M (R 1) (R 0 ∪ Z)) x = M.effect t y x) :
    H_1 n G Q := by
  have hty := hR.disjoint 0 1 (by decide)
  have b : Binding (k := 2) Q t y := by
    refine ⟨h0.trans hR.treatment, h1.trans hR.outcome, ?_⟩
    have all4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    intro i j hij
    rcases all4 i with rfl | rfl | rfl | rfl <;>
      rcases all4 j with rfl | rfl | rfl | rfl <;>
      first
      | exact (hij rfl).elim
      | simp only [h0, h1, h2, h3, disjoint_empty_left, disjoint_empty_right,
          hty, hty.symm, ht, ht.symm, hy, hy.symm]

  apply ProductAverage.necessary n G hG Q t y b
  intro card M x
  simp only [ProductAverage.F,Formula.bindSets,SetFormula.eval_sum,
    SetFormula.eval_mul,SetFormula.eval_prob,biUnion_insert,singleton_biUnion,biUnion_empty,
    h0,h1,h2,h3,union_empty]
  have e (z : ∀ i, Fin (card i)) : cond M.joint ∅ ∅ z = 1 := by
    rw [cond,union_empty,div_self (massPos M _ _)]
  simp only [e,one_mul]
  exact hv card M x

private theorem one_role {k : ℕ} (Q : Fin k → Finset (Fin n)) (i : Fin k) :
    roleUnion Q [i] = Q i := by simp [roleUnion]

private theorem two_roles {k : ℕ} (Q : Fin k → Finset (Fin n)) (i j : Fin k) :
    roleUnion Q [i,j] = Q i ∪ Q j := by
  simp only [roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
    biUnion_empty, union_empty]

theorem whole_step (hG : Acyclic G) (hR : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hw : DSep G {t} (R 2) (R 3)) : H n G R := by
  rw [← hR.treatment] at hw
  apply GraphCond.Pruned.base
  refine Or.inr (Or.inl ⟨by simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion] using hw, ?_⟩)
  have ht := hR.disjoint 0 2 (by decide)
  have hy := hR.disjoint 1 2 (by decide)

  apply one_group hG hR ht hy (one_role R 0) (one_role R 1) (one_role R 2)
    (show roleUnion R [] = ∅ by simp [roleUnion])
  intro card M x
  rw [← hv card M x,eval_shape hR, shape, ratio_A M hG ht (hR.disjoint 0 3 (by decide))
    (hR.disjoint 1 3 (by decide)) (hR.disjoint 2 3 (by decide)) hw]

theorem part_step (hG : Acyclic G) (hR : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    {S : Finset (Fin n)} (hs : S ⊆ R 3)
    (hb : DSep G (R 3 \ S) S (R 2))
    (ht : DSep G {t} (R 3 \ S) S)
    (hy : DSep G {y} S (insert t (R 2 ∪ (R 3 \ S)))) : H n G R := by
  let B := R 3 \ S
  let I := isolateSet R 1 S
  have sub : B ⊆ R 3 := sdiff_subset
  have hyt := hR.disjoint 1 0 (by decide)
  have hya := hR.disjoint 1 2 (by decide)
  have htb := disjoint_of_subset_right sub (hR.disjoint 0 3 (by decide))
  have hyb := disjoint_of_subset_right sub (hR.disjoint 1 3 (by decide))
  have hab := disjoint_of_subset_right sub (hR.disjoint 2 3 (by decide))
  have hst := disjoint_of_subset_left hs (hR.disjoint 3 0 (by decide))
  have hsy := disjoint_of_subset_left hs (hR.disjoint 3 1 (by decide))
  have hsa := disjoint_of_subset_left hs (hR.disjoint 3 2 (by decide))
  have hsb : Disjoint S B := disjoint_sdiff

  rw [← singleton_union,← hR.treatment,← hR.outcome] at hy
  rw [← hR.treatment] at ht
  apply GraphCond.Pruned.base
  refine Or.inr (Or.inr ⟨S,hs,?_,?_⟩)
  · simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty]
    change DSep G B S (R 2) ∧ DSep G (R 0) B S ∧
      DSep G (R 1) S (R 2 ∪ (B ∪ R 0))
    rw [show R 2 ∪ (B ∪ R 0) = R 0 ∪ (R 2 ∪ B) by ac_rfl]
    exact ⟨hb,ht,hy⟩
  have e : R 3 = B ∪ S := (sdiff_union_of_subset hs).symm
  apply one_group hG hR (dj (hR.disjoint 0 2 (by decide)) htb) (dj hya hyb)
    (Q := regroup ![[0], [1], [2, 3], []] I) (one_role I 0) (one_role I 1)
    (two_roles I 2 3) (show roleUnion I [] = ∅ by simp [roleUnion])
  intro card M x
  rw [← hv card M x,eval_shape hR,e,
    split_step M hG hyt hya hyb htb hab hst hsy hsa hsb hb ht hy]

def Reduced (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) :=
  ∀ i : Fin 2, ∀ v ∈ R i.succ.succ, ¬ (D i).HoldsSets G (isolateRole R i v)

theorem reduce_necessary (hG : Acyclic G)
    (base : ∀ R : Fin 4 → Finset (Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Reduced G R →
      ¬ DSep G {t} (R 2) (R 3) → H n G R)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    H n G R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases hw : DSep G {t} (R 2) (R 3)
    · exact whole_step hG hr hv hw
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      refine GraphCond.Pruned.step R i v hin hd
        (ih _ ((size_remove i v hin).trans_eq hm) (binding_remove hr i v) ?_ rfl)
      intro card M x
      rw [eval_shape (binding_remove hr i v),← prune_shape M hG hr i v hin hd,
        ← eval_shape hr, hv card M x]
    exact base R hr hv (fun i v h d => rem ⟨i,v,h,d⟩) hw

end
set_option maxHeartbeats 2000000
theorem mem_ancestors_singleton_iff {n : ℕ} (G : Graph (Fin n)) (i j : Fin n) :
    i ∈ ancestors G {j} ↔ Reaches G i j := by
  rw [anc_iff_reaches]
  simp

theorem reach_under_or_through {n : ℕ} {G : Graph (Fin n)} (S : Finset (Fin n))
    {s v : Fin n} (p : Reaches G s v) :
    Reaches (under G S) s v ∨ ∃ u ∈ S, Reaches G s u ∧ Reaches G u v := by
  induction p with
  | refl => exact Or.inl .refl
  | @tail i j p he ih =>
    rcases ih with ph | ⟨u, hu, hp, hq⟩
    · by_cases hi : i ∈ S
      · exact Or.inr ⟨i, hi, p, .single he⟩
      · exact Or.inl (ph.tail (mem_sdiff.mpr ⟨he, hi⟩))
    · exact Or.inr ⟨u, hu, hp, hq.tail he⟩

section Sets

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

theorem state_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (state_pos M w).le) S (state_pos M x)

variable {R : Fin 4 → Finset (Fin n)}

theorem eraseA {a : Fin n} (ab : Disjoint A B) (ha : a ∈ A) :
    (A \ {a}) ∪ B = (A ∪ B) \ {a} := by
  have h := disjoint_left.mp ab ha
  ext i
  by_cases e : i = a <;> simp [e,h]

theorem eraseB {b : Fin n} (ab : Disjoint A B) (hb : b ∈ B) :
    A ∪ (B \ {b}) = (A ∪ B) \ {b} := by
  rw [union_comm, eraseA ab.symm hb, union_comm B A]

theorem anc_trans {i j : Fin n} (p : Reaches G i j) (h : j ∈ ancestors G A) :
    i ∈ ancestors G A := by
  obtain ⟨k,hk,q⟩ := anc_iff_reaches.mp h
  exact anc_iff_reaches.mpr ⟨k,hk,p.trans q⟩

theorem anc_sub {i : Fin n} (h : i ∈ ancestors G A) (ab : A ⊆ B) :
    i ∈ ancestors G B := by
  obtain ⟨j,hj,q⟩ := anc_iff_reaches.mp h
  exact anc_iff_reaches.mpr ⟨j,ab hj,q⟩

end Sets
def agree {n : ℕ} {card : Fin n → ℕ} (S : Finset (Fin n))
    (z : ∀ i, Fin (card i)) : Finset (∀ i, Fin (card i)) :=
  univ.filter (fun w => ∀ i ∈ S, w i = z i)

theorem mem_agree {n : ℕ} {card : Fin n → ℕ}
    {S : Finset (Fin n)} {z w : ∀ i, Fin (card i)} :
    w ∈ agree S z ↔ ∀ i ∈ S, w i = z i := by
  simp [agree]

theorem marg_eq_agree {n : ℕ} {card : Fin n → ℕ}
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

abbrev State (n : ℕ) := Fin n → Fin 4

/- The normalizer, multiplied by the probability of a, is at most
the probability of t. This gives a lower bound by a product of three
conditionals and one marginal, even when the treatment is very rare. -/
theorem one_term (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun _ => Fin 4)) (z : State n) :
    cond M.joint (R 2) ∅ z *
      (cond M.joint (R 2) (R 3) z *
       (cond M.joint (R 3) {t} z * cond M.joint {y} (insert t (R 2 ∪ R 3)) z))
        ≤ M.effect t y z := by
  let A := R 2
  let B := R 3
  let T : Finset (Fin n) := {t}
  let Y : Finset (Fin n) := {y}
  let d := av M B A (P M T B)
  have pd := av_pos M B A (Ppos M T B)
  have pn := av_pos M B A (f := P M T B * P M Y (T ∪ (A ∪ B)))
    (fun w => mul_pos (Ppos _ _ _ _) (Ppos _ _ _ _))
  have nn (w) : 0 ≤ ratio M T Y A B w := (div_pos (pn w) (pd w)).le
  have nm (v : State n) (S : Finset (Fin n)) : P M S ∅ v = marg M.joint S v := by
    rw [P,cond, union_empty, marg_empty, ← M.doJoint_empty v,M.sum_doJoint hG,div_one]
  have bt : Disjoint B T := by simp [B,T,(apart hr).2.2.1]
  have ab : Disjoint B A := (apart hr).2.2.2.2.2.symm
  have mono (S U : Finset (Fin n)) (su : S ⊆ U) (x : State n) :
      marg M.joint U x ≤ marg M.joint S x := by
    rw [marg_eq_agree,marg_eq_agree]
    exact sum_le_sum_of_subset_of_nonneg
      (fun w hw => mem_agree.mpr fun i hi => mem_agree.mp hw i (su hi))
      (fun w _ _ => (state_pos M w).le)
  have den : marg M.joint A z * d z ≤ marg M.joint T z := by
    have eq : ∑ w ∈ off B z, marg M.joint (B ∪ T) w = marg M.joint T z := by
      generalize B = U at bt ⊢
      induction U using Finset.induction_on with
      | empty => simp [off_empty]
      | @insert i B hi ih =>
        obtain ⟨hit,hbt⟩ := disjoint_insert_left.mp bt
        rw [insert_union,sum_off_insert hi]
        simp only [sum_marg_insert M.joint (show i ∉ B ∪ T by simp [hi,hit]),ih hbt]
    rw [← eq]
    simp only [d,av,total,Pi.mul_apply,mul_sum]
    refine sum_le_sum fun w hw => ?_
    have ma := marg_congr M.joint A (z := w) (z' := z)
      (by simp only [off,mem_filter] at hw; exact fun i hi => hw.2 i (disjoint_right.mp ab hi))
    rw [← ma,← mul_assoc,P,cond,mul_div_cancel₀ _ (massPos _ _ _)]
    apply le_trans (mul_le_mul_of_nonneg_right (mono B (B ∪ A) subset_union_left w) (Ppos M T B w).le)
    rw [P,cond,mul_div_cancel₀ _ (massPos _ _ _),union_comm]
  have iden : (P M A B z * (P M B T z * P M Y (T ∪ (A ∪ B)) z)) *
      marg M.joint T z =
      P M B A z * (P M T B z * P M Y (T ∪ (A ∪ B)) z) * marg M.joint A z := by
    have b (U W : Finset (Fin n)) : P M U W z * marg M.joint W z = marg M.joint (W ∪ U) z := by
      rw [P,cond,div_mul_cancel₀ _ (massPos _ _ _),union_comm]
    calc
      _ = (P M A B z * (P M B T z * marg M.joint T z)) * P M Y (T ∪ (A ∪ B)) z := by ring
      _ = (P M B A z * marg M.joint A z) * P M T B z * P M Y (T ∪ (A ∪ B)) z := by
        rw [b,b,union_comm T B,← b T B, mul_left_comm, b A B, union_comm B A,mul_comm (P M T B z)]
      _ = _ := by ring
  rw [← hv _ M z,eval_shape hr,hr.treatment,hr.outcome,shape]
  apply le_trans _ (single_le_sum (s := off A z) (f := P M A ∅ * ratio M T Y A B)
    (fun w _ => mul_nonneg (Ppos _ _ _ _).le (nn w)) (show z ∈ off A z by simp [off]))
  apply mul_le_mul_of_nonneg_left _ (Ppos M A ∅ z).le
  change _ ≤ num M T Y A B z / d z
  apply (le_div_iff₀ (pd z)).mpr
  rw [← singleton_union]
  apply (mul_le_mul_iff_left₀ (positive_margin M A z)).mp
  rw [mul_assoc,mul_comm (d z)]
  refine le_trans (mul_le_mul_of_nonneg_left den (mul_nonneg (Ppos M A B z).le
    (mul_nonneg (Ppos M B T z).le (Ppos M Y (T ∪ (A ∪ B)) z).le))) ?_
  erw [iden]
  exact mul_le_mul_of_nonneg_right (single_le_sum
    (f := P M B A * (P M T B * P M Y (T ∪ (A ∪ B)))) (s := off B z)
    (fun w _ => mul_nonneg (Ppos M B A w).le
      (mul_nonneg (Ppos _ _ _ _).le (Ppos _ _ _ _).le))
    (show z ∈ off B z by simp [off])) (positive_margin M A z).le

-- Use four assignments, one for each numerator. If a numerator
-- requires one unlikely table entry, so must its denominator.
theorem rare_obstruction (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (good : Fin n → State n → Fin 4 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 3)

    (w₀ w₁ w₂ w₃ : State n)
    (agreeA : ∀ i ∈ R 2, w₀ i = w₂ i)
    (agreeAB : ∀ i ∈ R 2 ∪ R 3, w₁ i = w₂ i)
    (agreeBT : ∀ i ∈ R 3 ∪ {t}, w₃ i = w₂ i)
    (h₀ : ∀ i, good i w₀ (w₀ i))
    (p q k : Fin n)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (h₂ : ∀ i, i ≠ q → good i w₂ (w₂ i))
    (h₃ : ∀ i, i ≠ k → good i w₃ (w₃ i))
    (c₁ : good p w₁ (w₁ p) ∨ ∀ x, (∀ i ∈ R 3, x i = w₂ i) → (∀ i, good i x (x i)) → False)
    (c₄ : good k w₃ (w₃ k) ∨ ∀ x, (∀ i ∈ ({t} : Finset (Fin n)), x i = w₂ i) → (∀ i, good i x (x i)) → False)
    (c₂ : good q w₂ (w₂ q) ∨ ∀ x, (∀ i ∈ insert t (R 2 ∪ R 3), x i = w₂ i) → (∀ i, good i x (x i)) → False)
    (c₃ : ∀ x, x t = w₂ t → x y = w₂ y → (∀ i, i ≠ t → good i x (x i)) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/4 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let e := min 1 ((L*L*L*L) / (N*N*N*N) / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos (mul_pos (mul_pos hl hl) hl) hl) (mul_pos (mul_pos (mul_pos hn hn) hn) hn)))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*N*N*N*e < L*L*L*L := by
    rw [mul_comm, ← lt_div_iff₀ (mul_pos (mul_pos (mul_pos hn hn) hn) hn)]
    exact (min_le_right _ _).trans_lt (half_lt_self (by
      exact div_pos (mul_pos (mul_pos (mul_pos hl hl) hl) hl) (mul_pos (mul_pos (mul_pos hn hn) hn) hn)))
  let f (i : Fin n) (x : State n) (v : Fin 4) : ℝ := if good i x v then 1 else e
  have fp (i x v) : 0 < f i x v := by unfold f; split <;> first | exact zero_lt_one | exact ep
  have fle (i x v) : f i x v ≤ 1 := by unfold f; split <;> first | exact le_rfl | exact es
  let d (i : Fin n) (x : State n) := ∑ v, f i x v
  have dlo (i x) : 1 ≤ d i x := by
    have hh := single_le_sum (s := univ) (f := f i x) (fun v _ => (fp i x v).le) (mem_univ 3)
    simpa only [f, ite_eq_left (hd i x)] using hh
  have dhi (i x) : d i x ≤ 4 := by
    have hh := sum_le_sum (s := univ) (fun v _ => fle i x v)
    simpa [d] using hh
  have dp (i x) : 0 < d i x := zero_lt_one.trans_le (dlo i x)
  let M : Model G (fun _ => Fin 4) := {
    cpt := fun i x v => f i x v / d i x
    local_ := by
      intro i x x' h
      simp only [d, f, hlocal i x x' h]
    pos := fun i x v => div_pos (fp i x v) (dp i x)
    norm := by
      intro i x
      rw [← sum_div]
      exact div_self (dp i x).ne'
  }
  have hi (i x) : M.cpt i x (x i) ≤ 1 :=
    (div_le_one (dp i x)).mpr ((fle _ _ _).trans (dlo i x))
  have low (i x) (h : good i x (x i)) : 1 / 4 ≤ M.cpt i x (x i) := by
    change _ ≤ f i x _ / d i x
    rw [show f i x (x i) = 1 from ite_eq_left h]
    exact one_div_le_one_div_of_le (dp _ _) (dhi _ _)
  have upper (x : State n) (S : Finset (Fin n)) (h : ¬ ∀ i ∈ S, good i x (x i)) :
      ∏ i ∈ S, M.cpt i x (x i) ≤ e := by
    obtain ⟨i, hin⟩ := not_forall.mp h
    obtain ⟨hiS,hbad⟩ := not_imp.mp hin
    rw [← mul_prod_erase _ _ hiS]
    apply le_trans (mul_le_of_le_one_right (M.pos i x _).le
      (prod_le_one₀ (fun j _ => (M.pos j x _).le) (fun j _ => hi j x)))
    change f i x _ / d i x ≤ e
    rw [show f i x (x i) = e from ite_eq_right hbad]
    exact div_le_self ep.le (dlo i x)
  have lower (x : State n) (k : Fin n) (h : ∀ i, i ≠ k → good i x (x i)) :
      e * L ≤ M.joint x := by
    have eq : L = ∏ _i : Fin n, (1/4 : ℝ) := by simp [L]
    rw [eq, ← mul_prod_erase _ _ (mem_univ k), Model.joint,
      ← mul_prod_erase _ _ (mem_univ k), ← mul_assoc]
    refine mul_le_mul ?_ (prod_le_prod₀ (by intros; norm_num)
      (fun i hi => low i x (h i (ne_of_mem_erase hi)))) (prod_nonneg (by intros; norm_num)) (M.pos _ _ _).le
    change _ ≤ f k x _ / d k x
    rw [← mul_div_assoc, mul_one]
    exact div_le_div₀ (fp _ _ _).le (by unfold f; split; exact es; exact le_rfl)
      (dp _ _) (dhi _ _)
  have lo₀ : L ≤ M.joint w₀ := by
    have eq : L = ∏ _i : Fin n, (1/4 : ℝ) := by simp [L]
    rw [eq]
    exact prod_le_prod₀ (by intros; norm_num) (fun i _ => low i w₀ (h₀ i))
  have up (P : State n → ℝ) (S : Finset (Fin n)) (z : State n)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ e) : marg P S z ≤ N * e := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, e := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : State n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
      _ = _ := by simp [N]

  obtain ⟨hty,ta,tb,hya,hyb,_⟩ := apart hr
  let z := w₂
  have u₃ : M.effect t y z ≤ N * e := by
    apply up
    intro w hw
    unfold Model.doJoint
    split
    next hh =>
      exact upper w _ fun h => c₃ w (hh t (by simp))
        (hw y (by simp)) (fun i hi => h i (by simp [hi]))
    next => exact ep.le
  have lm (z : State n) (S : Finset (Fin n)) (w : State n) (h : ∀ i ∈ S, w i = z i) :
      M.joint w ≤ marg M.joint S z := by
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => (state_pos M w).le) (mem_agree.mpr h)

  have bound (z : State n) (U W : Finset (Fin n)) (w : State n) (k : Fin n)
      (hw : ∀ i ∈ U ∪ W, w i = z i) (hk : ∀ i, i ≠ k → good i w (w i))
      (hc : good k w (w k) ∨ ∀ x, (∀ i ∈ W, x i = z i) → (∀ i, good i x (x i)) → False) :
      L / N ≤ cond M.joint U W z := by
    rw [cond,div_le_div_iff₀ hn (positive_margin M _ _)]
    rcases hc with h|h
    · have low' : L ≤ M.joint w := by
        rw [show L = ∏ _i : Fin n, (1/4 : ℝ) by simp [L]]
        refine prod_le_prod₀ (by intros; norm_num) fun i _ => low i w ?_
        by_cases e : i = k
        · exact e.symm ▸ h
        exact hk i e
      have hu : marg M.joint W z ≤ N := by
        rw [marg_eq_agree]
        calc
          _ ≤ ∑ _w ∈ agree W z, (1:ℝ) := sum_le_sum fun x _ =>
            prod_le_one₀ (fun i _ => (M.pos _ _ _).le) (fun i _ => hi i x)
          _ ≤ ∑ _w : State n, (1:ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; norm_num)
          _ = _ := by simp [N]
      exact mul_le_mul (low'.trans (lm z _ _ hw)) hu (positive_margin _ _ _).le (positive_margin _ _ _).le
    have hu := up M.joint W z fun x hx => upper x univ fun g => h x hx (fun i => g i (mem_univ _))
    calc
      _ ≤ L * (N * e) := mul_le_mul_of_nonneg_left hu hl.le
      _ = (e * L) * N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((lower w k hk).trans (lm z _ _ hw)) hn.le

  have l₂ : L / N ≤ cond M.joint {y} (insert t (R 2 ∪ R 3)) z :=
    bound z _ _ w₂ q (fun _ _ => rfl) h₂ c₂
  have nm (v : State n) (S : Finset (Fin n)) : cond M.joint S ∅ v = marg M.joint S v := by
    rw [cond, union_empty, marg_empty, ← M.doJoint_empty v, M.sum_doJoint hG,div_one]
  have l₀ : L ≤ cond M.joint (R 2) ∅ z := by
    rw [nm]

    exact lo₀.trans (lm z _ _ agreeA)
  have l₁ := bound z _ _ w₁ p agreeAB h₁ c₁
  have l₃ := bound z _ _ w₃ k agreeBT h₃ c₄
  have nl := (div_pos hl hn).le
  have bad : L * (L/N * (L/N * (L/N))) ≤ N * e := by
    apply le_trans _ u₃
    apply le_trans _ (one_term hG hr hv M z)
    exact mul_le_mul l₀ (mul_le_mul l₁ (mul_le_mul l₃ l₂ nl (nl.trans l₃))
      (mul_nonneg nl nl) (nl.trans l₁)) (mul_nonneg nl (mul_nonneg nl nl)) (hl.le.trans l₀)
  apply (not_lt_of_ge _ small)
  calc
    _ = (L * (L/N * (L/N * (L/N)))) * (N*N*N) := by
      rw [show (L * (L/N * (L/N * (L/N)))) * (N*N*N) = L * ((L/N * N) * ((L/N * N) * (L/N * N))) by ring, div_mul_cancel₀ _ hn.ne']
      ring
    _ ≤ (N*e) * (N*N*N) := mul_le_mul_of_nonneg_right bad (mul_pos (mul_pos hn hn) hn).le
    _ = _ := by ring

theorem sep_coloring {X Y Z : Finset (Fin n)} (P : Fin n → Prop)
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

theorem reach_cut_last {Z : Finset (Fin n)} {u v : Fin n}
    (p : Reaches G u v) : Reaches (under G Z) u v ∨ u ∈ ancestors G Z := by
  rcases reach_under_or_through Z p with h | ⟨i,hi,hui,_⟩
  · exact Or.inl h
  · exact Or.inr (anc_iff_reaches.mpr ⟨i,hi,hui⟩)

def ClosedOn (G : Graph (Fin n)) (A : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ c ∈ ancestors G A, ∀ i ∈ insert c (G c), i ∉ A →
    ∀ j ∈ insert c (G c), j ∉ A → (P i ↔ P j)

theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := anc_iff_reaches.mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

-- The treatment component in the ancestors of t and B, avoiding B.
def Linked (G : Graph (Fin n)) (t : Fin n) (B : Finset (Fin n)) (u : Fin n) :=
  ∀ P : Fin n → Prop, P t → (∀ c ∈ ancestors G (insert t B),
    ∀ i ∈ insert c (G c), i ∉ B → ∀ j ∈ insert c (G c), j ∉ B → (P i ↔ P j)) → P u

theorem link_step {c i j : Fin n} (hc : c ∈ ancestors G (insert t B))
    (hi : i ∈ insert c (G c)) (ib : i ∉ B) (hj : j ∈ insert c (G c)) (jb : j ∉ B)
    (h : Linked G t B i) : Linked G t B j :=
  fun P ht he => (he c hc i hi ib j hj jb).mp (h P ht he)

theorem link_self (G : Graph (Fin n)) (t : Fin n) (B : Finset (Fin n)) :
    Linked G t B t := fun _ ht _ => ht

-- Components of the moral graph on the ancestors of A and B, avoiding B.
-- We mark the components meeting A.
def Active (G : Graph (Fin n)) (A B : Finset (Fin n)) (u : Fin n) :=
  ∀ P : Fin n → Prop, (∀ a ∈ A, P a) → (∀ c ∈ ancestors G (A ∪ B),
    ∀ i ∈ insert c (G c), i ∉ B → ∀ j ∈ insert c (G c), j ∉ B → (P i ↔ P j)) → P u

theorem active_step {c i j : Fin n} (hc : c ∈ ancestors G (A ∪ B))
    (hi : i ∈ insert c (G c)) (ib : i ∉ B) (hj : j ∈ insert c (G c)) (jb : j ∉ B)
    (h : Active G A B i) : Active G A B j :=
  fun P ht he => (he c hc i hi ib j hj jb).mp (h P ht he)

theorem active_of_mem {i : Fin n} (hi : i ∈ A) : Active G A B i :=
  fun _ h _ => h _ hi

-- Propagate a forced value back from the outcome, stopping at W.
theorem conflict {W : Finset (Fin n)} (ht : t ∈ W) (hy : y ∉ W)
    {u : Fin n} (hu : u ∈ ancestors (under G W) {y})
    (x : State n) (xy : x y = 1)
    (step : ∀ i, i ∉ W → x i = 1 → i ≠ t →
      i ≠ u ∧ ∀ j ∈ G i, j ∉ W → x j = 1) : False := by
  have h : ∀ i ∈ ancestors (under G W) {y}, i ∉ W ∧ x i = 1 := by
    apply back_prop
    · intro i hi; obtain rfl := mem_singleton.mp hi; exact ⟨hy,xy⟩
    intro i hi j e
    obtain ⟨e,nj⟩ := mem_sdiff.mp e
    exact ⟨nj,(step _ hi.1 hi.2 (ne_of_mem_of_not_mem ht hi.1).symm).2 _ e nj⟩
  exact (step _ (h _ hu).1 (h _ hu).2 (ne_of_mem_of_not_mem ht (h _ hu).1).symm).1 rfl

end Obstacles
section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

/- A test comparing an AB assignment with a TB assignment. When they
agree on B but neither can explain the full conditioning event, a single
rare entry can make the outcome common in the conditional and rare
under intervention. -/
def Mark (G : Graph (Fin n)) (t : Fin n) (A B : Finset (Fin n)) (u : Fin n) :=
  Linked G t (A ∪ B) u ∧ Active G A (insert t B) u

theorem inner_test (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) {u : Fin n}
    (mark : Mark G t (R 2) (R 3) u)
    (hu : u ∈ ancestors (under G (insert t (R 2 ∪ R 3))) {y}) : False := by
  classical
  obtain ⟨ty,ta,tb,ya,yb,_⟩ := apart hr
  let A := R 2 ∪ R 3
  let W := insert t A
  have ny : y ∉ W := by simp [W,A,ty.symm,ya,yb]
  let a : State n := fun i => if i ∈ A then 1 else 0
  let b : State n := fun i => if i ∈ insert t (R 3) then 1 else 2
  let w : State n := fun _ => 1
  let fits (i : Fin n) (x : State n) (v : Fin 4) (z : State n) :=
    v = z i ∧ ∀ j ∈ G i, x j = z j
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ fits i x v a ∨ fits i x v b ∨ (i ≠ u ∧ fits i x v w)
  have one i (h : i ≠ u) : good i w (w i) :=
    Or.inr (Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩))
  have free : u ∉ W := by
    have f : ∀ i ∈ ancestors (under G W) {y}, i ∉ W := by
      apply back_prop
      · simpa using ny
      exact fun _ _ _ h => (mem_sdiff.mp h).2
    exact f u hu
  have force (x : State n) (i) (ni : i ∉ W) (e : x i = 1) (h : good i x (x i)) :
      i ≠ u ∧ ∀ j ∈ G i, x j = 1 := by
    have d : i ∉ insert t (R 3) ∧ i ∉ A := ⟨fun h => ni (insert_subset_insert t subset_union_right h),fun h => ni (mem_insert_of_mem h)⟩
    rcases h with h | h | h | h
    · rw [e] at h; contradiction
    · simp [fits,a,d.2,e] at h
    · simp only [fits,b,ite_eq_right d.1,e] at h; exact (by decide : (1 : Fin 4) ≠ 2) h.1 |>.elim
    exact ⟨h.1,h.2.2⟩
  have impossible (x : State n) (hx : ∀ i ∈ W, x i = w i)
      (hg : ∀ i, good i x (x i)) : False := by
    have nd : ∀ i ∈ ancestors G W, x i ≠ 3 := by
      apply back_prop
      · intro i hi; rw [hx _ hi]; exact (by decide : (1 : Fin 4) ≠ 3)
      intro i hi j hj
      rcases hg i with d | d | d | d
      · exact (hi d).elim
      · rw [d.2 _ hj]; unfold a; split <;> decide
      · rw [d.2 _ hj]; unfold b; split <;> decide
      · rw [d.2.2 _ hj]; exact (by decide : (1 : Fin 4) ≠ 3)
    have all (c) (z : State n) (h : fits c x (x c) z) (i) (hi : i ∈ insert c (G c)) :
        x i = z i := (mem_insert.mp hi).elim (fun e => e.symm ▸ h.1) (h.2 i)
    have nozero : x u ≠ 0 := by
      apply mark.1 (fun i => x i ≠ 0)
      · rw [hx _ (mem_insert_self _ _)]; decide
      intro c hc i hi ni j hj nj
      rcases hg c with d | d | d | d
      · exact (nd c hc d).elim
      · rw [all c a d _ hi,all c a d _ hj]; unfold a; rw [ite_eq_right ni,ite_eq_right nj]
      · rw [all c b d _ hi,all c b d _ hj]; unfold b; split_ifs <;> decide
      · rw [all c w d.2 _ hi,all c w d.2 _ hj]
    have notwo : x u ≠ 2 := by
      apply mark.2 (fun i => x i ≠ 2)
      · intro i hi; rw [hx _ (mem_insert_of_mem (mem_union_left _ hi))]; decide
      intro c hc i hi ni j hj nj
      rw [union_insert] at hc

      rcases hg c with d | d | d | d
      · exact (nd c hc d).elim
      · rw [all c a d _ hi,all c a d _ hj]; unfold a; split_ifs <;> decide
      · rw [all c b d _ hi,all c b d _ hj]; unfold b; rw [ite_eq_right ni,ite_eq_right nj]
      · rw [all c w d.2 _ hi,all c w d.2 _ hj]
    have inW := mark.1 (fun i => i ∈ ancestors G W) (ancSelf _ _ (mem_insert_self _ _))
      (fun c hc i hi _ j hj _ => by
        have s : insert c (G c) ⊆ ancestors G W := insert_subset hc (paClosed _ _ hc)
        exact iff_of_true (s hi) (s hj))
    have nothree := nd u inW
    exact (force _ _ free (by omega) (hg u)).1 rfl

  have ha (i) : good i a (a i) := Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)
  have hb (i) : good i b (b i) := Or.inr (Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩))
  refine rare_obstruction hG hr hv good ?_ (fun _ _ => Or.inl rfl) a a w b
    (fun _ h => ite_eq_left (mem_union_left _ h)) (fun _ h => ite_eq_left h)
    (fun i hi => ite_eq_left (by rw [union_comm,singleton_union] at hi; exact hi))
    ha t u t (fun i _ => ha i) one (fun i _ => hb i)
    (Or.inl (ha _)) (Or.inl (hb _)) (Or.inr impossible) ?_
  · intro i x x' h
    funext v
    have e (z : State n) : fits i x v z = fits i x' v z := by
      unfold fits
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h j hj])
    simp only [good,e]
  · intro x _ xy hg
    exact conflict (mem_insert_self _ _) ny hu x xy (fun i ni hi ne =>
      ⟨(force _ _ ni hi (hg i ne)).1, fun j hj _ => (force _ _ ni hi (hg i ne)).2 j hj⟩)

-- A color constant across each family outside W stays constant
-- after adjoining the ancestors of y if it misses all paths to y
-- whose edges start outside W.
def ClosedAt (G : Graph (Fin n)) (L W : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ c ∈ L, ∀ i ∈ insert c (G c), i ∉ W →
    ∀ j ∈ insert c (G c), j ∉ W → (P i ↔ P j)

variable {S W L Z X : Finset (Fin n)} {P : Fin n → Prop} {a : Fin n}

theorem extend_color (hc : ClosedOn G W P)
    (h : ∀ i, P i → i ∈ ancestors (under G W) {y} → False) :
    ClosedAt G (ancestors G (insert y W)) W P ∧ ¬ P y := by
  refine ⟨?_,fun e => h _ e (ancSelf _ _ (mem_singleton_self _))⟩
  intro c ac i hi ni j hj nj
  by_cases aw : c ∈ ancestors G W
  · exact hc c aw i hi ni j hj nj
  have p : Reaches (under G W) c y := by
    obtain ⟨v,hv,q⟩ := anc_iff_reaches.mp ac
    rcases mem_insert.mp hv with rfl|hv
    · exact (reach_cut_last q).resolve_right aw
    exact (aw (anc_iff_reaches.mpr ⟨_,hv,q⟩)).elim
  have no (k) (hk : k ∈ insert c (G c)) (nk : k ∉ W) : ¬ P k := by
    intro e
    apply h k e
    apply (mem_ancestors_singleton_iff _ _ _).mpr
    rcases mem_insert.mp hk with rfl|hk
    · exact p
    exact p.head (mem_sdiff.mpr ⟨hk,nk⟩)
  exact iff_of_false (no i hi ni) (no j hj nj)
theorem inner_color (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    ClosedAt G (ancestors G (insert y (insert t (R 2 ∪ R 3)))) (insert t (R 2 ∪ R 3)) (Mark G t (R 2) (R 3)) ∧
      ¬ Mark G t (R 2) (R 3) y := by
  refine extend_color ?_ (fun _ => inner_test hG hr hv)
  intro c hc i hi ni j hj nj
  have h (i j) (hi : i ∈ insert c (G c)) (ni : i ∉ insert t (R 2 ∪ R 3))
      (hj : j ∈ insert c (G c)) (nj : j ∉ insert t (R 2 ∪ R 3))
      (m : Mark G t (R 2) (R 3) i) : Mark G t (R 2) (R 3) j := by
    obtain ⟨it,ia⟩ := not_or.mp (mt mem_insert.mpr ni)
    obtain ⟨jt,ja⟩ := not_or.mp (mt mem_insert.mpr nj)
    have ac : c ∈ ancestors G (R 2 ∪ insert t (R 3)) := by rw [union_insert]; exact hc
    exact ⟨link_step hc hi ia hj ja m.1,active_step ac hi (fun h => ni (insert_subset_insert t subset_union_right h)) hj (fun h => nj (insert_subset_insert t subset_union_right h)) m.2⟩
  exact ⟨h i j hi ni hj nj,h j i hj nj hi ni⟩

theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ h => (mem_sdiff.mp h).1

-- Uncondition a sink whose unconditioned parents all have the same color.
theorem sink_sep (cl : ClosedAt G L W P)
    (sub : ancestors G (X ∪ {a} ∪ Z) ⊆ L)
    (sink : ∀ c ∈ ancestors G (X ∪ {a} ∪ Z), a ∉ G c)
    (pa : ∀ i ∈ G a, i ∉ W → P i)
    (neg : ∀ i ∈ X, i ≠ a ∧ ¬ P i)
    (cond : ∀ i ∈ W, i ≠ a → i ∈ Z) : DSep G X {a} Z := by
  apply sep_coloring (fun i => ¬ (i = a ∨ P i))
    (fun i hi => not_or.mpr (neg i hi)) (by simp)
  intro c hc i hi ni j hj nj
  apply not_congr
  by_cases ca : c = a
  · subst c
    have yes k (hk : k ∈ insert a (G a)) (nk : k ∉ Z) : k = a ∨ P k := by
      by_cases e : k = a
      · exact Or.inl e
      exact Or.inr (pa k ((mem_insert.mp hk).resolve_left e) (fun m => nk (cond k m e)))
    exact iff_of_true (yes _ hi ni) (yes _ hj nj)
  have no k (hk : k ∈ insert c (G c)) (nk : k ∉ Z) : k ≠ a ∧ k ∉ W := by
    have e : k ≠ a := by
      rintro rfl
      exact (mem_insert.mp hk).elim (Ne.symm ca) (sink _ hc)
    exact ⟨e,fun m => nk (cond k m e)⟩
  obtain ⟨ei,ui⟩ := no i hi ni
  obtain ⟨ej,uj⟩ := no j hj nj
  simp only [ei,ej,false_or]
  exact cl _ (sub hc) _ hi ui _ hj uj

theorem sink_parent {b : Fin n} (hb : b ∈ B) (ht : t ∉ B)
    (hs : ∀ c ∈ ancestors G (insert t B), b ∉ G c)
    (h : ¬ DSep G {t} {b} (B \ {b})) :
    ∃ p ∈ G b, p ∉ B ∧ Linked G t B p := by
  classical
  have hu : {t} ∪ {b} ∪ (B \ {b}) = insert t B := by
    rw [union_assoc, ← insert_eq, ← insert_eq, ← erase_eq, insert_erase hb]
  by_contra hn
  apply h
  apply sep_coloring (fun i => i ∉ B ∧ Linked G t B i)
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨ht,link_self _ _ _⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact fun hi => hi.1 hb
  · rw [hu]
    intro c hc i hi ib j hj jb
    have step (i j) (hi : i ∈ insert c (G c)) (hj : j ∈ insert c (G c))
        (jb : j ∉ B \ {b}) (ip : i ∉ B ∧ Linked G t B i) : j ∉ B ∧ Linked G t B j := by
      by_cases he : j = b
      · subst j
        rcases mem_insert.mp hj with rfl | hj
        · rcases mem_insert.mp hi with rfl | hi
          · exact (ip.1 hb).elim
          exact (hn ⟨_,hi,ip⟩).elim
        exact (hs _ hc hj).elim
      · have nb : j ∉ B := fun h => jb (mem_sdiff.mpr ⟨h,by simp [he]⟩)
        exact ⟨nb,link_step hc hi ip.1 hj nb ip.2⟩
    exact ⟨step i j hi hj jb,step j i hj hi ib⟩

theorem last_vertex (hG : Acyclic G) (bad : Fin n → Prop)
    (fwd : ∀ i j, bad i → Reaches G i j → bad j)
    (nt : ∀ i ∈ S, bad i → Reaches G i t → False)
    (ny : ∀ i ∈ S, bad i → Reaches G i y → False)
    (ex : ∃ i ∈ S, bad i) :
    ∃ a ∈ S, bad a ∧ ∀ c ∈ ancestors G (insert y (insert t S)), a ∉ G c := by
  classical
  obtain ⟨r,le⟩ := hG
  obtain ⟨a,ha,hm⟩ := (S.filter bad).exists_max_image r (by
    obtain ⟨i,hi,h⟩ := ex
    exact ⟨i,mem_filter.mpr ⟨hi,h⟩⟩)
  obtain ⟨ha,ba⟩ := mem_filter.mp ha
  refine ⟨a,ha,ba,?_⟩
  intro c hc e
  obtain ⟨z,hz,q⟩ := anc_iff_reaches.mp hc
  have p : Reaches G a z := q.head e
  rcases mem_insert.mp hz with rfl|hz
  · exact ny a ha ba p
  rcases mem_insert.mp hz with rfl|hz
  · exact nt a ha ba p
  exact not_lt_of_ge (hm z (mem_filter.mpr ⟨hz,fwd a z ba p⟩))
    ((le c a e).trans_le (rank_le_reaches le q))

theorem treatment_sink (hG : Acyclic G) (preT : t ∉ ancestors G S) :
    ∀ c ∈ ancestors G (insert t S), t ∉ G c := by
  intro c hc e
  obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
  rcases mem_insert.mp hv with rfl|hv
  · exact mem_parent_no_reverse hG e p
  exact preT (anc_iff_reaches.mpr ⟨v,hv,p.head e⟩)

end
section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {R : Fin 4 → Finset (Fin n)}

/- A sharper test uses the normalizer at a particular value of A.
If no two ordinary assignments with the required A and T can agree
on B, every summand of that normalizer is small. -/
theorem mask_obstruction (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (good : Fin n → State n → Fin 4 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 3)

    (w₀ w₂ w₃ : State n)
    (agreeA : ∀ i ∈ R 2, w₀ i = w₂ i)
    (agreeBT : ∀ i ∈ {t} ∪ R 3, w₃ i = w₂ i)
    (h₀ : ∀ i, good i w₀ (w₀ i))
    (q k : Fin n)
    (h₂ : ∀ i, i ≠ q → good i w₂ (w₂ i))
    (h₃ : ∀ i, i ≠ k → good i w₃ (w₃ i))
    (c₄ : good k w₃ (w₃ k) ∨ ∀ x, (∀ i ∈ R 3, x i = w₂ i) → (∀ i, good i x (x i)) → False)
    (c₁ : ∀ x v, (∀ i ∈ R 2, x i = w₂ i) → v t = w₂ t → (∀ i ∈ R 3, x i = v i) →
      (∀ i, good i x (x i)) → (∀ i, good i v (v i)) → False)
    (c₃ : ∀ x, x t = w₂ t → x y = w₂ y → (∀ i, i ≠ t → good i x (x i)) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/4 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let e := min 1 ((L*L*L*L) / (N*N*N*N*N) / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos (mul_pos (mul_pos hl hl) hl) hl) (mul_pos (mul_pos (mul_pos (mul_pos hn hn) hn) hn) hn)))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*N*N*N*N*e < L*L*L*L := by
    rw [mul_comm, ← lt_div_iff₀ (mul_pos (mul_pos (mul_pos (mul_pos hn hn) hn) hn) hn)]
    exact (min_le_right _ _).trans_lt (half_lt_self (by
      exact div_pos (mul_pos (mul_pos (mul_pos hl hl) hl) hl) (mul_pos (mul_pos (mul_pos (mul_pos hn hn) hn) hn) hn)))
  let f (i : Fin n) (x : State n) (v : Fin 4) : ℝ := if good i x v then 1 else e
  have fp (i x v) : 0 < f i x v := by unfold f; split <;> first | exact zero_lt_one | exact ep
  have fle (i x v) : f i x v ≤ 1 := by unfold f; split <;> first | exact le_rfl | exact es
  let d (i : Fin n) (x : State n) := ∑ v, f i x v
  have dlo (i x) : 1 ≤ d i x := by
    have hh := single_le_sum (s := univ) (f := f i x) (fun v _ => (fp i x v).le) (mem_univ 3)
    simpa only [f, ite_eq_left (hd i x)] using hh
  have dhi (i x) : d i x ≤ 4 := by
    have hh := sum_le_sum (s := univ) (fun v _ => fle i x v)
    simpa [d] using hh
  have dp (i x) : 0 < d i x := zero_lt_one.trans_le (dlo i x)
  let M : Model G (fun _ => Fin 4) := {
    cpt := fun i x v => f i x v / d i x
    local_ := by
      intro i x x' h
      simp only [d, f, hlocal i x x' h]
    pos := fun i x v => div_pos (fp i x v) (dp i x)
    norm := by
      intro i x
      rw [← sum_div]
      exact div_self (dp i x).ne'
  }
  have hi (i x) : M.cpt i x (x i) ≤ 1 :=
    (div_le_one (dp i x)).mpr ((fle _ _ _).trans (dlo i x))
  have low (i x) (h : good i x (x i)) : 1 / 4 ≤ M.cpt i x (x i) := by
    change _ ≤ f i x _ / d i x
    rw [show f i x (x i) = 1 from ite_eq_left h]
    exact one_div_le_one_div_of_le (dp _ _) (dhi _ _)
  have upper (x : State n) (S : Finset (Fin n)) (h : ¬ ∀ i ∈ S, good i x (x i)) :
      ∏ i ∈ S, M.cpt i x (x i) ≤ e := by
    obtain ⟨i, hin⟩ := not_forall.mp h
    obtain ⟨hiS,hbad⟩ := not_imp.mp hin
    rw [← mul_prod_erase _ _ hiS]
    apply le_trans (mul_le_of_le_one_right (M.pos i x _).le
      (prod_le_one₀ (fun j _ => (M.pos j x _).le) (fun j _ => hi j x)))
    change f i x _ / d i x ≤ e
    rw [show f i x (x i) = e from ite_eq_right hbad]
    exact div_le_self ep.le (dlo i x)
  have lower (x : State n) (k : Fin n) (h : ∀ i, i ≠ k → good i x (x i)) :
      e * L ≤ M.joint x := by
    have eq : L = ∏ _i : Fin n, (1/4 : ℝ) := by simp [L]
    rw [eq, ← mul_prod_erase _ _ (mem_univ k), Model.joint,
      ← mul_prod_erase _ _ (mem_univ k), ← mul_assoc]
    refine mul_le_mul ?_ (prod_le_prod₀ (by intros; norm_num)
      (fun i hi => low i x (h i (ne_of_mem_erase hi)))) (prod_nonneg (by intros; norm_num)) (M.pos _ _ _).le
    change _ ≤ f k x _ / d k x
    rw [← mul_div_assoc, mul_one]
    exact div_le_div₀ (fp _ _ _).le (by unfold f; split; exact es; exact le_rfl)
      (dp _ _) (dhi _ _)
  have lo₀ : L ≤ M.joint w₀ := by
    have eq : L = ∏ _i : Fin n, (1/4 : ℝ) := by simp [L]
    rw [eq]
    exact prod_le_prod₀ (by intros; norm_num) (fun i _ => low i w₀ (h₀ i))
  have up (P : State n → ℝ) (S : Finset (Fin n)) (z : State n)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ e) : marg P S z ≤ N * e := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, e := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : State n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
      _ = _ := by simp [N]

  obtain ⟨hty,ta,tb,hya,hyb,_⟩ := apart hr
  let z := w₂
  have u₃ : M.effect t y z ≤ N * e := by
    apply up
    intro w hw
    unfold Model.doJoint
    split
    next hh =>
      exact upper w _ fun h => c₃ w (hh t (by simp))
        (hw y (by simp)) (fun i hi => h i (by simp [hi]))
    next => exact ep.le
  have lm (z : State n) (S : Finset (Fin n)) (w : State n) (h : ∀ i ∈ S, w i = z i) :
      M.joint w ≤ marg M.joint S z := by
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => (state_pos M w).le) (mem_agree.mpr h)

  have bound (z : State n) (U W : Finset (Fin n)) (w : State n) (k : Fin n)
      (hw : ∀ i ∈ U ∪ W, w i = z i) (hk : ∀ i, i ≠ k → good i w (w i))
      (hc : good k w (w k) ∨ ∀ x, (∀ i ∈ W, x i = z i) → (∀ i, good i x (x i)) → False) :
      L / N ≤ cond M.joint U W z := by
    rw [cond,div_le_div_iff₀ hn (positive_margin M _ _)]
    rcases hc with h|h
    · have low' : L ≤ M.joint w := by
        rw [show L = ∏ _i : Fin n, (1/4 : ℝ) by simp [L]]
        refine prod_le_prod₀ (by intros; norm_num) fun i _ => low i w ?_
        by_cases e : i = k
        · exact e.symm ▸ h
        exact hk i e
      have hu : marg M.joint W z ≤ N := by
        rw [marg_eq_agree]
        calc
          _ ≤ ∑ _w ∈ agree W z, (1:ℝ) := sum_le_sum fun x _ =>
            prod_le_one₀ (fun i _ => (M.pos _ _ _).le) (fun i _ => hi i x)
          _ ≤ ∑ _w : State n, (1:ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; norm_num)
          _ = _ := by simp [N]
      exact mul_le_mul (low'.trans (lm z _ _ hw)) hu (positive_margin _ _ _).le (positive_margin _ _ _).le
    have hu := up M.joint W z fun x hx => upper x univ fun g => h x hx (fun i => g i (mem_univ _))
    calc
      _ ≤ L * (N * e) := mul_le_mul_of_nonneg_left hu hl.le
      _ = (e * L) * N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((lower w k hk).trans (lm z _ _ hw)) hn.le

  have l₂ : L / N ≤ cond M.joint {y} (insert t (R 2 ∪ R 3)) z :=

    bound z _ _ w₂ q (fun _ _ => rfl) h₂ (Or.inr fun x hx h =>
      c₁ x x (fun i hi => hx i (mem_insert_of_mem (mem_union_left _ hi)))
        (hx t (mem_insert_self _ _)) (fun _ _ => rfl) h h)
  have nm (v : State n) (S : Finset (Fin n)) : cond M.joint S ∅ v = marg M.joint S v := by
    rw [cond, union_empty, marg_empty, ← M.doJoint_empty v, M.sum_doJoint hG,div_one]
  have l₀ : L ≤ cond M.joint (R 2) ∅ z := by
    rw [nm]

    exact lo₀.trans (lm z _ _ agreeA)

  have l₃ := bound z _ _ w₃ k agreeBT h₃ c₄
  let A := R 2
  let B := R 3
  let T : Finset (Fin n) := {t}
  let Y : Finset (Fin n) := {y}
  let d := av M B A (P M T B)
  let g := P M Y (T ∪ (A ∪ B))
  have pd := av_pos M B A (Ppos M T B)
  have pn := av_pos M B A (f := P M T B * g)
    (fun w => mul_pos (Ppos _ _ _ _) (Ppos _ _ _ _))
  have nn (w) : 0 ≤ ratio M T Y A B w := (div_pos (pn w) (pd w)).le
  have mono (S U : Finset (Fin n)) (su : S ⊆ U) (x : State n) :
      marg M.joint U x ≤ marg M.joint S x := by
    rw [marg_eq_agree,marg_eq_agree]
    exact sum_le_sum_of_subset_of_nonneg
      (fun w hw => mem_agree.mpr fun i hi => mem_agree.mp hw i (su hi))
      (fun w _ _ => (state_pos M w).le)
  have den : marg M.joint A z * d z ≤ N * (N * e) := by
    simp only [d,av,total,Pi.mul_apply,mul_sum]
    calc
      _ ≤ ∑ _w ∈ off B z, N * e := by
        refine sum_le_sum fun w hw => ?_
        simp only [off,mem_filter] at hw
        have aw (i) (hi : i ∈ A) : w i = z i := hw.2 i (disjoint_left.mp (apart hr).2.2.2.2.2 hi)
        have ma := marg_congr M.joint A aw
        rw [← ma,← mul_assoc,P,cond,mul_div_cancel₀ _ (massPos _ _ _)]
        by_cases h : ∃ x, (∀ i ∈ B ∪ A, x i = w i) ∧ ∀ i, good i x (x i)
        · obtain ⟨x,hx,hh⟩ := h
          apply le_trans (mul_le_mul_of_nonneg_right (mono B (B ∪ A) subset_union_left w)
            (Ppos M T B w).le)
          rw [P,cond,mul_div_cancel₀ _ (massPos _ _ _)]
          refine up _ _ _ fun v hv' => upper _ univ fun h' => c₁ x v
            (fun i hi => (hx i (mem_union_right _ hi)).trans (aw i hi))
            ((hv' t (mem_union_left _ (mem_singleton_self _))).trans (hw.2 t tb))
            (fun i hi => (hx i (mem_union_left _ hi)).trans (hv' i (mem_union_right _ hi)).symm)
            hh (fun i => h' i (mem_univ _))
        apply le_trans (mul_le_of_le_one_right (positive_margin _ _ _).le
          ((div_le_one (positive_margin M B w)).mpr (mono _ (T ∪ B) subset_union_right w)))
        exact up _ _ _ fun x hx => upper _ univ fun hh => h ⟨x,hx,fun i => hh i (mem_univ _)⟩
      _ ≤ ∑ _w : State n, N * e := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => (mul_pos hn ep).le)
      _ = _ := by simp [N]
  have nl := (div_pos hl hn).le
  have main : e * L * (L/N * (L/N)) ≤ marg M.joint A z * num M T Y A B z := by
    have yl : L/N ≤ g z := by simpa only [g,P,T,Y,A,B,singleton_union] using l₂
    have al : e * L ≤ marg M.joint A z * P M B A z := by
      rw [P,cond,mul_div_cancel₀ _ (massPos _ _ _)]
      exact (lower w₂ q h₂).trans (lm _ _ _ (fun _ _ => rfl))
    apply le_trans (mul_le_mul al (mul_le_mul l₃ yl nl (nl.trans l₃)) (mul_nonneg nl nl)
      (mul_pos (positive_margin M A z) (Ppos _ _ _ _)).le)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (single_le_sum
      (f := P M B A * (P M T B * g)) (s := off B z)
      (fun w _ => mul_nonneg (Ppos M B A w).le
        (mul_nonneg (Ppos _ _ _ _).le (Ppos _ _ _ _).le))
      (show z ∈ off B z by simp [off])) (positive_margin M A z).le
  have ul : L * ratio M T Y A B z ≤ N * e := by
    apply le_trans _ u₃
    rw [← hv _ M z,eval_shape hr,hr.treatment,hr.outcome,shape]
    exact (mul_le_mul_of_nonneg_right l₀ (nn z)).trans
      (single_le_sum (s := off A z) (f := P M A ∅ * ratio M T Y A B)
        (fun w _ => mul_nonneg (Ppos _ _ _ _).le (nn w)) (show z ∈ off A z by simp [off]))
  have bad : L * (e * L * (L/N * (L/N))) ≤ N * e * (N * (N * e)) := by
    apply le_trans (mul_le_mul_of_nonneg_left main hl.le)
    apply le_trans _ (mul_le_mul ul den (mul_pos (positive_margin M _ _) (pd _)).le (mul_pos hn ep).le)
    change _ ≤ L * (num M T Y A B z / d z) * (marg M.joint A z * d z)
    rw [mul_assoc L, mul_left_comm (_ / _),div_mul_cancel₀ _ (pd z).ne']
  apply (not_lt_of_ge _ small)
  apply (mul_le_mul_iff_right₀ ep).mp
  calc
    _ = (L * (e * L * (L/N * (L/N)))) * (N*N) := by
      rw [show (L * (e * L * (L/N * (L/N)))) * (N*N) =
        e * (L * (L * ((L/N * N) * (L/N * N)))) by ring, div_mul_cancel₀ _ hn.ne']
      ring
    _ ≤ (N * e * (N * (N * e))) * (N*N) := mul_le_mul_of_nonneg_right bad (mul_pos hn hn).le
    _ = _ := by ring

end

section Signals
variable {n : ℕ} {G : Graph (Fin n)} {t y u : Fin n} {R : Fin 4 → Finset (Fin n)}
    {A B J : Finset (Fin n)}

theorem outside_cut (h : u ∈ ancestors (under G A) B) (dis : Disjoint B A) : u ∉ A :=
  back_prop (under G A) B (· ∉ A) (fun _ hi => disjoint_left.mp dis hi)
    (fun _ _ _ h => (mem_sdiff.mp h).2) _ h

/- A common ancestor reaching t without passing a summed variable
and reaching y without passing t or either role is an obstruction. -/
theorem common_test (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ht : u ∈ ancestors (under G (R 2 ∪ R 3)) {t})
    (hy : u ∈ ancestors (under G (insert t (R 2 ∪ R 3))) {y}) : False := by
  classical
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let A := R 2
  let B := R 3
  let W := insert t (A ∪ B)
  have ny : y ∉ W := by simp [W,A,B,ty.symm,ya,yb]
  have nt : t ∉ A ∪ B := by simp [A,B,ta,tb]
  let a : State n := fun i => if i ∈ A ∪ B then 1 else 0
  let w : State n := fun _ => 1
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ (v = a i ∧ ∀ j ∈ G i, x j = a j) ∨
      (i ≠ u ∧ v = 1 ∧ ∀ j ∈ G i, x j = 1)
  have one i (h : i ≠ u) : good i w (w i) := Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩)
  have ok (i) : good i a (a i) := Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)
  have force (x : State n) (i) (ni : i ∉ A ∪ B) (e : x i = 1) (h : good i x (x i)) :
      i ≠ u ∧ ∀ j ∈ G i, x j = 1 := by
    rcases h with d | d | d
    · rw [e] at d; simp [w] at d
    · simp only [a,ite_eq_right ni,e] at d; exact ((by decide : (1 : Fin 4) ≠ 0) d.1).elim
    exact ⟨d.1,d.2.2⟩
  have no (x : State n) (xt : x t = 1) (hg : ∀ i, good i x (x i)) : False := by
    have f : ∀ i ∈ ancestors (under G (A ∪ B)) {t}, i ∉ A ∪ B ∧ x i = 1 := by
      apply back_prop
      · simpa using And.intro nt xt
      intro i hi j e
      obtain ⟨e,nj⟩ := mem_sdiff.mp e
      exact ⟨nj,(force x i hi.1 hi.2 (hg i)).2 _ e⟩
    exact (force _ _ (f _ ht).1 (f _ ht).2 (hg _)).1 rfl
  refine rare_obstruction hG hr hv good ?_ (fun _ _ => Or.inl rfl) a a w w
    (fun _ h => ite_eq_left (mem_union_left _ h)) (fun _ h => ite_eq_left h)
    (fun _ _ => rfl) ok t u u (fun i _ => ok i) one one (Or.inl (ok _))
    (Or.inr (fun x h => no x (h t (mem_singleton_self _))))
    (Or.inr (fun x h => no x (h t (mem_insert_self _ _)))) ?_
  · intro i x x' h
    funext v
    have e (z : State n) : (∀ j ∈ G i, x j = z j) = (∀ j ∈ G i, x' j = z j) :=
      propext (forall₂_congr fun j hj => by rw [h j hj])
    unfold good
    rw [e a, show (∀ j ∈ G i, x j = 1) = (∀ j ∈ G i, x' j = 1) from e w]
  · intro x _ xy hg
    apply conflict (mem_insert_self _ _) ny hy x xy
    intro i ni hi ne
    have d := force _ _ (fun h => ni (mem_insert_of_mem h)) hi (hg i ne)
    exact ⟨d.1,fun j hj _ => d.2 j hj⟩

/- If t forces the assignment on J, then an A assignment that conflicts
with J forces a small normalizer. Propagate this exclusion through all
families in the ancestors of J and A. -/
theorem select_test (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (jb : J ⊆ R 3) (jt : J ⊆ ancestors (under G (R 2)) {t})
    (link : Active G J (R 2) u)
    (hy : u ∈ ancestors (under G (insert t (R 2))) {y}) : False := by
  classical
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let A := R 2
  let B := R 3
  let W := insert t A
  have ny : y ∉ W := by simp [W,A,ty.symm,ya]
  have nt : t ∉ A ∪ B := by simp [A,B,ta,tb]
  let a : State n := fun i => if i ∈ A then 1 else 0
  let w : State n := fun _ => 1
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ (v = a i ∧ ∀ j ∈ G i, x j = a j) ∨
      (i ≠ u ∧ v = 1 ∧ ∀ j ∈ G i, j ∉ A → x j = 1) ∨ (i ∈ A ∧ v = 2)
  have ok (i) : good i a (a i) := Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)
  have one i (h : i ≠ u) : good i w (w i) := Or.inr (Or.inr (Or.inl ⟨h,rfl,fun _ _ _ => rfl⟩))
  have force (x : State n) (i) (ni : i ∉ A) (e : x i = 1) (h : good i x (x i)) :
      i ≠ u ∧ ∀ j ∈ G i, j ∉ A → x j = 1 := by
    rcases h with d | d | d | d
    · rw [e] at d; simp [w] at d
    · simp only [a,ite_eq_right ni,e] at d; exact ((by decide : (1 : Fin 4) ≠ 0) d.1).elim
    · exact ⟨d.1,d.2.2⟩
    · exact (ni d.1).elim
  have loc (i) (x x' : State n) (h : ∀ j ∈ G i, x j = x' j) : good i x = good i x' := by
    funext v
    have e : (∀ j ∈ G i, x j = a j) = (∀ j ∈ G i, x' j = a j) :=
      propext (forall₂_congr fun j hj => by rw [h j hj])
    have f : (∀ j ∈ G i, j ∉ A → x j = 1) = (∀ j ∈ G i, j ∉ A → x' j = 1) :=
      propext (forall₂_congr fun j hj => by rw [h j hj])
    unfold good
    rw [e,f]
  have noY (x : State n) (_ : x t = w t) (xy : x y = w y)
      (hg : ∀ i, i ≠ t → good i x (x i)) : False := by
    apply conflict (mem_insert_self _ _) ny hy x xy
    intro i ni hi ne
    have d := force _ _ (fun h => ni (mem_insert_of_mem h)) hi (hg i ne)
    exact ⟨d.1,fun j hj nj => d.2 j hj (fun h => nj (mem_insert_of_mem h))⟩
  have prop (U : Finset (Fin n)) (dis : Disjoint U A) (x : State n)
      (h : ∀ i ∈ U, x i = 1) (hg : ∀ i, good i x (x i)) :
      ∀ i ∈ ancestors (under G A) U, i ∉ A ∧ x i = 1 ∧ i ≠ u := by
    apply back_prop
    · intro i hi
      have ni := disjoint_left.mp dis hi
      exact ⟨ni,h _ hi,(force x i ni (h _ hi) (hg i)).1⟩
    intro i hi j e
    obtain ⟨e,nj⟩ := mem_sdiff.mp e
    have f := (force x i hi.1 hi.2.1 (hg i)).2 j e nj
    exact ⟨nj,f,(force x j nj f (hg j)).1⟩
  have clash (x v : State n) (xa : ∀ i ∈ R 2, x i = w i) (vt : v t = w t)
      (xv : ∀ i ∈ R 3, x i = v i) (hx : ∀ i, good i x (x i)) (hv : ∀ i, good i v (v i)) : False := by
    have xj (i) (hi : i ∈ J) : x i = 1 :=
      (xv _ (jb hi)).trans (prop {t} (by simpa using ta) v (by simpa using vt) hv _ (jt hi)).2.1
    have ns : ∀ i ∈ ancestors G (J ∪ A), i ∉ A → x i ≠ 3 := by
      apply back_prop
      · intro i hi ni
        rw [xj _ ((mem_union.mp hi).resolve_right ni)]
        decide
      intro i hi j hj nj
      rcases hx i with d|d|d|d
      · by_cases ia : i ∈ A
        · rw [xa _ ia] at d; simp [w] at d
        exact (hi ia d).elim
      · rw [d.2 _ hj]; unfold a; rw [ite_eq_right nj]; decide
      · rw [d.2.2 _ hj nj]; decide
      · have h := xa _ d.1; rw [d.2] at h; simp [w] at h
    have xu : x u = 1 := by
      apply link (fun i => x i = 1) xj
      intro c hc i hi ni j hj nj
      rcases hx c with d|d|d|d
      · by_cases ca : c ∈ A
        · rw [xa _ ca] at d; simp [w] at d
        exact (ns c hc ca d).elim
      · have f (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A) : x k = 0 := by
          rw [← show a k = 0 from ite_eq_right nk]
          exact (mem_insert.mp hk).elim (by rintro rfl; exact d.1) (d.2 _)
        rw [f _ hi ni,f _ hj nj]
      · have f (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A) : x k = 1 :=
          (mem_insert.mp hk).elim (by rintro rfl; exact d.2.1) (fun e => d.2.2 _ e nk)
        exact iff_of_true (f _ hi ni) (f _ hj nj)
      · have h := xa _ d.1; rw [d.2] at h; simp [w] at h
    exact (force x u (fun h => outside_cut hy (by simp [ty.symm,ya]) (mem_insert_of_mem h)) xu (hx u)).1 rfl
  by_cases ub : u ∈ ancestors (under G A) B
  · refine mask_obstruction hG hr hv good loc (fun _ _ => Or.inl rfl) a w w
      (fun _ hi => ite_eq_left hi) (fun _ _ => rfl) ok u u one one (.inr ?_) clash noY
    exact fun x h hg => (prop B ab.symm x h hg u ub).2.2 rfl
  have ntu : u ∉ ancestors (under G A) {t} := by
    intro ut
    have cut (U V : Finset (Fin n)) (s : A ⊆ U) (h : u ∈ ancestors (under G U) V) :
        u ∈ ancestors (under G (U ∪ B)) V := by
      obtain ⟨i,hi,p⟩ := anc_iff_reaches.mp h
      refine anc_iff_reaches.mpr ⟨i,hi,?_⟩
      have inc : (under G U).Sub (under G A) :=
        fun _ _ h => mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun e => (mem_sdiff.mp h).2 (s e)⟩
      clear hi
      induction p with
      | refl => exact .refl
      | @tail i j p e ih =>
        obtain ⟨e,no⟩ := mem_sdiff.mp e
        exact ih.tail (mem_sdiff.mpr ⟨e,fun h => (mem_union.mp h).elim no
          (fun b => ub (anc_iff_reaches.mpr ⟨i,b,reaches_sub inc p⟩))⟩)
    apply common_test hG hr hv (cut A {t} Subset.rfl ut)
    rw [← insert_union]
    exact cut _ _ (subset_insert _ _) hy
  let L := ancestors (under G A) ({t} ∪ B)
  have nu : u ∉ L := by
    intro h
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp h
    exact (mem_union.mp hv).elim (fun a => ntu (anc_iff_reaches.mpr ⟨v,a,p⟩))
      (fun b => ub (anc_iff_reaches.mpr ⟨v,b,p⟩))
  let v : State n := fun i => if i ∈ L then 1 else if i ∈ A then 2 else 3
  have ov (i) : good i v (v i) := by
    by_cases hi : i ∈ L
    · refine Or.inr (Or.inr (Or.inl ⟨ne_of_mem_of_not_mem hi nu,ite_eq_left hi,?_⟩))
      exact fun j hj nj => ite_eq_left (paClosed _ _ hi (mem_sdiff.mpr ⟨hj,nj⟩))
    by_cases ia : i ∈ A
    · exact Or.inr (Or.inr (Or.inr ⟨ia,by simp [v,hi,ia]⟩))
    exact Or.inl (by simp [v,hi,ia])
  exact mask_obstruction hG hr hv good loc (fun _ _ => Or.inl rfl) a w v
    (fun _ hi => ite_eq_left hi) (fun _ hi => ite_eq_left (ancSelf _ _ hi)) ok u u one
    (fun i _ => ov i) (Or.inl (ov _)) clash noY

end Signals

section
variable {n : ℕ} {G : Graph (Fin n)} {t y u v : Fin n} {R : Fin 4 → Finset (Fin n)}
    {A B J X Y Z S : Finset (Fin n)}

theorem moral_region (G : Graph (Fin n)) {X Y Z : Finset (Fin n)}
    (hd : DSep G X Y Z) :
    ∃ P : Fin n → Prop, (∀ i ∈ X, i ∉ Z → P i) ∧ (∀ i ∈ Y, i ∉ Z → ¬ P i) ∧
    (∀ c ∈ ancestors G (X ∪ Y ∪ Z),
     ∀ i ∈ insert c (G c), i ∉ Z → ∀ j ∈ insert c (G c), j ∉ Z → P i → P j) := by
  let S := ancestors G (X ∪ Y ∪ Z)
  let L := addNeighbours G S Z
  let R := L^[n] (X \ Z)
  have hr : L R = R := by simpa only [Fintype.card_fin] using iterate_finset_fixed L (fun _ => subset_union_left) (X \ Z)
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
    insert_subset hc (fun _ e => paClosed G _ hc e)
  refine Or.inr ⟨jz,i,hir,hu hi,hu hj,?_⟩
  rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
  · exact (he rfl).elim
  · exact Or.inl hj
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr ⟨c,hc,hi,hj⟩)

theorem remB (hr : Binding R t y) (red : Reduced G R) (hv : v ∈ R 3)
    (ht : DSep G {t} {v} (R 3 \ {v})) :
    ¬ DSep G {y} {v} (insert t ((R 2 ∪ R 3) \ {v})) ∧
    ¬ DSep G {t} {v} ((R 2 ∪ R 3) \ {v}) := by
  have h1 : isolateRole R 1 v 1 = {y} := (binding_remove hr 1 v).outcome
  have h0 : isolateRole R 1 v 0 = {t} := (binding_remove hr 1 v).treatment
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _

  rw [← eraseB (apart hr).2.2.2.2.2 hv]
  have d := red 1 v hv
  simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
    roleUnion,List.toFinset_cons,List.toFinset_nil,biUnion_insert,biUnion_empty,
    union_empty,under_empty,bar_empty,h0,h1,h2,h3,h4] at d
  rw [show R 2 ∪ (R 3 \ {v} ∪ ({t} : Finset _)) = insert t (R 2 ∪ (R 3 \ {v})) by
    rw [← singleton_union]; ac_rfl] at d
  exact not_or.mp fun h => d (.inl ⟨ht,h⟩)

/- J separates T from the rest of B. -/
structure Screen (G : Graph (Fin n)) (t y : Fin n) (A B J : Finset (Fin n)) : Prop where
  sub : J ⊆ B
  exclude : ∀ {u}, Active G J A u → u ∈ ancestors (under G (insert t A)) {y} → False
  sep : DSep G {t} (B \ J) J

theorem Screen.single (s : Screen G t y A B J) (tv : t ∉ B) (hv : v ∈ B \ J) :
    DSep G {t} {v} (B \ {v}) := by
  obtain ⟨p,hp,hn,cl⟩ := moral_region _ s.sep
  rw [union_assoc,sdiff_union_of_subset s.sub] at cl
  have sub : J ⊆ B \ {v} := fun i hi => mem_sdiff.mpr ⟨s.sub hi,
    fun e => (mem_sdiff.mp hv).2 (mem_singleton.mp e ▸ hi)⟩
  apply sep_coloring p (fun i hi => hp _ hi (by rw [mem_singleton.mp hi]; exact fun h => tv (s.sub h)))
    (by simpa using hn v hv (mem_sdiff.mp hv).2)
  rw [union_assoc,singleton_union v,← erase_eq,insert_erase (mem_sdiff.mp hv).1]
  rw [erase_eq]
  intro c hc i hi ni j hj nj
  exact ⟨cl _ hc _ hi (mt (@sub i) ni) _ hj (mt (@sub j) nj),
    cl _ hc _ hj (mt (@sub j) nj) _ hi (mt (@sub i) ni)⟩

theorem active_up (d : Disjoint A B) (h : u ∈ ancestors (under G B) A) : Active G A B u := by
  have go : ∀ i ∈ ancestors (under G B) A, i ∈ ancestors G (A ∪ B) ∧ i ∉ B ∧ Active G A B i := by
    apply back_prop
    · exact fun i hi => ⟨ancSelf _ _ (mem_union_left _ hi),disjoint_left.mp d hi,active_of_mem hi⟩
    intro i hi j e
    obtain ⟨e,nj⟩ := mem_sdiff.mp e
    exact ⟨paClosed _ _ hi.1 e,nj,active_step hi.1 (mem_insert_self _ _) hi.2.1
      (mem_insert_of_mem e) nj hi.2.2⟩
  exact (go _ h).2.2

theorem linked_up (h : u ∈ ancestors (under G S) {t}) (nt : t ∉ S) : Linked G t S u := by
  have go : ∀ i ∈ ancestors (under G S) {t}, i ∈ ancestors G (insert t S) ∧ i ∉ S ∧ Linked G t S i := by
    apply back_prop
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact ⟨ancSelf _ _ (mem_insert_self _ _),nt,link_self _ _ _⟩
    intro i hi j e
    obtain ⟨e,nj⟩ := mem_sdiff.mp e
    exact ⟨paClosed _ _ hi.1 e,nj,link_step hi.1 (mem_insert_self _ _) hi.2.1
      (mem_insert_of_mem e) nj hi.2.2⟩
  exact (go _ h).2.2

theorem family_reach {c i : Fin n} (hc : c ∈ ancestors G (A ∪ B)) (no : c ∉ ancestors G B)
    (hi : i ∈ insert c (G c)) (ni : i ∉ B) : i ∈ ancestors (under G B) A := by
  obtain ⟨v,hv,q⟩ := anc_iff_reaches.mp hc
  have va := (mem_union.mp hv).resolve_right (fun h => no (anc_iff_reaches.mpr ⟨_,h,q⟩))
  have cut := (reach_cut_last q).resolve_right no
  rcases mem_insert.mp hi with rfl|e
  · exact anc_iff_reaches.mpr ⟨_,va,cut⟩
  exact anc_iff_reaches.mpr ⟨_,va,cut.head (mem_sdiff.mpr ⟨e,ni⟩)⟩

theorem link_cases (ta : t ∉ A) (ab : Disjoint A B)
    (h : Linked G t (A ∪ B) u) : Linked G t B u ∨ Active G A (insert t B) u := by
  have d : Disjoint A (insert t B) := by simp [ta,ab]
  apply h (fun i => Linked G t B i ∨ Active G A (insert t B) i) (.inl (link_self _ _ _))
  intro c hc i hi ni j hj nj
  rw [← union_insert] at hc
  have step (i j) (hi : i ∈ insert c (G c)) (ni : i ∉ A ∪ B)
      (hj : j ∈ insert c (G c)) (nj : j ∉ A ∪ B)
      (e : Linked G t B i ∨ Active G A (insert t B) i) :
      Linked G t B j ∨ Active G A (insert t B) j := by
    by_cases jt : j = t
    · subst j; exact Or.inl (link_self _ _ _)
    have jb : j ∉ insert t B := by simp [jt,show j ∉ B from fun h => nj (mem_union_right _ h)]
    by_cases ac : c ∈ ancestors G (insert t B)
    · by_cases it : i = t
      · subst i
        exact Or.inl (link_step ac hi (fun e => ni (mem_union_right _ e)) hj
          (fun e => nj (mem_union_right _ e)) (link_self _ _ _))
      exact e.imp (link_step ac hi (fun e => ni (mem_union_right _ e)) hj
        (fun e => nj (mem_union_right _ e))) (active_step hc hi (by
          simp [it,show i ∉ B from fun h => ni (mem_union_right _ h)]) hj jb)
    exact Or.inr (active_up d (family_reach hc ac hj jb))
  exact ⟨step _ _ hi ni hj nj,step _ _ hj nj hi ni⟩

end

section
variable {n : ℕ} {G : Graph (Fin n)} {t y u v : Fin n} {R : Fin 4 → Finset (Fin n)}
    {A B J X Y Z S : Finset (Fin n)}

theorem first_hit (h : u ∈ ancestors G S) : u ∈ ancestors (under G S) S := by
  apply back_prop G S (fun i => i ∈ ancestors (under G S) S) (ancSelf _ _) _ _ h
  intro i hi j hj
  by_cases e : j ∈ S
  · exact ancSelf _ _ e
  exact paClosed _ _ hi (mem_sdiff.mpr ⟨hj,e⟩)

theorem cut_sub (h : S ⊆ Z) : (under G Z).Sub (under G S) :=
  fun _ _ e => mem_sdiff.mpr ⟨(mem_sdiff.mp e).1,fun f => (mem_sdiff.mp e).2 (h f)⟩

theorem Screen.no_link (s : Screen G t y A B J) (tv : t ∉ B)
    (hu : Linked G t B u) (p : Reaches (under G B) u v) (hv : v ∈ B \ J) : False := by
  obtain ⟨P,pt,neg,cl⟩ := moral_region _ s.sep
  rw [union_assoc,sdiff_union_of_subset s.sub,singleton_union] at cl
  have pu : P u := hu P (pt _ (mem_singleton_self _) (fun e => tv (s.sub e))) (by
    intro c hc i hi ni j hj nj
    exact ⟨cl _ hc _ hi (mt (@s.sub i) ni) _ hj (mt (@s.sub j) nj),
      cl _ hc _ hj (mt (@s.sub j) nj) _ hi (mt (@s.sub i) ni)⟩)
  have go (i) (q : Reaches (under G B) u i) (hi : i ∈ ancestors G (insert t B))
      (nj : i ∉ J) : P i := by
    induction q with
    | refl => exact pu
    | tail q e ih =>
      obtain ⟨e,nb⟩ := mem_sdiff.mp e
      have h := fun h => nb (s.sub h)
      exact cl _ hi _ (mem_insert_of_mem e) h _ (mem_insert_self _ _) nj (ih (paClosed _ _ hi e) h)
  exact neg _ hv (mem_sdiff.mp hv).2 (go v p (ancSelf _ _ (mem_insert_of_mem (mem_sdiff.mp hv).1))
    (mem_sdiff.mp hv).2)

theorem screen_color (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (s : Screen G t y (R 2) (R 3) J) (es : S = R 2 ∪ R 3) :
    ClosedAt G (ancestors G (insert y (insert t S))) (insert t S) (Linked G t S) ∧
    ¬ Linked G t S y := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  subst S
  apply extend_color
  · intro c hc i hi ni j hj nj
    have ei := fun h => ni (mem_insert_of_mem h)
    have ej := fun h => nj (mem_insert_of_mem h)
    exact ⟨link_step hc hi ei hj ej,link_step hc hj ej hi ei⟩
  intro i h hy
  have ac : i ∈ ancestors G (insert t (R 2 ∪ R 3)) :=
    h _ (ancSelf _ _ (mem_insert_self _ _)) (fun c hc i hi _ j hj _ => by
      have a := insert_subset hc (paClosed G _ hc)
      exact iff_of_true (a hi) (a hj))
  have no : ¬ Active G (R 2) (insert t (R 3)) i :=
    fun e => inner_test hG hr hv ⟨h,e⟩ hy
  obtain ⟨v,mem,p⟩ := anc_iff_reaches.mp (first_hit ac)
  rcases mem_insert.mp mem with rfl|mem
  · exact common_test hG hr hv (anc_iff_reaches.mpr ⟨_,mem_singleton_self _,
      reaches_sub (cut_sub (subset_insert _ _)) p⟩) hy
  rcases mem_union.mp mem with va|vb
  · exact no (active_up (by simp [ta,ab]) (anc_iff_reaches.mpr ⟨_,va,
      reaches_sub (cut_sub (insert_subset_insert _ subset_union_right)) p⟩))
  by_cases j : v ∈ J
  · apply s.exclude _ (anc_iff_reaches.mpr (by
      obtain ⟨z,hz,q⟩ := anc_iff_reaches.mp hy
      exact ⟨z,hz,reaches_sub (cut_sub (insert_subset_insert _ subset_union_left)) q⟩))
    exact active_up (ab.symm.mono_left s.sub) (anc_iff_reaches.mpr ⟨_,j,
      reaches_sub (cut_sub (subset_union_left.trans (subset_insert _ _))) p⟩)
  exact s.no_link tb ((link_cases ta ab h).resolve_right no)
    (reaches_sub (cut_sub (subset_union_right.trans (subset_insert _ _))) p) (mem_sdiff.mpr ⟨vb,j⟩)

/- Every B vertex outside J must be relevant for the outcome and
for treatment after A is added to the conditioning set. -/
theorem no_terminal (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G R) (s : Screen G t y (R 2) (R 3) J)
    (ha : v ∈ R 3 \ J) (es : S = R 2 ∪ R 3)
    (sink : ∀ c ∈ ancestors G (insert y (insert t S)), v ∉ G c) : False := by
  obtain ⟨_,ta,tb,ya,yb,_⟩ := apart hr
  have nt : t ∉ S := by simp [es,ta,tb]
  have ny : y ∉ S := by simp [es,ya,yb]
  have vs : v ∈ S := by rw [es]; exact mem_union_right _ (mem_sdiff.mp ha).1
  have dep := remB hr red (mem_sdiff.mp ha).1 (s.single tb ha)
  rw [← es] at dep
  obtain ⟨cl,out⟩ := screen_color hG hr hv s es
  obtain ⟨p,hp,np,lp⟩ := sink_parent vs nt
    (fun _ h => sink _ (anc_sub h (subset_insert _ _))) dep.2
  have eq : {y} ∪ {v} ∪ insert t (S \ {v}) = insert y (insert t S) := by
    rw [union_assoc,singleton_union,singleton_union,insert_comm v t,← erase_eq,insert_erase vs]
  apply dep.1
  apply sink_sep cl (by rw [eq]) (by rw [eq]; exact sink)
  · intro i hi ni
    exact link_step (ancSelf _ _ (mem_insert_of_mem vs)) (mem_insert_of_mem hp) np
      (mem_insert_of_mem hi) (fun h => ni (mem_insert_of_mem h)) lp
  · simpa using And.intro (ne_of_mem_of_not_mem vs ny).symm out
  · intro i hi ne
    exact mem_insert.mpr ((mem_insert.mp hi).imp_right fun h => mem_sdiff.mpr ⟨h,by simp [ne]⟩)

theorem covered (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G R) (s : Screen G t y (R 2) (R 3) J) :
    ancestors G (insert y (insert t (R 2 ∪ R 3))) ⊆
      ancestors G (insert y (insert t (J ∪ R 2))) := by
  let L := ancestors G (insert y (insert t (J ∪ R 2)))
  have sub : R 2 ∪ R 3 ⊆ L := by
    by_contra hn
    obtain ⟨a,ha,ba,sink⟩ := last_vertex (t := t) (y := y) (S := R 2 ∪ R 3) hG (fun i => i ∉ L)
      (fun _ _ h p e => h (anc_trans p e))
      (fun _ _ h p => h (anc_trans p (ancSelf _ _ (by simp))))
      (fun _ _ h p => h (anc_trans p (ancSelf _ _ (by simp))))
      (not_subset.mp hn)
    have nj : a ∉ J ∪ R 2 := fun h => ba (ancSelf _ _ (mem_insert_of_mem (mem_insert_of_mem h)))
    have vb := (mem_union.mp ha).resolve_left (fun h => nj (mem_union_right _ h))
    exact no_terminal hG hr hv red s (mem_sdiff.mpr ⟨vb,fun h => nj (mem_union_left _ h)⟩) rfl sink
  intro i hi
  obtain ⟨v,hv',p⟩ := anc_iff_reaches.mp hi
  apply anc_trans p
  rcases mem_insert.mp hv' with rfl|hv'
  · exact ancSelf _ _ (mem_insert_self _ _)
  rcases mem_insert.mp hv' with rfl|hv'
  · exact ancSelf _ _ (mem_insert_of_mem (mem_insert_self _ _))
  exact sub hv'

end
section
variable {n : ℕ} {G : Graph (Fin n)} {t y u v : Fin n} {R : Fin 4 → Finset (Fin n)}
    {A B J X Y Z S : Finset (Fin n)}

theorem away (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (s : Screen G t y (R 2) (R 3) J) {c i : Fin n}
    (hc : c ∈ ancestors G (insert y (insert t (J ∪ R 2))))
    (ht : c ∉ ancestors G (insert t (J ∪ R 2)))
    (hi : i ∈ insert c (G c)) (ni : i ∉ insert t (R 2)) :
    ¬ Active G J (R 2) i := by
  intro h
  apply s.exclude h
  have e : c ∈ ancestors G ({y} ∪ insert t (J ∪ R 2)) := by rwa [singleton_union]
  have q := family_reach e ht (mem_insert_self c (G c)) (fun h => ht (ancSelf _ _ h))
  have p := reaches_sub (cut_sub (insert_subset_insert _ (subset_union_right : R 2 ⊆ J ∪ R 2)))
    ((mem_ancestors_singleton_iff _ _ _).mp q)
  apply (mem_ancestors_singleton_iff _ _ _).mpr
  rcases mem_insert.mp hi with rfl|e
  · exact p
  exact p.head (mem_sdiff.mpr ⟨e,ni⟩)

/- The treatment color and the color from J may be combined outside
the conditioning set. -/
def Side (G : Graph (Fin n)) (t : Fin n) (A B J : Finset (Fin n)) (i : Fin n) :=
  Active G J A i ∨ (i ∉ B ∧ Linked G t (A ∪ B) i)

theorem side_color_cov (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (covg : ancestors G (insert y (insert t (R 2 ∪ R 3))) ⊆
      ancestors G (insert y (insert t (J ∪ R 2)))) (s : Screen G t y (R 2) (R 3) J)
    (Z : Finset (Fin n)) (zs : insert t (R 2) ⊆ Z)
    (active : ∀ i ∈ R 3, i ∉ Z → Active G J (R 2) i) :
    ClosedAt G (ancestors G (insert y (insert t (R 2 ∪ R 3)))) Z
      (Side G t (R 2) (R 3) J) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  obtain ⟨cl,ny⟩ := screen_color hG hr hv s rfl
  intro c hc i hi ni j hj nj
  have cov := covg hc
  have aux (i) (ni : i ∉ Z) (no : ¬Active G J (R 2) i) :
      i ∉ insert t (R 2 ∪ R 3) := by
    rw [← insert_union]
    exact fun h => (mem_union.mp h).elim (mt (@zs i) ni) fun b => no (active i b ni)
  have both (e : Active G J (R 2) i ↔ Active G J (R 2) j) :
      Side G t (R 2) (R 3) J i ↔ Side G t (R 2) (R 3) J j := by
    by_cases a : Active G J (R 2) i
    · exact iff_of_true (Or.inl a) (Or.inl (e.mp a))
    have b := mt e.mpr a
    have ii := aux i ni a
    have jj := aux j nj b
    have ib : i ∉ R 3 := fun h => ii (mem_insert_of_mem (mem_union_right _ h))
    have jb : j ∉ R 3 := fun h => jj (mem_insert_of_mem (mem_union_right _ h))
    simpa only [Side,a,b,ib,jb,not_false_eq_true,true_and,false_or] using
      (cl c hc i hi ii j hj jj)
  by_cases aj : c ∈ ancestors G (J ∪ R 2)
  · have ei := fun h => ni (zs (mem_insert_of_mem h))
    have ej := fun h => nj (zs (mem_insert_of_mem h))
    exact both ⟨active_step aj hi ei hj ej,active_step aj hj ej hi ei⟩
  by_cases atj : c ∈ ancestors G (insert t (J ∪ R 2))
  · rw [← singleton_union] at atj
    have cut : ∀ a, a ∈ ancestors (under G (J ∪ R 2)) {t} →
        a ∈ ancestors (under G (R 2 ∪ R 3)) {t} := by
      apply back_prop
      · exact fun i h => ancSelf _ _ h
      intro a ha b e
      obtain ⟨e,nb⟩ := mem_sdiff.mp e
      have ba : b ∉ R 2 := fun h => nb (mem_union_right _ h)
      have bb : b ∉ R 3 := by
        intro b3
        have bj : b ∉ J := fun h => nb (mem_union_left _ h)
        have aux : Linked G t (R 3) a := linked_up ((mem_ancestors_singleton_iff _ _ _).mpr
          (reaches_sub (cut_sub subset_union_right) ((mem_ancestors_singleton_iff _ _ _).mp ha))) tb
        have na : a ∉ R 3 := fun h => outside_cut ha (by simp [ta,tb]) (mem_union_right _ h)
        obtain ⟨P,pt,neg,k⟩ := moral_region _ s.sep
        rw [union_assoc,sdiff_union_of_subset s.sub,singleton_union] at k
        have pa := aux P (pt _ (mem_singleton_self _) (fun h => tb (s.sub h)))
          (fun c hc i hi ni j hj nj =>
          ⟨k _ hc _ hi (mt (@s.sub i) ni) _ hj (mt (@s.sub j) nj),
           k _ hc _ hj (mt (@s.sub j) nj) _ hi (mt (@s.sub i) ni)⟩)
        have ac : a ∈ ancestors G (insert t (R 3)) :=
          anc_trans (reaches_sub (sub_under _ _) ((mem_ancestors_singleton_iff _ _ _).mp ha))
            (ancSelf _ _ (mem_insert_self _ _))
        exact (neg b (mem_sdiff.mpr ⟨b3,bj⟩) bj (k _ ac _ (mem_insert_self _ _) (mt (@s.sub _) na)
            _ (mem_insert_of_mem e) bj pa)).elim
      exact paClosed _ _ ha (mem_sdiff.mpr ⟨e,by simp [ba,bb]⟩)
    have side (k) (hk : k ∈ insert c (G c)) (nk : k ∉ Z) : Side G t (R 2) (R 3) J k := by
      by_cases h : Active G J (R 2) k
      · exact Or.inl h
      have kb : k ∉ R 3 := fun e => h (active k e nk)
      have ka : k ∉ R 2 := fun e => nk (zs (mem_insert_of_mem e))
      have kj : k ∉ J := mt (@s.sub k) kb
      exact Or.inr ⟨kb,linked_up (cut _ (family_reach atj aj hk (by simp [kj,ka]))) (by simp [ta,tb])⟩
    exact iff_of_true (side _ hi ni) (side _ hj nj)
  exact both (iff_of_false (away hG hr hv s cov atj hi (mt (@zs _) ni))
    (away hG hr hv s cov atj hj (mt (@zs _) nj)))

theorem side_color (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G R) (s : Screen G t y (R 2) (R 3) J)
    (Z : Finset (Fin n)) (zs : insert t (R 2) ⊆ Z)
    (active : ∀ i ∈ R 3, i ∉ Z → Active G J (R 2) i) :
    ClosedAt G (ancestors G (insert y (insert t (R 2 ∪ R 3)))) Z
      (Side G t (R 2) (R 3) J) :=
  side_color_cov hG hr hv (covered hG hr hv red s) s Z zs active

theorem off_side (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (s : Screen G t y (R 2) (R 3) J) :
    ¬ Side G t (R 2) (R 3) J y := by
  rintro (a|⟨_,b⟩)
  · exact s.exclude a (ancSelf _ _ (mem_singleton_self _))
  exact (screen_color hG hr hv s rfl).2 b

theorem inactive (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G R) (s : Screen G t y (R 2) (R 3) J)
    (vb : v ∈ R 3 \ J) : ¬Active G J (R 2) v := by
  intro av
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have h := (mem_sdiff.mp vb).1
  have d := remB hr red h (s.single tb vb)
  apply d.1
  apply DSep.symm
  apply sep_coloring (Side G t (R 2) (R 3) J) (by simpa using
    (show Side G t (R 2) (R 3) J v from Or.inl av)) (by simpa using off_side hG hr hv s)
  have ve := disjoint_right.mp ab h
  have e : {v} ∪ {y} ∪ insert t ((R 2 ∪ R 3) \ {v}) = insert y (insert t (R 2 ∪ R 3)) := by
    rw [union_comm {v},union_assoc,singleton_union,singleton_union,insert_comm v t,
      ← erase_eq,insert_erase (mem_union_right _ h)]
  rw [e]
  apply side_color hG hr hv red s
  · exact insert_subset_insert _ fun i hi => mem_sdiff.mpr ⟨mem_union_left _ hi,fun e =>
      ve (mem_singleton.mp e ▸ hi)⟩
  intro i hi ni
  by_cases e : i = v
  · exact e.symm ▸ av
  exact (ni (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_union_right _ hi,by simp [e]⟩))).elim

end
section
variable {n : ℕ} {G : Graph (Fin n)} {t y u v : Fin n} {R : Fin 4 → Finset (Fin n)}
    {A B J X Y Z S : Finset (Fin n)}

theorem Screen.outside (s : Screen G t y A B J) (tv : t ∉ B)
    (hu : u ∈ ancestors G (B ∪ A)) (nj : u ∉ ancestors G (J ∪ A)) :
    u ∉ ancestors G (insert t (J ∪ A)) ∧ t ∉ insert u (G u) := by
  have ub : u ∈ ancestors G B := by
    obtain ⟨i,hi,q⟩ := anc_iff_reaches.mp hu
    exact anc_iff_reaches.mpr ⟨i,(mem_union.mp hi).resolve_right
      (fun a => nj (anc_iff_reaches.mpr ⟨_,mem_union_right _ a,q⟩)),q⟩
  obtain ⟨P,pt,neg,cl⟩ := moral_region _ s.sep
  rw [union_assoc,sdiff_union_of_subset s.sub,singleton_union] at cl
  have pos := pt t (mem_singleton_self _) (fun h => tv (s.sub h))
  have ju : u ∉ J := fun h => nj (ancSelf _ _ (mem_union_left _ h))
  have nu : ¬ P u := by
    intro h
    obtain ⟨v,hv,q⟩ := anc_iff_reaches.mp (first_hit ub)
    have step (i) (q : Reaches (under G B) u i) (hi : i ∈ ancestors G (insert t B)) : P i := by
      induction q with
      | refl => exact h
      | tail q e ih =>
        obtain ⟨e,nb⟩ := mem_sdiff.mp e
        exact cl _ hi _ (mem_insert_of_mem e) (fun h => nb (s.sub h))
          _ (mem_insert_self _ _) (fun h => nj (anc_iff_reaches.mpr
            ⟨_,mem_union_left _ h,(reaches_sub (sub_under _ _) q).tail e⟩))
          (ih (paClosed _ _ hi e))
    have vj : v ∉ J := fun e => nj (anc_iff_reaches.mpr
      ⟨_,mem_union_left _ e,reaches_sub (sub_under _ _) q⟩)
    exact neg _ (mem_sdiff.mpr ⟨hv,vj⟩) vj (step _ q (ancSelf _ _ (mem_insert_of_mem hv)))
  constructor
  · intro h
    rw [← singleton_union] at h
    have ht := family_reach h nj (mem_insert_self _ _) (fun h => nj (ancSelf _ _ h))
    have go : ∀ i ∈ ancestors (under G (J ∪ A)) {t},
        i ∈ ancestors G (insert t B) ∧ i ∉ J ∧ P i := by
      apply back_prop
      · intro i hi; obtain rfl := mem_singleton.mp hi
        exact ⟨ancSelf _ _ (mem_insert_self _ _),fun h => tv (s.sub h),pos⟩
      intro i hi k hk
      obtain ⟨e,b⟩ := mem_sdiff.mp hk
      have nk := fun h => b (mem_union_left _ h)
      exact ⟨paClosed _ _ hi.1 e,nk,cl _ hi.1 _ (mem_insert_self _ _) hi.2.1
        _ (mem_insert_of_mem e) nk hi.2.2⟩
    exact nu (go _ ht).2.2
  intro e
  exact nu (cl _ (anc_sub ub (subset_insert _ _)) _ e (fun h => tv (s.sub h))
    _ (mem_insert_self _ _) ju pos)

theorem screen_case (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G R) (s : Screen G t y (R 2) (R 3) J) :
    H n G R := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  apply part_step hG hr hv s.sub _ s.sep
  · apply DSep.symm
    apply sep_coloring (Side G t (R 2) (R 3) J) (fun i h => Or.inl (active_of_mem h))
      (by simpa using off_side hG hr hv s)
    have eq : J ∪ {y} ∪ insert t (R 2 ∪ (R 3 \ J)) = insert y (insert t (R 2 ∪ R 3)) := by
      ext i
      have imp : i ∈ J → i ∈ R 3 := @s.sub i
      simp only [mem_union,mem_insert,mem_singleton,mem_sdiff]
      tauto
    rw [eq]
    apply side_color hG hr hv red s _ (insert_subset_insert _ subset_union_left)
    intro i hi ni
    exact active_of_mem (Classical.byContradiction fun h => ni (mem_insert_of_mem
      (mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩))))
  · apply DSep.symm
    apply sep_coloring (Active G J (R 2)) (fun i h => active_of_mem h)
      (fun _ h => inactive hG hr hv red s h)
    rw [union_comm J,sdiff_union_of_subset s.sub]
    intro c hc i hi ni j hj nj
    by_cases h : c ∈ ancestors G (J ∪ R 2)
    · exact ⟨active_step h hi ni hj nj,active_step h hj nj hi ni⟩
    obtain ⟨ct,nt⟩ := s.outside tb hc h
    rw [union_comm] at hc
    have cov := covered hG hr hv red s (anc_sub hc
      ((subset_insert _ _).trans (subset_insert _ _)))
    exact iff_of_false (away hG hr hv s cov ct hi (by simp [ni,ne_of_mem_of_not_mem hi nt]))
      (away hG hr hv s cov ct hj (by simp [nj,ne_of_mem_of_not_mem hj nt]))
end
section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {R : Fin 4 → Finset (Fin n)}
theorem dual_mask (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (good left right : Fin n → State n → Fin 4 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x' ∧ left i x = left i x' ∧ right i x = right i x')
    (hd : ∀ i x, good i x 3 ∧ left i x 3 ∧ right i x 3)

    (w₀ w₁ w₂ w₃ : State n)
    (agreeA : ∀ i ∈ R 2, w₀ i = w₂ i)
    (agreeAB : ∀ i ∈ R 2 ∪ R 3, w₁ i = w₂ i)
    (agreeBT : ∀ i ∈ {t} ∪ R 3, w₃ i = w₂ i)
    (h₀ : ∀ i, good i w₀ (w₀ i) ∧ left i w₀ (w₀ i) ∧ right i w₀ (w₀ i))
    (p q : Fin n)
    (h₁ : ∀ i, good i w₁ (w₁ i) ∧ left i w₁ (w₁ i) ∧ (i ≠ p → right i w₁ (w₁ i)))
    (h₂ : ∀ i, good i w₂ (w₂ i) ∧ (i ≠ q → left i w₂ (w₂ i)) ∧ (i ≠ p → right i w₂ (w₂ i)))
    (h₃ : ∀ i, good i w₃ (w₃ i) ∧ left i w₃ (w₃ i) ∧ (i ≠ p → right i w₃ (w₃ i)))
    (c₄ : right p w₃ (w₃ p) ∨ ∀ x, (∀ i ∈ R 3, x i = w₂ i) →
      (∀ i, good i x (x i) ∧ left i x (x i) ∧ right i x (x i)) → False)
    (c₁ : ∀ x v, (∀ i ∈ R 2, x i = w₂ i) → v t = w₂ t → (∀ i ∈ R 3, x i = v i) →
      (∀ i, good i x (x i) ∧ left i x (x i) ∧ right i x (x i)) →
      (∀ i, good i v (v i) ∧ left i v (v i) ∧ right i v (v i)) → False)
    (c₀ : ∀ x, (∀ i ∈ insert t (R 2 ∪ R 3), x i = w₂ i) → (∀ i, good i x (x i) ∧ left i x (x i)) → False)
    (c₂ : ∀ x, (∀ i ∈ insert t (R 2 ∪ R 3), x i = w₂ i) → (∀ i, good i x (x i) ∧ right i x (x i)) → False)
    (c₃ : ∀ x, x t = w₂ t → x y = w₂ y → (∀ i, i ≠ t → good i x (x i) ∧ left i x (x i) ∧ right i x (x i)) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/4 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let e := min 1 ((L*L*L*L) / (N*N*N*N*N) / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos (mul_pos (mul_pos hl hl) hl) hl) (mul_pos (mul_pos (mul_pos (mul_pos hn hn) hn) hn) hn)))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*N*N*N*N*e < L*L*L*L := by
    rw [mul_comm, ← lt_div_iff₀ (mul_pos (mul_pos (mul_pos (mul_pos hn hn) hn) hn) hn)]
    exact (min_le_right _ _).trans_lt (half_lt_self (by
      exact div_pos (mul_pos (mul_pos (mul_pos hl hl) hl) hl) (mul_pos (mul_pos (mul_pos (mul_pos hn hn) hn) hn) hn)))
  let rate (a : Prop) : ℝ := if a then 1 else e
  have rp (a : Prop) : 0 < rate a := by unfold rate; split <;> positivity
  have rl (a : Prop) : rate a ≤ 1 := by unfold rate; split <;> first | exact le_rfl | exact es
  let f (i : Fin n) (x : State n) (v : Fin 4) : ℝ :=
    rate (good i x v ∧ left i x v) * rate (good i x v ∧ right i x v)
  have fp (i x v) : 0 < f i x v := mul_pos (rp _) (rp _)
  have fle (i x v) : f i x v ≤ 1 :=
    (mul_le_of_le_one_left (rp _).le (rl _)).trans (rl _)
  let d (i : Fin n) (x : State n) := ∑ v, f i x v
  have dlo (i x) : 1 ≤ d i x := by
    have hh := single_le_sum (s := univ) (f := f i x) (fun v _ => (fp i x v).le) (mem_univ 3)
    obtain ⟨a,b,c⟩ := hd i x
    simpa [d,f,rate,a,b,c] using hh
  have dhi (i x) : d i x ≤ 4 := by
    have hh := sum_le_sum (s := univ) (fun v _ => fle i x v)
    simpa [d] using hh
  have dp (i x) : 0 < d i x := zero_lt_one.trans_le (dlo i x)
  let M : Model G (fun _ => Fin 4) := {
    cpt := fun i x v => f i x v / d i x
    local_ := by
      intro i x x' h
      obtain ⟨a,b,c⟩ := hlocal i x x' h
      simp only [d,f,a,b,c]
    pos := fun i x v => div_pos (fp i x v) (dp i x)
    norm := by
      intro i x
      rw [← sum_div]
      exact div_self (dp i x).ne'
  }
  let l (w : State n) (i : Fin n) := good i w (w i) ∧ left i w (w i)
  let r (w : State n) (i : Fin n) := good i w (w i) ∧ right i w (w i)
  let cost (w : State n) (S : Finset (Fin n)) := (∏ i ∈ S, rate (l w i)) * (∏ i ∈ S, rate (r w i))
  have upper (w : State n) (S : Finset (Fin n)) :
      ∏ i ∈ S, M.cpt i w (w i) ≤ cost w S := by
    rw [show cost w S = ∏ i ∈ S, f i w (w i) from (prod_mul_distrib).symm]
    exact prod_le_prod₀ (fun i _ => (M.pos _ _ _).le)
      (fun i _ => div_le_self (fp _ _ _).le (dlo _ _))
  have lower (w : State n) : cost w univ * L ≤ M.joint w := by
    rw [show cost w univ = ∏ i, f i w (w i) from (prod_mul_distrib).symm,
      show L = ∏ _i : Fin n, (1/4 : ℝ) by simp [L], ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => mul_nonneg (fp i w _).le (by norm_num)) ?_
    intro i _
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_left (fp _ _ _).le (dp _ _) (dhi _ _)
  have one (P : Fin n → Prop) (h : ∀ i, P i) : ∏ i, rate (P i) = 1 :=
    prod_eq_one (fun i _ => ite_eq_left (h i))
  have cheap (P : Fin n → Prop) (j : Fin n) (h : ∀ i, i ≠ j → P i) :
      e ≤ ∏ i, rate (P i) := by
    rw [← mul_prod_erase _ _ (mem_univ j),prod_eq_one (f := fun i => rate (P i))
      (fun i hi => ite_eq_left (h i (ne_of_mem_erase hi))),mul_one]
    unfold rate; split <;> first | exact le_rfl | exact es
  have bad (P : Fin n → Prop) (S : Finset (Fin n)) (h : ¬ ∀ i ∈ S, P i) :
      ∏ i ∈ S, rate (P i) ≤ e := by
    obtain ⟨i,h⟩ := not_forall.mp h
    obtain ⟨hi,no⟩ := not_imp.mp h
    rw [← mul_prod_erase _ _ hi]
    exact (mul_le_of_le_one_right (rp _).le
      (prod_le_one₀ (fun i _ => (rp _).le) (fun i _ => rl _))).trans_eq (ite_eq_right no)
  have once (w : State n) (S : Finset (Fin n))
      (h : ¬ ∀ i ∈ S, good i w (w i) ∧ left i w (w i) ∧ right i w (w i)) :
      ∏ i ∈ S, M.cpt i w (w i) ≤ e := by
    apply le_trans (upper w S)
    by_cases a : ∀ i ∈ S, l w i
    · apply le_trans (mul_le_of_le_one_left (prod_nonneg (fun i _ => (rp _).le))
        (prod_le_one₀ (fun i _ => (rp _).le) (fun i _ => rl _)))
      exact bad _ _ fun b => h fun i hi => ⟨(a i hi).1,(a i hi).2,(b i hi).2⟩
    exact (mul_le_of_le_one_right (prod_nonneg (fun i _ => (rp _).le))
      (prod_le_one₀ (fun i _ => (rp _).le) (fun i _ => rl _))).trans (bad _ _ a)
  have lo₀ : L ≤ M.joint w₀ := by
    have a := lower w₀
    unfold cost at a
    rw [one (l w₀) (fun i => ⟨(h₀ i).1,(h₀ i).2.1⟩),
      one (r w₀) (fun i => ⟨(h₀ i).1,(h₀ i).2.2⟩),one_mul,one_mul] at a
    exact a
  have up (P : State n → ℝ) (S : Finset (Fin n)) (z : State n)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ e) : marg P S z ≤ N * e := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, e := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : State n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
      _ = _ := by simp [N]

  obtain ⟨hty,ta,tb,hya,hyb,_⟩ := apart hr
  let z := w₂
  have u₃ : M.effect t y z ≤ N * e := by
    apply up
    intro w hw
    unfold Model.doJoint
    split
    next hh =>
      exact once w _ fun h => c₃ w (hh t (by simp))
        (hw y (by simp)) (fun i hi => h i (by simp [hi]))
    next => exact ep.le
  have lm (z : State n) (S : Finset (Fin n)) (w : State n) (h : ∀ i ∈ S, w i = z i) :
      M.joint w ≤ marg M.joint S z := by
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => (state_pos M w).le) (mem_agree.mpr h)

  have bound (U W : Finset (Fin n)) (w : State n) (a : ℝ) (ha : 0 < a)
      (hw : ∀ i ∈ U ∪ W, w i = z i) (hk : a ≤ cost w univ)
      (hc : ∀ x, (∀ i ∈ W, x i = z i) → M.joint x ≤ a) :
      L / N ≤ cond M.joint U W z := by
    rw [cond,div_le_div_iff₀ hn (positive_margin M _ _)]
    have hu : marg M.joint W z ≤ N * a := by
      rw [marg_eq_agree]
      calc
        _ ≤ ∑ _w ∈ agree W z, a := sum_le_sum fun w hw => hc w (mem_agree.mp hw)
        _ ≤ ∑ _w : State n, a := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ha.le)
        _ = _ := by simp [N]
    calc
      _ ≤ L * (N * a) := mul_le_mul_of_nonneg_left hu hl.le
      _ = (a * L) * N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hk hl.le).trans
        ((lower w).trans (lm z _ _ hw))) hn.le

  have l₂ : L / N ≤ cond M.joint {y} (insert t (R 2 ∪ R 3)) z := by
    refine bound _ _ w₂ (e*e) (mul_pos ep ep) (fun _ _ => rfl) ?_ ?_
    · exact mul_le_mul (cheap (l w₂) q (fun i h => ⟨(h₂ i).1,(h₂ i).2.1 h⟩))
        (cheap (r w₂) p (fun i h => ⟨(h₂ i).1,(h₂ i).2.2 h⟩)) ep.le
        (prod_nonneg (fun _ _ => (rp _).le))
    intro x hx
    apply le_trans (upper x univ)
    exact mul_le_mul (bad (l x) univ fun g => c₀ x hx (fun i => g i (mem_univ i)))
      (bad (r x) univ fun g => c₂ x hx (fun i => g i (mem_univ i)))
      (prod_nonneg (fun _ _ => (rp _).le)) ep.le
  have nm (v : State n) (S : Finset (Fin n)) : cond M.joint S ∅ v = marg M.joint S v := by
    rw [cond, union_empty, marg_empty, ← M.doJoint_empty v, M.sum_doJoint hG,div_one]
  have l₀ : L ≤ cond M.joint (R 2) ∅ z := by
    rw [nm]

    exact lo₀.trans (lm z _ _ agreeA)
  have l₃ : L / N ≤ cond M.joint {t} (R 3) z := by
    rcases c₄ with hp|hp
    · refine bound _ _ w₃ 1 zero_lt_one agreeBT ?_ ?_
      · unfold cost
        have hr (i) : r w₃ i := by
          by_cases e : i = p
          · subst i; exact ⟨(h₃ p).1,hp⟩
          exact ⟨(h₃ i).1,(h₃ i).2.2 e⟩
        rw [one (l w₃) (fun i => ⟨(h₃ i).1,(h₃ i).2.1⟩),one _ hr,one_mul]
      exact fun x _ => (upper x univ).trans
        ((mul_le_of_le_one_right (prod_nonneg (fun i _ => (rp _).le))
          (prod_le_one₀ (fun i _ => (rp _).le) (fun i _ => rl _))).trans
          (prod_le_one₀ (fun i _ => (rp _).le) (fun i _ => rl _)))
    refine bound _ _ w₃ e ep agreeBT ?_ ?_
    · unfold cost
      rw [one (l w₃) (fun i => ⟨(h₃ i).1,(h₃ i).2.1⟩),one_mul]
      exact cheap _ p fun i h => ⟨(h₃ i).1,(h₃ i).2.2 h⟩
    exact fun x hx => once x univ fun g => hp x hx (fun i => g i (mem_univ i))
  have wlo : e * L ≤ M.joint w₁ := by
    apply le_trans _ (lower w₁)
    apply mul_le_mul_of_nonneg_right _ hl.le
    unfold cost
    rw [one (l w₁) (fun i => ⟨(h₁ i).1,(h₁ i).2.1⟩),one_mul]
    exact cheap _ p fun i h => ⟨(h₁ i).1,(h₁ i).2.2 h⟩
  let A := R 2
  let B := R 3
  let T : Finset (Fin n) := {t}
  let Y : Finset (Fin n) := {y}
  let d := av M B A (P M T B)
  let g := P M Y (T ∪ (A ∪ B))
  have pd := av_pos M B A (Ppos M T B)
  have pn := av_pos M B A (f := P M T B * g)
    (fun w => mul_pos (Ppos _ _ _ _) (Ppos _ _ _ _))
  have nn (w) : 0 ≤ ratio M T Y A B w := (div_pos (pn w) (pd w)).le
  have mono (S U : Finset (Fin n)) (su : S ⊆ U) (x : State n) :
      marg M.joint U x ≤ marg M.joint S x := by
    rw [marg_eq_agree,marg_eq_agree]
    exact sum_le_sum_of_subset_of_nonneg
      (fun w hw => mem_agree.mpr fun i hi => mem_agree.mp hw i (su hi))
      (fun w _ _ => (state_pos M w).le)
  have den : marg M.joint A z * d z ≤ N * (N * e) := by
    simp only [d,av,total,Pi.mul_apply,mul_sum]
    calc
      _ ≤ ∑ _w ∈ off B z, N * e := by
        refine sum_le_sum fun w hw => ?_
        simp only [off,mem_filter] at hw
        have aw (i) (hi : i ∈ A) : w i = z i := hw.2 i (disjoint_left.mp (apart hr).2.2.2.2.2 hi)
        have ma := marg_congr M.joint A aw
        rw [← ma,← mul_assoc,P,cond,mul_div_cancel₀ _ (massPos _ _ _)]
        by_cases h : ∃ x, (∀ i ∈ B ∪ A, x i = w i) ∧ ∀ i, good i x (x i) ∧ left i x (x i) ∧ right i x (x i)
        · obtain ⟨x,hx,hh⟩ := h
          apply le_trans (mul_le_mul_of_nonneg_right (mono B (B ∪ A) subset_union_left w)
            (Ppos M T B w).le)
          rw [P,cond,mul_div_cancel₀ _ (massPos _ _ _)]
          refine up _ _ _ fun v hv' => once _ univ fun h' => c₁ x v
            (fun i hi => (hx i (mem_union_right _ hi)).trans (aw i hi))
            ((hv' t (mem_union_left _ (mem_singleton_self _))).trans (hw.2 t tb))
            (fun i hi => (hx i (mem_union_left _ hi)).trans (hv' i (mem_union_right _ hi)).symm)
            hh (fun i => h' i (mem_univ _))
        apply le_trans (mul_le_of_le_one_right (positive_margin _ _ _).le
          ((div_le_one (positive_margin M B w)).mpr (mono _ (T ∪ B) subset_union_right w)))
        exact up _ _ _ fun x hx => once _ univ fun hh => h ⟨x,hx,fun i => hh i (mem_univ _)⟩
      _ ≤ ∑ _w : State n, N * e := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => (mul_pos hn ep).le)
      _ = _ := by simp [N]
  have nl := (div_pos hl hn).le
  have main : e * L * (L/N * (L/N)) ≤ marg M.joint A z * num M T Y A B z := by
    have yl : L/N ≤ g z := by simpa only [g,P,T,Y,A,B,singleton_union] using l₂
    have al : e * L ≤ marg M.joint A z * P M B A z := by
      rw [P,cond,mul_div_cancel₀ _ (massPos _ _ _)]
      exact wlo.trans (lm _ _ _ (by rw [union_comm]; exact agreeAB))
    apply le_trans (mul_le_mul al (mul_le_mul l₃ yl nl (nl.trans l₃)) (mul_nonneg nl nl)
      (mul_pos (positive_margin M A z) (Ppos _ _ _ _)).le)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (single_le_sum
      (f := P M B A * (P M T B * g)) (s := off B z)
      (fun w _ => mul_nonneg (Ppos M B A w).le
        (mul_nonneg (Ppos _ _ _ _).le (Ppos _ _ _ _).le))
      (show z ∈ off B z by simp [off])) (positive_margin M A z).le
  have ul : L * ratio M T Y A B z ≤ N * e := by
    apply le_trans _ u₃
    rw [← hv _ M z,eval_shape hr,hr.treatment,hr.outcome,shape]
    exact (mul_le_mul_of_nonneg_right l₀ (nn z)).trans
      (single_le_sum (s := off A z) (f := P M A ∅ * ratio M T Y A B)
        (fun w _ => mul_nonneg (Ppos _ _ _ _).le (nn w)) (show z ∈ off A z by simp [off]))
  have bad : L * (e * L * (L/N * (L/N))) ≤ N * e * (N * (N * e)) := by
    apply le_trans (mul_le_mul_of_nonneg_left main hl.le)
    apply le_trans _ (mul_le_mul ul den (mul_pos (positive_margin M _ _) (pd _)).le (mul_pos hn ep).le)
    change _ ≤ L * (num M T Y A B z / d z) * (marg M.joint A z * d z)
    rw [mul_assoc L, mul_left_comm (_ / _),div_mul_cancel₀ _ (pd z).ne']
  apply (not_lt_of_ge _ small)
  apply (mul_le_mul_iff_right₀ ep).mp
  calc
    _ = (L * (e * L * (L/N * (L/N)))) * (N*N) := by
      rw [show (L * (e * L * (L/N * (L/N)))) * (N*N) =
        e * (L * (L * ((L/N * N) * (L/N * N)))) by ring, div_mul_cancel₀ _ hn.ne']
      ring
    _ ≤ (N * e * (N * (N * e))) * (N*N) := mul_le_mul_of_nonneg_right bad (mul_pos hn hn).le
    _ = _ := by ring

end
section
variable {n : ℕ} {G : Graph (Fin n)} {t y u : Fin n} {R : Fin 4 → Finset (Fin n)}
    {A B J X Y Z S : Finset (Fin n)}

/-- The first B vertices met while tracing directed paths backwards from t. -/
def Border (G : Graph (Fin n)) (t : Fin n) (B : Finset (Fin n)) (b : Fin n) :=
  ∃ i ∈ ancestors (under G B) {t}, b ∈ G i

theorem demand_test (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (pre : t ∉ ancestors G (R 2 ∪ R 3))
    (jb : J ⊆ R 3) (jt : ∀ b ∈ J, Border G t (R 3) b)
    (link : Active G J (R 2) u)
    (hy : u ∈ ancestors (under G (insert t (R 2))) {y}) : False := by
  classical
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let A := R 2
  let B := R 3
  let D := ancestors (under G B) {t}
  have td : t ∈ D := ancSelf _ _ (mem_singleton_self _)
  have db (i) (hi : i ∈ D) : i ∉ B := outside_cut hi (by simpa using tb)
  by_cases da : Disjoint D A
  · apply select_test hG hr hv jb _ link hy
    have inc : ∀ i ∈ D, i ∈ ancestors (under G A) {t} := by
      have step : ∀ i ∈ ancestors (under G B) {t}, i ∈ D ∧ i ∈ ancestors (under G A) {t} := by
        apply back_prop
        · exact fun i h => ⟨ancSelf _ _ h,ancSelf _ _ h⟩
        intro i hi j e
        have jd := paClosed _ _ hi.1 e
        exact ⟨jd,paClosed _ _ hi.2 (mem_sdiff.mpr ⟨(mem_sdiff.mp e).1,disjoint_left.mp da jd⟩)⟩
      exact fun i h => (step i h).2
    intro i hi
    obtain ⟨c,hc,e⟩ := jt _ hi
    exact paClosed _ _ (inc _ hc) (mem_sdiff.mpr ⟨e,disjoint_right.mp ab (jb hi)⟩)
  let V := ancestors (under G A) B
  let E := ancestors G (A ∪ B)
  have va (i) (hi : i ∈ V) : i ∉ A := outside_cut hi ab.symm
  have ve (i) (hi : i ∈ V) : i ∈ E := by
    obtain ⟨j,hj,q⟩ := anc_iff_reaches.mp hi
    exact anc_iff_reaches.mpr ⟨j,mem_union_right _ hj,reaches_sub (sub_under _ _) q⟩
  have tv : t ∉ V := fun h => pre (ve _ h)
  have free := outside_cut hy (by simp [ty.symm,ya])
  have ua : u ∉ A := fun h => free (mem_insert_of_mem h)
  let a : State n := fun i => if i ∈ A then 1 else 0
  let d : State n := fun i => if i = t then 1 else if i ∈ D then 2 else if i ∈ V then 1 else 3
  let z : State n := fun i => if i ∈ E then 1 else 3
  let w : State n := fun _ => 1
  let sig (i : Fin n) (v : Fin 4) := v = 1 ∨ (v = 2 ∧ i ∈ V)
  let pass (i : Fin n) (x : State n) := i ≠ t → ∀ j ∈ G i, j ∉ A → sig j (x j)
  let req (i : Fin n) (x : State n) := ∀ j ∈ G i, x j = d j
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ (v = a i ∧ ∀ j ∈ G i, x j = a j) ∨ (sig i v ∧ pass i x ∧ v ≠ 2) ∨
      (v = 2 ∧ i ∈ D ∧ i ≠ t ∧ req i x ∧ (i ∈ V → pass i x))
  let left (i : Fin n) (x : State n) (v : Fin 4) := i = t → v = 1 → req i x
  let right (i : Fin n) (_ : State n) (v : Fin 4) := i = u → ¬sig i v
  have dt : d t = 1 := ite_eq_left rfl
  have dv i (hi : i ∈ V) : sig i (d i) := by
    unfold d
    split
    · exact .inl rfl
    split
    · exact .inr ⟨rfl,hi⟩
    exact .inl rfl
  have db1 i (hi : i ∈ B) : d i = 1 := by
    have no : i ∉ D := fun h => db _ h hi
    have nb : i ≠ t := ne_of_mem_of_not_mem hi tb
    simp only [d,ite_eq_right nb,ite_eq_right no,ite_eq_left (show i ∈ V from ancSelf _ _ hi)]
  have trans i (hi : i ∈ V) : pass i d :=
    fun _ j e nj => dv _ (paClosed _ _ hi (mem_sdiff.mpr ⟨e,nj⟩))
  have zero i (ni : i ∉ A) : ¬sig i (a i) := by
    rw [show a i = 0 from ite_eq_right ni]; simp [sig]
  have prop (i) (x : State n) (ni : i ∉ A) (g : good i x (x i)) (s : sig i (x i)) :
      pass i x := by
    rcases g with h|h|h|h
    · simp [sig,h] at s
    · exact (zero _ ni (h.1 ▸ s)).elim
    · exact h.2.1
    apply h.2.2.2.2
    exact (s.resolve_left (by rw [h.1]; decide)).2
  have demand (x : State n) (xt : x t = 1) (g : ∀ i, good i x (x i))
      (le : ∀ i, left i x (x i)) : ∀ i ∈ D, x i = d i ∧ req i x := by
    have all : ∀ i ∈ ancestors (under G B) {t}, i ∈ D ∧ x i = d i ∧ req i x := by
      apply back_prop
      · intro i hi; obtain rfl := mem_singleton.mp hi
        exact ⟨td,xt.trans dt.symm,le _ rfl xt⟩
      intro i hi j e
      have jd : j ∈ D := paClosed _ _ hi.1 e
      have eq := hi.2.2 j (mem_sdiff.mp e).1
      refine ⟨jd,eq,?_⟩
      by_cases ne : j = t
      · subst j; exact le _ rfl xt
      have two : x j = 2 := eq.trans (by simp [d,ne,jd])
      rcases g j with h|h|h|h
      · omega
      · have := h.1; unfold a at this; split at this <;> omega
      · exact (h.2.2 two).elim
      exact h.2.2.2.1
    exact fun i h => (all _ h).2
  have no (x : State n) (xa : ∀ i ∈ A, x i = 1) (xj : ∀ i ∈ J, x i = 1)
      (g : ∀ i, good i x (x i)) (ri : ∀ i, right i x (x i)) : False := by
    have ej : J ∪ A ⊆ A ∪ B := union_subset (jb.trans subset_union_right) subset_union_left
    have possible : ∀ i ∈ ancestors G (J ∪ A), i ∈ E ∧ (x i = a i ∨ sig i (x i)) := by
      apply back_prop
      · intro i hi
        exact ⟨ancSelf _ _ (ej hi),.inr (.inl ((mem_union.mp hi).elim (xj _) (xa _)))⟩
      intro i hi j e
      have ne := ne_of_mem_of_not_mem hi.1 pre
      refine ⟨paClosed _ _ hi.1 e,?_⟩
      by_cases ja : j ∈ A
      · exact .inr (.inl (xa _ ja))
      by_cases ia : i ∈ A
      · have one := xa i ia
        rcases g i with h|h|h|h
        · omega
        · exact .inl (h.2 _ e)
        · exact .inr (h.2.1 ne j e ja)
        have := h.1; omega
      rcases hi.2 with q|q
      · rcases g i with h|h|h|h
        · rw [q,show a i = 0 from ite_eq_right ia] at h; contradiction
        · exact .inl (h.2 _ e)
        · exact (zero _ ia (q ▸ h.1)).elim
        have := h.1; rw [q,show a i = 0 from ite_eq_right ia] at this; contradiction
      exact .inr (prop _ _ ia (g i) q ne j e ja)
    apply ri u rfl
    apply link (fun i => sig i (x i)) (fun i hi => .inl (xj i hi))
    intro c hc i hi ni j hj nj
    have step (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A)
        (f : sig c (x c)) (p : pass c x) : sig k (x k) :=
      (mem_insert.mp hk).elim (fun e => e.symm ▸ f) (fun e => p (ne_of_mem_of_not_mem (anc_sub hc ej) pre) _ e nk)
    have yes (f : sig c (x c)) (p : pass c x) :=
      iff_of_true (step _ hi ni f p) (step _ hj nj f p)
    have none (f : x c = a c) (p : ∀ k ∈ G c, x k = a k) :
        sig i (x i) ↔ sig j (x j) := by
      have off (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A) : ¬sig k (x k) := by
        have h : x k = a k := (mem_insert.mp hk).elim (by rintro rfl; exact f) (p _)
        rw [h]; exact zero _ nk
      exact iff_of_false (off _ hi ni) (off _ hj nj)
    by_cases ca : c ∈ A
    · have one := xa c ca
      rcases g c with h|h|h|h
      · omega
      · exact none h.1 h.2
      · exact yes h.1 h.2.1
      have := h.1; omega
    rcases (possible c hc).2 with q|q
    · rcases g c with h|h|h|h
      · rw [q,show a c = 0 from ite_eq_right ca] at h; contradiction
      · exact none h.1 h.2
      · exact (zero _ ca (q ▸ h.1)).elim
      have := h.1; rw [q,show a c = 0 from ite_eq_right ca] at this; contradiction
    exact yes q (prop _ _ ca (g c) q)
  refine dual_mask hG hr hv good left right ?_ ?_ a z w d (fun _ h => ite_eq_left h)
    (fun i h => ite_eq_left (show i ∈ E from ancSelf _ _ h))
    (fun i h => (mem_union.mp h).elim (fun e => by rw [mem_singleton.mp e]; exact dt) (db1 _))
    ?_ u t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i x x' h
    have p : pass i x = pass i x' := by
      unfold pass
      rw [show (∀ j ∈ G i, j ∉ A → sig j (x j)) = (∀ j ∈ G i, j ∉ A → sig j (x' j)) from
        propext (forall₂_congr fun j e => by rw [h j e])]
    have q : req i x = req i x' := propext (forall₂_congr fun j e => by rw [h j e])
    have r : (∀ j ∈ G i, x j = a j) = (∀ j ∈ G i, x' j = a j) :=
      propext (forall₂_congr fun j e => by rw [h j e])
    simp only [good,left,p,q,r]
    exact ⟨trivial,trivial,rfl⟩
  · exact fun i x => ⟨.inl rfl,by simp [left],by simp [right,sig]⟩
  · intro i
    refine ⟨.inr (.inl ⟨rfl,fun _ _ => rfl⟩),?_,?_⟩
    · rintro rfl h; rw [show a i = 0 from ite_eq_right ta] at h; contradiction
    rintro rfl; exact zero _ ua
  · intro i
    refine ⟨?_,?_,fun ne eq => (ne eq).elim⟩
    · by_cases ie : i ∈ E
      · have h : z i = 1 := ite_eq_left ie
        exact .inr (.inr (.inl ⟨.inl h,fun _ j e _ => .inl (ite_eq_left (paClosed _ _ ie e)),by rw [h]; decide⟩))
      exact .inl (ite_eq_right ie)
    rintro rfl h; rw [show z i = 3 from ite_eq_right pre] at h; contradiction
  · exact fun _ => ⟨.inr (.inr (.inl ⟨.inl rfl,fun _ _ _ _ => .inl rfl,by decide⟩)),
      fun ne e => (ne e).elim,fun ne e => (ne e).elim⟩
  · intro i
    refine ⟨?_,fun _ _ _ _ => rfl,fun ne eq => (ne eq).elim⟩
    by_cases it : i = t
    · subst i
      apply Or.inr; apply Or.inr; apply Or.inl
      refine ⟨.inl dt,?_,by rw [dt]; decide⟩
      exact fun h => (h rfl).elim
    by_cases id : i ∈ D
    · exact .inr (.inr (.inr ⟨by simp [d,it,id],id,it,fun _ _ => rfl,trans _⟩))
    by_cases iv : i ∈ V
    · exact .inr (.inr (.inl ⟨dv _ iv,trans i iv,by simp [d,it,id,iv]⟩))
    exact .inl (by simp [d,it,id,iv])
  · by_cases uv : u ∈ V
    · apply Or.inr
      intro x h g
      have all : ∀ i ∈ ancestors (under G A) B, i ∈ V ∧ sig i (x i) := by
        apply back_prop
        · exact fun i hi => ⟨ancSelf _ _ hi,.inl (h _ hi)⟩
        intro i hi j e
        obtain ⟨e,nj⟩ := mem_sdiff.mp e
        exact ⟨paClosed _ _ hi.1 (mem_sdiff.mpr ⟨e,nj⟩),prop _ _ (va _ hi.1) (g i).1 hi.2 (ne_of_mem_of_not_mem hi.1 tv) _ e nj⟩
      exact (g u).2.2 rfl (all _ uv).2
    apply Or.inl
    have ne : u ≠ t := fun h => free (mem_insert.mpr (.inl h))
    by_cases id : u ∈ D <;> simp [right,sig,d,ne,uv,id]
  · intro x v xa vt xv gx gv
    apply no x xa _ (fun i => (gx i).1) (fun i => (gx i).2.2)
    intro b hb
    obtain ⟨i,hi,e⟩ := jt b hb
    exact (xv b (jb hb)).trans (((demand v vt (fun i => (gv i).1)
      (fun i => (gv i).2.1) i hi).2 b e).trans (db1 b (jb hb)))
  · intro x hx g
    obtain ⟨i,id,ia⟩ := not_disjoint_iff.mp da
    have eq := (demand x (hx t (mem_insert_self _ _)) (fun i => (g i).1) (fun i => (g i).2) i id).1
    have it := ne_of_mem_of_not_mem ia ta
    rw [hx i (mem_insert_of_mem (mem_union_left _ ia)),show d i = 2 by simp [d,it,id]] at eq
    simp [w] at eq
  · exact fun x hx g => no x (fun i h => hx _ (mem_insert_of_mem (mem_union_left _ h)))
      (fun i h => hx _ (mem_insert_of_mem (mem_union_right _ (jb h)))) (fun i => (g i).1) (fun i => (g i).2)
  intro x xt xy g
  have all : ∀ i ∈ ancestors (under G (insert t A)) {y}, i ∉ insert t A ∧ sig i (x i) := by
    apply back_prop
    · simpa using And.intro (show y ∉ insert t A by simp [ty.symm,A,ya]) (show sig y (x y) from .inl xy)
    intro i hi j e
    obtain ⟨e,nj⟩ := mem_sdiff.mp e
    exact ⟨nj,prop _ _ (fun h => hi.1 (mem_insert_of_mem h)) (g i (fun h =>
      hi.1 (mem_insert.mpr (.inl h)))).1 hi.2 (fun h => hi.1 (mem_insert.mpr (.inl h))) _ e (fun h => nj (mem_insert_of_mem h))⟩
  exact (g u (fun h => free (mem_insert.mpr (.inl h)))).2.2 rfl (all _ hy).2
end
section
variable {n : ℕ} {G : Graph (Fin n)} {t y u b v : Fin n} {R : Fin 4 → Finset (Fin n)}
    {A B J S : Finset (Fin n)}

/-- The union of the components meeting J can be formed one vertex
at a time, with the same conditioning set A throughout. -/
theorem active_single (d : Disjoint J A) (h : Active G J A u) :
    ∃ b ∈ J, Active G {b} A u := by
  apply h (fun i => ∃ b ∈ J, Active G {b} A i)
    (fun i hi => ⟨i,hi,active_of_mem (mem_singleton_self _)⟩)
  intro c hc i hi ni j hj nj
  by_cases ca : c ∈ ancestors G A
  · have f (k l) (hk : k ∈ insert c (G c)) (nk : k ∉ A)
        (hl : l ∈ insert c (G c)) (nl : l ∉ A)
        (e : ∃ b ∈ J, Active G {b} A k) : ∃ b ∈ J, Active G {b} A l := by
      obtain ⟨b,hb,q⟩ := e
      exact ⟨b,hb,active_step (anc_sub ca subset_union_right) hk nk hl nl q⟩
    exact ⟨f _ _ hi ni hj nj,f _ _ hj nj hi ni⟩
  have hit (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A) : ∃ b ∈ J, Active G {b} A k := by
    obtain ⟨b,hb,q⟩ := anc_iff_reaches.mp (family_reach hc ca hk nk)
    exact ⟨b,hb,active_up (by simpa using disjoint_left.mp d hb)
      (anc_iff_reaches.mpr ⟨b,mem_singleton_self _,q⟩)⟩
  exact iff_of_true (hit _ hi ni) (hit _ hj nj)

theorem linked_off (tb : t ∉ B) (h : Linked G t B u) : u ∉ B :=
  h (· ∉ B) tb fun _ _ _ _ ni _ _ nj => iff_of_true ni nj

/-- Intersection for the singleton separations with a common total
set B. All the tests use the same ancestral moral graph. -/
theorem blanket_sep (tb : t ∉ B) (sub : J ⊆ B)
    (sep : ∀ b ∈ B \ J, DSep G {t} {b} (B \ {b})) : DSep G {t} (B \ J) J := by
  apply sep_coloring (Linked G t B) (by simpa using link_self G t B)
    (fun b h a => linked_off tb a (mem_sdiff.mp h).1)
  rw [union_assoc,sdiff_union_of_subset sub,singleton_union]
  intro c hc i hi ni j hj nj
  have step (i j) (hi : i ∈ insert c (G c)) (hj : j ∈ insert c (G c)) (nj : j ∉ J)
      (li : Linked G t B i) : Linked G t B j := by
    by_cases jb : j ∈ B
    · obtain ⟨P,hp,hn,cl⟩ := moral_region _ (sep j (mem_sdiff.mpr ⟨jb,nj⟩))
      rw [union_assoc,singleton_union j,← erase_eq,insert_erase jb,singleton_union,erase_eq] at cl
      have no (k) (nk : k ∉ B) : k ∉ B \ {j} := fun h => nk (mem_sdiff.mp h).1
      have pi := li P (hp t (mem_singleton_self _) (no _ tb)) (by
        intro l hl x hx nx z hz nz
        exact ⟨cl _ hl _ hx (no _ nx) _ hz (no _ nz),cl _ hl _ hz (no _ nz) _ hx (no _ nx)⟩)
      have n : j ∉ B \ {j} := by simp
      exact (hn j (mem_singleton_self _) n (cl _ hc _ hi (no _ (linked_off tb li)) _ hj n pi)).elim
    exact link_step hc hi (linked_off tb li) hj jb li
  exact ⟨step _ _ hi hj nj,step _ _ hj hi ni⟩

theorem reduction (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G R)
    (ex : ∀ b ∈ R 3, ¬ DSep G {t} {b} (R 3 \ {b}) →
      ∀ u, Active G {b} (R 2) u →
        u ∈ ancestors (under G (insert t (R 2))) {y} → False) : H n G R := by
  classical
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let J := (R 3).filter fun b => ¬ DSep G {t} {b} (R 3 \ {b})
  have sub : J ⊆ R 3 := filter_subset _ _
  apply screen_case hG hr hv red (J := J)
  refine ⟨sub,?_,blanket_sep tb sub ?_⟩
  · intro i hi hy
    obtain ⟨b,hb,e⟩ := active_single (ab.symm.mono_left sub) hi
    exact ex _ (sub hb) (mem_filter.mp hb).2 i e hy
  intro b hb
  obtain ⟨b3,bj⟩ := mem_sdiff.mp hb
  exact Classical.byContradiction fun h => bj (mem_filter.mpr ⟨b3,h⟩)

theorem ignored_case (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (sep : DSep G {y} (R 3) (insert t (R 2))) : H n G R := by
  refine part_step hG hr hv (show R 3 ⊆ R 3 from Subset.rfl) ?_ ?_ ?_
  · rw [sdiff_self]; exact (sepEmpty _ _ _).symm
  · rw [sdiff_self]; exact sepEmpty _ _ _
  simpa using sep
end
section
variable {n : ℕ} {G : Graph (Fin n)} {t y b l u : Fin n} {R : Fin 4 → Finset (Fin n)}
    {A B J S : Finset (Fin n)}

theorem parent_active (hG : Acyclic G) (ta : t ∉ A)
    (pre : t ∉ ancestors G (A ∪ B)) (fail : ¬DSep G {t} A B)
    (h : l ∈ ancestors (under G B) {t}) (ne : l ≠ t) : Active G A (insert t B) l := by
  by_contra no
  have prop : ∀ i ∈ ancestors (under G B) {t},
      i ∈ ancestors G (A ∪ insert t B) ∧ (i ≠ t → Active G A (insert t B) i) := by
    by_contra hn
    apply fail
    apply DSep.symm
    have cl : ClosedAt G (ancestors G (A ∪ insert t B)) (insert t B)
        (fun i => ¬ Active G A (insert t B) i) := by
      intro c hc i hi ni j hj nj
      exact not_congr ⟨active_step hc hi ni hj nj,active_step hc hj nj hi ni⟩
    apply sink_sep cl (by rw [union_assoc,singleton_union]) _ _ _ (by
      intro i hi ne; exact (mem_insert.mp hi).resolve_left ne)
    · intro c hc
      rw [union_assoc,singleton_union,union_insert] at hc
      exact treatment_sink hG pre c hc
    · intro j hj nj aj
      apply hn
      have tb : t ∉ B := fun h => pre (ancSelf _ _ (mem_union_right _ h))
      have aux : ∀ i ∈ ancestors (under G B) {t},
          i ∈ ancestors G (A ∪ insert t B) ∧ i ∉ B ∧ (i ≠ t → Active G A (insert t B) i) := by
        apply back_prop
        · intro i hi; obtain rfl := mem_singleton.mp hi
          exact ⟨ancSelf _ _ (mem_union_right _ (mem_insert_self _ _)),tb,fun e => (e rfl).elim⟩
        intro i hi k e
        obtain ⟨e,kb⟩ := mem_sdiff.mp e
        refine ⟨paClosed _ _ hi.1 e,kb,?_⟩
        intro kt
        have kn : k ∉ insert t B := by simp [kt,kb]
        by_cases it : i = t
        · subst i
          exact active_step hi.1 (mem_insert_of_mem hj) nj (mem_insert_of_mem e) kn aj
        exact active_step hi.1 (mem_insert_self _ _) (by simp [it,hi.2.1]) (mem_insert_of_mem e) kn (hi.2.2 it)
      exact fun i e => ⟨(aux i e).1,(aux i e).2.2⟩
    exact fun i hi => ⟨ne_of_mem_of_not_mem hi ta,not_not.mpr (active_of_mem hi)⟩
  exact no ((prop _ h).2 ne)

end
section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {R : Fin 4 → Finset (Fin n)}

/- A sharper test uses the normalizer at a particular value of A.
If no two ordinary assignments with the required A and T can agree
on B, every summand of that normalizer is small. -/
theorem post_mask (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (good : Fin n → State n → Fin 4 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, ∃ v, good i x v)

    (w₀ w₂ w₃ : State n)
    (agreeA : ∀ i ∈ R 2, w₀ i = w₂ i)
    (agreeBT : ∀ i ∈ {t} ∪ R 3, w₃ i = w₂ i)
    (h₀ : ∀ i, good i w₀ (w₀ i))
    (q k : Fin n)
    (h₂ : ∀ i, i ≠ q → good i w₂ (w₂ i))
    (h₃ : ∀ i, i ≠ k → good i w₃ (w₃ i))
    (c₄ : ∀ i ∈ R 2 ∪ R 3, w₀ i = w₂ i)
    (c₁ : ∀ x v, (∀ i ∈ R 2, x i = w₂ i) → v t = w₂ t → (∀ i ∈ R 3, x i = v i) →
      (∀ i, good i x (x i)) → (∀ i, good i v (v i)) → False)
    (c₃ : ∀ x, x t = w₂ t → x y = w₂ y → (∀ i, i ≠ t → good i x (x i)) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/4 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let e := min 1 ((L*L*L*L) / (N*N*N*N*N) / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos (mul_pos (mul_pos hl hl) hl) hl) (mul_pos (mul_pos (mul_pos (mul_pos hn hn) hn) hn) hn)))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*N*N*N*N*e < L*L*L*L := by
    rw [mul_comm, ← lt_div_iff₀ (mul_pos (mul_pos (mul_pos (mul_pos hn hn) hn) hn) hn)]
    exact (min_le_right _ _).trans_lt (half_lt_self (by
      exact div_pos (mul_pos (mul_pos (mul_pos hl hl) hl) hl) (mul_pos (mul_pos (mul_pos (mul_pos hn hn) hn) hn) hn)))
  let f (i : Fin n) (x : State n) (v : Fin 4) : ℝ := if good i x v then 1 else e
  have fp (i x v) : 0 < f i x v := by unfold f; split <;> first | exact zero_lt_one | exact ep
  have fle (i x v) : f i x v ≤ 1 := by unfold f; split <;> first | exact le_rfl | exact es
  let d (i : Fin n) (x : State n) := ∑ v, f i x v
  have dlo (i x) : 1 ≤ d i x := by
    obtain ⟨v,hv⟩ := hd i x
    have hh := single_le_sum (s := univ) (f := f i x) (fun v _ => (fp i x v).le) (mem_univ v)
    simpa only [f, ite_eq_left hv] using hh
  have dhi (i x) : d i x ≤ 4 := by
    have hh := sum_le_sum (s := univ) (fun v _ => fle i x v)
    simpa [d] using hh
  have dp (i x) : 0 < d i x := zero_lt_one.trans_le (dlo i x)
  let M : Model G (fun _ => Fin 4) := {
    cpt := fun i x v => f i x v / d i x
    local_ := by
      intro i x x' h
      simp only [d, f, hlocal i x x' h]
    pos := fun i x v => div_pos (fp i x v) (dp i x)
    norm := by
      intro i x
      rw [← sum_div]
      exact div_self (dp i x).ne'
  }
  have hi (i x) : M.cpt i x (x i) ≤ 1 :=
    (div_le_one (dp i x)).mpr ((fle _ _ _).trans (dlo i x))
  have low (i x) (h : good i x (x i)) : 1 / 4 ≤ M.cpt i x (x i) := by
    change _ ≤ f i x _ / d i x
    rw [show f i x (x i) = 1 from ite_eq_left h]
    exact one_div_le_one_div_of_le (dp _ _) (dhi _ _)
  have upper (x : State n) (S : Finset (Fin n)) (h : ¬ ∀ i ∈ S, good i x (x i)) :
      ∏ i ∈ S, M.cpt i x (x i) ≤ e := by
    obtain ⟨i, hin⟩ := not_forall.mp h
    obtain ⟨hiS,hbad⟩ := not_imp.mp hin
    rw [← mul_prod_erase _ _ hiS]
    apply le_trans (mul_le_of_le_one_right (M.pos i x _).le
      (prod_le_one₀ (fun j _ => (M.pos j x _).le) (fun j _ => hi j x)))
    change f i x _ / d i x ≤ e
    rw [show f i x (x i) = e from ite_eq_right hbad]
    exact div_le_self ep.le (dlo i x)
  have lower (x : State n) (k : Fin n) (h : ∀ i, i ≠ k → good i x (x i)) :
      e * L ≤ M.joint x := by
    have eq : L = ∏ _i : Fin n, (1/4 : ℝ) := by simp [L]
    rw [eq, ← mul_prod_erase _ _ (mem_univ k), Model.joint,
      ← mul_prod_erase _ _ (mem_univ k), ← mul_assoc]
    refine mul_le_mul ?_ (prod_le_prod₀ (by intros; norm_num)
      (fun i hi => low i x (h i (ne_of_mem_erase hi)))) (prod_nonneg (by intros; norm_num)) (M.pos _ _ _).le
    change _ ≤ f k x _ / d k x
    rw [← mul_div_assoc, mul_one]
    exact div_le_div₀ (fp _ _ _).le (by unfold f; split; exact es; exact le_rfl)
      (dp _ _) (dhi _ _)
  have lo₀ : L ≤ M.joint w₀ := by
    have eq : L = ∏ _i : Fin n, (1/4 : ℝ) := by simp [L]
    rw [eq]
    exact prod_le_prod₀ (by intros; norm_num) (fun i _ => low i w₀ (h₀ i))
  have up (P : State n → ℝ) (S : Finset (Fin n)) (z : State n)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ e) : marg P S z ≤ N * e := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, e := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : State n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
      _ = _ := by simp [N]

  obtain ⟨hty,ta,tb,hya,hyb,_⟩ := apart hr
  let z := w₂
  have u₃ : M.effect t y z ≤ N * e := by
    apply up
    intro w hw
    unfold Model.doJoint
    split
    next hh =>
      exact upper w _ fun h => c₃ w (hh t (by simp))
        (hw y (by simp)) (fun i hi => h i (by simp [hi]))
    next => exact ep.le
  have lm (z : State n) (S : Finset (Fin n)) (w : State n) (h : ∀ i ∈ S, w i = z i) :
      M.joint w ≤ marg M.joint S z := by
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => (state_pos M w).le) (mem_agree.mpr h)

  have bound (z : State n) (U W : Finset (Fin n)) (w : State n) (k : Fin n)
      (hw : ∀ i ∈ U ∪ W, w i = z i) (hk : ∀ i, i ≠ k → good i w (w i))
      (hc : good k w (w k) ∨ ∀ x, (∀ i ∈ W, x i = z i) → (∀ i, good i x (x i)) → False) :
      L / N ≤ cond M.joint U W z := by
    rw [cond,div_le_div_iff₀ hn (positive_margin M _ _)]
    rcases hc with h|h
    · have low' : L ≤ M.joint w := by
        rw [show L = ∏ _i : Fin n, (1/4 : ℝ) by simp [L]]
        refine prod_le_prod₀ (by intros; norm_num) fun i _ => low i w ?_
        by_cases e : i = k
        · exact e.symm ▸ h
        exact hk i e
      have hu : marg M.joint W z ≤ N := by
        rw [marg_eq_agree]
        calc
          _ ≤ ∑ _w ∈ agree W z, (1:ℝ) := sum_le_sum fun x _ =>
            prod_le_one₀ (fun i _ => (M.pos _ _ _).le) (fun i _ => hi i x)
          _ ≤ ∑ _w : State n, (1:ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; norm_num)
          _ = _ := by simp [N]
      exact mul_le_mul (low'.trans (lm z _ _ hw)) hu (positive_margin _ _ _).le (positive_margin _ _ _).le
    have hu := up M.joint W z fun x hx => upper x univ fun g => h x hx (fun i => g i (mem_univ _))
    calc
      _ ≤ L * (N * e) := mul_le_mul_of_nonneg_left hu hl.le
      _ = (e * L) * N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((lower w k hk).trans (lm z _ _ hw)) hn.le

  have l₂ : L / N ≤ cond M.joint {y} (insert t (R 2 ∪ R 3)) z :=

    bound z _ _ w₂ q (fun _ _ => rfl) h₂ (Or.inr fun x hx h =>
      c₁ x x (fun i hi => hx i (mem_insert_of_mem (mem_union_left _ hi)))
        (hx t (mem_insert_self _ _)) (fun _ _ => rfl) h h)
  have nm (v : State n) (S : Finset (Fin n)) : cond M.joint S ∅ v = marg M.joint S v := by
    rw [cond, union_empty, marg_empty, ← M.doJoint_empty v, M.sum_doJoint hG,div_one]
  have l₀ : L ≤ cond M.joint (R 2) ∅ z := by
    rw [nm]

    exact lo₀.trans (lm z _ _ agreeA)

  have l₃ : (e * L)/N ≤ cond M.joint {t} (R 3) z := by
    rw [cond,div_le_div_iff₀ hn (positive_margin M _ _)]
    have hu : marg M.joint (R 3) z ≤ N := by
      rw [marg_eq_agree]
      calc
        _ ≤ ∑ _w ∈ agree (R 3) z, (1:ℝ) := sum_le_sum fun x _ =>
          prod_le_one₀ (fun i _ => (M.pos _ _ _).le) (fun i _ => hi i x)
        _ ≤ ∑ _w : State n, (1:ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; norm_num)
        _ = _ := by simp [N]
    exact mul_le_mul ((lower w₃ k h₃).trans (lm _ _ _ agreeBT)) hu
      (positive_margin _ _ _).le (positive_margin _ _ _).le
  let A := R 2
  let B := R 3
  let T : Finset (Fin n) := {t}
  let Y : Finset (Fin n) := {y}
  let d := av M B A (P M T B)
  let g := P M Y (T ∪ (A ∪ B))
  have pd := av_pos M B A (Ppos M T B)
  have pn := av_pos M B A (f := P M T B * g)
    (fun w => mul_pos (Ppos _ _ _ _) (Ppos _ _ _ _))
  have nn (w) : 0 ≤ ratio M T Y A B w := (div_pos (pn w) (pd w)).le
  have mono (S U : Finset (Fin n)) (su : S ⊆ U) (x : State n) :
      marg M.joint U x ≤ marg M.joint S x := by
    rw [marg_eq_agree,marg_eq_agree]
    exact sum_le_sum_of_subset_of_nonneg
      (fun w hw => mem_agree.mpr fun i hi => mem_agree.mp hw i (su hi))
      (fun w _ _ => (state_pos M w).le)
  have den : marg M.joint A z * d z ≤ N * (N * e) := by
    simp only [d,av,total,Pi.mul_apply,mul_sum]
    calc
      _ ≤ ∑ _w ∈ off B z, N * e := by
        refine sum_le_sum fun w hw => ?_
        simp only [off,mem_filter] at hw
        have aw (i) (hi : i ∈ A) : w i = z i := hw.2 i (disjoint_left.mp (apart hr).2.2.2.2.2 hi)
        have ma := marg_congr M.joint A aw
        rw [← ma,← mul_assoc,P,cond,mul_div_cancel₀ _ (massPos _ _ _)]
        by_cases h : ∃ x, (∀ i ∈ B ∪ A, x i = w i) ∧ ∀ i, good i x (x i)
        · obtain ⟨x,hx,hh⟩ := h
          apply le_trans (mul_le_mul_of_nonneg_right (mono B (B ∪ A) subset_union_left w)
            (Ppos M T B w).le)
          rw [P,cond,mul_div_cancel₀ _ (massPos _ _ _)]
          refine up _ _ _ fun v hv' => upper _ univ fun h' => c₁ x v
            (fun i hi => (hx i (mem_union_right _ hi)).trans (aw i hi))
            ((hv' t (mem_union_left _ (mem_singleton_self _))).trans (hw.2 t tb))
            (fun i hi => (hx i (mem_union_left _ hi)).trans (hv' i (mem_union_right _ hi)).symm)
            hh (fun i => h' i (mem_univ _))
        apply le_trans (mul_le_of_le_one_right (positive_margin _ _ _).le
          ((div_le_one (positive_margin M B w)).mpr (mono _ (T ∪ B) subset_union_right w)))
        exact up _ _ _ fun x hx => upper _ univ fun hh => h ⟨x,hx,fun i => hh i (mem_univ _)⟩
      _ ≤ ∑ _w : State n, N * e := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => (mul_pos hn ep).le)
      _ = _ := by simp [N]
  have nl := (div_pos hl hn).le
  have main : e * L * (L/N * (L/N)) ≤ marg M.joint A z * num M T Y A B z := by
    have yl : L/N ≤ g z := by simpa only [g,P,T,Y,A,B,singleton_union] using l₂
    have al : L ≤ marg M.joint A z * P M B A z := by
      rw [P,cond,mul_div_cancel₀ _ (massPos _ _ _)]
      exact lo₀.trans (lm _ _ _ (by rw [union_comm]; exact c₄))
    have n3 := (div_pos (mul_pos ep hl) hn).le
    rw [show e * L * (L/N * (L/N)) = L * (e * L / N * (L/N)) by ring]
    apply le_trans (mul_le_mul al (mul_le_mul l₃ yl nl (n3.trans l₃)) (mul_nonneg n3 nl)
      (mul_pos (positive_margin M A z) (Ppos _ _ _ _)).le)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (single_le_sum
      (f := P M B A * (P M T B * g)) (s := off B z)
      (fun w _ => mul_nonneg (Ppos M B A w).le
        (mul_nonneg (Ppos _ _ _ _).le (Ppos _ _ _ _).le))
      (show z ∈ off B z by simp [off])) (positive_margin M A z).le
  have ul : L * ratio M T Y A B z ≤ N * e := by
    apply le_trans _ u₃
    rw [← hv _ M z,eval_shape hr,hr.treatment,hr.outcome,shape]
    exact (mul_le_mul_of_nonneg_right l₀ (nn z)).trans
      (single_le_sum (s := off A z) (f := P M A ∅ * ratio M T Y A B)
        (fun w _ => mul_nonneg (Ppos _ _ _ _).le (nn w)) (show z ∈ off A z by simp [off]))
  have bad : L * (e * L * (L/N * (L/N))) ≤ N * e * (N * (N * e)) := by
    apply le_trans (mul_le_mul_of_nonneg_left main hl.le)
    apply le_trans _ (mul_le_mul ul den (mul_pos (positive_margin M _ _) (pd _)).le (mul_pos hn ep).le)
    change _ ≤ L * (num M T Y A B z / d z) * (marg M.joint A z * d z)
    rw [mul_assoc L, mul_left_comm (_ / _),div_mul_cancel₀ _ (pd z).ne']
  apply (not_lt_of_ge _ small)
  apply (mul_le_mul_iff_right₀ ep).mp
  calc
    _ = (L * (e * L * (L/N * (L/N)))) * (N*N) := by
      rw [show (L * (e * L * (L/N * (L/N)))) * (N*N) =
        e * (L * (L * ((L/N * N) * (L/N * N)))) by ring, div_mul_cancel₀ _ hn.ne']
      ring
    _ ≤ (N * e * (N * (N * e))) * (N*N) := mul_le_mul_of_nonneg_right bad (mul_pos hn hn).le
    _ = _ := by ring

end
section
variable {n : ℕ} {G : Graph (Fin n)} {t y u b v s : Fin n} {R : Fin 4 → Finset (Fin n)}

/- Even if other B variables lie on the path, no child of t can
transmit the treatment to both A and y. -/
theorem post_test (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ts : t ∈ G s) (sa : s ∈ ancestors G (R 2)) (sy : Reaches G s y) : False := by
  classical
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  obtain ⟨a,ha,pa⟩ := anc_iff_reaches.mp sa
  let U (i : Fin n) := Reaches G s i
  have nt (i) (r : U i) : i ≠ t := fun h => mem_parent_no_reverse hG ts (h ▸ r)
  have pred (i) (hi : U i) : ∃ j ∈ G i, (i = s ∧ j = t) ∨ (i ≠ s ∧ U j) := by
    by_cases is : i = s
    · subst i; exact ⟨_,ts,.inl ⟨rfl,rfl⟩⟩
    obtain ⟨j,hj,e⟩ := parent_on_path hi is
    exact ⟨_,e,.inr ⟨is,hj⟩⟩
  choose f hf pf using pred
  let g (i : Fin n) (x : State n) (k : Fin 4) := ∀ hi : U i, k = x (f i hi)
  let g' (i : Fin n) (x : State n) (k : Fin 4) := k = 3 ∨ g i x k
  have loc (i) (x x' : State n) (h : ∀ j ∈ G i, x j = x' j) : g i x = g i x' := by
    funext k
    exact propext (forall_congr' fun hi => by rw [h _ (hf i hi)])
  have path (x : State n) (Q : Fin 4 → Prop)
      (p : ∀ i, i ≠ t → U i → ∀ j ∈ G i, (∀ h : U i, f i h = j) → Q (x j) → Q (x i))
      (base : Q (x t)) : ∀ i, U i → Q (x i) := by
    obtain ⟨r,le⟩ := hG
    intro i hi
    induction h : r i using Nat.strong_induction_on generalizing i with
    | ind m ih =>
      apply p i (nt _ hi) hi _ (hf i hi) (fun _ => rfl)
      rcases pf i hi with ⟨_,eq⟩|⟨_,hj⟩
      · rw [eq]; exact base
      exact ih _ ((le _ _ (hf _ hi)).trans_eq h) _ hj rfl
  have block (x : State n) (xt : x t = 1) (h : ∀ i, i ≠ t → g' i x (x i)) :
      ∀ i, U i → x i ≠ 0 := by
    apply path x (· ≠ 0) _ (by rw [xt]; decide)
    intro i ne hi j hj e q
    rcases h i ne with hx|hx
    · rw [hx]; decide
    rw [hx hi,e hi]; exact q
  let z : State n := fun _ => 0
  let w : State n := fun i => if i = t then 1 else 0
  have wt : w t = 1 := ite_eq_left rfl
  have wa (i) (hi : i ∈ R 2 ∪ R 3) : z i = w i :=
    (ite_eq_right (α := Fin 4) (ne_of_mem_of_not_mem hi (by simp [ta,tb]))).symm
  have zero (i) : g i z (z i) := fun _ => rfl
  have one (i) (ne : i ≠ s) : g i w (w i) := by
    intro hi
    have hj := ((pf _ hi).resolve_left fun h => ne h.1).2
    simp [w,nt _ hi,nt _ hj]
  have deny (x : State n) (xt : x t = w t) (xy : x y = w y)
      (h : ∀ i, i ≠ t → g' i x (x i)) : False :=
    block x (xt.trans wt) h y sy (xy.trans (ite_eq_right ty.symm))
  by_cases meet : ∃ b ∈ R 3, U b
  · obtain ⟨b,hb,pb⟩ := meet
    refine post_mask hG hr hv g loc ?_ z w w (fun i hi => wa i (mem_union_left _ hi))
      (fun _ _ => rfl) zero s s one one wa ?_ ?_
    · intro i x
      by_cases hi : U i
      · exact ⟨x (f i hi),fun _ => rfl⟩
      exact ⟨0,fun h => (hi h).elim⟩
    · intro x v xa vt xv gx gv
      have copy (i) (hi : U i) : x i = x t := by
        apply path x (· = x t) _ rfl i hi
        intro k _ hk j _ e q
        exact (gx k hk).trans ((congrArg x (e hk)).trans q)
      have xb : x b = 0 := (copy b pb).trans ((copy a pa).symm.trans
        ((xa a ha).trans (wa a (mem_union_left _ ha)).symm))
      exact block v (vt.trans wt) (fun i _ => .inr (gv i)) b pb ((xv b hb).symm.trans xb)
    exact fun x xt xy h => deny x xt xy (fun i ne => .inr (h i ne))
  let d : State n := fun i => if i = t ∨ U i then 1 else 0
  have ok (i) : g' i d (d i) := by
    apply Or.inr
    intro hi
    have f1 : f i hi = t ∨ U (f i hi) := (pf i hi).imp And.right And.right
    rw [show d i = 1 from ite_eq_left (Or.inr hi),show d (f i hi) = 1 from ite_eq_left f1]
  refine rare_obstruction hG hr hv g' ?_ (fun _ _ => .inl rfl) z z w d
    (fun i hi => wa i (mem_union_left _ hi)) wa ?_ (fun i => .inr (zero i)) t s t
    (fun i _ => .inr (zero i)) (fun i h => .inr (one i h)) (fun i _ => ok i)
    (.inl (.inr (zero _))) (.inl (ok _)) (.inr ?_) deny
  · intro i x x' h
    funext k
    simp only [g',loc _ _ _ h]
  · intro i hi
    rcases mem_union.mp hi with ib|it
    · have m : ¬U i := fun h => meet ⟨_,ib,h⟩
      simp [d,w,m]
    simp [d,w,mem_singleton.mp it]
  intro x hx hg
  exact block x ((hx t (mem_insert_self _ _)).trans wt) (fun i _ => hg i) a pa
    ((hx a (mem_insert_of_mem (mem_union_left _ ha))).trans (wa _ (mem_union_left _ ha)).symm)
end
section
variable {n : ℕ} {G : Graph (Fin n)} {t y u b v s m : Fin n} {R : Fin 4 → Finset (Fin n)}
    {A B : Finset (Fin n)}

def Trek (G : Graph (Fin n)) (t : Fin n) (A B : Finset (Fin n)) :=
  ∃ m ∈ ancestors (under G B) {t}, m ∈ ancestors (under G B) A

end
section
variable {n : ℕ} {G : Graph (Fin n)} {t y u b v s m : Fin n} {R : Fin 4 → Finset (Fin n)}
    {A B : Finset (Fin n)}

def PartitionStep (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  ∃ J ⊆ B, DSep G (B \ J) J A ∧ DSep G {t} (B \ J) J ∧
    DSep G {y} J (insert t (A ∪ (B \ J)))

/-- Information retained after all available removals and both steps fail. -/
structure Residual (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) (t y : Fin n) : Prop where
  reduced : Reduced G R
  noWhole : ¬DSep G {t} (R 2) (R 3)
  noPart : ¬PartitionStep G t y (R 2) (R 3)
  relevant : ¬DSep G {y} (R 3) (insert t (R 2))
  contact : ∃ b ∈ R 3, ¬DSep G {t} {b} (R 3 \ {b}) ∧
    ∃ u, Active G {b} (R 2) u ∧ u ∈ ancestors (under G (insert t (R 2))) {y}
  noCommon : ∀ u ∈ ancestors (under G (R 2 ∪ R 3)) {t},
    u ∉ ancestors (under G (insert t (R 2 ∪ R 3))) {y}
  post : ∀ s, t ∈ G s → Reaches G s y →
    s ∉ ancestors G (R 2)

theorem reduced_residual (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G R)
    (fail : ¬ H n G R) : Residual G R t y := by
  have hw : ¬DSep G {t} (R 2) (R 3) := fun h => fail (whole_step hG hr hv h)
  refine ⟨red,hw,?_,fun h => fail (ignored_case hG hr hv h),?_,
    fun i hi hy => common_test hG hr hv hi hy,fun _ ts sy h => post_test hG hr hv ts h sy⟩
  · rintro ⟨J,hj,a,b,c⟩; exact fail (part_step hG hr hv hj a b c)
  · by_contra no
    apply fail
    apply reduction hG hr hv red
    intro b hb htb i act hy
    apply no
    exact ⟨b,hb,htb,i,act,hy⟩

/-- Any failure has a subbinding obtained by pruning, with the same
treatment and outcome and with all the residual properties. -/
theorem residual_of_failure (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (fail : ¬ H n G R) :
    ∃ Q : Fin 4 → Finset (Fin n), (∀ i, Q i ⊆ R i) ∧ Binding Q t y ∧
      SetFormula.ValidAll G (F.bindSets Q) t y ∧ Residual G Q t y := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases red : Reduced G R
    · exact ⟨R,fun _ => Subset.rfl,hr,hv,reduced_residual hG hr hv red fail⟩
    unfold Reduced at red
    push Not at red
    obtain ⟨i,v,hin,hd⟩ := red
    have b := binding_remove hr i v
    have val : SetFormula.ValidAll G (F.bindSets (remove R i v)) t y := by
      intro card M x
      rw [eval_shape b,← prune_shape M hG hr i v hin hd,← eval_shape hr,hv card M x]
    obtain ⟨Q,sub,ok⟩ := ih _ ((size_remove i v hin).trans_eq hm) b val
      (fun h => fail (GraphCond.Pruned.step R i v hin hd h)) rfl
    refine ⟨Q,fun j => (sub j).trans ?_,ok⟩
    by_cases eq : j = i.succ.succ
    · subst j; rw [remove,Function.update_self]; exact sdiff_subset
    rw [remove,Function.update_of_ne eq]

end
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem no_branches (hr : Binding R t y) (red : Reduced G R)
    (nw : ¬ DSep G {t} (R 2) (R 3)) (np : ¬PartitionStep G t y (R 2) (R 3))
    (re : ¬ DSep G {y} (R 3) (insert t (R 2))) :
    ¬ H n G R := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have dep : ¬ DSep G {t} (R 3) ∅ := by
    intro e
    apply np
    refine ⟨∅,empty_subset _,sepEmpty _ _ _,?_,sepEmpty _ _ _⟩
    simpa using e
  have rel : ¬ DSep G {y} (R 2 ∪ R 3) {t} := by
    intro h
    obtain ⟨P,hp,hn,cl⟩ := moral_region _ h
    apply re
    apply sep_coloring P (fun i hi => hp _ hi (by simpa [mem_singleton.mp hi] using ty.symm))
      (fun i hi => hn _ (mem_union_right _ hi) (fun e => tb (mem_singleton.mp e ▸ hi)))
    rw [show {y} ∪ R 3 ∪ insert t (R 2) = {y} ∪ (R 2 ∪ R 3) ∪ {t} by
      rw [← singleton_union t]; ac_rfl]
    intro c hc i hi ni j hj nj
    have no (k) (nk : k ∉ insert t (R 2)) : k ∉ ({t} : Finset _) :=
      fun h => nk (mem_insert.mpr (.inl (mem_singleton.mp h)))
    exact ⟨cl _ hc _ hi (no _ ni) _ hj (no _ nj),cl _ hc _ hj (no _ nj) _ hi (no _ ni)⟩
  intro h
  cases h with
  | step _ i v hv hd _ => exact red i v hv hd
  | base _ h =>
    rcases h with c|⟨hw,_⟩|⟨J,sub,hw,_⟩
    · simp only [C,Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,
        List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty,
        hr.treatment,hr.outcome,singleton_union] at c
      rcases c with ⟨h|h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
      · exact nw h
      · exact re h
      · exact rel h
      · exact dep h
      · exact dep h
    · apply nw
      simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment] using hw
    apply np
    simp only [W_2,Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,
        List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty] at hw
    change DSep G (R 3 \ J) J (R 2) ∧ DSep G (R 0) (R 3 \ J) J ∧
        DSep G (R 1) J (R 2 ∪ ((R 3 \ J) ∪ R 0)) at hw
    rw [hr.treatment,hr.outcome,show R 2 ∪ ((R 3 \ J) ∪ {t}) = insert t (R 2 ∪ (R 3 \ J)) by
      rw [← singleton_union]; ac_rfl] at hw
    exact ⟨J,sub,hw⟩

theorem Residual.excludes_condition (hr : Binding R t y) (r : Residual G R t y) :
    ¬ H n G R :=
  no_branches hr r.reduced r.noWhole r.noPart r.relevant

end

set_option maxHeartbeats 2500000
section
variable {n : ℕ} {G : Graph (Fin n)} {t a y u b q j m l : Fin n}
    {R : Fin 4 → Finset (Fin n)} {A B : Finset (Fin n)}

theorem active_before (h : Active G A B u) (pre : t ∉ ancestors G (A ∪ B)) :
    Active (under G {t}) A B u := by
  intro P base step
  apply h P base
  intro c hc i hi ni j hj nj
  have incl (k) (hk : k ∈ insert c (G c)) : k ∈ insert c (under G {t} c) := by
    rcases mem_insert.mp hk with rfl|he
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨he,fun d => pre (mem_singleton.mp d ▸ paClosed _ _ hc he)⟩)
  have anc : c ∈ ancestors (under G {t}) (A ∪ B) := by
    obtain ⟨v,hv,r⟩ := anc_iff_reaches.mp hc
    rcases reach_under_or_through {t} r with h|⟨k,hk,_,p⟩
    · exact anc_iff_reaches.mpr ⟨v,hv,h⟩
    exact (pre (anc_iff_reaches.mpr ⟨v,hv,mem_singleton.mp hk ▸ p⟩)).elim
  exact step _ anc _ (incl _ hi) ni _ (incl _ hj) nj

theorem cut_one (hu : u ∈ ancestors (under G A) {y})
    (no : b ∉ ancestors (under G A) {y}) : u ∈ ancestors (under G (insert b A)) {y} := by
  rw [mem_ancestors_singleton_iff] at hu no ⊢
  have eq : under G (insert b A) = under (under G A) {b} := by
    funext i; ext k; simp [under]; tauto
  rw [eq]
  rcases reach_under_or_through {b} hu with h|⟨i,hi,_,h⟩
  · exact h
  exact (no (mem_singleton.mp hi ▸ h)).elim

end

section
variable {n : ℕ} {G : Graph (Fin n)} {t y b : Fin n}
    {A B Z J L : Finset (Fin n)} {V : Fin n → Type}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (M : Model G V)

noncomputable def weightedY (t y : Fin n) (A B : Finset (Fin n)) :=
  av M B A (P M {t} B * P M {y} (B ∪ A))

theorem collapse_num (tj : t ∉ Z) (yj : y ∉ Z)
    (d : Disjoint Z (J ∪ A)) :
    av M (J ∪ Z) A (P M {t} J * P M {y} ((J ∪ Z) ∪ A)) = weightedY M t y A J := by
  rw [av_split M d,union_right_comm J Z A,union_comm (J ∪ A) Z,
    av_mul M (Pfree M (dj (by simpa using tj) (disjoint_union_right.mp d).1)),
    av_total M (dj (by simpa using yj) d)]
  rfl

theorem shrink_B (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (yb : y ∉ B)
    (ab : Disjoint A B) (ty : t ≠ y) (ya : y ∉ A)
    (yt : DSep G {y} {t} (A ∪ B))
    (jb : J ⊆ B) (tj : DSep G {t} (B \ J) J) :
    ratio M {t} {y} A B = weightedY M t y A J / av M J A (P M {t} J) := by
  have tj' : t ∉ J := fun h => tb (jb h)
  have tz : t ∉ B \ J := fun h => tb (mem_sdiff.mp h).1
  have yz : y ∉ B \ J := fun h => yb (mem_sdiff.mp h).1
  have zj : Disjoint (B \ J) J := sdiff_disjoint
  have za : Disjoint (B \ J) A := ab.symm.mono_left sdiff_subset
  have e := obs M hg tj (by simpa using tz) (by simpa using tj') zj
  rw [sdiff_union_of_subset jb] at e
  have split : J ∪ (B \ J) = B := by rw [union_comm,sdiff_union_of_subset jb]
  have nume := collapse_num M tz yz (dj zj za)
  rw [split,union_comm B A] at nume
  have dene := av_split M (dj zj za) (P M {t} J)
  rw [split,av_const M (dj zj za) (Pfree M (dj (by simpa using tz) zj))] at dene
  rw [ratio,num,obs M hg yt (by simp [ty.symm]) (by simp [ya,yb]) (by simp [ta,tb]),
    e,nume,dene]

end

section
open IdTheory.SetTools.Binary
variable {n : ℕ} {G : Graph (Fin n)} {t y b : Fin n} {L : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)} (M : Net G)

theorem cross_cond (e : P M {y} ({b} ∪ L) (nil _) = P M {y} L (nil _)) :
    cross M.joint L y b = 0 := by
  unfold cross mass
  rw [sub_eq_zero]
  rw [P,P,cond,cond,div_eq_div_iff (SetTools.massPos M _ _) (SetTools.massPos M _ _),
    singleton_union b,singleton_union,singleton_union] at e
  exact e

end

section
variable {n : ℕ} {G : Graph (Fin n)} {t y b u v : Fin n}
    {A B X Y Z J L : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

theorem active_disjoint (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (h : DSep G X Y Z) (a : Active G X Z u) (b : Active G Y Z u) : False := by
  obtain ⟨P,hp,hn,cl⟩ := moral_region _ h
  have pu : P u := by
    apply a P (fun i hi => hp i hi (disjoint_left.mp xz hi))
    intro c hc i hi ni j hj nj
    have ac := anc_sub hc (union_subset_union (show X ⊆ X ∪ Y from subset_union_left) Subset.rfl)
    exact ⟨cl _ ac _ hi ni _ hj nj,cl _ ac _ hj nj _ hi ni⟩
  refine b (fun i => ¬P i) (fun i hi => hn _ hi (disjoint_left.mp yz hi)) ?_ pu
  intro c hc i hi ni j hj nj
  have ac := anc_sub hc (union_subset_union (show Y ⊆ X ∪ Y from subset_union_right) Subset.rfl)
  exact not_congr ⟨cl _ ac _ hi ni _ hj nj,cl _ ac _ hj nj _ hi ni⟩

theorem active_shrink (ba : b ∉ A) (la : L ⊆ A)
    (sep : DSep G {b} (A \ L) L) (a : Active G {b} A u) : Active G {b} L u := by
  apply a (Active G {b} L) (fun _ h => active_of_mem h)
  intro c hc i hi ni j hj nj
  have nl (k) (e : k ∉ A) : k ∉ L := mt (@la k) e
  by_cases ac : c ∈ ancestors G ({b} ∪ L)
  · exact ⟨active_step ac hi (nl _ ni) hj (nl _ nj),active_step ac hj (nl _ nj) hi (nl _ ni)⟩
  have he : (A \ L) ∪ ({b} ∪ L) = {b} ∪ A := by
    rw [union_left_comm,sdiff_union_of_subset la]
  rw [← he] at hc
  have no k (hk : k ∈ insert c (G c)) (nk : k ∉ A) (ak : Active G {b} L k) : False := by
    obtain ⟨x,hx,p⟩ := anc_iff_reaches.mp hc
    have x' := (mem_union.mp hx).resolve_right (fun h => ac (anc_iff_reaches.mpr ⟨x,h,p⟩))
    have na : c ∉ ancestors G L := fun h => ac (anc_sub h subset_union_right)
    have w := (reach_cut_last p).resolve_right na
    apply active_disjoint (by simpa using nl b ba) sdiff_disjoint sep ak
    apply active_up sdiff_disjoint
    rcases mem_insert.mp hk with rfl|e
    · exact anc_iff_reaches.mpr ⟨_,x',w⟩
    exact anc_iff_reaches.mpr ⟨_,x',w.head (mem_sdiff.mpr ⟨e,nl _ nk⟩)⟩
  exact iff_of_false (no i hi ni) (no j hj nj)

theorem blanket_keep (ba : b ∉ A) (la : L ⊆ A) (sep : DSep G {b} (A \ L) L)
    (vl : v ∈ L) (small : DSep G {b} {v} (L.erase v)) :
    DSep G {b} {v} (A \ {v}) := by
  have bv : b ≠ v := (ne_of_mem_of_not_mem (la vl) ba).symm
  obtain ⟨P,hp,hn,cl⟩ := moral_region _ small
  rw [union_assoc,singleton_union v,insert_erase vl] at cl
  have nv : ¬ P v := hn _ (mem_singleton_self _) (notMem_erase _ _)
  have pl (k) (nk : k ∉ A \ {v}) (q : P k) : k ∉ A := by
    intro hk
    exact nv (mem_singleton.mp (by_contra fun h => nk (mem_sdiff.mpr ⟨hk,h⟩)) ▸ q)
  apply sep_coloring (fun i => P i ∧ Active G {b} A i)
  · intro i hi
    exact ⟨hp i hi (fun e => ba (mem_singleton.mp hi ▸ la (mem_of_mem_erase e))),active_of_mem hi⟩
  · simpa using fun h : P v ∧ Active G {b} A v => nv h.1
  rw [union_assoc,singleton_union v,← erase_eq,insert_erase (la vl),erase_eq]
  intro c hc i hi ni j hj nj
  have step (i j) (hi : i ∈ insert c (G c)) (ni : i ∉ A \ {v})
      (hj : j ∈ insert c (G c)) (nj : j ∉ A \ {v})
      (h : P i ∧ Active G {b} A i) : P j ∧ Active G {b} A j := by
    have ia := pl i ni h.1
    have jn : j ∉ L.erase v := fun e => nj (mem_sdiff.mpr
      ⟨la (mem_of_mem_erase e),fun f => ne_of_mem_erase e (mem_singleton.mp f)⟩)
    have ac : c ∈ ancestors G ({b} ∪ L) := by
      by_contra no
      obtain ⟨x,hx,p⟩ := anc_iff_reaches.mp hc
      have xa := (mem_union.mp hx).resolve_left (fun e =>
        no (anc_iff_reaches.mpr ⟨_,mem_union_left _ e,p⟩))
      have xl : x ∉ L := fun e => no (anc_iff_reaches.mpr ⟨_,mem_union_right _ e,p⟩)
      have w := (reach_cut_last p).resolve_right
        (show c ∉ ancestors G L from fun e => no (anc_sub e subset_union_right))
      apply active_disjoint (by simp; exact fun h => ba (la h)) sdiff_disjoint sep
        (active_shrink ba la sep h.2)
      apply active_up sdiff_disjoint
      rcases mem_insert.mp hi with rfl|e
      · exact anc_iff_reaches.mpr ⟨_,mem_sdiff.mpr ⟨xa,xl⟩,w⟩
      exact anc_iff_reaches.mpr ⟨_,mem_sdiff.mpr ⟨xa,xl⟩,w.head
        (mem_sdiff.mpr ⟨e,fun e => ia (la e)⟩)⟩
    have pj := cl _ ac _ hi (fun e => ia (la (mem_of_mem_erase e))) _ hj jn h.1
    exact ⟨pj,active_step hc hi ia hj (pl j nj pj) h.2⟩
  exact ⟨step _ _ hi ni hj nj,step _ _ hj nj hi ni⟩
end

section
variable {n : ℕ} {G K : Graph (Fin n)} {t y b u v : Fin n}
    {A B X Y Z J L : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

theorem sub_sep (s : K.Sub G) (xz : Disjoint X Z) (yz : Disjoint Y Z) (d : DSep G X Y Z) :
    DSep K X Y Z := by
  obtain ⟨P,hp,hn,cl⟩ := moral_region _ d
  apply sep_coloring P (fun i hi => hp _ hi (disjoint_left.mp xz hi))
    (fun i hi => hn _ hi (disjoint_left.mp yz hi))
  intro c hc i hi ni j hj nj
  obtain ⟨z,hz,p⟩ := anc_iff_reaches.mp hc
  have h := cl c (anc_iff_reaches.mpr ⟨_,hz,reaches_sub s p⟩)
  have sub := insert_subset_insert c (s c)
  exact ⟨h _ (sub hi) ni _ (sub hj) nj,h _ (sub hj) nj _ (sub hi) ni⟩

end

section
variable {n : ℕ} {G K : Graph (Fin n)} {t y b : Fin n}
    {A B X Y Z L : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

/-- Active paths characterize separation by testing for a common
vertex in the two ancestral components. -/
theorem disjoint_active (yz : Disjoint Y Z)
    (h : ∀ i, Active G X Z i → Active G Y Z i → False) : DSep G X Y Z := by
  apply sep_coloring (Active G X Z) (fun _ hi => active_of_mem hi) (fun i hi a => h i a (active_of_mem hi))
  intro c hc i hi ni j hj nj
  by_cases xc : c ∈ ancestors G (X ∪ Z)
  · exact ⟨active_step xc hi ni hj nj,active_step xc hj nj hi ni⟩
  rw [union_comm X Y,union_assoc] at hc
  obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
  have vy := (mem_union.mp hv).resolve_right (fun e => xc (anc_iff_reaches.mpr ⟨_,e,p⟩))
  have q := (reach_cut_last p).resolve_right (show c ∉ ancestors G Z from
    fun a => xc (anc_sub a subset_union_right))
  have no k (hk : k ∈ insert c (G c)) (nk : k ∉ Z) (a : Active G X Z k) : False := by
    apply h k a
    apply active_up yz
    rcases mem_insert.mp hk with rfl|e
    · exact anc_iff_reaches.mpr ⟨_,vy,q⟩
    exact anc_iff_reaches.mpr ⟨_,vy,q.head (mem_sdiff.mpr ⟨e,nk⟩)⟩
  exact iff_of_false (no _ hi ni) (no _ hj nj)

theorem extend_sep (ba : b ∉ A) (ya : y ∉ A) (la : L ⊆ A)
    (p : DSep G {b} (A \ L) L) (d : DSep G {b} {y} L) : DSep G {b} {y} A := by
  have sep : DSep G {b} ({y} ∪ (A \ L)) L := by
    apply disjoint_active (disjoint_union_left.mpr
      ⟨disjoint_singleton_left.mpr (mt (@la y) ya),sdiff_disjoint⟩)
    intro j h u
    obtain ⟨v,hv,q⟩ := active_single (disjoint_union_left.mpr
      ⟨disjoint_singleton_left.mpr (mt (@la y) ya),sdiff_disjoint⟩) u
    rcases mem_union.mp hv with ve|ve
    · have vy : v = y := mem_singleton.mp ve
      subst v
      exact active_disjoint (disjoint_singleton_left.mpr (mt (@la b) ba))
        (disjoint_singleton_left.mpr (mt (@la y) ya)) d h q
    apply active_disjoint (disjoint_singleton_left.mpr (mt (@la b) ba)) sdiff_disjoint p h
    intro P base step
    apply q P (by simpa using base _ ve)
    exact fun c hc => step _ (anc_sub hc (union_subset_union (singleton_subset_iff.mpr ve) Subset.rfl))
  have es := SetTools.sepMove sep (mem_union_left _ (mem_singleton_self y))
  rw [singleton_union,erase_insert (by simp [ya]),sdiff_union_of_subset la] at es
  exact es

end

section
variable {n : ℕ} {G K : Graph (Fin n)} {t y b u : Fin n}
    {A B X Y Z J L : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

theorem active_isolate (ta : t ∉ A) (tb : t ∉ B)
    (h : Active (under G {t}) B A u) : Active (SetTools.isolate G t) B A u := by
  intro P base step
  apply h P base
  intro c hc i hi ni j hj nj
  have ac : c ∈ ancestors (SetTools.isolate G t) (B ∪ A) ∧ c ≠ t := by
    apply back_prop (under G {t}) (B ∪ A)
      (fun k => k ∈ ancestors (SetTools.isolate G t) (B ∪ A) ∧ k ≠ t) _ _ c hc
    · exact fun k hk => ⟨ancSelf _ _ hk,ne_of_mem_of_not_mem hk (by simp [ta,tb])⟩
    intro k hk m em
    exact ⟨paClosed _ _ hk.1 (by simpa [SetTools.isolate,hk.2,under] using em),
      fun eq => (mem_sdiff.mp em).2 (mem_singleton.mpr eq)⟩
  have eq : under G {t} c = SetTools.isolate G t c := by simp [under,SetTools.isolate,ac.2]
  rw [eq] at hi hj
  exact step c ac.1 i hi ni j hj nj

end

namespace Relay
noncomputable section

def extra {n : ℕ} (G : Graph (Fin n)) (t b : Fin n) : Graph (Fin n) :=
  fun i => if i = b then insert t (G i) else G i

section
variable {U V : Type} [Fintype U] [DecidableEq U] [Fintype V]

def send (d : ℝ) (w m : U) : ℝ :=
  ((if m = w then 1 else 0) + d/(Fintype.card U : ℝ)) / (1+d)

def meanRow (p : U → V → ℝ) (v : V) := (∑ w, p w v) / (Fintype.card U : ℝ)

def readout (p : U → V → ℝ) (d : ℝ) (m : U) (v : V) :=
  (1+d)*p m v - d*meanRow p v

theorem send_pos [Nonempty U] {d : ℝ} (hd : 0 < d) (w m : U) : 0 < send d w m := by
  have hc : (0:ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  unfold send
  split <;> positivity

theorem send_sum [Nonempty U] {d : ℝ} (hd : 0 < d) (w : U) : ∑ m, send d w m = 1 := by
  have h : (Fintype.card U : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simp [send,← sum_div,sum_add_distrib,mul_div_cancel₀ _ h,div_self (by linarith : 1+d ≠ 0)]

theorem readout_sum [Nonempty U] (p : U → V → ℝ)
    (norm : ∀ w, ∑ v, p w v = 1) (d : ℝ) (m : U) :
    ∑ v, readout p d m v = 1 := by
  have h : (Fintype.card U : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simp only [readout,sum_sub_distrib,← mul_sum,norm,meanRow,← sum_div]
  rw [sum_comm]
  simp [norm,h]

theorem readout_pos [Nonempty U] (p : U → V → ℝ) (norm : ∀ w, ∑ v, p w v = 1)
    {d : ℝ} (hd : 0 < d) (small : ∀ w v, d < p w v) (m : U) (v : V) :
    0 < readout p d m v := by
  have h : (0:ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have one (w) : p w v ≤ 1 :=
    (single_le_sum (f := p w) (fun a _ => (hd.trans (small _ _)).le) (mem_univ v)).trans_eq (norm w)
  have avg : meanRow p v ≤ 1 := by
    apply (div_le_iff₀ h).mpr
    simpa using sum_le_sum (s := univ) (f := fun w => p w v) (g := fun _ => (1:ℝ)) (fun i _ => one i)
  unfold readout
  linarith [mul_le_mul_of_nonneg_left avg hd.le,small m v,mul_pos hd (hd.trans (small m v))]

theorem deliver [Nonempty U] (p : U → V → ℝ) {d : ℝ} (hd : 0 < d) (w : U) (v : V) :
    ∑ m, send d w m * readout p d m v = p w v := by
  have h : (Fintype.card U : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hm : (∑ m, readout p d m v) = ∑ m, p m v := by
    simp only [readout,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,meanRow]
    rw [mul_div_cancel₀ _ h]
    ring
  simp only [send,div_mul_eq_mul_div,← sum_div,add_mul,sum_add_distrib,ite_mul,one_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true,← mul_sum,hm]
  rw [div_eq_iff (by linarith : 1+d ≠ 0),readout,meanRow]
  ring
end
end
end Relay

namespace Relay
noncomputable section
variable {n : ℕ} {c : Fin n → ℕ} {t j b : Fin n}

abbrev Vec (c : Fin n → ℕ) := ∀ i, Fin (c i)

abbrev Slot (j : Fin n) (v : Fin (c t)) (i : Fin n) :=
  {p : Fin (c i) × Fin (c t) // i ≠ j → p.2 = v}

def width (j : Fin n) (v : Fin (c t)) (i : Fin n) :=
  Fintype.card (Slot (c := c) (t := t) j v i)

variable (j : Fin n) (x : Vec c) (t : Fin n)
abbrev sizes (x : Vec c) (t j : Fin n) := width (c := c) (t := t) j (x t)
def code (i : Fin n) : Slot (c := c) (t := t) j (x t) i ≃ Fin (sizes x t j i) := Fintype.equivFin _

def wrap (z : Vec c) (m : Fin (c t)) : Vec (sizes x t j) := fun i =>
  code j x t i ⟨(z i,if i = j then m else x t),fun e => ite_eq_right e⟩

def old (w : Vec (sizes x t j)) : Vec c := fun i => ((code j x t i).symm (w i)).1.1
def msg (w : Vec (sizes x t j)) : Fin (c t) := ((code j x t j).symm (w j)).1.2

theorem old_wrap (z : Vec c) (m : Fin (c t)) : old j x t (wrap j x t z m) = z := by
  funext i; simp [old,wrap]

theorem msg_wrap (z : Vec c) (m : Fin (c t)) : msg j x t (wrap j x t z m) = m := by
  simp [msg,wrap]

theorem wrap_old (w : Vec (sizes x t j)) :
    wrap j x t (old j x t w) (msg j x t w) = w := by
  funext i
  apply (code j x t i).symm.injective
  apply Subtype.ext
  rw [wrap,Equiv.symm_apply_apply]
  apply Prod.ext
  · rfl
  by_cases h : i = j
  · subst i; simp [msg]
  exact (ite_eq_right h).trans (((code j x t i).symm (w i)).2 h).symm

def combine : Vec c × Fin (c t) ≃ Vec (sizes x t j) :=
  ⟨fun p => wrap j x t p.1 p.2,fun w => (old j x t w,msg j x t w),
    fun p => by simp [old_wrap,msg_wrap],wrap_old j x t⟩

theorem wrap_eq (i : Fin n) (z w : Vec c) (m a : Fin (c t)) :
    wrap j x t z m i = wrap j x t w a i ↔ z i = w i ∧ (i = j → m = a) := by
  by_cases e : i = j <;> simp [wrap,Subtype.mk.injEq,e]

def here : Fin (c j) × Fin (c t) ≃ Fin (sizes x t j j) :=
  Equiv.trans
    (show Fin (c j) × Fin (c t) ≃ Slot (c := c) (t := t) j (x t) j from
    ⟨fun p => ⟨p,fun e => (e rfl).elim⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩)
    (code j x t j)

def elsewhere (i : Fin n) (h : i ≠ j) : Fin (c i) ≃ Fin (sizes x t j i) :=
  Equiv.trans
    (show Fin (c i) ≃ Slot (c := c) (t := t) j (x t) i from
    ⟨fun p => ⟨(p,x t),fun _ => rfl⟩,fun p => p.1.1,fun _ => rfl,
      fun p => Subtype.ext (Prod.ext rfl (p.2 h).symm)⟩)
    (code j x t i)
end
end Relay

namespace Relay
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t j b : Fin n} {c : Fin n → ℕ}
    (M : Model (extra G t b) (fun i => Fin (c i))) (x : Vec c)

def rows (i : Fin n) (z : Vec c) (m : Fin (c t)) := M.cpt i (Function.update z t m)

def stepC (j : Fin n) (d : ℝ) (i : Fin n) (w : Vec (sizes x t j)) (u : Fin (sizes x t j i)) : ℝ :=
  let p := ((code j x t i).symm u).1
  let z := old j x t w
  if i = b then readout (rows M i z) d (msg j x t w) p.1
  else if i = j then M.cpt i z p.1 * send d (z t) p.2
  else M.cpt i z p.1

include x in
theorem has_bound : ∃ d : ℝ, 0 < d ∧ ∀ i z v, d < M.cpt i z v := by
  let u : Fin n × Vec c × Vec c → ℝ := fun p => M.cpt p.1 p.2.1 (p.2.2 p.1)
  obtain ⟨p,_,h⟩ := univ.exists_min_image u ⟨(t,x,x),mem_univ _⟩
  have hp : 0 < u p := M.pos _ _ _
  refine ⟨u p / 2,by positivity,fun i z v => (half_lt_self hp).trans_le ?_⟩
  simpa [u] using h (i,z,Function.update x i v) (mem_univ _)

def net (tj : t ∈ G j) (jb : j ∈ G b) (ne : j ≠ b)
    (d : ℝ) (hd : 0 < d) (sm : ∀ i z v, d < M.cpt i z v) :
    Model G (fun i => Fin (sizes x t j i)) where
  cpt := stepC M x j d
  local_ i w r h := by
    have e (k) (hk : k ∈ G i) : old j x t w k = old j x t r k := by simp only [old,h k hk]
    funext u
    by_cases ib : i = b
    · subst i
      have rw' : rows M b (old j x t w) = rows M b (old j x t r) := by
        funext m
        apply M.local_
        intro k hk
        simp [extra] at hk
        by_cases kt : k = t
        · subst k; simp
        simpa [Function.update_of_ne kt] using e k (hk.resolve_left kt)
      simp only [stepC,ite_true,rw',msg,h _ jb]
    have eq := M.local_ i (old j x t w) (old j x t r) fun k hk => e k (by simpa [extra,ib] using hk)
    by_cases ij : i = j
    · subst i
      simp only [stepC,eq,ne,ite_false,ite_true,e _ tj]
    simp [stepC,eq,ib,ij]
  pos i w u := by
    let _ : Nonempty (Fin (c t)) := ⟨x t⟩
    unfold stepC
    dsimp only
    split
    · exact readout_pos _ (fun m => M.norm _ _) hd (fun _ _ => sm _ _ _) _ _
    split
    · exact mul_pos (M.pos _ _ _) (send_pos hd _ _)
    exact M.pos _ _ _
  norm i w := by
    let _ : Nonempty (Fin (c t)) := ⟨x t⟩
    by_cases ij : i = j
    · subst i
      rw [← Equiv.sum_comp (here j x t),Fintype.sum_prod_type]
      have eq (p : Fin (c j) × Fin (c t)) :
          (code j x t j).symm (here j x t p) = ⟨p,fun h => (h rfl).elim⟩ :=
        (code j x t j).symm_apply_apply _
      simp only [stepC,eq,ne,ite_false,ite_true,← mul_sum,send_sum hd,mul_one,M.norm]
    rw [← Equiv.sum_comp (elsewhere j x t i ij)]
    have eq (u : Fin (c i)) : (code j x t i).symm (elsewhere j x t i ij u) =
        ⟨(u,x t),fun _ => rfl⟩ := (code j x t i).symm_apply_apply _
    by_cases ib : i = b
    · simp only [stepC,eq,ib,ite_true]
      exact readout_sum _ (fun _ => M.norm _ _) _ _
    simp only [stepC,eq,ib,ij,ite_false,M.norm]

end
end Relay

namespace Relay
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t j b : Fin n} {c : Fin n → ℕ}
    (M : Model (extra G t b) (fun i => Fin (c i))) (x : Vec c)
    (tj : t ∈ G j) (jb : j ∈ G b) (ne : j ≠ b)
    (d : ℝ) (hd : 0 < d) (sm : ∀ i z v, d < M.cpt i z v)

theorem project (S : Finset (Fin n)) (js : j ∈ S) (bs : b ∈ S) (z : Vec c) :
    ∑ m, (∏ i ∈ S, (net M x tj jb ne d hd sm).cpt i (wrap j x t z m) (wrap j x t z m i)) =
      ∏ i ∈ S, M.cpt i z (z i) := by
  let _ : Nonempty (Fin (c t)) := ⟨x t⟩
  let N := net M x tj jb ne d hd sm
  let f (m : Fin (c t)) (i : Fin n) := N.cpt i (wrap j x t z m) (wrap j x t z m i)
  let g (i : Fin n) := M.cpt i z (z i)
  have rule (m) (i) : f m i =
      if i = b then readout (rows M i z) d m (z i)
      else if i = j then g i * send d (z t) m else g i := by
    change stepC M x j d i (wrap j x t z m) (wrap j x t z m i) = _
    rw [stepC,old_wrap,msg_wrap]
    by_cases h : i = j
    · subst i
      simp [wrap,g]
    simp [wrap,g,h]
  let R := (S.erase b).erase j
  have je := mem_erase.mpr (And.intro ne js)
  have prod (m) : (∏ i ∈ S, f m i) =
      send d (z t) m * readout (rows M b z) d m (z b) * (g j * ∏ i ∈ R, g i) := by
    have a : (∏ i ∈ R, f m i) = ∏ i ∈ R, g i := by
      apply prod_congr rfl
      intro i h
      simp [rule,ne_of_mem_erase h,ne_of_mem_erase (mem_of_mem_erase h)]
    rw [← mul_prod_erase S (f m) bs,← mul_prod_erase _ (f m) je,a,rule m b,rule m j]
    simp only [ne,ite_false,ite_true]
    ring
  change ∑ m, (∏ i ∈ S, f m i) = ∏ i ∈ S, g i
  simp only [prod,← sum_mul,deliver _ hd]
  rw [← mul_prod_erase S g bs,← mul_prod_erase _ g je,rows,Function.update_eq_self]

theorem project_joint (z : Vec c) :
    ∑ m, (net M x tj jb ne d hd sm).joint (wrap j x t z m) = M.joint z :=
  project _ _ _ _ _ _ _ _ _ (mem_univ _) (mem_univ _) z

end
end Relay

namespace Relay
noncomputable section
variable {n : ℕ} {j t y : Fin n} {c : Fin n → ℕ}
    (j : Fin n) (x : Vec c) (t : Fin n)
    {A : Finset (Fin n)}

theorem off_wrap (ja : j ∉ A) (z : Vec c) (m : Fin (c t))
    (f : Vec (sizes x t j) → ℝ) :
    ∑ w ∈ off A (wrap j x t z m), f w = ∑ w ∈ off A z, f (wrap j x t w m) := by
  rw [off,off,sum_filter,sum_filter,← (combine j x t).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  have eq (a : Fin (c t)) :
      (∀ i ∉ A, (combine j x t (w,a)) i = wrap j x t z m i) ↔
        a = m ∧ (∀ i ∉ A, w i = z i) := by
    change (∀ i ∉ A, wrap j x t w a i = wrap j x t z m i) ↔ _
    simp only [wrap_eq]
    exact ⟨fun h => ⟨(h _ ja).2 rfl,fun i hi => (h _ hi).1⟩,
      fun h i hi => ⟨h.2 _ hi,fun _ => h.1⟩⟩
  simp only [eq,ite_and,sum_ite_eq',mem_univ,ite_true]
  split_ifs <;> rfl

theorem margin_plain (ja : j ∉ A) (z : Vec c) (m : Fin (c t))
    (f : Vec (sizes x t j) → ℝ) (g : Vec c → ℝ)
    (e : ∀ w, ∑ a, f (wrap j x t w a) = g w) :
    marg f A (wrap j x t z m) = marg g A z := by
  rw [marg,marg,sum_filter,sum_filter,← (combine j x t).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  have eq (a : Fin (c t)) :
      (∀ i ∈ A, (combine j x t (w,a)) i = wrap j x t z m i) ↔
        (∀ i ∈ A, w i = z i) := by
    change (∀ i ∈ A, wrap j x t w a i = wrap j x t z m i) ↔ _
    simp only [wrap_eq]
    exact ⟨fun h i hi => (h _ hi).1,fun h i hi =>
      ⟨h _ hi,fun e => (ne_of_mem_of_not_mem hi ja e).elim⟩⟩
  simp only [eq]
  split
  next h => exact e w
  next _ => simp

def tags (y : Fin n) : Finset (Fin (c t)) := if j = y then univ else {x t}

theorem margin_collect (ja : j ∉ A) (z : Vec c) (y : Fin n)
    (f : Vec (sizes x t j) → ℝ) (g : Vec c → ℝ)
    (e : ∀ w, ∑ a, f (wrap j x t w a) = g w) :
    ∑ m ∈ tags j x t y, marg f (insert y A) (wrap j x t z m) = marg g (insert y A) z := by
  by_cases h : j = y
  · subst y
    rw [tags,ite_eq_left rfl]
    simp only [marg,sum_filter]
    rw [sum_comm,← (combine j x t).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun w _ => ?_
    have eq (a m : Fin (c t)) :
        (∀ i ∈ insert j A, (combine j x t (w,a)) i = wrap j x t z m i) ↔
          m = a ∧ (∀ i ∈ insert j A, w i = z i) := by
      change (∀ i ∈ insert j A, wrap j x t w a i = wrap j x t z m i) ↔ _
      simp only [wrap_eq]
      exact ⟨fun h => ⟨((h _ (mem_insert_self _ _)).2 rfl).symm,fun i hi => (h _ hi).1⟩,
        fun h i hi => ⟨h.2 _ hi,fun _ => h.1.symm⟩⟩
    simp only [eq,ite_and,sum_ite_eq',mem_univ,ite_true]
    split
    next h => exact e w
    next _ => simp
  rw [tags,ite_eq_right h,sum_singleton]
  exact margin_plain j x t (by simp [h,ja]) z _ f g e
end
end Relay

namespace Relay
noncomputable section
variable {n : ℕ} {G K : Graph (Fin n)} {b t j y : Fin n} {c : Fin n → ℕ}
    {A B S : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
    (x : Vec c) (M : Model K (fun i => Fin (c i)))
    (N : Model G (fun i => Fin (sizes x t j i)))
    (joint : ∀ w, ∑ a, N.joint (wrap j x t w a) = M.joint w)
include joint

theorem plainP (ja : j ∉ A) (js : j ∉ S) (z : Vec c) (m : Fin (c t)) :
    P N A S (wrap j x t z m) = P M A S z := by
  rw [P,P,cond,cond,margin_plain j x t (by simp [ja,js]) z _ _ _ joint,
    margin_plain j x t js z _ _ _ joint]

end
end Relay

namespace Relay
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t j b : Fin n} {c : Fin n → ℕ}
    (M : Model (extra G t b) (fun i => Fin (c i))) (x : Vec c)
    (tj : t ∈ G j) (jb : j ∈ G b) (ne : j ≠ b)
    (d : ℝ) (hd : 0 < d) (sm : ∀ i z v, d < M.cpt i z v)

theorem project_out (S : Finset (Fin n)) (js : j ∈ S) (bs : b ∉ S) (z : Vec c) :
    ∑ m, (∏ i ∈ S, (net M x tj jb ne d hd sm).cpt i (wrap j x t z m) (wrap j x t z m i)) =
      ∏ i ∈ S, M.cpt i z (z i) := by
  let _ : Nonempty (Fin (c t)) := ⟨x t⟩
  let N := net M x tj jb ne d hd sm
  let f (m : Fin (c t)) (i : Fin n) := N.cpt i (wrap j x t z m) (wrap j x t z m i)
  let g (i : Fin n) := M.cpt i z (z i)
  have rule (m) (i) : f m i =
      if i = b then readout (rows M i z) d m (z i)
      else if i = j then g i * send d (z t) m else g i := by
    change stepC M x j d i (wrap j x t z m) (wrap j x t z m i) = _
    rw [stepC,old_wrap,msg_wrap]
    by_cases h : i = j
    · subst i
      simp [wrap,g]
    simp [wrap,g,h]

  have prod (m) : (∏ i ∈ S, f m i) = send d (z t) m * (∏ i ∈ S,g i) := by
    have a : (∏ i ∈ S.erase j, f m i) = ∏ i ∈ S.erase j, g i := by
      apply prod_congr rfl
      intro i h
      simp [rule,ne_of_mem_erase h,ne_of_mem_of_not_mem (mem_of_mem_erase h) bs]
    rw [← mul_prod_erase S (f m) js,← mul_prod_erase S g js,a,rule m j]
    simp only [ne,ite_false,ite_true]
    ring
  change ∑ m, (∏ i ∈ S, f m i) = ∏ i ∈ S, g i
  rw [sum_congr rfl (fun m _ => prod m),← sum_mul,send_sum hd,one_mul]

theorem project_any {T : Fin n} (jt : j ≠ T) (a : Fin (c t)) (z : Vec c) :
    ∑ m, (net M x tj jb ne d hd sm).doJoint {T} (wrap j x t x a) (wrap j x t z m) =
      M.doJoint {T} x z := by
  by_cases h : z T = x T
  · simp only [Model.doJoint,mem_singleton,forall_eq,wrap_eq,h,Ne.symm jt,
      false_implies,and_self,ite_true]
    by_cases bt : b = T
    · exact project_out M x tj jb ne d hd sm _ (by simp [jt]) (by simp [bt]) z
    exact project M x tj jb ne d hd sm _ (by simp [jt]) (by simp [bt]) z
  simp [Model.doJoint,wrap_eq,h]

end
end Relay
namespace Relay
noncomputable section
variable {n : ℕ} {G K : Graph (Fin n)} {b t j y : Fin n} {c : Fin n → ℕ}
    {A B S : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
    (x : Vec c) (M : Model K (fun i => Fin (c i)))
    (N : Model G (fun i => Fin (sizes x t j i)))
    (joint : ∀ w, ∑ a, N.joint (wrap j x t w a) = M.joint w)
include joint

theorem shape_any {T : Fin n} (ja : j ∉ A) (jb : j ∉ B) (jt : j ≠ T) (y : Fin n) :
    ∑ m ∈ tags j x t y, shape N {T} {y} A B (wrap j x t x m) = shape M {T} {y} A B x := by
  have j1 : j ∉ ({T} : Finset _) := by simp [jt]
  have j0 := notMem_empty j
  have pt := plainP x M N joint j1 jb
  have pb := plainP x M N joint jb ja
  have pa := plainP x M N joint ja j0
  have den (z m) :
      av N B A (P N {T} B) (wrap j x t z m) = av M B A (P M {T} B) z := by
    simp only [av,total,off_wrap j x t jb,Pi.mul_apply,pt,pb]
  have py (z) : (∑ m ∈ tags j x t y, P N {y} ({T} ∪ (A ∪ B)) (wrap j x t z m)) =
      P M {y} ({T} ∪ (A ∪ B)) z := by
    have free : j ∉ {T} ∪ (A ∪ B) := by simp [jt,ja,jb]
    simp only [P,cond,singleton_union y,margin_plain j x t free z _ _ _ joint,← sum_div,
      margin_collect j x t free z y _ _ joint]
  have na (z) : (∑ m ∈ tags j x t y, num N {T} {y} A B (wrap j x t z m)) =
      num M {T} {y} A B z := by
    simp only [num,av,total,off_wrap j x t jb,Pi.mul_apply,pt,pb]
    rw [sum_comm]
    simp only [← mul_sum,py]
  simp only [shape,av,total,off_wrap j x t ja,Pi.mul_apply,pa]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [ratio,Pi.div_apply,den,← mul_sum,← sum_div,na]

omit joint in
theorem shortcut_any {T : Fin n} (hr : Binding R T y) (hv : SetFormula.ValidAll G (F.bindSets R) T y)
    (tj : t ∈ G j) (jb : j ∈ G b) (ne : j ≠ b)
    (jt : j ≠ T) (ja : j ∉ R 2) (jB : j ∉ R 3) :
    SetFormula.ValidAll (extra G t b) (F.bindSets R) T y := by
  intro card M x
  obtain ⟨d,hd,sm⟩ := has_bound M x
  let N := net M x tj jb ne d hd sm
  have test (m) := hv (sizes x t j) N (wrap j x t x m)
  have d0 : ∀ m, N.doJoint {T} (wrap j x t x m) = N.doJoint {T} (wrap j x t x (x t)) := by
    intro m
    apply Model.doJoint_congr
    intro i hi
    rw [mem_singleton.mp hi,wrap_eq]
    exact ⟨rfl,fun e => (jt e.symm).elim⟩
  rw [eval_shape hr,hr.treatment,hr.outcome,
    ← shape_any x M N (project_joint M x tj jb ne d hd sm) ja jB jt y,Model.effect]
  refine Eq.trans ?_ (margin_collect j x t (notMem_empty _) x y _
    (M.doJoint {T} x) (project_any M x tj jb ne d hd sm jt (x t)))
  apply sum_congr rfl
  intro m _
  have h := test m
  rw [eval_shape hr,hr.treatment,hr.outcome,Model.effect,d0] at h
  exact h
end
end Relay

namespace Relay
variable {n : ℕ} {G : Graph (Fin n)} {t y b u : Fin n}
    {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

theorem sub_extra (G : Graph (Fin n)) (t b : Fin n) : G.Sub (extra G t b) := by
  intro i
  by_cases h : i = b <;> simp [extra,h]

theorem extra_path (p : Reaches G t b) {i j : Fin n}
    (q : Reaches (extra G t b) i j) : Reaches G i j := by
  induction q with
  | refl => exact .refl
  | @tail u v q e ih =>
    by_cases d : v = b
    · subst v
      simp only [extra,ite_true,mem_insert] at e
      rcases e with rfl|e
      · exact ih.trans p
      exact ih.tail e
    exact ih.tail (by simpa [extra,d] using e)

theorem ac_extra (hg : Acyclic G) (p : Reaches G t b) (bt : b ≠ t) :
    Acyclic (extra G t b) := by
  obtain ⟨r,h⟩ := hg
  obtain ⟨k,q,e⟩ := parent_on_path p bt
  refine ⟨r,fun i j a => ?_⟩
  by_cases d : i = b
  · subst i
    simp only [extra,ite_true,mem_insert] at a
    rcases a with rfl|a
    · exact (rank_le_reaches h q).trans_lt (h _ _ e)
    exact h _ _ a
  exact h _ _ (by simpa [extra,d] using a)

end Relay

section
variable {n : ℕ} {G K : Graph (Fin n)} {t y b u : Fin n}
    {V A B S : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

/-- Every two arrows through a vertex outside V can be shortened. -/
def Short (G : Graph (Fin n)) (V : Finset (Fin n)) :=
  ∀ j, j ∉ V → ∀ k, j ∈ G k → G j ⊆ G k

def rootsOnly (G : Graph (Fin n)) (V : Finset (Fin n)) : Graph (Fin n) :=
  fun i => if i ∈ V then G i else ∅

def Reflects (G K : Graph (Fin n)) (V : Finset (Fin n)) :=
  ∀ {X Y Z : Finset (Fin n)}, X ⊆ V → Y ⊆ V → Z ⊆ V → DSep K X Y Z → DSep G X Y Z

theorem reflects_super (s : G.Sub K) (V : Finset (Fin n)) : Reflects G K V := by
  intro X Y Z _ _ _ d
  have a : ancestors G (X ∪ Y ∪ Z) ⊆ ancestors K (X ∪ Y ∪ Z) := by
    intro i h
    obtain ⟨v,hv,r⟩ := anc_iff_reaches.mp h
    exact anc_iff_reaches.mpr ⟨_,hv,reaches_sub s r⟩
  apply SetTools.transferSep d
  rintro i j _ _ ⟨h,k,p|p|⟨c,z,p,q⟩⟩
  · exact ⟨a h,a k,.inl (s _ p)⟩
  · exact ⟨a h,a k,.inr (.inl (s _ p))⟩
  exact ⟨a h,a k,.inr (.inr ⟨_,a z,s _ p,s _ q⟩)⟩

theorem roots_sub (G : Graph (Fin n)) (V : Finset (Fin n)) : (rootsOnly G V).Sub G := by
  intro i; by_cases h : i ∈ V <;> simp [rootsOnly,h]

theorem roots_reflect (short : Short G V) : Reflects G (rootsOnly G V) V := by
  intro X Y Z xv yv zv d
  let K := rootsOnly G V
  let U := X ∪ Y ∪ Z
  have uv : U ⊆ V := union_subset (union_subset xv yv) zv
  have anc : ∀ i ∈ ancestors G U, i ∈ ancestors K U ∧
      (i ∉ V → ∃ k ∈ ancestors K U, k ∈ V ∧ i ∈ K k) := by
    apply back_prop
    · exact fun i h => ⟨ancSelf _ _ h,fun e => (e (uv h)).elim⟩
    intro i hi j ji
    have w : ∃ k ∈ ancestors K U, k ∈ V ∧ j ∈ K k := by
      by_cases v : i ∈ V
      · exact ⟨_,hi.1,v,by simpa [K,rootsOnly,v] using ji⟩
      obtain ⟨k,hk,kv,ik⟩ := hi.2 v
      have jk := short i v k (roots_sub _ _ k ik) ji
      exact ⟨_,hk,kv,by simpa [K,rootsOnly,kv] using jk⟩
    obtain ⟨k,hk,kv,e⟩ := w
    exact ⟨paClosed _ _ hk e,fun _ => ⟨_,hk,kv,e⟩⟩
  have family (i) (h : i ∈ ancestors G U) (v : i ∉ V) :
      ∃ k ∈ ancestors K U, insert i (G i) ⊆ K k := by
    obtain ⟨k,hk,kv,e⟩ := (anc i h).2 v
    refine ⟨_,hk,insert_subset e ?_⟩
    have q := short i v k (roots_sub _ _ k e)
    simpa [K,rootsOnly,kv] using q
  apply SetTools.transferSep d
  rintro i j _ _ ⟨h,k,p⟩
  refine ⟨(anc i h).1,(anc j k).1,?_⟩
  rcases p with p|p|⟨c,hc,p,q⟩
  · by_cases v : i ∈ V
    · exact .inl (by simpa [rootsOnly,v] using p)
    obtain ⟨l,hl,e⟩ := family i h v
    exact .inr (.inr ⟨_,hl,e (mem_insert_self _ _),e (mem_insert_of_mem p)⟩)
  · by_cases v : j ∈ V
    · exact .inr (.inl (by simpa [rootsOnly,v] using p))
    obtain ⟨l,hl,e⟩ := family j k v
    exact .inr (.inr ⟨_,hl,e (mem_insert_of_mem p),e (mem_insert_self _ _)⟩)
  by_cases v : c ∈ V
  · exact .inr (.inr ⟨_,(anc _ hc).1,by simpa [K,rootsOnly,v] using p,by simpa [K,rootsOnly,v] using q⟩)
  obtain ⟨l,hl,e⟩ := family c hc v
  exact .inr (.inr ⟨_,hl,e (mem_insert_of_mem p),e (mem_insert_of_mem q)⟩)
end

section
variable {n : ℕ} {G K : Graph (Fin n)} {t y b u : Fin n}
    {V A B S : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

def boundNodes (R : Fin 4 → Finset (Fin n)) (t y : Fin n) :=
  insert y (insert t (R 2 ∪ R 3))

theorem reflected_drop (hr : Binding R t y)
    (s : Reflects G K (boundNodes R t y)) (red : Reduced G R) : Reduced K R := by
  let V := boundNodes R t y
  have role (i : Fin 4) : R i ⊆ V := by
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h with rfl|rfl|rfl|rfl
    · simp [V,boundNodes,hr.treatment]
    · simp [V,boundNodes,hr.outcome]
    · exact subset_union_left.trans ((subset_insert _ _).trans (subset_insert _ _))
    exact subset_union_right.trans ((subset_insert _ _).trans (subset_insert _ _))
  intro i v hv d
  apply red i v hv
  have inside (l : List (Fin 5)) : roleUnion (isolateRole R i v) l ⊆ V := by
    intro k hk
    obtain ⟨j,_,e⟩ := mem_biUnion.mp hk
    by_cases h : j = Fin.last 4
    · subst j; rw [isolateRole,Fin.snoc_last] at e
      exact role _ (mem_singleton.mp e ▸ hv : k ∈ R i.succ.succ)
    obtain ⟨a,rfl⟩ := Fin.eq_castSucc_of_ne_last h
    rw [isolateRole,Fin.snoc_castSucc] at e
    apply role a
    unfold remove at e
    by_cases ha : a = i.succ.succ
    · subst a
      rw [Function.update_self] at e
      exact (mem_sdiff.mp e).1
    rwa [Function.update_of_ne ha] at e
  have tr {l m r : List (Fin 5)} := @s (roleUnion (isolateRole R i v) l)
    (roleUnion (isolateRole R i v) m) (roleUnion (isolateRole R i v) r) (inside l) (inside m) (inside r)
  have e : i = 0 ∨ i = 1 := by omega
  rcases e with rfl|rfl <;>
    simp only [D,Matrix.cons_val_one,Matrix.cons_val_zero,Crit.HoldsSets,Mut.graphSets,
      show ∀ Q : Fin 5 → Finset (Fin n), roleUnion Q [] = ∅ by simp [roleUnion],
      bar_empty,under_empty] at d ⊢
  · exact ⟨tr d.1,tr d.2⟩
  rcases d with ⟨h,q⟩|⟨h,q⟩
  · exact .inl ⟨tr h,q.imp tr tr⟩
  exact .inr ⟨tr h,tr q⟩

theorem reflected_residual (hg : Acyclic K) (hr : Binding R t y)
    (hv : SetFormula.ValidAll K (F.bindSets R) t y) (r : Residual G R t y)
    (s : Reflects G K (boundNodes R t y)) : Residual K R t y := by
  have red := reflected_drop hr s r.reduced
  let V := boundNodes R t y
  have ts : ({t} : Finset _) ⊆ V := by simp [V,boundNodes]
  have ys : ({y} : Finset _) ⊆ V := by simp [V,boundNodes]
  have a : R 2 ⊆ V := subset_union_left.trans ((subset_insert _ _).trans (subset_insert _ _))
  have b : R 3 ⊆ V := subset_union_right.trans ((subset_insert _ _).trans (subset_insert _ _))
  apply reduced_residual hg hr hv red
  apply no_branches hr red (fun h => r.noWhole (s ts a b h)) _ (fun h =>
    r.relevant (s ys b (insert_subset (singleton_subset_iff.mp ts) a) h))
  rintro ⟨J,j,p,q,z⟩
  have sub := j.trans b
  have u : R 3 \ J ⊆ V := sdiff_subset.trans b
  exact r.noPart ⟨J,j,s u sub a p,s ts u sub q,
    s ys sub (insert_subset (singleton_subset_iff.mp ts) (union_subset a u)) z⟩
end

section
variable {n : ℕ} {G K : Graph (Fin n)} {t y b u : Fin n}
    {V A B S : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

/-- A maximal extension of a valid graph is closed under shortening
paths through unbound variables and through the outcome. -/
theorem maximal_extension (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    ∃ K, G.Sub K ∧ Acyclic K ∧ SetFormula.ValidAll K (F.bindSets R) t y ∧
      Short K (insert t (R 2 ∪ R 3)) := by
  classical
  let good := fun K => G.Sub K ∧ Acyclic K ∧ SetFormula.ValidAll K (F.bindSets R) t y
  let D := univ.filter good
  have mem (K) (h : good K) : K ∈ D := mem_filter.mpr ⟨mem_univ _,h⟩
  obtain ⟨K,hk,mx⟩ := D.exists_max_image SetTools.edgeCount
    ⟨G,mem G ⟨fun _ => Subset.rfl,hg,hv⟩⟩
  obtain ⟨s,ak,v⟩ := (mem_filter.mp hk).2
  refine ⟨K,s,ak,v,?_⟩
  intro j w l e i p
  have jl : j ≠ l := fun h => mem_parent_no_reverse ak e (h ▸ .refl)
  have li : l ≠ i := fun h => mem_parent_no_reverse ak p (h ▸ Relation.ReflTransGen.single e)
  obtain ⟨jt,ja⟩ := not_or.mp (mt mem_insert.mpr w)
  have vv := Relay.shortcut_any hr v p e jl jt
    (fun a => ja (mem_union_left _ a)) (fun b => ja (mem_union_right _ b))
  have aa := Relay.ac_extra ak ((Relation.ReflTransGen.single p).tail e : Reaches K i l) li
  have sub := Relay.sub_extra K i l
  have eq : Relay.extra K i l = K := by
    by_contra no
    exact (SetTools.edgeStrict sub (Ne.symm no)).not_ge (mx _
      (mem _ ⟨fun q => (s q).trans (sub q),aa,vv⟩))
  rw [← eq]
  simp [Relay.extra]

/-- It suffices to consider DAGs in which every unbound vertex is a
root, and every child of Y has all the parents of Y as parents. -/
structure Canonical (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) (t y : Fin n) : Prop
    extends Residual G R t y where
  roots : ∀ i, i ∉ boundNodes R t y → G i = ∅
  short : Short G (insert t (R 2 ∪ R 3))

theorem to_canonical (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (r : Residual G R t y) :
    ∃ K, Acyclic K ∧ SetFormula.ValidAll K (F.bindSets R) t y ∧ Canonical K R t y := by
  obtain ⟨K,s,ak,v,short⟩ := maximal_extension hg hr hv
  let V := boundNodes R t y
  let J := rootsOnly K V
  have k := roots_sub K V
  have a : Acyclic J := SetTools.acyclic_subgraph ak k
  have w : SetFormula.ValidAll J (F.bindSets R) t y := fun card M => v card (M.lift k)
  have sh : Short K V := fun i h => short i (fun e => h (mem_insert_of_mem e))
  have tr : Reflects K J V := roots_reflect sh
  have f : Reflects G J V := fun x y z d => reflects_super s V x y z (tr x y z d)
  refine ⟨J,a,w,reflected_residual a hr w r f,fun i h => by simp [J,V,rootsOnly,h],?_⟩
  intro i hi l e
  have d : l ∈ V := by
    by_contra no
    simp [J,rootsOnly,no] at e
  have h := (k i).trans (short i hi l (k l e))
  simpa [J,rootsOnly,d] using h

theorem canonical_failure (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (fail : ¬ H n G R) :
    ∃ (Q : Fin 4 → Finset (Fin n)) (K : Graph (Fin n)), (∀ i, Q i ⊆ R i) ∧
      Binding Q t y ∧ Acyclic K ∧ SetFormula.ValidAll K (F.bindSets Q) t y ∧ Canonical K Q t y := by
  obtain ⟨Q,sub,hq,v,r⟩ := residual_of_failure hg hr hv fail
  obtain ⟨K,a,w,c⟩ := to_canonical hg hq v r
  exact ⟨Q,K,sub,hq,a,w,c⟩
end

namespace Trials
noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
/-- The same rational expression on a test set and at a specified point. -/
def Reg (S : Set ℝ) (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ p q, Poly p ∧ Poly q ∧ ∀ s, s ∈ S ∨ s = a → q s ≠ 0 ∧ f s * q s = p s
variable {S : Set ℝ} {a : ℝ} {f g : ℝ → ℝ}
theorem rp (hf : Poly f) : Reg S a f :=
  ⟨f,_,hf,const 1,by simp⟩
theorem rc (c : ℝ) : Reg S a (fun _ => c) := rp (const c)
theorem rid : Reg S a (fun x => x) := rp ⟨1,fun _ => ⟨_,dc 0 1,by intro; ring⟩⟩
theorem Reg.mul (h : Reg S a f) (k : Reg S a g) : Reg S a (fun s => f s * g s) := by
  obtain ⟨p,q,u,v,h⟩ := h
  obtain ⟨r,t,w,x,k⟩ := k
  refine ⟨_,_,u.mul w,v.mul x,fun s hs => ⟨mul_ne_zero (h s hs).1 (k s hs).1,?_⟩⟩
  rw [← (h s hs).2,← (k s hs).2]; ring
theorem Reg.add (h : Reg S a f) (k : Reg S a g) : Reg S a (fun s => f s + g s) := by
  obtain ⟨p,q,u,v,h⟩ := h
  obtain ⟨r,t,w,x,k⟩ := k
  refine ⟨_,_,(u.mul x).add (w.mul v),v.mul x,fun s hs => ⟨mul_ne_zero (h s hs).1 (k s hs).1,?_⟩⟩
  rw [← (h s hs).2,← (k s hs).2]; ring
theorem Reg.sub (h : Reg S a f) (k : Reg S a g) : Reg S a (fun s => f s - g s) := by
  simpa only [sub_eq_add_neg,neg_one_mul] using h.add ((rc (-1)).mul k)
theorem Reg.div (h : Reg S a f) (k : Reg S a g)
    (ne : ∀ s, s ∈ S ∨ s = a → g s ≠ 0) : Reg S a (fun s => f s / g s) := by
  obtain ⟨p,q,u,v,h⟩ := h
  obtain ⟨r,t,w,x,k⟩ := k
  refine ⟨_,_,u.mul x,v.mul w,fun s hs => ?_⟩
  rw [← (h s hs).2,← (k s hs).2]
  refine ⟨mul_ne_zero (h s hs).1 (mul_ne_zero (ne s hs) (k s hs).1),?_⟩
  rw [← mul_assoc (q s),mul_comm (q s),← mul_assoc,← mul_assoc,div_mul_cancel₀ _ (ne s hs)]
theorem Reg.ext (h : Reg S a f) (e : ∀ s, s ∈ S ∨ s = a → g s = f s) : Reg S a g := by
  obtain ⟨p,q,u,v,h⟩ := h
  exact ⟨p,q,u,v,fun s hs => by rw [e s hs]; exact h s hs⟩
theorem Reg.eq (h : Reg S a f) (k : Reg S a g) (inf : S.Infinite)
    (e : ∀ s ∈ S, f s = g s) : f a = g a := by
  obtain ⟨p,q,u,v,h⟩ := h.sub k
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ((h a (.inr rfl)).2.trans (u.zero inf ?_ a))).resolve_right (h a (.inr rfl)).1
  intro s hs
  simp only [← (h s (.inl hs)).2,e s hs,sub_self,zero_mul]
theorem rsum {ι : Type} (U : Finset ι) (F : ℝ → ι → ℝ)
    (h : ∀ i ∈ U, Reg S a (fun s => F s i)) : Reg S a (fun s => ∑ i ∈ U, F s i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa using (rc (S := S) (a := a) 0)
  | @insert i U hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))
theorem Reg.pow (h : Reg S a f) (k : ℕ) : Reg S a (fun s => f s ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact rc _
  | succ k ih => simp only [pow_succ]; exact ih.mul h

abbrev unitLine : Set ℝ := {s | 0 ≤ s ∧ s ≤ 1}
theorem many (h : Poly f) (ne : f a ≠ 0) : (unitLine \ {s | f s = 0}).Infinite :=
  infiniteLine.sdiff (Set.not_infinite.mp fun e => ne (h.zero e (fun _ e => e) _))

theorem moments {ι : Type} (U : Finset ι) (w d : ι → ℝ)
    (inf : S.Infinite) (z : ∀ s ∈ S, s ≠ 0) (nz : ∀ s ∈ S, ∀ i ∈ U, 1 + s * d i ≠ 0)
    (eq : ∀ s ∈ S, (∑ i ∈ U, w i / (1 + s * d i)) = 0) (k : ℕ) :
    (∑ i ∈ U, w i * d i ^ k) = 0 := by
  suffices goal : ∀ (k : ℕ) (w : ι → ℝ), (∀ s ∈ S, (∑ i ∈ U, w i / (1 + s * d i)) = 0) → (∑ i ∈ U, w i * d i ^ k) = 0 from goal k w eq
  clear k w eq
  have start (w : ι → ℝ) (eq : ∀ s ∈ S, (∑ i ∈ U, w i / (1 + s * d i)) = 0) :
      ∑ i ∈ U, w i = 0 := by
    have r : Reg S 0 (fun s => ∑ i ∈ U, w i / (1 + s * d i)) := by
      refine rsum U _ fun i hi => (rc _).div ((rc _).add (rid.mul (rc _))) ?_
      rintro s (hs|rfl)
      · exact nz s hs i hi
      simp
    simpa using r.eq (rc 0) inf eq
  intro k
  induction k with
  | zero =>
    intro w eq
    simp only [pow_zero,mul_one]
    exact start w eq
  | succ k ih =>
    intro w eq
    simp only [pow_succ',← mul_assoc]
    apply ih (w := fun i => w i * d i)
    intro s h
    by_cases ss : s = 0
    · exact False.elim (z s h ss)
    have a := start w eq
    apply (mul_eq_zero.mp (show s * (∑ i ∈ U, w i * d i / (1 + s * d i)) = 0 from ?_)).resolve_left ss
    rw [mul_sum,← sub_self (0 : ℝ)]
    refine Eq.trans ?_ (congrArg₂ (· - ·) a (eq s h))
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    field_simp [nz s h i hi]
    <;> ring
end
end Trials

/- Each coordinate stores a pair of binary values. The coordinate j in B
also stores a bit whose law reads both values at its parent l. The
other conditional tables ignore that bit. -/
namespace Trials
noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G : Graph (Fin n)} {j t y l : Fin n} {A B S : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)}
abbrev Bit := Fin 2
abbrev X (n : ℕ) := Fin n → Bit
abbrev Cell (j i : Fin n) := {p : Bit × Bit × Bit // i ≠ j → p.2.2 = 0}
def sz (j i : Fin n) := Fintype.card (Cell j i)
abbrev World (j : Fin n) := ∀ i, Fin (sz j i)
def enc (j i : Fin n) : Cell j i ≃ Fin (sz j i) := Fintype.equivFin _
def box (j : Fin n) (z w : X n) (m : Bit) : World j := fun i =>
  enc j i ⟨(z i,w i,if i = j then m else 0),fun h => ite_eq_right h⟩
def oneX (v : World j) : X n := fun i => ((enc j i).symm (v i)).1.1
def twoX (v : World j) : X n := fun i => ((enc j i).symm (v i)).1.2.1
def bitX (v : World j) := ((enc j j).symm (v j)).1.2.2
theorem one_box (z w : X n) (m : Bit) : oneX (box j z w m) = z := by funext; simp [oneX,box]
theorem two_box (z w : X n) (m : Bit) : twoX (box j z w m) = w := by funext; simp [twoX,box]
theorem box_eq (z w a b : X n) (m r : Bit) (i) :
    box j z w m i = box j a b r i ↔ z i = a i ∧ w i = b i ∧ (i = j → m = r) := by
  by_cases h : i = j <;> simp [box,h]
def allBox (j : Fin n) : X n × X n × Bit ≃ World j where
  toFun p := box j p.1 p.2.1 p.2.2
  invFun v := (oneX v,twoX v,bitX v)
  left_inv p := by simp [one_box,two_box,bitX,box]
  right_inv v := by
    funext i
    apply (enc j i).symm.injective
    simp only [box,Equiv.symm_apply_apply]
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext rfl ?_)
    by_cases h : i = j
    · subst i; simp [bitX]
    exact (ite_eq_right h).trans (((enc j i).symm (v i)).2 h).symm

structure Channel where
  ch : Bit → Bit → Bit → ℝ
  pos : ∀ i k m, 0 < ch i k m
  norm : ∀ i k, ∑ m, ch i k m = 1

variable (M N : Net G) (e : l ∈ G j) (D : Channel)

def twin : Model G (fun i => Fin (sz j i)) where
  cpt i v u :=
    let p := ((enc j i).symm u).1
    M.cpt i (oneX v) p.1 * N.cpt i (twoX v) p.2.1 *
      (if i = j then D.ch (oneX v l) (twoX v l) p.2.2 else 1)
  local_ i v r h := by
    have a (k) (hk : k ∈ G i) : oneX v k = oneX r k := by simp only [oneX,h _ hk]
    have b (k) (hk : k ∈ G i) : twoX v k = twoX r k := by simp only [twoX,h _ hk]
    funext u
    dsimp only
    rw [M.local_ i _ _ a,N.local_ i _ _ b]
    by_cases ij : i = j
    · subst i; rw [a _ e,b _ e]
    simp [ij]
  pos i v u := by
    refine mul_pos (mul_pos (M.pos ..) (N.pos ..)) ?_
    split
    · exact D.pos ..
    exact one_pos
  norm i v := by
    by_cases h : i = j
    · let E : Bit × Bit × Bit ≃ Cell j i :=
        ⟨fun p => ⟨p,fun ne => (ne h).elim⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
      rw [← (enc j i).sum_comp,← E.sum_comp,Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type,E,Equiv.coe_fn_mk,Equiv.symm_apply_apply,h,ite_true,
        ← mul_sum,D.norm,mul_one,M.norm,N.norm]
    let E : Bit × Bit ≃ Cell j i :=
      ⟨fun p => ⟨(p.1,p.2,0),fun _ => rfl⟩,fun p => (p.1.1,p.1.2.1),fun _ => rfl,
       fun p => Subtype.ext (Prod.ext rfl (Prod.ext rfl (p.2 h).symm))⟩
    rw [← (enc j i).sum_comp,← E.sum_comp,Fintype.sum_prod_type]
    simp only [E,Equiv.coe_fn_mk,Equiv.symm_apply_apply,h,ite_false,← mul_sum,mul_one,M.norm,N.norm]

theorem tprod (js : j ∈ S) (z w : X n) (m : Bit) :
    (∏ i ∈ S, (twin M N e D).cpt i (box j z w m) (box j z w m i)) =
    (∏ i ∈ S, M.cpt i z (z i)) * (∏ i ∈ S, N.cpt i w (w i)) * D.ch (z l) (w l) m := by
  simp only [twin,one_box,two_box]
  simp only [box,Equiv.symm_apply_apply,prod_mul_distrib]
  rw [prod_ite_eq' _ j]; simp [js]
end

noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G : Graph (Fin n)} {j t y l : Fin n} {A B S : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)}
def fixed (j : Fin n) (S : Finset (Fin n)) : Finset Bit :=
  if j ∈ S then univ else {0}

theorem box_sum (z w : X n) (f : World j → ℝ) :
    ∑ v ∈ off S (box j z w 0), f v =
    ∑ u ∈ off S z, ∑ r ∈ off S w, ∑ m ∈ fixed j S, f (box j u r m) := by
  simp only [off,sum_filter]
  rw [← (allBox j).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  have aux {ι : Type} [Fintype ι] (P : Prop) [Decidable P] (q : ι → ℝ) :
      (if P then ∑ r, q r else 0) = ∑ r, if P then q r else 0 := by by_cases h : P <;> simp [h]
  rw [aux]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  have eq (m : Bit) :
      (∀ i ∉ S, allBox j (u,r,m) i = box j z w 0 i) ↔
      (∀ i ∉ S, u i = z i) ∧ (∀ i ∉ S, r i = w i) ∧ (j ∉ S → m = 0) := by
    change (∀ i ∉ S, box j u r m i = box j z w 0 i) ↔ _
    simp only [box_eq]
    exact ⟨fun h => ⟨fun i hi => (h _ hi).1,fun i hi => (h _ hi).2.1,fun h' => (h _ h').2.2 rfl⟩,
      fun h i hi => ⟨h.1 _ hi,h.2.1 _ hi,fun e => h.2.2 (e ▸ hi)⟩⟩
  simp only [eq,ite_and,← aux]
  by_cases h : j ∈ S <;> simp [h,allBox,fixed]

theorem box_marg (z w : X n) (g : World j → ℝ) (m : Bit) :
    marg g S (box j z w m) =
    ∑ u ∈ agree S z, ∑ r ∈ agree S w,
    ∑ a ∈ (if j ∈ S then {m} else (univ : Finset Bit)), g (box j u r a) := by
  rw [marg,sum_filter,← (allBox j).sum_comp,Fintype.sum_prod_type]
  unfold agree
  simp only [sum_filter]
  refine sum_congr rfl fun u _ => ?_
  have aux {ι : Type} [Fintype ι] (P : Prop) [Decidable P] (q : ι → ℝ) :
      (if P then ∑ r, q r else 0) = ∑ r, if P then q r else 0 := by by_cases h : P <;> simp [h]
  rw [aux]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  have eq (a : Bit) :
      (∀ i ∈ S, allBox j (u,r,a) i = box j z w m i) ↔
      (∀ i ∈ S, u i = z i) ∧ (∀ i ∈ S, r i = w i) ∧ (j ∈ S → a = m) := by
    change (∀ i ∈ S, box j u r a i = box j z w m i) ↔ _
    simp only [box_eq]
    exact ⟨fun h => ⟨fun i hi => (h _ hi).1,fun i hi => (h _ hi).2.1,fun h' => (h _ h').2.2 rfl⟩,
      fun h i hi => ⟨h.1 _ hi,h.2.1 _ hi,fun e => h.2.2 (e ▸ hi)⟩⟩
  simp only [eq,ite_and,← aux]
  by_cases h : j ∈ S <;> simp [h,allBox]
end

noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G : Graph (Fin n)} {j t y l : Fin n} {A B S : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)}
variable {c : Fin n → ℕ} (M : Model G (fun i => Fin (c i))) (f : Fin (c y) → ℝ)

def pay (f : Fin (c y) → ℝ) (w : Relay.Vec c) := f (w y)
def rew (f : Fin (c y) → ℝ) (S : Finset (Fin n)) : Fn (fun i => Fin (c i)) :=
  fun v => marg (M.joint * pay f) S v / marg M.joint S v

theorem collectY (ys : y ∉ S) :
    total {y} (pay f * P M {y} S) = rew M f S := by
  funext z
  rw [total,show ({y} : Finset _) = insert y ∅ by rfl,sum_off_insert (notMem_empty _),off_empty,sum_singleton]
  have h (u : Fin (c y)) :
      (pay f * P M {y} S) (Function.update z y u) =
      marg (M.joint * pay f) (insert y S) (Function.update z y u) / marg M.joint S z := by
    have m : marg M.joint S (Function.update z y u) = marg M.joint S z :=
      marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ys) _ _
    rw [Pi.mul_apply,P,cond,m,singleton_union,← mul_div_assoc]
    congr 1
    rw [marg,marg,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [Pi.mul_apply,mul_comm]
    simp only [mem_filter] at hi
    simp only [pay,hi.2 y (mem_insert_self _ _)]
  rw [show insert y (∅ : Finset _) = {y} by rfl,sum_congr rfl (fun u _ => h u),← sum_div]
  exact congrArg (· / marg M.joint S z) (sum_marg_insert (M.joint * pay f) ys z)

theorem event_eq (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (x : Relay.Vec c) :
    av M (R 2) ∅ (av M (R 3) (R 2) (P M {t} (R 3) * rew M f ({t} ∪ (R 2 ∪ R 3))) /
      av M (R 3) (R 2) (P M {t} (R 3))) x =
    ∑ v ∈ off {y} x, pay f v * M.effect t y v := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ft : Free {y} (P M {t} (R 3)) := Pfree M (by simp [ty.symm,yb])
  have fb : Free {y} (P M (R 3) (R 2)) := Pfree M (by simp [ya,yb])
  have fa : Free {y} (P M (R 2) ∅) := Pfree M (by simp [ya])
  have u (S : Finset (Fin n)) (ys : y ∉ S) (g : Fn (fun i => Fin (c i))) :
      total {y} (pay f * total S g) = total S (total {y} (pay f * g)) := by
    rw [← total_mul (show Free S (pay f) from
      fun a b h => congrArg f (by simp only [off,mem_filter] at h; exact h.2 _ ys)),total_comm (by simpa using ys : Disjoint {y} S)]
  have fd : Free {y} (av M (R 3) (R 2) (P M {t} (R 3)))⁻¹ :=
    fun z w h => congrArg Inv.inv (av_free M (by simp [ya,yb]) ft z w h)
  simp only [← hv _ M,eval_shape hr,hr.treatment,hr.outcome]
  change _ = total {y} (pay f * shape M {t} {y} (R 2) (R 3)) x
  symm
  rw [← collectY M f (by simp [ty.symm,ya,yb]),shape,av,u _ ya,mul_left_comm (pay f),total_mul fa,
    ratio,div_eq_mul_inv,mul_comm _ (av M (R 3) (R 2) (P M {t} (R 3)))⁻¹,mul_left_comm (pay f),total_mul fd,
    num,av,av,u _ yb,mul_left_comm (pay f),total_mul fb,
    mul_left_comm (pay f),total_mul ft,div_eq_mul_inv,mul_comm (total (R 3) (P M (R 3) (R 2) * P M {t} (R 3)))⁻¹]
  rfl
end

noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G : Graph (Fin n)} {j t y l : Fin n} {A B S : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)}
def flag (u : Bit) : ℝ := if u = 0 then 1 else 0
def massAt (M : Net G) (l : Fin n) (S : Finset (Fin n)) (z : X n) :=
  marg (M.joint * pay (y := l) flag) S z / marg M.joint S z

theorem flag_eq (M : Net G) (l : Fin n) (S : Finset (Fin n)) (z : X n) (h : z l = 0) :
    marg (M.joint * pay (y := l) flag) S z = marg M.joint (insert l S) z := by
  simp only [marg,sum_filter,mem_insert,forall_eq_or_imp,h,Pi.mul_apply,pay,flag,ite_and]
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp_all

theorem at_zero (M : Net G) (l : Fin n) (S : Finset (Fin n)) (z : X n) (h : z l = 0) :
    massAt M l S z = P M {l} S z := by rw [massAt,flag_eq M l S z h,P,cond,singleton_union]

theorem at_range (M : Net G) (l : Fin n) (S : Finset (Fin n)) (z : X n) :
    0 ≤ massAt M l S z ∧ massAt M l S z ≤ 1 := by
  have pos := positive_margin M S z
  unfold massAt
  rw [div_le_iff₀ pos,one_mul]
  refine ⟨div_nonneg (sum_nonneg fun i _ => ?_) pos.le, sum_le_sum fun i _ => ?_⟩ <;>
    simp only [Pi.mul_apply,pay,flag] <;> split <;> simp [state_pos M i |>.le]

structure Aim where
  p : ℝ
  q : ℝ
  pp : 0 ≤ p ∧ p ≤ 1
  pq : 0 ≤ q ∧ q ≤ 1
  u : ℝ
  hu : 4 ≤ u ∧ u ≤ 5

def raw (C : Aim) (r x y : ℝ) := x - C.p + r * (y - C.q + r * C.u)
def msg (C : Aim) (r x y : ℝ) (m : Bit) :=
  let p := r*r / 128 * raw C r x y
  if m = 0 then p else 1-p

theorem msg_pos (C : Aim) {r x y : ℝ} (hr : 1 ≤ r ∧ r ≤ 2)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (m : Bit) :
    0 < msg C r x y m := by
  have a : 4 ≤ r * C.u := by simpa using mul_le_mul hr.1 C.hu.1 (by norm_num) (by linarith)
  have b : r * C.u ≤ 2 * 5 := mul_le_mul hr.2 C.hu.2 (by linarith [C.hu]) (by norm_num)
  have c : 3 ≤ r * (y-C.q+r*C.u) := by
    simpa using mul_le_mul hr.1 (show 3 ≤ y-C.q+r*C.u by linarith [C.pq]) (by norm_num) (by linarith)
  have d := mul_le_mul hr.2 (show y-C.q+r*C.u ≤ 11 by linarith [C.pq]) (by linarith [C.pq]) (by norm_num)
  have h : 0 < raw C r x y := by unfold raw; linarith [C.pp]
  have k := mul_le_mul (mul_le_mul hr.2 hr.2 (by linarith) (by norm_num)) (show raw C r x y ≤ 23 by unfold raw; linarith [C.pp]) h.le (by norm_num)
  unfold msg
  dsimp
  split
  · exact mul_pos (div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)) h
  linarith

def make (C : Aim) (r : ℝ) (hr : 1 ≤ r ∧ r ≤ 2) : Channel where
  ch i k m := msg C r (flag i) (flag k) m
  pos _ _ m := msg_pos C hr (by unfold flag; split <;> norm_num) (by unfold flag; split <;> norm_num) m
  norm i k := by simp [Bit,Fin.sum_univ_two,msg]
end

noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G : Graph (Fin n)} {j t y l : Fin n} {A B S : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)}
variable (M N : Net G) (e : l ∈ G j) (C : Aim) (r : ℝ) (hr : 1 ≤ r ∧ r ≤ 2)

def wt (M N : Net G) (l : Fin n) (C : Aim) (r : ℝ)
    (S V : Finset (Fin n)) (z w : X n) (m : Bit) :=
  msg C r (massAt M l S z) (massAt N l V w) m

theorem sum_msg {ι : Type} (U : Finset ι) (a : ι → ℝ) (x y : ι → ℝ)
    (p q : ℝ) (h : ∑ i ∈ U, a i * x i = (∑ i ∈ U, a i) * p)
    (k : ∑ i ∈ U, a i * y i = (∑ i ∈ U, a i) * q) (m : Bit) :
    ∑ i ∈ U, a i * msg C r (x i) (y i) m =
      (∑ i ∈ U, a i) * msg C r p q m := by
  have h0 : ∑ i ∈ U, a i * (r*r/128 * raw C r (x i) (y i)) =
      (∑ i ∈ U, a i) * (r*r/128 * raw C r p q) := by
    simp only [raw,mul_left_comm (a _) (r*r/128),← mul_sum,mul_add,mul_sub,
      mul_left_comm (a _) r,sum_add_distrib,sum_sub_distrib,← sum_mul,h,k]
    ring
  by_cases hm : m = 0
  · simpa only [msg,hm,ite_true] using h0
  simp only [msg,hm,ite_false,mul_sub,mul_one,sum_sub_distrib,h0]

theorem pair_sum (V : Finset (Fin n)) (z w : X n) (m : Bit) :
    (∑ a ∈ agree S z, ∑ b ∈ agree V w,
      M.joint a * N.joint b * msg C r (flag (a l)) (flag (b l)) m) =
    marg M.joint S z * marg N.joint V w * wt M N l C r S V z w m := by
  have eq (M : Net G) (S : Finset (Fin n)) (z : X n) :
      ∑ a ∈ agree S z, M.joint a * flag (a l) = (∑ a ∈ agree S z, M.joint a) * massAt M l S z := by
    rw [← marg_eq_agree M.joint,massAt,mul_div_cancel₀ _ (SetTools.massPos M S z),marg_eq_agree]
    rfl
  simp only [mul_assoc,← mul_sum]
  rw [marg_eq_agree M.joint,marg_eq_agree N.joint,wt]
  have inn (a : X n) := sum_msg C r (agree V w) N.joint (fun _ => flag (a l)) (fun b => flag (b l))
    _ _ (sum_mul _ _ _).symm (eq N V w) m
  simp only [inn,mul_left_comm (M.joint _) (∑ b ∈ agree V w, N.joint b),← mul_sum]
  rw [mul_left_comm (∑ a ∈ agree S z, M.joint a)]
  exact congrArg _ (sum_msg C r (agree S z) M.joint (fun a => flag (a l)) (fun _ => massAt N l V w)
    _ _ (eq M S z) (sum_mul _ _ _).symm m)

theorem tjoint (z w : X n) (m : Bit) :
    (twin M N e (make C r hr)).joint (box j z w m) =
    M.joint z * N.joint w * msg C r (flag (z l)) (flag (w l)) m :=
  tprod M N e (make C r hr) (mem_univ _) z w m

theorem tplain (js : j ∉ S) (z w : X n) (m : Bit) :
    marg (twin M N e (make C r hr)).joint S (box j z w m) =
    marg M.joint S z * marg N.joint S w := by
  have h (z w : X n) :
      ∑ m, (twin M N e (make C r hr)).joint (box j z w m) = M.joint z * N.joint w := by
    unfold Model.joint
    simp only [tprod M N e (make C r hr) (mem_univ _),← mul_sum,Channel.norm,mul_one]
  rw [box_marg,ite_eq_right js,marg_eq_agree M.joint,marg_eq_agree N.joint,sum_mul_sum]
  simp only [h]

theorem ttag (js : j ∈ S) (z w : X n) (m : Bit) :
    marg (twin M N e (make C r hr)).joint S (box j z w m) =
    marg M.joint S z * marg N.joint S w * wt M N l C r S S z w m := by
  rw [box_marg,ite_eq_left js]
  simp only [sum_singleton,tjoint]
  exact pair_sum M N C r S z w m
end

noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G : Graph (Fin n)} {j t y l : Fin n} {A B S : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)}
variable (M N : Net G) (e : l ∈ G j) (C : Aim) (r : ℝ) (hr : 1 ≤ r ∧ r ≤ 2)
def secondFlag (j y : Fin n) (v : Fin (sz j y)) := flag (((enc j y).symm v).1.2.1)
theorem eval_flag (js : j ∈ S) (z w : X n) (m : Bit) (wy : w y = 0) :
    marg ((twin M N e (make C r hr)).joint * pay (y := y) (secondFlag j y)) S (box j z w m) =
    marg M.joint S z * marg N.joint (insert y S) w * wt M N l C r S (insert y S) z w m := by
  rw [box_marg,ite_eq_left js,← pair_sum M N C r _ z w m]
  refine sum_congr rfl fun a _ => ?_
  have eq : agree (insert y S) w = (agree S w).filter (fun b => b y = 0) := by
    ext b; simp [mem_agree,wy,and_comm]
  rw [eq,sum_filter]
  apply sum_congr rfl
  intro b hb
  rw [sum_singleton,Pi.mul_apply,tjoint]
  have fl : pay (c := sz j) (y := y) (secondFlag j y) (box j a b m) = flag (b y) := by
    simp [pay,secondFlag,box]
  rw [fl]; by_cases a : b y = 0 <;> simp [a,flag]

def arm (M : Net G) (t : Fin n) (A B : Finset (Fin n)) (z : X n) :=
  P M B A z * P M {t} B z
def resp (N : Net G) (t y : Fin n) (A B : Finset (Fin n)) (w : X n) :=
  P N {y} ({t} ∪ (A ∪ B)) w

theorem arm_eq (ja : j ∉ A) (jb : j ∈ B) (z w : X n) (m : Bit) :
    let L := twin M N e (make C r hr)
    P L B A (box j z w m) * P L {t} B (box j z w m) =
     arm M t A B z * arm N t A B w * (wt M N l C r (A ∪ B) (A ∪ B) z w m *
      wt M N l C r (insert t B) (insert t B) z w m / wt M N l C r B B z w m) := by
  dsimp only [arm,P,cond,singleton_union]
  rw [ttag M N e C r hr (mem_union_left _ jb),tplain M N e C r hr ja,
    ttag M N e C r hr (mem_insert_of_mem jb),ttag M N e C r hr jb,union_comm B A]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem rew_eq (jb : j ∈ B) (z w : X n) (m : Bit) (wy : w y = 0) :
    let S := insert t (A ∪ B)
    rew (twin M N e (make C r hr)) (y := y) (secondFlag j y) ({t} ∪ (A ∪ B)) (box j z w m) =
      resp N t y A B w * (wt M N l C r S (insert y S) z w m / wt M N l C r S S z w m) := by
  dsimp only [rew,resp,P,cond,singleton_union]
  have h : j ∈ insert t (A ∪ B) := mem_insert_of_mem (mem_union_right A jb)
  rw [eval_flag M N e C r hr h z w m wy,ttag M N e C r hr h,
    mul_assoc,mul_assoc (marg M.joint _ z),mul_div_mul_left _ _ (SetTools.massPos M _ _)]
  simp only [div_eq_mul_inv,mul_inv]
  ring
end
end Trials

/- Apply validity to the event that the second copy of Y is zero.
The extra bit is summed out in the intervention. The observational
expression retains the channel weights in both parts of the ratio. -/
namespace Trials
noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G : Graph (Fin n)} {j t y l : Fin n} {A B S : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)}
variable (M N : Net G) (e : l ∈ G j) (C : Aim) (r : ℝ) (hr : 1 ≤ r ∧ r ≤ 2)
abbrev unitR : Set ℝ := {s | 1 ≤ s ∧ s ≤ 2}
def dose (l t : Fin n) (A B : Finset (Fin n)) (C : Aim) (r : ℝ)
    (z w : X n) (m : Bit) :=
  arm M t A B z * arm N t A B w * (wt M N l C r (A ∪ B) (A ∪ B) z w m *
    wt M N l C r (insert t B) (insert t B) z w m / wt M N l C r B B z w m)
def outcome (l t y : Fin n) (A B : Finset (Fin n)) (C : Aim) (r : ℝ)
    (z w : X n) (m : Bit) :=
  let S := insert t (A ∪ B)
  resp N t y A B w * (wt M N l C r S (insert y S) z w m / wt M N l C r S S z w m)

def rows (B : Finset (Fin n)) (z w : X n) (f : X n → X n → Bit → ℝ) :=
  ∑ a ∈ off B z, ∑ b ∈ off B w, ∑ m, f a b m
def before (A : Finset (Fin n)) (z : X n) := P M A ∅ z
def exp2 (A : Finset (Fin n)) (f : X n → X n → ℝ) :=
  ∑ z ∈ off A (nil _), ∑ w ∈ off A (nil _), before M A z * before N A w * f z w

theorem plain_pair (ja : j ∉ A) (z w : X n) :
    P (twin M N e (make C r hr)) A ∅ (box j z w 0) = before M A z * before N A w := by
  simp only [before,P,cond,union_empty,tplain M N e C r hr ja,
    tplain M N e C r hr (notMem_empty _),div_eq_mul_inv,mul_inv]
  ring

theorem twin_effect (jt : j ≠ t) (jy : j ≠ y) (z w : X n) (m : Bit) :
    (twin M N e (make C r hr)).effect t y (box j z w m) = M.effect t y z * N.effect t y w := by
  have step (a b : X n) :
      ∑ p, (twin M N e (make C r hr)).doJoint {t} (box j z w m) (box j a b p) =
      M.doJoint {t} z a * N.doJoint {t} w b := by
    simp only [Model.doJoint,mem_singleton,forall_eq,box_eq,jt.symm,false_implies,and_true,
      tprod M N e (make C r hr) (show j ∈ univ \ {t} from by simp [jt])]
    by_cases h : a t = z t <;> by_cases k : b t = w t <;>
      simp only [h,k,ite_true,ite_false,and_true,and_false,false_and,true_and,← mul_sum,Channel.norm,mul_one,mul_zero,zero_mul,sum_const_zero]
  rw [Model.effect,box_marg,ite_eq_right (by simp [jy]),Model.effect,Model.effect,
    marg_eq_agree _ {y} z,marg_eq_agree _ {y} w,sum_mul_sum]
  simp only [step]

def control (t y : Fin n) :=
  ∑ z ∈ off {y} (nil _), ∑ w ∈ off {y} (nil _), flag (w y) * (M.effect t y z * N.effect t y w)

include e hr in
theorem table (bind : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (jb : j ∈ R 3) (a : A = R 2) (b : B = R 3) :
    exp2 M N A (fun z w =>
      rows B z w (fun i k m => dose M N l t A B C r i k m * outcome M N l t y A B C r i k m) /
      rows B z w (dose M N l t A B C r)) = control M N t y := by
  subst A B
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart bind
  have ja := disjoint_right.mp ab jb
  have jy := ne_of_mem_of_not_mem jb yb
  have jt := ne_of_mem_of_not_mem jb tb
  let L := twin M N e (make C r hr)
  let f := secondFlag j y
  have eq := event_eq L (y := y) f bind hv (box j (nil _) (nil _) 0)
  rw [av,total,box_sum,box_sum] at eq
  simp only [fixed,ja,jy,mem_singleton,ite_false,sum_singleton,Pi.mul_apply,L,
    plain_pair M N e C r hr ja,twin_effect M N e C r hr jt jy] at eq
  have fl (z w : X n) : pay (c := sz j) (y := y) f (box j z w 0) = flag (w y) := by
    simp [pay,f,secondFlag,box]
  simp only [fl] at eq
  refine Eq.trans ?_ eq
  refine sum_congr rfl fun z hz => sum_congr rfl fun w hw => congrArg (before M (R 2) z * before N (R 2) w * ·) ?_
  rw [Pi.div_apply,av,total,box_sum,av,total,box_sum]
  simp only [fixed,jb,ite_true,Pi.mul_apply,← mul_assoc,arm_eq M N e C r hr ja jb]
  apply congrArg (· / rows (R 3) z w (dose M N l t (R 2) (R 3) C r))
  refine sum_congr rfl fun i hi => sum_congr rfl fun k hk => sum_congr rfl fun m _ => ?_
  have wy : w y = 0 := by simp only [off,mem_filter] at hw; exact hw.2 y ya
  have ky : k y = 0 := by simp only [off,mem_filter] at hk; exact (hk.2 y yb).trans wy
  exact congrArg (dose M N l t (R 2) (R 3) C r i k m * ·) (rew_eq M N e C r hr jb i k m ky).symm
end
end Trials

/- A rational function regular at zero is determined there by its
values on [1,2]. All actual channels used for validity are positive
on that interval. Evaluation at zero is only an algebraic operation. -/
namespace Trials
noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G : Graph (Fin n)} {j t y l : Fin n} {A B S : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)}
def Lim (f : ℝ → ℝ) (b : ℝ) : Prop :=
  ∃ g, Reg unitR 0 g ∧ (∀ r ∈ unitR, f r = g r) ∧ g 0 = b
variable {f g : ℝ → ℝ} {b d : ℝ}
theorem lc (b : ℝ) : Lim (fun _ => b) b := ⟨_,rc b,fun _ _ => rfl,rfl⟩
theorem li : Lim (fun r => r) 0 := ⟨_,rid,fun _ _ => rfl,rfl⟩
theorem Lim.eq (h : Lim f b) (e : ∀ r ∈ unitR, f r = d) : b = d := by
  obtain ⟨k,u,h,rfl⟩ := h
  have inf : unitR.Infinite := by
    have a : Set.InjOn (fun s : ℝ => 1+s) unitLine := fun _ _ _ _ => add_left_cancel
    refine (infiniteLine.image a).mono ?_
    rintro _ ⟨s,⟨a,b⟩,rfl⟩
    exact ⟨by linarith,by linarith⟩
  exact u.eq (rc _) inf (fun s hs => (h s hs).symm.trans (e s hs))
theorem Lim.ext (h : Lim f b) (e : ∀ r ∈ unitR, g r = f r) (a : d = b) : Lim g d := by
  obtain ⟨k,u,h,hk⟩ := h
  exact ⟨k,u,fun s hs => (e s hs).trans (h s hs),hk.trans a.symm⟩
theorem Lim.mul (h : Lim f b) (k : Lim g d) : Lim (fun r => f r * g r) (b*d) := by
  obtain ⟨u,p,h,rfl⟩ := h
  obtain ⟨v,q,k,rfl⟩ := k
  exact ⟨_,p.mul q,fun s hs => congrArg₂ (· * ·) (h s hs) (k s hs),rfl⟩
theorem Lim.add (h : Lim f b) (k : Lim g d) : Lim (fun r => f r + g r) (b+d) := by
  obtain ⟨u,p,h,rfl⟩ := h
  obtain ⟨v,q,k,rfl⟩ := k
  exact ⟨_,p.add q,fun s hs => congrArg₂ (· + ·) (h s hs) (k s hs),rfl⟩
theorem Lim.sub (h : Lim f b) (k : Lim g d) : Lim (fun r => f r - g r) (b-d) := by
  obtain ⟨u,p,h,rfl⟩ := h
  obtain ⟨v,q,k,rfl⟩ := k
  exact ⟨_,p.sub q,fun s hs => congrArg₂ (· - ·) (h s hs) (k s hs),rfl⟩
theorem Lim.div (h : Lim f b) (k : Lim g d) (ne : ∀ r ∈ unitR, g r ≠ 0) (nd : d ≠ 0) :
    Lim (fun r => f r / g r) (b/d) := by
  obtain ⟨u,p,h,rfl⟩ := h
  obtain ⟨v,q,k,rfl⟩ := k
  exact ⟨_,p.div q (fun s hs => hs.elim (fun e => k s e ▸ ne _ e) (by rintro rfl; exact nd)),
    fun s hs => congrArg₂ (· / ·) (h s hs) (k s hs),rfl⟩
theorem lsum {ι : Type} (U : Finset ι) (F : ℝ → ι → ℝ) (b : ι → ℝ)
    (h : ∀ i ∈ U, Lim (fun s => F s i) (b i)) : Lim (fun s => ∑ i ∈ U, F s i) (∑ i ∈ U, b i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa using lc 0
  | @insert i U hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem lraw (C : Aim) (x y : ℝ) : Lim (fun s => raw C s x y) (x-C.p) := by
  simpa only [zero_mul,add_zero,raw] using
    (lc (x-C.p)).add (li.mul ((lc (y-C.q)).add (li.mul (lc C.u))))
theorem lmsg (C : Aim) (x y : ℝ) :
    Lim (fun s => msg C s x y 1) 1 := by
  simp only [msg,show (1 : Bit) ≠ 0 by decide,ite_false]
  simpa using (lc 1).sub (((li.mul li).div (lc 128) (by norm_num) (by norm_num)).mul (lraw C x y))

theorem raw_pos (C : Aim) {r x y : ℝ} (hr : r ∈ unitR)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) : 0 < raw C r x y := by
  have a := msg_pos C hr hx hy 0
  simp only [msg,ite_true] at a
  exact pos_of_mul_pos_right a (div_nonneg (mul_self_nonneg _) (by norm_num))
end

noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G : Graph (Fin n)} {j t y l : Fin n} {A B S : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)}
theorem lim_quot (C : Aim) (a b c d x y : ℝ)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    Lim (fun r => msg C r a b 0 * msg C r c d 0 / msg C r x y 0)
      (if x = C.p then if y = C.q then (a-C.p)*(c-C.p)/(128*C.u) else 0 else 0) := by
  have h := (lraw C a b).mul (lraw C c d)
  have pos := fun r hr => (raw_pos C (r := r) hr hx hy).ne'
  have ne (r) (hr : r ∈ unitR) : r ≠ 0 := by linarith [hr.1]
  by_cases e : x = C.p
  · subst x
    rw [ite_eq_left rfl]
    by_cases v : y = C.q
    · subst y
      rw [ite_eq_left rfl]
      refine (h.div (lc (128*C.u)) (by intro; intro; nlinarith [C.hu.1]) (by nlinarith [C.hu.1])).ext ?_ rfl
      intro r hr
      simp only [msg,ite_true,raw,sub_self,zero_add]
      have p : C.u ≠ 0 := by linarith [C.hu.1]
      field_simp [ne r hr]
    rw [ite_eq_right v]
    have e : Lim (fun r => 128*(y-C.q+r*C.u)) (128*(y-C.q)) := by
      simpa only [zero_mul,add_zero] using (lc 128).mul ((lc (y-C.q)).add (li.mul (lc C.u)))
    have p (r) (hr : r ∈ unitR) : y-C.q+r*C.u ≠ 0 := by
      have z := pos r hr
      simp [raw] at z
      exact z.2
    refine ((li.mul h).div e (fun r hr => mul_ne_zero (by norm_num) (p r hr))
      (mul_ne_zero (by norm_num) (sub_ne_zero.mpr v))).ext ?_ (by simp)
    intro r hr
    simp only [msg,ite_true,raw,sub_self,zero_add]
    field_simp [ne r hr,p r hr]
  rw [ite_eq_right e]
  refine (((li.mul li).mul h).div ((lc 128).mul (lraw C x y))
    (fun r hr => mul_ne_zero (by norm_num) (pos r hr))
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr e))).ext ?_ (by simp)
  intro r hr
  simp only [msg,ite_true]
  field_simp [ne r hr,pos r hr]

variable (M N : Net G) (C : Aim) (z w : X n)
def kick (M : Net G) (l t : Fin n) (A B : Finset (Fin n)) (p : ℝ) (z : X n) :=
  if massAt M l B z = p then
    arm M t A B z * ((massAt M l (A ∪ B) z - p) * (massAt M l (insert t B) z - p))
  else 0
def pick (N : Net G) (l t : Fin n) (A B : Finset (Fin n)) (q : ℝ) (w : X n) :=
  if massAt N l B w = q then arm N t A B w else 0

theorem lim_dose (l t : Fin n) (A B : Finset (Fin n)) (m : Bit) :
    Lim (fun r => dose M N l t A B C r z w m)
      (if m = 0 then (128*C.u)⁻¹ * (kick M l t A B C.p z * pick N l t A B C.q w)
       else arm M t A B z * arm N t A B w) := by
  have e : m = 0 ∨ m = 1 := by unfold Bit at *; omega
  rcases e with rfl|rfl
  · simp only [dose,wt,ite_true]
    refine ((lc _).mul (lim_quot _ _ _ _ _ _ _ (at_range ..) (at_range ..))).ext (fun _ _ => rfl) ?_
    unfold kick pick
    split_ifs <;> ring
  simp only [dose,wt,show (1 : Bit) ≠ 0 by decide,ite_false]
  refine ((lc _).mul (((lmsg C _ _).mul (lmsg C _ _)).div (lmsg C _ _) ?_ one_ne_zero)).ext
    (fun _ _ => rfl) (by ring)
  exact fun r h => (msg_pos C h (at_range ..) (at_range ..) 1).ne'

theorem lim_out (l t y : Fin n) (A B : Finset (Fin n))
    (ne : massAt M l (insert t (A ∪ B)) z ≠ C.p) (m : Bit) :
    Lim (fun r => outcome M N l t y A B C r z w m) (resp N t y A B w) := by
  have e : m = 0 ∨ m = 1 := by unfold Bit at *; omega
  rcases e with rfl|rfl
  · let V := insert t (A ∪ B)
    refine ((lc (resp N t y A B w)).mul
      ((lraw C (massAt M l V z) (massAt N l (insert y V) w)).div
        (lraw C _ _) (fun r h => (raw_pos C h (at_range M l V z) (at_range N l V w)).ne')
        (sub_ne_zero.mpr ne))).ext ?_ (by rw [div_self (sub_ne_zero.mpr ne),mul_one])
    intro r hr
    have nn : 0 < r := by linarith [hr.1]
    simp only [outcome,wt,msg,ite_true,V,mul_div_mul_left _ _ (show r*r/128 ≠ 0 by positivity)]
  simp only [outcome,wt]
  refine ((lc _).mul ((lmsg C _ _).div (lmsg C _ _) ?_ one_ne_zero)).ext
    (fun _ _ => rfl) (by ring)
  exact fun r h => (msg_pos C h (at_range ..) (at_range ..) 1).ne'
end

noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G : Graph (Fin n)} {j t y l : Fin n} {A B S : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)}
variable (M N : Net G) (C : Aim)
def avg (B : Finset (Fin n)) (f : X n → ℝ) (z : X n) := ∑ i ∈ off B z, f i
def den (t : Fin n) (A B : Finset (Fin n)) := avg B (arm M t A B)
def mid (l t : Fin n) (A B : Finset (Fin n)) (p : ℝ) := avg B (kick M l t A B p)
def bot (l t : Fin n) (A B : Finset (Fin n)) (q : ℝ) := avg B (pick M l t A B q)
def top (t y : Fin n) (A B : Finset (Fin n)) := avg B (arm M t A B * resp M t y A B)
def sel (l t y : Fin n) (A B : Finset (Fin n)) (q : ℝ) :=
  avg B (pick M l t A B q * resp M t y A B)

theorem posden (t : Fin n) (A B : Finset (Fin n)) (z : X n) : 0 < den M t A B z :=
  av_pos M _ _ (Ppos M {t} B) z
theorem posrows (l t : Fin n) (A B : Finset (Fin n)) (z w : X n) (r) (hr : r ∈ unitR) :
    0 < rows B z w (dose M N l t A B C r) := by
  apply sum_pos _ ⟨z,by simp [off]⟩
  intro i _
  apply sum_pos _ ⟨w,by simp [off]⟩
  intro k _
  apply sum_pos _ univ_nonempty
  intro m _
  have p (S V) : 0 < wt M N l C r S V i k m := msg_pos _ hr (at_range ..) (at_range ..) _
  have a (U : Net G) (x : X n) : 0 < arm U t A B x := mul_pos (Ppos ..) (Ppos ..)
  exact mul_pos (mul_pos (a ..) (a ..)) (div_pos (mul_pos (p ..) (p ..)) (p ..))

theorem row_lim (l t : Fin n) (A B : Finset (Fin n)) (z w : X n)
    (f : ℝ → X n → X n → Bit → ℝ) (g : X n → ℝ)
    (h : ∀ i ∈ off B z, ∀ k ∈ off B w, ∀ m,
      Lim (fun r => f r i k m) ((if m = 0 then
        (128*C.u)⁻¹ * (kick M l t A B C.p i * pick N l t A B C.q k)
        else arm M t A B i * arm N t A B k) * g k)) :
    Lim (fun r => rows B z w (f r))
      (den M t A B z * avg B (arm N t A B * g) w +
        (128*C.u)⁻¹ * (mid M l t A B C.p z * avg B (pick N l t A B C.q * g) w)) := by
  simp only [rows,den,avg,mid,sum_mul_sum]
  simp only [mul_sum,← sum_add_distrib,Pi.mul_apply]
  refine lsum _ _ _ fun i hi => lsum _ _ _ fun k hk => ?_
  simp only [Bit,Fin.sum_univ_two]
  refine ((h i hi k hk 0).add (h i hi k hk 1)).ext (fun _ _ => rfl) ?_
  simp only [ite_true,show (1 : Bit) ≠ 0 by decide,ite_false]; ring

theorem lim_bot (l t : Fin n) (A B : Finset (Fin n)) (z w : X n) :
    Lim (fun r => rows B z w (dose M N l t A B C r))
      (den M t A B z * den N t A B w + (128*C.u)⁻¹ * (mid M l t A B C.p z * bot N l t A B C.q w)) := by
  simpa only [mul_one,den,bot] using row_lim M N C l t A B z w
    (dose M N l t A B C) 1 (fun i _ k _ m => by simp only [Pi.one_apply,mul_one]; exact lim_dose ..)

theorem lim_top (l t y : Fin n) (A B : Finset (Fin n)) (z w : X n)
    (ne : ∀ i ∈ off B z, massAt M l (insert t (A ∪ B)) i ≠ C.p) :
    Lim (fun r => rows B z w (fun i k m =>
      dose M N l t A B C r i k m * outcome M N l t y A B C r i k m))
      (den M t A B z * top N t y A B w + (128*C.u)⁻¹ * (mid M l t A B C.p z * sel N l t y A B C.q w)) :=
  row_lim M N C l t A B z w _ (resp N t y A B) fun i hi k _ m =>
    (lim_dose ..).mul (lim_out M N C i k l t y A B (ne i hi) m)
end
end Trials

/- Vary the last parameter of the channel to isolate powers in the
denominator. For odd powers the coefficient from the first model is
a sum of nonnegative terms with a positive term supplied by Clean. -/
namespace Trials
noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G : Graph (Fin n)} {j t y l : Fin n} {A B S : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)}
variable (M N : Net G) (C : Aim)
theorem ratios {ι : Type} (U : Finset ι) (a b d : ι → ℝ) (c : ℝ)
    (eq : ∀ s, (∃ u : ℝ, (4 ≤ u ∧ u ≤ 5) ∧ s = (128*u)⁻¹) →
      (∀ i ∈ U, 1 + s*d i ≠ 0) →
      ∑ i ∈ U, (a i + s*b i) / (1+s*d i) = c) (k : ℕ) :
    ∑ i ∈ U, (b i - a i*d i)*d i ^ k = 0 := by
  let S := {s | ∃ u : ℝ, (4 ≤ u ∧ u ≤ 5) ∧ s = (128*u)⁻¹}
  have inf : S.Infinite := by
    have a : Set.InjOn (fun s : ℝ => (128*(4+s))⁻¹) unitLine := by
      intro x _ y _ e
      exact add_left_cancel (mul_left_cancel₀ (by norm_num : (128:ℝ) ≠ 0) (inv_injective e))
    refine (infiniteLine.image a).mono ?_
    rintro _ ⟨s,⟨a,b⟩,rfl⟩
    exact ⟨4+s,⟨by linarith,by linarith⟩,rfl⟩
  let D := fun s => ∏ i ∈ U, (1 + s*d i)
  have p : Poly D :=
    prodP U (fun i s => 1+s*d i) fun i _ => (const _).add
      ((show Poly (fun r => r) from ⟨1,fun _ => ⟨_,dc 0 1,by intro; ring⟩⟩).mul (const _))
  let V := S \ {s | D s = 0}
  have v : V.Infinite := inf.sdiff (Set.not_infinite.mp fun h => (by simpa [D] using
    (p.zero h (fun _ e => e) 0)))
  have z (s) (h : s ∈ V) : s ≠ 0 := by
    obtain ⟨u,⟨a,b⟩,rfl⟩ := h.1
    exact inv_ne_zero (by linarith)
  have n (s) (h : s ∈ V) (i) (hi : i ∈ U) : 1+s*d i ≠ 0 :=
    fun e => h.2 (prod_eq_zero hi e)
  have r : Reg V 0 (fun s => ∑ i ∈ U, (a i+s*b i)/(1+s*d i)) := by
    refine rsum U _ fun i hi => ((rc _).add (rid.mul (rc _))).div ((rc _).add (rid.mul (rc _))) ?_
    rintro s (h|rfl)
    · exact n _ h _ hi
    simp
  have a0 : ∑ i ∈ U, a i = c := by simpa using r.eq (rc c) v (fun s h => eq s h.1 (n s h))
  refine moments U (fun i => b i - a i*d i) d v z n ?_ k
  intro s h
  apply (mul_eq_zero.mp (show s * (∑ i ∈ U, (b i-a i*d i)/(1+s*d i)) = 0 from ?_)).resolve_left (z _ h)
  rw [mul_sum,← sub_self c]
  refine Eq.trans ?_ (congrArg₂ (· - ·) (eq s h.1 (n s h)) a0)
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  field_simp [n s h i hi]
  ring

def rel (l t : Fin n) (A B : Finset (Fin n)) (p : ℝ) (z : X n) :=
  mid M l t A B p z / den M t A B z
def per (l t : Fin n) (A B : Finset (Fin n)) (q : ℝ) (w : X n) :=
  bot N l t A B q w / den N t A B w
def score (l t y : Fin n) (A B : Finset (Fin n)) (q : ℝ) (w : X n) :=
  sel N l t y A B q w / den N t A B w - (top N t y A B w / den N t A B w) * per N l t A B q w

def Mom (l t y : Fin n) (A B : Finset (Fin n)) (q : ℝ) (k : ℕ) :=
  ∑ w ∈ off A (nil _), before N A w * score N l t y A B q w * per N l t A B q w ^ k

def Clean (l t : Fin n) (A B : Finset (Fin n)) (p : ℝ) :=
  (∀ z ∈ off A (nil _), ∀ i ∈ off B z, massAt M l (insert t (A ∪ B)) i ≠ p) ∧
  mid M l t A B p (nil _) ≠ 0

theorem two_mom (bind : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (jb : j ∈ R 3) (e : l ∈ G j) (a : A = R 2) (b : B = R 3)
    (p q : ℝ) (pp : 0 ≤ p ∧ p ≤ 1) (pq : 0 ≤ q ∧ q ≤ 1)
    (clean : Clean M l t A B p) (k : ℕ) :
    Mom N l t y A B q (2*k+1) = 0 := by
  let U := off A (nil (Fin n))
  let W := U ×ˢ U
  let d (x : X n × X n) := rel M l t A B p x.1 * per N l t A B q x.2
  let f (x : X n × X n) := before M A x.1 * before N A x.2 * (top N t y A B x.2 / den N t A B x.2)
  let g (x : X n × X n) := before M A x.1 * before N A x.2 * (rel M l t A B p x.1 *
    (sel N l t y A B q x.2 / den N t A B x.2))
  have eq (s) (h : ∃ u : ℝ, (4 ≤ u ∧ u ≤ 5) ∧ s = (128*u)⁻¹)
      (nz : ∀ i ∈ W, 1 + s*d i ≠ 0) :
      ∑ i ∈ W, (f i + s*g i) / (1+s*d i) = control M N t y := by
    obtain ⟨u,hu,rfl⟩ := h
    let C : Aim := ⟨p,q,pp,pq,u,hu⟩
    let L (r : ℝ) := exp2 M N A (fun z w =>
      rows B z w (fun i k m => dose M N l t A B C r i k m * outcome M N l t y A B C r i k m) /
      rows B z w (dose M N l t A B C r))
    suffices H : Lim L (∑ i ∈ W, (f i + (128*u)⁻¹*g i) / (1+(128*u)⁻¹*d i)) from
      H.eq (fun r hr => table M N e C r hr bind hv jb a b)
    rw [sum_product]
    refine lsum _ _ _ fun z hz => lsum _ _ _ fun w hw => ?_
    have xx := nz (z,w) (mem_product.mpr ⟨hz,hw⟩)
    have m := (posden M t A B z).ne'
    have n := (posden N t A B w).ne'
    have nz' : den M t A B z * den N t A B w + (128*C.u)⁻¹ *
        (mid M l t A B C.p z * bot N l t A B C.q w) ≠ 0 := by
      dsimp only [d,rel,per] at xx
      dsimp only [C]
      intro bad
      apply xx
      apply (mul_eq_zero.mp (show _ * (den M t A B z * den N t A B w) = 0 from ?_)).resolve_right (mul_ne_zero m n)
      refine Eq.trans ?_ bad
      generalize (128*u)⁻¹ = v
      field_simp
      <;> ring
    refine ((lc (before M A z * before N A w)).mul
      ((lim_top M N C l t y A B z w (clean.1 z hz)).div
        (lim_bot M N C l t A B z w) (fun r h => (posrows M N C l t A B z w r h).ne') nz')).ext
        (fun _ _ => rfl) ?_
    dsimp only [f,d,g,C,rel,per]
    dsimp only [d,rel,per] at xx
    dsimp only [C] at nz'
    conv_rhs => rw [← mul_div_assoc]
    rw [div_eq_div_iff xx nz']
    generalize (128*u)⁻¹ = v
    field_simp
    <;> ring
  have h := ratios W f g d _ eq (2*k+1)
  have r : (∑ z ∈ U, before M A z * rel M l t A B p z ^ (2*(k+1))) * Mom N l t y A B q (2*k+1) = 0 := by
    rw [Mom,sum_mul_sum]
    rw [sum_product] at h
    refine Eq.trans (sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_) h
    simp only [g,d,f,score]
    ring
  apply (mul_eq_zero.mp r).resolve_left
  have mem : nil (Fin n) ∈ U := by simp [U,off]
  apply ne_of_gt
  simp only [show 2*(k+1) = (k+1)*2 from Nat.mul_comm ..,pow_mul,sq]
  refine sum_pos' (fun i _ => mul_nonneg (Ppos M _ _ _).le (mul_self_nonneg _))
    ⟨_,mem,mul_pos (Ppos M _ _ _) (mul_self_pos.mpr ?_)⟩
  exact pow_ne_zero _ (div_ne_zero clean.2 (posden ..).ne')
end
end Trials

/- A polynomial condition that holds off the zeros of a nonzero
polynomial on a line extends along the line after clearing nonzero
denominators. This lets us first distinguish assignments generically. -/
namespace Trials
noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
theorem ext_gen (P : Net G → Prop) (p : Generic G P) (ex : ∃ M, P M)
    (f : Net G → ℝ)
    (reg : ∀ M N : Net G, ∃ g, Reg unitLine 0 g ∧ g 0 = f M ∧
      ∀ s hs he, g s = f (along M N s hs he))
    (h : ∀ M, P M → f M = 0) : f M = 0 := by
  obtain ⟨N,hn⟩ := ex
  obtain ⟨w,poly,u,_,e⟩ := p M N
  obtain ⟨g,r,a,d⟩ := reg M N
  rw [← a]
  have inf := many poly (e.mp hn)
  have rr : Reg (unitLine \ {s | w s = 0}) 0 g := by
    obtain ⟨c,q,m,n,k⟩ := r
    exact ⟨_,_,m,n,fun s h => k s (h.imp_left (·.1))⟩
  exact rr.eq (rc 0) inf fun s hs => (d s hs.1.1 hs.1.2).trans
    (h _ ((u s hs.1.1 hs.1.2).mpr hs.2))

def atLine (M N : Net G) (s : ℝ) : Net G :=
  if h : 0 ≤ s ∧ s ≤ 1 then along M N s h.1 h.2 else M

theorem atLine_zero : atLine M N 0 = M := by
  simp [atLine,along,SetTools.blend]
theorem on_line (s) (h : s ∈ unitLine) : atLine M N s = along M N s h.1 h.2 :=
  dite_eq_left (show 0 ≤ s ∧ s ≤ 1 from h)

theorem regP (A B : Finset (Fin n)) (w : X n) :
    Reg unitLine 0 (fun s => P (atLine M N s) A B w) := by
  have tr (s) (hs : s ∈ unitLine ∨ s = 0) : (atLine M N s).joint = line M N s := by
    rw [on_line _ _ _ (hs.elim id (by rintro rfl; exact ⟨le_rfl,zero_le_one⟩))]
    rfl
  have u (Z : Finset (Fin n)) : Reg unitLine 0 (fun s => marg (atLine M N s).joint Z w) :=
    (rp (margPoly M N Z w)).ext (fun s hs => by rw [tr s hs])
  exact (u _).div (u _) (fun _ _ => SetTools.massPos _ _ _)

def mark (J : Finset (Fin n)) (z : X n) : ℝ :=
  if ∀ i ∈ J, z i = 0 then 1 else 0

def masked (t y : Fin n) (A B J : Finset (Fin n)) (k : ℕ) :=
  let v := arm N t A B * mark J
  let d := fun w => avg B v w / den N t A B w
  let u := fun w => avg B (v * resp N t y A B) w / den N t A B w
  ∑ w ∈ off A (nil _), before N A w *
    (u w - top N t y A B w / den N t A B w * d w) * d w ^ k

theorem reg_mask (t y : Fin n) (A B J : Finset (Fin n)) (k : ℕ) :
    Reg unitLine 0 (fun s => masked (atLine M N s) t y A B J k) := by
  have a w : Reg unitLine 0 (fun s => arm (atLine M N s) t A B w) :=
    (regP M N _ _ _).mul (regP M N _ _ _)
  have d (f : ℝ → X n → ℝ) (p : ∀ i, Reg unitLine 0 (fun s => f s i)) (w : X n) :
      Reg unitLine 0 (fun s => avg B (f s) w / den (atLine M N s) t A B w) :=
    (rsum _ _ fun i _ => p i).div (rsum _ _ fun i _ => a i) (fun _ _ => (posden ..).ne')
  have v := fun i => (a i).mul (rc (mark J i))
  have b := fun w => d (fun s => arm (atLine M N s) t A B * mark J) v w
  have y' i : Reg unitLine 0 (fun s => resp (atLine M N s) t y A B i) := regP ..
  refine rsum _ _ fun i _ => Reg.mul (Reg.mul (regP M N A ∅ i) ?_) ((b i).pow k)
  exact (d (fun s => arm (atLine M N s) t A B * mark J * resp (atLine M N s) t y A B)
    (fun j => (v j).mul (y' j)) i).sub
      ((d (fun s => arm (atLine M N s) t A B * resp (atLine M N s) t y A B)
        (fun j => (a j).mul (y' j)) i).mul (b i))

def blanket (G : Graph (Fin n)) (l : Fin n) (B : Finset (Fin n)) :=
  B.filter (fun v => ¬ DSep G {l} {v} (B \ {v}))
theorem cover (hg : Acyclic G) (lb : l ∉ B) (Jb : J = blanket G l B) :
    J ⊆ B ∧ DSep G {l} (B \ J) J ∧
    Generic G (fun M => ∀ z ∈ (off J (nil _)).erase (nil _), Different J l z M) ∧
    ∃ M : Net G, ∀ z ∈ (off J (nil _)).erase (nil _), Different J l z M := by
  have jb : J ⊆ B := by rw [Jb]; exact filter_subset _ _
  have s : DSep G {l} (B \ J) J := by
    apply blanket_sep lb jb
    intro v hv
    exact Classical.byContradiction fun h =>
      (mem_sdiff.mp hv).2 (by rw [Jb]; exact mem_filter.mpr ⟨(mem_sdiff.mp hv).1,h⟩)
  refine ⟨jb,s,genMany _ (Different J l) (fun z _ => genDiff _ _ _ _) ?_⟩
  intro z hz
  by_contra h
  have dep (v) (vj : v ∈ J) (nz : z v ≠ 0) : False := by
    have p := distinguish hg (mt (@jb l) lb) vj nz (fun M => Classical.byContradiction fun e => h ⟨M,e⟩)
    have q := blanket_keep lb jb s vj p
    rw [Jb] at vj
    exact (mem_filter.mp vj).2 q
  apply ne_of_mem_erase hz
  have m := mem_of_mem_erase hz
  simp only [off,mem_filter] at m
  exact funext fun i => by
    by_cases ij : i ∈ J
    · exact Classical.byContradiction (dep i ij)
    exact m.2 i ij
end
end Trials

/- Choose the channel parameters using the probability of l given B
at the all-zero assignment. In the second model, matching that
probability selects the zero assignment on the blanket of l. -/
namespace Trials
noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
theorem match_key (hg : Acyclic G) (lb : l ∉ B) (jb : J ⊆ B)
    (s : DSep G {l} (B \ J) J)
    (diff : ∀ z ∈ (off J (nil _)).erase (nil _), Different J l z M) (w : X n) :
    massAt M l B w = massAt M l B (nil _) ↔ ∀ i ∈ J, w i = 0 := by
  let z : X n := fun i => if i ∈ J then w i else 0
  have ne := mt (@jb l) lb
  have p (w : X n) (z : X n) (e : z l = 0) (h : ∀ i ∈ J, z i = w i) :
      massAt M l B w = P M {l} J z := by
    let a := Function.update w l 0
    have eq : massAt M l B w = massAt M l B a := by
      have r (f : Law (Fin n)) : marg f B a = marg f B w :=
        marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi lb) _ _
      rw [massAt,massAt,r,r]
    have sep := obs M hg s (by simp [lb]) (by simpa using ne) sdiff_disjoint
    rw [sdiff_union_of_subset jb] at sep
    rw [eq,at_zero M _ _ a (by simp [a]),sep]
    apply cond_congr
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · simp [mem_singleton.mp hi,a,e]
    rw [h _ hi]
    exact Function.update_of_ne (ne_of_mem_of_not_mem hi ne) _ _
  rw [p w z (by simp [z,ne]) (fun i hi => ite_eq_left hi),p (nil _) (nil _) rfl (fun _ _ => rfl)]
  have eq : (∀ i ∈ J, w i = 0) ↔ z = nil _ :=
    ⟨fun h => funext fun i => by by_cases hi : i ∈ J <;> simp [z,hi,h,nil],
      fun e i hi => by simpa [z,hi,nil] using congrFun e i⟩
  rw [eq]
  exact ⟨fun h => Classical.byContradiction fun nz =>
    diff z (mem_erase.mpr ⟨nz,by simp only [off,mem_filter]; exact ⟨mem_univ _,fun i hi => ite_eq_right hi⟩⟩) h.symm,
    fun h => by rw [h]⟩

theorem masked_zero (hg : Acyclic G) (bind : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (e : l ∈ G j) (hj : j ∈ R 3)
    (lb : l ∉ R 3) (bj : J = blanket G l (R 3)) (clean : Clean M l t (R 2) (R 3) (massAt M l (R 3) (nil _)))
    (k : ℕ) : masked N t y (R 2) (R 3) J (2*k+1) = 0 := by
  obtain ⟨jb,s,p,q⟩ := cover hg lb bj
  refine ext_gen N _ p q (fun V => masked V t y (R 2) (R 3) J (2*k+1)) ?_ ?_
  · intro U V
    exact ⟨_,reg_mask U V _ _ _ _ _ _,by rw [atLine_zero],fun s hs he => by rw [on_line _ _ s ⟨hs,he⟩]⟩
  intro V diff
  have h := two_mom M V bind hv hj e rfl rfl _ _ (at_range M _ _ _) (at_range V l (R 3) (nil _)) clean k
  have eq : pick V l t (R 2) (R 3) (massAt V l (R 3) (nil _)) = arm V t (R 2) (R 3) * mark J := by
    funext w
    simp only [pick,match_key V hg lb jb s diff w,Pi.mul_apply,mark]
    split <;> simp
  simp only [Mom,score,per,bot,sel,eq] at h
  exact h
end

noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
theorem masked_sum (jb : J ⊆ B) (ab : Disjoint A B)
    (yb : Disjoint S B) (z : X n) (zj : ∀ i ∈ J, z i = 0) :
    av M B A (mark J * P M S (B ∪ A)) z = P M (J ∪ S) A z := by
  let Z := B \ J
  have zj' : Disjoint Z J := sdiff_disjoint
  have d : Disjoint Z (J ∪ A) := dj zj' (ab.symm.mono_left sdiff_subset)
  have u : J ∪ Z = B := by rw [union_comm]; exact sdiff_union_of_subset jb
  have f : Free Z (mark J) := by
    intro i k hk
    simp only [off,mem_filter] at hk
    have eq (a) (h : a ∈ J) := hk.2 a (disjoint_right.mp zj' h)
    exact if_congr (forall₂_congr (fun a h => by rw [eq a h])) rfl rfl
  have split := av_split M d (mark J * P M S (B ∪ A))
  rw [u,show B ∪ A = Z ∪ (J ∪ A) by rw [← union_assoc,union_comm Z J,u],
    av_mul M f,av_total M (dj (yb.symm.mono_left sdiff_subset) d)] at split
  rw [show B ∪ A = Z ∪ (J ∪ A) by rw [← union_assoc,union_comm Z J,u],split,av,Pchain,total,sum_eq_single_of_mem z (by simp [off])]
  · simp only [Pi.mul_apply,mark,ite_eq_left zj,one_mul]
  intro i hi ne
  have nz : ¬∀ a ∈ J, i a = 0 := by
    intro h
    simp only [off,mem_filter] at hi
    apply ne; funext a
    by_cases aj : a ∈ J
    · rw [h _ aj,zj _ aj]
    exact hi.2 a aj
  simp [mark,nz]

theorem det (hg : Acyclic G) (ho : ∀ i, t ∉ G i) (hi : G t = ∅)
    (tb : t ∉ B) : P M {t} B = P M {t} ∅ := by
  simpa only [union_empty] using obs M hg (SetTools.sepIsolated ho hi tb).symm
    (disjoint_singleton_left.mpr tb) (disjoint_empty_right _) (disjoint_empty_right _)

theorem detresp (hg : Acyclic G) (ho : ∀ i, t ∉ G i) (hi : G t = ∅)
    (ty : t ≠ y) (ta : t ∉ A) (tb : t ∉ B) :
    resp M t y A B = P M {y} (B ∪ A) := by
  have h := Pchain M {t} {y} (A ∪ B)
  rw [union_comm {t} {y},Pchain M {y} {t},det M hg ho hi (by simp [ty,ta,tb]),
    det M hg ho hi (show t ∉ A ∪ B by simp [ta,tb]),mul_comm] at h
  funext z
  rw [union_comm B A]
  exact (mul_left_cancel₀ (Ppos M {t} ∅ z).ne' (congrFun h z)).symm

def covariance (M : Net G) (y : Fin n) (A J : Finset (Fin n)) (k : ℕ) :=
  av M A ∅ ((P M (J ∪ {y}) A - P M {y} A * P M J A) * P M J A ^ k) (nil _)

theorem cov_eq (hg : Acyclic G) (ho : ∀ i, t ∉ G i) (hi : G t = ∅)
    (ty : t ≠ y) (ta : t ∉ A) (tb : t ∉ B) (yb : y ∉ B)
    (ab : Disjoint A B) (jb : J ⊆ B) (k : ℕ) :
    masked M t y A B J k = covariance M y A J k := by
  have d : Disjoint B ({y} ∪ A) := by simp [yb,ab.symm]
  have a : arm M t A B = P M {t} ∅ * P M B A := by
    funext z; rw [arm,det M hg ho hi tb,Pi.mul_apply,mul_comm]
  have f := Pfree M (by simpa using tb : Disjoint B ({t} ∪ ∅))
  have e : den M t A B = P M {t} ∅ := by
    change total B (arm M t A B) = _
    rw [a,total_mul f,total_P M ab.symm,mul_one]
  have mul (g : X n → ℝ) (z : X n) :
      avg B (arm M t A B * g) z / den M t A B z = av M B A g z := by
    change total B (arm M t A B * g) z / _ = _
    rw [a,mul_assoc,total_mul f,e,Pi.mul_apply,mul_div_cancel_left₀ _ (Ppos M _ _ z).ne']
    rfl
  have emp : P M ∅ (B ∪ A) = 1 := by
    funext z; rw [P,cond,empty_union,div_self (SetTools.massPos M _ z)]; rfl
  unfold masked covariance
  dsimp only
  rw [av,total]
  refine sum_congr rfl fun z hz => ?_
  have zj (i) (h : i ∈ J) : z i = 0 := by
    simp only [off,mem_filter] at hz
    exact hz.2 _ (disjoint_right.mp ab (jb h))
  have m := masked_sum M jb ab (disjoint_empty_left B) z zj
  rw [emp,mul_one,union_empty] at m
  simp only [top,mul_assoc (arm M _ _ _),mul,detresp M hg ho hi ty ta tb,
    av_total M d,masked_sum M jb ab (disjoint_singleton_left.mpr yb) z zj,m,Pi.mul_apply,
    Pi.sub_apply,Pi.pow_apply,before]
  ring
end

noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
theorem av_sub (g h : X n → ℝ) :
    av M S A (g-h) = av M S A g - av M S A h := by
  funext; simp [av,total,mul_sub,sum_sub_distrib]

theorem shrink_cov (hg : Acyclic G) (ja : Disjoint J A) (ya : y ∉ A) (la : L ⊆ A)
    (s : DSep G J (A \ L) L) (k : ℕ) :
    covariance M y A J k = covariance M y L J k := by
  let Z := A \ L
  have zj : Disjoint Z J := ja.symm.mono_left sdiff_subset
  have zy : Disjoint Z {y} := disjoint_singleton_right.mpr (fun h => ya (mem_sdiff.mp h).1)
  have zl : Disjoint Z L := sdiff_disjoint
  have u : Z ∪ L = A := sdiff_union_of_subset la
  have p := obs M hg s zj.symm (ja.mono_right la) zl
  rw [sdiff_union_of_subset la] at p
  have f := Pfree M (dj zj zl)
  have g : Free Z (P M J L ^ k) := fun i v h => by simp only [Pi.pow_apply,f i v h]
  have split := av_split0 M zl.symm
  rw [union_comm L Z,u] at split
  have h := av_total M (dj zy zl)
  have q := av_total M (dj (dj zj zy) zl)
  rw [u] at q h
  rw [covariance,covariance,p,split,mul_comm _ (P M J L ^ k),av_mul M g,
    av_sub,mul_comm _ (P M J L),av_mul M f,q,h,mul_comm (P M J L),mul_comm (P M J L ^ k)]

theorem split_sep (ja : Disjoint J A) (ba : b ∉ A)
    (s : ∀ i ∈ J, DSep G {i} {b} A) : DSep G J {b} A := by
  have d := disjoint_singleton_left.mpr ba
  apply disjoint_active d
  intro i h r
  obtain ⟨j,hj,v⟩ := active_single ja h
  exact active_disjoint (disjoint_singleton_left.mpr (disjoint_left.mp ja hj)) d (s j hj) v r

theorem split_right (ja : Disjoint J A) (la : Disjoint L A)
    (s : ∀ i ∈ J, DSep G {i} L A) : DSep G J L A := by
  apply disjoint_active la
  intro i h r
  obtain ⟨j,hj,v⟩ := active_single ja h
  exact active_disjoint (disjoint_singleton_left.mpr (disjoint_left.mp ja hj)) la (s j hj) v r

theorem take_one (ja : Disjoint J A) (la : Disjoint L A)
    (s : DSep G J L A) (bj : b ∈ J) : DSep G {b} L A := by
  apply disjoint_active la
  intro i h r
  apply active_disjoint ja la s _ r
  intro p base step
  apply h p (by simpa using base b bj)
  exact fun c hc => step _ (anc_sub hc (union_subset_union (singleton_subset_iff.mpr bj) Subset.rfl))

theorem minimal_set (ja : Disjoint J A) :
    ∃ L ⊆ A, DSep G J (A \ L) L ∧
      ∀ v ∈ L, ∃ i ∈ J, ¬ DSep G {i} {v} (L.erase v) := by
  classical
  let L := A.filter (fun v => ∃ i ∈ J, ¬ DSep G {i} {v} (A \ {v}))
  have la : L ⊆ A := filter_subset _ _
  have h (b) (bj : b ∈ J) : DSep G {b} (A \ L) L := by
    apply blanket_sep (disjoint_left.mp ja bj) la
    intro v hv
    by_contra no
    exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,b,bj,no⟩)
  refine ⟨L,la,split_right (ja.mono_right la) sdiff_disjoint h,?_⟩
  intro v hv
  obtain ⟨i,hi,n⟩ := (mem_filter.mp hv).2
  exact ⟨i,hi,fun s => n (blanket_keep (disjoint_left.mp ja hi) la (h i hi) hv s)⟩

theorem isolate_sequence {ι : Type} [DecidableEq ι] (U : Finset ι) (d w : ι → ℝ)
    (eq : ∀ k : ℕ, ∑ i ∈ U, w i * d i ^ k = 0) (x : ι) (hx : x ∈ U)
    (diff : ∀ z ∈ U.erase x, d x ≠ d z) : w x = 0 := by
  suffices ∀ V : Finset ι, x ∉ V → (∀ i ∈ V, d x ≠ d i) →
      ∀ w : ι → ℝ, (∀ k : ℕ, ∑ i ∈ insert x V, w i * d i ^ k = 0) → w x = 0 by
    apply this (U.erase x) (notMem_erase _ _) diff w
    rwa [insert_erase hx]
  intro V
  induction V using Finset.induction_on with
  | empty => intro _ _ g p; simpa using p 0
  | @insert i V ne ih =>
    intro h a g p
    have b := a i (mem_insert_self _ _)
    apply (mul_eq_zero.mp (show g x * (d x-d i) = 0 from ?_)).resolve_right (sub_ne_zero.mpr b)
    apply ih (fun e => h (mem_insert_of_mem e)) (fun j hj => a _ (mem_insert_of_mem hj))
      (fun j => g j * (d j-d i))
    intro k
    have e : i ∉ insert x V := fun u => (mem_insert.mp u).elim (fun e => h (mem_insert.mpr (.inl e.symm))) ne
    have q : ∑ j ∈ insert x (insert i V), g j * (d j-d i) * d j ^ k = 0 := by
      rw [← show (∑ j ∈ insert x (insert i V), g j * d j ^ (k+1)) -
        (∑ j ∈ insert x (insert i V), g j * d j ^ k) * d i = 0 by rw [p,p,zero_mul,sub_zero]]
      rw [sum_mul,← sum_sub_distrib]
      exact sum_congr rfl fun j hj => by ring
    rw [insert_comm,sum_insert e,sub_self,mul_zero,zero_mul,zero_add] at q
    exact q
end

noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
def invert (b : Fin n) (x : X n) : X n :=
  fun i => if i = b then SetTools.flipBit (x i) else x i
theorem inv_inv (b : Fin n) (x : X n) : invert b (invert b x) = x := by
  funext i
  by_cases e : i = b
  · simp [invert,e,show ∀ a, SetTools.flipBit (SetTools.flipBit a) = a by decide]
  simp [invert,e]
def invModel (b : Fin n) : Net G where
  cpt i x v := M.cpt i (invert b x) (if i = b then SetTools.flipBit v else v)
  local_ i x z h := by rw [M.local_ i (invert b x) (invert b z) (fun k hk => by simp [invert,h k hk])]
  pos i x v := M.pos _ _ _
  norm i x := by
    have h := M.norm i (invert b x)
    by_cases e : i = b
    · rw [Fin.sum_univ_two] at h ⊢
      simpa [e,SetTools.flipBit,add_comm] using h
    simpa [e] using h
theorem invP (b : Fin n) (A U : Finset (Fin n)) (x : X n) :
    P (invModel M b) U A x = P M U A (invert b x) := by
  have h (S : Finset (Fin n)) :
      marg (invModel M b).joint S x = marg M.joint S (invert b x) := by
    rw [marg_eq_agree,marg_eq_agree]
    have a (u v : X n) (h : u ∈ agree S v) : invert b u ∈ agree S (invert b v) := by
      rw [mem_agree] at *
      intro i hi; simp only [invert,h i hi]
    exact sum_nbij' (invert b) (invert b) (fun _ => a _ _)
      (fun i hi => by simpa only [inv_inv] using a i _ hi)
      (fun i _ => inv_inv _ _) (fun i _ => inv_inv _ _) (fun _ _ => rfl)
  rw [P,P,cond,cond,h,h]

theorem erase_flip (ba : b ∉ A) (bj : b ∉ J) (x : X n) :
    P M J A x = P M (insert b J) A x + P (invModel M b) (insert b J) A x := by
  rw [invP]; simp only [P,cond,insert_union]
  have h (S : Finset (Fin n)) (bs : b ∉ S) : marg M.joint S (invert b x) = marg M.joint S x :=
    marg_congr _ _ fun i hi => ite_eq_right (ne_of_mem_of_not_mem hi bs)
  have a := sum_marg_insert M.joint (by simp [bj,ba] : b ∉ J ∪ A) x
  rw [Fin.sum_univ_two] at a
  have z : Function.update x b (SetTools.flipBit (x b)) = invert b x := by
    funext i; by_cases e : i = b <;> simp [e,invert]
  rw [h _ ba,← add_div,← a]
  rcases (show ∀ v : Bit, v = 0 ∨ v = 1 by decide) (x b) with e|e
  · rw [e] at z
    rw [← z,← e,Function.update_eq_self,e]; rfl
  rw [e] at z
  rw [← z,← e,Function.update_eq_self,e,add_comm]; rfl

theorem singleton_prob {x z : X n} (ja : Disjoint J A) (js : Disjoint J S) (bj : b ∈ J)
    (e : ∀ M : Net G, P M J A x = P M J S z) :
    ∀ M : Net G, P M {b} A x = P M {b} S z := by
  classical
  induction J using Finset.induction_on with
  | empty => simp at bj
  | @insert i J hi ih =>
    by_cases ib : i = b
    · subst i
      clear ih bj
      induction J using Finset.induction_on with
      | empty => exact e
      | @insert i J hi ih =>
        rw [insert_comm b] at ja js e
        have nb : b ≠ i := fun h => ‹b ∉ insert i J› (mem_insert.mpr (.inl h))
        obtain ⟨a,d⟩ := disjoint_insert_left.mp ja
        obtain ⟨s,q⟩ := disjoint_insert_left.mp js
        have h : b ∉ J := fun h => (by assumption : b ∉ insert i J) (mem_insert_of_mem h)
        exact ih h d q (fun M => by
          have n : i ∉ insert b J := by simp [Ne.symm nb]; assumption
          rw [erase_flip M a n,erase_flip M s n,e,e])
    obtain ⟨a,d⟩ := disjoint_insert_left.mp ja
    obtain ⟨s,q⟩ := disjoint_insert_left.mp js
    exact ih d q ((mem_insert.mp bj).resolve_left (Ne.symm ib)) fun M => by
      rw [erase_flip M a hi,erase_flip M s hi,e,e]
end
end Trials

/- When treatment is isolated the weights reduce to ordinary conditional
probabilities. First discard the unnecessary coordinates of A, then
separate the powers at the zero assignment. Relabeling binary states
turns the resulting equalities into independence tests. -/
namespace Trials
noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
theorem cov_sep (hg : Acyclic G) (ja : Disjoint J A) (ya : y ∉ A) (yj : y ∉ J)
    (cov : ∀ M : Net G, ∀ k : ℕ, covariance M y A J (2*k+1) = 0) :
    DSep G J {y} A := by
  obtain ⟨L,la,s,deps⟩ := minimal_set (G := G) ja
  have jl := ja.mono_right la
  have u := genMany (G := G) ((off L (nil _)).erase (nil _))
    (fun z M => P M J L (nil _) ≠ P M J L z)
    (by
      intro z _
      apply genLaw _ (fun p => mass p (J ∪ L) * marg p L z - marg p (J ∪ L) z * mass p L)
      · intro M; rw [P,cond,cond,ne_eq,div_eq_div_iff (SetTools.massPos M _ _) (SetTools.massPos M _ _),ne_eq,sub_eq_zero]; rfl
      exact fun M N => ((massPoly M N _).mul (margPoly M N _ z)).sub ((margPoly M N _ z).mul (massPoly M N _)))
    (by
      intro z hz
      by_contra no
      have eq : ∀ M : Net G, P M J L (nil _) = P M J L z :=
        fun M => Classical.byContradiction fun e => no ⟨M,e⟩
      apply ne_of_mem_erase hz
      funext v
      by_cases vl : v ∈ L
      · obtain ⟨i,ij,dep⟩ := deps _ vl
        by_contra h
        exact dep (distinguish hg (disjoint_left.mp jl ij) vl h (singleton_prob jl jl ij eq))
      have r := mem_of_mem_erase hz
      simp only [off,mem_filter] at r
      exact r.2 v vl)
  have fact (M : Net G) :
      P M (J ∪ {y}) L (nil _) - P M {y} L (nil _) * P M J L (nil _) = 0 := by
    refine ext_gen M _ u.1 u.2 (fun M =>
      P M (J ∪ {y}) L (nil _) - P M {y} L (nil _) * P M J L (nil _)) ?_ ?_
    · intro U V
      exact ⟨_,(regP U V _ _ _).sub ((regP U V _ _ _).mul (regP U V _ _ _)),
        by rw [atLine_zero],fun r h k => by rw [on_line _ _ _ ⟨h,k⟩]⟩
    intro U diff
    let W := fun z => before U L z *
      (P U (J ∪ {y}) L z - P U {y} L z * P U J L z) * P U J L z
    have eq (k : ℕ) :
        ∑ z ∈ off L (nil _), W z * (P U J L z ^ 2)^k = 0 := by
      have h := cov U k
      rw [shrink_cov U hg ja ya la s,covariance,av,total] at h
      refine Eq.trans (sum_congr rfl fun z hz => ?_) h
      simp only [W,before,Pi.mul_apply,Pi.sub_apply,Pi.pow_apply]
      ring
    have e := isolate_sequence _ (fun z => P U J L z ^ 2) W eq (nil _) (by simp [off])
      (fun z hz h => diff z hz (by nlinarith [Ppos U J L z,Ppos U J L (nil _)]))
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (Ppos U J L _).ne')).resolve_left (Ppos U L ∅ _).ne'
  have jl' : Disjoint J ({y} ∪ L) := by simp [yj,jl]
  have eq (M : Net G) : P M J ({y} ∪ L) (nil _) = P M J L (nil _) := by
    have e := fact M
    rw [union_comm J,Pchain M {y} J,Pi.mul_apply,sub_eq_zero] at e
    exact mul_left_cancel₀ (Ppos M {y} L _).ne' e
  apply split_sep ja ya
  intro b bj
  apply extend_sep (disjoint_left.mp ja bj) ya la (take_one jl sdiff_disjoint s bj)
  apply complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  obtain rfl := mem_singleton.mp hj
  exact cross_cond M (singleton_prob jl' jl bj eq M)

theorem proxy (hg : Acyclic G) (bind : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (e : l ∈ G j) (hj : j ∈ R 3)
    (lb : l ∉ R 3) (clean : Clean M l t (R 2) (R 3) (massAt M l (R 3) (nil _))) :
    DSep (SetTools.isolate G t) (blanket G l (R 3)) {y} (R 2) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart bind
  have sub := SetTools.isolate_sub G t
  have a := SetTools.acyclic_subgraph hg sub
  have jb : blanket G l (R 3) ⊆ R 3 := filter_subset _ _
  apply cov_sep a (ab.symm.mono_left jb) ya (mt (@jb y) yb)
  intro U k
  rw [← cov_eq U a (show ∀ i, t ∉ SetTools.isolate G t i by
    intro i; unfold SetTools.isolate; split <;> simp) (by simp [SetTools.isolate]) ty ta tb yb ab jb]
  exact masked_zero M (U.lift sub) hg bind hv e hj lb rfl clean k
end
end Trials

/- Construct the auxiliary model for Clean. For each conditioning
assignment we need a strict inequality of two conditional probabilities.
If equality held identically, flipping and summing out coordinates
would imply a separation by binary completeness. -/
namespace Trials
noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
theorem at_mem (h : l ∈ S) (z : X n) : massAt M l S z = flag (z l) := by
  have a : marg (M.joint * pay (y := l) flag) S z = marg M.joint S z * flag (z l) := by
    rw [marg_eq_agree,marg_eq_agree,sum_mul]
    apply sum_congr rfl
    intro i hi
    simp only [Pi.mul_apply,pay,mem_agree.mp hi l h]
  rw [massAt,a,mul_div_cancel_left₀ _ (SetTools.massPos M _ _)]
theorem at_out (h : l ∉ S) (z : X n) :
    massAt M l S z = P M {l} S (Function.update z l 0) := by
  let v := Function.update z l 0
  have a (f : Law (Fin n)) : marg f S z = marg f S v :=
    marg_congr _ _ fun i hi => (Function.update_of_ne (ne_of_mem_of_not_mem hi h) _ _).symm
  rw [massAt,a,a]
  exact at_zero M _ _ v (by simp [v])

theorem under_one (h : l ∉ S) :
    massAt M l S (nil _) < 1 := by
  have a := sum_marg_insert M.joint h (nil _)
  rw [Fin.sum_univ_two,show Function.update (nil _) l 0 = nil _ from Function.update_eq_self ..] at a
  rw [at_zero M _ _ _ rfl,P,cond,singleton_union,div_lt_iff₀ (positive_margin M _ _),one_mul,← a]
  exact lt_add_of_pos_right _ (positive_margin ..)

theorem flip_out (b : Fin n) (hb : b ∉ S) (bl : b ≠ l) (x : X n) :
    P (invModel M b) {l} S x = P M {l} S x := by
  rw [invP]
  exact cond_congr _ _ _ fun i hi => ite_eq_right (ne_of_mem_of_not_mem hi (by simp [hb,bl]))

theorem peel (lb : l ∉ B) (dis : Disjoint S B) (ls : l ∉ S)
    (z : X n) (f : Net G → ℝ)
    (ind : ∀ i ∈ S, ∀ M : Net G, f (invModel M i) = f M)
    (h : ∀ M : Net G, P M {l} (S ∪ B) z = f M) :
    ∀ M : Net G, P M {l} B z = f M := by
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert i S hi ih =>
    obtain ⟨ib,d⟩ := disjoint_insert_left.mp dis
    have n : i ≠ l := fun e => ls (mem_insert.mpr (.inl e.symm))
    have u : i ∉ S ∪ B := by simp [hi,ib]
    apply ih d (fun h => ls (mem_insert_of_mem h)) (fun _ h => ind _ (mem_insert_of_mem h))
    intro U
    have k (U : Net G) :
        P U (insert i {l}) (S ∪ B) z = P U {i} (S ∪ B) z * f U := by
      rw [← singleton_union,Pchain,Pi.mul_apply,singleton_union,← insert_union,h U]
    have p : P U {i} (S ∪ B) z + P (invModel U i) {i} (S ∪ B) z = 1 := by
      have eq := erase_flip U u (notMem_empty i) z
      rw [P,cond,empty_union,div_self (SetTools.massPos U _ _)] at eq
      exact eq.symm
    rw [erase_flip U u (by simpa using n : i ∉ ({l} : Finset _)) z,k,k,ind _ (mem_insert_self _ _),
      ← add_mul,p,one_mul]

def gap (l : Fin n) (B S : Finset (Fin n)) (z : X n) (M : Net G) :=
  massAt M l S z ≠ massAt M l B (nil _)
theorem can_gap (hg : Acyclic G) (lb : l ∉ B) (d : Disjoint S B)
    (dep : ¬DSep G {l} S B) (z : X n) :
    Generic G (gap l B (S ∪ B) z) ∧ ∃ M : Net G, gap l B (S ∪ B) z M := by
  by_cases h : l ∈ S
  · have all (M : Net G) : gap l B (S ∪ B) z M := by
      rw [gap,at_mem M (mem_union_left _ h)]
      unfold flag; split
      · exact (under_one M lb).ne'
      rw [at_zero M _ _ _ rfl]
      exact (Ppos M _ _ _).ne
    exact ⟨fun U V => ⟨_,const 1,by simp [all]⟩,fair _,all _⟩
  have e (M : Net G) : gap l B (S ∪ B) z M ↔
      P M {l} (S ∪ B) (Function.update z l 0) ≠ P M {l} B (nil _) := by
    rw [gap,at_out M (by simp [h,lb] : l ∉ S ∪ B),at_zero M _ _ _ rfl]
  let x := Function.update z l 0
  refine ⟨genLaw _ (fun p => marg p ({l} ∪ (S ∪ B)) x * mass p B - mass p ({l} ∪ B) * marg p (S ∪ B) x)
    ?_ (fun U V => ((margPoly U V _ x).mul (massPoly U V _)).sub ((massPoly U V _).mul (margPoly U V _ x))),?_⟩
  · intro U; rw [e,P,P,cond,cond,ne_eq,div_eq_div_iff (SetTools.massPos U _ _) (SetTools.massPos U _ _),ne_eq,sub_eq_zero]; rfl
  by_contra no
  have q : ∀ M : Net G, P M {l} (S ∪ B) x = P M {l} B (nil _) :=
    fun M => Classical.byContradiction fun b => no ⟨M,(e M).mpr b⟩
  have a (i) (hi : i ∈ S) (M : Net G) := flip_out M i (disjoint_left.mp d hi)
    (ne_of_mem_of_not_mem hi h) (nil _)
  have f := peel lb d h x (fun M => P M {l} B (nil _)) a q
  apply dep
  apply DSep.symm
  apply split_sep d lb
  intro b hb
  have g := peel (by simp [ne_of_mem_of_not_mem hb h |>.symm,lb] : l ∉ {b} ∪ B)
    (dj (by simp) (d.mono_left (erase_subset b S))) (fun e => h (mem_of_mem_erase e))
    x (fun M => P M {l} B (nil _)) (fun _ hi => a _ (mem_of_mem_erase hi))
    (by rw [← union_assoc,union_comm _ {b},singleton_union,insert_erase hb]; exact q)
  apply DSep.symm
  apply complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  obtain rfl := mem_singleton.mp hj
  have u (Z : Finset (Fin n)) (M : Net G) (A : Finset (Fin n)) (w : X n) :
      ∃ N : Net G, P N {i} ({j} ∪ A) w = P M {i} ({j} ∪ A) (fun k => if k ∈ Z then SetTools.flipBit (w k) else w k) ∧
      P N {i} A w = P M {i} A (fun k => if k ∈ Z then SetTools.flipBit (w k) else w k) := by
    induction Z using Finset.induction_on generalizing w with
    | empty => exact ⟨M,by simp⟩
    | @insert k Z hk ih =>
      obtain ⟨N,v,r⟩ := ih (invert k w)
      refine ⟨invModel N k,?_⟩
      have eq : (fun a => if a ∈ Z then SetTools.flipBit (invert k w a) else invert k w a) =
          fun a => if a ∈ insert k Z then SetTools.flipBit (w a) else w a := by
        funext a; by_cases ak : a = k <;> simp [invert,ak,hk]
      rw [invP,invP,v,r,eq]; exact ⟨rfl,rfl⟩
  obtain ⟨N,r,s⟩ := u (univ.filter (fun i => x i ≠ 0)) M B x
  have nil' : (fun k => if k ∈ univ.filter (fun i => x i ≠ 0) then SetTools.flipBit (x k) else x k) = nil _ := by
    funext k; rcases (show ∀ a : Bit, a = 0 ∨ a = 1 by decide) (x k) with v|v <;> simp [v,nil,SetTools.flipBit]
  rw [nil'] at r s
  exact cross_cond M (r.symm.trans ((g N).trans ((f N).symm.trans s)))
end

noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
theorem masked_bit (lb : l ∉ B) (jb : J ⊆ B) (ab : Disjoint A B) :
    av M B A (mark J * massAt M l (A ∪ B)) (nil _) =
      P M J A (nil _) * massAt M l (A ∪ J) (nil _) := by
  have eq : av M B A (mark J) (nil _) = P M J A (nil _) := by
    have m := masked_sum M jb ab (disjoint_empty_left B) (nil _) (fun _ _ => rfl)
    have h : P M ∅ (B ∪ A) = 1 := by
      funext z; rw [P,cond,empty_union,div_self (SetTools.massPos M _ z)]; rfl
    rwa [h,mul_one,union_empty] at m
  by_cases la : l ∈ A
  · rw [at_mem M (mem_union_left _ la),show flag (nil (Fin n) l) = 1 by rfl,mul_one,← eq]
    rw [av,av,total,total]
    apply sum_congr rfl
    intro i hi
    simp only [off,mem_filter] at hi
    rw [Pi.mul_apply,Pi.mul_apply,at_mem M (mem_union_left _ la),hi.2 _ lb]
    exact congrArg (_ * ·) (mul_one _)
  rw [at_zero M l _ _ rfl,union_comm A J]
  have r := masked_sum M jb ab (disjoint_singleton_left.mpr lb) (nil _) (fun _ _ => rfl)
  rw [Pchain M J {l},Pi.mul_apply] at r
  refine Eq.trans ?_ r
  rw [av,av,total,total]
  refine sum_congr rfl fun i hi => ?_
  simp only [off,mem_filter] at hi
  rw [Pi.mul_apply,Pi.mul_apply,at_zero M l _ i (hi.2 _ lb),union_comm A B]
  rfl

theorem mid_eq (hg : Acyclic G) (lb : l ∉ B) (tb : t ∉ B) (ab : Disjoint A B)
    (jb : J ⊆ B) (s : DSep G {l} (B \ J) J)
    (q : DSep G (insert t {l}) (B \ J) J)
    (diff : ∀ z ∈ (off J (nil _)).erase (nil _), Different J l z M) :
    let x := nil (Fin n)
    let p := massAt M l B x
    mid M l t A B p x =
    P M {t} B x * (massAt M l (insert t B) x - p) *
      (P M J A x * massAt M l (A ∪ J) x - P M J A x * p) := by
  let x := nil (Fin n)
  let p := massAt M l B x
  have ts := take_one (by simp [mt (@jb t) tb,mt (@jb l) lb] : Disjoint (insert t {l}) J)
    sdiff_disjoint q (mem_insert_self _ _)
  have same (V : Finset (Fin n)) (vt : t ∈ V) (vb : Disjoint V B)
      (e : DSep G V (B \ J) J) (z : X n) (hz : z ∈ off B x) (h : ∀ i ∈ J, z i = 0) :
      P M V B z = P M V B x := by
    have k := obs M hg e (vb.mono_right sdiff_subset) (vb.mono_right jb) sdiff_disjoint
    rw [sdiff_union_of_subset jb] at k
    rw [k]
    simp only [off,mem_filter] at hz
    exact cond_congr _ _ _ fun i hi => (mem_union.mp hi).elim
      (fun hi => hz.2 i (disjoint_left.mp vb hi)) (h i)
  have d := masked_bit M lb jb ab
  have v := masked_sum M jb ab (disjoint_empty_left B) (nil _) (fun _ _ => rfl)
  have u : P M ∅ (B ∪ A) = 1 := by
    funext z; rw [P,cond,empty_union,div_self (SetTools.massPos M _ z)]; rfl
  rw [u,mul_one,union_empty] at v
  dsimp only
  rw [← d,← v,av,av,total,total,mid]
  simp only [avg,sum_mul,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [kick,if_congr (match_key M hg lb jb s diff z) rfl rfl]
  simp only [Pi.mul_apply,mark]
  split
  next h =>
    have pt := same _ (mem_singleton_self _) (disjoint_singleton_left.mpr tb) ts z hz h
    have qt := same _ (mem_insert_self _ _) (by simp [tb,lb]) q z hz h
    have zt : massAt M l (insert t B) z = massAt M l (insert t B) x := by
      have zl : z l = 0 := by simp only [off,mem_filter] at hz; exact hz.2 _ lb
      rw [at_zero M _ _ _ zl,at_zero M _ _ x rfl]
      rw [← singleton_union t,Pchain M {t} {l},Pi.mul_apply,Pi.mul_apply,pt] at qt
      exact mul_left_cancel₀ (Ppos M _ _ _).ne' qt
    rw [arm,pt,zt]; unfold x; ring
  ring
end

noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
theorem exists_clean (hg : Acyclic G) (lb : l ∉ B) (tb : t ∉ B) (ab : Disjoint A B)
    (ht : ¬ DSep G {l} {t} B) (ha : ¬ DSep G {l} A B)
    (sub : DSep G (insert t {l}) (B \ blanket G l B) (blanket G l B)) :
    ∃ M : Net G, Clean M l t A B (massAt M l B (nil _)) := by
  let J := blanket G l B
  obtain ⟨jb,s,p,q⟩ := cover hg lb (rfl : J = _)
  have aj : ¬ DSep G {l} A J := by
    intro d
    apply ha
    apply DSep.symm
    apply split_sep ab lb
    intro i hi
    exact (extend_sep lb (disjoint_left.mp ab hi) jb s
      (take_one (ab.mono_right jb) (disjoint_singleton_left.mpr (mt (@jb l) lb)) d.symm hi).symm).symm
  have d : Disjoint (insert t A) B := disjoint_insert_left.mpr ⟨tb,ab⟩
  have k : ¬ DSep G {l} (insert t A) B :=
    fun e => ht (take_one d (disjoint_singleton_left.mpr lb) e.symm (mem_insert_self _ _)).symm
  have many := genMany (univ : Finset (X n)) (gap (G := G) l B (insert t A ∪ B))
    (fun z _ => (can_gap hg lb d k z).1) (fun z _ => (can_gap hg lb d k z).2)
  have a := can_gap hg (mt (@jb l) lb) (ab.mono_right jb) aj (nil _)
  have b := can_gap hg lb (disjoint_singleton_left.mpr tb) ht (nil _)
  obtain ⟨M,⟨diff,all⟩,u,v⟩ := meet (genAnd p many.1) (genAnd a.1 b.1)
    (meet p many.1 q many.2) (meet a.1 b.1 a.2 b.2)
  refine ⟨M, fun z hz i hi => by simpa only [gap,insert_union] using all i (mem_univ i),?_⟩
  have h := obs M hg s (by simp [lb]) (disjoint_singleton_left.mpr (mt (@jb l) lb)) sdiff_disjoint
  rw [sdiff_union_of_subset jb] at h
  have eq : massAt M l B (nil _) = massAt M l J (nil _) := by rw [at_zero M _ _ _ rfl,at_zero M _ J _ rfl,h]
  rw [mid_eq M hg lb tb ab jb s sub diff,← mul_sub]
  rw [gap,singleton_union] at v
  exact mul_ne_zero (mul_ne_zero (Ppos M _ _ _).ne' (sub_ne_zero.mpr v))
    (mul_ne_zero (Ppos M _ _ _).ne' (sub_ne_zero.mpr (by rw [eq]; exact u)))

theorem reflex (hg : Acyclic G) (lb : l ∉ B) : ¬ DSep G {l} {l} B := by
  intro e
  have d := disjoint_singleton_left.mpr lb
  exact active_disjoint d d e (active_of_mem (mem_singleton_self _))
    (active_of_mem (mem_singleton_self _))

theorem clean_direct (hg : Acyclic G) (tb : t ∉ B) (ab : Disjoint A B)
    (ha : ¬ DSep G {t} A B) :
    ∃ M : Net G, Clean M t t A B (massAt M t B (nil _)) := by
  apply exists_clean hg tb tb ab (reflex hg tb) ha
  rw [insert_eq_of_mem (mem_singleton_self _)]
  exact (cover hg tb rfl).2.1
end
end Trials

/- Keep the treatment weight when Y ignores T given A and B and the
weight only reads J within B. The selected probability now carries
the reciprocal of the normalizer. Both the normalizer and weighted
average are unchanged by relabeling any coordinate in J. -/
namespace Trials
noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
def rev (t : Fin n) (A J : Finset (Fin n)) := (av M J A (P M {t} J))⁻¹
def hit (t : Fin n) (A J : Finset (Fin n)) := P M J A * rev M t A J
def err (t y : Fin n) (A J : Finset (Fin n)) :=
  P M (J ∪ {y}) A - hit M t A J * weightedY M t y A J
def bias (t y : Fin n) (A J : Finset (Fin n)) (k : ℕ) :=
  av M A ∅ ((rev M t A J * hit M t A J ^ k) * err M t y A J) (nil _)

theorem bias_shrink (hg : Acyclic G) (ta : t ∉ A) (ya : y ∉ A)
    (aj : Disjoint A J) (la : L ⊆ A) (sep : DSep G J (A \ L) L) (k : ℕ) :
    bias M t y A J k = bias M t y L J k := by
  let Z := A \ L
  have tz : t ∉ Z := fun h => ta (mem_sdiff.mp h).1
  have yz : y ∉ Z := fun h => ya (mem_sdiff.mp h).1
  have zj : Disjoint Z J := aj.mono_left sdiff_subset
  have zl : Disjoint Z L := sdiff_disjoint
  have jl : Disjoint J L := aj.symm.mono_right la
  have e := obs M hg sep zj.symm jl zl
  have spl : Z ∪ L = A := sdiff_union_of_subset la
  rw [sdiff_union_of_subset la] at e
  have eqn : av M Z L (weightedY M t y A J) = weightedY M t y L J := by
    have f := collapse_num M tz yz (dj zj zl)
    rw [union_assoc J Z L,spl,union_comm J Z,av_split M (dj zj.symm jl),spl] at f
    exact f
  have hf : Free Z (av M J L (P M {t} J)) := av_free M (dj zj zl) (Pfree M (dj (by simpa using tz) zj))
  have hi : Free Z (rev M t L J) := fun x w hw => congrArg Inv.inv (hf x w hw)
  have hp := Pfree M (dj zj zl)
  have hh : Free Z (hit M t L J) := fun x w hw => congrArg₂ (· * ·) (hp x w hw) (hi x w hw)
  have f : Free Z (rev M t L J * hit M t L J ^ k) := by
    intro i x h; simp only [Pi.mul_apply,Pi.pow_apply,hi i x h,hh i x h]
  have er : rev M t A J = rev M t L J := by rw [rev,rev,av_change M e]
  have eh : hit M t A J = hit M t L J := by rw [hit,hit,er,e]
  have ej := av_total M (dj (dj zj (disjoint_singleton_right.mpr yz)) zl)
  rw [spl] at ej
  have split := av_split0 M zl.symm
  rw [union_comm L Z,spl] at split
  rw [bias,bias,err,err,er,eh,split,av_mul M f,av_sub,av_mul M hh,eqn,ej]

theorem bias_eq (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (yb : y ∉ B)
    (ab : Disjoint A B) (ty : t ≠ y) (ya : y ∉ A)
    (yt : DSep G {y} {t} (A ∪ B))
    (jb : J ⊆ B) (tj : DSep G {t} (B \ J) J) (k : ℕ) :
    masked M t y A B J k = P M {t} J (nil _) ^ (k+1) * bias M t y A J k := by
  have tj' : t ∉ J := fun h => tb (jb h)
  have tz : t ∉ B \ J := fun h => tb (mem_sdiff.mp h).1
  have zj : Disjoint (B \ J) J := sdiff_disjoint
  have za : Disjoint (B \ J) A := ab.symm.mono_left sdiff_subset
  have e := obs M hg tj (by simpa using tz) (by simpa using tj') zj
  rw [sdiff_union_of_subset jb] at e
  have split : J ∪ (B \ J) = B := by rw [union_comm,sdiff_union_of_subset jb]
  have dene := av_split M (dj zj za) (P M {t} J)
  rw [split,av_const M (dj zj za) (Pfree M (dj (by simpa using tz) zj))] at dene
  have d : den M t A B = av M J A (P M {t} J) :=
    (congrArg (av M B A) e).trans dene
  have m : top M t y A B / den M t A B = weightedY M t y A J / av M J A (P M {t} J) := by
    rw [← shrink_B M hg ta tb yb ab ty ya yt jb tj,ratio,num,av,av,← mul_assoc]
    rfl
  have yr : resp M t y A B = P M {y} (B ∪ A) := by
    rw [union_comm B A]
    exact obs M hg yt (by simp [ty.symm]) (by simp [ya,yb]) (by simp [ta,tb])
  let p := P M {t} J (nil _)
  unfold masked bias
  dsimp only
  rw [av,total,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  simp only [off,mem_filter] at hz
  have zj (i) (h : i ∈ J) : z i = 0 := hz.2 _ (disjoint_right.mp ab (jb h))
  have trans (f : X n → ℝ) : avg B (arm M t A B * mark J * f) z =
      p * av M B A (mark J * f) z := by
    rw [avg,av,total,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simp only [Pi.mul_apply,arm,mark,e]
    split
    next h =>
      have a : P M {t} J i = p := by
        simp only [off,mem_filter] at hi
        apply cond_congr
        intro j hj
        rcases mem_union.mp hj with u|u
        · obtain rfl := mem_singleton.mp u
          exact (hi.2 _ tb).trans (hz.2 _ ta)
        exact h _ u
      rw [a]; ring
    ring
  have v := trans (P M ∅ (B ∪ A))
  rw [masked_sum M jb ab (disjoint_empty_left B) z zj,union_empty,
    show P M ∅ (B ∪ A) = 1 by
      funext i; rw [P,cond,empty_union,div_self (SetTools.massPos M _ i)]; rfl,mul_one] at v
  rw [yr,trans,masked_sum M jb ab (disjoint_singleton_left.mpr yb) z zj,v,
    show top M t y A B z / den M t A B z = _ from congrFun m z,d]
  simp only [Pi.mul_apply,Pi.div_apply,Pi.pow_apply,Pi.sub_apply,err,hit,rev,Pi.inv_apply,
    div_eq_mul_inv,before,mul_pow,pow_succ,p]
  ring
end

noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
theorem erase_eq_flip (f g : Net G → ℝ) (x z : X n)
    (ja : Disjoint J A) (js : Disjoint J S)
    (fi : ∀ b ∈ J, ∀ M : Net G, f (invModel M b) = f M)
    (gi : ∀ b ∈ J, ∀ M : Net G, g (invModel M b) = g M)
    (eq : ∀ M : Net G, P M J A x * f M = P M J S z * g M) (M : Net G) :
    f M = g M := by
  induction J using Finset.induction_on with
  | empty =>
    have e := eq M
    simpa [P,cond,div_self (SetTools.massPos M _ _)] using e
  | @insert b J hj ih =>
    obtain ⟨ba,d⟩ := disjoint_insert_left.mp ja
    obtain ⟨bs,u⟩ := disjoint_insert_left.mp js
    apply ih d u (fun _ h => fi _ (mem_insert_of_mem h)) (fun _ h => gi _ (mem_insert_of_mem h))
    intro V
    have e := eq (invModel V b)
    rw [fi _ (mem_insert_self _ _),gi _ (mem_insert_self _ _)] at e
    rw [erase_flip V ba hj,erase_flip V bs hj,add_mul,add_mul,eq,e]

theorem inv_av (bj : b ∈ J) (f : Net G → X n → ℝ)
    (eq : ∀ M : Net G, ∀ w, f (invModel M b) w = f M (invert b w)) (z : X n) :
    av (invModel M b) J A (f (invModel M b)) z = av M J A (f M) z := by
  have a (i : X n) (hi : i ∈ off J z) : invert b i ∈ off J z := by
    simp only [off,mem_filter] at *
    exact ⟨mem_univ _,fun j hj => (ite_eq_right (ne_of_mem_of_not_mem bj hj).symm).trans (hi.2 j hj)⟩
  exact sum_nbij' (invert b) (invert b) a a (fun _ _ => inv_inv _ _) (fun _ _ => inv_inv _ _)
    (fun i _ => congrArg₂ (· * ·) (invP M _ _ _ _) (eq M i))

theorem inv_rev (bj : b ∈ J) (z : X n) :
    rev (invModel M b) t A J z = rev M t A J z :=
  congrArg Inv.inv (inv_av M bj (fun M => P M {t} J) (fun M i => invP M _ _ _ _) _)
theorem inv_weighted (bj : b ∈ J) (z : X n) :
    weightedY (invModel M b) t y A J z = weightedY M t y A J z :=
  inv_av M bj (fun M => P M {t} J * P M {y} (J ∪ A)) (fun U w =>
    congrArg₂ (· * ·) (invP U _ _ _ _) (invP U _ _ _ _)) _
theorem rev_pos (z : X n) : 0 < rev M t A J z :=
  inv_pos.mpr (av_pos M _ _ (Ppos M _ _) _)
theorem hit_pos (z : X n) : 0 < hit M t A J z :=
  mul_pos (Ppos M _ _ _) (rev_pos M _)

theorem reg_gen (f : Net G → ℝ)
    (r : ∀ M N : Net G, Reg unitLine 0 (fun s => f (atLine M N s))) :
    Generic G (fun M => f M ≠ 0) := by
  intro U V
  obtain ⟨p,q,u,v,h⟩ := r U V
  have a (s) (hs : s ∈ unitLine) : f (atLine U V s) ≠ 0 ↔ p s ≠ 0 := by
    rw [← (h s (.inl hs)).2,mul_ne_zero_iff,and_iff_left (h s (.inl hs)).1]
  refine ⟨_,u,fun s hs he => by simpa only [on_line U V s ⟨hs,he⟩] using a s ⟨hs,he⟩,
    by simpa only [atLine_zero] using a 0 ⟨le_rfl,zero_le_one⟩,?_⟩
  have e : atLine U V 1 = V := by simp [atLine,along,SetTools.blend]
  simpa only [e] using a 1 ⟨zero_le_one,le_rfl⟩

theorem reg_rev (t : Fin n) (A J : Finset (Fin n)) (z : X n) :
    Reg unitLine 0 (fun s => rev (atLine M N s) t A J z) := by
  simp only [rev,Pi.inv_apply,← one_div]
  exact (rc 1).div (rsum _ _ fun i _ => (regP M N _ _ _).mul (regP M N _ _ _))
    (fun s _ => (av_pos _ _ _ (Ppos _ _ _) _).ne')
theorem reg_hit (t : Fin n) (A J : Finset (Fin n)) (z : X n) :
    Reg unitLine 0 (fun s => hit (atLine M N s) t A J z) :=
  (regP M N J A z).mul (reg_rev M N t A J z)

theorem reg_err (t y : Fin n) (A J : Finset (Fin n)) (z : X n) :
    Reg unitLine 0 (fun s => err (atLine M N s) t y A J z) :=
  (regP M N _ _ _).sub ((reg_hit M N _ _ _ _).mul (rsum _ _ fun i _ =>
    (regP M N _ _ _).mul ((regP M N _ _ _).mul (regP M N _ _ _))))
end

noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
theorem bias_sep (hg : Acyclic G) (ja : Disjoint J A) (ya : y ∉ A) (yj : y ∉ J) (ta : t ∉ A)
    (cov : ∀ M : Net G, ∀ k : ℕ, bias M t y A J (2*k+1) = 0) :
    DSep G J {y} A := by
  obtain ⟨L,la,s,deps⟩ := minimal_set (G := G) ja
  have jl := ja.mono_right la
  let x := nil (Fin n)
  have u := genMany (G := G) ((off L x).erase x)
    (fun z M => hit M t L J x - hit M t L J z ≠ 0)
    (fun z _ => reg_gen _ (fun U V => (reg_hit U V _ _ _ _).sub (reg_hit U V _ _ _ _)))
    (by
      intro z hz
      by_contra no
      have h : ∀ M : Net G, hit M t L J x = hit M t L J z :=
        fun M => sub_eq_zero.mp (Classical.byContradiction fun e => no ⟨M,e⟩)
      have eq (M : Net G) : P M J L x = P M J L z := by
        have e := erase_eq_flip (G := G) (fun M => rev M t L J x) (fun M => rev M t L J z)
          x z jl jl (fun _ hb M => inv_rev M hb x) (fun _ hb M => inv_rev M hb z) h M
        have a := h M
        simp only [hit,Pi.mul_apply,e] at a
        exact mul_right_cancel₀ (rev_pos M z).ne' a
      apply ne_of_mem_erase hz
      funext v
      by_cases vl : v ∈ L
      · obtain ⟨i,ij,dep⟩ := deps _ vl
        by_contra d
        exact dep (distinguish hg (disjoint_left.mp jl ij) vl d (singleton_prob jl jl ij eq))
      have r := mem_of_mem_erase hz
      simp only [off,mem_filter] at r
      exact r.2 v vl)
  have fact (M : Net G) : err M t y L J x = 0 := by
    refine ext_gen M _ u.1 u.2 (fun M => err M t y L J x) ?_ ?_
    · intro U V
      exact ⟨_,reg_err U V t y L J x,by rw [atLine_zero],fun r h k => by rw [on_line _ _ _ ⟨h,k⟩]⟩
    intro U diff
    let W := fun z => before U L z * (rev U t L J z * hit U t L J z) * err U t y L J z
    have eq (k : ℕ) :
        ∑ z ∈ off L x, W z * (hit U t L J z ^ 2)^k = 0 := by
      have h := cov U k
      rw [bias_shrink U hg ta ya ja.symm la s,bias,av,total] at h
      refine Eq.trans (sum_congr rfl fun z hz => ?_) h
      simp only [W,before,Pi.mul_apply,Pi.pow_apply,x]
      ring
    have e := isolate_sequence _ (fun z => hit U t L J z ^ 2) W eq x (by simp [off])
      (fun z hz h => diff z hz (sub_eq_zero.mpr (by nlinarith [hit_pos (t := t) (A := L) (J := J) U z, hit_pos (t := t) (A := L) (J := J) U x])))
    exact (mul_eq_zero.mp e).resolve_left
      (mul_ne_zero (Ppos U L ∅ _).ne' (mul_ne_zero (rev_pos U x).ne' (hit_pos U x).ne'))
  have jl' : Disjoint J ({y} ∪ L) := by simp [yj,jl]
  let f (M : Net G) := rev M t L J x * weightedY M t y L J x
  have ah (M : Net G) : P M J ({y} ∪ L) x * P M {y} L x = P M J L x * f M := by
    have d := fact M
    rw [err,Pi.sub_apply,sub_eq_zero,union_comm J,Pchain M {y} J,Pi.mul_apply,
      Pi.mul_apply,hit,Pi.mul_apply,mul_assoc] at d
    rw [mul_comm]; exact d
  have eq (M : Net G) : P M J ({y} ∪ L) x = P M J L x := by
    have a := erase_eq_flip (fun M => P M {y} L x) f x x jl' jl
      (fun b hb M => flip_out M b (disjoint_left.mp jl hb) (ne_of_mem_of_not_mem hb yj) x)
      (fun b hb M => congrArg₂ (· * ·) (inv_rev M hb x) (inv_weighted M hb x)) ah M
    have h := ah M
    rw [← a] at h
    exact mul_right_cancel₀ (Ppos M _ _ _).ne' h
  apply split_sep ja ya
  intro b bj
  apply extend_sep (disjoint_left.mp ja bj) ya la (take_one jl sdiff_disjoint s bj)
  apply complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  obtain rfl := mem_singleton.mp hj
  exact cross_cond M (singleton_prob jl' jl bj eq M)

theorem full_proxy (hg : Acyclic G) (bind : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (e : l ∈ G j) (hj : j ∈ R 3)
    (lb : l ∉ R 3) (Jb : J = blanket G l (R 3))
    (clean : Clean M l t (R 2) (R 3) (massAt M l (R 3) (nil _)))
    (sub : K.Sub G) (yt : DSep K {y} {t} (R 2 ∪ R 3)) (tj : DSep K {t} (R 3 \ J) J) :
    DSep K J {y} (R 2) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart bind
  have jb := (cover hg lb Jb).1
  have hk := SetTools.acyclic_subgraph hg sub
  apply bias_sep hk (ab.symm.mono_left jb) ya (mt (@jb y) yb) ta
  intro U k
  have h : masked U t y (R 2) (R 3) J (2*k+1) = 0 :=
    masked_zero M (U.lift sub) hg bind hv e hj lb Jb clean k
  rw [bias_eq U hk ta tb yb ab ty ya yt jb tj] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (Ppos U _ _ _).ne')
end
end Trials

/- Delete the edge from treatment to the outcome. The separation in
the graph with treatment isolated excludes contact with the outcome
through J. The earlier witness tests exclude the other contacts. -/
namespace Trials
noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
variable {u v : Fin n}
theorem sep_no_link (sub : J ⊆ B) (sep : DSep G {t} (B \ J) J) (tv : t ∉ B)
    (hu : Linked G t B u) (p : Reaches (under G B) u v) (hv : v ∈ B \ J) : False := by
  obtain ⟨P,pt,neg,cl⟩ := moral_region _ sep
  rw [union_assoc,sdiff_union_of_subset sub,singleton_union] at cl
  have pu : P u := hu P (pt _ (mem_singleton_self _) (fun e => tv (sub e))) (by
    intro c hc i hi ni j hj nj
    exact ⟨cl _ hc _ hi (mt (@sub i) ni) _ hj (mt (@sub j) nj),
      cl _ hc _ hj (mt (@sub j) nj) _ hi (mt (@sub i) ni)⟩)
  have go (i) (q : Reaches (under G B) u i) (hi : i ∈ ancestors G (insert t B))
      (nj : i ∉ J) : P i := by
    induction q with
    | refl => exact pu
    | tail q e ih =>
      obtain ⟨e,nb⟩ := mem_sdiff.mp e
      have h := fun h => nb (sub h)
      exact cl _ hi _ (mem_insert_of_mem e) h _ (mem_insert_self _ _) nj (ih (paClosed _ _ hi e) h)
  exact neg _ hv (mem_sdiff.mp hv).2 (go v p (ancSelf _ _ (mem_insert_of_mem (mem_sdiff.mp hv).1))
    (mem_sdiff.mp hv).2)

theorem under_up (ta : t ∉ A) (tb : t ∉ B) (d : Disjoint A B)
    (h : u ∈ ancestors (under G (insert t B)) A) :
    Active (SetTools.isolate G t) A B u := by
  apply active_isolate tb ta
  apply active_up d
  rwa [show under (under G {t}) B = under G (insert t B) by
    funext i; ext k; simp [under]; tauto]

theorem weak_contact (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (sub : J ⊆ R 3)
    (sep : DSep G {t} (R 3 \ J) J) (exc : DSep (SetTools.isolate G t) J {y} (R 2))
    (h : Linked G t (R 2 ∪ R 3) u)
    (hy : u ∈ ancestors (under G (insert t (R 2 ∪ R 3))) {y}) : False := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ac : u ∈ ancestors G (insert t (R 2 ∪ R 3)) :=
    h _ (ancSelf _ _ (mem_insert_self _ _)) (fun c hc vx hi _ j hj _ => by
      have a := insert_subset hc (paClosed G _ hc)
      exact iff_of_true (a hi) (a hj))
  have no : ¬ Active G (R 2) (insert t (R 3)) u :=
    fun e => inner_test hG hr hv ⟨h,e⟩ hy
  obtain ⟨v,mem,p⟩ := anc_iff_reaches.mp (first_hit ac)
  rcases mem_insert.mp mem with rfl|mem
  · exact common_test hG hr hv (anc_iff_reaches.mpr ⟨_,mem_singleton_self _,
      reaches_sub (cut_sub (subset_insert _ _)) p⟩) hy
  rcases mem_union.mp mem with va|vb
  · exact no (active_up (by simp [ta,ab]) (anc_iff_reaches.mpr ⟨_,va,
      reaches_sub (cut_sub (insert_subset_insert _ subset_union_right)) p⟩))
  by_cases j : v ∈ J
  · have dy := disjoint_singleton_left.mpr ya
    have dj' := ab.symm.mono_left sub
    apply active_disjoint dj' dy exc (under_up (mt (@sub t) tb) ta dj'
      (anc_iff_reaches.mpr ⟨_,j,reaches_sub (cut_sub (insert_subset_insert _ subset_union_left)) p⟩))
    obtain ⟨z,hz,q⟩ := anc_iff_reaches.mp hy
    exact under_up (by simpa using ty) ta dy
      (anc_iff_reaches.mpr ⟨z,hz,reaches_sub (cut_sub (insert_subset_insert _ subset_union_left)) q⟩)
  exact sep_no_link sub sep tb ((link_cases ta ab h).resolve_right no)
    (reaches_sub (cut_sub (subset_union_right.trans (subset_insert _ _))) p) (mem_sdiff.mpr ⟨vb,j⟩)

def trim (G : Graph (Fin n)) (t y : Fin n) : Graph (Fin n) :=
  fun i => if i = y then G i \ {t} else G i
theorem trim_sub (G : Graph (Fin n)) (t y : Fin n) : (trim G t y).Sub G := by
  intro i
  unfold trim
  split
  · exact sdiff_subset
  exact Subset.rfl

theorem trim_yt (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (r : Canonical G R t y)
    (sub : J ⊆ R 3) (sep : DSep G {t} (R 3 \ J) J)
    (exc : DSep (SetTools.isolate G t) J {y} (R 2)) :
    DSep (trim G t y) {y} {t} (R 2 ∪ R 3) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let K := trim G t y
  let W := R 2 ∪ R 3
  have kg := trim_sub G t y
  have no : t ∉ ancestors (under K W) {y} := by
    intro p
    rcases ((mem_ancestors_singleton_iff _ _ _).mp p).cases_head with eq|⟨v,e,q⟩
    · exact ty eq
    have a := (mem_sdiff.mp e).1
    have vb : v ∈ boundNodes R t y := by
      by_contra h
      simpa [r.roots v h] using kg v a
    rcases mem_insert.mp vb with rfl|h
    · simp [K,trim] at a
    rcases mem_insert.mp h with rfl|h
    · exact mem_parent_no_reverse hg (kg _ a) .refl
    rcases q.cases_head with rfl|⟨k,f,_⟩
    · simp [ya,yb] at h
    exact (mem_sdiff.mp f).2 h
  have cl : ClosedOn K W (Linked G t W) := by
    intro c hc i hi ni j hj nj
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
    have a : c ∈ ancestors G (insert t W) := anc_iff_reaches.mpr ⟨v,mem_insert_of_mem hv,reaches_sub kg p⟩
    have f := insert_subset_insert c (kg c)
    exact ⟨link_step a (f hi) ni (f hj) nj,link_step a (f hj) nj (f hi) ni⟩
  have ext : ClosedAt K (ancestors K (insert y W)) W (Linked G t W) ∧ ¬ Linked G t W y := by
    apply extend_color cl
    intro i h hy
    apply weak_contact hg hr hv sub sep exc h
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp (cut_one hy no)
    exact anc_iff_reaches.mpr ⟨_,hv,reaches_sub (show (under K (insert t W)).Sub
      (under G (insert t W)) from fun i => sdiff_subset_sdiff (kg i) Subset.rfl) p⟩
  apply DSep.symm
  apply sep_coloring (Linked G t W) (by simpa using link_self G t W) (by simpa using ext.2)
  rw [union_assoc,singleton_union,singleton_union]
  intro c hc i hi ni j hj nj
  by_cases a : c ∈ ancestors K (insert y W)
  · exact ext.1 c a i hi ni j hj nj
  have m : c ∈ ancestors G (insert t W) := by
    obtain ⟨v,vh,p⟩ := anc_iff_reaches.mp hc
    rcases mem_insert.mp vh with rfl|h
    · exact anc_iff_reaches.mpr ⟨_,mem_insert_self _ _,reaches_sub kg p⟩
    exact (a (anc_iff_reaches.mpr ⟨_,h,p⟩)).elim
  have f := insert_subset_insert c (kg c)
  exact ⟨link_step m (f hi) ni (f hj) nj,link_step m (f hj) nj (f hi) ni⟩
end

noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
variable {u : Fin n}
theorem trim_up (h : u ∈ ancestors (under G (insert t A)) {y}) (ya : y ∉ A) :
    Active (trim G t y) {y} A u := by
  apply active_up (disjoint_singleton_left.mpr ya)
  obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp h
  refine anc_iff_reaches.mpr ⟨v,hv,reaches_sub ?_ p⟩
  intro i j e
  simp [under,trim] at *
  split <;> simp [e.1,e.2.1,e.2.2]

theorem untrim (h : Active G J A u)
    (no : t ∈ G y → y ∉ ancestors G (J ∪ A)) : Active (trim G t y) J A u := by
  have eq (c) (hc : c ∈ ancestors G (J ∪ A)) : G c = trim G t y c := by
    unfold trim
    split
    next e =>
      subst c
      have n : t ∉ G y := fun e => no e hc
      ext; simp; grind
    rfl
  intro P base step
  apply h P base
  intro c hc
  rw [eq c hc]
  apply step
  suffices ∀ i ∈ ancestors G (J ∪ A), i ∈ ancestors G (J ∪ A) ∧ i ∈ ancestors (trim G t y) (J ∪ A)
    from (this _ hc).2
  apply back_prop
  · exact fun i hi => ⟨ancSelf _ _ hi,ancSelf _ _ hi⟩
  intro i hi j e
  exact ⟨paClosed _ _ hi.1 e,paClosed _ _ hi.2 (eq _ hi.1 ▸ e)⟩

theorem whole_proxy (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (r : Canonical G R t y)
    (e : l ∈ G j) (hj : j ∈ R 3)
    (lb : l ∉ R 3) (Jb : J = blanket G l (R 3))
    (clean : Clean M l t (R 2) (R 3) (massAt M l (R 3) (nil _)))
    (tj : DSep G {t} (R 3 \ J) J) : False := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have jb := (cover hg lb Jb).1
  have jt := mt (@jb t) tb
  have ja := ab.symm.mono_left jb
  have exc := proxy M hg hr hv e hj lb clean
  rw [← Jb] at exc
  have yt := trim_yt hg hr hv r jb tj exc
  have sy := full_proxy M hg hr hv e hj lb Jb clean (trim_sub G t y) yt
    (sub_sep (trim_sub G t y) (disjoint_singleton_left.mpr jt) sdiff_disjoint tj)
  have no (e : t ∈ G y) (anc : y ∈ ancestors G (J ∪ R 2)) : False := by
    have na := r.post y e .refl
    have nt : ¬ Reaches G y t := mem_parent_no_reverse hg e
    have out : y ∉ ancestors G (insert t (R 2)) := by
      intro h
      obtain ⟨v,vh,p⟩ := anc_iff_reaches.mp h
      rcases mem_insert.mp vh with rfl|h
      · exact nt p
      exact na (anc_iff_reaches.mpr ⟨_,h,p⟩)
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp anc
    have q := (reach_cut_last p).resolve_right out
    have jv := (mem_union.mp hv).resolve_right (fun h => na (anc_iff_reaches.mpr ⟨_,h,p⟩))
    exact active_disjoint ja (disjoint_singleton_left.mpr ya) exc
      (under_up jt ta ja (anc_iff_reaches.mpr ⟨_,jv,q⟩)) (active_of_mem (mem_singleton_self _))
  exact r.excludes_condition hr (screen_case hg hr hv r.reduced (J := J)
    ⟨jb,fun a h => active_disjoint ja (disjoint_singleton_left.mpr ya) sy
      (untrim a no) (trim_up h ya),tj⟩)

theorem no_direct (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (r : Canonical G R t y)
    (hj : j ∈ R 3) : t ∉ G j := by
  intro e
  obtain ⟨_,_,tb,_,_,ab⟩ := apart hr
  obtain ⟨M,h⟩ := clean_direct hg tb ab r.noWhole
  exact whole_proxy M hg hr hv r e hj tb rfl h (cover hg tb rfl).2.1
end

noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
variable {u v : Fin n}

theorem lift_clean (s : K.Sub G) (h : ∃ U : Net K, Clean U l t A B (massAt U l B (nil _))) :
    ∃ U : Net G, Clean U l t A B (massAt U l B (nil _)) := by
  obtain ⟨U,h⟩ := h
  exact ⟨U.lift s,h⟩

theorem clean_trek (hg : Acyclic G) (lb : l ∉ B) (tb : t ∉ B) (ab : Disjoint A B)
    (lt : Trek G l {t} B) (la : Trek G l A B) :
    ∃ U : Net G, Clean U l t A B (massAt U l B (nil _)) := by
  let K := bar (under G B) B
  have sub : K.Sub G := by
    intro i; simp only [K,bar]; split
    · exact empty_subset _
    exact sub_under _ _ _
  have up {S : Finset (Fin n)} (d : Disjoint S B) :
      ∀ i ∈ ancestors (under G B) S, i ∉ B ∧ i ∈ ancestors (under K B) S := by
    apply back_prop
    · exact fun i h => ⟨disjoint_left.mp d h,ancSelf _ _ h⟩
    intro i hi j e
    have q := mem_sdiff.mp e
    exact ⟨q.2,paClosed _ _ hi.2 (by simp [under,K,bar,hi.1,q.1,q.2])⟩
  have dep (S) (d : Disjoint S B) (tr : Trek G l S B) : ¬ DSep K {l} S B := by
    obtain ⟨i,il,is⟩ := tr
    have dl := disjoint_singleton_left.mpr lb
    exact fun e => active_disjoint dl d e (active_up dl (up dl _ il).2) (active_up d (up d _ is).2)
  apply lift_clean sub
  apply exists_clean (SetTools.acyclic_subgraph hg sub) lb tb ab
    (dep _ (disjoint_singleton_left.mpr tb) lt) (dep _ ab la)
  apply sep_coloring (· ∉ B) (by simp [tb,lb]) (fun i h => not_not.mpr (mem_sdiff.mp h).1)
  intro c hc i hi ni j hj nj
  have a (i) (h : i ∈ insert c (K c)) : i ∉ B ↔ c ∉ B := by
    rcases mem_insert.mp h with rfl|h
    · rfl
    by_cases cb : c ∈ B
    · simp [K,bar,cb] at h
    exact iff_of_true (mem_sdiff.mp (by simpa [K,bar,cb,under] using h : i ∈ G c \ B)).2 cb
  exact (a i hi).trans (a j hj).symm

theorem related_sep (jb : J ⊆ B) (lb : l ∉ B) (tb : t ∉ B)
    (sep : DSep G {l} (B \ J) J)
    (p : Linked G l B t) (anc : t ∈ ancestors G (insert l B)) : DSep G {t} (B \ J) J := by
  obtain ⟨P,hp,hn,cl⟩ := moral_region _ sep
  rw [union_assoc,sdiff_union_of_subset jb,singleton_union] at cl
  have pt := p P (hp l (mem_singleton_self _) (mt (@jb l) lb)) (fun c hc i hi ni j hj nj =>
    ⟨cl _ hc _ hi (mt (@jb _) ni) _ hj (mt (@jb _) nj),cl _ hc _ hj (mt (@jb _) nj) _ hi (mt (@jb _) ni)⟩)
  apply sep_coloring P (by simpa using pt) (fun i hi => hn _ hi (mem_sdiff.mp hi).2)
  rw [union_assoc,sdiff_union_of_subset jb,singleton_union]
  intro c hc i hi ni j hj nj
  obtain ⟨v,hv,q⟩ := anc_iff_reaches.mp hc
  have a : c ∈ ancestors G (insert l B) := by
    apply anc_trans q
    rcases mem_insert.mp hv with rfl|h
    · exact anc
    exact ancSelf _ _ (mem_insert_of_mem h)
  exact ⟨cl _ a _ hi ni _ hj nj,cl _ a _ hj nj _ hi ni⟩

theorem no_ancestor_B (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (r : Canonical G R t y) :
    t ∉ ancestors G (R 3) := by
  intro anc
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp (first_hit anc)
  have get : ∃ l, l ∈ G j ∧ l ∉ R 3 ∧ l ≠ y ∧ Reaches (under G (R 3)) t l := by
    obtain ⟨l,q,e⟩ := parent_on_path p (ne_of_mem_of_not_mem hj tb)
    obtain ⟨e,lb⟩ := mem_sdiff.mp e
    by_cases ly : l = y
    · subst l
      obtain ⟨l,q,f⟩ := parent_on_path q ty.symm
      obtain ⟨f,lb⟩ := mem_sdiff.mp f
      exact ⟨l,r.short y (by simp [ty.symm,ya,yb]) _ e f,lb,
        fun h => mem_parent_no_reverse hg f (h ▸ .refl),q⟩
    exact ⟨l,e,lb,ly,q⟩
  obtain ⟨l,e,lb,ly,q⟩ := get
  have lt : l ≠ t := fun a => no_direct hg hr hv r hj (a ▸ e)
  have la : l ∈ R 2 := by
    obtain ⟨i,_,f⟩ := parent_on_path q lt
    by_contra h
    have n : l ∉ boundNodes R t y := by simp [boundNodes,ly,lt,h,lb]
    simpa [r.roots l n] using (mem_sdiff.mp f).1
  have tl : t ∈ ancestors (under G (R 3)) {l} := (mem_ancestors_singleton_iff _ _ _).mpr q
  obtain ⟨M,clean⟩ := clean_trek hg lb tb ab
    ⟨t,tl,ancSelf _ _ (mem_singleton_self _)⟩ ⟨l,ancSelf _ _ (mem_singleton_self _),ancSelf _ _ la⟩
  obtain ⟨jb,s,_⟩ := cover hg lb rfl
  exact whole_proxy M hg hr hv r e hj lb rfl clean
    (related_sep jb lb tb s (linked_up tl lb) (anc_sub anc (subset_insert _ _)))
end
end Trials

/- Extend the directed path test to treatment with descendants in A.
The state at a parent in A distinguishes the assignment that demands
a particular value of treatment from the observational assignment. -/
namespace Trials
noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
variable {u : Fin n}
theorem demand_post (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (pre : t ∉ ancestors G (R 3)) (post : t ∈ ancestors G (R 2)) (par : ∃ a ∈ G t, a ∈ R 2)
    (jb : J ⊆ R 3) (jt : ∀ b ∈ J, Border G t (R 3) b)
    (link : Active G J (R 2) u)
    (hy : u ∈ ancestors (under G (insert t (R 2))) {y}) : False := by
  classical
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let A := R 2
  let B := R 3
  let D := ancestors (under G B) {t}
  have td : t ∈ D := ancSelf _ _ (mem_singleton_self _)
  have db (i) (hi : i ∈ D) : i ∉ B := outside_cut hi (by simpa using tb)
  by_cases da : Disjoint D A
  · apply select_test hG hr hv jb _ link hy
    have inc : ∀ i ∈ D, i ∈ ancestors (under G A) {t} := by
      have step : ∀ i ∈ ancestors (under G B) {t}, i ∈ D ∧ i ∈ ancestors (under G A) {t} := by
        apply back_prop
        · exact fun i h => ⟨ancSelf _ _ h,ancSelf _ _ h⟩
        intro i hi j e
        have jd := paClosed _ _ hi.1 e
        exact ⟨jd,paClosed _ _ hi.2 (mem_sdiff.mpr ⟨(mem_sdiff.mp e).1,disjoint_left.mp da jd⟩)⟩
      exact fun i h => (step i h).2
    intro i hi
    obtain ⟨c,hc,e⟩ := jt _ hi
    exact paClosed _ _ (inc _ hc) (mem_sdiff.mpr ⟨e,disjoint_right.mp ab (jb hi)⟩)
  let V := ancestors (under G A) B
  let E := ancestors G (A ∪ B)
  have va (i) (hi : i ∈ V) : i ∉ A := outside_cut hi ab.symm
  have ve (i) (hi : i ∈ V) : i ∈ E := by
    obtain ⟨j,hj,q⟩ := anc_iff_reaches.mp hi
    exact anc_iff_reaches.mpr ⟨j,mem_union_right _ hj,reaches_sub (sub_under _ _) q⟩
  have tv : t ∉ V := by
    intro h
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp h
    exact pre (anc_iff_reaches.mpr ⟨_,hv,reaches_sub (sub_under _ _) p⟩)
  have free := outside_cut hy (by simp [ty.symm,ya])
  have ua : u ∉ A := fun h => free (mem_insert_of_mem h)
  let a : State n := fun i => if i ∈ A then 1 else 0
  let d : State n := fun i => if i = t then 1 else if i ∈ D then 2 else if i ∈ V then 1 else 3
  let z : State n := fun i => if i = t then 2 else if i ∈ E then 1 else 3
  let w : State n := fun _ => 1
  let sig (i : Fin n) (v : Fin 4) := v = 1 ∨ (v = 2 ∧ (i ∈ V ∨ i = t))
  let pass (i : Fin n) (x : State n) := (i ≠ t ∨ ∀ j ∈ G i, j ∈ A → x j = 1) → ∀ j ∈ G i, j ∉ A → sig j (x j)
  let req (i : Fin n) (x : State n) := ∀ j ∈ G i, x j = d j
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ (v = a i ∧ ∀ j ∈ G i, x j = a j) ∨ (sig i v ∧ pass i x ∧ (v ≠ 2 ∨ i = t)) ∨
      (v = 2 ∧ i ∈ D ∧ i ≠ t ∧ req i x ∧ (i ∈ V → pass i x))
  let left (i : Fin n) (x : State n) (v : Fin 4) := i = t → v = 1 → req i x
  let right (i : Fin n) (_ : State n) (v : Fin 4) := i = u → ¬sig i v
  have dt : d t = 1 := ite_eq_left rfl
  have dv i (hi : i ∈ V) : sig i (d i) := by
    unfold d
    split
    · exact .inl rfl
    split
    · exact .inr ⟨rfl,.inl hi⟩
    exact .inl rfl
  have db1 i (hi : i ∈ B) : d i = 1 := by
    have no : i ∉ D := fun h => db _ h hi
    have nb : i ≠ t := ne_of_mem_of_not_mem hi tb
    simp only [d,ite_eq_right nb,ite_eq_right no,ite_eq_left (show i ∈ V from ancSelf _ _ hi)]
  have trans i (hi : i ∈ V) : pass i d :=
    fun _ j e nj => dv _ (paClosed _ _ hi (mem_sdiff.mpr ⟨e,nj⟩))
  have zero i (ni : i ∉ A) : ¬sig i (a i) := by
    rw [show a i = 0 from ite_eq_right ni]; simp [sig]
  have prop (i) (x : State n) (ni : i ∉ A) (g : good i x (x i)) (s : sig i (x i)) :
      pass i x := by
    rcases g with h|h|h|h
    · simp [sig,h] at s
    · exact (zero _ ni (h.1 ▸ s)).elim
    · exact h.2.1
    apply h.2.2.2.2
    exact (s.resolve_left (by rw [h.1]; decide)).2.resolve_right h.2.2.1
  have demand (x : State n) (xt : x t = 1) (g : ∀ i, good i x (x i))
      (le : ∀ i, left i x (x i)) : ∀ i ∈ D, x i = d i ∧ req i x := by
    have all : ∀ i ∈ ancestors (under G B) {t}, i ∈ D ∧ x i = d i ∧ req i x := by
      apply back_prop
      · intro i hi; obtain rfl := mem_singleton.mp hi
        exact ⟨td,xt.trans dt.symm,le _ rfl xt⟩
      intro i hi j e
      have jd : j ∈ D := paClosed _ _ hi.1 e
      have eq := hi.2.2 j (mem_sdiff.mp e).1
      refine ⟨jd,eq,?_⟩
      by_cases ne : j = t
      · subst j; exact le _ rfl xt
      have two : x j = 2 := eq.trans (by simp [d,ne,jd])
      rcases g j with h|h|h|h
      · omega
      · have := h.1; unfold a at this; split at this <;> omega
      · exact ((h.2.2.resolve_right ne) two).elim
      exact h.2.2.2.1
    exact fun i h => (all _ h).2
  have no (x : State n) (xa : ∀ i ∈ A, x i = 1) (xj : ∀ i ∈ J, x i = 1)
      (g : ∀ i, good i x (x i)) (ri : ∀ i, right i x (x i)) : False := by
    have ej : J ∪ A ⊆ A ∪ B := union_subset (jb.trans subset_union_right) subset_union_left
    have possible : ∀ i ∈ ancestors G (J ∪ A), i ∈ E ∧ (x i = a i ∨ sig i (x i)) := by
      apply back_prop
      · intro i hi
        exact ⟨ancSelf _ _ (ej hi),.inr (.inl ((mem_union.mp hi).elim (xj _) (xa _)))⟩
      intro i hi j e
      have ne : i ≠ t ∨ ∀ j ∈ G i, j ∈ A → x j = 1 := .inr (fun j _ => xa j)
      refine ⟨paClosed _ _ hi.1 e,?_⟩
      by_cases ja : j ∈ A
      · exact .inr (.inl (xa _ ja))
      by_cases ia : i ∈ A
      · have one := xa i ia
        rcases g i with h|h|h|h
        · omega
        · exact .inl (h.2 _ e)
        · exact .inr (h.2.1 ne j e ja)
        have := h.1; omega
      rcases hi.2 with q|q
      · rcases g i with h|h|h|h
        · rw [q,show a i = 0 from ite_eq_right ia] at h; contradiction
        · exact .inl (h.2 _ e)
        · exact (zero _ ia (q ▸ h.1)).elim
        have := h.1; rw [q,show a i = 0 from ite_eq_right ia] at this; contradiction
      exact .inr (prop _ _ ia (g i) q ne j e ja)
    apply ri u rfl
    apply link (fun i => sig i (x i)) (fun i hi => .inl (xj i hi))
    intro c hc i hi ni j hj nj
    have step (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A)
        (f : sig c (x c)) (p : pass c x) : sig k (x k) :=
      (mem_insert.mp hk).elim (fun e => e.symm ▸ f) (fun e => p (.inr (fun j _ => xa j)) _ e nk)
    have yes (f : sig c (x c)) (p : pass c x) :=
      iff_of_true (step _ hi ni f p) (step _ hj nj f p)
    have none (f : x c = a c) (p : ∀ k ∈ G c, x k = a k) :
        sig i (x i) ↔ sig j (x j) := by
      have off (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A) : ¬sig k (x k) := by
        have h : x k = a k := (mem_insert.mp hk).elim (by rintro rfl; exact f) (p _)
        rw [h]; exact zero _ nk
      exact iff_of_false (off _ hi ni) (off _ hj nj)
    by_cases ca : c ∈ A
    · have one := xa c ca
      rcases g c with h|h|h|h
      · omega
      · exact none h.1 h.2
      · exact yes h.1 h.2.1
      have := h.1; omega
    rcases (possible c hc).2 with q|q
    · rcases g c with h|h|h|h
      · rw [q,show a c = 0 from ite_eq_right ca] at h; contradiction
      · exact none h.1 h.2
      · exact (zero _ ca (q ▸ h.1)).elim
      have := h.1; rw [q,show a c = 0 from ite_eq_right ca] at this; contradiction
    exact yes q (prop _ _ ca (g c) q)
  refine dual_mask hG hr hv good left right ?_ ?_ a z w d (fun _ h => ite_eq_left h)
    (fun i h => by simp only [z,ite_eq_right (ne_of_mem_of_not_mem h (by simp [ta,tb] : t ∉ R 2 ∪ R 3)),ite_eq_left (show i ∈ E from ancSelf _ _ h)]; rfl)
    (fun i h => (mem_union.mp h).elim (fun e => by rw [mem_singleton.mp e]; exact dt) (db1 _))
    ?_ u t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i x x' h
    have p : pass i x = pass i x' := by
      unfold pass
      rw [show (∀ j ∈ G i, j ∈ A → x j = 1) = (∀ j ∈ G i, j ∈ A → x' j = 1) from
        propext (forall₂_congr fun j e => by rw [h j e])]
      rw [show (∀ j ∈ G i, j ∉ A → sig j (x j)) = (∀ j ∈ G i, j ∉ A → sig j (x' j)) from
        propext (forall₂_congr fun j e => by rw [h j e])]
    have q : req i x = req i x' := propext (forall₂_congr fun j e => by rw [h j e])
    have r : (∀ j ∈ G i, x j = a j) = (∀ j ∈ G i, x' j = a j) :=
      propext (forall₂_congr fun j e => by rw [h j e])
    simp only [good,left,p,q,r]
    exact ⟨trivial,trivial,rfl⟩
  · exact fun i x => ⟨.inl rfl,by simp [left],by simp [right,sig]⟩
  · intro i
    refine ⟨.inr (.inl ⟨rfl,fun _ _ => rfl⟩),?_,?_⟩
    · rintro rfl h; rw [show a i = 0 from ite_eq_right ta] at h; contradiction
    rintro rfl; exact zero _ ua
  · intro i
    refine ⟨?_,?_,fun ne eq => (ne eq).elim⟩
    · have sz (k) (hk : k ∈ E) : sig k (z k) := by
        by_cases kt : k = t
        · simp [sig,z,kt]
        exact .inl (by simp [z,hk,kt])
      by_cases ie : i ∈ E
      · exact .inr (.inr (.inl ⟨sz i ie,fun _ j e _ => sz _ (paClosed _ _ ie e),
          by by_cases it : i = t <;> simp [z,it,ie]⟩))
      have it : i ≠ t := ne_of_mem_of_not_mem (anc_sub post (subset_union_left : R 2 ⊆ R 2 ∪ R 3)) ie |>.symm
      exact .inl (by simp [z,it,ie])
    rintro rfl h; simp [z] at h
  · exact fun _ => ⟨.inr (.inr (.inl ⟨.inl rfl,fun _ _ _ _ => .inl rfl,.inl (by decide)⟩)),
      fun ne e => (ne e).elim,fun ne e => (ne e).elim⟩
  · intro i
    refine ⟨?_,fun _ _ _ _ => rfl,fun ne eq => (ne eq).elim⟩
    by_cases it : i = t
    · subst i
      apply Or.inr; apply Or.inr; apply Or.inl
      refine ⟨.inl dt,?_,.inr rfl⟩
      intro h
      obtain ⟨k,hk,ka⟩ := par
      have kd : k ∈ D := paClosed _ _ td (mem_sdiff.mpr ⟨hk,disjoint_left.mp ab ka⟩)
      have he := h.resolve_left (not_not.mpr rfl) k hk ka
      simp [d,kd,ne_of_mem_of_not_mem ka ta] at he
    by_cases id : i ∈ D
    · exact .inr (.inr (.inr ⟨by simp [d,it,id],id,it,fun _ _ => rfl,trans _⟩))
    by_cases iv : i ∈ V
    · exact .inr (.inr (.inl ⟨dv _ iv,trans i iv,.inl (by simp [d,it,id,iv])⟩))
    exact .inl (by simp [d,it,id,iv])
  · by_cases uv : u ∈ V
    · apply Or.inr
      intro x h g
      have all : ∀ i ∈ ancestors (under G A) B, i ∈ V ∧ sig i (x i) := by
        apply back_prop
        · exact fun i hi => ⟨ancSelf _ _ hi,.inl (h _ hi)⟩
        intro i hi j e
        obtain ⟨e,nj⟩ := mem_sdiff.mp e
        exact ⟨paClosed _ _ hi.1 (mem_sdiff.mpr ⟨e,nj⟩),prop _ _ (va _ hi.1) (g i).1 hi.2 (.inl (ne_of_mem_of_not_mem hi.1 tv)) _ e nj⟩
      exact (g u).2.2 rfl (all _ uv).2
    apply Or.inl
    have ne : u ≠ t := fun h => free (mem_insert.mpr (.inl h))
    by_cases id : u ∈ D <;> simp [right,sig,d,ne,uv,id]
  · intro x v xa vt xv gx gv
    apply no x xa _ (fun i => (gx i).1) (fun i => (gx i).2.2)
    intro b hb
    obtain ⟨i,hi,e⟩ := jt b hb
    exact (xv b (jb hb)).trans (((demand v vt (fun i => (gv i).1)
      (fun i => (gv i).2.1) i hi).2 b e).trans (db1 b (jb hb)))
  · intro x hx g
    obtain ⟨i,id,ia⟩ := not_disjoint_iff.mp da
    have eq := (demand x (hx t (mem_insert_self _ _)) (fun i => (g i).1) (fun i => (g i).2) i id).1
    have it := ne_of_mem_of_not_mem ia ta
    rw [hx i (mem_insert_of_mem (mem_union_left _ ia)),show d i = 2 by simp [d,it,id]] at eq
    simp [w] at eq
  · exact fun x hx g => no x (fun i h => hx _ (mem_insert_of_mem (mem_union_left _ h)))
      (fun i h => hx _ (mem_insert_of_mem (mem_union_right _ (jb h)))) (fun i => (g i).1) (fun i => (g i).2)
  intro x xt xy g
  have all : ∀ i ∈ ancestors (under G (insert t A)) {y}, i ∉ insert t A ∧ sig i (x i) := by
    apply back_prop
    · simpa using And.intro (show y ∉ insert t A by simp [ty.symm,A,ya]) (show sig y (x y) from .inl xy)
    intro i hi j e
    obtain ⟨e,nj⟩ := mem_sdiff.mp e
    exact ⟨nj,prop _ _ (fun h => hi.1 (mem_insert_of_mem h)) (g i (fun h =>
      hi.1 (mem_insert.mpr (.inl h)))).1 hi.2 (.inl (fun h => hi.1 (mem_insert.mpr (.inl h)))) _ e (fun h => nj (mem_insert_of_mem h))⟩
  exact (g u (fun h => free (mem_insert.mpr (.inl h)))).2.2 rfl (all _ hy).2
end

noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
theorem adj_bd (hG : Acyclic G) (hR : Binding R t y) {Z : Finset (Fin n)}
    (ht : Disjoint (R 0) Z) (hy : Disjoint (R 1) Z)
    {Q : Fin 4 → Finset (Fin n)}
    (h0 : Q 0 = R 0) (h1 : Q 1 = R 1) (h2 : Q 2 = Z) (h3 : Q 3 = ∅)
    (hv : ∀ (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))) x,
        av M Z ∅ (P M (R 1) (R 0 ∪ Z)) x = M.effect t y x) :
    DSep (under G {t}) {t} {y} Z := by
  have hty := hR.disjoint 0 1 (by decide)
  have b : Binding (k := 2) Q t y := by
    refine ⟨h0.trans hR.treatment, h1.trans hR.outcome, ?_⟩
    have all4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    intro i j hij
    rcases all4 i with rfl | rfl | rfl | rfl <;>
      rcases all4 j with rfl | rfl | rfl | rfl <;>
      first
      | exact (hij rfl).elim
      | simp only [h0, h1, h2, h3, disjoint_empty_left, disjoint_empty_right,
          hty, hty.symm, ht, ht.symm, hy, hy.symm]

  have z : Q 2 ∪ Q 3 = Z := by rw [h2,h3,union_empty]
  rw [← z]
  refine ProductAverage.backdoor hG b ?_ rfl
  intro card M x
  simp only [ProductAverage.F,Formula.bindSets,SetFormula.eval_sum,
    SetFormula.eval_mul,SetFormula.eval_prob,biUnion_insert,singleton_biUnion,biUnion_empty,
    h0,h1,h2,h3,union_empty]
  have e (z : ∀ i, Fin (card i)) : cond M.joint ∅ ∅ z = 1 := by
    rw [cond,union_empty,div_self (massPos M _ _)]
  simp only [e,one_mul]
  exact hv card M x

theorem whole_bd (hG : Acyclic G) (hR : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hw : DSep G {t} (R 2) (R 3)) : DSep (under G {t}) {t} {y} (R 2) := by
  rw [← hR.treatment] at hw
  have ht := hR.disjoint 0 2 (by decide)
  have hy := hR.disjoint 1 2 (by decide)
  apply adj_bd hG hR ht hy (Q := ![R 0,R 1,R 2,∅]) rfl rfl rfl rfl
  intro card M x
  rw [← hv card M x,eval_shape hR,shape,ratio_A M hG ht (hR.disjoint 0 3 (by decide))
    (hR.disjoint 1 3 (by decide)) (hR.disjoint 2 3 (by decide)) hw]
end
end Trials

/- A path from treatment to b given the remaining B vertices either
reaches the directed border of treatment or has a shared source.
Trouble records contact with the outcome through the component of b. -/
namespace Trials
noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
variable {u v c i : Fin n}

theorem along_B (bb : b ∈ B) (hc : c ∈ ancestors G B)
    (hi : i ∈ insert c (G c)) (ni : i ∉ B \ {b})
    (hj : j ∈ insert c (G c)) (nj : j ∉ B \ {b})
    (s : DSep G {i} {b} (B \ {b})) : DSep G {j} {b} (B \ {b}) := by
  obtain ⟨P,hp,hn,cl⟩ := moral_region _ s
  have eq : {b} ∪ (B \ {b}) = B := by rw [singleton_union,← erase_eq,insert_erase bb]
  rw [union_assoc,eq] at cl
  have f := insert_subset hc (paClosed G B hc)
  have n : b ∉ B \ {b} := by simp
  apply sep_coloring P
    (by simpa using cl _ (anc_sub hc subset_union_right) _ hi ni _ hj nj (hp i (mem_singleton_self _) ni))
    (by simpa using hn b (mem_singleton_self _) n)
  rw [union_assoc,eq]
  intro k hk a ha na d hd nd
  have h : k ∈ ancestors G ({i} ∪ B) := by
    obtain ⟨x,hx,q⟩ := anc_iff_reaches.mp hk
    apply anc_trans q
    apply anc_sub _ subset_union_right
    rcases mem_union.mp hx with h|h
    · exact mem_singleton.mp h ▸ f hj
    exact ancSelf _ _ h
  exact ⟨cl _ h _ ha na _ hd nd,cl _ h _ hd nd _ ha na⟩

theorem up_B (bb : b ∈ B) (ib : i ∉ B) (jb : j ∈ ancestors G B)
    (p : Reaches (under G B) i j) (nj : j ∉ B)
    (s : DSep G {j} {b} (B \ {b})) : DSep G {i} {b} (B \ {b}) := by
  induction p with
  | refl => exact s
  | tail p e ih =>
    obtain ⟨e,h⟩ := mem_sdiff.mp e
    exact ih (paClosed _ _ jb e) h (along_B bb jb (mem_insert_self _ _) (fun d => nj (mem_sdiff.mp d).1)
      (mem_insert_of_mem e) (fun d => h (mem_sdiff.mp d).1) s)

theorem shared_source (tb : t ∉ B) (bb : b ∈ B)
    (dep : ¬ DSep G {t} {b} (B \ {b})) (nb : ¬ Border G t B b) :
    ∃ d ∈ ancestors (under G B) {t}, d ∈ ancestors G B ∧ ¬ DSep G {d} {b} (B \ {b}) := by
  by_contra no
  let D := ancestors (under G B) {t}
  have db (i) (hi : i ∈ D) := outside_cut hi (disjoint_singleton_left.mpr tb)
  let P (i) := i ∈ D ∨ (i ∈ ancestors G B ∧ DSep G {i} {b} (B \ {b}))
  have off : ¬ P b := by
    rintro (h|⟨_,h⟩)
    · exact db _ h bb
    exact active_disjoint (by simp) (by simp) h (active_of_mem (mem_singleton_self _))
      (active_of_mem (mem_singleton_self _))
  apply dep
  apply sep_coloring P (fun i hi => .inl (ancSelf _ _ hi)) (by simpa using off)
  rw [union_assoc,singleton_union b,← erase_eq,insert_erase bb,erase_eq]
  intro c hc i hi ni j hj nj
  by_cases cb : c ∈ ancestors G B
  · have f := insert_subset cb (paClosed G _ cb)
    have a (k) (h : k ∈ insert c (G c)) (pk : P k) : DSep G {k} {b} (B \ {b}) := by
      rcases pk with p|p
      · exact Classical.byContradiction fun s => no ⟨_,p,f h,s⟩
      exact p.2
    exact ⟨fun p => .inr ⟨f hj,along_B bb cb hi ni hj nj (a i hi p)⟩,
      fun p => .inr ⟨f hi,along_B bb cb hj nj hi ni (a j hj p)⟩⟩
  have cd : c ∈ D := family_reach hc cb (mem_insert_self _ _) (fun h => cb (ancSelf _ _ h))
  have a (k) (h : k ∈ insert c (G c)) (nk : k ∉ B \ {b}) : P k := by
    left
    rcases mem_insert.mp h with rfl|e
    · exact cd
    apply paClosed _ _ cd
    apply mem_sdiff.mpr
    refine ⟨e,fun h => ?_⟩
    have eq : k = b := mem_singleton.mp (Classical.byContradiction fun n => nk (mem_sdiff.mpr ⟨h,n⟩))
    exact nb ⟨_,cd,eq ▸ e⟩
  exact iff_of_true (a i hi ni) (a j hj nj)

def Trouble (G : Graph (Fin n)) (t y : Fin n) (A : Finset (Fin n)) (i : Fin n) :=
  ∃ u, Active G {i} A u ∧ u ∈ ancestors (under G (insert t A)) {y}

theorem trouble_down (ia : i ∉ A) (ja : j ∉ A) (p : Reaches G i j)
    (na : i ∉ ancestors G A) (h : Trouble G t y A i) : Trouble G t y A j := by
  obtain ⟨u,a,f⟩ := h
  have q := (reach_cut_last p).resolve_right na
  have s : Active G {j} A i := active_up (disjoint_singleton_left.mpr ja)
    ((mem_ancestors_singleton_iff _ _ _).mpr q)
  refine ⟨u,?_,f⟩
  intro P base step
  apply a P (by simpa using s P base step)
  intro c hc
  apply step
  obtain ⟨k,hk,r⟩ := anc_iff_reaches.mp hc
  rcases mem_union.mp hk with e|e
  · obtain rfl := mem_singleton.mp e
    exact anc_iff_reaches.mpr ⟨_,mem_union_left _ (mem_singleton_self _),r.trans p⟩
  exact anc_iff_reaches.mpr ⟨_,mem_union_right _ e,r⟩
end

noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
variable {u v d : Fin n}
def Gate (G : Graph (Fin n)) (t : Fin n) (A B : Finset (Fin n)) (l : Fin n) :=
  l ∉ B ∧ (∃ j ∈ B, l ∈ G j) ∧ ∃ M : Net G, Clean M l t A B (massAt M l B (nil _))

theorem gate_iso (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (h : Gate G t (R 2) (R 3) l) :
    DSep (SetTools.isolate G t) (blanket G l (R 3)) {y} (R 2) := by
  obtain ⟨lb,⟨j,hj,e⟩,M,clean⟩ := h
  exact proxy M hg hr hv e hj lb clean

theorem no_yt (hr : Binding R t y) (r : Canonical G R t y) : y ∉ G t := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  intro e
  exact r.noCommon y (paClosed _ _ (ancSelf _ _ (mem_singleton_self t))
    (mem_sdiff.mpr ⟨e,by simp [ya,yb]⟩)) (ancSelf _ _ (mem_singleton_self _))

theorem par_type (hg : Acyclic G) (hr : Binding R t y) (r : Canonical G R t y)
    (e : d ∈ G t) (db : d ∉ R 3) (da : d ∉ R 2) : G d = ∅ := by
  have dt : d ≠ t := fun h => mem_parent_no_reverse hg e (h ▸ .refl)
  have dy : d ≠ y := fun h => no_yt hr r (h ▸ e)
  exact r.roots d (by simp [boundNodes,da,db,dt,dy])

theorem to_par (hg : Acyclic G) (hr : Binding R t y) (r : Canonical G R t y)
    (h : d ∈ ancestors (under G (R 3)) {t}) (dt : d ≠ t) :
    d ∈ G t ∨ (∃ i ∈ G t, i ∈ R 2) ∧ d ∈ ancestors (under G (R 3)) (R 2) := by
  obtain ⟨i,p,e⟩ := parent_on_path ((mem_ancestors_singleton_iff _ _ _).mp h) dt.symm
  obtain ⟨e,ib⟩ := mem_sdiff.mp e
  by_cases a : i ∈ R 2
  · exact .inr ⟨⟨_,e,a⟩,anc_iff_reaches.mpr ⟨_,a,p⟩⟩
  left
  by_cases id : i = d
  · exact id ▸ e
  obtain ⟨k,_,f⟩ := parent_on_path p id
  simpa [par_type hg hr r e ib a] using (mem_sdiff.mp f).1

theorem no_border (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (r : Canonical G R t y)
    (hb : b ∈ R 3) (bad : Trouble G t y (R 2) b) : ¬ Border G t (R 3) b := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  obtain ⟨u,a,h⟩ := bad
  intro q
  have jb := singleton_subset_iff.mpr hb
  have f : ∀ i ∈ ({b} : Finset _), Border G t (R 3) i := by simpa using q
  by_cases pre : t ∉ ancestors G (R 2 ∪ R 3)
  · exact demand_test hg hr hv pre jb f a h
  have nb := no_ancestor_B hg hr hv r
  have post : t ∈ ancestors G (R 2) := by
    obtain ⟨i,hi,p⟩ := anc_iff_reaches.mp (not_not.mp pre)
    exact anc_iff_reaches.mpr ⟨_,(mem_union.mp hi).resolve_right (fun d => nb (anc_iff_reaches.mpr ⟨_,d,p⟩)),p⟩
  by_cases par : ∃ i ∈ G t, i ∈ R 2
  · exact demand_post hg hr hv nb post par jb f a h
  obtain ⟨i,hi,e⟩ := q
  by_cases it : i = t
  · subst i
    exact select_test hg hr hv jb (singleton_subset_iff.mpr (paClosed _ _
      (ancSelf _ _ (mem_singleton_self t)) (mem_sdiff.mpr ⟨e,disjoint_right.mp ab hb⟩))) a h
  have p := (to_par hg hr r hi it).resolve_right (fun v => par v.1)
  have ia : i ∉ R 2 := fun ai => par ⟨_,p,ai⟩
  simpa [par_type hg hr r p (outside_cut hi (disjoint_singleton_left.mpr tb)) ia] using e

theorem to_B (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (r : Canonical G R t y)
    (db : d ∉ R 3) (anc : d ∈ ancestors G (R 3)) :
    ∃ j ∈ R 3, ∃ l ∈ G j, l ∉ R 3 ∧ Reaches (under G (R 3)) d l ∧ (l = d ∨ l ∈ R 2) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp (first_hit anc)
  have get : ∃ l ∈ G j, l ∉ R 3 ∧ Reaches (under G (R 3)) d l ∧ (l = d ∨ l ≠ y) := by
    obtain ⟨l,q,e⟩ := parent_on_path p (ne_of_mem_of_not_mem hj db)
    obtain ⟨e,lb⟩ := mem_sdiff.mp e
    by_cases h : l = d ∨ l ≠ y
    · exact ⟨_,e,lb,q,h⟩
    obtain ⟨ld,ly⟩ := not_or.mp h
    obtain rfl := not_not.mp ly
    obtain ⟨v,pv,f⟩ := parent_on_path q ld
    obtain ⟨f,vb⟩ := mem_sdiff.mp f
    exact ⟨v,r.short _ (by simp [ty.symm,ya,yb]) j e f,vb,pv,
      .inr (fun h => mem_parent_no_reverse hg f (h ▸ .refl))⟩
  obtain ⟨l,e,lb,q,k⟩ := get
  refine ⟨_,hj,_,e,lb,q,or_iff_not_imp_left.mpr fun ld => ?_⟩
  have lt : l ≠ t := fun h => no_direct hg hr hv r hj (h ▸ e)
  obtain ⟨i,_,f⟩ := parent_on_path q ld
  by_contra la
  simpa [r.roots l (by simp [boundNodes,k.resolve_left ld,lt,la,lb])] using (mem_sdiff.mp f).1
end

noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
variable {d u i : Fin n}

theorem add_leaf (ho : ∀ v, t ∉ G v) (hi : G t = {d}) (dt : d ≠ t)
    (db : d ∉ B) (tb : t ∉ B) (ta : t ∉ A) (ab : Disjoint A B)
    (s : DSep G {d} A B) : DSep G (insert t {d}) A B := by
  apply sep_coloring (fun i => i = t ∨ Active G {d} B i)
  · intro i h
    exact (mem_insert.mp h).imp_right (fun h => active_of_mem h)
  · intro i h e
    exact active_disjoint (disjoint_singleton_left.mpr db) ab s
      (e.resolve_left (ne_of_mem_of_not_mem h ta)) (active_of_mem h)
  intro c hc i fi ni j fj nj
  by_cases ct : c = t
  · subst c
    rw [hi] at fi fj
    exact iff_of_true ((mem_insert.mp fi).imp_right (fun h => active_of_mem h))
      ((mem_insert.mp fj).imp_right (fun h => active_of_mem h))
  have nt (k) (f : k ∈ insert c (G c)) : k ≠ t :=
    ne_of_mem_of_not_mem f (by simp [(Ne.symm ct),ho])
  have h : c ∈ ancestors G ({d} ∪ A ∪ B) := by
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
    rw [insert_union,insert_union] at hv
    rcases mem_insert.mp hv with rfl|h
    · obtain ⟨k,hk,e⟩ := parent_on_path p (Ne.symm ct)
      rw [hi] at e
      exact anc_iff_reaches.mpr ⟨_,mem_union_left _ (mem_union_left _ e),hk⟩
    exact anc_iff_reaches.mpr ⟨_,h,p⟩
  simp only [nt i fi,nt j fj,false_or]
  by_cases a : c ∈ ancestors G ({d} ∪ B)
  · exact ⟨active_step a fi ni fj nj,active_step a fj nj fi ni⟩
  rw [union_comm {d} A,union_assoc] at h
  have no (k) (f : k ∈ insert c (G c)) (nk : k ∉ B) (ak : Active G {d} B k) : False := by
    have kn : k ∉ {d} ∪ B := by
      simp only [mem_union,mem_singleton,not_or]
      refine ⟨fun v => ?_,nk⟩
      subst k
      obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp h
      have va := (mem_union.mp hv).resolve_right (fun e => a (anc_iff_reaches.mpr ⟨_,e,p⟩))
      have q := (reach_cut_last p).resolve_right (show c ∉ ancestors G B from fun e => a (anc_sub e subset_union_right))
      apply active_disjoint (disjoint_singleton_left.mpr db) ab s ak
      rcases mem_insert.mp f with rfl|e
      · exact active_up ab (anc_iff_reaches.mpr ⟨_,va,q⟩)
      exact active_up ab (anc_iff_reaches.mpr ⟨_,va,q.head (mem_sdiff.mpr ⟨e,nk⟩)⟩)
    have hit := family_reach h a f kn
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hit
    exact active_disjoint (disjoint_singleton_left.mpr db) ab s ak (active_up ab
      (anc_iff_reaches.mpr ⟨_,hv,reaches_sub (cut_sub subset_union_right) p⟩))
  exact iff_of_false (no _ fi ni) (no _ fj nj)

theorem inactive_source (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (dt : d ≠ t) (db : d ∉ R 3) (da : d ∉ R 2) (e : d ∈ G t)
    (no : ¬ ∃ U : Net G, Clean U d t (R 2) (R 3) (massAt U d (R 3) (nil _))) :
    DSep (SetTools.isolate G t) {d} (R 2) (R 3) ∧
    DSep (SetTools.isolate G t) {d} {y} (R 2) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let K : Graph (Fin n) := fun i => if i = t then {d} else G i \ {t}
  have sub : K.Sub G := by
    intro i; unfold K; split
    next h => subst i; exact singleton_subset_iff.mpr e
    exact sdiff_subset
  have hi : K t = {d} := ite_eq_left rfl
  have ho (i) : t ∉ K i := by unfold K; split <;> simp [dt.symm]
  have sub' : (SetTools.isolate G t).Sub K := by
    intro i; simp [K,SetTools.isolate]; split <;> simp
  have a := SetTools.acyclic_subgraph hg sub
  have s : DSep K {d} (R 2) (R 3) := by
    by_contra bad
    apply no
    apply lift_clean sub
    obtain ⟨jb,sp,_⟩ := cover a db rfl
    apply exists_clean a db tb ab _ bad
    · exact add_leaf ho hi dt (mt (@jb _) db) (mt (@jb _) tb)
        (by simp [tb]) sdiff_disjoint sp
    intro z
    exact active_disjoint (disjoint_singleton_left.mpr db) (disjoint_singleton_left.mpr tb)
      z (active_of_mem (mem_singleton_self _))
      (active_up (disjoint_singleton_left.mpr tb) (paClosed _ _ (ancSelf _ _ (mem_singleton_self t))
        (mem_sdiff.mpr ⟨by simp [hi],db⟩)))
  refine ⟨sub_sep sub' (disjoint_singleton_left.mpr db) ab s,?_⟩
  have z := whole_bd a hr (fun c M => hv c (M.lift sub))
    (take_one (by simp [tb,db]) ab (add_leaf ho hi dt db tb ta ab s) (mem_insert_self _ _))
  rw [show under K {t} = K by funext i; ext k; simp [under]; grind] at z
  apply disjoint_active (disjoint_singleton_left.mpr ya)
  intro i h p
  have up {v} (q : Active (SetTools.isolate G t) {v} (R 2) i) : Active K {v} (R 2) i := by
    intro P base step
    apply q P base
    intro c hc j hj nj k hk nk
    obtain ⟨w,hw,f⟩ := anc_iff_reaches.mp hc
    exact step c (anc_iff_reaches.mpr ⟨_,hw,reaches_sub sub' f⟩) _
      (insert_subset_insert _ (sub' _) hj) nj _ (insert_subset_insert _ (sub' _) hk) nk
  apply active_disjoint (disjoint_singleton_left.mpr ta) (disjoint_singleton_left.mpr ya) z _ (up p)
  intro P base step
  have link : Active K {t} (R 2) d := active_up (disjoint_singleton_left.mpr ta)
    (paClosed _ _ (ancSelf _ _ (mem_singleton_self t)) (mem_sdiff.mpr ⟨by simp [hi],da⟩))
  apply up h P (by simpa using link P base step)
  intro c hc
  apply step
  obtain ⟨v,hv,q⟩ := anc_iff_reaches.mp hc
  rcases mem_union.mp hv with h|h
  · obtain rfl := mem_singleton.mp h
    exact anc_iff_reaches.mpr ⟨_,mem_union_left _ (mem_singleton_self _),q.tail (by simp [hi])⟩
  exact anc_iff_reaches.mpr ⟨_,mem_union_right _ h,q⟩
end
end Trials

/- A shared source either gives a channel at a vertex in B or yields
two separations after isolating treatment. In the latter case we
also know that treatment has no descendants in either summed set. -/
namespace Trials
noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
variable {d u i : Fin n}
structure Dry (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) (d : Fin n) : Prop where
  par : d ∈ G t
  db : d ∉ B
  da : d ∉ A
  pre : t ∉ ancestors G (A ∪ B)
  first : DSep (SetTools.isolate G t) {d} A B
  last : DSep (SetTools.isolate G t) {d} {y} A

theorem alternatives (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (r : Canonical G R t y)
    (hb : b ∈ R 3) (bad : Trouble G t y (R 2) b)
    (dep : ¬ DSep G {t} {b} (R 3 \ {b})) :
    (∃ l, Gate G t (R 2) (R 3) l ∧ b ∈ blanket G l (R 3)) ∨
    ∃ d, Dry G t y (R 2) (R 3) d ∧ d ∈ ancestors G (R 3) ∧
      ¬ DSep G {d} {b} (R 3 \ {b}) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  obtain ⟨d,dt,anc,dp⟩ := shared_source tb hb dep (no_border hg hr hv r hb bad)
  have db := outside_cut dt (disjoint_singleton_left.mpr tb)
  have ne := ne_of_mem_of_not_mem anc (no_ancestor_B hg hr hv r)
  obtain ⟨j,hj,l,e,lb,q,v⟩ := to_B hg hr hv r db anc
  have lj := paClosed _ _ (ancSelf _ _ hj) e
  have bj : b ∈ blanket G l (R 3) :=
    mem_filter.mpr ⟨hb,fun h => dp (up_B hb db lj q lb h)⟩
  have lt : Trek G l {t} (R 3) := ⟨d,(mem_ancestors_singleton_iff _ _ _).mpr q,dt⟩
  by_cases la : Trek G l (R 2) (R 3)
  · exact .inl ⟨l,⟨lb,⟨_,hj,e⟩,clean_trek hg lb tb ab lt la⟩,bj⟩
  have na : l ∉ ancestors (under G (R 3)) (R 2) :=
    fun a => la ⟨l,ancSelf _ _ (mem_singleton_self _),a⟩
  obtain rfl := v.resolve_right (fun h => na (ancSelf _ _ h))
  have par := (to_par hg hr r dt ne).resolve_right fun h => na h.2
  have pre : t ∉ ancestors G (R 2 ∪ R 3) := by
    intro h
    obtain ⟨i,hi,p⟩ := anc_iff_reaches.mp h
    have ai := (mem_union.mp hi).resolve_right fun c => no_ancestor_B hg hr hv r (anc_iff_reaches.mpr ⟨_,c,p⟩)
    have pt := (reach_cut_last p).resolve_right (no_ancestor_B hg hr hv r)
    exact na (anc_iff_reaches.mpr ⟨_,ai,pt.head (mem_sdiff.mpr ⟨par,lb⟩)⟩)
  by_cases cl : ∃ M : Net G, Clean M l t (R 2) (R 3) (massAt M l (R 3) (nil _))
  · exact .inl ⟨_,⟨lb,⟨_,hj,e⟩,cl⟩,bj⟩
  have nla : l ∉ R 2 := fun a => na (ancSelf _ _ a)
  obtain ⟨s,p⟩ := inactive_source hg hr hv ne lb nla par cl
  exact .inr ⟨_,⟨par,lb,nla,pre,s,p⟩,anc,dp⟩

theorem pre_not_gate (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hb : b ∈ R 3) (bad : Trouble G t y (R 2) b)
    (pre : t ∉ ancestors G (R 2 ∪ R 3)) (gl : Gate G t (R 2) (R 3) l)
    (h : b ∈ blanket G l (R 3)) : False := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  obtain ⟨i,a,p⟩ := bad
  have jb : blanket G l (R 3) ⊆ R 3 := filter_subset _ _
  have ja := ab.symm.mono_left jb
  have dy := disjoint_singleton_left.mpr ya
  have d := take_one ja dy (gate_iso hg hr hv gl) h
  have s : {b} ∪ R 2 ⊆ R 2 ∪ R 3 :=
    union_subset ((singleton_subset_iff.mpr hb).trans subset_union_right) subset_union_left
  exact active_disjoint (disjoint_singleton_left.mpr (disjoint_right.mp ab hb)) dy d
    (active_isolate ta (by simp [Ne.symm (ne_of_mem_of_not_mem hb tb)])
      (active_before a (fun e => pre (anc_sub e s)))) (under_up (by simp [ty]) ta dy p)

theorem Dry.off (hg : Acyclic G) (ab : Disjoint A B) (q : Dry G t y A B d) (h : Linked G d B i) : i ∉ A ∧ i ≠ t := by
  have dt : d ≠ t := fun e => mem_parent_no_reverse hg q.par (e ▸ .refl)
  have a : Active G {d} B i := by
    intro P base step
    rw [singleton_union] at step
    exact h P (base _ (mem_singleton_self _)) step
  have pre : t ∉ ancestors G ({d} ∪ B) := by
    intro v
    obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp v
    rcases mem_union.mp hj with s|s
    · obtain rfl := mem_singleton.mp s
      exact mem_parent_no_reverse hg q.par p
    exact q.pre (anc_iff_reaches.mpr ⟨_,mem_union_right _ s,p⟩)
  have it : i ≠ t := ne_of_mem_of_not_mem (a _ (fun _ e => ancSelf _ _ (mem_union_left _ e))
    (fun c hc _ fi _ _ fj _ => iff_of_true (insert_subset hc (paClosed _ _ hc) fi)
      (insert_subset hc (paClosed _ _ hc) fj))) pre
  have tb : t ∉ B := fun e => q.pre (ancSelf _ _ (mem_union_right _ e))
  have ia : i ∉ A := fun e => active_disjoint (disjoint_singleton_left.mpr q.db)
    ab q.first (active_isolate tb (by simp [dt.symm]) (active_before a pre))
    (active_of_mem e)
  exact ⟨ia,it⟩
end
end Trials

/- A terminal vertex of B with outcome contact would be removable.
Use the two alternatives for a shared source to check the applicable
removal rule. -/
namespace Trials
noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
variable {v d u : Fin n}
theorem remB_aux (hr : Binding R t y) (red : Reduced G R) (hv : v ∈ R 3)
    (ht : DSep G (R 2) {v} (R 3 \ {v})) :
    ¬ DSep G {y} {v} (insert t ((R 2 ∪ R 3) \ {v})) := by
  have h1 : isolateRole R 1 v 1 = {y} := (binding_remove hr 1 v).outcome
  have h0 : isolateRole R 1 v 0 = {t} := (binding_remove hr 1 v).treatment
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _

  rw [← eraseB (apart hr).2.2.2.2.2 hv]
  have d := red 1 v hv
  simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
    roleUnion,List.toFinset_cons,List.toFinset_nil,biUnion_insert,biUnion_empty,
    union_empty,under_empty,bar_empty,h0,h1,h2,h3,h4] at d
  rw [show R 2 ∪ (R 3 \ {v} ∪ ({t} : Finset _)) = insert t (R 2 ∪ (R 3 \ {v})) by
    rw [← singleton_union]; ac_rfl] at d
  exact fun h => d (.inr ⟨h,ht⟩)

theorem tip_sep (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hb : b ∈ R 3)
    (sink : ∀ c ∈ ancestors G (boundNodes R t y), b ∉ G c)
    (m : ∃ p ∈ G b, p ∉ insert t (R 2 ∪ R 3) ∧ Mark G t (R 2) (R 3) p) :
    DSep G {y} {b} (insert t ((R 2 ∪ R 3) \ {b})) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  obtain ⟨p,hp,np,mp⟩ := m
  obtain ⟨cl,neg⟩ := inner_color hg hr hv
  have eq : {y} ∪ {b} ∪ insert t ((R 2 ∪ R 3) \ {b}) = boundNodes R t y := by
    rw [union_assoc,singleton_union,singleton_union,insert_comm b t,← erase_eq,insert_erase (mem_union_right _ hb)]
    rfl
  have bc : b ∈ ancestors G (boundNodes R t y) := ancSelf _ _ (mem_insert_of_mem
    (mem_insert_of_mem (mem_union_right _ hb)))
  apply sink_sep cl (by rw [eq]; exact Subset.rfl) (by rw [eq]; exact sink)
  · intro i hi ni
    exact (cl _ bc _ (mem_insert_of_mem hp) np _ (mem_insert_of_mem hi) ni).mp mp
  · simpa using And.intro (ne_of_mem_of_not_mem hb yb).symm neg
  intro i h ne
  exact mem_insert.mpr ((mem_insert.mp h).imp_right (fun a => mem_sdiff.mpr ⟨a,by simp [ne]⟩))

theorem no_tip (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (r : Canonical G R t y)
    (hb : b ∈ R 3) (bad : Trouble G t y (R 2) b)
    (pre : t ∉ ancestors G (R 2 ∪ R 3))
    (sink : ∀ c ∈ ancestors G (boundNodes R t y), b ∉ G c) : False := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have vs := mem_union_right (R 2) hb
  have nt : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
  by_cases z : DSep G {t} {b} (R 3 \ {b})
  · obtain ⟨ny,dep⟩ := remB hr r.reduced hb z
    obtain ⟨p,hp,np,lp⟩ := sink_parent vs nt
      (fun _ h => sink _ (anc_sub h (subset_insert _ _))) dep
    have pt : p ≠ t := fun h => no_direct hg hr hv r hb (h ▸ hp)
    apply ny
    apply tip_sep hg hr hv hb sink
    refine ⟨p,hp,by simp [np,pt],lp,?_⟩
    apply (link_cases ta ab lp).resolve_left
    intro q
    have e : R 3 \ (R 3 \ {b}) = {b} := by
      ext i; simp; by_cases h : i = b <;> simp [h,hb]
    apply sep_no_link (sdiff_subset (s := R 3) (t := {b})) _ tb q
      (.single (mem_sdiff.mpr ⟨hp,linked_off tb q⟩)) (by rw [e]; simp)
    rwa [e]
  obtain h|⟨d,q,anc,dep⟩ := alternatives hg hr hv r hb bad z
  · obtain ⟨l,g,h⟩ := h
    exact pre_not_gate hg hr hv hb bad pre g h
  have dt : d ≠ t := fun h => mem_parent_no_reverse hg q.par (h ▸ .refl)
  obtain ⟨p,hp,np,lp⟩ := sink_parent hb q.db
    (fun c h => sink c (by
      obtain ⟨i,hi,path⟩ := anc_iff_reaches.mp h
      apply anc_trans path
      rcases mem_insert.mp hi with rfl|h
      · exact paClosed _ _ (ancSelf _ _ (mem_insert_of_mem (mem_insert_self _ _))) q.par
      exact ancSelf _ _ (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ h))))) dep
  have pa := q.off hg ab lp
  have pm : Mark G t (R 2) (R 3) p := by
    have md : Mark G t (R 2) (R 3) d :=
      ⟨link_step (ancSelf _ _ (mem_insert_self _ _)) (mem_insert_self _ _) nt
        (mem_insert_of_mem q.par) (by simp [q.da,q.db]) (link_self _ _ _),
       parent_active hg ta pre r.noWhole (paClosed _ _ (ancSelf _ _ (mem_singleton_self t))
         (mem_sdiff.mpr ⟨q.par,q.db⟩)) dt⟩
    apply lp (fun i => Linked G d (R 3) i ∧ Mark G t (R 2) (R 3) i)
      ⟨link_self _ _ _,md⟩ _ |>.2
    intro c hc i hi ni j hj nj
    have a : c ∈ ancestors G (boundNodes R t y) := by
      obtain ⟨k,hk,path⟩ := anc_iff_reaches.mp hc
      apply anc_trans path
      rcases mem_insert.mp hk with rfl|h
      · exact paClosed _ _ (ancSelf _ _ (mem_insert_of_mem (mem_insert_self _ _))) q.par
      exact ancSelf _ _ (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ h)))
    have f (i j) (hi : i ∈ insert c (G c)) (ni : i ∉ R 3)
        (hj : j ∈ insert c (G c)) (nj : j ∉ R 3)
        (h : Linked G d (R 3) i ∧ Mark G t (R 2) (R 3) i) :
        Linked G d (R 3) j ∧ Mark G t (R 2) (R 3) j := by
      have l := link_step hc hi ni hj nj h.1
      obtain ⟨ia,it⟩ := q.off hg ab h.1
      obtain ⟨ja,jt⟩ := q.off hg ab l
      exact ⟨l,((inner_color hg hr hv).1 c a i hi (by simp [ia,it,ni])
        j hj (by simp [ja,jt,nj])).mp h.2⟩
    exact ⟨f i j hi ni hj nj,f j i hj nj hi ni⟩
  have ay : DSep G (R 2) {b} (R 3 \ {b}) := by
    have cl : ClosedAt G (ancestors G (R 2 ∪ R 3)) (R 3) (Active G (R 2) (R 3)) :=
      fun _ hc _ hi ni _ hj nj => ⟨active_step hc hi ni hj nj,active_step hc hj nj hi ni⟩
    have eq : R 2 ∪ {b} ∪ (R 3 \ {b}) = R 2 ∪ R 3 := by
      rw [union_assoc,singleton_union,← erase_eq,insert_erase hb]
    have pa' : ¬ Active G (R 2) (R 3) p := by
      intro h
      have s : t ∉ ancestors G ({d} ∪ R 3) := by
        intro e
        obtain ⟨k,hk,path⟩ := anc_iff_reaches.mp e
        rcases mem_union.mp hk with e|e
        · obtain rfl := mem_singleton.mp e
          exact mem_parent_no_reverse hg q.par path
        exact pre (anc_iff_reaches.mpr ⟨_,mem_union_right _ e,path⟩)
      have pd : Active G {d} (R 3) p := by
        intro P base st; rw [singleton_union] at st; exact lp P (base _ (mem_singleton_self _)) st
      exact active_disjoint (disjoint_singleton_left.mpr q.db) ab q.first
        (active_isolate tb (by simp [dt.symm]) (active_before pd s))
        (active_isolate tb ta (active_before h pre))
    apply sink_sep (P := fun i => ¬Active G (R 2) (R 3) i)
      (fun c hc i hi ni j hj nj => not_congr (cl c hc i hi ni j hj nj)) (by rw [eq])
      (by rw [eq]; exact fun c hc => sink _ (anc_sub hc ((subset_insert _ _).trans (subset_insert _ _))))
    · exact fun i hi ni => mt (active_step (ancSelf _ _ vs) (mem_insert_of_mem hi) ni (mem_insert_of_mem hp) np) pa'
    · exact fun i hi => ⟨ne_of_mem_of_not_mem hi (disjoint_right.mp ab hb),not_not.mpr (active_of_mem hi)⟩
    exact fun i hi ne => mem_sdiff.mpr ⟨hi,by simp [ne]⟩
  exact remB_aux hr r.reduced hb ay (tip_sep hg hr hv hb sink ⟨p,hp,by simp [pa.1,pa.2,np],pm⟩)
end

noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
variable {d u i c : Fin n}

theorem below (ia : i ∉ A) (ja : j ∉ A) (e : i ∈ G j)
    (h : Trouble G t y A i) : Trouble G t y A j := by
  obtain ⟨u,a,f⟩ := h
  have s : Active G {j} A i := active_step (ancSelf _ _ (mem_union_left _ (mem_singleton_self j)))
    (mem_insert_self _ _) ja (mem_insert_of_mem e) ia (active_of_mem (mem_singleton_self _))
  refine ⟨u,?_,f⟩
  intro P base step
  apply a P (by simpa using s P base step)
  intro c hc
  apply step
  obtain ⟨k,hk,r⟩ := anc_iff_reaches.mp hc
  rcases mem_union.mp hk with v|v
  · obtain rfl := mem_singleton.mp v
    exact anc_iff_reaches.mpr ⟨_,mem_union_left _ (mem_singleton_self _),r.tail e⟩
  exact anc_iff_reaches.mpr ⟨_,mem_union_right _ v,r⟩

theorem bad_target (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (r : Canonical G R t y)
    (pre : t ∉ ancestors G (R 2 ∪ R 3))
    (anc : c ∈ ancestors G (R 3)) (na : c ∉ ancestors G (R 2))
    (bad : Trouble G t y (R 2) c) : Reaches G c y := by
  by_contra ny
  obtain ⟨b,hb,p⟩ := anc_iff_reaches.mp anc
  have ca : c ∉ R 2 := fun a => na (ancSelf _ _ a)
  let P (i) := Reaches G c i
  have a (i) (e : P i) : i ∉ R 2 := fun h => na (anc_iff_reaches.mpr ⟨_,h,e⟩)
  have z (i) (e : P i) := trouble_down ca (a i e) e na bad
  have nt (i) (hi : i ∈ R 2 ∪ R 3) (e : P i) (p : Reaches G i t) : False := by
    have ib := (mem_union.mp hi).resolve_left (a _ e)
    have h : i ∉ ancestors G (R 2) := fun f => na (anc_trans e f)
    obtain ⟨u,f,yu⟩ := z i e
    exact select_test hg hr hv (singleton_subset_iff.mpr ib)
      (singleton_subset_iff.mpr ((mem_ancestors_singleton_iff _ _ _).mpr
        ((reach_cut_last p).resolve_right h))) f yu
  obtain ⟨i,hi,e,s⟩ := last_vertex hg P (fun _ _ e p => e.trans p) nt
    (fun _ _ e q => ny (e.trans q)) ⟨_,mem_union_right _ hb,p⟩
  exact no_tip hg hr hv r ((mem_union.mp hi).resolve_left (a _ e)) (z _ e) pre s

theorem bad_parent (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (r : Canonical G R t y)
    (pre : t ∉ ancestors G (R 2 ∪ R 3))
    (anc : c ∈ ancestors G (R 3)) (ca : c ∉ R 2)
    (hj : j ∈ insert c (G c)) (ja : j ∉ R 2) (bad : Trouble G t y (R 2) c) :
    Trouble G t y (R 2) j := by
  rcases mem_insert.mp hj with rfl|e
  · exact bad
  by_cases h : c ∈ ancestors G (R 2)
  · obtain ⟨u,a,p⟩ := bad
    refine ⟨u,?_,p⟩
    have s : Active G {j} (R 2) c := active_step (anc_sub h subset_union_right)
      (mem_insert_of_mem e) ja (mem_insert_self _ _) ca (active_of_mem (mem_singleton_self _))
    intro P base step
    apply a P (by simpa using s P base step)
    intro k hk
    apply step
    apply anc_sub _ subset_union_right
    obtain ⟨v,hv,q⟩ := anc_iff_reaches.mp hk
    rcases mem_union.mp hv with v'|v'
    · obtain rfl := mem_singleton.mp v'
      exact anc_trans q h
    exact anc_iff_reaches.mpr ⟨_,v',q⟩
  have cy := bad_target hg hr hv r pre anc h bad
  have jt : j ≠ t := ne_of_mem_of_not_mem (anc_sub (paClosed _ _ anc e) subset_union_right) pre
  by_cases eq : c = y
  · subst c
    exact ⟨j,active_of_mem (mem_singleton_self _),paClosed _ _ (ancSelf _ _ (mem_singleton_self y))
      (mem_sdiff.mpr ⟨e,by simp [jt,ja]⟩)⟩
  have ct : c ∉ ancestors G {t} := by
    intro q
    have nc : c ≠ t := ne_of_mem_of_not_mem (anc_sub anc subset_union_right) pre
    have cb : c ∈ R 3 := by
      by_contra d
      simpa [r.roots c (by simp [boundNodes,eq,nc,ca,d])] using e
    obtain ⟨u,a,p⟩ := bad
    exact select_test hg hr hv (singleton_subset_iff.mpr cb)
      (singleton_subset_iff.mpr ((mem_ancestors_singleton_iff _ _ _).mpr
        ((reach_cut_last ((mem_ancestors_singleton_iff _ _ _).mp q)).resolve_right h))) a p
  have p : c ∉ ancestors G (insert t (R 2)) := by
    intro q
    obtain ⟨v,hv,path⟩ := anc_iff_reaches.mp q
    rcases mem_insert.mp hv with rfl|hv
    · exact ct ((mem_ancestors_singleton_iff _ _ _).mpr path)
    exact h (anc_iff_reaches.mpr ⟨_,hv,path⟩)
  have jt : j ≠ t := ne_of_mem_of_not_mem (anc_sub (paClosed _ _ anc e) subset_union_right) pre
  exact ⟨j,active_of_mem (mem_singleton_self _),(mem_ancestors_singleton_iff _ _ _).mpr
    (((reach_cut_last cy).resolve_right p).head (mem_sdiff.mpr ⟨e,by simp [jt,ja]⟩))⟩
end

noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
variable {d u i c : Fin n}
theorem exclude_early (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (r : Canonical G R t y)
    (q : Dry G t y (R 2) (R 3) d) (anc : d ∈ ancestors G (R 3)) (hb : b ∈ R 3)
    (bad : Trouble G t y (R 2) b) : DSep G {d} {b} (R 3 \ {b}) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let A := R 2
  let B := R 3
  let P i := Linked G d B i ∧ ¬ Trouble G t y A i
  have pre : t ∉ ancestors G ({d} ∪ A) := by
    intro h
    obtain ⟨i,hi,p⟩ := anc_iff_reaches.mp h
    rcases mem_union.mp hi with hi|hi
    · obtain rfl := mem_singleton.mp hi
      exact mem_parent_no_reverse hg q.par p
    exact q.pre (anc_iff_reaches.mpr ⟨_,mem_union_left _ hi,p⟩)
  have pd : P d := by
    refine ⟨link_self _ _ _,?_⟩
    rintro ⟨u,h,hy⟩
    have dt : t ∉ ({d} : Finset _) := fun e => pre (ancSelf _ _ (mem_union_left _ e))
    have dy := disjoint_singleton_left.mpr ya
    exact active_disjoint (disjoint_singleton_left.mpr q.da) dy q.last
      (active_isolate ta dt (active_before h pre)) (under_up (by simp [ty]) ta dy hy)
  apply sep_coloring P (by simpa using pd) (by simpa [P] using (show ¬P b from fun h => h.2 bad))
  rw [union_assoc,singleton_union b,← erase_eq,insert_erase hb,erase_eq]
  intro c hc i hi ni j hj nj
  have cb : c ∈ ancestors G B := by
    obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp hc
    apply anc_trans p
    rcases mem_union.mp hk with hk|hk
    · exact mem_singleton.mp hk ▸ anc
    exact ancSelf _ _ hk
  have step (i j) (hi : i ∈ insert c (G c)) (ni : i ∉ B \ {b})
      (hj : j ∈ insert c (G c)) (nj : j ∉ B \ {b}) (pi : P i) : P j := by
    obtain ⟨li,ok⟩ := pi
    have ib := linked_off q.db li
    have ia := (q.off hg ab li).1
    have link (k) (f : k ∈ insert c (G c)) (h : k ∉ B) : Linked G d B k :=
      link_step (anc_sub cb (subset_insert _ _)) hi ib f h li
    have away (k) (f : k ∈ insert c (G c)) : k ∉ A := by
      by_cases h : k ∈ B
      · exact disjoint_right.mp ab h
      exact (q.off hg ab (link _ f h)).1
    have ca := away _ (mem_insert_self _ _)
    have no : ¬ Trouble G t y A j := by
      intro p
      have a : Trouble G t y A c := by
        rcases mem_insert.mp hj with rfl|e
        · exact p
        exact below (away _ hj) ca e p
      exact ok (bad_parent hg hr hv r q.pre cb ca hi ia a)
    exact ⟨link j hj (fun e => nj (mem_sdiff.mpr ⟨e,fun h => no (mem_singleton.mp h ▸ bad)⟩)),no⟩
  exact ⟨step i j hi ni hj nj,step j i hj nj hi ni⟩

theorem late (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (r : Canonical G R t y) :
    t ∈ ancestors G (R 2) := by
  obtain ⟨b,hb,dep,bad⟩ := r.contact
  obtain ⟨l,g,h⟩|⟨d,q,anc,z⟩ := alternatives hg hr hv r hb bad dep
  · by_contra no
    apply pre_not_gate hg hr hv hb bad _ g h
    intro e
    obtain ⟨v,hv',p⟩ := anc_iff_reaches.mp e
    rcases mem_union.mp hv' with m|m
    · exact no (anc_iff_reaches.mpr ⟨_,m,p⟩)
    exact no_ancestor_B hg hr hv r (anc_iff_reaches.mpr ⟨_,m,p⟩)
  exact (z (exclude_early hg hr hv r q anc hb bad)).elim
end

noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
variable {u c i : Fin n}
theorem act_sub (s : K.Sub G) (h : Active K J A u) : Active G J A u := by
  intro P base step
  apply h P base
  intro c hc j hj nj k hk nk
  obtain ⟨w,hw,f⟩ := anc_iff_reaches.mp hc
  exact step c (anc_iff_reaches.mpr ⟨_,hw,reaches_sub s f⟩) _
    (insert_subset_insert _ (s _) hj) nj _ (insert_subset_insert _ (s _) hk) nk

theorem no_trouble_sep (ja : j ∉ A) (ya : y ∉ A)
    (no : ∀ u, Active G {j} A u → u ∈ ancestors (under G A) {y} → False) :
    DSep G {j} {y} A := by
  apply sep_coloring (Active G {j} A) (fun i h => active_of_mem h)
    (by simpa using fun h => no y h (ancSelf _ _ (mem_singleton_self y)))
  intro c hc i hi ni k hk nk
  by_cases z : c ∈ ancestors G ({j} ∪ A)
  · exact ⟨active_step z hi ni hk nk,active_step z hk nk hi ni⟩
  rw [union_comm {j},union_assoc] at hc
  have f (v) (h : v ∈ insert c (G c)) (n : v ∉ A) (a : Active G {j} A v) : False := by
    apply no v a
    obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hc
    have wy := (mem_union.mp hw).resolve_right (fun e => z (anc_iff_reaches.mpr ⟨_,e,p⟩))
    have q := (reach_cut_last p).resolve_right (show c ∉ ancestors G A from fun e => z (anc_sub e subset_union_right))
    rcases mem_insert.mp h with rfl|e
    · exact anc_iff_reaches.mpr ⟨_,wy,q⟩
    exact anc_iff_reaches.mpr ⟨_,wy,q.head (mem_sdiff.mpr ⟨e,n⟩)⟩
  exact iff_of_false (f _ hi ni) (f _ hk nk)

theorem late_gate (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (r : Canonical G R t y)
    (hb : b ∈ R 3) (bad : Trouble G t y (R 2) b)
    (dep : ¬ DSep G {t} {b} (R 3 \ {b})) :
    ∃ l, Gate G t (R 2) (R 3) l ∧ b ∈ blanket G l (R 3) := by
  apply (alternatives hg hr hv r hb bad dep).resolve_right
  rintro ⟨d,q,_⟩
  exact q.pre (anc_sub (late hg hr hv r) subset_union_left)

theorem iso_sep (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (r : Canonical G R t y) :
    DSep (SetTools.isolate G t) (blanket G t (R 3)) {y} (R 2) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  apply split_sep (ab.symm.mono_left (filter_subset _ _)) ya
  intro b h
  obtain ⟨hb,dep⟩ := mem_filter.mp h
  by_cases bad : Trouble G t y (R 2) b
  · obtain ⟨l,g,m⟩ := late_gate hg hr hv r hb bad dep
    exact take_one (ab.symm.mono_left (filter_subset _ _)) (disjoint_singleton_left.mpr ya)
      (gate_iso hg hr hv g) m
  apply no_trouble_sep (disjoint_right.mp ab hb) ya
  intro u a p
  obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp p
  refine bad ⟨u,act_sub (SetTools.isolate_sub G t) a,anc_iff_reaches.mpr ⟨_,hv,reaches_sub ?_ p⟩⟩
  intro i j e
  obtain ⟨e,h⟩ := mem_sdiff.mp e
  have k : j ∈ G i \ {t} := by
    by_cases it : i = t
    · simp [SetTools.isolate,it] at e
    simpa [SetTools.isolate,it] using e
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp k).1,by simp [h,show j ≠ t by simpa using (mem_sdiff.mp k).2]⟩

theorem conditioned (a : Active G J A u) : Active (under G A) J A u := by
  intro P base step
  apply a P base
  intro c hc i hi ni j hj nj
  have ac : c ∈ ancestors (under G A) (J ∪ A) := by
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp (first_hit hc)
    exact anc_iff_reaches.mpr ⟨v,hv,reaches_sub (cut_sub subset_union_right) p⟩
  have f (k) (h : k ∈ insert c (G c)) (e : k ∉ A) : k ∈ insert c (under G A c) := by
    rcases mem_insert.mp h with rfl|b
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨b,e⟩)
  exact step _ ac i (f _ hi ni) ni j (f _ hj nj) nj

theorem late_full (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (r : Canonical G R t y)
    (g : Gate G t (R 2) (R 3) l) (Jb : J = blanket G l (R 3))
    (s : K.Sub (trim G t y)) (tj : DSep (under K (R 2)) {t} (R 3 \ J) J)
    (a : Active K J (R 2) u) (p : Active K {y} (R 2) u) : False := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  obtain ⟨lb,⟨j,hj,e⟩,M,clean⟩ := g
  have sub : (under K (R 2)).Sub (trim G t y) := fun i => (sub_under _ _ i).trans (s i)
  obtain ⟨jb,sp,_⟩ := cover hg tb rfl
  have ytg := trim_yt hg hr hv r jb sp (iso_sep hg hr hv r)
  have yt := sub_sep sub (by simp [ya,yb]) (by simp [ta,tb]) ytg
  have q := full_proxy M hg hr hv e hj lb Jb clean
    (fun i => (sub i).trans (trim_sub G t y i)) yt tj
  exact active_disjoint (ab.symm.mono_left (cover hg lb Jb).1)
    (disjoint_singleton_left.mpr ya) q (conditioned a) (conditioned p)
end
end Trials

/- When treatment has descendants in A only, the original contact
must pass through treatment. A parent in B would then contradict
the selection test. -/
namespace Trials
noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
variable {d u c i : Fin n}
theorem to_t (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (r : Canonical G R t y) :
    Trouble G t y (R 2) t := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  obtain ⟨b,hb,dep,u,a,h⟩ := r.contact
  obtain ⟨l,g,m⟩ := late_gate hg hr hv r hb ⟨u,a,h⟩ dep
  have exc := take_one (ab.symm.mono_left (filter_subset _ _)) (disjoint_singleton_left.mpr ya)
    (gate_iso hg hr hv g) m
  have bt := ne_of_mem_of_not_mem hb tb
  have tt := disjoint_singleton_left.mpr ta
  have dy := disjoint_singleton_left.mpr ya
  have ba := disjoint_right.mp ab hb
  let P (i) := Active (under G {t}) {b} (R 2) i ∨ Active G {t} (R 2) i
  suffices P u by
    rcases this with e|e
    · exact (active_disjoint (disjoint_singleton_left.mpr ba) dy exc
        (active_isolate ta (by simp [bt.symm]) e) (under_up (by simp [ty]) ta dy h)).elim
    exact ⟨_,e,h⟩
  apply a P (fun i hi => .inl (active_of_mem hi))
  intro c hc i hi ni j hj nj
  by_cases ca : c ∈ ancestors G (R 2)
  · have ac : c ∈ ancestors G ({t} ∪ R 2) := anc_sub ca subset_union_right
    by_cases e : t ∈ G c
    · have yes (k) (f : k ∈ insert c (G c)) (nk : k ∉ R 2) : P k :=
        Or.inr (active_step ac (mem_insert_of_mem e) ta f nk (active_of_mem (mem_singleton_self t)))
      exact iff_of_true (yes _ hi ni) (yes _ hj nj)
    by_cases cu : c ∈ ancestors (under G {t}) (R 2)
    · have eq : G c = under G {t} c := by
        ext k
        simp only [under,mem_sdiff,mem_singleton]
        exact ⟨fun h => ⟨h,ne_of_mem_of_not_mem h e⟩,And.left⟩
      have p := anc_sub cu (subset_union_right : R 2 ⊆ {b} ∪ R 2)
      have fi := hi
      have fj := hj
      rw [eq] at fi fj
      exact or_congr ⟨active_step p fi ni fj nj,active_step p fj nj fi ni⟩
        ⟨active_step ac hi ni hj nj,active_step ac hj nj hi ni⟩
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp (first_hit ca)
    rcases reach_under_or_through {t} p with q|⟨k,hk,q,_⟩
    · exact (cu (anc_iff_reaches.mpr ⟨_,hv,reaches_sub (fun i => sdiff_subset_sdiff (sub_under _ _ i) Subset.rfl) q⟩)).elim
    obtain rfl := mem_singleton.mp hk
    have yes (k) (f : k ∈ insert c (G c)) (nk : k ∉ R 2) : P k := by
      right; apply active_up tt
      rcases mem_insert.mp f with rfl|m
      · exact (mem_ancestors_singleton_iff _ _ _).mpr q
      exact (mem_ancestors_singleton_iff _ _ _).mpr (q.head (mem_sdiff.mpr ⟨m,nk⟩))
    exact iff_of_true (yes _ hi ni) (yes _ hj nj)
  have yes (k) (f : k ∈ insert c (G c)) (nk : k ∉ R 2) : P k := by
    left
    apply active_up (disjoint_singleton_left.mpr ba)
    obtain ⟨v,mv,p⟩ := anc_iff_reaches.mp (family_reach hc ca f nk)
    rcases reach_under_or_through {t} p with q|⟨w,hw,_,q⟩
    · rw [show under (under G {t}) (R 2) = under (under G (R 2)) {t} by
        funext i; ext k; simp [under]; tauto]
      exact anc_iff_reaches.mpr ⟨_,mv,q⟩
    obtain rfl := mem_singleton.mp hw
    exact (no_ancestor_B hg hr hv r (anc_iff_reaches.mpr
      ⟨_,(singleton_subset_iff.mpr hb) mv,reaches_sub (sub_under _ _) q⟩)).elim
  exact iff_of_true (yes _ hi ni) (yes _ hj nj)

theorem no_B_par (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (r : Canonical G R t y) :
    Disjoint (G t) (R 3) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  obtain ⟨u,a,h⟩ := to_t hg hr hv r
  apply disjoint_left.mpr
  intro b e hb
  have ba := disjoint_right.mp ab hb
  have ct : t ∈ ancestors G ({b} ∪ R 2) := anc_sub (late hg hr hv r) subset_union_right
  have f : Active G {b} (R 2) t := active_step ct (mem_insert_of_mem e) ba
    (mem_insert_self _ _) ta (active_of_mem (mem_singleton_self b))
  apply select_test hg hr hv (singleton_subset_iff.mpr hb)
    (singleton_subset_iff.mpr (paClosed _ _ (ancSelf _ _ (mem_singleton_self t))
      (mem_sdiff.mpr ⟨e,ba⟩))) _ h
  intro P base step
  apply a P (by simpa using f P base step)
  intro c hc
  apply step
  obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
  rcases mem_union.mp hv with eq|m
  · obtain rfl := mem_singleton.mp eq
    exact anc_trans p ct
  exact anc_iff_reaches.mpr ⟨_,mem_union_right _ m,p⟩
end
end Trials

/- Retain the chosen parent of treatment, its parents in A and
parents with no children in B. After cutting arrows out of A,
only the chosen parent can still be an ancestor of B. -/
namespace Trials
noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
variable {c u i d : Fin n}

def branch (G : Graph (Fin n)) (t l : Fin n) (A B : Finset (Fin n)) : Graph (Fin n) :=
  fun v => if v = t then (G t).filter (fun i => i = l ∨ i ∈ A ∨ ∀ j ∈ B, i ∉ G j) else G v
theorem branch_sub (G : Graph (Fin n)) (t l : Fin n) (A B : Finset (Fin n)) :
    (branch G t l A B).Sub G := by
  intro i; unfold branch
  split
  next e => subst i; exact filter_subset _ _
  exact Subset.rfl

theorem par_sep (tb : t ∉ ancestors K B) (lb : l ∉ B) (jb : J ⊆ B)
    (s : DSep K {l} (B \ J) J)
    (par : ∀ i ∈ K t, i ∉ B ∧ K i = ∅ ∧ (i ∈ ancestors K B → i = l)) :
    DSep K {t} (B \ J) J := by
  obtain ⟨P,hp,hn,cl⟩ := moral_region _ s
  rw [union_assoc,sdiff_union_of_subset jb] at cl
  let V := ancestors K B
  let Q (i) := i ∈ insert t (K t) ∨ (i ∈ V ∧ P i)
  have off (i) (h : i ∈ B) (q : Q i) : P i := by
    rcases q with q|q
    · rcases mem_insert.mp q with rfl|e
      · exact (tb (ancSelf _ _ h)).elim
      exact ((par _ e).1 h).elim
    exact q.2
  apply sep_coloring Q (fun i hi => .inl (mem_insert.mpr (.inl (mem_singleton.mp hi))))
    (fun i hi h => hn _ hi (mem_sdiff.mp hi).2 (off _ (mem_sdiff.mp hi).1 h))
  rw [union_assoc,sdiff_union_of_subset jb]
  intro c hc i hi ni j hj nj
  by_cases cb : c ∈ V
  · have f := insert_subset cb (paClosed K B cb)
    have a (i) (h : i ∈ insert c (K c)) : Q i ↔ P i := by
      refine ⟨?_,fun p => .inr ⟨f h,p⟩⟩
      rintro (q|q)
      · rcases mem_insert.mp q with rfl|q
        · exact (tb (f h)).elim
        have eq := (par _ q).2.2 (f h)
        subst i
        exact hp _ (mem_singleton_self _) (mt (@jb l) lb)
      exact q.2
    have h := anc_sub cb (subset_union_right : B ⊆ {l} ∪ B)
    rw [a i hi,a j hj]
    exact ⟨cl _ h _ hi ni _ hj nj,cl _ h _ hj nj _ hi ni⟩
  have ct := family_reach hc cb (mem_insert_self _ _) (fun h => cb (ancSelf _ _ h))
  have f (i) (h : i ∈ insert c (K c)) : Q i := by
    left
    by_cases e : c = t
    · subst c; exact h
    obtain ⟨v,q,g⟩ := parent_on_path ((mem_ancestors_singleton_iff _ _ _).mp ct) (Ne.symm e)
    have vt := (mem_sdiff.mp g).1
    have eq : c = v := by
      by_contra ne
      obtain ⟨w,_,f⟩ := parent_on_path q (Ne.symm ne)
      simpa [(par v vt).2.1] using (mem_sdiff.mp f).1
    subst c
    rw [(par v vt).2.1] at h
    have iv : i = v := by simpa using h
    exact mem_insert_of_mem (iv ▸ vt)
  exact iff_of_true (f i hi) (f j hj)

theorem direct_to_B (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (r : Canonical G R t y)
    (db : d ∉ R 3) (h : d ∈ ancestors (under G (R 2)) (R 3)) :
    ∃ j ∈ R 3, d ∈ G j := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  obtain ⟨j,hj,q⟩ := anc_iff_reaches.mp (first_hit h)
  have f (i) (p : Reaches (under (under G (R 2)) (R 3)) d i)
      (e : i ∈ under (under G (R 2)) (R 3) j) : i = d ∨ i = y := by
    by_cases id : i = d
    · exact .inl id
    obtain ⟨v,_,g⟩ := parent_on_path p id
    have a := (mem_sdiff.mp (mem_sdiff.mp g).1).1
    have b := mem_sdiff.mp e
    have c := mem_sdiff.mp b.1
    have it : i ≠ t := fun eq => no_direct hg hr hv r hj (eq ▸ c.1)
    by_contra no
    simpa [r.roots i (by simp [boundNodes,(not_or.mp no).2,c.2,b.2,it])] using a
  obtain ⟨i,p,e⟩ := parent_on_path q (ne_of_mem_of_not_mem hj db)
  have ij := (mem_sdiff.mp (mem_sdiff.mp e).1).1
  refine ⟨j,hj,?_⟩
  rcases f i p e with eq|eq
  · exact eq ▸ ij
  subst i
  by_cases dy : d = y
  · exact dy ▸ ij
  obtain ⟨v,z,g⟩ := parent_on_path p (Ne.symm dy)
  have a := mem_sdiff.mp g
  have b := mem_sdiff.mp a.1
  have vj := r.short y (by simp [ty.symm,ya,yb]) j ij b.1
  have ve : v ∈ under (under G (R 2)) (R 3) j :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨vj,b.2⟩,a.2⟩
  rcases f v z ve with rfl|rfl
  · exact vj
  exact (mem_parent_no_reverse hg b.1 .refl).elim
end

noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
variable {d u c i : Fin n}

theorem branch_exclude (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (r : Canonical G R t y)
    (g : Gate G t (R 2) (R 3) l)
    (a : Active (branch G t l (R 2) (R 3)) (blanket G l (R 3)) (R 2) u)
    (h : u ∈ ancestors (under G (insert t (R 2))) {y}) : False := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let K := branch G t l (R 2) (R 3)
  let L := trim K t y
  let S := under L (R 2)
  have kt : K.Sub G := branch_sub _ _ _ _ _
  have lk : L.Sub K := trim_sub _ _ _
  have ls : L.Sub (trim G t y) := by
    intro i; unfold L trim
    split
    · exact sdiff_subset_sdiff (kt i) Subset.rfl
    exact kt i
  have sg : S.Sub G := fun i => ((sub_under L (R 2) i).trans (lk i)).trans (kt i)
  have nb := no_ancestor_B hg hr hv r
  have par := no_B_par hg hr hv r
  obtain ⟨jb,sp,_⟩ := cover hg g.1 rfl
  have nt : t ∉ ancestors S (R 3) := by
    intro m
    obtain ⟨i,hi,p⟩ := anc_iff_reaches.mp m
    exact nb (anc_iff_reaches.mpr ⟨_,hi,reaches_sub sg p⟩)
  have tj : DSep S {t} (R 3 \ blanket G l (R 3)) (blanket G l (R 3)) := by
    apply par_sep nt g.1 jb (sub_sep sg (disjoint_singleton_left.mpr (mt (@jb _) g.1)) sdiff_disjoint sp)
    intro i hi
    have e := sg t hi
    have ib := disjoint_left.mp par e
    have f := mem_sdiff.mp hi
    have m := lk _ f.1
    simp only [K,branch,ite_true,mem_filter] at m
    refine ⟨ib,subset_empty.mp ((sg _).trans (par_type hg hr r e ib f.2).subset),?_⟩
    intro p
    obtain ⟨v,hv',q⟩ := anc_iff_reaches.mp p
    have k : S.Sub (under G (R 2)) := fun i => sdiff_subset_sdiff ((lk i).trans (kt i)) Subset.rfl
    obtain ⟨j,hj,w⟩ := direct_to_B hg hr hv r ib (anc_iff_reaches.mpr ⟨_,hv',reaches_sub k q⟩)
    exact m.2.resolve_right (fun v => (v.resolve_left f.2) j hj w)
  apply late_full hg hr hv r g rfl ls tj
  · apply untrim a
    intro e m
    have orig := kt _ e
    obtain ⟨v,mv,q⟩ := anc_iff_reaches.mp m
    have a := reaches_sub kt q
    rcases mem_union.mp mv with vj|va
    · exact nb (anc_iff_reaches.mpr ⟨_,jb vj,a.head orig⟩)
    exact post_test hg hr hv orig (anc_iff_reaches.mpr ⟨_,va,a⟩) .refl
  apply trim_up _ ya
  suffices ∀ i ∈ ancestors (under G (insert t (R 2))) {y},
      i ≠ t ∧ i ∈ ancestors (under K (insert t (R 2))) {y} from (this _ h).2
  apply back_prop
  · exact fun i hi => ⟨by simpa [mem_singleton.mp hi] using ty.symm,ancSelf _ _ hi⟩
  intro i hi j e
  have f := mem_sdiff.mp e
  exact ⟨(not_or.mp (mt mem_insert.mpr f.2)).1,paClosed _ _ hi.2
    (mem_sdiff.mpr ⟨by simpa [K,branch,hi.1] using f.1,f.2⟩)⟩

theorem fork_gate (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (r : Canonical G R t y)
    (e : d ∈ G t) (hj : j ∈ R 3) (dj : d ∈ G j) :
    Gate G t (R 2) (R 3) d ∧ j ∈ blanket G d (R 3) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have db := disjoint_left.mp (no_B_par hg hr hv r) e
  have nb := no_ancestor_B hg hr hv r
  have self := ancSelf (under G (R 3)) {d} (mem_singleton_self _)
  have dt : d ∈ ancestors (under G (R 3)) {t} :=
    paClosed _ _ (ancSelf _ _ (mem_singleton_self t)) (mem_sdiff.mpr ⟨e,db⟩)
  obtain ⟨v,va,p⟩ := anc_iff_reaches.mp (late hg hr hv r)
  have da : d ∈ ancestors (under G (R 3)) (R 2) :=
    paClosed _ _ (anc_iff_reaches.mpr ⟨_,va,(reach_cut_last p).resolve_right nb⟩) (mem_sdiff.mpr ⟨e,db⟩)
  refine ⟨⟨db,⟨j,hj,dj⟩,clean_trek hg db tb ab ⟨_,self,dt⟩ ⟨_,self,da⟩⟩,mem_filter.mpr ⟨hj,?_⟩⟩
  intro s
  have z := along_B hj (ancSelf _ _ hj) (mem_insert_of_mem dj) (by simp [db]) (mem_insert_self _ _)
    (by simp) s
  exact reflex hg (by simp) z
end
end Trials

/- Trace a path in the ancestors of A and treatment. Each family
either preserves the path in the restricted graph or connects it
to a child in B of a removed parent of treatment. -/
namespace Trials
noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)
variable {u c i : Fin n}

theorem trace_anc (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (r : Canonical G R t y)
    (ct : c ≠ t) (h : c ∈ ancestors G ({t} ∪ R 2)) (ne : G c ≠ ∅) :
    c ∈ ancestors (under G {t}) (R 2) := by
  have p : Reaches G c t ∨ c ∈ ancestors (under G {t}) (R 2) := by
    obtain ⟨v,hv,q⟩ := anc_iff_reaches.mp h
    rcases mem_union.mp hv with e|e
    · exact .inl (mem_singleton.mp e ▸ q)
    rcases reach_under_or_through {t} q with p|⟨i,hi,w,_⟩
    · exact .inr (anc_iff_reaches.mpr ⟨_,e,p⟩)
    exact .inl (mem_singleton.mp hi ▸ w)
  rcases p with p|p
  · obtain ⟨v,q,e⟩ := parent_on_path p ct.symm
    by_cases va : v ∈ R 2
    · rcases reach_under_or_through {t} q with path|⟨i,hi,_,p⟩
      · exact anc_iff_reaches.mpr ⟨_,va,path⟩
      exact (mem_parent_no_reverse hg e (mem_singleton.mp hi ▸ p)).elim
    have z := par_type hg hr r e (disjoint_left.mp (no_B_par hg hr hv r) e) va
    by_cases cv : c = v
    · exact (ne (cv ▸ z)).elim
    obtain ⟨i,_,f⟩ := parent_on_path q (Ne.symm cv)
    simp [z] at f
  exact p

theorem keep_anc (ta : t ∉ A) (eq : ∀ i, i ≠ t → K i = G i)
    (h : c ∈ ancestors (under G {t}) A) : c ∈ ancestors K A := by
  suffices ∀ i ∈ ancestors (under G {t}) A, i ≠ t ∧ i ∈ ancestors K A from (this _ h).2
  apply back_prop
  · exact fun i hi => ⟨ne_of_mem_of_not_mem hi ta,ancSelf _ _ hi⟩
  intro i hi j e
  obtain ⟨f,ne⟩ := mem_sdiff.mp e
  exact ⟨fun h => ne (mem_singleton.mpr h),paClosed _ _ hi.2 (by rw [eq _ hi.1]; exact f)⟩

theorem t_stays (hg : Acyclic G) (ta : t ∉ A) (eq : ∀ i, i ≠ t → K i = G i)
    (h : t ∈ ancestors G A) : t ∈ ancestors K A := by
  obtain ⟨i,hi,p⟩ := anc_iff_reaches.mp h
  rcases p.cases_head with rfl|⟨v,e,q⟩
  · exact (ta hi).elim
  have vt : v ≠ t := fun f => mem_parent_no_reverse hg e (f ▸ .refl)
  rcases reach_under_or_through {t} q with p|⟨i,hi,s,_⟩
  · exact paClosed _ _ (keep_anc ta eq (anc_iff_reaches.mpr ⟨_,hi,p⟩)) (by rw [eq _ vt]; exact e)
  exact (mem_parent_no_reverse hg e (mem_singleton.mp hi ▸ s)).elim

theorem trace (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (r : Canonical G R t y)
    (l : Fin n) (a : Active G {t} (R 2) u) :
    Active (branch G t l (R 2) (R 3)) {t} (R 2) u ∨
    ∃ j ∈ R 3, (∃ i ∈ G t, i ∈ G j) ∧ Active (under G {t}) {j} (R 2) u := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let K := branch G t l (R 2) (R 3)
  let P (i) := Active K {t} (R 2) i ∨
    ∃ j ∈ R 3, (∃ i ∈ G t, i ∈ G j) ∧ Active (under G {t}) {j} (R 2) i
  have eq (i) (it : i ≠ t) : K i = G i := by simp [K,branch,it]
  apply a P (fun i hi => .inl (active_of_mem hi))
  intro c hc i hi ni k hk nk
  by_cases ct : c = t
  · subst c
    have yes (i) (hi : i ∈ insert t (G t)) (ni : i ∉ R 2) : P i := by
      by_cases f : i ∈ insert t (K t)
      · exact .inl (active_step (ancSelf _ _ (mem_union_left _ (mem_singleton_self t)))
          (mem_insert_self _ _) ta f ni (active_of_mem (mem_singleton_self _)))
      have e := (mem_insert.mp hi).resolve_left fun it => f (mem_insert.mpr (.inl it))
      have b : ∃ j ∈ R 3, i ∈ G j := by
        by_contra no
        apply f
        apply mem_insert_of_mem
        simp only [K,branch,ite_true,mem_filter]
        exact ⟨e,.inr (.inr fun j hj h => no ⟨_,hj,h⟩)⟩
      obtain ⟨j,hj,g⟩ := b
      have it : i ≠ t := fun f => mem_parent_no_reverse hg e (f ▸ .refl)
      exact .inr ⟨j,hj,⟨i,e,g⟩,active_step (ancSelf _ _ (mem_union_left _ (mem_singleton_self j)))
        (mem_insert_self _ _) (disjoint_right.mp ab hj)
        (mem_insert_of_mem (mem_sdiff.mpr ⟨g,by simp [it]⟩)) ni (active_of_mem (mem_singleton_self _))⟩
    exact iff_of_true (yes _ hi ni) (yes _ hk nk)
  by_cases empty : G c = ∅
  · simp [empty] at hi hk
    rw [hi,hk]
  have ac := trace_anc hg hr hv r ct hc empty
  have ck : c ∈ ancestors K ({t} ∪ R 2) := anc_sub (keep_anc ta eq ac) subset_union_right
  have e := eq _ ct
  by_cases tc : t ∈ G c
  · have yes (i) (h : i ∈ insert c (G c)) (n : i ∉ R 2) : P i :=
      Or.inl (active_step ck (by rw [e]; exact mem_insert_of_mem tc) ta
        (by rw [e]; exact h) n (active_of_mem (mem_singleton_self _)))
    exact iff_of_true (yes _ hi ni) (yes _ hk nk)
  have uc : under G {t} c = G c := by
    ext v
    simp only [under,mem_sdiff,mem_singleton]
    exact and_iff_left_of_imp fun h d => tc (d ▸ h)
  have step (i k) (hi : i ∈ insert c (G c)) (ni : i ∉ R 2)
      (hk : k ∈ insert c (G c)) (nk : k ∉ R 2) (p : P i) : P k := by
    rcases p with a|⟨j,hj,f,a⟩
    · exact .inl (active_step ck (by rw [e]; exact hi) ni (by rw [e]; exact hk) nk a)
    exact .inr ⟨j,hj,f,active_step (anc_sub ac subset_union_right)
      (by rw [uc]; exact hi) ni (by rw [uc]; exact hk) nk a⟩
  exact ⟨step i k hi ni hk nk,step k i hk nk hi ni⟩
end

noncomputable section
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
variable {n : ℕ} {G K : Graph (Fin n)} {j t y l b : Fin n} {A B S J L : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} (M N : Net G)

theorem canonical_impossible (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (r : Canonical G R t y) : False := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  by_cases h : ∃ i ∈ G t, i ∉ R 2 ∧ ∃ j ∈ R 3, i ∈ G j
  · obtain ⟨l,e,la,j,hj,f⟩ := h
    obtain ⟨g,m⟩ := fork_gate hg hr hv r e hj f
    obtain ⟨u,a,p⟩ := to_t hg hr hv r
    rcases trace hg hr hv r l a with a|⟨b,hb,⟨d,z,w⟩,a⟩
    · let K := branch G t l (R 2) (R 3)
      let J := blanket G l (R 3)
      have jt : j ≠ t := ne_of_mem_of_not_mem hj tb
      have fj : l ∈ K j := by simpa [K,branch,jt] using f
      have et : l ∈ K t := by simp [K,branch,e]
      have aj : Active K J (R 2) l := active_step (ancSelf _ _ (mem_union_left _ m))
        (mem_insert_self _ _) (disjoint_right.mp ab hj) (mem_insert_of_mem fj) la (active_of_mem m)
      have ct : t ∈ ancestors K (J ∪ R 2) := anc_sub
        (t_stays hg ta (fun i it => by simp [K,branch,it]) (late hg hr hv r)) subset_union_right
      have at' := active_step ct (mem_insert_of_mem et) la (mem_insert_self _ _) ta aj
      apply branch_exclude hg hr hv r g _ p
      intro P base step
      apply a P (by simpa using at' P base step)
      intro c hc
      apply step
      obtain ⟨v,hv,q⟩ := anc_iff_reaches.mp hc
      rcases mem_union.mp hv with h|h
      · obtain rfl := mem_singleton.mp h
        exact anc_trans q ct
      exact anc_iff_reaches.mpr ⟨_,mem_union_right _ h,q⟩
    obtain ⟨g',b'⟩ := fork_gate hg hr hv r z hb w
    have dy := disjoint_singleton_left.mpr ya
    have s := take_one (ab.symm.mono_left (filter_subset _ _)) dy (gate_iso hg hr hv g') b'
    have bt := ne_of_mem_of_not_mem hb tb
    exact active_disjoint (disjoint_singleton_left.mpr (disjoint_right.mp ab hb))
      dy s (active_isolate ta (by simp [bt.symm]) a) (under_up (by simp [ty]) ta dy p)
  obtain ⟨b,hb,dep,u,a,p⟩ := r.contact
  obtain ⟨l,g,m⟩ := late_gate hg hr hv r hb ⟨u,a,p⟩ dep
  have eq : branch G t l (R 2) (R 3) = G := by
    funext v
    unfold branch
    split
    next e =>
      subst v
      apply filter_true_of_mem
      intro i hi
      exact .inr (or_iff_not_imp_left.mpr fun na j hj ij => h ⟨i,hi,na,j,hj,ij⟩)
    rfl
  apply branch_exclude hg hr hv r g _ p
  rw [eq]
  intro P base step
  apply a P (by simpa using base _ m)
  exact fun c hc => step _ (anc_sub hc (union_subset_union (singleton_subset_iff.mpr m) Subset.rfl))
end
end Trials

theorem necessary : Formula.SetNecessary F H := by
  intro n G hg R t y hr hv
  by_contra fail
  obtain ⟨Q,K,_,hq,hk,v,r⟩ := canonical_failure hg hr hv fail
  exact Trials.canonical_impossible hk hq v r

end IdTheory.Discovered.Shape31

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape31.F IdTheory.Discovered.Shape31.H :=
  IdTheory.Discovered.Shape31.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape31.F IdTheory.Discovered.Shape31.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape31.necessary

#print axioms IdTheory.Discovered.Shape31.necessary
