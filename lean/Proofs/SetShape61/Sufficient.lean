import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia

namespace IdTheory.Discovered.Shape61

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) (P(t | b, y) P(y | a, b)) / ((sum_{y} P(t | b, y) P(y | a, b)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 3}) (.prob 1 {2, 3})) (.sum {1} (.mul (.prob 0 {1, 3}) (.prob 1 {2, 3})))))))

/-- The criterion: ((({A} ⊥ {Y} | {B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({T} ⊥ {A} | {B, Y} in G) ∧ ({A} ⊥ {B} | {T} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({T} ⊥ {A} | {B, Y} in G) ∧ ({B} ⊥ {Y} | {A, T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ ({Y} ⊥ {T, A, B} | {} in G)). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [2] [1] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.dsep ⟨[], []⟩ [0] [2] [3, 1]) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3])))) (.or (.and (.dsep ⟨[], []⟩ [0] [2] [3, 1]) (.and (.dsep ⟨[], []⟩ [3] [1] [2, 0]) (.dsep ⟨[], [0]⟩ [0] [1] []))) (.dsep ⟨[], []⟩ [1] [0, 2, 3] []))))

/-- When a variable `C` may be removed, from A: ({Y} ⊥ {C} | {A, B} in G); from B: ((({T} ⊥ {C} | {B, Y} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({A} ⊥ {C} | {B, Y} in G) ∧ ({Y} ⊥ {C} | {B, T} in G))). -/
def D : Fin 2 → Crit 5 := ![(.dsep ⟨[], []⟩ [1] [4] [2, 3]), (.or (.and (.dsep ⟨[], []⟩ [0] [4] [3, 1]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.and (.dsep ⟨[], []⟩ [2] [4] [3, 1]) (.dsep ⟨[], []⟩ [1] [4] [3, 0])))]

/-- A step to Σ_{a, b} P(a | t) P(b) P(y | a, b, t): ({T} ⊥ {A} | {B, Y} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [0] [2] [3, 1])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {A, T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({Y} ⊥ {A} | {B, T} in G))). -/
def C_1 : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [3] [2, 0])) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [2] [3] [0]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])))))

/-- Its removals: (({B} ⊥ {C} | {T, A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): ({Y} ⊥ {A} | {B} in G). -/
def W_2 : Crit 4 := (.dsep ⟨[], []⟩ [1] [2] [3])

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

/-- A step to Σ_{a, b} P(a | t) P(b) P(y | a, b): ({T} ⊥ {Y} | {B} in G). -/
def W_3 : Crit 4 := (.dsep ⟨[], []⟩ [0] [1] [3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {} in G) ∧ ({Y} ⊥ {B} | {A} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {} in G) ∧ ({A} ⊥ {B} | {} in G)) ∨ (({Y} ⊥ {B} | {A} in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T]) ∧ ({Y} ⊥ {T} | {A, B} in G) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (({A} ⊥ {T} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {T} in G[bar T; under A]) ∧ ({Y} ⊥ {T} | {A} in G[bar T,A]) ∧ ¬(A ∈ An(B) in G) ∧ ({Y} ⊥ {A} | {B} in G[under A]))). -/
def C_3 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [1] [3] [2]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.dsep ⟨[], [0]⟩ [1] [0] []))) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [1] [0] [3]) (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.dsep ⟨[0], [2]⟩ [1] [2] [0]) (.and (.dsep ⟨[0, 2], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.dsep ⟨[], [2]⟩ [1] [2] [3]))))))))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A} in G))); (({A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)). -/
def D_3 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2]))), (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3]))]

/-- A step to the effect: (¬(T ∈ An(C) in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({Y} ⊥ {A} | {T, C} in G[bar T; under A]) ∧ ({Y} ⊥ {T} | {A, C} in G[bar A,T]) ∧ (({C} ⊥ {T} | {} in G) ∨ ({Y} ⊥ {C} | {} in G[bar T])) ∧ (((¬(A ∈ An(B) in G) ∧ ¬(A ∈ An(C) in G)) ∧ ({B} ⊥ {C} | {} in G) ∧ ({Y} ⊥ {A} | {B, C} in G[under A])) ∨ ((¬(A ∈ An(T) in G) ∧ ¬(A ∈ An(C) in G)) ∧ ({T} ⊥ {C} | {} in G) ∧ ({T} ⊥ {A, C} | {B} in G) ∧ ({Y} ⊥ {B} | {A, T, C} in G) ∧ ({Y} ⊥ {A} | {T, C} in G[under A])))). -/
def W_3_1 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 0 4)) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], [2]⟩ [1] [2] [0, 4]) (.and (.dsep ⟨[2, 0], []⟩ [1] [0] [2, 4]) (.and (.or (.dsep ⟨[], []⟩ [4] [0] []) (.dsep ⟨[0], []⟩ [1] [4] [])) (.or (.and (.and (.not (.anc ⟨[], []⟩ 2 3)) (.not (.anc ⟨[], []⟩ 2 4))) (.and (.dsep ⟨[], []⟩ [3] [4] []) (.dsep ⟨[], [2]⟩ [1] [2] [3, 4]))) (.and (.and (.not (.anc ⟨[], []⟩ 2 0)) (.not (.anc ⟨[], []⟩ 2 4))) (.and (.dsep ⟨[], []⟩ [0] [4] []) (.and (.dsep ⟨[], []⟩ [0] [2, 4] [3]) (.and (.dsep ⟨[], []⟩ [1] [3] [2, 0, 4]) (.dsep ⟨[], [2]⟩ [1] [2] [0, 4])))))))))))

/-- Its criterion: true. -/
def C_3_1 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_3_1 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to the effect: (¬(T ∈ An(C) in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({T} ⊥ {Y} | {A, C} in G[bar T]) ∧ (({C} ⊥ {T} | {} in G) ∨ ({Y} ⊥ {C} | {} in G[bar T])) ∧ ({T} ⊥ {C} | {} in G) ∧ ({T} ⊥ {A, C} | {B} in G) ∧ ({Y} ⊥ {B} | {A, T, C} in G)). -/
def W_3_2 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 0 4)) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], []⟩ [0] [1] [2, 4]) (.and (.or (.dsep ⟨[], []⟩ [4] [0] []) (.dsep ⟨[0], []⟩ [1] [4] [])) (.and (.dsep ⟨[], []⟩ [0] [4] []) (.and (.dsep ⟨[], []⟩ [0] [2, 4] [3]) (.dsep ⟨[], []⟩ [1] [3] [2, 0, 4])))))))

/-- Its criterion: true. -/
def C_3_2 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_3_2 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H_3 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_3.sets
    (GraphCond.or (GraphCond.via 0 W_3_1 ![[0], [1], [2], [3]] (C_3_1.pruned D_3_1))
    (GraphCond.via 0 W_3_2 ![[0], [1], [2], [3]] (C_3_2.pruned D_3_2)))) D_3

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.or (GraphCond.viaWhole W_2 ![[0], [1], [3], []] H_2)
    (GraphCond.viaWhole W_3 ![[0], [1], [2], [3]] H_3)))) D
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Aux12


open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) P(y | a, b, t)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.prob 1 {0, 2, 3}))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {A, T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({Y} ⊥ {A} | {B, T} in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [3] [2, 0])) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [2] [3] [0]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])))))

/-- When a variable `C` may be removed, from A: (({B} ⊥ {C} | {T, A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); from B: (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]
theorem addParents_ancestors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S : Finset ι) :
    addParents G (ancestors G S) = ancestors G S := by
  let A (m : ℕ) := (addParents G)^[m] S
  have next (m : ℕ) : A (m + 1) = addParents G (A m) :=
    Function.iterate_succ_apply' _ _ _
  have strict (m : ℕ) (h : A m ≠ A (m + 1)) : A m ⊂ A (m + 1) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, h⟩
    rw [next m]
    exact Finset.subset_union_left
  have growth (m : ℕ) : A m ≠ A (m + 1) → m + 1 ≤ (A (m + 1)).card := by
    induction m with
    | zero =>
      intro h
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (card_lt_card (strict 0 h)))
    | succ m ih =>
      intro h
      have prev : A m ≠ A (m + 1) := by
        intro e
        apply h
        exact (next m).trans ((congrArg (addParents G) e).trans (next (m + 1)).symm)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih prev) (card_lt_card (strict (m + 1) h)))
  change addParents G (A (Fintype.card ι)) = A (Fintype.card ι)
  rw [← next]
  by_contra h
  exact (Nat.not_succ_le_self _) (le_trans (growth _ (Ne.symm h)) (card_le_univ _))

theorem seed_subset_ancestors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S := by
  unfold ancestors
  generalize Fintype.card ι = m
  induction m with
  | zero => exact Subset.rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans subset_union_left

theorem barDsep_of_not_ancestor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) {t : ι} {S : Finset ι} (ht : t ∉ ancestors G S) :
    DSep (bar G {t}) S {t} ∅ := by
  let H := bar G {t}
  let B := ancestors G S
  have hb : S ⊆ B := seed_subset_ancestors G S
  have hbt : t ∉ S := fun h => ht (hb h)
  have root : H t = ∅ := by simp [H, bar]
  have parent_closed {i j : ι} (hi : i ∈ B) (hj : j ∈ G i) : j ∈ B := by
    change j ∈ ancestors G S
    rw [← addParents_ancestors G S]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)
  have ancestry (m : ℕ) : (addParents H)^[m] (S ∪ {t}) ⊆ insert t B := by
    induction m with
    | zero =>
      change S ∪ {t} ⊆ insert t B
      exact union_subset (hb.trans (subset_insert _ _)) (singleton_subset_iff.mpr (mem_insert_self _ _))
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · exact ih hj
      · obtain ⟨i, hi, hji⟩ := (mem_filter.mp hj).2
        have hit : i ≠ t := by rintro rfl; simp [root] at hji
        have hiB := (mem_insert.mp (ih hi)).resolve_left hit
        exact mem_insert_of_mem (parent_closed hiB (by simpa [H, bar, hit] using hji))
  let U := ancestors H (S ∪ {t})
  have isolated (i : ι) : ¬ moralAdj H U t i := by
    rintro ⟨_, hiU, hi | hi | ⟨c, hcU, hc, _⟩⟩
    · simp [root] at hi
    · have hit : i ≠ t := by rintro rfl; simp [root] at hi
      exact ht (parent_closed ((mem_insert.mp (ancestry _ hiU)).resolve_left hit)
        (by simpa [H, bar, hit] using hi))
    · have hct : c ≠ t := by rintro rfl; simp [root] at hc
      exact ht (parent_closed ((mem_insert.mp (ancestry _ hcU)).resolve_left hct)
        (by simpa [H, bar, hct] using hc))
  have forward (m : ℕ) : t ∉ (addNeighbours H U ∅)^[m] S := by
    induction m with
    | zero => exact hbt
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro h
      rcases mem_union.mp h with h | h
      · exact ih h
      · obtain ⟨i, _, hi, htU, edge⟩ := (mem_filter.mp h).2.2
        apply isolated i
        refine ⟨htU, hi, ?_⟩
        rcases edge with edge | edge | ⟨c, hc, hic, htc⟩
        · exact Or.inr (Or.inl edge)
        · exact Or.inl edge
        · exact Or.inr (Or.inr ⟨c, hc, htc, hic⟩)
  have backward (m : ℕ) : (addNeighbours H U ∅)^[m] {t} = {t} := by
    apply Function.iterate_fixed
    ext i
    constructor
    · intro hi
      rcases mem_union.mp hi with hi | hi
      · exact hi
      · obtain ⟨j, hj, hji⟩ := (mem_filter.mp hi).2.2
        obtain rfl := mem_singleton.mp hj
        exact (isolated i hji).elim
    · exact mem_union_left _
  constructor
  · simpa [DSepDir, H, U, disjoint_singleton_right] using forward (Fintype.card ι)
  · change DSepDir H {t} S ∅
    unfold DSepDir
    rw [union_empty, union_comm ({t} : Finset ι) S, sdiff_empty, sdiff_empty]
    change Disjoint ((addNeighbours H U ∅)^[Fintype.card ι] {t}) S
    rw [backward]
    exact disjoint_singleton_left.mpr hbt

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Split off the inner sum over S, including when S is empty. -/
theorem split_sum {S R : Finset ι} (h : Disjoint S R)
    (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off (S ∪ R) x, f z = ∑ z ∈ off R x, ∑ w ∈ off S z, f w := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hiR, hSR⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_off_insert (by simp [hi, hiR]), ih hSR]
    exact sum_congr rfl fun z _ => (sum_off_insert hi z f).symm

theorem sum_marg_set (f : (∀ i, V i) → ℝ) {S K : Finset ι}
    (h : Disjoint S K) (x : ∀ i, V i) :
    ∑ z ∈ off S x, marg f (S ∪ K) z = marg f K x := by
  induction S using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hiK, hSK⟩ := disjoint_insert_left.mp h
    have hn : i ∉ S ∪ K := by simp [hi, hiK]
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert f hn, ih hSK]

theorem agree_off {S K : Finset ι} {x z : ∀ i, V i}
    (hz : z ∈ off S x) (h : Disjoint S K) :
    ∀ i ∈ K, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (fun hs => disjoint_left.mp h hs hi)

theorem chain (f : (∀ i, V i) → ℝ) (S A U : Finset ι)
    (z : ∀ i, V i) (hp : 0 < marg f (A ∪ U) z) :
    cond f (S ∪ A) U z = cond f A U z * cond f S (A ∪ U) z := by
  unfold cond
  rw [union_assoc, div_mul_div_comm, mul_comm (marg f U z),
    mul_div_mul_left _ _ hp.ne']

theorem total_set (f : (∀ i, V i) → ℝ) {S Y K : Finset ι}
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

theorem joint_pos (K : Finset ι) (x : ∀ i, V i) :
    0 < marg M.joint K x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos _ _ _

theorem normalized {S K : Finset ι} (h : Disjoint S K) (x : ∀ i, V i) :
    ∑ z ∈ off S x, cond M.joint S K z = 1 := by
  calc
    _ = ∑ z ∈ off S x, marg M.joint (S ∪ K) z / marg M.joint K x := by
      refine sum_congr rfl fun z hz => ?_
      unfold cond
      rw [marg_congr M.joint K (agree_off hz h)]
    _ = _ := by
      rw [← Finset.sum_div, sum_marg_set _ h, div_self (joint_pos M K x).ne']

variable (dc : DoCalculus ι V) (hG : Acyclic G)

include dc hG in
theorem markov {Y Z K : Finset ι} (hyz : Disjoint Y Z)
    (hyk : Disjoint Y K) (hzk : Disjoint Z K) (hs : DSep G Y Z K)
    (z : ∀ i, V i) :
    cond M.joint Y (Z ∪ K) z = cond M.joint Y K z := by
  simpa only [Model.doJoint_empty] using
    dc.rule1 G hG M ∅ Y Z K z z (fun _ _ => rfl) (by simp) (by simp)
      (by simp) hyz hyk hzk (by simpa only [bar_empty, empty_union] using hs)

/- The weight of S can be conditioned on L as well as K, or the
outcome can ignore S. Both allow us to sum out S. -/
include dc hG in
theorem collapse {S Y K L : Finset ι} (hsk : Disjoint S K)
    (hsl : Disjoint S L) (hkl : Disjoint K L) (hsy : Disjoint S Y)
    (hy : Disjoint Y (K ∪ L))
    (hs : DSep G L S K ∨ DSep G Y S (K ∪ L)) (x : ∀ i, V i) :
    ∑ z ∈ off S x, cond M.joint S K z * cond M.joint Y (S ∪ (K ∪ L)) z =
      cond M.joint Y (K ∪ L) x := by
  have hw := disjoint_union_right.mpr ⟨hsk, hsl⟩
  rcases hs with hs | hs
  · have e (z : ∀ i, V i) : cond M.joint S (K ∪ L) z = cond M.joint S K z := by
      rw [union_comm]
      exact markov M dc hG hsl hsk hkl.symm hs.symm z
    simpa only [e] using total_set M.joint hsy hw x (fun z _ => joint_pos M _ z)
  · calc
      _ = ∑ z ∈ off S x, cond M.joint S K z * cond M.joint Y (K ∪ L) x := by
        refine sum_congr rfl fun z hz => ?_
        rw [markov M dc hG hsy.symm hy hw hs z,
          cond_congr M.joint Y (K ∪ L) (agree_off hz (disjoint_union_right.mpr ⟨hsy, hw⟩))]
      _ = _ := by rw [← Finset.sum_mul, normalized M hsk, one_mul]

/-- The two weighted roles, with conditioning sets U and W respectively.
The given formula takes U to be the treatment and W to be empty. -/
noncomputable def average (Y A U B W : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A U z *
    (cond M.joint B W z * cond M.joint Y ((A ∪ U) ∪ (B ∪ W)) z)

theorem average_swap (Y A U B W : Finset ι) (x : ∀ i, V i) :
    average M Y A U B W x = average M Y B W A U x := by
  unfold average
  rw [union_comm A B, union_comm (A ∪ U) (B ∪ W)]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/- Splitting S from the first role factors its weight by the chain rule.
After summing over S the two remaining weights are unchanged. -/
include dc hG in
theorem drop_part {S Y A U B W : Finset ι}
    (hsk : Disjoint S (A ∪ U)) (hsl : Disjoint S (B ∪ W))
    (hkl : Disjoint (A ∪ U) (B ∪ W)) (hsy : Disjoint S Y)
    (hy : Disjoint Y ((A ∪ U) ∪ (B ∪ W)))
    (hs : DSep G (B ∪ W) S (A ∪ U) ∨ DSep G Y S ((A ∪ U) ∪ (B ∪ W)))
    (x : ∀ i, V i) :
    average M Y (S ∪ A) U B W x = average M Y A U B W x := by
  have hsr : Disjoint S (A ∪ B) :=
    disjoint_union_right.mpr ⟨(disjoint_union_right.mp hsk).1, (disjoint_union_right.mp hsl).1⟩
  unfold average
  rw [union_assoc S A B, split_sum hsr]
  refine sum_congr rfl fun z _ => ?_
  rw [← collapse M dc hG hsk hsl hkl hsy hy hs z, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [chain M.joint S A U w (joint_pos M _ _),
    cond_congr M.joint A U (agree_off hw hsk),
    cond_congr M.joint B W (agree_off hw hsl),
    union_assoc S A U, union_assoc S (A ∪ U)]
  ac_rfl

theorem average_empty (Y U B W : Finset ι) (x : ∀ i, V i) :
    average M Y ∅ U B W x =
      ∑ z ∈ off B x, cond M.joint B W z * cond M.joint Y (U ∪ (B ∪ W)) z := by
  have e (z : ∀ i, V i) : cond M.joint ∅ U z = 1 := by
    rw [cond, empty_union, div_self (joint_pos M _ _).ne']
  simp only [average, empty_union, e, one_mul]

include dc hG in
theorem observe {t y : ι} {B : Finset ι} (hyt : Disjoint ({y} : Finset ι) {t})
    (hyb : Disjoint {y} B) (htb : Disjoint {t} B)
    (hs : DSep (under G {t}) {t} {y} B) (z : ∀ i, V i) :
    cond M.joint {y} ({t} ∪ B) z = cond (M.doJoint {t} z) {y} B z := by
  simpa only [Model.doJoint_empty, empty_union] using
    dc.rule2 G hG M ∅ {y} {t} B z z (fun _ _ => rfl) (by simp) (by simp)
      (by simp) hyt hyb htb (by simpa only [bar_empty, empty_union] using hs.symm)

include dc hG in
theorem adjust {t y : ι} {B : Finset ι} (hyt : Disjoint ({y} : Finset ι) {t})
    (hyb : Disjoint {y} B) (htb : Disjoint {t} B) (hn : t ∉ ancestors G B)
    (hs : DSep (under G {t}) {t} {y} B) (x : ∀ i, V i) :
    ∑ z ∈ off B x, cond M.joint B ∅ z * cond M.joint {y} ({t} ∪ B) z =
      M.effect t y x := by
  have hb (z : ∀ i, V i) :
      cond (M.doJoint {t} z) B ∅ z = cond M.joint B ∅ z := by
    simpa only [empty_union, Model.doJoint_empty] using
      dc.rule3 G hG M ∅ B {t} ∅ z z (fun _ _ => rfl) (by simp) (by simp)
        (by simp) htb.symm (by simp) (by simp) (by
          simpa only [bar_empty, ancestors_empty, sdiff_empty, empty_union] using
            barDsep_of_not_ancestor G hn)
  have fixed (z : ∀ i, V i) (hz : z ∈ off B x) :
      M.doJoint {t} z = M.doJoint {t} x :=
    M.doJoint_congr {t} (agree_off hz htb.symm)
  have hp : ∀ z ∈ off B x, 0 < marg (M.doJoint {t} x) (B ∪ ∅) z := by
    intro z hz
    rw [← fixed z hz]
    exact M.marg_doJoint_pos _ _ _
  rw [M.effect_eq_cond hG, ← total_set _ hyb.symm (by simp) x hp]
  refine sum_congr rfl fun z hz => ?_
  rw [union_empty, ← fixed z hz, hb, observe M dc hG hyt hyb htb hs]

end

section

variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem eval_average (R : Fin 4 → Finset (Fin n)) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = average M (R 1) (R 2) (R 0) (R 3) ∅ x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, biUnion_empty,
    average, off, union_empty, union_comm (R 2) (R 0), union_assoc]

include dc hG in
theorem base_case (hR : Binding (k := 2) R t y) (hc : C.HoldsSets G R)
    (x : ∀ i, V i) : (F.bindSets R).eval M.joint x = M.effect t y x := by
  rw [eval_average, hR.treatment, hR.outcome]
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
    hR.treatment, hR.outcome, mem_singleton, exists_eq_left] at hc
  let A := R 2
  let B := R 3
  have hyt : Disjoint ({y} : Finset (Fin n)) {t} := by
    simpa only [hR.treatment, hR.outcome] using hR.disjoint 1 0 (by decide)
  have hya : Disjoint {y} A := by
    simpa only [hR.outcome] using hR.disjoint 1 2 (by decide)
  have hyb : Disjoint {y} B := by
    simpa only [hR.outcome] using hR.disjoint 1 3 (by decide)
  have hta : Disjoint {t} A := by
    simpa only [hR.treatment] using hR.disjoint 0 2 (by decide)
  have htb : Disjoint {t} B := by
    simpa only [hR.treatment] using hR.disjoint 0 3 (by decide)
  have hab : Disjoint A B := hR.disjoint 2 3 (by decide)
  rcases hc with ⟨h1, h2⟩ | hc
  · -- Summing out B leaves the ordinary law of total probability over A.
    have hd := drop_part M dc hG (S := B) (Y := {y}) (A := ∅) (U := ∅)
      (B := A) (W := {t}) (by simp) (disjoint_union_right.mpr ⟨hab.symm, htb.symm⟩)
      (by simp) hyb.symm (by simpa only [empty_union] using disjoint_union_right.mpr ⟨hya, hyt⟩)
      (Or.inr (by simpa only [empty_union] using h2)) x
    rw [union_empty] at hd
    rw [average_swap, hd, average_empty, empty_union,
      total_set M.joint hya.symm hta.symm x (fun z _ => joint_pos M _ z),
      M.effect_eq_cond hG]
    simpa only [union_empty] using observe M dc hG hyt (by simp) (by simp) h1 x
  · -- In either remaining branch A can be summed out before adjusting for B.
    have common : t ∉ ancestors G B ∧ DSep (under G {t}) {t} {y} B ∧
        (DSep G B A {t} ∨ DSep G {y} A ({t} ∪ B)) := by
      rcases hc with ⟨hn, hs, ha⟩ | ⟨hn, hs, ha⟩
      · exact ⟨hn, hs, Or.inl ha.symm⟩
      · exact ⟨hn, hs, Or.inr (by rw [union_comm]; exact ha)⟩
    obtain ⟨hn, hs, ha⟩ := common
    have hd := drop_part M dc hG (S := A) (Y := {y}) (A := ∅) (U := {t})
      (B := B) (W := ∅) (by simpa only [empty_union] using hta.symm)
      (by simpa only [union_empty] using hab)
      (by simpa only [empty_union, union_empty] using htb) hya.symm
      (by simpa only [empty_union, union_empty] using disjoint_union_right.mpr ⟨hyt, hyb⟩)
      (by simpa only [empty_union, union_empty] using ha) x
    rw [union_empty] at hd
    rw [hd, average_empty, union_empty]
    exact adjust M dc hG hyt hyb htb hn hs x

theorem treatment_ne : ∀ i : Fin 2, (0 : Fin 4) ≠ i.succ.succ := by decide
theorem outcome_ne : ∀ i : Fin 2, (1 : Fin 4) ≠ i.succ.succ := by decide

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

theorem isolated_disjoint (hR : Binding (k := 2) R t y) {i : Fin 2} {v : Fin n}
    (hv : v ∈ R i.succ.succ) (j : Fin 4) :
    Disjoint {v} (remove R i v j) := by
  by_cases hj : j = i.succ.succ
  · subst j
    rw [remove, Function.update_self]
    exact disjoint_sdiff
  · rw [remove, Function.update_of_ne hj]
    exact disjoint_of_subset_left (singleton_subset_iff.mpr hv) (hR.disjoint _ _ (Ne.symm hj))

include dc hG in
theorem removal (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (hd : (D i).HoldsSets G (isolateRole R i v))
    (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  let P := remove R i v
  have hp : Binding (k := 2) P t y := binding_remove hR i v
  have hs : ∀ j, Disjoint {v} (P j) := isolated_disjoint hR hv
  have orig (j : Fin 4) (hj : j ≠ i.succ.succ) : R j = P j := by
    unfold P remove
    rw [Function.update_of_ne hj]
  have restore : R i.succ.succ = {v} ∪ P i.succ.succ := by
    unfold P remove
    rw [Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  have hab : Disjoint (P 2 ∪ P 0) (P 3) :=
    disjoint_union_left.mpr ⟨hp.disjoint 2 3 (by decide), hp.disjoint 0 3 (by decide)⟩
  have hya : Disjoint (P 1) (P 2 ∪ P 0) :=
    disjoint_union_right.mpr ⟨hp.disjoint 1 2 (by decide), hp.disjoint 1 0 (by decide)⟩
  have hyb := hp.disjoint 1 3 (by decide)
  have hsa : Disjoint {v} (P 2 ∪ P 0) := disjoint_union_right.mpr ⟨hs 2, hs 0⟩
  rw [eval_average, eval_average, orig 1 (outcome_ne i), orig 0 (treatment_ne i)]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · change R 2 = {v} ∪ P 2 at restore
    rw [restore, orig 3 (by decide)]
    simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    change DSep G (P 3) {v} (P 0 ∪ P 2) ∨ DSep G (P 1) {v} (P 0 ∪ (P 2 ∪ P 3)) at hd
    exact drop_part M dc hG hsa (by simpa only [union_empty] using hs 3)
      (by simpa only [union_empty] using hab) (hs 1)
      (by simpa only [union_empty] using disjoint_union_right.mpr ⟨hya, hyb⟩)
      (by simpa only [union_empty, empty_union, union_assoc, union_left_comm, union_comm] using hd) x
  · change R 3 = {v} ∪ P 3 at restore
    rw [restore, orig 2 (by decide)]
    simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    change DSep G (P 0 ∪ P 2) {v} (P 3) ∨ DSep G (P 1) {v} (P 0 ∪ (P 2 ∪ P 3)) at hd
    rw [average_swap, average_swap M _ (P 2) (P 0) (P 3) ∅]
    exact drop_part M dc hG (by simpa only [union_empty] using hs 3) hsa
      (by simpa only [union_empty] using hab.symm) (hs 1)
      (by simpa only [union_empty] using disjoint_union_right.mpr ⟨hyb, hya⟩)
      (by simpa only [union_empty, empty_union, union_assoc, union_left_comm, union_comm] using hd) x

end

theorem sufficient : Formula.SetSufficient F (C.pruned D) := by
  intro dc n G hG R t y hR hc card M x
  change Crit.Pruned C D G R at hc
  induction hc with
  | base R hc => exact base_case M (dc n card) hG hR hc x
  | step R i v hv hd _ ih =>
    rw [removal M (dc n card) hG hR i v hv hd x]
    exact ih (binding_remove hR i v)


end Aux12

namespace Aux13


open IdTheory Finset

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
theorem seed_subset_ancestors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S := by
  unfold ancestors
  generalize Fintype.card ι = m
  induction m with
  | zero => exact Subset.rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans subset_union_left

theorem parentClosure_fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S : Finset ι) :
    addParents G (ancestors G S) = ancestors G S := by
  let f := addParents G
  have step (R : Finset ι) : R ⊆ f R := by
    exact subset_union_left
  -- Every earlier step was strict if the current iterate is still growing.
  have growth (k : ℕ) : f (f^[k] S) ≠ f^[k] S → k ≤ (f^[k] S).card := by
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro h
      have hne : f (f^[k] S) ≠ f^[k] S := fun e => h (congrArg f e)
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨step _, hne.symm⟩)
      exact Nat.lt_of_le_of_lt (ih hne) hlt
  by_contra h
  change f (f^[Fintype.card ι] S) ≠ f^[Fintype.card ι] S at h
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨step _, h.symm⟩)
  exact (not_lt_of_ge (card_le_univ _)) (lt_of_le_of_lt (growth _ h) hlt)

theorem parentClosure_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G H : Graph ι} (hGH : G.Sub H) (S : Finset ι) (k : ℕ) :
    (addParents G)^[k] S ⊆ (addParents H)^[k] S := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro j hj
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hj ⊢
    rcases hj with hj | ⟨i, hi, hp⟩
    · exact Or.inl (ih hj)
    · exact Or.inr ⟨i, ih hi, hGH i hp⟩

theorem ancestors_union_shape13 {ι : Type*} [Fintype ι] [DecidableEq ι]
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

/-- Conditioning on a root preserves separation. In the enlarged ancestral
graph the only possible new vertex is the root itself. It is blocked, and
has no parents to connect by moralization. -/
theorem condition_root {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {t : ι} {X Y K : Finset ι}
    (hr : G t = ∅) (hd : DSep G X Y K) : DSep G X Y ({t} ∪ K) := by
  have hroot : ancestors G {t} = {t} := by
    unfold ancestors
    exact Function.iterate_fixed (by simp [addParents, hr]) _
  let L := {t} ∪ K
  have go (U W : Finset ι) (h : DSepDir G U W K) : DSepDir G U W L := by
    let D := ancestors G (U ∪ W ∪ L)
    let E := ancestors G (U ∪ W ∪ K)
    have hDE : D = E ∪ {t} := by
      unfold D L E
      rw [union_comm {t} K, ← union_assoc, ancestors_union_shape13, hroot]
    have old {i : ι} (hi : i ∈ D) (hni : i ∉ L) : i ∈ E := by
      rw [hDE] at hi
      exact (mem_union.mp hi).resolve_right (fun e => hni (mem_union_left _ e))
    have edge {i j : ι} (hi : i ∉ L) (hj : j ∉ L) (he : moralAdj G D i j) :
        moralAdj G E i j := by
      refine ⟨old he.1 hi, old he.2.1 hj, ?_⟩
      rcases he.2.2 with hij | hji | ⟨c, hc, hic, hjc⟩
      · exact Or.inl hij
      · exact Or.inr (Or.inl hji)
      · rw [hDE, mem_union, mem_singleton] at hc
        rcases hc with hc | rfl
        · exact Or.inr (Or.inr ⟨c, hc, hic, hjc⟩)
        · simp [hr] at hic
    have avoid {j : ι} (hj : j ∉ L) : j ∉ K := fun e => hj (mem_union_right _ e)
    have reach (m : ℕ) : ∀ j ∈ (addNeighbours G D L)^[m] (U \ L),
        j ∉ L ∧ j ∈ (addNeighbours G E K)^[m] (U \ K) := by
      induction m with
      | zero =>
        intro j hj
        obtain ⟨hu, hl⟩ := mem_sdiff.mp hj
        exact ⟨hl, mem_sdiff.mpr ⟨hu, avoid hl⟩⟩
      | succ m ih =>
        intro j hj
        rw [Function.iterate_succ_apply', addNeighbours, mem_union, mem_filter] at hj
        rw [Function.iterate_succ_apply']
        rcases hj with hj | ⟨_, hl, i, hi, hij⟩
        · exact ⟨(ih j hj).1, mem_union_left _ (ih j hj).2⟩
        · exact ⟨hl, mem_union_right _ (mem_filter.mpr
            ⟨mem_univ _, avoid hl, i, (ih i hi).2, edge (ih i hi).1 hl hij⟩)⟩
    apply disjoint_left.mpr
    intro j h1 h2
    obtain ⟨hw, hl⟩ := mem_sdiff.mp h2
    exact disjoint_left.mp h (reach _ j h1).2 (mem_sdiff.mpr ⟨hw, avoid hl⟩)
  exact ⟨go X Y hd.1, go Y X hd.2⟩

/-- After cutting the incoming edges of a nonancestor, it is isolated in the
ancestral moral graph used for this separation. -/
theorem separated_after_cut {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {t : ι} {X W : Finset ι}
    (h : t ∉ ancestors G (X ∪ W)) :
    DSep (bar G {t}) X {t} W := by
  let H := bar G {t}
  let A := ancestors H (X ∪ W ∪ {t})
  have hsub : H.Sub G := by
    intro i
    by_cases hi : i = t <;> simp [H, bar, hi]
  have htH : H t = ∅ := by simp [H, bar]
  have htXW : t ∉ X ∪ W := fun ht => h (seed_subset_ancestors G _ ht)
  have htX : t ∉ X := fun hx => htXW (mem_union_left _ hx)
  have htW : t ∉ W := fun hw => htXW (mem_union_right _ hw)
  have hroot : ancestors H {t} = {t} := by
    unfold ancestors
    exact Function.iterate_fixed (by simp [addParents, htH]) _
  have hA : A = ancestors H (X ∪ W) ∪ {t} := by
    simp only [A, ancestors_union_shape13 H (X ∪ W) {t}, hroot]
  have hnoParent {i : ι} (hi : i ∈ A) : t ∉ H i := by
    rw [hA, mem_union, mem_singleton] at hi
    rcases hi with hi | rfl
    · intro hp
      apply h
      have hi' : i ∈ ancestors G (X ∪ W) := parentClosure_mono hsub _ _ hi
      rw [← parentClosure_fixed G (X ∪ W)]
      apply mem_union_right
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨i, hi', hsub i hp⟩
    · simp [htH]
  have hleft (i : ι) : ¬ moralAdj H A i t := by
    rintro ⟨hi, _, hp | hp | ⟨c, hc, _, hp⟩⟩
    · exact hnoParent hi hp
    · simp [htH] at hp
    · exact hnoParent hc hp
  have hright (i : ι) : ¬ moralAdj H A t i := by
    rintro ⟨_, hi, hp | hp | ⟨c, hc, hp, _⟩⟩
    · simp [htH] at hp
    · exact hnoParent hi hp
    · exact hnoParent hc hp
  have htDiff : ({t} : Finset ι) \ W = {t} := sdiff_eq_left.mpr (by simp [htW])
  have hfwd (k : ℕ) : t ∉ (addNeighbours H A W)^[k] (X \ W) := by
    induction k with
    | zero => exact fun ht => htX (mem_sdiff.mp ht).1
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and]
      rintro (hm | ⟨_, i, _, hadj⟩)
      · exact ih hm
      · exact hleft i hadj
  have hrev : addNeighbours H A W {t} = {t} := by
    ext j
    simp only [addNeighbours, mem_union, mem_filter, mem_univ, mem_singleton,
      exists_eq_left, hright, and_false, or_false]
  constructor
  · unfold DSepDir
    rw [show X ∪ {t} ∪ W = X ∪ W ∪ {t} by ac_rfl, htDiff]
    exact disjoint_singleton_right.mpr (hfwd _)
  · unfold DSepDir
    rw [show {t} ∪ X ∪ W = X ∪ W ∪ {t} by ac_rfl, htDiff]
    change Disjoint ((addNeighbours H A W)^[Fintype.card ι] {t}) (X \ W)
    rw [Function.iterate_fixed hrev]
    exact disjoint_singleton_left.mpr (fun hm => htX (mem_sdiff.mp hm).1)

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Split off the inner sum over S, including when S is empty. -/
theorem split_sum {S R : Finset ι} (h : Disjoint S R)
    (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off (S ∪ R) x, f z = ∑ z ∈ off R x, ∑ w ∈ off S z, f w := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hiR, hSR⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_off_insert (by simp [hi, hiR]), ih hSR]
    exact sum_congr rfl fun z _ => (sum_off_insert hi z f).symm

theorem sum_marg_set (f : (∀ i, V i) → ℝ) {S K : Finset ι}
    (h : Disjoint S K) (x : ∀ i, V i) :
    ∑ z ∈ off S x, marg f (S ∪ K) z = marg f K x := by
  induction S using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hiK, hSK⟩ := disjoint_insert_left.mp h
    have hn : i ∉ S ∪ K := by simp [hi, hiK]
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert f hn, ih hSK]

theorem agree_off {S K : Finset ι} {x z : ∀ i, V i}
    (hz : z ∈ off S x) (h : Disjoint S K) :
    ∀ i ∈ K, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (fun hs => disjoint_left.mp h hs hi)

theorem chain (f : (∀ i, V i) → ℝ) (S A U : Finset ι)
    (z : ∀ i, V i) (hp : 0 < marg f (A ∪ U) z) :
    cond f (S ∪ A) U z = cond f A U z * cond f S (A ∪ U) z := by
  unfold cond
  rw [union_assoc, div_mul_div_comm, mul_comm (marg f U z),
    mul_div_mul_left _ _ hp.ne']

theorem total_set (f : (∀ i, V i) → ℝ) {S Y K : Finset ι}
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

theorem joint_pos (K : Finset ι) (x : ∀ i, V i) :
    0 < marg M.joint K x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos _ _ _

theorem normalized {S K : Finset ι} (h : Disjoint S K) (x : ∀ i, V i) :
    ∑ z ∈ off S x, cond M.joint S K z = 1 := by
  calc
    _ = ∑ z ∈ off S x, marg M.joint (S ∪ K) z / marg M.joint K x := by
      refine sum_congr rfl fun z hz => ?_
      unfold cond
      rw [marg_congr M.joint K (agree_off hz h)]
    _ = _ := by
      rw [← Finset.sum_div, sum_marg_set _ h, div_self (joint_pos M K x).ne']

variable (dc : DoCalculus ι V) (hG : Acyclic G)

include dc hG in
theorem markov {Y Z K : Finset ι} (hyz : Disjoint Y Z)
    (hyk : Disjoint Y K) (hzk : Disjoint Z K) (hs : DSep G Y Z K)
    (z : ∀ i, V i) :
    cond M.joint Y (Z ∪ K) z = cond M.joint Y K z := by
  simpa only [Model.doJoint_empty] using
    dc.rule1 G hG M ∅ Y Z K z z (fun _ _ => rfl) (by simp) (by simp)
      (by simp) hyz hyk hzk (by simpa only [bar_empty, empty_union] using hs)

/- The weight of S can be conditioned on L as well as K, or the
outcome can ignore S. Both allow us to sum out S. -/
include dc hG in
theorem collapse {S Y K L : Finset ι} (hsk : Disjoint S K)
    (hsl : Disjoint S L) (hkl : Disjoint K L) (hsy : Disjoint S Y)
    (hy : Disjoint Y (K ∪ L))
    (hs : DSep G L S K ∨ DSep G Y S (K ∪ L)) (x : ∀ i, V i) :
    ∑ z ∈ off S x, cond M.joint S K z * cond M.joint Y (S ∪ (K ∪ L)) z =
      cond M.joint Y (K ∪ L) x := by
  have hw := disjoint_union_right.mpr ⟨hsk, hsl⟩
  rcases hs with hs | hs
  · have e (z : ∀ i, V i) : cond M.joint S (K ∪ L) z = cond M.joint S K z := by
      rw [union_comm]
      exact markov M dc hG hsl hsk hkl.symm hs.symm z
    simpa only [e] using total_set M.joint hsy hw x (fun z _ => joint_pos M _ z)
  · calc
      _ = ∑ z ∈ off S x, cond M.joint S K z * cond M.joint Y (K ∪ L) x := by
        refine sum_congr rfl fun z hz => ?_
        rw [markov M dc hG hsy.symm hy hw hs z,
          cond_congr M.joint Y (K ∪ L) (agree_off hz (disjoint_union_right.mpr ⟨hsy, hw⟩))]
      _ = _ := by rw [← Finset.sum_mul, normalized M hsk, one_mul]

/-- T is the set of treatment variables in the outcome conditional.
It is empty after the step to the simpler formula. -/
noncomputable def average (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A ∅ z *
    (cond M.joint B ∅ z * cond M.joint Y (T ∪ (A ∪ B)) z)

theorem average_swap (T Y A B : Finset ι) (x : ∀ i, V i) :
    average M T Y A B x = average M T Y B A x := by
  unfold average
  rw [union_comm A B]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem average_empty (T Y B : Finset ι) (x : ∀ i, V i) :
    average M T Y ∅ B x =
      ∑ z ∈ off B x, cond M.joint B ∅ z * cond M.joint Y (T ∪ B) z := by
  have e (z : ∀ i, V i) : cond M.joint ∅ ∅ z = 1 := by
    rw [cond, empty_union, div_self (joint_pos M _ _).ne']
  simp only [average, empty_union, e, one_mul]

/- Split S off from the first role, factor its weight by the chain rule
and sum it out under either of the two removal conditions. -/
include dc hG in
theorem drop_part {S T Y A B : Finset ι}
    (hsa : Disjoint S A) (hsl : Disjoint S (T ∪ B))
    (hal : Disjoint A (T ∪ B)) (hsy : Disjoint S Y)
    (hy : Disjoint Y (T ∪ (A ∪ B)))
    (hs : DSep G (T ∪ B) S A ∨ DSep G Y S (T ∪ (A ∪ B)))
    (x : ∀ i, V i) :
    average M T Y (S ∪ A) B x = average M T Y A B x := by
  have hsb := (disjoint_union_right.mp hsl).2
  have hsr := disjoint_union_right.mpr ⟨hsa, hsb⟩
  rw [union_left_comm T A B] at hy hs
  unfold average
  rw [union_assoc S A B, split_sum hsr]
  refine sum_congr rfl fun z _ => ?_
  rw [union_left_comm T A B, ← collapse M dc hG hsa hsl hal hsy hy hs z,
    Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [chain M.joint S A ∅ w (joint_pos M _ _),
    cond_congr M.joint A ∅ (agree_off hw (by simpa only [union_empty] using hsa)),
    cond_congr M.joint B ∅ (agree_off hw (by simpa only [union_empty] using hsb)),
    union_empty, union_left_comm T S, union_left_comm T A B]
  ac_rfl

/- Rule 3 for the marginal of any set of non-descendants. -/
include dc hG in
theorem unchanged {t : ι} {B : Finset ι} (htb : Disjoint {t} B)
    (hn : t ∉ ancestors G B) (z : ∀ i, V i) :
    cond (M.doJoint {t} z) B ∅ z = cond M.joint B ∅ z := by
  have sep : DSep (bar G {t}) B {t} ∅ :=
    separated_after_cut (by simpa only [union_empty] using hn)
  simpa only [empty_union, Model.doJoint_empty] using
    dc.rule3 G hG M ∅ B {t} ∅ z z (fun _ _ => rfl) (by simp) (by simp)
      (by simp) htb.symm (by simp) (by simp) (by
        simpa only [bar_empty, ancestors_empty, sdiff_empty, empty_union] using sep)

include dc hG in
theorem observe {t y : ι} {B : Finset ι} (hyt : Disjoint ({y} : Finset ι) {t})
    (hyb : Disjoint {y} B) (htb : Disjoint {t} B)
    (hs : DSep (under G {t}) {y} {t} B) (z : ∀ i, V i) :
    cond M.joint {y} ({t} ∪ B) z = cond (M.doJoint {t} z) {y} B z := by
  simpa only [Model.doJoint_empty, empty_union] using
    dc.rule2 G hG M ∅ {y} {t} B z z (fun _ _ => rfl) (by simp) (by simp)
      (by simp) hyt hyb htb (by simpa only [bar_empty, empty_union] using hs)

/- In the second step the two weights are still observational. Only the
outcome conditional uses the interventional law. -/
noncomputable def doAverage (t : ι) (Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A ∅ z *
    (cond M.joint B ∅ z * cond (M.doJoint {t} z) Y (A ∪ B) z)

theorem doAverage_swap (t : ι) (Y A B : Finset ι) (x : ∀ i, V i) :
    doAverage M t Y A B x = doAverage M t Y B A x := by
  unfold doAverage
  rw [union_comm A B]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

include dc hG in
theorem do_markov {t : ι} {Y Z K : Finset ι}
    (hty : Disjoint {t} Y) (htz : Disjoint {t} Z) (htk : Disjoint {t} K)
    (hyz : Disjoint Y Z) (hyk : Disjoint Y K) (hzk : Disjoint Z K)
    (hs : DSep (bar G {t}) Y Z K) (z : ∀ i, V i) :
    cond (M.doJoint {t} z) Y (Z ∪ K) z = cond (M.doJoint {t} z) Y K z :=
  dc.rule1 G hG M {t} Y Z K z z (fun _ _ => rfl) hty htz htk hyz hyk hzk
    (condition_root (by simp [bar]) hs)

/- If S and A are both non-descendants, Rule 3 also applies to the
conditional weight of S given A. -/
include dc hG in
theorem unchanged_given {t : ι} {S A : Finset ι}
    (hts : Disjoint {t} S) (hta : Disjoint {t} A) (hsa : Disjoint S A)
    (ha : t ∉ ancestors G A) (hs : t ∉ ancestors G S) (z : ∀ i, V i) :
    cond (M.doJoint {t} z) S A z = cond M.joint S A z := by
  have sep : DSep (bar G {t}) S {t} A := by
    apply separated_after_cut
    rw [ancestors_union_shape13, mem_union]
    exact not_or.mpr ⟨hs, ha⟩
  have cut : ({t} : Finset ι) \ ancestors G A = {t} :=
    sdiff_eq_left.mpr (disjoint_singleton_left.mpr ha)
  simpa only [empty_union, Model.doJoint_empty] using
    dc.rule3 G hG M ∅ S {t} A z z (fun _ _ => rfl) (by simp) (by simp)
      (by simp) hts.symm hsa hta (by simpa only [bar_empty, cut, empty_union] using sep)

/- For the first removal rule, the weight is exactly the interventional
conditional needed for total probability. For the other rule, the outcome
ignores S and the observational weight sums to one. -/
include dc hG in
theorem do_collapse {t : ι} {S Y A B : Finset ι}
    (hts : Disjoint {t} S) (hty : Disjoint {t} Y)
    (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hsa : Disjoint S A) (hsb : Disjoint S B) (hab : Disjoint A B)
    (hsy : Disjoint S Y) (hy : Disjoint Y (A ∪ B))
    (hd : (DSep (bar G {t}) S B A ∧ t ∉ ancestors G A ∧ t ∉ ancestors G S) ∨
      DSep (bar G {t}) S Y (A ∪ B)) (x : ∀ i, V i) :
    ∑ z ∈ off S x, cond M.joint S A z * cond (M.doJoint {t} z) Y (S ∪ (A ∪ B)) z =
      cond (M.doJoint {t} x) Y (A ∪ B) x := by
  have hw := disjoint_union_right.mpr ⟨hsa, hsb⟩
  have fixed (z : ∀ i, V i) (hz : z ∈ off S x) :
      M.doJoint {t} z = M.doJoint {t} x :=
    M.doJoint_congr {t} (agree_off hz hts.symm)
  rcases hd with ⟨hsep, ha, hs⟩ | hsep
  · have weight (z : ∀ i, V i) :
        cond (M.doJoint {t} z) S (A ∪ B) z = cond M.joint S A z := by
      rw [union_comm, do_markov M dc hG hts htb hta hsb hsa hab.symm hsep,
        unchanged_given M dc hG hts hta hsa ha hs]
    have hp : ∀ z ∈ off S x, 0 < marg (M.doJoint {t} x) (S ∪ (A ∪ B)) z := by
      intro z hz
      rw [← fixed z hz]
      exact M.marg_doJoint_pos _ _ _
    rw [← total_set _ hsy hw x hp]
    exact sum_congr rfl fun z hz => by rw [← weight, fixed z hz]
  · have ht := disjoint_union_right.mpr ⟨hta, htb⟩
    have e (z : ∀ i, V i) (hz : z ∈ off S x) :
        cond (M.doJoint {t} z) Y (S ∪ (A ∪ B)) z = cond (M.doJoint {t} x) Y (A ∪ B) x := by
      rw [do_markov M dc hG hty hts ht hsy.symm hy hw hsep.symm, fixed z hz]
      exact cond_congr _ _ _ (agree_off hz (disjoint_union_right.mpr ⟨hsy, hw⟩))
    rw [← one_mul (cond (M.doJoint {t} x) Y (A ∪ B) x), ← normalized M hsa x,
      Finset.sum_mul]
    exact sum_congr rfl fun z hz => by rw [e z hz]

include dc hG in
theorem do_drop_part {t : ι} {S Y A B : Finset ι}
    (hts : Disjoint {t} S) (hty : Disjoint {t} Y)
    (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hsa : Disjoint S A) (hsb : Disjoint S B) (hab : Disjoint A B)
    (hsy : Disjoint S Y) (hy : Disjoint Y (A ∪ B))
    (hd : (DSep (bar G {t}) S B A ∧ t ∉ ancestors G A ∧ t ∉ ancestors G S) ∨
      DSep (bar G {t}) S Y (A ∪ B)) (x : ∀ i, V i) :
    doAverage M t Y (S ∪ A) B x = doAverage M t Y A B x := by
  unfold doAverage
  rw [union_assoc S A B, split_sum (disjoint_union_right.mpr ⟨hsa, hsb⟩)]
  refine sum_congr rfl fun z _ => ?_
  rw [← do_collapse M dc hG hts hty hta htb hsa hsb hab hsy hy hd z,
    Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [chain M.joint S A ∅ w (joint_pos M _ _),
    cond_congr M.joint A ∅ (agree_off hw (by simpa only [union_empty] using hsa)),
    cond_congr M.joint B ∅ (agree_off hw (by simpa only [union_empty] using hsb)),
    union_empty]
  ac_rfl

include dc hG in
theorem adjust {t y : ι} {B : Finset ι} (hyt : Disjoint ({y} : Finset ι) {t})
    (hyb : Disjoint {y} B) (htb : Disjoint {t} B) (hn : t ∉ ancestors G B)
    (hs : DSep (under G {t}) {y} {t} B) (x : ∀ i, V i) :
    ∑ z ∈ off B x, cond M.joint B ∅ z * cond M.joint {y} ({t} ∪ B) z =
      M.effect t y x := by
  have fixed (z : ∀ i, V i) (hz : z ∈ off B x) :
      M.doJoint {t} z = M.doJoint {t} x :=
    M.doJoint_congr {t} (agree_off hz htb.symm)
  have hp : ∀ z ∈ off B x, 0 < marg (M.doJoint {t} x) (B ∪ ∅) z := by
    intro z hz
    rw [← fixed z hz]
    exact M.marg_doJoint_pos _ _ _
  rw [M.effect_eq_cond hG, ← total_set _ hyb.symm (by simp) x hp]
  refine sum_congr rfl fun z hz => ?_
  rw [union_empty, ← fixed z hz, unchanged M dc hG htb hn, observe M dc hG hyt hyb htb hs]

/- If the outcome ignores the first role, adjust for the second. -/
include dc hG in
theorem adjust_one {t y : ι} {A B : Finset ι}
    (hyt : Disjoint ({y} : Finset ι) {t})
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B)
    (hta : Disjoint {t} A) (htb : Disjoint {t} B) (hab : Disjoint A B)
    (hi : DSep G {y} A ({t} ∪ B)) (hn : t ∉ ancestors G B)
    (he : DSep (under G {t}) {y} {t} B) (x : ∀ i, V i) :
    average M {t} {y} A B x = M.effect t y x := by
  have hd := drop_part M dc hG (S := A) (T := {t}) (Y := {y}) (A := ∅) (B := B)
    (by simp) (disjoint_union_right.mpr ⟨hta.symm, hab⟩) (by simp) hya.symm
    (by simpa only [empty_union] using disjoint_union_right.mpr ⟨hyt, hyb⟩)
    (Or.inr (by simpa only [empty_union] using hi)) x
  rw [union_empty] at hd
  rw [hd, average_empty]
  exact adjust M dc hG hyt hyb htb hn he x

/- When both roles are ignored, their weights separately sum to one. -/
include dc hG in
theorem ignore_both {T Y A B : Finset ι}
    (hyt : Disjoint Y T) (hys : Disjoint Y (A ∪ B))
    (hts : Disjoint T (A ∪ B)) (hab : Disjoint A B)
    (hi : DSep G Y (A ∪ B) T) (x : ∀ i, V i) :
    average M T Y A B x = cond M.joint Y T x := by
  have he (z : ∀ i, V i) (hz : z ∈ off (A ∪ B) x) :
      cond M.joint Y (T ∪ (A ∪ B)) z = cond M.joint Y T x := by
    rw [union_comm, markov M dc hG hys hyt hts.symm hi z]
    exact cond_congr _ _ _ (agree_off hz (disjoint_union_right.mpr ⟨hys.symm, hts.symm⟩))
  unfold average
  calc
    _ = ∑ z ∈ off (A ∪ B) x, cond M.joint A ∅ z *
          (cond M.joint B ∅ z * cond M.joint Y T x) := by
        exact sum_congr rfl fun z hz => by rw [he z hz]
    _ = ∑ z ∈ off B x, cond M.joint B ∅ z * cond M.joint Y T x := by
        rw [split_sum hab]
        refine sum_congr rfl fun z _ => ?_
        have hb (w : ∀ i, V i) (hw : w ∈ off A z) :
            cond M.joint B ∅ w = cond M.joint B ∅ z :=
          cond_congr _ _ _ (agree_off hw (by simpa only [union_empty] using hab))
        rw [← one_mul (cond M.joint B ∅ z * _), ← normalized M (S := A) (K := ∅) (by simp) z,
          Finset.sum_mul]
        exact sum_congr rfl fun w hw => by rw [hb w hw]
    _ = _ := by rw [← Finset.sum_mul, normalized M (by simp), one_mul]

end

section

variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem eval_average (R : Fin 4 → Finset (Fin n)) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = average M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, biUnion_empty,
    average, off]

include dc hG in
theorem base_case (hR : Binding (k := 2) R t y) (hc : C.HoldsSets G R)
    (x : ∀ i, V i) : (F.bindSets R).eval M.joint x = M.effect t y x := by
  rw [eval_average, hR.treatment, hR.outcome]
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
    hR.treatment, hR.outcome, mem_singleton, exists_eq_left] at hc
  let A := R 2
  let B := R 3
  have hyt : Disjoint ({y} : Finset (Fin n)) {t} := by
    simpa only [hR.treatment, hR.outcome] using hR.disjoint 1 0 (by decide)
  have hya : Disjoint {y} A := by
    simpa only [hR.outcome] using hR.disjoint 1 2 (by decide)
  have hyb : Disjoint {y} B := by
    simpa only [hR.outcome] using hR.disjoint 1 3 (by decide)
  have hta : Disjoint {t} A := by
    simpa only [hR.treatment] using hR.disjoint 0 2 (by decide)
  have htb : Disjoint {t} B := by
    simpa only [hR.treatment] using hR.disjoint 0 3 (by decide)
  have hab : Disjoint A B := hR.disjoint 2 3 (by decide)
  have hys := disjoint_union_right.mpr ⟨hya, hyb⟩
  have hts := disjoint_union_right.mpr ⟨hta, htb⟩
  rcases hc with ⟨hi, he⟩ | ⟨hi, hn, he⟩ | ⟨hi, hn, he⟩ | ⟨hi, ha, hb, he⟩
  · rw [ignore_both M dc hG hyt hys hts hab hi, M.effect_eq_cond hG]
    simpa only [union_empty] using observe M dc hG hyt (by simp) (by simp) he x
  · rw [average_swap]
    exact adjust_one M dc hG hyt hyb hya htb hta hab.symm hi hn he x
  · exact adjust_one M dc hG hyt hya hyb hta htb hab hi hn he x
  · -- Independence makes the joint adjustment weight equal to the product.
    have hn : t ∉ ancestors G (A ∪ B) := by
      rw [ancestors_union_shape13, mem_union]
      exact not_or.mpr ⟨ha, hb⟩
    unfold average
    refine Eq.trans ?_ (adjust M dc hG hyt hys hts hn he x)
    refine sum_congr rfl fun z _ => ?_
    have hw := markov M dc hG hab (by simp) (by simp) hi z
    rw [union_empty] at hw
    rw [chain M.joint A B ∅ z (joint_pos M _ _), union_empty, hw]
    ac_rfl

theorem treatment_ne : ∀ i : Fin 2, (0 : Fin 4) ≠ i.succ.succ := by decide
theorem outcome_ne : ∀ i : Fin 2, (1 : Fin 4) ≠ i.succ.succ := by decide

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

theorem isolated_disjoint (hR : Binding (k := 2) R t y) {i : Fin 2} {v : Fin n}
    (hv : v ∈ R i.succ.succ) (j : Fin 4) :
    Disjoint {v} (remove R i v j) := by
  by_cases hj : j = i.succ.succ
  · subst j
    rw [remove, Function.update_self]
    exact disjoint_sdiff
  · rw [remove, Function.update_of_ne hj]
    exact disjoint_of_subset_left (singleton_subset_iff.mpr hv) (hR.disjoint _ _ (Ne.symm hj))

/- Removals for both formulas. In the simpler formula the conditioning
set T is empty and the two alternatives occur in reverse order. -/
include dc hG in
theorem removal (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (T : Finset (Fin n))
    (hd : (T = R 0 ∧ (D i).HoldsSets G (isolateRole R i v)) ∨
          (T = ∅ ∧ (D_1 i).HoldsSets G (isolateRole R i v)))
    (x : ∀ j, V j) :
    average M T (R 1) (R 2) (R 3) x =
      average M T (remove R i v 1) (remove R i v 2) (remove R i v 3) x := by
  let P := remove R i v
  have hp : Binding (k := 2) P t y := binding_remove hR i v
  have hs : ∀ j, Disjoint {v} (P j) := isolated_disjoint hR hv
  have orig (j : Fin 4) (hj : j ≠ i.succ.succ) : R j = P j := by
    unfold P remove
    rw [Function.update_of_ne hj]
  have restore : R i.succ.succ = {v} ∪ P i.succ.succ := by
    unfold P remove
    rw [Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  have ht : T ⊆ P 0 := by
    rw [← orig 0 (treatment_ne i)]
    rcases hd with ⟨e, _⟩ | ⟨e, _⟩ <;> simp [e]
  have hst := disjoint_of_subset_right ht (hs 0)
  have hyt := disjoint_of_subset_right ht (hp.disjoint 1 0 (by decide))
  have hat := disjoint_of_subset_right ht (hp.disjoint 2 0 (by decide))
  have hbt := disjoint_of_subset_right ht (hp.disjoint 3 0 (by decide))
  have hya := hp.disjoint 1 2 (by decide)
  have hyb := hp.disjoint 1 3 (by decide)
  have hab := hp.disjoint 2 3 (by decide)
  rw [orig 1 (outcome_ne i)]
  rw [orig 0 (treatment_ne i)] at hd
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · change R 2 = {v} ∪ P 2 at restore
    rw [restore, orig 3 (by decide)]
    refine drop_part M dc hG (hs 2) (disjoint_union_right.mpr ⟨hst, hs 3⟩)
      (disjoint_union_right.mpr ⟨hat, hab⟩) (hs 1)
      (disjoint_union_right.mpr ⟨hyt, disjoint_union_right.mpr ⟨hya, hyb⟩⟩) ?_ x
    simp only [D, D_1, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    rcases hd with ⟨e, h⟩ | ⟨e, h⟩
    · rw [e]
      exact h
    · rw [e, empty_union, empty_union, or_comm]
      exact h
  · change R 3 = {v} ∪ P 3 at restore
    rw [restore, orig 2 (by decide), average_swap,
      average_swap M T (P 1) (P 2) (P 3)]
    refine drop_part M dc hG (hs 3) (disjoint_union_right.mpr ⟨hst, hs 2⟩)
      (disjoint_union_right.mpr ⟨hbt, hab.symm⟩) (hs 1)
      (disjoint_union_right.mpr ⟨hyt, disjoint_union_right.mpr ⟨hyb, hya⟩⟩) ?_ x
    rw [union_comm (P 3) (P 2)]
    simp only [D, D_1, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
    rcases hd with ⟨e, h⟩ | ⟨e, h⟩
    · rw [e]
      exact h
    · rw [e, empty_union, empty_union, or_comm]
      exact h

/- A nonempty set always contains a variable ancestral to itself. -/
theorem empty_of_no_ancestor {S : Finset (Fin n)}
    (h : ¬ ∃ i ∈ S, i ∈ ancestors G S) : S = ∅ := by
  ext i
  simp only [notMem_empty, iff_false]
  exact fun hi => h ⟨i, hi, seed_subset_ancestors G S hi⟩

include dc hG in
theorem simpler (hR : Binding (k := 2) R t y)
    (hc : Crit.Pruned C_1 D_1 G R) (x : ∀ i, V i) :
    average M ∅ (R 1) (R 2) (R 3) x = M.effect t y x := by
  induction hc with
  | base R hc =>
    simp only [C_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_nil,
      biUnion_empty, bar_empty, under_empty, hR.treatment, hR.outcome,
      mem_singleton, exists_eq_left] at hc
    obtain ⟨hn, ha, hb⟩ := hc
    have hty : Disjoint ({t} : Finset (Fin n)) {y} := by
      simpa only [hR.treatment, hR.outcome] using hR.disjoint 0 1 (by decide)
    rw [empty_of_no_ancestor ha, empty_of_no_ancestor hb, hR.outcome,
      average_empty, off_empty, sum_singleton, empty_union, M.effect_eq_cond hG,
      unchanged M dc hG hty hn]
    have hone : cond M.joint ∅ ∅ x = 1 := by
      rw [cond, empty_union, div_self (joint_pos M _ _).ne']
    rw [hone, one_mul]
  | step R i v hv hd _ ih =>
    rw [removal M dc hG hR i v hv ∅ (Or.inr ⟨rfl, hd⟩) x]
    exact ih (binding_remove hR i v)

theorem regroup_id (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  have hs : ∀ i : Fin 4, (![[0], [1], [2], [3]] : Fin 4 → List (Fin 4)) i = [i] :=
    by decide
  funext i
  simp only [regroup, hs, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty]

include dc hG in
theorem via_simpler (hR : Binding (k := 2) R t y)
    (hw : W_1.HoldsSets G R) (hc : Crit.Pruned C_1 D_1 G R) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  have hy := disjoint_union_right.mpr
    ⟨hR.disjoint 1 2 (by decide), hR.disjoint 1 3 (by decide)⟩
  have ht := disjoint_union_right.mpr
    ⟨hR.disjoint 0 2 (by decide), hR.disjoint 0 3 (by decide)⟩
  rw [eval_average, ← simpler M dc hG hR hc x]
  unfold average
  refine sum_congr rfl fun z _ => ?_
  rw [empty_union, markov M dc hG (hR.disjoint 1 0 (by decide)) hy ht hw z]

include dc hG in
theorem do_removal (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (hd : (D_2 i).HoldsSets G (isolateRole R i v))
    (x : ∀ j, V j) :
    doAverage M t (R 1) (R 2) (R 3) x =
      doAverage M t (remove R i v 1) (remove R i v 2) (remove R i v 3) x := by
  let P := remove R i v
  have hp : Binding (k := 2) P t y := binding_remove hR i v
  have hs : ∀ j, Disjoint {v} (P j) := isolated_disjoint hR hv
  have orig (j : Fin 4) (hj : j ≠ i.succ.succ) : R j = P j := by
    unfold P remove
    rw [Function.update_of_ne hj]
  have restore : R i.succ.succ = {v} ∪ P i.succ.succ := by
    unfold P remove
    rw [Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  have ht : isolateRole R i v 0 = {t} := hp.treatment
  have hts : Disjoint ({t} : Finset (Fin n)) {v} := by
    rw [← hp.treatment]
    exact (hs 0).symm
  have htr (j : Fin 4) (hj : 0 ≠ j) : Disjoint {t} (P j) := by
    rw [← hp.treatment]
    exact hp.disjoint 0 j hj
  have hya := hp.disjoint 1 2 (by decide)
  have hyb := hp.disjoint 1 3 (by decide)
  have hab := hp.disjoint 2 3 (by decide)
  rw [orig 1 (outcome_ne i)]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · change R 2 = {v} ∪ P 2 at restore
    rw [restore, orig 3 (by decide)]
    refine do_drop_part M dc hG hts (htr 1 (by decide)) (htr 2 (by decide))
      (htr 3 (by decide)) (hs 2) (hs 3) hab (hs 1)
      (disjoint_union_right.mpr ⟨hya, hyb⟩) ?_ x
    simp only [D_2, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      under_empty, bar_empty, ht, mem_singleton, exists_eq_left] at hd
    exact hd
  · change R 3 = {v} ∪ P 3 at restore
    rw [restore, orig 2 (by decide), doAverage_swap,
      doAverage_swap M t (P 1) (P 2) (P 3)]
    refine do_drop_part M dc hG hts (htr 1 (by decide)) (htr 3 (by decide))
      (htr 2 (by decide)) (hs 3) (hs 2) hab.symm (hs 1)
      (disjoint_union_right.mpr ⟨hyb, hya⟩) ?_ x
    rw [union_comm (P 3) (P 2)]
    simp only [D_2, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
      biUnion_empty, union_empty, under_empty, bar_empty, ht, mem_singleton,
      exists_eq_left] at hd
    exact hd

include dc hG in
theorem do_pruned (hR : Binding (k := 2) R t y)
    (hc : Crit.Pruned C_2 D_2 G R) (x : ∀ i, V i) :
    doAverage M t (R 1) (R 2) (R 3) x = M.effect t y x := by
  induction hc with
  | base R hc =>
    simp only [C_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_nil,
      biUnion_empty, bar_empty, under_empty] at hc
    have hone : cond M.joint ∅ ∅ x = 1 := by
      rw [cond, empty_union, div_self (joint_pos M _ _).ne']
    rw [empty_of_no_ancestor hc.1, empty_of_no_ancestor hc.2, hR.outcome,
      doAverage, empty_union, off_empty, sum_singleton, hone, one_mul, one_mul,
      M.effect_eq_cond hG]
  | step R i v hv hd _ ih =>
    rw [do_removal M dc hG hR i v hv hd x]
    exact ih (binding_remove hR i v)

include dc hG in
theorem via_do (hR : Binding (k := 2) R t y)
    (hw : W_2.HoldsSets G R) (hc : Crit.Pruned C_2 D_2 G R) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    hR.treatment, hR.outcome] at hw
  have hyt : Disjoint ({y} : Finset (Fin n)) {t} := by
    simpa only [hR.treatment, hR.outcome] using hR.disjoint 1 0 (by decide)
  have hy : Disjoint {y} (R 2 ∪ R 3) := by
    rw [← hR.outcome]
    exact disjoint_union_right.mpr ⟨hR.disjoint 1 2 (by decide), hR.disjoint 1 3 (by decide)⟩
  have ht : Disjoint {t} (R 2 ∪ R 3) := by
    rw [← hR.treatment]
    exact disjoint_union_right.mpr ⟨hR.disjoint 0 2 (by decide), hR.disjoint 0 3 (by decide)⟩
  rw [eval_average, ← do_pruned M dc hG hR hc x, hR.treatment, hR.outcome]
  unfold average doAverage
  exact sum_congr rfl fun z _ => by rw [observe M dc hG hyt hy ht hw.symm z]

end

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hR hc card M x
  unfold H at hc
  induction hc with
  | base R hc =>
    rcases hc with hc | ⟨hw, hs⟩ | ⟨hw, hs⟩
    · exact base_case M (dc n card) hG hR hc x
    · unfold Crit.pruned at hs
      rw [regroup_id] at hs
      exact via_simpler M (dc n card) hG hR hw hs x
    · unfold Crit.pruned at hs
      rw [regroup_id] at hs
      exact via_do M (dc n card) hG hR hw hs x
  | step R i v hv hd _ ih =>
    rw [eval_average, removal M (dc n card) hG hR i v hv (R 0) (Or.inl ⟨rfl, hd⟩) x]
    have h := ih (binding_remove hR i v)
    rw [eval_average, (binding_remove hR i v).treatment] at h
    rw [hR.treatment]
    exact h


end Aux13

namespace Aux11


open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) P(y | a, b)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.prob 1 {2, 3}))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {} in G) ∧ ({Y} ⊥ {B} | {A} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {} in G) ∧ ({A} ⊥ {B} | {} in G)) ∨ (({Y} ⊥ {B} | {A} in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T]) ∧ ({Y} ⊥ {T} | {A, B} in G) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (({A} ⊥ {T} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {T} in G[bar T; under A]) ∧ ({Y} ⊥ {T} | {A} in G[bar T,A]) ∧ ¬(A ∈ An(B) in G) ∧ ({Y} ⊥ {A} | {B} in G[under A]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [1] [3] [2]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.dsep ⟨[], [0]⟩ [1] [0] []))) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [1] [0] [3]) (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.dsep ⟨[0], [2]⟩ [1] [2] [0]) (.and (.dsep ⟨[0, 2], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.dsep ⟨[], [2]⟩ [1] [2] [3]))))))))))

/-- When a variable `C` may be removed, from A: (({Y} ⊥ {C} | {A, B} in G) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A} in G))); from B: (({A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2]))), (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3]))]

/-- A step to the effect: (¬(T ∈ An(C) in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({Y} ⊥ {A} | {T, C} in G[bar T; under A]) ∧ ({Y} ⊥ {T} | {A, C} in G[bar A,T]) ∧ (({C} ⊥ {T} | {} in G) ∨ ({Y} ⊥ {C} | {} in G[bar T])) ∧ (((¬(A ∈ An(B) in G) ∧ ¬(A ∈ An(C) in G)) ∧ ({B} ⊥ {C} | {} in G) ∧ ({Y} ⊥ {A} | {B, C} in G[under A])) ∨ ((¬(A ∈ An(T) in G) ∧ ¬(A ∈ An(C) in G)) ∧ ({T} ⊥ {C} | {} in G) ∧ ({T} ⊥ {A, C} | {B} in G) ∧ ({Y} ⊥ {B} | {A, T, C} in G) ∧ ({Y} ⊥ {A} | {T, C} in G[under A])))). -/
def W_1 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 0 4)) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], [2]⟩ [1] [2] [0, 4]) (.and (.dsep ⟨[2, 0], []⟩ [1] [0] [2, 4]) (.and (.or (.dsep ⟨[], []⟩ [4] [0] []) (.dsep ⟨[0], []⟩ [1] [4] [])) (.or (.and (.and (.not (.anc ⟨[], []⟩ 2 3)) (.not (.anc ⟨[], []⟩ 2 4))) (.and (.dsep ⟨[], []⟩ [3] [4] []) (.dsep ⟨[], [2]⟩ [1] [2] [3, 4]))) (.and (.and (.not (.anc ⟨[], []⟩ 2 0)) (.not (.anc ⟨[], []⟩ 2 4))) (.and (.dsep ⟨[], []⟩ [0] [4] []) (.and (.dsep ⟨[], []⟩ [0] [2, 4] [3]) (.and (.dsep ⟨[], []⟩ [1] [3] [2, 0, 4]) (.dsep ⟨[], [2]⟩ [1] [2] [0, 4])))))))))))

/-- Its criterion: true. -/
def C_1 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_1 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to the effect: (¬(T ∈ An(C) in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({T} ⊥ {Y} | {A, C} in G[bar T]) ∧ (({C} ⊥ {T} | {} in G) ∨ ({Y} ⊥ {C} | {} in G[bar T])) ∧ ({T} ⊥ {C} | {} in G) ∧ ({T} ⊥ {A, C} | {B} in G) ∧ ({Y} ⊥ {B} | {A, T, C} in G)). -/
def W_2 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 0 4)) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], []⟩ [0] [1] [2, 4]) (.and (.or (.dsep ⟨[], []⟩ [4] [0] []) (.dsep ⟨[0], []⟩ [1] [4] [])) (.and (.dsep ⟨[], []⟩ [0] [4] []) (.and (.dsep ⟨[], []⟩ [0] [2, 4] [3]) (.dsep ⟨[], []⟩ [1] [3] [2, 0, 4])))))))

/-- Its criterion: true. -/
def C_2 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_2 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.via 0 W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.via 0 W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2)))) D
/-- Iterating an extensive map for the number of vertices reaches a fixed point. -/
theorem closure_fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → Finset ι) (hsub : ∀ U, U ⊆ f U) (S : Finset ι) :
    f (f^[Fintype.card ι] S) = f^[Fintype.card ι] S := by
  let U : ℕ → Finset ι := fun i => f^[i] S
  have step (i : ℕ) : U (i + 1) = f (U i) :=
    Function.iterate_succ_apply' _ _ _
  let N := Fintype.card ι
  change f (U N) = U N
  by_contra h
  have strict (i : ℕ) (hi : i ≤ N) : U i ⊂ U (i + 1) := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨by rw [step]; exact hsub _, ?_⟩
    intro he
    have fixed : f (U i) = U i := (step i).symm.trans he.symm
    have e : U N = U i := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
      rw [hj, Nat.add_comm]
      exact (Function.iterate_add_apply _ _ _ _).trans (Function.iterate_fixed fixed j)
    exact h (e ▸ fixed)
  have lower (i : ℕ) (hi : i ≤ N + 1) : i ≤ (U i).card := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hlt := Finset.card_lt_card (strict i (by omega))
      have hle := ih (by omega)
      omega
  have hle := lower (N + 1) le_rfl
  have hu : (U (N + 1)).card ≤ N := Finset.card_le_univ _
  omega

theorem ancestors_closed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S : Finset ι) : addParents G (ancestors G S) = ancestors G S :=
  closure_fixed (addParents G) (fun _ => subset_union_left) S

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}

theorem paClosed (G : Graph ι) (S : Finset ι)
    {i : ι} (hi : i ∈ ancestors G S) : G i ⊆ ancestors G S := by
  intro j hj
  rw [← ancestors_closed G S]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

theorem ancSelf (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S := by
  suffices ∀ k : ℕ, S ⊆ (addParents G)^[k] S from this _
  intro k
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fun i hi => mem_union_left _ (ih hi)

theorem anc_le {U S : Finset ι} {K : Graph ι} (hs : S ⊆ U)
    (hp : ∀ i ∈ U, K i ⊆ U) : ancestors K S ⊆ U := by
  suffices ∀ n : ℕ, (addParents K)^[n] S ⊆ U from this _
  intro n
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    rcases mem_union.mp hi with h | h
    · exact ih h
    obtain ⟨j,hj,hij⟩ := (mem_filter.mp h).2
    exact hp j (ih hj) hij

/-- Cutting the incoming edges of a set of non-ancestors isolates all of them
in the moral graph on the relevant ancestors. -/
theorem separated_after_cut {X Y : Finset ι}
    (h : ¬ ∃ i ∈ X, i ∈ ancestors G Y) : DSep (bar G X) Y X ∅ := by
  let A := ancestors G Y
  let H := bar G X
  let B := ancestors H (Y ∪ X ∪ ∅)
  have subY : Y ⊆ A := ancSelf G Y
  have sub : B ⊆ A ∪ X := by
    apply anc_le (by rw [union_empty]; exact union_subset_union subY Subset.rfl)
    intro i hi
    by_cases hit : i ∈ X
    · simp [H,bar,hit]
    · have hiA := (mem_union.mp hi).resolve_right hit
      simpa [H,bar,hit] using (paClosed G Y hiA).trans (subset_union_left (s₂ := X))
  have noParent {i t : ι} (ht : t ∈ X) (hi : i ∈ B) : t ∉ H i := by
    by_cases hit : i ∈ X
    · simp [H, bar, hit]
    · have hiA := (mem_union.mp (sub hi)).resolve_right hit
      intro hti
      exact h ⟨t, ht, paClosed G Y hiA (by simpa [H, bar, hit] using hti)⟩
  have noEdge {i t : ι} (ht : t ∈ X) : ¬ moralAdj H B t i := by
    rintro ⟨_, hi, he | he | ⟨c, hc, ht', _⟩⟩
    · simp [H, bar, ht] at he
    · exact noParent ht hi he
    · exact noParent ht hc ht'
  have noEdge' {i t : ι} (ht : t ∈ X) : ¬ moralAdj H B i t := by
    rintro ⟨hi, _, he | he | ⟨c, hc, _, ht'⟩⟩
    · exact noParent ht hi he
    · simp [H, bar, ht] at he
    · exact noParent ht hc ht'
  have dis : Disjoint Y X := disjoint_left.mpr fun i hi ht => h ⟨i, ht, subY hi⟩
  have avoid (k : ℕ) : Disjoint ((addNeighbours H B ∅)^[k] Y) X := by
    induction k with
    | zero => exact dis
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      apply disjoint_left.mpr
      intro t ht hx
      rcases mem_union.mp ht with ht | ht
      · exact disjoint_left.mp ih ht hx
      obtain ⟨_, i, _, he⟩ := (mem_filter.mp ht).2
      exact noEdge' hx he
  have fixed : addNeighbours H B ∅ X = X := by
    apply Subset.antisymm _ subset_union_left
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact hj
    obtain ⟨_, i, hi, he⟩ := (mem_filter.mp hj).2
    exact (noEdge hi he).elim
  constructor
  · simpa only [DSepDir, sdiff_empty] using avoid (Fintype.card ι)
  · simp only [DSepDir, Finset.union_comm X Y, sdiff_empty]
    change Disjoint ((addNeighbours H B ∅)^[Fintype.card ι] X) Y
    rw [Function.iterate_fixed fixed]
    exact dis.symm

/-- In the graph with T cut, conditioning on T preserves a marginal
separation. The only new ancestors can be roots in T, so they cannot
create moral edges between vertices outside T. -/
theorem given_roots_dir {T Y Z : Finset ι}
    (hs : DSepDir (bar G T) Y Z ∅) : DSepDir (bar G T) Y Z T := by
  let K := bar G T
  let A := ancestors K (Y ∪ Z)
  let U := ancestors K (Y ∪ Z ∪ T)
  have sub : U ⊆ A ∪ T := by
    apply anc_le (union_subset_union (ancSelf K (Y ∪ Z)) Subset.rfl)
    intro i hi
    rcases mem_union.mp hi with h | h
    · exact (paClosed K _ h).trans subset_union_left
    · simp [K,bar,h]
  have old {i : ι} (hi : i ∈ U) (ht : i ∉ T) : i ∈ A :=
    (mem_union.mp (sub hi)).resolve_right ht
  have edge {i j : ι} (hi : i ∉ T) (hj : j ∉ T) (e : moralAdj K U i j) :
      moralAdj K A i j := by
    refine ⟨old e.1 hi, old e.2.1 hj, ?_⟩
    rcases e.2.2 with h | h | ⟨c, hc, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hct : c ∉ T := by
        intro h
        simp [K,bar,h] at h1
      exact Or.inr (Or.inr ⟨c, old hc hct, h1, h2⟩)
  have reach (k : ℕ) : (addNeighbours K U T)^[k] (Y \ T) ⊆
      ((addNeighbours K A ∅)^[k] Y) \ T := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with h | h
      · obtain ⟨hj',hjt⟩ := mem_sdiff.mp (ih h)
        exact mem_sdiff.mpr ⟨mem_union_left _ hj',hjt⟩
      obtain ⟨hjt,i,hi,e⟩ := (mem_filter.mp h).2
      obtain ⟨hi',hit⟩ := mem_sdiff.mp (ih hi)
      exact mem_sdiff.mpr ⟨mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _,notMem_empty _,i,hi',edge hit hjt e⟩),hjt⟩
  simp only [DSepDir, union_empty, sdiff_empty] at hs
  exact disjoint_of_subset_left ((reach _).trans sdiff_subset)
    (disjoint_of_subset_right sdiff_subset hs)

variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem off_union_sum {A B : Finset ι} (hab : Disjoint A B)
    (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off (A ∪ B) x, f z = ∑ z ∈ off A x, ∑ w ∈ off B z, f w := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i B hi ih =>
    obtain ⟨hia, hab⟩ := disjoint_insert_right.mp hab
    rw [union_insert, sum_off_insert (by simp [hia, hi]), ih hab]
    simp only [sum_off_insert hi]

theorem off_marg_sum (f : (∀ j, V j) → ℝ) {A B : Finset ι}
    (hab : Disjoint A B) (x : ∀ j, V j) :
    ∑ z ∈ off A x, marg f (A ∪ B) z = marg f B x := by
  induction A using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i A hi ih =>
    obtain ⟨hib, hab⟩ := disjoint_insert_left.mp hab
    have hn : i ∉ A ∪ B := by simp [hi, hib]
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert f hn]
    exact ih hab

/-- A conditional after intervention on X at the current values. -/
noncomputable def q (M : Model G V) (X U W : Finset ι) (x : ∀ j, V j) : ℝ :=
  cond (M.doJoint X x) U W x

/-- Average a function of assignments with a specified weight. -/
noncomputable def avg (A : Finset ι) (p f : (∀ j, V j) → ℝ)
    (x : ∀ j, V j) : ℝ := ∑ z ∈ off A x, p z * f z

variable (M : Model G V) {X Y Z W A B : Finset ι}

theorem q_chain (X A B W : Finset ι) (z : ∀ j, V j) :
    q M X A W z * q M X B (A ∪ W) z = q M X (A ∪ B) W z := by
  unfold q cond
  rw [Finset.union_left_comm B A W, Finset.union_assoc, div_mul_div_comm,
    mul_comm (marg _ W z), mul_div_mul_left _ _ (M.marg_doJoint_pos _ _ _).ne']

theorem off_agree {x z : ∀ j, V j} (hz : z ∈ off A x)
    (hd : Disjoint A B) : ∀ i ∈ B, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_left.mp hd.symm hi)

theorem q_off {x z : ∀ j, V j} (hz : z ∈ off A x)
    (hx : Disjoint A X) (hy : Disjoint A Y) (hw : Disjoint A W) :
    q M X Y W z = q M X Y W x := by
  unfold q
  rw [M.doJoint_congr X (off_agree hz hx)]
  exact cond_congr _ _ _ (off_agree hz (disjoint_union_right.mpr ⟨hy, hw⟩))

theorem sum_q (hx : Disjoint A X) (hy : Disjoint A Y)
    (hw : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, q M X (A ∪ Y) W z = q M X Y W x := by
  unfold q cond
  rw [Finset.union_assoc, ← off_marg_sum (M.doJoint X x)
    (disjoint_union_right.mpr ⟨hy, hw⟩) x, Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [M.doJoint_congr X (off_agree hz hx),
    marg_congr (M.doJoint X x) W (off_agree hz hw)]

theorem avg_total (hx : Disjoint A X) (hy : Disjoint A Y)
    (hw : Disjoint A W) :
    avg A (q M X A W) (q M X Y (A ∪ W)) = q M X Y W := by
  funext x
  unfold avg
  simp only [q_chain]
  exact sum_q M hx hy hw x

theorem avg_uncond (hx : Disjoint A X) (hy : Disjoint A Y) :
    avg A (q M X A ∅) (q M X Y A) = q M X Y ∅ := by
  simpa only [union_empty] using avg_total M hx hy (disjoint_empty_right _)

theorem avg_ignore (hx : Disjoint A X) (hw : Disjoint A W) (hy : Disjoint A Y)
    (hb : Disjoint A B) :
    avg A (q M ∅ A W) (q M X Y B) = q M X Y B := by
  funext x
  have one : ∑ z ∈ off A x, q M ∅ A W z = 1 := by
    have e := sum_q M (X := ∅) (Y := ∅) (disjoint_empty_right _) (disjoint_empty_right _) hw x
    rw [union_empty] at e
    rw [e]
    unfold q cond
    rw [empty_union, div_self (M.marg_doJoint_pos _ _ _).ne']
  calc
    _ = ∑ z ∈ off A x, q M ∅ A W z * q M X Y B x := by
        refine sum_congr rfl fun z hz => ?_
        rw [q_off M hz hx hy hb]
    _ = _ := by rw [← Finset.sum_mul, one, one_mul]

theorem avg_pair (hab : Disjoint A B) (hbw : Disjoint B W)
    (p f : (∀ j, V j) → ℝ) (x : ∀ j, V j) :
    avg A (q M ∅ A W) (avg B p f) x =
      ∑ z ∈ off (A ∪ B) x, q M ∅ A W z * (p z * f z) := by
  unfold avg
  rw [off_union_sum hab]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [q_off M hw (disjoint_empty_right _) hab.symm hbw]

theorem avg_split (hab : Disjoint A B) (hbw : Disjoint B W)
    (f : (∀ j, V j) → ℝ) :
    avg (A ∪ B) (q M ∅ (A ∪ B) W) f =
      avg A (q M ∅ A W) (avg B (q M ∅ B (A ∪ W)) f) := by
  funext x
  rw [avg_pair M hab hbw]
  simp only [← mul_assoc, q_chain, avg]

section
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem obs (hyz : Disjoint Y Z) (hyw : Disjoint Y W)
    (hzw : Disjoint Z W) (h : DSep G Y Z W) :
    q M ∅ Y (Z ∪ W) = q M ∅ Y W := by
  funext x
  exact dc.rule1 G hG M ∅ Y Z W x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hyz hyw hzw (by simpa using h)

theorem obs_empty (hyz : Disjoint Y Z) (h : DSep G Y Z ∅) :
    q M ∅ Y Z = q M ∅ Y ∅ := by
  simpa only [union_empty] using obs M dc hG hyz (disjoint_empty_right _) (disjoint_empty_right _) h

theorem exchange (hyz : Disjoint Y Z) (hyw : Disjoint Y W)
    (hzw : Disjoint Z W) (h : DSep (under G Z) Y Z W) :
    q M ∅ Y (Z ∪ W) = q M Z Y W := by
  funext x
  have e := dc.rule2 G hG M ∅ Y Z W x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hyz hyw hzw (by simpa using h)
  rw [empty_union] at e
  exact e

theorem exchange_empty (hyz : Disjoint Y Z) (h : DSep (under G Z) Y Z ∅) :
    q M ∅ Y Z = q M Z Y ∅ := by
  simpa only [union_empty] using
    exchange M dc hG hyz (disjoint_empty_right _) (disjoint_empty_right _) h

theorem no_effect (hyz : Disjoint Y Z)
    (h : ¬ ∃ i ∈ Z, i ∈ ancestors G Y) : q M Z Y ∅ = q M ∅ Y ∅ := by
  funext x
  have e := dc.rule3 G hG M ∅ Y Z ∅ x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hyz (by simp) (by simp)
    (by simpa using separated_after_cut h)
  rw [empty_union] at e
  exact e

theorem mediate (hxy : Disjoint X Y) (hxz : Disjoint X Z)
    (hyz : Disjoint Y Z) (h₂ : DSep (under (bar G X) Z) Y Z X)
    (h₃ : DSep (bar G (X ∪ Z)) Y X Z) : q M X Y Z = q M Z Y ∅ := by
  funext x
  have hbar : bar (bar G Z) X = bar G (X ∪ Z) := by
    funext i
    by_cases hi : i ∈ X <;> simp [bar, hi]
  have e₂ := dc.rule2 G hG M X Y Z ∅ x x (fun _ _ => rfl)
    hxy hxz (by simp) hyz (by simp) (by simp) (by simpa using h₂)
  have e₃ := dc.rule3 G hG M Z Y X ∅ x x (fun _ _ => rfl)
    hyz.symm hxz.symm (by simp) hxy.symm (by simp) (by simp) (by simpa [hbar] using h₃)
  rw [union_empty, Finset.union_comm X Z] at e₂
  exact e₂.trans e₃

end

variable {T : Finset ι}

/-- The two sums can be taken in either order, since each weight is
constant over the other summed role. -/
noncomputable def value (M : Model G V) (T Y A B : Finset ι) :=
  avg A (q M ∅ A T) (avg B (q M ∅ B ∅) (q M ∅ Y (A ∪ B)))

theorem value_rev (hab : Disjoint A B) (htb : Disjoint T B) :
    value M T Y A B =
      avg B (q M ∅ B ∅) (avg A (q M ∅ A T) (q M ∅ Y (A ∪ B))) := by
  funext x
  unfold value
  rw [avg_pair M hab htb.symm, avg_pair M hab.symm (disjoint_empty_right _),
    Finset.union_comm B A]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem eval_value (R : Fin 4 → Finset ι)
    (hab : Disjoint (R 2) (R 3)) (htb : Disjoint (R 0) (R 3)) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = value M (R 0) (R 1) (R 2) (R 3) x := by
  unfold value
  rw [avg_pair M hab htb.symm]
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_prob,
    SetFormula.eval_mul, biUnion_insert, singleton_biUnion, biUnion_empty, off,
    q, M.doJoint_empty]

theorem base_case (dc : DoCalculus ι V) (hG : Acyclic G)
    (R : Fin 4 → Finset ι) (hd : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hc : C.HoldsSets G R) :
    value M (R 0) (R 1) (R 2) (R 3) = q M (R 0) (R 1) ∅ := by
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hc
  set T := R 0
  set Y := R 1
  set A := R 2
  set B := R 3
  have hty : Disjoint T Y := hd 0 1 (by decide)
  have hta : Disjoint T A := hd 0 2 (by decide)
  have htb : Disjoint T B := hd 0 3 (by decide)
  have hya : Disjoint Y A := hd 1 2 (by decide)
  have hyb : Disjoint Y B := hd 1 3 (by decide)
  have hab : Disjoint A B := hd 2 3 (by decide)
  have ea : Disjoint A (∅ : Finset ι) := disjoint_empty_right _
  have eb : Disjoint B (∅ : Finset ι) := disjoint_empty_right _
  rcases hc with ⟨hnt, hyab⟩ | ⟨hnt, hat, hyba⟩ | ⟨hnt, hat, habs⟩ |
    ⟨hyba, hyta, hyt⟩ | ⟨hnt, hytb, hytab, habt⟩ | ⟨hat, hyat, hyta, hna, hyab⟩
  · rw [value_rev M hab htb, obs M dc hG hya hyb hab hyab,
      avg_ignore M (disjoint_empty_right _) hta.symm hya.symm hab, avg_uncond M eb hyb.symm,
      no_effect M dc hG hty.symm hnt]
  · unfold value
    rw [Finset.union_comm A B, obs M dc hG hyb hya hab.symm hyba,
      avg_ignore M (disjoint_empty_right _) eb hyb.symm hab.symm, obs_empty M dc hG hta.symm hat,
      avg_uncond M ea hya.symm, no_effect M dc hG hty.symm hnt]
  · rw [value_rev M hab htb, obs_empty M dc hG hta.symm hat,
      ← obs_empty M dc hG hab habs, avg_total M ea hya.symm hab,
      avg_uncond M eb hyb.symm, no_effect M dc hG hty.symm hnt]
  · unfold value
    rw [Finset.union_comm A B, obs M dc hG hyb hya hab.symm hyba,
      avg_ignore M (disjoint_empty_right _) eb hyb.symm hab.symm, ← obs M dc hG hty.symm hya hta hyta,
      Finset.union_comm T A, avg_total M ea hya.symm hta.symm,
      exchange_empty M dc hG hty.symm hyt]
  · have h1 := obs M dc hG hty.symm (disjoint_union_right.mpr ⟨hya, hyb⟩)
      (disjoint_union_right.mpr ⟨hta, htb⟩) hytab
    have h2 := obs M dc hG hab hta.symm htb.symm habt
    rw [value_rev M hab htb, ← h1, ← h2, Finset.union_left_comm T A B,
      Finset.union_comm T B, avg_total M ea hya.symm (disjoint_union_right.mpr ⟨hab, hta.symm⟩),
      Finset.union_comm B T, exchange M dc hG hty.symm hyb htb hytb,
      ← no_effect M dc hG htb.symm hnt, avg_uncond M htb.symm hyb.symm]
  · unfold value
    rw [exchange M dc hG hya hyb hab hyab, ← no_effect M dc hG hab.symm hna,
      avg_uncond M hab.symm hyb.symm, ← mediate M dc hG hty hta hya hyat hyta,
      exchange_empty M dc hG hta.symm hat, avg_uncond M hta.symm hya.symm]

/-- After splitting off Z, either the outcome conditional ignores Z or
the conditional weight of Z is precisely the one needed to marginalize it. -/
theorem avg_prune (dc : DoCalculus ι V) (hG : Acyclic G)
    {S : Finset ι} (haz : Disjoint A Z) (hzw : Disjoint Z W)
    (hyz : Disjoint Y Z) (hys : Disjoint Y S) (hzs : Disjoint Z S)
    (h : DSep G Y Z S ∨ q M ∅ Z (A ∪ W) = q M ∅ Z S) :
    avg (A ∪ Z) (q M ∅ (A ∪ Z) W) (q M ∅ Y (Z ∪ S)) =
      avg A (q M ∅ A W) (q M ∅ Y S) := by
  rw [avg_split M haz hzw]
  rcases h with h | h
  · rw [obs M dc hG hyz hys hzs h,
      avg_ignore M (disjoint_empty_right _) (disjoint_union_right.mpr ⟨haz.symm, hzw⟩) hyz.symm hzs]
  · rw [h, avg_total M (disjoint_empty_right _) hyz.symm hzs]

theorem prune_a (dc : DoCalculus ι V) (hG : Acyclic G)
    (hta : Disjoint T A) (htb : Disjoint T B) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A)
    (hzb : Disjoint Z B)
    (h : DSep G Y Z (A ∪ B) ∨ DSep G B Z A ∧ DSep G T Z A) :
    value M T Y (A ∪ Z) B = value M T Y A B := by
  have hs : DSep G Y Z (A ∪ B) ∨ q M ∅ Z (A ∪ T) = q M ∅ Z (A ∪ B) := by
    rcases h with h | ⟨hb, ht⟩
    · exact Or.inl h
    right
    rw [Finset.union_comm A T, Finset.union_comm A B,
      obs M dc hG hzt hza hta ht.symm, obs M dc hG hzb hza hab.symm hb.symm]
  rw [value_rev M (disjoint_union_left.mpr ⟨hab, hzb⟩) htb,
    value_rev M hab htb, Finset.union_assoc, Finset.union_left_comm A Z B,
    avg_prune M dc hG hza.symm hzt hzy.symm
      (disjoint_union_right.mpr ⟨hya, hyb⟩) (disjoint_union_right.mpr ⟨hza, hzb⟩) hs]

theorem prune_b (dc : DoCalculus ι V) (hG : Acyclic G)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (h : DSep G A Z B ∨ DSep G Y Z (A ∪ B)) :
    value M T Y A (B ∪ Z) = value M T Y A B := by
  have hs : DSep G Y Z (A ∪ B) ∨ q M ∅ Z (B ∪ ∅) = q M ∅ Z (A ∪ B) := by
    rcases h with h | h
    · right
      rw [union_empty, obs M dc hG hza hzb hab h.symm]
    · exact Or.inl h
  unfold value
  rw [Finset.union_comm B Z, Finset.union_left_comm A Z B,
    Finset.union_comm Z B,
    avg_prune M dc hG hzb.symm (disjoint_empty_right _) hzy.symm
      (disjoint_union_right.mpr ⟨hya, hyb⟩) (disjoint_union_right.mpr ⟨hza, hzb⟩) hs]

theorem removal (dc : DoCalculus ι V) (hG : Acyclic G)
    (R : Fin 4 → Finset ι) (hd : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (i : Fin 2) (v : ι) (hv : v ∈ R i.succ.succ)
    (hr : (D i).HoldsSets G (isolateRole R i v)) :
    value M (R 0) (R 1) (R 2) (R 3) =
      value M (R 0) (R 1) (remove R i v 2) (remove R i v 3) := by
  have hta := hd 0 2 (by decide)
  have htb := hd 0 3 (by decide)
  have hya := hd 1 2 (by decide)
  have hyb := hd 1 3 (by decide)
  have hab := hd 2 3 (by decide)
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · have hv' : {v} ⊆ R 2 := singleton_subset_iff.mpr hv
    have hs : R 2 \ {v} ⊆ R 2 := sdiff_subset
    simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty] at hr
    have e := prune_a M dc hG (disjoint_of_subset_right hs hta) htb
      (disjoint_of_subset_right hs hya) hyb (disjoint_of_subset_left hs hab)
      (disjoint_of_subset_left hv' hta.symm) (disjoint_of_subset_left hv' hya.symm)
      disjoint_sdiff (disjoint_of_subset_left hv' hab) hr
    rw [sdiff_union_of_subset hv'] at e
    exact e
  · have hv' : {v} ⊆ R 3 := singleton_subset_iff.mpr hv
    have hs : R 3 \ {v} ⊆ R 3 := sdiff_subset
    simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hr
    have e := prune_b M (T := R 0) dc hG hya (disjoint_of_subset_right hs hyb)
      (disjoint_of_subset_right hs hab) (disjoint_of_subset_left hv' hyb.symm)
      (disjoint_of_subset_left hv' hab.symm) disjoint_sdiff hr
    rw [sdiff_union_of_subset hv'] at e
    exact e

end

/-- The removal induction applies to any valid base condition. -/
theorem sufficient_pruned {P : GraphCond 4} (hp : Formula.SetSufficient F P) :
    Formula.SetSufficient F (GraphCond.Pruned P D) := by
  intro dc n G hG R t y hR hc card M x
  induction hc with
  | base R h => exact hp dc n G hG R t y hR h card M x
  | step R i v hv hr _ ih =>
    have sub (j : Fin 4) : remove R i v j ⊆ R j := by
      unfold remove
      by_cases hj : j = i.succ.succ
      · rw [hj, Function.update_self]
        exact sdiff_subset
      · rw [Function.update_of_ne hj]
    have h0 := (by decide : ∀ j : Fin 2, (0 : Fin 4) ≠ j.succ.succ) i
    have h1 := (by decide : ∀ j : Fin 2, (1 : Fin 4) ≠ j.succ.succ) i
    have rt : remove R i v 0 = R 0 := Function.update_of_ne h0 _ _
    have ry : remove R i v 1 = R 1 := Function.update_of_ne h1 _ _
    have hb : Binding (remove R i v) t y :=
      ⟨rt.trans hR.treatment, ry.trans hR.outcome, fun j k hjk =>
        disjoint_of_subset_left (sub j) (disjoint_of_subset_right (sub k) (hR.disjoint j k hjk))⟩
    have e := ih hb
    rw [eval_value M _ (hb.disjoint 2 3 (by decide)) (hb.disjoint 0 3 (by decide)),rt,ry] at e
    rw [eval_value M R (hR.disjoint 2 3 (by decide)) (hR.disjoint 0 3 (by decide)),
      removal M (dc n card) hG R hR.disjoint i v hv hr,e]

/-! The steps to the effect. Z denotes the part split off from role A. -/
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {T Y A B Z : Finset ι}

variable (M : Model G V) (dc : DoCalculus ι V) (hg : Acyclic G)

include dc hg

theorem cut_independent (hty : Disjoint T Y) (htz : Disjoint T Z)
    (hyz : Disjoint Y Z) (hs : DSep (bar G T) Y Z ∅) :
    q M T Y Z = q M T Y ∅ := by
  have h : DSep (bar G T) Y Z T := ⟨given_roots_dir hs.1, given_roots_dir hs.2⟩
  funext x
  simpa only [q, union_empty] using dc.rule1 G hg M T Y Z ∅ x x (fun _ _ => rfl)
    hty htz (by simp) hyz (by simp) (by simp) (by simpa only [union_empty] using h)

/-- Adjust for the split set Z and mediate through A. -/
theorem mediate_given (hty : Disjoint T Y) (hta : Disjoint T A)
    (htz : Disjoint T Z) (hya : Disjoint Y A) (hyz : Disjoint Y Z)
    (haz : Disjoint A Z) (hnt : ¬ ∃ i ∈ T, i ∈ ancestors G Z)
    (h2 : DSep (under (bar G T) A) Y A (T ∪ Z))
    (h3 : DSep (bar G (A ∪ T)) Y T (A ∪ Z)) :
    q M T Y (A ∪ Z) = q M A Y Z := by
  have sub : ancestors (bar G A) Z ⊆ ancestors G Z := by
    apply anc_le (ancSelf G Z)
    intro i hi
    by_cases h : i ∈ A
    · simp [bar,h]
    · simpa [bar,h] using paClosed G Z hi
  have hd : Disjoint T (ancestors (bar G A) Z) :=
    disjoint_left.mpr fun i hi h => hnt ⟨i,hi,sub h⟩
  have hb : bar (bar G A) T = bar G (A ∪ T) := by
    funext i
    by_cases h : i ∈ T <;> simp [bar,h]
  funext x
  have e2 := dc.rule2 G hg M T Y A Z x x (fun _ _ => rfl) hty hta htz hya hyz haz h2
  have e3 := dc.rule3 G hg M A Y T Z x x (fun _ _ => rfl)
    hya.symm hta.symm haz hty.symm hyz htz (by rw [sdiff_eq_self_of_disjoint hd,hb]; exact h3)
  rw [Finset.union_comm T A] at e2
  exact e2.trans e3

/-- If A affects neither B nor Z and B is independent of Z,
the B weight for adjustment given Z is just its marginal. -/
theorem weight_given (hab : Disjoint A B) (haz : Disjoint A Z)
    (hbz : Disjoint B Z) (hnb : ¬ ∃ i ∈ A, i ∈ ancestors G B)
    (hnz : ¬ ∃ i ∈ A, i ∈ ancestors G Z) (h : DSep G B Z ∅) :
    q M A B Z = q M ∅ B ∅ := by
  have sub : ancestors G (Z ∪ B) ⊆ ancestors G Z ∪ ancestors G B := by
    apply anc_le (union_subset_union (ancSelf _ _) (ancSelf _ _))
    intro i hi
    rcases mem_union.mp hi with e | e
    · exact (paClosed G Z e).trans subset_union_left
    · exact (paClosed G B e).trans subset_union_right
  have hn : ¬ ∃ i ∈ A, i ∈ ancestors G (Z ∪ B) := by
    rintro ⟨i,hi,e⟩
    exact (mem_union.mp (sub e)).elim (fun hz => hnz ⟨i,hi,hz⟩)
      (fun hb => hnb ⟨i,hi,hb⟩)
  rw [← obs_empty M dc hg hbz h]
  funext x
  have pos : 0 < q M A Z ∅ x :=
    div_pos (M.marg_doJoint_pos _ _ _) (M.marg_doJoint_pos _ _ _)
  apply mul_left_cancel₀ pos.ne'
  have e := q_chain M A Z B ∅ x
  have e' := q_chain M ∅ Z B ∅ x
  rw [union_empty] at e e'
  rw [e, no_effect M dc hg (disjoint_union_right.mpr ⟨haz,hab⟩).symm hn,
    no_effect M dc hg haz.symm hnz,e']

/-- Expand the outcome conditional over T. The joint separation from
A and Z given B makes its weight P(T | B). Summing over B then gives
the marginal P(T). -/
theorem average_treatment (hty : Disjoint T Y) (hta : Disjoint T A)
    (htb : Disjoint T B) (htz : Disjoint T Z) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (hyz : Disjoint Y Z) (hab : Disjoint A B)
    (hbz : Disjoint B Z)
    (htazb : DSep G T (A ∪ Z) B) (hyb' : DSep G Y B (A ∪ (T ∪ Z))) :
    avg B (q M ∅ B ∅) (q M ∅ Y (A ∪ (B ∪ Z))) =
      avg T (q M ∅ T ∅) (q M ∅ Y (A ∪ (T ∪ Z))) := by
  have ht : q M ∅ T (A ∪ (B ∪ Z)) = q M ∅ T B := by
    rw [Finset.union_comm B Z, ← Finset.union_assoc]
    exact obs M dc hg (disjoint_union_right.mpr ⟨hta,htz⟩) htb
      (disjoint_union_left.mpr ⟨hab,hbz.symm⟩) htazb
  have ey := obs M dc hg hyb
    (disjoint_union_right.mpr ⟨hya,disjoint_union_right.mpr ⟨hty.symm,hyz⟩⟩)
    (disjoint_union_right.mpr ⟨hab.symm,disjoint_union_right.mpr ⟨htb.symm,hbz⟩⟩) hyb'
  have hy : q M ∅ Y (T ∪ (A ∪ (B ∪ Z))) = q M ∅ Y (A ∪ (T ∪ Z)) := by
    rw [Finset.union_left_comm T A,Finset.union_left_comm T B,
      Finset.union_left_comm A B,ey]
  have e := avg_total M (disjoint_empty_right _) hty
    (disjoint_union_right.mpr ⟨hta,disjoint_union_right.mpr ⟨htb,htz⟩⟩)
  rw [ht,hy] at e
  let f := q M ∅ Y (A ∪ (T ∪ Z))
  have swap : avg B (q M ∅ B ∅) (avg T (q M ∅ T B) f) = avg T (q M ∅ T ∅) f := by
    have e1 := avg_split M htb.symm (disjoint_empty_right _) f
    have e2 := avg_split M htb (disjoint_empty_right _) f
    rw [union_empty] at e1 e2
    rw [← e1,Finset.union_comm B T,e2]
    unfold f
    rw [avg_ignore M (disjoint_empty_right _) htb.symm hyb.symm
      (disjoint_union_right.mpr ⟨hab.symm,disjoint_union_right.mpr ⟨htb.symm,hbz⟩⟩)]
  rw [← e,swap]

theorem second_adjust (hty : Disjoint T Y) (hta : Disjoint T A)
    (htb : Disjoint T B) (htz : Disjoint T Z) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (hyz : Disjoint Y Z) (hab : Disjoint A B)
    (haz : Disjoint A Z) (hbz : Disjoint B Z)
    (hnt : ¬ ∃ i ∈ A, i ∈ ancestors G T) (hnz : ¬ ∃ i ∈ A, i ∈ ancestors G Z)
    (htz0 : DSep G T Z ∅) (htazb : DSep G T (A ∪ Z) B)
    (hyb' : DSep G Y B (A ∪ (T ∪ Z))) (hya' : DSep (under G A) Y A (T ∪ Z)) :
    avg B (q M ∅ B ∅) (q M ∅ Y (A ∪ (B ∪ Z))) = q M A Y Z := by
  rw [average_treatment M dc hg hty hta htb htz hya hyb hyz hab hbz htazb hyb']
  rw [exchange M dc hg hya (disjoint_union_right.mpr ⟨hty.symm,hyz⟩)
      (disjoint_union_right.mpr ⟨hta.symm,haz⟩) hya',
    ← weight_given M dc hg hta.symm haz htz hnt hnz htz0, avg_total M hta hty htz]

set_option maxHeartbeats 800000 in
theorem via_case (R : Fin 5 → Finset ι)
    (hty : Disjoint (R 0) (R 1)) (hta : Disjoint (R 0) (R 2))
    (htb : Disjoint (R 0) (R 3)) (htz : Disjoint (R 0) (R 4))
    (hya : Disjoint (R 1) (R 2)) (hyb : Disjoint (R 1) (R 3))
    (hyz : Disjoint (R 1) (R 4)) (hab : Disjoint (R 2) (R 3))
    (haz : Disjoint (R 2) (R 4)) (hbz : Disjoint (R 3) (R 4))
    (hs : W_1.HoldsSets G R) :
    value M (R 0) (R 1) (R 2 ∪ R 4) (R 3) = q M (R 0) (R 1) ∅ := by
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion,
    List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty] at hs
  set T := R 0
  set Y := R 1
  set A := R 2
  set B := R 3
  set Z := R 4
  obtain ⟨hnt,hat,h2,h3,hout,halts⟩ := hs
  have inner : avg B (q M ∅ B ∅) (q M ∅ Y (A ∪ (B ∪ Z))) = q M A Y Z := by
    rcases halts with ⟨⟨hnb,hnz⟩,hbz0,hyab⟩ | ⟨⟨hna,hnz⟩,htz0,htazb,hyb',hya'⟩
    · rw [exchange M dc hg hya (disjoint_union_right.mpr ⟨hyb,hyz⟩)
        (disjoint_union_right.mpr ⟨hab,haz⟩) hyab,
        ← weight_given M dc hg hab haz hbz hnb hnz hbz0, avg_total M hab.symm hyb.symm hbz]
    · exact second_adjust M dc hg hty hta htb htz hya hyb hyz hab haz hbz
          hna hnz htz0 htazb hyb' hya'
  unfold value
  rw [Finset.union_assoc A Z B, Finset.union_comm Z B,inner,
    Finset.union_comm A Z, avg_split M haz.symm hta.symm, Finset.union_comm Z T,
    exchange M dc hg hta.symm haz htz hat,
    ← mediate_given M dc hg hty hta htz hya hyz haz hnt h2 h3,
    avg_total M hta.symm hya.symm haz]
  rcases hout with h | h
  · rw [obs_empty M dc hg htz.symm h, ← no_effect M dc hg htz.symm hnt,
      avg_uncond M htz.symm hyz.symm]
  · rw [cut_independent M dc hg hty htz hyz h,
      avg_ignore M htz.symm htz.symm hyz.symm (disjoint_empty_right _)]

end

/-! In the second step we need separation also from the parents of the
treatment. We use the region reachable from one side in the moral graph. -/
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {X Y Z P : Finset ι}

theorem region (hx : Disjoint X Z) (hy : Disjoint Y Z)
    (h : DSep G X Y Z) :
    ∃ R : Finset ι, X ⊆ R ∧ Disjoint R Y ∧ Disjoint R Z ∧
      R ⊆ ancestors G (X ∪ Y ∪ Z) ∧
      (∀ i ∈ R, ∀ j ∉ Z, moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j → j ∈ R) ∧
      (∀ W : Finset ι, Z ⊆ W → ancestors G (Y ∪ W) ⊆
        (ancestors G (X ∪ Y ∪ Z) \ R) ∪ ancestors G W) := by
  let K := ancestors G (X ∪ Y ∪ Z)
  let f := addNeighbours G K Z
  let R := f^[Fintype.card ι] X
  have hxK : X ⊆ K := (subset_union_left.trans subset_union_left).trans (ancSelf _ _)
  have hyK : Y ⊆ K := (subset_union_right.trans subset_union_left).trans (ancSelf _ _)
  have bounds (k : ℕ) : X ⊆ f^[k] X ∧ f^[k] X ⊆ K ∧ Disjoint (f^[k] X) Z := by
    induction k with
    | zero => exact ⟨Subset.rfl, hxK, hx⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨ih.1.trans subset_union_left, union_subset ih.2.1 ?_,
        disjoint_union_left.mpr ⟨ih.2.2, disjoint_left.mpr ?_⟩⟩
      · intro j hj
        obtain ⟨_, i, _, e⟩ := (mem_filter.mp hj).2
        exact e.2.1
      · exact fun _ hj => (mem_filter.mp hj).2.1
  have hyR : Disjoint R Y := by
    simpa only [DSepDir, sdiff_eq_self_of_disjoint hx, sdiff_eq_self_of_disjoint hy] using h.1
  obtain ⟨hxr,hrk,hrz⟩ := bounds (Fintype.card ι)
  have step (i : ι) (hi : i ∈ R) (j : ι) (hj : j ∉ Z)
      (e : moralAdj G K i j) : j ∈ R := by
    have hf : f R = R := closure_fixed f (fun _ => subset_union_left) X
    rw [← hf]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hj,i,hi,e⟩)
  refine ⟨R,hxr,hyR,hrz,hrk,step,?_⟩
  intro W hzw
  apply anc_le
  · apply union_subset _ ((ancSelf G W).trans subset_union_right)
    intro i hi
    exact mem_union_left _ (mem_sdiff.mpr ⟨hyK hi, disjoint_left.mp hyR.symm hi⟩)
  intro i hi j hj
  rcases mem_union.mp hi with h | h
  · obtain ⟨hik, hir⟩ := mem_sdiff.mp h
    by_cases hiz : i ∈ Z
    · exact mem_union_right _ (paClosed G W (ancSelf G W (hzw hiz)) hj)
    have hjk := paClosed G _ hik hj
    exact mem_union_left _ (mem_sdiff.mpr ⟨hjk,fun hjr =>
      hir (step j hjr i hiz ⟨hjk,hik,Or.inr (Or.inl hj)⟩)⟩)
  · exact mem_union_right _ (paClosed G W h hj)

/-- Separation with no ancestors shared with the conditioning set
implies disjointness from the ancestors of the whole other side. -/
theorem disjoint_anc (hx : Disjoint X Z) (hy : Disjoint Y Z)
    (h : DSep G X Y Z) (ha : Disjoint (ancestors G X) (ancestors G Z)) :
    Disjoint (ancestors G X) (ancestors G (Y ∪ Z)) := by
  obtain ⟨R,hxr,_,_,hrk,step,bound⟩ := region hx hy h
  have sub : ancestors G X ⊆ R := by
    suffices ancestors G X ⊆ R ∩ ancestors G X from this.trans inter_subset_left
    apply anc_le (subset_inter hxr (ancSelf _ _))
    intro i hi j hj
    obtain ⟨hir,hix⟩ := mem_inter.mp hi
    have hjx := paClosed G X hix hj
    exact mem_inter.mpr ⟨step i hir j (fun h => disjoint_left.mp ha hjx (ancSelf G Z h))
      ⟨hrk hir,paClosed G _ (hrk hir) hj,Or.inl hj⟩,hjx⟩
  apply disjoint_left.mpr
  intro i hi hj
  rcases mem_union.mp (bound Z Subset.rfl hj) with e | e
  · exact (mem_sdiff.mp e).2 (sub hi)
  · exact disjoint_left.mp ha hi e

theorem sep_by_region {R : Finset ι}
    (hx : X ⊆ R) (hy : Disjoint R Y)
    (step : ∀ i ∈ R, ∀ j ∉ Z, moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j → j ∈ R) :
    DSep G X Y Z := by
  let K := ancestors G (X ∪ Y ∪ Z)
  let f := addNeighbours G K Z
  have left (k : ℕ) : f^[k] (X \ Z) ⊆ R := by
    induction k with
    | zero => exact sdiff_subset.trans hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      apply union_subset ih
      intro j hj
      obtain ⟨hjz,i,hi,e⟩ := (mem_filter.mp hj).2
      exact step i (ih hi) j hjz e
  have right (k : ℕ) : Disjoint (f^[k] (Y \ Z)) (R ∪ Z) := by
    induction k with
    | zero =>
      exact disjoint_union_right.mpr ⟨disjoint_of_subset_left sdiff_subset hy.symm,sdiff_disjoint⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      apply disjoint_union_left.mpr
      refine ⟨ih,disjoint_left.mpr ?_⟩
      intro j hj h
      obtain ⟨hjz,i,hi,e⟩ := (mem_filter.mp hj).2
      have hi' := disjoint_left.mp ih hi
      have e' : moralAdj G K j i := by
        refine ⟨e.2.1,e.1,?_⟩
        rcases e.2.2 with h | h | ⟨c,hc,hi,hj⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨c,hc,hj,hi⟩)
      exact hi' (mem_union_left _ (step j ((mem_union.mp h).resolve_right hjz)
        i (fun h => hi' (mem_union_right _ h)) e'))
  constructor
  · exact disjoint_of_subset_left (left _) (disjoint_of_subset_right sdiff_subset hy)
  · simp only [DSepDir, Finset.union_comm Y X]
    exact disjoint_of_subset_right ((sdiff_subset.trans hx).trans subset_union_left) (right _)

/-- Enlarging the second side by nodes with no common ancestors with
the first side or the conditioning set preserves the separation. -/
theorem extend_sep (hx : Disjoint X Z) (hy : Disjoint Y Z)
    (h : DSep G X Y Z) (ha : Disjoint (ancestors G (X ∪ Z)) (ancestors G P)) :
    DSep G X (P ∪ Y) Z := by
  obtain ⟨R,hxr,hry,_,hrk,step,bound⟩ := region hx hy h
  let K := ancestors G (X ∪ Y ∪ Z)
  have hrp : Disjoint R (ancestors G P) := by
    apply disjoint_of_subset_left _ ha
    intro i hi
    have hi' := hrk hi
    rw [Finset.union_comm X Y, Finset.union_assoc] at hi'
    exact (mem_union.mp (bound (X ∪ Z) subset_union_right hi')).resolve_left
      (fun e => (mem_sdiff.mp e).2 hi)
  have sub : ancestors G (X ∪ (P ∪ Y) ∪ Z) ⊆ K ∪ ancestors G P := by
    apply anc_le
    · rw [Finset.union_left_comm X P,
        Finset.union_assoc P, Finset.union_comm P]
      exact union_subset_union (ancSelf _ _) (ancSelf _ _)
    intro i hi
    rcases mem_union.mp hi with e | e
    · exact (paClosed G _ e).trans subset_union_left
    · exact (paClosed G _ e).trans subset_union_right
  apply sep_by_region hxr (disjoint_union_right.mpr
    ⟨disjoint_of_subset_right (ancSelf G P) hrp,hry⟩)
  intro i hi j hj e
  apply step i hi j hj
  have old {k : ι} (hk : k ∈ ancestors G (X ∪ (P ∪ Y) ∪ Z)) (hik : i ∈ G k) : k ∈ K :=
    (mem_union.mp (sub hk)).resolve_right (fun hp =>
      disjoint_left.mp hrp hi (paClosed G P hp hik))
  rcases e.2.2 with h | h | ⟨c,hc,hic,hjc⟩
  · exact ⟨hrk hi,paClosed G _ (hrk hi) h,Or.inl h⟩
  · exact ⟨hrk hi,old e.2.1 h,Or.inr (Or.inl h)⟩
  · have hc' := old hc hic
    exact ⟨hrk hi,paClosed G _ hc' hjc,Or.inr (Or.inr ⟨c,hc',hic,hjc⟩)⟩

/-- In the graph with outgoing edges of t removed, t has no common
ancestor with A or Z. After cutting incoming edges instead, every
ancestor of the original parents lies strictly before t and is still
an ancestor of t in the former graph. Thus we can use `extend_sep`. -/
theorem parent_sep {t : ι} {A : Finset ι} (hg : Acyclic G)
    (hta : Disjoint {t} A) (htz : Disjoint {t} Z) (haz : Disjoint A Z)
    (hys : Disjoint Y (A ∪ Z)) (htz0 : DSep G {t} Z ∅)
    (hat : DSep (under G {t}) A {t} Z)
    (hty : DSep (bar G {t}) {t} Y (A ∪ Z)) (hp : P ⊆ G t) :
    DSep (bar G {t}) {t} (P ∪ Y) (A ∪ Z) := by
  let H := under G {t}
  let K := bar G {t}
  have sub (U : Finset ι) : ancestors H U ⊆ ancestors G U := by
    apply anc_le (ancSelf G U)
    exact fun i hi => sdiff_subset.trans (paClosed G U hi)
  have hd : Disjoint (ancestors G {t}) (ancestors G Z) := by
    simpa only [union_empty] using disjoint_anc (disjoint_empty_right _)
      (disjoint_empty_right _) htz0 (by simp)
  have hs : Disjoint (ancestors H {t}) (ancestors H (A ∪ Z)) :=
    disjoint_anc htz haz hat.symm
      (disjoint_of_subset_left (sub _) (disjoint_of_subset_right (sub _) hd))
  have sk : ancestors K ({t} ∪ (A ∪ Z)) ⊆ {t} ∪ ancestors H (A ∪ Z) := by
    apply anc_le (union_subset_union Subset.rfl (ancSelf H _))
    intro i hi j hj
    by_cases hit : i ∈ ({t} : Finset ι)
    · simp [K,bar,hit] at hj
    by_cases hjt : j ∈ ({t} : Finset ι)
    · exact mem_union_left _ hjt
    exact mem_union_right _ (paClosed H _ ((mem_union.mp hi).resolve_left hit)
      (mem_sdiff.mpr ⟨by simpa [K,bar,hit] using hj,hjt⟩))
  obtain ⟨r,hr⟩ := hg
  let U := (ancestors H {t}).filter fun i => r i < r t
  have sp : ancestors K P ⊆ U := by
    apply anc_le
    · intro i hi
      have hri := hr t i (hp hi)
      exact mem_filter.mpr ⟨paClosed H _ (ancSelf H _ (mem_singleton_self t))
        (mem_sdiff.mpr ⟨hp hi,fun h => (ne_of_lt hri) (congrArg r (mem_singleton.mp h))⟩),hri⟩
    intro i hi j hj
    obtain ⟨hi,hri⟩ := mem_filter.mp hi
    have hit : i ≠ t := fun he => (ne_of_lt hri) (congrArg r he)
    have hj' : j ∈ G i := by simpa [K,bar,hit] using hj
    have hrj := lt_trans (hr i j hj') hri
    exact mem_filter.mpr ⟨paClosed H _ hi (mem_sdiff.mpr
      ⟨hj',fun h => (ne_of_lt hrj) (congrArg r (mem_singleton.mp h))⟩),hrj⟩
  apply extend_sep (disjoint_union_right.mpr ⟨hta,htz⟩) hys hty
  apply disjoint_of_subset_left sk
  apply disjoint_of_subset_right sp
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨hanc,hri⟩ := mem_filter.mp hj
  rcases mem_union.mp hi with hi | hi
  · exact (ne_of_lt hri) (congrArg r (mem_singleton.mp hi))
  · exact disjoint_left.mp hs hanc hi
end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) {t : ι} {U S P T Y A Z : Finset ι}

/-- Randomize treatment using a fixed row of its original table. -/
noncomputable def randomized (t : ι) (x : ∀ i, V i) : Model (bar G {t}) V where
  cpt i w := if i = t then M.cpt i x else M.cpt i w
  local_ i w w' e := by
    by_cases h : i = t
    · simp [h]
    · simp only [ite_eq_right h]
      exact M.local_ i w w' (by simpa [bar,h] using e)
  pos i w v := by split <;> exact M.pos _ _ _
  norm i w := by split <;> exact M.norm _ _

theorem randomized_do (t : ι) (x z : ∀ i, V i) :
    (randomized M t x).doJoint {t} z = M.doJoint {t} z := by
  funext w
  unfold Model.doJoint
  split
  · apply prod_congr rfl
    intro i hi
    have hit : i ≠ t := by simpa using (mem_sdiff.mp hi).2
    simp [randomized,hit]
  · rfl

/-- In the randomized model Rule 3 removes the intervention even
when S contains descendants of t, since t is already a root. -/
theorem constant_do (dc : DoCalculus ι V) (hg : Acyclic G)
    (htu : Disjoint {t} U) (hts : Disjoint {t} S) (hus : Disjoint U S)
    (hs : DSep (bar G {t}) {t} U S) {x z : ∀ i, V i} (hz : z ∈ off {t} x) :
    q M {t} U S z = q M {t} U S x := by
  let K := bar G {t}
  let N := randomized M t x
  have hk : Acyclic K := by
    obtain ⟨r,hr⟩ := hg
    refine ⟨r,fun i j hj => hr i j ?_⟩
    by_cases hi : i = t <;> simp [K,bar,hi] at hj
    exact hj
  have cut : bar K ({t} \ ancestors K S) = K := by
    funext i
    by_cases hi : i = t <;> simp [K,bar,hi]
  have eq : q M {t} U S = q N ∅ U S := by
    funext w
    have e := dc.rule3 K hk N ∅ U {t} S w w (fun _ _ => rfl)
      (by simp) (by simp) (by simp) htu.symm hus hts (by
        rw [bar_empty,cut,empty_union]
        exact hs.symm)
    rw [empty_union,show N.doJoint {t} w = M.doJoint {t} w from randomized_do M t x w] at e
    exact e
  rw [eq]
  exact q_off N hz (disjoint_empty_right _) htu hts

/-- If the parents of t have specified values, its original table
can be factored out of the observational marginal. -/
theorem factor_table (hg : Acyclic G) (hp : G t ⊆ U) (x : ∀ i, V i) :
    q M ∅ ({t} ∪ U) ∅ x = M.cpt t x (x t) * q M {t} U ∅ x := by
  unfold q cond
  rw [union_empty,union_empty,M.doJoint_empty, ← mul_div_assoc]
  have total : marg M.joint ∅ x = marg (M.doJoint {t} x) ∅ x := by
    rw [← M.doJoint_empty x,marg_empty,marg_empty]
    exact (M.sum_doJoint hg ∅ x).trans (M.sum_doJoint hg {t} x).symm
  rw [total]
  congr 1
  unfold marg
  rw [sum_filter,sum_filter,mul_sum]
  apply sum_congr rfl
  intro w _
  by_cases hu : ∀ i ∈ U, w i = x i
  · by_cases ht : w t = x t
    · have e : ∀ i ∈ {t} ∪ U, w i = x i := by
        intro i hi
        rcases mem_union.mp hi with h | h
        · rwa [mem_singleton.mp h]
        · exact hu i h
      rw [ite_eq_left e,ite_eq_left hu,Model.doJoint,ite_eq_left (by simpa using ht)]
      have row := M.local_ t w x (fun i hi => hu i (hp hi))
      rw [← row,← ht,sdiff_singleton_eq_erase]
      exact (mul_prod_erase _ (fun i => M.cpt i w (w i)) (mem_univ t)).symm
    · have hn : ¬ ∀ i ∈ {t} ∪ U, w i = x i :=
        fun h => ht (h t (mem_union_left _ (mem_singleton_self t)))
      rw [ite_eq_right hn,ite_eq_left hu,Model.doJoint,ite_eq_right (by simpa using ht),mul_zero]
  · have hn : ¬ ∀ i ∈ {t} ∪ U, w i = x i :=
      fun h => hu (fun i hi => h i (mem_union_right _ hi))
    rw [ite_eq_right hn,ite_eq_right hu,mul_zero]

theorem chain0 (X U W : Finset ι) (x : ∀ i, V i) :
    q M X U ∅ x * q M X W U x = q M X (U ∪ W) ∅ x := by
  simpa only [union_empty] using q_chain M X U W ∅ x

theorem table_weight (hg : Acyclic G) (hp : G t ⊆ S ∪ U)
    (he : q M ∅ S {t} = q M {t} S ∅) (x : ∀ i, V i) :
    q M ∅ {t} ∅ x * q M ∅ U ({t} ∪ S) x = M.cpt t x (x t) * q M {t} U S x := by
  have pos : 0 < q M ∅ S {t} x :=
    div_pos (M.marg_doJoint_pos _ _ _) (M.marg_doJoint_pos _ _ _)
  apply mul_left_cancel₀ pos.ne'
  rw [mul_left_comm,Finset.union_comm {t} S,q_chain,chain0,
    factor_table M hg hp,mul_left_comm _ (M.cpt t x (x t)),he,chain0]

/-- Averaging the observational conditional over the treatment restores
the interventional conditional when U includes the remaining parents. -/
theorem recover_joint (dc : DoCalculus ι V) (hg : Acyclic G)
    (htu : Disjoint {t} U) (hts : Disjoint {t} S) (hus : Disjoint U S)
    (hs : DSep (bar G {t}) {t} U S) (hp : G t ⊆ S ∪ U)
    (he : q M ∅ S {t} = q M {t} S ∅) :
    avg {t} (q M ∅ {t} ∅) (q M ∅ U ({t} ∪ S)) = q M {t} U S := by
  have htp : Disjoint {t} (G t) :=
    disjoint_of_subset_right hp (disjoint_union_right.mpr ⟨hts,htu⟩)
  funext x
  calc
    _ = ∑ w ∈ off {t} x, M.cpt t x (w t) * q M {t} U S x := by
      apply sum_congr rfl
      intro w hw
      rw [table_weight M hg hp he,constant_do M dc hg htu hts hus hs hw,
        M.local_ t w x (off_agree hw htp)]
    _ = _ := by
      rw [← sum_mul]
      have one : ∑ w ∈ off {t} x, M.cpt t x (w t) = 1 := by
        simpa only [off_empty,sum_singleton,Function.update_self,M.norm,
          LawfulSingleton.insert_empty_eq] using
          sum_off_insert (notMem_empty t) x (fun w => M.cpt t x (w t))
      rw [one,one_mul]

theorem sum_parents (htp : Disjoint T P) (hpy : Disjoint P Y)
    (hps : Disjoint P S)
    (eq : avg T (q M ∅ T ∅) (q M ∅ (P ∪ Y) (T ∪ S)) = q M T (P ∪ Y) S) :
    avg T (q M ∅ T ∅) (q M ∅ Y (T ∪ S)) = q M T Y S := by
  funext x
  rw [← sum_q M htp.symm hpy hps x, ← eq]
  unfold avg
  rw [← off_union_sum htp.symm,Finset.union_comm P T,off_union_sum htp]
  apply sum_congr rfl
  intro w _
  rw [← sum_q M (disjoint_empty_right _) hpy
    (disjoint_union_right.mpr ⟨htp.symm,hps⟩) w,mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [q_off M hu (disjoint_empty_right _) htp.symm (disjoint_empty_right _)]

/-- Combine the two observational weights as the joint distribution of
the whole first role under intervention on T. -/
theorem joint_weight (dc : DoCalculus ι V) (hg : Acyclic G)
    (hta : Disjoint T A) (htz : Disjoint T Z) (haz : Disjoint A Z)
    (hnt : ¬ ∃ i ∈ T, i ∈ ancestors G Z) (hat : DSep (under G T) A T Z)
    (htz0 : DSep G T Z ∅) : q M ∅ (A ∪ Z) T = q M T (A ∪ Z) ∅ := by
  funext x
  rw [Finset.union_comm A Z, ← q_chain M ∅ Z A T, ← chain0 M T Z A,
    Finset.union_comm Z T, exchange M dc hg hta.symm haz htz hat,
    obs_empty M dc hg htz.symm htz0.symm, no_effect M dc hg htz.symm hnt]

/-- Include each parent of t missing from the outcome and conditioning
sets. This makes the treatment table available in each summand. After
averaging over t we can marginalize the extra parents again. -/
theorem recover_outcome (dc : DoCalculus ι V) (hg : Acyclic G)
    (hty : Disjoint {t} Y) (hta : Disjoint {t} A) (htz : Disjoint {t} Z)
    (hys : Disjoint Y (A ∪ Z)) (haz : Disjoint A Z)
    (hat : DSep (under G {t}) A {t} Z) (htz0 : DSep G {t} Z ∅)
    (hs : DSep (bar G {t}) {t} Y (A ∪ Z))
    (he : q M ∅ (A ∪ Z) {t} = q M {t} (A ∪ Z) ∅) :
    avg {t} (q M ∅ {t} ∅) (q M ∅ Y ({t} ∪ (A ∪ Z))) = q M {t} Y (A ∪ Z) := by
  let P := G t \ (Y ∪ (A ∪ Z))
  have hp : P ⊆ G t := sdiff_subset
  have htp : Disjoint {t} P := by
    obtain ⟨r,hr⟩ := hg
    exact disjoint_singleton_left.mpr (fun ht => lt_irrefl _ (hr t t (hp ht)))
  have dp : Disjoint P (Y ∪ (A ∪ Z)) := sdiff_disjoint
  obtain ⟨hpy,hps⟩ := disjoint_union_right.mp dp
  have cover : G t ⊆ (A ∪ Z) ∪ (P ∪ Y) := by
    intro i hi
    by_cases h : i ∈ Y ∪ (A ∪ Z)
    · rcases mem_union.mp h with h | h
      · exact mem_union_right _ (mem_union_right _ h)
      · exact mem_union_left _ h
    · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩))
  exact sum_parents M htp hpy hps (recover_joint M dc hg
    (disjoint_union_right.mpr ⟨htp,hty⟩) (disjoint_union_right.mpr ⟨hta,htz⟩)
    (disjoint_union_left.mpr ⟨hps,hys⟩) (parent_sep hg hta htz haz hys htz0 hat hs hp)
    cover he)

set_option maxHeartbeats 800000 in
theorem via_second (M : Model G V) (dc : DoCalculus ι V) (hg : Acyclic G)
    (R : Fin 5 → Finset ι)
    (hty : Disjoint (R 0) (R 1)) (hta : Disjoint (R 0) (R 2))
    (htb : Disjoint (R 0) (R 3)) (htz : Disjoint (R 0) (R 4))
    (hya : Disjoint (R 1) (R 2)) (hyb : Disjoint (R 1) (R 3))
    (hyz : Disjoint (R 1) (R 4)) (hab : Disjoint (R 2) (R 3))
    (haz : Disjoint (R 2) (R 4)) (hbz : Disjoint (R 3) (R 4))
    {t : ι} (ht : R 0 = {t}) (hs : W_2.HoldsSets G R) :
    value M (R 0) (R 1) (R 2 ∪ R 4) (R 3) = q M (R 0) (R 1) ∅ := by
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion,
    List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty] at hs
  set T := R 0
  set Y := R 1
  set A := R 2
  set B := R 3
  set Z := R 4

  obtain ⟨hnt,hat,hs,_,htz0,htazb,hyb'⟩ := hs
  have hys := disjoint_union_right.mpr ⟨hya,hyz⟩
  have he := joint_weight M dc hg hta htz haz hnt hat htz0
  have inner : avg T (q M ∅ T ∅) (q M ∅ Y (T ∪ (A ∪ Z))) = q M T Y (A ∪ Z) := by
    rw [ht] at hty hta htz hat htz0 hs he ⊢
    exact recover_outcome M dc hg hty hta htz hys haz hat htz0 hs he
  unfold value
  rw [Finset.union_assoc A Z B,Finset.union_comm Z B,
    average_treatment M dc hg hty hta htb htz hya hyb hyz hab hbz htazb hyb',
    Finset.union_left_comm A T Z,inner,he,
    avg_uncond M (disjoint_union_left.mpr ⟨hta.symm,htz.symm⟩) hys.symm]

end

theorem sufficient : Formula.SetSufficient F H := by
  apply sufficient_pruned
  intro hdo n G hG R t y hR h card M x
  let dc := hdo n card
  have hd := hR.disjoint
  rw [eval_value M R (hd 2 3 (by decide)) (hd 0 3 (by decide))]
  suffices value M (R 0) (R 1) (R 2) (R 3) = q M (R 0) (R 1) ∅ by
    rw [this,hR.treatment,hR.outcome,M.effect_eq_cond hG]
    rfl
  have via (S : Finset (Fin n)) (hS : S ⊆ R 2)
      (hs : W_1.HoldsSets G (isolateSet R 0 S) ∨ W_2.HoldsSets G (isolateSet R 0 S)) :
      value M (R 0) (R 1) (R 2) (R 3) = q M (R 0) (R 1) ∅ := by
    have sub : R 2 \ S ⊆ R 2 := sdiff_subset
    have ht := hd 0 2 (by decide)
    have hy := hd 1 2 (by decide)
    have hb := hd 3 2 (by decide)
    have e : value M (R 0) (R 1) (R 2 \ S ∪ S) (R 3) = q M (R 0) (R 1) ∅ := by
      rcases hs with hs | hs
      · exact via_case M dc hG (isolateSet R 0 S)
          (hd 0 1 (by decide)) (disjoint_of_subset_right sub ht)
          (hd 0 3 (by decide)) (disjoint_of_subset_right hS ht)
          (disjoint_of_subset_right sub hy) (hd 1 3 (by decide))
          (disjoint_of_subset_right hS hy) (disjoint_of_subset_left sub hb.symm)
          sdiff_disjoint (disjoint_of_subset_right hS hb) hs
      · exact via_second M dc hG (isolateSet R 0 S)
          (hd 0 1 (by decide)) (disjoint_of_subset_right sub ht)
          (hd 0 3 (by decide)) (disjoint_of_subset_right hS ht)
          (disjoint_of_subset_right sub hy) (hd 1 3 (by decide))
          (disjoint_of_subset_right hS hy) (disjoint_of_subset_left sub hb.symm)
          sdiff_disjoint (disjoint_of_subset_right hS hb) hR.treatment hs
    rwa [sdiff_union_of_subset hS] at e
  rcases h with h | ⟨S,hS,hs,_⟩ | ⟨S,hS,hs,_⟩
  · exact base_case M dc hG R hd h
  · exact via S hS (Or.inl hs)
  · exact via S hS (Or.inr hs)


end Aux11

section GraphFacts
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G H : Graph ι}
omit [Fintype ι] [DecidableEq ι] in
private theorem iter_sub {f g : Finset ι → Finset ι} {S R : Finset ι} (hs : S ⊆ R)
    (step : ∀ U W, U ⊆ W → f U ⊆ g W) (k : ℕ) : f^[k] S ⊆ g^[k] R := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact step _ _ ih

-- Starting from unconditional separation, deleting edges and moving some
-- endpoints into the conditioning set can only shrink the reachable set.
private theorem restrict_dir {X Y X' Y' Z : Finset ι} (h : DSepDir G X Y ∅)
    (hg : H.Sub G) (hx : X' ⊆ X) (hy : Y' ⊆ Y) (hz : Z ⊆ X ∪ Y) :
    DSepDir H X' Y' Z := by
  let A := ancestors H (X' ∪ Y' ∪ Z)
  let B := ancestors G (X ∪ Y ∪ ∅)
  have ha : A ⊆ B := by
    refine iter_sub ?_ ?_ _
    · rw [union_empty]
      exact union_subset (union_subset_union hx hy) hz
    intro U W hw j hj
    rcases mem_union.mp hj with h1 | h1
    · exact mem_union_left _ (hw h1)
    obtain ⟨i, hi, hj'⟩ := (mem_filter.mp h1).2
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hw hi, hg i hj'⟩)
  have hm : ∀ i j, moralAdj H A i j → moralAdj G B i j := by
    rintro i j ⟨hi, hj, e⟩
    refine ⟨ha hi, ha hj, ?_⟩
    rcases e with e | e | ⟨c, hc, ei, ej⟩
    · exact Or.inl (hg i e)
    · exact Or.inr (Or.inl (hg j e))
    · exact Or.inr (Or.inr ⟨c, ha hc, hg c ei, hg c ej⟩)
  unfold DSepDir at h ⊢
  simp only [sdiff_empty] at h
  refine Finset.disjoint_of_subset_right (sdiff_subset.trans hy)
    (Finset.disjoint_of_subset_left (iter_sub (sdiff_subset.trans hx) ?_ _) h)
  intro U W hw j hj
  rcases mem_union.mp hj with h1 | h1
  · exact mem_union_left _ (hw h1)
  obtain ⟨i, hi, hij⟩ := (mem_filter.mp h1).2.2
  exact mem_union_right _ (mem_filter.mpr
    ⟨mem_univ _, notMem_empty _, i, hw hi, hm i j hij⟩)

private theorem restrict_sep {X Y Y' Z : Finset ι} (h : DSep G X Y ∅)
    (hg : H.Sub G) (hy : Y' ⊆ Y) (hz : Z ⊆ Y) : DSep H X Y' Z :=
  ⟨restrict_dir h.1 hg (Subset.refl _) hy (hz.trans subset_union_right),
    restrict_dir h.2 hg hy (Subset.refl _) (hz.trans subset_union_left)⟩


end GraphFacts
section Algebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V)

noncomputable def numerator (T Y A B : Finset ι) (z : ∀ i, V i) : ℝ :=
  cond M.joint T (Y ∪ B) z * cond M.joint Y (A ∪ B) z
noncomputable def ratio (T Y A B : Finset ι) (z : ∀ i, V i) : ℝ :=
  numerator M T Y A B z / ∑ w ∈ off Y z, numerator M T Y A B w
noncomputable def value (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A T z * (cond M.joint B ∅ z * ratio M T Y A B z)

private theorem cond_pos (U K : Finset ι) (z : ∀ i, V i) :
    0 < cond M.joint U K z := div_pos (Aux12.joint_pos M _ _) (Aux12.joint_pos M _ _)

private theorem off_one (v : ι) (z : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ w ∈ off {v} z, f w = ∑ u : V v, f (Function.update z v u) := by
  simpa only [off_empty, sum_singleton, LawfulSingleton.insert_empty_eq] using
    sum_off_insert (notMem_empty v) z f

private theorem numerator_congr {T Y A B : Finset ι} {z w : ∀ i, V i}
    (h : ∀ i ∈ T ∪ (Y ∪ (A ∪ B)), w i = z i) :
    numerator M T Y A B w = numerator M T Y A B z := by
  unfold numerator
  rw [cond_congr M.joint T (Y ∪ B) (fun i hi => h i (by simp only [mem_union] at hi ⊢; tauto)),
    cond_congr M.joint Y (A ∪ B) (fun i hi => h i (by simp only [mem_union] at hi ⊢; tauto))]

private theorem ratio_congr_off {T A B S : Finset ι} {y : ι}
    (hs : Disjoint S (T ∪ ({y} ∪ (A ∪ B)))) {z w : ∀ i, V i}
    (hw : w ∈ off S z) : ratio M T {y} A B w = ratio M T {y} A B z := by
  have agree := Aux12.agree_off hw hs
  unfold ratio
  rw [numerator_congr M agree, off_one, off_one]
  congr 1
  apply sum_congr rfl
  intro u _
  apply numerator_congr
  intro i hi
  by_cases e : i = y
  · subst i; simp
  · simpa only [Function.update_of_ne e] using agree i hi

private theorem norm_bayes {T Y A B K : Finset ι}
    (hyt : Disjoint Y T) (hyk : Disjoint Y K)
    (h : ∀ z, numerator M T Y A B z =
      cond M.joint Y K z * cond M.joint T (Y ∪ K) z) (z : ∀ i, V i) :
    ratio M T Y A B z = cond M.joint Y (T ∪ K) z := by
  unfold ratio
  simp only [h]
  rw [Aux12.total_set M.joint hyt hyk z (fun w _ => Aux12.joint_pos M _ w)]
  rw [← Aux12.chain M.joint T Y K z (Aux12.joint_pos M _ _), union_comm T Y,
    Aux12.chain M.joint Y T K z (Aux12.joint_pos M _ _), mul_div_cancel_left₀ _ (cond_pos M T K z).ne']

variable (dc : DoCalculus ι V) (hg : Acyclic G)
include dc hg

private theorem ratio_full {T Y A B : Finset ι}
    (hta : Disjoint T A) (hty : Disjoint T Y) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hs : DSep G T A (B ∪ Y)) (z : ∀ i, V i) :
    ratio M T Y A B z = cond M.joint Y (T ∪ (A ∪ B)) z := by
  apply norm_bayes M hty.symm (disjoint_union_right.mpr ⟨hya,hyb⟩) _ z
  intro w
  have e := Aux12.markov M dc hg hta (disjoint_union_right.mpr ⟨htb,hty⟩)
    (disjoint_union_right.mpr ⟨hab,hya.symm⟩) hs w
  have ec : cond M.joint T (Y ∪ (A ∪ B)) w = cond M.joint T (Y ∪ B) w := by
    simpa only [union_assoc, union_left_comm, union_comm] using e
  unfold numerator
  rw [ec, mul_comm]

private theorem ratio_noA {T Y A B : Finset ι}
    (hty : Disjoint T Y) (hyb : Disjoint Y B) (hya : Disjoint Y A)
    (hab : Disjoint A B) (hs : DSep G Y A B) (z : ∀ i, V i) :
    ratio M T Y A B z = cond M.joint Y (T ∪ B) z := by
  apply norm_bayes M hty.symm hyb _ z
  intro w
  unfold numerator
  rw [Aux12.markov M dc hg hya hyb hab hs, mul_comm]

private theorem ratio_noY {T Y A B : Finset ι}
    (hty : Disjoint T Y) (htb : Disjoint T B) (hyb : Disjoint Y B)
    (hya : Disjoint Y A) (hs : DSep G T Y B) (z : ∀ i, V i) :
    ratio M T Y A B z = cond M.joint Y (A ∪ B) z := by
  have e (w : ∀ i, V i) : numerator M T Y A B w =
      cond M.joint T B w * cond M.joint Y (A ∪ B) w := by
    unfold numerator
    rw [Aux12.markov M dc hg hty htb hyb hs]
  unfold ratio
  simp only [e]
  have he (w) (hw : w ∈ off Y z) : cond M.joint T B w = cond M.joint T B z :=
    cond_congr M.joint T B (Aux12.agree_off hw (disjoint_union_right.mpr ⟨hty.symm,hyb⟩))
  simp_rw [Finset.sum_congr rfl (fun w hw => congrArg (fun v => v * cond M.joint Y (A ∪ B) w) (he w hw))]
  rw [← Finset.mul_sum, Aux12.normalized M (disjoint_union_right.mpr ⟨hya,hyb⟩),
    mul_one, mul_div_cancel_left₀ _ (cond_pos M T B z).ne']

end Algebra
section RemovalAlgebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus ι V) (hg : Acyclic G)

include dc hg

private theorem numerator_drop_A {T Y A B S : Finset ι}
    (hys : Disjoint Y S) (hyab : Disjoint Y (A ∪ B)) (hsab : Disjoint S (A ∪ B))
    (hs : DSep G Y S (A ∪ B)) (z : ∀ i, V i) :
    numerator M T Y (S ∪ A) B z = numerator M T Y A B z := by
  unfold numerator
  rw [union_assoc S A B, Aux12.markov M dc hg hys hyab hsab hs]

private theorem numerator_drop_B1 {T Y A B S : Finset ι}
    (hts : Disjoint T S) (htyb : Disjoint T (Y ∪ B)) (hsyb : Disjoint S (Y ∪ B))
    (hys : Disjoint Y S) (hyab : Disjoint Y (A ∪ B)) (hsab : Disjoint S (A ∪ B))
    (h1 : DSep G T S (B ∪ Y)) (h2 : DSep G Y S (A ∪ B)) (z : ∀ i, V i) :
    numerator M T Y A (S ∪ B) z = numerator M T Y A B z := by
  have et : cond M.joint T (Y ∪ (S ∪ B)) z = cond M.joint T (Y ∪ B) z := by
    simpa only [union_assoc, union_left_comm, union_comm] using
      Aux12.markov M dc hg hts htyb hsyb (by simpa only [union_comm] using h1) z
  have ey : cond M.joint Y (A ∪ (S ∪ B)) z = cond M.joint Y (A ∪ B) z := by
    simpa only [union_assoc, union_left_comm, union_comm] using
      Aux12.markov M dc hg hys hyab hsab h2 z
  simp only [numerator, et, ey]

private theorem numerator_drop_B2 {T Y A B S : Finset ι}
    (hsa : Disjoint S A) (hsby : Disjoint S (B ∪ Y)) (haby : Disjoint A (B ∪ Y))
    (hsy : Disjoint S Y) (hsbt : Disjoint S (B ∪ T)) (hybt : Disjoint Y (B ∪ T))
    (h1 : DSep G A S (B ∪ Y)) (h2 : DSep G Y S (B ∪ T)) (z : ∀ i, V i) :
    numerator M T Y A (S ∪ B) z * cond M.joint S (A ∪ B) z =
      numerator M T Y A B z * cond M.joint S (T ∪ B) z := by
  have e1 : cond M.joint S (Y ∪ (A ∪ B)) z = cond M.joint S (Y ∪ B) z := by
    simpa only [union_assoc, union_left_comm, union_comm] using
      Aux12.markov M dc hg hsa hsby haby h1.symm z
  have e2 : cond M.joint S (T ∪ (Y ∪ B)) z = cond M.joint S (T ∪ B) z := by
    simpa only [union_assoc, union_left_comm, union_comm] using
      Aux12.markov M dc hg hsy hsbt hybt h2.symm z
  have chain_swap (U W K : Finset ι) :
      cond M.joint U K z * cond M.joint W (U ∪ K) z =
      cond M.joint W K z * cond M.joint U (W ∪ K) z := by
    rw [← Aux12.chain M.joint W U K z (Aux12.joint_pos M _ _),
      union_comm W U, Aux12.chain M.joint U W K z (Aux12.joint_pos M _ _)]
  have c1 := chain_swap S Y (A ∪ B)
  have c2 := chain_swap S T (Y ∪ B)
  rw [e1] at c1
  rw [e2] at c2
  unfold numerator
  rw [union_left_comm A S B]
  calc
    _ = cond M.joint T (Y ∪ (S ∪ B)) z *
        (cond M.joint S (A ∪ B) z * cond M.joint Y (S ∪ (A ∪ B)) z) := by ring
    _ = cond M.joint T (Y ∪ (S ∪ B)) z *
        (cond M.joint Y (A ∪ B) z * cond M.joint S (Y ∪ B) z) := by rw [c1]
    _ = cond M.joint Y (A ∪ B) z *
        (cond M.joint S (Y ∪ B) z * cond M.joint T (S ∪ (Y ∪ B)) z) := by rw [union_left_comm Y S B]; ring
    _ = _ := by rw [c2]; ring

omit dc hg

private theorem norm_scale {y : ι} {T A B S : Finset ι}
    (hsy : Disjoint {y} (S ∪ (A ∪ (T ∪ B))))
    (h : ∀ z, numerator M T {y} A (S ∪ B) z * cond M.joint S (A ∪ B) z =
      numerator M T {y} A B z * cond M.joint S (T ∪ B) z) (z : ∀ i, V i) :
    ratio M T {y} A (S ∪ B) z = ratio M T {y} A B z := by
  have e (w : ∀ i, V i) : numerator M T {y} A (S ∪ B) w =
      numerator M T {y} A B w * (cond M.joint S (T ∪ B) w / cond M.joint S (A ∪ B) w) := by
    rw [← mul_div_assoc]
    exact (eq_div_iff (cond_pos M S (A ∪ B) w).ne').mpr (h w)
  have hc (w) (hw : w ∈ off {y} z) :
      cond M.joint S (T ∪ B) w / cond M.joint S (A ∪ B) w =
      cond M.joint S (T ∪ B) z / cond M.joint S (A ∪ B) z := by
    have ha := Aux12.agree_off hw hsy
    rw [cond_congr M.joint S (T ∪ B) (fun i hi => ha i (by simp only [mem_union] at hi ⊢; tauto)),
      cond_congr M.joint S (A ∪ B) (fun i hi => ha i (by simp only [mem_union] at hi ⊢; tauto))]
  unfold ratio
  simp only [e]
  have he := sum_congr (s₁ := off {y} z) (s₂ := off {y} z) rfl
    (fun w hw => congrArg (fun u => numerator M T {y} A B w * u) (hc w hw))
  rw [he, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (div_pos (cond_pos M S (T ∪ B) z) (cond_pos M S (A ∪ B) z)).ne'

private theorem drop_weight {S A U B W : Finset ι}
    (hsa : Disjoint S (A ∪ U)) (hsb : Disjoint S (B ∪ W)) (hsab : Disjoint S (A ∪ B))
    (f : (∀ i, V i) → ℝ) (hf : ∀ z w, w ∈ off S z → f w = f z) (x : ∀ i, V i) :
    (∑ z ∈ off ((S ∪ A) ∪ B) x, cond M.joint (S ∪ A) U z * (cond M.joint B W z * f z)) =
      ∑ z ∈ off (A ∪ B) x, cond M.joint A U z * (cond M.joint B W z * f z) := by
  rw [union_assoc S A B, Aux12.split_sum hsab]
  apply sum_congr rfl
  intro z _
  have he (w) (hw : w ∈ off S z) :
      cond M.joint (S ∪ A) U w * (cond M.joint B W w * f w) =
      cond M.joint S (A ∪ U) w * (cond M.joint A U z * (cond M.joint B W z * f z)) := by
    rw [Aux12.chain M.joint S A U w (Aux12.joint_pos M _ _),
      cond_congr M.joint A U (Aux12.agree_off hw hsa),
      cond_congr M.joint B W (Aux12.agree_off hw hsb), hf z w hw]
    ring
  rw [sum_congr rfl he, ← Finset.sum_mul, Aux12.normalized M hsa z, one_mul]
end RemovalAlgebra
section Bound
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hg : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem eval_value (R : Fin 4 → Finset (Fin n)) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = value M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, SetFormula.eval_div, biUnion_insert, singleton_biUnion,
    biUnion_empty, value, ratio, numerator, off, union_empty, union_comm (R 1) (R 3)]

private theorem regroup_id (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  exact Aux13.regroup_id R

private theorem value_drop_A {T A B S : Finset (Fin n)}
    (hsa : Disjoint S (A ∪ T)) (hsb : Disjoint S B)
    (hsy : Disjoint S {y})
    (he : ∀ z, ratio M T {y} (S ∪ A) B z = ratio M T {y} A B z)
    (x : ∀ i, V i) : value M T {y} (S ∪ A) B x = value M T {y} A B x := by
  simp only [value, he]
  exact drop_weight M hsa (by simpa only [union_empty] using hsb)
    (disjoint_union_right.mpr ⟨(disjoint_union_right.mp hsa).1,hsb⟩)
    _ (fun z w hw => ratio_congr_off M (by
      simp only [disjoint_union_right] at hsa ⊢
      exact ⟨hsa.2,hsy,hsa.1,hsb⟩) hw) x

private theorem value_drop_B {T A B S : Finset (Fin n)}
    (hsa : Disjoint S (A ∪ T)) (hsb : Disjoint S B)
    (hsy : Disjoint S {y})
    (he : ∀ z, ratio M T {y} A (S ∪ B) z = ratio M T {y} A B z)
    (x : ∀ i, V i) : value M T {y} A (S ∪ B) x = value M T {y} A B x := by
  unfold value
  simp only [he]
  simp_rw [union_comm A (S ∪ B), union_comm A B, mul_left_comm (cond M.joint A T _)]
  exact drop_weight M (by simpa only [union_empty] using hsb) hsa
    (disjoint_union_right.mpr ⟨hsb,(disjoint_union_right.mp hsa).1⟩)
    _ (fun z w hw => ratio_congr_off M (by
      simp only [disjoint_union_right] at hsa ⊢
      exact ⟨hsa.2,hsy,hsa.1,hsb⟩) hw) x

include dc hg in
private theorem to12 (hR : Binding (k := 2) R t y) (hw : W_1.HoldsSets G R)
    (x : ∀ i, V i) : (F.bindSets R).eval M.joint x = (Aux12.F.bindSets R).eval M.joint x := by
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  rw [eval_value, Aux12.eval_average]
  unfold value Aux12.average
  apply sum_congr rfl
  intro z _
  rw [ratio_full M dc hg (hR.disjoint 0 2 (by decide)) (hR.disjoint 0 1 (by decide))
    (hR.disjoint 0 3 (by decide)) (hR.disjoint 1 2 (by decide))
    (hR.disjoint 1 3 (by decide)) (hR.disjoint 2 3 (by decide)) hw]
  simp only [union_empty, empty_union, union_assoc, union_left_comm, union_comm]

include dc hg in
private theorem reduce_B (hR : Binding (k := 2) R t y)
    (hw : DSep G (R 1) (R 2) (R 3)) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x =
      ∑ z ∈ off (R 3) x, cond M.joint (R 3) ∅ z * cond M.joint (R 1) (R 0 ∪ R 3) z := by
  rw [eval_value]
  have he (z) := ratio_noA M dc hg (hR.disjoint 0 1 (by decide))
    (hR.disjoint 1 3 (by decide)) (hR.disjoint 1 2 (by decide))
    (hR.disjoint 2 3 (by decide)) hw z
  simp only [value, he]
  have hd := drop_weight M (S := R 2) (A := ∅) (U := R 0) (B := R 3) (W := ∅)
    (by simpa only [empty_union] using hR.disjoint 2 0 (by decide))
    (by simpa only [union_empty] using hR.disjoint 2 3 (by decide))
    (by simpa only [empty_union] using hR.disjoint 2 3 (by decide))
    (fun z => cond M.joint (R 1) (R 0 ∪ R 3) z)
    (fun z w hw => cond_congr _ _ _ (Aux12.agree_off hw (by
      simp only [disjoint_union_right]
      exact ⟨hR.disjoint 2 1 (by decide),hR.disjoint 2 0 (by decide),hR.disjoint 2 3 (by decide)⟩))) x
  simp only [union_empty, empty_union] at hd
  rw [hd]
  apply sum_congr rfl
  intro z _
  have e : cond M.joint ∅ (R 0) z = 1 := by
    rw [cond, empty_union, div_self (Aux12.joint_pos M _ _).ne']
  rw [e, one_mul]

include dc hg in
private theorem to13 (hR : Binding (k := 2) R t y) (hw : W_2.HoldsSets G R)
    (x : ∀ i, V i) : (F.bindSets R).eval M.joint x =
      (Aux13.F.bindSets (regroup ![[0], [1], [3], []] R)).eval M.joint x := by
  have hs : DSep G (R 1) (R 2) (R 3) := by
    simpa only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] using hw
  rw [reduce_B M dc hg hR hs, Aux13.eval_average]
  simp only [Aux13.average, regroup, roleUnion, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
    biUnion_empty, union_empty, empty_union, off_empty, sum_singleton]
  apply sum_congr rfl
  intro z _
  have he : cond M.joint ∅ ∅ z = 1 := by
    rw [cond, empty_union, div_self (Aux12.joint_pos M ∅ z).ne']
  rw [he, one_mul]

include dc hg in
private theorem to11 (hR : Binding (k := 2) R t y) (hw : W_3.HoldsSets G R)
    (x : ∀ i, V i) : (F.bindSets R).eval M.joint x = (Aux11.F.bindSets R).eval M.joint x := by
  have hs : DSep G (R 0) (R 1) (R 3) := by
    simpa only [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] using hw
  rw [eval_value]
  simp only [Aux11.F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, biUnion_empty, singleton_biUnion, union_empty]
  unfold value
  exact sum_congr rfl fun z _ => by
    rw [ratio_noY M dc hg (hR.disjoint 0 1 (by decide)) (hR.disjoint 0 3 (by decide))
      (hR.disjoint 1 3 (by decide)) (hR.disjoint 1 2 (by decide)) hs]

include dc hg in
private theorem base_case (hR : Binding (k := 2) R t y) (hc : C.HoldsSets G R)
    (x : ∀ i, V i) : (F.bindSets R).eval M.joint x = M.effect t y x := by
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
    hR.treatment, hR.outcome, mem_singleton, exists_eq_left] at hc
  have hyt : Disjoint ({y} : Finset (Fin n)) {t} := by
    simpa only [hR.treatment,hR.outcome] using hR.disjoint 1 0 (by decide)
  have hyb : Disjoint {y} (R 3) := by simpa only [hR.outcome] using hR.disjoint 1 3 (by decide)
  have htb : Disjoint {t} (R 3) := by simpa only [hR.treatment] using hR.disjoint 0 3 (by decide)
  rcases hc with ⟨ha,hn,hs⟩ | ⟨ht,ha,hn,hs⟩ | ⟨ht,hb,hs⟩ | hs
  · rw [reduce_B M dc hg hR (by simpa only [hR.outcome] using ha.symm),hR.treatment,hR.outcome]
    exact Aux12.adjust M dc hg hyt hyb htb hn hs x
  · have ht' : W_1.HoldsSets G R := by
      simpa only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
        hR.treatment,hR.outcome] using ht
    rw [to12 M dc hg hR ht']
    apply Aux12.base_case M dc hg hR _ x
    simp only [Aux12.C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
      hR.treatment,hR.outcome, mem_singleton, exists_eq_left]
    exact Or.inr (Or.inl ⟨hn,hs,ha⟩)
  · have ht' : W_1.HoldsSets G R := by
      simpa only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
        hR.treatment,hR.outcome] using ht
    rw [to12 M dc hg hR ht']
    apply Aux12.base_case M dc hg hR _ x
    simp only [Aux12.C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
      hR.treatment,hR.outcome, mem_singleton, exists_eq_left]
    exact Or.inl ⟨hs,hb.symm⟩
  · have sub : G.Sub G := fun _ => Subset.rfl
    have cut : (bar G {t}).Sub G := fun i => by unfold bar; split <;> simp
    have ha : DSep G {y} (R 2) (R 3) := restrict_sep hs sub (subset_union_left.trans subset_union_right)
      (subset_union_right.trans subset_union_right)
    have ht : DSep G {y} {t} (R 3) := restrict_sep hs sub subset_union_left
      (subset_union_right.trans subset_union_right)
    have hd : DSep (bar G {t}) {y} {t} ∅ := restrict_sep hs cut (by simp) (by simp)
    rw [reduce_B M dc hg hR (by simpa only [hR.outcome] using ha),hR.treatment,hR.outcome]
    have e (z) : cond M.joint {y} ({t} ∪ R 3) z = cond M.joint {y} (R 3) z :=
      Aux12.markov M dc hg hyt hyb htb ht z
    simp_rw [e]
    have et := Aux12.total_set M.joint hyb.symm (disjoint_empty_right _) x
      (fun z _ => Aux12.joint_pos M _ z)
    rw [union_empty] at et
    rw [et]
    rw [M.effect_eq_cond hg]
    symm
    simpa only [Model.doJoint_empty, empty_union] using
      dc.rule3 G hg M ∅ {y} {t} ∅ x x (fun _ _ => rfl) (by simp) (by simp)
        (by simp) hyt (by simp) (by simp) (by simpa using hd)

end Bound
section Finish
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hg : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

include dc hg in
private theorem removal (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (hd : (D i).HoldsSets G (isolateRole R i v))
    (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  let P := remove R i v
  have hp : Binding (k := 2) P t y := Aux12.binding_remove hR i v
  have hs : ∀ j, Disjoint {v} (P j) := Aux12.isolated_disjoint hR hv
  have orig (j : Fin 4) (hj : j ≠ i.succ.succ) : R j = P j := by
    unfold P remove
    rw [Function.update_of_ne hj]
  have restore : R i.succ.succ = {v} ∪ P i.succ.succ := by
    unfold P remove
    rw [Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  rw [eval_value, eval_value, orig 1 (Aux12.outcome_ne i), orig 0 (Aux12.treatment_ne i)]
  change value M (P 0) (P 1) (R 2) (R 3) x = value M (P 0) (P 1) (P 2) (P 3) x
  rw [hp.outcome]
  have hsa : Disjoint {v} (P 2 ∪ P 0) := disjoint_union_right.mpr ⟨hs 2,hs 0⟩
  have hsy : Disjoint ({v} : Finset (Fin n)) ({y} : Finset (Fin n)) := by simpa only [hp.outcome] using hs 1
  have hyab : Disjoint {y} (P 2 ∪ P 3) := by
    rw [← hp.outcome]
    exact disjoint_union_right.mpr ⟨hp.disjoint 1 2 (by decide),hp.disjoint 1 3 (by decide)⟩
  have hsab : Disjoint {v} (P 2 ∪ P 3) := disjoint_union_right.mpr ⟨hs 2,hs 3⟩
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · change R 2 = {v} ∪ P 2 at restore
    rw [restore, orig 3 (by decide)]
    simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    change DSep G (P 1) {v} (P 2 ∪ P 3) at hd
    rw [hp.outcome] at hd
    apply value_drop_A M hsa (hs 3) hsy _ x
    intro z
    have e := numerator_drop_A M dc hg (T := P 0) hsy.symm hyab hsab hd
    simp only [ratio,e]
  · change R 3 = {v} ∪ P 3 at restore
    rw [restore, orig 2 (by decide)]
    simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    change (DSep G (P 0) {v} (P 3 ∪ P 1) ∧ DSep G (P 1) {v} (P 2 ∪ P 3)) ∨
      (DSep G (P 2) {v} (P 3 ∪ P 1) ∧ DSep G (P 1) {v} (P 3 ∪ P 0)) at hd
    rw [hp.outcome] at hd
    apply value_drop_B M hsa (hs 3) hsy _ x
    intro z
    rcases hd with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have e := numerator_drop_B1 M dc hg (T := P 0) (A := P 2) (B := P 3)
        (hs 0).symm
        (disjoint_union_right.mpr ⟨by simpa only [hp.outcome] using hp.disjoint 0 1 (by decide),hp.disjoint 0 3 (by decide)⟩)
        (disjoint_union_right.mpr ⟨hsy,hs 3⟩) hsy.symm hyab hsab h1 h2
      simp only [ratio,e]
    · apply norm_scale M _ _ z
      · rw [← hp.outcome]
        simp only [disjoint_union_right]
        exact ⟨(hs 1).symm,hp.disjoint 1 2 (by decide),hp.disjoint 1 0 (by decide),hp.disjoint 1 3 (by decide)⟩
      · intro w
        exact numerator_drop_B2 M dc hg (hs 2)
          (disjoint_union_right.mpr ⟨hs 3,hsy⟩)
          (disjoint_union_right.mpr ⟨hp.disjoint 2 3 (by decide),by simpa only [hp.outcome] using hp.disjoint 2 1 (by decide)⟩)
          hsy (disjoint_union_right.mpr ⟨hs 3,hs 0⟩)
          (by rw [← hp.outcome]; exact disjoint_union_right.mpr ⟨hp.disjoint 1 3 (by decide),hp.disjoint 1 0 (by decide)⟩)
          h1 h2 w

private theorem regroup_B_binding (hR : Binding (k := 2) R t y) :
    Binding (k := 2) (regroup ![[0],[1],[3],[]] R) t y := by
  let Q : Fin 4 → Finset (Fin n) := regroup ![[0],[1],[3],[]] R
  have q0 : Q 0 = R 0 := by simp [Q,regroup,roleUnion]
  have q1 : Q 1 = R 1 := by simp [Q,regroup,roleUnion]
  have q2 : Q 2 = R 3 := by simp [Q,regroup,roleUnion]
  have q3 : Q 3 = ∅ := by simp [Q,regroup,roleUnion]
  change Binding (k := 2) Q t y
  refine ⟨q0.trans hR.treatment,q1.trans hR.outcome,?_⟩
  change ∀ i j : Fin 4, i ≠ j → Disjoint (Q i) (Q j)
  intro i j hij
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl <;>
    simp only [q0,q1,q2,q3] <;> first
    | exact (hij rfl).elim
    | exact disjoint_empty_left _
    | exact disjoint_empty_right _
    | exact hR.disjoint _ _ (by decide)
end Finish

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hg R t y hR hc card M x
  unfold H at hc
  induction hc with
  | base R hc =>
    rcases hc with hc | ⟨hw,hs⟩ | ⟨hw,hs⟩ | ⟨hw,hs⟩
    · exact base_case M (dc n card) hg hR hc x
    · rw [regroup_id] at hs
      rw [to12 M (dc n card) hg hR hw]
      exact Aux12.sufficient dc n G hg R t y hR hs card M x
    · rw [to13 M (dc n card) hg hR hw]
      exact Aux13.sufficient dc n G hg _ t y (regroup_B_binding hR) hs card M x
    · rw [regroup_id] at hs
      rw [to11 M (dc n card) hg hR hw]
      exact Aux11.sufficient dc n G hg R t y hR hs card M x
  | step R i v hv hd _ ih =>
    rw [removal M (dc n card) hg hR i v hv hd x]
    exact ih (Aux12.binding_remove hR i v)

end IdTheory.Discovered.Shape61

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape61.F IdTheory.Discovered.Shape61.H :=
  IdTheory.Discovered.Shape61.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape61.F IdTheory.Discovered.Shape61.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape61.sufficient

#print axioms IdTheory.Discovered.Shape61.sufficient
