import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetPart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

namespace IdTheory.Discovered.Shape60

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b) P(t | a, b, y) P(y | a))) / ((sum_{b, y} P(b) P(t | a, b, y) P(y | a)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 ∅) (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})))) (.sum {1, 3} (.mul (.prob 3 ∅) (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ (({T} ⊥ {B} | {A, Y} in G) ∧ ((¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {T} in G))))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [1] [2, 3])) (.and (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.or (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [2] [0])))))

/-- When a variable `C` may be removed, from A: ((({T} ⊥ {C} | {A, B, Y} in G) ∧ ({Y} ⊥ {C} | {A} in G)) ∨ (({B} ⊥ {C} | {A, Y} in G) ∧ ({B, Y} ⊥ {C} | {A, T} in G))); from B: (({T} ⊥ {C} | {A, B, Y} in G) ∨ ({A, Y} ⊥ {C} | {B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3, 1]) (.dsep ⟨[], []⟩ [1] [4] [2])) (.and (.dsep ⟨[], []⟩ [3] [4] [2, 1]) (.dsep ⟨[], []⟩ [3, 1] [4] [2, 0]))), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3, 1]) (.dsep ⟨[], []⟩ [2, 1] [4] [3]))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): (({T} ⊥ {B} | {A, Y} in G) ∨ ({B} ⊥ {A, Y} | {} in G)). -/
def W_1 : Crit 4 := (.or (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.dsep ⟨[], []⟩ [3] [2, 1] []))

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

/-- A step to Σ_{a, b} P(a | b) P(b) [[P(t | b, y) P(y | a, b)] / [Σ_{y'} P(t | b, y') P(y' | a, b)]]: (({T} ⊥ {C} | {A, B, Y} in G) ∧ (({T} ⊥ {B} | {A, Y} in G) ∨ ({B} ⊥ {A, Y} | {} in G))). -/
def W_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3, 1]) (.or (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.dsep ⟨[], []⟩ [3] [2, 1] [])))

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {B} in G)) ∨ (({Y} ⊥ {A} | {B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({Y} ⊥ {A} | {B} in G) ∧ (T ∈ An(B) in G) ∧ ({Y} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T]))). -/
def C_2 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [1] [3])) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.and (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], []⟩ [1] [3] [0]) (.dsep ⟨[], [0]⟩ [0] [1] []))))))

/-- Its removals: ({Y} ⊥ {C} | {A, B} in G); ((({T} ⊥ {C} | {B, Y} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({A} ⊥ {C} | {B, Y} in G) ∧ ({Y} ⊥ {C} | {B, T} in G))). -/
def D_2 : Fin 2 → Crit 5 := ![(.dsep ⟨[], []⟩ [1] [4] [2, 3]), (.or (.and (.dsep ⟨[], []⟩ [0] [4] [3, 1]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.and (.dsep ⟨[], []⟩ [2] [4] [3, 1]) (.dsep ⟨[], []⟩ [1] [4] [3, 0])))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): ({T} ⊥ {A} | {B, Y} in G). -/
def W_2_1 : Crit 4 := (.dsep ⟨[], []⟩ [0] [2] [3, 1])

/-- Its criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({Y} ⊥ {T} | {A} in G[under T])) ∨ (({Y} ⊥ {A} | {T, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T])) ∨ (({A} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {A, B} in G[under T]))). -/
def C_2_1 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [1] [0] [2]))) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [3]))) (.and (.dsep ⟨[], []⟩ [2] [3] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3])))))))

/-- Its removals: (({T, B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_2_1_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: (¬(T ∈ An(Y) in G) ∧ ¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_2_1_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_2_1_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the effect: P(y | a, b, do(t)) averaged: ({T} ⊥ {Y} | {A, B} in G[under T]). -/
def W_2_1_2 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_2_1_2 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: ((({C} ⊥ {B} | {A} in G[bar T]) ∧ (¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])); ((({C} ⊥ {A} | {B} in G[bar T]) ∧ (¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])). -/
def D_2_1_2 : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[0], []⟩ [4] [3] [2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3])), (.or (.and (.dsep ⟨[0], []⟩ [4] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_2_1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2_1.sets
    (GraphCond.or (GraphCond.viaWhole W_2_1_1 ![[0], [1], [2], [3]] (C_2_1_1.pruned D_2_1_1))
    (GraphCond.viaWhole W_2_1_2 ![[0], [1], [2], [3]] (C_2_1_2.pruned D_2_1_2)))) D_2_1

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): ({Y} ⊥ {A} | {B} in G). -/
def W_2_2 : Crit 4 := (.dsep ⟨[], []⟩ [1] [2] [3])

/-- Its criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({Y} ⊥ {T} | {A} in G[under T])) ∨ (({Y} ⊥ {A} | {T, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T])) ∨ (({A} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {A, B} in G[under T]))). -/
def C_2_2 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [1] [0] [2]))) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [3]))) (.and (.dsep ⟨[], []⟩ [2] [3] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3])))))))

/-- Its removals: (({T, B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_2_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_2_2_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: (¬(T ∈ An(Y) in G) ∧ ¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_2_2_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_2_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the effect: P(y | a, b, do(t)) averaged: ({T} ⊥ {Y} | {A, B} in G[under T]). -/
def W_2_2_2 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_2_2_2 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: ((({C} ⊥ {B} | {A} in G[bar T]) ∧ (¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])); ((({C} ⊥ {A} | {B} in G[bar T]) ∧ (¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])). -/
def D_2_2_2 : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[0], []⟩ [4] [3] [2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3])), (.or (.and (.dsep ⟨[0], []⟩ [4] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_2_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2_2.sets
    (GraphCond.or (GraphCond.viaWhole W_2_2_1 ![[0], [1], [2], [3]] (C_2_2_1.pruned D_2_2_1))
    (GraphCond.viaWhole W_2_2_2 ![[0], [1], [2], [3]] (C_2_2_2.pruned D_2_2_2)))) D_2_2

/-- After removals, the criterion or one of the steps holds. -/
def H_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2.sets
    (GraphCond.or (GraphCond.viaWhole W_2_1 ![[0], [1], [2, 3], []] H_2_1)
    (GraphCond.viaWhole W_2_2 ![[0], [1], [3], []] H_2_2))) D_2

/-- A step to Σ_{a} P(a) [[Σ_{b} P(b) P(t | a, b) P(y | a, b, t)] / [Σ_{b, y'} P(b) P(t | a, b) P(y' | a, b, t)]]: ({Y} ⊥ {B} | {A} in G). -/
def W_3 : Crit 4 := (.dsep ⟨[], []⟩ [1] [3] [2])

/-- Its criterion: false. -/
def C_3 : Crit 4 := .ff

/-- Its removals: (({T, Y} ⊥ {C} | {A, B} in G) ∨ ({C} ⊥ {T, B} | {A} in G)); (({T, Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_3 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 1] [4] [2, 3]) (.dsep ⟨[], []⟩ [4] [0, 3] [2])), (.or (.dsep ⟨[], []⟩ [0, 1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the ratio with P(t, y | c, b, do(a)) in the place of P(t, y | a, c, b): ({A} ⊥ {T, Y} | {B, C} in G[under A]). -/
def W_3_1 : Crit 5 := (.dsep ⟨[], [2]⟩ [2] [0, 1] [3, 4])

/-- Its criterion: false. -/
def C_3_1 : Crit 5 := .ff

/-- Its removals: false; false; (({T, Y} ⊥ {D} | {A, B, C} in G[bar A]) ∨ (for some part E of A: ((({D} ⊥ {E} | {C} in G) ∧ ¬(A ∈ An(C) in G) ∧ ({D} ⊥ {A} | {C} in G[bar A])) ∧ ({D} ⊥ {B} | {A, C, E} in G[bar A,E])))). -/
def D_3_1 : Fin 3 → GraphCond 6 := ![(Crit.sets (.ff : Crit 6)),
  (Crit.sets (.ff : Crit 6)),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2], []⟩ [0, 1] [5] [2, 3, 4]) : Crit 6))
    (GraphCond.somePart 0 (.and (.and (.dsep ⟨[], []⟩ [5] [6] [4]) (.and (.not (.anc ⟨[], []⟩ 2 4)) (.dsep ⟨[2], []⟩ [5] [2] [4]))) (.dsep ⟨[2, 6], []⟩ [5] [3] [2, 4, 6]))))]

/-- A step to P(y | c, b, do(a, t)) averaged over P(a, c) P(b): (({T} ⊥ {Y} | {A, B, C, D} in G[bar A; under T]) ∧ ({T} ⊥ {C} | {A, B, D} in G[bar A]) ∧ ({Y} ⊥ {D} | {A, B, C, T} in G[bar A,T]) ∧ ({C} ⊥ {D} | {} in G)). -/
def W_3_1_1 : Crit 6 := (.and (.dsep ⟨[2], [0]⟩ [0] [1] [2, 3, 4, 5]) (.and (.dsep ⟨[2], []⟩ [0] [4] [2, 3, 5]) (.and (.dsep ⟨[2, 0], []⟩ [1] [5] [2, 3, 4, 0]) (.dsep ⟨[], []⟩ [4] [5] []))))

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G) ∧ ¬(C ∈ An(C) in G)). -/
def C_3_1_1 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.not (.anc ⟨[], []⟩ 3 3)) (.not (.anc ⟨[], []⟩ 4 4))))

/-- Its removals: (((¬(D ∈ An(B) in G) ∧ ¬(D ∈ An(C) in G)) ∧ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T,D])) ∨ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T])); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (({D} ⊥ {A} | {B} in G[under A]) ∧ ((¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(D) in G)) ∨ ({D} ⊥ {T} | {A, B} in G[bar A])) ∧ ({D} ⊥ {C} | {A, B, T} in G[bar A,T]))); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (for some part E of A: ((({D} ⊥ {E} | {C} in G) ∧ ¬(A ∈ An(C) in G) ∧ ({D} ⊥ {A} | {C} in G[bar A])) ∧ ((¬(T ∈ An(C) in G) ∧ ¬(T ∈ An(D) in G)) ∨ ({D} ⊥ {T} | {A, C, E} in G[bar A,E])) ∧ ({D} ⊥ {B} | {A, C, E, T} in G[bar A,E,T])))). -/
def D_3_1_1 : Fin 3 → GraphCond 6 := ![(GraphCond.or (Crit.sets ((.and (.and (.not (.anc ⟨[], []⟩ 5 3)) (.not (.anc ⟨[], []⟩ 5 4))) (.dsep ⟨[2, 0, 5], []⟩ [1] [5] [0, 2, 3, 4])) : Crit 6))
    (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (Crit.sets ((.and (.dsep ⟨[], [2]⟩ [5] [2] [3]) (.and (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 5))) (.dsep ⟨[2], []⟩ [5] [0] [2, 3])) (.dsep ⟨[2, 0], []⟩ [5] [4] [2, 3, 0]))) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (GraphCond.somePart 0 (.and (.and (.dsep ⟨[], []⟩ [5] [6] [4]) (.and (.not (.anc ⟨[], []⟩ 2 4)) (.dsep ⟨[2], []⟩ [5] [2] [4]))) (.and (.or (.and (.not (.anc ⟨[], []⟩ 0 4)) (.not (.anc ⟨[], []⟩ 0 5))) (.dsep ⟨[2, 6], []⟩ [5] [0] [2, 4, 6])) (.dsep ⟨[2, 6, 0], []⟩ [5] [3] [2, 4, 6, 0])))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_3_1 : GraphCond 5 := GraphCond.PrunedBy
  (GraphCond.or C_3_1.sets
    (GraphCond.via 2 W_3_1_1 ![[0], [1], [2], [3], [4]] (GraphCond.PrunedBy C_3_1_1.sets D_3_1_1))) D_3_1

/-- After removals, the criterion or one of the steps holds. -/
def H_3 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_3.sets
    (GraphCond.via 0 W_3_1 ![[0], [1], [2], [4], [3]] H_3_1)) D_3

/-- A step to q(t | a, y) = sum_b P(b) P(t | a, b, y, do(c)), constant in y: (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {C} | {A, B, Y} in G[under C])). -/
def W_4 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], [4]⟩ [0] [4] [2, 3, 1]))

/-- Its criterion: (({T} ⊥ {Y, B} | {A, C} in G[bar C]) ∨ ({T} ⊥ {Y} | {A, B, C} in G[bar C])). -/
def C_4 : Crit 5 := (.or (.dsep ⟨[4], []⟩ [0] [1, 3] [2, 4]) (.dsep ⟨[4], []⟩ [0] [1] [2, 3, 4]))

/-- Its removals: ({T} ⊥ {D} | {A, B, Y, C} in G[bar C]); (({T} ⊥ {D} | {A, B, Y, C} in G[bar C]) ∨ (for some part E of C: (({D} ⊥ {C} | {B} in G) ∧ ({D} ⊥ {C} | {B} in G[under C]) ∧ ¬(E ∈ An(B) in G[bar C]) ∧ ({D} ⊥ {E} | {B, C} in G[bar C,E]) ∧ ({D} ⊥ {A, Y} | {B, C, E} in G[bar C,E])))); false. -/
def D_4 : Fin 3 → GraphCond 6 := ![(Crit.sets ((.dsep ⟨[4], []⟩ [0] [5] [2, 3, 1, 4]) : Crit 6)),
  (GraphCond.or (Crit.sets ((.dsep ⟨[4], []⟩ [0] [5] [2, 3, 1, 4]) : Crit 6))
    (GraphCond.somePart 2 (.and (.dsep ⟨[], []⟩ [5] [4] [3]) (.and (.dsep ⟨[], [4]⟩ [5] [4] [3]) (.and (.not (.anc ⟨[4], []⟩ 6 3)) (.and (.dsep ⟨[4, 6], []⟩ [5] [6] [3, 4]) (.dsep ⟨[4, 6], []⟩ [5] [2, 1] [3, 4, 6]))))))),
  (Crit.sets (.ff : Crit 6))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], []] H_1)
    (GraphCond.or (GraphCond.via 0 W_2 ![[0], [1], [4], [2]] H_2)
    (GraphCond.or (GraphCond.viaWhole W_3 ![[0], [1], [2], [3]] H_3)
    (GraphCond.via 0 W_4 ![[0], [1], [2], [3], [4]] (GraphCond.PrunedBy C_4.sets D_4)))))) D
namespace Aux62
open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b) (P(t | b, y) P(y | a, b)) / ((sum_{y} P(t | b, y) P(y | a, b)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 3}) (.prob 1 {2, 3})) (.sum {1} (.mul (.prob 0 {1, 3}) (.prob 1 {2, 3})))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {B} in G)) ∨ (({Y} ⊥ {A} | {B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({Y} ⊥ {A} | {B} in G) ∧ (T ∈ An(B) in G) ∧ ({Y} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [1] [3])) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.and (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], []⟩ [1] [3] [0]) (.dsep ⟨[], [0]⟩ [0] [1] []))))))

/-- When a variable `C` may be removed, from A: ({Y} ⊥ {C} | {A, B} in G); from B: ((({T} ⊥ {C} | {B, Y} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({A} ⊥ {C} | {B, Y} in G) ∧ ({Y} ⊥ {C} | {B, T} in G))). -/
def D : Fin 2 → Crit 5 := ![(.dsep ⟨[], []⟩ [1] [4] [2, 3]), (.or (.and (.dsep ⟨[], []⟩ [0] [4] [3, 1]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.and (.dsep ⟨[], []⟩ [2] [4] [3, 1]) (.dsep ⟨[], []⟩ [1] [4] [3, 0])))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): ({T} ⊥ {A} | {B, Y} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [0] [2] [3, 1])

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

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2, 3], []] H_1)
    (GraphCond.viaWhole W_2 ![[0], [1], [3], []] H_2))) D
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

open Aux13 (split_sum sum_marg_set agree_off chain total_set joint_pos normalized markov unchanged observe adjust binding_remove isolated_disjoint)

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

noncomputable def norm (Y : Finset ι) (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) : ℝ :=
  f x / ∑ z ∈ off Y x, f z

noncomputable def weight (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  cond M.joint T (Y ∪ B) x * cond M.joint Y (A ∪ B) x

noncomputable def ratio (T Y A B : Finset ι) : (∀ i, V i) → ℝ :=
  norm Y (weight M T Y A B)

noncomputable def average (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A B z * (cond M.joint B ∅ z * ratio M T Y A B z)

theorem cond_pos (S K : Finset ι) (x : ∀ i, V i) :
    0 < cond M.joint S K x := div_pos (joint_pos M _ _) (joint_pos M _ _)

theorem norm_scale {Y : Finset ι} {f g c : (∀ i, V i) → ℝ}
    (he : ∀ z, f z = c z * g z) (hp : ∀ z, c z ≠ 0)
    (hc : ∀ x z, z ∈ off Y x → c z = c x) : norm Y f = norm Y g := by
  funext x
  unfold norm
  rw [he x]
  have hs : (∑ z ∈ off Y x, f z) = c x * ∑ z ∈ off Y x, g z := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun z hz => by rw [he z, hc x z hz]
  rw [hs, mul_div_mul_left _ _ (hp x)]

theorem normalize_weight {T Y A B K : Finset ι}
    (hyt : Disjoint Y T) (hyb : Disjoint Y B) (hyk : Disjoint Y K)
    (he : ∀ z, weight M T Y A B z = cond M.joint T B z * cond M.joint Y K z) :
    ratio M T Y A B = cond M.joint Y K := by
  unfold ratio
  rw [norm_scale he (fun z => (cond_pos M T B z).ne') (fun x z hz =>
    cond_congr _ _ _ (agree_off hz (disjoint_union_right.mpr ⟨hyt, hyb⟩)))]
  funext x
  rw [norm, normalized M hyk, div_one]

theorem bayes (S Y B : Finset ι) (z : ∀ i, V i) :
    cond M.joint S (Y ∪ B) z * cond M.joint Y B z =
      cond M.joint Y (S ∪ B) z * cond M.joint S B z := by
  calc
    _ = cond M.joint (S ∪ Y) B z := by
      rw [chain M.joint S Y B z (joint_pos M _ _), mul_comm]
    _ = _ := by
      rw [union_comm S Y, chain M.joint Y S B z (joint_pos M _ _), mul_comm]


theorem ratio_dual {T Y A B : Finset ι}
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B) :
    ratio M T Y A B = norm Y (fun z =>
      cond M.joint A (Y ∪ B) z * cond M.joint Y (T ∪ B) z) := by
  unfold ratio
  apply norm_scale (c := fun z => cond M.joint T B z / cond M.joint A B z)
  · intro z
    have ht := bayes M T Y B z
    have ha := bayes M A Y B z
    have hp := (cond_pos M A B z).ne'
    have hy := (cond_pos M Y B z).ne'
    unfold weight
    apply (mul_right_cancel₀ hp)
    field_simp
    nlinarith [congrArg (fun v : ℝ => cond M.joint T (Y ∪ B) z * v) ha,
      congrArg (fun v : ℝ => cond M.joint A (Y ∪ B) z * v) ht]
  · intro z
    exact div_ne_zero (cond_pos M _ _ z).ne' (cond_pos M _ _ z).ne'
  · intro x z hz
    rw [cond_congr M.joint T B (agree_off hz (disjoint_union_right.mpr ⟨hyt, hyb⟩)),
      cond_congr M.joint A B (agree_off hz (disjoint_union_right.mpr ⟨hya, hyb⟩))]

theorem ratio_congr {T Y A B S : Finset ι}
    (hys : Disjoint Y S) {x z : ∀ i, V i} (hz : z ∈ off S x)
    (hs : Disjoint S (T ∪ (Y ∪ (A ∪ B)))) :
    ratio M T Y A B z = ratio M T Y A B x := by
  have eqw {u v : ∀ i, V i} (he : ∀ i ∈ T ∪ (Y ∪ (A ∪ B)), u i = v i) :
      weight M T Y A B u = weight M T Y A B v := by
    unfold weight
    congr 1 <;> apply cond_congr <;> intro i hi <;> apply he i <;>
      simp only [mem_union] at hi ⊢ <;> tauto
  have hn : weight M T Y A B z = weight M T Y A B x := eqw (agree_off hz hs)
  unfold ratio norm
  rw [hn]
  have hoff : off Y z = (off Y x).image (fun w => fun i => if i ∈ Y then w i else z i) := by
    ext u
    simp only [mem_image, off, mem_filter, mem_univ, true_and]
    constructor
    · intro hu
      refine ⟨(fun i => if i ∈ Y then u i else x i), ?_, ?_⟩
      · intro i hi; simp [hi]
      · funext i
        by_cases hi : i ∈ Y
        · simp [hi]
        · simp [hi, hu i hi]
    · rintro ⟨w, hw, rfl⟩ i hi
      simp [hi]
  rw [hoff]
  rw [Finset.sum_image]
  · congr 1
    refine sum_congr rfl fun w hw => ?_
    apply eqw
    intro i hi
    by_cases hy : i ∈ Y
    · simp [hy]
    · simp only [hy, ↓reduceIte]
      rw [agree_off hz hs i hi, (mem_filter.mp hw).2 i hy]
  · intro u hu v hv he
    funext i
    by_cases hi : i ∈ Y
    · simpa [hi] using congrFun he i
    · rw [(mem_filter.mp hu).2 i hi, (mem_filter.mp hv).2 i hi]

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

theorem average_joint (T Y A B : Finset ι) (x : ∀ i, V i) :
    average M T Y A B x = ∑ z ∈ off (A ∪ B) x,
      cond M.joint (A ∪ B) ∅ z * ratio M T Y A B z := by
  unfold average
  refine sum_congr rfl fun z _ => ?_
  rw [chain M.joint A B ∅ z (joint_pos M _ _), union_empty]
  ring

theorem sum_joint {S K : Finset ι} (hsk : Disjoint S K)
    (g : (∀ i, V i) → ℝ) (x : ∀ i, V i)
    (hg : ∀ z ∈ off S x, g z = g x) :
    (∑ z ∈ off S x, cond M.joint (S ∪ K) ∅ z * g z) =
      cond M.joint K ∅ x * g x := by
  have e (z : ∀ i, V i) (hz : z ∈ off S x) :
      cond M.joint (S ∪ K) ∅ z * g z =
        cond M.joint S K z * (cond M.joint K ∅ x * g x) := by
    rw [chain M.joint S K ∅ z (joint_pos M _ _), union_empty, hg z hz,
      cond_congr M.joint K ∅ (agree_off hz (by simpa only [union_empty] using hsk))]
    ring
  rw [sum_congr rfl e, ← Finset.sum_mul, normalized M hsk, one_mul]

theorem dropA {T Y A B S : Finset ι}
    (hs : Disjoint S (T ∪ (Y ∪ (A ∪ B))))
    (he : ratio M T Y (S ∪ A) B = ratio M T Y A B) (x : ∀ i, V i) :
    average M T Y (S ∪ A) B x = average M T Y A B x := by
  have hsy := (disjoint_union_right.mp (disjoint_union_right.mp hs).2).1
  have hsk := (disjoint_union_right.mp (disjoint_union_right.mp hs).2).2
  rw [average_joint, average_joint, union_assoc, split_sum hsk]
  refine sum_congr rfl fun z _ => ?_
  simp only [he]
  exact sum_joint M hsk _ z (fun w hw => ratio_congr M hsy.symm hw hs)

theorem dropB {T Y A B S : Finset ι}
    (hs : Disjoint S (T ∪ (Y ∪ (A ∪ B))))
    (he : ratio M T Y A (S ∪ B) = ratio M T Y A B) (x : ∀ i, V i) :
    average M T Y A (S ∪ B) x = average M T Y A B x := by
  have hsy := (disjoint_union_right.mp (disjoint_union_right.mp hs).2).1
  have hsk := (disjoint_union_right.mp (disjoint_union_right.mp hs).2).2
  rw [average_joint, average_joint, union_left_comm A S B, split_sum hsk]
  refine sum_congr rfl fun z _ => ?_
  simp only [he]
  exact sum_joint M hsk _ z (fun w hw => ratio_congr M hsy.symm hw hs)

variable (dc : DoCalculus ι V) (hG : Acyclic G)

include dc hG in
theorem ratio_dropA {T Y A B S : Finset ι}
    (hys : Disjoint Y S) (hyk : Disjoint Y (A ∪ B))
    (hsk : Disjoint S (A ∪ B)) (hd : DSep G Y S (A ∪ B)) :
    ratio M T Y (S ∪ A) B = ratio M T Y A B := by
  unfold ratio weight
  simp only [union_assoc, markov M dc hG hys hyk hsk hd]

include dc hG in
theorem ratio_dropB {T Y A B S : Finset ι}
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hst : Disjoint S T) (hsy : Disjoint S Y)
    (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hd : (DSep G T S (B ∪ Y) ∧ DSep G Y S (A ∪ B)) ∨
      (DSep G A S (B ∪ Y) ∧ DSep G Y S (B ∪ T))) :
    ratio M T Y A (S ∪ B) = ratio M T Y A B := by
  rcases hd with ⟨ht, hy⟩ | ⟨ha, hy⟩
  · unfold ratio weight
    have et z : cond M.joint T (Y ∪ (S ∪ B)) z = cond M.joint T (Y ∪ B) z := by
      rw [union_left_comm Y S B, union_comm Y B]
      exact markov M dc hG hst.symm (disjoint_union_right.mpr ⟨htb, hyt.symm⟩)
        (disjoint_union_right.mpr ⟨hsb, hsy⟩) ht z
    have ey z : cond M.joint Y (A ∪ (S ∪ B)) z = cond M.joint Y (A ∪ B) z := by
      rw [union_left_comm A S B]
      exact markov M dc hG hsy.symm (disjoint_union_right.mpr ⟨hya, hyb⟩)
        (disjoint_union_right.mpr ⟨hsa, hsb⟩) hy z
    simp only [et, ey]
  · rw [ratio_dual M hyt hya (disjoint_union_right.mpr ⟨hsy.symm, hyb⟩),
      ratio_dual M hyt hya hyb]
    have ea z : cond M.joint A (Y ∪ (S ∪ B)) z = cond M.joint A (Y ∪ B) z := by
      rw [union_left_comm Y S B, union_comm Y B]
      exact markov M dc hG hsa.symm (disjoint_union_right.mpr ⟨hab, hya.symm⟩)
        (disjoint_union_right.mpr ⟨hsb, hsy⟩) ha z
    have ey z : cond M.joint Y (T ∪ (S ∪ B)) z = cond M.joint Y (T ∪ B) z := by
      rw [union_left_comm T S B, union_comm T B]
      exact markov M dc hG hsy.symm (disjoint_union_right.mpr ⟨hyb, hyt⟩)
        (disjoint_union_right.mpr ⟨hsb, hst⟩) hy z
    simp only [ea, ey]

include dc hG in
theorem ratio_ignoreA {T Y A B : Finset ι}
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hab : Disjoint A B) (hi : DSep G Y A B) :
    ratio M T Y A B = cond M.joint Y (T ∪ B) := by
  apply normalize_weight M hyt hyb (disjoint_union_right.mpr ⟨hyt, hyb⟩)
  intro z
  rw [weight, markov M dc hG hya hyb hab hi z, bayes M T Y B z, mul_comm]

theorem average_ignoreA {T Y A B : Finset ι}
    (hab : Disjoint A B) (ha : Disjoint A (Y ∪ T))
    (he : ratio M T Y A B = cond M.joint Y (T ∪ B)) (x : ∀ i, V i) :
    average M T Y A B x = ∑ z ∈ off B x,
      cond M.joint B ∅ z * cond M.joint Y (T ∪ B) z := by
  unfold average
  rw [split_sum hab]
  refine sum_congr rfl fun z _ => ?_
  have e (w : ∀ i, V i) (hw : w ∈ off A z) :
      cond M.joint B ∅ w * cond M.joint Y (T ∪ B) w =
        cond M.joint B ∅ z * cond M.joint Y (T ∪ B) z := by
    rw [cond_congr M.joint B ∅ (agree_off hw (by simpa only [union_empty] using hab)),
      cond_congr M.joint Y (T ∪ B) (agree_off hw (by
        simpa only [union_assoc] using disjoint_union_right.mpr ⟨ha, hab⟩))]
  simp only [he]
  rw [sum_congr rfl (fun w hw => congrArg (fun v => cond M.joint A B w * v) (e w hw)),
    ← Finset.sum_mul, normalized M hab, one_mul]

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)

include dc hG in
theorem via1_eq {T Y A B : Finset ι}
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hw : DSep G T A (B ∪ Y)) (x : ∀ i, V i) :
    average M T Y A B x = Aux13.average M T Y (A ∪ B) ∅ x := by
  have hyk := disjoint_union_right.mpr ⟨hya, hyb⟩
  have et (z : ∀ i, V i) :
      cond M.joint T (Y ∪ (A ∪ B)) z = cond M.joint T (Y ∪ B) z := by
    rw [union_left_comm Y A B, union_comm Y B]
    exact markov M dc hG hta (disjoint_union_right.mpr ⟨htb, hyt.symm⟩)
      (disjoint_union_right.mpr ⟨hab, hya.symm⟩) hw z
  have e : ratio M T Y A B = cond M.joint Y (T ∪ (A ∪ B)) := by
    unfold ratio
    have he (z : ∀ i, V i) : weight M T Y A B z =
        cond M.joint T (A ∪ B) z * cond M.joint Y (T ∪ (A ∪ B)) z := by
      rw [weight, ← et, bayes M T Y (A ∪ B) z, mul_comm]
    rw [norm_scale he (fun z => (cond_pos M T (A ∪ B) z).ne') (fun x z hz =>
      cond_congr _ _ _ (agree_off hz (disjoint_union_right.mpr ⟨hyt, hyk⟩)))]
    funext z
    rw [norm, normalized M (disjoint_union_right.mpr ⟨hyt, hyk⟩), div_one]
  have hone z : cond M.joint ∅ ∅ z = 1 := by
    rw [cond, empty_union, div_self (joint_pos M _ _).ne']
  rw [average_joint]
  simp only [e, Aux13.average, union_empty, hone, one_mul]

include dc hG in
theorem via2_eq {T Y A B : Finset ι}
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hta : Disjoint T A) (hab : Disjoint A B)
    (hw : DSep G Y A B) (x : ∀ i, V i) :
    average M T Y A B x = Aux13.average M T Y B ∅ x := by
  rw [average_ignoreA M hab (disjoint_union_right.mpr ⟨hya.symm, hta.symm⟩)
    (ratio_ignoreA M dc hG hyt hya hyb hab hw),
    Aux13.average_swap M T Y B ∅, Aux13.average_empty]

end

section
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem eval_average (R : Fin 4 → Finset (Fin n)) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = average M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, SetFormula.eval_div, biUnion_insert, singleton_biUnion,
    biUnion_empty, average, ratio, norm, weight, off]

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
  rcases hc with ⟨hn, hs⟩ | ⟨hi, hn, hs⟩ | ⟨hi, _, hb, hs⟩
  · have e : ratio M {t} {y} A B = cond M.joint {y} (A ∪ B) := by
      apply normalize_weight M hyt hyb hys
      intro z
      rw [weight, markov M dc hG hyt.symm htb hyb hs z]
    rw [average_joint, e]
    have tot := total_set M.joint hys.symm (disjoint_empty_right (A ∪ B)) x
      (fun z _ => joint_pos M _ z)
    simp only [union_empty] at tot
    rw [tot, M.effect_eq_cond hG, unchanged M dc hG hyt.symm hn]
  · rw [average_ignoreA M hab (disjoint_union_right.mpr ⟨hya.symm, hta.symm⟩)
      (ratio_ignoreA M dc hG hyt hya hyb hab hi)]
    exact adjust M dc hG hyt hyb htb hn hs.symm x
  · rw [average_ignoreA M hab (disjoint_union_right.mpr ⟨hya.symm, hta.symm⟩)
      (ratio_ignoreA M dc hG hyt hya hyb hab hi)]
    have e (z : ∀ i, V i) : cond M.joint {y} ({t} ∪ B) z = cond M.joint {y} {t} z := by
      rw [union_comm]
      exact markov M dc hG hyb hyt htb.symm hb z
    have ey (z : ∀ i, V i) (hz : z ∈ off B x) :
        cond M.joint {y} {t} z = cond M.joint {y} {t} x :=
      cond_congr _ _ _ (agree_off hz (disjoint_union_right.mpr ⟨hyb.symm, htb.symm⟩))
    simp only [e]
    rw [sum_congr rfl (fun z hz => congrArg (fun v => cond M.joint B ∅ z * v) (ey z hz)),
      ← Finset.sum_mul, normalized M (disjoint_empty_right B), one_mul,
      M.effect_eq_cond hG]
    simpa only [union_empty] using observe M dc hG hyt (by simp) (by simp) hs.symm x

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
  have h0 : isolateRole R i v 0 = P 0 := by rfl
  have h1 : isolateRole R i v 1 = P 1 := by rfl
  have h2 : isolateRole R i v 2 = P 2 := by rfl
  have h3 : isolateRole R i v 3 = P 3 := by rfl
  have h4 : isolateRole R i v 4 = {v} := by rfl
  have hst := disjoint_union_right.mpr ⟨hs 0,
    disjoint_union_right.mpr ⟨hs 1, disjoint_union_right.mpr ⟨hs 2, hs 3⟩⟩⟩
  have hyt := hp.disjoint 1 0 (by decide)
  have hya := hp.disjoint 1 2 (by decide)
  have hyb := hp.disjoint 1 3 (by decide)
  have hta := hp.disjoint 0 2 (by decide)
  have htb := hp.disjoint 0 3 (by decide)
  have hab := hp.disjoint 2 3 (by decide)
  rw [eval_average, eval_average, orig 0 (Aux13.treatment_ne i), orig 1 (Aux13.outcome_ne i)]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · change R 2 = {v} ∪ P 2 at restore
    rw [restore, orig 3 (by decide)]
    apply dropA M hst
    apply ratio_dropA M dc hG (hs 1).symm (disjoint_union_right.mpr ⟨hya, hyb⟩)
      (disjoint_union_right.mpr ⟨hs 2, hs 3⟩)
    simpa only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty, h0, h1, h2, h3, h4] using hd
  · change R 3 = {v} ∪ P 3 at restore
    rw [restore, orig 2 (by decide)]
    apply dropB M hst
    apply ratio_dropB M dc hG hyt hya hyb (hs 0) (hs 1) (hs 2) (hs 3) hta htb hab
    simpa only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
      biUnion_empty, union_empty, bar_empty, under_empty, h0, h1, h2, h3, h4] using hd

end

section
variable {n : ℕ} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem fin4_cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

theorem regroup1 (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2, 3], []] R = ![R 0, R 1, R 2 ∪ R 3, ∅] := by
  funext i
  have hi := fin4_cases i
  rcases hi with rfl | rfl | rfl | rfl <;>
    simp [regroup, roleUnion, Matrix.cons_val_succ]

theorem regroup2 (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [3], []] R = ![R 0, R 1, R 3, ∅] := by
  funext i
  have hi := fin4_cases i
  rcases hi with rfl | rfl | rfl | rfl <;>
    simp [regroup, roleUnion, Matrix.cons_val_succ]

theorem binding_regroup (hR : Binding (k := 2) R t y) {S : Finset (Fin n)}
    (hs : S ⊆ R 2 ∪ R 3) : Binding (k := 2) ![R 0, R 1, S, ∅] t y := by
  constructor
  · simpa using hR.treatment
  · simpa using hR.outcome
  · have d01 := hR.disjoint 0 1 (by decide)
    have d10 := d01.symm
    have d02 : Disjoint (R 0) S := disjoint_of_subset_right hs
      (disjoint_union_right.mpr ⟨hR.disjoint 0 2 (by decide), hR.disjoint 0 3 (by decide)⟩)
    have d20 := d02.symm
    have d12 : Disjoint (R 1) S := disjoint_of_subset_right hs
      (disjoint_union_right.mpr ⟨hR.disjoint 1 2 (by decide), hR.disjoint 1 3 (by decide)⟩)
    have d21 := d12.symm
    intro i j hij
    have hi := fin4_cases i
    have hj := fin4_cases j
    rcases hi with rfl | rfl | rfl | rfl <;>
      rcases hj with rfl | rfl | rfl | rfl <;>
      simp_all [Matrix.cons_val_succ]

end

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hR hc card M x
  unfold H at hc
  induction hc with
  | base R hc =>
    rcases hc with hc | ⟨hw, hs⟩ | ⟨hw, hs⟩
    · exact base_case M (dc n card) hG hR hc x
    · change Aux13.H n G (regroup ![[0], [1], [2, 3], []] R) at hs
      rw [regroup1] at hs
      have hQ := binding_regroup hR (S := R 2 ∪ R 3) Subset.rfl
      have h := Aux13.sufficient dc n G hG _ t y hQ hs card M x
      rw [Aux13.eval_average] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] at h
      simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
      rw [eval_average, via1_eq M (dc n card) hG
        (hR.disjoint 1 0 (by decide)) (hR.disjoint 1 2 (by decide))
        (hR.disjoint 1 3 (by decide)) (hR.disjoint 0 2 (by decide))
        (hR.disjoint 0 3 (by decide)) (hR.disjoint 2 3 (by decide)) hw]
      exact h
    · change Aux13.H n G (regroup ![[0], [1], [3], []] R) at hs
      rw [regroup2] at hs
      have hQ := binding_regroup hR (S := R 3) subset_union_right
      have h := Aux13.sufficient dc n G hG _ t y hQ hs card M x
      rw [Aux13.eval_average] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] at h
      simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
      rw [eval_average, via2_eq M (dc n card) hG
        (hR.disjoint 1 0 (by decide)) (hR.disjoint 1 2 (by decide))
        (hR.disjoint 1 3 (by decide)) (hR.disjoint 0 2 (by decide))
        (hR.disjoint 2 3 (by decide)) hw]
      exact h
  | step R i v hv hd _ ih =>
    rw [removal M (dc n card) hG hR i v hv hd x]
    exact ih (binding_remove hR i v)


end Aux62

namespace Aux32
open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b) P(t | a, b) P(y | a, b, t))) / ((sum_{b, y} P(b) P(t | a, b) P(y | a, b, t)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3})))) (.sum {1, 3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3})))))))

/-- The criterion: false. -/
def C : Crit 4 := .ff

/-- When a variable `C` may be removed, from A: (({T, Y} ⊥ {C} | {A, B} in G) ∨ ({C} ⊥ {T, B} | {A} in G)); from B: (({T, Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 1] [4] [2, 3]) (.dsep ⟨[], []⟩ [4] [0, 3] [2])), (.or (.dsep ⟨[], []⟩ [0, 1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the ratio with P(t, y | c, b, do(a)) in the place of P(t, y | a, c, b): ({A} ⊥ {T, Y} | {B, C} in G[under A]). -/
def W_1 : Crit 5 := (.dsep ⟨[], [2]⟩ [2] [0, 1] [3, 4])

/-- Its criterion: false. -/
def C_1 : Crit 5 := .ff

/-- Its removals: false; false; (({T, Y} ⊥ {D} | {A, B, C} in G[bar A]) ∨ (for some part E of A: ((({D} ⊥ {E} | {C} in G) ∧ ¬(A ∈ An(C) in G) ∧ ({D} ⊥ {A} | {C} in G[bar A])) ∧ ({D} ⊥ {B} | {A, C, E} in G[bar A,E])))). -/
def D_1 : Fin 3 → GraphCond 6 := ![(Crit.sets (.ff : Crit 6)),
  (Crit.sets (.ff : Crit 6)),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2], []⟩ [0, 1] [5] [2, 3, 4]) : Crit 6))
    (GraphCond.somePart 0 (.and (.and (.dsep ⟨[], []⟩ [5] [6] [4]) (.and (.not (.anc ⟨[], []⟩ 2 4)) (.dsep ⟨[2], []⟩ [5] [2] [4]))) (.dsep ⟨[2, 6], []⟩ [5] [3] [2, 4, 6]))))]

/-- A step to P(y | c, b, do(a, t)) averaged over P(a, c) P(b): (({T} ⊥ {Y} | {A, B, C, D} in G[bar A; under T]) ∧ ({T} ⊥ {C} | {A, B, D} in G[bar A]) ∧ ({Y} ⊥ {D} | {A, B, C, T} in G[bar A,T]) ∧ ({C} ⊥ {D} | {} in G)). -/
def W_1_1 : Crit 6 := (.and (.dsep ⟨[2], [0]⟩ [0] [1] [2, 3, 4, 5]) (.and (.dsep ⟨[2], []⟩ [0] [4] [2, 3, 5]) (.and (.dsep ⟨[2, 0], []⟩ [1] [5] [2, 3, 4, 0]) (.dsep ⟨[], []⟩ [4] [5] []))))

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G) ∧ ¬(C ∈ An(C) in G)). -/
def C_1_1 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.not (.anc ⟨[], []⟩ 3 3)) (.not (.anc ⟨[], []⟩ 4 4))))

/-- Its removals: (((¬(D ∈ An(B) in G) ∧ ¬(D ∈ An(C) in G)) ∧ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T,D])) ∨ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T])); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (({D} ⊥ {A} | {B} in G[under A]) ∧ ((¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(D) in G)) ∨ ({D} ⊥ {T} | {A, B} in G[bar A])) ∧ ({D} ⊥ {C} | {A, B, T} in G[bar A,T]))); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (for some part E of A: ((({D} ⊥ {E} | {C} in G) ∧ ¬(A ∈ An(C) in G) ∧ ({D} ⊥ {A} | {C} in G[bar A])) ∧ ((¬(T ∈ An(C) in G) ∧ ¬(T ∈ An(D) in G)) ∨ ({D} ⊥ {T} | {A, C, E} in G[bar A,E])) ∧ ({D} ⊥ {B} | {A, C, E, T} in G[bar A,E,T])))). -/
def D_1_1 : Fin 3 → GraphCond 6 := ![(GraphCond.or (Crit.sets ((.and (.and (.not (.anc ⟨[], []⟩ 5 3)) (.not (.anc ⟨[], []⟩ 5 4))) (.dsep ⟨[2, 0, 5], []⟩ [1] [5] [0, 2, 3, 4])) : Crit 6))
    (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (Crit.sets ((.and (.dsep ⟨[], [2]⟩ [5] [2] [3]) (.and (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 5))) (.dsep ⟨[2], []⟩ [5] [0] [2, 3])) (.dsep ⟨[2, 0], []⟩ [5] [4] [2, 3, 0]))) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (GraphCond.somePart 0 (.and (.and (.dsep ⟨[], []⟩ [5] [6] [4]) (.and (.not (.anc ⟨[], []⟩ 2 4)) (.dsep ⟨[2], []⟩ [5] [2] [4]))) (.and (.or (.and (.not (.anc ⟨[], []⟩ 0 4)) (.not (.anc ⟨[], []⟩ 0 5))) (.dsep ⟨[2, 6], []⟩ [5] [0] [2, 4, 6])) (.dsep ⟨[2, 6, 0], []⟩ [5] [3] [2, 4, 6, 0])))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_1 : GraphCond 5 := GraphCond.PrunedBy
  (GraphCond.or C_1.sets
    (GraphCond.via 2 W_1_1 ![[0], [1], [2], [3], [4]] (GraphCond.PrunedBy C_1_1.sets D_1_1))) D_1

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.via 0 W_1 ![[0], [1], [2], [4], [3]] H_1)) D
noncomputable section
set_option maxHeartbeats 400000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

abbrev Fn (V : ι → Type) := (∀ j, V j) → ℝ

def total (A : Finset ι) (f : Fn V) : Fn V := fun x => ∑ z ∈ off A x, f z

def Free (A : Finset ι) (f : Fn V) : Prop :=
  ∀ x, ∀ z ∈ off A x, f z = f x

variable {A B S U Z X Y T J K : Finset ι} {f g : Fn V}

theorem sameOff {x z : ∀ j, V j} (hz : z ∈ off A x) (h : Disjoint A B) :
    ∀ i ∈ B, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (fun ha => disjoint_left.mp h ha hi)

theorem free_cond (p : Fn V) (h : Disjoint A (B ∪ S)) :
    Free A (cond p B S) :=
  fun _ _ hz => cond_congr p B S (sameOff hz h)

theorem Free.mul (hf : Free A f) (hg : Free A g) : Free A (f * g) :=
  fun x z hz => congrArg₂ (· * ·) (hf x z hz) (hg x z hz)

theorem Free.div (hf : Free A f) (hg : Free A g) : Free A (f / g) :=
  fun x z hz => congrArg₂ (· / ·) (hf x z hz) (hg x z hz)

theorem total_empty (f : Fn V) : total ∅ f = f := by
  funext x
  simp [total, off_empty]

theorem total_union (h : Disjoint A B) (f : Fn V) :
    total (A ∪ B) f = total A (total B f) := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp [total_empty]
  | @insert i B hi ih =>
    rw [disjoint_insert_right] at h
    have e (D : Finset ι) (hd : i ∉ D) :
        total (insert i D) f =
        total D (fun z => ∑ u : V i, f (Function.update z i u)) :=
      funext fun x => sum_off_insert hd x f
    rw [union_insert, e _ (by simp [h.1, hi]), e _ hi, ih h.2]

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

theorem total_marg (p : Fn V) (h : Disjoint A B) :
    total A (marg p (A ∪ B)) = marg p B := by
  induction A using Finset.induction_on with
  | empty => simp [total_empty]
  | @insert i A hi ih =>
    rw [disjoint_insert_left] at h
    have e := sum_marg_insert p (show i ∉ A ∪ B by simp [hi, h.1])
    funext x
    rw [insert_union, total, sum_off_insert hi]
    simp only [e]
    exact congrFun (ih h.2) x

theorem total_cond (p : Fn V) (h : Disjoint A (B ∪ S)) :
    total A (cond p (A ∪ B) S) = cond p B S := by
  funext x
  have eq (z : ∀ j, V j) (hz : z ∈ off A x) :
      marg p S z = marg p S x :=
    marg_congr p S (sameOff hz (disjoint_union_right.mp h).2)
  unfold cond
  rw [union_assoc, ← congrFun (total_marg p h) x]
  simp only [total, sum_div]
  exact sum_congr rfl fun z hz => by rw [eq z hz]

theorem chain (p : Fn V) (U Y S : Finset ι) (x : ∀ j, V j)
    (hp : 0 < marg p (U ∪ S) x) :
    cond p (U ∪ Y) S x = cond p U S x * cond p Y (U ∪ S) x := by
  unfold cond
  rw [div_mul_div_comm, mul_comm (marg p S x), mul_div_mul_left _ _ hp.ne',
    union_comm U Y, union_assoc]

variable (M : Model G V)

def P (A S : Finset ι) : Fn V := cond M.joint A S

def av (A S : Finset ι) (f : Fn V) := total A (P M A S * f)

theorem obs_pos (A : Finset ι) (x : ∀ j, V j) : 0 < marg M.joint A x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos _ _ _

theorem Ppos (A S : Finset ι) (x : ∀ j, V j) : 0 < P M A S x :=
  div_pos (obs_pos M _ _) (obs_pos M _ _)

theorem Pfree (h : Disjoint A (B ∪ S)) : Free A (P M B S) :=
  free_cond M.joint h

theorem Pchain (A B S : Finset ι) :
    P M (A ∪ B) S = P M A S * P M B (A ∪ S) :=
  funext fun z => chain _ _ _ _ z (obs_pos M _ _)

theorem av_total (h : Disjoint A (B ∪ S)) :
    av M A S (P M B (A ∪ S)) = P M B S := by
  rw [av, ← Pchain]
  exact total_cond _ h

theorem av_mul (h : Free A f) (S : Finset ι) (g : Fn V) :
    av M A S (f * g) = f * av M A S g := by
  unfold av
  rw [mul_left_comm, total_mul h]

theorem av_div (h : Free A g) (S : Finset ι) (f : Fn V) :
    av M A S (f / g) = av M A S f / g := by
  funext x
  simp only [av, total, Pi.mul_apply, Pi.div_apply, sum_div]
  exact sum_congr rfl fun z hz => by rw [h x z hz, mul_div_assoc]

theorem av_const (h : Disjoint A S) (hf : Free A f) : av M A S f = f := by
  have e : total A (P M A S) = 1 := by
    have ht := total_cond M.joint (A := A) (B := ∅) (S := S) (by simpa using h)
    rw [union_empty] at ht
    funext x
    rw [P, ht, cond, empty_union, div_self (obs_pos M _ _).ne']
    rfl
  rw [av, mul_comm, total_mul hf, e, mul_one]

theorem av_empty (S : Finset ι) (f : Fn V) : av M ∅ S f = f := by
  apply av_const M (disjoint_empty_left _)
  intro x z hz
  rw [off_empty, mem_singleton] at hz
  rw [hz]

theorem av_pos (A S : Finset ι) (hf : ∀ z, 0 < f z) (x : ∀ j, V j) :
    0 < av M A S f x :=
  sum_pos (fun z _ => mul_pos (Ppos M _ _ z) (hf z)) ⟨x, by simp [off]⟩

theorem av_free (h : Disjoint A (B ∪ S)) (hf : Free A f) : Free A (av M B S f) :=
  ((Pfree M h).mul hf).totalOf (disjoint_union_right.mp h).1

theorem av_split (h : Disjoint B (A ∪ S)) (f : Fn V) :
    av M (A ∪ B) S f = av M A S (av M B (A ∪ S) f) := by
  unfold av
  rw [total_union (disjoint_union_right.mp h).1.symm, Pchain, mul_assoc, total_mul (Pfree M h)]

theorem av_comm (h : Disjoint A (B ∪ S)) (k : Disjoint B (A ∪ Z)) (f : Fn V) :
    av M A Z (av M B S f) = av M B S (av M A Z f) := by
  unfold av
  rw [← total_mul (Pfree M k), total_comm (disjoint_union_right.mp h).1,
    mul_left_comm, total_mul (Pfree M h)]

theorem av_comm0 (h : Disjoint A B) (f : Fn V) :
    av M A ∅ (av M B ∅ f) = av M B ∅ (av M A ∅ f) :=
  av_comm M (by simpa using h) (by simpa using h.symm) f

theorem av_split0 (h : Disjoint A B) (f : Fn V) :
    av M (A ∪ B) ∅ f = av M A ∅ (av M B A f) := by
  rw [av_split M (by simpa using h.symm), union_empty]


omit [Fintype ι] in
theorem dj (h : Disjoint A B) (k : Disjoint A S) : Disjoint A (B ∪ S) :=
  disjoint_union_right.mpr ⟨h,k⟩

omit [Fintype ι] in
theorem jd (h : Disjoint A S) (k : Disjoint B S) : Disjoint (A ∪ B) S :=
  disjoint_union_left.mpr ⟨h,k⟩

omit [Fintype ι] in
theorem de (h : Disjoint A B) : Disjoint A (B ∪ ∅) := by simpa using h

theorem av_change (h : P M A S = P M A Z) (f : Fn V) :
    av M A S f = av M A Z f := by rw [av, av, h]

theorem av_marg (h : Disjoint A B) (hf : Free A f) :
    av M A ∅ (av M B A f) = av M B ∅ f := by
  rw [← av_split0 M h, union_comm, av_split0 M h.symm, av_const M h hf]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem div_cancel (f g : Fn V) (h : ∀ x, 0 < f x) : f * g / f = g := by
  funext x
  exact mul_div_cancel_left₀ _ (h x).ne'

def act (X Y S : Finset ι) : Fn V := fun x => cond (M.doJoint X x) Y S x

theorem act_free (h : Disjoint A X) (k : Disjoint A (Y ∪ S)) :
    Free A (act M X Y S) := by
  intro x z hz
  unfold act
  rw [M.doJoint_congr _ (sameOff hz h)]
  exact cond_congr _ _ _ (sameOff hz k)

theorem total_act (h : Disjoint A X) (k : Disjoint A (Y ∪ S)) :
    total A (act M X (A ∪ Y) S) = act M X Y S := by
  funext x
  refine Eq.trans ?_ (congrFun (total_cond (M.doJoint X x) k) x)
  refine sum_congr rfl fun z hz => ?_
  rw [act, M.doJoint_congr _ (sameOff hz h)]

section Causal
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem obs (hs : DSep G Y X S) (hyx : Disjoint Y X)
    (hy : Disjoint Y S) (hx : Disjoint X S) :
    P M Y (X ∪ S) = P M Y S := by
  funext x
  have e := dc.rule1 G hG M ∅ Y X S x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hyx hy hx (by simpa using hs)
  simpa only [Model.doJoint_empty] using! e

theorem indep (hs : DSep G Y X ∅) (h : Disjoint Y X) :
    P M Y X = P M Y ∅ := by
  simpa only [union_empty] using obs M dc hG hs h (by simp) (by simp)

theorem exchange (hs : DSep (under G X) Y X S) (hyx : Disjoint Y X)
    (hy : Disjoint Y S) (hx : Disjoint X S) :
    P M Y (X ∪ S) = act M X Y S := by
  funext x
  have e := dc.rule2 G hG M ∅ Y X S x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hyx hy hx (by simpa using hs)
  simpa only [Model.doJoint_empty, empty_union] using! e

-- Either the response does not depend on the extra variables,
-- or their weights are the correct conditional weights.
theorem collapse (h : Disjoint X (Y ∪ (Z ∪ S))) (hy : Disjoint Y (Z ∪ S))
    (hz : Disjoint Z S) (ci : DSep G Y X (Z ∪ S) ∨ DSep G X Z S) :
    av M X S (P M Y (X ∪ (Z ∪ S))) = P M Y (Z ∪ S) := by
  obtain ⟨hxy,hx⟩ := disjoint_union_right.mp h
  obtain ⟨hxz,hxs⟩ := disjoint_union_right.mp hx
  rcases ci with ci | ci
  · rw [obs M dc hG ci hxy.symm hy hx, av_const M hxs (Pfree M h)]
  · rw [← av_change M (obs M dc hG ci hxz hxs hz), av_total M h]

end Causal


def q (U A B : Finset ι) := av M B ∅ (P M U (A ∪ B))

def ratio (T Y A B : Finset ι) := q M (T ∪ Y) A B / q M T A B

def shape (T Y A B : Finset ι) := av M A ∅ (ratio M T Y A B)

theorem total_q (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B) :
    total Y (q M (T ∪ Y) A B) = q M T A B := by
  unfold q av
  rw [total_comm hyb, total_mul (Pfree M (de hyb)), union_comm T Y]
  exact congrArg (fun g => total B (P M B ∅ * g)) (total_cond _ (dj hyt (dj hya hyb)))

theorem eval_shape {n : ℕ} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} (hr : Binding R t y)
    {G' : Graph (Fin n)} {V' : Fin n → Type} [∀ i, Fintype (V' i)] [∀ i, DecidableEq (V' i)]
    (N : Model G' V') (x : ∀ j, V' j) :
    (F.bindSets R).eval N.joint x = shape N (R 0) (R 1) (R 2) (R 3) x := by
  have h := hr.disjoint 1 3 (by decide)
  have den := total_q N (hr.disjoint 1 0 (by decide)) (hr.disjoint 1 2 (by decide)) h
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, SetFormula.eval_div]
  let f := P N (R 3) ∅ * (P N (R 0) (R 2 ∪ R 3) * P N (R 1) (R 0 ∪ (R 2 ∪ R 3)))
  change av N (R 2) ∅ (total (R 3) f / total (R 1 ∪ R 3) f) x = _
  rw [total_union h, shape, ratio, ← den]
  unfold f
  rw [← Pchain]
  rfl

section Removal
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem removeB (hyt : Disjoint Y T) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hxt : Disjoint X T) (hxy : Disjoint X Y) (hxa : Disjoint X A) (hxb : Disjoint X B)
    (ci : DSep G (T ∪ Y) X (A ∪ B) ∨ DSep G A X B) :
    shape M T Y A (B ∪ X) = shape M T Y A B := by
  have eq : q M (T ∪ Y) A (B ∪ X) = q M (T ∪ Y) A B := by
    rw [q, av_split0 M hxb.symm, union_comm B X, union_left_comm A X,
      collapse M dc hG (dj (dj hxt hxy) (dj hxa hxb)) (jd (dj hta htb) (dj hya hyb))
        hab (ci.imp_right DSep.symm)]
    rfl
  have den : q M T A (B ∪ X) = q M T A B := by
    rw [← total_q M hyt hya (dj hyb hxy.symm), eq, total_q M hyt hya hyb]
  rw [shape, ratio, eq, den]
  rfl

-- Decompose independence from a joint set, then use the chain rule
-- to change the order of the two conditional factors.
theorem weights (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hxt : Disjoint X T) (hxa : Disjoint X A) (hxb : Disjoint X B)
    (ci : DSep G X (T ∪ B) A) :
    P M X (A ∪ B) = P M X A ∧ P M T (X ∪ (A ∪ B)) = P M T (A ∪ B) := by
  have e := obs M dc hG ci (dj hxt hxb) hxa (jd hta hab.symm)
  rw [union_assoc, union_comm B A] at e
  have ex : P M X (A ∪ B) = P M X A := by
    rw [← av_total M (dj hxt.symm (dj hta htb)), e,
        av_const M (dj hta htb) (Pfree M (dj hxt.symm hta))]
  refine ⟨ex, ?_⟩
  have eq := Pchain M X T (A ∪ B)
  rw [union_comm X T, Pchain, e, ex, mul_comm (P M T _)] at eq
  funext z
  exact mul_left_cancel₀ (Ppos M X A z).ne' (congrFun eq.symm z)

theorem removeA (hyt : Disjoint Y T) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hxt : Disjoint X T) (hxy : Disjoint X Y) (hxa : Disjoint X A) (hxb : Disjoint X B)
    (ci : DSep G (T ∪ Y) X (A ∪ B) ∨ DSep G X (T ∪ B) A) :
    shape M T Y (A ∪ X) B = shape M T Y A B := by
  have h1 := dj hxt hxy
  have h2 := dj hxa hxb
  have h3 := jd (dj hta htb) (dj hya hyb)
  have shift : A ∪ X ∪ B = X ∪ (A ∪ B) := by ac_rfl
  have den : q M T (A ∪ X) B = q M T A B := by
    rcases ci with ci | ci
    · rw [← total_q M hyt (dj hya hxy.symm) hyb, ← total_q M hyt hya hyb]
      unfold q
      rw [shift, obs M dc hG ci h1.symm h3 h2]
    · unfold q
      rw [shift, (weights M dc hG hta htb hab hxt hxa hxb ci).2]
  have num : av M X A (q M (T ∪ Y) (A ∪ X) B) = q M (T ∪ Y) A B := by
    unfold q
    rw [av_comm M (de hxb) (dj hxb.symm hab.symm), shift]
    rcases ci with ci | ci
    · rw [obs M dc hG ci h1.symm h3 h2, av_const M hxa (Pfree M (dj h1 h2))]
    · rw [← av_change M (weights M dc hG hta htb hab hxt hxa hxb ci).1,
        av_total M (dj h1 h2)]
  have hf : Free X (q M T A B) := av_free M (de hxb) (Pfree M (dj hxt h2))
  rw [shape, av_split0 M hxa.symm, ratio, den, av_div M hf, num]
  rfl

end Removal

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
  have htXW : t ∉ X ∪ W := by
    apply mt _ h
    intro ht
    unfold ancestors
    induction Fintype.card ι with
    | zero => exact ht
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact mem_union_left _ ih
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


theorem self_empty (ha : ¬ ∃ i ∈ A, i ∈ ancestors G A) : A = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  apply ha
  refine ⟨i, hi, ?_⟩
  unfold ancestors
  induction Fintype.card ι with
  | zero => exact hi
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact mem_union_left _ ih

end

noncomputable section
set_option maxHeartbeats 500000
variable {n k : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {R : Fin (k + 2) → Finset (Fin n)}

theorem trim_bind {Q : Fin (k + 1 + 2) → Finset (Fin n)} (h : Binding Q t y) :
    Binding (k := k) (fun i => Q i.castSucc) t y := by
  refine ⟨?_, ?_, fun i j hij => h.disjoint _ _ ((Fin.castSucc_injective _).ne hij)⟩
  · exact h.treatment
  · exact h.outcome

theorem split_bind (h : Binding R t y) {i : Fin k} {S : Finset (Fin n)}
    (hs : S ⊆ R i.succ.succ) : Binding (k := k+1) (isolateSet R i S) t y := by
  let j := i.succ.succ
  let r := Function.update R j (R j \ S)
  have sub (a) : r a ⊆ R a := by
    by_cases e : a = j
    · subst a
      simp only [r, Function.update_self]
      exact sdiff_subset
    · rw [show r a = R a from Function.update_of_ne e _ _]
  have sep (a) : Disjoint (r a) S := by
    by_cases e : a = j
    · subst a
      simp only [r, Function.update_self]
      exact sdiff_disjoint
    · exact disjoint_of_subset_left (sub a) (disjoint_of_subset_right hs (h.disjoint _ _ e))
  let q : Fin (k+2+1) → Finset (Fin n) := Fin.snoc (α := fun _ => Finset (Fin n)) r S
  have old (a) : q (Fin.castSucc a) = r a := Fin.snoc_castSucc _ _ _
  have last : q (Fin.last (k+2)) = S := Fin.snoc_last _ _
  refine ⟨?_, ?_, ?_⟩
  · change q (Fin.castSucc (0 : Fin (k+2))) = _
    rw [old, show r 0 = R 0 from Function.update_of_ne (Fin.succ_ne_zero _).symm _ _, h.treatment]
  · change q (Fin.castSucc (1 : Fin (k+2))) = _
    rw [old, show r 1 = R 1 from Function.update_of_ne (Fin.succ_succ_ne_one i).symm _ _, h.outcome]
  · change ∀ a b, a ≠ b → Disjoint (q a) (q b)
    intro a b
    cases a using Fin.lastCases <;> cases b using Fin.lastCases
    · exact fun hne => (hne rfl).elim
    · rw [last, old]
      exact fun _ => (sep _).symm
    · rw [old, last]
      exact fun _ => sep _
    · rw [old, old]
      intro hne
      exact disjoint_of_subset_left (sub _) (disjoint_of_subset_right (sub _)
        (h.disjoint _ _ (fun e => hne (congrArg Fin.castSucc e))))

theorem iso_bind (h : Binding R t y) {i : Fin k} {v : Fin n} (hv : v ∈ R i.succ.succ) :
    Binding (k := k+1) (isolateRole R i v) t y :=
  split_bind h (singleton_subset_iff.mpr hv)

theorem rem_bind (h : Binding R t y) {i : Fin k} {v : Fin n} (hv : v ∈ R i.succ.succ) :
    Binding (remove R i v) t y := by
  have hq := trim_bind (iso_bind h hv)
  simpa only [isolateRole, Fin.snoc_castSucc] using hq

theorem two (i : Fin 2) : i = 0 ∨ i = 1 := by revert i; decide
theorem three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG


theorem shape_step {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) :
    shape M (R 0) (R 1) (R 2) (R 3) =
      shape M (R 0) (R 1) (remove R i v 2) (remove R i v 3) := by
  have d := (iso_bind h hv).disjoint
  have hyt := d 1 0 (by decide)
  have hta := d 0 2 (by decide)
  have htb := d 0 3 (by decide)
  have hya := d 1 2 (by decide)
  have hyb := d 1 3 (by decide)
  have hab := d 2 3 (by decide)
  have hxt := d 4 0 (by decide)
  have hxy := d 4 1 (by decide)
  have hxa := d 4 2 (by decide)
  have hxb := d 4 3 (by decide)
  have eq := (sdiff_union_of_subset (singleton_subset_iff.mpr hv)).symm
  rcases two i with rfl | rfl
  · change R 2 = R 2 \ {v} ∪ {v} at eq
    rw [eq]
    simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty] at hd
    exact removeA M dc hG hyt hta htb hya hyb hab hxt hxy hxa hxb hd
  · change R 3 = R 3 \ {v} ∪ {v} at eq
    rw [eq]
    simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty] at hd
    exact removeB M dc hG hyt hta htb hya hyb hab hxt hxy hxa hxb hd

end

noncomputable section
set_option maxHeartbeats 700000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}
variable {A B S U Z X Y T J K : Finset ι} {f g : Fn V}

-- Compare the two searches in the ancestral moral graphs. This allows
-- shrinking an endpoint, moving part of it to the conditioning set,
-- and conditioning on roots in an intervention graph.
theorem restrictDir {G' : Graph ι} {X' Y' S' : Finset ι}
    (h : DSepDir G X Y S) (hx : X' ⊆ X) (hy : Y' ⊆ Y) (hs : S ⊆ S')
    (hm : ∀ i j, i ∉ S' → j ∉ S' →
      moralAdj G' (ancestors G' (X' ∪ Y' ∪ S')) i j →
      moralAdj G (ancestors G (X ∪ Y ∪ S)) i j) :
    DSepDir G' X' Y' S' := by
  let L := addNeighbours G' (ancestors G' (X' ∪ Y' ∪ S')) S'
  let R := addNeighbours G (ancestors G (X ∪ Y ∪ S)) S
  have sub (k : ℕ) : ∀ i ∈ L^[k] (X' \ S'), i ∈ R^[k] (X \ S) ∧ i ∉ S' := by
    induction k with
    | zero =>
      intro i hi
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      exact ⟨mem_sdiff.mpr ⟨hx a, fun e => b (hs e)⟩, b⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with hi | hi
      · exact ⟨mem_union_left _ (ih i hi).1, (ih i hi).2⟩
      obtain ⟨ni,j,hj,he⟩ := (mem_filter.mp hi).2
      exact ⟨mem_union_right _ (mem_filter.mpr ⟨mem_univ _, fun e => ni (hs e),
        j, (ih j hj).1, hm _ _ (ih j hj).2 ni he⟩), ni⟩
  exact Disjoint.mono (fun i hi => (sub (Fintype.card ι) i hi).1)
    (fun _ hj => mem_sdiff.mpr ⟨hy (mem_sdiff.mp hj).1,
      fun e => (mem_sdiff.mp hj).2 (hs e)⟩) h

theorem sepPart {B' S' : Finset ι} (h : DSep G A B S)
    (hb : B' ⊆ B) (hs : S ⊆ S') (he : B' ∪ S' ⊆ B ∪ S) :
    DSep G A B' S' := by
  have sub : ancestors G (A ∪ B' ∪ S') ⊆ ancestors G (A ∪ B ∪ S) := by
    have eq : A ∪ B' ∪ S' ∪ (A ∪ B ∪ S) = A ∪ B ∪ S := by
      rw [union_assoc A B', union_assoc A B S, union_eq_right]
      exact union_subset_union Subset.rfl he
    exact union_eq_right.mp (by rw [← ancestors_union_shape13, eq])
  have hm (i j : ι) (m : moralAdj G (ancestors G (A ∪ B' ∪ S')) i j) :
      moralAdj G (ancestors G (A ∪ B ∪ S)) i j := by
    refine ⟨sub m.1, sub m.2.1, m.2.2.imp_right (Or.imp_right ?_)⟩
    rintro ⟨c,hc,e⟩
    exact ⟨c,sub hc,e⟩
  refine ⟨restrictDir (G' := G) h.1 Subset.rfl hb hs (fun i j _ _ => hm i j),
    restrictDir (G' := G) h.2 hb Subset.rfl hs ?_⟩
  rw [union_comm B' A, union_comm B A]
  exact fun i j _ _ => hm i j

theorem sepFirst (h : DSep G Y (A ∪ B) S) : DSep G Y A S :=
  sepPart h subset_union_left Subset.rfl (union_subset_union subset_union_left Subset.rfl)

theorem sepRootDir (h : DSepDir (bar G T) Y B S) :
    DSepDir (bar G T) Y B (T ∪ S) := by
  refine restrictDir (G' := bar G T) h Subset.rfl Subset.rfl subset_union_right ?_
  have root : ancestors (bar G T) T = T := by
    unfold ancestors
    apply Function.iterate_fixed
    ext i
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and]
    refine or_iff_left ?_
    rintro ⟨c,hc,hic⟩
    simp [bar,hc] at hic
  intro i j hi hj
  rw [show Y ∪ B ∪ (T ∪ S) = T ∪ (Y ∪ B ∪ S) by ac_rfl, ancestors_union_shape13, root]
  rintro ⟨ai,aj,e⟩
  refine ⟨(mem_union.mp ai).resolve_left (fun e => hi (mem_union_left _ e)),
    (mem_union.mp aj).resolve_left (fun e => hj (mem_union_left _ e)),
    e.imp_right (Or.imp_right ?_)⟩
  rintro ⟨c,hc,hic,hjc⟩
  rcases mem_union.mp hc with hc | hc
  · simp [bar,hc] at hic
  · exact ⟨c,hc,hic,hjc⟩

theorem sepRoot (h : DSep (bar G T) Y B S) : DSep (bar G T) Y B (T ∪ S) :=
  ⟨sepRootDir h.1, sepRootDir h.2⟩

variable (M : Model G V)

theorem act_chain (T A B S : Finset ι) :
    act M T (A ∪ B) S = act M T A S * act M T B (A ∪ S) :=
  funext fun x => chain _ _ _ _ x (M.marg_doJoint_pos _ _ _)

theorem av_act (hat : Disjoint A T) (ha : Disjoint A (Y ∪ S))
    (hw : P M A Z = act M T A S) :
    av M A Z (act M T Y (A ∪ S)) = act M T Y S := by
  rw [av, hw, ← act_chain, total_act M hat ha]

theorem act_pos (T A S : Finset ι) (x : ∀ j, V j) :
    0 < act M T A S x :=
  div_pos (M.marg_doJoint_pos _ _ _) (M.marg_doJoint_pos _ _ _)

theorem act_empty (Y S : Finset ι) : act M ∅ Y S = P M Y S := by
  funext x
  simp only [act, Model.doJoint_empty, P]

omit [Fintype ι] in
theorem bar_twice (G : Graph ι) (A T : Finset ι) : bar (bar G T) A = bar G (A ∪ T) := by
  funext i
  by_cases hi : i ∈ A <;> simp [bar, hi]

omit [Fintype ι] in
theorem barSub (G : Graph ι) (T : Finset ι) : (bar G T).Sub G := by
  intro i
  by_cases hi : i ∈ T <;> simp [bar,hi]

theorem noAncBar (ha : ¬ ∃ i ∈ A, i ∈ ancestors G S) (T : Finset ι) :
    ¬ ∃ i ∈ A, i ∈ ancestors (bar G T) S := by
  rintro ⟨i,hi,hi'⟩
  exact ha ⟨i, hi, parentClosure_mono (barSub G T) _ _ hi'⟩

theorem noAncUnion (ha : ¬ ∃ i ∈ A, i ∈ ancestors G J)
    (hb : ¬ ∃ i ∈ A, i ∈ ancestors G K) : ¬ ∃ i ∈ A, i ∈ ancestors G (J ∪ K) := by
  rw [ancestors_union_shape13]
  rintro ⟨i,hi,h⟩
  exact (mem_union.mp h).elim (fun e => ha ⟨i,hi,e⟩) (fun e => hb ⟨i,hi,e⟩)

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem act_obs (hty : Disjoint T Y) (htx : Disjoint T X) (hts : Disjoint T S)
    (hyx : Disjoint Y X) (hys : Disjoint Y S) (hxs : Disjoint X S)
    (hs : DSep (bar G T) Y X (T ∪ S)) :
    act M T Y (X ∪ S) = act M T Y S :=
  funext fun z => dc.rule1 G hG M T Y X S z z (fun _ _ => rfl) hty htx hts hyx hys hxs hs

theorem act_exchange (hty : Disjoint T Y) (htx : Disjoint T X) (hts : Disjoint T S)
    (hyx : Disjoint Y X) (hys : Disjoint Y S) (hxs : Disjoint X S)
    (hs : DSep (under (bar G T) X) Y X (T ∪ S)) :
    act M T Y (X ∪ S) = act M (T ∪ X) Y S :=
  funext fun z => dc.rule2 G hG M T Y X S z z (fun _ _ => rfl) hty htx hts hyx hys hxs hs

theorem act_drop (hty : Disjoint T Y) (htx : Disjoint T X) (hts : Disjoint T S)
    (hyx : Disjoint Y X) (hys : Disjoint Y S) (hxs : Disjoint X S)
    (hn : ¬ ∃ i ∈ X, i ∈ ancestors (bar G T) S)
    (hs : DSep (bar G (X ∪ T)) Y X (T ∪ S)) :
    act M (X ∪ T) Y S = act M T Y S := by
  have e : X \ ancestors (bar G T) S = X :=
    sdiff_eq_left.mpr (disjoint_left.mpr fun i hi ha => hn ⟨i,hi,ha⟩)
  rw [union_comm X T]
  exact funext fun z => dc.rule3 G hG M T Y X S z z (fun _ _ => rfl)
    hty htx hts hyx hys hxs (by rw [e, bar_twice]; exact hs)

end

noncomputable section
set_option maxHeartbeats 800000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}
variable {A B S U Z X Y T J K : Finset ι} {f g : Fn V}
variable (M : Model G V)

-- A ratio of weighted averages simplifies when either the response or
-- the weight is independent of the variable being averaged out.
def weighted (K : Finset ι) (f g : Fn V) :=
  av M K ∅ (f * g) / av M K ∅ f

theorem weighted_out (hp : ∀ z, 0 < f z) (hf : Free K g) :
    weighted M K f g = g := by
  rw [weighted, mul_comm, av_mul M hf, mul_comm, div_cancel _ _ (av_pos M _ _ hp)]

-- B is the part of the outer average left as an observation.
-- K is the inner average, still normalized by the treatment probability.
def middle (T Y A B K : Finset ι) :=
  av M (A ∪ B) ∅
    (av M K ∅ (act M A (T ∪ Y) (B ∪ K)) / av M K ∅ (act M A T (B ∪ K)))

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

-- The treatment reads only X and the outcome reads only K. Independence
-- changes the conditional law of K given X back to its marginal.
theorem weighted_split (hkx : Disjoint K X) (hi : DSep G K X ∅)
    (hp : ∀ z, 0 < f z) (hf : Free K f) (hg : Free X g) :
    weighted M (K ∪ X) f g = av M K ∅ g := by
  rw [weighted, union_comm K X, av_split0 M hkx.symm (f * g), av_split0 M hkx.symm f,
    av_mul M hf, av_const M hkx hf, av_change M (indep M dc hG hi hkx) g]
  exact weighted_out M hp (av_free M (de hkx.symm) hg)

theorem treatment_free (hat : Disjoint A T) (haj : Disjoint A J) (hak : Disjoint A K)
    (htj : Disjoint T J) (htk : Disjoint T K) (hjk : Disjoint J K)
    (hs : DSep (bar G A) T K (A ∪ J)) :
    Free K (act M A T (J ∪ K)) := by
  rw [union_comm J K, act_obs M dc hG hat hak haj htk htj hjk.symm hs]
  exact act_free M hak.symm (dj htk.symm hjk.symm)

-- Under an existing action on A, a further action on T preserves
-- the conditional law of Y given S when neither set descends from T.
theorem preserve_after {t : ι} (ht : T = {t})
    (hat : Disjoint A T) (hay : Disjoint A Y) (has : Disjoint A S)
    (hty : Disjoint T Y) (hts : Disjoint T S) (hys : Disjoint Y S)
    (hn : ¬ ∃ i ∈ T, i ∈ ancestors G (Y ∪ S)) :
    act M A Y S = act M (A ∪ T) Y S := by
  have hn' := noAncBar hn A
  have hs : DSep (bar (bar G A) T) Y T S := by
    subst T
    exact separated_after_cut (fun h => hn' ⟨_, mem_singleton_self _, h⟩)
  rw [bar_twice, union_comm T A, ← bar_twice] at hs
  have hs' := sepRoot hs
  rw [bar_twice, union_comm A T] at hs'
  have hns : ¬ ∃ i ∈ T, i ∈ ancestors (bar G A) S := by
    rw [ancestors_union_shape13] at hn'
    rintro ⟨i, hi, ha⟩
    exact hn' ⟨i, hi, mem_union_right _ ha⟩
  rw [union_comm A T, act_drop M dc hG hay hat has hty.symm hys hts hns hs']

end

noncomputable section
set_option maxHeartbeats 800000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}
variable {A B S U Z X Y T J K : Finset ι}

-- Deleting arrows preserves both directions of separation.
theorem sepDirSub {G' : Graph ι} (hg : G'.Sub G) (h : DSepDir G X Y S) :
    DSepDir G' X Y S := by
  let N := ancestors G (X ∪ Y ∪ S)
  let N' := ancestors G' (X ∪ Y ∪ S)
  have sub : N' ⊆ N := parentClosure_mono hg (X ∪ Y ∪ S) (Fintype.card ι)
  have edge {i j : ι} (e : moralAdj G' N' i j) : moralAdj G N i j := by
    obtain ⟨hi,hj,e⟩ := e
    refine ⟨sub hi, sub hj, ?_⟩
    rcases e with e | e | ⟨c,hc,ei,ej⟩
    · exact Or.inl (hg i e)
    · exact Or.inr (Or.inl (hg j e))
    · exact Or.inr (Or.inr ⟨c,sub hc,hg c ei,hg c ej⟩)
  exact restrictDir h Subset.rfl Subset.rfl Subset.rfl (fun i j _ _ => edge)

theorem sepUnder (h : DSep G Y X S) : DSep (under G X) Y X S := by
  have sub : (under G X).Sub G := fun _ => sdiff_subset
  exact ⟨sepDirSub sub h.1, sepDirSub sub h.2⟩

variable (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

-- If an observation can be discarded, Rule 2 first lets us
-- replace the corresponding action by that observation.
theorem irrelevant_action (hty : Disjoint T Y) (htx : Disjoint T X)
    (hts : Disjoint T S) (hyx : Disjoint Y X) (hys : Disjoint Y S)
    (hxs : Disjoint X S) (hs : DSep (bar G T) Y X (T ∪ S)) :
    act M T Y S = act M (T ∪ X) Y S :=
  (act_obs M dc hG hty htx hts hyx hys hxs hs).symm.trans
    (act_exchange M dc hG hty htx hts hyx hys hxs (sepUnder hs))

-- The two removals using somePart need the same conditional weight.
-- First intervene on A \ E by Rule 3. In that graph E is still
-- separated from X given K and the intervened roots, so we may also
-- intervene on E by Rules 1 and 2.
theorem part_weight {E : Finset ι} (he : E ⊆ A)
    (hxa : Disjoint X A) (hak : Disjoint A K) (hxk : Disjoint X K)
    (hs : DSep G X E K ∧ (¬ ∃ i ∈ A \ E, i ∈ ancestors G K) ∧
      DSep (bar G (A \ E)) X (A \ E) K) :
    P M X K = act M A X K := by
  have hxr : Disjoint X (A \ E) := disjoint_of_subset_right sdiff_subset hxa
  have hrk : Disjoint (A \ E) K := disjoint_of_subset_left sdiff_subset hak
  have hxe := disjoint_of_subset_right he hxa
  have hek := disjoint_of_subset_left he hak
  have e : act M (A \ E) X K = P M X K := by
    have h := act_drop M dc hG (disjoint_empty_left X) (disjoint_empty_left (A \ E))
      (disjoint_empty_left K) hxr hxk hrk (noAncBar hs.2.1 ∅)
      (by rw [union_empty, empty_union]; exact hs.2.2)
    rwa [union_empty, act_empty] at h
  have hsep : DSep (bar G (A \ E)) X E K :=
    ⟨sepDirSub (barSub _ _) hs.1.1, sepDirSub (barSub _ _) hs.1.2⟩
  have h := irrelevant_action M dc hG hxr.symm sdiff_disjoint hrk hxe hxk hek (sepRoot hsep)
  rw [sdiff_union_of_subset he] at h
  exact e.symm.trans h

-- Marginalizing X from the interventional joint or its T margin.
theorem remove_inner (hax : Disjoint A X) (hau : Disjoint A U)
    (hab : Disjoint A B) (hak : Disjoint A K)
    (hxu : Disjoint X U) (hxb : Disjoint X B) (hxk : Disjoint X K)
    (hub : Disjoint U B) (huk : Disjoint U K)
    (hc : DSep (bar G A) U X (A ∪ (B ∪ K)) ∨ P M X K = act M A X (B ∪ K)) :
    av M (K ∪ X) ∅ (act M A U (B ∪ (K ∪ X))) =
      av M K ∅ (act M A U (B ∪ K)) := by
  rw [av_split0 M hxk.symm, show B ∪ (K ∪ X) = X ∪ (B ∪ K) by ac_rfl]
  apply congrArg (av M K ∅)
  rcases hc with hs | hw
  · rw [act_obs M dc hG hau hax (dj hab hak) hxu.symm (dj hub huk) (dj hxb hxk) hs]
    exact av_const M hxk (act_free M hax.symm (dj hxu (dj hxb hxk)))
  · exact av_act M hax.symm (dj hxu (dj hxb hxk)) hw

-- After regrouping, A is intervened upon, B is averaged jointly
-- with A, and K has its own marginal weight.
def viaAvg (T Y A B K : Finset ι) :=
  av M (A ∪ B) ∅ (av M K ∅ (act M (A ∪ T) Y (B ∪ K)))

theorem viaA (_hat : Disjoint A T) (hay : Disjoint A Y) (hab : Disjoint A B)
    (hak : Disjoint A K) (hty : Disjoint T Y) (htb : Disjoint T B)
    (htk : Disjoint T K) (hyb : Disjoint Y B) (hyk : Disjoint Y K)
    (hxt : Disjoint X T) (hxy : Disjoint X Y) (hxa : Disjoint X A)
    (hxb : Disjoint X B) (hxk : Disjoint X K)
    (ci : (((¬ ∃ i ∈ X, i ∈ ancestors G B) ∧ (¬ ∃ i ∈ X, i ∈ ancestors G K)) ∧
      DSep (bar G (A ∪ (T ∪ X))) Y X (T ∪ (A ∪ (B ∪ K)))) ∨
      DSep (bar G (A ∪ T)) Y X (T ∪ (A ∪ (B ∪ K)))) :
    viaAvg M T Y (A ∪ X) B K = viaAvg M T Y A B K := by
  rw [show T ∪ (A ∪ (B ∪ K)) = A ∪ T ∪ (B ∪ K) by ac_rfl] at ci
  have e : act M (A ∪ X ∪ T) Y (B ∪ K) = act M (A ∪ T) Y (B ∪ K) := by
    rcases ci with ⟨⟨hb,hk⟩,hs⟩ | hs
    · rw [show A ∪ (T ∪ X) = X ∪ (A ∪ T) by ac_rfl] at hs
      rw [show A ∪ X ∪ T = X ∪ (A ∪ T) by ac_rfl]
      exact act_drop M dc hG (jd hay hty) (dj hxa hxt).symm
        (jd (dj hab hak) (dj htb htk)) hxy.symm (dj hyb hyk) (dj hxb hxk)
        (noAncBar (noAncUnion hb hk) _) hs
    · rw [show A ∪ X ∪ T = A ∪ T ∪ X by ac_rfl]
      exact (irrelevant_action M dc hG (jd hay hty) (dj hxa hxt).symm
        (jd (dj hab hak) (dj htb htk)) hxy.symm (dj hyb hyk) (dj hxb hxk) hs).symm
  rw [viaAvg, e, show A ∪ X ∪ B = A ∪ B ∪ X by ac_rfl,
    av_split0 M (dj hxa hxb).symm, av_const M (dj hxa hxb)
      (av_free M (de hxk) (act_free M (dj hxa hxt) (dj hxy (dj hxb hxk)))), viaAvg]

-- For either observed role, use the actual conditional under both
-- interventions to marginalize X, unless X drops from the outcome.
theorem viaObs {t : ι} (ht : T = {t})
    (hat : Disjoint A T) (hay : Disjoint A Y) (hab : Disjoint A B)
    (hak : Disjoint A K) (hty : Disjoint T Y) (htb : Disjoint T B)
    (htk : Disjoint T K) (hyb : Disjoint Y B) (hyk : Disjoint Y K)
    (hbk : Disjoint B K) (hxt : Disjoint X T) (hxy : Disjoint X Y)
    (hxa : Disjoint X A) (hxb : Disjoint X B) (hxk : Disjoint X K)
    (hxz : Disjoint X Z)
    (ci : DSep (bar G (A ∪ T)) Y X (T ∪ (A ∪ (B ∪ K))) ∨
      (P M X Z = act M A X B ∧
        (((¬ ∃ i ∈ T, i ∈ ancestors G B) ∧ (¬ ∃ i ∈ T, i ∈ ancestors G X)) ∨
          DSep (bar G A) X T (A ∪ B)) ∧
        DSep (bar G (A ∪ T)) X K (A ∪ (B ∪ T)))) :
    av M X Z (act M (A ∪ T) Y (X ∪ (B ∪ K))) = act M (A ∪ T) Y (B ∪ K) := by
  rcases ci with hs | ⟨hw,htx,hs⟩
  · rw [show T ∪ (A ∪ (B ∪ K)) = A ∪ T ∪ (B ∪ K) by ac_rfl] at hs
    rw [act_obs M dc hG (jd hay hty) (dj hxa hxt).symm
      (jd (dj hab hak) (dj htb htk)) hxy.symm (dj hyb hyk) (dj hxb hxk) hs]
    exact av_const M hxz (act_free M (dj hxa hxt) (dj hxy (dj hxb hxk)))
  · have e : act M A X B = act M (A ∪ T) X B := by
      rcases htx with ⟨hb,hx⟩ | hi
      · exact preserve_after M dc hG ht hat hxa.symm hab hxt.symm htb hxb (noAncUnion hx hb)
      · exact irrelevant_action M dc hG hxa.symm hat hab hxt hxb htb hi
    rw [show A ∪ (B ∪ T) = A ∪ T ∪ B by ac_rfl] at hs
    have ek := act_obs M dc hG (jd hxa.symm hxt.symm) (jd hak htk) (jd hab htb)
      hxk hxb hbk.symm hs
    rw [union_comm K B] at ek
    exact av_act M (dj hxa hxt) (dj hxy (dj hxb hxk)) (hw.trans (e.trans ek.symm))

theorem viaB {t : ι} (ht : T = {t})
    (hat : Disjoint A T) (hay : Disjoint A Y) (hab : Disjoint A B)
    (hak : Disjoint A K) (hty : Disjoint T Y) (htb : Disjoint T B)
    (htk : Disjoint T K) (hyb : Disjoint Y B) (hyk : Disjoint Y K)
    (hbk : Disjoint B K) (hxt : Disjoint X T) (hxy : Disjoint X Y)
    (hxa : Disjoint X A) (hxb : Disjoint X B) (hxk : Disjoint X K)
    (ci : DSep (bar G (A ∪ T)) Y X (T ∪ (A ∪ (B ∪ K))) ∨
      (DSep (under G A) X A B ∧
        (((¬ ∃ i ∈ T, i ∈ ancestors G B) ∧ (¬ ∃ i ∈ T, i ∈ ancestors G X)) ∨
          DSep (bar G A) X T (A ∪ B)) ∧
        DSep (bar G (A ∪ T)) X K (A ∪ (B ∪ T)))) :
    viaAvg M T Y A (B ∪ X) K = viaAvg M T Y A B K := by
  have h := viaObs M dc hG ht hat hay hab hak hty htb htk hyb hyk hbk hxt hxy hxa hxb hxk
    (dj hxa hxb) (ci.imp_right fun ⟨hs,r⟩ => ⟨exchange M dc hG hs hxa hxb hab,r⟩)
  rw [viaAvg, ← union_assoc A B X, av_split0 M (dj hxa hxb).symm,
    av_comm M (de hxk) (dj hxk.symm (dj hak.symm hbk.symm)),
    show B ∪ X ∪ K = X ∪ (B ∪ K) by ac_rfl, h, viaAvg]

theorem viaK {t : ι} (ht : T = {t})
    (hat : Disjoint A T) (hay : Disjoint A Y) (hab : Disjoint A B)
    (hak : Disjoint A K) (hty : Disjoint T Y) (htb : Disjoint T B)
    (htk : Disjoint T K) (hyb : Disjoint Y B) (hyk : Disjoint Y K)
    (hbk : Disjoint B K) (hxt : Disjoint X T) (hxy : Disjoint X Y)
    (hxa : Disjoint X A) (hxb : Disjoint X B) (hxk : Disjoint X K)
    (ci : DSep (bar G (A ∪ T)) Y X (T ∪ (A ∪ (B ∪ K))) ∨
      (P M X K = act M A X K ∧
      ((((¬ ∃ i ∈ T, i ∈ ancestors G K) ∧ (¬ ∃ i ∈ T, i ∈ ancestors G X)) ∨
          DSep (bar G A) X T (A ∪ K)) ∧
        DSep (bar G (A ∪ T)) X B (A ∪ (K ∪ T))))) :
    viaAvg M T Y A B (K ∪ X) = viaAvg M T Y A B K := by
  rw [union_comm B K] at ci
  have h := viaObs M dc hG ht hat hay hak hab hty htk htb hyk hyb hbk.symm hxt hxy hxa hxk hxb
    hxk ci
  rw [union_comm K B] at h
  rw [viaAvg, av_split0 M hxk.symm, show B ∪ (K ∪ X) = X ∪ (B ∪ K) by ac_rfl, h, viaAvg]

end

noncomputable section
set_option maxHeartbeats 800000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}

variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

-- The last removal from K may choose a new part E at each step.
theorem viaK_step {R : Fin 6 → Finset (Fin n)} (h : Binding R t y)
    (hd : D_1_1 2 n G R) :
    viaAvg M (R 0) (R 1) (R 2) (R 3) (R 4 ∪ R 5) =
      viaAvg M (R 0) (R 1) (R 2) (R 3) (R 4) := by
  have d := h.disjoint
  refine viaK M dc hG h.treatment (d 2 0 (by decide)) (d 2 1 (by decide))
    (d 2 3 (by decide)) (d 2 4 (by decide)) (d 0 1 (by decide)) (d 0 3 (by decide))
    (d 0 4 (by decide)) (d 1 3 (by decide)) (d 1 4 (by decide)) (d 3 4 (by decide))
    (d 5 0 (by decide)) (d 5 1 (by decide)) (d 5 2 (by decide)) (d 5 3 (by decide))
    (d 5 4 (by decide)) ?_
  simp only [D_1_1, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    GraphCond.or, GraphCond.somePart, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion,
    List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty] at hd
  rcases hd with hy | ⟨E, he, hw, ht, hb⟩
  · exact Or.inl hy
  change E ⊆ R 2 at he
  have weight := part_weight M dc hG he (d 5 2 (by decide)) (d 2 4 (by decide))
    (d 5 4 (by decide)) hw
  refine Or.inr ⟨weight, ?_, ?_⟩
  · rcases ht with ht | ht
    · exact Or.inl ht
    change DSep (bar G (R 2 \ E ∪ E)) (R 5) (R 0) (R 2 \ E ∪ (R 4 ∪ E)) at ht
    rw [union_comm (R 4) E, ← union_assoc, sdiff_union_of_subset he] at ht
    exact Or.inr ht
  · change DSep (bar G (R 2 \ E ∪ (E ∪ R 0))) (R 5) (R 3)
      (R 2 \ E ∪ (R 4 ∪ (E ∪ R 0))) at hb
    rw [union_left_comm (R 4) E, ← union_assoc, ← union_assoc, sdiff_union_of_subset he] at hb
    exact hb

theorem via_step {R : Fin 5 → Finset (Fin n)} (h : Binding R t y)
    (i : Fin 3) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : D_1_1 i n G (isolateRole R i v)) :
    viaAvg M (R 0) (R 1) (R 2) (R 3) (R 4) =
      viaAvg M (R 0) (R 1) (remove R i v 2) (remove R i v 3) (remove R i v 4) := by
  have d := (iso_bind h hv).disjoint
  have ht := (iso_bind h hv).treatment
  have hat := d 2 0 (by decide)
  have hay := d 2 1 (by decide)
  have hab := d 2 3 (by decide)
  have hak := d 2 4 (by decide)
  have hty := d 0 1 (by decide)
  have htb := d 0 3 (by decide)
  have htk := d 0 4 (by decide)
  have hyb := d 1 3 (by decide)
  have hyk := d 1 4 (by decide)
  have hbk := d 3 4 (by decide)
  have hxt := d 5 0 (by decide)
  have hxy := d 5 1 (by decide)
  have hxa := d 5 2 (by decide)
  have hxb := d 5 3 (by decide)
  have hxk := d 5 4 (by decide)
  have eq := (sdiff_union_of_subset (singleton_subset_iff.mpr hv)).symm
  rcases three i with rfl | rfl | rfl
  · change R 2 = R 2 \ {v} ∪ {v} at eq
    rw [eq]
    simp only [D_1_1, Matrix.cons_val_zero, GraphCond.or, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty] at hd
    exact viaA M dc hG hat hay hab hak hty htb htk hyb hyk hxt hxy hxa hxb hxk hd
  · change R 3 = R 3 \ {v} ∪ {v} at eq
    rw [eq]
    simp only [D_1_1, Matrix.cons_val_one, Matrix.cons_val_zero, GraphCond.or, Crit.sets, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
      biUnion_empty, union_empty, bar_empty, under_empty] at hd
    exact viaB M dc hG ht hat hay hab hak hty htb htk hyb hyk hbk hxt hxy hxa hxb hxk hd
  · change R 4 = R 4 \ {v} ∪ {v} at eq
    have e := viaK_step M dc hG (R := isolateRole R 2 v) (iso_bind h hv) hd
    change viaAvg M (R 0) (R 1) (R 2) (R 3) (R 4 \ {v} ∪ {v}) =
      viaAvg M (R 0) (R 1) (R 2) (R 3) (R 4 \ {v}) at e
    rw [← eq] at e
    exact e

theorem via_pruned {R : Fin 5 → Finset (Fin n)} (h : Binding R t y)
    (hc : GraphCond.PrunedBy C_1_1.sets D_1_1 n G R) :
    viaAvg M (R 0) (R 1) (R 2) (R 3) (R 4) = act M (R 0) (R 1) ∅ := by
  induction hc with
  | base R hc =>
    simp only [Crit.sets, C_1_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_nil,
      biUnion_empty, bar_empty, under_empty] at hc
    rw [viaAvg, self_empty hc.1, self_empty hc.2.1, self_empty hc.2.2,
      empty_union, empty_union, av_empty, av_empty]
  | step R i v hv hd _ ih =>
    rw [via_step M dc hG h i v hv hd]
    have e := ih (rem_bind h hv)
    rcases three i with rfl | rfl | rfl <;> exact e

end

noncomputable section
set_option maxHeartbeats 800000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}

-- Regrouping after W_1 swaps the new observational part of A with the inner role.
def ctx (R : Fin 5 → Finset (Fin n)) : Fin 5 → Finset (Fin n) :=
  ![R 0, R 1, R 2, R 4, R 3]

theorem five (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  revert i
  decide

theorem ctx_bind {R : Fin 5 → Finset (Fin n)} (h : Binding R t y) :
    Binding (ctx R) t y := by
  let f : Fin 5 → Fin 5 := ![0,1,2,4,3]
  have inj : ∀ i j, i ≠ j → f i ≠ f j := by unfold f; decide
  have e (i : Fin 5) : ctx R i = R (f i) := by
    rcases five i with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine ⟨h.treatment,h.outcome,fun i j hij => ?_⟩
  rw [e i, e j]
  exact h.disjoint _ _ (inj i j hij)

-- Regrouping after W_1_1 just forgets the last role.
theorem regroup_trim (R : Fin 6 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3], [4]] R = fun i : Fin 5 => R i.castSucc := by
  have e (i : Fin 6) : roleUnion R [i] = R i := by simp [roleUnion]
  funext i
  rcases five i with rfl | rfl | rfl | rfl | rfl
  · exact e 0
  · exact e 1
  · exact e 2
  · exact e 3
  · exact e 4

theorem regroup_ctx (R : Fin 5 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [4], [3]] R = ctx R := by
  have e (i : Fin 5) : roleUnion R [i] = R i := by simp [roleUnion]
  funext i
  rcases five i with rfl | rfl | rfl | rfl | rfl
  · exact e 0
  · exact e 1
  · exact e 2
  · exact e 4
  · exact e 3

variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

theorem outcome_shrink {R : Fin 6 → Finset (Fin n)} (h : Binding R t y)
    (hy : DSep (bar G (R 2 ∪ R 0)) (R 1) (R 5) (R 2 ∪ (R 3 ∪ (R 4 ∪ R 0)))) :
    act M (R 2 ∪ R 0) (R 1) (R 3 ∪ (R 4 ∪ R 5)) =
      act M (R 2 ∪ R 0) (R 1) (R 3 ∪ R 4) := by
  have d := h.disjoint
  rw [show R 2 ∪ (R 3 ∪ (R 4 ∪ R 0)) = R 2 ∪ R 0 ∪ (R 3 ∪ R 4) by ac_rfl] at hy
  rw [show R 3 ∪ (R 4 ∪ R 5) = R 5 ∪ (R 3 ∪ R 4) by ac_rfl]
  exact act_obs M dc hG (jd (d 2 1 (by decide)) (d 0 1 (by decide)))
    (jd (d 2 5 (by decide)) (d 0 5 (by decide)))
    (jd (dj (d 2 3 (by decide)) (d 2 4 (by decide)))
        (dj (d 0 3 (by decide)) (d 0 4 (by decide))))
    (d 1 5 (by decide)) (dj (d 1 3 (by decide)) (d 1 4 (by decide)))
    (dj (d 5 3 (by decide)) (d 5 4 (by decide))) hy

theorem middle_remove {R : Fin 6 → Finset (Fin n)} (h : Binding R t y)
    (hd : D_1 2 n G R) :
    middle M (R 0) (R 1) (R 2) (R 3) (R 4 ∪ R 5) =
      middle M (R 0) (R 1) (R 2) (R 3) (R 4) := by
  simp only [D_1, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    GraphCond.or, GraphCond.somePart, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
  have d := h.disjoint
  have ci : DSep (bar G (R 2)) (R 0 ∪ R 1) (R 5) (R 2 ∪ (R 3 ∪ R 4)) ∨
      P M (R 5) (R 4) = act M (R 2) (R 5) (R 3 ∪ R 4) := by
    rcases hd with hy | ⟨E, he, hw, hb⟩
    · exact Or.inl hy
    change E ⊆ R 2 at he
    have weight := part_weight M dc hG he (d 5 2 (by decide)) (d 2 4 (by decide))
      (d 5 4 (by decide)) hw
    change DSep (bar G (R 2 \ E ∪ E)) (R 5) (R 3) (R 2 \ E ∪ (R 4 ∪ E)) at hb
    rw [union_comm (R 4) E, ← union_assoc, sdiff_union_of_subset he] at hb
    exact Or.inr (weight.trans (act_obs M dc hG (d 2 5 (by decide)) (d 2 3 (by decide))
      (d 2 4 (by decide)) (d 5 3 (by decide)) (d 5 4 (by decide)) (d 3 4 (by decide)) hb).symm)
  have num := remove_inner M dc hG (d 2 5 (by decide))
    (dj (d 2 0 (by decide)) (d 2 1 (by decide))) (d 2 3 (by decide)) (d 2 4 (by decide))
    (dj (d 5 0 (by decide)) (d 5 1 (by decide))) (d 5 3 (by decide)) (d 5 4 (by decide))
    (jd (d 0 3 (by decide)) (d 1 3 (by decide))) (jd (d 0 4 (by decide)) (d 1 4 (by decide))) ci
  have den := remove_inner M dc hG (d 2 5 (by decide)) (d 2 0 (by decide))
    (d 2 3 (by decide)) (d 2 4 (by decide)) (d 5 0 (by decide)) (d 5 3 (by decide))
    (d 5 4 (by decide)) (d 0 3 (by decide)) (d 0 4 (by decide))
    (ci.imp_left fun hs => (sepFirst hs.symm).symm)
  rw [middle, num, den, middle]

theorem middle_split {R : Fin 6 → Finset (Fin n)} (h : Binding R t y)
    (hw : W_1_1.HoldsSets G R) :
    middle M (R 0) (R 1) (R 2) (R 3) (R 4 ∪ R 5) =
      viaAvg M (R 0) (R 1) (R 2) (R 3) (R 4) := by
  simp only [W_1_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  have d := h.disjoint
  have hf := treatment_free M dc hG (d 2 0 (by decide))
    (dj (d 2 3 (by decide)) (d 2 5 (by decide))) (d 2 4 (by decide))
    (dj (d 0 3 (by decide)) (d 0 5 (by decide))) (d 0 4 (by decide))
    (jd (d 3 4 (by decide)) (d 5 4 (by decide))) hw.2.1
  rw [show R 3 ∪ R 5 ∪ R 4 = R 3 ∪ (R 4 ∪ R 5) by ac_rfl] at hf
  have hg := act_free M (dj (d 5 2 (by decide)) (d 5 0 (by decide)))
    (dj (d 5 1 (by decide)) (dj (d 5 3 (by decide)) (d 5 4 (by decide))))
  have ex := act_exchange M dc hG (d 2 1 (by decide)) (d 2 0 (by decide))
    (dj (d 2 3 (by decide)) (dj (d 2 4 (by decide)) (d 2 5 (by decide))))
    (d 1 0 (by decide))
    (dj (d 1 3 (by decide)) (dj (d 1 4 (by decide)) (d 1 5 (by decide))))
    (dj (d 0 3 (by decide)) (dj (d 0 4 (by decide)) (d 0 5 (by decide)))) hw.1.symm
  rw [middle, act_chain, ex, outcome_shrink M dc hG h hw.2.2.1, viaAvg]
  exact congrArg (av M (R 2 ∪ R 3) ∅)
    (weighted_split M dc hG (d 4 5 (by decide)) hw.2.2.2 (act_pos M _ _ _) hf hg)

theorem middle_final {R : Fin 6 → Finset (Fin n)} (h : Binding R t y)
    (hw : W_1_1.HoldsSets G R)
    (hp : GraphCond.PrunedBy C_1_1.sets D_1_1 n G (fun i : Fin 5 => R i.castSucc)) :
    middle M (R 0) (R 1) (R 2) (R 3) (R 4 ∪ R 5) = act M (R 0) (R 1) ∅ := by
  rw [middle_split M dc hG h hw]
  have e := via_pruned M dc hG (R := fun i : Fin 5 => R i.castSucc)
    (trim_bind (k := 3) h) hp
  exact e

theorem middle_valid {R : Fin 5 → Finset (Fin n)} (h : Binding R t y)
    (hc : H_1 n G R) :
    middle M (R 0) (R 1) (R 2) (R 3) (R 4) = act M (R 0) (R 1) ∅ := by
  unfold H_1 at hc
  induction hc with
  | base R hc =>
    rcases hc with hf | ⟨S, hs, hw, hp⟩
    · exact False.elim hf
    rw [regroup_trim] at hp
    have hr := split_bind (i := 2) h hs
    have e := middle_final M dc hG hr hw hp
    change middle M (R 0) (R 1) (R 2) (R 3) (R 4 \ S ∪ S) = act M (R 0) (R 1) ∅ at e
    change S ⊆ R 4 at hs
    rw [sdiff_union_of_subset hs] at e
    exact e
  | step R i v hv hd _ ih =>
    rcases three i with rfl | rfl | rfl
    · exact False.elim hd
    · exact False.elim hd
    have e := middle_remove M dc hG (iso_bind h hv) hd
    change middle M (R 0) (R 1) (R 2) (R 3) (R 4 \ {v} ∪ {v}) =
      middle M (R 0) (R 1) (R 2) (R 3) (R 4 \ {v}) at e
    change v ∈ R 4 at hv
    rw [sdiff_union_of_subset (singleton_subset_iff.mpr hv)] at e
    rw [e]
    exact ih (rem_bind h hv)

-- W_1 exchanges the residual part of the outer role for an action.
-- The same exchange for T alone follows by decomposition.
theorem split_case {R : Fin 5 → Finset (Fin n)} (h : Binding R t y)
    (hw : W_1.HoldsSets G R) (hp : H_1 n G (ctx R)) :
    shape M (R 0) (R 1) (R 2 ∪ R 4) (R 3) = act M (R 0) (R 1) ∅ := by
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty] at hw
  rw [union_comm (R 3) (R 4)] at hw
  have d := h.disjoint
  have ht := dj (d 0 4 (by decide)) (d 0 3 (by decide))
  have hy := dj (d 1 4 (by decide)) (d 1 3 (by decide))
  have ha := dj (d 2 4 (by decide)) (d 2 3 (by decide))
  have num := exchange M dc hG hw.symm (jd (d 0 2 (by decide)) (d 1 2 (by decide)))
    (jd ht hy) ha
  have den := exchange M dc hG (sepFirst hw).symm (d 0 2 (by decide)) ht ha
  unfold shape ratio q
  rw [union_assoc (R 2) (R 4) (R 3), num, den]
  have e := middle_valid M dc hG (R := ctx R) (ctx_bind h) hp
  change middle M (R 0) (R 1) (R 2) (R 4) (R 3) = act M (R 0) (R 1) ∅ at e
  rw [middle] at e
  exact e

theorem pruned_valid {R : Fin 4 → Finset (Fin n)} (h : Binding R t y) (hc : H n G R) :
    shape M (R 0) (R 1) (R 2) (R 3) = act M (R 0) (R 1) ∅ := by
  unfold H at hc
  induction hc with
  | base R hc =>
    rcases hc with hf | ⟨S, hs, hw, hp⟩
    · exact False.elim hf
    rw [regroup_ctx] at hp
    have e := split_case M dc hG (split_bind (i := 0) h hs) hw hp
    change shape M (R 0) (R 1) (R 2 \ S ∪ S) (R 3) = act M (R 0) (R 1) ∅ at e
    change S ⊆ R 2 at hs
    rw [sdiff_union_of_subset hs] at e
    exact e
  | step R i v hv hd _ ih =>
    rw [shape_step M dc hG h i v hv hd]
    have e := ih (rem_bind h hv)
    rcases two i with rfl | rfl <;> exact e

end

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hr hc card M x
  rw [eval_shape hr M, pruned_valid M (dc n card) hG hr hc, hr.treatment, hr.outcome,
    Model.effect_eq_cond M hG]
  rfl


end Aux32
open Aux32 (Fn total Free P av act dj jd de)

noncomputable section
set_option maxHeartbeats 800000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B X C K : Finset ι}

def norm60 (Y : Finset ι) (f : Fn V) := f / total Y f

def q60 (T Y A B : Finset ι) := av M B ∅ (P M T (Y ∪ (A ∪ B)))
def ratio60 (T Y A B : Finset ι) := norm60 Y (q60 M T Y A B * P M Y A)
def shape60 (T Y A B : Finset ι) := av M A ∅ (ratio60 M T Y A B)

theorem norm60_scale {f g c : Fn V} (he : f = c * g)
    (hp : ∀ x, 0 < c x) (hf : Free Y c) : norm60 Y f = norm60 Y g := by
  rw [norm60, he, Aux32.total_mul hf]
  funext x
  exact mul_div_mul_left _ _ (hp x).ne'

theorem norm60_cond (hy : Disjoint Y K) : norm60 Y (P M Y K) = P M Y K := by
  have h : total Y (P M Y K) = 1 := by
    have e := Aux32.total_cond M.joint (A := Y) (B := ∅) (S := K) (by simpa using hy)
    rw [union_empty] at e
    funext x
    rw [P, e, cond, empty_union, div_self (Aux32.obs_pos M _ _).ne']
    rfl
  rw [norm60, h, div_one]

theorem ratio60_free (hx : Disjoint X (T ∪ (Y ∪ (A ∪ B)))) :
    Free X (ratio60 M T Y A B) := by
  have hxb : Disjoint X B := (disjoint_union_right.mp (disjoint_union_right.mp
    (disjoint_union_right.mp hx).2).2).2
  have hxy : Disjoint X Y := (disjoint_union_right.mp (disjoint_union_right.mp hx).2).1
  have hxa : Disjoint X A := (disjoint_union_right.mp (disjoint_union_right.mp
    (disjoint_union_right.mp hx).2).2).1
  have hq : Free X (q60 M T Y A B) := Aux32.av_free M (de hxb) (Aux32.Pfree M hx)
  have h := hq.mul (Aux32.Pfree M (dj hxy hxa))
  exact h.div (h.totalOf hxy)

theorem eval_shape60 {n : ℕ} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} (hr : Binding R t y)
    {G' : Graph (Fin n)} {V' : Fin n → Type} [∀ i, Fintype (V' i)] [∀ i, DecidableEq (V' i)]
    (N : Model G' V') (x : ∀ j, V' j) :
    (F.bindSets R).eval N.joint x = shape60 N (R 0) (R 1) (R 2) (R 3) x := by
  have hf := Aux32.Pfree N (dj (hr.disjoint 3 1 (by decide)) (hr.disjoint 3 2 (by decide)))
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, SetFormula.eval_div]
  change av N (R 2) ∅ (total (R 3) (P N (R 3) ∅ *
    (P N (R 0) (R 1 ∪ (R 2 ∪ R 3)) * P N (R 1) (R 2))) /
    total (R 1 ∪ R 3) (P N (R 3) ∅ *
    (P N (R 0) (R 1 ∪ (R 2 ∪ R 3)) * P N (R 1) (R 2)))) x = _
  rw [Aux32.total_union (hr.disjoint 1 3 (by decide))]
  have e : total (R 3) (P N (R 3) ∅ *
    (P N (R 0) (R 1 ∪ (R 2 ∪ R 3)) * P N (R 1) (R 2))) =
    q60 N (R 0) (R 1) (R 2) (R 3) * P N (R 1) (R 2) := by
    rw [← mul_assoc, mul_comm (P N (R 3) ∅ * _), Aux32.total_mul hf, mul_comm]
    rfl
  rw [e]
  rfl

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem q60_simple (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hs : DSep G T B (A ∪ Y) ∨ DSep G B (A ∪ Y) ∅) :
    q60 M T Y A B = P M T (Y ∪ A) := by
  unfold q60
  rw [show Y ∪ (A ∪ B) = B ∪ (A ∪ Y) by ac_rfl]
  have e : av M B ∅ (P M T (B ∪ ((A ∪ Y) ∪ ∅))) = P M T ((A ∪ Y) ∪ ∅) :=
    Aux32.collapse M dc hG (dj htb.symm (de (dj hab.symm hyb.symm)))
      (de (dj hta hty)) (by simp) (by simpa only [union_empty] using hs)
  simpa only [union_empty, union_comm A Y] using e

theorem ratio60_simple (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hs : DSep G T B (A ∪ Y) ∨ DSep G B (A ∪ Y) ∅) :
    ratio60 M T Y A B = P M Y (T ∪ A) := by
  rw [ratio60, q60_simple M dc hG hyt.symm hta htb hya hyb hab hs]
  have e : P M T (Y ∪ A) * P M Y A = P M T A * P M Y (T ∪ A) := by
    rw [mul_comm (P M T (Y ∪ A)), ← Aux32.Pchain M Y T A, union_comm Y T, Aux32.Pchain]
  rw [norm60_scale e (Aux32.Ppos M T A) (Aux32.Pfree M (dj hyt hya)), norm60_cond M (dj hyt hya)]

theorem ratio60_no_y (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hs : DSep G T Y (A ∪ B)) : ratio60 M T Y A B = P M Y A := by
  have e : q60 M T Y A B = av M B ∅ (P M T (A ∪ B)) := by
    rw [q60, Aux32.obs M dc hG hs hty (dj hta htb) (dj hya hyb)]
  have hf : Free Y (av M B ∅ (P M T (A ∪ B))) :=
    Aux32.av_free M (de hyb) (Aux32.Pfree M (dj hty.symm (dj hya hyb)))
  rw [ratio60, e, norm60_scale rfl (Aux32.av_pos M B ∅ (Aux32.Ppos M T (A ∪ B))) hf,
    norm60_cond M hya]

theorem shape60_to32 (hyt : Disjoint Y T) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hs : DSep G Y B A) : shape60 M T Y A B = Aux32.shape M T Y A B := by
  have e : q60 M T Y A B * P M Y A = Aux32.q M (T ∪ Y) A B := by
    unfold q60 Aux32.q
    rw [mul_comm _ (P M Y A), ← Aux32.av_mul M (Aux32.Pfree M (dj hyb.symm hab.symm)),
      ← Aux32.obs M dc hG hs hyb hya hab.symm, union_comm B A, ← Aux32.Pchain M Y T (A ∪ B), union_comm Y T]
  rw [shape60, ratio60, norm60, e, Aux32.total_q M hyt hya hyb]
  rfl

end
noncomputable section
set_option maxHeartbeats 800000
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

theorem base60 {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    (hR : Binding R t y) (hc : C.HoldsSets G R) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  have hyt := hR.disjoint 1 0 (by decide)
  have hta := hR.disjoint 0 2 (by decide)
  have htb := hR.disjoint 0 3 (by decide)
  have hya := hR.disjoint 1 2 (by decide)
  have hyb := hR.disjoint 1 3 (by decide)
  have hab := hR.disjoint 2 3 (by decide)
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hc
  rw [eval_shape60 hR, shape60]
  rcases hc with ⟨hn, hs⟩ | ⟨hs, rest⟩
  · rw [ratio60_no_y M dc hG hyt.symm hta htb hya hyb hs]
    have tot := Aux32.av_total M (A := R 2) (B := R 1) (S := ∅) (de hya.symm)
    rw [union_empty] at tot
    rw [tot, hR.outcome, M.effect_eq_cond hG]
    apply (Aux62.Aux13.unchanged M dc hG (by simpa [hR.treatment, hR.outcome] using hyt.symm) ?_ x).symm
    simpa only [hR.treatment, hR.outcome, mem_singleton, exists_eq_left] using hn
  · rw [ratio60_simple M dc hG hyt hya hyb hta htb hab (Or.inl hs)]
    rcases rest with ⟨hn, he⟩ | ⟨he, hu⟩
    · rw [hR.treatment, hR.outcome]
      apply Aux62.Aux13.adjust M dc hG
        (by simpa only [hR.treatment, hR.outcome] using hyt)
        (by simpa only [hR.outcome] using hya)
        (by simpa only [hR.treatment] using hta) ?_ ?_ x
      · simpa only [hR.treatment, mem_singleton, exists_eq_left] using hn
      · simpa only [hR.treatment, hR.outcome] using he.symm
    · have e : P M (R 1) (R 0 ∪ R 2) = P M (R 1) (R 0) := by
        rw [union_comm]
        exact Aux32.obs M dc hG hu hya hyt hta.symm
      rw [e, Aux32.av_const M (by simp) (Aux32.Pfree M (dj hya.symm hta.symm)),
        ← union_empty (R 0), Aux32.exchange M dc hG he.symm hyt (by simp) (by simp)]
      rw [hR.treatment, hR.outcome]
      exact (M.effect_eq_cond hG t y x).symm

end

theorem sufficient_base60 : Formula.SetSufficient F C.sets := by
  intro dc n G hG R t y hR hc card M x
  exact base60 M (dc n card) hG hR hc x
noncomputable section
set_option maxHeartbeats 800000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
variable {T Y A B X : Finset ι}
include dc hG

theorem removeB60 (hyt : Disjoint Y T) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hxt : Disjoint X T) (hxy : Disjoint X Y) (hxa : Disjoint X A) (hxb : Disjoint X B)
    (ci : DSep G T X (A ∪ (B ∪ Y)) ∨ DSep G (A ∪ Y) X B) :
    shape60 M T Y A (B ∪ X) = shape60 M T Y A B := by
  have e : q60 M T Y A (B ∪ X) = q60 M T Y A B := by
    unfold q60
    rw [Aux32.av_split0 M hxb.symm, show Y ∪ (A ∪ (B ∪ X)) = X ∪ ((A ∪ Y) ∪ B) by ac_rfl]
    have hs : DSep G T X ((A ∪ Y) ∪ B) ∨ DSep G X (A ∪ Y) B := by
      simpa only [union_left_comm, union_assoc, union_comm] using ci.imp_right DSep.symm
    rw [Aux32.collapse M dc hG (dj hxt (dj (dj hxa hxy) hxb))
      (dj (dj hta hyt.symm) htb) (jd hab hyb) hs]
    rw [show (A ∪ Y) ∪ B = Y ∪ (A ∪ B) by ac_rfl]
  rw [shape60, ratio60, e]
  rfl

theorem ratio60_removeA (hyt : Disjoint Y T) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hxt : Disjoint X T) (hxy : Disjoint X Y) (hxa : Disjoint X A) (hxb : Disjoint X B)
    (ci : (DSep G T X (A ∪ (B ∪ Y)) ∧ DSep G Y X A) ∨
      (DSep G B X (A ∪ Y) ∧ DSep G (B ∪ Y) X (A ∪ T))) :
    ratio60 M T Y (A ∪ X) B = ratio60 M T Y A B := by
  rcases ci with ⟨ht,hy⟩ | ⟨hb,hby⟩
  · have e : q60 M T Y (A ∪ X) B = q60 M T Y A B := by
      unfold q60
      rw [show Y ∪ (A ∪ X ∪ B) = X ∪ (A ∪ (B ∪ Y)) by ac_rfl,
        Aux32.obs M dc hG ht hxt.symm (dj hta (dj htb hyt.symm)) (dj hxa (dj hxb hxy)),
        show A ∪ (B ∪ Y) = Y ∪ (A ∪ B) by ac_rfl]
    rw [ratio60, e, union_comm A X, Aux32.obs M dc hG hy hxy.symm hya hxa]
    rfl
  · have ex : P M X (B ∪ (Y ∪ A)) = P M X (Y ∪ A) := by
      rw [union_comm Y A]
      exact Aux32.obs M dc hG hb.symm hxb (dj hxa hxy) (dj hab.symm hyb.symm)
    have ext : P M X (T ∪ (Y ∪ (A ∪ B))) = P M X (T ∪ A) := by
      have e := Aux32.obs M dc hG hby.symm (dj hxb hxy) (dj hxa hxt)
        (jd (dj hab.symm htb.symm) (dj hya hyt))
      convert e using 1 <;> congr 1 <;> ext i <;> simp only [mem_union] <;> tauto
    let c := P M X (T ∪ A) / P M X A
    have point : P M T (Y ∪ ((A ∪ X) ∪ B)) * P M Y (A ∪ X) =
        c * (P M T (Y ∪ (A ∪ B)) * P M Y A) := by
      funext z
      have h1 := Aux62.bayes M X Y A z
      have h2 := Aux62.bayes M X T (Y ∪ (A ∪ B)) z
      have h3 := congrFun ex z
      have h4 := congrFun ext z
      have rearr : P M T (Y ∪ ((A ∪ X) ∪ B)) z = P M T (X ∪ (Y ∪ (A ∪ B))) z := by
        congr 1; ac_rfl
      have rearrY : P M Y (A ∪ X) z = P M Y (X ∪ A) z := by rw [union_comm A X]
      have rearrX : P M X (Y ∪ (A ∪ B)) z = P M X (B ∪ (Y ∪ A)) z := by congr 1; ac_rfl
      change _ = (P M X (T ∪ A) z / P M X A z) * _
      simp only [Pi.mul_apply]
      rw [rearr, rearrY]
      change cond M.joint T (X ∪ (Y ∪ (A ∪ B))) z * cond M.joint Y (X ∪ A) z = _
      change cond M.joint X (Y ∪ A) z * cond M.joint Y A z =
        cond M.joint Y (X ∪ A) z * cond M.joint X A z at h1
      change cond M.joint X (T ∪ (Y ∪ (A ∪ B))) z * cond M.joint T (Y ∪ (A ∪ B)) z =
        cond M.joint T (X ∪ (Y ∪ (A ∪ B))) z * cond M.joint X (Y ∪ (A ∪ B)) z at h2
      change _ = cond M.joint X (T ∪ A) z at h4
      change _ = cond M.joint X (Y ∪ A) z at h3
      have hx := Aux32.Ppos M X (Y ∪ A) z
      have hxa' := Aux32.Ppos M X A z
      rw [← rearrX] at h3
      simp only [P] at h3 h4 hx hxa' ⊢
      rw [h4, h3] at h2
      apply (mul_right_cancel₀ hxa'.ne')
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hxa'.ne']
      nlinarith [congrArg (fun v : ℝ => cond M.joint T (X ∪ (Y ∪ (A ∪ B))) z * v) h1,
        congrArg (fun v : ℝ => cond M.joint Y A z * v) h2]
    have hf : Free B c := (Aux32.Pfree M (dj hxb.symm (dj htb.symm hab.symm))).div
      (Aux32.Pfree M (dj hxb.symm hab.symm))
    have he : q60 M T Y (A ∪ X) B * P M Y (A ∪ X) =
        c * (q60 M T Y A B * P M Y A) := by
      unfold q60
      rw [mul_comm _ (P M Y (A ∪ X)), ← Aux32.av_mul M (Aux32.Pfree M (dj hyb.symm (dj hab.symm hxb.symm))),
        mul_comm (P M Y (A ∪ X)), point, Aux32.av_mul M hf,
        mul_comm (P M T (Y ∪ (A ∪ B))), Aux32.av_mul M (Aux32.Pfree M (dj hyb.symm hab.symm)),
        mul_comm (P M Y A)]
    apply norm60_scale he (fun z => div_pos (Aux32.Ppos M _ _ z) (Aux32.Ppos M _ _ z))
      ((Aux32.Pfree M (dj hxy.symm (dj hyt hya))).div (Aux32.Pfree M (dj hxy.symm hya)))

theorem removeA60 (hyt : Disjoint Y T) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hxt : Disjoint X T) (hxy : Disjoint X Y) (hxa : Disjoint X A) (hxb : Disjoint X B)
    (ci : (DSep G T X (A ∪ (B ∪ Y)) ∧ DSep G Y X A) ∨
      (DSep G B X (A ∪ Y) ∧ DSep G (B ∪ Y) X (A ∪ T))) :
    shape60 M T Y (A ∪ X) B = shape60 M T Y A B := by
  rw [shape60, ratio60_removeA M dc hG hyt hta htb hya hyb hab hxt hxy hxa hxb ci,
    Aux32.av_split0 M hxa.symm, Aux32.av_const M hxa (ratio60_free M (dj hxt (dj hxy (dj hxa hxb))))]
  rfl

end

noncomputable section
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

theorem removal60 {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) :
    shape60 M (R 0) (R 1) (R 2) (R 3) =
      shape60 M (R 0) (R 1) (remove R i v 2) (remove R i v 3) := by
  have d := (Aux32.iso_bind h hv).disjoint
  have hyt := d 1 0 (by decide)
  have hta := d 0 2 (by decide)
  have htb := d 0 3 (by decide)
  have hya := d 1 2 (by decide)
  have hyb := d 1 3 (by decide)
  have hab := d 2 3 (by decide)
  have hxt := d 4 0 (by decide)
  have hxy := d 4 1 (by decide)
  have hxa := d 4 2 (by decide)
  have hxb := d 4 3 (by decide)
  have eq := (sdiff_union_of_subset (singleton_subset_iff.mpr hv)).symm
  rcases Aux32.two i with rfl | rfl
  · change R 2 = R 2 \ {v} ∪ {v} at eq
    rw [eq]
    simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty] at hd
    exact removeA60 M dc hG hyt hta htb hya hyb hab hxt hxy hxa hxb hd
  · change R 3 = R 3 \ {v} ∪ {v} at eq
    rw [eq]
    simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty] at hd
    exact removeB60 M dc hG hyt hta htb hya hyb hab hxt hxy hxa hxb hd
end
noncomputable section
set_option maxHeartbeats 800000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
variable {T Y A B S : Finset ι}
include dc hG

theorem shape60_split (hyt : Disjoint Y T) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hst : Disjoint S T) (hsy : Disjoint S Y) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hs : DSep G T S (A ∪ (B ∪ Y)))
    (hw : DSep G T B (A ∪ Y) ∨ DSep G B (A ∪ Y) ∅) (x : ∀ j, V j) :
    shape60 M T Y (A ∪ S) B x = Aux62.average M T Y S A x := by
  have eq : q60 M T Y (A ∪ S) B = q60 M T Y A B := by
    unfold q60
    rw [show Y ∪ (A ∪ S ∪ B) = S ∪ (A ∪ (B ∪ Y)) by ac_rfl,
      Aux32.obs M dc hG hs hst.symm (dj hta (dj htb hyt.symm)) (dj hsa (dj hsb hsy)),
      show A ∪ (B ∪ Y) = Y ∪ (A ∪ B) by ac_rfl]
  rw [shape60, ratio60, eq, q60_simple M dc hG hyt.symm hta htb hya hyb hab hw,
    Aux62.average_joint, union_comm S A]
  change av M (A ∪ S) ∅ (norm60 Y (P M T (Y ∪ A) * P M Y (A ∪ S))) x = _
  congr 1
  funext z
  rw [union_comm A S]
  rfl

end

noncomputable section
set_option maxHeartbeats 800000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

theorem via1_60 (all : DoCalculusAll) {R : Fin 4 → Finset (Fin n)} (hR : Binding R t y)
    (hw : W_1.HoldsSets G R) (hc : H_1 n G (regroup ![[0], [1], [2], []] R))
    (card : Fin n → ℕ) (N : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval N.joint x = N.effect t y x := by
  have er : regroup ![[0], [1], [2], []] R = ![R 0, R 1, R 2, ∅] := by
    funext i; fin_cases i <;> simp [regroup, roleUnion]
  rw [er] at hc
  have hb : Binding ![R 0, R 1, R 2, ∅] t y :=
    Aux62.binding_regroup hR (S := R 2) subset_union_left
  have hv := Aux62.Aux13.sufficient all n G hG _ t y hb hc card N x
  rw [Aux62.Aux13.eval_average] at hv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at hv
  have he : Aux62.Aux13.average N (R 0) (R 1) (R 2) ∅ x =
      av N (R 2) ∅ (P N (R 1) (R 0 ∪ R 2)) x := by
    rw [Aux62.Aux13.average_swap, Aux62.Aux13.average_empty]
    rfl
  rw [he] at hv
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  rw [eval_shape60 hR, shape60, ratio60_simple N (all n card) hG
    (hR.disjoint 1 0 (by decide)) (hR.disjoint 1 2 (by decide))
    (hR.disjoint 1 3 (by decide)) (hR.disjoint 0 2 (by decide))
    (hR.disjoint 0 3 (by decide)) (hR.disjoint 2 3 (by decide)) hw]
  exact hv

theorem via3_60 (all : DoCalculusAll) {R : Fin 4 → Finset (Fin n)} (hR : Binding R t y)
    (hw : W_3.HoldsSets G R) (hc : H_3 n G (regroup ![[0], [1], [2], [3]] R))
    (card : Fin n → ℕ) (N : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval N.joint x = N.effect t y x := by
  have er : regroup ![[0], [1], [2], [3]] R = R := by
    funext i; fin_cases i <;> simp [regroup, roleUnion]
  rw [er] at hc
  have hv := Aux32.sufficient all n G hG R t y hR hc card N x
  rw [Aux32.eval_shape hR] at hv
  simp only [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  rw [eval_shape60 hR, shape60_to32 N (all n card) hG
    (hR.disjoint 1 0 (by decide)) (hR.disjoint 0 2 (by decide))
    (hR.disjoint 0 3 (by decide)) (hR.disjoint 1 2 (by decide))
    (hR.disjoint 1 3 (by decide)) (hR.disjoint 2 3 (by decide)) hw]
  exact hv

theorem via2_60 (all : DoCalculusAll) {R : Fin 4 → Finset (Fin n)} (hR : Binding R t y)
    (hc : GraphCond.via 0 W_2 ![[0], [1], [4], [2]] H_2 n G R)
    (card : Fin n → ℕ) (N : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval N.joint x = N.effect t y x := by
  obtain ⟨S, hS, hw, hc⟩ := hc
  let Q := isolateSet R 0 S
  have hq := Aux32.split_bind hR hS
  have er : regroup ![[0], [1], [4], [2]] Q = ![Q 0, Q 1, Q 4, Q 2] := by
    funext i; fin_cases i <;> simp [regroup, roleUnion]
  change H_2 n G (regroup ![[0], [1], [4], [2]] Q) at hc
  rw [er] at hc
  have hb : Binding ![Q 0, Q 1, Q 4, Q 2] t y := by
    refine ⟨hq.treatment, hq.outcome, ?_⟩
    intro i j hij
    let p : Fin 4 → Fin 5 := ![0, 1, 4, 2]
    have hp : Function.Injective p := by decide
    have ei (a : Fin 4) : ![Q 0, Q 1, Q 4, Q 2] a = Q (p a) := by
      fin_cases a <;> rfl
    rw [ei i, ei j]
    exact hq.disjoint _ _ (hp.ne hij)
  have hv := Aux62.sufficient all n G hG _ t y hb hc card N x
  rw [Aux62.eval_average] at hv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at hv
  change W_2.HoldsSets G Q at hw
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  have e : R 2 = Q 2 ∪ Q 4 := (sdiff_union_of_subset hS).symm
  rw [eval_shape60 hR, show R 0 = Q 0 from rfl, show R 1 = Q 1 from rfl,
    show R 3 = Q 3 from rfl, e, shape60_split N (all n card) hG
    (hq.disjoint 1 0 (by decide)) (hq.disjoint 0 2 (by decide))
    (hq.disjoint 0 3 (by decide)) (hq.disjoint 1 2 (by decide))
    (hq.disjoint 1 3 (by decide)) (hq.disjoint 2 3 (by decide))
    (hq.disjoint 4 0 (by decide)) (hq.disjoint 4 1 (by decide))
    (hq.disjoint 4 2 (by decide)) (hq.disjoint 4 3 (by decide)) hw.1 hw.2]
  exact hv
end
noncomputable section
set_option maxHeartbeats 1000000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B X C E : Finset ι}

def q4 (T Y A B C : Finset ι) := av M B ∅ (act M C T (Y ∪ (A ∪ B)))

theorem q4_pos (T Y A B C : Finset ι) (x : ∀ j, V j) : 0 < q4 M T Y A B C x :=
  Aux32.av_pos M B ∅ (fun z => div_pos (M.marg_doJoint_pos _ _ _) (M.marg_doJoint_pos _ _ _)) x

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem q4_base (hct : Disjoint C T) (hcy : Disjoint C Y) (hca : Disjoint C A)
    (hcb : Disjoint C B) (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hs : DSep (bar G C) T (Y ∪ B) (A ∪ C) ∨
      DSep (bar G C) T Y (A ∪ (B ∪ C))) : Free Y (q4 M T Y A B C) := by
  have sep : DSep (bar G C) T Y (C ∪ (A ∪ B)) := by
    rcases hs with hs | hs
    · have h := Aux32.sepPart hs (B' := Y) (S' := B ∪ (A ∪ C))
        subset_union_left subset_union_right (by intro i; simp only [mem_union]; tauto)
      simpa only [union_assoc, union_comm, union_left_comm] using h
    · simpa only [union_assoc, union_comm, union_left_comm] using hs
  rw [q4, Aux32.act_obs M dc hG hct hcy (dj hca hcb) hty (dj hta htb) (dj hya hyb) sep]
  exact Aux32.av_free M (de hyb) (Aux32.act_free M hcy.symm (dj hty.symm (dj hya hyb)))

theorem q4_removeA (hct : Disjoint C T) (hcy : Disjoint C Y) (hca : Disjoint C A)
    (hcb : Disjoint C B) (hcx : Disjoint C X) (hty : Disjoint T Y)
    (hta : Disjoint T A) (htb : Disjoint T B) (htx : Disjoint T X)
    (hxy : Disjoint X Y) (hxa : Disjoint X A) (hxb : Disjoint X B)
    (hs : DSep (bar G C) T X (A ∪ (B ∪ (Y ∪ C)))) :
    q4 M T Y (A ∪ X) B C = q4 M T Y A B C := by
  have sep : DSep (bar G C) T X (C ∪ (Y ∪ (A ∪ B))) := by
    simpa only [union_assoc, union_comm, union_left_comm] using hs
  unfold q4
  rw [show Y ∪ (A ∪ X ∪ B) = X ∪ (Y ∪ (A ∪ B)) by ac_rfl,
    Aux32.act_obs M dc hG hct hcx (dj hcy (dj hca hcb)) htx (dj hty (dj hta htb))
      (dj hxy (dj hxa hxb)) sep]

theorem q4_removeB (hct : Disjoint C T) (hcy : Disjoint C Y) (hca : Disjoint C A)
    (hcb : Disjoint C B) (hcx : Disjoint C X) (hty : Disjoint T Y)
    (hta : Disjoint T A) (htb : Disjoint T B) (htx : Disjoint T X)
    (hxy : Disjoint X Y) (hxa : Disjoint X A) (hxb : Disjoint X B)
    (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hs : DSep (bar G C) T X (A ∪ (B ∪ (Y ∪ C))) ∨
      P M X B = act M C X (Y ∪ (A ∪ B))) :
    q4 M T Y A (B ∪ X) C = q4 M T Y A B C := by
  have sep : DSep (bar G C) T X (C ∪ ((Y ∪ A) ∪ B)) ∨
      P M X B = act M C X ((Y ∪ A) ∪ B) := by
    simpa only [union_assoc, union_comm, union_left_comm] using hs
  have e := Aux32.remove_inner M dc hG hcx hct (dj hcy hca) hcb htx.symm
    (dj hxy hxa) hxb (dj hty hta) htb sep
  unfold q4
  simpa only [union_assoc] using e

-- A conditional weight obtained by exchanging the residual intervention,
-- adding the isolated part by Rule 3, and dropping the extra observations.
theorem q4_partweight (hcx : Disjoint C X) (hce : Disjoint C E) (hcb : Disjoint C B)
    (hcy : Disjoint C Y) (hca : Disjoint C A)
    (hex : Disjoint E X) (heb : Disjoint E B) (hey : Disjoint E Y) (hea : Disjoint E A)
    (hxb : Disjoint X B) (hxy : Disjoint X Y) (hxa : Disjoint X A)
    (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hs : DSep G X C B ∧ DSep (under G C) X C B ∧
      (¬ ∃ i ∈ E, i ∈ ancestors (bar G C) B) ∧
      DSep (bar G (C ∪ E)) X E (B ∪ C) ∧
      DSep (bar G (C ∪ E)) X (A ∪ Y) (B ∪ (C ∪ E))) :
    P M X B = act M (C ∪ E) X (Y ∪ (A ∪ B)) := by
  have e1 := Aux32.obs M dc hG hs.1 hcx.symm hxb hcb
  have e2 := Aux32.exchange M dc hG hs.2.1 hcx.symm hxb hcb
  have e3 := Aux32.act_drop M dc hG hcx hce hcb hex.symm hxb heb hs.2.2.1
    (by simpa only [union_comm E C, union_comm C B] using hs.2.2.2.1)
  have e4 := Aux32.act_obs M dc hG (jd hcx hex) (jd (dj hca hcy) (dj hea hey))
    (jd hcb heb) (dj hxa hxy) hxb (jd hab hyb)
    (by simpa only [union_comm (C ∪ E) B] using hs.2.2.2.2)
  rw [← e1, e2, ← e3, union_comm E C, ← e4]
  congr 1
  ac_rfl
end
noncomputable section
set_option maxHeartbeats 1000000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

theorem q4_step {R : Fin 5 → Finset (Fin n)} (hR : Binding R t y)
    (i : Fin 3) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : D_4 i n G (isolateRole R i v)) :
    q4 M (R 0) (R 1) (R 2) (R 3) (R 4) =
      q4 M (R 0) (R 1) (remove R i v 2) (remove R i v 3) (remove R i v 4) := by
  let Q := isolateRole R i v
  have bq : Binding Q t y := Aux32.iso_bind hR hv
  have d := bq.disjoint
  have hct := d 4 0 (by decide)
  have hcy := d 4 1 (by decide)
  have hca := d 4 2 (by decide)
  have hcb := d 4 3 (by decide)
  have hcx := d 4 5 (by decide)
  have hty := d 0 1 (by decide)
  have hta := d 0 2 (by decide)
  have htb := d 0 3 (by decide)
  have htx := d 0 5 (by decide)
  have hxy := d 5 1 (by decide)
  have hxa := d 5 2 (by decide)
  have hxb := d 5 3 (by decide)
  have hyb := d 1 3 (by decide)
  have hab := d 2 3 (by decide)
  have eq := (sdiff_union_of_subset (singleton_subset_iff.mpr hv)).symm
  rcases Aux32.three i with rfl | rfl | rfl
  · change R 2 = R 2 \ {v} ∪ {v} at eq
    rw [eq]
    simp only [D_4, Matrix.cons_val_zero, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty] at hd
    exact q4_removeA M dc hG hct hcy hca hcb hcx hty hta htb htx hxy hxa hxb hd
  · change R 3 = R 3 \ {v} ∪ {v} at eq
    rw [eq]
    change D_4 1 n G Q at hd
    simp only [D_4, Matrix.cons_val_one, Matrix.cons_val_zero, GraphCond.or] at hd
    apply q4_removeB M dc hG hct hcy hca hcb hcx hty hta htb htx hxy hxa hxb hyb hab
    rcases hd with hs | hs
    · left
      simpa only [Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, under_empty] using hs
    · right
      obtain ⟨E, he, hs⟩ := hs
      let L := isolateSet Q 2 E
      have bl : Binding L t y := Aux32.split_bind bq he
      have e0 : L 0 = Q 0 := rfl
      have e1 : L 1 = Q 1 := rfl
      have e2 : L 2 = Q 2 := rfl
      have e3 : L 3 = Q 3 := rfl
      have e4 : L 4 = Q 4 \ E := rfl
      have e5 : L 5 = Q 5 := rfl
      have e6 : L 6 = E := rfl
      change Crit.HoldsSets G L _ at hs
      simp only [Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hs
      have h := q4_partweight M dc hG (bl.disjoint 4 5 (by decide)) (bl.disjoint 4 6 (by decide))
        (bl.disjoint 4 3 (by decide)) (bl.disjoint 4 1 (by decide)) (bl.disjoint 4 2 (by decide))
        (bl.disjoint 6 5 (by decide)) (bl.disjoint 6 3 (by decide)) (bl.disjoint 6 1 (by decide))
        (bl.disjoint 6 2 (by decide)) (bl.disjoint 5 3 (by decide)) (bl.disjoint 5 1 (by decide))
        (bl.disjoint 5 2 (by decide)) (bl.disjoint 1 3 (by decide)) (bl.disjoint 2 3 (by decide)) hs
      simp only [e0,e1,e2,e3,e4,e5,e6] at h
      rw [show Q 4 \ E ∪ E = Q 4 from sdiff_union_of_subset he] at h
      exact h
  · change False at hd
    exact hd.elim

theorem q4_pruned {R : Fin 5 → Finset (Fin n)} (hR : Binding R t y)
    (hc : GraphCond.PrunedBy C_4.sets D_4 n G R) :
    Free (R 1) (q4 M (R 0) (R 1) (R 2) (R 3) (R 4)) := by
  induction hc with
  | base R hc =>
    simp only [C_4, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hc
    exact q4_base M dc hG (hR.disjoint 4 0 (by decide)) (hR.disjoint 4 1 (by decide))
      (hR.disjoint 4 2 (by decide)) (hR.disjoint 4 3 (by decide)) (hR.disjoint 0 1 (by decide))
      (hR.disjoint 0 2 (by decide)) (hR.disjoint 0 3 (by decide)) (hR.disjoint 1 2 (by decide))
      (hR.disjoint 1 3 (by decide)) hc
  | step R i v hv hd hc ih =>
    rw [q4_step M dc hG hR i v hv hd]
    have e0 : remove R i v 0 = R 0 := Function.update_of_ne (Fin.succ_ne_zero _).symm _ _
    have e1 : remove R i v 1 = R 1 := Function.update_of_ne (Fin.succ_succ_ne_one _).symm _ _
    have h := ih (Aux32.rem_bind hR hv)
    simpa only [e0,e1] using h

theorem via4_60 {R : Fin 4 → Finset (Fin n)} (hR : Binding R t y)
    (hc : GraphCond.via 0 W_4 ![[0], [1], [2], [3], [4]]
      (GraphCond.PrunedBy C_4.sets D_4) n G R) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  obtain ⟨S,hS,hw,hc⟩ := hc
  let Q := isolateSet R 0 S
  have hq : Binding Q t y := Aux32.split_bind hR hS
  have er : regroup ![[0], [1], [2], [3], [4]] Q = Q := by
    funext i; fin_cases i <;> simp [regroup, roleUnion]
  change GraphCond.PrunedBy C_4.sets D_4 n G (regroup ![[0], [1], [2], [3], [4]] Q) at hc
  rw [er] at hc
  have free := q4_pruned M dc hG hq hc
  change W_4.HoldsSets G Q at hw
  simp only [W_4, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  have eq : q60 M (R 0) (R 1) (R 2) (R 3) = q4 M (Q 0) (Q 1) (Q 2) (Q 3) (Q 4) := by
    have e : R 2 = Q 2 ∪ Q 4 := (sdiff_union_of_subset hS).symm
    rw [q60, e, show R 0 = Q 0 from rfl, show R 1 = Q 1 from rfl, show R 3 = Q 3 from rfl]
    rw [show Q 1 ∪ (Q 2 ∪ Q 4 ∪ Q 3) = Q 4 ∪ (Q 2 ∪ (Q 3 ∪ Q 1)) by ac_rfl,
      Aux32.exchange M dc hG hw.2 (hq.disjoint 0 4 (by decide))
        (dj (hq.disjoint 0 2 (by decide)) (dj (hq.disjoint 0 3 (by decide)) (hq.disjoint 0 1 (by decide))))
        (dj (hq.disjoint 4 2 (by decide)) (dj (hq.disjoint 4 3 (by decide)) (hq.disjoint 4 1 (by decide)))),
      show Q 2 ∪ (Q 3 ∪ Q 1) = Q 1 ∪ (Q 2 ∪ Q 3) by ac_rfl]
    rfl
  have e : ratio60 M (R 0) (R 1) (R 2) (R 3) = P M (R 1) (R 2) := by
    change Free (R 1) (q4 M (Q 0) (Q 1) (Q 2) (Q 3) (Q 4)) at free
    rw [ratio60, eq, norm60_scale rfl (q4_pos M _ _ _ _ _) free,
      norm60_cond M (hR.disjoint 1 2 (by decide))]
  rw [eval_shape60 hR, shape60, e]
  have total := Aux32.av_total M (A := R 2) (B := R 1) (S := ∅) (de (hR.disjoint 2 1 (by decide)))
  rw [union_empty] at total
  rw [total, hR.outcome, M.effect_eq_cond hG]
  apply (Aux62.Aux13.unchanged M dc hG
    (by simpa only [hR.treatment,hR.outcome] using hR.disjoint 0 1 (by decide)) ?_ x).symm
  simpa only [hq.treatment,hq.outcome, mem_singleton, exists_eq_left] using hw.1
end
theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hR hc card M x
  unfold H at hc
  induction hc with
  | base R hc =>
    rcases hc with hc | ⟨hw, hs⟩ | hs | ⟨hw, hs⟩ | hs
    · exact base60 M (dc n card) hG hR hc x
    · exact via1_60 (dc n card) hG dc hR hw hs card M x
    · exact via2_60 (dc n card) hG dc hR hs card M x
    · exact via3_60 (dc n card) hG dc hR hw hs card M x
    · exact via4_60 M (dc n card) hG hR hs x
  | step R i v hv hd hc ih =>
    have hr := Aux32.rem_bind hR hv
    have e0 : remove R i v 0 = R 0 := Function.update_of_ne (Fin.succ_ne_zero _).symm _ _
    have e1 : remove R i v 1 = R 1 := Function.update_of_ne (Fin.succ_succ_ne_one _).symm _ _
    calc
      _ = shape60 M (R 0) (R 1) (R 2) (R 3) x := eval_shape60 hR M x
      _ = shape60 M (R 0) (R 1) (remove R i v 2) (remove R i v 3) x :=
        congrFun (removal60 M (dc n card) hG hR i v hv hd) x
      _ = (F.bindSets (remove R i v)).eval M.joint x := by rw [eval_shape60 hr, e0, e1]
      _ = M.effect t y x := ih hr

end IdTheory.Discovered.Shape60

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape60.F IdTheory.Discovered.Shape60.H :=
  IdTheory.Discovered.Shape60.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape60.F IdTheory.Discovered.Shape60.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape60.sufficient

#print axioms IdTheory.Discovered.Shape60.sufficient
