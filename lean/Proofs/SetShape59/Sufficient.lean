import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetPart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

namespace IdTheory.Discovered.Shape59

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b | y) P(t | a, b, y) P(y | a))) / ((sum_{b, y} P(b | y) P(t | a, b, y) P(y | a)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 {1}) (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})))) (.sum {1, 3} (.mul (.prob 3 {1}) (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})))))))

/-- The criterion: (((({A} ⊥ {B} | {Y} in G) ∨ ({T} ⊥ {B} | {A, Y} in G)) ∧ ((({T} ⊥ {Y} | {A} in G[under T]) ∧ ({T} ⊥ {A} | {} in G[bar T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G)))) ∨ ({Y} ⊥ {T, A, B} | {} in G) ∨ (({A} ⊥ {B, Y} | {} in G[bar A]) ∧ ({A} ⊥ {T} | {B, Y} in G[under A]) ∧ ({T} ⊥ {Y} | {A} in G[bar A]))). -/
def C : Crit 4 := (.or (.and (.or (.dsep ⟨[], []⟩ [2] [3] [1]) (.dsep ⟨[], []⟩ [0] [3] [2, 1])) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] [2]) (.dsep ⟨[0], []⟩ [0] [2] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [0])))) (.or (.dsep ⟨[], []⟩ [1] [0, 2, 3] []) (.and (.dsep ⟨[2], []⟩ [2] [3, 1] []) (.and (.dsep ⟨[], [2]⟩ [2] [0] [3, 1]) (.dsep ⟨[2], []⟩ [0] [1] [2])))))

/-- When a variable `C` may be removed, from A: ((({T} ⊥ {C} | {A, B, Y} in G) ∧ ({Y} ⊥ {C} | {A} in G)) ∨ (({B} ⊥ {C} | {A, Y} in G) ∧ ({B, Y} ⊥ {C} | {A, T} in G))); from B: (({T} ⊥ {C} | {A, B, Y} in G) ∨ ({A} ⊥ {C} | {B, Y} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3, 1]) (.dsep ⟨[], []⟩ [1] [4] [2])) (.and (.dsep ⟨[], []⟩ [3] [4] [2, 1]) (.dsep ⟨[], []⟩ [3, 1] [4] [2, 0]))), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3, 1]) (.dsep ⟨[], []⟩ [2] [4] [3, 1]))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): (({T} ⊥ {B} | {A, Y} in G) ∨ ({A} ⊥ {B} | {Y} in G)). -/
def W_1 : Crit 4 := (.or (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.dsep ⟨[], []⟩ [2] [3] [1]))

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

/-- A step to Σ_{a, b} P(a | b) P(b) [[P(t | b, y) P(y | a, b)] / [Σ_{y'} P(t | b, y') P(y' | a, b)]]: (({T} ⊥ {C} | {A, B, Y} in G) ∧ (({T} ⊥ {B} | {A, Y} in G) ∨ ({A} ⊥ {B} | {Y} in G))). -/
def W_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3, 1]) (.or (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.dsep ⟨[], []⟩ [2] [3] [1])))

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

/-- A step to q(t | a, y) = sum_b P(b | y) P(t | a, b, y, do(c)), constant in y: (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {C} | {A, B, Y} in G[under C])). -/
def W_3 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], [4]⟩ [0] [4] [2, 3, 1]))

/-- Its criterion: (({T} ⊥ {Y, B} | {A, C} in G[bar C]) ∨ (({T} ⊥ {Y} | {A, B, C} in G[bar C]) ∧ ({B} ⊥ {Y} | {} in G))). -/
def C_3 : Crit 5 := (.or (.dsep ⟨[4], []⟩ [0] [1, 3] [2, 4]) (.and (.dsep ⟨[4], []⟩ [0] [1] [2, 3, 4]) (.dsep ⟨[], []⟩ [3] [1] [])))

/-- Its removals: ({T} ⊥ {D} | {A, B, Y, C} in G[bar C]); (({T} ⊥ {D} | {A, B, Y, C} in G[bar C]) ∨ (for some part E of C: (({D} ⊥ {C} | {B, Y} in G) ∧ ({D} ⊥ {C} | {B, Y} in G[under C]) ∧ (¬(E ∈ An(B) in G[bar C]) ∧ ¬(E ∈ An(Y) in G[bar C])) ∧ ({D} ⊥ {E} | {B, Y, C} in G[bar C,E]) ∧ ({D} ⊥ {A} | {B, Y, C, E} in G[bar C,E])))); false. -/
def D_3 : Fin 3 → GraphCond 6 := ![(Crit.sets ((.dsep ⟨[4], []⟩ [0] [5] [2, 3, 1, 4]) : Crit 6)),
  (GraphCond.or (Crit.sets ((.dsep ⟨[4], []⟩ [0] [5] [2, 3, 1, 4]) : Crit 6))
    (GraphCond.somePart 2 (.and (.dsep ⟨[], []⟩ [5] [4] [3, 1]) (.and (.dsep ⟨[], [4]⟩ [5] [4] [3, 1]) (.and (.and (.not (.anc ⟨[4], []⟩ 6 3)) (.not (.anc ⟨[4], []⟩ 6 1))) (.and (.dsep ⟨[4, 6], []⟩ [5] [6] [3, 1, 4]) (.dsep ⟨[4, 6], []⟩ [5] [2] [3, 1, 4, 6]))))))),
  (Crit.sets (.ff : Crit 6))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], []] H_1)
    (GraphCond.or (GraphCond.via 0 W_2 ![[0], [1], [4], [2]] H_2)
    (GraphCond.via 0 W_3 ![[0], [1], [2], [3], [4]] (GraphCond.PrunedBy C_3.sets D_3))))) D
set_option maxHeartbeats 200000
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

open Aux62 (norm norm_scale cond_pos bayes)
open Aux62.Aux13 (split_sum sum_marg_set agree_off chain total_set joint_pos normalized markov)

noncomputable section


variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G H : Graph ι}
variable {X Y Z U W D : Finset ι}

/- In a subgraph, we may shrink the endpoints, move endpoint variables
   into the conditioning set, and condition on roots of the subgraph.
   A root added to the ancestor set cannot introduce a marriage edge. -/
private theorem restrictDir (h : DSepDir G X Y Z) (sub : H.Sub G)
    (hx : U ⊆ X) (hy : W ⊆ Y) (hz : Z ⊆ D)
    (hd : ∀ i ∈ D, i ∈ X ∪ Y ∪ Z ∨ H i = ∅) :
    DSepDir H U W D := by
  have anc (k : ℕ) : ∀ i ∈ (addParents H)^[k] (U ∪ W ∪ D),
      i ∈ (addParents G)^[k] (X ∪ Y ∪ Z) ∨ (i ∈ D ∧ H i = ∅) := by
    induction k with
    | zero =>
      intro i hi
      simp only [Function.iterate_zero_apply, mem_union] at hi ⊢
      rcases hi with (hi | hi) | hi
      · exact Or.inl (Or.inl (Or.inl (hx hi)))
      · exact Or.inl (Or.inl (Or.inr (hy hi)))
      · rcases hd i hi with hi' | hi'
        · exact Or.inl (by simpa only [mem_union] using hi')
        · exact Or.inr ⟨hi, hi'⟩
    | succ k ih =>
      intro i hi
      rw [Function.iterate_succ_apply'] at hi ⊢
      rcases mem_union.mp hi with hi | hi
      · exact (ih i hi).imp_left (mem_union_left _)
      · obtain ⟨j, hj, hij⟩ := (mem_filter.mp hi).2
        rcases ih j hj with hj' | hj'
        · exact Or.inl (mem_union_right _ (mem_filter.mpr
            ⟨mem_univ _, j, hj', sub j hij⟩))
        · rw [hj'.2] at hij
          exact (notMem_empty _ hij).elim
  let A := ancestors H (U ∪ W ∪ D)
  let B := ancestors G (X ∪ Y ∪ Z)
  have incl : ∀ i ∈ A, i ∉ D → i ∈ B := fun i hi ni =>
    (anc _ i hi).resolve_right fun h' => ni h'.1
  have adj (i j : ι) (ni : i ∉ D) (nj : j ∉ D)
      (e : moralAdj H A i j) : moralAdj G B i j := by
    refine ⟨incl i e.1 ni, incl j e.2.1 nj, ?_⟩
    rcases e.2.2 with p | p | ⟨c, hc, pic, pjc⟩
    · exact Or.inl (sub i p)
    · exact Or.inr (Or.inl (sub j p))
    · have hc' : c ∈ B := (anc _ c hc).resolve_right fun he =>
        notMem_empty i (he.2 ▸ pic)
      exact Or.inr (Or.inr ⟨c, hc', sub c pic, sub c pjc⟩)
  have reach (k : ℕ) : ∀ i ∈ (addNeighbours H A D)^[k] (U \ D),
      i ∉ D ∧ i ∈ (addNeighbours G B Z)^[k] (X \ Z) := by
    induction k with
    | zero =>
      intro i hi
      obtain ⟨iu, ni⟩ := mem_sdiff.mp hi
      exact ⟨ni, mem_sdiff.mpr ⟨hx iu, fun iz => ni (hz iz)⟩⟩
    | succ k ih =>
      intro i hi
      rw [Function.iterate_succ_apply'] at hi ⊢
      rcases mem_union.mp hi with hi | hi
      · exact ⟨(ih i hi).1, mem_union_left _ (ih i hi).2⟩
      · obtain ⟨ni, j, hj, e⟩ := (mem_filter.mp hi).2
        obtain ⟨nj, hj'⟩ := ih j hj
        exact ⟨ni, mem_union_right _ (mem_filter.mpr
          ⟨mem_univ _, fun iz => ni (hz iz), j, hj', adj j i nj ni e⟩)⟩
  apply Finset.disjoint_left.mpr
  intro i hi hi'
  obtain ⟨iw, ni⟩ := mem_sdiff.mp hi'
  exact Finset.disjoint_left.mp h (reach _ i hi).2
    (mem_sdiff.mpr ⟨hy iw, fun iz => ni (hz iz)⟩)

private theorem restrictSep (h : DSep G X Y Z) (sub : H.Sub G)
    (hx : U ⊆ X) (hy : W ⊆ Y) (hz : Z ⊆ D)
    (hd : ∀ i ∈ D, i ∈ X ∪ Y ∪ Z ∨ H i = ∅) :
    DSep H U W D :=
  ⟨restrictDir h.1 sub hx hy hz hd, restrictDir h.2 sub hy hx hz
    (by rw [union_comm Y X]; exact hd)⟩

omit [Fintype ι] in
private theorem cutSub (G : Graph ι) (S : Finset ι) : (bar G S).Sub G := by
  intro i
  by_cases hi : i ∈ S <;> simp [bar, hi]


variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
open Aux62 (norm norm_scale cond_pos bayes)
open Aux62.Aux13 (split_sum sum_marg_set agree_off chain total_set joint_pos normalized markov)

def inner (T Y A B : Finset ι) (z : ∀ i, V i) : ℝ :=
  ∑ w ∈ off B z, cond M.joint B Y w * cond M.joint T (B ∪ (A ∪ Y)) w

def wt (T Y A B : Finset ι) (z : ∀ i, V i) : ℝ :=
  inner M T Y A B z * cond M.joint Y A z

def rat (T Y A B : Finset ι) : (∀ i, V i) → ℝ := norm Y (wt M T Y A B)

def outer (T Y A B : Finset ι) (z : ∀ i, V i) : ℝ :=
  ∑ w ∈ off A z, cond M.joint A ∅ w * rat M T Y A B w

theorem inner_pos (T Y A B : Finset ι) (z : ∀ i, V i) :
    0 < inner M T Y A B z := by
  apply sum_pos
  · intro w hw
    exact mul_pos (cond_pos M _ _ _) (cond_pos M _ _ _)
  · exact ⟨z, by simp [off]⟩

theorem norm_cond {Y A : Finset ι} (hy : Disjoint Y A) :
    norm Y (cond M.joint Y A) = cond M.joint Y A := by
  funext z
  rw [norm, normalized M hy, div_one]

theorem rat_stable {T Y A B : Finset ι} (hya : Disjoint Y A)
    (hs : ∀ x z, z ∈ off Y x → inner M T Y A B z = inner M T Y A B x) :
    rat M T Y A B = cond M.joint Y A := by
  unfold rat wt
  rw [norm_scale (fun _ => rfl) (fun z => (inner_pos M T Y A B z).ne') hs]
  exact norm_cond M hya

theorem stable_outer {T Y A B : Finset ι} (hya : Disjoint Y A)
    (hs : ∀ x z, z ∈ off Y x → inner M T Y A B z = inner M T Y A B x)
    (x : ∀ i, V i) : outer M T Y A B x = cond M.joint Y ∅ x := by
  rw [outer, rat_stable M hya hs]
  simpa only [union_empty] using total_set M.joint hya.symm
    (disjoint_empty_right A) x (fun z _ => joint_pos M _ z)

theorem rat_bayes {T Y A B : Finset ι} (hyt : Disjoint Y T)
    (hya : Disjoint Y A)
    (he : inner M T Y A B = cond M.joint T (A ∪ Y)) :
    rat M T Y A B = cond M.joint Y (T ∪ A) := by
  unfold rat
  have hf (z : ∀ i, V i) : wt M T Y A B z =
      cond M.joint T A z * cond M.joint Y (T ∪ A) z := by
    rw [wt, he, union_comm A Y, bayes M T Y A, mul_comm]
  rw [norm_scale hf (fun z => (cond_pos M T A z).ne') (fun x z hz =>
    cond_congr _ _ _ (agree_off hz (disjoint_union_right.mpr ⟨hyt, hya⟩)))]
  exact norm_cond M (disjoint_union_right.mpr ⟨hyt, hya⟩)

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG in
theorem inner_obs {T Y A B : Finset ι}
    (htb : Disjoint T B) (hty : Disjoint T Y) (hta : Disjoint T A)
    (hab : Disjoint A B) (hay : Disjoint A Y) (hby : Disjoint B Y)
    (h : DSep G A B Y ∨ DSep G T B (A ∪ Y)) :
    inner M T Y A B = cond M.joint T (A ∪ Y) := by
  funext z
  unfold inner
  rw [union_comm A Y]
  have e := Aux62.Aux13.collapse M dc hG hby hab.symm hay.symm htb.symm
    (disjoint_union_right.mpr ⟨hty, hta⟩)
    (h.imp_right (by rw [union_comm A Y]; exact id)) z
  simpa only [union_comm A Y] using e

include dc hG in
theorem exchange_set {Y Z W : Finset ι} (h : DSep (under G Z) Y Z W)
    (hyz : Disjoint Y Z) (hyw : Disjoint Y W) (hzw : Disjoint Z W)
    (z : ∀ i, V i) :
    cond M.joint Y (Z ∪ W) z = cond (M.doJoint Z z) Y W z := by
  simpa only [Model.doJoint_empty, empty_union] using dc.rule2 G hG M ∅ Y Z W z z
    (fun _ _ => rfl) (by simp) (by simp) (by simp) hyz hyw hzw (by simpa using h)

include dc hG in
theorem remove_action {X Y Z : Finset ι} (h : DSep (bar (bar G X) Z) Y Z X)
    (hxy : Disjoint X Y) (hxz : Disjoint X Z) (hyz : Disjoint Y Z)
    (z : ∀ i, V i) :
    cond (M.doJoint (X ∪ Z) z) Y ∅ z = cond (M.doJoint X z) Y ∅ z :=
  dc.rule3 G hG M X Y Z ∅ z z (fun _ _ => rfl)
    hxy hxz (by simp) hyz (by simp) (by simp) (by simpa using h)

include dc hG in
theorem remove_only {Y Z : Finset ι} (h : DSep (bar G Z) Y Z ∅)
    (hyz : Disjoint Y Z) (z : ∀ i, V i) :
    cond (M.doJoint Z z) Y ∅ z = cond M.joint Y ∅ z := by
  simpa only [empty_union, Model.doJoint_empty] using
    remove_action M dc hG (X := ∅) (by simpa using h) (by simp) (by simp) hyz z

include dc hG in
theorem marg_same {Y Z : Finset ι} (h : DSep (bar G Z) Y Z ∅)
    (hyz : Disjoint Y Z) (z : ∀ i, V i) :
    marg (M.doJoint Z z) Y z = marg M.joint Y z := by
  have obs : ∑ u, M.joint u = 1 := by
    simpa only [Model.doJoint_empty] using M.sum_doJoint hG ∅ z
  simpa only [cond, union_empty, marg_empty, M.sum_doJoint hG, obs, div_one] using
    remove_only M dc hG h hyz z

theorem do_total {I S Y K : Finset ι} (his : Disjoint I S)
    (hsy : Disjoint S Y) (hsk : Disjoint S K) (z : ∀ i, V i) :
    (∑ w ∈ off S z, cond (M.doJoint I w) S K w *
      cond (M.doJoint I w) Y (S ∪ K) w) = cond (M.doJoint I z) Y K z := by
  have eq (w : ∀ i, V i) (hw : w ∈ off S z) : M.doJoint I w = M.doJoint I z :=
    M.doJoint_congr _ (agree_off hw his.symm)
  calc
    _ = ∑ w ∈ off S z, cond (M.doJoint I z) S K w *
        cond (M.doJoint I z) Y (S ∪ K) w := by
      exact sum_congr rfl fun w hw => by rw [eq w hw]
    _ = _ := total_set _ hsy hsk z (fun w hw => by
      rw [← eq w hw]; exact M.marg_doJoint_pos _ _ _)

include dc hG in
theorem adjusted_set {t y : ι} {A : Finset ι}
    (hyt : Disjoint ({y} : Finset ι) {t}) (hya : Disjoint {y} A)
    (hta : Disjoint {t} A)
    (h : (DSep (under G {t}) {t} {y} A ∧ DSep (bar G {t}) {t} A ∅) ∨
      (DSep (under G {t}) {t} {y} ∅ ∧ DSep G A {y} {t})) (x : ∀ i, V i) :
    (∑ z ∈ off A x, cond M.joint A ∅ z * cond M.joint {y} ({t} ∪ A) z) =
      M.effect t y x := by
  rw [M.effect_eq_cond hG]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← do_total M hta hya.symm (disjoint_empty_right A)]
    refine sum_congr rfl fun z hz => ?_
    rw [remove_only M dc hG h2.symm hta.symm]
    congr 1
    simpa only [union_empty] using exchange_set M dc hG h1.symm hyt hya hta z
  · have e (z : ∀ i, V i) : cond M.joint {y} ({t} ∪ A) z =
        cond M.joint {y} {t} z := by
      rw [union_comm]
      exact markov M dc hG hya hyt hta.symm h2.symm z
    have es (z : ∀ i, V i) (hz : z ∈ off A x) :
        cond M.joint {y} {t} z = cond M.joint {y} {t} x :=
      cond_congr _ _ _ (agree_off hz (disjoint_union_right.mpr ⟨hya.symm, hta.symm⟩))
    simp only [e]
    rw [sum_congr rfl (fun z hz => congrArg (fun v => cond M.joint A ∅ z * v) (es z hz)),
      ← sum_mul, normalized M (disjoint_empty_right A), one_mul]
    simpa only [union_empty] using exchange_set M dc hG h1.symm hyt (by simp) (by simp) x

include dc hG in
theorem effect_via_A {t y : ι} {A B : Finset ι}
    (hyt : Disjoint ({y} : Finset ι) {t}) (hya : Disjoint {y} A)
    (hta : Disjoint {t} A)
    (ha : DSep (bar G A) A (B ∪ {y}) ∅)
    (ht : DSep (bar G A) {t} {y} A) (z : ∀ i, V i) :
    M.effect t y z = cond M.joint {y} ∅ z := by
  have ha' : DSep (bar G A) {y} A ∅ :=
    restrictSep ha.symm (fun _ => Subset.rfl) subset_union_right Subset.rfl Subset.rfl (by simp)
  have hat : DSep (bar (bar G {t}) A) {y} A {t} := by
    have sub : (bar (bar G {t}) A).Sub (bar G A) := by
      intro i
      by_cases hi : i ∈ A
      · simp [bar, hi]
      · simpa only [bar, ite_eq_right hi] using cutSub G {t} i
    exact restrictSep ha' sub Subset.rfl Subset.rfl (empty_subset _)
      (by intro i hi; right; simp [bar, mem_singleton.mp hi])
  have hta' : DSep (bar (bar G A) {t}) {y} {t} A :=
    restrictSep ht.symm (cutSub _ _) Subset.rfl Subset.rfl Subset.rfl
      (by intro i hi; left; exact mem_union_right _ hi)
  rw [M.effect_eq_cond hG, ← remove_action M dc hG hat hyt.symm hta hya,
    union_comm, remove_action M dc hG hta' hya.symm hta.symm hyt,
    remove_only M dc hG ha' hya]

include dc hG in
theorem inner_intervention {T Y A B : Finset ι}
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (ha : DSep (bar G A) A (B ∪ Y) ∅)
    (he : DSep (under G A) A T (B ∪ Y))
    (ht : DSep (bar G A) T Y A) (z : ∀ i, V i) :
    inner M T Y A B z = cond (M.doJoint A z) T ∅ z := by
  have hy : DSep (bar G A) Y A ∅ :=
    restrictSep ha.symm (fun _ => Subset.rfl) subset_union_right Subset.rfl Subset.rfl (by simp)
  have eb (x : ∀ i, V i) : cond (M.doJoint A x) B Y x = cond M.joint B Y x := by
    unfold cond
    rw [marg_same M dc hG ha.symm (disjoint_union_left.mpr ⟨hab.symm, hya⟩),
      marg_same M dc hG hy hya]
  have et (x : ∀ i, V i) :
      cond M.joint T (B ∪ (A ∪ Y)) x = cond (M.doJoint A x) T (B ∪ Y) x := by
    rw [union_left_comm B A Y]
    exact exchange_set M dc hG he.symm hta (disjoint_union_right.mpr ⟨htb, hty⟩)
      (disjoint_union_right.mpr ⟨hab, hya.symm⟩) x
  have dropY : cond (M.doJoint A z) T Y z = cond (M.doJoint A z) T ∅ z := by
    simpa only [union_empty] using dc.rule1 G hG M A T Y ∅ z z
      (fun _ _ => rfl) hta.symm hya.symm (by simp) hty (by simp) (by simp)
      (by simpa using ht)
  rw [← dropY, ← do_total M hab htb.symm hyb.symm]
  simp only [inner, eb, et]

include dc hG in
theorem inner_stable_A {T Y A B : Finset ι}
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (ha : DSep (bar G A) A (B ∪ Y) ∅)
    (he : DSep (under G A) A T (B ∪ Y))
    (ht : DSep (bar G A) T Y A) :
    ∀ x z, z ∈ off Y x → inner M T Y A B z = inner M T Y A B x := by
  intro x z hz
  rw [inner_intervention M dc hG hty hta htb hya hyb hab ha he ht,
    inner_intervention M dc hG hty hta htb hya hyb hab ha he ht,
    M.doJoint_congr A (agree_off hz hya)]
  exact cond_congr _ _ _ (agree_off hz (by simpa using hty.symm))

include dc hG in
theorem inner_independent {T Y A B : Finset ι}
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (h : DSep G Y (T ∪ (A ∪ B)) ∅) :
    ∀ x z, z ∈ off Y x → inner M T Y A B z = inner M T Y A B x := by
  have hb : DSep G B Y ∅ :=
    restrictSep h.symm (fun _ => Subset.rfl) (fun _ hi => mem_union_right _ (mem_union_right _ hi))
      Subset.rfl Subset.rfl (by simp)
  have ht : DSep G T Y (B ∪ A) :=
    restrictSep h.symm (fun _ => Subset.rfl) subset_union_left Subset.rfl (empty_subset _)
      (by intro i hi; left; simp only [mem_union, notMem_empty, or_false] at hi ⊢; tauto)
  have eb (x : ∀ i, V i) : cond M.joint B Y x = cond M.joint B ∅ x := by
    simpa only [union_empty] using markov M dc hG hyb.symm (by simp) (by simp) hb x
  have et (x : ∀ i, V i) : cond M.joint T (B ∪ (A ∪ Y)) x =
      cond M.joint T (B ∪ A) x := by
    rw [show B ∪ (A ∪ Y) = Y ∪ (B ∪ A) by ac_rfl]
    exact markov M dc hG hty (disjoint_union_right.mpr ⟨htb, hta⟩)
      (disjoint_union_right.mpr ⟨hyb, hya⟩) ht x
  intro x z hz
  unfold inner
  simp only [eb, et]
  have dep : ∀ u v : ∀ i, V i, (∀ i ∈ T ∪ (B ∪ A), u i = v i) →
      (cond M.joint B ∅ u * cond M.joint T (B ∪ A) u) =
        (cond M.joint B ∅ v * cond M.joint T (B ∪ A) v) := by
    intro u v he
    congr 1
    · exact cond_congr _ _ _ (fun i hi => he i (by simp only [mem_union, notMem_empty, or_false] at hi ⊢; tauto))
    · exact cond_congr _ _ _ he
  -- Sum reindexing through the fixed outside coordinates.
  have hoff : off B z = (off B x).image (fun w => fun i => if i ∈ B then w i else z i) := by
    ext u
    simp only [mem_image, off, mem_filter, mem_univ, true_and]
    constructor
    · intro hu
      refine ⟨(fun i => if i ∈ B then u i else x i), ?_, ?_⟩
      · intro i hi; simp [hi]
      · funext i
        by_cases hi : i ∈ B
        · simp [hi]
        · simp [hi, hu i hi]
    · rintro ⟨w, hw, rfl⟩ i hi
      simp [hi]
  rw [hoff, sum_image]
  · refine sum_congr rfl fun w hw => dep _ _ ?_
    intro i hi
    by_cases hb : i ∈ B
    · simp [hb]
    · simp only [hb, ↓reduceIte]
      rw [agree_off hz (disjoint_union_right.mpr ⟨hty.symm, disjoint_union_right.mpr ⟨hyb, hya⟩⟩) i hi,
        (mem_filter.mp hw).2 i hb]
  · intro u hu v hv he
    funext i
    by_cases hi : i ∈ B
    · simpa [hi] using congrFun he i
    · rw [(mem_filter.mp hu).2 i hi, (mem_filter.mp hv).2 i hi]

end

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

theorem eval_kernel {T Y A B : Finset ι} (hba : Disjoint B A) (hby : Disjoint B Y)
    (x : ∀ i, V i) :
    (∑ w ∈ off B x, cond M.joint B Y w *
      (cond M.joint T (Y ∪ (A ∪ B)) w * cond M.joint Y A w)) = wt M T Y A B x := by
  have e (w : ∀ i, V i) (hw : w ∈ off B x) : cond M.joint Y A w = cond M.joint Y A x :=
    cond_congr _ _ _ (agree_off hw (disjoint_union_right.mpr ⟨hby, hba⟩))
  unfold wt inner
  rw [sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [e w hw, show Y ∪ (A ∪ B) = B ∪ (A ∪ Y) by ac_rfl, mul_assoc]

theorem eval_outer {n : ℕ} (G : Graph (Fin n))
    {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (R : Fin 4 → Finset (Fin n)) {t y : Fin n}
    (hR : Binding R t y) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = outer M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, SetFormula.eval_div, biUnion_insert, singleton_biUnion,
    biUnion_empty]
  change (∑ z ∈ off (R 2) x, cond M.joint (R 2) ∅ z *
    ((∑ w ∈ off (R 3) z, _) / (∑ w ∈ off (R 1 ∪ R 3) z, _))) = _
  unfold outer rat norm
  refine sum_congr rfl fun z hz => ?_
  congr 1
  rw [eval_kernel M (hR.disjoint 3 2 (by decide)) (hR.disjoint 3 1 (by decide)),
    union_comm (R 1) (R 3), split_sum (hR.disjoint 3 1 (by decide))]
  simp only [eval_kernel M (hR.disjoint 3 2 (by decide)) (hR.disjoint 3 1 (by decide))]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG in
theorem effect_independent_set {t y : ι} {A B : Finset ι}
    (hyt : Disjoint ({y} : Finset ι) {t})
    (h : DSep G {y} ({t} ∪ (A ∪ B)) ∅) (x : ∀ i, V i) :
    M.effect t y x = cond M.joint {y} ∅ x := by
  have ht : DSep (bar G {t}) {y} {t} ∅ :=
    restrictSep h (cutSub _ _) Subset.rfl subset_union_left Subset.rfl (by simp)
  rw [M.effect_eq_cond hG, remove_only M dc hG ht hyt]

end

section
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
include dc hG in
theorem base_case (hR : Binding (k := 2) R t y) (hc : C.HoldsSets G R)
    (x : ∀ i, V i) : (F.bindSets R).eval M.joint x = M.effect t y x := by
  rw [eval_outer G M R hR, hR.treatment, hR.outcome]
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
    hR.treatment, hR.outcome] at hc
  have hyt : Disjoint ({y} : Finset (Fin n)) {t} := by
    simpa only [hR.treatment, hR.outcome] using hR.disjoint 1 0 (by decide)
  have hya : Disjoint {y} (R 2) := by
    simpa only [hR.outcome] using hR.disjoint 1 2 (by decide)
  have hyb : Disjoint {y} (R 3) := by
    simpa only [hR.outcome] using hR.disjoint 1 3 (by decide)
  have hta : Disjoint {t} (R 2) := by
    simpa only [hR.treatment] using hR.disjoint 0 2 (by decide)
  have htb : Disjoint {t} (R 3) := by
    simpa only [hR.treatment] using hR.disjoint 0 3 (by decide)
  have hab := hR.disjoint 2 3 (by decide)
  rcases hc with ⟨ho, hadj⟩ | hi | ⟨ha, he, ht⟩
  · have e := inner_obs M dc hG htb hyt.symm hta hab hya.symm hyb.symm ho
    rw [outer, rat_bayes M hyt hya e]
    exact adjusted_set M dc hG hyt hya hta hadj x
  · exact (stable_outer M hya
      (inner_independent M dc hG hyt.symm hta htb hya hyb hab hi) x).trans
      (effect_independent_set M dc hG hyt hi x).symm
  · exact (stable_outer M hya
      (inner_stable_A M dc hG hyt.symm hta htb hya hyb hab ha he ht) x).trans
      (effect_via_A M dc hG hyt hya hta ha ht x).symm
end

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

theorem sum_off_stable {S B : Finset ι} {f : (∀ i, V i) → ℝ}
    (hf : ∀ x z, z ∈ off S x → f z = f x) :
    ∀ x z, z ∈ off S x → (∑ w ∈ off B z, f w) = ∑ w ∈ off B x, f w := by
  intro x z hz
  have hoff : off B z = (off B x).image (fun w => fun i => if i ∈ B then w i else z i) := by
    ext u
    simp only [mem_image, off, mem_filter, mem_univ, true_and]
    constructor
    · intro hu
      refine ⟨(fun i => if i ∈ B then u i else x i), ?_, ?_⟩
      · intro i hi; simp [hi]
      · funext i
        by_cases hi : i ∈ B
        · simp [hi]
        · simp [hi, hu i hi]
    · rintro ⟨w, hw, rfl⟩ i hi
      simp [hi]
  rw [hoff, sum_image]
  · refine sum_congr rfl fun w hw => hf w _ ?_
    simp only [off, mem_filter, mem_univ, true_and]
    intro i hi
    by_cases hb : i ∈ B
    · simp [hb]
    · simp only [hb, ↓reduceIte]
      rw [(mem_filter.mp hz).2 i hi, (mem_filter.mp hw).2 i hb]
  · intro u hu v hv he
    funext i
    by_cases hi : i ∈ B
    · simpa [hi] using congrFun he i
    · rw [(mem_filter.mp hu).2 i hi, (mem_filter.mp hv).2 i hi]

theorem norm_stable {S Y : Finset ι} {f : (∀ i, V i) → ℝ}
    (hf : ∀ x z, z ∈ off S x → f z = f x) :
    ∀ x z, z ∈ off S x → norm Y f z = norm Y f x := by
  intro x z hz
  rw [norm, norm, hf x z hz, sum_off_stable hf x z hz]

theorem inner_dep {S T Y A B : Finset ι}
    (hs : Disjoint S (T ∪ (Y ∪ (A ∪ B)))) :
    ∀ x z, z ∈ off S x → inner M T Y A B z = inner M T Y A B x := by
  unfold inner
  apply sum_off_stable
  intro x z hz
  have h (K : Finset ι) (hk : K ⊆ T ∪ (Y ∪ (A ∪ B))) :
      ∀ i ∈ K, z i = x i := agree_off hz (disjoint_of_subset_right hk hs)
  congr 1 <;> apply cond_congr <;> apply h <;>
    intro i hi <;> simp only [mem_union] at hi ⊢ <;> tauto

theorem rat_dep {S T Y A B : Finset ι}
    (hs : Disjoint S (T ∪ (Y ∪ (A ∪ B)))) :
    ∀ x z, z ∈ off S x → rat M T Y A B z = rat M T Y A B x := by
  unfold rat wt
  apply norm_stable
  intro x z hz
  rw [inner_dep M hs x z hz]
  congr 1
  exact cond_congr _ _ _ (agree_off hz (disjoint_of_subset_right
    (by intro i hi; simp only [mem_union] at hi ⊢; tauto) hs))

theorem outer_drop_A {S T Y A B : Finset ι}
    (hs : Disjoint S (T ∪ (Y ∪ (A ∪ B))))
    (he : rat M T Y (S ∪ A) B = rat M T Y A B) (x : ∀ i, V i) :
    outer M T Y (S ∪ A) B x = outer M T Y A B x := by
  have hsa := (disjoint_union_right.mp (disjoint_union_right.mp (disjoint_union_right.mp hs).2).2).1
  rw [outer, outer, split_sum hsa]
  simp only [he]
  exact sum_congr rfl fun z _ => Aux62.sum_joint M hsa _ z (rat_dep M hs z)

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG in
theorem inner_drop_A {S T Y A B : Finset ι}
    (hs : Disjoint S (T ∪ (Y ∪ (A ∪ B))))
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (he : DSep G T S (A ∪ (B ∪ Y))) :
    inner M T Y (S ∪ A) B = inner M T Y A B := by
  funext x
  unfold inner
  refine sum_congr rfl fun z hz => ?_
  congr 1
  rw [show B ∪ ((S ∪ A) ∪ Y) = S ∪ (A ∪ (B ∪ Y)) by ac_rfl,
    show B ∪ (A ∪ Y) = A ∪ (B ∪ Y) by ac_rfl]
  exact markov M dc hG (disjoint_union_right.mp hs).1.symm
    (disjoint_union_right.mpr ⟨hta, disjoint_union_right.mpr ⟨htb, hty⟩⟩)
    (disjoint_of_subset_right (by intro i hi; simp only [mem_union] at hi ⊢; tauto) hs) he z

include dc hG in
theorem rat_drop_A_first {S T Y A B : Finset ι}
    (hs : Disjoint S (T ∪ (Y ∪ (A ∪ B))))
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A)
    (he : DSep G T S (A ∪ (B ∪ Y))) (hy : DSep G Y S A) :
    rat M T Y (S ∪ A) B = rat M T Y A B := by
  have hsy := (disjoint_union_right.mp (disjoint_union_right.mp hs).2).1
  have hsa := (disjoint_union_right.mp (disjoint_union_right.mp (disjoint_union_right.mp hs).2).2).1
  have ey := markov M dc hG hsy.symm hya hsa hy
  unfold rat wt
  simp only [inner_drop_A M dc hG hs hty hta htb he, ey]

include dc hG in
theorem inner_drop_B {S T Y A B : Finset ι}
    (hs : Disjoint S (T ∪ (Y ∪ (A ∪ B))))
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (he : DSep G T S (A ∪ (B ∪ Y)) ∨ DSep G A S (B ∪ Y)) :
    inner M T Y A (S ∪ B) = inner M T Y A B := by
  have hst := (disjoint_union_right.mp hs).1
  have hsy := (disjoint_union_right.mp (disjoint_union_right.mp hs).2).1
  have hsa := (disjoint_union_right.mp (disjoint_union_right.mp (disjoint_union_right.mp hs).2).2).1
  have hsb := (disjoint_union_right.mp (disjoint_union_right.mp (disjoint_union_right.mp hs).2).2).2
  funext x
  unfold inner
  rw [split_sum hsb]
  refine sum_congr rfl fun z hz => ?_
  have e (w : ∀ i, V i) (hw : w ∈ off S z) :
      cond M.joint (S ∪ B) Y w * cond M.joint T ((S ∪ B) ∪ (A ∪ Y)) w =
        cond M.joint B Y z * (cond M.joint S (B ∪ Y) w *
          cond M.joint T (S ∪ ((B ∪ Y) ∪ A)) w) := by
    rw [chain M.joint S B Y w (joint_pos M _ w),
      cond_congr M.joint B Y (agree_off hw (disjoint_union_right.mpr ⟨hsb, hsy⟩)),
      show (S ∪ B) ∪ (A ∪ Y) = S ∪ ((B ∪ Y) ∪ A) by ac_rfl, mul_assoc]
  rw [sum_congr rfl e, ← mul_sum]
  congr 1
  have h := Aux62.Aux13.collapse M dc hG
    (disjoint_union_right.mpr ⟨hsb, hsy⟩) hsa
    (disjoint_union_left.mpr ⟨hab.symm, hya⟩) hst
    (disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨htb, hty⟩, hta⟩)
    (he.symm.imp_right (by rw [show A ∪ (B ∪ Y) = (B ∪ Y) ∪ A by ac_rfl]; exact id)) z
  simpa only [show (B ∪ Y) ∪ A = B ∪ (A ∪ Y) by ac_rfl] using h

end

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)

include dc hG in
theorem rat_drop_A_second {S T Y A B : Finset ι}
    (hs : Disjoint S (T ∪ (Y ∪ (A ∪ B))))
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hb : DSep G B S (A ∪ Y)) (hby : DSep G (B ∪ Y) S (A ∪ T)) :
    rat M T Y (S ∪ A) B = rat M T Y A B := by
  have hst := (disjoint_union_right.mp hs).1
  have hsy := (disjoint_union_right.mp (disjoint_union_right.mp hs).2).1
  have hsa := (disjoint_union_right.mp (disjoint_union_right.mp (disjoint_union_right.mp hs).2).2).1
  have hsb := (disjoint_union_right.mp (disjoint_union_right.mp (disjoint_union_right.mp hs).2).2).2
  have esb (z : ∀ i, V i) : cond M.joint S (B ∪ (A ∪ Y)) z =
      cond M.joint S (A ∪ Y) z :=
    markov M dc hG hsb (disjoint_union_right.mpr ⟨hsa, hsy⟩)
      (disjoint_union_right.mpr ⟨hab.symm, hyb.symm⟩) hb.symm z
  have esby (z : ∀ i, V i) : cond M.joint S (T ∪ (B ∪ (A ∪ Y))) z =
      cond M.joint S (A ∪ T) z := by
    rw [show T ∪ (B ∪ (A ∪ Y)) = (B ∪ Y) ∪ (A ∪ T) by ac_rfl]
    exact markov M dc hG (disjoint_union_right.mpr ⟨hsb, hsy⟩)
      (disjoint_union_right.mpr ⟨hsa, hst⟩)
      (disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hab.symm, htb.symm⟩,
        disjoint_union_right.mpr ⟨hya, hty.symm⟩⟩) hby.symm z
  have point (z : ∀ i, V i) :
      cond M.joint T (B ∪ ((S ∪ A) ∪ Y)) z * cond M.joint Y (S ∪ A) z =
      (cond M.joint S (A ∪ T) z / cond M.joint S A z) *
        (cond M.joint T (B ∪ (A ∪ Y)) z * cond M.joint Y A z) := by
    have et := bayes M T S (B ∪ (A ∪ Y)) z
    rw [esb, esby] at et
    have ey := bayes M S Y A z
    rw [union_comm Y A] at ey
    have ep : cond M.joint T (B ∪ ((S ∪ A) ∪ Y)) z =
        (cond M.joint S (A ∪ T) z * cond M.joint T (B ∪ (A ∪ Y)) z) /
          cond M.joint S (A ∪ Y) z := by
      apply (eq_div_iff (cond_pos M _ _ z).ne').mpr
      simpa only [show B ∪ ((S ∪ A) ∪ Y) = S ∪ (B ∪ (A ∪ Y)) by ac_rfl] using et
    have epy : cond M.joint Y (S ∪ A) z =
        (cond M.joint S (A ∪ Y) z * cond M.joint Y A z) / cond M.joint S A z := by
      apply (eq_div_iff (cond_pos M _ _ z).ne').mpr
      exact ey.symm
    rw [ep, epy]
    field_simp [(cond_pos M S A z).ne', (cond_pos M S (A ∪ Y) z).ne']
    <;> ring
  have factor (z : ∀ i, V i) : wt M T Y (S ∪ A) B z =
      (cond M.joint S (A ∪ T) z / cond M.joint S A z) * wt M T Y A B z := by
    rw [← eval_kernel M (disjoint_union_right.mpr ⟨hsb.symm, hab.symm⟩) hyb.symm z,
      ← eval_kernel M hab.symm hyb.symm z, mul_sum]
    refine sum_congr rfl fun w hw => ?_
    have eqs (K : Finset ι) (hk : Disjoint B (S ∪ K)) :
        cond M.joint S K w = cond M.joint S K z :=
      cond_congr _ _ _ (agree_off hw hk)
    rw [show Y ∪ ((S ∪ A) ∪ B) = B ∪ ((S ∪ A) ∪ Y) by ac_rfl,
      show Y ∪ (A ∪ B) = B ∪ (A ∪ Y) by ac_rfl, point w,
      eqs A (disjoint_union_right.mpr ⟨hsb.symm, hab.symm⟩),
      eqs (A ∪ T) (disjoint_union_right.mpr ⟨hsb.symm,
        disjoint_union_right.mpr ⟨hab.symm, htb.symm⟩⟩)]
    ring
  unfold rat
  exact norm_scale factor (fun z => div_ne_zero (cond_pos M _ _ z).ne' (cond_pos M _ _ z).ne')
    (fun x z hz => by
      rw [cond_congr M.joint S (A ∪ T) (agree_off hz
        (disjoint_union_right.mpr ⟨hsy.symm, disjoint_union_right.mpr ⟨hya, hty.symm⟩⟩)),
        cond_congr M.joint S A (agree_off hz (disjoint_union_right.mpr ⟨hsy.symm, hya⟩))])

end

section
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
open Aux62.Aux13 (binding_remove isolated_disjoint treatment_ne outcome_ne)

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
  have hst : Disjoint {v} (P 0 ∪ (P 1 ∪ (P 2 ∪ P 3))) :=
    disjoint_union_right.mpr ⟨hs 0, disjoint_union_right.mpr ⟨hs 1,
      disjoint_union_right.mpr ⟨hs 2, hs 3⟩⟩⟩
  rw [eval_outer G M R hR, eval_outer G M P hp,
    orig 0 (treatment_ne i), orig 1 (outcome_ne i)]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · change R 2 = {v} ∪ P 2 at restore
    rw [restore, orig 3 (by decide)]
    apply outer_drop_A M hst
    simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      under_empty, bar_empty] at hd
    rcases hd with ⟨ht, hy⟩ | ⟨hb, hby⟩
    · exact rat_drop_A_first M dc hG hst
        (hp.disjoint 0 1 (by decide)) (hp.disjoint 0 2 (by decide))
        (hp.disjoint 0 3 (by decide)) (hp.disjoint 1 2 (by decide)) ht hy
    · exact rat_drop_A_second M dc hG hst
        (hp.disjoint 0 1 (by decide)) (hp.disjoint 0 2 (by decide))
        (hp.disjoint 0 3 (by decide)) (hp.disjoint 1 2 (by decide))
        (hp.disjoint 1 3 (by decide)) (hp.disjoint 2 3 (by decide)) hb hby
  · change R 3 = {v} ∪ P 3 at restore
    rw [restore, orig 2 (by decide)]
    have e := inner_drop_B M dc hG hst
      (hp.disjoint 0 1 (by decide)) (hp.disjoint 0 2 (by decide))
      (hp.disjoint 0 3 (by decide)) (hp.disjoint 1 2 (by decide))
      (hp.disjoint 1 3 (by decide)) (hp.disjoint 2 3 (by decide))
    have eh : DSep G (P 0) {v} (P 2 ∪ (P 3 ∪ P 1)) ∨
        DSep G (P 2) {v} (P 3 ∪ P 1) := by
      simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, under_empty, bar_empty] at hd
      exact hd
    unfold outer rat wt
    rw [e eh]
end

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG in
theorem via1_eq {T Y A B : Finset ι}
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hw : DSep G T B (A ∪ Y) ∨ DSep G A B Y) (x : ∀ i, V i) :
    outer M T Y A B x = Aux62.Aux13.average M T Y A ∅ x := by
  rw [outer, rat_bayes M hty.symm hya (inner_obs M dc hG htb hty hta hab hya.symm hyb.symm hw.symm)]
  have hone (z : ∀ i, V i) : cond M.joint ∅ ∅ z = 1 := by
    rw [cond, empty_union, div_self (joint_pos M _ _).ne']
  simp only [Aux62.Aux13.average, union_empty, hone, one_mul]

include dc hG in
theorem via2_eq {S T Y A B : Finset ι}
    (hs : Disjoint S (T ∪ (Y ∪ (A ∪ B))))
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (he : DSep G T S (A ∪ (B ∪ Y)))
    (hw : DSep G T B (A ∪ Y) ∨ DSep G A B Y) (x : ∀ i, V i) :
    outer M T Y (S ∪ A) B x = Aux62.average M T Y S A x := by
  have ei := inner_drop_A M dc hG hs hty hta htb he
  have eb := inner_obs M dc hG htb hty hta hab hya.symm hyb.symm hw.symm
  have er : rat M T Y (S ∪ A) B = Aux62.ratio M T Y S A := by
    unfold rat wt Aux62.ratio Aux62.weight
    simp only [ei, eb, union_comm A Y]
  rw [outer, er, Aux62.average_joint]
end

section
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem regroup1 (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], []] R = ![R 0, R 1, R 2, ∅] := by
  funext i
  fin_cases i <;> simp [regroup, roleUnion]

theorem binding_regroup1 (hR : Binding (k := 2) R t y) :
    Binding (k := 2) ![R 0, R 1, R 2, ∅] t y := by
  constructor
  · exact hR.treatment
  · exact hR.outcome
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    all_goals exact hR.disjoint _ _ (by decide)

include dc hG in
theorem via1 (hR : Binding (k := 2) R t y) (hw : W_1.HoldsSets G R)
    (hc : H_1 n G (regroup ![[0], [1], [2], []] R))
    (hdo : DoCalculusAll) (card : Fin n → ℕ) (M' : Model G (fun i => Fin (card i)))
    (x : ∀ i, Fin (card i)) : (F.bindSets R).eval M'.joint x = M'.effect t y x := by
  have h : Aux62.Aux13.H n G ![R 0, R 1, R 2, ∅] := by
    rw [regroup1] at hc
    exact hc
  have hv := Aux62.Aux13.sufficient hdo n G hG _ t y (binding_regroup1 hR) h card M' x
  rw [Aux62.Aux13.eval_average] at hv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] at hv
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  rw [eval_outer G M' R hR, via1_eq M' (hdo n card) hG
    (hR.disjoint 0 1 (by decide)) (hR.disjoint 0 2 (by decide))
    (hR.disjoint 0 3 (by decide)) (hR.disjoint 1 2 (by decide))
    (hR.disjoint 1 3 (by decide)) (hR.disjoint 2 3 (by decide)) hw]
  exact hv
end

/-- The direct graphical criterion is sufficient for disjoint finite sets. -/
theorem sufficient_C : Formula.SetSufficient F C.sets := by
  intro dc n G hG R t y hR hc card M x
  exact base_case M (dc n card) hG hR hc x

/-- The direct criterion together with all of Shape59's removal rules. -/
theorem sufficient_pruned_C : Formula.SetSufficient F (C.pruned D) := by
  intro dc n G hG R t y hR hc card M x
  induction hc with
  | base R hc => exact base_case M (dc n card) hG hR hc x
  | step R i v hv hd _ ih =>
    rw [removal M (dc n card) hG hR i v hv hd x]
    exact ih (Aux62.Aux13.binding_remove hR i v)

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem isolate0 (R : Fin 4 → Finset (Fin n)) (S : Finset (Fin n)) :
    isolateSet R 0 S = ![R 0, R 1, R 2 \ S, R 3, S] := by
  funext i
  fin_cases i <;> rfl

theorem regroup2 (R : Fin 4 → Finset (Fin n)) (S : Finset (Fin n)) :
    regroup ![[0], [1], [4], [2]] (isolateSet R 0 S) = ![R 0, R 1, S, R 2 \ S] := by
  rw [isolate0]
  funext i
  fin_cases i <;> simp [regroup, roleUnion]

theorem isolate0_disjoint (hR : Binding (k := 2) R t y) {S : Finset (Fin n)}
    (hs : S ⊆ R 2) : ∀ i j, i ≠ j →
      Disjoint (isolateSet R 0 S i) (isolateSet R 0 S j) := by
  intro i j hij
  rw [isolate0]
  have h2 (j : Fin 4) (hj : j ≠ 2) : Disjoint (R 2 \ S) (R j) :=
    disjoint_of_subset_left sdiff_subset (hR.disjoint _ _ hj.symm)
  have hS (j : Fin 4) (hj : j ≠ 2) : Disjoint S (R j) :=
    disjoint_of_subset_left hs (hR.disjoint _ _ hj.symm)
  fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] at hij ⊢
  all_goals first | exact (hij rfl).elim | exact disjoint_sdiff | exact disjoint_sdiff.symm |
    exact hR.disjoint _ _ (by decide) | exact h2 _ (by decide) | exact (h2 _ (by decide)).symm |
    exact hS _ (by decide) | exact (hS _ (by decide)).symm

theorem binding_regroup2 (hR : Binding (k := 2) R t y) {S : Finset (Fin n)}
    (hs : S ⊆ R 2) : Binding (k := 2) ![R 0, R 1, S, R 2 \ S] t y := by
  have hp := isolate0_disjoint hR hs
  rw [isolate0] at hp
  constructor
  · exact hR.treatment
  · exact hR.outcome
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] at hij ⊢
    all_goals first | exact (hij rfl).elim | exact hp 0 1 (by decide) |
      exact hp 0 4 (by decide) | exact hp 0 2 (by decide) |
      exact hp 1 0 (by decide) | exact hp 1 4 (by decide) | exact hp 1 2 (by decide) |
      exact hp 4 0 (by decide) | exact hp 4 1 (by decide) | exact hp 4 2 (by decide) |
      exact hp 2 0 (by decide) | exact hp 2 1 (by decide) | exact hp 2 4 (by decide)

theorem via2 (hdo : DoCalculusAll) (hG : Acyclic G) (hR : Binding (k := 2) R t y)
    (hc : GraphCond.via 0 W_2 ![[0], [1], [4], [2]] H_2 n G R)
    (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  obtain ⟨S, hs, hw, hc⟩ := hc
  have hd := isolate0_disjoint hR hs
  rw [isolate0] at hd
  change Aux62.H n G (regroup ![[0], [1], [4], [2]] (isolateSet R 0 S)) at hc
  rw [regroup2] at hc
  have hv := Aux62.sufficient hdo n G hG _ t y (binding_regroup2 hR hs) hc card M x
  rw [Aux62.eval_average] at hv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] at hv
  rw [isolate0] at hw
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
    Matrix.cons_val_zero, Matrix.cons_val_succ] at hw
  rw [eval_outer G M R hR]
  have hrest : R 2 = S ∪ (R 2 \ S) := (union_sdiff_of_subset hs).symm
  rw [hrest]
  have h := via2_eq M (hdo n card) hG
    (disjoint_union_right.mpr ⟨hd 4 0 (by decide), disjoint_union_right.mpr ⟨hd 4 1 (by decide),
      disjoint_union_right.mpr ⟨hd 4 2 (by decide), hd 4 3 (by decide)⟩⟩⟩)
    (hd 0 1 (by decide)) (hd 0 2 (by decide)) (hd 0 3 (by decide))
    (hd 1 2 (by decide)) (hd 1 3 (by decide)) (hd 2 3 (by decide)) hw.1 hw.2 x
  exact h.trans hv
end

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

def icond (C T K : Finset ι) (z : ∀ i, V i) : ℝ := cond (M.doJoint C z) T K z

def q (T Y A B C : Finset ι) (z : ∀ i, V i) : ℝ :=
  ∑ w ∈ off B z, cond M.joint B Y w * icond M C T (A ∪ (B ∪ Y)) w

theorem icond_dep {S C T K : Finset ι} (hs : Disjoint S (C ∪ (T ∪ K))) :
    ∀ x z, z ∈ off S x → icond M C T K z = icond M C T K x := by
  intro x z hz
  unfold icond
  rw [M.doJoint_congr C (agree_off hz (disjoint_union_right.mp hs).1)]
  exact cond_congr _ _ _ (agree_off hz (disjoint_union_right.mp hs).2)

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG in
theorem imarkov {C T Z K : Finset ι}
    (hct : Disjoint C T) (hcz : Disjoint C Z) (hck : Disjoint C K)
    (htz : Disjoint T Z) (htk : Disjoint T K) (hzk : Disjoint Z K)
    (h : DSep (bar G C) T Z (C ∪ K)) (z : ∀ i, V i) :
    icond M C T (Z ∪ K) z = icond M C T K z :=
  dc.rule1 G hG M C T Z K z z (fun _ _ => rfl) hct hcz hck htz htk hzk h

include dc hG in
theorem q_base_stable {T Y A B C : Finset ι}
    (hct : Disjoint C T) (hcy : Disjoint C Y) (hca : Disjoint C A) (hcb : Disjoint C B)
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (h : DSep (bar G C) T (Y ∪ B) (A ∪ C) ∨
      (DSep (bar G C) T Y (A ∪ (B ∪ C)) ∧ DSep G B Y ∅)) :
    ∀ x z, z ∈ off Y x → q M T Y A B C z = q M T Y A B C x := by
  rcases h with h | ⟨h, hb⟩
  · have e (z : ∀ i, V i) : icond M C T (A ∪ (B ∪ Y)) z = icond M C T A z := by
      rw [show A ∪ (B ∪ Y) = (Y ∪ B) ∪ A by ac_rfl]
      apply imarkov M dc hG hct (disjoint_union_right.mpr ⟨hcy, hcb⟩) hca
        (disjoint_union_right.mpr ⟨hty, htb⟩) hta
        (disjoint_union_left.mpr ⟨hya, hab.symm⟩)
      simpa only [union_comm A C] using h
    have eq (x : ∀ i, V i) : q M T Y A B C x = icond M C T A x := by
      unfold q
      simp only [e]
      have stable (z : ∀ i, V i) (hz : z ∈ off B x) : icond M C T A z = icond M C T A x :=
        icond_dep M (disjoint_union_right.mpr ⟨hcb.symm, disjoint_union_right.mpr ⟨htb.symm, hab.symm⟩⟩) x z hz
      rw [sum_congr rfl (fun z hz => congrArg (fun v => cond M.joint B Y z * v) (stable z hz)),
        ← sum_mul, normalized M hyb.symm, one_mul]
    intro x z hz
    rw [eq, eq]
    exact icond_dep M (disjoint_union_right.mpr ⟨hcy.symm, disjoint_union_right.mpr ⟨hty.symm, hya⟩⟩) x z hz
  · have e (z : ∀ i, V i) : icond M C T (A ∪ (B ∪ Y)) z = icond M C T (A ∪ B) z := by
      rw [show A ∪ (B ∪ Y) = Y ∪ (A ∪ B) by ac_rfl]
      apply imarkov M dc hG hct hcy (disjoint_union_right.mpr ⟨hca, hcb⟩) hty
        (disjoint_union_right.mpr ⟨hta, htb⟩) (disjoint_union_right.mpr ⟨hya, hyb⟩)
      simpa only [show A ∪ (B ∪ C) = C ∪ (A ∪ B) by ac_rfl] using h
    have eb (z : ∀ i, V i) : cond M.joint B Y z = cond M.joint B ∅ z := by
      simpa only [union_empty] using markov M dc hG hyb.symm (by simp) (by simp) hb z
    unfold q
    simp only [e, eb]
    apply sum_off_stable
    intro x z hz
    rw [icond_dep M (disjoint_union_right.mpr ⟨hcy.symm,
      disjoint_union_right.mpr ⟨hty.symm, disjoint_union_right.mpr ⟨hya, hyb⟩⟩⟩) x z hz,
      cond_congr M.joint B ∅ (agree_off hz (by simpa using hyb))]

include dc hG in
theorem q_drop_A {S T Y A B C : Finset ι}
    (hs : Disjoint S (T ∪ (Y ∪ (A ∪ (B ∪ C)))))
    (hct : Disjoint C T) (hcy : Disjoint C Y) (hca : Disjoint C A) (hcb : Disjoint C B)
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (h : DSep (bar G C) T S (A ∪ (B ∪ (Y ∪ C)))) :
    q M T Y (S ∪ A) B C = q M T Y A B C := by
  have hst := (disjoint_union_right.mp hs).1
  have hsy := (disjoint_union_right.mp (disjoint_union_right.mp hs).2).1
  have hsa := (disjoint_union_right.mp (disjoint_union_right.mp (disjoint_union_right.mp hs).2).2).1
  have hsb := (disjoint_union_right.mp (disjoint_union_right.mp (disjoint_union_right.mp
    (disjoint_union_right.mp hs).2).2).2).1
  have hsc := (disjoint_union_right.mp (disjoint_union_right.mp (disjoint_union_right.mp
    (disjoint_union_right.mp hs).2).2).2).2
  funext x
  unfold q
  refine sum_congr rfl fun z hz => ?_
  congr 1
  rw [union_assoc]
  apply imarkov M dc hG hct hsc.symm
    (disjoint_union_right.mpr ⟨hca, disjoint_union_right.mpr ⟨hcb, hcy⟩⟩) hst.symm
    (disjoint_union_right.mpr ⟨hta, disjoint_union_right.mpr ⟨htb, hty⟩⟩)
    (disjoint_union_right.mpr ⟨hsa, disjoint_union_right.mpr ⟨hsb, hsy⟩⟩)
  simpa only [show A ∪ (B ∪ (Y ∪ C)) = C ∪ (A ∪ (B ∪ Y)) by ac_rfl] using h

include dc hG in
theorem q_drop_B {S T Y A B C : Finset ι}
    (hsb : Disjoint S B) (hsy : Disjoint S Y)
    (hc : ∀ z, (∑ w ∈ off S z, cond M.joint S (B ∪ Y) w *
      icond M C T (S ∪ (A ∪ (B ∪ Y))) w) = icond M C T (A ∪ (B ∪ Y)) z) :
    q M T Y A (S ∪ B) C = q M T Y A B C := by
  funext x
  unfold q
  rw [split_sum hsb]
  refine sum_congr rfl fun z hz => ?_
  have e (w : ∀ i, V i) (hw : w ∈ off S z) :
      cond M.joint (S ∪ B) Y w * icond M C T (A ∪ ((S ∪ B) ∪ Y)) w =
      cond M.joint B Y z * (cond M.joint S (B ∪ Y) w *
        icond M C T (S ∪ (A ∪ (B ∪ Y))) w) := by
    rw [chain M.joint S B Y w (joint_pos M _ w),
      cond_congr M.joint B Y (agree_off hw (disjoint_union_right.mpr ⟨hsb, hsy⟩)),
      show A ∪ ((S ∪ B) ∪ Y) = S ∪ (A ∪ (B ∪ Y)) by ac_rfl, mul_assoc]
  rw [sum_congr rfl e, ← mul_sum, hc]

include dc hG in
theorem q_drop_B_first {S T Y A B C : Finset ι}
    (hs : Disjoint S (T ∪ (Y ∪ (A ∪ (B ∪ C)))))
    (hct : Disjoint C T) (hcy : Disjoint C Y) (hca : Disjoint C A) (hcb : Disjoint C B)
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (h : DSep (bar G C) T S (A ∪ (B ∪ (Y ∪ C)))) :
    q M T Y A (S ∪ B) C = q M T Y A B C := by
  have hst := (disjoint_union_right.mp hs).1
  have hsy := (disjoint_union_right.mp (disjoint_union_right.mp hs).2).1
  have hsa := (disjoint_union_right.mp (disjoint_union_right.mp (disjoint_union_right.mp hs).2).2).1
  have hsb := (disjoint_union_right.mp (disjoint_union_right.mp (disjoint_union_right.mp
    (disjoint_union_right.mp hs).2).2).2).1
  have hsc := (disjoint_union_right.mp (disjoint_union_right.mp (disjoint_union_right.mp
    (disjoint_union_right.mp hs).2).2).2).2
  apply q_drop_B M dc hG hsb hsy
  intro z
  have e (w : ∀ i, V i) : icond M C T (S ∪ (A ∪ (B ∪ Y))) w =
      icond M C T (A ∪ (B ∪ Y)) w := by
    apply imarkov M dc hG hct hsc.symm
      (disjoint_union_right.mpr ⟨hca, disjoint_union_right.mpr ⟨hcb, hcy⟩⟩) hst.symm
      (disjoint_union_right.mpr ⟨hta, disjoint_union_right.mpr ⟨htb, hty⟩⟩)
      (disjoint_union_right.mpr ⟨hsa, disjoint_union_right.mpr ⟨hsb, hsy⟩⟩)
    simpa only [show A ∪ (B ∪ (Y ∪ C)) = C ∪ (A ∪ (B ∪ Y)) by ac_rfl] using h
  simp only [e]
  have stable (w : ∀ i, V i) (hw : w ∈ off S z) :
      icond M C T (A ∪ (B ∪ Y)) w = icond M C T (A ∪ (B ∪ Y)) z :=
    icond_dep M (disjoint_union_right.mpr ⟨hsc, disjoint_union_right.mpr ⟨hst,
      disjoint_union_right.mpr ⟨hsa, disjoint_union_right.mpr ⟨hsb, hsy⟩⟩⟩⟩) z w hw
  rw [sum_congr rfl (fun w hw => congrArg (fun v => cond M.joint S (B ∪ Y) w * v) (stable w hw)),
    ← sum_mul, normalized M (disjoint_union_right.mpr ⟨hsb, hsy⟩), one_mul]
end

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)

theorem bar_union (C E : Finset ι) : bar (bar G C) E = bar G (C ∪ E) := by
  funext i
  by_cases hc : i ∈ C <;> by_cases he : i ∈ E <;> simp [bar, hc, he]

include dc hG in
theorem q_drop_B_second {T Y A B C E S : Finset ι}
    (hd : ∀ i j : Fin 7, i ≠ j → Disjoint (![T, Y, A, B, C, S, E] i) (![T, Y, A, B, C, S, E] j))
    (hobs : DSep G S C (B ∪ Y)) (hex : DSep (under G C) S C (B ∪ Y))
    (hnB : ¬ ∃ i ∈ E, i ∈ ancestors (bar G C) B)
    (hnY : ¬ ∃ i ∈ E, i ∈ ancestors (bar G C) Y)
    (hE : DSep (bar G (C ∪ E)) S E (B ∪ (Y ∪ C)))
    (hA : DSep (bar G (C ∪ E)) S A (B ∪ (Y ∪ (C ∪ E)))) :
    q M T Y A (S ∪ B) (C ∪ E) = q M T Y A B (C ∪ E) := by
  have hsc : Disjoint S C := hd 5 4 (by decide)
  have hse : Disjoint S E := hd 5 6 (by decide)
  have hsb : Disjoint S B := hd 5 3 (by decide)
  have hsy : Disjoint S Y := hd 5 1 (by decide)
  have hsa : Disjoint S A := hd 5 2 (by decide)
  have hst : Disjoint S T := hd 5 0 (by decide)
  have hcb : Disjoint C B := hd 4 3 (by decide)
  have hcy : Disjoint C Y := hd 4 1 (by decide)
  have hca : Disjoint C A := hd 4 2 (by decide)
  have hce : Disjoint C E := hd 4 6 (by decide)
  have heb : Disjoint E B := hd 6 3 (by decide)
  have hey : Disjoint E Y := hd 6 1 (by decide)
  have hea : Disjoint E A := hd 6 2 (by decide)
  have hab : Disjoint A B := hd 2 3 (by decide)
  have hay : Disjoint A Y := hd 2 1 (by decide)
  have hnn : E \ ancestors (bar G C) (B ∪ Y) = E := by
    apply sdiff_eq_left.mpr
    apply disjoint_left.mpr
    intro i hi he
    rw [Aux62.Aux13.ancestors_union_shape13, mem_union] at he
    rcases he with hb | hy
    · exact hnB ⟨i, hi, hb⟩
    · exact hnY ⟨i, hi, hy⟩
  have ew (z : ∀ i, V i) : icond M (C ∪ E) S (B ∪ Y) z = cond M.joint S (B ∪ Y) z := by
    have e1 : icond M (C ∪ E) S (B ∪ Y) z = icond M C S (B ∪ Y) z := by
      unfold icond
      apply dc.rule3 G hG M C S E (B ∪ Y) z z (fun _ _ => rfl)
        hsc.symm hce (disjoint_union_right.mpr ⟨hcb, hcy⟩) hse
        (disjoint_union_right.mpr ⟨hsb, hsy⟩) (disjoint_union_right.mpr ⟨heb, hey⟩)
      rw [hnn, bar_union]
      simpa only [show B ∪ (Y ∪ C) = C ∪ (B ∪ Y) by ac_rfl] using hE
    rw [e1]
    unfold icond
    rw [← exchange_set M dc hG hex hsc (disjoint_union_right.mpr ⟨hsb, hsy⟩)
      (disjoint_union_right.mpr ⟨hcb, hcy⟩)]
    exact markov M dc hG hsc (disjoint_union_right.mpr ⟨hsb, hsy⟩)
      (disjoint_union_right.mpr ⟨hcb, hcy⟩) hobs z
  have ea (z : ∀ i, V i) : icond M (C ∪ E) S (A ∪ (B ∪ Y)) z =
      icond M (C ∪ E) S (B ∪ Y) z := by
    apply imarkov M dc hG (disjoint_union_left.mpr ⟨hsc.symm, hse.symm⟩)
      (disjoint_union_left.mpr ⟨hca, hea⟩)
      (disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hcb, hcy⟩,
        disjoint_union_right.mpr ⟨heb, hey⟩⟩) hsa
      (disjoint_union_right.mpr ⟨hsb, hsy⟩) (disjoint_union_right.mpr ⟨hab, hay⟩)
    simpa only [show B ∪ (Y ∪ (C ∪ E)) = (C ∪ E) ∪ (B ∪ Y) by ac_rfl] using hA
  apply q_drop_B M dc hG hsb hsy
  intro z
  have e (w : ∀ i, V i) : cond M.joint S (B ∪ Y) w =
      icond M (C ∪ E) S (A ∪ (B ∪ Y)) w := by rw [ea, ew]
  simp only [e]
  exact do_total M (disjoint_union_left.mpr ⟨hsc.symm, hse.symm⟩) hst
    (disjoint_union_right.mpr ⟨hsa, disjoint_union_right.mpr ⟨hsb, hsy⟩⟩) z

end

section
variable {n : ℕ} {R : Fin 5 → Finset (Fin n)} {t y : Fin n}

theorem binding_remove3 (hR : Binding (k := 3) R t y) (i : Fin 3) (v : Fin n) :
    Binding (k := 3) (remove R i v) t y := by
  have sub (j : Fin 5) : remove R i v j ⊆ R j := by
    by_cases hj : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact sdiff_subset
    · rw [remove, Function.update_of_ne hj]
  constructor
  · rw [remove, Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this), hR.treatment]
  · rw [remove, Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this), hR.outcome]
  · intro j k hjk
    exact disjoint_of_subset_left (sub j) (disjoint_of_subset_right (sub k) (hR.disjoint j k hjk))

theorem isolated_disjoint3 (hR : Binding (k := 3) R t y) {i : Fin 3} {v : Fin n}
    (hv : v ∈ R i.succ.succ) (j : Fin 5) : Disjoint {v} (remove R i v j) := by
  by_cases hj : j = i.succ.succ
  · subst j
    rw [remove, Function.update_self]
    exact disjoint_sdiff
  · rw [remove, Function.update_of_ne hj]
    exact disjoint_of_subset_left (singleton_subset_iff.mpr hv) (hR.disjoint _ _ (Ne.symm hj))

theorem isolate2_6 (R : Fin 6 → Finset (Fin n)) (E : Finset (Fin n)) :
    isolateSet R 2 E = ![R 0, R 1, R 2, R 3, R 4 \ E, R 5, E] := by
  funext i
  fin_cases i <;> rfl
end

section
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {R : Fin 5 → Finset (Fin n)} {t y : Fin n}

include dc hG in
theorem q_removal (hR : Binding (k := 3) R t y) (i : Fin 3) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (hd : D_3 i n G (isolateRole R i v)) :
    q M (R 0) (R 1) (R 2) (R 3) (R 4) =
      q M (remove R i v 0) (remove R i v 1) (remove R i v 2)
        (remove R i v 3) (remove R i v 4) := by
  let P := remove R i v
  have hp : Binding (k := 3) P t y := binding_remove3 hR i v
  have hs : ∀ j, Disjoint {v} (P j) := isolated_disjoint3 hR hv
  have orig (j : Fin 5) (hj : j ≠ i.succ.succ) : R j = P j := by
    unfold P remove
    rw [Function.update_of_ne hj]
  have restore : R i.succ.succ = {v} ∪ P i.succ.succ := by
    unfold P remove
    rw [Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  have hst : Disjoint {v} (P 0 ∪ (P 1 ∪ (P 2 ∪ (P 3 ∪ P 4)))) :=
    disjoint_union_right.mpr ⟨hs 0, disjoint_union_right.mpr ⟨hs 1,
      disjoint_union_right.mpr ⟨hs 2, disjoint_union_right.mpr ⟨hs 3, hs 4⟩⟩⟩⟩
  have hiso : isolateRole R i v = ![P 0, P 1, P 2, P 3, P 4, {v}] := by
    funext j
    fin_cases j <;> rfl
  rw [hiso] at hd
  have h01 : (0 : Fin 5) ≠ i.succ.succ := by intro h; have := congrArg Fin.val h; simp at this
  have h11 : (1 : Fin 5) ≠ i.succ.succ := by intro h; have := congrArg Fin.val h; simp at this
  rw [orig 0 h01, orig 1 h11]
  fin_cases i
  · change R 2 = {v} ∪ P 2 at restore
    rw [restore, orig 3 (by decide), orig 4 (by decide)]
    simp only [D_3, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Crit.sets, Crit.HoldsSets, Mut.graphSets,
      roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, under_empty] at hd
    exact q_drop_A M dc hG hst
      (hp.disjoint 4 0 (by decide)) (hp.disjoint 4 1 (by decide))
      (hp.disjoint 4 2 (by decide)) (hp.disjoint 4 3 (by decide))
      (hp.disjoint 0 1 (by decide)) (hp.disjoint 0 2 (by decide))
      (hp.disjoint 0 3 (by decide)) hd
  · change R 3 = {v} ∪ P 3 at restore
    rw [restore, orig 2 (by decide), orig 4 (by decide)]
    change _ ∨ _ at hd
    rcases hd with h | ⟨E, hE, h⟩
    · simp only [Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, under_empty] at h
      exact q_drop_B_first M dc hG hst
        (hp.disjoint 4 0 (by decide)) (hp.disjoint 4 1 (by decide))
        (hp.disjoint 4 2 (by decide)) (hp.disjoint 4 3 (by decide))
        (hp.disjoint 0 1 (by decide)) (hp.disjoint 0 2 (by decide))
        (hp.disjoint 0 3 (by decide)) h
    · change E ⊆ P 4 at hE
      rw [isolate2_6] at h
      simp only [Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, under_empty,
        bar_empty, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero, Matrix.cons_val_succ] at h
      have hh :
          DSep G {v} (P 4 \ E) (P 3 ∪ P 1) ∧
          DSep (under G (P 4 \ E)) {v} (P 4 \ E) (P 3 ∪ P 1) ∧
          ((¬ ∃ i ∈ E, i ∈ ancestors (bar G (P 4 \ E)) (P 3)) ∧
           (¬ ∃ i ∈ E, i ∈ ancestors (bar G (P 4 \ E)) (P 1))) ∧
          DSep (bar G ((P 4 \ E) ∪ E)) {v} E (P 3 ∪ (P 1 ∪ (P 4 \ E))) ∧
          DSep (bar G ((P 4 \ E) ∪ E)) {v} (P 2) (P 3 ∪ (P 1 ∪ ((P 4 \ E) ∪ E))) := h
      have hd' : ∀ j k : Fin 7, j ≠ k →
          Disjoint (![P 0, P 1, P 2, P 3, P 4 \ E, {v}, E] j)
            (![P 0, P 1, P 2, P 3, P 4 \ E, {v}, E] k) := by
        have he (j : Fin 5) (hj : j ≠ 4) : Disjoint E (P j) :=
          disjoint_of_subset_left hE (hp.disjoint _ _ hj.symm)
        have hc (j : Fin 5) (hj : j ≠ 4) : Disjoint (P 4 \ E) (P j) :=
          disjoint_of_subset_left sdiff_subset (hp.disjoint _ _ hj.symm)
        have hev : Disjoint E {v} := (disjoint_of_subset_right hE (hs 4)).symm
        have hcv : Disjoint (P 4 \ E) {v} := (disjoint_of_subset_right sdiff_subset (hs 4)).symm
        intro j k hjk
        fin_cases j <;> fin_cases k
        · exact (hjk rfl).elim
        · exact hp.disjoint 0 1 (by decide)
        · exact hp.disjoint 0 2 (by decide)
        · exact hp.disjoint 0 3 (by decide)
        · exact (hc 0 (by decide)).symm
        · exact (hs 0).symm
        · exact (he 0 (by decide)).symm
        · exact hp.disjoint 1 0 (by decide)
        · exact (hjk rfl).elim
        · exact hp.disjoint 1 2 (by decide)
        · exact hp.disjoint 1 3 (by decide)
        · exact (hc 1 (by decide)).symm
        · exact (hs 1).symm
        · exact (he 1 (by decide)).symm
        · exact hp.disjoint 2 0 (by decide)
        · exact hp.disjoint 2 1 (by decide)
        · exact (hjk rfl).elim
        · exact hp.disjoint 2 3 (by decide)
        · exact (hc 2 (by decide)).symm
        · exact (hs 2).symm
        · exact (he 2 (by decide)).symm
        · exact hp.disjoint 3 0 (by decide)
        · exact hp.disjoint 3 1 (by decide)
        · exact hp.disjoint 3 2 (by decide)
        · exact (hjk rfl).elim
        · exact (hc 3 (by decide)).symm
        · exact (hs 3).symm
        · exact (he 3 (by decide)).symm
        · exact hc 0 (by decide)
        · exact hc 1 (by decide)
        · exact hc 2 (by decide)
        · exact hc 3 (by decide)
        · exact (hjk rfl).elim
        · exact hcv
        · exact disjoint_sdiff.symm
        · exact hs 0
        · exact hs 1
        · exact hs 2
        · exact hs 3
        · exact hcv.symm
        · exact (hjk rfl).elim
        · exact hev.symm
        · exact he 0 (by decide)
        · exact he 1 (by decide)
        · exact he 2 (by decide)
        · exact he 3 (by decide)
        · exact disjoint_sdiff
        · exact hev
        · exact (hjk rfl).elim

      have heq := q_drop_B_second M dc hG hd' hh.1 hh.2.1 hh.2.2.1.1 hh.2.2.1.2
        hh.2.2.2.1 hh.2.2.2.2
      have er : (P 4 \ E) ∪ E = P 4 := sdiff_union_of_subset hE
      simpa only [er] using heq
  · change False at hd
    exact hd.elim

include dc hG in
theorem q_pruned (hR : Binding (k := 3) R t y)
    (hc : GraphCond.PrunedBy C_3.sets D_3 n G R) :
    ∀ x z, z ∈ off (R 1) x → q M (R 0) (R 1) (R 2) (R 3) (R 4) z =
      q M (R 0) (R 1) (R 2) (R 3) (R 4) x := by
  induction hc with
  | base R hc =>
    simp only [Crit.sets, C_3, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      under_empty, bar_empty] at hc
    exact q_base_stable M dc hG
      (hR.disjoint 4 0 (by decide)) (hR.disjoint 4 1 (by decide))
      (hR.disjoint 4 2 (by decide)) (hR.disjoint 4 3 (by decide))
      (hR.disjoint 0 1 (by decide)) (hR.disjoint 0 2 (by decide))
      (hR.disjoint 0 3 (by decide)) (hR.disjoint 1 2 (by decide))
      (hR.disjoint 1 3 (by decide)) (hR.disjoint 2 3 (by decide)) hc
  | step R i v hv hd _ ih =>
    rw [q_removal M dc hG hR i v hv hd]
    have he : remove R i v 1 = R 1 := by
      apply Function.update_of_ne
      intro h
      have := congrArg Fin.val h
      simp at this
    rw [← he]
    exact ih (binding_remove3 hR i v)
end

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG in
theorem inner_q {T Y A B S : Finset ι}
    (hts : Disjoint T S) (hta : Disjoint T A) (htb : Disjoint T B) (hty : Disjoint T Y)
    (hsa : Disjoint S A) (hsb : Disjoint S B) (hsy : Disjoint S Y)
    (he : DSep (under G S) T S (A ∪ (B ∪ Y))) :
    inner M T Y (S ∪ A) B = q M T Y A B S := by
  funext x
  unfold inner q icond
  refine sum_congr rfl fun z hz => ?_
  congr 1
  rw [show B ∪ ((S ∪ A) ∪ Y) = S ∪ (A ∪ (B ∪ Y)) by ac_rfl]
  exact exchange_set M dc hG he hts
    (disjoint_union_right.mpr ⟨hta, disjoint_union_right.mpr ⟨htb, hty⟩⟩)
    (disjoint_union_right.mpr ⟨hsa, disjoint_union_right.mpr ⟨hsb, hsy⟩⟩) z
end

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem binding_isolate0 (hR : Binding (k := 2) R t y) {S : Finset (Fin n)}
    (hs : S ⊆ R 2) : Binding (k := 3) (isolateSet R 0 S) t y := by
  constructor
  · exact hR.treatment
  · exact hR.outcome
  · exact isolate0_disjoint hR hs

theorem regroup_id5 (R : Fin 5 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3], [4]] R = R := by
  funext i
  fin_cases i <;> simp [regroup, roleUnion]

theorem via3 (hdo : DoCalculusAll) (hG : Acyclic G) (hR : Binding (k := 2) R t y)
    (hc : GraphCond.via 0 W_3 ![[0], [1], [2], [3], [4]]
      (GraphCond.PrunedBy C_3.sets D_3) n G R)
    (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  obtain ⟨S, hs, hw, hc⟩ := hc
  rw [regroup_id5] at hc
  have hq := q_pruned M (hdo n card) hG (binding_isolate0 hR hs) hc
  have hd := isolate0_disjoint hR hs
  rw [isolate0] at hd hw hq
  simp only [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
    ] at hw
  have he : inner M (R 0) (R 1) (S ∪ (R 2 \ S)) (R 3) =
      q M (R 0) (R 1) (R 2 \ S) (R 3) S :=
    inner_q M (hdo n card) hG (hd 0 4 (by decide))
      (hd 0 2 (by decide)) (hd 0 3 (by decide)) (hd 0 1 (by decide))
      (hd 4 2 (by decide)) (hd 4 3 (by decide)) (hd 4 1 (by decide)) hw.2
  have hrest : S ∪ (R 2 \ S) = R 2 := union_sdiff_of_subset hs
  rw [hrest] at he
  rw [eval_outer G M R hR, stable_outer M (hR.disjoint 1 2 (by decide))
    (by rw [he]; exact hq) x, hR.outcome]
  have hyt : Disjoint ({y} : Finset (Fin n)) {t} := by
    rw [← hR.treatment, ← hR.outcome]
    exact hR.disjoint 1 0 (by decide)
  have hn : ¬ ∃ i ∈ R 0, i ∈ ancestors G (R 1) := hw.1
  rw [hR.treatment, hR.outcome] at hn
  have hnt : t ∉ ancestors G {y} := fun ht => hn ⟨t, mem_singleton_self t, ht⟩
  rw [M.effect_eq_cond hG, Aux62.Aux13.unchanged M (hdo n card) hG hyt.symm hnt]
end

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hR hc card M x
  unfold H at hc
  induction hc with
  | base R hc =>
    rcases hc with hc | ⟨hw, hs⟩ | hs | hs
    · exact base_case M (dc n card) hG hR hc x
    · exact via1 (dc n card) hG hR hw hs dc card M x
    · exact via2 dc hG hR hs card M x
    · exact via3 dc hG hR hs card M x
  | step R i v hv hd _ ih =>
    rw [removal M (dc n card) hG hR i v hv hd x]
    exact ih (Aux62.Aux13.binding_remove hR i v)

end IdTheory.Discovered.Shape59

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape59.F IdTheory.Discovered.Shape59.H :=
  IdTheory.Discovered.Shape59.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape59.F IdTheory.Discovered.Shape59.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape59.sufficient

#print axioms IdTheory.Discovered.Shape59.sufficient
