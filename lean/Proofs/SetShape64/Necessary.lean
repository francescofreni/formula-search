import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape64

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) (P(t | a, b, y) P(y | a)) / ((sum_{y} P(t | a, b, y) P(y | a)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.div (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})) (.sum {1} (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A, B} in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({A} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {A} | {} in G))) ∨ (({T} ⊥ {B} | {A, Y} in G) ∧ ({A} ⊥ {Y} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {B} | {A, Y} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T]) ∧ (({T} ⊥ {B} | {} in G) ∨ ({A} ⊥ {B} | {} in G))) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {T} | {B} in G) ∧ (({T} ⊥ {B} | {A, Y} in G) ∨ ({B} ⊥ {Y} | {A} in G)))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [1] [2] []))))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.and (.dsep ⟨[], []⟩ [2] [1] [0]) (.dsep ⟨[], [0]⟩ [0] [1] []))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2]) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [2] [3] []))))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.and (.dsep ⟨[], []⟩ [2] [0] [3]) (.or (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.dsep ⟨[], []⟩ [3] [1] [2])))))))

/-- When a variable `C` may be removed, from A: ((({T} ⊥ {C} | {B, A, Y} in G) ∧ ({Y} ⊥ {C} | {A} in G)) ∨ (({B} ⊥ {C} | {A, Y} in G) ∧ ({Y} ⊥ {C} | {B, A, T} in G))); from B: ((({T} ⊥ {C} | {B, A, Y} in G) ∨ (({Y} ⊥ {C} | {B, A, T} in G) ∧ ({Y} ⊥ {C} | {B, A} in G))) ∧ (({A} ⊥ {C} | {B} in G) ∨ ({T} ⊥ {C} | {B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [0] [4] [3, 2, 1]) (.dsep ⟨[], []⟩ [1] [4] [2])) (.and (.dsep ⟨[], []⟩ [3] [4] [2, 1]) (.dsep ⟨[], []⟩ [1] [4] [3, 2, 0]))), (.and (.or (.dsep ⟨[], []⟩ [0] [4] [3, 2, 1]) (.and (.dsep ⟨[], []⟩ [1] [4] [3, 2, 0]) (.dsep ⟨[], []⟩ [1] [4] [3, 2]))) (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3])))]

/-- A step to Σ_{a, b} P(a | b) P(b | t) P(y | a, t): ({T} ⊥ {B} | {A, Y} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [0] [3] [2, 1])

/-- Its criterion: ((({Y} ⊥ {A} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({A} ⊥ {T} | {B} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {T} | {A} in G[under T]) ∧ ({A} ⊥ {T} | {} in G[bar T]) ∧ ({A} ⊥ {B} | {} in G)) ∨ (({Y} ⊥ {T} | {A} in G[under T]) ∧ ({A} ⊥ {T} | {} in G[bar T]) ∧ ({B} ⊥ {T} | {} in G))). -/
def C_1 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [2] [0] [3]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] [2]) (.and (.dsep ⟨[0], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.and (.dsep ⟨[], [0]⟩ [1] [0] [2]) (.and (.dsep ⟨[0], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [3] [0] []))))))

/-- Its removals: (({Y} ⊥ {C} | {T, A} in G) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A} in G))); (({A} ⊥ {C} | {B} in G) ∨ ({T} ⊥ {C} | {B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [0, 2]) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2]))), (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3]))]

/-- A step to Σ_{a, b} P(a | b) P(b | t) P(y | a): ({Y} ⊥ {T} | {A} in G). -/
def W_1_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({B} ⊥ {A} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(Y) in G[bar B]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ (B ∈ An(A) in G) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {A} | {} in G[under B]) ∧ ({A} ⊥ {Y} | {} in G[under A]))). -/
def C_1_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [3] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [3] [2] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[3], []⟩ 0 1)) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.anc ⟨[], []⟩ 3 2) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.and (.dsep ⟨[], [3]⟩ [3] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] []))))))))))

/-- Its removals: (({B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {A} in G)); (({A} ⊥ {C} | {B} in G) ∨ ({T} ⊥ {C} | {B} in G)). -/
def D_1_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [2])), (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3]))]

/-- A step to Σ_{a} P(a | t) P(y | a): ({A} ⊥ {T} | {B} in G). -/
def W_1_1_1 : Crit 4 := (.dsep ⟨[], []⟩ [2] [0] [3])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C_1_1_1 : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- Its removals: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D_1_1_1 : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_1_1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_1_1.sets
    (GraphCond.viaWhole W_1_1_1 ![[0], [1], [2]] (C_1_1_1.pruned D_1_1_1))) D_1_1

/-- A step to the effect: P(y | a, do(t)) averaged: ({T} ⊥ {Y} | {A} in G[under T]). -/
def W_1_2 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2])

/-- Its criterion: ¬(A ∈ An(A) in G). -/
def C_1_2 : Crit 4 := (.not (.anc ⟨[], []⟩ 2 2))

/-- Its removals: ((({C} ⊥ {B} | {A} in G) ∧ (¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A} in G[bar T])); (({A} ⊥ {C} | {B} in G) ∨ ({T} ⊥ {C} | {B} in G)). -/
def D_1_2 : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [4] [3] [2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2])), (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_1.sets
    (GraphCond.or (GraphCond.viaWhole W_1_1 ![[0], [1], [2], [3]] H_1_1)
    (GraphCond.viaWhole W_1_2 ![[0], [1], [2], [3]] (C_1_2.pruned D_1_2)))) D_1

/-- A step to Σ_{a, b} P(a | b) P(b | t) P(y | a, b, t): ({Y} ⊥ {B} | {A} in G). -/
def W_2 : Crit 4 := (.dsep ⟨[], []⟩ [1] [3] [2])

/-- Its criterion: ((({Y} ⊥ {T} | {} in G[under T]) ∧ ({A} ⊥ {T} | {B} in G)) ∨ (({Y} ⊥ {T} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {B, T} in G)) ∨ (({Y} ⊥ {T} | {A, B} in G[under T]) ∧ (({A} ⊥ {T} | {B} in G) ∨ (¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[bar T]))) ∧ ({B} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {T} | {A, B} in G[under T]) ∧ (({A} ⊥ {T} | {B} in G) ∨ (¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[bar T]))) ∧ ({Y} ⊥ {B} | {T} in G[bar T]))). -/
def C_2 : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] []) (.dsep ⟨[], []⟩ [2] [0] [3])) (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] []) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] [2, 3]) (.and (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[0], []⟩ [2] [0] [3]))) (.dsep ⟨[], [0]⟩ [3] [0] []))) (.and (.dsep ⟨[], [0]⟩ [1] [0] [2, 3]) (.and (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[0], []⟩ [2] [0] [3]))) (.dsep ⟨[0], []⟩ [1] [3] [0]))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])))))]

/-- A step to the effect: ({T} ⊥ {Y} | {A, B} in G[under T]). -/
def W_2_1 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_2_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: ((¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(C) in G)) ∨ ({C} ⊥ {T} | {A, B} in G) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {B} in G[bar T]) ∧ ({C} ⊥ {T} | {B} in G[under T])) ∨ (({C} ⊥ {Y} | {A, B} in G[bar T]) ∧ (({A} ⊥ {C} | {B} in G) ∨ ({T} ⊥ {C} | {B} in G)))). -/
def D_2_1 : Fin 2 → Crit 5 := ![(.or (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 4)))) (.or (.dsep ⟨[], []⟩ [4] [0] [2, 3]) (.dsep ⟨[0], []⟩ [4] [1] [2, 3]))), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.and (.dsep ⟨[0], []⟩ [2] [4] [3]) (.dsep ⟨[], [0]⟩ [4] [0] [3]))) (.and (.dsep ⟨[0], []⟩ [4] [1] [2, 3]) (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3]))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2.sets
    (GraphCond.viaWhole W_2_1 ![[0], [1], [2], [3]] (C_2_1.pruned D_2_1))) D_2

/-- A step to Σ_{a, b} P(a | b) P(b | t) P(y | a): ({T} ⊥ {Y} | {A, B} in G). -/
def W_3 : Crit 4 := (.dsep ⟨[], []⟩ [0] [1] [2, 3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({B} ⊥ {A} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(Y) in G[bar B]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ (B ∈ An(A) in G) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {A} | {} in G[under B]) ∧ ({A} ⊥ {Y} | {} in G[under A]))). -/
def C_3 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [3] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [3] [2] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[3], []⟩ 0 1)) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.anc ⟨[], []⟩ 3 2) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.and (.dsep ⟨[], [3]⟩ [3] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] []))))))))))

/-- Its removals: (({B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {A} in G)); (({A} ⊥ {C} | {B} in G) ∨ ({T} ⊥ {C} | {B} in G)). -/
def D_3 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [2])), (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3]))]

/-- A step to Σ_{a} P(a | t) P(y | a): ({A} ⊥ {T} | {B} in G). -/
def W_3_1 : Crit 4 := (.dsep ⟨[], []⟩ [2] [0] [3])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C_3_1 : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- Its removals: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D_3_1 : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_3 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_3.sets
    (GraphCond.viaWhole W_3_1 ![[0], [1], [2]] (C_3_1.pruned D_3_1))) D_3

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] H_1)
    (GraphCond.or (GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] H_2)
    (GraphCond.viaWhole W_3 ![[0], [1], [2], [3]] H_3)))) D
/- Set proofs of the three simpler formulas, copied from the allowed accepted sources. -/
namespace Via00
open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) P(y | a)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.prob 1 {2}))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({B} ⊥ {A} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(Y) in G[bar B]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ (B ∈ An(A) in G) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {A} | {} in G[under B]) ∧ ({A} ⊥ {Y} | {} in G[under A]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [3] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [3] [2] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[3], []⟩ 0 1)) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.anc ⟨[], []⟩ 3 2) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.and (.dsep ⟨[], [3]⟩ [3] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] []))))))))))

/-- When a variable `C` may be removed, from A: (({B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {A} in G)); from B: (({A} ⊥ {C} | {B} in G) ∨ ({T} ⊥ {C} | {B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [2])), (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3]))]

/-- A step to Σ_{a} P(a | t) P(y | a): ({A} ⊥ {T} | {B} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [2] [0] [3])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C_1 : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- Its removals: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D_1 : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.viaWhole W_1 ![[0], [1], [2]] (C_1.pruned D_1))) D
/- Proof outline

After each permitted removal we retain validity for every choice of
finite state spaces. In the reduced graph the three-assignment witnesses
constrain the ancestral families that can connect the two roles.

If the outcome component at A does not reach B, the opposite component
cannot reach A either. The one-set step or the separation branch of C
then applies. Otherwise escapeZone constructs connections between the
terminal families in the two roles.

For these families we perturb a product model with independent signs.
The endpoint regressions and intervention average stay fixed. Expanding
the remaining joint moment forces it to vanish for centered local tests.
Independent coordinates for different terminals reduce this constraint
to one terminal. Varying its binary table and isolating a denominator
then gives a separation that contradicts its connection to the endpoint.
-/

-- The necessary direction for the one-set step, from SetShape14.
namespace Short
/-- The shape: (sum_{a} P(a | t) P(y | a)). -/
def F : Formula (Fin 3) := (.sum {2} (.mul (.prob 2 {0}) (.prob 1 {2})))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- When a variable `B` may be removed, from A: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]
-- The reachability, Markov and witness arguments below are adapted from
-- SetShape06. Here every sum and removal acts on a single set A.
set_option maxHeartbeats 1600000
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

private theorem reach_under_of_no_through {n : ℕ} {G : Graph (Fin n)}
    (S : Finset (Fin n)) {s v : Fin n} (p : Reach G s v)
    (hS : ∀ u ∈ S, ¬ (Reach G s u ∧ Reach G u v)) :
    Reach (under G S) s v := by
  rcases reach_under_or_through S p with ph | ⟨u, hu, hs, hv⟩
  · exact ph
  · exact (hS u hu ⟨hs, hv⟩).elim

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
    {t y : Fin n} {A : Finset (Fin n)}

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
    (A : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off A x, cond P A {t} z * cond P {y} A z

private theorem eval_score {R : Fin 3 → Finset (Fin n)} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = score P t y (R 2) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, singleton_biUnion,
    hr.treatment, hr.outcome, score]
  rfl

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

-- Sum out v either by dropping it from the conditioning of Y or
-- by factoring out its conditional given the rest of A.
private theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G {t} {v} A ∨ DSep G {y} {v} A)
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) x = score M.joint t y A x := by
  have hvt : v ∉ ({t} : Finset (Fin n)) := by simp [ht]
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]
  unfold score
  rw [sum_off_insert ha]
  refine sum_congr rfl fun z _ => ?_
  rcases hd with hd | hd
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {v} (A ∪ {t}) w = cond M.joint {v} A w := by
      rw [union_comm]
      exact globalMarkov hG M hd.symm w
    simp only [chain M A {t} v, he, const_cond M.joint ha hvt]
    rw [← tot M {y} A hyv ha z, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v A) w = cond M.joint {y} A w :=
      globalMarkov hG M hd w
    simp only [he, const_cond M.joint hyv ha, ← sum_mul]
    rw [sum_cond_added _ _ _ ha hvt]

variable {R : Fin 3 → Finset (Fin n)}

private theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ y ∉ R 2 := by
  have hh (i j : Fin 3) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)

private theorem removed (hr : Binding R t y) (i : Fin 1) (v : Fin n) :
    Binding (remove R i v) t y := by
  have hsub (j : Fin 3) : remove R i v j ⊆ R j := by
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
    DSep G {t} {v} (R 2 \ {v}) ∨ DSep G {y} {v} (R 2 \ {v}) := by
  have h0 : isolateRole R 0 v 0 = {t} := by
    change remove R 0 v 0 = _
    exact (removed hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (removed hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3]

private theorem removal_preserves (hG : Acyclic G) (hr : Binding R t y)
    (v : Fin n) (hv : v ∈ R 2) (hd : (D 0).HoldsSets G (isolateRole R 0 v))
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R 0 v)).eval M.joint x := by
  rw [eval_score hr, eval_score (removed hr 0 v)]
  obtain ⟨_,hta,hya⟩ := apart hr
  change score _ _ _ _ _ = score _ _ _ (Function.update R 2 (R 2 \ {v}) 2) _
  rw [Function.update_self]
  have hh := delA hG M (by simp : v ∉ R 2 \ {v})
    (ne_of_mem_of_not_mem hv hta) (ne_of_mem_of_not_mem hv hya) ((dropA_iff G hr v).mp hd) x
  rwa [← erase_eq, insert_erase hv, erase_eq] at hh

private def Reduced (G : Graph (Fin n)) (t y : Fin n) (A : Finset (Fin n)) : Prop :=
  ∀ v ∈ A, ¬ DSep G {t} {v} (A \ {v}) ∧ ¬ DSep G {y} {v} (A \ {v})

end Sets

-- Noisy binary copying in a subgraph, with one-point spaces on U.
private theorem enough_mass (n : ℕ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ k : ℕ, k ≤ n → (15 / 16 : ℝ) < q ^ k := by
  let e : ℝ := 1 / (16 * ((n : ℝ) + 1))
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hd : 0 < 16 * ((n : ℝ) + 1) := by linarith
  have he : 0 < e := one_div_pos.mpr hd
  have heHalf : e ≤ 1 / 2 := by
    dsimp [e]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨1 - e, by linarith, by linarith, ?_⟩
  intro k hk
  have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
  have hke : (k : ℝ) * e < 1 / 16 := by
    dsimp [e]
    rw [mul_one_div, div_lt_iff₀ hd]
    linarith
  have hpow : ∀ j : ℕ, 1 - (j : ℝ) * e ≤ (1 - e) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.cast_succ]
      have heq := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - e by linarith)
      have hnonneg : 0 ≤ (j : ℝ) * e * e :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) he.le) he.le
      nlinarith only [heq, hnonneg]
  linarith [hpow k]

private structure CopyWitness {n : ℕ} (G : Graph (Fin n)) (s : Fin n) (U : Finset (Fin n)) where
  card : Fin n → ℕ
  model : Model G (fun i => Fin (card i))
  x : Fin 2 → ∀ i, Fin (card i)
  oneCard : ∀ i ∈ U, card i = 1
  different : ∀ i ∉ U, Reach G s i → x 0 i ≠ x 1 i
  rootMass : ∀ b, (15 / 16 : ℝ) < model.doJoint {s} (x b) (x b)
  obsMass : ∀ b, (15 / 32 : ℝ) < model.joint (x b)

private theorem copyWitness {n : ℕ} (G : Graph (Fin n)) (s : Fin n)
    (U : Finset (Fin n)) (hs : s ∉ U) (hU : ∀ i j, i ∈ U → i ∉ G j) :
    Nonempty (CopyWitness G s U) := by
  classical
  let R (i : Fin n) : Prop := i ∉ U ∧ Reach G s i
  have hsR : R s := ⟨hs, .refl⟩
  have step (i : Fin n) (hi : R i) (his : i ≠ s) :
      ∃ p, R p ∧ p ∈ G i := by
    rcases hi.2.cases_tail with h | ⟨p, hp, he⟩
    · exact (his h).elim
    · exact ⟨p, ⟨fun hpU => hU p i hpU he, hp⟩, he⟩
  let card (i : Fin n) := if R i then 2 else 1
  have hc (i : Fin n) : 0 < card i := by
    dsimp [card]
    split_ifs <;> decide
  let x (b : Fin 2) (i : Fin n) : Fin (card i) :=
    if h : R i then ⟨b.val, by rw [show card i = 2 by simp [card, h]]; exact b.isLt⟩ else ⟨0, hc i⟩
  let prediction (i : Fin n) (z : ∀ j, Fin (card j)) : Fin (card i) :=
    if hi : R i ∧ i ≠ s then
      ⟨(z (step i hi.1 hi.2).choose).val, by
        have hp := (step i hi.1 hi.2).choose_spec.1
        simpa [card, hp, hi.1] using (z (step i hi.1 hi.2).choose).isLt⟩
    else ⟨0, hc i⟩
  obtain ⟨q, hq, hq1, hlarge⟩ := enough_mass n
  let f (i : Fin n) (z : ∀ j, Fin (card j)) (v : Fin (card i)) : ℝ :=
    if i = s then 1 / (card i : ℝ)
    else (if v = prediction i z then q else 0) + (1 - q) / (card i : ℝ)
  let M : Model G (fun i => Fin (card i)) := {
    cpt := f
    local_ := by
      intro i z w e
      have hpred : prediction i z = prediction i w := by
        by_cases hi : R i ∧ i ≠ s
        · simp only [prediction, dite_eq_left hi, Fin.mk.injEq]
          exact congrArg Fin.val (e _ (step i hi.1 hi.2).choose_spec.2)
        · simp only [prediction, dite_eq_right hi]
      funext v
      simp [f, hpred]
    pos := by
      intro i z v
      have hp : 0 < (1 - q) / (card i : ℝ) :=
        div_pos (sub_pos.mpr hq1) (Nat.cast_pos.mpr (hc i))
      dsimp [f]
      split_ifs <;> try linarith
      exact one_div_pos.mpr (Nat.cast_pos.mpr (hc i))
    norm := by
      intro i z
      have hc' : (card i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hc i).ne'
      by_cases hi : i = s
      · subst i
        simp [f, hc']
      · simp [f, hi, Finset.sum_add_distrib]
        rw [mul_comm (card i : ℝ), div_mul_cancel₀ _ hc']
        ring
  }
  have hpred (b : Fin 2) (i : Fin n) (his : i ≠ s) : prediction i (x b) = x b i := by
    by_cases hi : R i
    · have hp := (step i hi his).choose_spec.1
      apply Fin.ext
      simp [prediction, x, hi, his, hp]
    · apply Fin.ext
      simp [prediction, x, hi]
  have hroot (b : Fin 2) : (15 / 16 : ℝ) < M.doJoint {s} (x b) (x b) := by
    have hl : q ^ (univ \ {s} : Finset (Fin n)).card ≤
        M.doJoint {s} (x b) (x b) := by
      unfold Model.doJoint
      rw [ite_eq_left (fun _ _ => rfl), ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => hq.le) (fun i hi => ?_)
      have his : i ≠ s := by simpa using hi
      change q ≤ f i (x b) (x b i)
      rw [show f i (x b) (x b i) = q + (1 - q) / (card i : ℝ) by simp [f, his, hpred b i his]]
      exact le_add_of_nonneg_right
        (div_nonneg (sub_nonneg.mpr hq1.le) (Nat.cast_nonneg _))
    exact (hlarge _ (by simpa using Finset.card_le_univ (univ \ {s} : Finset (Fin n)))).trans_le hl
  have hobs (b : Fin 2) : (15 / 32 : ℝ) < M.joint (x b) := by
    have hcard : card s = 2 := ite_eq_left hsR
    have hcpt : M.cpt s (x b) (x b s) ≥ 1 / 2 := by
      change (1 / 2 : ℝ) ≤ f s (x b) (x b s)
      norm_num [f, hcard]
    have hprod : M.joint (x b) = M.cpt s (x b) (x b s) * M.doJoint {s} (x b) (x b) := by
      unfold Model.joint Model.doJoint
      rw [ite_eq_left (fun _ _ => rfl), ← Finset.erase_eq]
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ s)).symm
    rw [hprod]
    calc (15 / 32 : ℝ) < (1 / 2) * M.doJoint {s} (x b) (x b) := by linarith [hroot b]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcpt (M.doJoint_nonneg _ _ _)
  refine ⟨⟨card, M, x, ?_, ?_, hroot, hobs⟩⟩
  · intro i hi
    exact ite_eq_right (fun h : R i => h.1 hi)
  · intro i hi hp e
    have he := congrArg Fin.val e
    simp [x, show R i from ⟨hi, hp⟩] at he

private theorem marginal_lt_of_outside {n : ℕ} {card : Fin n → ℕ}
    (f : (∀ i, Fin (card i)) → ℝ) (hf : ∀ w, 0 ≤ f w) (hn : ∑ w, f w = 1)
    (S : Finset (Fin n)) (z w : ∀ i, Fin (card i))
    (hout : ¬ ∀ i ∈ S, w i = z i) {c : ℝ} (hc : c < f w) :
    marg f S z < 1 - c := by
  classical
  let D := univ.filter (fun v : ∀ i, Fin (card i) => ∀ i ∈ S, v i = z i)
  have hd : (∑ v ∈ D, f v) = marg f S z := by
    unfold D marg
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext v
    simp only [Finset.mem_filter]
  rw [← hd]
  have hw : w ∉ D := by simpa [D] using hout
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (insert w D)) (fun v _ _ => hf v)
  rw [Finset.sum_insert hw, hn] at hsum
  linarith

private theorem cond_large_of_two_points {n : ℕ} {card : Fin n → ℕ}
    (f : (∀ i, Fin (card i)) → ℝ) (hf : ∀ w, 0 ≤ f w) (hn : ∑ w, f w = 1)
    (S D : Finset (Fin n)) (z w : ∀ i, Fin (card i))
    (hz : (15 / 32 : ℝ) < f z) (hw : (15 / 32 : ℝ) < f w)
    (hout : ¬ ∀ i ∈ D, w i = z i) :
    (3 / 4 : ℝ) < cond f S D z := by
  classical
  have hD := marginal_lt_of_outside f hf hn D z w hout hw
  have hp := marg_pos hf D (show 0 < f z by linarith)
  have hSD : f z ≤ marg f (S ∪ D) z := by
    unfold marg
    exact Finset.single_le_sum (fun v _ => hf v) (by simp)
  rw [cond, lt_div_iff₀ hp]
  linarith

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
    {t y : Fin n} {A : Finset (Fin n)} {R : Fin 3 → Finset (Fin n)}

private theorem score_trivial_A (hG : Acyclic G) (hr : Binding R t y)
    (hA : ∀ i ∈ R 2, card i = 1)
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = marg M.joint {y} x := by
  have same (i : Fin n) (hi : i ∈ R 2) (u v : Fin (card i)) : u = v :=
    (show Subsingleton (Fin (card i)) by rw [hA i hi]; infer_instance).elim _ _
  have he (S : Finset (Fin n)) (w : ∀ i, Fin (card i)) :
      marg M.joint (S ∪ R 2) w = marg M.joint S w := by
    unfold marg
    apply sum_congr _ (fun _ _ => rfl)
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_union, or_imp, forall_and]
    exact and_iff_left fun i hi => same i hi _ _
  have hz (w : ∀ i, Fin (card i)) : marg M.joint (R 2) w = 1 := by
    simpa [marg_empty, ← M.doJoint_empty w, M.sum_doJoint hG] using he ∅ w
  have off_eq : off (R 2) x = {x} := by
    ext z
    simp only [off,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro h
      funext i
      by_cases hi : i ∈ R 2
      · exact same i hi _ _
      exact h i hi
    · rintro rfl i _
      rfl
  rw [eval_score hr, score, off_eq, sum_singleton, cond, union_comm, he,
    div_self (positive_margin M _ _).ne', one_mul, cond, he, hz, div_one]

private theorem no_directed_path_avoiding_A (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    t ∉ ancestors (under G (R 2)) {y} := by
  classical
  intro hpath
  obtain ⟨hty,hta,hya⟩ := apart hr
  let A := R 2
  let H := under G A
  have hsub : H.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hH : Acyclic H := by
    obtain ⟨rank, h⟩ := hG
    exact ⟨rank, fun i j hj => h i j (hsub i hj)⟩
  obtain ⟨W⟩ := copyWitness H t A hta
    (fun i j hi hj => (mem_sdiff.mp hj).2 hi)
  let card := W.card
  let M := W.model
  let x := W.x
  have hm (b : Fin 2) : (1 / 2 : ℝ) < M.doJoint {t} (x b) (x b) :=
    (by norm_num : (1 / 2 : ℝ) < 15 / 16).trans (W.rootMass b)
  let z := Function.update (x 0) y (x 1 y)
  have hzy : z y = x 1 y := Function.update_self y (x 1 y) (x 0)
  have hzt : z t = x 0 t := Function.update_of_ne hty (x 1 y) (x 0)
  have hdiff : x 0 y ≠ x 1 y :=
    W.different y hya ((mem_ancestors_singleton_iff _ _ _).mp hpath)
  have hleft : (1 / 2 : ℝ) < M.effect t y (x 1) := by
    apply (hm 1).trans_le
    exact Finset.single_le_sum (f := M.doJoint {t} (x 1))
      (fun w _ => M.doJoint_nonneg _ _ w) (by simp)
  have hright : M.effect t y z < (1 / 2 : ℝ) := by
    unfold Model.effect
    rw [M.doJoint_congr {t} (x0' := x 0) (by simpa using hzt)]
    convert marginal_lt_of_outside (M.doJoint {t} (x 0)) (M.doJoint_nonneg _ _)
      (M.sum_doJoint hH _ _) {y} z (x 0) (by simpa [hzy] using hdiff) (hm 0) using 1
    norm_num
  have hvalid0 := ((hv card).anti hsub) M z
  have hvalid1 := ((hv card).anti hsub) M (x 1)
  rw [score_trivial_A hH hr W.oneCard] at hvalid0 hvalid1
  have e : marg M.joint {y} z = marg M.joint {y} (x 1) :=
    marg_congr _ _ (by simpa using hzy)
  change _ = M.effect t y z at hvalid0
  change _ = M.effect t y (x 1) at hvalid1

  linarith

-- After cutting the arrows out of t, no single source may feed all
-- three of t, y and a member of A.
private theorem no_common_source (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (s : Fin n) :
    let H := under G {t}
    ¬ (s ∈ ancestors H {t} ∧ s ∈ ancestors H (R 2) ∧ s ∈ ancestors H {y}) := by
  classical
  dsimp only
  rintro ⟨ht, ha, hy⟩
  obtain ⟨hty,_,_⟩ := apart hr
  let A := R 2
  let H := under G {t}
  obtain ⟨a, haA, hpa⟩ := (mem_ancestors_iff_reaches _ _ _).mp ha
  have hsub : H.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hH : Acyclic H := by
    obtain ⟨rank, hrank⟩ := hG
    exact ⟨rank, fun i j hj => hrank i j (hsub i hj)⟩
  have htH (j : Fin n) : t ∉ H j := fun h => (mem_sdiff.mp h).2 (by simp)
  obtain ⟨W⟩ := copyWitness H s ∅ (notMem_empty _) (by simp)
  let card := W.card
  let M := W.model
  let x := W.x
  have hdt : x 0 t ≠ x 1 t :=
    W.different t (notMem_empty _) ((mem_ancestors_singleton_iff _ _ _).mp ht)
  have hda : x 0 a ≠ x 1 a :=
    W.different a (notMem_empty _) hpa
  have hdy : x 0 y ≠ x 1 y :=
    W.different y (notMem_empty _) ((mem_ancestors_singleton_iff _ _ _).mp hy)
  have hf (w : ∀ i, Fin (card i)) : 0 ≤ M.joint w :=
    Finset.prod_nonneg fun i _ => (M.pos i w (w i)).le
  have hn : ∑ w, M.joint w = 1 := by
    rw [← M.doJoint_empty (x 0), M.sum_doJoint hH]
  have hA : (3 / 4 : ℝ) < cond M.joint A {t} (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (W.obsMass 1) (W.obsMass 0) (fun h => hdt (h t (by simp)))
  have hY : (3 / 4 : ℝ) < cond M.joint {y} A (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (W.obsMass 1) (W.obsMass 0) (fun h => hda (h a haA))
  have hformula : (9 / 16 : ℝ) < (F.bindSets R).eval M.joint (x 1) := by
    rw [eval_score hr, score]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (a := x 1) (f := fun w =>
      cond M.joint A {t} w * cond M.joint {y} A w) ?_ ?_)
    · have h := mul_lt_mul hA hY.le (by norm_num) (by linarith : 0 ≤ cond M.joint A {t} (x 1))
      linarith
    · intro w _
      have hnonneg (S D : Finset (Fin n)) : 0 ≤ cond M.joint S D w := by
        unfold cond
        exact div_nonneg (Finset.sum_nonneg fun v _ => hf v)
          (Finset.sum_nonneg fun v _ => hf v)
      exact mul_nonneg (hnonneg _ _) (hnonneg _ _)
    · simp [off]
  let z := Function.update (x 0) t (x 1 t)
  have hproduct : M.doJoint {t} (x 1) z =
      ∏ i ∈ univ \ {t}, M.cpt i (x 0) (x 0 i) := by
    unfold Model.doJoint
    rw [ite_eq_left (by simp [z])]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hit : i ≠ t := by simpa using hi
    have hlocal : M.cpt i z = M.cpt i (x 0) := by
      apply M.local_
      intro j hj
      apply Function.update_of_ne
      intro e
      subst j
      exact htH i hj
    rw [hlocal]
    exact congrArg (M.cpt i (x 0)) (Function.update_of_ne hit _ _)
  have hmass : (15 / 32 : ℝ) < M.doJoint {t} (x 1) z := by
    apply (W.obsMass 0).trans_le
    have hjoint : M.joint (x 0) = M.cpt t (x 0) (x 0 t) * M.doJoint {t} (x 1) z := by
      unfold Model.joint
      rw [hproduct, ← Finset.erase_eq]
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ t)).symm
    have hle : M.cpt t (x 0) (x 0 t) ≤ 1 := by
      rw [← M.norm t (x 0)]
      exact Finset.single_le_sum (fun v _ => (M.pos t (x 0) v).le) (Finset.mem_univ _)
    rw [hjoint]
    exact mul_le_of_le_one_left (M.doJoint_nonneg _ _ _) hle
  have heffect : M.effect t y (x 1) < 1 - (15 / 32 : ℝ) := by
    exact marginal_lt_of_outside (M.doJoint {t} (x 1)) (M.doJoint_nonneg _ _)
      (M.sum_doJoint hH _ _) {y} (x 1) z
      (fun h => hdy ((Function.update_of_ne hty.symm _ _).symm.trans (h y (by simp)))) hmass
  have hvalid := ((hv card).anti hsub) M (x 1)
  change _ = M.effect t y (x 1) at hvalid
  linarith

-- High-weight entries have weight 1 and other entries have weight e.
-- The two assignments give at least eL mass to (A,t) and (A,y).
-- Every assignment contributing to either denominator or to the
-- interventional outcome needs a low-weight entry. Thus validity
-- would imply (eL)^2 ≤ (Ne)^3.
private abbrev State (n : ℕ) := Fin n → Fin 3

private theorem rare_obstruction (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (good : Fin n → State n → Fin 3 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 0)
    (w₁ w₂ : State n)
    (hA : ∀ i ∈ R 2, w₂ i = w₁ i)
    (p q : Fin n)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (h₂ : ∀ i, i ≠ q → good i w₂ (w₂ i))
    (c₁ : ∀ x, (∀ i ∈ ({t} : Finset (Fin n)), x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₂ : ∀ x, (∀ i ∈ R 2, x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₃ : ∀ x, x t = w₁ t → x y = w₂ y → (∀ i, i ≠ t → good i x (x i)) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/3 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let e := min 1 ((L*L) / (N*N*N) / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos hl hl) (mul_pos (mul_pos hn hn) hn)))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*N*N*e < L*L := by
    rw [mul_comm, ← lt_div_iff₀ (mul_pos (mul_pos hn hn) hn)]
    exact (min_le_right _ _).trans_lt (half_lt_self (by
      exact div_pos (mul_pos hl hl) (mul_pos (mul_pos hn hn) hn)))
  let f (i : Fin n) (x : State n) (v : Fin 3) : ℝ := if good i x v then 1 else e
  have fp (i x v) : 0 < f i x v := by unfold f; split <;> first | exact zero_lt_one | exact ep
  have fle (i x v) : f i x v ≤ 1 := by unfold f; split <;> first | exact le_rfl | exact es
  let d (i : Fin n) (x : State n) := ∑ v, f i x v
  have dlo (i x) : 1 ≤ d i x := by
    have hh := single_le_sum (s := univ) (f := f i x) (fun v _ => (fp i x v).le) (mem_univ 0)
    simpa only [f, ite_eq_left (hd i x)] using hh
  have dhi (i x) : d i x ≤ 3 := by
    have hh := sum_le_sum (s := univ) (fun v _ => fle i x v)
    simpa [d] using hh
  have dp (i x) : 0 < d i x := zero_lt_one.trans_le (dlo i x)
  let M : Model G (fun _ => Fin 3) := {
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
  have low (i x) (h : good i x (x i)) : 1 / 3 ≤ M.cpt i x (x i) := by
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
    have eq : L = ∏ _i : Fin n, (1/3 : ℝ) := by simp [L]
    rw [eq, ← mul_prod_erase _ _ (mem_univ k), Model.joint,
      ← mul_prod_erase _ _ (mem_univ k), ← mul_assoc]
    refine mul_le_mul ?_ (prod_le_prod₀ (by intros; norm_num)
      (fun i hi => low i x (h i (ne_of_mem_erase hi)))) (prod_nonneg (by intros; norm_num)) (M.pos _ _ _).le
    change _ ≤ f k x _ / d k x
    rw [← mul_div_assoc, mul_one]
    exact div_le_div₀ (fp _ _ _).le (by unfold f; split; exact es; exact le_rfl)
      (dp _ _) (dhi _ _)
  have up (P : State n → ℝ) (S : Finset (Fin n)) (z : State n)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ e) : marg P S z ≤ N * e := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, e := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : State n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
      _ = _ := by simp [N]
  obtain ⟨hty,_,hya⟩ := apart hr
  let z := Function.update w₁ y (w₂ y)
  have hz (i : Fin n) (h : i ≠ y) : z i = w₁ i := Function.update_of_ne h _ _
  have ht : z t = w₁ t := hz t hty
  have hy : z y = w₂ y := Function.update_self _ _ _
  have zA (i) (h : i ∈ R 2) := hz i (ne_of_mem_of_not_mem h hya)
  have zT (i) (h : i ∈ ({t} : Finset (Fin n))) : z i = w₁ i := by
    obtain rfl := mem_singleton.mp h
    exact ht
  have u₁ : marg M.joint {t} z ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => c₁ w
      (fun i hi => (hw i hi).trans (zT _ hi)) (fun i => h i (mem_univ _))
  have u₂ : marg M.joint (R 2) z ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => c₂ w
      (fun i hi => (hw i hi).trans (zA _ hi)) (fun i => h i (mem_univ _))
  have u₃ : M.effect t y z ≤ N * e := by
    apply up
    intro w hw
    unfold Model.doJoint
    split
    next hh =>
      exact upper w _ fun h => c₃ w ((hh t (by simp)).trans ht)
        ((hw y (by simp)).trans hy) (fun i hi => h i (by simp [hi]))
    next => exact ep.le
  have lm (S : Finset (Fin n)) (w : State n) (h : ∀ i ∈ S, w i = z i) :
      M.joint w ≤ marg M.joint S z := by
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => (joint_pos M w).le) (mem_agree.mpr h)
  have l₁ : e * L ≤ marg M.joint (R 2 ∪ {t}) z := by
    apply (lower w₁ p h₁).trans
    apply lm
    intro i hi
    exact (mem_union.mp hi).elim (fun h => (zA i h).symm) (fun h => (zT i h).symm)
  have l₂ : e * L ≤ marg M.joint ({y} ∪ R 2) z := by
    apply (lower w₂ q h₂).trans
    apply lm
    intro i hi
    rcases mem_union.mp hi with h | h
    · obtain rfl := mem_singleton.mp h
      exact hy.symm
    · exact (hA i h).trans (zA i h).symm
  have hval := hv (fun _ => 3) M z
  rw [eval_score hr,score] at hval
  have one : cond M.joint (R 2) {t} z * cond M.joint {y} (R 2) z ≤ N * e := by
    apply le_trans _ u₃
    rw [← hval]
    have nn (S H : Finset (Fin n)) (w : State n) : 0 ≤ cond M.joint S H w :=
      (div_pos (positive_margin _ _ _) (positive_margin _ _ _)).le
    exact single_le_sum (fun w _ => mul_nonneg (nn _ _ w) (nn _ _ w)) (by simp [off])
  rw [cond,cond,div_mul_div_comm,
    div_le_iff₀ (mul_pos (positive_margin M _ _) (positive_margin M _ _))] at one
  have lo := mul_le_mul l₁ l₂ (mul_pos ep hl).le (positive_margin M _ _).le
  have up' := mul_le_mul_of_nonneg_left (mul_le_mul u₁ u₂
    (positive_margin M _ _).le (mul_pos hn ep).le) (mul_pos hn ep).le
  have bad := lo.trans (one.trans up')
  have hh := mul_lt_mul_of_pos_right small (mul_pos ep ep)
  linarith only [hh,bad]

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

private theorem reach_cut_last {Z : Finset (Fin n)} {u v : Fin n}
    (p : Reach G u v) : Reach (under G Z) u v ∨ u ∈ ancestors G Z := by
  rcases reach_under_or_through Z p with h | ⟨i,hi,hui,_⟩
  · exact Or.inl h
  · exact Or.inr ((mem_ancestors_iff_reaches _ _ _).mpr ⟨i,hi,hui⟩)

private def ClosedOn (G : Graph (Fin n)) (A : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ c ∈ ancestors G A, ∀ i ∈ insert c (G c), i ∉ A →
    ∀ j ∈ insert c (G c), j ∉ A → (P i ↔ P j)

private theorem out_bridge (hr : Binding R t y) (ht : t ∈ ancestors G (R 2))
    (hf : ¬ DSep G {y} {t} (R 2)) :
    ∃ u, u ∉ R 2 ∧ Reach (under G (R 2)) u y ∧
      ∀ P, P t → ClosedOn G (R 2) P → P u := by
  classical
  let A := R 2
  let L := ancestors G A
  let W (i : Fin n) := ∀ P, P t → ClosedOn G A P → P i
  let H (i : Fin n) := i ∈ L ∧ W i
  by_contra hn
  have hy : ∀ i, i ∉ A → Reach (under G A) i y → ¬ H i :=
    fun i h p hi => hn ⟨i,h,p,hi.2⟩
  have hj (c : Fin n) (hc : c ∈ ancestors G ({t} ∪ {y} ∪ A)) :
      c ∈ L ∨ Reach (under G A) c y := by
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    simp only [mem_union, mem_singleton] at hv
    rcases hv with (rfl|rfl)|hv
    · left
      obtain ⟨a,ha,pa⟩ := (mem_ancestors_iff_reaches _ _ _).mp ht
      exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,p.trans pa⟩
    · exact (reach_cut_last p).symm
    · exact Or.inl ((mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,p⟩)
  apply hf
  apply DSep.symm
  refine sep_coloring H ?_ ?_ ?_
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨ht, fun _ h _ => h⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact hy _ (apart hr).2.2 .refl
  · intro c hc i hi ia j hji ja
    rcases hj c hc with h | h
    · have hs : insert c (G c) ⊆ L :=
        insert_subset h (fun _ he => ancestors_parent_closed G _ h he)
      exact ⟨fun h' => ⟨hs hji, fun P hP hh => (hh c h i hi ia j hji ja).mp (h'.2 P hP hh)⟩,
        fun h' => ⟨hs hi, fun P hP hh => (hh c h i hi ia j hji ja).mpr (h'.2 P hP hh)⟩⟩
    · have neg (i) (hi : i ∈ insert c (G c)) (ha : i ∉ A) : ¬ H i := by
        apply hy i ha
        rcases mem_insert.mp hi with rfl | hi
        · exact h
        · exact h.head (mem_sdiff.mpr ⟨hi,ha⟩)
      exact iff_of_false (neg _ hi ia) (neg _ hji ja)

private theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

-- Conditioning on A forces a choice of 2 versus a different value to
-- agree across each ancestral family outside A. ClosedOn records this
-- propagation, including propagation between parents of a collider in A.
private theorem no_color_bridge (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    {p u : Fin n} (hp : p ∈ ancestors (under G (R 2)) {t})
    (hs : p ∈ ancestors G (R 2))
    (huy : Reach (under G (R 2)) u y)
    (hu : ∀ P, P p → ClosedOn G (R 2) P → P u) : False := by
  classical
  obtain ⟨_,htA,hyA⟩ := apart hr
  let A := R 2
  let w₁ : State n := fun _ => 1
  let w₂ : State n := fun i => if i ∈ A then 1 else 2
  let fits (i : Fin n) (x w : State n) (v : Fin 3) :=
    v = w i ∧ ∀ j ∈ G i, x j = w j
  let good (i : Fin n) (x : State n) (v : Fin 3) :=
    v = 0 ∨ (i ≠ p ∧ fits i x w₁ v) ∨ (i ≠ u ∧ fits i x w₂ v)
  have h₂ (i) : w₂ i = (if i ∈ A then 1 else 2) := rfl
  have aux : ∀ i ∈ ancestors (under G A) {t}, i ∉ A := by
    apply back_prop
    · simpa using htA
    exact fun _ _ _ hj => (mem_sdiff.mp hj).2
  have pa : p ∉ A := aux p hp
  have noT (x : State n) (h : good p x (x p)) : x p ≠ 1 := by
    rcases h with h | h | h
    · rw [h]
      decide
    · exact (h.1 rfl).elim
    · rw [h.2.1,h₂,ite_eq_right pa]
      decide
  have noU (x : State n) (i : Fin n) (h : good i x (x i)) (hh : x i = 2) :
      i ≠ u ∧ fits i x w₂ (x i) := by
    rcases h with h | h | h
    · exact (by rw [hh] at h; contradiction)
    · have e : (2 : Fin 3) = 1 := hh.symm.trans h.2.1
      contradiction
    · exact h
  apply rare_obstruction hr hv good _ (fun _ _ => Or.inl rfl) w₁ w₂
    (fun _ h => ite_eq_left h) p u
    (fun _ h => Or.inr (Or.inl ⟨h,rfl,fun _ _ => rfl⟩))
    (fun _ h => Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩))
  · intro x h hx
    apply noT x (hx p)
    have hs' : ∀ i ∈ ancestors (under G A) {t}, i ∉ A ∧ x i = 1 := by
      apply back_prop
      · intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨htA,h _ (mem_singleton_self _)⟩
      intro i hi j hj
      obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
      refine ⟨hn,?_⟩
      rcases hx i with hd | h1 | h2
      · rw [hi.2] at hd
        contradiction
      · exact h1.2.2 _ hj
      · have e := hi.2.symm.trans h2.2.1
        simp [w₂,hi.1] at e
    exact (hs' p hp).2
  · intro x h hx
    have nonzero : ∀ i ∈ ancestors G A, x i = 1 ∨ x i = 2 := by
      refine back_prop _ _ _ (fun i hi => Or.inl (h i hi)) ?_
      intro i hi j hj
      rcases hx i with hd | h1 | h2
      · rcases hi with hi|hi <;> rw [hd] at hi <;> contradiction
      · exact Or.inl (h1.2.2 j hj)
      · rw [h2.2.2 j hj,h₂]
        split <;> simp
    have xt : x p = 2 := (nonzero p hs).resolve_left (noT _ (hx p))
    have xp : ClosedOn G A (fun i => x i = 2) := by
      intro c hc i hi ia j hj ja
      change x i = 2 ↔ x j = 2
      have all (w : State n) (hw : fits c x w (x c)) :
          ∀ k ∈ insert c (G c), x k = w k := by
        intro k hk
        rcases mem_insert.mp hk with rfl | h
        · exact hw.1
        · exact hw.2 _ h
      rcases hx c with hd|h1|h2
      · rcases nonzero c hc with he|he <;> rw [hd] at he <;> contradiction
      · rw [all _ h1.2 _ hi, all _ h1.2 _ hj]
      · rw [all _ h2.2 _ hi, all _ h2.2 _ hj,h₂,h₂,ite_eq_right ia,ite_eq_right ja]
    exact (noU x u (hx u) (hu _ xt xp)).1 rfl
  · intro x hxt hxy hx
    have ht' : x t = 1 := hxt
    have step : ∀ i ∈ ancestors (under G A) {y}, i ∉ A ∧ x i = 2 := by
      apply back_prop
      · intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨hyA,hxy.trans (ite_eq_right hyA)⟩
      intro i hi j hj
      have hit : i ≠ t := by
        rintro rfl
        have e := ht'.symm.trans hi.2
        contradiction
      have hp := (noU x i (hx i hit) hi.2).2.2 j (mem_sdiff.mp hj).1
      exact ⟨(mem_sdiff.mp hj).2,hp.trans (ite_eq_right (mem_sdiff.mp hj).2)⟩
    have xu := (step u ((mem_ancestors_singleton_iff _ _ _).mpr huy)).2
    have hut : u ≠ t := by
      rintro rfl
      rw [ht'] at xu
      contradiction
    exact (noU x u (hx u hut) xu).1 rfl
  · intro i x x' h
    funext v
    have e (w : State n) : fits i x w v = fits i x' w v := by
      unfold fits
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h j hj])
    simp only [good,e]

-- At a sink a in A, a connection given the rest of A has to use a
-- parent of a. Follow its moral component to a directed path to v.
private theorem sink_contact {a v : Fin n} (ha : a ∈ A) (hv : v ∉ A)
    (sink : ∀ c ∈ ancestors G (insert v A), a ∉ G c)
    (h : ¬ DSep G {v} {a} (A \ {a})) :
    ∃ u, u ∉ A ∧ u ∈ ancestors G A ∧ Reach (under G A) u v ∧
      ∀ P, ClosedOn G A P → (∀ k ∈ G a, k ∉ A → P k) → P u := by
  classical
  let W (i : Fin n) := ∀ P, ClosedOn G A P → (∀ k ∈ G a, k ∉ A → P k) → P i
  let P (i : Fin n) := i = a ∨ (i ∈ ancestors G A ∧ W i)
  by_contra hn
  have neg (i) (ia : i ∉ A) (p : Reach (under G A) i v) : ¬ P i := by
    rintro (rfl|⟨hi,hw⟩)
    · exact ia ha
    exact hn ⟨i,ia,hi,p,hw⟩
  have hu : {a} ∪ {v} ∪ (A \ {a}) = insert v A := by
    rw [union_comm {a},union_assoc,← insert_eq,← insert_eq,← erase_eq,insert_erase ha]
  apply h
  apply DSep.symm
  refine sep_coloring P (fun _ hi => Or.inl (mem_singleton.mp hi)) ?_ ?_
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact neg _ hv .refl
  rw [hu]
  intro c hc i hi ia j hj ja
  by_cases ce : c = a
  · subst c
    have yes (i) (hi : i ∈ insert a (G a)) (ia : i ∉ A \ {a}) : P i := by
      by_cases e : i = a
      · exact Or.inl e
      have hia : i ∉ A := fun hh => ia (mem_sdiff.mpr ⟨hh,by simp [e]⟩)
      have he := (mem_insert.mp hi).resolve_left e
      exact Or.inr ⟨ancestors_parent_closed G _ (seed_mem_ancestors _ _ ha) he,
        fun _ _ hp => hp i he hia⟩
    exact iff_of_true (yes _ hi ia) (yes _ hj ja)
  have ne (i) (hi : i ∈ insert c (G c)) (ia : i ∉ A \ {a}) : i ≠ a ∧ i ∉ A := by
    have e : i ≠ a := by
      rintro rfl
      exact (mem_insert.mp hi).elim (Ne.symm ce) (sink _ hc)
    exact ⟨e, fun h => ia (mem_sdiff.mpr ⟨h,by simp [e]⟩)⟩
  obtain ⟨ei,ni⟩ := ne _ hi ia
  obtain ⟨ej,nj⟩ := ne _ hj ja
  by_cases hl : c ∈ ancestors G A
  · have hs : insert c (G c) ⊆ ancestors G A :=
      insert_subset hl (fun _ he => ancestors_parent_closed G _ hl he)
    simp only [P,ei,ej,hs hi,hs hj,true_and,false_or]
    exact ⟨fun ii Q hq q => (hq c hl i hi ni j hj nj).mp (ii Q hq q),
      fun jj Q hq q => (hq c hl i hi ni j hj nj).mpr (jj Q hq q)⟩
  · have hp : Reach (under G A) c v := by
      obtain ⟨z,hz,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      rcases mem_insert.mp hz with rfl | hz
      · exact (reach_cut_last p).resolve_right hl
      · exact (hl ((mem_ancestors_iff_reaches _ _ _).mpr ⟨z,hz,p⟩)).elim
    have no (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A) : ¬ P k := by
      apply neg k nk
      rcases mem_insert.mp hk with rfl | hk
      · exact hp
      · exact hp.head (mem_sdiff.mpr ⟨hk,nk⟩)
    exact iff_of_false (no _ hi ni) (no _ hj nj)

-- If a remaining variable is not an ancestor of either endpoint,
-- a maximal such variable is a sink in both relevant ancestral graphs.
-- Its contacts with t and y then give a forbidden moral connection.
private theorem reduced_ancestry (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2)) :
    ∀ i ∈ R 2, Reach G i t ∨ Reach G i y := by
  classical
  obtain ⟨r,le⟩ := hG
  obtain ⟨_,hta,hya⟩ := apart hr
  let K := (R 2).filter fun i => ¬ (Reach G i t ∨ Reach G i y)
  intro i hi
  by_contra hn
  obtain ⟨a,hk,hm⟩ := K.exists_max_image r ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨ha,ha'⟩ := mem_filter.mp hk
  have sink (v) (he : v = t ∨ v = y) : ∀ c ∈ ancestors G (insert v (R 2)), a ∉ G c := by
    intro c hc e
    obtain ⟨z,hz,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    have q : Reach G a z := p.head e
    rcases mem_insert.mp hz with rfl|hz
    · apply ha'
      rcases he with rfl|rfl
      · exact Or.inl q
      · exact Or.inr q
    apply (not_lt_of_ge (hm z _)) ((le c a e).trans_le (reach_rank le p))
    exact mem_filter.mpr ⟨hz, fun h => ha' (h.imp (fun g => q.trans g) (fun g => q.trans g))⟩
  obtain ⟨ht,hy⟩ := red _ ha
  obtain ⟨p,_,ph,pt,pc⟩ := sink_contact ha hta (sink t (Or.inl rfl)) ht
  obtain ⟨u,_,_,uy,uc⟩ := sink_contact ha hya (sink y (Or.inr rfl)) hy
  apply no_color_bridge hr hv ((mem_ancestors_singleton_iff _ _ _).mpr pt) ph uy
  intro P hp hc
  apply uc P hc
  intro k hk ka
  by_contra hn
  apply pc (fun j => ¬ P j) (fun c h i hi ni j hj nj => not_congr (hc c h i hi ni j hj nj)) _ hp
  exact fun j hj ja hh => hn ((hc a (seed_mem_ancestors _ _ ha) j
    (mem_insert_of_mem hj) ja k (mem_insert_of_mem hk) ka).mp hh)

end Obstacles

section GraphConclusion

variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {R : Fin 3 → Finset (Fin n)} {A Z : Finset (Fin n)}

-- Color the ancestors of t. For separation it suffices that each
-- remaining ancestral family has only uncolored parents.
private theorem sep_by_ancestors
    (neg : ∀ i ∈ A, ¬ Reach G i t)
    (closed : ∀ c ∈ ancestors G (A ∪ Z), ¬ Reach G c t →
      ∀ i ∈ G c, ¬ Reach G i t) : DSep G {t} A Z := by
  refine sep_coloring (fun i => Reach G i t) ?_ neg ?_
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact .refl
  intro c hc i hi _ j hj _
  by_cases h : Reach G c t
  · have all (k) (hk : k ∈ insert c (G c)) : Reach G k t := by
      rcases mem_insert.mp hk with rfl | hk
      · exact h
      · exact h.head hk
    exact iff_of_true (all _ hi) (all _ hj)
  · have ca : c ∈ ancestors G (A ∪ Z) := by
      rw [union_assoc] at hc
      obtain ⟨u,hu,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      rcases mem_union.mp hu with hu | hu
      · obtain rfl := mem_singleton.mp hu
        exact (h p).elim
      exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨u,hu,p⟩
    have none (k) (hk : k ∈ insert c (G c)) : ¬ Reach G k t := by
      rcases mem_insert.mp hk with rfl | hk
      · exact h
      · exact closed c ca h k hk
    exact iff_of_false (none _ hi) (none _ hj)

-- The common-ancestor argument for marginal separation in Shape14,
-- with a set as the second endpoint.
private theorem marginal_sep (h : ∀ i, Reach G i t → i ∉ ancestors G A) :
    DSep G {t} A ∅ := by
  apply sep_by_ancestors
  · exact fun i hi p => h i p (seed_mem_ancestors _ _ hi)
  rw [union_empty]
  exact fun c hc _ i hi p => h i p (ancestors_parent_closed _ _ hc hi)

private theorem no_directed_bar_sep (h : ¬ Reach G t y) :
    DSep (bar G {t}) {t} {y} ∅ := by
  apply marginal_sep
  intro i hit hiy
  have eq : i = t := by
    rcases hit.cases_tail with he | ⟨j,_,e⟩
    · exact he.symm
    · simp [bar] at e
  subst i
  have sub : (bar G {t}).Sub G := by
    intro u v hv
    by_cases e : u = t
    · simp [bar,e] at hv
    · simpa [bar,e] using hv
  exact h (reach_mono sub ((mem_ancestors_singleton_iff _ _ _).mp hiy))

private theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

-- When t reaches A, any common source of t and y in G[under t]
-- either also reaches A there, or reaches both endpoints avoiding A.
-- In the latter case the source itself joins the two paths inside An(A).
private theorem under_sep (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ht : t ∈ ancestors G (R 2)) : DSep (under G {t}) {t} {y} ∅ := by
  apply marginal_sep
  intro i it' iy
  have no : i ∉ ancestors (under G {t}) (R 2) :=
    fun ia => no_common_source hG hr hv i
      ⟨(mem_ancestors_singleton_iff _ _ _).mpr it',ia,iy⟩
  have ia : i ∈ ancestors G (R 2) := by
    obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ht
    exact (mem_ancestors_iff_reaches _ _ _).mpr
      ⟨a,ha,(reach_mono (sub_under _ _) it').trans p⟩
  have avoid {v : Fin n} (p : Reach (under G {t}) i v) :
      Reach (under G (R 2)) i v := by
    have path := (reach_cut_last (Z := R 2) p).resolve_right no
    refine reach_mono ?_ path
    intro c j hj
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hj).1).1,(mem_sdiff.mp hj).2⟩
  exact no_color_bridge hr hv ((mem_ancestors_singleton_iff _ _ _).mpr (avoid it')) ia
    (avoid ((mem_ancestors_singleton_iff _ _ _).mp iy)) (fun _ h _ => h)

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

-- If t reaches no member of A, it cannot reach y either. In this
-- case the common-source obstruction applies in the original graph.
private theorem upstream_sep (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2))
    (ht : t ∉ ancestors G (R 2)) :
    DSep (bar G {t}) {t} {y} ∅ ∧ DSep G {t} (R 2) ∅ := by
  have ty : ¬ Reach G t y := by
    intro p
    exact no_directed_path_avoiding_A hG hr hv
      ((mem_ancestors_singleton_iff _ _ _).mpr ((reach_cut_last p).resolve_right ht))
  have no (i) (it' : Reach G i t) (ia : i ∈ ancestors G (R 2)) (iy : Reach G i y) :
      False := by
    obtain ⟨rank,le⟩ := hG
    apply no_common_source ⟨rank,le⟩ hr hv i
    refine ⟨(mem_ancestors_singleton_iff _ _ _).mpr ?_,?_,
      (mem_ancestors_singleton_iff _ _ _).mpr ?_⟩
    · exact reach_under_of_rank le _ it' (fun u hu => Or.inl (by rw [mem_singleton.mp hu]))
    · obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ia
      refine (mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,reach_under_of_no_through _ p ?_⟩
      rintro u hu ⟨_,q⟩
      obtain rfl := mem_singleton.mp hu
      exact ht ((mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,q⟩)
    · apply reach_under_of_no_through _ iy
      rintro u hu ⟨_,q⟩
      obtain rfl := mem_singleton.mp hu
      exact ty q
  -- Every ancestor of A that cannot reach y must reach t. None of
  -- its parents can reach y, so a member of A outside An(y) could
  -- have been removed by the outcome clause of D.
  have ancestry := reduced_ancestry hG hr hv red
  have toY (a) (ha : a ∈ R 2) : Reach G a y := by
    by_contra hn
    apply (red a ha).2
    apply sep_by_ancestors
    · simpa using hn
    rw [← insert_eq, ← erase_eq, insert_erase ha]
    intro c hc cy i hi iy
    obtain ⟨b,hb,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    rcases ancestry b hb with q|q
    · exact no i ((p.trans q).head hi) (ancestors_parent_closed G _ hc hi) iy
    · exact cy (p.trans q)
  refine ⟨no_directed_bar_sep ty, marginal_sep ?_⟩
  intro i it' ia
  obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ia
  exact no i it' ia (p.trans (toY a ha))

private theorem criterion_reduced (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2)) :
    C.HoldsSets G R := by
  simp [C, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment, hr.outcome]
  by_cases ht : t ∈ ancestors G (R 2)
  · refine Or.inr (Or.inr ⟨under_sep hG hr hv ht, DSep.symm ?_⟩)
    by_contra hf
    obtain ⟨u,_,huy,hu⟩ := out_bridge hr ht hf
    exact no_color_bridge hr hv (seed_mem_ancestors _ _ (mem_singleton_self t)) ht huy hu
  · exact Or.inl (upstream_sep hG hr hv red ht)

end GraphConclusion

theorem necessary : Formula.SetNecessary F (C.pruned D) := by
  intro n G hG R t y hr hv
  change Crit.Pruned C D G R
  classical
  induction hm : (R 2).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases hd : ∃ v ∈ R 2, (D 0).HoldsSets G (isolateRole R 0 v)
    · obtain ⟨v,hin,hd⟩ := hd
      apply Crit.Pruned.step R 0 v hin hd
      have lt : (remove R 0 v 2).card < m := by
        change (Function.update R 2 (R 2 \ {v}) 2).card < m
        rw [Function.update_self, ← erase_eq]
        exact (card_erase_lt_of_mem hin).trans_eq hm
      refine ih _ lt (remove R 0 v) (removed hr 0 v) ?_ rfl
      intro card M x
      rw [← removal_preserves hG hr v hin hd, hv card M x]
    · apply Crit.Pruned.base
      apply criterion_reduced hG hr hv
      intro v h
      exact not_or.mp (fun hh => hd ⟨v,h,(dropA_iff G hr v).mpr hh⟩)

end Short

open Short

section Main
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

private noncomputable def score (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x,
    cond P A B z * (cond P B {t} z * cond P {y} A z)

private theorem eval_score {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = score P t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion,
    hr.treatment, hr.outcome, score]
  unfold off
  apply sum_congr _ (fun _ _ => rfl)
  ext
  simp only [mem_filter]

private theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G B {v} A ∨ DSep G {y} {v} A)
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) B x = score M.joint t y A B x := by
  have htB : v ∉ ({t} : Finset (Fin n)) := by simp [ht]
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]
  unfold score
  rw [insert_union, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [const_cond M.joint hb htB]
  rcases hd.symm with hd | hd
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v A) w = cond M.joint {y} A w :=
      globalMarkov hG M hd w
    simp only [he, const_cond M.joint hyv ha, ← sum_mul]
    rw [sum_cond_added _ _ _ ha hb]
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {v} (A ∪ B) w = cond M.joint {v} A w := by
      rw [union_comm]
      exact globalMarkov hG M hd.symm w
    simp only [chain M A B v, he, const_cond M.joint ha hb]
    rw [← tot M {y} A hyv ha z, mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

private theorem delB (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G A {v} B ∨ DSep G {t} {v} B)
    (x : ∀ i, Fin (card i)) :
    score M.joint t y A (insert v B) x = score M.joint t y A B x := by
  have htB : v ∉ ({t} : Finset (Fin n)) := by simp [ht]
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]
  unfold score
  rw [union_insert, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [const_cond M.joint hyv ha]
  rcases hd.symm with hd | hd
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {v} (B ∪ {t}) w = cond M.joint {v} B w := by
      rw [union_comm]; exact globalMarkov hG M hd.symm w
    simp only [chain M B {t} v, he, const_cond M.joint hb htB]
    rw [← tot M A B ha hb z, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint A (insert v B) w = cond M.joint A B w :=
      globalMarkov hG M hd w
    simp only [he, const_cond M.joint ha hb, ← mul_sum, ← sum_mul]
    rw [sum_cond_added _ _ _ hb htB]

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
    DSep G (R 3) {v} (R 2 \ {v}) ∨ DSep G {y} {v} (R 2 \ {v}) := by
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
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h1,h2,h3,h4]

private theorem dropB_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
    DSep G (R 2) {v} (R 3 \ {v}) ∨ DSep G {t} {v} (R 3 \ {v}) := by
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
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h2,h3,h4]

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
  (∀ v ∈ A, ¬ DSep G B {v} (A \ {v}) ∧ ¬ DSep G {y} {v} (A \ {v})) ∧
  (∀ v ∈ B, ¬ DSep G A {v} (B \ {v}) ∧ ¬ DSep G {t} {v} (B \ {v}))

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

private theorem reduce_necessary (hG : Acyclic G)
    (base : ∀ R : Fin 4 → Finset (Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y →
      Reduced G t y (R 2) (R 3) → H n G R)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    H n G R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply GraphCond.Pruned.step R i v hin hd
      refine ih _ ((size_remove i v hin).trans_eq hm) (removed hr i v) ?_ rfl
      intro card M x
      rw [← removal_preserves hG hr i v hin hd, hv card M x]
    · refine base R hr hv ⟨?_,?_⟩
      · intro v h
        exact not_or.mp (fun hh => rem ⟨0,v,h,(dropA_iff G hr v).mpr hh⟩)
      · intro v h
        exact not_or.mp (fun hh => rem ⟨1,v,h,(dropB_iff G hr v).mpr hh⟩)

end Main

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
theorem splitSum {A B : Finset ι} (hd : Disjoint A B)
    (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off (A ∪ B) x, f z = ∑ z ∈ off A x, ∑ w ∈ off B z, f w := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert c B hc ih =>
    obtain ⟨ha,hb⟩ := disjoint_insert_right.mp hd
    rw [union_insert,sum_off_insert (by simp [hc,ha])]
    simp only [ih hb, sum_off_insert hc]

theorem sumMargSet (P : (∀ i, V i) → ℝ) {A B : Finset ι} (h : Disjoint B A) (z : ∀ i, V i) :
    (∑ w ∈ off B z, marg P (B ∪ A) w) = marg P A z := by
  induction B using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert c B hc ih =>
    obtain ⟨ha,hb⟩ := disjoint_insert_left.mp h
    rw [insert_union,sum_off_insert hc]
    simp only [sum_marg_insert P (show c ∉ B ∪ A by simp [ha,hc])]
    exact ih hb

end

section Graph
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

variable {R : Fin 4 → Finset (Fin n)}
private theorem offAgree {S : Finset (Fin n)} {x w : ∀ i, Fin (card i)} (hw : w ∈ off S x) : ∀ i ∉ S, w i = x i := by
  simpa [off] using hw

-- Marginalize a whole block once either conditional can ignore the
-- variable on the other side of that block.
private theorem collapse (hG : Acyclic G) (M : Model G fun i => Fin (card i))
    {U V X : Finset (Fin n)} (du : Disjoint V U) (dx : Disjoint V X)
    (h : DSep G U X V) (z : ∀ i, Fin (card i)) :
    (∑ w ∈ off V z, cond M.joint U V w * cond M.joint V X w) =
      cond M.joint U X z := by
  have eq (w) (hw : w ∈ off V z) :
      cond M.joint U V w * cond M.joint V X w =
        marg M.joint (V ∪ (U ∪ X)) w / marg M.joint X z := by
    rw [← globalMarkov hG M h w, union_comm X V, cond, cond,
      div_mul_div_cancel₀ (positive_margin M _ _).ne', ← union_assoc, union_comm U,
      union_assoc]
    rw [marg_congr M.joint X (z := w) (z' := z)
      (fun i hi => (offAgree hw) i (disjoint_right.mp dx hi))]
  rw [sum_congr rfl eq, ← sum_div, sumMargSet _ (disjoint_union_right.mpr ⟨du,dx⟩)]
  rfl

private theorem viaA (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (h : DSep G (R 2) {t} (R 3)) :
    H n G R := by
  obtain ⟨_,_,tb,_,yb,ab⟩ := apart hr
  let S : Fin 3 → Finset (Fin n) := regroup ![[0], [1], [2]] R
  have he (i : Fin 3) : S i = R i.castSucc := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> simp [S,regroup,roleUnion]
  have hs : Binding S t y := by
    refine ⟨(he 0).trans hr.treatment,(he 1).trans hr.outcome,fun i j hij => ?_⟩
    rw [he,he]
    exact hr.disjoint _ _ (fun e => hij (Fin.castSucc_injective _ e))
  apply GraphCond.Pruned.base
  right
  refine ⟨?_,Short.necessary n G hG S t y hs ?_⟩
  · simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment] using h
  intro card M x
  rw [← hv card M x,Short.eval_score hs,eval_score hr,he 2]
  change Short.score M.joint t y (R 2) x = _
  rw [Short.score,score,splitSum ab]
  refine sum_congr rfl fun z _ => ?_
  have cy (w) (hw : w ∈ off (R 3) z) :
      cond M.joint {y} (R 2) w = cond M.joint {y} (R 2) z := by
    apply cond_congr
    intro i hi
    apply (offAgree hw)
    rcases mem_union.mp hi with h|h
    · rwa [mem_singleton.mp h]
    · exact disjoint_left.mp ab h
  rw [← collapse hG M ab.symm (by simpa using tb) h, sum_mul]
  exact sum_congr rfl fun w hw => by rw [cy w hw,mul_assoc]

private theorem sumTotal (M : Model G fun i => Fin (card i)) {S Z : Finset (Fin n)}
    (h : Disjoint S Z) (z : ∀ i, Fin (card i)) :
    ∑ w ∈ off S z, cond M.joint S Z w = 1 := by
  have e (w) (hw : w ∈ off S z) : marg M.joint Z w = marg M.joint Z z :=
    marg_congr _ _ fun i hi => offAgree hw i (disjoint_right.mp h hi)
  unfold cond
  rw [sum_congr rfl (fun w hw => congrArg (marg M.joint (S ∪ Z) w / ·) (e w hw)),
    ← sum_div, sumMargSet _ h, div_self (positive_margin M _ _).ne']

private theorem tiny (M : Model G fun i => Fin (card i)) {S : Finset (Fin n)}
    (hc : ∀ i ∈ S, card i = 1) (z : ∀ i, Fin (card i)) :
    off S z = {z} ∧ (∀ D, cond M.joint S D z = 1) ∧
    ∀ D, cond M.joint D S z = cond M.joint D ∅ z := by
  have eq (i) (hi : i ∈ S) (v w : Fin (card i)) : v = w :=
    (show Subsingleton (Fin (card i)) by rw [hc i hi]; infer_instance).elim _ _
  have he (D) : marg M.joint (S ∪ D) z = marg M.joint D z := by
    unfold marg
    apply sum_congr _ (fun _ _ => rfl)
    ext w
    simp only [mem_filter,mem_univ,true_and,mem_union,or_imp,forall_and]
    exact and_iff_right fun i hi => eq i hi _ _
  refine ⟨?_,fun D => ?_,fun D => ?_⟩
  · ext w
    simp only [mem_singleton]
    constructor
    · intro h
      exact funext fun i => if hi : i ∈ S then eq i hi _ _ else offAgree h _ hi
    · rintro rfl; simp [off]
  · rw [cond,he,div_self (positive_margin M _ _).ne']
  · have e := he ∅
    rw [union_empty] at e
    rw [cond,cond,union_comm D,he,union_empty,e]

private theorem tiny_score (hr : Binding R t y)
    (M : Model G fun i => Fin (card i)) (z : ∀ i, Fin (card i))
    (hc : (∀ i ∈ R 2, card i = 1) ∨ (∀ i ∈ R 3, card i = 1)) :
    (F.bindSets R).eval M.joint z = cond M.joint {y} ∅ z := by
  obtain ⟨_,_,tb,_,yb,ab⟩ := apart hr
  rw [eval_score hr,score,splitSum ab]
  rcases hc with h|h
  · rw [(tiny M h z).1,sum_singleton]
    have e (w) (hw : w ∈ off (R 3) z) :
        cond M.joint {y} (R 2) w = cond M.joint {y} ∅ z := by
      rw [(tiny M h w).2.2]
      apply cond_congr
      simpa using offAgree hw y yb
    rw [sum_congr rfl (fun w hw => by
      rw [(tiny M h w).2.1,one_mul,e w hw] : ∀ w ∈ off (R 3) z, _ = cond M.joint (R 3) {t} w * cond M.joint {y} ∅ z),
      ← sum_mul,sumTotal M (by simpa using tb),one_mul]
  · simp only [(fun w => (tiny M h w).1),sum_singleton,(fun w => (tiny M h w).2.1),
      one_mul,(fun w => (tiny M h w).2.2)]
    have e (w) (hw : w ∈ off (R 2) z) : cond M.joint (R 2) ∅ w * cond M.joint {y} (R 2) w =
        marg M.joint (R 2 ∪ {y}) w / marg M.joint ∅ z := by
      rw [mul_comm,cond,cond,union_empty,div_mul_div_cancel₀ (positive_margin M _ _).ne',
        union_comm,marg_empty,marg_empty]
    rw [sum_congr rfl e,← sum_div,sumMargSet _ (by simpa using (apart hr).2.2.2.1),cond,union_empty]

private theorem cuts (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    (S : Finset (Fin n)) → (S = R 2 ∨ S = R 3) → t ∉ ancestors (under G S) {y} := by
  classical
  intro S he hpath
  have hty := (apart hr).1
  let A := S
  have hta : t ∉ A := by rcases he with rfl|rfl <;> simp [A,(apart hr).2.1,(apart hr).2.2.1]
  have hya : y ∉ A := by rcases he with rfl|rfl <;> simp [A,(apart hr).2.2.2.1,(apart hr).2.2.2.2.1]
  let H := under G A
  have hsub : H.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hH : Acyclic H := by
    obtain ⟨rank, h⟩ := hG
    exact ⟨rank, fun i j hj => h i j (hsub i hj)⟩
  obtain ⟨W⟩ := copyWitness H t A hta
    (fun i j hi hj => (mem_sdiff.mp hj).2 hi)
  let card := W.card
  let M := W.model
  let x := W.x
  have hm (b : Fin 2) : (1 / 2 : ℝ) < M.doJoint {t} (x b) (x b) :=
    (by norm_num : (1 / 2 : ℝ) < 15 / 16).trans (W.rootMass b)
  let z := Function.update (x 0) y (x 1 y)
  have hzy : z y = x 1 y := Function.update_self y (x 1 y) (x 0)
  have hzt : z t = x 0 t := Function.update_of_ne hty (x 1 y) (x 0)
  have hdiff : x 0 y ≠ x 1 y :=
    W.different y hya ((mem_ancestors_singleton_iff _ _ _).mp hpath)
  have hleft : (1 / 2 : ℝ) < M.effect t y (x 1) := by
    apply (hm 1).trans_le
    exact Finset.single_le_sum (f := M.doJoint {t} (x 1))
      (fun w _ => M.doJoint_nonneg _ _ w) (by simp)
  have hright : M.effect t y z < (1 / 2 : ℝ) := by
    unfold Model.effect
    rw [M.doJoint_congr {t} (x0' := x 0) (by simpa using hzt)]
    convert marginal_lt_of_outside (M.doJoint {t} (x 0)) (M.doJoint_nonneg _ _)
      (M.sum_doJoint hH _ _) {y} z (x 0) (by simpa [hzy] using hdiff) (hm 0) using 1
    norm_num
  have hvalid0 := ((hv card).anti hsub) M z
  have hvalid1 := ((hv card).anti hsub) M (x 1)
  have hc : (∀ i ∈ R 2, card i = 1) ∨ (∀ i ∈ R 3, card i = 1) := by
    rcases he with he|he
    · left; rw [← he]; exact W.oneCard
    · right; rw [← he]; exact W.oneCard
  rw [tiny_score hr M _ hc] at hvalid0 hvalid1
  have e : cond M.joint {y} ∅ z = cond M.joint {y} ∅ (x 1) :=
    cond_congr _ _ _ (by simpa using hzy)
  change _ = M.effect t y z at hvalid0
  change _ = M.effect t y (x 1) at hvalid1

  linarith

-- Three assignments witness the three numerators. If each can
-- fail at just one family, at least one of the four demands
-- (T, B, A, or the intervention outcome) can be met without failure.
private abbrev World (n : ℕ) := Fin n → Fin 4

private theorem rare_obstruction (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (good : Fin n → World n → Fin 4 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 0)
    (w₁ w₂ w₃ z : World n)
    (ht : z t = w₁ t) (hy : z y = w₃ y)
    (zB : ∀ i ∈ R 3, z i = w₁ i) (hB : ∀ i ∈ R 3, w₂ i = z i)
    (zA : ∀ i ∈ R 2, z i = w₂ i) (hA : ∀ i ∈ R 2, w₃ i = z i)
    (p q r : Fin n)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (h₂ : ∀ i, i ≠ q → good i w₂ (w₂ i))
    (h₃ : ∀ i, i ≠ r → good i w₃ (w₃ i))
    (c₁ : ∀ x, x t = z t → (∀ i, good i x (x i)) → False)
    (c₂ : ∀ x, (∀ i ∈ R 3, x i = z i) → (∀ i, good i x (x i)) → False)
    (cA : ∀ x, (∀ i ∈ R 2, x i = z i) → (∀ i, good i x (x i)) → False)
    (c₃ : ∀ x, x t = z t → x y = z y → (∀ i, i ≠ t → good i x (x i)) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (World n)
  let L : ℝ := (1/4 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let e := min 1 ((L*L*L) / (N*N*N*N) / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos (mul_pos hl hl) hl) (mul_pos (mul_pos (mul_pos hn hn) hn) hn)))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*N*N*N*e < L*L*L := by
    rw [mul_comm, ← lt_div_iff₀ (mul_pos (mul_pos (mul_pos hn hn) hn) hn)]
    exact (min_le_right _ _).trans_lt (half_lt_self (by
      exact div_pos (mul_pos (mul_pos hl hl) hl) (mul_pos (mul_pos (mul_pos hn hn) hn) hn)))
  let f (i : Fin n) (x : World n) (v : Fin 4) : ℝ := if good i x v then 1 else e
  have fp (i x v) : 0 < f i x v := by unfold f; split <;> first | exact zero_lt_one | exact ep
  have fle (i x v) : f i x v ≤ 1 := by unfold f; split <;> first | exact le_rfl | exact es
  let d (i : Fin n) (x : World n) := ∑ v, f i x v
  have dlo (i x) : 1 ≤ d i x := by
    have hh := single_le_sum (s := univ) (f := f i x) (fun v _ => (fp i x v).le) (mem_univ 0)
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
  have upper (x : World n) (S : Finset (Fin n)) (h : ¬ ∀ i ∈ S, good i x (x i)) :
      ∏ i ∈ S, M.cpt i x (x i) ≤ e := by
    obtain ⟨i, hin⟩ := not_forall.mp h
    obtain ⟨hiS,hbad⟩ := not_imp.mp hin
    rw [← mul_prod_erase _ _ hiS]
    apply le_trans (mul_le_of_le_one_right (M.pos i x _).le
      (prod_le_one₀ (fun j _ => (M.pos j x _).le) (fun j _ => hi j x)))
    change f i x _ / d i x ≤ e
    rw [show f i x (x i) = e from ite_eq_right hbad]
    exact div_le_self ep.le (dlo i x)
  have lower (x : World n) (k : Fin n) (h : ∀ i, i ≠ k → good i x (x i)) :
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
  have up (P : World n → ℝ) (S : Finset (Fin n)) (z : World n)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ e) : marg P S z ≤ N * e := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, e := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : World n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
      _ = _ := by simp [N]
  have zT (i) (h : i ∈ ({t} : Finset (Fin n))) : z i = w₁ i := by
    obtain rfl := mem_singleton.mp h
    exact ht
  have u₁ : marg M.joint {t} z ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => c₁ w
      (hw t (by simp)) (fun i => h i (mem_univ _))
  have u₂ : marg M.joint (R 3) z ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => c₂ w hw (fun i => h i (mem_univ _))
  have uA : marg M.joint (R 2) z ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => cA w hw (fun i => h i (mem_univ _))
  have u₃ : M.effect t y z ≤ N * e := by
    apply up
    intro w hw
    unfold Model.doJoint
    split
    next hh =>
      exact upper w _ fun h => c₃ w (hh t (by simp))
        (hw y (by simp)) (fun i hi => h i (by simp [hi]))
    next => exact ep.le
  have lm (S : Finset (Fin n)) (w : World n) (h : ∀ i ∈ S, w i = z i) :
      M.joint w ≤ marg M.joint S z := by
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => (joint_pos M w).le) (mem_agree.mpr h)
  have l₁ : e * L ≤ marg M.joint (R 3 ∪ {t}) z := by
    apply (lower w₁ p h₁).trans
    apply lm
    intro i hi
    exact (mem_union.mp hi).elim (fun h => (zB i h).symm) (fun h => (zT i h).symm)
  have l₂ : e * L ≤ marg M.joint (R 2 ∪ R 3) z := by
    apply (lower w₂ q h₂).trans
    apply lm
    intro i hi
    exact (mem_union.mp hi).elim (fun h => (zA i h).symm) (hB i)
  have l₃ : e * L ≤ marg M.joint ({y} ∪ R 2) z := by
    apply (lower w₃ r h₃).trans
    apply lm
    intro i hi
    rcases mem_union.mp hi with h | h
    · obtain rfl := mem_singleton.mp h
      exact hy.symm
    · exact hA i h
  have hval := hv (fun _ => 4) M z
  rw [eval_score hr,score] at hval
  have one : cond M.joint (R 2) (R 3) z *
      (cond M.joint (R 3) {t} z * cond M.joint {y} (R 2) z) ≤ N * e := by
    apply le_trans _ u₃
    rw [← hval]
    have nn (S H : Finset (Fin n)) (w : World n) : 0 ≤ cond M.joint S H w :=
      (div_pos (positive_margin _ _ _) (positive_margin _ _ _)).le
    exact single_le_sum (fun w _ => mul_nonneg (nn _ _ w)
      (mul_nonneg (nn _ _ w) (nn _ _ w))) (by simp [off])
  rw [cond,cond,cond,div_mul_div_comm,div_mul_div_comm,
    div_le_iff₀ (mul_pos (positive_margin M _ _)
      (mul_pos (positive_margin M _ _) (positive_margin M _ _)))] at one
  have lo := mul_le_mul l₂ (mul_le_mul l₁ l₃ (mul_pos ep hl).le (positive_margin M _ _).le)
    (mul_pos (mul_pos ep hl) (mul_pos ep hl)).le (positive_margin M _ _).le
  have up' := mul_le_mul_of_nonneg_left (mul_le_mul u₂
    (mul_le_mul u₁ uA (positive_margin M _ _).le (mul_pos hn ep).le)
    (mul_pos (positive_margin M _ _) (positive_margin M _ _)).le (mul_pos hn ep).le)
      (mul_pos hn ep).le
  have bad := lo.trans (one.trans up')
  have hh := mul_lt_mul_of_pos_right small (mul_pos (mul_pos ep ep) ep)
  linarith only [hh,bad]

-- Each ancestral family must use one of the three assignments.
-- At a member of B the first two labels may be exchanged, and at
-- a member of A the last two labels may be exchanged.
private structure Paint (G : Graph (Fin n)) (A B Z D : Finset (Fin n))
    (p q r : Fin n) (L U : Fin n → Prop) : Prop where
  dis : ∀ i, L i → ¬ U i
  left : p ∈ ancestors (bar G D) Z → p ∉ D → ¬ L p
  mid : q ∈ ancestors (bar G D) Z → L q ∨ U q
  right : r ∈ ancestors (bar G D) Z → ¬ U r
  lstep : ∀ i ∈ ancestors (bar G D) Z, ∀ j ∈ bar G D i, j ∉ B → (L i ↔ L j)
  ustep : ∀ i ∈ ancestors (bar G D) Z, ∀ j ∈ bar G D i, j ∉ A → (U i ↔ U j)

variable {Z E : Finset (Fin n)} {p q r : Fin n} {L U : Fin n → Prop}

private theorem alternatives (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (p q r : Fin n) :
    (∃ L U, Paint G (R 2) (R 3) {t} ∅ p q r L U ∧ L t ∧ ¬ U t) ∨
    (∃ L U, Paint G (R 2) (R 3) (R 3) ∅ p q r L U ∧ ∀ i ∈ R 3, ¬ U i) ∨
    (∃ L U, Paint G (R 2) (R 3) (R 2) ∅ p q r L U ∧ ∀ i ∈ R 2, ¬ L i) ∨
    (∃ L U, Paint G (R 2) (R 3) {y} {t} p q r L U ∧ U y ∧ ¬ L y) := by
  classical
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let a : World n := fun i => if i ∈ R 3 then 2 else 1
  let b : World n := fun _ => 2
  let c : World n := fun i => if i ∈ R 2 then 2 else 3
  let z : World n := fun i => if i = t then 1 else if i = y then 3 else 2
  let fits (w : World n) (i : Fin n) (x : World n) (v : Fin 4) :=
    v = w i ∧ ∀ j ∈ G i, x j = w j
  let good (i : Fin n) (x : World n) (v : Fin 4) :=
    v = 0 ∨ (i ≠ p ∧ fits a i x v) ∨ (i ≠ q ∧ fits b i x v) ∨ (i ≠ r ∧ fits c i x v)
  have mk (Z E : Finset (Fin n)) (x : World n)
      (fix : ∀ i ∈ E, x i = 1 ∧ i ∉ R 3)
      (obs : ∀ i ∈ Z, x i ≠ 0) (h : ∀ i ∉ E, good i x (x i)) :
      ∃ L U, Paint G (R 2) (R 3) Z E p q r L U ∧
        (∀ i ∈ Z, i ∉ R 3 → (L i ↔ x i = 1)) ∧
        (∀ i ∈ Z, i ∉ R 2 → (U i ↔ x i = 3)) := by
    let K := bar G E
    let S := ancestors K Z
    have he {i j} (hj : j ∈ K i) : i ∉ E ∧ j ∈ G i := by
      by_cases e : i ∈ E
      · simp [K,bar,e] at hj
      · exact ⟨e,by simpa [K,bar,e] using hj⟩
    have nz : ∀ i ∈ S, x i ≠ 0 := by
      refine back_prop K Z _ obs ?_
      intro i hi j hj
      obtain ⟨ie,hj⟩ := he hj
      rcases (h i ie).resolve_left hi with h1|h2|h3
      · rw [h1.2.2 _ hj]; simp [a]; split <;> decide
      · rw [h2.2.2 _ hj]; decide
      · rw [h3.2.2 _ hj]; simp [c]; split <;> decide
    let OK (i : Fin n) (d : Fin 4) :=
      (i = p → i ∉ E → d ≠ 1) ∧ (i = q → d = 1 ∨ d = 3) ∧ (i = r → d ≠ 3) ∧
      ∀ j ∈ insert i (K i), (j ∉ R 3 → (d = 1 ↔ x j = 1)) ∧
                            (j ∉ R 2 → (d = 3 ↔ x j = 3))
    have ex (i) : ∃ d, i ∈ S → OK i d := by
      by_cases hi : i ∈ S
      case neg => exact ⟨0,fun h => (hi h).elim⟩
      by_cases ei : i ∈ E
      · refine ⟨1,fun _ => ⟨fun _ h => (h ei).elim,fun _ => Or.inl rfl,fun _ => by decide,?_⟩⟩
        intro j hj
        obtain rfl := (mem_insert.mp hj).resolve_right (fun h => (he h).1 ei)
        simp [(fix _ ei).1]
      have all (w : World n) (hw : fits w i x (x i)) (j) (hj : j ∈ insert i (K i)) :
          x j = w j := (mem_insert.mp hj).elim (by rintro rfl; exact hw.1)
            (fun e => hw.2 _ (he e).2)
      rcases (h _ ei).resolve_left (nz _ hi) with h1|h2|h3
      · refine ⟨1,fun _ => ⟨fun e => (h1.1 e).elim,fun _ => Or.inl rfl,fun _ => by decide,?_⟩⟩
        intro j hj
        rw [all _ h1.2 j hj]
        constructor
        · intro e; simp [a,e]
        · intro; unfold a; split <;> decide
      · refine ⟨2,fun _ => ⟨fun _ _ => by decide,fun e => (h2.1 e).elim,fun _ => by decide,?_⟩⟩
        intro j hj
        rw [all _ h2.2 j hj]
        simp [b]
      · refine ⟨3,fun _ => ⟨fun _ _ => by decide,fun _ => Or.inr rfl,fun e => (h3.1 e).elim,?_⟩⟩
        intro j hj
        rw [all _ h3.2 j hj]
        constructor
        · intro; unfold c; split <;> decide
        · intro e; simp [c,e]
    choose d hd using ex
    have base (i) (hi : i ∈ S) := (hd i hi).2.2.2 i (mem_insert_self _ _)
    refine ⟨fun i => d i = 1,fun i => d i = 3,⟨fun _ e => by rw [e]; decide,fun h => (hd _ h).1 rfl,
      fun h => (hd _ h).2.1 rfl,fun h => (hd _ h).2.2.1 rfl,?_,?_⟩,
      fun i h => (base _ (seed_mem_ancestors _ _ h)).1,
      fun i h => (base _ (seed_mem_ancestors _ _ h)).2⟩
    · intro i hi j hj e
      exact ((hd _ hi).2.2.2 _ (mem_insert_of_mem hj) |>.1 e).trans
        ((base j (ancestors_parent_closed K Z hi hj)).1 e).symm
    · intro i hi j hj e
      exact ((hd _ hi).2.2.2 _ (mem_insert_of_mem hj) |>.2 e).trans
        ((base j (ancestors_parent_closed K Z hi hj)).2 e).symm
  have zt : z t = 1 := by simp [z]
  have zy : z y = 3 := by simp [z,ty.symm]
  have zB (i) (hi : i ∈ R 3) : z i = 2 := by
    simp [z,ne_of_mem_of_not_mem hi tb,ne_of_mem_of_not_mem hi yb]
  have zA (i) (hi : i ∈ R 2) : z i = 2 := by
    simp [z,ne_of_mem_of_not_mem hi ta,ne_of_mem_of_not_mem hi ya]
  by_contra no
  refine rare_obstruction hr hv good ?_ (fun _ _ => Or.inl rfl) a b c z
    (by simp [a,zt,tb]) (by simp [c,zy,ya])
    (fun i hi => by simp [zB i hi,a,hi]) (fun i hi => (zB i hi).symm)
    zA (fun i hi => by simp [zA i hi,c,hi]) p q r
    (fun i h => Or.inr (Or.inl ⟨h,rfl,fun _ _ => rfl⟩))
    (fun i h => Or.inr (Or.inr (Or.inl ⟨h,rfl,fun _ _ => rfl⟩)))
    (fun i h => Or.inr (Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩))) ?_ ?_ ?_ ?_
  · intro i x x' h
    funext v
    have e (w) : fits w i x v = fits w i x' v := by
      unfold fits
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h j hj])
    simp only [good,e]
  · intro x ht hx
    obtain ⟨L,U,h,hL,hU⟩ := mk {t} ∅ x (by simp) (by simp [ht,zt]) (fun i _ => hx i)
    exact no (.inl ⟨L,U,h,(hL _ (mem_singleton_self _) tb).mpr (ht.trans zt),by rw [hU _ (mem_singleton_self _) ta,ht,zt]; decide⟩)
  · intro x hb hx
    have e (i) (hi : i ∈ R 3) := (hb _ hi).trans (zB _ hi)
    obtain ⟨L,U,h,_,hU⟩ := mk (R 3) ∅ x (by simp)
      (fun i hi => by rw [e _ hi]; decide) (fun i _ => hx i)
    exact no (.inr (.inl ⟨L,U,h,fun i hi hu => by
      have E := (hU _ hi (disjoint_right.mp ab hi)).mp hu
      rw [e _ hi] at E; contradiction⟩))
  · intro x ha hx
    have e (i) (hi : i ∈ R 2) := (ha _ hi).trans (zA _ hi)
    obtain ⟨L,U,h,hL,_⟩ := mk (R 2) ∅ x (by simp)
      (fun i hi => by rw [e _ hi]; decide) (fun i _ => hx i)
    exact no (.inr (.inr (.inl ⟨L,U,h,fun i hi hl => by
      have E := (hL _ hi (disjoint_left.mp ab hi)).mp hl
      rw [e _ hi] at E; contradiction⟩)))
  · intro x ht hy hx
    obtain ⟨L,U,h,hL,hU⟩ := mk {y} {t} x (by simp [ht,zt,tb]) (by simp [hy,zy])
      (by simpa using hx)
    apply no
    right; right; right
    refine ⟨L,U,h,(hU _ (mem_singleton_self _) ya).mpr (hy.trans zy),?_⟩
    rw [hL _ (mem_singleton_self _) yb,hy,zy]; decide

private theorem incl {K : Graph (Fin n)} (sub : K.Sub G) :
    ancestors K Z ⊆ ancestors G Z := by
  intro i hi
  obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨k,hk,reach_mono sub p⟩

private theorem barred {u : Fin n} (ht : t ∉ ancestors G Z) (h : u ∈ ancestors G Z) :
    u ∈ ancestors (bar G {t}) Z := by
  have a : ∀ i ∈ ancestors G Z, i ∈ ancestors G Z ∧ i ∈ ancestors (bar G {t}) Z := by
    apply back_prop
    · exact fun i hi => ⟨seed_mem_ancestors G _ hi,seed_mem_ancestors _ _ hi⟩
    intro i hi j hj
    have e : i ≠ t := ne_of_mem_of_not_mem hi.1 ht
    exact ⟨ancestors_parent_closed _ _ hi.1 hj,ancestors_parent_closed _ _ hi.2
      (by simpa [bar,e] using hj)⟩
  exact (a u h).2

private def ConstantAlong (G : Graph (Fin n)) (Z S : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ i ∈ ancestors G Z, ∀ j ∈ G i, j ∉ S → (P i ↔ P j)

private theorem transmit {P : Fin n → Prop} {S : Finset (Fin n)}
    (h : ConstantAlong G Z S P) (b : ∀ i ∈ Z, P i) :
    ∀ i ∈ ancestors (under G S) Z, P i := by
  have aux : ∀ i ∈ ancestors (under G S) Z, i ∈ ancestors G Z ∧ P i := by
    apply back_prop
    · exact fun i hi => ⟨seed_mem_ancestors G _ hi, b i hi⟩
    intro i hi j hj
    obtain ⟨e,o⟩ := mem_sdiff.mp hj
    exact ⟨ancestors_parent_closed G _ hi.1 e,(h i hi.1 j e o).mp hi.2⟩
  exact fun i hi => (aux i hi).2

private theorem ConstantAlong.neg {S : Finset (Fin n)} {P : Fin n → Prop}
    (h : ConstantAlong G Z S P) : ConstantAlong G Z S (fun i => ¬ P i) :=
  fun i hi j hj e => not_congr (h i hi j hj e)

private theorem ConstantAlong.closed {P : Fin n → Prop}
    (h : ConstantAlong G Z Z P) : ClosedOn G Z P := by
  intro c hc i hi ia j hj ja
  have e (u) (hu : u ∈ insert c (G c)) (ua : u ∉ Z) : P c ↔ P u := by
    rcases mem_insert.mp hu with rfl|he
    · rfl
    exact h _ hc _ he ua
  exact (e i hi ia).symm.trans (e j hj ja)

private def Contact (G : Graph (Fin n)) (Z : Finset (Fin n)) (v q : Fin n) :=
  q ∈ ancestors G Z ∧ ∃ p ∈ ancestors (under G Z) {v}, p ∈ ancestors G Z ∧
    ∀ P, P p → ConstantAlong G Z Z P → P q

private theorem Contact.self {v : Fin n} (hq : q ∈ ancestors G Z)
    (h : q ∈ ancestors (under G Z) {v}) : Contact G Z v q :=
  ⟨hq,q,h,hq,fun _ a _ => a⟩

private theorem paintL (h : Paint G A B Z ∅ p q r L U) :
    ConstantAlong G Z B L := by simpa only [ConstantAlong,bar_empty] using h.lstep

private theorem paintU (h : Paint G A B Z ∅ p q r L U) :
    ConstantAlong G Z A U := by simpa only [ConstantAlong,bar_empty] using h.ustep

private theorem paintMid (h : Paint G A B Z ∅ p q r L U) (hq : q ∈ ancestors G Z) :
    L q ∨ U q := h.mid (by simpa using hq)

private theorem paintLeft (h : Paint G A B Z ∅ p q r L U) (hp : p ∈ ancestors G Z) :
    ¬ L p := h.left (by simpa using hp) (notMem_empty _)

private theorem paintRight (h : Paint G A B Z ∅ p q r L U) (hr : r ∈ ancestors G Z) :
    ¬ U r := h.right (by simpa using hr)

private theorem leftContact (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (lb : Contact G (R 3) t q) (qa : q ∈ ancestors (under G (R 3)) (R 2))
    (qy : q ∈ ancestors (under G (R 3)) {y}) : False := by
  obtain ⟨qB,p,pt,pB,link⟩ := lb
  rcases alternatives hr hv p q q with ⟨L,U,h,hL,hu⟩|⟨L,U,h,_⟩|⟨L,U,h,hL⟩|⟨L,U,h,_,hy⟩
  · exact paintLeft h (incl (sub_under _ _) pt) (transmit (paintL h) (by simpa using hL) p pt)
  · exact (paintMid h qB).elim (link _ (paintLeft h pB) (paintL h).neg) (paintRight h qB)
  · have a := incl (sub_under _ _) qa
    exact (paintMid h a).elim (transmit (paintL h).neg hL q qa) (paintRight h a)
  · have e : under (bar G {t}) (R 3) = bar (under G (R 3)) {t} := by
      funext i; by_cases hi : i = t <;> simp [bar,under,hi]
    have a : q ∈ ancestors (under (bar G {t}) (R 3)) {y} := by
      rw [e]; exact barred (cuts hG hr hv _ (.inr rfl)) qy
    have b := incl (sub_under _ _) a
    have d : ConstantAlong (bar G {t}) {y} (R 3) L := h.lstep
    exact (h.mid b).elim (transmit d.neg (by simpa using hy) q a) (h.right b)

private theorem rightContact (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ua : Contact G (R 2) y q) (qb : q ∈ ancestors (under G (R 2)) (R 3))
    (qt : q ∈ ancestors (under G (R 2)) {t}) (hG : Acyclic G) : False := by
  obtain ⟨qA,r,ry,rA,join⟩ := ua
  rcases alternatives hr hv q q r with ⟨L,U,h,hL,hu⟩|⟨L,U,h,hU⟩|⟨L,U,h,_⟩|⟨L,U,h,hU,_⟩
  · have a := incl (sub_under _ _) qt
    exact (paintMid h a).elim (paintLeft h a) (transmit (paintU h).neg (by simpa using hu) q qt)
  · have a := incl (sub_under _ _) qb
    exact (paintMid h a).elim (paintLeft h a) (transmit (paintU h).neg hU q qb)
  · exact (paintMid h qA).elim (paintLeft h qA) (join _ (paintRight h rA) (paintU h).neg)
  · have e : under (bar G {t}) (R 2) = bar (under G (R 2)) {t} := by
      funext i; by_cases hi : i = t <;> simp [bar,under,hi]
    have a : r ∈ ancestors (under (bar G {t}) (R 2)) {y} := by
      rw [e]; exact barred (cuts hG hr hv _ (.inl rfl)) ry
    exact h.right (incl (sub_under _ _) a)
      (transmit (G := bar G {t}) (Z := {y}) (S := R 2) h.ustep (by simpa using hU) _ a)

private def Feeds (G : Graph (Fin n)) (S : Finset (Fin n)) (t q : Fin n) :=
  ∃ i ∈ ancestors (under G S) {t}, q ∈ G i

private theorem rightEnd (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ua : Contact G (R 2) y q) (qb : q ∈ R 3)
    (qt : Feeds G (R 3) t q) : False := by
  obtain ⟨qA,r,ry,rA,join⟩ := ua
  rcases alternatives hr hv q q r with ⟨L,U,h,hL,_⟩|⟨L,U,h,hU⟩|⟨L,U,h,_⟩|⟨L,U,h,hU,_⟩
  · obtain ⟨i,hi,qi⟩ := qt
    have a := incl (sub_under _ _) hi
    have e := transmit (paintL h) (by simpa using hL) i hi
    exact (paintMid h (ancestors_parent_closed _ _ a qi)).elim
      (paintLeft h (ancestors_parent_closed _ _ a qi))
      (fun f => h.dis i e ((paintU h i a q qi (disjoint_right.mp (apart hr).2.2.2.2.2 qb)).mpr f))
  · have a := seed_mem_ancestors G _ qb
    exact (paintMid h a).elim (paintLeft h a) (hU q qb)
  · exact (paintMid h qA).elim (paintLeft h qA) (join _ (paintRight h rA) (paintU h).neg)
  · have e : under (bar G {t}) (R 2) = bar (under G (R 2)) {t} := by
      funext i; by_cases hi : i = t <;> simp [bar,under,hi]
    have a : r ∈ ancestors (under (bar G {t}) (R 2)) {y} := by
      rw [e]; exact barred (cuts hG hr hv _ (.inl rfl)) ry
    exact h.right (incl (sub_under _ _) a)
      (transmit (G := bar G {t}) (Z := {y}) (S := R 2) h.ustep (by simpa using hU) _ a)

private theorem leftEnd (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (lb : Contact G (R 3) t q) (qa : q ∈ R 2)
    (qy : Feeds G (R 2) y q) : False := by
  obtain ⟨qB,p,pt,pB,link⟩ := lb
  rcases alternatives hr hv p q q with ⟨L,U,h,hL,_⟩|⟨L,U,h,_⟩|⟨L,U,h,hL⟩|⟨L,U,h,hy,_⟩
  · exact paintLeft h (incl (sub_under _ _) pt) (transmit (paintL h) (by simpa using hL) p pt)
  · exact (paintMid h qB).elim (link _ (paintLeft h pB) (paintL h).neg) (paintRight h qB)
  · have a := seed_mem_ancestors G _ qa
    exact (paintMid h a).elim (hL _ qa) (paintRight h a)
  · obtain ⟨i,hi,qi⟩ := qy
    have e : under (bar G {t}) (R 2) = bar (under G (R 2)) {t} := by
      funext i; by_cases hi : i = t <;> simp [bar,under,hi]
    have a : i ∈ ancestors (under (bar G {t}) (R 2)) {y} := by
      rw [e]; exact barred (cuts hG hr hv _ (.inl rfl)) hi
    have b := incl (sub_under _ _) a
    have it := ne_of_mem_of_not_mem hi (cuts hG hr hv _ (.inl rfl))
    have d : q ∈ bar G {t} i := by simpa [bar,it] using qi
    have u := transmit (G := bar G {t}) (Z := {y}) (S := R 2) h.ustep (by simpa using hy) _ a
    have m := ancestors_parent_closed _ _ b d
    exact h.dis i ((h.lstep i b q d (disjoint_left.mp (apart hr).2.2.2.2.2 qa)).mpr
      ((h.mid m).resolve_right (h.right m))) u

private theorem noCommon (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (qt : q ∈ ancestors G {t}) (qa : q ∈ ancestors G (R 2)) (qb : q ∈ ancestors G (R 3))
    (qy : q ∈ ancestors (bar G {t}) {y}) (ne : q ≠ t) : False := by
  have aux {Z : Finset (Fin n)} {L U} (h : Paint G (R 2) (R 3) Z ∅ q q q L U)
      (a : q ∈ ancestors G Z) := (paintMid h a).elim (paintLeft h a) (paintRight h a)
  rcases alternatives hr hv q q q with ⟨L,U,h,_⟩|⟨L,U,h,_⟩|⟨L,U,h,_⟩|⟨L,U,h,_⟩
  · exact aux h qt
  · exact aux h qb
  · exact aux h qa
  · exact (h.mid qy).elim (h.left qy (by simp [ne])) (h.right qy)

variable {S V : Finset (Fin n)} {i j c v w : Fin n}

private theorem along {i j : Fin n} (p : Reach G i j) (h : j ∈ ancestors G S) :
    i ∈ ancestors G S :=
  Relation.ReflTransGen.head_induction_on p h (fun e _ ih => ancestors_parent_closed _ _ ih e)

private theorem toSet (p : Reach G i j) (h : j ∈ S) : i ∈ ancestors G S :=
  along p (seed_mem_ancestors _ _ h)

private theorem constContact (G : Graph (Fin n)) (S : Finset (Fin n)) (v : Fin n) :
    ConstantAlong G S S (Contact G S v) := by
  intro c hc j hj js
  have ha := ancestors_parent_closed _ _ hc hj
  constructor
  · rintro ⟨_,p,hp,ps,link⟩
    exact ⟨ha,p,hp,ps,fun P h k => (k c hc j hj js).mp (link P h k)⟩
  · rintro ⟨_,p,hp,ps,link⟩
    exact ⟨hc,p,hp,ps,fun P h k => (k c hc j hj js).mpr (link P h k)⟩

private theorem outside (d : Disjoint S V) (h : i ∈ ancestors (under G S) V) : i ∉ S := by
  refine back_prop (under G S) V (fun j => j ∉ S) (fun _ e => disjoint_right.mp d e)
    (fun _ _ _ e => (mem_sdiff.mp e).2) i h

private theorem contactOfMem (hs : i ∈ ancestors G S)
    (h : i ∈ ancestors (under G S) V) : ∃ v ∈ V, Contact G S v i := by
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  exact ⟨v,hv,Contact.self hs (toSet p (mem_singleton_self _))⟩

-- A remaining variable must touch the indicated component, either
-- through a parent, or through its own family.
private theorem touches (d : Disjoint S V) (hs : i ∈ S)
    (h : ¬ DSep G V {i} (S \ {i})) :
    ∃ v ∈ V, Feeds G S v i ∨ ∃ c, Contact G S v c ∧ i ∈ insert c (G c) := by
  classical
  by_contra hn
  let P (j : Fin n) := j ∉ S ∧ (j ∈ ancestors (under G S) V ∨ ∃ v ∈ V, Contact G S v j)
  apply h
  refine sep_coloring P (fun j hj => ⟨disjoint_right.mp d hj,
    Or.inl (seed_mem_ancestors _ _ hj)⟩) ?_ ?_
  · intro j hj e
    exact e.1 (by rwa [mem_singleton.mp hj])
  rw [union_assoc,singleton_union,← erase_eq,insert_erase hs,erase_eq]
  intro c hc j hj js k hk ks
  by_cases a : c ∈ ancestors G S
  · have iffC (u) (hu : u ∈ insert c (G c)) (us : u ∉ S \ {i}) :
        P u ↔ ∃ v ∈ V, Contact G S v c := by
      have m (nu : u ∉ S) (v : Fin n) : Contact G S v c ↔ Contact G S v u := by
        rcases mem_insert.mp hu with rfl|he
        · rfl
        exact constContact G S v c a u he nu
      constructor
      · rintro ⟨nu,e⟩
        have hcu : u ∈ ancestors G S := by
          rcases mem_insert.mp hu with rfl|he
          · exact a
          exact ancestors_parent_closed _ _ a he
        obtain ⟨v,hv,ct⟩ := e.elim (contactOfMem hcu) id
        exact ⟨v,hv,(m nu v).mpr ct⟩
      · rintro ⟨v,hv,ct⟩
        have nu : u ∉ S := by
          intro hh
          have e := mem_singleton.mp (by_contra fun h => us (mem_sdiff.mpr ⟨hh,h⟩) : u ∈ ({i} : Finset _))
          exact hn ⟨v,hv,.inr ⟨c,ct,e ▸ hu⟩⟩
        exact ⟨nu,.inr ⟨v,hv,(m nu v).mp ct⟩⟩
    exact (iffC _ hj js).trans (iffC _ hk ks).symm
  · obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    have vv := (mem_union.mp hv).resolve_right (fun e => a (toSet p e))
    have f := (reach_cut_last (Z := S) p).resolve_right a
    have ok (u) (hu : u ∈ insert c (G c)) (us : u ∉ S \ {i}) : P u := by
      rcases mem_insert.mp hu with rfl|he
      · exact ⟨fun e => a (seed_mem_ancestors _ _ e),.inl (toSet f vv)⟩
      have ne : u ≠ i := by
        rintro rfl
        exact hn ⟨v,vv,.inl ⟨c,toSet f (mem_singleton_self _),he⟩⟩
      have ns : u ∉ S := fun e => us (mem_sdiff.mpr ⟨e,by simp [ne]⟩)
      exact ⟨ns,.inl (toSet (f.head (mem_sdiff.mpr ⟨he,ns⟩)) vv)⟩
    exact iff_of_true (ok _ hj js) (ok _ hk ks)

private theorem touchesOne (hs : i ∈ S) (hv : v ∉ S)
    (h : ¬ DSep G {v} {i} (S \ {i})) :
    Feeds G S v i ∨ ∃ c, Contact G S v c ∧ i ∈ insert c (G c) := by
  simpa using touches (by simpa using hv) hs h

private theorem Contact.relay (h : Contact G S v i) (g : Contact G S w i) :
    ∃ q, Contact G S v q ∧ q ∈ ancestors (under G S) {w} := by
  obtain ⟨_,q,hq,qa,r⟩ := g
  refine ⟨q,?_,hq⟩
  by_contra hn
  exact r _ hn (constContact G S v).neg h

private def Crossing (G : Graph (Fin n)) (S V : Finset (Fin n)) (v : Fin n) :=
  ∃ q, Contact G S v q ∧ q ∈ ancestors (under G S) V

private def Essential (G : Graph (Fin n)) (S V : Finset (Fin n)) (v : Fin n) :=
  ∀ i ∈ S, ¬ DSep G V {i} (S \ {i}) ∧ ¬ DSep G {v} {i} (S \ {i})

private theorem Below (hG : Acyclic G) (d : Disjoint S V) (vs : v ∉ S)
    (red : Essential G S V v) (no : ¬ Crossing G S V v) :
    ∀ i ∈ S, i ∈ ancestors G V ∨ Reach G i v := by
  classical
  intro i hi
  by_contra hn
  obtain ⟨r,rank⟩ := hG
  let K := S.filter fun j => ¬ (j ∈ ancestors G V ∨ Reach G j v)
  obtain ⟨j,hj,mx⟩ := K.exists_max_image r ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨js,noJ⟩ := mem_filter.mp hj
  have noC {u} (a : j ∈ insert u (G u)) (b : u ∈ ancestors G S) : j = u := by
    rcases mem_insert.mp a with e|e
    · exact e
    obtain ⟨z,hz,f⟩ := (mem_ancestors_iff_reaches _ _ _).mp b
    have p : Reach G j z := f.head e
    exact ((not_lt_of_ge (mx z (mem_filter.mpr ⟨hz,fun h =>
      noJ (h.imp (along p) (p.trans ·))⟩))) ((rank _ _ e).trans_le (reach_rank rank f))).elim
  have ff {u} (f : Feeds G S u j) : Reach G j u := by
    obtain ⟨k,hk,e⟩ := f
    exact ((mem_ancestors_singleton_iff _ _ _).mp (incl (sub_under _ _) hk)).head e
  rcases touchesOne js vs (red j js).2 with f|⟨c,l,a⟩
  · exact noJ (.inr (ff f))
  obtain rfl := noC a l.1
  obtain ⟨w,hw,f|⟨k,m,b⟩⟩ := touches d js (red _ js).1
  · exact noJ (.inl (toSet (ff f) hw))
  have e := noC b m.1
  subst k
  obtain ⟨q,cq,hq⟩ := l.relay m
  exact no ⟨q,cq,toSet ((mem_ancestors_singleton_iff _ _ _).mp hq) hw⟩

-- Either encounter V before S or reach the destination without
-- using V on the way.
private theorem avoid (ns : i ∉ ancestors (under G S) V)
    (h : i ∈ ancestors G S) : i ∈ ancestors (under G V) S := by
  revert ns
  refine back_prop G S (fun j => j ∉ ancestors (under G S) V →
    j ∈ ancestors (under G V) S) (fun _ m _ => seed_mem_ancestors _ _ m) ?_ i h
  intro c hc j hj e
  by_cases a : j ∈ S
  · exact seed_mem_ancestors _ _ a
  have d : c ∉ ancestors (under G S) V :=
    fun f => e (ancestors_parent_closed _ _ f (mem_sdiff.mpr ⟨hj,a⟩))
  exact ancestors_parent_closed _ _ (hc d) (mem_sdiff.mpr
    ⟨hj,fun f => e (seed_mem_ancestors _ _ f)⟩)

private theorem avoidMore (ns : i ∉ ancestors (under G S) V)
    (h : i ∈ ancestors (under G S) Z) : i ∈ ancestors (under G V) Z := by
  obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  have f := (reach_cut_last (Z := V) p).resolve_right ns
  exact toSet (reach_mono (G := under (under G S) V) (H := under G V)
    (fun _ _ e => mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp e).1).1,(mem_sdiff.mp e).2⟩) f) hk

-- The two instances of these hypotheses are the two endpoint
-- obstructions furnished by the three assignments.
private theorem reverseCross (hG : Acyclic G) (d : Disjoint S V) (vs : v ∉ S)
    (red : Essential G S V v) (no : ¬ Crossing G S V v)
    (block : ∀ q, Contact G V w q → q ∈ ancestors (under G V) S →
      q ∈ ancestors (under G V) {v} → False)
    (direct : ∀ q, Contact G V w q → q ∈ S → Feeds G S v q → False) :
    ¬ Crossing G V S w := by
  have down := Below hG d vs red no
  -- An opposite contact cannot reach a member of S that has no path to V.
  have lift {q j} (f : Contact G V w q) (h : Reach (under G V) q j)
      (sj : j ∈ ancestors (under G V) S) : j ∈ ancestors G V := by
    by_contra n
    obtain ⟨s,hs,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp sj
    have ne : s ∉ ancestors G V := fun g => n (along (reach_mono (sub_under _ _) p) g)
    have e := (reach_cut_last (Z := V) ((down s hs).resolve_left ne)).resolve_right ne
    exact block q f (along h sj) (toSet ((h.trans p).trans e) (mem_singleton_self _))
  have opp {q j} (f : Contact G V w q) (a : q ∈ G j) (o : q ∉ V)
      (sj : j ∈ ancestors (under G V) S) : Contact G V w j :=
    (constContact G V w _ (lift f (.single (mem_sdiff.mpr ⟨a,o⟩)) sj) _ a o).mpr f
  have ns {j} (h : Contact G S v j) : j ∉ ancestors (under G S) V :=
    fun e => no ⟨_,h,e⟩
  have sv {j} (h : Contact G S v j) := avoid (ns h) h.1
  have nv {j} (h : Contact G S v j) : j ∉ V :=
    fun e => ns h (seed_mem_ancestors _ _ e)
  have dis (j) (h : Contact G S v j) (g : Contact G V w j) : False := by
    obtain ⟨p,hp,pa,k⟩ := h.2
    let P (i) := Contact G S v i → ¬ Contact G V w i
    have base : P p := fun a b => block p b (sv a) (avoidMore (ns a) hp)
    have cp : ConstantAlong G S S P := by
      intro c hc i hi os
      have eq := constContact G S v c hc i hi os
      constructor
      · exact fun x a b => x (eq.mpr a) (opp b hi (nv a) (sv (eq.mpr a)))
      · intro x a b
        exact x (eq.mp a) ((constContact G V w c b.1 i hi (nv (eq.mp a))).mp b)
    exact k P base cp h g
  have sb (s) (hs : s ∈ S) (g : Contact G V w s) : False := by
    rcases touchesOne hs vs (red _ hs).2 with a|⟨c,hc,e⟩
    · exact direct s g hs a
    rcases mem_insert.mp e with rfl|e
    · exact dis _ hc g
    exact dis _ hc (opp g e (disjoint_left.mp d hs) (sv hc))
  rintro ⟨q,g,e⟩
  obtain ⟨j,hj,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp e
  have ja := lift g h (seed_mem_ancestors _ _ hj)
  apply sb j hj
  have prop : Contact G V w q ↔ Contact G V w j := by
    clear hj
    induction h with
    | refl => rfl
    | @tail i j p a ih =>
      obtain ⟨a,o⟩ := mem_sdiff.mp a
      exact (ih (ancestors_parent_closed G _ ja a)).trans
        (constContact G V w j ja i a o).symm
  exact prop.mp g

variable {S V : Finset (Fin n)} {i j c v w : Fin n}

private theorem via_noCross (h : ¬ Crossing G S V v) (_d : Disjoint S V)
    (a : v ∈ ancestors G S) : DSep G V {v} S := by
  have neg (i) (hi : i ∈ ancestors (under G S) V) : ¬ Contact G S v i :=
    fun e => h ⟨i,e,hi⟩
  apply DSep.symm
  refine sep_coloring (Contact G S v) ?_ (fun i hi => neg i (seed_mem_ancestors _ _ hi)) ?_
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact Contact.self a (seed_mem_ancestors _ _ (mem_singleton_self _))
  intro c hc j hj js k hk ks
  by_cases m : c ∈ ancestors G S
  · exact (constContact G S v).closed _ m j hj js k hk ks
  obtain ⟨u,hu,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  rcases mem_union.mp hu with hu|hu
  · rcases mem_union.mp hu with hu|hu
    · obtain rfl := mem_singleton.mp hu
      exact (m (along p a)).elim
    have g := (reach_cut_last (Z := S) p).resolve_right m
    have f (i) (hi : i ∈ insert c (G c)) (ni : i ∉ S) : ¬ Contact G S v i := by
      apply neg
      rcases mem_insert.mp hi with rfl|he
      · exact toSet g hu
      exact toSet (g.head (mem_sdiff.mpr ⟨he,ni⟩)) hu
    exact iff_of_false (f _ hj js) (f _ hk ks)
  exact (m (toSet p hu)).elim

private theorem descends (hG : Acyclic G) (d : Disjoint S V)
    (hs : ∀ i ∈ S, i ∈ ancestors G V ∨ Reach G i v)
    (hv : ∀ i ∈ V, i ∈ ancestors G S ∨ Reach G i w) :
    ∀ i ∈ S ∪ V, Reach G i v ∨ Reach G i w := by
  classical
  intro i hi
  by_contra hn
  obtain ⟨r,rank⟩ := hG
  let K := (S ∪ V).filter fun i => ¬ (Reach G i v ∨ Reach G i w)
  obtain ⟨j,hj,mx⟩ := K.exists_max_image r ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨jj,no⟩ := mem_filter.mp hj
  have f (U : Finset (Fin n)) (sub : U ⊆ S ∪ V) (nj : j ∉ U)
      (a : j ∈ ancestors G U) : False := by
    obtain ⟨u,hu,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp a
    have b := mx u (mem_filter.mpr ⟨sub hu,fun h => no (h.imp (p.trans ·) (p.trans ·))⟩)
    rcases p.cases_tail with e | ⟨k,hk,he⟩
    · exact nj (e ▸ hu)
    exact (not_lt_of_ge b) ((reach_rank rank hk).trans_lt (rank _ _ he))
  rcases mem_union.mp jj with hj|hj
  · exact f V subset_union_right (disjoint_left.mp d hj)
      ((hs _ hj).resolve_right (fun h => no (.inl h)))
  exact f S subset_union_left (disjoint_right.mp d hj)
    ((hv _ hj).resolve_right (fun h => no (.inr h)))

private theorem allUp (hG : Acyclic G) (vs : v ∉ S)
    (red : Essential G S V v)
    (hs : ∀ i ∈ S, i ∈ ancestors G V ∨ Reach G i v)
    (desc : ∀ i ∈ V, Reach G i w ∨ Reach G i v)
    (fork : ∀ i, Reach G i v → i ∈ ancestors G S → i ∈ ancestors G V → Reach G i w → False) :
    ∀ i ∈ S, Reach G i v := by
  classical
  intro i hi
  by_contra hn
  obtain ⟨r,rank⟩ := hG
  let K := S.filter fun u => ¬ Reach G u v
  obtain ⟨j,hj,mx⟩ := K.exists_max_image r ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨js,no⟩ := mem_filter.mp hj
  have jv := (hs j js).resolve_right no
  rcases touchesOne js vs (red j js).2 with ⟨k,hk,e⟩|⟨c,hc,a⟩
  · exact no (((mem_ancestors_singleton_iff _ _ _).mp (incl (sub_under _ _) hk)).head e)
  have eq : j = c := by
    rcases mem_insert.mp a with eq|e
    · exact eq
    obtain ⟨z,hz,f⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc.1
    have p : Reach G j z := f.head e
    exact ((not_lt_of_ge (mx z (mem_filter.mpr ⟨hz,fun h => no (p.trans h)⟩)))
      ((rank _ _ e).trans_le (reach_rank rank f))).elim
  subst c
  obtain ⟨z,hz,f⟩ := (mem_ancestors_iff_reaches _ _ _).mp jv
  have zw := (desc _ hz).resolve_right (fun e => no (f.trans e))
  -- In this component every family is upstream of one of the
  -- endpoints. Its ancestors of v cannot also lead to V and w.
  obtain ⟨p,pt,ps,link⟩ := hc.2
  have pv := (mem_ancestors_singleton_iff _ _ _).mp (incl (sub_under _ _) pt)
  have pp : ConstantAlong G S S (fun k => Reach G k v) := by
    intro k hk u e _
    refine ⟨fun h => h.head e,fun h => ?_⟩
    by_contra noK
    obtain ⟨b,hb,g⟩ := (mem_ancestors_iff_reaches _ _ _).mp hk
    have bv := (hs b hb).resolve_right (fun d => noK (g.trans d))
    obtain ⟨a,ha,vp⟩ := (mem_ancestors_iff_reaches _ _ _).mp bv
    have aw := (desc a ha).resolve_right (fun d => noK (g.trans (vp.trans d)))
    exact fork u h (ancestors_parent_closed _ _ hk e) (along (g.head e) bv)
      (((g.trans vp).trans aw).head e)
  exact no (link _ pv pp)

private theorem sepFork
    (h : ∀ i, i ∈ ancestors G S → i ∈ ancestors G V → False) :
    DSep G S V ∅ := by
  refine sep_coloring (fun i => i ∈ ancestors G S) (fun _ hi => seed_mem_ancestors _ _ hi)
    (fun i hi a => h i a (seed_mem_ancestors _ _ hi)) ?_
  rw [union_empty]
  intro c hc j hj _ k hk _
  have inc (U) (a : c ∈ ancestors G U) : insert c (G c) ⊆ ancestors G U :=
    insert_subset a (fun _ he => ancestors_parent_closed _ _ a he)
  obtain ⟨z,hz,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  rcases mem_union.mp hz with hz|hz
  · have a := inc S (toSet p hz)
    exact iff_of_true (a hj) (a hk)
  · have a := inc V (toSet p hz)
    exact iff_of_false (fun b => h _ b (a hj)) (fun b => h _ b (a hk))

private theorem noCrossCase (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2) (R 3))
    (left : ¬ Crossing G (R 3) (R 2) t)
    (right : ¬ Crossing G (R 2) (R 3) y) : H n G R := by
  obtain ⟨_,_,tb,ya,_,ab⟩ := apart hr
  by_cases a : t ∈ ancestors G (R 3)
  · exact viaA hG hr hv (via_noCross left ab.symm a)
  have ty : ¬ Reach G t y := fun p => cuts hG hr hv _ (.inr rfl)
    (toSet ((reach_cut_last (Z := R 3) p).resolve_right a) (mem_singleton_self _))
  have fork (i) (p : Reach G i t) (b : i ∈ ancestors G (R 3))
      (c : i ∈ ancestors G (R 2)) (f : Reach G i y) : False :=
    noCommon hr hv (toSet p (mem_singleton_self _)) c b
      (barred (fun h => ty ((mem_ancestors_singleton_iff _ _ _).mp h))
        (toSet f (mem_singleton_self _))) (ne_of_mem_of_not_mem b a)
  have db := Below hG ab.symm tb red.2 left
  have da := Below hG ab ya red.1 right
  have bt := allUp hG tb red.2 db (fun i hi =>
    descends hG ab da db i (mem_union_left _ hi)) fork
  have ay := allUp hG ya red.1 da (fun i hi => Or.inl (bt i hi))
    (fun i f c b p => fork i p b c f)
  have sep : DSep G (R 3) (R 2) ∅ := by
    apply sepFork
    intro i b c
    obtain ⟨u,hu,g⟩ := (mem_ancestors_iff_reaches _ _ _).mp b
    obtain ⟨v,hv,f⟩ := (mem_ancestors_iff_reaches _ _ _).mp c
    exact fork i (g.trans (bt u hu)) b c (f.trans (ay v hv))
  apply GraphCond.Pruned.base
  left
  change C.HoldsSets G R
  simp [C,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome,
    mem_ancestors_singleton_iff,ty,sep]

private theorem ancestorsNested (h : S ⊆ ancestors G V) :
    ancestors G S ⊆ ancestors G V :=
  fun i hi => by
    obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
    exact along p (h hj)

private theorem contactAlong (h : Reach (under G S) i j) (a : j ∈ ancestors G S) :
    Contact G S v i ↔ Contact G S v j := by
  induction h with
  | refl => rfl
  | @tail k u p e ih =>
    obtain ⟨e,o⟩ := mem_sdiff.mp e
    exact (ih (ancestors_parent_closed _ _ a e)).trans (constContact G S v u a k e o).symm

end Graph

section Zones
variable {n : ℕ} {G : Graph (Fin n)} {A B S V J : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} {t y i j q b v w : Fin n}

private def Active (G : Graph (Fin n)) (S V : Finset (Fin n)) (v i : Fin n) :=
  Contact G S v i ∧ ∃ a ∈ V, Contact G S a i

private theorem activeConst : ConstantAlong G S S (Active G S V v) := by
  intro i hi j hj h
  exact and_congr (constContact G _ v _ hi _ hj h)
    (exists_congr fun a => and_congr Iff.rfl (constContact G _ a _ hi _ hj h))

private theorem activeOf (c : Contact G S v i) (a : i ∈ ancestors (under G S) V) :
    Active G S V v i := ⟨c,contactOfMem c.1 a⟩

-- The marked families are the ancestors of the two active regions.
private noncomputable def zone (G : Graph (Fin n)) (S V : Finset (Fin n)) (v w : Fin n) :=
  by classical exact ancestors G (univ.filter fun i => Active G S V v i ∨ Active G V S w i)

private theorem zone_flip : zone G S V v w = zone G V S w v := by
  classical
  unfold zone
  congr 1
  ext i; simp [or_comm]

private theorem zoneUp (c : i ∈ zone G S V v w) (e : j ∈ G i) : j ∈ zone G S V v w := by
  exact ancestors_parent_closed _ _ c e

private theorem inside (c : Active G S V v i) : i ∈ zone G S V v w := by
  classical
  exact seed_mem_ancestors _ _ (mem_filter.mpr ⟨mem_univ _,Or.inl c⟩)

private theorem inZone (c : i ∈ zone G S V v w) : i ∈ ancestors G (S ∪ V) := by
  classical
  refine ancestorsNested ?_ c
  intro a ha
  rcases (mem_filter.mp ha).2 with e|e
  · exact ancestorsNested (subset_union_left.trans (seed_mem_ancestors _ _)) e.1.1
  exact ancestorsNested (subset_union_right.trans (seed_mem_ancestors _ _)) e.1.1

private def LastIn (G : Graph (Fin n)) (J : Finset (Fin n)) (i : Fin n) :=
  i ∈ J ∧ ∀ j ∈ J, i ∉ G j

private theorem zoneLast (c : LastIn G (zone G S V v w) i) :
    (i ∈ S ∧ Active G S V v i) ∨ (i ∈ V ∧ Active G V S w i) := by
  classical
  have helper (S V : Finset (Fin n)) (v w : Fin n)
      (hi : Active G S V v i) (s : LastIn G (zone G S V v w) i) : i ∈ S := by
    by_contra ns
    obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi.1.1
    rcases p.cases_head with e|⟨j,e,f⟩
    · exact ns (e ▸ ha)
    exact s.2 _ (inside ((activeConst _ (toSet f ha) _ e ns).mpr hi)) e
  obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp c.1
  rcases p.cases_head with e|⟨k,e,f⟩
  · subst j
    rcases (mem_filter.mp hj).2 with h|h
    · exact .inl ⟨helper S V v w h c,h⟩
    · exact .inr ⟨helper V S w v h (zone_flip ▸ c),h⟩
  exact (c.2 _ (toSet f hj) e).elim

-- A color propagating across the opposite region cannot witness
-- the middle family if the two endpoint tests both fail.
-- Pin the source of the V contact. The assertion about P is only
-- needed for this source.
private def Shield (G : Graph (Fin n)) (S V : Finset (Fin n)) (v w : Fin n) :=
  ∀ b ∈ V, ∀ c, b ∈ insert c (G c) → Contact G S v c → Contact G V w c →
    (∀ p ∈ ancestors (under G V) {w}, p ∈ ancestors G V →
      (∀ P, P p → ConstantAlong G V V P → P c) →
      ∀ P, ConstantAlong G S V P → (∀ a ∈ S, ¬ P a) →
        (p ∈ ancestors G S → ¬ P p) → ¬ P c) → False

private theorem shieldA (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    Shield G (R 2) (R 3) y t := by
  rintro b hb c bc ⟨ca,r,ry,ra,fr⟩ ⟨cb,p,pt,pb,fp⟩ force
  rcases alternatives hr hv p c r with ⟨L,U,h,hL,_⟩|⟨L,U,h,hU⟩|⟨L,U,h,hL⟩|⟨L,U,h,hU,_⟩
  · exact paintLeft h (incl (sub_under _ _) pt) (transmit (paintL h) (by simpa using hL) p pt)
  · have e := (paintMid h cb).resolve_left (fp _ (paintLeft h pb) (paintL h).neg)
    apply hU b hb
    rcases mem_insert.mp bc with rfl|a
    · exact e
    exact (paintU h c cb b a (disjoint_right.mp (apart hr).2.2.2.2.2 hb)).mp e
  · exact (paintMid h ca).elim (force _ pt pb fp L (paintL h) hL (paintLeft h))
      (fr _ (paintRight h ra) (paintU h).neg)
  · have e : under (bar G {t}) (R 2) = bar (under G (R 2)) {t} := by
      funext i; by_cases hi : i = t <;> simp [bar,under,hi]
    have a : r ∈ ancestors (under (bar G {t}) (R 2)) {y} := by
      rw [e]; exact barred (cuts hG hr hv _ (.inl rfl)) ry
    exact h.right (incl (sub_under _ _) a)
      (transmit (G := bar G {t}) (Z := {y}) (S := R 2) h.ustep (by simpa using hU) _ a)

private theorem shieldB (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    Shield G (R 3) (R 2) t y := by
  rintro a ha c ac ⟨cb,p,pt,pb,fp⟩ ⟨ca,r,ry,ra,fr⟩ force
  rcases alternatives hr hv p c r with ⟨L,U,h,hL,_⟩|⟨L,U,h,hU⟩|⟨L,U,h,hL⟩|⟨L,U,h,hU,_⟩
  · exact paintLeft h (incl (sub_under _ _) pt) (transmit (paintL h) (by simpa using hL) p pt)
  · exact (paintMid h cb).elim (fp _ (paintLeft h pb) (paintL h).neg)
      (force _ ry ra fr U (paintU h) hU (paintRight h))
  · have e := (paintMid h ca).resolve_right (fr _ (paintRight h ra) (paintU h).neg)
    apply hL a ha
    rcases mem_insert.mp ac with rfl|a
    · exact e
    exact (paintL h c ca _ a (disjoint_left.mp (apart hr).2.2.2.2.2 ha)).mp e
  · have e : under (bar G {t}) (R 2) = bar (under G (R 2)) {t} := by
      funext i; by_cases hi : i = t <;> simp [bar,under,hi]
    have a : r ∈ ancestors (under (bar G {t}) (R 2)) {y} := by
      rw [e]; exact barred (cuts hG hr hv _ (.inl rfl)) ry
    exact h.right (incl (sub_under _ _) a)
      (transmit (G := bar G {t}) (Z := {y}) (S := R 2) h.ustep (by simpa using hU) _ a)

private def ClosedZone (G : Graph (Fin n)) (J S : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ i ∈ J, ∀ j ∈ G i, j ∉ S → (P i ↔ P j)

private theorem zonePath {P : Fin n → Prop} (cl : ClosedZone G (zone G S V v w) S P)
    (p : Reach (under G S) i j) (h : j ∈ zone G S V v w) : P i ↔ P j := by
  induction p with
  | refl => rfl
  | @tail k u p e ih =>
    obtain ⟨a,o⟩ := mem_sdiff.mp e
    exact (ih (zoneUp h a)).trans (cl u h k a o).symm

-- Every active component has access to a terminal of the other role.
private theorem escapeZone (hG : Acyclic G) (d : Disjoint S V) (nw : w ∉ V)
    (red : Essential G V S w)
    (block : ∀ i, Contact G S v i → i ∈ ancestors (under G S) V →
      i ∈ ancestors (under G S) {w} → False)
    (direct : ∀ b, Contact G S v b → b ∈ V → Feeds G V w b → False)
    (shield : Shield G S V v w)
    (P : Fin n → Prop) (cl : ClosedZone G (zone G S V v w) S P)
    (start : Active G S V v i) (hp : P i) :
    ∃ j ∈ V, LastIn G (zone G S V v w) j ∧ P j := by
  classical
  by_contra hn
  -- Leaving the ancestry of S gives a terminal in V. Its links to
  -- both S and w follow from the two nonseparations at that terminal.
  have stay {q j} (cq : Contact G S v q) (pq : P q)
      (path : Reach (under G S) q j) (jv : j ∈ ancestors G V) : j ∈ ancestors G S := by
    by_contra out
    obtain ⟨r,rank⟩ := hG
    obtain ⟨k,hk,g⟩ := (mem_ancestors_iff_reaches _ _ _).mp jv
    let K := V.filter fun b => Reach G j b
    obtain ⟨z,hz,mx⟩ := K.exists_max_image r ⟨k,mem_filter.mpr ⟨hk,g⟩⟩
    obtain ⟨zv,jz⟩ := mem_filter.mp hz
    have zs : z ∉ ancestors G S := fun h => out (along jz h)
    have qz := path.trans ((reach_cut_last (Z := S) jz).resolve_right out)
    have cut (u) (hu : u ∈ ancestors G (S ∪ V)) (zu : z ∈ G u) : False := by
      obtain ⟨a,ha,f⟩ := (mem_ancestors_iff_reaches _ _ _).mp hu
      rcases mem_union.mp ha with e|e
      · exact zs (toSet (f.head zu) e)
      exact not_lt_of_ge (mx a (mem_filter.mpr ⟨e,jz.trans (f.head zu)⟩))
        ((rank u z zu).trans_le (reach_rank rank f))
    have one {a u} (c : Contact G V a u) (e : z ∈ insert u (G u)) : Contact G V a z := by
      have eq := (mem_insert.mp e).resolve_right (cut _ (ancestorsNested
        (subset_union_right.trans (seed_mem_ancestors _ _)) c.1))
      rwa [eq]
    have f {a} (e : Feeds G V a z) : Reach G z a := by
      obtain ⟨u,hu,zu⟩ := e
      exact ((mem_ancestors_singleton_iff _ _ _).mp (incl (sub_under _ _) hu)).head zu
    have cz : Contact G V w z := by
      rcases touchesOne zv nw (red z zv).2 with e|⟨u,cu,h⟩
      · exact (block q cq (toSet qz zv) (toSet
          (qz.trans ((reach_cut_last (Z := S) (f e)).resolve_right zs))
          (mem_singleton_self _))).elim
      exact one cu h
    obtain ⟨a,ha,e|⟨u,cu,h⟩⟩ := touches d.symm zv (red z zv).1
    · exact zs (toSet (f e) ha)
    have inz : z ∈ zone G S V v w := by
      rw [zone_flip]; exact inside ⟨cz,a,ha,one cu h⟩
    exact hn ⟨z,zv,⟨inz,fun u hu => cut u (inZone hu)⟩,(zonePath cl qz inz).mp pq⟩
  have nextP {q j} (cq : Active G S V v q) (pq : P q)
      (e : q ∈ G j) (o : q ∉ S) (jv : j ∈ ancestors G V) :
      Active G S V v j ∧ P j := by
    have a := (activeConst j (stay cq.1 pq (.single (mem_sdiff.mpr ⟨e,o⟩)) jv) q e o).mpr cq
    exact ⟨a,(cl j (inside a) q e o).mpr pq⟩
  obtain ⟨b,hb,c⟩ := start.2
  obtain ⟨q,qb,qa,link⟩ := c.2
  have lift : Active G S V v q ∧ P q := by
    by_contra neg
    apply link (fun j => ¬(Active G S V v j ∧ P j)) neg _ ⟨start,hp⟩
    intro j hj k kj os
    apply not_congr
    have e := activeConst (V := V) (v := v) j hj k kj os
    exact ⟨fun a => ⟨e.mp a.1,(cl _ (inside a.1) _ kj os).mp a.2⟩,
      fun a => ⟨e.mpr a.1,(cl _ (inside (e.mpr a.1)) _ kj os).mpr a.2⟩⟩
  have p := (mem_ancestors_singleton_iff _ _ _).mp qb
  have bs := stay lift.1.1 lift.2 p (seed_mem_ancestors _ _ hb)
  have cb := (contactAlong p bs).mp lift.1.1
  have ab := activeOf cb (seed_mem_ancestors _ _ hb)
  have pb := (zonePath cl p (inside ab)).mp lift.2
  obtain ⟨u,cu,bu⟩ := (touchesOne hb nw (red b hb).2).resolve_left (direct b cb hb)
  have au : Active G S V v u ∧ P u := by
    rcases mem_insert.mp bu with rfl|e
    · exact ⟨ab,pb⟩
    exact nextP ab pb e (disjoint_right.mp d hb) cu.1
  apply shield b hb u bu au.1.1 cu
  intro z _ _ path Q hQ noS noZ
  let T (j : Fin n) := Active G S V v j ∧ P j ∧ Q j
  intro h
  refine path (fun j => ¬ T j) (fun a => noZ a.1.1.1 a.2.2) ?_ ⟨au.1,au.2,h⟩
  intro j hj k kj ov
  apply not_congr
  constructor
  · rintro ⟨a,p,h⟩
    have e := (hQ _ a.1.1 _ kj ov).mp h
    have os : k ∉ S := fun g => noS _ g e
    exact ⟨(activeConst _ a.1.1 _ kj os).mp a,(cl _ (inside a) _ kj os).mp p,e⟩
  rintro ⟨a,p,h⟩
  obtain ⟨a',p'⟩ := nextP a p kj (fun g => noS _ g h) hj
  exact ⟨a',p',(hQ _ a'.1.1 _ kj ov).mpr h⟩
end Zones

-- A law-level consequence of validity. For any two numerical tests
-- on t and y, average their regressions on B and A against the joint
-- distribution, then compare with a randomized intervention.
section Moments
variable {n m : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
private abbrev Row (n m : ℕ) := Fin n → Fin m
private abbrev Net (G : Graph (Fin n)) (m : ℕ) := Model G (fun _ => Fin m)
private noncomputable def expectAt (P : Row n m → ℝ) (S : Finset (Fin n))
    (v : Fin n) (g : Fin m → ℝ) (x : Row n m) :=
  marg (fun w => g (w v) * P w) S x / marg P S x

private noncomputable def mixedTarget (M : Net G m) (t y : Fin n) (f g : Fin m → ℝ) :=
  ∑ z, (M.joint z * f (z t)) * ∑ w, g (w y) * M.doJoint {t} z w

private theorem groupBy (S : Finset (Fin n)) (x : Row n m) (P : Row n m → ℝ)
    (g : Row n m → ℝ) (hg : ∀ w z, (∀ i ∈ S, w i = z i) → g w = g z) :
    ∑ w ∈ off S x, marg P S w * g w = ∑ w, P w * g w := by
  have h (w) : marg P S w * g w = marg (fun v => P v * g v) S w := by
    rw [marg_eq_agree,marg_eq_agree,sum_mul]
    exact sum_congr rfl fun v hv => by rw [hg v w (mem_agree.mp hv)]
  have e := sumMargSet (fun v => P v * g v) (A := ∅) (B := S) (by simp) x
  simpa only [h,union_empty,marg_empty] using e

private theorem test_marginal {card : Fin n → ℕ} {A : Finset (Fin n)} (P : (∀ i, Fin (card i)) → ℝ)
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

private theorem weightedPoint (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Net G m) (x : Row n m) :
    (∑ z, M.joint z * (cond M.joint {t} (R 3) (Function.update z t (x t)) *
      cond M.joint {y} (R 2) (Function.update z y (x y)))) =
      marg M.joint {t} x * M.effect t y x := by
  obtain ⟨_,ta,tb,ya,yb,_⟩ := apart hr
  let S := R 2 ∪ R 3
  let g (z : Row n m) := cond M.joint {t} (R 3) (Function.update z t (x t)) *
      cond M.joint {y} (R 2) (Function.update z y (x y))
  have fix (z w : Row n m) (e : ∀ i ∈ S, z i = w i) :
      g z = g w := by
    unfold g
    congr 1
    · apply cond_congr
      intro i hi
      by_cases it : i = t
      · simp [it]
      have b := (mem_union.mp hi).resolve_left (fun h => it (mem_singleton.mp h))
      rw [Function.update_of_ne it,Function.update_of_ne it,e i (mem_union_right _ b)]
    · apply cond_congr
      intro i hi
      by_cases iy : i = y
      · simp [iy]
      have a := (mem_union.mp hi).resolve_left (fun h => iy (mem_singleton.mp h))
      rw [Function.update_of_ne iy,Function.update_of_ne iy,e i (mem_union_left _ a)]
  rw [← groupBy S x M.joint g fix,← hv (fun _ => m) M x,eval_score hr,score,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have e := offAgree hz
  have et : z t = x t := e t (by simp [ta,tb])
  have ey : z y = x y := e y (by simp [ya,yb])
  have a : marg M.joint {t} x = marg M.joint {t} z := marg_congr _ _ (by simpa using et.symm)
  unfold g
  rw [← et,← ey,Function.update_eq_self,Function.update_eq_self,a,cond,cond,cond,cond,
    union_comm {t}]
  unfold S
  have q := (positive_margin M {t} z).ne'
  generalize marg M.joint (R 2 ∪ R 3) z = a₁
  generalize marg M.joint (R 3 ∪ {t}) z = b₁
  generalize marg M.joint ({y} ∪ R 2) z / marg M.joint (R 2) z = c
  calc
    _ = a₁ / marg M.joint (R 3) z * (b₁ * c) := by ring
    _ = _ := by rw [mul_left_comm (marg M.joint {t} z),← mul_assoc (marg M.joint {t} z),
                      mul_div_cancel₀ _ q]

private theorem weightedValid (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Net G m) (f g : Fin m → ℝ) :
    ∑ z, M.joint z * (expectAt M.joint (R 3) t f z * expectAt M.joint (R 2) y g z) =
      mixedTarget M t y f g := by
  obtain ⟨ty,_,tb,ya,_,_⟩ := apart hr
  let h (t y : Fin n) (a b : Fin m) (z : Row n m) :=
    Function.update (Function.update z t a) y b
  have point (z : Row n m) (a b : Fin m) := weightedPoint hr hv M (h t y a b z)
  have ev (S) (v : Fin n) (e : v ∉ S) (k : Fin m → ℝ) (z : Row n m) :
      expectAt M.joint S v k z = ∑ u, k u * cond M.joint {v} S (Function.update z v u) := by
    have eq (u) : marg M.joint S (Function.update z v u) = marg M.joint S z :=
      marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi e) _ _
    rw [expectAt,← test_marginal M.joint v k e z,sum_div]
    simp only [cond,singleton_union,eq,mul_div_assoc]
  classical
  by_cases hm : Nonempty (Fin m)
  case neg =>
    have : IsEmpty (Row n m) := ⟨fun z => hm ⟨z t⟩⟩
    simp [mixedTarget]
  let x : Row n m := fun _ => Classical.choice hm
  have e (a b : Fin m) :
      (∑ z, M.joint z * (cond M.joint {t} (R 3) (Function.update z t a) *
        cond M.joint {y} (R 2) (Function.update z y b))) =
      marg M.joint {t} (Function.update x t a) *
        marg (M.doJoint {t} (Function.update x t a)) (insert y ∅) (h t y a b x) := by
    have p := point x a b
    have et : h t y a b x t = a := by simp [h,ty]
    have ey : h t y a b x y = b := by simp [h]
    rw [Model.effect,M.doJoint_congr {t} (x0' := Function.update x t a) (by simp [et]),
      marg_congr M.joint {t} (z' := Function.update x t a) (by simp [et])] at p
    simpa only [et,ey,insert_empty] using p
  have one (a) :
      (∑ z, M.joint z * (cond M.joint {t} (R 3) (Function.update z t a) *
        expectAt M.joint (R 2) y g z)) = marg M.joint {t} (Function.update x t a) *
        ∑ w, g (w y) * M.doJoint {t} (Function.update x t a) w := by
    rw [← marg_empty (fun w => g (w y) * M.doJoint {t} (Function.update x t a) w) (Function.update x t a), ← test_marginal (M.doJoint {t} (Function.update x t a)) y g (notMem_empty _) _,mul_sum]
    simp only [ev _ y ya, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    rw [mul_left_comm (marg M.joint {t} (Function.update x t a)),← e a b,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  let Q (z : Row n m) := ∑ w, g (w y) * M.doJoint {t} z w
  have aux := groupBy {t} x M.joint (fun z => f (z t) * Q z) (by
    intro z w h
    unfold Q
    rw [h t (mem_singleton_self _),M.doJoint_congr _ h])
  rw [← insert_empty_eq, sum_off_insert (notMem_empty _) x,off_empty,sum_singleton] at aux
  simp only [Function.update_self,insert_empty] at aux
  unfold mixedTarget
  simp only [ev _ t tb, sum_mul,mul_sum]
  rw [sum_comm]
  have hh (a : Fin m) :
      (∑ z, M.joint z * (f a * cond M.joint {t} (R 3) (Function.update z t a) *
        expectAt M.joint (R 2) y g z)) =
      marg M.joint {t} (Function.update x t a) * (f a * Q (Function.update x t a)) := by
    rw [mul_left_comm, show marg M.joint {t} (Function.update x t a) *
      Q (Function.update x t a) = _ from (one a).symm,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_congr rfl (fun a _ => hh a),aux]
  exact sum_congr rfl fun z _ => by rw [← mul_sum, mul_assoc]

end Moments

-- Attach independent signs to shared variables of pairs of families.
-- We use the signs from SetShape06 on the parent and child families
-- of a connected component. Only the terminals need centered tests.
section Perturbation
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n}
  {A B S : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
private abbrev Pair (n : ℕ) := Fin n × Fin n
private abbrev Wire (n : ℕ) := Fin n × Pair n

private structure Patch (G : Graph (Fin n)) (A B : Finset (Fin n)) (t y : Fin n) where
  H : Finset (Fin n)
  E : Finset (Wire n)
  ne : H.Nonempty
  edge : ∀ e ∈ E, e.2.1 ∈ H ∧ e.2.2 ∈ H ∧ e.2.1 ≠ e.2.2 ∧
    e.1 ∈ insert e.2.1 (G e.2.1) ∧ e.1 ∈ insert e.2.2 (G e.2.2)
  connected : ∀ D ⊆ H, D.Nonempty → D ≠ H →
    ∃ e ∈ E, ¬ (e.2.1 ∈ D ↔ e.2.2 ∈ D)
  down : ∀ i ∈ H, ¬ LastIn G H i → ∃ j, (i,i,j) ∈ E ∧ i ∈ G j
  tips : ∀ i, LastIn G H i → (i ∈ A ∧ Contact G A y i) ∨ (i ∈ B ∧ Contact G B t i)
  hidden : ∀ Z, Z = A ∨ Z = B → ∀ D ⊆ H,
    (∃ i ∈ D, LastIn G H i) → (∀ i ∈ D, LastIn G H i → i ∈ Z) →
    ∃ e ∈ E, e.1 ∉ Z ∧ ¬ (e.2.1 ∈ D ↔ e.2.2 ∈ D)
private noncomputable def signs (E : Finset (Wire n))
    (bit : Fin n → Pair n → ℝ) (i : Fin n) :=
    ∏ e ∈ E, ((if i = e.2.1 then bit e.1 e.2 else (1 : ℝ)) *
               (if i = e.2.2 then bit e.1 e.2 else (1 : ℝ)))

private theorem signs_prod (E : Finset (Wire n))
    (bit : Fin n → Pair n → ℝ) (S : Finset (Fin n)) :
    (∏ i ∈ S, signs E bit i) =
    ∏ e ∈ E, ((if e.2.1 ∈ S then bit e.1 e.2 else (1 : ℝ)) *
               (if e.2.2 ∈ S then bit e.1 e.2 else (1 : ℝ))) := by
  unfold signs
  rw [prod_comm]
  simp only [prod_mul_distrib,prod_ite_eq']

private theorem sign_cut {E : Finset (Wire n)}
    {bit bit' : Fin n → Pair n → ℝ} {i : Fin n} {j : Pair n} (S : Finset (Fin n))
    (e : (i,j) ∈ E) (cut : ¬ (j.1 ∈ S ↔ j.2 ∈ S))
    (diff : bit' i j = -bit i j)
    (same : ∀ a b, (a,b) ≠ (i,j) → bit' a b = bit a b) :
    (∏ k ∈ S, signs E bit' k) = -(∏ k ∈ S, signs E bit k) := by
  rw [signs_prod,signs_prod,← mul_prod_erase _ _ e,← mul_prod_erase _ _ e]
  let z (b : Fin n → Pair n → ℝ) (u : Wire n) :=
    (if u.2.1 ∈ S then b u.1 u.2 else 1) * (if u.2.2 ∈ S then b u.1 u.2 else 1)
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

private abbrev Shade (n : ℕ) := Pair n → Bool
private abbrev Colors (n m : ℕ) := Fin (Fintype.card (Fin m × Shade n))

private noncomputable def paint (n m : ℕ) := Fintype.equivFin (Fin m × Shade n)
private noncomputable def core (v : Colors n m) : Fin m := ((paint n m).symm v).1
private noncomputable def tint (v : Colors n m) (j : Pair n) : ℝ :=
  if ((paint n m).symm v).2 j then 1 else -1
private noncomputable def toggle (v : Colors n m) (j : Pair n) : Colors n m :=
  let z := (paint n m).symm v
  paint n m (z.1, Function.update z.2 j (!z.2 j))
private theorem toggled (v : Colors n m) (j : Pair n) :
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

private noncomputable def reverseBit (w : Scene n m) (i : Fin n) (j : Pair n) : Scene n m :=
  Function.update w i (toggle (w i) j)

private theorem reverse_prop (w : Scene n m) (i : Fin n) (j : Pair n) :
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

variable (N : Patch G A B t y)
private noncomputable def marked (K : Fin n → Row n m → ℝ) (i : Fin n) (w : Scene n m) : ℝ :=
  if i ∈ N.H then K i (core ∘ w) * signs N.E (tint ∘ w) i else 0

private theorem markedProd (K : Fin n → Row n m → ℝ) (h : S ⊆ N.H) (w : Scene n m) :
    (∏ i ∈ S, marked N K i w) =
    (∏ i ∈ S, K i (core ∘ w)) * ∏ i ∈ S, signs N.E (tint ∘ w) i := by
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i hi => ite_eq_left (h hi)

private theorem marked_local {K : Fin n → Row n m → ℝ}
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (i : Fin n) (w w' : Scene n m) (h : ∀ j ∈ insert i (G i), w j = w' j) :
    marked N K i w = marked N K i w' := by
  have s : signs N.E (tint ∘ w) i = signs N.E (tint ∘ w') i := by
    apply prod_congr rfl
    intro e he
    obtain ⟨_,_,_,a,b⟩ := N.edge e he
    by_cases ei : i = e.2.1
    · subst i; rw [Function.comp_apply,Function.comp_apply,h e.1 a]
    by_cases ej : i = e.2.2
    · subst i; rw [Function.comp_apply,Function.comp_apply,h e.1 b]
    simp [ei,ej]
  unfold marked
  rw [s,loc i (core ∘ w) (core ∘ w') (fun j hj => congrArg core (h j hj))]
private theorem marked_bound {K : Fin n → (Fin n → Fin m) → ℝ}
    (bound : ∀ i w, |K i w| ≤ 1) (i : Fin n) (w : Scene n m) :
    -1 ≤ marked N K i w := by
  have abs (a : Fin n) (b : Pair n) : |tint (w a) b| = 1 := by
    unfold tint; split <;> norm_num
  apply (abs_le.mp (show |marked N K i w| ≤ 1 from ?_)).1
  unfold marked
  split
  · rw [abs_mul]
    have h : |signs N.E (tint ∘ w) i| = 1 := by
      unfold signs
      rw [show ∀ (s : Finset (Wire n)) (f : Wire n → ℝ), |∏ i ∈ s, f i| = ∏ i ∈ s, |f i| by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s h ih => rw [prod_insert h,prod_insert h,abs_mul,ih]]
      apply prod_eq_one
      intro e _
      rw [abs_mul]
      split_ifs <;> simp [abs]
    rw [h]
    simpa using bound i (core ∘ w)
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

private structure Probe (M : Net G m) (K : Fin n → Row n m → ℝ) : Prop where
  loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w'
  bound : ∀ i w, |K i w| ≤ 1
  norm : ∀ i ∈ N.H, (∀ e ∈ N.E, e.1 = i → e.2.1 ≠ i ∧ e.2.2 ≠ i) →
    ∀ z, ∑ v, M.cpt i z v * K i (Function.update z i v) = 0

variable {M : Net G m} {K : Fin n → Row n m → ℝ}

private theorem marked_norm (hk : Probe N M K) (i : Fin n) (w : Scene n m) :
    ∑ v, (wide M).cpt i w v * marked N K i (Function.update w i v) = 0 := by
  classical
  by_cases hi : i ∈ N.H
  case neg => simp [marked,hi]
  by_cases ha : ∀ e ∈ N.E, e.1 = i → e.2.1 ≠ i ∧ e.2.2 ≠ i
  · have sig (v) : signs N.E (tint ∘ Function.update w i v) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      by_cases x : e.1 = i
      · simp [(ha _ he x).1.symm,(ha _ he x).2.symm]
      simp only [Function.comp_apply,Function.update_of_ne x]
    simp only [marked,ite_eq_left hi,sig,wide,core_update]
    rw [← (paint n m).sum_comp,Fintype.sum_prod_type]
    simp only [core,Equiv.symm_apply_apply,sum_const,card_univ,nsmul_eq_mul]
    have nn := hk.norm i hi ha (core ∘ w)
    have hs : (Fintype.card (Shade n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    rw [← zero_mul (signs N.E (tint ∘ w) i),← nn,sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hs]
  push Not at ha
  obtain ⟨⟨u,j⟩,he,e,hj⟩ := ha
  change u = i at e
  subst u
  have ne : j.1 ≠ j.2 := (N.edge _ he).2.2.1
  have cut : ¬ (j.1 ∈ ({i} : Finset _) ↔ j.2 ∈ ({i} : Finset _)) := by
    simp only [mem_singleton]
    intro f
    have a := hj (fun h => ne (h.trans (f.mp h).symm))
    exact ne ((f.mpr a).trans a.symm)
  apply vanish _ _ (fun v => toggle v j) (fun v => (toggled v j).1) (fun _ _ => mem_univ _)
  intro v
  let z := Function.update w i v
  have eq : Function.update w i (toggle v j) = reverseBit z i j := by simp [reverseBit,z]
  have h := reverse_prop z i j
  have wideeq : (wide M).cpt i w (toggle v j) = (wide M).cpt i w v := by
    simp only [wide,(toggled v j).2.1]
  rw [wideeq,eq]
  change _ = -(_ * marked N K i z)
  have sig := sign_cut (bit' := tint ∘ reverseBit z i j) (bit := tint ∘ z) {i} he
    cut h.2.2.1 h.2.2.2
  rw [prod_singleton,prod_singleton] at sig
  simp [marked,hi,h.2.1,sig]

private noncomputable def tilt (hk : Probe N M K) : Model G (fun _ => Colors n m) where
  cpt i w v := (wide M).cpt i w v * (1 + marked N K i (Function.update w i v) / 2)
  local_ i w z e := by
    funext v
    rw [(wide M).local_ _ _ _ e,marked_local N hk.loc i _ (Function.update z i v) (by
      intro j hj
      by_cases a : j = i
      · simp [a]
      rw [Function.update_of_ne a, Function.update_of_ne a,e j ((mem_insert.mp hj).resolve_left a)])]
  pos i w v := mul_pos ((wide M).pos _ _ _) (by
    linarith only [marked_bound N hk.bound i (Function.update w i v)])
  norm i w := by
    simp only [mul_add,mul_one,← mul_div_assoc,sum_add_distrib,← sum_div,
      marked_norm N hk,(wide M).norm,zero_div,add_zero]

private theorem flipProduct (K : Fin n → Row n m → ℝ) (h : S ⊆ N.H) {i : Fin n} {j : Pair n}
    (he : (i,j) ∈ N.E) (cut : ¬ (j.1 ∈ S ↔ j.2 ∈ S)) (z : Scene n m) :
    (∏ k ∈ S, marked N K k (reverseBit z i j) / 2) =
      -(∏ k ∈ S, marked N K k z / 2) := by
  have r := reverse_prop z i j
  rw [prod_div_distrib,prod_div_distrib,markedProd N K h,markedProd N K h,r.2.1,
    sign_cut (bit' := tint ∘ reverseBit z i j) (bit := tint ∘ z) S he cut r.2.2.1 r.2.2.2]
  ring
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

private noncomputable def fixedLaw (M : Net G m) (D : Finset (Fin n)) (x : Row n m)
    (i : Fin n) (w : Row n m) (v : Fin m) :=
  if i ∈ D then (if v = x i then (1:ℝ) else 0) else M.cpt i w v

private theorem lawProd (M : Net G m) (D : Finset (Fin n)) (x w : Row n m) :
    M.doJoint D x w = ∏ i, fixedLaw M D x i w (w i) := by
  unfold Model.doJoint fixedLaw
  rw [← prod_sdiff (subset_univ D)]
  have e : (∏ i ∈ univ \ D, (if i ∈ D then (if w i = x i then 1 else 0)
      else M.cpt i w (w i))) = ∏ i ∈ univ \ D, M.cpt i w (w i) :=
    prod_congr rfl (fun _ hi => ite_eq_right (mem_sdiff.mp hi).2)
  rw [e]
  split
  next h =>
    rw [prod_eq_one (f := fun i => if i ∈ D then (if w i = x i then (1:ℝ) else 0)
          else M.cpt i w (w i)) (s := D) (fun i hi => by simp [hi,h i hi]),mul_one]
  next h =>
    push Not at h
    obtain ⟨i,hi,ne⟩ := h
    rw [prod_eq_zero hi (by simp [hi,ne]),mul_zero]

private noncomputable def partialTilt (hk : Probe N M K) (W : Finset (Fin n)) :
    Model G (fun _ => Colors n m) where
  cpt i := if i ∈ W then (tilt N hk).cpt i else (wide M).cpt i
  local_ i w w' e := by split <;> exact Model.local_ _ _ _ _ e
  pos i w v := by split <;> exact Model.pos _ _ _ _
  norm i w := by split; exact (tilt N hk).norm i w; exact (wide M).norm i w

private theorem partialLaw (hk : Probe N M K) (W D : Finset (Fin n)) (x w : Scene n m) :
    (partialTilt N hk W).doJoint D x w = (wide M).doJoint D x w *
      ∏ i ∈ (N.H ∩ W) \ D, (1 + marked N K i w / 2) := by
  rw [lawProd,lawProd]
  let S := (N.H ∩ W) \ D
  have eq : (∏ i ∈ S, (1 + marked N K i w / 2)) =
      ∏ i, if i ∈ S then (1 + marked N K i w / 2) else 1 := by
    rw [prod_ite_mem,univ_inter]
  rw [eq,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hd : i ∈ D
  · simp [fixedLaw,hd,S]
  by_cases hw : i ∈ W
  · by_cases hh : i ∈ N.H
    · simp [fixedLaw,hd,S,partialTilt,hw,hh,tilt]
    simp [fixedLaw,hd,S,partialTilt,hw,hh,tilt,marked]
  simp [fixedLaw,hd,S,partialTilt,hw]

private theorem existsPatch (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (crossing : Crossing G (R 2) (R 3) y) :
    Nonempty (Patch G (R 2) (R 3) t y) := by
  classical
  let W := zone G (R 2) (R 3) y t
  let Cl (H : Finset (Fin n)) := ∀ i ∈ W, ∀ j ∈ G i, j ∈ H ↔ i ∈ H
  have here : W.Nonempty := by
    obtain ⟨j,e,f⟩ := crossing
    exact ⟨j,inside (activeOf e f)⟩
  let T := W.powerset.filter fun H => H.Nonempty ∧ Cl H
  have hw : W ∈ T := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,here,
    fun _ hi _ hj => iff_of_true (zoneUp hi hj) hi⟩
  obtain ⟨J,hj,mn⟩ := T.exists_min_image Finset.card ⟨W,hw⟩
  obtain ⟨s,ne,cl⟩ := mem_filter.mp hj
  have sub := mem_powerset.mp s
  let E := univ.filter fun e : Wire n => e.1 = e.2.1 ∧ e.2.2 ∈ J ∧ e.1 ∈ G e.2.2
  have edges {u i} (hi : i ∈ J) (hu : u ∈ G i) : (u,u,i) ∈ E :=
    mem_filter.mpr ⟨mem_univ _,rfl,hi,hu⟩
  have tips {i} (hi : i ∈ J) : LastIn G J i ↔ LastIn G W i :=
    ⟨fun h => ⟨sub hi,fun j hj e => h.2 j ((cl _ hj _ e).mp hi) e⟩,
     fun h => ⟨hi,fun j hj => h.2 j (sub hj)⟩⟩
  have closed {D Z : Finset (Fin n)} (d : D ⊆ J)
      (no : ¬ ∃ e ∈ E, e.1 ∉ Z ∧ ¬ (e.2.1 ∈ D ↔ e.2.2 ∈ D)) :
      ClosedZone G W Z (· ∈ D) := by
    intro i hi j he out
    by_cases a : i ∈ J
    · exact (by_contra fun f => no ⟨(j,j,i),edges a he,out,fun m => f m.symm⟩)
    exact iff_of_false (fun h => a (d h)) (fun h => a ((cl _ hi _ he).mp (d h)))
  obtain ⟨_,_,tb,ya,_,ab⟩ := apart hr
  refine ⟨⟨J,E,ne,?_,?_,?_,?_,?_⟩⟩
  · rintro ⟨u,i,j⟩ he
    obtain ⟨_,eq,h,e⟩ := mem_filter.mp he
    change u = i at eq
    subst u
    obtain ⟨r,rk⟩ := hG
    exact ⟨(cl _ (sub h) _ e).mpr h,h,fun a => (ne_of_lt (rk _ _ e)) (congrArg r a),
      mem_insert_self _ _,mem_insert_of_mem e⟩
  · intro D d nd neq
    by_contra no
    have c := closed (Z := ∅) d (by rintro ⟨e,h,_,f⟩; exact no ⟨e,h,f⟩)
    exact (not_lt_of_ge (mn D (mem_filter.mpr ⟨mem_powerset.mpr (d.trans sub), nd,
      fun i hi j he => (c i hi j he (notMem_empty _)).symm⟩)))
        (card_lt_card (ssubset_of_subset_of_ne d neq))
  · intro i hi nt
    by_contra no
    exact nt ⟨hi,fun j hj e => no ⟨j,edges hj e,e⟩⟩
  · intro i lt
    exact (zoneLast ((tips lt.1).mp lt)).imp (fun a => ⟨a.1,a.2.1⟩) (fun a => ⟨a.1,a.2.1⟩)
  · rintro Z z D d ⟨i,hi,ti⟩ one
    by_contra no
    have c := closed d no
    have h := zoneLast ((tips (d hi)).mp ti)
    rcases z with rfl|rfl
    · have a := h.resolve_right (fun b => disjoint_left.mp ab (one _ hi ti) b.1)
      obtain ⟨j,hj,lt,g⟩ := escapeZone hG ab tb red.2 (fun _ a b c => rightContact hr hv a b c hG)
        (fun _ => rightEnd hG hr hv) (shieldA hG hr hv) _ c a.2 hi
      exact disjoint_right.mp ab hj (one j g ((tips (d g)).mpr lt))
    · have b := h.resolve_left (fun a => disjoint_right.mp ab (one _ hi ti) a.1)
      unfold W at c
      rw [zone_flip] at c
      obtain ⟨j,hj,lt,g⟩ := escapeZone hG ab.symm ya red.1 (fun _ => leftContact hG hr hv)
        (fun _ => leftEnd hG hr hv) (shieldB hG hr hv) _ c b.2 hi
      rw [zone_flip] at lt
      exact disjoint_left.mp ab hj (one j g ((tips (d g)).mpr lt))

end Perturbation

section Signs
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n}
  {A B S : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
  (N : Patch G A B t y) {M : Net G m} {K : Fin n → Row n m → ℝ}

-- The test at i is centered even when the other tests are present.
-- This condition will be achieved on a separate coordinate for each i.
private def Balanced (M : Net G m) (K : Fin n → Row n m → ℝ) (i : Fin n) :=
  ∀ T : Finset (Fin n), i ∈ T → ∀ D : Finset (Fin n), i ∉ D →
    ∀ x z : Row n m, ∑ v, M.doJoint D x (Function.update z i v) *
      ∏ j ∈ T, K j (Function.update z i v) = 0

private structure Checks (M : Net G m) (K : Fin n → Row n m → ℝ) : Prop extends Probe N M K where
  flat : ∀ i ∈ N.H, ¬ LastIn G N.H i → ∀ w, K i w = 1
  bal : ∀ i, LastIn G N.H i → Balanced M K i

private theorem balancedZero {i v : Fin n} (bal : Balanced M K i)
    {T Z D : Finset (Fin n)} (it : i ∈ T) (iz : i ∉ Z) (id : i ∉ D) (iv : i ≠ v)
    (x z : Row n m) (g : Fin m → ℝ) :
    marg (fun w => g (w v) * M.doJoint D x w * ∏ j ∈ T, K j w) Z z = 0 := by
  let f (w : Row n m) := g (w v) * M.doJoint D x w * ∏ j ∈ T, K j w
  have e : marg f Z z = ∑ w ∈ off (insert i (Zᶜ.erase i)) z, f w := by
    rw [insert_erase (mem_compl.mpr iz)]
    simp [off,marg]
  change marg f Z z = 0
  rw [e,sum_off_insert (notMem_erase _ _)]
  apply sum_eq_zero
  intro w _
  simp only [f,Function.update_of_ne iv.symm,mul_assoc,← mul_sum,bal T it D id x w,mul_zero]

private noncomputable def tagOf (z : Scene n m) (i : Fin n) := ((paint n m).symm (z i)).2

private theorem splitZero (Z : Finset (Fin n)) (z : Scene n m) (F : Row n m → ℝ)
    (f : Scene n m → ℝ) (h : marg F Z (core ∘ z) = 0)
    (e : ∀ w w', tagOf w = tagOf w' → f w = f w') :
    (∑ w ∈ agree Z z, F (core ∘ w) * f w) = 0 := by
  classical
  let pack (a : Row n m) (b : Fin n → Shade n) (i : Fin n) := paint n m (a i,b i)
  let C := univ.filter fun b : Fin n → Shade n => ∀ i ∈ Z, b i = tagOf z i
  have a : ∑ b ∈ C, ∑ u ∈ agree Z (core ∘ z), F u * f (pack (core ∘ z) b) = 0 := by
    rw [marg_eq_agree] at h
    simp only [← sum_mul,h,zero_mul,sum_const_zero]
  rw [← a,← sum_product']
  apply sum_nbij' (fun w => (tagOf w,core ∘ w)) (fun p => pack p.2 p.1)
  · intro w hw
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_agree.mpr ?_⟩
    · intro i hi; simp only [tagOf,mem_agree.mp hw i hi]
    intro i hi; simp only [Function.comp_apply,mem_agree.mp hw i hi]
  · rintro ⟨b,u⟩ h
    obtain ⟨hb,hu⟩ := mem_product.mp h
    have eb : ∀ i ∈ Z, b i = tagOf z i := (mem_filter.mp hb).2
    apply mem_agree.mpr
    intro i hi
    have eu : u i = core (z i) := mem_agree.mp hu i hi
    simp only [pack,eu,eb i hi,core,tagOf,Prod.mk.eta,Equiv.apply_symm_apply]
  · intro w _; funext i; simp [tagOf,core,pack]
  · rintro ⟨b,u⟩ _
    apply Prod.ext <;> funext i <;> simp [tagOf,core,pack]
  · intro w _
    congr 1
    exact e _ _ (by funext i; simp [tagOf,pack])

private theorem wideFactor (D : Finset (Fin n)) (x : Scene n m) (M : Net G m) :
    ∃ f : Scene n m → ℝ, (∀ w w', tagOf w = tagOf w' → f w = f w') ∧
    ∀ w, (wide M).doJoint D x w = M.doJoint D (core ∘ x) (core ∘ w) * f w := by
  classical
  let f (w : Scene n m) := ∏ j, if j ∈ D then
    (if tagOf w j = tagOf x j then (1:ℝ) else 0) else 1 / (Fintype.card (Shade n):ℝ)
  refine ⟨f,by intro w w' h; unfold f; rw [h],?_⟩
  intro w
  rw [lawProd,lawProd]
  unfold f
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  have eq : w j = x j ↔ core (w j) = core (x j) ∧ tagOf w j = tagOf x j := by
    rw [← (paint n m).symm.injective.eq_iff,Prod.ext_iff]; rfl
  by_cases a : j ∈ D
  · simp only [fixedLaw,a,ite_true,Function.comp_apply,eq,ite_and]
    split_ifs <;> simp
  simp [fixedLaw,a,wide,div_eq_mul_inv]

private theorem zeroTerm {T Z D : Finset (Fin n)} (sub : T ⊆ N.H)
    (x z : Scene n m) (v : Fin n) (g : Fin m → ℝ)
    (h : marg (fun w => g (w v) * M.doJoint D (core ∘ x) w * ∏ j ∈ T, K j w)
      Z (core ∘ z) = 0) :
    ∑ w ∈ agree Z z, g (core (w v)) * (wide M).doJoint D x w *
      (∏ i ∈ T, marked N K i w / 2) = 0 := by
  obtain ⟨f,hf,mf⟩ := wideFactor D x M
  let R (w : Scene n m) := f w * (∏ i ∈ T, signs N.E (tint ∘ w) i) / 2^T.card
  have e (w w' : Scene n m) (eq : tagOf w = tagOf w') : R w = R w' := by
    have u : tint ∘ w = tint ∘ w' := by
      funext i j
      simp only [Function.comp_apply,tint,show ((paint n m).symm (w i)).2 =
        ((paint n m).symm (w' i)).2 from congrFun eq i]
    unfold R; rw [u,hf _ _ eq]
  refine Eq.trans ?_ (splitZero Z z _ R h e)
  apply sum_congr rfl
  intro w _
  rw [mf,prod_div_distrib,prod_const,markedProd N K sub]
  unfold R
  simp only [Function.comp_apply]
  ring

private theorem shiftedLaw (hk : Probe N M K) (D : Finset (Fin n)) (x w : Scene n m) :
    (tilt N hk).doJoint D x w = (wide M).doJoint D x w *
      ∏ i ∈ N.H \ D, (1 + marked N K i w / 2) := by
  have h := partialLaw N hk univ D x w
  rw [inter_univ] at h
  rw [← h,lawProd,lawProd]
  apply prod_congr rfl
  intro i _
  simp [fixedLaw,partialTilt]

private theorem zeroCut {T Z D : Finset (Fin n)} (s : T ⊆ N.H)
    (M : Net G m) (K : Fin n → Row n m → ℝ)
    (x z : Scene n m) (v : Fin n) (g : Fin m → ℝ)
    (cut : ∃ e ∈ N.E, e.1 ∉ Z ∧ e.1 ∉ D ∧ ¬ (e.2.1 ∈ T ↔ e.2.2 ∈ T)) :
    ∑ w ∈ agree Z z, g (core (w v)) * (wide M).doJoint D x w *
      (∏ i ∈ T, marked N K i w / 2) = 0 := by
  let P (w : Scene n m) := g (core (w v)) * (wide M).doJoint D x w
  obtain ⟨⟨i,j⟩,he,iz,di,cr⟩ := cut
  change ∑ w ∈ agree Z z, P w * (∏ i ∈ T, marked N K i w / 2) = 0
  apply vanish _ _ (fun w => reverseBit w i j) (fun w => (reverse_prop w i j).1)
  · intro w hw
    exact mem_agree.mpr fun k h => (Function.update_of_ne (ne_of_mem_of_not_mem h iz) _ _).trans
      (mem_agree.mp hw _ h)
  intro w
  have r := reverse_prop w i j
  have ew : P (reverseBit w i j) = P w := by
    have eg : ∀ a, core (reverseBit w i j a) = core (w a) := fun a => congrFun r.2.1 a
    have test : (∀ k ∈ D, reverseBit w i j k = x k) ↔ (∀ k ∈ D, w k = x k) :=
      forall₂_congr fun k h => by rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem h di)]
    simp only [P,Model.doJoint,test,wide,eg,r.2.1]
    split_ifs <;> rfl
  rw [ew,flipProduct N K s he cr,mul_neg]

-- Expand the perturbation over subsets of families. A term containing
-- a terminal outside Z sums to zero by centering. If all its terminals
-- are in Z, a sign outside Z changes its sign. For terms with no
-- terminals, the test is constant and the centered regression suffices.
private theorem tiltDiff (hk : Checks N M K)
    (Z D : Finset (Fin n)) (v : Fin n) (g : Fin m → ℝ) (x z : Scene n m)
    (hv : v ∉ A ∧ v ∉ B)
    (condZ : Z = ∅ ∨ ((Z = A ∨ Z = B) ∧ D = ∅ ∧
      marg (fun w => g (w v) * M.joint w) Z (core ∘ z) = 0))
    (hG : Acyclic G) :
    marg (fun w => g (core (w v)) * (tilt N hk.toProbe).doJoint D x w) Z z =
    marg (fun w => g (core (w v)) * (wide M).doJoint D x w) Z z := by
  rw [marg_eq_agree,marg_eq_agree]
  let J := N.H \ D
  let P (w : Scene n m) := g (core (w v)) * (wide M).doJoint D x w
  have e (w : Scene n m) : g (core (w v)) * (tilt N hk.toProbe).doJoint D x w =
      ∑ T ∈ J.powerset, P w * ∏ i ∈ T, marked N K i w / 2 := by
    rw [← mul_sum,← prod_one_add,shiftedLaw N hk.toProbe,← mul_assoc]
  simp only [e]
  rw [sum_comm,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset J))]
  · simp [P]
  intro T hT ne
  have sub := mem_powerset.mp hT
  have s : T ⊆ N.H := sub.trans sdiff_subset
  by_cases out : ∃ i ∈ T, LastIn G N.H i ∧ i ∉ Z
  · obtain ⟨i,hi,lt,iz⟩ := out
    have iv : i ≠ v := by
      intro eq
      exact (N.tips i lt).elim (fun a => hv.1 (eq ▸ a.1)) (fun b => hv.2 (eq ▸ b.1))
    exact zeroTerm N s x z v g (balancedZero (hk.bal i lt) hi iz (mem_sdiff.mp (sub hi)).2 iv _ _ g)
  have all (i) (hi : i ∈ T) (lt : LastIn G N.H i) : i ∈ Z :=
    by_contra fun o => out ⟨i,hi,lt,o⟩
  rcases condZ with rfl|⟨hZ,rfl,ex⟩
  · obtain ⟨r,rank⟩ := hG
    obtain ⟨i,hi,hmax⟩ := T.exists_max_image r (ne_empty_iff_nonempty.mp ne)
    obtain ⟨j,hj,he⟩ := N.down i (s hi) (fun a => notMem_empty _ (all _ hi a))
    exact zeroCut N s M K x z v g ⟨(i,i,j),hj,notMem_empty _,(mem_sdiff.mp (sub hi)).2,
      fun h => not_lt_of_ge (hmax j (h.mp hi)) (rank j i he)⟩
  by_cases lt : ∃ i ∈ T, LastIn G N.H i
  · obtain ⟨e,he,ez,cr⟩ := N.hidden Z hZ T s lt all
    exact zeroCut N s M K x z v g ⟨e,he,ez,notMem_empty _,cr⟩
  have flat (w) : ∏ j ∈ T, K j w = 1 := prod_eq_one fun j hj =>
    hk.flat j (s hj) (fun a => lt ⟨j,hj,a⟩) w
  apply zeroTerm N s
  simp only [Model.doJoint_empty,flat,mul_one,ex]

private theorem regTilt (hG : Acyclic G) (hk : Checks N M K)
    {Z : Finset (Fin n)} {v : Fin n} (h : Z = A ∨ Z = B)
    (hv : v ∉ A ∧ v ∉ B) (g : Fin m → ℝ) (z : Scene n m) :
    expectAt (tilt N hk.toProbe).joint Z v (g ∘ core) z = expectAt M.joint Z v g (core ∘ z) ∧
    expectAt (wide M).joint Z v (g ∘ core) z = expectAt M.joint Z v g (core ∘ z) := by
  let d := expectAt M.joint Z v g (core ∘ z)
  have center {k : ℕ} (U : Net G k) (f : Fin k → ℝ) (x : Row n k) :
      expectAt U.joint Z v f x = d ↔
      marg (fun w => (f (w v) - d) * U.joint w) Z x = 0 := by
    rw [expectAt,div_eq_iff (positive_margin U _ _).ne',← sub_eq_zero]
    simp only [marg,sub_mul,sum_sub_distrib,mul_sum]
  have wh : expectAt (wide M).joint Z v (g ∘ core) z = d := by
    unfold d
    have a := wide_marg M Z z (fun w => g (w v))
    have b := wide_marg M Z z (fun _ => 1)
    simp only [mul_one] at b
    have ne : (tagSet Z).card / (Fintype.card (Shade n) : ℝ)^n ≠ 0 := by
      intro hs
      rw [hs,zero_mul] at b
      exact (positive_margin _ _ _).ne' b
    unfold expectAt
    simp only [Function.comp_apply,mul_comm (g _) _] at a ⊢
    rw [a,b,mul_div_mul_left _ _ ne]
  refine ⟨(center _ _ _).mpr ?_,wh⟩
  have e := tiltDiff N hk Z ∅ v (fun u => g u - d) z z hv
    (.inr ⟨h,rfl,(center M g _).mp rfl⟩) hG
  simp only [Model.doJoint_empty] at e
  exact e.trans ((center _ _ _).mp wh)

private theorem doTilt (hG : Acyclic G) (hk : Checks N M K) (hy : y ∉ A ∧ y ∉ B)
    (g : Fin m → ℝ) (z : Scene n m) :
    (∑ w, g (core (w y)) * (tilt N hk.toProbe).doJoint {t} z w) =
    (∑ w, g (core (w y)) * (wide M).doJoint {t} z w) := by
  simpa only [marg_empty] using tiltDiff N hk ∅ {t} y g z z hy (.inl rfl) hG
private theorem wideDo (M : Net G m) (g : Fin m → ℝ) {x z : Scene n m}
    (e : core (x t) = core (z t)) :
    (∑ w, g (core (w y)) * (wide M).doJoint {t} x w) =
    (∑ w, g (core (w y)) * (wide M).doJoint {t} z w) := by
  let P (w : Scene n m) :=
    g (core (w y)) * ∏ i ∈ univ \ {t}, (wide M).cpt i w (w i)
  have summ (x : Scene n m) :
      (∑ w, g (core (w y)) * (wide M).doJoint {t} x w) = marg P {t} x := by
    simp only [marg,sum_filter,Model.doJoint,P,mul_ite,mul_zero]
  rw [summ,summ,marg_eq_agree,marg_eq_agree]
  apply sum_nbij' (fun w => Function.update w t (z t)) (fun w => Function.update w t (x t))
  · intro w _; simp [agree]
  · intro w _; simp [agree]
  · intro w h
    rw [Function.update_idem,← mem_agree.mp h t (mem_singleton_self _),Function.update_eq_self]
  · intro w h
    rw [Function.update_idem,← mem_agree.mp h t (mem_singleton_self _),Function.update_eq_self]
  · intro w h
    have eq : core ∘ Function.update w t (z t) = core ∘ w := by
      rw [core_update,← e,← mem_agree.mp h t (mem_singleton_self _)]
      exact Function.update_eq_self _ _
    have ew (i) : core (Function.update w t (z t) i) = core (w i) := congrFun eq i
    simp only [P,wide,ew,eq]

private theorem targetTilt (hG : Acyclic G) (hk : Checks N M K) (ht : t ∉ A ∧ t ∉ B) (hy : y ∉ A ∧ y ∉ B)
    (f g : Fin m → ℝ) :
    mixedTarget (tilt N hk.toProbe) t y (f ∘ core) (g ∘ core) =
    mixedTarget (wide M) t y (f ∘ core) (g ∘ core) := by
  classical
  by_cases h : Nonempty (Scene n m)
  case neg =>
    have : IsEmpty (Scene n m) := ⟨fun z => h ⟨z⟩⟩
    simp [mixedTarget,Scene] at *
  obtain ⟨x⟩ := h
  let u (a : Fin m) : Scene n m := fun _ => paint n m (a,fun _ => false)
  let k (a : Fin m) := f a * ∑ w, g (core (w y)) * (wide M).doJoint {t} (u a) w
  have eq (z : Scene n m) : k (core (z t)) =
      f (core (z t)) * ∑ w, g (core (w y)) * (wide M).doJoint {t} z w := by
    unfold k
    rw [wideDo (t := t) (y := y) M g (x := u _) (z := z) (by simp [core,u])]
  have v := tiltDiff N hk ∅ ∅ t k x x ht (.inl rfl) hG
  simp only [Model.doJoint_empty] at v
  rw [marg_empty,marg_empty] at v
  simp only [eq] at v
  simp only [mixedTarget,Function.comp_apply,doTilt N hG hk hy g]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using v

private theorem patchIdentity (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Patch G (R 2) (R 3) t y) (hk : Checks N M K) (f g : Fin m → ℝ) :
    ∑ w, M.joint w * (expectAt M.joint (R 3) t f w * expectAt M.joint (R 2) y g w) *
      ∏ i ∈ N.H, K i w = 0 := by
  classical
  by_cases hm : Nonempty (Fin m)
  case neg =>
    have : IsEmpty (Row n m) := ⟨fun z => hm ⟨z t⟩⟩
    simp
  let x : Scene n m := fun _ => paint _ _ (Classical.choice hm,fun _ => false)
  let F₀ (w : Row n m) := expectAt M.joint (R 3) t f w * expectAt M.joint (R 2) y g w
  let P (w : Scene n m) := (wide M).joint w * F₀ (core ∘ w)
  have e : (∑ w, (tilt N hk.toProbe).joint w * F₀ (core ∘ w)) = ∑ w, P w := by
    obtain ⟨_,ta,tb,ya,yb,_⟩ := apart hr
    have hf := regTilt N hG hk (v := t) (Or.inr rfl) ⟨ta,tb⟩ f
    have hg := regTilt N hG hk (v := y) (Or.inl rfl) ⟨ya,yb⟩ g
    have e := (weightedValid hr hv (tilt N hk.toProbe) (f ∘ core) (g ∘ core)).trans
      ((targetTilt N hG hk ⟨ta,tb⟩ ⟨ya,yb⟩ f g).trans (weightedValid hr hv (wide M) (f ∘ core) (g ∘ core)).symm)
    simp only [(fun w => (hf w).1),(fun w => (hg w).1),(fun w => (hf w).2),(fun w => (hg w).2)] at e
    exact e
  let val (S : Finset (Fin n)) := ∑ w, P w * ∏ i ∈ S, marked N K i w / 2
  have je (w : Scene n m) :
      (tilt N hk.toProbe).joint w * F₀ (core ∘ w) =
      ∑ S ∈ N.H.powerset, P w * ∏ i ∈ S, marked N K i w / 2 := by
    rw [← mul_sum,← prod_one_add]
    have ph := partialLaw N hk.toProbe univ ∅ x w
    rw [Model.doJoint_empty,Model.doJoint_empty,inter_univ,sdiff_empty] at ph
    have a : (partialTilt N hk.toProbe univ).joint w = (tilt N hk.toProbe).joint w := by
      simp [Model.joint,partialTilt]
    rw [a] at ph
    rw [ph]
    unfold P; ring
  have hv₀ : ∑ S ∈ N.H.powerset, val S = val ∅ := by
    simp only [je] at e
    rw [sum_comm] at e
    simpa only [val,prod_empty,mul_one] using e
  have hn : N.H ∈ N.H.powerset.erase ∅ := mem_erase.mpr
    ⟨N.ne.ne_empty,mem_powerset.mpr Subset.rfl⟩
  have z : val N.H = 0 := by
    have hh : (∑ S ∈ N.H.powerset.erase ∅, val S) = 0 := by
      rw [← add_left_cancel_iff (a := val ∅), add_zero,
        add_sum_erase _ val (mem_powerset.mpr (empty_subset _))]
      exact hv₀
    rw [sum_eq_single_of_mem N.H hn] at hh
    · exact hh
    intro S hs ne
    obtain ⟨no,hS⟩ := mem_erase.mp hs
    have sub := mem_powerset.mp hS
    obtain ⟨⟨i,j⟩,he,cut⟩ := N.connected S sub (ne_empty_iff_nonempty.mp no) ne
    unfold val
    apply vanish _ _ (fun w => reverseBit w i j) (fun w => (reverse_prop w i j).1)
      (fun _ _ => mem_univ _)
    intro w
    have r := reverse_prop w i j
    have ew : P (reverseBit w i j) = P w := by
      have eg : ∀ a, core (reverseBit w i j a) = core (w a) := fun a => congrFun r.2.1 a
      simp only [P,Model.joint,wide,eg,r.2.1]
    rw [ew,flipProduct N K sub he cut,mul_neg]
  have all (w : Scene n m) :
      (∏ i ∈ N.H, marked N K i w) = ∏ i ∈ N.H, K i (core ∘ w) := by
    rw [markedProd N K Subset.rfl,signs_prod]
    have one (e) (he : e ∈ N.E) :
        (if e.2.1 ∈ N.H then (tint ∘ w) e.1 e.2 else 1) *
        (if e.2.2 ∈ N.H then (tint ∘ w) e.1 e.2 else 1) = 1 := by
      rw [ite_eq_left (N.edge e he).1,ite_eq_left (N.edge e he).2.1]
      unfold Function.comp tint; split <;> norm_num
    rw [prod_eq_one one,mul_one]
  let Q (w : Row n m) := F₀ w * ∏ i ∈ N.H, K i w
  have a := wide_marg M ∅ x Q
  have b := wide_marg M ∅ x (fun _ => 1)
  simp only [mul_one] at b
  have c : (tagSet (∅ : Finset (Fin n))).card / (Fintype.card (Shade n) : ℝ)^n ≠ 0 := by
    intro h
    rw [h,zero_mul] at b
    exact (positive_margin _ _ _).ne' b
  rw [marg_empty,marg_empty] at a
  have eq : val N.H =
      (∑ w, (wide M).joint w * Q (core ∘ w)) / 2 ^ N.H.card := by
    unfold val
    rw [sum_div]
    apply sum_congr rfl
    intro w _
    rw [prod_div_distrib,all,prod_const,← mul_div_assoc]
    unfold P Q; rw [mul_assoc]
  rw [eq,a] at z
  have d := (mul_eq_zero.mp ((div_eq_zero_iff.mp z).resolve_right
    (pow_ne_zero _ (by norm_num : (2:ℝ) ≠ 0)))).resolve_left c
  simpa only [Q,F₀,← mul_assoc] using d
end Signs

section Tensor
variable {n m : ℕ} {G : Graph (Fin n)} {A B : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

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

private noncomputable def paired (f : Fin m → ℝ) (g : Fin k → ℝ) (v : Zip m k) :=
  f ((zipVal m k).symm v).1 * g ((zipVal m k).symm v).2

private theorem pair_val (P Q : Test G) (w : Fin n → Zip P.k Q.k) :
    (pairTest P Q).M.joint w = P.M.joint (fstV w) * Q.M.joint (sndV w) := by
  simp only [Model.joint,prod_mul_distrib,fstV,sndV]

private theorem zipReg (P Q : Test G) (S : Finset (Fin n)) (v : Fin n)
    (f : Fin P.k → ℝ) (g : Fin Q.k → ℝ) (w : Fin n → Zip P.k Q.k) :
    expectAt (pairTest P Q).M.joint S v (paired f g) w =
    expectAt P.M.joint S v f (fstV w) * expectAt Q.M.joint S v g (sndV w) := by
  unfold expectAt
  rw [div_mul_div_comm,← zipSum,← zipSum]
  congr 2
  · funext z
    rw [pair_val]; simp only [paired,fstV,sndV]; ring
  · exact funext (pair_val P Q)

private noncomputable def moment (H A B : Finset (Fin n)) (t y : Fin n) (P : Test G)
    (f g : Fin P.k → ℝ) :=
  ∑ w, P.M.joint w * (expectAt P.M.joint B t f w * expectAt P.M.joint A y g w) *
    ∏ i ∈ H, P.K i w

private theorem pair_moment (P Q : Test G) (H : Finset (Fin n))
    (f g : Fin P.k → ℝ) (u v : Fin Q.k → ℝ) :
    moment H A B t y (pairTest P Q) (paired f u) (paired g v) =
      moment H A B t y P f g * moment H A B t y Q u v := by
  unfold moment
  rw [← marg_empty _ (zipV P.x Q.x),← marg_empty _ P.x,← marg_empty _ Q.x]
  conv_rhs =>
    rw [← fz P.x Q.x]
    arg 2
    rw [← sz P.x Q.x]
  rw [← zipSum]
  refine congrArg (fun p => marg p ∅ (zipV P.x Q.x)) (funext fun z => ?_)
  rw [pair_val,zipReg,zipReg]
  simp only [prod_mul_distrib]
  ring

private theorem pair_do (P Q : Test G) (D : Finset (Fin n)) (x w : Fin n → Zip P.k Q.k) :
    (pairTest P Q).M.doJoint D x w =
      P.M.doJoint D (fstV x) (fstV w) * Q.M.doJoint D (sndV x) (sndV w) := by
  rw [lawProd,lawProd,lawProd,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases e : j ∈ D
  · have eq : w j = x j ↔ fstV w j = fstV x j ∧ sndV w j = sndV x j := by
      rw [← (zipVal P.k Q.k).symm.injective.eq_iff,Prod.ext_iff]; rfl
    simp only [fixedLaw,e,ite_true,eq,ite_and]
    split_ifs <;> simp
  simp only [fixedLaw,e,ite_false]; rfl

private theorem pair_bal (P Q : Test G) (a)
    (h : Balanced P.M P.K a ∨ Balanced Q.M Q.K a) :
    Balanced (pairTest P Q).M (pairTest P Q).K a := by
  intro T ht D hd x z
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
  let F (U : Test G) (u w : Vec n U.k) (v : Fin U.k) :=
    U.M.doJoint D u (Function.update w a v) *
      ∏ j ∈ T, U.K j (Function.update w a v)
  refine Eq.trans ?_ ((zipOne (F P (fstV x) (fstV z)) (F Q (sndV x) (sndV z))).trans ?_)
  · apply sum_congr rfl
    intro v _
    rw [pair_do]
    simp only [F,ef,eg,prod_mul_distrib]
    ring
  rcases h with h|h
  · exact mul_eq_zero_of_left (h T ht D hd _ _) _
  · exact mul_eq_zero_of_right _ (h T ht D hd _ _)

private def ProperAt (P : Test G) (i : Fin n) := Center P i ∧ Balanced P.M P.K i

private def SingleTest (P : Test G) (i : Fin n) :=
  ProperAt P i ∧ ∀ j, j ≠ i → ∀ w, P.K j w = 1

private def Quiet (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t y i : Fin n) :=
  ∀ (P : Test G) (f g : Fin P.k → ℝ), SingleTest P i → moment H A B t y P f g = 0

private theorem quietTip (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Patch G (R 2) (R 3) t y) :
    ∃ i, LastIn G N.H i ∧ Quiet G N.H (R 2) (R 3) t y i := by
  classical
  by_contra hn
  let S := N.H.filter (LastIn G N.H)
  have work (D : Finset (Fin n)) (hD : D ⊆ S) :
      ∃ (P : Test G) (f g : Fin P.k → ℝ), (∀ i ∈ D, ProperAt P i) ∧
        (∀ j ∉ D, ∀ w, P.K j w = 1) ∧ moment N.H (R 2) (R 3) t y P f g ≠ 0 := by
    induction D using Finset.induction_on with
    | empty =>
      let M : Net G 2 := SetTools.Binary.fair G
      let P : Test G := ⟨2,M,fun _ => 0,fun _ _ => 1,fun _ _ _ _ => rfl,by simp⟩
      refine ⟨P,fun _ => 1,fun _ => 1,by simp,by intros; rfl,?_⟩
      have e (A : Finset (Fin n)) (u : Fin n) (w : Vec n P.k) :
          expectAt P.M.joint A u (fun _ => 1) w = 1 := by
        simp only [expectAt,one_mul,div_self (positive_margin _ _ _).ne']
      have a := positive_margin P.M ∅ P.x
      rw [marg_empty] at a
      simp only [moment,e,P,prod_const_one,mul_one]; exact a.ne'
    | @insert i D _ ih =>
      obtain ⟨P,f,g,ch,fl,m⟩ := ih ((subset_insert _ _).trans hD)
      obtain ⟨_,he⟩ := mem_filter.mp (hD (mem_insert_self _ _))
      have nq : ¬ Quiet G N.H (R 2) (R 3) t y i := fun q => hn ⟨i,he,q⟩
      unfold Quiet at nq
      push Not at nq
      obtain ⟨Q,u,v,cq,hq⟩ := nq
      refine ⟨pairTest P Q,paired f u,paired g v,?_,?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|h
        · exact ⟨pair_center _ _ _ (.inr cq.1.1),pair_bal _ _ _ (.inr cq.1.2)⟩
        · exact ⟨pair_center _ _ _ (.inl (ch _ h).1),pair_bal _ _ _ (.inl (ch _ h).2)⟩
      · intro j hj w
        rw [mem_insert,not_or] at hj
        simp only [fl _ hj.2,cq.2 _ hj.1,one_mul]
      rw [pair_moment]; exact mul_ne_zero m hq
  obtain ⟨P,f,g,ch,fl,m⟩ := work S Subset.rfl
  have ck (i) (hi : LastIn G N.H i) := ch i (mem_filter.mpr ⟨hi.1,hi⟩)
  have o (i) (hi : i ∈ N.H) (he : ∀ e ∈ N.E, e.1 = i → e.2.1 ≠ i ∧ e.2.2 ≠ i) :
      LastIn G N.H i := by
    by_contra h
    obtain ⟨j,hj,_⟩ := N.down i hi h
    exact (he _ hj rfl).1 rfl
  exact m (patchIdentity hG hr hv N (M := P.M) (K := P.K)
    ⟨⟨P.loc,P.bd,fun i hi he => (ck i (o i hi he)).1⟩,
      fun i _ e => fl _ (fun h => e (mem_filter.mp h).2),fun i h => (ck i h).2⟩ f g)

private theorem sinkSingle (P : Test G) (i : Fin n) (sink : ∀ j, i ∉ G j)
    (cen : Center P i) (fl : ∀ j, j ≠ i → ∀ w, P.K j w = 1) : SingleTest P i := by
  refine ⟨⟨cen,?_⟩,fl⟩
  intro T ht D hd x z
  let R := ∏ j ∈ univ.erase i, fixedLaw P.M D x j z (z j)
  have e (v) : P.M.doJoint D x (Function.update z i v) *
        (∏ j ∈ T, P.K j (Function.update z i v)) =
      (P.M.cpt i z v * P.K i (Function.update z i v)) * R := by
    rw [prod_eq_single_of_mem i ht (fun j _ h => fl _ h _),lawProd,
      ← mul_prod_erase _ _ (mem_univ i),mul_right_comm]
    have eq (j) : P.M.cpt j (Function.update z i v) = P.M.cpt j z :=
      P.M.local_ _ _ _ fun k hk => Function.update_of_ne (ne_of_mem_of_not_mem hk (sink j)) _ _
    congr 1
    · simp [fixedLaw,hd,eq]
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_erase hj),fixedLaw,fixedLaw,eq]
  simp only [e,← sum_mul,show ∑ v, P.M.cpt i z v * P.K i (Function.update z i v) = 0 from cen z,zero_mul]

private theorem quietSub {U : Graph (Fin n)} (sub : U.Sub G)
    {H : Finset (Fin n)} {i : Fin n} (h : Quiet G H A B t y i) : Quiet U H A B t y i := by
  intro P f g ok
  let Q : Test G := ⟨P.k,P.M.lift sub,P.x,P.K,fun j w z e =>
    P.loc _ _ _ (fun k hk => e k ((insert_subset_insert j (sub j)) hk)),P.bd⟩
  exact h Q f g ok
end Tensor

section Stable
open SetTools.Binary
variable {n : ℕ} {G : Graph (Fin n)} {A B L J : Finset (Fin n)} {i t y : Fin n}

-- Stability means that changing just row i in the marginal of A
-- leaves the average of the old outcome regression unchanged.
private def Stable (G : Graph (Fin n)) (A : Finset (Fin n)) (y i : Fin n) :=
  ∀ M N : Net G 2, (∀ j, j ≠ i → M.cpt j = N.cpt j) →
    ∑ w, (if w y = 0 then M.joint w else 0) *
      (marg N.joint A w / marg M.joint A w) = mass M.joint {y}

private theorem momentStable (hG : Acyclic G) (sink : ∀ j, i ∉ G j) (hi : i ∈ J)
    (mu : ∀ P : Test G, SingleTest P i →
      ∑ w, P.M.joint w * expectAt P.M.joint A y
        (fun v => if v.val = 0 then 1 else 0) w * ∏ j ∈ J, P.K j w = 0) :
    Stable G A y i := by
  classical
  intro M N mn
  let k (w : Vec n 2) := N.cpt i w (w i) / M.cpt i w (w i) - 1
  obtain ⟨z,_,hz⟩ := univ.exists_max_image (fun w => |k w|) ⟨nil _,mem_univ _⟩
  let c := |k z| + 1
  have cp : 0 < c := by unfold c; positivity
  let P : Test G := {
    k := 2, M := M, x := z
    K := fun j w => if j = i then k w / c else 1
    loc := by
      intro j w u h
      by_cases e : j = i
      · subst j
        have p := fun a (ha : a ∈ G i) => h a (mem_insert_of_mem ha)
        simp only [k,M.local_ _ _ _ p,N.local_ _ _ _ p,h _ (mem_insert_self _ _)]
      simp [e]
    bd := by
      intro j w
      split
      · rw [abs_div,abs_of_pos cp,div_le_iff₀ cp,one_mul]
        exact (hz w (mem_univ _)).trans (le_add_of_nonneg_right zero_le_one)
      simp }
  have center : Center P i := by
    intro w
    have eq (v : Fin 2) :
        M.cpt i w v * P.K i (Function.update w i v) = (N.cpt i w v - M.cpt i w v) / c := by
      have e (j) (hj : j ∈ G i) : Function.update w i v j = w j := by
        apply Function.update_of_ne
        rintro rfl
        obtain ⟨r,hr⟩ := hG
        exact (lt_irrefl _ (hr _ _ hj))
      simp only [P,ite_true,k,M.local_ i _ _ e,N.local_ i _ _ e,Function.update_self]
      rw [← mul_div_assoc,mul_sub,mul_div_cancel₀ _ (M.pos _ _ _).ne',mul_one]
    change ∑ v, M.cpt i w v * P.K i (Function.update w i v) = 0
    rw [sum_congr rfl (fun v _ => eq v),← sum_div,sum_sub_distrib,N.norm,M.norm,sub_self,zero_div]
  let g (v : Fin 2) : ℝ := if v.val = 0 then 1 else 0
  let e := expectAt M.joint A y g
  have diff (w : Vec n 2) :
      M.joint w * e w * (∏ j ∈ J, P.K j w) = (N.joint w * e w - M.joint w * e w) / c := by
    have p : (∏ j ∈ J, P.K j w) = k w / c := by simp [P,prod_ite_eq',hi]
    have a : M.joint w * k w = N.joint w - M.joint w := by
      rw [decomp M i,decomp N i,show (∏ j ∈ univ.erase i, M.cpt j w (w j)) =
        ∏ j ∈ univ.erase i, N.cpt j w (w j) from
          prod_congr rfl (fun j hj => by rw [mn j (ne_of_mem_erase hj)])]
      unfold k
      rw [mul_right_comm,mul_sub,mul_div_cancel₀ _ (M.pos _ _ _).ne',mul_one,sub_mul]
    rw [p,← mul_div_assoc,mul_right_comm,a,sub_mul]
  have b : ∑ w, M.joint w * e w * (∏ j ∈ J, P.K j w) = 0 := mu P (sinkSingle P i sink center (by intro j hj w; simp [P,hj]))
  simp only [diff,← sum_div,sum_sub_distrib] at b
  have eq := sub_eq_zero.mp ((div_eq_zero_iff.mp b).resolve_right cp.ne')
  let f (w : Vec n 2) := if w y = 0 then M.joint w else 0
  have loop (O : Net G 2) :
      (∑ w, O.joint w * e w) =
        ∑ w, f w * (marg O.joint A w / marg M.joint A w) := by
    rw [← groupBy A z O.joint e (by
      intro w u h
      unfold e expectAt; rw [marg_congr _ _ h,marg_congr M.joint _ h]),
      ← groupBy A z f _ (by intro w u h; rw [marg_congr _ _ h,marg_congr M.joint _ h])]
    have fe : (fun w => g (w y) * M.joint w) = f := by
      funext w
      simp [f,g,ite_mul]
    apply sum_congr rfl
    intro w _
    unfold e expectAt
    rw [fe]; ring
  rw [loop,loop] at eq
  simp only [div_self (positive_margin M _ _).ne',mul_one] at eq
  rw [eq]
  simp [f,mass,marg,sum_filter]

private theorem quietStable (hG : Acyclic G) (sink : ∀ j, i ∉ G j) (hi : i ∈ J) (mu : Quiet G J A B t y i) :
    Stable G A y i := by
  apply momentStable hG sink hi
  intro P cen
  have e := mu P (fun _ => 1) (fun v => if v.val = 0 then 1 else 0) cen
  have one (w : Vec n P.k) : expectAt P.M.joint B t (fun _ => 1) w = 1 := by
    simp only [expectAt,one_mul,div_self (positive_margin _ _ _).ne']
  simpa only [moment,one,one_mul] using e

private theorem mirrorQuiet (mu : Quiet G J A B t y i) : Quiet G J B A y t i := by
  intro P f g h
  rw [← mu P g f h]
  unfold moment
  apply sum_congr rfl
  intro w _
  rw [mul_comm (expectAt _ A _ _ _)]

private theorem tipMarg (hG : Acyclic G) (ht : Tip G L i)
    (M N : Net G 2) (mn : ∀ j, j ≠ i → M.cpt j = N.cpt j)
    (ha : A ⊆ L) (na : i ∉ A) (w : Vec n 2) :
    marg M.joint A w = marg N.joint A w := by
  have c (j) (hj : j ∈ L.erase i) : G j ⊆ L.erase i := fun a h => mem_erase.mpr
    ⟨by rintro rfl; exact ht.last _ (mem_of_mem_erase hj) h,ht.closed _ (mem_of_mem_erase hj) h⟩
  have s : A ⊆ L.erase i := fun j hj => mem_erase.mpr ⟨ne_of_mem_of_not_mem hj na,ha hj⟩
  rw [SetTools.marginalAnc hG M c s,SetTools.marginalAnc hG N c s]
  exact sum_congr rfl (fun _ _ => prod_congr rfl (fun j hj => by rw [mn _ (ne_of_mem_erase hj)]))

private theorem dropStable (hG : Acyclic G) (ht : Tip G L i)
    (ha : A ⊆ L) (na : i ∉ A) {a} (ea : a ∈ A)
    (st : Stable G (insert i A) y i) (d : DSep G {i} {a} (A.erase a)) :
    Stable G (insert i (A.erase a)) y i := by
  intro M N mn
  rw [← st M N mn]
  apply sum_congr rfl
  intro w _
  have e (U : Net G 2) :
      marg U.joint (insert i (A.erase a)) w / marg U.joint (A.erase a) w =
      marg U.joint (insert i A) w / marg U.joint A w := by
    simpa only [cond,singleton_union,insert_erase ea] using (globalMarkov hG U d w).symm
  congr 1
  have b := (div_eq_div_iff (positive_margin N _ w).ne' (positive_margin N _ w).ne').mp (e N)
  rw [← tipMarg hG ht M N mn ha na,
    ← tipMarg hG ht M N mn ((erase_subset _ _).trans ha) (fun h => na (mem_of_mem_erase h))] at b
  have c := (div_eq_div_iff (positive_margin M _ w).ne' (positive_margin M _ w).ne').mp (e M)
  rw [div_eq_div_iff (positive_margin M _ _).ne' (positive_margin M _ _).ne']
  apply mul_right_cancel₀ (positive_margin M A w).ne'
  rw [mul_right_comm,b,mul_right_comm _ _ (marg M.joint A w),mul_assoc,mul_assoc,mul_comm (marg M.joint (A.erase a) w),← c]
  ring

private theorem dropSep (hG : Acyclic G) (hy : y ∉ A) {a} (ea : a ∈ A)
    (d : DSep G {i} {a} (A.erase a)) (dy : DSep G {i} {y} (A.erase a)) :
    DSep G {i} {y} A := by
  have u : DSep G {i} {y,a} (A.erase a) := by
    apply SetTools.Binary.complete hG
    intro k hk j hj M
    have eq := mem_singleton.mp hk; subst k
    have de : DSep G {i} {j} (A.erase a) := by
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl
      · exact dy
      exact d
    have p := globalMarkov hG M de (nil _)
    simp only [cond,singleton_union] at p
    rw [div_eq_div_iff (positive_margin _ _ _).ne' (positive_margin _ _ _).ne'] at p
    exact sub_eq_zero.mpr p
  have e := SetTools.sepMove u (mem_insert_self y _)
  simpa [erase_eq_of_notMem (show y ∉ ({a} : Finset _) by simp [(ne_of_mem_of_not_mem ea hy).symm]),insert_erase ea] using e

private theorem stableSum (st : Stable G A y i) (hy : y ∉ A)
    (M N : Net G 2) (mn : ∀ j, j ≠ i → M.cpt j = N.cpt j) :
    ∑ z ∈ off A (nil _), marg M.joint (insert y A) z *
      marg N.joint A z / marg M.joint A z = mass M.joint {y} := by
  rw [← st M N mn,← groupBy A (nil _) _ _ (by
    intro w z h; rw [marg_congr _ _ h,marg_congr M.joint _ h])]
  apply sum_congr rfl
  intro z hz
  have e : z y = 0 := offAgree hz y hy
  rw [mul_div_assoc]
  congr 1
  simp [marg,sum_filter,e,ite_and]
  apply sum_congr rfl
  intros; split_ifs <;> rfl

-- Reduce i's zero probability by a common factor. Only cells at i=1
-- can give an isolated zero of the denominator.
private theorem shrinkCell (hG : Acyclic G) (ht : Tip G L i)
    (ha : A ⊆ L) (na : i ∉ A) (M : Net G 2) (w : Vec n 2) (s : ℝ) :
    SetTools.blend s (marg M.joint (insert i A) w)
      (marg (shrink M i).joint (insert i A) w) =
      if w i = 0 then (1-s/2) * marg M.joint (insert i A) w
      else marg M.joint A w - (1-s/2) * marg M.joint (insert i A) (Function.update w i 0) := by
  have a := shrinkMass M (mem_insert_self i A) (Function.update w i 0)
  simp only [Function.update_self,ite_true,add_zero] at a
  by_cases e : w i = 0
  · rw [shrinkMass M (mem_insert_self i A),ite_eq_left e,ite_eq_left e,SetTools.blend]
    ring
  have j : w i = 1 := by omega
  have k (N : Net G 2) := sum_marg_insert N.joint na w
  have b := k M
  have c := k (shrink M i)
  have r : Function.update w i 1 = w := by rw [← j,Function.update_eq_self]
  rw [Fin.sum_univ_two,r] at b c
  rw [← tipMarg hG ht M (shrink M i) (by intro v hv; simp [shrink,toss,hv]) ha na,a] at c
  rw [ite_eq_right e,SetTools.blend,eq_sub_of_add_eq' b,eq_sub_of_add_eq' c]
  ring

private theorem poleTest (hG : Acyclic G) (ht : Tip G L i)
    (ha : A ⊆ L) (na : i ∉ A) (hy : y ∈ L) (ny : y ∉ insert i A)
    (st : Stable G (insert i A) y i)
    (active : ∀ a ∈ A, ¬ DSep G {i} {a} (A.erase a))
    (nd : ¬ DSep G {i} {y} A) : False := by
  classical
  obtain ⟨M,crossed,dist⟩ := SetTools.Binary.separate hG na active nd
  let N := shrink M i
  let z : Vec n 2 := nil _
  let w := Function.update z i 1
  let D (S : Finset (Fin n)) (v : Vec n 2) (s : ℝ) :=
    SetTools.blend s (marg M.joint S v) (marg N.joint S v)
  let Q (v : Vec n 2) (s : ℝ) := D (insert y (insert i A)) v s * marg M.joint (insert i A) v
  let d := mass M.joint A / mass M.joint (insert i A)
  let u := 2*(1-d)
  have pos (S) : 0 < mass M.joint S := positive_margin M S z
  have dp : 0 < d := div_pos (pos _) (pos _)
  have ed : 1-u/2 = d := by unfold u; ring
  have one : w i = 1 := Function.update_self _ _ _
  have wf : w ∈ off (insert i A) z := by
    simp only [off,mem_filter,mem_univ,true_and]
    intro j hj
    exact Function.update_of_ne (by rintro rfl; exact hj (mem_insert_self _ _)) _ _
  have es (S : Finset (Fin n)) (e : i ∉ S) (hs : S ⊆ L) :
      D (insert i S) w u = mass M.joint S - d * mass M.joint (insert i S) := by
    unfold D N
    rw [shrinkCell hG ht hs e,one,ite_eq_right (by decide : (1:Fin 2) ≠ 0),ed]
    have f : Function.update w i 0 = z := by
      unfold w; rw [Function.update_idem]; exact Function.update_eq_self _ _
    have b : marg M.joint S w = marg M.joint S z :=
      marg_congr _ _ (fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj e) _ _)
    rw [b,f]; rfl
  have zero : D (insert i A) w u = 0 := by
    rw [es _ na ha,show d * mass M.joint (insert i A) = mass M.joint A from
      div_mul_cancel₀ _ (pos _).ne',sub_self]
  have others (v) (hv : v ∈ (off (insert i A) z).erase w) : D (insert i A) v u ≠ 0 := by
    unfold D N
    rw [shrinkCell hG ht ha na,ed]
    split
    · exact mul_ne_zero dp.ne' (positive_margin _ _ _).ne'
    rename_i ne
    let r := Function.update v i 0
    have rin : r ∈ (off A z).erase z := by
      apply mem_erase.mpr
      constructor
      · intro e
        have a : v i = 1 := by omega
        apply ne_of_mem_erase hv
        unfold w; rw [← e]
        unfold r; rw [Function.update_idem,← a,Function.update_eq_self]
      simp only [off,mem_filter,mem_univ,true_and]
      intro j hj
      by_cases e : j = i
      · subst j; exact Function.update_self _ _ _
      rw [show r j = v j from Function.update_of_ne e _ _]
      exact offAgree (mem_of_mem_erase hv) j (by simp [e,hj])
    intro he
    have a : marg M.joint A v = marg M.joint A r :=
      marg_congr _ _ (fun j hj => (Function.update_of_ne (ne_of_mem_of_not_mem hj na) _ _).symm)
    rw [a] at he
    apply dist r rin
    simp only [cond,singleton_union]
    rw [div_eq_div_iff (positive_margin _ _ _).ne' (positive_margin _ _ _).ne']
    change mass M.joint (insert i A) * marg M.joint A r =
      marg M.joint (insert i A) r * mass M.joint A
    rw [sub_eq_zero.mp he,← mul_assoc,show mass M.joint (insert i A) * d =
      mass M.joint A from mul_div_cancel₀ _ (pos _).ne',mul_comm]
  have lin (S v) : SetTools.Lines.Poly (D S v) := SetTools.Lines.linear _ _
  have line (s : ℝ) (a : 0 ≤ s) (b : s ≤ 1) (S v) :
      marg (SetTools.mixedTable M N i s a b).joint S v = D S v s := by
    rw [SetTools.mixedLaw M N i s a b (by intro j hj; simp [N,shrink,toss,hj]),
      SetTools.margBlend]
  have out := SetTools.Lines.isolateRatio wf (D (insert i A)) Q (D {y} z) u
    (lin _ _) (lin _) (fun v => (lin _ _).mul (SetTools.Lines.const _))
    (by
      intro s a b
      have e := stableSum st ny (SetTools.mixedTable M N i s a b) M
        (by intro j hj; simp [SetTools.mixedTable,hj])
      simp only [mass,line] at e
      exact e)
    (by
      intro s a b v _
      rw [← line s a b]
      exact (positive_margin _ _ _).ne') zero others
  have r := (mul_eq_zero.mp out).resolve_right (positive_margin _ _ _).ne'
  have e : i ≠ y := by rintro rfl; exact ny (mem_insert_self _ _)
  rw [insert_comm y i,es _ (by simp [e,na]) (insert_subset hy ha)] at r
  apply crossed
  unfold cross
  rw [sub_eq_zero,sub_eq_zero.mp r,← mul_assoc,show mass M.joint (insert i A) * d =
    mass M.joint A from mul_div_cancel₀ _ (pos _).ne',mul_comm]

private theorem stableSep (hG : Acyclic G) (ht : Tip G L i)
    (ha : A ⊆ L) (na : i ∉ A) (hy : y ∈ L) (ny : y ∉ insert i A)
    (st : Stable G (insert i A) y i) : DSep G {i} {y} A := by
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases active : ∀ a ∈ A, ¬ DSep G {i} {a} (A.erase a)
    · exact by_contra (poleTest hG ht ha na hy ny st active)
    push Not at active
    obtain ⟨a,ea,hd⟩ := active
    apply dropSep hG (fun h => ny (mem_insert_of_mem h)) ea hd
    exact ih (A.erase a) (erase_ssubset ea) ((erase_subset _ _).trans ha)
      (fun h => na (mem_of_mem_erase h)) (fun h => ny ((insert_subset_insert _ (erase_subset _ _)) h))
      (dropStable hG ht ha na ea st hd)

-- Outgoing arrows at i play no part in the connection through A.
private theorem liveContact (hG : Acyclic G) (hi : i ∈ A) (ny : y ∉ A)
    (u : Contact G A y i) : ¬ DSep (under G {i}) {y} {i} (A.erase i) := by
  classical
  intro d
  let U := under G {i}
  let Z := A.erase i
  let S := ({y} : Finset _) ∪ {i} ∪ Z
  have hu : Acyclic U := SetTools.acyclic_subgraph hG (sub_under _ _)
  have ind : Indep U {y} {i} Z := by
    intro j hj k hk M
    have r := mem_singleton.mp hj
    have s := mem_singleton.mp hk
    subst j k
    have a := globalMarkov hu M d (nil _)
    simp only [cond,singleton_union] at a
    rw [div_eq_div_iff (positive_margin _ _ _).ne' (positive_margin _ _ _).ne'] at a
    exact sub_eq_zero.mpr a
  obtain ⟨P,hy,ni,eq⟩ := SetTools.Binary.paint hu rfl ind
  have as : A ⊆ S := by
    unfold S Z
    rw [union_assoc,singleton_union i,insert_erase hi]; exact subset_union_right
  have into : ancestors G A ⊆ ancestors U S := by
    apply back_prop
    · exact fun _ e => seed_mem_ancestors _ _ (as e)
    intro c hc j hj
    by_cases e : j = i
    · exact seed_mem_ancestors _ _ (as (e.symm ▸ hi))
    exact ancestors_parent_closed _ _ hc (mem_sdiff.mpr ⟨hj,by simp [e]⟩)
  let Q (c : Fin n) := ∀ j ∈ insert c (U c), j ∉ Z → P j
  have atNode {c j} (hc : c ∈ ancestors U S) (hj : j ∈ insert c (U c)) (o : j ∉ Z) :
      Q c ↔ P j :=
    ⟨fun h => h j hj o,fun h k hk e => (eq c hc j hj k hk o e).mp h⟩
  have cl : ConstantAlong G A A Q := by
    intro c hc j hj o
    have a : j ∈ U c := mem_sdiff.mpr ⟨hj,fun e => o ((mem_singleton.mp e).symm ▸ hi)⟩
    have e : j ∉ Z := fun h => o (mem_of_mem_erase h)
    exact (atNode (into hc) (mem_insert_of_mem a) e).trans
      (atNode (ancestors_parent_closed _ _ (into hc) a) (mem_insert_self _ _) e).symm
  have src : ∀ c ∈ ancestors (under G A) {y}, c ∈ ancestors U S ∧ Q c := by
    apply back_prop
    · intro c h
      have e := mem_singleton.mp h; subst c
      have a : y ∈ ancestors U S := seed_mem_ancestors _ _ (by simp [S])
      have o : y ∉ Z := fun h => ny (mem_of_mem_erase h)
      exact ⟨a,(atNode a (mem_insert_self _ _) o).mpr (hy _ h o)⟩
    intro c hc j hj
    obtain ⟨e,o⟩ := mem_sdiff.mp hj
    have a : j ∈ U c := mem_sdiff.mpr ⟨e,fun h => o ((mem_singleton.mp h).symm ▸ hi)⟩
    have m := ancestors_parent_closed _ _ hc.1 a
    have jz : j ∉ Z := fun h => o (mem_of_mem_erase h)
    exact ⟨m,(atNode m (mem_insert_self _ _) jz).mpr (hc.2 _ (mem_insert_of_mem a) jz)⟩
  obtain ⟨_,p,py,_,link⟩ := u
  exact ni i (mem_singleton_self _) (notMem_erase _ _)
    (link Q (src _ py).2 cl i (mem_insert_self _ _) (notMem_erase _ _))

private theorem noQuiet (hG : Acyclic G) (hi : i ∈ J) (ai : i ∈ A) (ny : y ∉ A)
    (u : Contact G A y i) (mu : Quiet G J A B t y i) : False := by
  let U := under G {i}
  have hu : Acyclic U := SetTools.acyclic_subgraph hG (sub_under _ _)
  have sink (j) : i ∉ U j := fun h => (mem_sdiff.mp h).2 (mem_singleton_self _)
  have tip : Tip U univ i := ⟨mem_univ _,fun _ _ => subset_univ _,fun _ _ => sink _⟩
  have s := quietStable hu sink hi (quietSub (sub_under G {i}) mu)
  apply liveContact hG ai ny u
  apply DSep.symm
  apply stableSep hu tip (subset_univ _) (notMem_erase _ _) (mem_univ y)
  · rwa [insert_erase ai]
  rwa [insert_erase ai]

end Stable

theorem necessary : Formula.SetNecessary F H := by
  intro n G hG R t y hr hv
  refine reduce_necessary hG ?_ hr hv
  intro S hs val red
  obtain ⟨_,_,tb,ya,_,ab⟩ := apart hs
  by_cases crossing : Crossing G (S 2) (S 3) y
  case neg =>
    have left := reverseCross hG ab ya red.1 crossing
      (fun _ => leftContact hG hs val) (fun _ => leftEnd hG hs val)
    exact noCrossCase hG hs val red left crossing
  obtain ⟨N⟩ := existsPatch hG hs val red crossing
  obtain ⟨i,lt,mu⟩ := quietTip hG hs val N
  rcases N.tips i lt with ⟨a,c⟩|⟨b,c⟩
  · exact (noQuiet hG lt.1 a ya c mu).elim
  exact (noQuiet hG lt.1 b tb c (mirrorQuiet mu)).elim

end Via00

namespace Via02
open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) P(y | a, b, t)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.prob 1 {0, 2, 3}))))

/-- The criterion: ((({Y} ⊥ {T} | {} in G[under T]) ∧ ({A} ⊥ {T} | {B} in G)) ∨ (({Y} ⊥ {T} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {B, T} in G)) ∨ (({Y} ⊥ {T} | {A, B} in G[under T]) ∧ (({A} ⊥ {T} | {B} in G) ∨ (¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[bar T]))) ∧ ({B} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {T} | {A, B} in G[under T]) ∧ (({A} ⊥ {T} | {B} in G) ∨ (¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[bar T]))) ∧ ({Y} ⊥ {B} | {T} in G[bar T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] []) (.dsep ⟨[], []⟩ [2] [0] [3])) (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] []) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] [2, 3]) (.and (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[0], []⟩ [2] [0] [3]))) (.dsep ⟨[], [0]⟩ [3] [0] []))) (.and (.dsep ⟨[], [0]⟩ [1] [0] [2, 3]) (.and (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[0], []⟩ [2] [0] [3]))) (.dsep ⟨[0], []⟩ [1] [3] [0]))))))

/-- When a variable `C` may be removed, from A: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); from B: ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])))))]

/-- A step to the effect: ({T} ⊥ {Y} | {A, B} in G[under T]). -/
def W_1 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: ((¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(C) in G)) ∨ ({C} ⊥ {T} | {A, B} in G) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {B} in G[bar T]) ∧ ({C} ⊥ {T} | {B} in G[under T])) ∨ (({C} ⊥ {Y} | {A, B} in G[bar T]) ∧ (({A} ⊥ {C} | {B} in G) ∨ ({T} ⊥ {C} | {B} in G)))). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 4)))) (.or (.dsep ⟨[], []⟩ [4] [0] [2, 3]) (.dsep ⟨[0], []⟩ [4] [1] [2, 3]))), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.and (.dsep ⟨[0], []⟩ [2] [4] [3]) (.dsep ⟨[], [0]⟩ [4] [0] [3]))) (.and (.dsep ⟨[0], []⟩ [4] [1] [2, 3]) (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3]))))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))) D
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open IdTheory.SetTools

section Sets

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)

noncomputable def score (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x,
    cond P A B z * (cond P B {t} z * cond P {y} (insert t (A ∪ B)) z)

theorem eval_score {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = score P t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion,
    hr.treatment, hr.outcome, score, ← insert_eq]
  unfold off
  apply sum_congr _ (fun _ _ => rfl)
  ext
  simp only [mem_filter]

theorem sum_cond_added (P : (∀ i, Fin (card i)) → ℝ)
    (S H : Finset (Fin n)) {v : Fin n} (hv : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) :
    ∑ u, cond P (insert v S) H (Function.update x v u) = cond P S H x := by
  have he (u : Fin (card v)) : marg P H (Function.update x v u) = marg P H x :=
    marg_congr _ _ fun i hi => Function.update_of_ne (by rintro rfl; exact hh hi) _ _
  simp only [cond, insert_union, he, ← sum_div]
  rw [sum_marg_insert P (by simp [hv,hh])]

theorem chain (M : Model G (fun i => Fin (card i))) (S H : Finset (Fin n))
    (v : Fin n) (x : ∀ i, Fin (card i)) :
    cond M.joint (insert v S) H x =
      cond M.joint {v} (S ∪ H) x * cond M.joint S H x := by
  simp only [cond, ← insert_eq, insert_union]
  rw [div_mul_div_cancel₀ (positive_margin M _ x).ne']

theorem tot (M : Model G (fun i => Fin (card i))) (S H : Finset (Fin n))
    {v : Fin n} (hs : v ∉ S) (hh : v ∉ H) (x : ∀ i, Fin (card i)) :
    ∑ u, cond M.joint S (insert v H) (Function.update x v u) *
      cond M.joint {v} H (Function.update x v u) = cond M.joint S H x := by
  rw [← sum_cond_added M.joint S H hs hh x]
  apply sum_congr rfl
  intro u _
  simp only [cond, ← insert_eq, insert_union, union_insert]
  rw [div_mul_div_cancel₀ (positive_margin M _ _).ne']

theorem const_cond (P : (∀ i, Fin (card i)) → ℝ)
    {S H : Finset (Fin n)} {v : Fin n} (hs : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) (u : Fin (card v)) :
    cond P S H (Function.update x v u) = cond P S H x :=
  cond_congr _ _ _ fun i hi => Function.update_of_ne
    (fun e : i = v => (show v ∉ S ∪ H by simp [hs,hh]) (e ▸ hi)) _ _

def dropB (G : Graph (Fin n)) (t y v : Fin n) (A B : Finset (Fin n)) :=
  (DSep G A {v} B ∧ DSep G A {v} (insert t B)) ∨
  (DSep G A {v} B ∧ DSep G {y} {v} (insert t (A ∪ B))) ∨
  (DSep G {t} {v} (A ∪ B) ∧ DSep G {t} {v} B) ∨
  (DSep G {t} {v} B ∧ DSep G {y} {v} (insert t (A ∪ B)))

theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G {t} {v} (A ∪ B) ∨ DSep G {y} {v} (insert t (A ∪ B)))
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) B x = score M.joint t y A B x := by
  unfold score
  rw [insert_union, insert_comm t v, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  have h := eliminatePair M (A := A) (D := B) (Y := {y}) (E := insert t (A ∪ B))
    (c := v) (by simp [ha,hb,ht]) (by simp [ha,hb,ht,hy])
  have e (a b : ℝ) : a * (cond M.joint B {t} z * b) = cond M.joint B {t} z * (a * b) :=
    mul_left_comm _ _ _
  simp only [const_cond M.joint hb (by simp [ht] : v ∉ ({t} : Finset _)),e,← mul_sum]
  refine congrArg (cond M.joint B {t} z * ·) (h ?_ z)
  rcases hd with hd|hd
  · right; intro w; exact (markov hG M hd.symm w).symm
  · left; intro w; exact markov hG M hd w

theorem delB (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : dropB G t y v A B)
    (x : ∀ i, Fin (card i)) :
    score M.joint t y A (insert v B) x = score M.joint t y A B x := by
  have htB : v ∉ insert t B := by simp [ht,hb]
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]
  have hS : v ∉ A ∪ B := by simp [ha,hb]
  unfold score
  rw [union_insert, sum_off_insert hS]
  refine sum_congr rfl fun z _ => ?_
  simp only [insert_comm t v]
  by_cases e : DSep G {y} {v} (insert t (A ∪ B))
  · have d : DSep G {t} {v} B ∨ DSep G A {v} B := by
      rcases hd with d|d|d|d
      · exact Or.inr d.1
      · exact Or.inr d.1
      · exact Or.inl d.2
      · exact Or.inl d.1
    have gy (w) : cond M.joint {y} (insert v (insert t (A ∪ B))) w = cond M.joint {y} (insert t (A ∪ B)) w :=
      markov hG M e w
    simp only [gy,const_cond M.joint hyv (show v ∉ insert t (A ∪ B) by simp [ht,ha,hb]),← mul_assoc,← sum_mul]
    have hh := eliminatePair M (A := B) (D := {t}) (Y := A) (E := B)
      (c := v) (by simp [hb,ht]) (by simp [ha,ht,hb])
    have sw (s u : Finset (Fin n)) (w) :
        cond M.joint A u w * cond M.joint s {t} w = cond M.joint s {t} w * cond M.joint A u w :=
      mul_comm _ _
    simp only [sw]
    refine congrArg (· * cond M.joint {y} (insert t (A ∪ B)) z) (hh ?_ z)
    rcases d with d|d
    · right; intro w; rw [union_comm]; exact markov hG M d.symm w
    · left; intro w; simpa only [singleton_union] using markov hG M d w
  have aux (w) : cond M.joint A (insert v B) w * cond M.joint {v} (insert t B) w =
      cond M.joint A B w * cond M.joint {v} (insert t (A ∪ B)) w := by
    rcases hd with ⟨h,k⟩|⟨_,k⟩|⟨h,k⟩|⟨_,k⟩
    · rw [← singleton_union v B,markov hG M h w,show insert t (A ∪ B) = A ∪ insert t B from (union_insert _ _ _).symm,markov hG M k.symm w]
    · exact (e k).elim
    · have eq := condChain M {v} A B w
      rw [union_comm A {v},singleton_union,singleton_union,chain M A] at eq
      rw [
        show cond M.joint {v} (insert t B) w = _ from markov hG M k.symm w,
        show cond M.joint {v} (insert t (A ∪ B)) w = _ from markov hG M h.symm w]
      rw [mul_comm, eq.symm, mul_comm]
    · exact (e k).elim
  rw [← tot M {y} (insert t (A ∪ B)) hyv (show v ∉ insert t (A ∪ B) by simp [ht,ha,hb]) z, mul_sum, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [chain M B, union_comm B {t}, singleton_union, const_cond _ hb (by simp [ht] : v ∉ ({t} : Finset _))]
  have he := aux (Function.update z v u)
  rw [const_cond _ ha hb] at he
  rw [← mul_assoc _ _ (cond M.joint {y} _ _), ← mul_assoc, he]
  ring

variable {R : Fin 4 → Finset (Fin n)}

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

theorem dropA_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
    DSep G {t} {v} ((R 2 \ {v}) ∪ R 3) ∨ DSep G {y} {v} (insert t ((R 2 \ {v}) ∪ R 3)) := by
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

theorem dropB_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
    dropB G t y v (R 2) (R 3 \ {v}) := by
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
  simp [D,dropB,h1, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h2,h3,h4]

-- Every alternative for either role gives equality for every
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
  (∀ v ∈ A, ¬ DSep G {t} {v} ((A \ {v}) ∪ B) ∧ ¬ DSep G {y} {v} (insert t ((A \ {v}) ∪ B))) ∧
  (∀ v ∈ B, ¬ dropB G t y v A (B \ {v}))

theorem size_remove (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ) :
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
      Reduced G t y (R 2) (R 3) → H n G R)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    H n G R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply GraphCond.Pruned.step R i v hin hd
      refine ih _ ((size_remove i v hin).trans_eq hm) (removed hr i v) ?_ rfl
      intro card M x
      rw [← removal_preserves hG hr i v hin hd, hv card M x]
    · skip
      refine base R hr hv ⟨?_,?_⟩
      · intro v h
        exact not_or.mp (fun hh => rem ⟨0,v,h,(dropA_iff G hr v).mpr hh⟩)
      · intro v h
        exact fun hh => rem ⟨1,v,h,(dropB_iff G hr v).mpr hh⟩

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

theorem agree_anti {n : ℕ} {card : Fin n → ℕ}
    {S D : Finset (Fin n)} (h : S ⊆ D) (z : ∀ i, Fin (card i)) :
    agree D z ⊆ agree S z :=
  fun _ hw => mem_agree.mpr (fun i hi => mem_agree.mp hw i (h hi))

section Obstacles

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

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

-- Elementary interpolation on a line of conditional probability tables.
def Degree : ℕ → (ℝ → ℝ) → Prop
  | 0, f => ∀ x y, f x = f y
  | k+1, f => ∀ a, ∃ g, Degree k g ∧ ∀ x, f x - f a = (x-a)*g x

theorem deg_const (k : ℕ) (c : ℝ) : Degree k (fun _ => c) := by
  induction k generalizing c with
  | zero => exact fun _ _ => rfl
  | succ k ih => exact fun _ => ⟨_,ih 0,fun _ => by ring⟩

theorem deg_succ {k : ℕ} {f : ℝ → ℝ} (h : Degree k f) : Degree (k+1) f := by
  induction k generalizing f with
  | zero =>
    exact fun a => ⟨_,deg_const 0 0,fun x => by rw [h x a]; ring⟩
  | succ k ih =>
    intro a
    obtain ⟨g,hg,e⟩ := h a
    exact ⟨g,ih hg,e⟩

theorem deg_mono {k l : ℕ} {f : ℝ → ℝ} (h : Degree k f) (e : k ≤ l) :
    Degree l f := by
  induction e with
  | refl => exact h
  | step _ ih => exact deg_succ ih

theorem deg_add {k : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree k g) :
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

theorem deg_scale {k : ℕ} {f : ℝ → ℝ} (hf : Degree k f) (c : ℝ) :
    Degree k (fun x => c * f x) := by
  induction k generalizing f with
  | zero => exact fun x y => congrArg (c * ·) (hf x y)
  | succ k ih =>
    intro a
    obtain ⟨g,hg,e⟩ := hf a
    refine ⟨_,ih hg,fun x => ?_⟩
    rw [← mul_sub, e]
    ring

theorem deg_mul {k l : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree l g) :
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

theorem deg_eq {k : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree k g)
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

def Pol (f : ℝ → ℝ) := ∃ k, Degree k f

theorem pol_add {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g) :
    Pol (fun z => f z + g z) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨k+l,deg_add (deg_mono hk (by omega)) (deg_mono hl (by omega))⟩

theorem pol_mul {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g) :
    Pol (fun z => f z * g z) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨_,deg_mul hk hl⟩

theorem pol_sum {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i, Pol (f i)) :
    Pol (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (show Pol (fun _ => 0) from ⟨0,deg_const 0 0⟩)
  | insert i S hi ih => simp only [sum_insert hi]; exact pol_add (h i) ih

theorem pol_prod {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i, Pol (f i)) :
    Pol (fun z => ∏ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (show Pol (fun _ => 1) from ⟨0,deg_const 0 1⟩)
  | insert i S hi ih => simp only [prod_insert hi]; exact pol_mul (h i) ih

theorem interpolate_sum {ι : Type} (S : Finset ι)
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


section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
-- A set of marked tables, connected by arrows whose tails are outside
-- the conditioning set A. Each of these arrows will get an independent sign.
structure Network (G : Graph (Fin n)) (A : Finset (Fin n)) (t y : Fin n) where
  H : Finset (Fin n)
  E : Finset (Fin n × Fin n)
  start : y ∈ H
  edge : ∀ e ∈ E, e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  exit : ∀ i ∈ H, i ∉ A → i ≠ y → ∃ j, (i,j) ∈ E
  connected : ∀ S ⊆ H, y ∈ S → (∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S) → S = H

noncomputable def signs (E : Finset (Fin n × Fin n))
    (bit : Fin n → Fin n → ℝ) (i : Fin n) :=
    ∏ e ∈ E, ((if i = e.1 then bit e.1 e.2 else (1 : ℝ)) *
               (if i = e.2 then bit e.1 e.2 else (1 : ℝ)))

theorem signs_prod (E : Finset (Fin n × Fin n))
    (bit : Fin n → Fin n → ℝ) (S : Finset (Fin n)) :
    (∏ i ∈ S, signs E bit i) =
    ∏ e ∈ E, ((if e.1 ∈ S then bit e.1 e.2 else (1 : ℝ)) *
               (if e.2 ∈ S then bit e.1 e.2 else (1 : ℝ))) := by
  unfold signs
  rw [prod_comm]
  simp only [prod_mul_distrib,prod_ite_eq']

theorem sign_cut {E : Finset (Fin n × Fin n)}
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

abbrev Shade (n : ℕ) := Fin n → Bool
abbrev Colors (n m : ℕ) := Fin (Fintype.card (Fin m × Shade n))

variable {m : ℕ}
noncomputable def paint (n m : ℕ) := Fintype.equivFin (Fin m × Shade n)
noncomputable def core (v : Colors n m) : Fin m := ((paint n m).symm v).1
noncomputable def tint (v : Colors n m) (j : Fin n) : ℝ :=
  if ((paint n m).symm v).2 j then 1 else -1
noncomputable def toggle (v : Colors n m) (j : Fin n) : Colors n m :=
  let z := (paint n m).symm v
  paint n m (z.1, Function.update z.2 j (!z.2 j))
theorem toggled (v : Colors n m) (j : Fin n) :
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

abbrev Scene (n m : ℕ) := Fin n → Colors n m

noncomputable def reverseBit (w : Scene n m) (i j : Fin n) : Scene n m :=
  Function.update w i (toggle (w i) j)

theorem reverse_prop (w : Scene n m) (i j : Fin n) :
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

theorem vanish {ι : Type} (s : Finset ι) (f : ι → ℝ)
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

noncomputable def marked (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (i : Fin n) (w : Scene n m) : ℝ :=
  if i ∈ N.H then K i (core ∘ w) *
    ((if i = y then tint (w y) y else 1) * signs N.E (tint ∘ w) i) else 0

theorem marked_prod (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (S : Finset (Fin n)) (hs : S ⊆ N.H)
    (w : Scene n m) :
    (∏ i ∈ S, marked N K i w) = (∏ i ∈ S, K i (core ∘ w)) *
    ((if y ∈ S then tint (w y) y else 1) * ∏ i ∈ S, signs N.E (tint ∘ w) i) := by
  unfold marked
  rw [prod_congr rfl (fun i hi => ite_eq_left (hs hi))]
  simp only [prod_mul_distrib,prod_ite_eq']

theorem marked_all (N : Network G A t y)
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

theorem not_loop (hG : Acyclic G) (N : Network G A t y) (i : Fin n) :
    (i,i) ∉ N.E := by
  obtain ⟨r,hr⟩ := hG
  exact fun h => lt_irrefl _ (hr i i (N.edge _ h).2.2.2)

theorem marked_zero (hG : Acyclic G) (hy : y ∉ A)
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

theorem marked_local (N : Network G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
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

theorem marked_bound (N : Network G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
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

noncomputable def wide (M : Model G (fun _ => Fin m)) :
    Model G (fun _ => Colors n m) where
  cpt i w v := M.cpt i (core ∘ w) (core v) / Fintype.card (Shade n)
  local_ i w w' h := by rw [M.local_ _ (core ∘ w) (core ∘ w') (fun j hj => congrArg core (h j hj))]
  pos i w v := div_pos (M.pos _ _ _) (Nat.cast_pos.mpr Fintype.card_pos)
  norm i w := by
    rw [← (paint n m).sum_comp, Fintype.sum_prod_type]
    have h : (Fintype.card (Shade n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    simp only [core,Equiv.symm_apply_apply,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ h,M.norm]

theorem core_update (w : Scene n m) (i : Fin n) (v : Colors n m) :
    core ∘ Function.update w i v = Function.update (core ∘ w) i (core v) := by
  funext j
  by_cases e : j = i <;> simp [e]

theorem marked_norm (hG : Acyclic G) (N : Network G A t y)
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

noncomputable def tagSet (S : Finset (Fin n)) : Finset (Fin n → Shade n) :=
  univ.filter fun b => ∀ i ∈ S, b i = fun _ => false

theorem expand_sum (S : Finset (Fin n)) (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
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

theorem wide_marg (M : Model G (fun _ => Fin m)) (S : Finset (Fin n))
    (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    marg (fun z => (wide M).joint z * f (core ∘ z)) S x =
      ((tagSet S).card / (Fintype.card (Shade n) : ℝ)^n) *
      marg (fun z => M.joint z * f z) S (core ∘ x) := by
  rw [marg_eq_agree,div_mul_eq_mul_div,← expand_sum, sum_div]
  apply sum_congr rfl
  intro w _
  simp only [wide,Model.joint,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,div_mul_eq_mul_div]
  rfl

theorem expand_off (S : Finset (Fin n)) (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ off S x, f (core ∘ z)) =
      ((tagSet Sᶜ).card : ℝ) * ∑ z ∈ off S (core ∘ x), f z := by
  have h := expand_sum Sᶜ x f
  simpa [agree,off,marg] using h

-- Products of tests permit a different coordinate to center each marked row.
abbrev Vec (n m : ℕ) := Fin n → Fin m

structure Test (G : Graph (Fin n)) where
  k : ℕ
  M : Model G (fun _ => Fin k)
  x : Vec n k
  K : Fin n → Vec n k → ℝ
  loc : ∀ i z w, (∀ j ∈ insert i (G i), z j = w j) → K i z = K i w
  bd : ∀ i z, |K i z| ≤ 1

def Center (P : Test G) (a : Fin n) :=
  ∀ z, ∑ v, P.M.cpt a z v * P.K a (Function.update z a v) = 0

noncomputable def zipVal (m k : ℕ) := Fintype.equivFin (Fin m × Fin k)
abbrev Zip (m k : ℕ) := Fin (Fintype.card (Fin m × Fin k))
variable {k : ℕ}

noncomputable def fstV (w : Fin n → Zip m k) : Vec n m :=
  fun i => ((zipVal m k).symm (w i)).1
noncomputable def sndV (w : Fin n → Zip m k) : Vec n k :=
  fun i => ((zipVal m k).symm (w i)).2
noncomputable def zipV (u : Vec n m) (v : Vec n k) : Fin n → Zip m k :=
  fun i => zipVal m k (u i,v i)

theorem fz (u : Vec n m) (v : Vec n k) : fstV (zipV u v) = u := by
  funext i; simp [fstV,zipV]
theorem sz (u : Vec n m) (v : Vec n k) : sndV (zipV u v) = v := by
  funext i; simp [sndV,zipV]

theorem zipSum (x : Fin n → Zip m k) (S : Finset (Fin n))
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

theorem zipOne (f : Fin m → ℝ) (g : Fin k → ℝ) :
    (∑ v : Zip m k, f ((zipVal m k).symm v).1 * g ((zipVal m k).symm v).2) =
    (∑ v, f v) * ∑ v, g v := by
  rw [← Equiv.sum_comp (zipVal m k)]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,← mul_sum,← sum_mul]

noncomputable abbrev pairTest (P Q : Test G) : Test G where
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

theorem pair_center (P Q : Test G) (a) (h : Center P a ∨ Center Q a) :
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

abbrev State (n : ℕ) := Fin n → Fin 4
theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := (anc_iff_reaches).mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

abbrev Tables (n m : ℕ) := Fin n → (Fin n → Fin m) → Fin m → ℝ

def LocalTables (G : Graph (Fin n)) (P : Tables n m) : Prop :=
  ∀ i w w', (∀ j ∈ G i, w j = w' j) → P i w = P i w'

noncomputable def law (P : Tables n m) (w : Fin n → Fin m) : ℝ := ∏ i, P i w (w i)

def Normal (G : Graph (Fin n)) (P : Tables n m) : Prop :=
  LocalTables G P ∧ (∀ i z v, 0 ≤ P i z v) ∧ ∀ i z, ∑ v, P i z v = 1

noncomputable def segment (P Q : Tables n m) (s : ℝ) : Tables n m :=
  fun i z v => (1-s) * P i z v + s * Q i z v

def Algebraic (f : Tables n m → ℝ) :=
  ∀ P Q, Pol (fun s => f (segment P Q s))

theorem alg_margin (S : Finset (Fin n)) (x : Vec n m) :
    Algebraic (fun P => marg (law P) S x) := by
  intro P Q
  apply pol_sum _ (fun w s => law (segment P Q s) w)
  intro w
  apply pol_prod _ (fun i s => segment P Q s i w (w i))
  intro i
  refine ⟨1,fun _ => ⟨_,deg_const 0 (Q i w (w i) - P i w (w i)),?_⟩⟩
  intro s; unfold segment; ring

theorem alg_mul {f g : Tables n m → ℝ} (hf : Algebraic f) (hg : Algebraic g) :
    Algebraic (fun P => f P * g P) :=
  fun _ _ => pol_mul (hf _ _) (hg _ _)

theorem alg_sub {f g : Tables n m → ℝ} (hf : Algebraic f) (hg : Algebraic g) :
    Algebraic (fun P => f P - g P) := by
  intro P Q
  simpa only [neg_one_mul,sub_eq_add_neg] using
    pol_add (hf P Q) (pol_mul (show Pol (fun _ => -1) from ⟨0,deg_const 0 _⟩) (hg P Q))

theorem pol_zero {f : ℝ → ℝ} (h : Pol f)
    (zero : ∀ x, 0 < x → x < 1 → f x = 0) : ∀ x, f x = 0 := by
  obtain ⟨k,h⟩ := h
  exact fun x => congrFun (deg_eq h (deg_const k 0) zero_lt_one zero) x

theorem pol_cancel {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g)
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

theorem colored_support {X Y Z : Finset (Fin n)} (yz : Disjoint Y Z) (h : ¬ DSep G X Y Z)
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

theorem normal_law {P : Tables n m} (hn : Normal G P)
    {x : Vec n m} (hx : 0 < law P x) (S : Finset (Fin n)) :
    0 < marg (law P) S x :=
  marg_pos (fun w => prod_nonneg fun i _ => hn.2.1 i w _) S hx


end
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}
abbrev NetM (G : Graph (Fin n)) (m : ℕ) := Model G (fun _ => Fin m)
def Same (t : Fin n) (x : Vec n m) (P Q : Tables n m) :=
  (∀ i, i ≠ t → P i = Q i) ∧ ∀ z, P t z (x t) = Q t z (x t)

def Twin (G : Graph (Fin n)) (t : Fin n) (x : Vec n m) (P Q : Tables n m) :=
  Normal G P ∧ Normal G Q ∧ Same t x P Q

theorem segModel (M : NetM G m) {P : Tables n m} (p : Normal G P) (s : ℝ) (hs : 0 < s) (he : s < 1) :
    ∃ N : NetM G m, N.cpt = segment M.cpt P s := by
  refine ⟨⟨_,?_,?_,?_⟩,rfl⟩
  · intro i w z e; funext v; simp only [segment,M.local_ i w z e,p.1 i w z e]
  · exact fun j w v => add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr he) (M.pos _ _ _)) (mul_nonneg hs.le (p.2.1 _ _ _))
  · intro j w; simp only [segment,sum_add_distrib,← mul_sum,M.norm,p.2.2]; ring

theorem segSame {x : Vec n m} {P Q L R : Tables n m}
    (p : Same t x P Q) (q : Same t x L R) (s : ℝ) :
    Same t x (segment P L s) (segment Q R s) := by
  constructor
  · intro i h; funext w v; simp only [segment,p.1 i h,q.1 i h]
  · intro w; simp only [segment,p.2,q.2]

def BiPol (f : Tables n m → Tables n m → ℝ) :=
  ∀ P Q R S, Pol (fun s => f (segment P Q s) (segment R S s))

theorem forcePair {ι : Type} (hm : 0 < m) (x : Vec n m) (I : Finset ι)
    (f : ι → Tables n m → Tables n m → ℝ) (hf : ∀ i, BiPol (f i))
    (w : ∀ i ∈ I, ∃ P Q, Twin G t x P Q ∧ f i P Q ≠ 0) :
    ∃ M N : NetM G m, Same t x M.cpt N.cpt ∧ ∀ i ∈ I, f i M.cpt N.cpt ≠ 0 := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    let M : NetM G m := ⟨fun _ _ _ => 1/m,by intros; rfl,by intros; exact one_div_pos.mpr hp,
      by intros; simp [hp.ne']⟩
    exact ⟨M,M,⟨fun _ _ => rfl,fun _ => rfl⟩,by simp⟩
  | @insert i I h ih =>
    obtain ⟨M,N,mn,ok⟩ := ih (fun j hj => w _ (mem_insert_of_mem hj))
    obtain ⟨P,Q,⟨p,q,pq⟩,nz⟩ := w i (mem_insert_self _ _)
    let F (j : ι) (s : ℝ) := f j (segment M.cpt P s) (segment N.cpt Q s)
    have pf : ∀ j, Pol (F j) := fun j => hf j _ _ _ _
    by_contra bad
    have z : (∏ j ∈ I, F j 0) ≠ 0 := by
      simp only [F,show ∀ (M P : Tables n m), segment M P 0 = M from
        fun M P => by funext i w v; simp [segment]]
      exact prod_ne_zero_iff.mpr ok
    have l := pol_cancel (pol_prod I F pf) (pf i) (pol_zero (pol_mul (pol_prod I F pf) (pf i)) (by
      intro s hs he
      obtain ⟨U,u⟩ := segModel M p s hs he
      obtain ⟨V,v⟩ := segModel N q s hs he
      by_contra hn
      apply bad
      refine ⟨U,V,by rw [u,v]; exact segSame mn pq s,?_⟩
      rw [u,v]
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact right_ne_zero_of_mul hn
      exact prod_ne_zero_iff.mp (show (∏ j ∈ I, F j s) ≠ 0 from left_ne_zero_of_mul hn) j hj)) z 1
    simp only [F,show ∀ (M P : Tables n m), segment M P 1 = P from
      fun M P => by funext i w v; simp [segment]] at l
    exact nz l

theorem otherVal (hm : 3 ≤ m) (a b : Fin m) : ∃ c, c ≠ a ∧ c ≠ b := by
  by_contra! h
  have s : (univ : Finset (Fin m)) ⊆ {a,b} := by
    intro i _
    by_cases e : i = a
    · simp [e]
    simp [h i e]
  have k := (card_le_card s).trans (card_insert_le _ _)
  rw [card_univ,Fintype.card_fin,card_singleton] at k
  omega

noncomputable def delta (B : Finset (Fin n)) (x z : Vec n m) (P Q : Tables n m) :=
  marg (law P) B x * marg (law Q) B z - marg (law Q) B x * marg (law P) B z

theorem deltaPol (B : Finset (Fin n)) (x z : Vec n m) : BiPol (delta B x z) := by
  intro P Q R S
  unfold delta
  have a := pol_mul (alg_margin B x P Q) (alg_margin B z R S)
  have b := pol_mul (alg_margin B x R S) (alg_margin B z P Q)
  simpa only [neg_one_mul,sub_eq_add_neg] using
    pol_add a (pol_mul (show Pol (fun _ => -1) from ⟨0,deg_const 0 _⟩) b)

-- Disable one treatment value by sending its mass to a default value.
-- The default cannot reach the specified observations on B.
theorem distinguishPair (hm : 3 ≤ m) (ht : t ∉ B) (anc : t ∈ ancestors G B)
    (x z : Vec n m) {v : Fin n} (hv : v ∈ B) (diff : x v ≠ z v)
    (dep : ¬ DSep G {t} {v} (B.erase v)) :
    ∃ P Q, Twin G t x P Q ∧ delta B x z P Q ≠ 0 ∧
        marg (law P) B x ≠ marg (law Q) B x := by
  classical
  choose f nf nf' using otherVal hm
  let r : Vec n m := fun i => if i ∈ B then x i else f (x i) (x i)
  let u : Vec n m := fun i => if i ∈ B then z i else x i
  let d : Vec n m := fun i => f (r i) (u i)
  have rt : r t ≠ x t := by simp [r,ht,nf]
  have ut : u t = x t := by simp [u,ht]
  have dv (i) : d i ≠ r i ∧ d i ≠ u i := ⟨nf _ _,nf' _ _⟩
  have dif (i) (ni : i ∉ B.erase v) : r i ≠ u i := by
    by_cases h : i ∈ B
    · have e : i = v := by_contra fun ne => ni (mem_erase.mpr ⟨ne,h⟩)
      simp [r,u,h,e,hv,diff]
    simp [r,u,h,nf]
  let ok (i : Fin n) (w : Vec n m) (v : Fin m) :=
    v = d i ∨ (v = r i ∧ ∀ j ∈ G i, w j = r j) ∨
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
  let Q : Tables n m := fun i w a =>
    if i = t then (if a = r t then 0 else P i w a) + (if a = d t then P i w (r t) else 0)
    else P i w a
  have nq : Normal G Q := by
    refine ⟨?_,?_,?_⟩
    · intro i w w' e; funext a; simp only [Q,norm.1 i w w' e]
    · intro i w a; unfold Q; split_ifs <;> (try simp only [add_zero,zero_add]) <;>
        first | exact norm.2.1 _ _ _ | exact le_rfl | exact add_nonneg (norm.2.1 _ _ _) (norm.2.1 _ _ _)
    intro i w
    by_cases e : i = t
    · simp only [Q,e,ite_true,sum_add_distrib,sum_ite_eq',mem_univ]
      have aux (a : Fin m) : (if a = r t then 0 else P t w a) =
          P t w a - (if a = r t then P t w (r t) else 0) := by
        by_cases h : a = r t <;> simp [h]
      simp only [aux,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,norm.2.2,sub_add_cancel]
    simp [Q,e,norm.2.2]
  have sm : Same t x P Q := by
    refine ⟨fun i h => by funext a b; simp [Q,h],fun w => ?_⟩
    simp [Q,rt.symm,show x t ≠ d t by rw [← ut]; exact (dv t).2.symm]
  have pr := normal_law norm (pos r (fun i => Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩))) B
  rw [marg_congr (law P) B (z := r) (z' := x) (fun i hi => ite_eq_left hi)] at pr
  have qu : 0 < law Q u := by
    have eq : law Q u = law P u := by
      apply prod_congr rfl; intro i _
      by_cases h : i = t
      · subst i; rw [ut,← sm.2]
      simp [Q,h]
    rw [eq]
    exact pos u (fun _ => Or.inr (Or.inr ⟨rfl,fun _ _ => rfl⟩))
  have qz := normal_law nq qu B
  rw [marg_congr (law Q) B (z := u) (z' := z) (fun i hi => ite_eq_left hi)] at qz
  suffices qx : marg (law Q) B x = 0 by
    refine ⟨P,Q,⟨norm,nq,sm⟩,?_,?_⟩
    · rw [delta,qx,zero_mul,sub_zero]; exact (mul_pos pr qz).ne'
    rw [qx]; exact pr.ne'
  rw [marg_eq_agree]
  refine sum_eq_zero fun w hw => ?_
  have wx (i) (hi : i ∈ B) : w i = r i := (mem_agree.mp hw i hi).trans (ite_eq_left hi).symm
  by_contra hn
  have non (i) : Q i w (w i) ≠ 0 := fun e => hn (prod_eq_zero (mem_univ i) e)
  have nr : w t ≠ r t := by
    intro e; have z := non t; simp [Q,e,(dv t).1.symm] at z
  have fits (i) : ok i w (w i) := by
    by_contra bad
    apply non i
    have nd : w i ≠ d i := fun e => bad (Or.inl e)
    by_cases e : i = t
    · subst i; simp [Q,nd,nr,P,f,bad]
    simp [Q,e,P,f,bad]
  have nd : ∀ i ∈ ancestors G B, w i ≠ d i := by
    apply back_prop
    · intro i hi; rw [wx i hi]; exact (dv i).1.symm
    intro i hi j hj
    rcases (fits i).resolve_left hi with h|h
    · rw [h.2 _ hj]; exact (dv j).1.symm
    rw [h.2 _ hj]; exact (dv j).2.symm
  apply dep
  apply sep_coloring (fun i => w i ≠ r i)
  · simpa using nr
  · simpa using wx _ hv
  rw [union_assoc,singleton_union v,insert_erase hv]
  intro c hc i hi ni j hj nj
  have cb : c ∈ ancestors G B := by
    obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp hc
    rcases mem_union.mp hk with h|h
    · obtain rfl := mem_singleton.mp h
      obtain ⟨l,hl,q⟩ := anc_iff_reaches.mp anc
      exact anc_iff_reaches.mpr ⟨l,hl,p.trans q⟩
    exact anc_iff_reaches.mpr ⟨k,h,p⟩
  have all (s : Vec n m) (h : w c = s c ∧ ∀ j ∈ G c, w j = s j) :
      ∀ k ∈ insert c (G c), w k = s k := by
    intro k hk
    rcases mem_insert.mp hk with rfl|e
    · exact h.1
    exact h.2 k e
  rcases (fits c).resolve_left (nd _ cb) with h|h
  · simp [all _ h i hi,all _ h j hj]
  rw [all _ h i hi,all _ h j hj]
  exact iff_of_true (dif i ni).symm (dif j nj).symm
end
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}
def ValidS (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  ∀ m (M : NetM G m) x, score M.joint t y A B x = M.effect t y x

noncomputable def numer (A B : Finset (Fin n)) (t y : Fin n)
    (M N : NetM G m) (x : Vec n m) :=
  ∑ z ∈ off A x, marg N.joint (A ∪ B) z * cond M.joint {y} (insert t (A ∪ B)) z

theorem sameMargin {x : Vec n m} {M N : NetM G m} (sm : Same t x M.cpt N.cpt)
    (ht : t ∈ A) {w : Vec n m} (e : w t = x t) :
    marg M.joint A w = marg N.joint A w := by
  apply sum_congr rfl
  intro z hz
  simp only [marg,mem_filter] at hz
  apply prod_congr rfl
  intro i _
  by_cases h : i = t
  · subst i; rw [(hz.2 _ ht).trans e,sm.2]
  rw [sm.1 i h]

theorem sumSplit (ab : Disjoint A B) (ta : t ∉ A) (tb : t ∉ B)
    (hv : ValidS G t y A B) (M N : NetM G m) (x : Vec n m)
    (sm : Same t x M.cpt N.cpt) (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1) :
    ∑ z ∈ off B x, (cond M.joint B {t} z *
      blend s (numer A B t y M M z) (numer A B t y M N z)) /
      blend s (marg M.joint B z) (marg N.joint B z) = M.effect t y x := by
  let L := mixedTable M N t s hs he
  have sl : Same t x M.cpt L.cpt := by
    refine ⟨fun i h => by funext w v; simp [L,mixedTable,h],fun w => ?_⟩
    simp [L,mixedTable,blend,sm.2]; ring
  have ml (D) (z : Vec n m) : marg L.joint D z = blend s (marg M.joint D z) (marg N.joint D z) := by
    rw [show L.joint = _ from mixedLaw M N t s hs he sm.1,margBlend]
  have eq := hv m L x
  rw [score,show A ∪ B = B ∪ A from union_comm _ _,splitSum ab.symm,union_comm B A,
      Model.effect,show L.doJoint {t} x = _ from mixedDo M N t s hs he x] at eq
  refine Eq.trans ?_ eq
  refine sum_congr rfl fun z hz => ?_
  simp only [off,mem_filter] at hz
  have e : z t = x t := hz.2 t tb
  rw [numer,numer,blend,mul_sum,mul_sum,← sum_add_distrib,mul_sum,sum_div]
  apply sum_congr rfl
  intro w hw
  simp only [off,mem_filter] at hw
  have f (i) (hi : i ∉ A) : w i = z i := hw.2 i hi
  have b : marg L.joint B w = marg L.joint B z :=
    marg_congr _ _ fun i hi => f i (disjoint_right.mp ab hi)
  have c : cond L.joint B {t} w = cond M.joint B {t} z := by
    rw [cond_congr L.joint _ _ (z := w) (z' := z) (fun i hi => f _ (disjoint_right.mp
      (show Disjoint A (B ∪ {t}) by simp [ab,ta]) hi)),cond,cond,
      sameMargin sl (by simp : t ∈ B ∪ ({t} : Finset _)) e,sameMargin sl (mem_singleton_self _) e]
  have d : cond L.joint {y} (insert t (A ∪ B)) w = cond M.joint {y} (insert t (A ∪ B)) w := by
    have g := (f t ta).trans e
    rw [cond,cond,sameMargin sl (by simp : t ∈ {y} ∪ insert t (A ∪ B)) g,
      sameMargin sl (mem_insert_self t (A ∪ B)) g]
  rw [c,d]; unfold cond; rw [b,ml,ml]
  unfold blend; ring

theorem poleSelect (ab : Disjoint A B) (ta : t ∉ A) (tb : t ∉ B)
    (hv : ValidS G t y A B) (M N : NetM G m) (x : Vec n m)
    (sm : Same t x M.cpt N.cpt)
    (ne : marg M.joint B x ≠ marg N.joint B x)
    (other : ∀ z ∈ (off B x).erase x, delta B x z M.cpt N.cpt ≠ 0) :
    numer A B t y M M x * marg N.joint B x = numer A B t y M N x * marg M.joint B x := by
  let p := marg M.joint B x
  let q := marg N.joint B x
  let r := p / (p-q)
  have h : r * (p-q) = p := div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  have e (a b : ℝ) : blend r a b * (p-q) = p*b - q*a := by
    unfold blend
    linarith only [congrArg (fun z => (b-a)*z) h]
  have ex := Lines.isolateRatio (S := off B x) (a := x) (by simp [off])
    (fun z s => blend s (marg M.joint B z) (marg N.joint B z))
    (fun z s => cond M.joint B {t} z * blend s (numer A B t y M M z) (numer A B t y M N z))
    (fun _ => M.effect t y x) r (Lines.const _) (fun _ => Lines.linear _ _)
    (fun _ => (Lines.const _).mul (Lines.linear _ _)) (sumSplit ab ta tb hv M N x sm)
    (by
      intro s hs he i _
      have a := massPos (mixedTable M N t s hs he) B i
      rwa [mixedLaw M N t s hs he sm.1,margBlend] at a)
    (by change blend r p q = 0; unfold blend; linarith only [h])
    (by
      intro z hz l
      apply other z hz
      change p * marg N.joint B z - q * marg M.joint B z = 0
      rw [← e,l,zero_mul])
  have a := (mul_eq_zero.mp ex).resolve_left
    (div_ne_zero (massPos M (B ∪ {t}) x) (massPos M {t} x))
  have u := e (numer A B t y M M x) (numer A B t y M N x)
  rw [a,zero_mul] at u
  rw [mul_comm, mul_comm (numer A B t y M N x)]
  exact (sub_eq_zero.mp u.symm).symm

def Active (G : Graph (Fin n)) (t : Fin n) (B : Finset (Fin n)) :=
  t ∈ ancestors G B ∧ ∀ v ∈ B, ¬ DSep G {t} {v} (B.erase v)
theorem selectAll (hm : 3 ≤ m) (ab : Disjoint A B) (ta : t ∉ A) (tb : t ∉ B)
    (act : Active G t B) (hv : ValidS G t y A B) (M N : NetM G m) (x : Vec n m)
    (sm : Same t x M.cpt N.cpt) :
    numer A B t y M M x * marg N.joint B x = numer A B t y M N x * marg M.joint B x := by
  classical
  let I := off B x
  let f (i : Vec n m) (P Q : Tables n m) := if i = x then marg (law P) B x - marg (law Q) B x
    else delta B x i P Q
  have pf (i) : BiPol (f i) := by
    by_cases h : i = x
    · simp only [f,h,ite_true]
      intro P Q U V
      simpa only [neg_one_mul,sub_eq_add_neg] using pol_add (alg_margin B x P Q)
        (pol_mul (show Pol (fun _ => -1) from ⟨0,deg_const 0 _⟩) (alg_margin B x U V))
    simp only [f,h,ite_false]; exact deltaPol _ _ _
  have w (i) (hi : i ∈ I) : ∃ P Q, Twin G t x P Q ∧ f i P Q ≠ 0 := by
    by_cases h : i = x
    · obtain ⟨v,hv',_⟩ := anc_iff_reaches.mp act.1
      obtain ⟨P,Q,s,_,d⟩ := distinguishPair hm tb act.1 x (fun j => (Classical.choose (otherVal hm (x j) (x j)))) hv'
        (Classical.choose_spec (otherVal hm (x v) (x v))).1.symm (act.2 _ hv')
      exact ⟨P,Q,s,by simp [f,h,sub_ne_zero.mpr d]⟩
    obtain ⟨v,hv',d⟩ : ∃ v ∈ B, x v ≠ i v := by
      by_contra! hn; apply h; funext v
      by_cases b : v ∈ B
      · exact (hn v b).symm
      simp only [I,off,mem_filter] at hi; exact hi.2 _ b
    obtain ⟨P,Q,s,d,_⟩ := distinguishPair hm tb act.1 x i hv' d (act.2 _ hv')
    exact ⟨P,Q,s,by simpa [f,h] using d⟩
  obtain ⟨U,V,uv,ok⟩ := forcePair (by omega : 0 < m) x I f pf w
  let P := segment U.cpt M.cpt
  let Q := segment V.cpt N.cpt
  let F (s : ℝ) := ∏ i ∈ I, f i (P s) (Q s)
  have fp : Pol F := pol_prod _ _ (fun i => pf i _ _ _ _)
  have f0 : F 0 ≠ 0 := by
    have e (R S : Tables n m) : segment R S 0 = R := by funext i z v; simp [segment]
    simp only [F,P,Q,e]; exact prod_ne_zero_iff.mpr ok
  let D := insert t (A ∪ B)
  let l (z : Vec n m) (s : ℝ) := (marg (law (P s)) (A ∪ B) z * marg (law (Q s)) B x -
        marg (law (Q s)) (A ∪ B) z * marg (law (P s)) B x) * marg (law (P s)) ({y} ∪ D) z
  let d (z : Vec n m) (s : ℝ) := marg (law (P s)) D z
  have norm (L : NetM G m) : Normal G L.cpt := ⟨L.local_,fun _ _ _ => (L.pos _ _ _).le,L.norm⟩
  have ex (s : ℝ) (hs : 0 < s) (he : s ≤ 1) :
      ∃ L R : NetM G m, L.cpt = P s ∧ R.cpt = Q s := by
    rcases he.eq_or_lt with rfl|he
    · exact ⟨M,N,by funext i z v; simp [P,segment],by funext i z v; simp [Q,segment]⟩
    obtain ⟨L,l⟩ := segModel U (norm M) s hs he
    obtain ⟨R,r⟩ := segModel V (norm N) s hs he
    exact ⟨L,R,l,r⟩
  have eq (s : ℝ) (L R : NetM G m) (el : L.cpt = P s) (er : R.cpt = Q s) :
      (∑ z ∈ off A x, l z s / d z s) =
      numer A B t y L L x * marg R.joint B x - numer A B t y L R x * marg L.joint B x := by
    simp only [l,d,← el,← er,numer,cond,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl; intro z _
    unfold D law Model.joint; ring
  let g (s : ℝ) := ∑ z ∈ off A x, l z s * ∏ j ∈ (off A x).erase z, d j s
  have gp : Pol g := pol_sum _ _ fun z => pol_mul
    (show Pol (l z) from by
      unfold l
      apply pol_mul _ (alg_margin _ _ _ _)
      have h₁ := pol_mul (alg_margin (A ∪ B) z U.cpt M.cpt) (alg_margin B x V.cpt N.cpt)
      have h₂ := pol_mul (alg_margin (A ∪ B) z V.cpt N.cpt) (alg_margin B x U.cpt M.cpt)
      simpa only [neg_one_mul,sub_eq_add_neg] using
        pol_add h₁ (pol_mul (show Pol (fun _ => -1) from ⟨0,deg_const 0 _⟩) h₂))
    (pol_prod _ _ fun j => alg_margin _ _ _ _)
  have mprod (s : ℝ) (hs : 0 < s) (he : s ≤ 1) :
      g s = (∑ z ∈ off A x, l z s / d z s) * ∏ i ∈ off A x, d i s := by
    obtain ⟨L,_,el,_⟩ := ex s hs he
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have ni : d i s ≠ 0 := by unfold d; rw [← el]; exact massPos L D i
    rw [← mul_prod_erase _ (fun j => d j s) hi, ← mul_assoc,div_mul_cancel₀ _ ni]
  have zero : g 1 = 0 := by
    refine pol_cancel fp gp (pol_zero (pol_mul fp gp) ?_) f0 1
    intro s hs he
    by_cases h : F s = 0
    · rw [h,zero_mul]
    obtain ⟨L,R,el,er⟩ := ex s hs he.le
    have nn (i) (hi : i ∈ I) : f i L.cpt R.cpt ≠ 0 := by
      rw [el,er]; exact prod_ne_zero_iff.mp h _ hi
    have e := poleSelect ab ta tb hv L R x (by rw [el,er]; exact segSame uv sm s)
      (by
        have h := nn x (by simp [I,off])
        simp only [f,ite_true] at h; exact sub_ne_zero.mp h)
      (fun z hz => by simpa only [f,ite_eq_right (ne_of_mem_erase hz)] using nn z (mem_of_mem_erase hz))
    rw [mprod s hs he.le,eq s L R el er,e,sub_self,zero_mul,mul_zero]
  have ep : M.cpt = P 1 := by funext i w v; simp [P,segment]
  have eq' : N.cpt = Q 1 := by funext i w v; simp [Q,segment]
  rw [mprod 1 zero_lt_one le_rfl,eq 1 M N ep eq'] at zero
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp zero).resolve_right (prod_ne_zero_iff.mpr fun i _ => by
    unfold d; rw [← ep]; exact massPos M D i)
end
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}
theorem test_marginal {card : Fin n → ℕ} (P : (∀ i, Fin (card i)) → ℝ)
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


theorem weightedPair (hm : 3 ≤ m) (ab : Disjoint A B) (ta : t ∉ A) (tb : t ∉ B)
    (act : Active G t B) (hv : ValidS G t y A B) (M N : NetM G m) (x : Vec n m)
    (sm : Same t x M.cpt N.cpt) (ny : y ∉ insert t (A ∪ B)) (g : Fin m → ℝ) :
    ∑ z ∈ off A x, (cond M.joint A B z - cond N.joint A B z) *
        (marg (fun w => g (w y) * M.joint w) (insert t (A ∪ B)) z /
          marg M.joint (insert t (A ∪ B)) z) = 0 := by
  have ya : y ∉ A := fun e => ny (mem_insert_of_mem (mem_union_left _ e))
  have yb : y ∉ B := fun e => ny (mem_insert_of_mem (mem_union_right _ e))
  have ty : t ≠ y := fun e => ny (e ▸ mem_insert_self _ _)
  let D := insert t (A ∪ B)
  have eq (v : Fin m) :
      ∑ z ∈ off A x, (cond M.joint A B z - cond N.joint A B z) *
        (marg M.joint (insert y D) (Function.update z y v) / marg M.joint D z) = 0 := by
    let u := Function.update x y v
    have su : Same t u M.cpt N.cpt := ⟨sm.1,fun w => by unfold u; rw [Function.update_of_ne ty]; exact sm.2 w⟩
    have e := selectAll hm ab ta tb act hv M N u su
    have h (L : NetM G m) :
        ∑ z ∈ off A x, cond L.joint A B z *
          (marg M.joint (insert y D) (Function.update z y v) / marg M.joint D z) =
          numer A B t y M L u / marg L.joint B u := by
      rw [numer,sum_div]
      apply sum_nbij' (fun z => Function.update z y v) (fun z => Function.update z y (x y))
      · intro z hz; simp only [off,mem_filter,mem_univ,true_and] at *
        intro i hi; by_cases h : i = y <;> simp [u,h,Function.update_of_ne,hz i hi]
      · intro z hz; simp only [off,mem_filter,mem_univ,true_and] at *
        intro i hi; by_cases h : i = y
        · simp [h]
        rw [Function.update_of_ne h,hz i hi]; exact Function.update_of_ne h _ _
      · intro z hz; simp only [off,mem_filter] at hz
        rw [Function.update_idem,← hz.2 _ ya,Function.update_eq_self]
      · intro z hz; simp only [off,mem_filter] at hz
        have p := hz.2 _ ya; simp [u] at p
        rw [Function.update_idem,← p,Function.update_eq_self]
      intro z hz
      simp only [off,mem_filter] at hz
      have fix (P : Vec n m → ℝ) (S) (h : y ∉ S) :
          marg P S (Function.update z y v) = marg P S z :=
        marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi h) _ _
      have bz : marg L.joint B z = marg L.joint B u := marg_congr _ _ fun i hi =>
        (hz.2 _ (disjoint_right.mp ab hi)).trans (Function.update_of_ne (ne_of_mem_of_not_mem hi yb) _ _).symm
      simp only [cond,singleton_union,fix L.joint (A ∪ B) (by simp [ya,yb]),fix M.joint D ny,bz,D]
      ring
    simp only [sub_mul,sum_sub_distrib,h,sub_eq_zero]
    exact (div_eq_div_iff (massPos M B u) (massPos N B u)).mpr e
  simp only [← test_marginal M.joint y g ny,sum_div,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun v _ => ?_
  rw [← mul_zero (g v),← eq v,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem pairTransfer (hm : 3 ≤ m) (ab : Disjoint A B) (ta : t ∉ A) (tb : t ∉ B)
    (act : Active G t B) (hv : ValidS G t y A B) (M N : NetM G m) (x : Vec n m)
    (sm : Same t x M.cpt N.cpt) (ny : y ∉ insert t (A ∪ B)) (g : Fin m → ℝ)
    (H : Finset (Fin n)) (L : Fin n → Vec n m → Fin m → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (norm' : ∀ i w, ∑ v, N.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (insert t (A ∪ B)) z = 0) :
    ∑ z ∈ off A x, (cond M.joint A B z - cond N.joint A B z) *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (insert t (A ∪ B)) z /
        marg M.joint (insert t (A ∪ B)) z) = 0 := by
  classical
  let f (w : Fin n → Fin m) (i : Fin n) := L i w (w i)
  let K (s : ℝ) (w : Fin n → Fin m) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : Fin n → Fin m) := M.joint w * ∏ i, K s w i
  let q (z : Fin n → Fin m) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (insert t (A ∪ B)) z
  have expn (s : ℝ) (w : Fin n → Fin m) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : Fin n → Fin m) :
      marg (fun w => g (w y) * P s w) (insert t (A ∪ B)) z = (1-s)^H.card * q z := by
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

  let Q (s : ℝ) (w : Vec n m) := N.joint w * ∏ i, K s w i
  have ex (s : ℝ) (hs : 0 < s) (he : s ≤ 1) :
      ∃ U V : NetM G m, U.joint = P s ∧ V.joint = Q s ∧ Same t x U.cpt V.cpt := by
    let make (M : NetM G m) (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0) : NetM G m := {
      cpt := fun i w v => M.cpt i w v * ((1-s) * L i w v + 1)
      local_ := by intro i w w' h; rw [M.local_ _ _ _ h,loc _ _ _ h]
      pos := by
        intro i w v
        apply mul_pos (M.pos _ _ _)
        linarith [mul_le_mul_of_nonneg_left (small i w v) (sub_nonneg.mpr he)]
      norm := by
        intro i w
        simp only [mul_add,mul_one,mul_left_comm (M.cpt i w _) (1-s),sum_add_distrib,
          ← mul_sum,norm,M.norm,mul_zero,zero_add]
    }

    refine ⟨make M norm,make N norm',?_,?_,?_,?_⟩
    · funext w; simp only [make,P,Model.joint,prod_mul_distrib]; rfl
    · funext w; simp only [make,Q,Model.joint,prod_mul_distrib]; rfl
    · intro i h; funext w v; simp only [make,sm.1 i h]
    · intro w; simp only [make,sm.2]
  let D := insert t (A ∪ B)
  let num (z : Vec n m) (s : ℝ) := (marg (P s) (A ∪ B) z * marg (Q s) B z -
    marg (Q s) (A ∪ B) z * marg (P s) B z) * q z
  let den (z : Vec n m) (s : ℝ) := marg (P s) B z * marg (Q s) B z * marg (P s) D z
  have pol (J : Vec n m → ℝ) (S : Finset (Fin n)) (z : Vec n m) :
      Pol (fun s => marg (fun w => J w * ∏ i, K s w i) S z) := by
    apply pol_sum _ (fun w s => J w * ∏ i, K s w i)
    intro w
    refine pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_)
    intro i
    refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
    intro s; unfold K; ring
  have pn (z) : Pol (num z) := by
    refine pol_mul ?_ ⟨0,deg_const 0 _⟩
    have a := pol_mul (pol M.joint (A ∪ B) z) (pol N.joint B z)
    have b := pol_mul (pol N.joint (A ∪ B) z) (pol M.joint B z)
    simpa only [neg_one_mul,sub_eq_add_neg] using
      pol_add a (pol_mul (show Pol (fun _ => -1) from ⟨0,deg_const 0 _⟩) b)
  have frac (z s) (p : marg (P s) B z ≠ 0) (q' : marg (Q s) B z ≠ 0) :
      num z s / den z s = (cond (P s) A B z - cond (Q s) A B z) * (q z / marg (P s) D z) := by
    rw [cond,cond,div_sub_div _ _ p q',div_mul_div_comm,mul_comm (marg (P s) B z) (marg (Q s) (A ∪ B) z)]
  have pd (z s) (hs : 0 < s) (he : s ≤ 1) : 0 < den z s := by
    obtain ⟨U,V,u,v,_⟩ := ex s hs he
    unfold den; rw [← u,← v]; exact mul_pos (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)) (positive_margin _ _ _)
  have l : ∑ z ∈ off A x, num z 1 / den z 1 = 0 := by
    apply interpolate_sum _ num den (fun _ => 0) pn (fun z => pol_mul (pol_mul
      (pol M.joint _ _) (pol N.joint _ _)) (pol M.joint _ _)) ⟨0,deg_const 0 _⟩ pd zero_lt_one le_rfl
    intro s hs he
    obtain ⟨U,V,u,v,su⟩ := ex s hs he.le
    have e := weightedPair hm ab ta tb act hv U V x su ny g
    rw [u,v] at e
    apply mul_left_cancel₀ (pow_pos (sub_pos.mpr he) H.card).ne'
    rw [mul_zero,← e,mul_sum]
    apply sum_congr rfl
    intro z _
    rw [frac _ _ (by rw [← u]; exact massPos _ _ _) (by rw [← v]; exact massPos _ _ _),signed]
    unfold D; ring
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  have eq : Q 1 = N.joint := by funext w; simp [Q,K]
  rw [← l]
  refine sum_congr rfl fun z _ => ?_
  rw [frac _ _ (by rw [ep]; exact massPos _ _ _) (by rw [eq]; exact massPos _ _ _),ep,eq]
end
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}
noncomputable def lhsV (H A B : Finset (Fin n)) (t : Fin n) (P : Test G) :=
  ∑ z ∈ off A P.x, cond P.M.joint A B z * (
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) (insert t (A ∪ B)) z / marg P.M.joint (insert t (A ∪ B)) z))

theorem pair_lhs (P Q : Test G) (H : Finset (Fin n)) :
    lhsV H A B t (pairTest P Q) = lhsV H A B t P * lhsV H A B t Q := by
  let f (U : Test G) (z : Vec n U.k) :=
    cond U.M.joint A B z * (
      (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) (insert t (A ∪ B)) z / marg U.M.joint (insert t (A ∪ B)) z))
  have e (U : Test G) : lhsV H A B t U = marg (f U) Aᶜ U.x := by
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


theorem normCond (M : NetM G m) (ab : Disjoint A B) (x : Vec n m) :
    ∑ z ∈ off A x, cond M.joint A B z = 1 := by
  have eq (z) (hz : z ∈ off A x) : marg M.joint B z = marg M.joint B x := by
    simp only [off,mem_filter] at hz
    exact marg_congr _ _ fun i hi => hz.2 _ (disjoint_right.mp ab hi)
  simp only [cond]
  rw [sum_congr rfl (fun z hz => congrArg (marg M.joint (A ∪ B) z / ·) (eq z hz)),
    ← sum_div,sumMargSet M.joint ab,div_self (massPos M B x)]

theorem adjWide (M : NetM G m) (x : Scene n m) (ab : Disjoint A B) (f : Vec n m → ℝ) :
    (∑ z ∈ off A x, cond (wide M).joint A B z * f (core ∘ z)) =
    ∑ z ∈ off A (core ∘ x), cond M.joint A B z * f z := by
  let r (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n
  let c := (r (A ∪ B) / r B) * (tagSet Aᶜ).card
  have wc (z : Scene n m) (U V : Finset (Fin n)) :
      cond (wide M).joint U V z = r (U ∪ V) / r V * cond M.joint U V (core ∘ z) := by
    have e (S : Finset (Fin n)) : marg (wide M).joint S z = r S * marg M.joint S (core ∘ z) := by
      simpa only [mul_one] using wide_marg M S z (fun _ => 1)
    rw [cond,cond,e,e,div_mul_div_comm]
  have expand (g : Vec n m → ℝ) :
      (∑ z ∈ off A x, cond (wide M).joint A B z * g (core ∘ z)) =
      c * ∑ z ∈ off A (core ∘ x), cond M.joint A B z * g z := by
    unfold c
    rw [mul_assoc,← expand_off,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [wc,mul_assoc]
  have one := expand (fun _ => 1)
  simp only [mul_one,normCond _ ab] at one
  rw [expand,← one,one_mul]

theorem networkPair (hg : Acyclic G) (hm : 3 ≤ m) (ab : Disjoint A B) (ta : t ∉ A) (tb : t ∉ B)
    (act : Active G t B) (hv : ValidS G t y A B)
    (ny : y ∉ insert t (A ∪ B)) (N : Network G (insert t (A ∪ B)) t y)
    (M J : NetM G m) (x : Vec n m) (sm : Same t x M.cpt J.cpt)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ (insert t (A ∪ B)) → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0)
    (norm' : ∀ i ∈ N.H, i ∈ insert t (A ∪ B) → ∀ z,
      ∑ v, J.cpt i z v * K i (Function.update z i v) = 0) :
    lhsV N.H A B t (⟨m,M,x,K,loc,bound⟩ : Test G) =
    lhsV N.H A B t (⟨m,J,x,K,loc,bound⟩ : Test G) := by
  classical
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
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (insert t (A ∪ B)) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply marked_zero hg ny N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)

  have sw : Same t z (wide M).cpt (wide J).cpt := by
    refine ⟨fun i hi => ?_, fun w => ?_⟩
    · funext w v; simp [wide,sm.1 i hi]
    · simp [wide,core,z,sm.2]
  have mc : 3 ≤ Fintype.card (Fin m × Shade n) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact hm.trans (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  have e := pairTransfer mc ab ta tb act hv (wide M) (wide J) z sw ny g N.H L ll
    (marked_norm hg N M K norm) (marked_norm hg N J K norm')
    (fun i w v => marked_bound N bound i _) zero
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,marked_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) (insert t (A ∪ B)) u / marg (wide M).joint (insert t (A ∪ B)) u =
        marg (fun w => M.joint w * k w) (insert t (A ∪ B)) (core ∘ u) / marg M.joint (insert t (A ∪ B)) (core ∘ u) := by
    have h := wide_marg M (insert t (A ∪ B)) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h

  simp only [e',ratio,sub_mul,sum_sub_distrib,sub_eq_zero] at e
  let f := fun v => marg (fun w => M.joint w * k w) (insert t (A ∪ B)) v / marg M.joint (insert t (A ∪ B)) v
  rw [adjWide M z ab f,adjWide J z ab f,zx] at e
  refine e.trans (sum_congr rfl fun w hw => ?_)
  simp only [off,mem_filter] at hw
  let D := insert t (A ∪ B)
  have ew := hw.2 _ ta
  have q : marg (fun u => M.joint u * k u) D w = marg (fun u => J.joint u * k u) D w := by
    rw [marg_eq_agree,marg_eq_agree]
    refine sum_congr rfl fun a ha => ?_
    congr 1
    apply prod_congr rfl
    intro i _
    by_cases h : i = t
    · subst i; rw [(mem_agree.mp ha t (mem_insert_self _ _)).trans ew,sm.2]
    rw [sm.1 i h]
  unfold f
  rw [q,sameMargin sm (mem_insert_self t (A ∪ B)) ew]


theorem coverGroup (ny : y ∉ A)
    (bad : ∀ a ∈ B, a ∈ A ∧ ¬ DSep G {y} {a} (A \ {a})) (t : Fin n) :
    ∃ N : Network G A t y, ∀ a ∈ B, ∃ c ∈ N.H, a ∈ insert c (G c) := by
  classical
  let U := ancestors G (insert y A)
  let L (v : Fin n) := ∀ P : Fin n → Prop, P y →
    (∀ c ∈ U, ∀ j ∈ G c, j ∉ A → (P j ↔ P c)) → P v
  let H := univ.filter L
  have mem (v) : v ∈ H ↔ L v := by simp [H]
  have ym : y ∈ H := (mem _).mpr fun _ h _ => h
  have sub : H ⊆ U := by
    intro i hi
    refine (mem _).mp hi (fun i => i ∈ U) (ancSelf _ _ (mem_insert_self _ _)) ?_
    exact fun _ hc _ e _ => iff_of_true (paClosed _ _ hc e) hc
  have edge {c j} (hu : c ∈ U) (e : j ∈ G c) (nj : j ∉ A) : j ∈ H ↔ c ∈ H := by
    rw [mem,mem]
    exact ⟨fun l P hy h => (h c hu j e nj).mp (l P hy h),
      fun l P hy h => (h c hu j e nj).mpr (l P hy h)⟩
  let E := (univ : Finset (Fin n × Fin n)).filter fun e =>
    e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  have em (i j) : (i,j) ∈ E ↔ j ∈ H ∧ i ∉ A ∧ i ∈ G j := by simp [E]


  have yA := ny
  have out (i) (hi : i ∈ H) (ni : i ∉ A) (ny : i ≠ y) : ∃ j, (i,j) ∈ E := by
    obtain ⟨d,hd,q⟩ := (anc_iff_reaches).mp (sub hi)
    rcases q.cases_head with rfl | ⟨j,e,r⟩
    · exact ((mem_insert.mp hd).elim ny ni).elim
    have uj := (anc_iff_reaches).mpr ⟨d,hd,r⟩
    exact ⟨j,(em i j).mpr ⟨(edge uj e ni).mp hi,ni,e⟩⟩
  have conn (S : Finset (Fin n)) (ss : S ⊆ H) (sy : y ∈ S)
      (he : ∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S) : S = H := by
    refine Subset.antisymm ss ?_
    intro v hv
    apply (mem _).mp hv (fun i => i ∈ S) sy
    intro c hc j e nj
    by_cases h : c ∈ H
    · exact he (j,c) ((em _ _).mpr ⟨h,nj,e⟩)
    exact iff_of_false (fun h' => h ((edge hc e nj).mp (ss h'))) fun h' => h (ss h')
  let N : Network G A t y := {
    H := H, E := E, start := ym, exit := out, connected := conn
    edge := by
      rintro ⟨i,j⟩ he
      obtain ⟨hj,ni,e⟩ := (em _ _).mp he
      exact ⟨(edge (sub hj) e ni).mpr hj,hj,ni,e⟩
  }

  have cover (a) (ha : a ∈ A) (bad : ¬ DSep G {y} {a} (A \ {a})) :
      ∃ c ∈ N.H, a ∈ insert c (G c) := by
    by_contra hn
    apply bad
    have hu : {y} ∪ {a} ∪ (A \ {a}) = insert y A := by
      rw [union_assoc, ← insert_eq, ← insert_eq, ← erase_eq, insert_erase ha]
    apply sep_coloring (fun i => i ∈ H ∧ i ∉ A)
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact ⟨ym,yA⟩
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact fun h => h.2 ha
    rw [hu]
    intro c hc i hi ni j hj nj
    have prop (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A \ {a}) :
        (k ∈ H ∧ k ∉ A) ↔ c ∈ H := by
      have ne (h : c ∈ H) : k ∉ A := by
        intro m
        have e : k = a := by_contra fun h => nk (mem_sdiff.mpr ⟨m,by simp [h]⟩)
        exact hn ⟨c,h,e ▸ hk⟩
      rcases mem_insert.mp hk with rfl|e
      · exact ⟨And.left,fun h => ⟨h,ne h⟩⟩
      exact ⟨fun h => (edge hc e h.2).mp h.1,fun h => ⟨(edge hc e (ne h)).mpr h,ne h⟩⟩
    exact (prop i hi ni).trans (prop j hj nj).symm

  exact ⟨N,fun a ha => cover _ (bad _ ha).1 (bad _ ha).2⟩
end
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B H : Finset (Fin n)}

noncomputable def evalK (H A B : Finset (Fin n)) (t : Fin n)
    (M L : NetM G m) (x : Vec n m) (k : Vec n m → ℝ) :=
  ∑ z ∈ off A x, cond L.joint A B z *
    (marg (fun w => M.joint w * k w) (insert t (A ∪ B)) z / marg M.joint (insert t (A ∪ B)) z)

noncomputable def pin (A : Finset (Fin n)) (u : Vec n m) (k : Vec n m → ℝ) (w : Vec n m) :=
  if ∀ i ∈ A, w i = u i then k w else 0

theorem evalPin (M L : NetM G m) (x u : Vec n m) (k : Vec n m → ℝ)
    (eq : ∀ i ∉ A, u i = x i) :
    evalK H A B t M L x (pin A u k) = cond L.joint A B u *
      (marg (fun w => M.joint w * k w) (insert t (A ∪ B)) u /
        marg M.joint (insert t (A ∪ B)) u) := by
  have hu : u ∈ off A x := by simpa [off] using eq
  rw [evalK,sum_eq_single_of_mem u hu]
  · apply congrArg (cond L.joint A B u * ·); apply congrArg (· / marg M.joint (insert t (A ∪ B)) u)
    apply sum_congr rfl
    intro w hw
    simp only [mem_filter] at hw
    change M.joint w * pin A u k w = M.joint w * k w
    rw [pin,ite_eq_left (fun i hi => hw.2 _ (mem_insert_of_mem (mem_union_left _ hi)))]
  intro z hz ne
  have h : marg (fun w => M.joint w * pin A u k w) (insert t (A ∪ B)) z = 0 := by
    apply sum_eq_zero
    intro w hw
    simp only [off,mem_filter] at hw hz
    rw [pin,ite_eq_right,mul_zero]
    intro e
    apply ne; funext i
    by_cases hi : i ∈ A
    · exact (hw.2 _ (mem_insert_of_mem (mem_union_left _ hi))).symm.trans (e _ hi)
    exact (hz.2 i hi).trans (eq _ hi).symm
  rw [h,zero_div,mul_zero]

theorem separateTest (hm : 3 ≤ m) (ac : Acyclic G) (ta : t ∉ A)
    (ab : Disjoint A B) (ha : a ∈ H) (av : a ∈ insert t (A ∪ B))
    (cov : ∀ i ∈ A, ∃ j ∈ H, i ∈ insert j (G j))
    (M N : NetM G m) (x u : Vec n m) (sm : Same t x M.cpt N.cpt)
    (dif : u a ≠ x a) (eu : ∀ i, i ≠ a → u i = x i)
    (change : a ∈ A → delta (A ∪ B) x u M.cpt N.cpt ≠ 0) :
    ∃ P : Test G, Center P a ∧ lhsV H A B t P ≠ 0 := by
  classical
  let f (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ insert i (G i), j ∈ A → j ≠ a → w j = x j then 1 else 0
  let D (w : Vec n m) := (if w a = x a then M.cpt a w (u a) else 0) -
      (if w a = u a then M.cpt a w (x a) else 0)
  let K (i : Fin n) (w : Vec n m) := f i w * (if i = a then D w else 1)
  have loc (i w z) (h : ∀ j ∈ insert i (G i), w j = z j) : K i w = K i z := by
    have eq : f i w = f i z := by
      unfold f; congr 1
      exact propext (forall₂_congr fun j hj => by rw [h _ hj])
    by_cases hi : i = a
    · subst i
      simp only [K,eq,D,h _ (mem_insert_self _ _),M.local_ a w z (fun j hj => h j (mem_insert_of_mem hj))]
    simp [K,hi,eq]
  have bd (i w) : |K i w| ≤ 1 := by
    have le (v) : M.cpt a w v ≤ 1 :=
      (single_le_sum (s := univ) (f := M.cpt a w) (fun _ _ => (M.pos _ _ _).le) (mem_univ v)).trans_eq (M.norm _ _)
    have b : |D w| ≤ 1 := by
      rw [abs_le]; unfold D
      split_ifs <;> constructor <;> linarith [M.pos a w (x a),M.pos a w (u a),le (x a),le (u a)]
    unfold K f; split_ifs <;> simp [b]
  let T (L : NetM G m) : Test G := ⟨m,L,x,K,loc,bd⟩
  have ce (L : NetM G m) (el : L.cpt a = M.cpt a) : Center (T L) a := by
    intro z
    change (∑ v, L.cpt a z v * K a (Function.update z a v)) = 0
    have fe (v : Fin m) : f a (Function.update z a v) = f a z := by
      unfold f; congr 1
      exact propext (forall₂_congr fun j hj => forall_congr' fun _ => forall_congr' fun h => by rw [Function.update_of_ne h])
    have pe (v : Fin m) : M.cpt a (Function.update z a v) = M.cpt a z := by
      obtain ⟨r,d⟩ := ac
      exact M.local_ _ _ _ (fun j hj => Function.update_of_ne (ne_of_apply_ne r (d a j hj).ne) _ _)
    simp only [K,fe,ite_true,D,pe,Function.update_self,el,mul_sub,mul_ite,mul_zero,sum_sub_distrib,
      sum_ite_eq',mem_univ]
    ring
  let g (z : Vec n m) (w : Vec n m) := M.cpt a w (z a)
  have prodK (w) : ∏ i ∈ H, K i w =
      pin A x (g u) w - (if a ∈ A then pin A u (g x) w else
        if w a = u a then pin A x (g x) w else 0) +
        (if a ∉ A ∧ w a ≠ x a then -pin A x (g u) w else 0) := by
    rw [show (∏ i ∈ H, K i w) = (∏ i ∈ H, f i w) * D w by simp only [K,prod_mul_distrib,prod_ite_eq',ite_eq_left ha]]
    by_cases e : ∀ i ∈ A, i ≠ a → w i = x i
    · rw [prod_eq_one (fun i _ => show f i w = 1 from ite_eq_left fun j _ hj => e j hj),one_mul]
      by_cases aa : a ∈ A
      · have xx : (∀ i ∈ A, w i = x i) ↔ w a = x a := ⟨fun p => p a aa,fun p i hi =>
          if h : i = a then h.symm ▸ p else e i hi h⟩
        have uu : (∀ i ∈ A, w i = u i) ↔ w a = u a := ⟨fun p => p a aa,fun p i hi =>
          if h : i = a then h.symm ▸ p else (e i hi h).trans (eu i h).symm⟩
        simp [pin,aa,xx,uu,D,g]
      have all (i) (hi : i ∈ A) := e i hi (ne_of_mem_of_not_mem hi aa)
      simp [pin,all,aa,D,g]
      split_ifs <;> ring
    push Not at e
    obtain ⟨i,hi,ne,h⟩ := e
    obtain ⟨j,hj,ij⟩ := cov i hi
    rw [prod_eq_zero hj (show f j w = 0 from ite_eq_right fun p => h (p i ij hi ne))]
    have hx : ¬∀ k ∈ A, w k = x k := fun p => h (p i hi)
    have hu : ¬∀ k ∈ A, w k = u k := fun p => h ((p i hi).trans (eu i ne))
    simp [pin,hx,hu]
  let V := insert t (A ∪ B)
  have pos (v z : Vec n m) : 0 < marg (fun w => M.joint w * g v w) V z / marg M.joint V z :=
    div_pos (marg_pos (fun w => (mul_pos (joint_pos M w) (M.pos _ _ _)).le) _
      (mul_pos (joint_pos M z) (M.pos _ _ _))) (positive_margin _ _ _)
  by_cases aa : a ∈ A
  · have en : N.cpt a = M.cpt a := (sm.1 _ (ne_of_mem_of_not_mem aa ta)).symm
    by_contra hn
    let r (v z : Vec n m) := marg (fun w => M.joint w * g v w) V z / marg M.joint V z
    have zero (L : NetM G m) (el : L.cpt a = M.cpt a) (s : Same t x M.cpt L.cpt) :
        marg L.joint (A ∪ B) x * r u x = marg L.joint (A ∪ B) u * r x u := by
      have l : lhsV H A B t (T L) = 0 := by_contra fun e => hn ⟨_,ce L el,e⟩
      have eq : lhsV H A B t (T L) =
          evalK H A B t M L x (pin A x (g u)) - evalK H A B t M L x (pin A u (g x)) := by
        rw [lhsV,evalK,evalK,← sum_sub_distrib]
        refine sum_congr rfl fun z hz => ?_
        simp only [off,mem_filter] at hz
        dsimp only [T]
        have h (w : Vec n m) (hw : ∀ i ∈ V, w i = z i) : L.joint w = M.joint w := by
          apply prod_congr rfl; intro i _
          by_cases hi : i = t
          · subst i; rw [(hw t (mem_insert_self _ _)).trans (hz.2 t ta),s.2]
          rw [s.1 _ hi]
        have ap : marg (fun w => L.joint w * ∏ i ∈ H, K i w) V z =
            marg (fun w => M.joint w * pin A x (g u) w) V z - marg (fun w => M.joint w * pin A u (g x) w) V z := by
          simp only [marg_eq_agree,← sum_sub_distrib]
          refine sum_congr rfl fun w hw => ?_
          rw [h _ (mem_agree.mp hw),prodK]
          simp [aa,mul_sub]
        rw [ap,← sameMargin s (mem_insert_self t (A ∪ B)) (hz.2 t ta)]
        -- The sum weights use L in both terms.
        ring
      rw [eq,evalPin M L x x _ (fun _ _ => rfl),evalPin M L x u _ (fun i hi => eu i (ne_of_mem_of_not_mem aa hi).symm),
        sub_eq_zero] at l
      unfold cond at l
      have eb : marg L.joint B u = marg L.joint B x :=
        marg_congr _ _ (fun i hi => eu i (ne_of_mem_of_not_mem hi (disjoint_left.mp ab aa)))
      rw [eb,div_mul_eq_mul_div,div_mul_eq_mul_div,div_left_inj' (massPos L B x)] at l
      exact l
    have p := zero M rfl ⟨fun _ _ => rfl,fun _ => rfl⟩
    have q := zero N en sm
    apply change aa
    rw [delta,sub_eq_zero]
    apply mul_right_cancel₀ (pos u x).ne'
    change marg M.joint _ _ * marg N.joint _ _ * r u x = marg N.joint _ _ * marg M.joint _ _ * r u x
    rw [mul_right_comm, p,mul_right_comm (marg N.joint _ x),q]; ring
  refine ⟨T M,ce M rfl,?_⟩
  have e : lhsV H A B t (T M) = evalK H A B t M M x (pin A x (g u)) := by
    rw [lhsV,evalK]
    refine sum_congr rfl fun z hz => ?_
    simp only [off,mem_filter] at hz
    dsimp only [T]
    congr 2
    rw [marg_eq_agree,marg_eq_agree]
    apply sum_congr rfl
    intro w hw
    have wa := (mem_agree.mp hw a av).trans (hz.2 a aa)
    rw [prodK]; simp [aa,wa,dif.symm]
  rw [e,evalPin M M x x _ (fun _ _ => rfl)]
  exact (mul_pos (div_pos (positive_margin M _ x) (positive_margin M B x)) (pos u x)).ne'
end
section
variable {n : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B : Finset (Fin n)}
def Live (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  ∀ i ∈ A, ¬ DSep G {t} {i} ((A ∪ B).erase i) ∧
    ¬ DSep G {y} {i} ((insert t (A ∪ B)) \ {i})

theorem activeImpossible (hg : Acyclic G) (ab : Disjoint A B) (ta : t ∉ A) (tb : t ∉ B)
    (ny : y ∉ insert t (A ∪ B)) (act : Active G t B) (hv : ValidS G t y A B)
    (live : Live G t y A B) (ne : A.Nonempty) : False := by
  classical
  obtain ⟨N,cov⟩ := coverGroup (B := A) ny (fun a ha => ⟨by simp [ha],(live _ ha).2⟩) t
  let x : State n := fun _ => 0
  let u (i) : State n := Function.update x i 1
  have dif (i) : u i i ≠ x i := by simp [u,x]
  have eu (i j) (e : j ≠ i) : u i j = x j := Function.update_of_ne e _ _
  have ex (i) (hi : i ∈ A) :
      ∃ M J : NetM G 4, Same t x M.cpt J.cpt ∧ delta (A ∪ B) x (u i) M.cpt J.cpt ≠ 0 := by
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp act.1
    have w := distinguishPair (by decide : 3 ≤ 4) (by simp [ta,tb] : t ∉ A ∪ B)
      (anc_iff_reaches.mpr ⟨v,mem_union_right _ hv,p⟩) x (u i) (mem_union_left _ hi) (dif i).symm (live i hi).1
    obtain ⟨M,J,e,f⟩ := forcePair (by decide : 0 < 4) x ({0} : Finset ℕ)
      (fun _ => delta (A ∪ B) x (u i)) (fun _ => deltaPol _ _ _) (G := G) (t := t)
      (by obtain ⟨P,Q,s,h,_⟩ := w; exact fun _ _ => ⟨P,Q,s,h⟩)
    exact ⟨M,J,e,f _ (mem_singleton_self _)⟩
  obtain ⟨a,aa⟩ := ne
  obtain ⟨M,J,mj,d⟩ := ex a aa
  let V := insert t (A ∪ B)
  have work (S : Finset (Fin n)) (sub : S ⊆ N.H ∩ V) :
      ∃ Q : Test G, 0 < Q.k ∧ lhsV N.H A B t Q ≠ 0 ∧ ∀ i ∈ S, Center Q i := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨4,M,x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,by change 0 < 4; decide,?_,by simp⟩
      have h (x) : marg M.joint V x / marg M.joint V x = 1 := div_self (massPos M _ _)
      simp only [Q,lhsV,prod_const_one,mul_one]
      simp only [show ∀ z, marg M.joint (insert t (A ∪ B)) z / marg M.joint (insert t (A ∪ B)) z = 1 from h,
        mul_one,normCond M ab,one_ne_zero,ne_eq,not_false_eq_true]
    | @insert i S _ ih =>
      obtain ⟨hi,hs⟩ := insert_subset_iff.mp sub
      obtain ⟨Q,q,nq,cq⟩ := ih hs
      obtain ⟨ih,iv⟩ := mem_inter.mp hi
      have e : ∃ P : Test G, Center P i ∧ lhsV N.H A B t P ≠ 0 := by
        by_cases ia : i ∈ A
        · obtain ⟨U,W,s,h⟩ := ex i ia
          exact separateTest (by decide) hg ta ab ih iv cov U W x (u i) s (dif i) (eu i) (fun _ => h)
        exact separateTest (by decide) hg ta ab ih iv cov M J x (u i) mj (dif i) (eu i) (fun h => (ia h).elim)
      obtain ⟨P,cp,np⟩ := e
      have p : 0 < P.k := Nat.zero_lt_of_lt (P.x t).isLt
      refine ⟨pairTest P Q,?_,?_,?_⟩
      · simp only [pairTest,Fintype.card_prod,Fintype.card_fin]; exact Nat.mul_pos p q
      · rw [pair_lhs]; exact mul_ne_zero np nq
      intro k hk
      apply pair_center
      rcases mem_insert.mp hk with rfl|hk
      · exact .inl cp
      exact .inr (cq _ hk)
  obtain ⟨Q,qp,nq,cq⟩ := work _ Subset.rfl
  let L (v : State n) (i : Fin n) (w : State n) : ℝ :=
    if ∀ j ∈ A, j ∈ insert i (G i) → w j = v j then 1 else 0
  let P (U : NetM G 4) (v : State n) : Test G :=
    ⟨4,U,x,L v,by
      intro i z w h; unfold L; congr 1
      exact propext (forall₂_congr fun j _ => forall_congr' fun e => by rw [h j e]),
      by intro i w; unfold L; split <;> simp⟩
  have cell (U : NetM G 4) (v : State n) (ev : ∀ i ∉ A, v i = x i) :
      lhsV N.H A B t (P U v) = cond U.joint A B v := by
    have p (w) : ∏ i ∈ N.H, L v i w = pin A v (fun _ => 1) w := by
      unfold pin; split
      next e => exact prod_eq_one (fun i _ => ite_eq_left fun j hj _ => e _ hj)
      next e =>
        obtain ⟨i,hi,ne⟩ := not_forall₂.mp e
        obtain ⟨j,hj,ij⟩ := cov _ hi
        exact prod_eq_zero hj (ite_eq_right fun f => ne (f i hi ij))
    simp only [lhsV,P,p]
    change evalK N.H A B t U U x _ = _
    rw [evalPin U U x v _ ev]
    simp only [mul_one,div_self (massPos U _ _)]
  have eq (v : State n) (ev : ∀ i ∉ A, v i = x i) :
      cond M.joint A B v = cond J.joint A B v := by
    let U := pairTest (P M v) Q
    let W := pairTest (P J v) Q
    have same : Same t U.x U.M.cpt W.M.cpt := by
      constructor
      · intro i hi; funext w b; simp only [U,W,pairTest,P,mj.1 _ hi]
      intro w; simp only [U,W,pairTest,P,zipV,Equiv.symm_apply_apply,mj.2]
    have hc (T : NetM G 4) (i) (h : i ∈ N.H) (iv : i ∈ V) :
        Center (pairTest (P T v) Q) i :=
      pair_center _ _ _ (.inr (cq _ (mem_inter.mpr ⟨h,iv⟩)))
    have big : 3 ≤ U.k := by
      simp only [U,pairTest,P,Fintype.card_prod,Fintype.card_fin]; omega
    have k : lhsV N.H A B t U = lhsV N.H A B t W :=
      networkPair hg big ab ta tb act hv ny N U.M W.M U.x same U.K U.loc U.bd (hc M) (hc J)
    unfold U W at k
    rw [pair_lhs,pair_lhs,cell M v ev,cell J v ev] at k
    exact mul_right_cancel₀ nq k
  have e := eq x (fun _ _ => rfl)
  have f := eq (u a) (fun i hi => eu a i (ne_of_mem_of_not_mem aa hi).symm)
  have b (U : NetM G 4) : marg U.joint B (u a) = marg U.joint B x :=
    marg_congr _ _ fun i hi => eu a i (ne_of_mem_of_not_mem hi (disjoint_left.mp ab aa))
  rw [cond,cond,div_eq_div_iff (massPos M _ _) (massPos J _ _)] at e
  rw [cond,cond,b,b,div_eq_div_iff (massPos M _ _) (massPos J _ _)] at f
  apply d
  rw [delta,sub_eq_zero]
  change marg M.joint _ _ * marg J.joint _ _ = marg J.joint _ _ * marg M.joint _ _
  apply mul_right_cancel₀ (massPos J B x)
  rw [mul_right_comm,e,mul_assoc,mul_comm (marg M.joint B x),← f]
  ring
end
namespace Aux
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {n : ℕ} {G : Graph (Fin n)} {t y k : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
abbrev X (n : ℕ) := Fin n → Fin 2

theorem total (hg : Acyclic G) (M : Net G) (x : X n) : marg M.joint ∅ x = 1 := by
  rw [marg_empty, ← M.doJoint_empty x, M.sum_doJoint hg]

theorem margT (hg : Acyclic G) (M : Net G) (i : Fin n) (x : X n) :
    cond M.joint {i} ∅ x = marg M.joint {i} x := by
  rw [cond, union_empty, total hg, div_one]

def oneAt (t : Fin n) (x : X n) := Function.update x t 1

theorem pos (M : Net G) (S : Finset (Fin n)) (z : X n) : 0 < marg M.joint S z :=
  marg_pos (fun w => (prod_pos (fun i _ => M.pos i w (w i))).le) S (prod_pos (fun i _ => M.pos i z _))

theorem memOff {z w : X n} : z ∈ off Z w ↔ ∀ i ∉ Z, z i = w i := by simp [off]

theorem margFix (M : Net G) (hk : k ∉ B) (z : X n) (u : Fin 2) :
    marg M.joint (insert k B) (Function.update z k u) =
    ∑ a ∈ univ.filter (fun a : X n => ∀ i ∈ insert k B, a i = z i),
      M.joint (Function.update a k u) := by
  unfold marg
  simp only [sum_filter,mem_insert,forall_eq_or_imp,Function.update_self]
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun a => Function.update a k (z k)) (fun a => Function.update a k u)
    ?_ ?_ ?_ ?_ ?_
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _,Function.update_self _ _ _,fun i hi => ?_⟩
    have ne : i ≠ k := by rintro rfl; contradiction
    rw [Function.update_of_ne ne,(mem_filter.mp ha).2.2 i hi,Function.update_of_ne ne]
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _,Function.update_self _ _ _,fun i hi => ?_⟩
    have ne : i ≠ k := by rintro rfl; contradiction
    rw [Function.update_of_ne ne,(mem_filter.mp ha).2.2 i hi,Function.update_of_ne ne]
  · intro a ha
    rw [Function.update_idem,← (mem_filter.mp ha).2.1,Function.update_eq_self]
  · intro a ha
    rw [Function.update_idem,← (mem_filter.mp ha).2.1,Function.update_eq_self]
  · intro a ha
    rw [Function.update_idem,← (mem_filter.mp ha).2.1,Function.update_eq_self]

-- At a sink a constant shift in its table shifts each conditional
-- probability of zero by exactly the same amount.
theorem shift (M : Net G) (ho : ∀ i, k ∉ G i) (r : ℝ) :
    ∃ (N : Net G) (u : ℝ),
      (∀ S : Finset (Fin n), k ∉ S → ∀ z : X n,
        marg (line M N u) (insert k S) z = marg M.joint (insert k S) z -
          (if z k = 0 then r else -r) * marg M.joint S z) ∧
      (∀ S : Finset (Fin n), k ∉ S → ∀ z : X n,
        marg (line M N u) S z = marg M.joint S z) := by
  obtain ⟨a,_,ha⟩ := univ.exists_min_image (fun z => M.cpt k z 0) ⟨nil _,mem_univ _⟩
  let d := M.cpt k a 0 / 2
  have hd : 0 < d := half_pos (M.pos k a 0)
  have h (z) : 0 < M.cpt k z 0 - d ∧ M.cpt k z 0 - d < 1 := by
    have e := M.norm k z
    rw [Fin.sum_univ_two] at e
    unfold d
    constructor <;> linarith only [M.pos k a 0,ha z (mem_univ _),M.pos k z 1,e]
  let N := toss M k (fun z => M.cpt k z 0 - d)
    (fun z w e => by rw [M.local_ _ _ _ e]) h
  let u := r / d
  have en (z : X n) : blend u (M.cpt k z (z k)) (N.cpt k z (z k)) =
      M.cpt k z (z k) - (if z k = 0 then r else -r) := by
    have e := M.norm k z
    rw [Fin.sum_univ_two] at e
    have ud : u * d = r := div_mul_cancel₀ _ hd.ne'
    simp only [N,toss,ite_true,blend]
    rcases (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide) (z k) with h'|h'
    · rw [h',ite_eq_left rfl, ite_eq_left rfl]; linarith
    · rw [h',ite_eq_right (by decide),ite_eq_right (by decide)]
      linarith only [ud,congrArg (fun s => u*s) e]
  have ep (z : X n) : line M N u z = M.joint z -
      (if z k = 0 then r else -r) *
        (M.joint (Function.update z k 0) + M.joint (Function.update z k 1)) := by
    let q := ∏ i ∈ univ.erase k, M.cpt i z (z i)
    have f (b : Fin 2) : M.joint (Function.update z k b) = M.cpt k z b * q := by
      have e (i) : M.cpt i (Function.update z k b) = M.cpt i z :=
        M.local_ _ _ _ fun j hj => Function.update_of_ne
          (show j ≠ k by rintro rfl; exact ho _ hj) _ _
      rw [decomp M k,e,Function.update_self]
      congr 1
      exact prod_congr rfl fun i hi => by rw [e,Function.update_of_ne (ne_of_mem_erase hi)]
    have eq : (∏ i ∈ univ.erase k, blend u (M.cpt i z (z i)) (N.cpt i z (z i))) = q := by
      apply prod_congr rfl
      intro i hi
      simp [N,toss,ne_of_mem_erase hi,blend]
      ring
    have e := M.norm k z
    rw [Fin.sum_univ_two] at e
    rw [line,← mul_prod_erase _ _ (mem_univ k),eq,en,f,f,← add_mul,e,one_mul,
      decomp M k,sub_mul]
  have main (S : Finset (Fin n)) (hs : k ∉ S) (z : X n) :
      marg (line M N u) (insert k S) z = marg M.joint (insert k S) z -
          (if z k = 0 then r else -r) * marg M.joint S z := by
    rw [← sum_marg_insert M.joint hs z,Fin.sum_univ_two,margFix M hs,margFix M hs]
    unfold marg
    simp only [sum_filter,← sum_add_distrib,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : ∀ i ∈ insert k S, w i = z i
    · simp only [ite_eq_left hw,ep,hw k (mem_insert_self _ _)]
    · simp only [ite_eq_right hw,add_zero,mul_zero,sub_zero]
  refine ⟨N,u,main,?_⟩
  intro S hs z
  rw [← sum_marg_insert (line M N u) hs,Fin.sum_univ_two,main _ hs,main _ hs]
  have e := sum_marg_insert M.joint hs z
  rw [Fin.sum_univ_two] at e
  simp only [Function.update_self,ite_true,show (1 : Fin 2) ≠ 0 by decide,ite_false,
    show ∀ b : Fin 2, marg M.joint S (Function.update z k b) = marg M.joint S z from
      fun b => marg_congr _ _ fun i hi => Function.update_of_ne
        (show i ≠ k by rintro rfl; contradiction) _ _]
  linarith only [e]

-- One isolated zero contradicts the off-diagonal equation whenever
-- the outcome still depends on the selected sink.
-- Composition and contraction for singleton endpoints.
theorem unite {a b c : Fin n}
    (hg : Acyclic G) (h : DSep G {a} {b} Z) (e : DSep G {a} {c} Z) :
    DSep G {a} {b,c} Z := by
  apply complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  have d : DSep G {i} {j} Z := by
    rcases mem_insert.mp hj with rfl|p
    · exact h
    · rwa [mem_singleton.mp p]
  have q := markov hg M d (nil (Fin n))
  simp only [cond,singleton_union] at q
  rw [div_eq_div_iff (massPos M _ _) (massPos M _ _)] at q
  exact sub_eq_zero.mpr q

theorem byCond {a b : Fin n} (hg : Acyclic G)
    (h : ∀ M : Net G, cond M.joint {a} (insert b Z) (nil _) =
        cond M.joint {a} Z (nil _)) : DSep G {a} {b} Z := by
  apply complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  obtain rfl := mem_singleton.mp hj
  have q := h M
  simp only [cond,singleton_union] at q
  rw [div_eq_div_iff (massPos M _ _) (massPos M _ _)] at q
  exact sub_eq_zero.mpr q

theorem addCond {a b c : Fin n} (hg : Acyclic G)
    (h : DSep G {a} {b} Z)
    (e : DSep G {a} {c} Z ∨ DSep G {a} {c} (insert b Z)) :
    DSep G {a} {b} (insert c Z) := by
  rcases e with e|e
  · have s := unite hg h e
    apply byCond hg
    intro M
    have p := markov hg M s (nil _)
    have q := markov hg M e (nil _)
    simp only [insert_union,singleton_union] at p q
    exact p.trans q.symm
  · have d : DSep G {a} {c} Z := by
      apply byCond hg
      intro M
      have eq (x : X n) : cond M.joint {a} (insert b (insert c Z)) x =
          cond M.joint {a} Z x := by
        rw [insert_comm,← singleton_union,markov hg M e,← singleton_union,markov hg M h]
      by_cases hb : b ∈ insert c Z
      · simpa only [insert_eq_of_mem hb] using eq (nil _)
      by_cases ba : b = a
      · subst b
        by_cases ha : a ∈ Z
        · simp [cond,ha,massPos M,div_self]
        exact (noSelf ha M (by
          have hh := markov hg M h (nil _)
          simp only [cond,singleton_union] at hh
          exact sub_eq_zero.mpr ((div_eq_div_iff (massPos M _ _) (massPos M _ _)).mp hh))).elim
      have u := cond_total M.joint (v := a) hb (Ne.symm ba) (nil _) (fun _ => pos M _ _)
      have hb' := (not_or.mp (mt mem_insert.mpr hb)).2
      simp only [eq,condEq M.joint (show b ∉ ({a} : Finset _) ∪ Z by simp [ba,hb']),
        ← sum_mul,sum_cond_one M.joint hb _ (pos M _ _),one_mul] at u
      exact u
    apply byCond hg
    intro M
    rw [insert_comm,← singleton_union,markov hg M e,← singleton_union,markov hg M h]
    exact (by simpa only [singleton_union] using (markov hg M d (nil _)).symm)

theorem barSub (G : Graph (Fin n)) (S : Finset (Fin n)) : (bar G S).Sub G := by
  intro i
  unfold bar
  split <;> simp

theorem underSub (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ h => (mem_sdiff.mp h).1

theorem rootEffect (hg : Acyclic G) (h : G t = ∅) (M : Net G) (x : X n) :
    M.effect t y x = cond M.joint {y} {t} x := by
  have eq (S : Finset (Fin n)) : marg M.joint (insert t S) x =
      M.cpt t x (x t) * marg (M.doJoint {t} x) S x := by
    unfold marg
    rw [mul_sum]
    simp only [sum_filter, mem_insert, forall_eq_or_imp]
    refine sum_congr rfl fun w _ => ?_
    by_cases hs : ∀ i ∈ S, w i = x i
    · by_cases ht : w t = x t
      · have e := M.local_ t w x (by simp [h])
        simp only [ht,true_and,ite_true,Model.doJoint,mem_singleton,forall_eq,
          ← erase_eq,decomp M t w,e]
      · simp [ht,Model.doJoint]
    · simp [hs]
  have e := eq ∅
  rw [insert_empty_eq,marg_empty,M.sum_doJoint hg,mul_one] at e
  rw [cond,union_comm,singleton_union,eq,e,mul_div_cancel_left₀ _ (M.pos _ _ _).ne']
  rfl

-- Other sink variables can be ignored in tests by making them independent.
theorem restore (S : Finset (Fin n)) (hs : S ⊆ Z)
    (h : DSep (under G S) {t} {y} Z) : DSep G {t} {y} Z := by
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert k S hk ih =>
    have eq : under G (insert k S) = under (under G S) {k} := by
      funext i
      ext j
      simp [under]
      tauto
    rw [eq] at h
    exact ih (fun i hi => hs (mem_insert_of_mem hi)) (uncutCond (hs (mem_insert_self _ _)) h)

-- Hold every use of the treatment fixed at its observed value.
def freeze (M : Net G) (t : Fin n) (x : X n) : Net (under G {t}) where
  cpt i z := M.cpt i (Function.update z t (x t))
  local_ i z w e := M.local_ _ _ _ fun j hj => by
    by_cases h : j = t
    · simp [h]
    · rw [Function.update_of_ne h,Function.update_of_ne h]
      exact e j (mem_sdiff.mpr ⟨hj,by simp [h]⟩)
  pos := fun _ _ _ => M.pos _ _ _
  norm := fun _ _ => M.norm _ _

theorem frozen (hg : Acyclic G) (h : DSep (under G {t}) {t} {y} Z)
    (M : Net G) (x : X n) :
    cond M.joint {y} (insert t Z) x = cond (freeze M t x).joint {y} Z x := by
  have e (S : Finset (Fin n)) (ht : t ∈ S) :
      marg M.joint S x = marg (freeze M t x).joint S x := by
    unfold marg
    rw [sum_filter,sum_filter]
    refine sum_congr rfl fun z _ => ?_
    split
    · next p =>
      have eq : Function.update z t (x t) = z := by rw [← p t ht,Function.update_eq_self]
      simp only [Model.joint,freeze,eq]
    · rfl
  have d := markov (acyclic_subgraph hg (underSub _ _)) (freeze M t x) h.symm x
  rw [singleton_union] at d
  rw [← d,cond,cond,e _ (by simp),e _ (by simp)]

theorem combine (hg : Acyclic G) (ty : t ≠ y) (ht : t ∉ Z)
    (h : DSep (under G {t}) {t} {y} Z) (p : DSep (bar G {t}) {t} {y} Z) :
    DSep G {t} {y} Z := by
  apply DSep.symm
  apply byCond hg
  intro M
  let N : Net (bar G {t}) := {
    cpt := (reset M t).cpt
    pos := (reset M t).pos
    norm := (reset M t).norm
    local_ := by
      intro i z w e
      by_cases k : i = t
      · simp [reset,toss,k]
      · exact (reset M t).local_ _ _ _ (by simpa [bar,k] using e) }
  have a := acyclic_subgraph hg (underSub G {t})
  have s (x : X n) : cond M.joint {y} (insert t Z) x = cond N.joint {y} Z x := by
    have q := markov (acyclic_subgraph hg (barSub _ _)) N p.symm x
    rw [singleton_union] at q
    rw [← q]
    change _ = cond (reset M t).joint {y} (insert t Z) x
    rw [frozen hg h,frozen hg h]
    have same := sameMarginSink a (t := t) (by simp [under]) (freeze (reset M t) t x)
      (freeze M t x) (fun i hi => by simp [freeze,reset,toss,hi])
    rw [cond,cond,same _ (by simp [ty,ht]),same _ ht]
  rw [s,cond_total M.joint ht ty.symm _ (fun _ => pos M _ _)]
  simp only [s,condEq N.joint (show t ∉ ({y} : Finset _) ∪ Z by simp [ht,ty]),← sum_mul,
    sum_cond_one M.joint ht _ (pos M _ _),one_mul]

theorem moral_region (G : Graph (Fin n)) {X Y Z : Finset (Fin n)}
    (hd : DSep G X Y Z) :
    ∃ P : Fin n → Prop, (∀ i ∈ X, i ∉ Z → P i) ∧ (∀ i ∈ Y, i ∉ Z → ¬ P i) ∧
    (∀ c ∈ ancestors G (X ∪ Y ∪ Z),
     ∀ i ∈ insert c (G c), i ∉ Z → ∀ j ∈ insert c (G c), j ∉ Z → P i → P j) := by
  let S := ancestors G (X ∪ Y ∪ Z)
  let L := addNeighbours G S Z
  let R := L^[n] (X \ Z)
  have hr : L R = R := by
    simpa only [Fintype.card_fin] using iterate_finset_fixed L (fun _ => subset_union_left) (X \ Z)
  have hx : X \ Z ⊆ R := subset_iterate_finset L (fun _ => subset_union_left) _ _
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


end
end Aux
namespace Aux
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y k : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {A U V L : Finset (Fin n)} {a : Fin n}

def Good (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  ∀ M : Net G, ∀ x, score M.joint t y A B x = M.effect t y x

theorem subGood {H : Graph (Fin n)} (hs : H.Sub G) (hv : Good G t y A B) :
    Good H t y A B := fun M x => hv (M.lift hs) x

theorem pole (ht : t ∉ A ∪ B) (hv : Good G t y A B)
    (M N : Net G) (u : ℝ)
    (hu : mass (line M N u) (insert t (A ∪ B)) = 0)
    (hb : ∀ z, marg (line M N u) B z ≠ 0)
    (hn : ∀ z ∈ (off (A ∪ B) (nil (Fin n))).erase (nil _),
      marg (line M N u) (insert t (A ∪ B)) z ≠ 0) :
    mass (line M N u) (A ∪ B) * mass (line M N u) (insert t B) *
      mass (line M N u) (insert y (insert t (A ∪ B))) = 0 := by
  let Z := A ∪ B
  let D := insert t Z
  let w := nil (Fin n)
  let E (s : ℝ) := marg (fun a : X n =>
    if ∀ i ∈ ({t} : Finset _), a i = w i then
      ∏ i ∈ univ \ {t}, blend s (M.cpt i a (a i)) (N.cpt i a (a i)) else 0) {y} w
  have ep : Poly E := by
    unfold E marg
    apply sumP _ (fun a s => if ∀ i ∈ ({t} : Finset _), a i = w i then
      ∏ i ∈ univ \ {t}, blend s (M.cpt i a (a i)) (N.cpt i a (a i)) else 0)
    intro a _
    split
    · exact prodP _ (fun i s => blend s (M.cpt i a (a i)) (N.cpt i a (a i))) (fun _ _ => linear _ _)
    · exact const _

  let c (s : ℝ) := marg (line M N s) {t} w * E s
  have cp : Poly c := (margPoly M N {t} w).mul ep
  have he (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1) : E s = (along M N s hs he).effect t y w := by
    unfold E Model.effect
    congr 1
    funext z
    simp only [Model.doJoint,along,mem_singleton,forall_eq]

  refine isolateRatio (show w ∈ off Z w by simp [off])
    (fun z s => marg (line M N s) B z * marg (line M N s) D z)
    (fun z s => marg (line M N s) Z z * marg (line M N s) (insert t B) z *
      marg (line M N s) (insert y D) z)
    c u cp (fun _ => (margPoly M N _ _).mul (margPoly M N _ _))
    (fun _ => ((margPoly M N _ _).mul (margPoly M N _ _)).mul (margPoly M N _ _))
    ?_ (fun s hs he' i _ => mul_ne_zero (massPos (along M N s hs he') _ i)
      (massPos (along M N s hs he') _ i)) (mul_eq_zero_of_right _ hu)
    (fun z hz => mul_ne_zero (hb z) (hn z hz))
  intro s hs he'
  let P := along M N s hs he'
  unfold c
  rw [he s hs he',← hv,score,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have e : marg P.joint {t} z = marg P.joint {t} w :=
    marg_congr _ _ (by simpa using memOff.mp hz t ht)
  change marg P.joint Z z * marg P.joint (insert t B) z * marg P.joint (insert y D) z /
      (marg P.joint B z * marg P.joint D z) = marg P.joint {t} w * _
  rw [cond,cond,cond,union_comm B {t},singleton_union,singleton_union,e]
  unfold D Z
  have := massPos P {t} w
  have := massPos P B z
  have := massPos P (insert t (A ∪ B)) z
  rw [mul_left_comm (marg P.joint {t} w),← mul_assoc (marg P.joint {t} w),mul_div_cancel₀ _ (massPos P _ _)]
  unfold P
  ring

def swapAt (t : Fin n) (z : X n) : X n := fun i => if i = t then flipBit (z i) else z i
theorem sw2 (t : Fin n) : Function.Involutive (swapAt t) := by
  intro z; funext i; by_cases h : i = t <;> simp [swapAt,h,flipBit_flipBit]
def swapEquiv (t : Fin n) := (sw2 t).toPerm
theorem flipLaw (M : Net G) (t : Fin n) :
    ∃ N : Net G, ∀ S, mass N.joint S = marg M.joint S (swapAt t (nil _)) := by
  let N : Net G := {
    cpt := fun i z u => M.cpt i (swapAt t z) (if i = t then flipBit u else u)
    local_ := by
      intro i z w e
      have h : M.cpt i (swapAt t z) = M.cpt i (swapAt t w) :=
        M.local_ _ _ _ fun j hj => by simp [swapAt,e j hj]
      rw [h]
    pos := fun _ _ _ => M.pos _ _ _
    norm := by
      intro i z
      have h := M.norm i (swapAt t z)
      by_cases e : i = t
      · subst i; rw [Fin.sum_univ_two] at h ⊢; simpa [flipBit,add_comm] using h
      simpa [e] using h }
  refine ⟨N,fun S => ?_⟩
  unfold mass marg
  rw [sum_filter,sum_filter]
  apply Fintype.sum_equiv (swapEquiv t)
  intro z
  have eq : swapEquiv t z = swapAt t z := rfl
  rw [eq]
  have same (i) : swapAt t z i = swapAt t (nil _) i ↔ z i = 0 := by
    by_cases e : i = t
    · subst i; simp only [swapAt,ite_true,nil]; exact (show Function.Involutive flipBit from flipBit_flipBit).injective.eq_iff
    simp [swapAt,e,nil]
  split_ifs with h h' h'
  · rfl
  · exact (h' (fun i hi => (same i).mpr (h i hi))).elim
  · exact (h (fun i hi => (same i).mp (h' i hi))).elim
  · rfl


theorem differs (hg : Acyclic G) (hk : k ∉ U) (ha : a ∈ U) (al : a ∉ L)
    (h : ¬ DSep G {k} {a} (U.erase a)) :
    ∃ M : Net G, cond M.joint {k} U (nil _) ≠ cond M.joint {k} L (nil _) := by
  by_contra! he
  have ak : a ≠ k := ne_of_mem_of_not_mem ha hk
  apply h
  apply distinguish hg hk ha (z := swapAt a (nil _)) (by simp [swapAt,nil,flipBit])
  intro M
  obtain ⟨N,hn⟩ := flipLaw M a
  have e := he N
  unfold cond at e
  change mass N.joint _ / mass N.joint _ = mass N.joint _ / mass N.joint _ at e
  rw [hn,hn,hn,hn] at e
  rw [he M,cond,cond,e]
  exact cond_congr M.joint _ _ (fun i hi => by
    have ne : i ≠ a := ne_of_mem_of_not_mem hi (by simp [ak,al])
    simp [swapAt,ne])

theorem exclude (ht : t ∉ A ∪ B) (hv : Good G t y A B)
    (ho : ∀ i, k ∉ G i) (ky : k ≠ y) (kb : k ∉ B)
    (hb : k ∉ U) (he : insert t (A ∪ B) = insert k U)
    (choice : (k = t ∧ L = B) ∨ (k ≠ t ∧ A ∪ B = insert k L ∧ k ∉ L))
    (M : Net G) (hc : cross M.joint U k y ≠ 0)
    (hd : ∀ z ∈ (off U (nil (Fin n))).erase (nil _), Different U k z M)
    (hm : cond M.joint {k} U (nil _) ≠ cond M.joint {k} L (nil _)) : False := by
  let x := nil (Fin n)
  let r := cond M.joint {k} U x
  have er : r = marg M.joint (insert k U) x / marg M.joint U x := by
    simp only [r,cond,singleton_union]
  have hr : 0 < r := er ▸ div_pos (pos _ _ _) (pos _ _ _)
  obtain ⟨N,u,hs,hu⟩ := shift M ho r
  have zx : x k = 0 := rfl
  have h₀ : mass (line M N u) (insert t (A ∪ B)) = 0 := by
    change marg _ _ x = _
    rw [he,hs _ hb,ite_eq_left zx,er,div_mul_cancel₀ _ (massPos M _ _),sub_self]
  have h₁ (z : X n) (hz : z ∈ off (insert t (A ∪ B)) x) (hn : z ≠ x) :
      marg (line M N u) (insert t (A ∪ B)) z ≠ 0 := by
    rw [he] at hz ⊢
    rw [hs _ hb]
    by_cases e : z k = 0
    · rw [ite_eq_left e]
      have h : z ∈ (off U x).erase x := by
        refine mem_erase.mpr ⟨hn,memOff.mpr fun i hi => ?_⟩
        by_cases p : i = k
        · subst i; exact e
        · exact memOff.mp hz _ (by simp [hi,p])
      intro eq
      apply hd _ h
      change r = _
      rw [cond,singleton_union,eq_div_iff (massPos M _ _)]
      exact (sub_eq_zero.mp eq).symm
    · rw [ite_eq_right e,neg_mul,sub_neg_eq_add]
      exact (add_pos (pos M _ _) (mul_pos hr (pos M _ _))).ne'

  have neq (kl : k ∉ L) : mass (line M N u) (insert k L) ≠ 0 := by
    change marg _ _ x ≠ _
    rw [hs _ kl,ite_eq_left zx,ne_eq,sub_eq_zero]
    intro eq
    apply hm
    change r = _
    rw [cond,singleton_union,eq_div_iff (massPos M _ _)]
    exact eq.symm
  have good : mass (line M N u) (A ∪ B) * mass (line M N u) (insert t B) ≠ 0 := by
    rcases choice with ⟨rfl,rfl⟩|⟨kt,e,kl⟩
    · refine mul_ne_zero ?_ (neq kb)
      change marg _ _ x ≠ _
      rw [hu _ ht]; exact massPos _ _ _
    · rw [e]
      refine mul_ne_zero (neq kl) ?_
      change marg _ _ x ≠ _
      rw [hu _ (by simp [kt,kb])]; exact massPos _ _ _
  have hz := pole ht hv M N u h₀ (fun z => by rw [hu _ kb]; exact massPos _ _ _) (by
    intro z hz
    exact h₁ z (memOff.mpr fun i hi =>
      memOff.mp (mem_of_mem_erase hz) i (fun h => hi (mem_insert_of_mem h))) (ne_of_mem_erase hz))
  have hy := (mul_eq_zero.mp hz).resolve_left good
  change marg _ _ x = 0 at hy
  rw [he,insert_comm y k,hs _ (by simp [ky,hb]),ite_eq_left zx,er,sub_eq_zero,div_mul_eq_mul_div,
      eq_div_iff (massPos M _ _)] at hy
  exact hc (sub_eq_zero.mpr hy)

theorem obstruct (hg : Acyclic G) (ht : t ∉ A ∪ B) (hv : Good G t y A B)
    (ho : ∀ i, k ∉ G i) (ky : k ≠ y) (kb : k ∉ B)
    (hb : k ∉ U) (he : insert t (A ∪ B) = insert k U)
    (choice : (k = t ∧ L = B) ∨ (k ≠ t ∧ A ∪ B = insert k L ∧ k ∉ L))
    (full : ∀ v ∈ U, ¬ DSep G {k} {v} (U.erase v))
    (ha : a ∈ U) (al : a ∉ L) (bad : ¬ DSep G {k} {y} U) : False := by
  let S := (off U (nil (Fin n))).erase (nil _)
  obtain ⟨M,hc,hd⟩ := separate hg hb full bad
  have g : Generic G (fun M => cross M.joint U k y ≠ 0) :=
    genLaw _ (fun P => cross P U k y) (fun _ => Iff.rfl) (fun _ _ => crossPoly _ _ _ _ _)
  have e := genMany S (Different (G := G) U k) (fun _ _ => genDiff _ _ _ _)
    (fun i hi => ⟨M,hd i hi⟩)
  have f : Generic G (fun M => cond M.joint {k} U (nil _) ≠ cond M.joint {k} L (nil _)) := by
    apply genLaw _ (fun p => mass p ({k} ∪ U) * mass p L - mass p ({k} ∪ L) * mass p U)
    · intro R
      rw [cond, cond, ne_eq,div_eq_div_iff (massPos R _ _) (massPos R _ _),ne_eq,sub_eq_zero]
      rfl
    · exact fun P Q => ((massPoly P Q _).mul (massPoly P Q _)).sub
        ((massPoly P Q _).mul (massPoly P Q _))
  obtain ⟨N,⟨c,d⟩,p⟩ := meet (genAnd g e.1) f ⟨M,hc,hd⟩ (differs hg hb ha al (full a ha))
  exact exclude ht hv ho ky kb hb he choice N c d p

end
end Aux
namespace Aux
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y k : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {A U V L : Finset (Fin n)} {a : Fin n}

def clearAt (M : Net G) (k : Fin n) : Net (bar G {k}) where
  cpt := (reset M k).cpt
  norm := (reset M k).norm
  pos := (reset M k).pos
  local_ := by
    intro i z w h
    by_cases e : i = k
    · simp [reset,toss,e]
    · exact (reset M k).local_ _ _ _ (by simpa [bar,e] using h)

theorem rootReset (hg : Acyclic G) (M : Net G) (x : X n) :
    M.effect t y x = cond (clearAt M t).joint {y} {t} x := by
  rw [← rootEffect (acyclic_subgraph hg (barSub G {t})) (by simp [bar])]
  unfold Model.effect
  congr 1
  funext w
  unfold Model.doJoint
  split
  · apply prod_congr rfl
    intro i hi
    have i' : i ≠ t := by simpa using hi
    simp [clearAt,reset,toss,i']
  rfl

theorem smaller (hg : Acyclic G) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (ab : Disjoint A B) (hk : k ∈ A ∪ B) (ho : ∀ i, k ∉ G i)
    (hv : Good G t y A B) : Good G t y (A.erase k) (B.erase k) := by
  intro M x
  let J := bar G {k}
  have hs : J.Sub G := barSub _ _
  have ha := acyclic_subgraph hg hs
  have hd : Detached J k :=
    ⟨by simp [J,bar],fun j h => ho j (hs _ h)⟩
  let N := clearAt M k
  have kt := ne_of_mem_of_not_mem hk ht
  have ky := ne_of_mem_of_not_mem hk hy
  have eq : score N.joint t y (A.erase k) (B.erase k) x = N.effect t y x := by
    have v := subGood hs hv N x
    have st : t ∉ A.erase k ∪ B.erase k := fun h => ht (by grind)
    have d := sepDetached hd kt.symm st (by simp)
    rw [← v]
    rcases mem_union.mp hk with h|h
    · have p := delA ha N (notMem_erase _ _) (notMem_erase _ _) kt ky (.inl d) x
      rw [insert_erase h] at p
      rw [erase_eq_of_notMem (disjoint_left.mp ab h)] at p ⊢
      exact p.symm
    · have p := delB ha N (notMem_erase _ _) (notMem_erase _ _) kt ky
        (.inr (.inr (.inl ⟨d,sepDetached hd kt.symm
          (fun q => ht (mem_union_right _ (mem_of_mem_erase q))) (notMem_erase _ _)⟩))) x
      rw [insert_erase h,erase_eq_of_notMem (disjoint_right.mp ab h)] at p
      rw [erase_eq_of_notMem (disjoint_right.mp ab h)]
      exact p.symm
  have e (S : Finset (Fin n)) (hk : k ∉ S) (z : X n) :
      marg M.joint S z = marg N.joint S z :=
    (sameMarginSink hg ho M (reset M k) (fun i hi => by simp [reset,toss,hi]) S hk z).symm
  have c (U W : Finset (Fin n)) (hu : k ∉ U) (hw : k ∉ W) (z : X n) :
      cond M.joint U W z = cond N.joint U W z := by
    rw [cond,cond,e W hw,e _ (by simp [hu,hw])]
  have eff : M.effect t y x = N.effect t y x := by
    rw [rootReset hg,rootReset ha]
    have h := sameMarginSink (acyclic_subgraph hg (barSub G {t}))
      (t := k) (fun i h => ho _ (barSub G {t} i h)) (clearAt M t)
      (clearAt (N.lift hs) t) (by
        intro i hi; funext z u
        by_cases it : i = t
        · simp [clearAt,reset,toss,it]
        simp [clearAt,reset,toss,it,N,Model.lift,hi])
    change _ = cond (clearAt (N.lift hs) t).joint {y} {t} x
    rw [cond,cond,h _ (by simp [kt,ky]),h _ (by simp [kt])]
  rw [eff,← eq]
  simp only [score,c (A.erase k) (B.erase k) (by simp) (by simp),
    c (B.erase k) {t} (by simp) (by simp [kt]),c {y} (insert t (A.erase k ∪ B.erase k))
      (by simp [ky]) (by simp [kt])]

theorem sinkMain (hg : Acyclic G) (ht : t ∉ A ∪ B) (hy : y ∉ insert t (A ∪ B))
    (ab : Disjoint A B) (hv : Good G t y A B)
    (ho : ∀ i, k ∉ G i) (kb : k ∉ B) (ba : a ∉ B)
    (hs : ∀ v ∈ Z, ∀ i, v ∉ G i)
    (ka : k ≠ a) (kz : k ∉ Z) (az : a ∉ Z)
    (ch : k = t ∨ a = t)
    (he : insert t (A ∪ B) = insert k (insert a Z))
    (bad : ¬ DSep G {k} {a} Z) (no : ¬ DSep G {k} {y} (insert a Z)) : False := by
  induction Z using Finset.strongInduction generalizing A B with
  | H Z ih =>
    have ky : k ≠ y := by intro e; apply hy; rw [he,← e]; simp
    by_cases h : ∃ v ∈ Z, DSep G {k} {v} (insert a (Z.erase v))
    · obtain ⟨v,hvZ,hd⟩ := h
      have vt : v ≠ t := by grind
      have vs : v ∈ A ∪ B := (mem_insert.mp (show v ∈ insert t (A ∪ B) by rw [he]; simp [hvZ])).resolve_left vt
      refine ih _ (erase_ssubset hvZ) (A := A.erase v) (B := B.erase v) (by grind)
        (by grind) (Disjoint.mono (erase_subset _ _) (erase_subset _ _) ab)
        (smaller hg ht (by grind) ab vs (hs _ hvZ) hv)
        (by grind) (by grind) (fun i hi => hs _ (mem_of_mem_erase hi)) (by grind) (by grind)
        (by ext i; have w := Finset.ext_iff.mp he i; simp only [mem_erase,mem_insert,mem_union] at w ⊢; grind) ?_ ?_
      · intro d; apply bad
        simpa only [insert_erase hvZ] using addCond hg d (.inr hd)
      · intro d; apply no
        simpa only [insert_comm v a,insert_erase hvZ] using addCond hg d (.inl hd)
    have full : ∀ v ∈ insert a Z, ¬ DSep G {k} {v} ((insert a Z).erase v) := by
      intro v hv'
      rcases mem_insert.mp hv' with rfl|hv'
      · rwa [erase_insert az]
      rw [erase_insert_of_ne (ne_of_mem_of_not_mem hv' az).symm]
      exact fun p => h ⟨_,hv',p⟩
    have f (L : Finset (Fin n)) := obstruct (L := L) hg ht hv ho ky kb (by simp [ka,kz] : k ∉ insert a Z)
      he (a := a)
    rcases ch with rfl|rfl
    · exact f (L := B) (.inl ⟨rfl,rfl⟩) full (mem_insert_self _ _) ba no
    exact f (L := Z) (.inr ⟨ka,by ext i; have w := Finset.ext_iff.mp he i; grind,kz⟩) full (mem_insert_self _ _) az no

end
end Aux
namespace Aux
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
variable {n m : ℕ} {G : Graph (Fin n)} {t y k : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {A U V L : Finset (Fin n)} {a : Fin n}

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

theorem reach_under_of_no_through {n : ℕ} {G : Graph (Fin n)}
    (S : Finset (Fin n)) {s v : Fin n} (p : Reaches G s v)
    (hS : ∀ u ∈ S, ¬ (Reaches G s u ∧ Reaches G u v)) :
    Reaches (under G S) s v := by
  rcases reach_under_or_through S p with ph | ⟨u, hu, hs, hv⟩
  · exact ph
  · exact (hS u hu ⟨hs, hv⟩).elim

theorem narrow (no : t ∉ ancestors G B) (h : A ⊆ B) : t ∉ ancestors G A := by
  intro e
  obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp e
  exact no (anc_iff_reaches.mpr ⟨v,h hv,p⟩)

theorem preAdd (no : t ∉ ancestors G B) (h : DSep G {t} {k} B) (hk : k ∉ B) :
    t ∉ ancestors G (insert k B) := by
  intro he
  obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp he
  rcases mem_insert.mp hv with rfl|hv
  · have u := reach_under_of_no_through B p (fun i hi e => no (anc_iff_reaches.mpr ⟨i,hi,e.1⟩))
    exact not_sep_of_common_source G _ (underSub G B) _ _ _
      (fun b => no (ancSelf _ _ b)) hk (fun _ _ he => (mem_sdiff.mp he).2) t .refl u h
  exact no (anc_iff_reaches.mpr ⟨v,hv,p⟩)

theorem weight (M : NetM G m) (t : Fin n) (A B : Finset (Fin n)) (z : Vec n m) :
    cond M.joint A B z * cond M.joint B {t} z =
    marg M.joint (A ∪ B) z * cond M.joint {t} B z / marg M.joint {t} z := by
  rw [cond,cond,cond,union_comm B {t}]
  ring

theorem move (hg : Acyclic G) (hv : ValidS G t y A B) (hk : k ∈ B)
    (hd : DSep G {t} {k} (B.erase k)) : ValidS G t y (insert k A) (B.erase k) := by
  intro m M x
  rw [← hv,score,score,show insert k A ∪ B.erase k = A ∪ B by ext; grind]
  apply sum_congr rfl
  intro z hz
  rw [← mul_assoc,← mul_assoc,weight,weight,show insert k A ∪ B.erase k = A ∪ B by ext; grind]
  have e := markov hg M hd z
  rw [singleton_union,insert_erase hk] at e
  rw [e]

def Flex (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  ∀ i ∈ B, DSep G {t} {i} (B.erase i) →
    ¬ DSep G {t} {i} ((A ∪ B).erase i) ∧ ¬ DSep G {y} {i} ((insert t (A ∪ B)) \ {i})

theorem initial (ab : Disjoint A B) (tb : t ∉ B) (ta : t ∉ A) (red : Reduced G t y A B) :
    Live G t y A B ∧ Flex G t y A B := by
  constructor
  · intro i hi
    have ib := disjoint_left.mp ab hi
    have it := ne_of_mem_of_not_mem hi ta
    rw [show (insert t (A ∪ B)) \ {i} = insert t ((A \ {i}) ∪ B) by ext; grind,
      show (A ∪ B).erase i = (A \ {i}) ∪ B by ext; grind]
    exact red.1 i hi
  intro i hi d
  have ia := disjoint_right.mp ab hi
  have it := ne_of_mem_of_not_mem hi tb
  rw [show (insert t (A ∪ B)) \ {i} = insert t (A ∪ (B \ {i})) by ext; grind,
      show (A ∪ B).erase i = A ∪ (B \ {i}) by ext; grind]
  rw [erase_eq] at d
  exact ⟨fun e => red.2 i hi (.inr (.inr (.inl ⟨e,d⟩))),
    fun e => red.2 i hi (.inr (.inr (.inr ⟨d,e⟩)))⟩

theorem noB (hg : Acyclic G) (ab : Disjoint A B) (ta : t ∉ A) (tb : t ∉ B)
    (ny : y ∉ insert t (A ∪ B)) (hv : ValidS G t y A B)
    (live : Live G t y A B) (ne : A.Nonempty) (flex : Flex G t y A B) :
    t ∉ ancestors G B := by
  induction B using Finset.strongInduction generalizing A with
  | H B ih =>
    by_cases h : ∃ k ∈ B, DSep G {t} {k} (B.erase k)
    · obtain ⟨k,hk,hd⟩ := h
      have e : insert k A ∪ B.erase k = A ∪ B := by ext; grind
      suffices t ∉ ancestors G (B.erase k) by
        simpa only [insert_erase hk] using preAdd this hd (notMem_erase _ _)
      refine ih _ (erase_ssubset hk) (A := insert k A)
        (by rw [disjoint_insert_left]; exact ⟨notMem_erase _ _,ab.mono_right (erase_subset _ _)⟩)
        (by grind) (by grind) (by rwa [e]) (move hg hv hk hd) ?_ (insert_nonempty _ _) ?_
      · intro i hi; rw [e]
        rcases mem_insert.mp hi with rfl|hi
        · exact flex i hk hd
        exact live i hi
      intro i hi d
      rw [e]
      apply flex i (mem_of_mem_erase hi)
      have u : insert i ((B.erase k).erase i) = B.erase k := insert_erase hi
      have f := addCond hg d (.inr (show DSep G {t} {k} (insert i ((B.erase k).erase i)) by rwa [u]))
      rwa [show insert k ((B.erase k).erase i) = B.erase i by ext; grind] at f
    intro h'
    exact activeImpossible hg ab ta tb ny ⟨h',fun i hi d => h ⟨i,hi,d⟩⟩ hv live ne

end
end Aux
namespace Aux
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y k : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {A U V L : Finset (Fin n)} {a : Fin n}

theorem blocked (hg : Acyclic G) (hv : Good G t y A B) (rt : G t = ∅)
    (nb : t ∉ ancestors G B) (hy : y ∉ A ∪ B)
    (h : DSep G {t} {y} (A ∪ B)) : DSep G {t} {y} ∅ := by
  have tb : DSep G {t} B ∅ := by
    apply uncutTreatment hg (by simpa using nb)
    exact (sepIsolated (by simp [under]) (by simp [under,rt])
      (fun b => nb (ancSelf _ _ b))).symm
  apply DSep.symm
  apply byCond hg
  intro M
  let x := nil (Fin n)
  have e := hv M x
  rw [rootEffect hg rt] at e
  rw [insert_empty_eq,← e,margT hg,score]
  have p (z : X n) : cond M.joint B {t} z = marg M.joint B z := by
    have q := markov hg M tb.symm z
    rw [union_empty] at q
    rw [q,cond,union_empty,total hg,div_one]
  have q (z : X n) : cond M.joint {y} (insert t (A ∪ B)) z = cond M.joint {y} (A ∪ B) z := by
    rw [← singleton_union,markov hg M h.symm]
  rw [← sumMargSet M.joint (show Disjoint (A ∪ B) {y} by simpa using hy) x]
  apply sum_congr rfl
  intro z _
  rw [p,q,← mul_assoc,cond,div_mul_cancel₀ _ (massPos M _ _),cond,
    mul_div_cancel₀ _ (massPos M _ _),union_comm]

theorem noThrough (hg : Acyclic G) (hv : Good G t y A B) (nb : t ∉ ancestors G B)
    (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B) (ha : a ∈ A ∪ B)
    (p : Reaches G t a) (q : Reaches G a y) : False := by
  classical
  let P (i) := Reaches G a i
  let J : Graph (Fin n) := fun j =>
    if j = a then G j else (G j).filter (fun i => P i ↔ P j)
  have sub : J.Sub G := by
    intro i; unfold J; split
    · exact Subset.rfl
    exact filter_subset _ _
  have ja := acyclic_subgraph hg sub
  have u {v} (hv : Reaches G t v) (va : Reaches G v a) : Reaches J t v := by
    induction hv with
    | refl => exact .refl
    | @tail i j r e ih =>
      have ia : Reaches G i a := va.head e
      refine (ih ia).tail ?_
      by_cases h : j = a
      · simpa [J,h] using e
      have ni : ¬ P i := fun s => mem_parent_no_reverse hg e (va.trans s)
      have nj : ¬ P j := reaches_asymm_of_ne hg va (Ne.symm h)
      simpa [J,h,ni,nj] using e
  have v : Reaches J a y := by
    clear hv hy
    induction q with
    | refl => exact .refl
    | @tail i j r e ih =>
      have pi : P i := r
      have pj : P j := r.tail e
      apply ih.tail
      by_cases h : j = a
      · simpa [J,h] using e
      simpa [J,h,pi,pj] using e
  let K := bar J {t}
  have ks : K.Sub G := fun i _ h => sub _ (barSub J {t} i h)
  have ty : Reaches K t y := bar_reaches_from ja ((u p .refl).trans v)
  have d : DSep K {t} {y} (A ∪ B) := by
    apply DSep.symm
    refine sep_coloring P (by simpa [P] using q) (by
      simpa [P] using reaches_asymm_of_ne hg p (ne_of_mem_of_not_mem ha ht)) ?_
    intro c _ i hi iz j hj jz
    by_cases ca : c = a
    · subst c
      have f (w) (hw : w ∈ insert a (K a)) (wz : w ∉ A ∪ B) : ¬ P w :=
        mem_parent_no_reverse hg (ks _ ((mem_insert.mp hw).resolve_left
          (ne_of_mem_of_not_mem ha wz).symm))
      exact iff_of_false (f i hi iz) (f j hj jz)
    have f (w) (hw : w ∈ insert c (K c)) (wz : w ∉ A ∪ B) : P w ↔ P c := by
      rcases mem_insert.mp hw with rfl|hw
      · rfl
      have e : w ∈ J c := barSub J {t} c hw
      simp only [J,ca,ite_false,mem_filter] at e
      exact e.2
    exact (f i hi iz).trans (f j hj jz).symm
  have no : t ∉ ancestors K B := by
    intro he
    obtain ⟨b,hb,r⟩ := anc_iff_reaches.mp he
    exact nb (anc_iff_reaches.mpr ⟨b,hb,reaches_sub ks r⟩)
  exact not_sep_of_common_source K K (fun _ => Subset.rfl) _ _ ∅ (notMem_empty _)
    (notMem_empty _) (fun _ _ _ => notMem_empty _) t .refl ty
    (blocked (acyclic_subgraph hg ks) (subGood ks hv) (by simp [K,bar]) no hy d)

theorem uncutTip {X Y Z : Finset (Fin n)} (hk : k ∈ X ∪ Y ∪ Z)
    (tip : ∀ c ∈ ancestors G (X ∪ Y ∪ Z), k ∉ G c)
    (h : DSep (under G {k}) X Y Z) : DSep G X Y Z := by
  have sub := ancCut (G := G) (.inl hk)
  apply transferSep h
  intro i j _ _ e
  have f (c) (hc : c ∈ ancestors G (X ∪ Y ∪ Z)) : G c ⊆ under G {k} c :=
    fun _ p => mem_sdiff.mpr ⟨p,by simpa using ne_of_mem_of_not_mem p (tip c hc)⟩
  refine ⟨sub e.1,sub e.2.1,?_⟩
  rcases e.2.2 with p|p|⟨c,hc,p,q⟩
  · exact .inl (f _ e.1 p)
  · exact .inr (.inl (f _ e.2.1 p))
  exact .inr (.inr ⟨c,sub hc,f _ hc p,f _ hc q⟩)

theorem noS (hg : Acyclic G) (hv : Good G t y A B) (nb : t ∉ ancestors G B)
    (ab : Disjoint A B) (ht : t ∉ A ∪ B) (hy : y ∉ insert t (A ∪ B))
    (live : Live G t y A B) : t ∉ ancestors G (A ∪ B) := by
  classical
  intro hn
  obtain ⟨r,hr⟩ := hg
  have ac : Acyclic G := ⟨r,hr⟩
  let S := A ∪ B
  let Q := S.filter (Reaches G t)
  obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hn
  obtain ⟨i,hi,maxi⟩ := Q.exists_max_image r ⟨w,mem_filter.mpr ⟨hw,p⟩⟩
  obtain ⟨is',ti⟩ := mem_filter.mp hi
  have ib : i ∉ B := fun b => nb (anc_iff_reaches.mpr ⟨i,b,ti⟩)
  have ia := (mem_union.mp is').resolve_right ib
  have it := ne_of_mem_of_not_mem is' ht
  have iy := noThrough ac hv nb ht (by grind) is' ti
  have tip (U : Finset (Fin n)) (su : U ⊆ insert y (insert t S))
      (c) (hc : c ∈ ancestors G U) (e : i ∈ G c) : False := by
    obtain ⟨v,hv',cv⟩ := anc_iff_reaches.mp hc
    have iv : Reaches G i v := cv.head e
    rcases mem_insert.mp (su hv') with rfl|h
    · exact iy iv
    have lt := lt_of_lt_of_le (hr c i e) (rank_le_reaches hr cv)
    rcases mem_insert.mp h with rfl|h
    · exact (Nat.not_lt_of_ge (rank_le_reaches hr ti)) lt
    exact (Nat.not_lt_of_ge (maxi v (mem_filter.mpr ⟨h,ti.trans iv⟩))) lt
  let Z := S.erase i
  let J := under G {i}
  have iz : i ∉ Z := notMem_erase _ _
  have tz : t ∉ Z := fun h => ht (mem_of_mem_erase h)
  have eq : insert i Z = S := insert_erase is'
  have d : ¬ DSep J {i} {t} Z := by
    intro h
    apply (live i ia).1
    exact (uncutTip (by simp) (tip _ (by rw [← eq]; grind)) h).symm
  have l : ¬ DSep J {i} {y} (insert t Z) := by
    intro h
    apply (live i ia).2
    rw [show (insert t (A ∪ B)) \ {i} = insert t Z by unfold Z S; ext; grind]
    exact (uncutTip (by simp) (tip _ (by rw [← eq]; grind)) h).symm
  have s : (under J Z).Sub G := fun j _ h => underSub G {i} j (underSub J Z j h)
  exact sinkMain (acyclic_subgraph ac s) ht hy ab (subGood s hv)
    (k := i) (a := t) (Z := Z) (by simp [J,under]) ib (by grind)
    (fun v vz => by simp [under,vz]) it iz tz (.inr rfl)
    (by rw [insert_comm,eq])
    (fun p => d (restore Z Subset.rfl p))
    (fun p => l (restore Z (subset_insert _ _) p))

theorem W (hg : Acyclic G) (hv : Good G t y A B) (ns : t ∉ ancestors G (A ∪ B))
    (ab : Disjoint A B) (ht : t ∉ A ∪ B) (hy : y ∉ insert t (A ∪ B))
    (live : Live G t y A B) (ne : A.Nonempty) :
    DSep (under G {t}) {t} {y} (A ∪ B) := by
  obtain ⟨i,hi⟩ := ne
  let S := A ∪ B
  let Z := S.erase i
  have hs : i ∈ S := mem_union_left _ hi
  have eq : insert i Z = S := insert_erase hs
  let J := under G {t}
  have s : (under J Z).Sub G := fun j _ h => underSub G {t} j (underSub J Z j h)
  by_contra no
  refine sinkMain (acyclic_subgraph hg s) ht hy ab (subGood s hv)
    (k := t) (a := i) (Z := Z) (by simp [J,under]) (by grind) (disjoint_left.mp ab hi)
    (fun v vz => by simp [under,vz]) (ne_of_mem_of_not_mem hs ht).symm
    (fun h => ht (mem_of_mem_erase h)) (notMem_erase _ _) (.inl rfl)
    (by rw [eq]) ?_ ?_
  · intro p
    exact (live i hi).1 (uncutTreatment hg (by rw [singleton_union,eq]; exact ns)
      (restore Z Subset.rfl p))
  intro p
  have e := restore Z (subset_insert i Z) p
  rw [eq] at e
  exact no e

end
end Aux
namespace Small
open IdTheory Finset

/-- The shape: (sum_{a} P(a | t) P(y | a)). -/
def F : Formula (Fin 3) := (.sum {2} (.mul (.prob 2 {0}) (.prob 1 {2})))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- When a variable `B` may be removed, from A: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]
-- The reachability, Markov and witness arguments below are adapted from
-- SetShape06. Here every sum and removal acts on a single set A.
set_option maxHeartbeats 1600000
def Reach {n : ℕ} (G : Graph (Fin n)) (s i : Fin n) : Prop :=
  Relation.ReflTransGen (fun p c => p ∈ G c) s i

theorem inflate_iterate_fixed {n : ℕ}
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

theorem seed_mem_ancestors {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) : S ⊆ ancestors G S := by
  have h (k : ℕ) : S ⊆ (addParents G)^[k] S := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Finset.subset_union_left
  simpa [ancestors] using h n

theorem ancestors_parent_closed {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) {i j : Fin n}
    (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S := by
  have hf : addParents G (ancestors G S) = ancestors G S := by
    simpa [ancestors] using
      inflate_iterate_fixed (addParents G) (fun _ => Finset.subset_union_left) S
  rw [← hf]
  simp only [addParents, mem_union, mem_filter, mem_univ, true_and]
  exact Or.inr ⟨i, hi, hj⟩

theorem mem_ancestors_iff_reaches {n : ℕ} (G : Graph (Fin n))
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

theorem mem_ancestors_singleton_iff {n : ℕ} (G : Graph (Fin n)) (i j : Fin n) :
    i ∈ ancestors G {j} ↔ Reach G i j := by
  rw [mem_ancestors_iff_reaches]
  simp

theorem reach_rank {n : ℕ} {G : Graph (Fin n)} {rank : Fin n → ℕ}
    (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {s v : Fin n} (p : Reach G s v) : rank s ≤ rank v := by
  induction p with
  | refl => exact le_rfl
  | tail _ he ih => exact ih.trans (hRank _ _ he).le

theorem reach_under_or_through {n : ℕ} {G : Graph (Fin n)} (S : Finset (Fin n))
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

theorem reach_under_of_no_through {n : ℕ} {G : Graph (Fin n)}
    (S : Finset (Fin n)) {s v : Fin n} (p : Reach G s v)
    (hS : ∀ u ∈ S, ¬ (Reach G s u ∧ Reach G u v)) :
    Reach (under G S) s v := by
  rcases reach_under_or_through S p with ph | ⟨u, hu, hs, hv⟩
  · exact ph
  · exact (hS u hu ⟨hs, hv⟩).elim

theorem reach_mono {n : ℕ} {G H : Graph (Fin n)} (h : G.Sub H)
    {s v : Fin n} (p : Reach G s v) : Reach H s v :=
  Relation.ReflTransGen.mono (fun _ j hj => h j hj) s v p

theorem sum_drop_nonancestors {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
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
    {t y : Fin n} {A : Finset (Fin n)}

theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)

theorem ancestral (hG : Acyclic G)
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

theorem off_sub {S Z : Finset (Fin n)} {x z : ∀ j, Fin (card j)} :
    z ∈ off (S \ Z) x ↔ (∀ i ∉ S, z i = x i) ∧ (∀ i ∈ Z, z i = x i) := by
  simp only [off, mem_filter, mem_univ, true_and, mem_sdiff, not_and_or, not_not,
    or_imp, forall_and]

-- Sum away all factors outside the ancestral set. To cross-multiply the
-- conditional probabilities, interchange the X component between two
-- assignments that agree on Z. Each family of parents together with its
-- child is a clique, so the product of their two factors is preserved.
theorem globalMarkov (hG : Acyclic G)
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

noncomputable def score (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off A x, cond P A {t} z * cond P {y} A z

theorem eval_score {R : Fin 3 → Finset (Fin n)} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = score P t y (R 2) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, singleton_biUnion,
    hr.treatment, hr.outcome, score]
  rfl

theorem sum_cond_added (P : (∀ i, Fin (card i)) → ℝ)
    (S H : Finset (Fin n)) {v : Fin n} (hv : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) :
    ∑ u, cond P (insert v S) H (Function.update x v u) = cond P S H x := by
  have he (u : Fin (card v)) : marg P H (Function.update x v u) = marg P H x :=
    marg_congr _ _ fun i hi => Function.update_of_ne (by rintro rfl; exact hh hi) _ _
  simp only [cond, insert_union, he, ← sum_div]
  rw [sum_marg_insert P (by simp [hv,hh])]

theorem chain (M : Model G (fun i => Fin (card i))) (S H : Finset (Fin n))
    (v : Fin n) (x : ∀ i, Fin (card i)) :
    cond M.joint (insert v S) H x =
      cond M.joint {v} (S ∪ H) x * cond M.joint S H x := by
  simp only [cond, ← insert_eq, insert_union]
  rw [div_mul_div_cancel₀ (positive_margin M _ x).ne']

theorem tot (M : Model G (fun i => Fin (card i))) (S H : Finset (Fin n))
    {v : Fin n} (hs : v ∉ S) (hh : v ∉ H) (x : ∀ i, Fin (card i)) :
    ∑ u, cond M.joint S (insert v H) (Function.update x v u) *
      cond M.joint {v} H (Function.update x v u) = cond M.joint S H x := by
  rw [← sum_cond_added M.joint S H hs hh x]
  apply sum_congr rfl
  intro u _
  simp only [cond, ← insert_eq, insert_union, union_insert]
  rw [div_mul_div_cancel₀ (positive_margin M _ _).ne']

theorem const_cond (P : (∀ i, Fin (card i)) → ℝ)
    {S H : Finset (Fin n)} {v : Fin n} (hs : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) (u : Fin (card v)) :
    cond P S H (Function.update x v u) = cond P S H x :=
  cond_congr _ _ _ fun i hi => Function.update_of_ne
    (fun e : i = v => (show v ∉ S ∪ H by simp [hs,hh]) (e ▸ hi)) _ _

-- Sum out v either by dropping it from the conditioning of Y or
-- by factoring out its conditional given the rest of A.
theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G {t} {v} A ∨ DSep G {y} {v} A)
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) x = score M.joint t y A x := by
  have hvt : v ∉ ({t} : Finset (Fin n)) := by simp [ht]
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]
  unfold score
  rw [sum_off_insert ha]
  refine sum_congr rfl fun z _ => ?_
  rcases hd with hd | hd
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {v} (A ∪ {t}) w = cond M.joint {v} A w := by
      rw [union_comm]
      exact globalMarkov hG M hd.symm w
    simp only [chain M A {t} v, he, const_cond M.joint ha hvt]
    rw [← tot M {y} A hyv ha z, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v A) w = cond M.joint {y} A w :=
      globalMarkov hG M hd w
    simp only [he, const_cond M.joint hyv ha, ← sum_mul]
    rw [sum_cond_added _ _ _ ha hvt]

variable {R : Fin 3 → Finset (Fin n)}

theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ y ∉ R 2 := by
  have hh (i j : Fin 3) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)

theorem removed (hr : Binding R t y) (i : Fin 1) (v : Fin n) :
    Binding (remove R i v) t y := by
  have hsub (j : Fin 3) : remove R i v j ⊆ R j := by
    by_cases h : j = i.succ.succ
    · subst j
      simpa only [remove, Function.update_self] using
        (sdiff_subset : R i.succ.succ \ {v} ⊆ R i.succ.succ)
    · simp [remove, Function.update_of_ne h]
  refine ⟨?_,?_,fun j k hjk => (hr.disjoint j k hjk).mono (hsub j) (hsub k)⟩
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.treatment]
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.outcome]

theorem dropA_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
    DSep G {t} {v} (R 2 \ {v}) ∨ DSep G {y} {v} (R 2 \ {v}) := by
  have h0 : isolateRole R 0 v 0 = {t} := by
    change remove R 0 v 0 = _
    exact (removed hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (removed hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3]

theorem removal_preserves (hG : Acyclic G) (hr : Binding R t y)
    (v : Fin n) (hv : v ∈ R 2) (hd : (D 0).HoldsSets G (isolateRole R 0 v))
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R 0 v)).eval M.joint x := by
  rw [eval_score hr, eval_score (removed hr 0 v)]
  obtain ⟨_,hta,hya⟩ := apart hr
  change score _ _ _ _ _ = score _ _ _ (Function.update R 2 (R 2 \ {v}) 2) _
  rw [Function.update_self]
  have hh := delA hG M (by simp : v ∉ R 2 \ {v})
    (ne_of_mem_of_not_mem hv hta) (ne_of_mem_of_not_mem hv hya) ((dropA_iff G hr v).mp hd) x
  rwa [← erase_eq, insert_erase hv, erase_eq] at hh

def Reduced (G : Graph (Fin n)) (t y : Fin n) (A : Finset (Fin n)) : Prop :=
  ∀ v ∈ A, ¬ DSep G {t} {v} (A \ {v}) ∧ ¬ DSep G {y} {v} (A \ {v})

end Sets

-- Noisy binary copying in a subgraph, with one-point spaces on U.
theorem enough_mass (n : ℕ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ k : ℕ, k ≤ n → (15 / 16 : ℝ) < q ^ k := by
  let e : ℝ := 1 / (16 * ((n : ℝ) + 1))
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hd : 0 < 16 * ((n : ℝ) + 1) := by linarith
  have he : 0 < e := one_div_pos.mpr hd
  have heHalf : e ≤ 1 / 2 := by
    dsimp [e]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨1 - e, by linarith, by linarith, ?_⟩
  intro k hk
  have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
  have hke : (k : ℝ) * e < 1 / 16 := by
    dsimp [e]
    rw [mul_one_div, div_lt_iff₀ hd]
    linarith
  have hpow : ∀ j : ℕ, 1 - (j : ℝ) * e ≤ (1 - e) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.cast_succ]
      have heq := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - e by linarith)
      have hnonneg : 0 ≤ (j : ℝ) * e * e :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) he.le) he.le
      nlinarith only [heq, hnonneg]
  linarith [hpow k]

structure CopyWitness {n : ℕ} (G : Graph (Fin n)) (s : Fin n) (U : Finset (Fin n)) where
  card : Fin n → ℕ
  model : Model G (fun i => Fin (card i))
  x : Fin 2 → ∀ i, Fin (card i)
  oneCard : ∀ i ∈ U, card i = 1
  different : ∀ i ∉ U, Reach G s i → x 0 i ≠ x 1 i
  rootMass : ∀ b, (15 / 16 : ℝ) < model.doJoint {s} (x b) (x b)
  obsMass : ∀ b, (15 / 32 : ℝ) < model.joint (x b)

theorem copyWitness {n : ℕ} (G : Graph (Fin n)) (s : Fin n)
    (U : Finset (Fin n)) (hs : s ∉ U) (hU : ∀ i j, i ∈ U → i ∉ G j) :
    Nonempty (CopyWitness G s U) := by
  classical
  let R (i : Fin n) : Prop := i ∉ U ∧ Reach G s i
  have hsR : R s := ⟨hs, .refl⟩
  have step (i : Fin n) (hi : R i) (his : i ≠ s) :
      ∃ p, R p ∧ p ∈ G i := by
    rcases hi.2.cases_tail with h | ⟨p, hp, he⟩
    · exact (his h).elim
    · exact ⟨p, ⟨fun hpU => hU p i hpU he, hp⟩, he⟩
  let card (i : Fin n) := if R i then 2 else 1
  have hc (i : Fin n) : 0 < card i := by
    dsimp [card]
    split_ifs <;> decide
  let x (b : Fin 2) (i : Fin n) : Fin (card i) :=
    if h : R i then ⟨b.val, by rw [show card i = 2 by simp [card, h]]; exact b.isLt⟩ else ⟨0, hc i⟩
  let prediction (i : Fin n) (z : ∀ j, Fin (card j)) : Fin (card i) :=
    if hi : R i ∧ i ≠ s then
      ⟨(z (step i hi.1 hi.2).choose).val, by
        have hp := (step i hi.1 hi.2).choose_spec.1
        simpa [card, hp, hi.1] using (z (step i hi.1 hi.2).choose).isLt⟩
    else ⟨0, hc i⟩
  obtain ⟨q, hq, hq1, hlarge⟩ := enough_mass n
  let f (i : Fin n) (z : ∀ j, Fin (card j)) (v : Fin (card i)) : ℝ :=
    if i = s then 1 / (card i : ℝ)
    else (if v = prediction i z then q else 0) + (1 - q) / (card i : ℝ)
  let M : Model G (fun i => Fin (card i)) := {
    cpt := f
    local_ := by
      intro i z w e
      have hpred : prediction i z = prediction i w := by
        by_cases hi : R i ∧ i ≠ s
        · simp only [prediction, dite_eq_left hi, Fin.mk.injEq]
          exact congrArg Fin.val (e _ (step i hi.1 hi.2).choose_spec.2)
        · simp only [prediction, dite_eq_right hi]
      funext v
      simp [f, hpred]
    pos := by
      intro i z v
      have hp : 0 < (1 - q) / (card i : ℝ) :=
        div_pos (sub_pos.mpr hq1) (Nat.cast_pos.mpr (hc i))
      dsimp [f]
      split_ifs <;> try linarith
      exact one_div_pos.mpr (Nat.cast_pos.mpr (hc i))
    norm := by
      intro i z
      have hc' : (card i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hc i).ne'
      by_cases hi : i = s
      · subst i
        simp [f, hc']
      · simp [f, hi, Finset.sum_add_distrib]
        rw [mul_comm (card i : ℝ), div_mul_cancel₀ _ hc']
        ring
  }
  have hpred (b : Fin 2) (i : Fin n) (his : i ≠ s) : prediction i (x b) = x b i := by
    by_cases hi : R i
    · have hp := (step i hi his).choose_spec.1
      apply Fin.ext
      simp [prediction, x, hi, his, hp]
    · apply Fin.ext
      simp [prediction, x, hi]
  have hroot (b : Fin 2) : (15 / 16 : ℝ) < M.doJoint {s} (x b) (x b) := by
    have hl : q ^ (univ \ {s} : Finset (Fin n)).card ≤
        M.doJoint {s} (x b) (x b) := by
      unfold Model.doJoint
      rw [ite_eq_left (fun _ _ => rfl), ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => hq.le) (fun i hi => ?_)
      have his : i ≠ s := by simpa using hi
      change q ≤ f i (x b) (x b i)
      rw [show f i (x b) (x b i) = q + (1 - q) / (card i : ℝ) by simp [f, his, hpred b i his]]
      exact le_add_of_nonneg_right
        (div_nonneg (sub_nonneg.mpr hq1.le) (Nat.cast_nonneg _))
    exact (hlarge _ (by simpa using Finset.card_le_univ (univ \ {s} : Finset (Fin n)))).trans_le hl
  have hobs (b : Fin 2) : (15 / 32 : ℝ) < M.joint (x b) := by
    have hcard : card s = 2 := ite_eq_left hsR
    have hcpt : M.cpt s (x b) (x b s) ≥ 1 / 2 := by
      change (1 / 2 : ℝ) ≤ f s (x b) (x b s)
      norm_num [f, hcard]
    have hprod : M.joint (x b) = M.cpt s (x b) (x b s) * M.doJoint {s} (x b) (x b) := by
      unfold Model.joint Model.doJoint
      rw [ite_eq_left (fun _ _ => rfl), ← Finset.erase_eq]
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ s)).symm
    rw [hprod]
    calc (15 / 32 : ℝ) < (1 / 2) * M.doJoint {s} (x b) (x b) := by linarith [hroot b]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcpt (M.doJoint_nonneg _ _ _)
  refine ⟨⟨card, M, x, ?_, ?_, hroot, hobs⟩⟩
  · intro i hi
    exact ite_eq_right (fun h : R i => h.1 hi)
  · intro i hi hp e
    have he := congrArg Fin.val e
    simp [x, show R i from ⟨hi, hp⟩] at he

theorem marginal_lt_of_outside {n : ℕ} {card : Fin n → ℕ}
    (f : (∀ i, Fin (card i)) → ℝ) (hf : ∀ w, 0 ≤ f w) (hn : ∑ w, f w = 1)
    (S : Finset (Fin n)) (z w : ∀ i, Fin (card i))
    (hout : ¬ ∀ i ∈ S, w i = z i) {c : ℝ} (hc : c < f w) :
    marg f S z < 1 - c := by
  classical
  let D := univ.filter (fun v : ∀ i, Fin (card i) => ∀ i ∈ S, v i = z i)
  have hd : (∑ v ∈ D, f v) = marg f S z := by
    unfold D marg
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext v
    simp only [Finset.mem_filter]
  rw [← hd]
  have hw : w ∉ D := by simpa [D] using hout
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (insert w D)) (fun v _ _ => hf v)
  rw [Finset.sum_insert hw, hn] at hsum
  linarith

theorem cond_large_of_two_points {n : ℕ} {card : Fin n → ℕ}
    (f : (∀ i, Fin (card i)) → ℝ) (hf : ∀ w, 0 ≤ f w) (hn : ∑ w, f w = 1)
    (S D : Finset (Fin n)) (z w : ∀ i, Fin (card i))
    (hz : (15 / 32 : ℝ) < f z) (hw : (15 / 32 : ℝ) < f w)
    (hout : ¬ ∀ i ∈ D, w i = z i) :
    (3 / 4 : ℝ) < cond f S D z := by
  classical
  have hD := marginal_lt_of_outside f hf hn D z w hout hw
  have hp := marg_pos hf D (show 0 < f z by linarith)
  have hSD : f z ≤ marg f (S ∪ D) z := by
    unfold marg
    exact Finset.single_le_sum (fun v _ => hf v) (by simp)
  rw [cond, lt_div_iff₀ hp]
  linarith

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
    {t y : Fin n} {A : Finset (Fin n)} {R : Fin 3 → Finset (Fin n)}

theorem score_trivial_A (hG : Acyclic G) (hr : Binding R t y)
    (hA : ∀ i ∈ R 2, card i = 1)
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = marg M.joint {y} x := by
  have same (i : Fin n) (hi : i ∈ R 2) (u v : Fin (card i)) : u = v :=
    (show Subsingleton (Fin (card i)) by rw [hA i hi]; infer_instance).elim _ _
  have he (S : Finset (Fin n)) (w : ∀ i, Fin (card i)) :
      marg M.joint (S ∪ R 2) w = marg M.joint S w := by
    unfold marg
    apply sum_congr _ (fun _ _ => rfl)
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_union, or_imp, forall_and]
    exact and_iff_left fun i hi => same i hi _ _
  have hz (w : ∀ i, Fin (card i)) : marg M.joint (R 2) w = 1 := by
    simpa [marg_empty, ← M.doJoint_empty w, M.sum_doJoint hG] using he ∅ w
  have off_eq : off (R 2) x = {x} := by
    ext z
    simp only [off,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro h
      funext i
      by_cases hi : i ∈ R 2
      · exact same i hi _ _
      exact h i hi
    · rintro rfl i _
      rfl
  rw [eval_score hr, score, off_eq, sum_singleton, cond, union_comm, he,
    div_self (positive_margin M _ _).ne', one_mul, cond, he, hz, div_one]

theorem no_directed_path_avoiding_A (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    t ∉ ancestors (under G (R 2)) {y} := by
  classical
  intro hpath
  obtain ⟨hty,hta,hya⟩ := apart hr
  let A := R 2
  let H := under G A
  have hsub : H.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hH : Acyclic H := by
    obtain ⟨rank, h⟩ := hG
    exact ⟨rank, fun i j hj => h i j (hsub i hj)⟩
  obtain ⟨W⟩ := copyWitness H t A hta
    (fun i j hi hj => (mem_sdiff.mp hj).2 hi)
  let card := W.card
  let M := W.model
  let x := W.x
  have hm (b : Fin 2) : (1 / 2 : ℝ) < M.doJoint {t} (x b) (x b) :=
    (by norm_num : (1 / 2 : ℝ) < 15 / 16).trans (W.rootMass b)
  let z := Function.update (x 0) y (x 1 y)
  have hzy : z y = x 1 y := Function.update_self y (x 1 y) (x 0)
  have hzt : z t = x 0 t := Function.update_of_ne hty (x 1 y) (x 0)
  have hdiff : x 0 y ≠ x 1 y :=
    W.different y hya ((mem_ancestors_singleton_iff _ _ _).mp hpath)
  have hleft : (1 / 2 : ℝ) < M.effect t y (x 1) := by
    apply (hm 1).trans_le
    exact Finset.single_le_sum (f := M.doJoint {t} (x 1))
      (fun w _ => M.doJoint_nonneg _ _ w) (by simp)
  have hright : M.effect t y z < (1 / 2 : ℝ) := by
    unfold Model.effect
    rw [M.doJoint_congr {t} (x0' := x 0) (by simpa using hzt)]
    convert marginal_lt_of_outside (M.doJoint {t} (x 0)) (M.doJoint_nonneg _ _)
      (M.sum_doJoint hH _ _) {y} z (x 0) (by simpa [hzy] using hdiff) (hm 0) using 1
    norm_num
  have hvalid0 := ((hv card).anti hsub) M z
  have hvalid1 := ((hv card).anti hsub) M (x 1)
  rw [score_trivial_A hH hr W.oneCard] at hvalid0 hvalid1
  have e : marg M.joint {y} z = marg M.joint {y} (x 1) :=
    marg_congr _ _ (by simpa using hzy)
  change _ = M.effect t y z at hvalid0
  change _ = M.effect t y (x 1) at hvalid1

  linarith

-- After cutting the arrows out of t, no single source may feed all
-- three of t, y and a member of A.
theorem no_common_source (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (s : Fin n) :
    let H := under G {t}
    ¬ (s ∈ ancestors H {t} ∧ s ∈ ancestors H (R 2) ∧ s ∈ ancestors H {y}) := by
  classical
  dsimp only
  rintro ⟨ht, ha, hy⟩
  obtain ⟨hty,_,_⟩ := apart hr
  let A := R 2
  let H := under G {t}
  obtain ⟨a, haA, hpa⟩ := (mem_ancestors_iff_reaches _ _ _).mp ha
  have hsub : H.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hH : Acyclic H := by
    obtain ⟨rank, hrank⟩ := hG
    exact ⟨rank, fun i j hj => hrank i j (hsub i hj)⟩
  have htH (j : Fin n) : t ∉ H j := fun h => (mem_sdiff.mp h).2 (by simp)
  obtain ⟨W⟩ := copyWitness H s ∅ (notMem_empty _) (by simp)
  let card := W.card
  let M := W.model
  let x := W.x
  have hdt : x 0 t ≠ x 1 t :=
    W.different t (notMem_empty _) ((mem_ancestors_singleton_iff _ _ _).mp ht)
  have hda : x 0 a ≠ x 1 a :=
    W.different a (notMem_empty _) hpa
  have hdy : x 0 y ≠ x 1 y :=
    W.different y (notMem_empty _) ((mem_ancestors_singleton_iff _ _ _).mp hy)
  have hf (w : ∀ i, Fin (card i)) : 0 ≤ M.joint w :=
    Finset.prod_nonneg fun i _ => (M.pos i w (w i)).le
  have hn : ∑ w, M.joint w = 1 := by
    rw [← M.doJoint_empty (x 0), M.sum_doJoint hH]
  have hA : (3 / 4 : ℝ) < cond M.joint A {t} (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (W.obsMass 1) (W.obsMass 0) (fun h => hdt (h t (by simp)))
  have hY : (3 / 4 : ℝ) < cond M.joint {y} A (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (W.obsMass 1) (W.obsMass 0) (fun h => hda (h a haA))
  have hformula : (9 / 16 : ℝ) < (F.bindSets R).eval M.joint (x 1) := by
    rw [eval_score hr, score]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (a := x 1) (f := fun w =>
      cond M.joint A {t} w * cond M.joint {y} A w) ?_ ?_)
    · have h := mul_lt_mul hA hY.le (by norm_num) (by linarith : 0 ≤ cond M.joint A {t} (x 1))
      linarith
    · intro w _
      have hnonneg (S D : Finset (Fin n)) : 0 ≤ cond M.joint S D w := by
        unfold cond
        exact div_nonneg (Finset.sum_nonneg fun v _ => hf v)
          (Finset.sum_nonneg fun v _ => hf v)
      exact mul_nonneg (hnonneg _ _) (hnonneg _ _)
    · simp [off]
  let z := Function.update (x 0) t (x 1 t)
  have hproduct : M.doJoint {t} (x 1) z =
      ∏ i ∈ univ \ {t}, M.cpt i (x 0) (x 0 i) := by
    unfold Model.doJoint
    rw [ite_eq_left (by simp [z])]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hit : i ≠ t := by simpa using hi
    have hlocal : M.cpt i z = M.cpt i (x 0) := by
      apply M.local_
      intro j hj
      apply Function.update_of_ne
      intro e
      subst j
      exact htH i hj
    rw [hlocal]
    exact congrArg (M.cpt i (x 0)) (Function.update_of_ne hit _ _)
  have hmass : (15 / 32 : ℝ) < M.doJoint {t} (x 1) z := by
    apply (W.obsMass 0).trans_le
    have hjoint : M.joint (x 0) = M.cpt t (x 0) (x 0 t) * M.doJoint {t} (x 1) z := by
      unfold Model.joint
      rw [hproduct, ← Finset.erase_eq]
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ t)).symm
    have hle : M.cpt t (x 0) (x 0 t) ≤ 1 := by
      rw [← M.norm t (x 0)]
      exact Finset.single_le_sum (fun v _ => (M.pos t (x 0) v).le) (Finset.mem_univ _)
    rw [hjoint]
    exact mul_le_of_le_one_left (M.doJoint_nonneg _ _ _) hle
  have heffect : M.effect t y (x 1) < 1 - (15 / 32 : ℝ) := by
    exact marginal_lt_of_outside (M.doJoint {t} (x 1)) (M.doJoint_nonneg _ _)
      (M.sum_doJoint hH _ _) {y} (x 1) z
      (fun h => hdy ((Function.update_of_ne hty.symm _ _).symm.trans (h y (by simp)))) hmass
  have hvalid := ((hv card).anti hsub) M (x 1)
  change _ = M.effect t y (x 1) at hvalid
  linarith

-- High-weight entries have weight 1 and other entries have weight e.
-- The two assignments give at least eL mass to (A,t) and (A,y).
-- Every assignment contributing to either denominator or to the
-- interventional outcome needs a low-weight entry. Thus validity
-- would imply (eL)^2 ≤ (Ne)^3.
abbrev State (n : ℕ) := Fin n → Fin 3

theorem rare_obstruction (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (good : Fin n → State n → Fin 3 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 0)
    (w₁ w₂ : State n)
    (hA : ∀ i ∈ R 2, w₂ i = w₁ i)
    (p q : Fin n)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (h₂ : ∀ i, i ≠ q → good i w₂ (w₂ i))
    (c₁ : ∀ x, (∀ i ∈ ({t} : Finset (Fin n)), x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₂ : ∀ x, (∀ i ∈ R 2, x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₃ : ∀ x, x t = w₁ t → x y = w₂ y → (∀ i, i ≠ t → good i x (x i)) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/3 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let e := min 1 ((L*L) / (N*N*N) / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos hl hl) (mul_pos (mul_pos hn hn) hn)))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*N*N*e < L*L := by
    rw [mul_comm, ← lt_div_iff₀ (mul_pos (mul_pos hn hn) hn)]
    exact (min_le_right _ _).trans_lt (half_lt_self (by
      exact div_pos (mul_pos hl hl) (mul_pos (mul_pos hn hn) hn)))
  let f (i : Fin n) (x : State n) (v : Fin 3) : ℝ := if good i x v then 1 else e
  have fp (i x v) : 0 < f i x v := by unfold f; split <;> first | exact zero_lt_one | exact ep
  have fle (i x v) : f i x v ≤ 1 := by unfold f; split <;> first | exact le_rfl | exact es
  let d (i : Fin n) (x : State n) := ∑ v, f i x v
  have dlo (i x) : 1 ≤ d i x := by
    have hh := single_le_sum (s := univ) (f := f i x) (fun v _ => (fp i x v).le) (mem_univ 0)
    simpa only [f, ite_eq_left (hd i x)] using hh
  have dhi (i x) : d i x ≤ 3 := by
    have hh := sum_le_sum (s := univ) (fun v _ => fle i x v)
    simpa [d] using hh
  have dp (i x) : 0 < d i x := zero_lt_one.trans_le (dlo i x)
  let M : Model G (fun _ => Fin 3) := {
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
  have low (i x) (h : good i x (x i)) : 1 / 3 ≤ M.cpt i x (x i) := by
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
    have eq : L = ∏ _i : Fin n, (1/3 : ℝ) := by simp [L]
    rw [eq, ← mul_prod_erase _ _ (mem_univ k), Model.joint,
      ← mul_prod_erase _ _ (mem_univ k), ← mul_assoc]
    refine mul_le_mul ?_ (prod_le_prod₀ (by intros; norm_num)
      (fun i hi => low i x (h i (ne_of_mem_erase hi)))) (prod_nonneg (by intros; norm_num)) (M.pos _ _ _).le
    change _ ≤ f k x _ / d k x
    rw [← mul_div_assoc, mul_one]
    exact div_le_div₀ (fp _ _ _).le (by unfold f; split; exact es; exact le_rfl)
      (dp _ _) (dhi _ _)
  have up (P : State n → ℝ) (S : Finset (Fin n)) (z : State n)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ e) : marg P S z ≤ N * e := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, e := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : State n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
      _ = _ := by simp [N]
  obtain ⟨hty,_,hya⟩ := apart hr
  let z := Function.update w₁ y (w₂ y)
  have hz (i : Fin n) (h : i ≠ y) : z i = w₁ i := Function.update_of_ne h _ _
  have ht : z t = w₁ t := hz t hty
  have hy : z y = w₂ y := Function.update_self _ _ _
  have zA (i) (h : i ∈ R 2) := hz i (ne_of_mem_of_not_mem h hya)
  have zT (i) (h : i ∈ ({t} : Finset (Fin n))) : z i = w₁ i := by
    obtain rfl := mem_singleton.mp h
    exact ht
  have u₁ : marg M.joint {t} z ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => c₁ w
      (fun i hi => (hw i hi).trans (zT _ hi)) (fun i => h i (mem_univ _))
  have u₂ : marg M.joint (R 2) z ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => c₂ w
      (fun i hi => (hw i hi).trans (zA _ hi)) (fun i => h i (mem_univ _))
  have u₃ : M.effect t y z ≤ N * e := by
    apply up
    intro w hw
    unfold Model.doJoint
    split
    next hh =>
      exact upper w _ fun h => c₃ w ((hh t (by simp)).trans ht)
        ((hw y (by simp)).trans hy) (fun i hi => h i (by simp [hi]))
    next => exact ep.le
  have lm (S : Finset (Fin n)) (w : State n) (h : ∀ i ∈ S, w i = z i) :
      M.joint w ≤ marg M.joint S z := by
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => (joint_pos M w).le) (mem_agree.mpr h)
  have l₁ : e * L ≤ marg M.joint (R 2 ∪ {t}) z := by
    apply (lower w₁ p h₁).trans
    apply lm
    intro i hi
    exact (mem_union.mp hi).elim (fun h => (zA i h).symm) (fun h => (zT i h).symm)
  have l₂ : e * L ≤ marg M.joint ({y} ∪ R 2) z := by
    apply (lower w₂ q h₂).trans
    apply lm
    intro i hi
    rcases mem_union.mp hi with h | h
    · obtain rfl := mem_singleton.mp h
      exact hy.symm
    · exact (hA i h).trans (zA i h).symm
  have hval := hv (fun _ => 3) M z
  rw [eval_score hr,score] at hval
  have one : cond M.joint (R 2) {t} z * cond M.joint {y} (R 2) z ≤ N * e := by
    apply le_trans _ u₃
    rw [← hval]
    have nn (S H : Finset (Fin n)) (w : State n) : 0 ≤ cond M.joint S H w :=
      (div_pos (positive_margin _ _ _) (positive_margin _ _ _)).le
    exact single_le_sum (fun w _ => mul_nonneg (nn _ _ w) (nn _ _ w)) (by simp [off])
  rw [cond,cond,div_mul_div_comm,
    div_le_iff₀ (mul_pos (positive_margin M _ _) (positive_margin M _ _))] at one
  have lo := mul_le_mul l₁ l₂ (mul_pos ep hl).le (positive_margin M _ _).le
  have up' := mul_le_mul_of_nonneg_left (mul_le_mul u₁ u₂
    (positive_margin M _ _).le (mul_pos hn ep).le) (mul_pos hn ep).le
  have bad := lo.trans (one.trans up')
  have hh := mul_lt_mul_of_pos_right small (mul_pos ep ep)
  linarith only [hh,bad]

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
    (p : Reach G u v) : Reach (under G Z) u v ∨ u ∈ ancestors G Z := by
  rcases reach_under_or_through Z p with h | ⟨i,hi,hui,_⟩
  · exact Or.inl h
  · exact Or.inr ((mem_ancestors_iff_reaches _ _ _).mpr ⟨i,hi,hui⟩)

def ClosedOn (G : Graph (Fin n)) (A : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ c ∈ ancestors G A, ∀ i ∈ insert c (G c), i ∉ A →
    ∀ j ∈ insert c (G c), j ∉ A → (P i ↔ P j)

theorem out_bridge (hr : Binding R t y) (ht : t ∈ ancestors G (R 2))
    (hf : ¬ DSep G {y} {t} (R 2)) :
    ∃ u, u ∉ R 2 ∧ Reach (under G (R 2)) u y ∧
      ∀ P, P t → ClosedOn G (R 2) P → P u := by
  classical
  let A := R 2
  let L := ancestors G A
  let W (i : Fin n) := ∀ P, P t → ClosedOn G A P → P i
  let H (i : Fin n) := i ∈ L ∧ W i
  by_contra hn
  have hy : ∀ i, i ∉ A → Reach (under G A) i y → ¬ H i :=
    fun i h p hi => hn ⟨i,h,p,hi.2⟩
  have hj (c : Fin n) (hc : c ∈ ancestors G ({t} ∪ {y} ∪ A)) :
      c ∈ L ∨ Reach (under G A) c y := by
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    simp only [mem_union, mem_singleton] at hv
    rcases hv with (rfl|rfl)|hv
    · left
      obtain ⟨a,ha,pa⟩ := (mem_ancestors_iff_reaches _ _ _).mp ht
      exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,p.trans pa⟩
    · exact (reach_cut_last p).symm
    · exact Or.inl ((mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,p⟩)
  apply hf
  apply DSep.symm
  refine sep_coloring H ?_ ?_ ?_
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨ht, fun _ h _ => h⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact hy _ (apart hr).2.2 .refl
  · intro c hc i hi ia j hji ja
    rcases hj c hc with h | h
    · have hs : insert c (G c) ⊆ L :=
        insert_subset h (fun _ he => ancestors_parent_closed G _ h he)
      exact ⟨fun h' => ⟨hs hji, fun P hP hh => (hh c h i hi ia j hji ja).mp (h'.2 P hP hh)⟩,
        fun h' => ⟨hs hi, fun P hP hh => (hh c h i hi ia j hji ja).mpr (h'.2 P hP hh)⟩⟩
    · have neg (i) (hi : i ∈ insert c (G c)) (ha : i ∉ A) : ¬ H i := by
        apply hy i ha
        rcases mem_insert.mp hi with rfl | hi
        · exact h
        · exact h.head (mem_sdiff.mpr ⟨hi,ha⟩)
      exact iff_of_false (neg _ hi ia) (neg _ hji ja)

theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

-- Conditioning on A forces a choice of 2 versus a different value to
-- agree across each ancestral family outside A. ClosedOn records this
-- propagation, including propagation between parents of a collider in A.
theorem no_color_bridge (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    {p u : Fin n} (hp : p ∈ ancestors (under G (R 2)) {t})
    (hs : p ∈ ancestors G (R 2))
    (huy : Reach (under G (R 2)) u y)
    (hu : ∀ P, P p → ClosedOn G (R 2) P → P u) : False := by
  classical
  obtain ⟨_,htA,hyA⟩ := apart hr
  let A := R 2
  let w₁ : State n := fun _ => 1
  let w₂ : State n := fun i => if i ∈ A then 1 else 2
  let fits (i : Fin n) (x w : State n) (v : Fin 3) :=
    v = w i ∧ ∀ j ∈ G i, x j = w j
  let good (i : Fin n) (x : State n) (v : Fin 3) :=
    v = 0 ∨ (i ≠ p ∧ fits i x w₁ v) ∨ (i ≠ u ∧ fits i x w₂ v)
  have h₂ (i) : w₂ i = (if i ∈ A then 1 else 2) := rfl
  have aux : ∀ i ∈ ancestors (under G A) {t}, i ∉ A := by
    apply back_prop
    · simpa using htA
    exact fun _ _ _ hj => (mem_sdiff.mp hj).2
  have pa : p ∉ A := aux p hp
  have noT (x : State n) (h : good p x (x p)) : x p ≠ 1 := by
    rcases h with h | h | h
    · rw [h]
      decide
    · exact (h.1 rfl).elim
    · rw [h.2.1,h₂,ite_eq_right pa]
      decide
  have noU (x : State n) (i : Fin n) (h : good i x (x i)) (hh : x i = 2) :
      i ≠ u ∧ fits i x w₂ (x i) := by
    rcases h with h | h | h
    · exact (by rw [hh] at h; contradiction)
    · have e : (2 : Fin 3) = 1 := hh.symm.trans h.2.1
      contradiction
    · exact h
  apply rare_obstruction hr hv good _ (fun _ _ => Or.inl rfl) w₁ w₂
    (fun _ h => ite_eq_left h) p u
    (fun _ h => Or.inr (Or.inl ⟨h,rfl,fun _ _ => rfl⟩))
    (fun _ h => Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩))
  · intro x h hx
    apply noT x (hx p)
    have hs' : ∀ i ∈ ancestors (under G A) {t}, i ∉ A ∧ x i = 1 := by
      apply back_prop
      · intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨htA,h _ (mem_singleton_self _)⟩
      intro i hi j hj
      obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
      refine ⟨hn,?_⟩
      rcases hx i with hd | h1 | h2
      · rw [hi.2] at hd
        contradiction
      · exact h1.2.2 _ hj
      · have e := hi.2.symm.trans h2.2.1
        simp [w₂,hi.1] at e
    exact (hs' p hp).2
  · intro x h hx
    have nonzero : ∀ i ∈ ancestors G A, x i = 1 ∨ x i = 2 := by
      refine back_prop _ _ _ (fun i hi => Or.inl (h i hi)) ?_
      intro i hi j hj
      rcases hx i with hd | h1 | h2
      · rcases hi with hi|hi <;> rw [hd] at hi <;> contradiction
      · exact Or.inl (h1.2.2 j hj)
      · rw [h2.2.2 j hj,h₂]
        split <;> simp
    have xt : x p = 2 := (nonzero p hs).resolve_left (noT _ (hx p))
    have xp : ClosedOn G A (fun i => x i = 2) := by
      intro c hc i hi ia j hj ja
      change x i = 2 ↔ x j = 2
      have all (w : State n) (hw : fits c x w (x c)) :
          ∀ k ∈ insert c (G c), x k = w k := by
        intro k hk
        rcases mem_insert.mp hk with rfl | h
        · exact hw.1
        · exact hw.2 _ h
      rcases hx c with hd|h1|h2
      · rcases nonzero c hc with he|he <;> rw [hd] at he <;> contradiction
      · rw [all _ h1.2 _ hi, all _ h1.2 _ hj]
      · rw [all _ h2.2 _ hi, all _ h2.2 _ hj,h₂,h₂,ite_eq_right ia,ite_eq_right ja]
    exact (noU x u (hx u) (hu _ xt xp)).1 rfl
  · intro x hxt hxy hx
    have ht' : x t = 1 := hxt
    have step : ∀ i ∈ ancestors (under G A) {y}, i ∉ A ∧ x i = 2 := by
      apply back_prop
      · intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨hyA,hxy.trans (ite_eq_right hyA)⟩
      intro i hi j hj
      have hit : i ≠ t := by
        rintro rfl
        have e := ht'.symm.trans hi.2
        contradiction
      have hp := (noU x i (hx i hit) hi.2).2.2 j (mem_sdiff.mp hj).1
      exact ⟨(mem_sdiff.mp hj).2,hp.trans (ite_eq_right (mem_sdiff.mp hj).2)⟩
    have xu := (step u ((mem_ancestors_singleton_iff _ _ _).mpr huy)).2
    have hut : u ≠ t := by
      rintro rfl
      rw [ht'] at xu
      contradiction
    exact (noU x u (hx u hut) xu).1 rfl
  · intro i x x' h
    funext v
    have e (w : State n) : fits i x w v = fits i x' w v := by
      unfold fits
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h j hj])
    simp only [good,e]

-- At a sink a in A, a connection given the rest of A has to use a
-- parent of a. Follow its moral component to a directed path to v.
theorem sink_contact {a v : Fin n} (ha : a ∈ A) (hv : v ∉ A)
    (sink : ∀ c ∈ ancestors G (insert v A), a ∉ G c)
    (h : ¬ DSep G {v} {a} (A \ {a})) :
    ∃ u, u ∉ A ∧ u ∈ ancestors G A ∧ Reach (under G A) u v ∧
      ∀ P, ClosedOn G A P → (∀ k ∈ G a, k ∉ A → P k) → P u := by
  classical
  let W (i : Fin n) := ∀ P, ClosedOn G A P → (∀ k ∈ G a, k ∉ A → P k) → P i
  let P (i : Fin n) := i = a ∨ (i ∈ ancestors G A ∧ W i)
  by_contra hn
  have neg (i) (ia : i ∉ A) (p : Reach (under G A) i v) : ¬ P i := by
    rintro (rfl|⟨hi,hw⟩)
    · exact ia ha
    exact hn ⟨i,ia,hi,p,hw⟩
  have hu : {a} ∪ {v} ∪ (A \ {a}) = insert v A := by
    rw [union_comm {a},union_assoc,← insert_eq,← insert_eq,← erase_eq,insert_erase ha]
  apply h
  apply DSep.symm
  refine sep_coloring P (fun _ hi => Or.inl (mem_singleton.mp hi)) ?_ ?_
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact neg _ hv .refl
  rw [hu]
  intro c hc i hi ia j hj ja
  by_cases ce : c = a
  · subst c
    have yes (i) (hi : i ∈ insert a (G a)) (ia : i ∉ A \ {a}) : P i := by
      by_cases e : i = a
      · exact Or.inl e
      have hia : i ∉ A := fun hh => ia (mem_sdiff.mpr ⟨hh,by simp [e]⟩)
      have he := (mem_insert.mp hi).resolve_left e
      exact Or.inr ⟨ancestors_parent_closed G _ (seed_mem_ancestors _ _ ha) he,
        fun _ _ hp => hp i he hia⟩
    exact iff_of_true (yes _ hi ia) (yes _ hj ja)
  have ne (i) (hi : i ∈ insert c (G c)) (ia : i ∉ A \ {a}) : i ≠ a ∧ i ∉ A := by
    have e : i ≠ a := by
      rintro rfl
      exact (mem_insert.mp hi).elim (Ne.symm ce) (sink _ hc)
    exact ⟨e, fun h => ia (mem_sdiff.mpr ⟨h,by simp [e]⟩)⟩
  obtain ⟨ei,ni⟩ := ne _ hi ia
  obtain ⟨ej,nj⟩ := ne _ hj ja
  by_cases hl : c ∈ ancestors G A
  · have hs : insert c (G c) ⊆ ancestors G A :=
      insert_subset hl (fun _ he => ancestors_parent_closed G _ hl he)
    simp only [P,ei,ej,hs hi,hs hj,true_and,false_or]
    exact ⟨fun ii Q hq q => (hq c hl i hi ni j hj nj).mp (ii Q hq q),
      fun jj Q hq q => (hq c hl i hi ni j hj nj).mpr (jj Q hq q)⟩
  · have hp : Reach (under G A) c v := by
      obtain ⟨z,hz,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      rcases mem_insert.mp hz with rfl | hz
      · exact (reach_cut_last p).resolve_right hl
      · exact (hl ((mem_ancestors_iff_reaches _ _ _).mpr ⟨z,hz,p⟩)).elim
    have no (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A) : ¬ P k := by
      apply neg k nk
      rcases mem_insert.mp hk with rfl | hk
      · exact hp
      · exact hp.head (mem_sdiff.mpr ⟨hk,nk⟩)
    exact iff_of_false (no _ hi ni) (no _ hj nj)

-- If a remaining variable is not an ancestor of either endpoint,
-- a maximal such variable is a sink in both relevant ancestral graphs.
-- Its contacts with t and y then give a forbidden moral connection.
theorem reduced_ancestry (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2)) :
    ∀ i ∈ R 2, Reach G i t ∨ Reach G i y := by
  classical
  obtain ⟨r,le⟩ := hG
  obtain ⟨_,hta,hya⟩ := apart hr
  let K := (R 2).filter fun i => ¬ (Reach G i t ∨ Reach G i y)
  intro i hi
  by_contra hn
  obtain ⟨a,hk,hm⟩ := K.exists_max_image r ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨ha,ha'⟩ := mem_filter.mp hk
  have sink (v) (he : v = t ∨ v = y) : ∀ c ∈ ancestors G (insert v (R 2)), a ∉ G c := by
    intro c hc e
    obtain ⟨z,hz,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    have q : Reach G a z := p.head e
    rcases mem_insert.mp hz with rfl|hz
    · apply ha'
      rcases he with rfl|rfl
      · exact Or.inl q
      · exact Or.inr q
    apply (not_lt_of_ge (hm z _)) ((le c a e).trans_le (reach_rank le p))
    exact mem_filter.mpr ⟨hz, fun h => ha' (h.imp (fun g => q.trans g) (fun g => q.trans g))⟩
  obtain ⟨ht,hy⟩ := red _ ha
  obtain ⟨p,_,ph,pt,pc⟩ := sink_contact ha hta (sink t (Or.inl rfl)) ht
  obtain ⟨u,_,_,uy,uc⟩ := sink_contact ha hya (sink y (Or.inr rfl)) hy
  apply no_color_bridge hr hv ((mem_ancestors_singleton_iff _ _ _).mpr pt) ph uy
  intro P hp hc
  apply uc P hc
  intro k hk ka
  by_contra hn
  apply pc (fun j => ¬ P j) (fun c h i hi ni j hj nj => not_congr (hc c h i hi ni j hj nj)) _ hp
  exact fun j hj ja hh => hn ((hc a (seed_mem_ancestors _ _ ha) j
    (mem_insert_of_mem hj) ja k (mem_insert_of_mem hk) ka).mp hh)

end Obstacles

section GraphConclusion

variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {R : Fin 3 → Finset (Fin n)} {A Z : Finset (Fin n)}

-- Color the ancestors of t. For separation it suffices that each
-- remaining ancestral family has only uncolored parents.
theorem sep_by_ancestors
    (neg : ∀ i ∈ A, ¬ Reach G i t)
    (closed : ∀ c ∈ ancestors G (A ∪ Z), ¬ Reach G c t →
      ∀ i ∈ G c, ¬ Reach G i t) : DSep G {t} A Z := by
  refine sep_coloring (fun i => Reach G i t) ?_ neg ?_
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact .refl
  intro c hc i hi _ j hj _
  by_cases h : Reach G c t
  · have all (k) (hk : k ∈ insert c (G c)) : Reach G k t := by
      rcases mem_insert.mp hk with rfl | hk
      · exact h
      · exact h.head hk
    exact iff_of_true (all _ hi) (all _ hj)
  · have ca : c ∈ ancestors G (A ∪ Z) := by
      rw [union_assoc] at hc
      obtain ⟨u,hu,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      rcases mem_union.mp hu with hu | hu
      · obtain rfl := mem_singleton.mp hu
        exact (h p).elim
      exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨u,hu,p⟩
    have none (k) (hk : k ∈ insert c (G c)) : ¬ Reach G k t := by
      rcases mem_insert.mp hk with rfl | hk
      · exact h
      · exact closed c ca h k hk
    exact iff_of_false (none _ hi) (none _ hj)

-- The common-ancestor argument for marginal separation in Shape14,
-- with a set as the second endpoint.
theorem marginal_sep (h : ∀ i, Reach G i t → i ∉ ancestors G A) :
    DSep G {t} A ∅ := by
  apply sep_by_ancestors
  · exact fun i hi p => h i p (seed_mem_ancestors _ _ hi)
  rw [union_empty]
  exact fun c hc _ i hi p => h i p (ancestors_parent_closed _ _ hc hi)

theorem no_directed_bar_sep (h : ¬ Reach G t y) :
    DSep (bar G {t}) {t} {y} ∅ := by
  apply marginal_sep
  intro i hit hiy
  have eq : i = t := by
    rcases hit.cases_tail with he | ⟨j,_,e⟩
    · exact he.symm
    · simp [bar] at e
  subst i
  have sub : (bar G {t}).Sub G := by
    intro u v hv
    by_cases e : u = t
    · simp [bar,e] at hv
    · simpa [bar,e] using hv
  exact h (reach_mono sub ((mem_ancestors_singleton_iff _ _ _).mp hiy))

theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

-- When t reaches A, any common source of t and y in G[under t]
-- either also reaches A there, or reaches both endpoints avoiding A.
-- In the latter case the source itself joins the two paths inside An(A).
theorem under_sep (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ht : t ∈ ancestors G (R 2)) : DSep (under G {t}) {t} {y} ∅ := by
  apply marginal_sep
  intro i it' iy
  have no : i ∉ ancestors (under G {t}) (R 2) :=
    fun ia => no_common_source hG hr hv i
      ⟨(mem_ancestors_singleton_iff _ _ _).mpr it',ia,iy⟩
  have ia : i ∈ ancestors G (R 2) := by
    obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ht
    exact (mem_ancestors_iff_reaches _ _ _).mpr
      ⟨a,ha,(reach_mono (sub_under _ _) it').trans p⟩
  have avoid {v : Fin n} (p : Reach (under G {t}) i v) :
      Reach (under G (R 2)) i v := by
    have path := (reach_cut_last (Z := R 2) p).resolve_right no
    refine reach_mono ?_ path
    intro c j hj
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hj).1).1,(mem_sdiff.mp hj).2⟩
  exact no_color_bridge hr hv ((mem_ancestors_singleton_iff _ _ _).mpr (avoid it')) ia
    (avoid ((mem_ancestors_singleton_iff _ _ _).mp iy)) (fun _ h _ => h)

theorem reach_under_of_rank {n : ℕ} {G : Graph (Fin n)}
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

-- If t reaches no member of A, it cannot reach y either. In this
-- case the common-source obstruction applies in the original graph.
theorem upstream_sep (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2))
    (ht : t ∉ ancestors G (R 2)) :
    DSep (bar G {t}) {t} {y} ∅ ∧ DSep G {t} (R 2) ∅ := by
  have ty : ¬ Reach G t y := by
    intro p
    exact no_directed_path_avoiding_A hG hr hv
      ((mem_ancestors_singleton_iff _ _ _).mpr ((reach_cut_last p).resolve_right ht))
  have no (i) (it' : Reach G i t) (ia : i ∈ ancestors G (R 2)) (iy : Reach G i y) :
      False := by
    obtain ⟨rank,le⟩ := hG
    apply no_common_source ⟨rank,le⟩ hr hv i
    refine ⟨(mem_ancestors_singleton_iff _ _ _).mpr ?_,?_,
      (mem_ancestors_singleton_iff _ _ _).mpr ?_⟩
    · exact reach_under_of_rank le _ it' (fun u hu => Or.inl (by rw [mem_singleton.mp hu]))
    · obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ia
      refine (mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,reach_under_of_no_through _ p ?_⟩
      rintro u hu ⟨_,q⟩
      obtain rfl := mem_singleton.mp hu
      exact ht ((mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,q⟩)
    · apply reach_under_of_no_through _ iy
      rintro u hu ⟨_,q⟩
      obtain rfl := mem_singleton.mp hu
      exact ty q
  -- Every ancestor of A that cannot reach y must reach t. None of
  -- its parents can reach y, so a member of A outside An(y) could
  -- have been removed by the outcome clause of D.
  have ancestry := reduced_ancestry hG hr hv red
  have toY (a) (ha : a ∈ R 2) : Reach G a y := by
    by_contra hn
    apply (red a ha).2
    apply sep_by_ancestors
    · simpa using hn
    rw [← insert_eq, ← erase_eq, insert_erase ha]
    intro c hc cy i hi iy
    obtain ⟨b,hb,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    rcases ancestry b hb with q|q
    · exact no i ((p.trans q).head hi) (ancestors_parent_closed G _ hc hi) iy
    · exact cy (p.trans q)
  refine ⟨no_directed_bar_sep ty, marginal_sep ?_⟩
  intro i it' ia
  obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ia
  exact no i it' ia (p.trans (toY a ha))

end GraphConclusion
end Small
namespace Aux
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y k : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {A U V L : Finset (Fin n)} {a : Fin n}

theorem respTransfer (hg : Acyclic G) (ty : t ≠ y) (tk : t ≠ k)
    (hk : k ∉ B) (nb : t ∉ ancestors G (insert k B))
    (d : DSep (under G {t}) {y} {k} B) : DSep (bar G {t}) {k} {y} B := by
  let J := bar G {t}
  have sub : J.Sub G := barSub _ _
  have ac := acyclic_subgraph hg sub
  have tb : t ∉ B := fun h => nb (ancSelf _ _ (mem_insert_of_mem h))
  have no : t ∉ ancestors J ({k} ∪ B) := by
    intro e
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp e
    rw [singleton_union] at hv
    exact nb (anc_iff_reaches.mpr ⟨v,hv,reaches_sub sub p⟩)
  have det : Detached (under J {t}) t :=
    ⟨by simp [J,under,bar],by simp [under]⟩
  have sep : DSep J {k} {t} B :=
    (uncutTreatment ac no (sepDetached det tk.symm hk tb).symm).symm
  have sub' : (under J {t}).Sub (under G {t}) :=
    fun i _ h => mem_sdiff.mpr ⟨sub i (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have bb : DSep (under J {t}) {k} {y} B := by
    apply byCond (acyclic_subgraph ac (underSub _ _))
    intro M
    exact markov (acyclic_subgraph hg (underSub _ _)) (M.lift sub') d.symm _
  have e : DSep J {k} {y} (insert t B) :=
    uncutCond (mem_insert_self _ _) (addCond (acyclic_subgraph ac (underSub _ _))
      bb (.inl (sepDetached det tk.symm hk tb)))
  apply byCond ac
  intro M
  have q (z : X n) : cond M.joint {k} (insert t (insert y B)) z = cond M.joint {k} B z := by
    rw [insert_comm,← singleton_union,markov ac M e,← singleton_union,markov ac M sep]
  have ne : t ∉ insert y B := by simp [ty,tb]
  rw [cond_total M.joint ne tk.symm _ (fun _ => pos M _ _)]
  simp only [q,condEq M.joint (show t ∉ ({k} : Finset _) ∪ B by simp [tk,tb]),← sum_mul,
    sum_cond_one M.joint ne _ (pos M _ _),one_mul]

def Short (G : Graph (Fin n)) (t y : Fin n) (B : Finset (Fin n)) :=
  ∀ (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))) x,
    Small.score M.joint t y B x = M.effect t y x

theorem shortDrop (hg : Acyclic G) (ty : t ≠ y) (ht : t ∉ B) (hy : y ∉ B)
    (hv : Short G t y B) (ns : t ∉ ancestors G B) (ne : B.Nonempty) :
    ∃ v ∈ B, DSep G {t} {v} (B \ {v}) ∨ DSep G {y} {v} (B \ {v}) := by
  by_contra h
  let Q : Fin 3 → Finset (Fin n) := ![{t},{y},B]
  have hr : Binding Q t y := by
    refine ⟨rfl,rfl,?_⟩
    intro i j hij
    have a : i = 0 ∨ i = 1 ∨ i = 2 := (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) _
    have b : j = 0 ∨ j = 1 ∨ j = 2 := (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) _
    rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;>
      simp [Q,ht,hy,ty,Ne.symm ty] at *
  have ok : SetFormula.ValidAll G (Small.F.bindSets Q) t y := by
    intro card M x
    rw [Small.eval_score hr]
    exact hv card M x
  have red : Small.Reduced G t y (Q 2) :=
    fun i hi => not_or.mp (fun d => h ⟨i,hi,d⟩)
  have ds : DSep G {t} B ∅ := (Small.upstream_sep hg hr ok red ns).2
  obtain ⟨v,hv⟩ := ne
  exact h ⟨v,hv,.inl (by simpa only [union_empty,erase_eq] using sepMove ds hv)⟩

theorem collapse (hg : Acyclic G) {card : Fin n → ℕ} (M : Model G (fun i => Fin (card i)))
    (hy : y ∉ A) (ta : t ∉ A) (ab : Disjoint A B)
    (h : DSep G {t} {y} (A ∪ B)) (x : ∀ i, Fin (card i)) :
    score M.joint t y A B x = Small.score M.joint t y B x := by
  rw [score,union_comm A B,splitSum ab.symm,union_comm B A,Small.score]
  refine sum_congr rfl fun z _ => ?_
  have p (w) (hw : w ∈ off A z) : cond M.joint B {t} w = cond M.joint B {t} z := by
    apply cond_congr
    intro i hi
    simp only [off,mem_filter] at hw
    exact hw.2 i (disjoint_right.mp (show Disjoint A (B ∪ {t}) by simp [ab,ta]) hi)
  have e : ∑ w ∈ off A z, cond M.joint (A ∪ {y}) B w = cond M.joint {y} B z := by
    have q (w) (hw : w ∈ off A z) : cond M.joint (A ∪ {y}) B w =
        marg M.joint (A ∪ ({y} ∪ B)) w / marg M.joint B z := by
      have b : marg M.joint B w = marg M.joint B z :=
        by simp only [off,mem_filter] at hw; exact marg_congr _ _ fun i hi => hw.2 _ (disjoint_right.mp ab hi)
      rw [cond,union_assoc,b]
    rw [sum_congr rfl q,← sum_div,sumMargSet _ (show Disjoint A ({y} ∪ B) by simp [hy,ab]),cond]
  rw [← e,mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [p _ hw,← singleton_union,markov hg M h.symm,mul_left_comm,
    union_comm A {y},condChain]

theorem emptyScore (M : Net G) (ht : t ∉ B) (hy : y ∉ B) (x : X n) :
    score M.joint t y ∅ B x = cond M.joint {y} {t} x := by
  simp only [score,empty_union,show ∀ z, cond M.joint ∅ B z = 1 from
    fun z => by rw [cond,empty_union,div_self (massPos M _ _)],one_mul]
  have e (z) (hz : z ∈ off B x) : cond M.joint B {t} z * cond M.joint {y} (insert t B) z =
      marg M.joint (B ∪ ({y} ∪ {t})) z / marg M.joint {t} x := by
    have q : marg M.joint {t} z = marg M.joint {t} x := marg_congr _ _ (by simpa using memOff.mp hz t ht)
    rw [← singleton_union,union_comm {t} B,← condChain M,cond,q]
    rw [union_comm {y} B,union_assoc]
  rw [sum_congr rfl e,← sum_div,sumMargSet _ (by simp [ht,hy]),cond]

end
end Aux
namespace Aux
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y k : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {A U V L : Finset (Fin n)} {a : Fin n}

theorem regroup_id (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  have hs : ∀ i : Fin 4, (![[0], [1], [2], [3]] : Fin 4 → List (Fin 4)) i = [i] :=
    by decide
  funext i
  simp only [regroup, hs, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty]


theorem dropB1 (hg : Acyclic G) (hr : Binding R t y) (ea : R 2 = ∅)
    (nb : t ∉ ancestors G (R 3)) (v : Fin n) (hv : v ∈ R 3)
    (d : DSep (under G {t}) {t} {v} (R 3 \ {v}) ∨ DSep (under G {t}) {y} {v} (R 3 \ {v})) :
    (D_1 1).HoldsSets G (isolateRole R 1 v) := by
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
  simp [D_1,h1, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h2,h3,h4,ea]
  rcases d with d|d
  · exact .inl ⟨(sepEmpty _ _ _).symm,(sepEmpty _ _ _).symm,d.symm⟩
  obtain ⟨ty,_,tb,_⟩ := apart hr
  exact .inr ⟨respTransfer hg ty (ne_of_mem_of_not_mem hv tb).symm (by simp)
    (by rw [← erase_eq,insert_erase hv]; exact nb) d,.inl (sepEmpty _ _ _).symm⟩

theorem dropA1 (hr : Binding R t y) (ns : t ∉ ancestors G (R 2 ∪ R 3))
    (v : Fin n) (hv : v ∈ R 2) : (D_1 0).HoldsSets G (isolateRole R 0 v) := by
  have h0 : isolateRole R 0 v 0 = {t} := (removed hr 0 v).treatment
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
  simp [D_1, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]
  exact .inl ⟨narrow ns (Subset.trans sdiff_subset subset_union_left),
    narrow ns subset_union_right,narrow ns (singleton_subset_iff.mpr (mem_union_left _ hv))⟩

theorem finishStep (hg : Acyclic G) (hr : Binding R t y) (ns : t ∉ ancestors G (R 2 ∪ R 3))
    (sh : Short (under G {t}) t y (R 3)) : Crit.Pruned C_1 D_1 G R := by
  have ac := acyclic_subgraph hg (underSub G {t})
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases ne : (R 2).Nonempty
    · obtain ⟨v,hv⟩ := ne
      apply Crit.Pruned.step R 0 v hv (dropA1 hr ns v hv)
      refine ih _ ((size_remove 0 v hv).trans_eq hm) (removed hr 0 v) ?_ ?_ rfl
      · apply narrow ns
        change Function.update R 2 (R 2 \ {v}) 2 ∪ Function.update R 2 (R 2 \ {v}) 3 ⊆ _
        rw [Function.update_self,Function.update_of_ne (by decide)]
        exact union_subset_union sdiff_subset Subset.rfl
      change Short _ _ _ (Function.update R 2 (R 2 \ {v}) 3)
      rwa [Function.update_of_ne (by decide)]
    have ea := not_nonempty_iff_eq_empty.mp ne
    by_cases e : (R 3).Nonempty
    · obtain ⟨ty,_,tb,_,yb,_⟩ := apart hr
      have nb := narrow ns (show R 3 ⊆ R 2 ∪ R 3 from subset_union_right)
      have nu : t ∉ ancestors (under G {t}) (R 3) := by
        intro h
        obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp h
        exact nb (anc_iff_reaches.mpr ⟨w,hw,reaches_sub (underSub _ _) p⟩)
      obtain ⟨v,hv,d⟩ := shortDrop ac ty tb yb sh nu e
      apply Crit.Pruned.step R 1 v hv (dropB1 hg hr ea nb v hv d)
      refine ih _ ((size_remove 1 v hv).trans_eq hm) (removed hr 1 v) ?_ ?_ rfl
      · apply narrow ns
        change Function.update R 3 (R 3 \ {v}) 2 ∪ Function.update R 3 (R 3 \ {v}) 3 ⊆ _
        rw [Function.update_self,Function.update_of_ne (by decide)]
        exact union_subset_union Subset.rfl sdiff_subset
      change Short _ _ _ (Function.update R 3 (R 3 \ {v}) 3)
      rw [Function.update_self]
      intro card M x
      have p := Small.delA ac M (by simp : v ∉ R 3 \ {v})
        (ne_of_mem_of_not_mem hv tb) (ne_of_mem_of_not_mem hv yb) d x
      rw [← erase_eq,insert_erase hv,erase_eq] at p
      exact p.symm.trans (sh card M x)
    apply Crit.Pruned.base
    simp [C_1,Crit.HoldsSets,ea,not_nonempty_iff_eq_empty.mp e]

end
end Aux

open Aux in
theorem necessary : Formula.SetNecessary F H := by
  intro n G hg R t y hr hv
  refine reduce_necessary hg ?_ hr hv
  intro Q hq vq red
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hq
  have valid : ValidS G t y (Q 2) (Q 3) := by
    intro m M x
    rw [← eval_score hq]
    exact vq _ M x
  unfold H
  apply GraphCond.Pruned.base
  by_cases ne : (Q 2).Nonempty
  · right
    have ht : t ∉ Q 2 ∪ Q 3 := by simp [ta,tb]
    have hy : y ∉ insert t (Q 2 ∪ Q 3) := by simp [Ne.symm ty,ya,yb]
    obtain ⟨live,flex⟩ := initial ab tb ta red
    have nb := noB hg ab ta tb hy valid live ne flex
    have ns := noS hg (valid 2) nb ab ht hy live
    have ws := W hg (valid 2) ns ab ht hy live ne
    unfold GraphCond.viaWhole
    refine ⟨by simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hq.treatment,hq.outcome] using ws,?_⟩
    rw [regroup_id]
    apply finishStep hg hq ns
    intro card M x
    rw [← collapse (acyclic_subgraph hg (underSub _ _)) M ya ta ab ws,← eval_score hq]
    exact vq _ (M.lift (underSub G {t})) x
  left
  have ea := not_nonempty_iff_eq_empty.mp ne
  rw [ea] at valid
  have no := noObsBias hg ty.symm (fun M x => (emptyScore M tb yb x).symm.trans (valid 2 M x))
  change C.HoldsSets G Q
  simp only [C,Crit.HoldsSets]
  left
  simpa [Mut.graphSets,roleUnion,hq.treatment,hq.outcome,ea] using
    And.intro no.symm (sepEmpty G {t} (Q 3)).symm

end Via02

namespace Via03
open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) P(y | a, t)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.prob 1 {0, 2}))))

/-- The criterion: ((({Y} ⊥ {A} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({A} ⊥ {T} | {B} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {T} | {A} in G[under T]) ∧ ({A} ⊥ {T} | {} in G[bar T]) ∧ ({A} ⊥ {B} | {} in G)) ∨ (({Y} ⊥ {T} | {A} in G[under T]) ∧ ({A} ⊥ {T} | {} in G[bar T]) ∧ ({B} ⊥ {T} | {} in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [2] [0] [3]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] [2]) (.and (.dsep ⟨[0], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.and (.dsep ⟨[], [0]⟩ [1] [0] [2]) (.and (.dsep ⟨[0], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [3] [0] []))))))

/-- When a variable `C` may be removed, from A: (({Y} ⊥ {C} | {T, A} in G) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A} in G))); from B: (({A} ⊥ {C} | {B} in G) ∨ ({T} ⊥ {C} | {B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [0, 2]) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2]))), (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3]))]

/-- A step to Σ_{a, b} P(a | b) P(b | t) P(y | a): ({Y} ⊥ {T} | {A} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({B} ⊥ {A} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(Y) in G[bar B]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ (B ∈ An(A) in G) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {A} | {} in G[under B]) ∧ ({A} ⊥ {Y} | {} in G[under A]))). -/
def C_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [3] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [3] [2] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[3], []⟩ 0 1)) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.anc ⟨[], []⟩ 3 2) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.and (.dsep ⟨[], [3]⟩ [3] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] []))))))))))

/-- Its removals: (({B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {A} in G)); (({A} ⊥ {C} | {B} in G) ∨ ({T} ⊥ {C} | {B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [2])), (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3]))]

/-- A step to Σ_{a} P(a | t) P(y | a): ({A} ⊥ {T} | {B} in G). -/
def W_1_1 : Crit 4 := (.dsep ⟨[], []⟩ [2] [0] [3])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C_1_1 : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- Its removals: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D_1_1 : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_1.sets
    (GraphCond.viaWhole W_1_1 ![[0], [1], [2]] (C_1_1.pruned D_1_1))) D_1

/-- A step to the effect: P(y | a, do(t)) averaged: ({T} ⊥ {Y} | {A} in G[under T]). -/
def W_2 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2])

/-- Its criterion: ¬(A ∈ An(A) in G). -/
def C_2 : Crit 4 := (.not (.anc ⟨[], []⟩ 2 2))

/-- Its removals: ((({C} ⊥ {B} | {A} in G) ∧ (¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A} in G[bar T])); (({A} ⊥ {C} | {B} in G) ∨ ({T} ⊥ {C} | {B} in G)). -/
def D_2 : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [4] [3] [2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2])), (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] H_1)
    (GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2)))) D
open SetTools
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
section Sets

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

private theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

private theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)

private noncomputable def score (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x,
    cond P A B z * (cond P B {t} z * cond P {y} (insert t A) z)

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


private def dropB (G : Graph (Fin n)) (t _y v : Fin n) (A B : Finset (Fin n)) :=
  DSep G A {v} B ∨ DSep G {t} {v} B

private theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G {y} {v} (insert t A) ∨ DSep G B {v} A ∧ DSep G {t} {v} A)
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) B x = score M.joint t y A B x := by
  unfold score
  rw [insert_union, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  have h := eliminatePair M (A := A) (D := B) (Y := {y}) (E := insert t A)
    (c := v) (by simp [ha,hb]) (by simp [ha,ht,hy])
  simp only [condEq M.joint (show v ∉ B ∪ {t} by simp [ht,hb]) z,
    insert_comm t v,mul_left_comm (cond M.joint _ B _) (cond M.joint B {t} z),← mul_sum]
  refine congrArg (cond M.joint B {t} z * ·) (h ?_ z)
  rcases hd with hd|⟨hb',ht'⟩
  · left; intro w; rw [← singleton_union,markov hG M hd]
  · right; intro w; rw [union_comm,markov hG M hb'.symm,← singleton_union,markov hG M ht'.symm]

private theorem delB (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : dropB G t y v A B) (x : ∀ i, Fin (card i)) :
    score M.joint t y A (insert v B) x = score M.joint t y A B x := by
  unfold score
  rw [union_insert, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  have h := eliminatePair M (A := B) (D := {t}) (Y := A) (E := B)
    (c := v) (by simp [ht,hb]) (by simp [ha,hb])
  simp only [condEq M.joint (show v ∉ {y} ∪ insert t A by simp [ht,hy,ha]) z,
    ← mul_assoc]
  simp only [mul_comm (cond M.joint A _ _),← sum_mul]
  refine congrArg (· * cond M.joint {y} (insert t A) z) (h ?_ z)
  rcases hd with hd|hd
  · left; intro w; rw [← singleton_union,markov hG M hd]
  · right; intro w; rw [union_comm,markov hG M hd.symm]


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
    DSep G {y} {v} (insert t (R 2 \ {v})) ∨ DSep G (R 3) {v} (R 2 \ {v}) ∧ DSep G {t} {v} (R 2 \ {v}) := by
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
    dropB G t y v (R 2) (R 3 \ {v}) := by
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
  simp [D,dropB, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h2,h3,h4]

-- Every alternative for either role gives equality for every
-- model, even when the set left after deleting the variable is empty.
private theorem removal_preserves (hG : Acyclic G) (hr : Binding R t y)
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

private def Reduced (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  (∀ v ∈ A, ¬ DSep G {y} {v} (insert t (A \ {v})) ∧ ¬ (DSep G B {v} (A \ {v}) ∧ DSep G {t} {v} (A \ {v}))) ∧
  (∀ v ∈ B, ¬ dropB G t y v A (B \ {v}))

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

private theorem reduce_necessary (hG : Acyclic G)
    (base : ∀ R : Fin 4 → Finset (Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y →
      Reduced G t y (R 2) (R 3) → H n G R)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    H n G R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply GraphCond.Pruned.step R i v hin hd
      refine ih _ ((size_remove i v hin).trans_eq hm) (removed hr i v) ?_ rfl
      intro card M x
      rw [← removal_preserves hG hr i v hin hd, hv card M x]
    · refine base R hr hv ⟨?_,?_⟩
      · intro v h
        exact not_or.mp (fun hh => rem ⟨0,v,h,(dropA_iff G hr v).mpr hh⟩)
      · intro v h
        exact fun hh => rem ⟨1,v,h,(dropB_iff G hr v).mpr hh⟩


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

end Sets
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

private theorem reach_under_of_no_through {n : ℕ} {G : Graph (Fin n)}
    (S : Finset (Fin n)) {s v : Fin n} (p : Reach G s v)
    (hS : ∀ u ∈ S, ¬ (Reach G s u ∧ Reach G u v)) :
    Reach (under G S) s v := by
  rcases reach_under_or_through S p with ph | ⟨u, hu, hs, hv⟩
  · exact ph
  · exact (hS u hu ⟨hs, hv⟩).elim

private theorem reach_mono {n : ℕ} {G H : Graph (Fin n)} (h : G.Sub H)
    {s v : Fin n} (p : Reach G s v) : Reach H s v :=
  Relation.ReflTransGen.mono (fun _ j hj => h j hj) s v p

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
    (ha : t ∉ A) (tb : t ∉ B) (hab : Disjoint A B) (z : ∀ i, Fin (card i)) :
    ∑ w ∈ off (A ∪ B) z, cond P A B w * cond P B {t} w = 1 := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have he (w : ∀ i, Fin (card i)) : cond P ∅ B w = 1 := by
      simp only [cond, empty_union]
      exact div_self (marg_pos (fun v => (hp v).le) _ (hp w)).ne'
    simp only [he, one_mul, empty_union]
    clear he hab
    induction B using Finset.induction_on with
    | empty => simp [off_empty, cond, (marg_pos (fun v => (hp v).le) {t} (hp z)).ne']
    | @insert v B hv ih =>
      have hvt : v ≠ t := by rintro rfl; exact tb (mem_insert_self _ _)
      rw [sum_off_insert hv]
      simp only [sum_cond_added P B {t} hv (by simp [hvt])]
      exact ih (fun h => tb (mem_insert_of_mem h))
  | @insert v A hv ih =>
    rw [disjoint_insert_left] at hab
    have hvt : v ≠ t := by rintro rfl; exact ha (mem_insert_self _ _)
    rw [insert_union, sum_off_insert (by simp [hv,hab.1])]
    simp only [const_cond P hab.1 (show v ∉ ({t} : Finset _) by simp [hvt]), ← sum_mul,
      sum_cond_added P A B hv hab.1]
    exact ih (fun h => ha (mem_insert_of_mem h)) hab.2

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

variable {a : Fin n} {H : Finset (Fin n)}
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


private theorem projected_adjust (M : Model G (fun _ => Fin m))
    (x : Scene n m) (ha : t ∉ A) (tb : t ∉ B) (hab : Disjoint A B) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ off (A ∪ B) x, cond (wide M).joint A B z *
      (cond (wide M).joint B {t} z * f (core ∘ z))) =
    ∑ z ∈ off (A ∪ B) (core ∘ x), cond M.joint A B z *
      (cond M.joint B {t} z * f z) := by
  let r (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n
  let c := (r (A ∪ B) / r B) * (r (B ∪ {t}) / r {t}) *
    (tagSet (A ∪ B)ᶜ).card
  have wc (z : Scene n m) (U V : Finset (Fin n)) :
      cond (wide M).joint U V z = r (U ∪ V) / r V * cond M.joint U V (core ∘ z) := by
    have e (S : Finset (Fin n)) : marg (wide M).joint S z = r S * marg M.joint S (core ∘ z) := by
      simpa only [mul_one] using wide_marg M S z (fun _ => 1)
    rw [cond,cond,e,e,div_mul_div_comm]
  have expand (g : (Fin n → Fin m) → ℝ) :
      (∑ z ∈ off (A ∪ B) x, cond (wide M).joint A B z *
        (cond (wide M).joint B {t} z * g (core ∘ z))) =
      c * ∑ z ∈ off (A ∪ B) (core ∘ x), cond M.joint A B z *
        (cond M.joint B {t} z * g z) := by
    unfold c
    rw [mul_assoc _ ((tagSet (A ∪ B)ᶜ).card : ℝ),← expand_off, mul_sum]
    apply sum_congr rfl
    intro z _
    rw [wc,wc]
    ring
  have one := expand (fun _ => 1)
  simp only [mul_one,weight_sum _ (joint_pos _) ha tb hab] at one
  rw [expand,← one,one_mul]

private theorem wvalid (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ) (x : ∀ i, Fin (card i)) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (R 3) z *
      (cond M.joint (R 3) {t} z *
      (marg (fun w => g (w y) * M.joint w) (insert t (R 2)) z / marg M.joint (insert t (R 2)) z))) =
      ∑ w, g (w y) * M.doJoint {t} x w := by
  classical
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have yu : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  have eq (v : Fin (card y)) :
      (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (R 3) z *
        (cond M.joint (R 3) {t} z *
          (marg M.joint (insert y (insert t (R 2))) (Function.update z y v) /
            marg M.joint (insert t (R 2)) z))) =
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
      rw [cm (R 2) _ (by simp [ya,yb]),cm (R 3) _ (by simp [yb,Ne.symm ty])]
      simp only [cond]
      rw [← insert_eq, marg_congr M.joint (insert t (R 2)) (z' := z)
        (z := Function.update z y v) (fun i hi => Function.update_of_ne
          (ne_of_mem_of_not_mem hi (by simp [ya,Ne.symm ty])) _ _)]
  have e := congrArg (fun f : Fin (card y) → ℝ => ∑ v, g v * f v) (funext eq)
  rw [test_marginal _ _ _ (notMem_empty _) _,marg_empty] at e
  rw [← e]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := off _ _)]
  apply sum_congr rfl
  intro z _
  rw [← test_marginal M.joint y g (by simp [ya,Ne.symm ty]) z, sum_div, mul_sum, mul_sum]
  apply sum_congr rfl
  intro v _
  ring

private theorem transfer3 (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ)
    (x : ∀ i, Fin (card i)) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (D : Finset (Fin n)) (ht : t ∈ H) (hd : D = {t})
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2)) z = 0)
    (target : ∀ S : Finset (Fin n), Disjoint S D → S ≠ H →
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (R 3) z *
      (cond M.joint (R 3) {t} z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (insert t (R 2)) z /
        marg M.joint (insert t (R 2)) z))) =
      0 := by
  classical
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (insert t (R 2)) z
  let goal := (0:ℝ)
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) (insert t (R 2)) z = (1-s)^H.card * q z := by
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
    rw [show goal = 0 from rfl,mul_zero]
    apply sum_eq_zero
    intro J hJ
    have ne : J ≠ H := by
      rintro rfl
      exact (mem_sdiff.mp (mem_powerset.mp hJ ht)).2 (by simp [hd])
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
  let d := b
  let numer (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) (a ∪ d) z * (marg (P s) (b ∪ {t}) z * q z)
  let denom (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) d z * (marg (P s) {t} z * marg (P s) (insert t a) z)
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
        (cond (P s) b {t} z * (q z / marg (P s) (insert t a) z)) := by
    simp only [numer,denom,cond,div_mul_div_comm]
  have h : ∑ z ∈ off (a ∪ b) x, numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) ⟨0,deg_const _ _⟩))
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) (pol _ _)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le
      have eq := wvalid hr hv N g x
      subst D; rw [he,e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [← eq,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [frac,signed]
      change _ = cond (P s) a d z * (cond (P s) b {t} z * (_ / marg (P s) (insert t a) z))
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (mul_pos (positive_margin _ _ _) (positive_margin _ _ _))
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [frac,ep] at h
  exact h

structure Group3 (G : Graph (Fin n)) (A : Finset (Fin n)) (t y : Fin n) where
  H : Finset (Fin n)
  E : Finset (Fin n × Fin n)
  start : y ∈ H
  edge : ∀ e ∈ E, e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  exit : ∀ i ∈ H, i ∉ A → i ≠ y → ∃ j, (i,j) ∈ E
  connected : ∀ S ⊆ H, y ∈ S → (∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S) → S = H

private noncomputable def flag3 (N : Group3 G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (i : Fin n) (w : Scene n m) : ℝ :=
  if i ∈ N.H then K i (core ∘ w) *
    ((if i = y then tint (w y) y else 1) * signs N.E (tint ∘ w) i) else 0

private theorem flag3_prod (N : Group3 G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (S : Finset (Fin n)) (hs : S ⊆ N.H)
    (w : Scene n m) :
    (∏ i ∈ S, flag3 N K i w) = (∏ i ∈ S, K i (core ∘ w)) *
    ((if y ∈ S then tint (w y) y else 1) * ∏ i ∈ S, signs N.E (tint ∘ w) i) := by
  unfold flag3
  rw [prod_congr rfl (fun i hi => ite_eq_left (hs hi))]
  simp only [prod_mul_distrib,prod_ite_eq']

private theorem flag3_all (N : Group3 G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (w : Scene n m) :
    tint (w y) y * (∏ i ∈ N.H, flag3 N K i w) = ∏ i ∈ N.H, K i (core ∘ w) := by
  have sq (a b : Fin n) : tint (w a) b * tint (w a) b = 1 := by
    unfold tint; split <;> norm_num
  rw [flag3_prod N K _ Subset.rfl,ite_eq_left N.start, signs_prod]
  have eq : (∏ e ∈ N.E,
    ((if e.1 ∈ N.H then tint (w e.1) e.2 else 1) *
    (if e.2 ∈ N.H then tint (w e.1) e.2 else 1))) = 1 := by
    apply prod_eq_one
    intro e he
    rw [ite_eq_left (N.edge e he).1,ite_eq_left (N.edge e he).2.1,sq]
  simp only [Function.comp_apply,eq,mul_one]
  rw [mul_left_comm, sq, mul_one]

private theorem no_loop8 (hG : Acyclic G) (N : Group3 G A t y) (i : Fin n) :
    (i,i) ∉ N.E := by
  obtain ⟨r,hr⟩ := hG
  exact fun h => lt_irrefl _ (hr i i (N.edge _ h).2.2.2)

private theorem flag3_zero (hG : Acyclic G) (hy : y ∉ A)
    (N : Group3 G A t y) (K : Fin n → (Fin n → Fin m) → ℝ)
    (S : Finset (Fin n)) (ne : S ≠ N.H)
    (D : Finset (Scene n m)) (P : Scene n m → ℝ)
    (hD : ∀ i ∉ A, i ∈ N.H → ∀ j w, w ∈ D → reverseBit w i j ∈ D)
    (hP : ∀ i ∉ A, i ∈ N.H → ∀ j w, P (reverseBit w i j) = P w) :
    ∑ w ∈ D, tint (w y) y * P w * ∏ i ∈ S, flag3 N K i w = 0 := by
  classical
  by_cases sub : S ⊆ N.H
  case neg =>
    obtain ⟨i,hi,ni⟩ := not_subset.mp sub
    exact sum_eq_zero fun w _ => by rw [prod_eq_zero hi (by simp [flag3,ni]),mul_zero]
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
    have yy : (y,y) ≠ (i,j) := fun h => no_loop8 hG N y (h.symm ▸ e)
    rw [flag3_prod _ _ _ sub,flag3_prod N K S sub w, hP i ia it, r.2.1, r.2.2.2 _ _ yy,
      sign_cut (bit' := tint ∘ reverseBit w i j) (bit := tint ∘ w) S e cut r.2.2.1 r.2.2.2]
    ring
  · have yt := nt y N.start
    apply vanish D _ (fun w => reverseBit w y y) (fun w => (reverse_prop w y y).1) (hD y hy yt y)
    intro w
    have r := reverse_prop w y y
    rw [flag3_prod _ _ _ sub,flag3_prod N K S sub w, hP y hy yt, r.2.1, r.2.2.1,ite_eq_right ys]
    have eq (i : Fin n) : signs N.E (tint ∘ reverseBit w y y) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      have h : (e.1,e.2) ≠ (y,y) := fun h => no_loop8 hG N y (h ▸ he)
      simp only [Function.comp_apply,r.2.2.2 _ _ h]
    simp only [eq,ys,ite_false]
    ring

private theorem flag3_local (N : Group3 G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (i : Fin n) (w w' : Scene n m) (h : ∀ j ∈ insert i (G i), w j = w' j) :
    flag3 N K i w = flag3 N K i w' := by
  have s : signs N.E (tint ∘ w) i = signs N.E (tint ∘ w') i := by
    apply prod_congr rfl
    intro e he
    by_cases ei : i = e.1
    · rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert.mpr (Or.inl ei.symm))]
    by_cases ej : i = e.2
    · subst i
      rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert_of_mem (N.edge _ he).2.2.2)]
    simp [ei,ej]
  unfold flag3
  rw [s,loc i (core ∘ w) (core ∘ w') (fun j hj => congrArg core (h j hj))]
  by_cases e : i = y
  · subst i; rw [h y (mem_insert_self _ _)]
  simp [e]

private theorem flag3_bound (N : Group3 G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
    (bound : ∀ i w, |K i w| ≤ 1) (i : Fin n) (w : Scene n m) :
    -1 ≤ flag3 N K i w := by
  have abs (a b : Fin n) : |tint (w a) b| = 1 := by
    unfold tint; split <;> norm_num
  apply (abs_le.mp (show |flag3 N K i w| ≤ 1 from ?_)).1
  unfold flag3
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

private theorem flag3_norm (hG : Acyclic G) (N : Group3 G A t y)
    (M : Model G (fun _ => Fin m)) (K : Fin n → (Fin n → Fin m) → ℝ)
    (norm : ∀ i ∈ N.H, i ∈ A → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0)
    (i : Fin n) (w : Scene n m) :
    ∑ v, (wide M).cpt i w v * flag3 N K i (Function.update w i v) = 0 := by
  classical
  by_cases hi : i ∈ N.H
  case neg => simp [flag3,hi]
  by_cases ha : i ∈ A ∧ i ≠ y
  · have sig (v) : signs N.E (tint ∘ Function.update w i v) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      have ni : e.1 ≠ i := ne_of_mem_of_not_mem ha.1 (N.edge e he).2.2.1 |>.symm
      simp only [Function.comp_apply,Function.update_of_ne ni]
    simp only [flag3,ite_eq_left hi,ite_eq_right ha.2,sig,wide,one_mul,core_update]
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
  change _ = -(_ * flag3 N K i z)
  simp only [flag3,ite_eq_left hi,h.2.1]
  rcases hj with ⟨rfl,rfl⟩|⟨e,iy⟩
  · have sig : signs N.E (tint ∘ reverseBit z j j) j = signs N.E (tint ∘ z) j := by
      apply prod_congr rfl
      intro a he
      have ne : (a.1,a.2) ≠ (j,j) := fun h => no_loop8 hG N j (h ▸ he)
      simp only [Function.comp_apply,h.2.2.2 _ _ ne]
    rw [sig]; simp [h.2.2.1]
  · have ji : j ≠ i := fun e' => no_loop8 hG N i (e' ▸ e)
    have sig := sign_cut (bit' := tint ∘ reverseBit z i j) (bit := tint ∘ z) {i} e
      (by simp [ji]) h.2.2.1 h.2.2.2
    rw [prod_singleton,prod_singleton] at sig
    simp [iy,sig]

theorem network3 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Group3 G (insert t (R 2)) t y) (ht : t ∈ N.H)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ insert t (R 2) → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (R 3) z *
      (cond M.joint (R 3) {t} z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (insert t (R 2)) z /
        marg M.joint (insert t (R 2)) z))) =
      0 := by
  classical
  obtain ⟨_,ta,_,ya,_,ab⟩ := apart hr
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := flag3 N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply flag3_local N loc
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
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2)) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG (by simp [ya,Ne.symm (apart hr).1]) N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)
  let D : Finset (Fin n) := {t}
  have target (S : Finset (Fin n)) (_ : Disjoint S D) (ne : S ≠ N.H) :
      ∑ w, g (w y) * (wide M).doJoint D z w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG (by simp [ya,Ne.symm (apart hr).1]) N K S ne _ _ (fun _ _ _ _ _ _ => mem_univ _)
    intro i hi it j w
    have h : (∀ a ∈ D, reverseBit w i j a = z a) ↔ ∀ a ∈ D, w a = z a :=
      forall₂_congr fun a ha => by
        rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ D from fun e => hi (mem_insert.mpr (.inl (mem_singleton.mp e)))))]
    simp only [Model.doJoint,h,inv]
    split <;> rfl
  have e := transfer3 hr hv (wide M) g z N.H L ll (flag3_norm hG N M K norm)
    (fun i w v => flag3_bound N bound i _) D ht rfl zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,flag3_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) (insert t (R 2)) u / marg (wide M).joint (insert t (R 2)) u =
        marg (fun w => M.joint w * k w) (insert t (R 2)) (core ∘ u) / marg M.joint (insert t (R 2)) (core ∘ u) := by
    have h := wide_marg M (insert t (R 2)) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio] at e
  rw [projected_adjust M z ta (apart hr).2.2.1 ab (fun v => marg (fun w => M.joint w * k w) (insert t (R 2)) v /
    marg M.joint (insert t (R 2)) v),zx] at e
  exact e

private noncomputable def adjusted (M : Model G (fun _ => Fin m))
    (A B : Finset (Fin n)) (t : Fin n) (x : Vec n m) :=
  ∑ z ∈ off B x, cond M.joint A B z * cond M.joint B {t} z

private noncomputable def left3 (H A B : Finset (Fin n)) (t : Fin n) (P : Test G) :=
  ∑ z ∈ off (A ∪ B) P.x, cond P.M.joint A B z * (cond P.M.joint B {t} z *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) (insert t A) z / marg P.M.joint (insert t A) z))

private theorem pair3 (P Q : Test G) (H : Finset (Fin n)) :
    left3 H A B t (pairTest P Q) = left3 H A B t P * left3 H A B t Q := by
  let f (U : Test G) (z : Vec n U.k) :=
    cond U.M.joint A B z * (cond U.M.joint B {t} z *
      (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) (insert t A) z / marg U.M.joint (insert t A) z))
  have e (U : Test G) : left3 H A B t U = marg (f U) (A ∪ B)ᶜ U.x := by
    unfold left3 marg off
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
      marg (fun z => (pairTest P Q).M.joint z * ∏ i ∈ H, (pairTest P Q).K i z) (insert t A) w =
      marg (fun z => P.M.joint z * ∏ i ∈ H, P.K i z) (insert t A) (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) (insert t A) (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g (insert t A) w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib]
    ring
  have eq : f (pairTest P Q) = fun z => f P (fstV z) * f Q (sndV z) := by
    funext z
    simp only [f,cond,mv,mk,← div_mul_div_comm]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

private def Silent (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → left3 H A B t P = 0


theorem hasSilent (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Group3 G (insert t (R 2)) t y) (ht : t ∈ N.H) :
    ∃ a ∈ N.H ∩ R 2, Silent G N.H (R 2) (R 3) t a := by
  by_contra! hn
  let P : Test G := ⟨2,Binary.fair G,fun _ => 0,
    fun i w => if i = t then -bitSign (w t) else 1, by
      intro i z w h
      by_cases e : i = t
      · subst i; simp [h _ (mem_insert_self _ _)]
      simp [e],by intro i z; unfold bitSign; split_ifs <;> norm_num⟩
  have pc : Center P t := by
    intro z
    simp only [P,Binary.fair,ite_true,Function.update_self]
    norm_num [Fin.sum_univ_two,bitSign]
  let L := left3 (G := G) N.H (R 2) (R 3) t
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ R 2) :
      ∃ Q : Test G, L Q ≠ 0 ∧ (∀ a ∈ S, Center Q a) ∧ Center Q t := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨P,?_,by simp,pc⟩
      have eq : L P = 1 := by
        have h (z : Fin n → Fin 2) (hz : z ∈ off (R 2 ∪ R 3) P.x) :
            marg (fun w => P.M.joint w * ∏ i ∈ N.H, P.K i w) (insert t (R 2)) z =
              marg P.M.joint (insert t (R 2)) z := by
          apply sum_congr rfl
          intro w hw
          simp only [off, mem_filter] at hw hz
          have wt : w t = 0 := (hw.2 t (mem_insert_self _ _)).trans
            (hz.2 t (by simp [(apart hr).2.1,(apart hr).2.2.1]))
          simp [P,wt,bitSign]
        apply Eq.trans _ (weight_sum _ (joint_pos P.M) (apart hr).2.1 (apart hr).2.2.1 (apart hr).2.2.2.2.2 P.x)
        refine sum_congr rfl fun z hz => ?_
        rw [h _ hz,div_self (positive_margin _ _ _).ne',mul_one]
      exact eq ▸ one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ,ct⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_,pair_center U Q _ (.inr ct)⟩
      · unfold L; rw [pair3]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq,qt⟩ := work _ Subset.rfl
  apply nq
  apply network3 hG hr hv N ht Q.M Q.x Q.K Q.loc Q.bd
  intro i hi ha
  rcases mem_insert.mp ha with rfl|ha
  · exact qt
  · exact cq i (mem_inter.mpr ⟨hi,ha⟩)
private theorem silent_leaf (hG : Acyclic G) (ht : t ∉ A) (tb : t ∉ B) (hab : Disjoint A B)
    (ah : a ∈ H) (mu : Silent G H A B t a) :
    ∀ i ∈ H, a ∉ G i := by
  classical
  intro i hi e
  obtain ⟨r,h⟩ := hG
  have ne : i ≠ a := (ne_of_apply_ne r (ne_of_lt (h i a e))).symm
  let M : Model G (fun _ => Fin 2) := {
    cpt := fun _ _ _ => 1/2
    local_ := by intros; rfl
    pos := by intros; norm_num
    norm := by intros; norm_num
  }
  let K (j : Fin n) (w : Vec n 2) : ℝ :=
    if j ∈ ({a,i} : Finset (Fin n)) then if w a = 0 then 1 else -1 else 1
  have loc (j z w) (hj : ∀ k ∈ insert j (G j), z k = w k) : K j z = K j w := by
    by_cases hh : j ∈ ({a,i} : Finset (Fin n))
    · have ha : a ∈ insert j (G j) := by
        simp only [mem_insert,mem_singleton] at hh
        rcases hh with rfl|rfl
        · simp
        exact mem_insert_of_mem e
      simp only [K,hj _ ha]
    simp only [K,ite_eq_right hh]
  let P : Test G := ⟨2,M,fun _ => 0,K,loc,by intros; unfold K; split_ifs <;> norm_num⟩
  have cen : Center P a := by
    intro z
    change (∑ v : Fin 2, (1/2 : ℝ) * K a (Function.update z a v)) = 0
    norm_num [Fin.sum_univ_two,K]
  have val (w) : ∏ j ∈ H, K j w = 1 := by
    rw [← mul_prod_erase H _ ah, ← mul_prod_erase (H.erase a) _ (mem_erase.mpr ⟨ne,hi⟩)]
    have p : ∏ j ∈ (H.erase a).erase i, K j w = 1 := by
      apply prod_eq_one
      intro j hj
      simp only [mem_erase] at hj
      simp [K,hj.1,hj.2.1]
    rw [p]; simp [K]; split <;> norm_num
  have div (z : Vec n 2) : marg M.joint (insert t A) z / marg M.joint (insert t A) z = 1 :=
    div_self (positive_margin M (insert t A) z).ne'
  have h0 := mu P cen
  simp only [left3,P,val,mul_one,div,weight_sum _ (joint_pos M) ht tb hab] at h0
  exact one_ne_zero h0

private noncomputable def ratio3 (M : Model G (fun _ => Fin m))
    (A B : Finset (Fin n)) (t a : Fin n) (x : Vec n m) :=
  adjusted M A B t x * (marg (M.doJoint {a} x) (insert t A) x / marg M.joint (insert t A) x)

private theorem evalRatio3 (ha : a ∈ A) (ab : Disjoint A B) (_at : t ∉ A) (tb : t ∉ B)
    (M : Model G (fun _ => Fin m)) (x u : Vec n m) (hu : ∀ i ∉ A, u i = x i) :
    (∑ z ∈ off (A ∪ B) x, cond M.joint A B z * (cond M.joint B {t} z *
      (marg (fun w => if ∀ j ∈ A, w j = u j then M.joint w / M.cpt a w (w a) else 0)
        (insert t A) z / marg M.joint (insert t A) z))) = ratio3 M A B t a u := by
  classical
  let g (w : Vec n m) := if ∀ j ∈ A, w j = u j then M.joint w / M.cpt a w (w a) else 0
  have eq : marg g (insert t A) u = marg (M.doJoint {a} u) (insert t A) u := by
    simp only [marg_eq_agree]
    apply sum_congr rfl
    intro w hw
    have ww := mem_agree.mp hw
    have hwa : ∀ i ∈ ({a} : Finset (Fin n)), w i = u i := by simpa using ww _ (mem_insert_of_mem ha)
    rw [Model.doJoint,ite_eq_left hwa, show g w = M.joint w / M.cpt a w (w a) from ite_eq_left (fun j h => ww j (mem_insert_of_mem h))]
    rw [Model.joint, ← prod_sdiff (subset_univ ({a} : Finset (Fin n))), prod_singleton,
      mul_div_cancel_right₀ _ (M.pos _ _ _).ne']
  unfold ratio3 adjusted
  rw [sum_mul]
  symm
  have sub : off B u ⊆ off (A ∪ B) x := by
    intro z hz
    simp only [off,mem_filter,mem_univ,true_and,mem_union,not_or] at hz ⊢
    exact fun i hi => (hz i hi.2).trans (hu i hi.1)
  refine Eq.trans ?_ (sum_subset sub ?_)
  · apply sum_congr rfl
    intro z hz
    simp only [off,mem_filter,mem_univ,true_and] at hz
    have ze : ∀ i ∈ insert t A, z i = u i := fun i hi => hz i (disjoint_left.mp (disjoint_insert_left.mpr ⟨tb,ab⟩) hi)
    rw [mul_assoc, marg_congr M.joint (insert t A) ze, marg_congr g (insert t A) ze,eq]
  · intro z hz nz
    simp only [off,mem_filter,mem_univ,true_and,mem_union,not_or] at hz nz
    have e : marg g (insert t A) z = 0 := by
      rw [marg_eq_agree]
      apply sum_eq_zero
      intro w hw
      apply ite_eq_right
      intro h
      apply nz
      intro i hi
      by_cases hia : i ∈ A
      · exact (mem_agree.mp hw i (mem_insert_of_mem hia)).symm.trans (h i hia)
      exact (hz i ⟨hia,hi⟩).trans (hu i hia).symm
    change _ * (_ * (marg g (insert t A) z / _)) = _
    rw [e,zero_div,mul_zero,mul_zero]


-- The remaining constraint contains neither Y nor the outcome component.
private def Stable3 (G : Graph (Fin n)) (A B : Finset (Fin n)) (t a : Fin n) : Prop :=
  ∀ (m : ℕ) (M : Model G (fun _ => Fin m)) (x u : Vec n m),
    (∀ i, i ≠ a → u i = x i) → ratio3 M A B t a x = ratio3 M A B t a u

private theorem silent_stable (hG : Acyclic G) (ht : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (cover : ∀ i ∈ A, ∃ c ∈ H, i ∈ insert c (G c))
    (ah : a ∈ H) (ha : a ∈ A) (mu : Silent G H A B t a) : Stable3 G A B t a := by
  classical
  intro m M x u hx
  let δ (z w : Vec n m) : ℝ := if w a = z a then 1 else 0
  let r (w : Vec n m) := (δ x w - δ u w) / M.cpt a w (w a)
  let C := 1 + ∑ w, |r w|
  have cp : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => abs_nonneg _)
  let L (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → w j = x j then 1 else 0
  let K (i : Fin n) (w : Vec n m) := L i w * (if i = a then r w / C else 1)
  have loc (i z w) (h : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have e : L i z = L i w := by
      have hh : (∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → z j = x j) ↔
          (∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → w j = x j) := by
        exact ⟨fun g j hj n e => (h j e).symm.trans (g _ hj n e),
          fun g j hj n e => (h j e).trans (g _ hj n e)⟩
      simp only [L,hh]
    by_cases ei : i = a
    · subst i
      simp only [K,e,r,δ,h a (mem_insert_self _ _),M.local_ a z w
        (fun j hj => h j (mem_insert_of_mem hj))]
    simp only [K,e,ite_eq_right ei]
  have bd (i w) : |K i w| ≤ 1 := by
    have h : |r w / C| ≤ 1 := by
      rw [abs_div,abs_of_pos cp,div_le_one cp]
      exact le_add_of_nonneg_of_le zero_le_one
        (single_le_sum (f := fun z => |r z|) (fun _ _ => abs_nonneg _) (mem_univ w))
    unfold K L
    split_ifs <;> simp [h]
  let P : Test G := ⟨m,M,x,K,loc,bd⟩
  have cen : Center P a := by
    intro z
    change (∑ v, M.cpt a z v * K a (Function.update z a v)) = 0
    have eq (v) : M.cpt a z v * K a (Function.update z a v) =
        (L a z / C) * ((if v = x a then 1 else 0) - (if v = u a then 1 else 0)) := by
      have el : L a (Function.update z a v) = L a z := by
        unfold L
        congr 1
        apply propext
        apply forall_congr'; intro j
        apply forall_congr'; intro _
        apply forall_congr'; intro ne
        rw [Function.update_of_ne ne]
      have em : M.cpt a (Function.update z a v) = M.cpt a z := by
        apply M.local_
        obtain ⟨rank,hh⟩ := hG
        exact fun j hj => Function.update_of_ne (ne_of_apply_ne rank (ne_of_lt (hh _ _ hj))) _ _
      simp only [K,el,r,δ,ite_true,Function.update_self,em]
      rw [mul_left_comm,← mul_div_assoc,mul_div_cancel₀ _ (M.pos _ _ _).ne']
      ring
    simp only [eq,← mul_sum,sum_sub_distrib]
    simp
  let f (z w : Vec n m) := if ∀ j ∈ A, w j = z j then M.joint w / M.cpt a w (w a) else 0
  have eq (w) : C * (M.joint w * ∏ i ∈ H, K i w) = f x w - f u w := by
    have e : (∏ i ∈ H, K i w) = (∏ i ∈ H, L i w) * (r w / C) := by
      simp only [K,prod_mul_distrib,prod_ite_eq',ite_eq_left ah]
    rw [e]
    by_cases h : ∀ j ∈ A, j ≠ a → w j = x j
    · have px : (∏ i ∈ H, L i w) = 1 :=
        prod_eq_one fun i _ => ite_eq_left fun j hj ne _ => h j hj ne
      have p (z : Vec n m) (hz : ∀ i, i ≠ a → z i = x i) :
          (∀ j ∈ A, w j = z j) ↔ w a = z a := by
        refine ⟨fun hh => hh _ ha,fun he j hj => ?_⟩
        by_cases ne : j = a
        · exact ne.symm ▸ he
        exact (h j hj ne).trans (hz j ne).symm
      rw [px,one_mul,mul_left_comm,mul_div_cancel₀ _ cp.ne']
      simp only [f,p x (fun _ _ => rfl),p u hx,r,δ]
      split_ifs <;> ring
    obtain ⟨j,hj⟩ := not_forall.mp h
    obtain ⟨hj,hj'⟩ := not_imp.mp hj
    obtain ⟨ne,no⟩ := not_imp.mp hj'
    obtain ⟨c,hc,e⟩ := cover j hj
    have l : L c w = 0 := ite_eq_right fun h => no (h j hj ne e)
    have fx : f x w = 0 := ite_eq_right fun h => no (h j hj)
    have fu : f u w = 0 := ite_eq_right fun h => no ((h j hj).trans (hx j ne))
    rw [prod_eq_zero hc l,fx,fu]; ring
  have mm (z) : C * marg (fun w => M.joint w * ∏ i ∈ H, K i w) (insert t A) z =
      marg (f x) (insert t A) z - marg (f u) (insert t A) z := by
    simp only [marg,mul_sum,eq,sum_sub_distrib]
  apply sub_eq_zero.mp
  rw [← evalRatio3 ha ab ht tb M x x (fun _ _ => rfl),
    ← evalRatio3 ha ab ht tb M x u (fun i hi => hx i (fun e => hi (e.symm ▸ ha))),
    ← sum_sub_distrib]
  refine Eq.trans ?_ ((congrArg (C * ·) (mu P cen)).trans (mul_zero _))
  unfold left3
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  dsimp only [P]
  rw [mul_left_comm C, mul_left_comm C, ← mul_div_assoc C, mm]
  unfold f
  ring


private theorem anti3 (s : Stable3 G A B t a) {J : Graph (Fin n)} (h : J.Sub G) :
    Stable3 J A B t a :=
  fun m M => s m (M.lift h)
private theorem fullTransfer (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ)
    (x : ∀ i, Fin (card i)) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (D : Finset (Fin n)) (ht : Disjoint H D)
    (hd : ∀ N : Model G (fun i => Fin (card i)),
      (∑ w, g (w y) * N.doJoint {t} x w) = ∑ w, g (w y) * N.doJoint D x w)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2)) z = 0)
    (target : ∀ S : Finset (Fin n), Disjoint S D → S ≠ H →
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (R 3) z *
      (cond M.joint (R 3) {t} z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (insert t (R 2)) z /
        marg M.joint (insert t (R 2)) z))) =
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, L i w (w i) := by
  classical
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (insert t (R 2)) z
  let goal := ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, f w i
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) (insert t (R 2)) z = (1-s)^H.card * q z := by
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
    have sub : H ⊆ U := fun i hi => mem_sdiff.mpr ⟨mem_univ _,
      disjoint_left.mp ht hi⟩
    rw [sum_eq_single_of_mem H (mem_powerset.mpr sub)]
    · simp only [goal,mul_sum]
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
  let d := b
  let numer (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) (a ∪ d) z * (marg (P s) (b ∪ {t}) z * q z)
  let denom (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) d z * (marg (P s) {t} z * marg (P s) (insert t a) z)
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
        (cond (P s) b {t} z * (q z / marg (P s) (insert t a) z)) := by
    simp only [numer,denom,cond,div_mul_div_comm]
  have h : ∑ z ∈ off (a ∪ b) x, numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) ⟨0,deg_const _ _⟩))
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) (pol _ _)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le
      have eq := wvalid hr hv N g x
      rw [hd,he,e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [← eq,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [frac,signed]
      change _ = cond (P s) a d z * (cond (P s) b {t} z * (_ / marg (P s) (insert t a) z))
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (mul_pos (positive_margin _ _ _) (positive_margin _ _ _))
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [frac,ep] at h
  exact h

theorem fullIdentity (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Group3 G (insert t (R 2)) t y) (ht : t ∉ N.H)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ insert t (R 2) → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (R 3) z *
      (cond M.joint (R 3) {t} z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (insert t (R 2)) z /
        marg M.joint (insert t (R 2)) z))) =
      ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w := by
  classical
  obtain ⟨_,ta,_,ya,_,ab⟩ := apart hr
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := flag3 N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply flag3_local N loc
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
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2)) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG (by simp [ya,Ne.symm (apart hr).1]) N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)
  let D : Finset (Fin n) := {t}
  have target (S : Finset (Fin n)) (_ : Disjoint S D) (ne : S ≠ N.H) :
      ∑ w, g (w y) * (wide M).doJoint D z w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG (by simp [ya,Ne.symm (apart hr).1]) N K S ne _ _ (fun _ _ _ _ _ _ => mem_univ _)
    intro i hi it j w
    have h : (∀ a ∈ D, reverseBit w i j a = z a) ↔ ∀ a ∈ D, w a = z a :=
      forall₂_congr fun a ha => by
        rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ D from fun e => hi (mem_insert.mpr (.inl (mem_singleton.mp e)))))]
    simp only [Model.doJoint,h,inv]
    split <;> rfl
  have e := fullTransfer hr hv (wide M) g z N.H L ll (flag3_norm hG N M K norm)
    (fun i w v => flag3_bound N bound i _) D (disjoint_singleton_right.mpr ht) (fun _ => rfl) zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,flag3_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) (insert t (R 2)) u / marg (wide M).joint (insert t (R 2)) u =
        marg (fun w => M.joint w * k w) (insert t (R 2)) (core ∘ u) / marg M.joint (insert t (R 2)) (core ∘ u) := by
    have h := wide_marg M (insert t (R 2)) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio,projected_do hG] at e
  rw [projected_adjust M z ta (apart hr).2.2.1 ab (fun v => marg (fun w => M.joint w * k w) (insert t (R 2)) v /
    marg M.joint (insert t (R 2)) v),zx] at e
  exact e

private theorem fullTensor (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Group3 G (insert t (R 2)) t y) (ht : t ∉ N.H)
    (hn : ∀ a ∈ N.H ∩ R 2, ¬ Silent G N.H (R 2) (R 3) t a)
    (P : Test G) :
    left3 N.H (R 2) (R 3) t P =
      rhsV N.H {t} P := by
  let L := left3 (G := G) N.H (R 2) (R 3) t
  let J := rhsV (G := G) N.H {t}
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ R 2) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨P.k,P.M,P.x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,?_,by simp⟩
      have eq : L Q = 1 := by
        have h (x) : marg P.M.joint (insert t (R 2)) x / marg P.M.joint (insert t (R 2)) x = 1 :=
          div_self (positive_margin _ _ _).ne'
        simp only [L,Q,left3,prod_const_one,mul_one,h]
        exact weight_sum _ (joint_pos _) (apart hr).2.1 (apart hr).2.2.1 (apart hr).2.2.2.2.2 P.x
      exact eq ▸ one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [pair3]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl
  have ok (U : Test G) (c : ∀ a ∈ N.H ∩ R 2, Center U a) : L U = J U :=
    fullIdentity hG hr hv N ht U.M U.x U.K U.loc U.bd
      (fun i hi ha => c i (mem_inter.mpr ⟨hi,(mem_insert.mp ha).resolve_left (fun h => ht (h ▸ hi))⟩))
  have e := ok (pairTest P Q) fun a ha => pair_center P Q a (Or.inr (cq a ha))
  have eq := ok Q cq
  unfold L J at e eq
  rw [pair3,pair_rhs,← eq] at e
  exact mul_right_cancel₀ nq e


end Obstacles
section Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

/-- Sum out the coordinates of A one at a time, keeping the values on S. -/
private theorem sum_marg_set (f : (∀ j, V j) → ℝ) {A S : Finset ι}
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

private theorem fixed_off {A S : Finset ι} (h : Disjoint A S)
    {z x : ∀ j, V j} (hz : z ∈ off A x) :
    ∀ i ∈ S, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_left.mp h.symm hi)

private theorem marg_ne (S : Finset ι) (x : ∀ j, V j) :
    marg M.joint S x ≠ 0 := by
  rw [← M.doJoint_empty x]
  exact (M.marg_doJoint_pos ∅ S x).ne'

private theorem jointChain (A Y W : Finset ι) (z : ∀ j, V j) :
    cond M.joint A W z * cond M.joint Y (A ∪ W) z =
      cond M.joint (A ∪ Y) W z := by
  unfold cond
  rw [union_assoc, union_left_comm Y A W, div_mul_div_comm,
    mul_comm (marg M.joint W z), mul_div_mul_left _ _ (marg_ne M _ _)]

private theorem sum_cond_set {A Y W : Finset ι}
    (hAY : Disjoint A Y) (hAW : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint (A ∪ Y) W z = cond M.joint Y W x := by
  unfold cond
  rw [union_assoc, ← sum_marg_set M.joint (disjoint_union_right.mpr ⟨hAY, hAW⟩) x,
    Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [marg_congr M.joint W (fixed_off hAW hz)]

private theorem total {A Y W : Finset ι}
    (hAY : Disjoint A Y) (hAW : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A W z * cond M.joint Y (A ∪ W) z =
      cond M.joint Y W x := by
  simp only [jointChain]
  exact sum_cond_set M hAY hAW x

private theorem weights_one {A W : Finset ι} (hAW : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A W z = 1 := by
  simpa [cond, div_self (marg_ne M W x)] using
    sum_cond_set M (disjoint_empty_right A) hAW x

end Probability
private theorem memOff3 {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {x z : ∀ i, V i} {S : Finset ι} (h : z ∈ off S x) : ∀ i ∉ S, z i = x i := (mem_filter.mp h).2
section Alternatives
variable {n m : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y a : Fin n} {A B H : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

private def Pass (G : Graph (Fin n)) (t y : Fin n) (B : Finset (Fin n)) :=
  ∀ m (M : Model G (fun _ => Fin m)) (x : Vec n m),
    (∑ z ∈ off B x, cond M.joint B {t} z * cond M.joint {y} B z) = M.effect t y x

private theorem passOfTensor (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Group3 G (insert t (R 2)) t y) (ht : t ∉ N.H)
    (cover : ∀ a ∈ R 2, ∃ c ∈ N.H, a ∈ insert c (G c))
    (hn : ∀ a ∈ N.H ∩ R 2, ¬ Silent G N.H (R 2) (R 3) t a)
    (ha : a ∈ R 2) : Pass G t a (R 3) := by
  classical
  intro k M x
  obtain ⟨_,ta,_,_,_,ab⟩ := apart hr
  obtain ⟨c,hc,ac⟩ := cover a ha
  let δ (w : Vec n k) : ℝ := if w a = x a then 1 else 0
  let K (i : Fin n) (w : Vec n k) : ℝ := if i = c then δ w else 1
  have loc (i z w) (he : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    by_cases h : i = c
    · subst i; simp [K,δ,he a ac]
    simp [K,h]
  let P : Test G := ⟨k,M,x,K,loc,by intros; unfold K δ; split_ifs <;> simp⟩
  have val (w) : ∏ i ∈ N.H, K i w = δ w := by simp [K,prod_ite_eq',hc]
  have e := fullTensor hG hr hv N ht hn P
  have rhs : rhsV N.H {t} P = M.effect t a x := by
    simp only [rhsV,P,val,Model.effect,δ,marg,sum_filter,mem_singleton,forall_eq,mul_ite,mul_one,mul_zero]
  rw [rhs] at e
  have one (z : Vec n k) :
      marg (fun w => M.joint w * δ w) (insert t (R 2)) z / marg M.joint (insert t (R 2)) z = δ z := by
    apply (div_eq_iff (massPos M _ _)).mpr
    rw [mul_comm,marg_eq_agree,marg_eq_agree,sum_mul]
    exact sum_congr rfl fun w hw => by
      simp only [δ,(mem_agree.mp hw) a (mem_insert_of_mem ha)]
  rw [← e]
  simp only [P,left3,val,one]
  rw [union_comm (R 2) (R 3),splitSum ab.symm]
  apply sum_congr rfl
  intro z hz
  have eq (w : Vec n k) (hw : w ∈ off (R 2) z) :
      cond M.joint (R 3) {t} w = cond M.joint (R 3) {t} z :=
    cond_congr _ _ _ fun i hi => (memOff3 hw) i
      (disjoint_right.mp (disjoint_union_right.mpr ⟨ab,disjoint_singleton_right.mpr ta⟩) hi)
  have az := (memOff3 hz) a (disjoint_left.mp ab ha)
  have mulEq : ∀ w ∈ off (R 2) z, cond M.joint (R 2) (R 3) w *
        (cond M.joint (R 3) {t} w * δ w) =
        cond M.joint (R 3) {t} z * (cond M.joint (R 2) (R 3) w * δ w)
        := fun w hw => by rw [eq w hw,mul_left_comm]
  rw [sum_congr rfl mulEq]
  rw [← mul_sum]
  congr 1
  have step (S : Finset (Fin n)) (as' : a ∈ S) (ds : Disjoint S (R 3)) :
      (∑ w ∈ off S z, cond M.joint S (R 3) w * δ w) = cond M.joint {a} (R 3) z := by
    induction S using Finset.induction_on with
    | empty => simp at as'
    | @insert v S h ih =>
      obtain ⟨vb,sb⟩ := disjoint_insert_left.mp ds
      rw [sum_off_insert h]
      rcases mem_insert.mp as' with rfl|hh
      · have u (w : Vec n k) :
            (∑ i, cond M.joint (insert a S) (R 3) (Function.update w a i) *
              δ (Function.update w a i)) =
            cond M.joint (insert a S) (R 3) (Function.update w a (x a)) := by simp [δ]
        apply Eq.trans (sum_congr rfl fun _ _ => u _)
        have ee (w : Vec n k) (hw : w ∈ off S z) : Function.update w a (x a) = w := by
          rw [← az,← (memOff3 hw) a h,Function.update_eq_self]
        apply Eq.trans (sum_congr rfl (g := fun w => cond M.joint (insert a S) (R 3) w)
          fun w hw => by rw [ee w hw])
        rw [← singleton_union,union_comm]
        exact sum_cond_set M (disjoint_singleton_right.mpr h) sb z
      have ne := ne_of_mem_of_not_mem hh h
      have u (w : Vec n k) (i : Fin k) : δ (Function.update w v i) = δ w :=
        by simp [δ,Function.update_of_ne ne]
      simp only [u,← sum_mul,sumCond M (show v ∉ S ∪ R 3 by simp [h,vb])]
      exact ih hh sb
  exact (step _ ha ab).symm

-- Noisy binary copying in a subgraph, with one-point spaces on U.
private theorem enough_mass (n : ℕ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ k : ℕ, k ≤ n → (15 / 16 : ℝ) < q ^ k := by
  let e : ℝ := 1 / (16 * ((n : ℝ) + 1))
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hd : 0 < 16 * ((n : ℝ) + 1) := by linarith
  have he : 0 < e := one_div_pos.mpr hd
  have heHalf : e ≤ 1 / 2 := by
    dsimp [e]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨1 - e, by linarith, by linarith, ?_⟩
  intro k hk
  have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
  have hke : (k : ℝ) * e < 1 / 16 := by
    dsimp [e]
    rw [mul_one_div, div_lt_iff₀ hd]
    linarith
  have hpow : ∀ j : ℕ, 1 - (j : ℝ) * e ≤ (1 - e) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.cast_succ]
      have heq := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - e by linarith)
      have hnonneg : 0 ≤ (j : ℝ) * e * e :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) he.le) he.le
      nlinarith only [heq, hnonneg]
  linarith [hpow k]

private theorem binary_copy (G : Graph (Fin n)) (a : Fin n) :
    ∃ (M : Model G (fun _ => Fin 2)) (x : Fin 2 → Vec n 2),
      (∀ i, Reach G a i → x 0 i ≠ x 1 i) ∧
      ∀ b, (15 / 16 : ℝ) < M.doJoint {a} (x b) (x b) := by
  classical
  let U := fun i => Reach G a i
  have step (i : Fin n) (hi : U i ∧ i ≠ a) : ∃ p ∈ G i, U p := by
    rcases hi.1.cases_tail with h | ⟨p, hp, he⟩
    · exact (hi.2 h).elim
    exact ⟨p, he, hp⟩
  let x (b : Fin 2) (i : Fin n) := if U i then b else 0
  let prediction (i : Fin n) (z : Vec n 2) :=
    if hi : U i ∧ i ≠ a then z (step i hi).choose else 0
  obtain ⟨q,hq,hq1,hlarge⟩ := enough_mass n
  let M : Model G (fun _ => Fin 2) := {
    cpt := fun i z v => (if v = prediction i z then q else 0) + (1-q)/2
    local_ := by
      intro i z w e
      have h : prediction i z = prediction i w := by
        unfold prediction
        split
        next hi => exact e _ (step _ hi).choose_spec.1
        · rfl
      rw [h]
    pos := by intros; split <;> linarith
    norm := by
      intros
      rw [sum_add_distrib]
      simp
      ring
  }
  refine ⟨M,x,fun i hi => by simp [x,show U i from hi],?_⟩
  intro b
  apply (hlarge (univ \ {a} : Finset (Fin n)).card
    (by simpa using card_le_univ (univ \ {a} : Finset (Fin n)))).trans_le
  rw [Model.doJoint,ite_eq_left (fun _ _ => rfl),← prod_const]
  refine prod_le_prod₀ (fun _ _ => hq.le) fun i hi => ?_
  have ne : i ≠ a := by simpa using hi
  have e : prediction i (x b) = x b i := by
    by_cases h : U i
    · simp [prediction,x,h,ne,(step i ⟨h,ne⟩).choose_spec.2]
    simp [prediction,x,h]
  simp only [M,e,ite_true]
  linarith

private theorem marginal_lt_of_outside {n : ℕ} {card : Fin n → ℕ}
    (f : (∀ i, Fin (card i)) → ℝ) (hf : ∀ w, 0 ≤ f w) (hn : ∑ w, f w = 1)
    (S : Finset (Fin n)) (z w : ∀ i, Fin (card i))
    (hout : ¬ ∀ i ∈ S, w i = z i) {c : ℝ} (hc : c < f w) :
    marg f S z < 1 - c := by
  classical
  let D := univ.filter (fun v : ∀ i, Fin (card i) => ∀ i ∈ S, v i = z i)
  have hd : (∑ v ∈ D, f v) = marg f S z := by
    unfold D marg
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext v
    simp only [Finset.mem_filter]
  rw [← hd]
  have hw : w ∉ D := by simpa [D] using hout
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (insert w D)) (fun v _ _ => hf v)
  rw [Finset.sum_insert hw, hn] at hsum
  linarith

private theorem cond_large_of_two_points {n : ℕ} {card : Fin n → ℕ}
    (f : (∀ i, Fin (card i)) → ℝ) (hf : ∀ w, 0 ≤ f w) (hn : ∑ w, f w = 1)
    (S D : Finset (Fin n)) (z w : ∀ i, Fin (card i))
    (hz : (15 / 32 : ℝ) < f z) (hw : (15 / 32 : ℝ) < f w)
    (hout : ¬ ∀ i ∈ D, w i = z i) :
    (3 / 4 : ℝ) < cond f S D z := by
  classical
  have hD := marginal_lt_of_outside f hf hn D z w hout hw
  have hp := marg_pos hf D (show 0 < f z by linarith)
  have hSD : f z ≤ marg f (S ∪ D) z := by
    unfold marg
    exact Finset.single_le_sum (fun v _ => hf v) (by simp)
  rw [cond, lt_div_iff₀ hp]
  linarith

private theorem sep_by_ancestors
    (neg : ∀ i ∈ A, ¬ Reach G i t)
    (closed : ∀ c ∈ ancestors G (A ∪ Z), ¬ Reach G c t →
      ∀ i ∈ G c, ¬ Reach G i t) : DSep G {t} A Z := by
  refine sep_coloring (fun i => Reach G i t) ?_ neg ?_
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact .refl
  intro c hc i hi _ j hj _
  by_cases h : Reach G c t
  · have all (k) (hk : k ∈ insert c (G c)) : Reach G k t := by
      rcases mem_insert.mp hk with rfl | hk
      · exact h
      · exact h.head hk
    exact iff_of_true (all _ hi) (all _ hj)
  · have ca : c ∈ ancestors G (A ∪ Z) := by
      rw [union_assoc] at hc
      obtain ⟨u,hu,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      rcases mem_union.mp hu with hu | hu
      · obtain rfl := mem_singleton.mp hu
        exact (h p).elim
      exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨u,hu,p⟩
    have none (k) (hk : k ∈ insert c (G c)) : ¬ Reach G k t := by
      rcases mem_insert.mp hk with rfl | hk
      · exact h
      · exact closed c ca h k hk
    exact iff_of_false (none _ hi) (none _ hj)

-- The common-ancestor argument for marginal separation in Shape14,
-- with a set as the second endpoint.
private theorem marginal_sep (h : ∀ i, Reach G i t → i ∉ ancestors G A) :
    DSep G {t} A ∅ := by
  apply sep_by_ancestors
  · exact fun i hi p => h i p (seed_mem_ancestors _ _ hi)
  rw [union_empty]
  exact fun c hc _ i hi p => h i p (ancestors_parent_closed _ _ hc hi)

private theorem reach_from_sink {n : ℕ} {G : Graph (Fin n)} {s v : Fin n}
    (hs : ∀ i, s ∉ G i) (p : Reach G s v) : s = v := by
  rcases p.cases_head with h | ⟨i, hi, _⟩
  · exact h
  · exact (hs i hi).elim
private theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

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


private theorem adjusted_null (hG : Acyclic G) (ab : Disjoint A B)
    (d : DSep G B {t} ∅) (M : Model G (fun _ => Fin m)) (x : Vec n m) :
    adjusted M A B t x = marg M.joint A x := by
  have a (z) : cond M.joint B {t} z = marg M.joint B z := by
    simpa only [union_empty,cond,marg_empty,← M.doJoint_empty z,M.sum_doJoint hG,div_one]
      using markov hG M d z
  rw [adjusted,← sumMargSet M.joint ab.symm x]
  exact sum_congr rfl fun z _ => by rw [a,cond,div_mul_cancel₀ _ (massPos M _ _),union_comm]
private theorem sink3 (hG : Acyclic G) (ht : t ∉ A) (ab : Disjoint A B)
    (_ha : a ∈ A) (tb : t ∉ B) (hs : Stable3 G A B t a) {j : Fin n} (hj : j ∈ A)
    (p : Reach (under G {t}) a j) : a = j := by
  classical
  let J := bar (under G {t}) {t}
  have sub : J.Sub G := by
    intro i
    unfold J bar
    split
    · exact empty_subset _
    exact sub_under G _ _
  have ac : Acyclic J := by
    obtain ⟨r,h⟩ := hG
    exact ⟨r,fun i k hk => h _ _ (sub _ hk)⟩
  have jt : ∀ i, t ∉ J i := by
    intro i
    by_cases e : i = t <;> simp [J,bar,under,e]
  have sep : DSep J A {t} B := by
    refine sep_coloring (fun i => i ≠ t) (fun i hi => ne_of_mem_of_not_mem hi ht)
      (fun i hi => not_not.mpr (mem_singleton.mp hi)) ?_
    intro c _ i hi _ j hj _
    have iff (k) (hk : k ∈ insert c (J c)) : k = t ↔ c = t := by
      rcases mem_insert.mp hk with rfl|e
      · rfl
      exact iff_of_false (fun he => jt c (he ▸ e)) (fun he => by simp [J,bar,he] at e)
    exact not_congr ((iff i hi).trans (iff j hj).symm)
  have path : Reach J a j := by
    have lift {v : Fin n} (q : Reach (under G {t}) a v) (ne : v ≠ t) : Reach J a v := by
      induction q with
      | refl => exact .refl
      | @tail u v _ e ih =>
        have nt : u ≠ t := by simpa using (mem_sdiff.mp e).2
        exact (ih nt).tail (by simpa [J,bar,ne] using e)
    exact lift p (ne_of_mem_of_not_mem hj ht)
  by_contra ne
  obtain ⟨M,x,d,h⟩ := binary_copy J a
  let u := Function.update (x 0) a (x 1 a)
  have eq := anti3 hs sub 2 M (x 0) u (fun _ h => Function.update_of_ne h _ _)
  have rep (w) : ratio3 M A B t a w = marg (M.doJoint {a} w) A w := by
    have split (W : Model J (fun _ => Fin 2)) (z) :
        marg W.joint (insert t A) z = marg W.joint A z * W.cpt t z (z t) := by
      have rel := sepIsolated jt (by simp [J,bar]) ht
      have m := markov ac W rel z
      rw [cond,cond,union_empty,union_empty,union_comm,singleton_union,marg_empty,
        ← W.doJoint_empty z,W.sum_doJoint ac,div_one,W.doJoint_empty,div_eq_iff (positive_margin _ _ _).ne'] at m
      rw [m]
      congr 1
      have hh : ∀ i ∈ ({t} : Finset (Fin n)), J i ⊆ {t} := by
        intro i h; rw [mem_singleton.mp h]; simp [J,bar]
      unfold Model.joint
      rw [ancestral ac W.cpt W.local_ W.norm hh _ Subset.rfl]
      simp [off_empty]
    have d := split M w
    have e : marg (M.doJoint {a} w) (insert t A) w = marg (M.doJoint {a} w) A w * M.cpt t w (w t) := by
      let L (i : Fin n) (z : Fin n → Fin 2) (v : Fin 2) :=
        if i = a then (if v = w a then (1:ℝ) else 0) else M.cpt i z v
      have hl (i z z') (h : ∀ j ∈ J i, z j = z' j) : L i z = L i z' := by
        funext v; simp [L,M.local_ i z z' h]
      have hn (i z) : ∑ v, L i z v = 1 := by by_cases ne : i = a <;> simp [L,ne,M.norm]
      have h : M.doJoint {a} w = fun z => ∏ i, L i z (z i) := by
        funext z
        rw [Model.doJoint,← erase_eq,← mul_prod_erase _ _ (mem_univ a)]
        have he : ∏ i ∈ univ.erase a, L i z (z i) = ∏ i ∈ univ.erase a, M.cpt i z (z i) :=
          prod_congr rfl (fun i hi => ite_eq_right (ne_of_mem_erase hi))
        simp only [he,L,ite_eq_left rfl,mem_singleton,forall_eq]
        split_ifs <;> simp
      rw [h]
      let U := ancestors J A
      have cu (i) (hi : i ∈ U) : J i ⊆ U := paClosed _ _ hi
      have nt : t ∉ U := by
        intro b
        obtain ⟨i,hi,q⟩ := anc_iff_reaches.mp b
        exact ht ((reach_from_sink jt q).symm ▸ hi)
      have ct (i) (hi : i ∈ insert t U) : J i ⊆ insert t U := by
        rcases mem_insert.mp hi with rfl|hi
        · simp [J,bar]
        exact (cu i hi).trans (subset_insert _ _)
      rw [ancestral ac L hl hn ct _ (insert_subset_insert _ (ancSelf _ _)),ancestral ac L hl hn cu _ (ancSelf _ _)]
      have ee : insert t U \ insert t A = U \ A := by ext j; by_cases je : j = t <;> simp [je,nt]
      rw [ee,sum_mul]
      apply sum_congr rfl; intro z hz0; rw [prod_insert nt, show L t z (z t) = M.cpt t w (w t) by
        have hz : z t = w t := by simp only [off,mem_filter] at hz0; exact hz0.2 t (by simp [nt])
        simp [L, Ne.symm (ne_of_mem_of_not_mem _ha ht),hz,M.local_ t z w (by simp [J,bar])],mul_comm]
      -- simp [prod_insert nt,L,Ne.symm (ne_of_mem_of_not_mem _ha ht),mul_comm]
    rw [ratio3,adjusted_null ac ab (sepIsolated jt (by simp [J,bar]) tb),d,e,mul_div_mul_right _ _ (M.pos _ _ _).ne',mul_div_cancel₀ _ (positive_margin _ _ _).ne']
  rw [rep,rep,M.doJoint_congr {a} (x0 := u) (x0' := x 1) (by simp [u])] at eq
  have low : (15/16 : ℝ) < marg (M.doJoint {a} (x 0)) A (x 0) := by
    refine (h 0).trans_le ?_
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => M.doJoint_nonneg _ _ _) (mem_agree.mpr fun _ _ => rfl)
  have high := marginal_lt_of_outside _ (M.doJoint_nonneg {a} (x 1)) (M.sum_doJoint ac _ _)
    A u (x 1) (fun g => d j path ((g _ hj).trans (Function.update_of_ne (Ne.symm ne) _ _)).symm) (h 1)
  linarith



-- High-weight entries have weight 1 and other entries have weight e.
-- The two assignments give at least eL mass to (A,t) and (A,y).
-- Every assignment contributing to either denominator or to the
-- interventional outcome needs a low-weight entry. Thus validity
-- would imply (eL)^2 ≤ (Ne)^3.
private abbrev State (n : ℕ) := Fin n → Fin 3

private theorem rare_obstruction (hr : t ≠ y ∧ t ∉ B ∧ y ∉ B)
    (hv : Pass G t y B)
    (good : Fin n → State n → Fin 3 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 0)
    (w₁ w₂ : State n)
    (hA : ∀ i ∈ B, w₂ i = w₁ i)
    (p q : Fin n)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (h₂ : ∀ i, i ≠ q → good i w₂ (w₂ i))
    (c₁ : ∀ x, (∀ i ∈ ({t} : Finset (Fin n)), x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₂ : ∀ x, (∀ i ∈ B, x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₃ : ∀ x, x t = w₁ t → x y = w₂ y → (∀ i, i ≠ t → good i x (x i)) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/3 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let e := min 1 ((L*L) / (N*N*N) / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos hl hl) (mul_pos (mul_pos hn hn) hn)))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*N*N*e < L*L := by
    rw [mul_comm, ← lt_div_iff₀ (mul_pos (mul_pos hn hn) hn)]
    exact (min_le_right _ _).trans_lt (half_lt_self (by
      exact div_pos (mul_pos hl hl) (mul_pos (mul_pos hn hn) hn)))
  let f (i : Fin n) (x : State n) (v : Fin 3) : ℝ := if good i x v then 1 else e
  have fp (i x v) : 0 < f i x v := by unfold f; split <;> first | exact zero_lt_one | exact ep
  have fle (i x v) : f i x v ≤ 1 := by unfold f; split <;> first | exact le_rfl | exact es
  let d (i : Fin n) (x : State n) := ∑ v, f i x v
  have dlo (i x) : 1 ≤ d i x := by
    have hh := single_le_sum (s := univ) (f := f i x) (fun v _ => (fp i x v).le) (mem_univ 0)
    simpa only [f, ite_eq_left (hd i x)] using hh
  have dhi (i x) : d i x ≤ 3 := by
    have hh := sum_le_sum (s := univ) (fun v _ => fle i x v)
    simpa [d] using hh
  have dp (i x) : 0 < d i x := zero_lt_one.trans_le (dlo i x)
  let M : Model G (fun _ => Fin 3) := {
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
  have low (i x) (h : good i x (x i)) : 1 / 3 ≤ M.cpt i x (x i) := by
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
    have eq : L = ∏ _i : Fin n, (1/3 : ℝ) := by simp [L]
    rw [eq, ← mul_prod_erase _ _ (mem_univ k), Model.joint,
      ← mul_prod_erase _ _ (mem_univ k), ← mul_assoc]
    refine mul_le_mul ?_ (prod_le_prod₀ (by intros; norm_num)
      (fun i hi => low i x (h i (ne_of_mem_erase hi)))) (prod_nonneg (by intros; norm_num)) (M.pos _ _ _).le
    change _ ≤ f k x _ / d k x
    rw [← mul_div_assoc, mul_one]
    exact div_le_div₀ (fp _ _ _).le (by unfold f; split; exact es; exact le_rfl)
      (dp _ _) (dhi _ _)
  have up (P : State n → ℝ) (S : Finset (Fin n)) (z : State n)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ e) : marg P S z ≤ N * e := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, e := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : State n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
      _ = _ := by simp [N]
  obtain ⟨hty,_,hya⟩ := hr
  let z := Function.update w₁ y (w₂ y)
  have hz (i : Fin n) (h : i ≠ y) : z i = w₁ i := Function.update_of_ne h _ _
  have ht : z t = w₁ t := hz t hty
  have hy : z y = w₂ y := Function.update_self _ _ _
  have zA (i) (h : i ∈ B) := hz i (ne_of_mem_of_not_mem h hya)
  have zT (i) (h : i ∈ ({t} : Finset (Fin n))) : z i = w₁ i := by
    obtain rfl := mem_singleton.mp h
    exact ht
  have u₁ : marg M.joint {t} z ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => c₁ w
      (fun i hi => (hw i hi).trans (zT _ hi)) (fun i => h i (mem_univ _))
  have u₂ : marg M.joint (B) z ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => c₂ w
      (fun i hi => (hw i hi).trans (zA _ hi)) (fun i => h i (mem_univ _))
  have u₃ : M.effect t y z ≤ N * e := by
    apply up
    intro w hw
    unfold Model.doJoint
    split
    next hh =>
      exact upper w _ fun h => c₃ w ((hh t (by simp)).trans ht)
        ((hw y (by simp)).trans hy) (fun i hi => h i (by simp [hi]))
    next => exact ep.le
  have lm (S : Finset (Fin n)) (w : State n) (h : ∀ i ∈ S, w i = z i) :
      M.joint w ≤ marg M.joint S z := by
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => (joint_pos M w).le) (mem_agree.mpr h)
  have l₁ : e * L ≤ marg M.joint (B ∪ {t}) z := by
    apply (lower w₁ p h₁).trans
    apply lm
    intro i hi
    exact (mem_union.mp hi).elim (fun h => (zA i h).symm) (fun h => (zT i h).symm)
  have l₂ : e * L ≤ marg M.joint ({y} ∪ B) z := by
    apply (lower w₂ q h₂).trans
    apply lm
    intro i hi
    rcases mem_union.mp hi with h | h
    · obtain rfl := mem_singleton.mp h
      exact hy.symm
    · exact (hA i h).trans (zA i h).symm
  have hval := hv 3 M z
  have one : cond M.joint (B) {t} z * cond M.joint {y} (B) z ≤ N * e := by
    apply le_trans _ u₃
    rw [← hval]
    have nn (S H : Finset (Fin n)) (w : State n) : 0 ≤ cond M.joint S H w :=
      (div_pos (positive_margin _ _ _) (positive_margin _ _ _)).le
    exact single_le_sum (fun w _ => mul_nonneg (nn _ _ w) (nn _ _ w)) (by simp [off])
  rw [cond,cond,div_mul_div_comm,
    div_le_iff₀ (mul_pos (positive_margin M _ _) (positive_margin M _ _))] at one
  have lo := mul_le_mul l₁ l₂ (mul_pos ep hl).le (positive_margin M _ _).le
  have up' := mul_le_mul_of_nonneg_left (mul_le_mul u₁ u₂
    (positive_margin M _ _).le (mul_pos hn ep).le) (mul_pos hn ep).le
  have bad := lo.trans (one.trans up')
  have hh := mul_lt_mul_of_pos_right small (mul_pos ep ep)
  linarith only [hh,bad]

private theorem reach_cut_last {Z : Finset (Fin n)} {u v : Fin n}
    (p : Reach G u v) : Reach (under G Z) u v ∨ u ∈ ancestors G Z := by
  rcases reach_under_or_through Z p with h | ⟨i,hi,hui,_⟩
  · exact Or.inl h
  · exact Or.inr ((mem_ancestors_iff_reaches _ _ _).mpr ⟨i,hi,hui⟩)

private def ClosedOn (G : Graph (Fin n)) (A : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ c ∈ ancestors G A, ∀ i ∈ insert c (G c), i ∉ A →
    ∀ j ∈ insert c (G c), j ∉ A → (P i ↔ P j)

private theorem out_bridge (hr : t ≠ y ∧ t ∉ B ∧ y ∉ B) (ht : t ∈ ancestors G (B))
    (hf : ¬ DSep G {y} {t} (B)) :
    ∃ u, u ∉ B ∧ Reach (under G (B)) u y ∧
      ∀ P, P t → ClosedOn G (B) P → P u := by
  classical
  let A := B
  let L := ancestors G A
  let W (i : Fin n) := ∀ P, P t → ClosedOn G A P → P i
  let H (i : Fin n) := i ∈ L ∧ W i
  by_contra hn
  have hy : ∀ i, i ∉ A → Reach (under G A) i y → ¬ H i :=
    fun i h p hi => hn ⟨i,h,p,hi.2⟩
  have hj (c : Fin n) (hc : c ∈ ancestors G ({t} ∪ {y} ∪ A)) :
      c ∈ L ∨ Reach (under G A) c y := by
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    simp only [mem_union, mem_singleton] at hv
    rcases hv with (rfl|rfl)|hv
    · left
      obtain ⟨a,ha,pa⟩ := (mem_ancestors_iff_reaches _ _ _).mp ht
      exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,p.trans pa⟩
    · exact (reach_cut_last p).symm
    · exact Or.inl ((mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,p⟩)
  apply hf
  apply DSep.symm
  refine sep_coloring H ?_ ?_ ?_
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨ht, fun _ h _ => h⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact hy _ (hr).2.2 .refl
  · intro c hc i hi ia j hji ja
    rcases hj c hc with h | h
    · have hs : insert c (G c) ⊆ L :=
        insert_subset h (fun _ he => ancestors_parent_closed G _ h he)
      exact ⟨fun h' => ⟨hs hji, fun P hP hh => (hh c h i hi ia j hji ja).mp (h'.2 P hP hh)⟩,
        fun h' => ⟨hs hi, fun P hP hh => (hh c h i hi ia j hji ja).mpr (h'.2 P hP hh)⟩⟩
    · have neg (i) (hi : i ∈ insert c (G c)) (ha : i ∉ A) : ¬ H i := by
        apply hy i ha
        rcases mem_insert.mp hi with rfl | hi
        · exact h
        · exact h.head (mem_sdiff.mpr ⟨hi,ha⟩)
      exact iff_of_false (neg _ hi ia) (neg _ hji ja)

private theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

-- Conditioning on A forces a choice of 2 versus a different value to
-- agree across each ancestral family outside A. ClosedOn records this
-- propagation, including propagation between parents of a collider in A.
private theorem no_color_bridge (hr : t ≠ y ∧ t ∉ B ∧ y ∉ B)
    (hv : Pass G t y B)
    {p u : Fin n} (hp : p ∈ ancestors (under G (B)) {t})
    (hs : p ∈ ancestors G (B))
    (huy : Reach (under G (B)) u y)
    (hu : ∀ P, P p → ClosedOn G (B) P → P u) : False := by
  classical
  obtain ⟨_,htA,hyA⟩ := id hr
  let A := B
  let w₁ : State n := fun _ => 1
  let w₂ : State n := fun i => if i ∈ A then 1 else 2
  let fits (i : Fin n) (x w : State n) (v : Fin 3) :=
    v = w i ∧ ∀ j ∈ G i, x j = w j
  let good (i : Fin n) (x : State n) (v : Fin 3) :=
    v = 0 ∨ (i ≠ p ∧ fits i x w₁ v) ∨ (i ≠ u ∧ fits i x w₂ v)
  have h₂ (i) : w₂ i = (if i ∈ A then 1 else 2) := rfl
  have aux : ∀ i ∈ ancestors (under G A) {t}, i ∉ A := by
    apply back_prop
    · simpa using htA
    exact fun _ _ _ hj => (mem_sdiff.mp hj).2
  have pa : p ∉ A := aux p hp
  have noT (x : State n) (h : good p x (x p)) : x p ≠ 1 := by
    rcases h with h | h | h
    · rw [h]
      decide
    · exact (h.1 rfl).elim
    · rw [h.2.1,h₂,ite_eq_right pa]
      decide
  have noU (x : State n) (i : Fin n) (h : good i x (x i)) (hh : x i = 2) :
      i ≠ u ∧ fits i x w₂ (x i) := by
    rcases h with h | h | h
    · exact (by rw [hh] at h; contradiction)
    · have e : (2 : Fin 3) = 1 := hh.symm.trans h.2.1
      contradiction
    · exact h
  apply rare_obstruction hr hv good _ (fun _ _ => Or.inl rfl) w₁ w₂
    (fun _ h => ite_eq_left h) p u
    (fun _ h => Or.inr (Or.inl ⟨h,rfl,fun _ _ => rfl⟩))
    (fun _ h => Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩))
  · intro x h hx
    apply noT x (hx p)
    have hs' : ∀ i ∈ ancestors (under G A) {t}, i ∉ A ∧ x i = 1 := by
      apply back_prop
      · intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨htA,h _ (mem_singleton_self _)⟩
      intro i hi j hj
      obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
      refine ⟨hn,?_⟩
      rcases hx i with hd | h1 | h2
      · rw [hi.2] at hd
        contradiction
      · exact h1.2.2 _ hj
      · have e := hi.2.symm.trans h2.2.1
        simp [w₂,hi.1] at e
    exact (hs' p hp).2
  · intro x h hx
    have nonzero : ∀ i ∈ ancestors G A, x i = 1 ∨ x i = 2 := by
      refine back_prop _ _ _ (fun i hi => Or.inl (h i hi)) ?_
      intro i hi j hj
      rcases hx i with hd | h1 | h2
      · rcases hi with hi|hi <;> rw [hd] at hi <;> contradiction
      · exact Or.inl (h1.2.2 j hj)
      · rw [h2.2.2 j hj,h₂]
        split <;> simp
    have xt : x p = 2 := (nonzero p hs).resolve_left (noT _ (hx p))
    have xp : ClosedOn G A (fun i => x i = 2) := by
      intro c hc i hi ia j hj ja
      change x i = 2 ↔ x j = 2
      have all (w : State n) (hw : fits c x w (x c)) :
          ∀ k ∈ insert c (G c), x k = w k := by
        intro k hk
        rcases mem_insert.mp hk with rfl | h
        · exact hw.1
        · exact hw.2 _ h
      rcases hx c with hd|h1|h2
      · rcases nonzero c hc with he|he <;> rw [hd] at he <;> contradiction
      · rw [all _ h1.2 _ hi, all _ h1.2 _ hj]
      · rw [all _ h2.2 _ hi, all _ h2.2 _ hj,h₂,h₂,ite_eq_right ia,ite_eq_right ja]
    exact (noU x u (hx u) (hu _ xt xp)).1 rfl
  · intro x hxt hxy hx
    have ht' : x t = 1 := hxt
    have step : ∀ i ∈ ancestors (under G A) {y}, i ∉ A ∧ x i = 2 := by
      apply back_prop
      · intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨hyA,hxy.trans (ite_eq_right hyA)⟩
      intro i hi j hj
      have hit : i ≠ t := by
        rintro rfl
        have e := ht'.symm.trans hi.2
        contradiction
      have hp := (noU x i (hx i hit) hi.2).2.2 j (mem_sdiff.mp hj).1
      exact ⟨(mem_sdiff.mp hj).2,hp.trans (ite_eq_right (mem_sdiff.mp hj).2)⟩
    have xu := (step u ((mem_ancestors_singleton_iff _ _ _).mpr huy)).2
    have hut : u ≠ t := by
      rintro rfl
      rw [ht'] at xu
      contradiction
    exact (noU x u (hx u hut) xu).1 rfl
  · intro i x x' h
    funext v
    have e (w : State n) : fits i x w v = fits i x' w v := by
      unfold fits
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h j hj])
    simp only [good,e]

-- At a sink a in A, a connection given the rest of A has to use a
-- parent of a. Follow its moral component to a directed path to v.
private theorem sink_contact {a v : Fin n} (ha : a ∈ A) (hv : v ∉ A)
    (sink : ∀ c ∈ ancestors G (insert v A), a ∉ G c)
    (h : ¬ DSep G {v} {a} (A \ {a})) :
    ∃ u, u ∉ A ∧ u ∈ ancestors G A ∧ Reach (under G A) u v ∧
      ∀ P, ClosedOn G A P → (∀ k ∈ G a, k ∉ A → P k) → P u := by
  classical
  let W (i : Fin n) := ∀ P, ClosedOn G A P → (∀ k ∈ G a, k ∉ A → P k) → P i
  let P (i : Fin n) := i = a ∨ (i ∈ ancestors G A ∧ W i)
  by_contra hn
  have neg (i) (ia : i ∉ A) (p : Reach (under G A) i v) : ¬ P i := by
    rintro (rfl|⟨hi,hw⟩)
    · exact ia ha
    exact hn ⟨i,ia,hi,p,hw⟩
  have hu : {a} ∪ {v} ∪ (A \ {a}) = insert v A := by
    rw [union_comm {a},union_assoc,← insert_eq,← insert_eq,← erase_eq,insert_erase ha]
  apply h
  apply DSep.symm
  refine sep_coloring P (fun _ hi => Or.inl (mem_singleton.mp hi)) ?_ ?_
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact neg _ hv .refl
  rw [hu]
  intro c hc i hi ia j hj ja
  by_cases ce : c = a
  · subst c
    have yes (i) (hi : i ∈ insert a (G a)) (ia : i ∉ A \ {a}) : P i := by
      by_cases e : i = a
      · exact Or.inl e
      have hia : i ∉ A := fun hh => ia (mem_sdiff.mpr ⟨hh,by simp [e]⟩)
      have he := (mem_insert.mp hi).resolve_left e
      exact Or.inr ⟨ancestors_parent_closed G _ (seed_mem_ancestors _ _ ha) he,
        fun _ _ hp => hp i he hia⟩
    exact iff_of_true (yes _ hi ia) (yes _ hj ja)
  have ne (i) (hi : i ∈ insert c (G c)) (ia : i ∉ A \ {a}) : i ≠ a ∧ i ∉ A := by
    have e : i ≠ a := by
      rintro rfl
      exact (mem_insert.mp hi).elim (Ne.symm ce) (sink _ hc)
    exact ⟨e, fun h => ia (mem_sdiff.mpr ⟨h,by simp [e]⟩)⟩
  obtain ⟨ei,ni⟩ := ne _ hi ia
  obtain ⟨ej,nj⟩ := ne _ hj ja
  by_cases hl : c ∈ ancestors G A
  · have hs : insert c (G c) ⊆ ancestors G A :=
      insert_subset hl (fun _ he => ancestors_parent_closed G _ hl he)
    simp only [P,ei,ej,hs hi,hs hj,true_and,false_or]
    exact ⟨fun ii Q hq q => (hq c hl i hi ni j hj nj).mp (ii Q hq q),
      fun jj Q hq q => (hq c hl i hi ni j hj nj).mpr (jj Q hq q)⟩
  · have hp : Reach (under G A) c v := by
      obtain ⟨z,hz,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      rcases mem_insert.mp hz with rfl | hz
      · exact (reach_cut_last p).resolve_right hl
      · exact (hl ((mem_ancestors_iff_reaches _ _ _).mpr ⟨z,hz,p⟩)).elim
    have no (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A) : ¬ P k := by
      apply neg k nk
      rcases mem_insert.mp hk with rfl | hk
      · exact hp
      · exact hp.head (mem_sdiff.mpr ⟨hk,nk⟩)
    exact iff_of_false (no _ hi ni) (no _ hj nj)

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


private theorem sepOne (hg : Acyclic G) {X Y Z : Finset (Fin n)}
    (h : ∀ i ∈ X, ∀ j ∈ Y, DSep G {i} {j} Z) : DSep G X Y Z := by
  apply Binary.complete hg
  intro i hi j hj M
  have e := markov hg M (h _ hi _ hj) (Binary.nil _)
  rw [cond,cond,div_eq_div_iff (massPos M _ _) (massPos M _ _),singleton_union,singleton_union,
    singleton_union] at e
  exact sub_eq_zero.mpr e

private theorem pass_active (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hv : ∀ i ∈ A, Pass G t i B) (ht : t ∈ ancestors G B) : DSep G A {t} B := by
  apply sepOne hg
  intro i hi j hj
  obtain rfl := mem_singleton.mp hj
  have hr := And.intro (ne_of_mem_of_not_mem hi ta).symm (And.intro tb (disjoint_left.mp ab hi))
  by_contra hf
  obtain ⟨u,_,huy,hu⟩ := out_bridge hr ht hf
  exact no_color_bridge hr (hv i hi) (seed_mem_ancestors _ _ (mem_singleton_self _)) ht huy hu

private theorem pass_anti (h : Pass G t y B) {J : Graph (Fin n)} (s : J.Sub G) :
    Pass J t y B := fun m M => h m (M.lift s)

private theorem noForward (hg : Acyclic G) (ty : t ≠ y) (hv : Pass G t y B)
    (ht : t ∉ ancestors G B) : ¬ Reach G t y := by
  intro p
  let J := bar G {t}
  have s : J.Sub G := by intro i; unfold J bar; split; exact empty_subset _; exact Subset.rfl
  have d : DSep J B {t} ∅ := by
    apply DSep.symm
    apply marginal_sep
    intro i pi ib
    have eq := root_source (G := J) (by simp [J,bar]) pi
    subst i
    obtain ⟨b,hb,r⟩ := anc_iff_reaches.mp ib
    exact ht (anc_iff_reaches.mpr ⟨b,hb,reaches_sub s r⟩)
  have ac := acyclic_subgraph hg s
  obtain ⟨M,x,diff,high⟩ := binary_copy J t
  let z := Function.update (x 0) y (x 1 y)
  have hzy : z y = x 1 y := Function.update_self _ _ _
  have hzt : z t = x 0 t := Function.update_of_ne ty _ _
  have eq (w) : M.effect t y w = marg M.joint {y} w := by
    rw [← pass_anti hv s _ M w]
    have yb : y ∉ B := fun hy => ht (anc_iff_reaches.mpr ⟨y,hy,p⟩)
    rw [← adjusted_null ac (disjoint_singleton_left.mpr yb) d M w]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have low := marginal_lt_of_outside _ (M.doJoint_nonneg {t} (x 0)) (M.sum_doJoint ac _ _)
    {y} z (x 0) (fun h => diff y (bar_reaches_from hg p) ((h _ (mem_singleton_self _)).trans hzy)) (high 0)
  rw [← M.doJoint_congr {t} (x0 := z) (by simpa using hzt : ∀ i ∈ ({t} : Finset _), z i = x 0 i)] at low
  have up : (15/16 : ℝ) < M.effect t y (x 1) := by
    refine (high 1).trans_le ?_
    rw [Model.effect,marg_eq_agree]
    exact single_le_sum (fun w _ => M.doJoint_nonneg _ _ _) (mem_agree.mpr fun _ _ => rfl)
  change M.effect t y z < _ at low
  rw [eq,marg_congr M.joint {y} (by simpa using hzy : ∀ i ∈ ({y} : Finset _), z i = x 1 i),← eq] at low
  linarith

private theorem fair_copy (G : Graph (Fin n)) (a : Fin n) :
    ∃ (M : Model G (fun _ => Fin 2)) (x : Fin 2 → Vec n 2),
      (∀ i, Reach G a i → x 0 i ≠ x 1 i) ∧
      ∀ b, (15 / 32 : ℝ) < M.joint (x b) := by
  classical
  let U := fun i => Reach G a i
  have step (i : Fin n) (hi : U i ∧ i ≠ a) : ∃ p ∈ G i, U p := by
    rcases hi.1.cases_tail with h | ⟨p, hp, he⟩
    · exact (hi.2 h).elim
    exact ⟨p, he, hp⟩
  let x (b : Fin 2) (i : Fin n) := if U i then b else 0
  let prediction (i : Fin n) (z : Vec n 2) :=
    if hi : U i ∧ i ≠ a then z (step i hi).choose else 0
  obtain ⟨q,hq,hq1,hlarge⟩ := enough_mass n
  let M : Model G (fun _ => Fin 2) := {
    cpt := fun i z v => if i = a then 1/2 else (if v = prediction i z then q else 0) + (1-q)/2
    local_ := by
      intro i z w e
      have h : prediction i z = prediction i w := by
        unfold prediction
        split
        next hi => exact e _ (step _ hi).choose_spec.1
        · rfl
      rw [h]
    pos := by intros; split_ifs <;> linarith
    norm := by
      intro i z
      by_cases h : i = a
      · norm_num [h]
      simp only [ite_eq_right h]
      rw [sum_add_distrib]
      simp
      ring
  }
  refine ⟨M,x,fun i hi => by simp [x,show U i from hi],?_⟩
  intro b
  have hi : M.cpt a (x b) (x b a) = 1 / 2 := by simp [M]
  rw [Model.joint,← mul_prod_erase _ _ (mem_univ a),hi,erase_eq]
  rw [show (15 / 32 : ℝ) = 1 / 2 * (15/16) by norm_num]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply (hlarge (univ \ {a} : Finset (Fin n)).card
    (by simpa using card_le_univ (univ \ {a} : Finset (Fin n)))).trans_le
  rw [← prod_const]
  refine prod_le_prod₀ (fun _ _ => hq.le) fun i hi => ?_
  have ne : i ≠ a := by simpa using hi
  have e : prediction i (x b) = x b i := by
    by_cases h : U i
    · simp [prediction,x,h,ne,(step i ⟨h,ne⟩).choose_spec.2]
    simp [prediction,x,h]
  simp only [M,ite_eq_right ne,e,ite_true]
  linarith

-- After cutting the arrows out of t, no single source may feed all
-- three of t, y and a member of A.
private theorem no_common_source (hG : Acyclic G) (hr : t ≠ y ∧ t ∉ B ∧ y ∉ B)
    (hv : Pass G t y B) (s : Fin n) :
    let H := under G {t}
    ¬ (s ∈ ancestors H {t} ∧ s ∈ ancestors H (B) ∧ s ∈ ancestors H {y}) := by
  classical
  dsimp only
  rintro ⟨ht, ha, hy⟩
  obtain ⟨hty,_,_⟩ := hr
  let A := B
  let H := under G {t}
  obtain ⟨a, haA, hpa⟩ := (mem_ancestors_iff_reaches _ _ _).mp ha
  have hsub : H.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hH : Acyclic H := by
    obtain ⟨rank, hrank⟩ := hG
    exact ⟨rank, fun i j hj => hrank i j (hsub i hj)⟩
  have htH (j : Fin n) : t ∉ H j := fun h => (mem_sdiff.mp h).2 (by simp)
  obtain ⟨M,x,diff,obs⟩ := fair_copy H s
  have hdt : x 0 t ≠ x 1 t :=
    diff t ((mem_ancestors_singleton_iff _ _ _).mp ht)
  have hda : x 0 a ≠ x 1 a :=
    diff a hpa
  have hdy : x 0 y ≠ x 1 y :=
    diff y ((mem_ancestors_singleton_iff _ _ _).mp hy)
  have hf (w : Vec n 2) : 0 ≤ M.joint w :=
    Finset.prod_nonneg fun i _ => (M.pos i w (w i)).le
  have hn : ∑ w, M.joint w = 1 := by
    rw [← M.doJoint_empty (x 0), M.sum_doJoint hH]
  have hA : (3 / 4 : ℝ) < cond M.joint A {t} (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (obs 1) (obs 0) (fun h => hdt (h t (by simp)))
  have hY : (3 / 4 : ℝ) < cond M.joint {y} A (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (obs 1) (obs 0) (fun h => hda (h a haA))
  have hformula : (9 / 16 : ℝ) < ∑ z ∈ off A (x 1), cond M.joint A {t} z * cond M.joint {y} A z := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (a := x 1) (f := fun w =>
      cond M.joint A {t} w * cond M.joint {y} A w) ?_ ?_)
    · have h := mul_lt_mul hA hY.le (by norm_num) (by linarith : 0 ≤ cond M.joint A {t} (x 1))
      linarith
    · intro w _
      have hnonneg (S D : Finset (Fin n)) : 0 ≤ cond M.joint S D w := by
        unfold cond
        exact div_nonneg (Finset.sum_nonneg fun v _ => hf v)
          (Finset.sum_nonneg fun v _ => hf v)
      exact mul_nonneg (hnonneg _ _) (hnonneg _ _)
    · simp [off]
  let z := Function.update (x 0) t (x 1 t)
  have hproduct : M.doJoint {t} (x 1) z =
      ∏ i ∈ univ \ {t}, M.cpt i (x 0) (x 0 i) := by
    unfold Model.doJoint
    rw [ite_eq_left (by simp [z])]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hit : i ≠ t := by simpa using hi
    have hlocal : M.cpt i z = M.cpt i (x 0) := by
      apply M.local_
      intro j hj
      apply Function.update_of_ne
      intro e
      subst j
      exact htH i hj
    rw [hlocal]
    exact congrArg (M.cpt i (x 0)) (Function.update_of_ne hit _ _)
  have hmass : (15 / 32 : ℝ) < M.doJoint {t} (x 1) z := by
    apply (obs 0).trans_le
    have hjoint : M.joint (x 0) = M.cpt t (x 0) (x 0 t) * M.doJoint {t} (x 1) z := by
      unfold Model.joint
      rw [hproduct, ← Finset.erase_eq]
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ t)).symm
    have hle : M.cpt t (x 0) (x 0 t) ≤ 1 := by
      rw [← M.norm t (x 0)]
      exact Finset.single_le_sum (fun v _ => (M.pos t (x 0) v).le) (Finset.mem_univ _)
    rw [hjoint]
    exact mul_le_of_le_one_left (M.doJoint_nonneg _ _ _) hle
  have heffect : M.effect t y (x 1) < 1 - (15 / 32 : ℝ) := by
    exact marginal_lt_of_outside (M.doJoint {t} (x 1)) (M.doJoint_nonneg _ _)
      (M.sum_doJoint hH _ _) {y} (x 1) z
      (fun h => hdy ((Function.update_of_ne hty.symm _ _).symm.trans (h y (by simp)))) hmass
  have hvalid := pass_anti hv hsub 2 M (x 1)
  change _ = M.effect t y (x 1) at hvalid
  linarith



private theorem pass_upstream (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hv : ∀ i ∈ A, Pass G t i B) (ht : t ∉ ancestors G B)
    (red : ∀ v ∈ B, ¬ dropB G t y v A (B \ {v})) : B = ∅ := by
  classical
  have hr (a) (ha : a ∈ A) : t ≠ a ∧ t ∉ B ∧ a ∉ B :=
    ⟨(ne_of_mem_of_not_mem ha ta).symm,tb,disjoint_left.mp ab ha⟩
  have no (i) (it' : Reach G i t) (ib : i ∈ ancestors G B) (a) (ha : a ∈ A) (ia : Reach G i a) :
      False := by
    obtain ⟨rank,le⟩ := hg
    apply no_common_source ⟨rank,le⟩ (hr a ha) (hv _ ha) i
    refine ⟨(mem_ancestors_singleton_iff _ _ _).mpr ?_,?_,
      (mem_ancestors_singleton_iff _ _ _).mpr ?_⟩
    · exact reach_under_of_rank le _ it' (fun u hu => Or.inl (by rw [mem_singleton.mp hu]))
    · obtain ⟨b,hb,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ib
      refine (mem_ancestors_iff_reaches _ _ _).mpr ⟨b,hb,reach_under_of_no_through _ p ?_⟩
      rintro u hu ⟨_,q⟩
      obtain rfl := mem_singleton.mp hu
      exact ht ((mem_ancestors_iff_reaches _ _ _).mpr ⟨b,hb,q⟩)
    · apply reach_under_of_no_through _ ia
      rintro u hu ⟨_,q⟩
      obtain rfl := mem_singleton.mp hu
      exact noForward ⟨rank,le⟩ (hr a ha).1 (hv _ ha) ht q
  have paths (b) (hb : b ∈ B) : Reach G b t ∨ ∃ a ∈ A, Reach G b a := by
    obtain ⟨r,le⟩ := hg
    let K := B.filter fun i => ¬ (Reach G i t ∨ ∃ a ∈ A, Reach G i a)
    by_contra hn
    obtain ⟨v,hk,hm⟩ := K.exists_max_image r ⟨b,mem_filter.mpr ⟨hb,hn⟩⟩
    obtain ⟨hv',hno⟩ := mem_filter.mp hk
    have sink (w) (he : w = t ∨ w ∈ A) : ∀ c ∈ ancestors G (insert w B), v ∉ G c := by
      intro c hc e
      obtain ⟨z,hz,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      have q : Reach G v z := p.head e
      rcases mem_insert.mp hz with rfl|hz
      · apply hno
        rcases he with rfl|h
        · exact Or.inl q
        · exact Or.inr ⟨_,h,q⟩
      apply (not_lt_of_ge (hm z _)) ((le c v e).trans_le (reach_rank le p))
      refine mem_filter.mpr ⟨hz,fun h => hno ?_⟩
      rcases h with h|⟨j,hj,f⟩
      · exact Or.inl (q.trans h)
      exact Or.inr ⟨j,hj,q.trans f⟩
    obtain ⟨p,_,ph,pt,pc⟩ := sink_contact hv' tb (sink t (Or.inl rfl))
      (fun e => red v hv' (.inr e))
    apply red _ hv'
    left
    apply sepOne ⟨r,le⟩
    intro i hi j hj
    obtain rfl := mem_singleton.mp hj
    by_contra hn
    obtain ⟨u,_,_,uy,uc⟩ := sink_contact hv' (disjoint_left.mp ab hi) (sink i (Or.inr hi)) hn
    apply no_color_bridge (hr _ hi) (hv _ hi) ((mem_ancestors_singleton_iff _ _ _).mpr pt) ph uy
    intro P hp hc
    apply uc P hc
    intro k hk ka
    by_contra hn
    apply pc (fun j => ¬ P j) (fun c h i hi ni j hj nj => not_congr (hc c h i hi ni j hj nj)) _ hp
    exact fun j hj ja hh => hn ((hc _ (seed_mem_ancestors _ _ hv') j
      (mem_insert_of_mem hj) ja k (mem_insert_of_mem hk) ka).mp hh)
  have toA (v) (hv' : v ∈ B) : ∃ a ∈ A, Reach G v a := by
    by_contra hn
    apply red _ hv'
    left

    apply DSep.symm
    let Q (i) := ∃ a ∈ A, Reach G i a
    apply sep_coloring (fun i => ¬ Q i) (by simpa [Q] using hn)
      (fun i hi h => h ⟨i,hi,.refl⟩)
    rw [union_comm {v},union_assoc,← insert_eq,← erase_eq,insert_erase hv']
    intro c hc i hi _ j hj _
    have e (k) (hk : k ∈ insert c (G c)) : Q k ↔ Q c := by
      rcases mem_insert.mp hk with rfl|e
      · rfl
      constructor
      · rintro ⟨a,ha,ka⟩
        obtain ⟨b,hb,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
        rcases mem_union.mp hb with hb|hb
        · exact ⟨b,hb,p⟩
        rcases paths b hb with q|⟨l,hl,q⟩
        · exact (no k ((p.trans q).head e) (anc_iff_reaches.mpr ⟨_,hb,p.head e⟩) a ha ka).elim
        exact ⟨l,hl,p.trans q⟩
      rintro ⟨a,ha,r⟩
      exact ⟨a,ha,r.head e⟩
    exact not_congr ((e i hi).trans (e j hj).symm)
  have d : DSep G {t} B ∅ := by
    apply marginal_sep
    intro i it ib
    obtain ⟨b,hb,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ib
    obtain ⟨a,ha,q⟩ := toA _ hb
    exact no _ it ib a ha (p.trans q)
  exact eq_empty_iff_forall_notMem.mpr fun b hb => red b hb (.inr (by
    simpa only [erase_eq,union_empty] using sepMove d hb))
theorem anyGroup    (hr : Binding R t y) (red : Reduced G t y (R 2) (R 3)) :
    ∃ N : Group3 G (insert t (R 2)) t y,
      (∀ a ∈ R 2, ∃ c ∈ N.H, a ∈ insert c (G c)) ∧
      (∀ c ∈ N.H, ∀ i ∈ G c, i ∉ insert t (R 2) → i ∈ N.H) ∧
      (t ∉ N.H → DSep (under G {t}) {y} {t} (R 2)) := by
  classical
  let A := insert t (R 2)
  let U := ancestors G (insert y A)
  let L (v : Fin n) := ∀ P : Fin n → Prop, P y →
    (∀ c ∈ U, ∀ j ∈ G c, j ∉ A → (P j ↔ P c)) → P v
  let H := univ.filter L
  have mem (v) : v ∈ H ↔ L v := by simp [H]
  have ym : y ∈ H := (mem _).mpr fun _ h _ => h
  have sub : H ⊆ U := by
    intro i hi
    refine (mem _).mp hi (fun i => i ∈ U) (seed_mem_ancestors _ _ (mem_insert_self _ _)) ?_
    exact fun _ hc _ e _ => iff_of_true (ancestors_parent_closed _ _ hc e) hc
  have edge {c j} (hu : c ∈ U) (e : j ∈ G c) (nj : j ∉ A) : j ∈ H ↔ c ∈ H := by
    rw [mem,mem]
    exact ⟨fun l P hy h => (h c hu j e nj).mp (l P hy h),
      fun l P hy h => (h c hu j e nj).mpr (l P hy h)⟩
  let E := (univ : Finset (Fin n × Fin n)).filter fun e =>
    e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  have em (i j) : (i,j) ∈ E ↔ j ∈ H ∧ i ∉ A ∧ i ∈ G j := by simp [E]

  obtain ⟨ty,ta,_,ya,_,_⟩ := apart hr
  have yA : y ∉ A := by simp [A,Ne.symm ty,ya]
  have out (i) (hi : i ∈ H) (ni : i ∉ A) (ny : i ≠ y) : ∃ j, (i,j) ∈ E := by
    obtain ⟨d,hd,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp (sub hi)
    rcases q.cases_head with rfl | ⟨j,e,r⟩
    · exact ((mem_insert.mp hd).elim ny ni).elim
    have uj := (mem_ancestors_iff_reaches _ _ _).mpr ⟨d,hd,r⟩
    exact ⟨j,(em i j).mpr ⟨(edge uj e ni).mp hi,ni,e⟩⟩
  have conn (S : Finset (Fin n)) (ss : S ⊆ H) (sy : y ∈ S)
      (he : ∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S) : S = H := by
    refine Subset.antisymm ss ?_
    intro v hv
    apply (mem _).mp hv (fun i => i ∈ S) sy
    intro c hc j e nj
    by_cases h : c ∈ H
    · exact he (j,c) ((em _ _).mpr ⟨h,nj,e⟩)
    exact iff_of_false (fun h' => h ((edge hc e nj).mp (ss h'))) fun h' => h (ss h')
  let N : Group3 G A t y := {
    H := H, E := E, start := ym, exit := out, connected := conn
    edge := by
      rintro ⟨i,j⟩ he
      obtain ⟨hj,ni,e⟩ := (em _ _).mp he
      exact ⟨(edge (sub hj) e ni).mpr hj,hj,ni,e⟩
  }

  have cover (a) (ha : a ∈ A) (bad : ¬ DSep G {y} {a} (A \ {a})) :
      ∃ c ∈ N.H, a ∈ insert c (G c) := by
    by_contra hn
    apply bad
    have hu : {y} ∪ {a} ∪ (A \ {a}) = insert y A := by
      rw [union_assoc, ← insert_eq, ← insert_eq, ← erase_eq, insert_erase ha]
    apply sep_coloring (fun i => i ∈ H ∧ i ∉ A)
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact ⟨ym,yA⟩
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact fun h => h.2 ha
    rw [hu]
    intro c hc i hi ni j hj nj
    have prop (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A \ {a}) :
        (k ∈ H ∧ k ∉ A) ↔ c ∈ H := by
      have ne (h : c ∈ H) : k ∉ A := by
        intro m
        have e : k = a := by_contra fun h => nk (mem_sdiff.mpr ⟨m,by simp [h]⟩)
        exact hn ⟨c,h,e ▸ hk⟩
      rcases mem_insert.mp hk with rfl|e
      · exact ⟨And.left,fun h => ⟨h,ne h⟩⟩
      exact ⟨fun h => (edge hc e h.2).mp h.1,fun h => ⟨(edge hc e (ne h)).mpr h,ne h⟩⟩
    exact (prop i hi ni).trans (prop j hj nj).symm
  refine ⟨N,?_,fun c hc i e ni => (edge (sub hc) e ni).mpr hc,?_⟩
  · intro a ha
    have ne := ne_of_mem_of_not_mem ha ta
    apply cover _ (mem_insert_of_mem ha)

    rw [show A \ {a} = insert t (R 2 \ {a}) by ext; simp [A]; grind]
    exact (red.1 _ ha).1
  intro nt
  apply sep_coloring (fun i => i ∈ H) (by simpa using ym) (by simpa using nt)
  rw [union_assoc, singleton_union, singleton_union]
  intro c hc i hi ni j hj nj
  have cu : c ∈ U := by
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
    exact anc_iff_reaches.mpr ⟨v,hv,reaches_sub (sub_under _ _) p⟩
  have step (k) (hk : k ∈ insert c (under G {t} c)) (nk : k ∉ R 2) : k ∈ H ↔ c ∈ H := by
    rcases mem_insert.mp hk with rfl|e
    · rfl
    exact edge cu (mem_sdiff.mp e).1 (by simp [A,nk,show k ≠ t by simpa using (mem_sdiff.mp e).2])
  exact (step _ hi ni).trans (step _ hj nj).symm

end Alternatives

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
      have e := markov hg M (sepPart he (singleton_subset_iff.mpr hj)) w
      have a := markov hg M hv w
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
  split_ifs <;> simp only [Model.joint,tensor,prod_mul_distrib,mul_zero,zero_mul] <;> first | rfl | tauto | ring

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

def Reads (L : Finset ι) (f : (ι → V) → ℝ) := ∀ w z, (∀ i ∈ L, w i = z i) → f w = f z

theorem Reads.mono {f : (ι → V) → ℝ} (h : Reads L f) (hs : L ⊆ X) :
    Reads X f := fun w z e => h w z fun i hi => e _ (hs hi)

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

def modify (D : Device G L V) (hm : m ∉ L) (hp : G m ⊆ L)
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

theorem readLocal (hi : i ∈ L) (a : V → ℝ) : Reads L (fun w => a (w i)) :=
  fun _ _ e => congrArg a (e _ hi)

theorem readsMul {a b : (ι → V) → ℝ} (ha : Reads L a) (hb : Reads L b) :
    Reads L (fun w => a w * b w) := fun z w e => congrArg₂ (· * ·) (ha z w e) (hb z w e)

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

theorem oppLocal (f : V → ℝ) (g : W → ℝ) (hp : p ∈ G m) (hq : q ∈ G m) :
    Reads (G m) (opp f g p q) := fun z w e => by simp [opp,e _ hp,e _ hq]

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
  fun i hi j hj u => h _ hj _ hi (reverse u)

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
      exact markov hg M hs.symm _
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

theorem scaleBound {f : (ι → V) → ℝ} (hf : ∀ w, |f w| ≤ 2) (s : ℝ)
    (hs : 0 ≤ s) (he : s ≤ 2) (w : ι → V) : |scaling s * f w| < 1 := by
  rw [abs_mul,abs_of_nonneg (show 0 ≤ scaling s by unfold scaling; linarith)]
  unfold scaling
  nlinarith [hf w,abs_nonneg (f w)]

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
theorem splitScalar (m p r a b c d s : ℝ) (hs : r*r = 1) (hp : p ≠ 0)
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
    (f g : (ι → V) → ℝ) (x : ι → V) (z : ι → V) (u : V) (s : ℝ) :=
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
    (hb : ∀ w, |f w| ≤ 2) (g : V → ℝ) (hg : Good g) (x : ι → V) (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 2),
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
  · rename_i hw; simp [hw]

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
    (hp : G m ⊆ L) (hn : m ∉ B) (ht : m ≠ t) (hy : y ∈ L)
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
  have h := markov hg M (hs i hi) (nil _)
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
        have q := markov hg (fair G) old (nil _)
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

section
open Binary Signed
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y m : Fin n}
variable {B : Finset (Fin n)}

theorem adjustDesc (hg : Acyclic G) (h : Adjust G B t y) (hy : y ∉ B) (ht : t ∉ B)
    (hyt : y ≠ t) (p : t ∈ ancestors G B) :
    ∃ m ∈ B, Reaches G t m ∧
      (DSep G {t} {m} (B.erase m) ∨ DSep G {m} {y} (B.erase m ∪ {t})) := by
  classical
  obtain ⟨b,hb,w⟩ := anc_iff_reaches.mp p
  let U := B.filter (Reaches G t)
  obtain ⟨r,hr⟩ := hg
  have hg : Acyclic G := ⟨r,hr⟩
  obtain ⟨d,hd,mx⟩ := U.exists_max_image r ⟨b,mem_filter.mpr ⟨hb,w⟩⟩
  obtain ⟨db,td⟩ := mem_filter.mp hd
  have dt : d ≠ t := fun e => ht (e ▸ db)
  refine ⟨d,db,td,adjustLeaf hg (by rwa [insert_erase db]) (by rwa [insert_erase db]) hyt
    (notMem_erase _ _) dt (fun e => ht (mem_of_mem_erase e)) ?_⟩
  intro i hi he
  obtain ⟨j,hj,u⟩ := anc_iff_reaches.mp hi
  have z : r d < r j := (hr _ _ he).trans_le (rank_le_reaches hr u)
  rcases mem_union.mp hj with e|e
  · rcases mem_union.mp e with e|e
    · obtain rfl := mem_singleton.mp e
      exact (lt_irrefl _ z)
    · obtain rfl := mem_singleton.mp e
      exact noThrough hg h ht hyt hy db td (u.head he)
  · rcases mem_union.mp e with e|e
    · exact z.not_ge (mx _ (mem_filter.mpr ⟨mem_of_mem_erase e,td.trans (u.head he)⟩))
    · obtain rfl := mem_singleton.mp e
      exact z.not_ge (rank_le_reaches hr td)


end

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

section Finale
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B J : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}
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

private theorem do_sink (hG : Acyclic G) (M : Model G (fun _ => Fin m))
    (nt : a ∉ ancestors G (A.erase a)) (w : Vec n m) :
    marg (M.doJoint {a} w) A w = marg M.joint (A.erase a) w := by
  rw [← marg_no_source hG M nt]
  rw [marg,sum_filter,marg,sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases eq : z a = w a
  · have c : (∀ j ∈ A,z j = w j) ↔ (∀ j ∈ A.erase a,z j = w j) := by
      exact ⟨fun h j hj => h j (mem_of_mem_erase hj),fun h j hj => by
        by_cases ja : j = a
        · rwa [ja]
        exact h _ (mem_erase.mpr ⟨ja,hj⟩)⟩
    split_ifs <;> first | rfl | tauto
  simp [Model.doJoint,eq]

private theorem screened (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (d : DSep G (R 2) {t} (R 3)) : H n G R := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have h : DSep (under G {t}) {t} {y} ∅ := by
    apply noObsBias hg ty.symm
    intro M x
    rw [← hv (fun _ => 2) M x,eval_score hr,score,splitSum ab]
    symm
    refine Eq.trans ?_ (total M (disjoint_singleton_right.mpr ya) (disjoint_singleton_right.mpr ta) x)
    refine sum_congr rfl fun z _ => ?_
    rw [union_comm (R 2) {t},singleton_union]
    have e := total M ab.symm (disjoint_singleton_right.mpr tb) z
    rw [union_comm (R 3) {t}] at e
    simp only [markov hg M d] at e
    rw [← e,sum_mul]
    refine sum_congr rfl fun w hw => ?_
    have u := cond_congr M.joint {y} (insert t (R 2)) (fixed_off
      (disjoint_union_right.mpr ⟨disjoint_singleton_right.mpr yb,
        disjoint_insert_right.mpr ⟨tb,ab.symm⟩⟩) hw)
    rw [u,← mul_assoc,mul_comm (cond M.joint (R 2) _ _)]
  apply GraphCond.Pruned.base
  left
  simp [Crit.sets,C,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome]
  exact .inr (.inl ⟨d,h.symm⟩)

private theorem noB (hr : Binding R t y) (hb : R 3 = ∅)
    (ht : t ∉ ancestors G (R 2)) (d : DSep (under G {t}) {y} {t} (R 2)) :
    H n G R := by
  have h : DSep (bar G {t}) {t} (R 2) ∅ := by
    apply marginal_sep
    intro i p h
    have e := root_source (G := bar G {t}) (by simp [bar]) p
    subst i
    obtain ⟨a,ha,f⟩ := anc_iff_reaches.mp h
    have sub : (bar G {t}).Sub G := by intro c; unfold bar; split; exact empty_subset _; exact Subset.rfl
    exact ht (anc_iff_reaches.mpr ⟨_,ha,reaches_sub sub f⟩)
  apply GraphCond.Pruned.base
  left
  simp [Crit.sets,C,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome]
  exact .inr (.inr (.inl ⟨d,h.symm,hb.symm ▸ sepEmpty _ _ _⟩))

private theorem adjustOfEmpty (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hb : R 3 = ∅) :
    Adjustment.Signed.Adjust G (R 2) t y := by
  intro V inst dec M x
  let L : SetFormula (Fin n) := .sum (R 2) (.mul (.prob (R 2) ∅) (.prob {y} (R 2 ∪ {t})))
  have h : SetFormula.Valid G (fun _ => Fin (Fintype.card V)) L t y := by
    intro N w
    rw [← hv _ N w,eval_score hr,score,hb,union_empty]
    simp only [L,SetFormula.eval_sum,SetFormula.eval_mul,SetFormula.eval_prob]
    refine sum_congr rfl fun z _ => ?_
    rw [union_comm (R 2) {t},singleton_union,show cond N.joint ∅ {t} z = 1 by
      simp [cond,div_self (marg_ne N {t} z)],one_mul]
  have e := Relay.changeValid (fun _ => Fintype.equivFin V) h M x
  simp only [SetFormula.eval_sum,SetFormula.eval_mul,SetFormula.eval_prob] at e
  refine Eq.trans ?_ e
  refine sum_congr rfl fun z _ => ?_
  have k : marg M.joint ∅ z = 1 := by rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint hg]
  simp only [cond,union_empty,k,div_one]

private theorem noDescEmpty (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (hb : R 3 = ∅) : t ∉ ancestors G (R 2) := by
  obtain ⟨ty,ta,_,ya,_,_⟩ := apart hr
  intro h
  obtain ⟨i,hi,_,e|e⟩ := Adjustment.adjustDesc hg (adjustOfEmpty hg hr hv hb) ya ta ty.symm h
  · exact (red.1 i hi).2 ⟨by rw [hb]; exact (sepEmpty _ _ _).symm,by rwa [erase_eq] at e⟩
  rw [union_comm,singleton_union,erase_eq] at e
  exact (red.1 i hi).1 e.symm

private theorem leafCut (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (ha : a ∈ A) (ah : a ∈ J) (mu : Silent G J A B t a) (st : Stable3 G A B t a)
    (cl : ∀ c ∈ J, ∀ i ∈ G c, i ∉ insert t A → i ∈ J) (ht : t ∈ J) :
    ¬ Reach G a t := by
  intro p
  obtain ⟨r,le⟩ := hg
  have q := reach_under_of_rank le {t} p (fun i hi => Or.inl (by rw [mem_singleton.mp hi]))
  have kill : ∀ v, Reach (under G {t}) a v → v ∈ J → a ≠ v → False := by
    intro v f
    induction f with
    | refl => exact fun _ h => h rfl
    | @tail w v f e ih =>
      intro h _
      obtain ⟨e,nt⟩ := mem_sdiff.mp e
      have ne : a ≠ w := by rintro rfl; exact silent_leaf ⟨r,le⟩ ta tb ab ah mu v h e
      refine ih (cl v h w e ?_) ne
      intro hw
      rcases mem_insert.mp hw with hw|hw
      · exact nt (mem_singleton.mpr hw)
      exact ne (sink3 ⟨r,le⟩ ta ab ha tb st hw f)
  exact kill _ q ht (ne_of_mem_of_not_mem ha ta)

private theorem noSourceStable (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ A) (st : Stable3 G A B t a) (nt : ¬ Reach G a t) :
    a ∉ ancestors G ((insert t A).erase a) := by
  intro h
  obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp h
  obtain ⟨ne,hj⟩ := mem_erase.mp hj
  rcases mem_insert.mp hj with rfl|hj
  · exact nt p
  exact ne (sink3 hg ta ab ha tb st hj (reach_under_of_no_through {t} p (by
    rintro i hi ⟨u,_⟩
    obtain rfl := mem_singleton.mp hi
    exact nt u))).symm

private theorem adjPositive (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n)) (t : Fin n)
    (z : Vec n m) : 0 < adjusted M A B t z := by
  have p (X Y) (w : Vec n m) : 0 < cond M.joint X Y w :=
    div_pos (positive_margin M _ _) (positive_margin M _ _)
  exact sum_pos (fun _ _ => mul_pos (p _ _ _) (p _ _ _))
    ⟨z,by simp [off]⟩

private theorem stableSep (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (ha : a ∈ A) (st : Stable3 G A B t a) (nt : ¬ Reach G a t)
    (d : DSep G B {a} (A \ {a})) : DSep G {t} {a} (A \ {a}) := by
  rw [← erase_eq] at d ⊢
  let z := Binary.nil (Fin n)
  let u := Function.update z a 1
  refine Binary.distinguish hg ta ha (z := u) (by simp [u]) ?_
  intro M
  have at' := ne_of_mem_of_not_mem ha ta
  have nb := disjoint_left.mp ab ha
  have ns := noSourceStable hg ta tb ab ha st nt
  let S := A.erase a
  have fac (w : Vec n 2) : adjusted M A B t w =
      cond M.joint {a} S w * adjusted M S B t w := by
    rw [adjusted,adjusted,mul_sum]
    refine sum_congr rfl fun v h => ?_
    have e := chain M S B a v
    rw [show insert a S = A from insert_erase ha, union_comm S B,markov hg M d.symm] at e
    have eq : cond M.joint {a} S v = cond M.joint {a} S w :=
      cond_congr _ _ _ (fixed_off (by simpa [S,ha] using ab.symm) h)
    rw [e,eq,mul_assoc]
  have iden (w : Vec n 2) :
      ratio3 M A B t a w * cond M.joint {t} A w =
        adjusted M S B t w * marg M.joint ((insert t A).erase a) w / marg M.joint S w := by
    rw [ratio3,do_sink hg M ns,fac,cond,cond,singleton_union,singleton_union,
      show insert a S = A from insert_erase ha]
    have h1 := massPos M A w
    have h2 := massPos M (insert t A) w
    have h3 := massPos M S w
    rw [mul_assoc _ (_ / _) (_ / _),div_mul_div_cancel₀ h2,mul_comm (_ / _) (adjusted _ _ _ _ _),
      mul_assoc,mul_comm (_ / _) (_ / _),div_mul_div_cancel₀ h1,mul_div_assoc]
  have eq : adjusted M S B t u = adjusted M S B t z := by
    unfold adjusted u
    rw [Adjustment.Signed.offUpdate nb]
    refine sum_congr rfl fun w _ => ?_
    have eq (U V : Finset (Fin n)) (h : a ∉ U ∪ V) :
        cond M.joint U V (Function.update w a 1) = cond M.joint U V w :=
      cond_congr _ _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi h) _ _
    rw [eq S B (by simp [S,nb]),eq B {t} (by simp [nb,at'])]
  have mg (U : Finset (Fin n)) (h : a ∉ U) : marg M.joint U u = marg M.joint U z :=
    marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi h) _ _
  have q := iden u
  rw [eq,mg _ (notMem_erase _ _),mg S (notMem_erase _ _),← iden z,
    ← st 2 M z u (fun i h => Function.update_of_ne h _ _)] at q
  have hp : 0 < ratio3 M A B t a z :=
    mul_pos (adjPositive M _ _ _ _) (div_pos (M.marg_doJoint_pos _ _ _) (positive_margin M _ _))
  exact mul_left_cancel₀ hp.ne' q.symm

private theorem allTested (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (N : Group3 G (insert t (R 2)) t y)
    (cov : ∀ a ∈ R 2, ∃ c ∈ N.H, a ∈ insert c (G c))
    (sep : t ∉ N.H → DSep (under G {t}) {y} {t} (R 2))
    (hn : ¬ ∃ a ∈ N.H ∩ R 2, Silent G N.H (R 2) (R 3) t a) :
    H n G R := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  have nt : t ∉ N.H := fun h => hn (hasSilent hg hr hv N h)
  push Not at hn
  have pass (a) (ha : a ∈ R 2) := passOfTensor hg hr hv N nt cov hn ha
  by_cases dt : t ∈ ancestors G (R 3)
  · exact screened hg hr hv (pass_active hg ta tb ab pass dt)
  refine noB hr (pass_upstream hg ta tb ab pass dt red.2) ?_ (sep nt)
  intro p
  obtain ⟨a,ha,q⟩ := anc_iff_reaches.mp p
  exact noForward hg (ne_of_mem_of_not_mem ha ta).symm (pass _ ha) dt q

private theorem reducedEmpty (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (hb : R 3 = ∅) :
    H n G R := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  obtain ⟨N,cov,cl,sep⟩ := anyGroup hr red
  apply noB hr hb (noDescEmpty hg hr hv red hb)
  apply sep
  intro ht
  obtain ⟨a,ha,mu⟩ := hasSilent hg hr hv N ht
  obtain ⟨ah,ha⟩ := mem_inter.mp ha
  have st := silent_stable hg ta tb ab cov ah ha mu
  have nt := leafCut hg ta tb ab ha ah mu st cl ht
  have d : DSep G (R 3) {a} (R 2 \ {a}) := by rw [hb]; exact (sepEmpty _ _ _).symm
  exact (red.1 _ ha).2 ⟨d,stableSep hg ta tb ab ha st nt d⟩

theorem necessary_emptyB (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hb : R 3 = ∅) : H n G R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply GraphCond.Pruned.step R i v hin hd
      refine ih _ ((size_remove i v hin).trans_eq hm) (removed hr i v) ?_ ?_ rfl
      · intro card M x
        rw [← removal_preserves hg hr i v hin hd, hv card M x]
      · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · simpa [remove] using hb
        · change v ∈ R 3 at hin
          simp [hb] at hin
    · refine reducedEmpty hg hr hv ⟨?_,?_⟩ hb
      · intro v h
        exact not_or.mp (fun hh => rem ⟨0,v,h,(dropA_iff G hr v).mpr hh⟩)
      · simp [hb]

end Finale

namespace Pole
variable {n m : ℕ} {G : Graph (Fin n)} {t y a d : Fin n} {A B J X Z : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}
private abbrev Tables (n m : ℕ) := Fin n → (Fin n → Fin m) → Fin m → ℝ

private def LocalTables (G : Graph (Fin n)) (P : Tables n m) : Prop :=
  ∀ i w w', (∀ j ∈ G i, w j = w' j) → P i w = P i w'

private noncomputable def law (P : Tables n m) (w : Fin n → Fin m) : ℝ := ∏ i, P i w (w i)

-- Polynomial inequalities which can be witnessed separately can also
-- be witnessed simultaneously, including by strictly positive tables.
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


private theorem normal_law {P : Tables n m} (hn : Normal G P)
    {x : Vec n m} (hx : 0 < law P x) (S : Finset (Fin n)) :
    0 < marg (law P) S x :=
  marg_pos (fun w => prod_nonneg fun i _ => hn.2.1 i w _) S hx

private theorem distinct_color (hm : 3 ≤ m) (x y : Fin m) :
    ∃ d : Fin m, d ≠ x ∧ d ≠ y := by
  by_contra hn
  have su : univ ⊆ ({x,y} : Finset (Fin m)) := by
    intro d _
    by_cases h : d = x
    · simp [h]
    exact mem_insert_of_mem (mem_singleton.mpr (by_contra fun e => hn ⟨d,h,e⟩))
  have h := (card_le_card su).trans (card_insert_le x {y})
  simp only [card_univ,Fintype.card_fin,card_singleton] at h
  omega

private theorem single_pole {ι : Type} [DecidableEq ι] (S : Finset ι)
    (f g : ι → ℝ → ℝ) (hf : ∀ i, Pol (f i)) (hg : ∀ i, Pol (g i))
    (hn : ∀ i ∈ S, ∀ z, 0 < z → z < 1 → g i z ≠ 0)
    (h : ∀ z, 0 < z → z < 1 → ∑ i ∈ S, f i z / g i z = 0)
    (i : ι) (hi : i ∈ S) (b : ℝ) (hb : g i b = 0)
    (he : ∀ j ∈ S.erase i, g j b ≠ 0) : f i b = 0 := by
  let F (z : ℝ) := ∑ j ∈ S, f j z * ∏ k ∈ S.erase j, g k z
  have hp : Pol F := pol_sum S (fun j x => f j x * ∏ k ∈ S.erase j, g k x)
    (fun j => pol_mul (hf j) (pol_prod _ _ hg))
  have hh : F b = 0 := by
    refine pol_zero hp ?_ b
    intro z hz hz'
    have q := congrArg (· * (∏ j ∈ S, g j z)) (h z hz hz')
    rw [sum_mul,zero_mul] at q
    refine Eq.trans (sum_congr rfl ?_) q
    intro j hj
    rw [← mul_prod_erase _ _ hj, ← mul_assoc, div_mul_cancel₀ _ (hn j hj z hz hz')]
  unfold F at hh
  rw [sum_eq_single_of_mem i hi] at hh
  · exact (mul_eq_zero.mp hh).resolve_right (prod_ne_zero_iff.mpr he)
  intro j _ ne
  rw [prod_eq_zero (mem_erase.mpr ⟨ne.symm,hi⟩) hb,mul_zero]

private noncomputable def skipLaw (a : Fin n) (Q : Tables n m) (w : Vec n m) :=
  ∏ i ∈ univ.erase a, Q i w (w i)

theorem skip_eq (M : Model G (fun _ => Fin m)) (ha : a ∈ A) (w : Vec n m) :
    marg (skipLaw a M.cpt) A w = marg (M.doJoint {a} w) A w := by
  rw [marg_eq_agree,marg_eq_agree]
  apply sum_congr rfl
  intro z hz
  have e := mem_agree.mp hz a ha
  simp [skipLaw, Model.doJoint,e,← erase_eq]

private theorem skip_alg (a : Fin n) (S : Finset (Fin n)) (x : Vec n m) :
    Algebraic (fun P => marg (skipLaw a P) S x) := by
  intro P Q
  apply pol_sum _ (fun w s => skipLaw a (segment P Q s) w)
  intro w
  apply pol_prod _ (fun i s => segment P Q s i w (w i))
  intro i
  refine ⟨1,fun _ => ⟨_,deg_const 0 (Q i w (w i) - P i w (w i)),?_⟩⟩
  intro s; unfold segment; ring

private def Safe (K : Graph (Fin n)) (d : Fin n) (X Z : Finset (Fin n)) : Prop :=
  ∃ P : Fin n → Prop, (∀ i ∈ X, P i) ∧
    (∀ c ∈ ancestors K (X ∪ Z), ∀ i ∈ insert c (K c), i ∉ Z →
      ∀ j ∈ insert c (K c), j ∉ Z → (P i ↔ P j)) ∧
    (d ∈ ancestors K (X ∪ Z) → ∀ i ∈ insert d (K d), i ∉ Z → ¬ P i)

private def Twin (d : Fin n) (P Q : Tables n m) :=
    ∀ i, i ≠ d → P i = Q i

private theorem pairedSupport {j : Fin n} (h : ¬ Safe G j X Z)
    (x u d : Vec n m) (dv : ∀ i, d i ≠ x i ∧ d i ≠ u i)
    (dif : ∀ i ∉ Z, x i ≠ u i) :
    ∃ P Q : Tables n m, Normal G P ∧ Normal G Q ∧ Twin j P Q ∧
      0 < law P x ∧ 0 < law Q u ∧
      (j ∉ Z → ∀ w, Q j w (x j) = 0) ∧
      ∀ w, (∀ i ∈ X, w i = x i) →
        (∀ i ∈ Z, w i = x i ∨ w i = u i) →
        marg (law Q) (X ∪ Z) w = 0 := by
  classical
  let ok (b : Bool) (i : Fin n) (w : Vec n m) (v : Fin m) :=
    v = d i ∨ ((b = true ∨ i ≠ j) ∧ v = x i ∧ ∀ j ∈ G i, w j = x j) ∨
      (v = u i ∧ ∀ j ∈ G i, w j = u j)
  let f (b : Bool) (i w v) : ℝ := if ok b i w v then 1 else 0
  let c (b : Bool) (i w) := ∑ v, f b i w v
  let P (b : Bool) : Tables n m := fun i w v => f b i w v / c b i w
  have nn (b i w v) : 0 ≤ f b i w v := by unfold f; split <;> simp
  have cp (b i w) : 0 < c b i w := by
    apply lt_of_lt_of_le _ (single_le_sum (f := f b i w) (fun _ _ => nn _ _ _ _) (mem_univ (d i)))
    simp [f,ok]
  have norm (b) : Normal G (P b) := by
    refine ⟨?_,fun i w v => div_nonneg (nn _ _ _ _) (cp _ _ _).le,?_⟩
    · intro i w z he
      have e : f b i w = f b i z := by
        funext v
        have eq (s : Vec n m) : (∀ j ∈ G i, w j = s j) ↔ (∀ j ∈ G i, z j = s j) :=
          forall₂_congr fun j hj => by rw [he j hj]
        simp only [f,ok,eq]
      funext v
      simp only [P,c,e]
    · intro i z
      simp only [P,← sum_div]
      exact div_self (cp _ _ _).ne'
  have pos (b w) (h : ∀ i, ok b i w (w i)) : 0 < law (P b) w :=
    prod_pos fun i _ => div_pos (by simp [f,h]) (cp _ _ _)
  refine ⟨P true,P false,norm _,norm _,?_,pos _ x (fun i => Or.inr (Or.inl ⟨Or.inl rfl,rfl,fun _ _ => rfl⟩)),
    pos _ u (fun i => Or.inr (Or.inr ⟨rfl,fun _ _ => rfl⟩)),?_,?_⟩
  · intro i ne
    funext z v
    simp [P,c,f,ok,ne]
  · intro hj w; simp [P,f,ok,(dv j).1.symm,dif j hj]
  intro w hx hz
  rw [marg_eq_agree]
  refine sum_eq_zero fun v hv => ?_
  have vw := mem_agree.mp hv
  have xx (i) (hi : i ∈ X) := (vw i (mem_union_left _ hi)).trans (hx i hi)
  by_contra hn
  have fits (i) : ok false i v (v i) := by
    by_contra he
    exact hn (prod_eq_zero (mem_univ i) (by simp [P,f,he]))
  have nd : ∀ i ∈ ancestors G (X ∪ Z), v i ≠ d i := by
    apply back_prop
    · intro i hi
      rcases mem_union.mp hi with h|h
      · rw [xx i h]; exact (dv i).1.symm
      rw [vw i (mem_union_right _ h)]
      exact (hz i h).elim (fun e => e.symm ▸ (dv i).1.symm) (fun e => e.symm ▸ (dv i).2.symm)
    intro i hi j hj
    rcases (fits i).resolve_left hi with h|h
    · rw [h.2.2 _ hj]; exact (dv j).1.symm
    rw [h.2 _ hj]; exact (dv j).2.symm
  apply h
  refine ⟨(fun i => i ∈ X ∨ (i ∉ Z ∧ v i = x i)), fun i hi => .inl hi, ?_, ?_⟩
  case refine_2 =>
    intro hj i hi ni pi
    have e := (fits j).resolve_left (nd j hj)
    have z := e.resolve_left (by simp)
    have u' : v i = u i := (mem_insert.mp hi).elim (fun e => e.symm ▸ z.1) (z.2 i)
    exact dif i ni ((pi.elim (xx i) And.right).symm.trans u')
  intro c hc i hi ni j hj nj
  have step (k) (_hk : k ∈ insert c (G c)) (nk : k ∉ Z) :
      (k ∈ X ∨ (k ∉ Z ∧ v k = x k)) ↔ v k = x k :=
    ⟨fun e => e.elim (xx k) And.right,fun e => Or.inr ⟨nk,e⟩⟩
  dsimp only
  rw [step i hi ni,step j hj nj]
  have all (s : Vec n m) (h : v c = s c ∧ ∀ j ∈ G c, v j = s j) :
      ∀ k ∈ insert c (G c), v k = s k := by
    intro k hk
    rcases mem_insert.mp hk with rfl|e
    · exact h.1
    exact h.2 k e
  rcases (fits c).resolve_left (nd _ hc) with h|h
  · exact iff_of_true (all _ h.2 _ hi) (all _ h.2 _ hj)
  rw [all _ h _ hi,all _ h _ hj]
  exact iff_of_false (dif i ni).symm (dif j nj).symm



private def DuoAlg (f : Tables n m → Tables n m → ℝ) :=
  ∀ P Q U V, Pol (fun s => f (segment P U s) (segment Q V s))

private theorem duoLeft (S : Finset (Fin n)) (x : Vec n m) :
    DuoAlg (fun P _ => marg (law P) S x) := fun _ _ _ _ => alg_margin _ _ _ _
private theorem duoRight (S : Finset (Fin n)) (x : Vec n m) :
    DuoAlg (fun _ Q => marg (law Q) S x) := fun _ _ _ _ => alg_margin _ _ _ _
private theorem duoMul {f g : Tables n m → Tables n m → ℝ} (hf : DuoAlg f) (hg : DuoAlg g) :
    DuoAlg (fun P Q => f P Q * g P Q) := fun _ _ _ _ => pol_mul (hf _ _ _ _) (hg _ _ _ _)
private theorem duoSub {f g : Tables n m → Tables n m → ℝ} (hf : DuoAlg f) (hg : DuoAlg g) :
    DuoAlg (fun P Q => f P Q - g P Q) := by
  intro P Q U V
  simpa only [neg_one_mul,sub_eq_add_neg] using
    pol_add (hf P Q U V) (pol_mul (show Pol (fun _ => -1) from ⟨0,deg_const 0 _⟩) (hg P Q U V))

private theorem duoExists (hm : 0 < m) {ι : Type} (S : Finset ι)
    (f : ι → Tables n m → Tables n m → ℝ) (hf : ∀ i, DuoAlg (f i))
    (wit : ∀ i ∈ S, ∃ P Q, Normal G P ∧ Normal G Q ∧ Twin d P Q ∧ f i P Q ≠ 0) :
    ∃ M N : Model G (fun _ => Fin m), Twin d M.cpt N.cpt ∧ ∀ i ∈ S, f i M.cpt N.cpt ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨M,_⟩ := algebraic_exists (G := G) hm (∅ : Finset ℕ) (fun _ => fun P => marg (law P) ∅ (fun _ => ⟨0,hm⟩))
      (fun _ => alg_margin _ _) (by simp)
    exact ⟨M,M,fun _ _ => rfl,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨M,N,twin,ok⟩ := ih (fun j hj => wit j (mem_insert_of_mem hj))
    obtain ⟨U,V,nu,nv,pair,nzQ⟩ := wit i (mem_insert_self _ _)
    let F (s : ℝ) := ∏ j ∈ S, f j (segment M.cpt U s) (segment N.cpt V s)
    let g (s : ℝ) := f i (segment M.cpt U s) (segment N.cpt V s)
    have pf : Pol F := pol_prod _ _ (fun j => hf j _ _ _ _)
    have pg : Pol g := hf _ _ _ _ _
    have nz : F 0 ≠ 0 := by
      have e (P Q : Tables n m) : segment P Q 0 = P := by funext i w v; simp [segment]
      unfold F; rw [e,e]
      exact prod_ne_zero_iff.mpr ok
    have ng : g 1 ≠ 0 := by
      have e (P Q : Tables n m) : segment P Q 1 = Q := by funext i w v; simp [segment]
      unfold g; rw [e,e]; exact nzQ
    by_contra h
    apply ng
    refine pol_cancel pf pg (pol_zero (pol_mul pf pg) ?_) nz 1
    intro s hs he
    let W (L : Model G (fun _ => Fin m)) (Q : Tables n m) (nq : Normal G Q) : Model G (fun _ => Fin m) := {
      cpt := segment L.cpt Q s
      local_ := by intro i w z e; funext v; simp only [segment,L.local_ i w z e,nq.1 i w z e]
      pos := fun j w v => add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr he) (L.pos _ _ _)) (mul_nonneg hs.le (nq.2.1 _ _ _))
      norm := by
        intro j w
        simp only [segment,sum_add_distrib,← mul_sum,L.norm,nq.2.2]
        ring
    }
    by_contra hn
    apply h
    refine ⟨W M U nu,W N V nv,?_,?_⟩
    · intro k ne; funext w v; simp only [W,segment,pair k ne,twin k ne]
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact right_ne_zero_of_mul hn
    exact prod_ne_zero_iff.mp (show F s ≠ 0 from left_ne_zero_of_mul hn) _ hj

private theorem duoForce (hm : 0 < m) {ι : Type} (S : Finset ι)
    (f : ι → Tables n m → Tables n m → ℝ) (hf : ∀ i, DuoAlg (f i))
    (wit : ∀ i ∈ S, ∃ P Q, Normal G P ∧ Normal G Q ∧ Twin d P Q ∧ f i P Q ≠ 0)
    (g : Tables n m → Tables n m → ℝ) (hg : DuoAlg g)
    (h : ∀ M N : Model G (fun _ => Fin m), Twin d M.cpt N.cpt →
      (∀ i ∈ S, f i M.cpt N.cpt ≠ 0) → g M.cpt N.cpt = 0)
    (P Q : Tables n m) (pn : Normal G P) (qn : Normal G Q) (pq : Twin d P Q) : g P Q = 0 := by
  classical
  by_contra hn
  let F : Option ι → Tables n m → Tables n m → ℝ := fun i => i.elim g f
  obtain ⟨M,N,tw,e⟩ := duoExists (G := G) (d := d) hm (insert none (S.image some)) F
    (by intro i; cases i; exact hg; exact hf _) (by
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact ⟨P,Q,pn,qn,pq,hn⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact wit j hj)
  exact e none (mem_insert_self _ _) (h M N tw fun i hi => e (some i)
    (mem_insert_of_mem (mem_image_of_mem _ hi)))
private theorem distinguishD (hm : 3 ≤ m) 
    (red : ∀ i ∈ B, ¬ Safe G d {i} (B \ {i}))
    (x z : Vec n m) (hz : z ∈ (off B x).erase x) :
    ∃ P Q, Normal G P ∧ Normal G Q ∧ Twin d P Q ∧
      marg (law P) B x * marg (law Q) B z -
      marg (law P) B z * marg (law Q) B x ≠ 0 := by
  classical
  obtain ⟨ne,hz⟩ := mem_erase.mp hz
  simp only [off,mem_filter,mem_univ,true_and] at hz
  obtain ⟨i,hi,ei⟩ : ∃ i ∈ B, x i ≠ z i := by
    by_contra hn
    apply ne
    funext i
    by_cases h : i ∈ B
    · exact Eq.symm (by_contra fun e => hn ⟨i,h,e⟩)
    exact hz i h
  let u : Vec n m := fun j => if j ∈ B then z j else
    (distinct_color hm (x j) (x j)).choose
  let v : Vec n m := fun j => (distinct_color hm (x j) (u j)).choose
  have hu (j) (hj : j ∈ B) : u j = z j := ite_eq_left hj
  have dif (j) (hj : j ∉ (B \ {i})) : x j ≠ u j := by
    by_cases h : j ∈ B
    · have e : j = i := by simp at h hj; tauto
      subst j; rw [hu _ h]; exact ei
    unfold u; rw [ite_eq_right h]
    exact (distinct_color hm _ _).choose_spec.1.symm
  obtain ⟨P,Q,pn,qn,pq,px,pu,_,zero⟩ := pairedSupport (red i hi) x u v
    (fun _ => (distinct_color hm _ _).choose_spec) dif
  have h := zero x (fun _ _ => rfl) (fun _ _ => .inl rfl)
  rw [singleton_union,← erase_eq,insert_erase hi] at h
  refine ⟨P,Q,pn,qn,pq,?_⟩
  rw [h,mul_zero,sub_zero,marg_congr (law Q) B (z := z) (z' := u)
    (fun j hj => (hu _ hj).symm)]
  exact (mul_pos (normal_law pn px _) (normal_law qn pu _)).ne'


private theorem forbidSafe (h : ¬ DSep G A {t} B) (ht : t ∈ ancestors G B)
    (tb : t ∉ B) : ¬ Safe G t A B := by
  rintro ⟨P,pa,cl,no⟩
  have sub : {t} ⊆ ancestors G (A ∪ B) := by
    apply singleton_subset_iff.mpr
    obtain ⟨b,hb,p⟩ := anc_iff_reaches.mp ht
    exact anc_iff_reaches.mpr ⟨_,mem_union_right _ hb,p⟩
  apply h
  apply sep_coloring P pa (by simpa using no (singleton_subset_iff.mp sub) t (mem_insert_self _ _) tb)
  intro c hc
  apply cl
  apply Adjustment.ancMon _ hc
  rw [union_right_comm]
  exact union_subset (seed_mem_ancestors _ _) sub

private theorem allNear (ht : t ∈ ancestors G B) (tb : t ∉ B)
    (red : ∀ i ∈ B, ¬ DSep G {t} {i} (B \ {i})) :
    ∀ i ∈ B, ¬ Safe G t {i} (B \ {i}) := by
  intro i hi
  rintro ⟨P,pa,cl,no⟩
  rw [singleton_union,← erase_eq,insert_erase hi] at cl no
  rw [erase_eq] at cl no
  apply red i hi
  apply DSep.symm
  refine sep_coloring P pa (by simpa using no ht t (mem_insert_self _ _) (by simp [tb])) ?_
  intro c hc
  apply cl
  apply Adjustment.ancMon _ hc
  rw [union_right_comm,singleton_union,← erase_eq,insert_erase hi]
  exact union_subset (seed_mem_ancestors _ _) (singleton_subset_iff.mpr ht)

private noncomputable def det (B : Finset (Fin n)) (x : Vec n m) (P Q : Tables n m)
    (f : Tables n m → ℝ) :=
  f P * marg (law Q) B x - f Q * marg (law P) B x

private noncomputable def term (A B : Finset (Fin n)) (t a : Fin n)
    (P Q : Tables n m) (x u : Vec n m) :=
  det B x P Q (fun W => marg (law W) (A ∪ B) x) *
  det B x P Q (fun W => marg (skipLaw a W) (insert t A) x) *
  det B x P Q (fun W => marg (law W) (insert t A) u) *
  det B x P Q (fun W => marg (law W) (insert t B) x)

private theorem termAlg (A B : Finset (Fin n)) (t a : Fin n) (x u : Vec n m) :
    DuoAlg (fun P Q => term A B t a P Q x u) := by
  have h (f : Tables n m → ℝ) (hf : Algebraic f) : DuoAlg (fun P Q => det B x P Q f) :=
    duoSub (duoMul (show DuoAlg (fun P _ => f P) from fun _ _ _ _ => hf _ _) (duoRight _ _))
      (duoMul (show DuoAlg (fun _ Q => f Q) from fun _ _ _ _ => hf _ _) (duoLeft _ _))
  exact duoMul (duoMul (duoMul (h _ (alg_margin _ _)) (h _ (skip_alg _ _ _)))
    (h _ (alg_margin _ _))) (h _ (alg_margin _ _))


private theorem mixedSkip (M N : Model G (fun _ => Fin m)) (tw : Twin t M.cpt N.cpt)
    (ta : t ≠ a) (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1) :
    skipLaw a (mixedTable M N t s hs he).cpt =
      fun z => blend s (skipLaw a M.cpt z) (skipLaw a N.cpt z) := by
  funext z
  let L := mixedTable M N t s hs he
  let rest (K : Model G (fun _ => Fin m)) := ∏ i ∈ (univ.erase a).erase t, K.cpt i z (z i)
  have e (K : Model G (fun _ => Fin m)) :
      skipLaw a K.cpt z = K.cpt t z (z t) * rest K :=
    (mul_prod_erase _ (fun i => K.cpt i z (z i)) (mem_erase.mpr ⟨ta,mem_univ _⟩)).symm
  have hm : rest L = rest M := prod_congr rfl fun i hi => by simp [L,mixedTable,ne_of_mem_erase hi]
  have hn' : rest N = rest M := prod_congr rfl fun i hi => by rw [tw i (ne_of_mem_erase hi)]
  change skipLaw a L.cpt z = _
  rw [e L,e M,e N,hm,hn']
  simp only [L,mixedTable,ite_true,blend]
  ring

private theorem pole3 (ht : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (ha : a ∈ A)
    (st : Stable3 G A B t a) (M N : Model G (fun _ => Fin m)) (tw : Twin t M.cpt N.cpt)
    (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i)
    (dist : ∀ z ∈ (off B x).erase x,
      marg M.joint B x * marg N.joint B z - marg M.joint B z * marg N.joint B x ≠ 0) :
    term A B t a M.cpt N.cpt x u = term A B t a M.cpt N.cpt u x := by
  classical
  let p := marg M.joint
  let l := marg N.joint
  let v (z : Vec n m) := Function.update z a (u a)
  let r (S z s) := p S z + s * l S z
  let k (z : Vec n m) (s : ℝ) := marg (skipLaw a M.cpt) (insert t A) z +
    s * marg (skipLaw a N.cpt) (insert t A) z
  let d (z : Vec n m) := r B z
  let f (z : Vec n m) (s : ℝ) :=
    (r (A ∪ B) z s * k x s * r (insert t A) u s -
      r (A ∪ B) (v z) s * k u s * r (insert t A) x s) * r (insert t B) z s
  have pos (S z) : 0 < p S z := positive_margin M _ z
  have pos' (S z) : 0 < l S z := positive_margin N _ z
  have hv (z) : (∀ i ∈ insert t B, v z i = z i) := by
    intro i hi
    exact Function.update_of_ne (ne_of_mem_of_not_mem hi (show a ∉ insert t B by
      simp [ne_of_mem_of_not_mem ha ht,disjoint_left.mp ab ha])) _ _
  have same (S : Finset (Fin n)) (hs : S ⊆ insert t B) (z s) :
      r S (v z) s = r S z s := by
    unfold r p l
    have eq := fun i hi => hv z i (hs hi)
    rw [marg_congr M.joint _ eq,marg_congr N.joint _ eq]
  have vb (z s) := same B (subset_insert _ _) z s
  have vt (z s) := same _ Subset.rfl z s
  have vx : v x = u := by
    funext i
    by_cases h : i = a
    · simp [v,h]
    exact (Function.update_of_ne h _ _).trans (e i h).symm
  have h (s) (ps : 0 < s) (_ : s < 1) :
      (∑ z ∈ off B x, f z s / d z s) = 0 := by
    have dn : 0 < 1 + s := by positivity
    have lo : 0 ≤ s / (1+s) := by positivity
    have up : s / (1+s) ≤ 1 := (div_le_one dn).mpr (by linarith)
    let W := mixedTable M N t (s/(1+s)) lo up
    have bl (p q : ℝ) : blend (s/(1+s)) p q = (p + s*q) / (1+s) := by
      unfold blend
      apply (eq_div_iff dn.ne').mpr
      rw [add_mul, mul_right_comm (s / _) _ (1+s), div_mul_cancel₀ _ dn.ne',
        mul_right_comm (1-_) _ (1+s),sub_mul, div_mul_cancel₀ _ dn.ne']
      ring
    have eq (S z) : marg W.joint S z = r S z s / (1+s) := by
      rw [mixedLaw M N t _ lo up tw,margBlend,bl]
    have kd (z) : marg (W.doJoint {a} z) (insert t A) z = k z s / (1+s) := by
      rw [← skip_eq W (mem_insert_of_mem ha),mixedSkip M N tw (ne_of_mem_of_not_mem ha ht).symm,
        margBlend,bl]
    have step (z) (hz : z t = x t) :
        cond W.joint A B z * cond W.joint B {t} z =
         r (A ∪ B) z s / r B z s * (r (insert t B) z s / r {t} x s) := by
      have ew : ∀ i ∈ ({t} : Finset (Fin n)), z i = x i := by simpa
      rw [cond,cond,marg_congr W.joint _ ew,union_comm B {t},singleton_union,eq,eq,eq,eq,
        div_div_div_cancel_right₀ dn.ne', div_div_div_cancel_right₀ dn.ne']
    have q := st m W x u e
    rw [ratio3,ratio3,← mul_div_assoc,← mul_div_assoc,div_eq_div_iff (massPos W _ _) (massPos W _ _),
      kd,kd,eq,eq] at q
    simp only [← mul_div_assoc,div_mul_eq_mul_div,div_left_inj₀ dn.ne'] at q
    unfold adjusted at q
    rw [← vx,Adjustment.Signed.offUpdate (disjoint_left.mp ab ha)] at q
    change _ = (∑ z ∈ off B x, cond W.joint A B (v z) * cond W.joint B {t} (v z)) *
        k (v x) s * r (insert t A) x s at q
    rw [vx] at q
    simp only [sum_mul] at q
    have nz : r {t} x s ≠ 0 := (add_pos (pos _ _) (mul_pos ps (pos' _ _))).ne'
    refine Eq.trans ?_ (show (_ - _) * r {t} x s = 0 from mul_eq_zero.mpr (Or.inl (sub_eq_zero.mpr q)))
    rw [← sum_sub_distrib,sum_mul]
    apply sum_congr rfl
    intro z hz
    have zt := memOff3 hz t tb
    rw [step z zt,step (v z) ((hv z _ (mem_insert_self _ _)).trans zt),vb,vt]
    unfold f d
    simp only [div_eq_mul_inv]
    generalize r (A ∪ B) z s = c, r (A ∪ B) (v z) s = c', (r B z s)⁻¹ = b,
      r (insert t B) z s = g, k x s = m₁, k u s = m₂, r (insert t A) u s = n₁,
      r (insert t A) x s = n₂
    conv_lhs => rw [← mul_one ((c * m₁ * n₁ - c' * m₂ * n₂) * g * b),← inv_mul_cancel₀ nz]
    ring
  have lin (r w : ℝ) : Pol (fun z => r + z*w) := by
    refine ⟨1,fun _ => ⟨_,deg_const 0 w,?_⟩⟩
    intro z; ring
  let b := -(p B x / l B x)
  have bx := (pos' B x).ne'
  have db : d x b = 0 := by simp [d,r,b,neg_mul,div_mul_cancel₀ _ bx]
  have ne (z) (hz : z ∈ (off B x).erase x) : d z b ≠ 0 := by
    intro zero
    apply dist z hz
    change p B x * l B z - p B z * l B x = 0
    have v := congrArg (· * l B x) zero
    simp only [d,r,b,add_mul,neg_mul,zero_mul,mul_right_comm (_ / _) _ (l B x),
      div_mul_cancel₀ _ bx] at v
    linarith
  have fp (z) : Pol (f z) := by
    have c (z w u) : Pol (fun s => r (A ∪ B) z s * k w s * r (insert t A) u s) :=
      pol_mul (pol_mul (lin _ _) (lin _ _)) (lin _ _)
    have neg := pol_mul (show Pol (fun _ => (-1:ℝ)) from ⟨0,deg_const 0 _⟩) (c (v z) u x)
    apply pol_mul _ (show Pol (r (insert t B) z) from lin _ _)
    simpa only [sub_eq_add_neg,neg_one_mul] using pol_add (c z x u) neg
  have zero := single_pole _ f d fp (fun _ => lin _ _)
    (fun z _ s ps _ => (add_pos (pos _ _) (mul_pos ps (pos' _ _))).ne') h x
    (by simp [off]) b db ne
  have de (w : Vec n m) (he : ∀ i ∈ B, w i = x i) (f : Tables n m → ℝ) :
      det B w M.cpt N.cpt f = (f M.cpt + b * f N.cpt) * l B x := by
    change f _ * marg N.joint B w - f _ * marg M.joint B w = _
    rw [marg_congr N.joint _ he,marg_congr M.joint _ he]
    unfold b
    rw [add_mul,mul_right_comm (-(_ / _)) _ (l B x),neg_mul,div_mul_cancel₀ _ bx]
    unfold p l; ring
  have ue : ∀ i ∈ B, u i = x i := fun i hi => e _ (ne_of_mem_of_not_mem hi (disjoint_left.mp ab ha))
  unfold term
  simp only [de x (fun _ _ => rfl),de u ue]
  change r (A ∪ B) x b * _ * (k x b * _) * (r (insert t A) u b * _) * (r (insert t B) x b * _) =
    r (A ∪ B) u b * _ * (k u b * _) * (r (insert t A) x b * _) * (r (insert t B) u b * _)
  rw [← vx,vt,vx]
  unfold f at zero
  rw [vx] at zero
  linarith only [congrArg (· * (l B x)^4) zero]
private theorem double_table {k : ℕ} {P : Tables n m} {Q : Tables n k}
    {L : Tables n m} {R : Tables n k}
    (np : Normal G P) (nq : Normal G Q) (nl : Normal G L) (nr : Normal G R)
    (a : Fin n) (pl : Twin d P L) (qr : Twin d Q R) :
    ∃ W U : Tables n (Fintype.card (Fin m × Fin k)), Normal G W ∧ Normal G U ∧ Twin d W U ∧
      (∀ S x z, marg (law W) S (zipV x z) = marg (law P) S x * marg (law Q) S z) ∧
      (∀ S x z, marg (skipLaw a W) S (zipV x z) = marg (skipLaw a P) S x * marg (skipLaw a Q) S z) ∧
      (∀ S x z, marg (skipLaw a U) S (zipV x z) = marg (skipLaw a L) S x * marg (skipLaw a R) S z) ∧
      (∀ S x z, marg (law U) S (zipV x z) = marg (law L) S x * marg (law R) S z) := by
  let W (P : Tables n m) (Q : Tables n k) (i : Fin n) (z : Fin n → Zip m k) (v : Zip m k) :=
    P i (fstV z) ((zipVal m k).symm v).1 * Q i (sndV z) ((zipVal m k).symm v).2
  have both (P : Tables n m) (Q : Tables n k) (np : Normal G P) (nq : Normal G Q) :
      Normal G (W P Q) ∧ ∀ S x z, marg (law (W P Q)) S (zipV x z) = marg (law P) S x * marg (law Q) S z := by
    refine ⟨⟨?_,fun _ _ _ => mul_nonneg (np.2.1 _ _ _) (nq.2.1 _ _ _),?_⟩,?_⟩
    · intro i z w e
      funext v
      unfold W
      rw [np.1 i (fstV z) (fstV w) (by intro j hj; simp [fstV,e _ hj]),
        nq.1 i (sndV z) (sndV w) (by intro j hj; simp [sndV,e _ hj])]
    · intro i z
      unfold W
      rw [zipOne,np.2.2,nq.2.2,mul_one]
    intro S x z
    have eq : law (W P Q) = fun w => law P (fstV w) * law Q (sndV w) := by
      funext w
      simp only [law,W,prod_mul_distrib,fstV,sndV]
    rw [eq,zipSum,fz,sz]
  
  have sk (P : Tables n m) (Q : Tables n k) (S x z) :
      marg (skipLaw a (W P Q)) S (zipV x z) = marg (skipLaw a P) S x * marg (skipLaw a Q) S z := by
    have eq : skipLaw a (W P Q) = fun w => skipLaw a P (fstV w) * skipLaw a Q (sndV w) := by
      funext w
      simp only [skipLaw,W,prod_mul_distrib,fstV,sndV]
    rw [eq,zipSum,fz,sz]
  refine ⟨_,_,(both P Q np nq).1,(both L R nl nr).1,?_,(both P Q np nq).2,sk P Q,sk L R,(both L R nl nr).2⟩
  intro i ne; funext z v; simp [W,pl i ne,qr i ne]

private theorem identity3 (ht : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (ha : a ∈ A)
    (hs : Stable3 G A B t a) (dt : t ∈ ancestors G B)
    (red : ∀ i ∈ B, ¬ DSep G {t} {i} (B \ {i}))
    (hm : 3 ≤ m) (P Q : Tables n m) (np : Normal G P) (nq : Normal G Q) (tw : Twin t P Q)
    (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i) :
    term A B t a P Q x u = term A B t a P Q u x := by
  apply sub_eq_zero.mp
  apply duoForce (G := G) (d := t) (by omega : 0 < m) ((off B x).erase x)
    (fun z U V => marg (law U) B x * marg (law V) B z - marg (law U) B z * marg (law V) B x)
    _ (distinguishD hm (allNear dt tb red) x)
    (fun U V => term A B t a U V x u - term A B t a U V u x)
    (duoSub (termAlg _ _ _ _ _ _) (termAlg _ _ _ _ _ _)) _ P Q np nq tw
  · intro z
    exact duoSub (duoMul (duoLeft _ _) (duoRight _ _)) (duoMul (duoLeft _ _) (duoRight _ _))
  intro M N mn dist
  exact sub_eq_zero.mpr (pole3 ht tb ab ha hs M N mn x u e dist)

private theorem residue (ht : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (ha : a ∈ A)
    (hs : Stable3 G A B t a) (dt : t ∈ ancestors G B)
    (red : ∀ i ∈ B, ¬ DSep G {t} {i} (B \ {i})) (nt : ¬ DSep G A {t} B)
    (M : Model G (fun _ => Fin m)) (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i) :
    marg M.joint (A ∪ B) x * (marg (M.doJoint {a} x) (insert t A) x * marg M.joint (insert t A) u) =
    marg M.joint (A ∪ B) u * (marg (M.doJoint {a} u) (insert t A) u * marg M.joint (insert t A) x) := by
  let w : Vec n 4 := fun _ => 0
  let z : Vec n 4 := fun i => if i ∈ B then 0 else 1
  obtain ⟨P,Q,np,nq,pq,px,pu,qt,zero⟩ := pairedSupport (forbidSafe nt dt tb) w z (fun _ => 3)
    (by intro i; simp [w,z]; split <;> decide)
    (by intro i ni; simp only [w,z,ite_eq_right ni]; decide)
  have qb : 0 < marg (law Q) B w := by
    rw [marg_congr (law Q) B (z := w) (z' := z) (by intro i hi; exact (ite_eq_left hi).symm)]
    exact normal_law nq pu _
  have qa := zero w (fun _ _ => rfl) (fun _ _ => .inl rfl)
  have q0 (S : Finset (Fin n)) : marg (law Q) (insert t S) w = 0 := by
    rw [marg_eq_agree]
    exact sum_eq_zero fun v hv => prod_eq_zero (mem_univ t)
      ((congrArg (Q t v) (mem_agree.mp hv _ (mem_insert_self _ _))).trans (qt tb v))
  have qs : marg (skipLaw a Q) (insert t A) w = 0 := by
    rw [marg_eq_agree]
    exact sum_eq_zero fun v hv => prod_eq_zero
      (mem_erase.mpr ⟨(ne_of_mem_of_not_mem ha ht).symm,mem_univ _⟩)
      ((congrArg (Q t v) (mem_agree.mp hv _ (mem_insert_self _ _))).trans (qt tb v))
  have ps : 0 < marg (skipLaw a P) (insert t A) w := by
    apply marg_pos (fun v => prod_nonneg fun i _ => np.2.1 _ _ _)
    exact prod_pos fun i hi => lt_of_le_of_ne (np.2.1 _ _ _) (fun h =>
      px.ne' (prod_eq_zero (mem_univ i) h.symm))
  have nm : Normal G M.cpt := ⟨M.local_,fun _ _ _ => (M.pos _ _ _).le,M.norm⟩
  obtain ⟨U,V,nu,nv,uv,um,us,vs,vm⟩ := double_table np nm nq nm a pq (fun _ _ => rfl)
  have hm : 3 ≤ Fintype.card (Fin 4 × Fin m) := by
    have pos := (x t).isLt
    simp; omega
  have h := identity3 ht tb ab ha hs dt red hm U V nu nv uv (zipV w x) (zipV w u)
    (fun i hi => by simp [zipV,e i hi])
  let C := marg (law P) (A ∪ B) w * marg (skipLaw a P) (insert t A) w *
    marg (law P) (insert t A) w * marg (law P) (insert t B) w *
    (marg (law Q) B w * marg M.joint B x)^4 * marg M.joint (insert t B) x
  have cp : 0 < C := mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
    (normal_law np px _) ps) (normal_law np px _)) (normal_law np px _))
      (pow_pos (mul_pos qb (positive_margin M _ _)) _)) (positive_margin M _ _)
  have ex (v : Vec n m) (hv : ∀ i, i ≠ a → v i = x i) (l : Vec n m) :
      term A B t a U V (zipV w v) (zipV w l) =
      marg M.joint (A ∪ B) v * (marg (M.doJoint {a} v) (insert t A) v *
        marg M.joint (insert t A) l) * C := by
    have eq (S : Finset (Fin n)) (hs : S ⊆ insert t B) :
        marg (law M.cpt) S v = marg M.joint S x := marg_congr _ _ fun i hi =>
      hv _ (ne_of_mem_of_not_mem (hs hi) (by simp [ne_of_mem_of_not_mem ha ht,disjoint_left.mp ab ha]))
    simp only [term,det,um,vm,us,vs,qa,q0,qs,zero_mul,sub_zero,
      eq B (subset_insert _ _),eq _ Subset.rfl,skip_eq M (mem_insert_of_mem ha)]
    unfold C
    change _ = marg (law M.cpt) _ _ * (marg _ _ _ * marg (law M.cpt) _ _) * _
    ring
  rw [ex x (fun _ _ => rfl),ex u e] at h
  exact mul_right_cancel₀ cp.ne' h

private theorem noReach (hg : Acyclic G) (ht : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (ha : a ∈ A) (hs : Stable3 G A B t a) (dt : t ∈ ancestors G B)
    (red : ∀ i ∈ B, ¬ DSep G {t} {i} (B \ {i})) (nt : ¬ DSep G A {t} B) :
    ¬ Reach G a t := by
  intro p
  obtain ⟨j,hj,r⟩ := anc_iff_reaches.mp dt
  have ne : a ≠ j := (ne_of_mem_of_not_mem hj (disjoint_left.mp ab ha)).symm
  let J := bar G {a}
  have sub : J.Sub G := by intro i; unfold J bar; split; exact empty_subset _; exact Subset.rfl
  have ac := acyclic_subgraph hg sub
  obtain ⟨M,x,d,h⟩ := binary_copy J a
  let u := Function.update (x 0) a (x 1 a)
  have q := residue ht tb ab ha hs dt red nt (M.lift sub) (x 0) u
    (fun _ h => Function.update_of_ne h _ _)
  let S := A ∪ B
  let L := insert t A
  have root (K : Finset (Fin n)) (h : a ∈ K) (z : Vec n 2) :
      marg (M.lift sub).joint K z = M.cpt a z (z a) * marg (M.doJoint {a} z) K z := by
    rw [marg_eq_agree,marg_eq_agree,mul_sum]
    apply sum_congr rfl
    intro w hw
    have e := mem_agree.mp hw a h
    change M.joint w = _
    rw [Model.doJoint,ite_eq_left (by simpa using e),← erase_eq,Model.joint,
      ← mul_prod_erase _ _ (mem_univ a),M.local_ a w z (by simp [J,bar]),e]
  rw [root S (mem_union_left _ ha),root S (mem_union_left _ ha),
    root L (mem_insert_of_mem ha),root L (mem_insert_of_mem ha)] at q
  have eq : marg (M.doJoint {a} (x 0)) S (x 0) = marg (M.doJoint {a} u) S u := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (M.pos a (x 0) (x 0 a)).ne'
      (M.pos a u (u a)).ne') (mul_ne_zero (M.marg_doJoint_pos {a} L (x 0)).ne'
      (M.marg_doJoint_pos {a} L u).ne'))
    change M.cpt a (x 0) (x 0 a) * marg (M.doJoint {a} (x 0)) S (x 0) *
        (marg (M.doJoint {a} (x 0)) L (x 0) * (M.cpt a u (u a) * marg (M.doJoint {a} u) L u)) =
      M.cpt a u (u a) * marg (M.doJoint {a} u) S u *
        (marg (M.doJoint {a} u) L u * (M.cpt a (x 0) (x 0 a) * marg (M.doJoint {a} (x 0)) L (x 0))) at q
    linarith only [q]
  rw [M.doJoint_congr {a} (x0 := u) (x0' := x 1) (by simp [u])] at eq
  have low : (15/16 : ℝ) < marg (M.doJoint {a} (x 0)) S (x 0) := by
    refine (h 0).trans_le ?_
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => M.doJoint_nonneg _ _ _) (mem_agree.mpr fun _ _ => rfl)
  have high := marginal_lt_of_outside _ (M.doJoint_nonneg {a} (x 1)) (M.sum_doJoint ac _ _)
    S u (x 1) (fun g => d j (bar_reaches_from hg (p.trans r))
      ((g _ (mem_union_right _ hj)).trans (Function.update_of_ne (Ne.symm ne) _ _)).symm) (h 1)
  linarith

private theorem separated (hg : Acyclic G) (ht : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (ha : a ∈ A) (hs : Stable3 G A B t a) (dt : t ∈ ancestors G B)
    (red : ∀ i ∈ B, ¬ DSep G {t} {i} (B \ {i})) (nt : ¬ DSep G A {t} B) :
    DSep G B {a} (A \ {a}) := by
  apply sepOne hg
  intro i hi j hj
  have je := mem_singleton.mp hj
  subst j
  rw [← erase_eq]
  have ia := disjoint_right.mp ab hi
  let x := Binary.nil (Fin n)
  let u := Function.update x a 1
  refine Binary.distinguish hg ia ha (z := u) (by simp [u]) ?_
  intro M
  let C (z w : Vec n 2) :=
    marg (M.doJoint {a} z) (insert t A) z * marg M.joint (insert t A) w
  have pos (z w) : 0 < C z w :=
    mul_pos (M.marg_doJoint_pos _ _ _) (positive_margin M _ _)
  have keep (D : Finset (Fin n)) (db : D ⊆ B) (z w : Vec n 2) (h : z ∈ off D w) :
      marg (M.doJoint {a} z) (insert t A) z = marg (M.doJoint {a} w) (insert t A) w ∧
      marg M.joint (insert t A) z = marg M.joint (insert t A) w := by
    have eq := fixed_off ((disjoint_insert_left.mpr ⟨tb,ab⟩).symm.mono_left db) h
    rw [M.doJoint_congr {a} (x0 := z) (x0' := w) (by simpa using eq a (mem_insert_of_mem ha))]
    exact ⟨marg_congr _ _ eq,marg_congr _ _ eq⟩
  have basic (D U : Finset (Fin n)) (db : D ⊆ B) (du : Disjoint D U) (eu : D ∪ U = A ∪ B) :
      marg M.joint U x * C x u = marg M.joint U u * C u x := by
    have nd : a ∉ D := fun h => disjoint_left.mp ab ha (db h)
    rw [← sumMargSet _ du,← sumMargSet M.joint du u,eu,show u = Function.update x a 1 from rfl,
      Adjustment.Signed.offUpdate nd,sum_mul,sum_mul]
    apply sum_congr rfl
    intro z hz
    let v := Function.update z a 1
    have hv : v ∈ off D u := by
      simp only [off,mem_filter,mem_univ,true_and]
      intro k hk
      by_cases e : k = a
      · simp [v,u,e]
      simp [v,u,Function.update_of_ne e,memOff3 hz k hk]
    have q := residue ht tb ab ha hs dt red nt M z v (fun i h => Function.update_of_ne h _ _)
    rw [(keep D db z x hz).1,(keep D db z x hz).2,(keep D db v u hv).1,(keep D db v u hv).2] at q
    exact q
  have p := basic B A Subset.rfl ab.symm (union_comm _ _)
  have q := basic (B.erase i) (insert i A) (erase_subset _ _)
    (disjoint_insert_right.mpr ⟨notMem_erase _ _,ab.symm.mono_left (erase_subset _ _)⟩)
    (by rw [union_insert,← insert_union,insert_erase hi,union_comm])
  rw [cond,cond,singleton_union,div_eq_div_iff (massPos _ _ _) (massPos _ _ _)]
  apply mul_right_cancel₀ (pos x u).ne'
  rw [mul_right_comm,q,mul_assoc _ (marg _ A x),p]
  ring

theorem downstream (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (dt : t ∈ ancestors G (R 3)) : H n G R := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  obtain ⟨N,cov,_,sep⟩ := anyGroup hr red
  by_cases sc : DSep G (R 2) {t} (R 3)
  · exact screened hg hr hv sc
  apply allTested hg hr hv red N cov sep
  rintro ⟨a,ha,mu⟩
  obtain ⟨ah,ha⟩ := mem_inter.mp ha
  have st := silent_stable hg ta tb ab cov ah ha mu
  have nb (i) (hi : i ∈ R 3) : ¬ DSep G {t} {i} (R 3 \ {i}) :=
    fun h => red.2 i hi (.inr h)
  have nt := noReach hg ta tb ab ha st dt nb sc
  have d := separated hg ta tb ab ha st dt nb sc
  exact (red.1 _ ha).2 ⟨d,stableSep hg ta tb ab ha st nt d⟩

end Pole

namespace Bridge
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B H Z : Finset (Fin n)}

private def Equal (G : Graph (Fin n)) (y : Fin n) (A B Z : Finset (Fin n)) :=
  ∀ m (M : Model G (fun _ => Fin m)) (x : Vec n m) (g : Fin m → ℝ),
    (∑ z ∈ off A x, cond M.joint A B z *
      (marg (fun w => g (w y) * M.joint w) A z / marg M.joint A z)) =
    ∑ z ∈ off A x, cond M.joint A Z z *
      (marg (fun w => g (w y) * M.joint w) A z / marg M.joint A z)

private theorem transfer (hv : Equal G y A B Z)
    (M : Model G (fun _ => Fin m)) (g : Fin m → ℝ)
    (x : ∀ i, Fin m) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin m) → Fin m → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) A z = 0) :
    (∑ z ∈ off A x, cond M.joint A B z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) A z /
        marg M.joint A z)) =
    ∑ z ∈ off A x, cond M.joint A Z z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) A z /
        marg M.joint A z) := by
  classical
  let f (w : ∀ i, Fin m) (i : Fin n) := L i w (w i)
  let K (s : ℝ) (w : ∀ i, Fin m) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin m) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin m) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) A z
  have expn (s : ℝ) (w : ∀ i, Fin m) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin m) :
      marg (fun w => g (w y) * P s w) A z = (1-s)^H.card * q z := by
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
      ∃ N : Model G (fun _ => Fin m), N.joint = P s := by
    let N : Model G (fun _ => Fin m) := {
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
    refine ⟨N,?_⟩
    · funext w
      simp only [N, P, Model.joint,prod_mul_distrib]
      rfl
  have pol (S : Finset (Fin n)) (z : ∀ i, Fin m) :
      Pol (fun s => marg (P s) S z) := by
    apply pol_sum _ (fun w s => P s w)
    intro w
    refine pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_)
    intro i
    refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
    intro s
    unfold K
    ring

  let num (z : Vec n m) (s : ℝ) := (marg (P s) (A ∪ B) z * marg (P s) Z z -
    marg (P s) (A ∪ Z) z * marg (P s) B z) * q z
  let den (z : Vec n m) (s : ℝ) := (marg (P s) B z * marg (P s) Z z) * marg (P s) A z
  have frac (z s) (hs : 0 < s) (he : s ≤ 1) : num z s / den z s =
      cond (P s) A B z * (q z / marg (P s) A z) -
      cond (P s) A Z z * (q z / marg (P s) A z) := by
    obtain ⟨W,e⟩ := ex s hs he
    unfold num den cond
    rw [← e,← div_mul_div_comm,← sub_mul,div_sub_div _ _ (massPos W _ _) (massPos W _ _),mul_comm (marg _ (A ∪ Z) z)]
  have pn (z) : Pol (num z) := by
    have p := pol_mul (pol _ z) (pol _ z) (f := fun s => marg (P s) (A ∪ B) z)
      (g := fun s => marg (P s) Z z)
    have p' := pol_mul (pol _ z) (pol _ z) (f := fun s => marg (P s) (A ∪ Z) z)
      (g := fun s => marg (P s) B z)
    have neg := pol_mul (show Pol (fun _ => (-1:ℝ)) from ⟨0,deg_const 0 _⟩) p'
    apply pol_mul _ (show Pol (fun _ => q z) from ⟨0,deg_const 0 _⟩)
    simpa only [sub_eq_add_neg,neg_one_mul] using pol_add p neg
  have h : ∑ z ∈ off A x, num z 1 / den z 1 = 0 := by
    apply interpolate_sum _ num den (fun _ => 0) pn
      (fun z => pol_mul (pol_mul (pol _ _) (pol _ _)) (pol _ _))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs he
      obtain ⟨N,e⟩ := ex s hs he.le
      have eq := hv m N x g
      rw [e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr he) H.card).ne'
      rw [mul_zero,← sub_eq_zero.mpr eq,← sum_sub_distrib,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [frac z s hs he.le,signed]
      ring
    intro z s hs he
    obtain ⟨N,e⟩ := ex s hs he
    unfold den
    rw [← e]
    exact mul_pos (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)) (positive_margin _ _ _)
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [fun z => frac z 1 zero_lt_one le_rfl,ep,sum_sub_distrib,sub_eq_zero] at h
  exact h


private theorem projected (M : Model G (fun _ => Fin m))
    (x : Scene n m) (ab : Disjoint A B) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ off A x, cond (wide M).joint A B z * f (core ∘ z)) =
    ∑ z ∈ off A (core ∘ x), cond M.joint A B z * f z := by
  let r (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n
  let c := (r (A ∪ B) / r B) * (tagSet Aᶜ).card
  have wc (z : Scene n m) (U V : Finset (Fin n)) :
      cond (wide M).joint U V z = r (U ∪ V) / r V * cond M.joint U V (core ∘ z) := by
    have e (S : Finset (Fin n)) : marg (wide M).joint S z = r S * marg M.joint S (core ∘ z) := by
      simpa only [mul_one] using wide_marg M S z (fun _ => 1)
    rw [cond,cond,e,e,div_mul_div_comm]
  have expand (g : (Fin n → Fin m) → ℝ) :
      (∑ z ∈ off A x, cond (wide M).joint A B z * g (core ∘ z)) =
      c * ∑ z ∈ off A (core ∘ x), cond M.joint A B z * g z := by
    unfold c
    rw [mul_assoc _ ((tagSet Aᶜ).card : ℝ),← expand_off, mul_sum]
    exact sum_congr rfl fun z _ => by rw [wc,mul_assoc]
  have one := expand (fun _ => 1)
  simp only [mul_one,weights_one _ ab] at one
  rw [expand,← one,one_mul]

private noncomputable def left (H A B : Finset (Fin n)) (P : Test G) :=
  ∑ z ∈ off A P.x, cond P.M.joint A B z *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) A z / marg P.M.joint A z)

private theorem identity (hG : Acyclic G) (hy : y ∉ A) (ab : Disjoint A B) (az : Disjoint A Z)
    (hv : Equal G y A B Z) (N : Group3 G A t y) (P : Test G)
    (norm : ∀ a ∈ N.H ∩ A, Center P a) : left N.H A B P = left N.H A Z P := by
  classical
  let M := P.M
  let x := P.x
  let K := P.K
  have loc := P.loc
  have bound := P.bd
  let z : Scene n P.k := fun i => paint n P.k (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n P.k) (v : Colors n P.k) := flag3 N K i (Function.update w i v)
  let g (v : Colors n P.k) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply flag3_local N loc
    intro j hj
    by_cases e : j = i
    · subst j; simp
    rw [Function.update_of_ne e,Function.update_of_ne e,h j ((mem_insert.mp hj).resolve_left e)]
  have inv (i j : Fin n) (w : Scene n P.k) (a : Fin n) :
      (wide M).cpt a (reverseBit w i j) (reverseBit w i j a) = (wide M).cpt a w (w a) := by
    have e := (reverse_prop w i j).2.1
    have h : core (reverseBit w i j a) = core (w a) := congrFun e a
    simp only [wide,e,h]
  have zero (S : Finset (Fin n)) (ne : S ≠ N.H) (v : Scene n P.k) :
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) A v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG hy N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)
  have e := transfer hv (wide M) g z N.H L ll (flag3_norm hG N M K
    (fun i hi ia => norm i (mem_inter.mpr ⟨hi,ia⟩)))
    (fun i w v => flag3_bound N bound i _) zero
  let k (w : Fin n → Fin P.k) := ∏ i ∈ N.H, K i w
  have e' (W : Scene n P.k → ℝ) (w : Scene n P.k) :
      g (w y) * W w * ∏ i ∈ N.H, L i w (w i) = W w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,flag3_all]
  have ratio (u : Scene n P.k) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) A u / marg (wide M).joint A u =
        marg (fun w => M.joint w * k w) A (core ∘ u) / marg M.joint A (core ∘ u) := by
    have h := wide_marg M A u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio] at e
  rw [projected M z ab (fun v => marg (fun w => M.joint w * k w) A v / marg M.joint A v),
    projected M z az (fun v => marg (fun w => M.joint w * k w) A v / marg M.joint A v),zx] at e
  exact e
private theorem pair3 (P Q : Test G) (H : Finset (Fin n)) :
    left H A B (pairTest P Q) = left H A B P * left H A B Q := by
  let f (U : Test G) (z : Vec n U.k) :=
    cond U.M.joint A B z *
      (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) A z / marg U.M.joint A z)
  have e (U : Test G) : left H A B U = marg (f U) Aᶜ U.x := by
    unfold left marg off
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
      marg (fun z => (pairTest P Q).M.joint z * ∏ i ∈ H, (pairTest P Q).K i z) A w =
      marg (fun z => P.M.joint z * ∏ i ∈ H, P.K i z) A (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) A (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g A w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib]
    ring
  have eq : f (pairTest P Q) = fun z => f P (fstV z) * f Q (sndV z) := by
    funext z
    simp only [f,cond,mv,mk,← div_mul_div_comm]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]


private def Muted (G : Graph (Fin n)) (H A B : Finset (Fin n)) (a : Fin n) :=
  ∀ P : Test G, Center P a → left H A B P = 0

private noncomputable def value (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (a : Fin n) (z : Vec n m) :=
  cond M.joint A B z * (marg (M.doJoint {a} z) A z / marg M.joint A z)

private theorem eval (ha : a ∈ A) (M : Model G (fun _ => Fin m))
    (x u : Vec n m) (hu : ∀ i ∉ A, u i = x i) :
    (∑ z ∈ off A x, cond M.joint A B z *
      (marg (fun w => if ∀ j ∈ A, w j = u j then M.joint w / M.cpt a w (w a) else 0)
        A z / marg M.joint A z)) = value M A B a u := by
  classical
  let g (w : Vec n m) := if ∀ j ∈ A, w j = u j then M.joint w / M.cpt a w (w a) else 0
  have eq : marg g A u = marg (M.doJoint {a} u) A u := by
    simp only [marg_eq_agree]
    apply sum_congr rfl
    intro w hw
    have ww := mem_agree.mp hw
    have hwa : ∀ i ∈ ({a} : Finset (Fin n)), w i = u i := by simpa using ww _ ha
    rw [Model.doJoint,ite_eq_left hwa, show g w = M.joint w / M.cpt a w (w a) from ite_eq_left (fun j h => ww j h)]
    rw [Model.joint, ← prod_sdiff (subset_univ ({a} : Finset (Fin n))), prod_singleton,
      mul_div_cancel_right₀ _ (M.pos _ _ _).ne']

  rw [sum_eq_single_of_mem u (by simpa [off] using hu)]
  · unfold value
    rw [eq]
  intro z hz ne
  have e : marg g A z = 0 := by
    rw [marg_eq_agree]
    refine sum_eq_zero fun w hw => ite_eq_right ?_
    intro h
    apply ne
    funext i
    by_cases hi : i ∈ A
    · exact (mem_agree.mp hw _ hi).symm.trans (h _ hi)
    exact (memOff3 hz i hi).trans (hu i hi).symm
  rw [e,zero_div,mul_zero]

private theorem invariant (hG : Acyclic G) (cover : ∀ i ∈ A, ∃ c ∈ H, i ∈ insert c (G c))
    (ah : a ∈ H) (ha : a ∈ A) (mu : Muted G H A B a)
    (M : Model G (fun _ => Fin m)) (x u : Vec n m) (hx : ∀ i, i ≠ a → u i = x i) :
    value M A B a x = value M A B a u := by
  classical
  let δ (z w : Vec n m) : ℝ := if w a = z a then 1 else 0
  let r (w : Vec n m) := (δ x w - δ u w) / M.cpt a w (w a)
  let C := 1 + ∑ w, |r w|
  have cp : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => abs_nonneg _)
  let L (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → w j = x j then 1 else 0
  let K (i : Fin n) (w : Vec n m) := L i w * (if i = a then r w / C else 1)
  have loc (i z w) (h : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have e : L i z = L i w := by
      have hh : (∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → z j = x j) ↔
          (∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → w j = x j) := by
        exact ⟨fun g j hj n e => (h j e).symm.trans (g _ hj n e),
          fun g j hj n e => (h j e).trans (g _ hj n e)⟩
      simp only [L,hh]
    by_cases ei : i = a
    · subst i
      simp only [K,e,r,δ,h a (mem_insert_self _ _),M.local_ a z w
        (fun j hj => h j (mem_insert_of_mem hj))]
    simp only [K,e,ite_eq_right ei]
  have bd (i w) : |K i w| ≤ 1 := by
    have h : |r w / C| ≤ 1 := by
      rw [abs_div,abs_of_pos cp,div_le_one cp]
      exact le_add_of_nonneg_of_le zero_le_one
        (single_le_sum (f := fun z => |r z|) (fun _ _ => abs_nonneg _) (mem_univ w))
    unfold K L
    split_ifs <;> simp [h]
  let P : Test G := ⟨m,M,x,K,loc,bd⟩
  have cen : Center P a := by
    intro z
    change (∑ v, M.cpt a z v * K a (Function.update z a v)) = 0
    have eq (v) : M.cpt a z v * K a (Function.update z a v) =
        (L a z / C) * ((if v = x a then 1 else 0) - (if v = u a then 1 else 0)) := by
      have el : L a (Function.update z a v) = L a z := by
        unfold L
        congr 1
        apply propext
        apply forall_congr'; intro j
        apply forall_congr'; intro _
        apply forall_congr'; intro ne
        rw [Function.update_of_ne ne]
      have em : M.cpt a (Function.update z a v) = M.cpt a z := by
        apply M.local_
        obtain ⟨rank,hh⟩ := hG
        exact fun j hj => Function.update_of_ne (ne_of_apply_ne rank (ne_of_lt (hh _ _ hj))) _ _
      simp only [K,el,r,δ,ite_true,Function.update_self,em]
      rw [mul_left_comm,← mul_div_assoc,mul_div_cancel₀ _ (M.pos _ _ _).ne']
      ring
    simp only [eq,← mul_sum,sum_sub_distrib]
    simp
  let f (z w : Vec n m) := if ∀ j ∈ A, w j = z j then M.joint w / M.cpt a w (w a) else 0
  have eq (w) : C * (M.joint w * ∏ i ∈ H, K i w) = f x w - f u w := by
    have e : (∏ i ∈ H, K i w) = (∏ i ∈ H, L i w) * (r w / C) := by
      simp only [K,prod_mul_distrib,prod_ite_eq',ite_eq_left ah]
    rw [e]
    by_cases h : ∀ j ∈ A, j ≠ a → w j = x j
    · have px : (∏ i ∈ H, L i w) = 1 :=
        prod_eq_one fun i _ => ite_eq_left fun j hj ne _ => h j hj ne
      have p (z : Vec n m) (hz : ∀ i, i ≠ a → z i = x i) :
          (∀ j ∈ A, w j = z j) ↔ w a = z a := by
        refine ⟨fun hh => hh _ ha,fun he j hj => ?_⟩
        by_cases ne : j = a
        · exact ne.symm ▸ he
        exact (h j hj ne).trans (hz j ne).symm
      rw [px,one_mul,mul_left_comm,mul_div_cancel₀ _ cp.ne']
      simp only [f,p x (fun _ _ => rfl),p u hx,r,δ]
      split_ifs <;> ring
    obtain ⟨j,hj⟩ := not_forall.mp h
    obtain ⟨hj,hj'⟩ := not_imp.mp hj
    obtain ⟨ne,no⟩ := not_imp.mp hj'
    obtain ⟨c,hc,e⟩ := cover j hj
    have l : L c w = 0 := ite_eq_right fun h => no (h j hj ne e)
    have fx : f x w = 0 := ite_eq_right fun h => no (h j hj)
    have fu : f u w = 0 := ite_eq_right fun h => no ((h j hj).trans (hx j ne))
    rw [prod_eq_zero hc l,fx,fu]; ring
  have mm (z) : C * marg (fun w => M.joint w * ∏ i ∈ H, K i w) A z =
      marg (f x) A z - marg (f u) A z := by
    simp only [marg,mul_sum,eq,sum_sub_distrib]
  apply sub_eq_zero.mp
  rw [← eval (B := B) ha M x x (fun _ _ => rfl),
    ← eval (B := B) ha M x u (fun i hi => hx i (fun e => hi (e.symm ▸ ha))),
    ← sum_sub_distrib]
  refine Eq.trans ?_ ((congrArg (C * ·) (mu P cen)).trans (mul_zero _))
  unfold left
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  dsimp only [P]
  rw [mul_left_comm C, ← mul_div_assoc C, mm]
  unfold f
  ring

private theorem group (hy : y ∉ A) (red : ∀ a ∈ A, ¬ DSep G {y} {a} (A \ {a})) :
    ∃ N : Group3 G A y y, ∀ a ∈ A, ∃ c ∈ N.H, a ∈ insert c (G c) := by
  classical
  let U := ancestors G (insert y A)
  let L (v : Fin n) := ∀ P : Fin n → Prop, P y →
    (∀ c ∈ U, ∀ j ∈ G c, j ∉ A → (P j ↔ P c)) → P v
  let H := univ.filter L
  have mem (v) : v ∈ H ↔ L v := by simp [H]
  have ym : y ∈ H := (mem _).mpr fun _ h _ => h
  have sub : H ⊆ U := by
    intro i hi
    refine (mem _).mp hi (fun i => i ∈ U) (seed_mem_ancestors _ _ (mem_insert_self _ _)) ?_
    exact fun _ hc _ e _ => iff_of_true (ancestors_parent_closed _ _ hc e) hc
  have edge {c j} (hu : c ∈ U) (e : j ∈ G c) (nj : j ∉ A) : j ∈ H ↔ c ∈ H := by
    rw [mem,mem]
    exact ⟨fun l P hy h => (h c hu j e nj).mp (l P hy h),
      fun l P hy h => (h c hu j e nj).mpr (l P hy h)⟩
  let E := (univ : Finset (Fin n × Fin n)).filter fun e =>
    e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  have em (i j) : (i,j) ∈ E ↔ j ∈ H ∧ i ∉ A ∧ i ∈ G j := by simp [E]

  have yA := hy
  have out (i) (hi : i ∈ H) (ni : i ∉ A) (ny : i ≠ y) : ∃ j, (i,j) ∈ E := by
    obtain ⟨d,hd,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp (sub hi)
    rcases q.cases_head with rfl | ⟨j,e,r⟩
    · exact ((mem_insert.mp hd).elim ny ni).elim
    have uj := (mem_ancestors_iff_reaches _ _ _).mpr ⟨d,hd,r⟩
    exact ⟨j,(em i j).mpr ⟨(edge uj e ni).mp hi,ni,e⟩⟩
  have conn (S : Finset (Fin n)) (ss : S ⊆ H) (sy : y ∈ S)
      (he : ∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S) : S = H := by
    refine Subset.antisymm ss ?_
    intro v hv
    apply (mem _).mp hv (fun i => i ∈ S) sy
    intro c hc j e nj
    by_cases h : c ∈ H
    · exact he (j,c) ((em _ _).mpr ⟨h,nj,e⟩)
    exact iff_of_false (fun h' => h ((edge hc e nj).mp (ss h'))) fun h' => h (ss h')
  let N : Group3 G A y y := {
    H := H, E := E, start := ym, exit := out, connected := conn
    edge := by
      rintro ⟨i,j⟩ he
      obtain ⟨hj,ni,e⟩ := (em _ _).mp he
      exact ⟨(edge (sub hj) e ni).mpr hj,hj,ni,e⟩
  }

  have cover (a) (ha : a ∈ A) (bad : ¬ DSep G {y} {a} (A \ {a})) :
      ∃ c ∈ N.H, a ∈ insert c (G c) := by
    by_contra hn
    apply bad
    have hu : {y} ∪ {a} ∪ (A \ {a}) = insert y A := by
      rw [union_assoc, ← insert_eq, ← insert_eq, ← erase_eq, insert_erase ha]
    apply sep_coloring (fun i => i ∈ H ∧ i ∉ A)
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact ⟨ym,yA⟩
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact fun h => h.2 ha
    rw [hu]
    intro c hc i hi ni j hj nj
    have prop (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A \ {a}) :
        (k ∈ H ∧ k ∉ A) ↔ c ∈ H := by
      have ne (h : c ∈ H) : k ∉ A := by
        intro m
        have e : k = a := by_contra fun h => nk (mem_sdiff.mpr ⟨m,by simp [h]⟩)
        exact hn ⟨c,h,e ▸ hk⟩
      rcases mem_insert.mp hk with rfl|e
      · exact ⟨And.left,fun h => ⟨h,ne h⟩⟩
      exact ⟨fun h => (edge hc e h.2).mp h.1,fun h => ⟨(edge hc e (ne h)).mpr h,ne h⟩⟩
    exact (prop i hi ni).trans (prop j hj nj).symm
  exact ⟨N,fun a ha => cover a ha (red _ ha)⟩

private theorem unmutes (hg : Acyclic G) (ab : Disjoint A B)
    (cover : ∀ i ∈ A, ∃ c ∈ H, i ∈ insert c (G c)) (ah : a ∈ H) (ha : a ∈ A)
    (mu : Muted G H A B a) : DSep G B {a} (A \ {a}) := by
  apply sepOne hg
  intro i hi j hj
  have e := mem_singleton.mp hj
  subst j
  rw [← erase_eq]
  let x := Binary.nil (Fin n)
  let u := Function.update x a 1
  refine Binary.distinguish hg (disjoint_right.mp ab hi) ha (z := u) (by simp [u]) ?_
  intro M
  have na := disjoint_left.mp ab ha
  let D (z) := marg (M.doJoint {a} z) A z
  have calc1 (w) : value M A B a w * marg M.joint B w = cond M.joint B A w * D w := by
    unfold value D cond
    rw [union_comm B A,mul_right_comm,div_mul_cancel₀ _ (massPos M _ _)]
    ring
  have inv (w) :
      cond M.joint B A w * D w = cond M.joint B A (Function.update w a 1) * D (Function.update w a 1) := by
    rw [← calc1,← calc1,invariant hg cover ah ha mu M w (Function.update w a 1)
      (fun i h => Function.update_of_ne h _ _),marg_congr M.joint B
      (z := Function.update w a 1) (z' := w) (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi na) _ _)]
  have keep (S : Finset (Fin n)) (sb : S ⊆ B) (z w) (hw : w ∈ off S z) : D w = D z := by
    have h := fixed_off (ab.symm.mono_left sb) hw
    unfold D
    rw [M.doJoint_congr {a} (x0 := w) (x0' := z) (by simpa using h a ha)]
    exact marg_congr _ _ h
  have eq (S U : Finset (Fin n)) (sb : S ⊆ B) (su : Disjoint S U) (eu : S ∪ U = B) :
      cond M.joint U A x * D x = cond M.joint U A u * D u := by
    rw [← sum_cond_set M su (ab.symm.mono_left sb),← sum_cond_set M su (ab.symm.mono_left sb) u,
      eu,show u = Function.update x a 1 from rfl,Adjustment.Signed.offUpdate (fun h => na (sb h)),
      sum_mul,sum_mul]
    refine sum_congr rfl fun z hz => ?_
    have hv : Function.update z a 1 ∈ off S u := by
      simp only [off,mem_filter,mem_univ,true_and]
      intro k hk
      by_cases e : k = a
      · simp [u,e]
      simp [u,Function.update_of_ne e,memOff3 hz k hk]
    have q := inv z
    rw [keep S sb _ _ hz,keep S sb _ _ hv] at q
    exact q
  have h := eq B ∅ Subset.rfl (by simp) (union_empty _)
  simp only [cond,empty_union,div_self (massPos M A _),one_mul] at h
  have g := eq (B.erase i) {i} (erase_subset _ _) (by simp)
    (by rw [union_comm,singleton_union,insert_erase hi])
  rw [h] at g
  exact mul_right_cancel₀ (M.marg_doJoint_pos _ _ _).ne' g

private theorem tensor (hg : Acyclic G) (hy : y ∉ A) (ab : Disjoint A B) (az : Disjoint A Z)
    (hv : Equal G y A B Z) (N : Group3 G A t y)
    (cov : ∀ a ∈ A, ∃ c ∈ N.H, a ∈ insert c (G c))
    (red : ∀ a ∈ A, ¬ DSep G B {a} (A \ {a})) (P : Test G) :
    left N.H A B P = left N.H A Z P := by
  have hn : ∀ a ∈ N.H ∩ A, ¬ Muted G N.H A B a := by
    intro a ha mu
    obtain ⟨ah,ha⟩ := mem_inter.mp ha
    exact red a ha (unmutes hg ab cov ah ha mu)
  let L := left (G := G) N.H A B
  let J := left (G := G) N.H A Z
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ A) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨P.k,P.M,P.x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,?_,by simp⟩
      have eq : L Q = 1 := by
        have h (x) : marg P.M.joint A x / marg P.M.joint A x = 1 :=
          div_self (positive_margin _ _ _).ne'
        simp only [L,Q,left,prod_const_one,mul_one,h]
        exact weights_one P.M ab P.x
      exact eq ▸ one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [pair3]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl
  have ok (U : Test G) (c : ∀ a ∈ N.H ∩ A, Center U a) : L U = J U :=
    identity hg hy ab az hv N U c
  have e := ok (pairTest P Q) fun a ha => pair_center P Q a (Or.inr (cq a ha))
  have eq := ok Q cq
  unfold L J at e eq
  rw [pair3,pair3,← eq] at e
  exact mul_right_cancel₀ nq e


private noncomputable def smooth (M : Model G (fun _ => Fin m)) (y : Fin n)
    (A B : Finset (Fin n)) (x : Vec n m) :=
  ∑ z ∈ off A x, cond M.joint A B z * cond M.joint {y} A z

private theorem equal_of (ya : y ∉ A) (yb : y ∉ B) (yz : y ∉ Z)
    (hv : ∀ m (M : Model G (fun _ => Fin m)) (x : Vec n m),
      smooth M y A B x = smooth M y A Z x) : Equal G y A B Z := by
  intro m M x g
  have aux (B : Finset (Fin n)) (yb : y ∉ B) :
      (∑ z ∈ off A x, cond M.joint A B z *
        (marg (fun w => g (w y) * M.joint w) A z / marg M.joint A z)) =
      ∑ v, g v * smooth M y A B (Function.update x y v) := by
    simp only [smooth,Adjustment.Signed.offUpdate ya,mul_sum]
    rw [sum_comm (s := univ) (t := off _ _)]
    apply sum_congr rfl
    intro z _
    rw [← test_marginal M.joint y g ya z,sum_div,mul_sum]
    apply sum_congr rfl
    intro v _
    rw [cond_congr M.joint A B (z := Function.update z y v) (z' := z)
      (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi (by simp [ya,yb])) _ _),
      cond,cond,singleton_union,marg_congr M.joint A (z := Function.update z y v) (z' := z)
        (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ya) _ _)]
    ring
  rw [aux _ yb,aux _ yz]
  exact sum_congr rfl fun _ _ => by rw [hv]

private theorem detect (hg : Acyclic G) (hy : y ∉ A) (ab : Disjoint A B) (az : Disjoint A Z)
    (hv : Equal G y A B Z)
    (rd : ∀ a ∈ A, ¬ DSep G {y} {a} (A \ {a}))
    (red : ∀ a ∈ A, ¬ DSep G B {a} (A \ {a})) (M : Model G (fun _ => Fin m)) (x : Vec n m) :
    cond M.joint A B x = cond M.joint A Z x := by
  obtain ⟨N,cov⟩ := group hy rd
  let K (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ A, j ∈ insert i (G i) → w j = x j then 1 else 0
  have loc (i z w) (he : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have e : (∀ j ∈ A, j ∈ insert i (G i) → z j = x j) ↔
        (∀ j ∈ A, j ∈ insert i (G i) → w j = x j) :=
      ⟨fun h j hj ji => (he j ji).symm.trans (h j hj ji),
        fun h j hj ji => (he j ji).trans (h j hj ji)⟩
    simp only [K,e]
  let P : Test G := ⟨m,M,x,K,loc,by intros; unfold K; split_ifs <;> simp⟩
  have ex (U : Finset (Fin n)) : left N.H A U P = cond M.joint A U x := by
    let f (w : Vec n m) := M.joint w * ∏ i ∈ N.H, K i w
    unfold left
    dsimp only [P]
    rw [sum_eq_single_of_mem x (by simp [off])]
    · have e : marg f A x = marg M.joint A x := by
        rw [marg_eq_agree,marg_eq_agree]
        refine sum_congr rfl fun w hw => ?_
        have h : ∏ i ∈ N.H, K i w = 1 :=
          prod_eq_one fun i _ => ite_eq_left fun j hj _ => mem_agree.mp hw j hj
        simp only [f,h,mul_one]
      rw [e,div_self (massPos _ _ _),mul_one]
    intro z hz ne
    have e : marg f A z = 0 := by
      rw [marg_eq_agree]
      refine sum_eq_zero fun w hw => ?_
      have g : ∏ i ∈ N.H, K i w = 0 := by
        obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
        have ja : j ∈ A := by_contra fun h => hj (memOff3 hz _ h)
        obtain ⟨c,hc,jc⟩ := cov _ ja
        exact prod_eq_zero hc (ite_eq_right fun h =>
          hj ((mem_agree.mp hw _ ja).symm.trans (h _ ja jc)))
      simp only [f,g,mul_zero]
    rw [e,zero_div,mul_zero]
  exact (ex B).symm.trans ((tensor hg hy ab az hv N cov red P).trans (ex Z))

theorem complete (hg : Acyclic G) (hy : y ∉ A) (yb : y ∉ B) (ab : Disjoint A B)
    (ha : a ∈ B) (rd : ∀ v ∈ A, ¬ DSep G {y} {v} (A \ {v}))
    (red : ∀ v ∈ A, ¬ DSep G B {v} (A \ {v}))
    (hv : ∀ m (M : Model G (fun _ => Fin m)) (x : Vec n m),
      smooth M y A B x = smooth M y A (B.erase a) x) :
    DSep G A {a} (B.erase a) := by
  have h := equal_of hy yb (show y ∉ B.erase a from fun h => yb (mem_of_mem_erase h)) hv
  have az := ab.mono_right (erase_subset a B)
  apply sepOne hg
  intro i hi j hj
  have e := mem_singleton.mp hj
  subst j
  let x := Binary.nil (Fin n)
  let u := Function.update x a 1
  have nb := disjoint_left.mp ab hi
  refine Binary.distinguish hg nb ha (z := u) (by simp [u]) ?_
  intro M
  have step (S : Finset (Fin n)) (as' : Disjoint A S) (z) :
      (∑ w ∈ off (A.erase i) z, cond M.joint A S w) = cond M.joint {i} S z := by
    have q := sum_cond_set M (disjoint_singleton_right.mpr (notMem_erase i A))
      (as'.mono_left (erase_subset i A)) z
    rwa [union_comm (A.erase i),singleton_union,insert_erase hi] at q
  have reduce (z) : cond M.joint {i} B z = cond M.joint {i} (B.erase a) z := by
    rw [← step _ ab,← step _ az]
    exact sum_congr rfl fun w _ => detect hg hy ab az h rd red M w
  rw [reduce,reduce]
  exact cond_congr _ _ _ fun k hk => (Function.update_of_ne
    (ne_of_mem_of_not_mem hk (show a ∉ {i} ∪ B.erase a by simp [(ne_of_mem_of_not_mem ha nb)])) _ _).symm

end Bridge

namespace Serial
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B H Z : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)} {card : Fin n → ℕ}

private noncomputable def run (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond P A B z * (cond P B {t} z * cond P {y} A z)

private def Valid (G : Graph (Fin n)) (t y : Fin n) (R : Fin 4 → Finset (Fin n)) :=
  ∀ (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)),
    run M.joint t y (R 2) (R 3) x = marg M.joint {y} x

private theorem wvalid (hr : Binding R t y) (hv : Valid G t y R)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ) (x : ∀ i, Fin (card i)) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (R 3) z *
      (cond M.joint (R 3) {t} z *
      (marg (fun w => g (w y) * M.joint w) (R 2) z / marg M.joint (R 2) z))) =
      ∑ w, g (w y) * M.doJoint ∅ x w := by
  classical
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have yu : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  have eq (v : Fin (card y)) :
      (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (R 3) z *
        (cond M.joint (R 3) {t} z *
          (marg M.joint (insert y (R 2)) (Function.update z y v) /
            marg M.joint (R 2) z))) =
      marg (M.doJoint ∅ x) (insert y ∅) (Function.update x y v) := by
    have e := hv card M (Function.update x y v)
    rw [M.doJoint_empty,insert_empty,← e,run]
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
      rw [cm (R 2) _ (by simp [ya,yb]),cm (R 3) _ (by simp [yb,Ne.symm ty])]
      simp only [cond]
      rw [← insert_eq, marg_congr M.joint (R 2) (z' := z)
        (z := Function.update z y v) (fun i hi => Function.update_of_ne
          (ne_of_mem_of_not_mem hi (by simp [ya])) _ _)]
  have e := congrArg (fun f : Fin (card y) → ℝ => ∑ v, g v * f v) (funext eq)
  rw [test_marginal _ _ _ (notMem_empty _) _,marg_empty] at e
  rw [← e]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := off _ _)]
  apply sum_congr rfl
  intro z _
  rw [← test_marginal M.joint y g (by simp [ya]) z, sum_div, mul_sum, mul_sum]
  apply sum_congr rfl
  intro v _
  ring

private theorem fullTransfer (hr : Binding R t y) (hv : Valid G t y R)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ)
    (x : ∀ i, Fin (card i)) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (D : Finset (Fin n)) (ht : Disjoint H D)
    (hd : ∀ N : Model G (fun i => Fin (card i)),
      (∑ w, g (w y) * N.doJoint ∅ x w) = ∑ w, g (w y) * N.doJoint D x w)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (R 2) z = 0)
    (target : ∀ S : Finset (Fin n), Disjoint S D → S ≠ H →
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (R 3) z *
      (cond M.joint (R 3) {t} z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (R 2) z /
        marg M.joint (R 2) z))) =
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, L i w (w i) := by
  classical
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (R 2) z
  let goal := ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, f w i
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) (R 2) z = (1-s)^H.card * q z := by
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
    have sub : H ⊆ U := fun i hi => mem_sdiff.mpr ⟨mem_univ _,
      disjoint_left.mp ht hi⟩
    rw [sum_eq_single_of_mem H (mem_powerset.mpr sub)]
    · simp only [goal,mul_sum]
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
  let d := b
  let numer (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) (a ∪ d) z * (marg (P s) (b ∪ {t}) z * q z)
  let denom (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) d z * (marg (P s) {t} z * marg (P s) a z)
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
        (cond (P s) b {t} z * (q z / marg (P s) a z)) := by
    simp only [numer,denom,cond,div_mul_div_comm]
  have h : ∑ z ∈ off (a ∪ b) x, numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) ⟨0,deg_const _ _⟩))
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) (pol _ _)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le
      have eq := wvalid hr hv N g x
      rw [hd,he,e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [← eq,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [frac,signed]
      change _ = cond (P s) a d z * (cond (P s) b {t} z * (_ / marg (P s) a z))
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (mul_pos (positive_margin _ _ _) (positive_margin _ _ _))
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [frac,ep] at h
  exact h

theorem fullIdentity (hG : Acyclic G) (hr : Binding R t y)
    (hv : Valid G t y R)
    (N : Group3 G (R 2) y y)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ R 2 → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (R 3) z *
      (cond M.joint (R 3) {t} z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (R 2) z /
        marg M.joint (R 2) z))) =
      ∑ w, M.doJoint ∅ x w * ∏ i ∈ N.H, K i w := by
  classical
  obtain ⟨_,ta,_,ya,_,ab⟩ := apart hr
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := flag3 N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply flag3_local N loc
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
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (R 2) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG (by simp [ya]) N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)
  let D : Finset (Fin n) := ∅
  have target (S : Finset (Fin n)) (_ : Disjoint S D) (ne : S ≠ N.H) :
      ∑ w, g (w y) * (wide M).doJoint D z w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG (by simp [ya]) N K S ne _ _ (fun _ _ _ _ _ _ => mem_univ _)
    intro i hi it j w
    have h : (∀ a ∈ D, reverseBit w i j a = z a) ↔ ∀ a ∈ D, w a = z a :=
      forall₂_congr fun a ha => by
        rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ D by simp [D]))]
    simp only [Model.doJoint,h,inv]
    split <;> rfl
  have e := fullTransfer hr hv (wide M) g z N.H L ll (flag3_norm hG N M K norm)
    (fun i w v => flag3_bound N bound i _) D (by simp [D]) (fun _ => rfl) zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,flag3_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) (R 2) u / marg (wide M).joint (R 2) u =
        marg (fun w => M.joint w * k w) (R 2) (core ∘ u) / marg M.joint (R 2) (core ∘ u) := by
    have h := wide_marg M (R 2) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio,projected_do hG] at e
  rw [projected_adjust M z ta (apart hr).2.2.1 ab (fun v => marg (fun w => M.joint w * k w) (R 2) v /
    marg M.joint (R 2) v),zx] at e
  exact e

private noncomputable def left3 (H A B : Finset (Fin n)) (t : Fin n) (P : Test G) :=
  ∑ z ∈ off (A ∪ B) P.x, cond P.M.joint A B z * (cond P.M.joint B {t} z *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) A z / marg P.M.joint A z))

private theorem pair3 (P Q : Test G) (H : Finset (Fin n)) :
    left3 H A B t (pairTest P Q) = left3 H A B t P * left3 H A B t Q := by
  let f (U : Test G) (z : Vec n U.k) :=
    cond U.M.joint A B z * (cond U.M.joint B {t} z *
      (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) A z / marg U.M.joint A z))
  have e (U : Test G) : left3 H A B t U = marg (f U) (A ∪ B)ᶜ U.x := by
    unfold left3 marg off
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
      marg (fun z => (pairTest P Q).M.joint z * ∏ i ∈ H, (pairTest P Q).K i z) A w =
      marg (fun z => P.M.joint z * ∏ i ∈ H, P.K i z) A (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) A (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g A w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib]
    ring
  have eq : f (pairTest P Q) = fun z => f P (fstV z) * f Q (sndV z) := by
    funext z
    simp only [f,cond,mv,mk,← div_mul_div_comm]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

private def Silent (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → left3 H A B t P = 0


private noncomputable def ratio3 (M : Model G (fun _ => Fin m))
    (A B : Finset (Fin n)) (t a : Fin n) (x : Vec n m) :=
  adjusted M A B t x * (marg (M.doJoint {a} x) A x / marg M.joint A x)

private theorem evalRatio3 (ha : a ∈ A) (ab : Disjoint A B) (_at : t ∉ A) (tb : t ∉ B)
    (M : Model G (fun _ => Fin m)) (x u : Vec n m) (hu : ∀ i ∉ A, u i = x i) :
    (∑ z ∈ off (A ∪ B) x, cond M.joint A B z * (cond M.joint B {t} z *
      (marg (fun w => if ∀ j ∈ A, w j = u j then M.joint w / M.cpt a w (w a) else 0)
        A z / marg M.joint A z))) = ratio3 M A B t a u := by
  classical
  let g (w : Vec n m) := if ∀ j ∈ A, w j = u j then M.joint w / M.cpt a w (w a) else 0
  have eq : marg g A u = marg (M.doJoint {a} u) A u := by
    simp only [marg_eq_agree]
    apply sum_congr rfl
    intro w hw
    have ww := mem_agree.mp hw
    have hwa : ∀ i ∈ ({a} : Finset (Fin n)), w i = u i := by simpa using ww _ ha
    rw [Model.doJoint,ite_eq_left hwa, show g w = M.joint w / M.cpt a w (w a) from ite_eq_left (fun j h => ww j h)]
    rw [Model.joint, ← prod_sdiff (subset_univ ({a} : Finset (Fin n))), prod_singleton,
      mul_div_cancel_right₀ _ (M.pos _ _ _).ne']
  unfold ratio3 adjusted
  rw [sum_mul]
  symm
  have sub : off B u ⊆ off (A ∪ B) x := by
    intro z hz
    simp only [off,mem_filter,mem_univ,true_and,mem_union,not_or] at hz ⊢
    exact fun i hi => (hz i hi.2).trans (hu i hi.1)
  refine Eq.trans ?_ (sum_subset sub ?_)
  · apply sum_congr rfl
    intro z hz
    simp only [off,mem_filter,mem_univ,true_and] at hz
    have ze : ∀ i ∈ A, z i = u i := fun i hi => hz i (disjoint_left.mp ab hi)
    rw [mul_assoc, marg_congr M.joint A ze, marg_congr g A ze,eq]
  · intro z hz nz
    simp only [off,mem_filter,mem_univ,true_and,mem_union,not_or] at hz nz
    have e : marg g A z = 0 := by
      rw [marg_eq_agree]
      apply sum_eq_zero
      intro w hw
      apply ite_eq_right
      intro h
      apply nz
      intro i hi
      by_cases hia : i ∈ A
      · exact (mem_agree.mp hw i hia).symm.trans (h i hia)
      exact (hz i ⟨hia,hi⟩).trans (hu i hia).symm
    change _ * (_ * (marg g A z / _)) = _
    rw [e,zero_div,mul_zero,mul_zero]


-- The remaining constraint contains neither Y nor the outcome component.
private def Stable3 (G : Graph (Fin n)) (A B : Finset (Fin n)) (t a : Fin n) : Prop :=
  ∀ (m : ℕ) (M : Model G (fun _ => Fin m)) (x u : Vec n m),
    (∀ i, i ≠ a → u i = x i) → ratio3 M A B t a x = ratio3 M A B t a u

private theorem silent_stable (hG : Acyclic G) (ht : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (cover : ∀ i ∈ A, ∃ c ∈ H, i ∈ insert c (G c))
    (ah : a ∈ H) (ha : a ∈ A) (mu : Silent G H A B t a) : Stable3 G A B t a := by
  classical
  intro m M x u hx
  let δ (z w : Vec n m) : ℝ := if w a = z a then 1 else 0
  let r (w : Vec n m) := (δ x w - δ u w) / M.cpt a w (w a)
  let C := 1 + ∑ w, |r w|
  have cp : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => abs_nonneg _)
  let L (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → w j = x j then 1 else 0
  let K (i : Fin n) (w : Vec n m) := L i w * (if i = a then r w / C else 1)
  have loc (i z w) (h : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have e : L i z = L i w := by
      have hh : (∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → z j = x j) ↔
          (∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → w j = x j) := by
        exact ⟨fun g j hj n e => (h j e).symm.trans (g _ hj n e),
          fun g j hj n e => (h j e).trans (g _ hj n e)⟩
      simp only [L,hh]
    by_cases ei : i = a
    · subst i
      simp only [K,e,r,δ,h a (mem_insert_self _ _),M.local_ a z w
        (fun j hj => h j (mem_insert_of_mem hj))]
    simp only [K,e,ite_eq_right ei]
  have bd (i w) : |K i w| ≤ 1 := by
    have h : |r w / C| ≤ 1 := by
      rw [abs_div,abs_of_pos cp,div_le_one cp]
      exact le_add_of_nonneg_of_le zero_le_one
        (single_le_sum (f := fun z => |r z|) (fun _ _ => abs_nonneg _) (mem_univ w))
    unfold K L
    split_ifs <;> simp [h]
  let P : Test G := ⟨m,M,x,K,loc,bd⟩
  have cen : Center P a := by
    intro z
    change (∑ v, M.cpt a z v * K a (Function.update z a v)) = 0
    have eq (v) : M.cpt a z v * K a (Function.update z a v) =
        (L a z / C) * ((if v = x a then 1 else 0) - (if v = u a then 1 else 0)) := by
      have el : L a (Function.update z a v) = L a z := by
        unfold L
        congr 1
        apply propext
        apply forall_congr'; intro j
        apply forall_congr'; intro _
        apply forall_congr'; intro ne
        rw [Function.update_of_ne ne]
      have em : M.cpt a (Function.update z a v) = M.cpt a z := by
        apply M.local_
        obtain ⟨rank,hh⟩ := hG
        exact fun j hj => Function.update_of_ne (ne_of_apply_ne rank (ne_of_lt (hh _ _ hj))) _ _
      simp only [K,el,r,δ,ite_true,Function.update_self,em]
      rw [mul_left_comm,← mul_div_assoc,mul_div_cancel₀ _ (M.pos _ _ _).ne']
      ring
    simp only [eq,← mul_sum,sum_sub_distrib]
    simp
  let f (z w : Vec n m) := if ∀ j ∈ A, w j = z j then M.joint w / M.cpt a w (w a) else 0
  have eq (w) : C * (M.joint w * ∏ i ∈ H, K i w) = f x w - f u w := by
    have e : (∏ i ∈ H, K i w) = (∏ i ∈ H, L i w) * (r w / C) := by
      simp only [K,prod_mul_distrib,prod_ite_eq',ite_eq_left ah]
    rw [e]
    by_cases h : ∀ j ∈ A, j ≠ a → w j = x j
    · have px : (∏ i ∈ H, L i w) = 1 :=
        prod_eq_one fun i _ => ite_eq_left fun j hj ne _ => h j hj ne
      have p (z : Vec n m) (hz : ∀ i, i ≠ a → z i = x i) :
          (∀ j ∈ A, w j = z j) ↔ w a = z a := by
        refine ⟨fun hh => hh _ ha,fun he j hj => ?_⟩
        by_cases ne : j = a
        · exact ne.symm ▸ he
        exact (h j hj ne).trans (hz j ne).symm
      rw [px,one_mul,mul_left_comm,mul_div_cancel₀ _ cp.ne']
      simp only [f,p x (fun _ _ => rfl),p u hx,r,δ]
      split_ifs <;> ring
    obtain ⟨j,hj⟩ := not_forall.mp h
    obtain ⟨hj,hj'⟩ := not_imp.mp hj
    obtain ⟨ne,no⟩ := not_imp.mp hj'
    obtain ⟨c,hc,e⟩ := cover j hj
    have l : L c w = 0 := ite_eq_right fun h => no (h j hj ne e)
    have fx : f x w = 0 := ite_eq_right fun h => no (h j hj)
    have fu : f u w = 0 := ite_eq_right fun h => no ((h j hj).trans (hx j ne))
    rw [prod_eq_zero hc l,fx,fu]; ring
  have mm (z) : C * marg (fun w => M.joint w * ∏ i ∈ H, K i w) A z =
      marg (f x) A z - marg (f u) A z := by
    simp only [marg,mul_sum,eq,sum_sub_distrib]
  apply sub_eq_zero.mp
  rw [← evalRatio3 ha ab ht tb M x x (fun _ _ => rfl),
    ← evalRatio3 ha ab ht tb M x u (fun i hi => hx i (fun e => hi (e.symm ▸ ha))),
    ← sum_sub_distrib]
  refine Eq.trans ?_ ((congrArg (C * ·) (mu P cen)).trans (mul_zero _))
  unfold left3
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  dsimp only [P]
  rw [mul_left_comm C, mul_left_comm C, ← mul_div_assoc C, mm]
  unfold f
  ring


private theorem fullTensor (hG : Acyclic G) (hr : Binding R t y)
    (hv : Valid G t y R)
    (N : Group3 G (R 2) y y)
    (hn : ∀ a ∈ N.H ∩ R 2, ¬ Silent G N.H (R 2) (R 3) t a)
    (P : Test G) :
    left3 N.H (R 2) (R 3) t P =
      rhsV N.H ∅ P := by
  let L := left3 (G := G) N.H (R 2) (R 3) t
  let J := rhsV (G := G) N.H ∅
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ R 2) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨P.k,P.M,P.x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,?_,by simp⟩
      have eq : L Q = 1 := by
        have h (x) : marg P.M.joint (R 2) x / marg P.M.joint (R 2) x = 1 :=
          div_self (positive_margin _ _ _).ne'
        simp only [L,Q,left3,prod_const_one,mul_one,h]
        exact weight_sum _ (joint_pos _) (apart hr).2.1 (apart hr).2.2.1 (apart hr).2.2.2.2.2 P.x
      exact eq ▸ one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [pair3]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl
  have ok (U : Test G) (c : ∀ a ∈ N.H ∩ R 2, Center U a) : L U = J U :=
    fullIdentity hG hr hv N U.M U.x U.K U.loc U.bd
      (fun i hi ha => c i (mem_inter.mpr ⟨hi,ha⟩))
  have e := ok (pairTest P Q) fun a ha => pair_center P Q a (Or.inr (cq a ha))
  have eq := ok Q cq
  unfold L J at e eq
  rw [pair3,pair_rhs,← eq] at e
  exact mul_right_cancel₀ nq e

open Bridge

private theorem sumSmooth (M : Model G (fun _ => Fin m)) (tb : t ∉ B) (ta : t ∉ A) (ab : Disjoint A B)
    (x : Vec n m) :
    ∑ v, smooth M t B A (Function.update x t v) = 1 := by
  unfold smooth
  simp only [Adjustment.Signed.offUpdate tb,const_cond M.joint tb ta]
  rw [sum_comm]
  simp only [← mul_sum,sum_cond_one _ tb _ (positive_margin M _ _),mul_one]
  exact weights_one M ab.symm x

private theorem smoothAdj (M : Model G (fun _ => Fin m)) (ab : Disjoint A B)
    (tb : t ∉ B) (x : Vec n m) :
    adjusted M A B t x * marg M.joint {t} x =
      smooth M t B A x * marg M.joint A x := by
  unfold adjusted smooth
  rw [sum_mul,sum_mul]
  apply sum_congr rfl
  intro w hw
  have eq (S : Finset (Fin n)) (d : Disjoint B S) :
      marg M.joint S w = marg M.joint S x := marg_congr _ _ (fixed_off d hw)
  rw [← eq A ab.symm,← eq {t} (disjoint_singleton_right.mpr tb)]
  simp only [cond]
  rw [union_comm B A,union_comm B {t},mul_assoc,div_mul_cancel₀ _ (massPos M _ _),
    mul_right_comm (_ / _) (_ / _),div_mul_cancel₀ _ (massPos M _ _)]
  ring

theorem eraseSmooth (M : Model G (fun _ => Fin m)) (ta : t ∉ A) (ab : Disjoint A B)
    (ha : a ∈ A) (x : Vec n m)
    (hv : ∀ u, smooth M t B A x = smooth M t B A (Function.update x a u)) :
    smooth M t B A x = smooth M t B (A.erase a) x := by
  have nb := disjoint_left.mp ab ha
  have ne := ne_of_mem_of_not_mem ha ta
  let K := A.erase a
  have he := sum_cond_one M.joint (notMem_erase a A) x (positive_margin M _ _)
  calc
    _ = ∑ u, smooth M t B A (Function.update x a u) * cond M.joint {a} K (Function.update x a u) := by
      simp only [← hv,← mul_sum]
      rw [show (∑ u, cond M.joint {a} K (Function.update x a u)) = 1 from he,mul_one]
    _ = _ := by
      simp only [smooth,Adjustment.Signed.offUpdate nb,const_cond _ (show a ∉ ({t} : Finset _) by simp [ne]) nb,
        sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun z hz => ?_
      have eq : ∀ u, cond M.joint {a} K (Function.update x a u) =
          cond M.joint {a} K (Function.update z a u) := by
        intro u
        apply cond_congr
        intro j hj
        by_cases ja : j = a
        · simp [ja]
        rw [Function.update_of_ne ja,Function.update_of_ne ja]
        exact (memOff3 hz _ (disjoint_left.mp ab (mem_of_mem_erase
          ((mem_union.mp hj).resolve_left (by simpa using ja))))).symm
      have h := tot M B K nb (notMem_erase a A) z
      rw [show insert a K = A from insert_erase ha] at h
      simp only [eq,mul_right_comm _ (cond M.joint {t} B z),← sum_mul,h]
      rfl

private theorem mutedSep (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ A) (st : Stable3 G A B t a)
    (rd : ∀ v ∈ B, ¬ DSep G {t} {v} (B \ {v})) (red : ∀ v ∈ B, ¬ DSep G A {v} (B \ {v})) :
    DSep G B {a} (A \ {a}) := by
  rw [← erase_eq]
  apply Bridge.complete hg tb ta ab.symm ha rd red
  intro m M x
  apply eraseSmooth M ta ab ha
  intro v
  let u := Function.update x a v
  have at' := ne_of_mem_of_not_mem ha ta
  let D (z) := marg (M.doJoint {a} z) A z
  have eq (w) : ratio3 M A B t a w * marg M.joint {t} w = smooth M t B A w * D w := by
    unfold ratio3 D
    rw [mul_right_comm,smoothAdj M ab tb,mul_assoc,mul_div_cancel₀ _ (massPos M _ _)]
  have inv (z w : Vec n m) (h : ∀ i, i ≠ a → w i = z i) :
      smooth M t B A z * D z = smooth M t B A w * D w := by
    rw [← eq,← eq,st m M z w h,marg_congr M.joint {t} (z := w) (z' := z)
      (by simpa using h t at'.symm)]
  have keep (z) (j) : D (Function.update z t j) = D z := by
    unfold D
    rw [M.doJoint_congr {a} (x0' := z) (by simp [Function.update_of_ne at'])]
    exact marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ta) _ _
  have h (j) : smooth M t B A (Function.update x t j) * D x =
      smooth M t B A (Function.update u t j) * D u := by
    rw [← keep x j,← keep u j]
    apply inv
    intro i hi
    by_cases e : i = t
    · simp [e]
    simp [u,Function.update_of_ne e,Function.update_of_ne hi]
  have e := sum_congr (s₁ := univ) rfl (fun j _ => h j)
  rw [← sum_mul,← sum_mul,sumSmooth M tb ta ab,sumSmooth M tb ta ab,one_mul,one_mul] at e
  have q := inv x u (fun i hi => Function.update_of_ne hi _ _)
  rw [e] at q
  exact mul_right_cancel₀ (M.marg_doJoint_pos _ _ _).ne' q
private theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G {y} {v} A ∨ DSep G B {v} A)
    (x : ∀ i, Fin (card i)) :
    run M.joint t y (insert v A) B x = run M.joint t y A B x := by
  unfold run
  rw [insert_union, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  have h := eliminatePair M (A := A) (D := B) (Y := {y}) (E := A)
    (c := v) (by simp [ha,hb]) (by simp [ha,ht,hy])
  simp only [condEq M.joint (show v ∉ B ∪ {t} by simp [ht,hb]) z,
    mul_left_comm (cond M.joint _ B _) (cond M.joint B {t} z),← mul_sum]
  refine congrArg (cond M.joint B {t} z * ·) (h ?_ z)
  rcases hd with hd|hb'
  · left; intro w; rw [← singleton_union,markov hG M hd]
  · right; intro w; rw [union_comm,markov hG M hb'.symm]

private theorem delB (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : dropB G t y v A B) (x : ∀ i, Fin (card i)) :
    run M.joint t y A (insert v B) x = run M.joint t y A B x := by
  unfold run
  rw [union_insert, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  have h := eliminatePair M (A := B) (D := {t}) (Y := A) (E := B)
    (c := v) (by simp [ht,hb]) (by simp [ha,hb])
  simp only [condEq M.joint (show v ∉ {y} ∪ A by simp [ht,hy,ha]) z,
    ← mul_assoc]
  simp only [mul_comm (cond M.joint A _ _),← sum_mul]
  refine congrArg (· * cond M.joint {y} A z) (h ?_ z)
  rcases hd with hd|hd
  · left; intro w; rw [← singleton_union,markov hG M hd]
  · right; intro w; rw [union_comm,markov hG M hd.symm]

private theorem serialMass (hg : Acyclic G) (hr : Binding R t y)
    (hv : Valid G t y R) (N : Group3 G (R 2) y y)
    (cov : ∀ a ∈ R 2, ∃ c ∈ N.H, a ∈ insert c (G c))
    (hn : ∀ a ∈ N.H ∩ R 2, ¬ Silent G N.H (R 2) (R 3) t a)
    (M : Model G (fun _ => Fin m)) (x : Vec n m) :
    adjusted M (R 2) (R 3) t x = marg M.joint (R 2) x := by
  let A := R 2
  let B := R 3
  let K (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ A, j ∈ insert i (G i) → w j = x j then 1 else 0
  have loc (i z w) (he : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have e : (∀ j ∈ A, j ∈ insert i (G i) → z j = x j) ↔
        (∀ j ∈ A, j ∈ insert i (G i) → w j = x j) :=
      ⟨fun h j hj ji => (he j ji).symm.trans (h j hj ji),
        fun h j hj ji => (he j ji).trans (h j hj ji)⟩
    simp only [K,e]
  let P : Test G := ⟨m,M,x,K,loc,by intros; unfold K; split_ifs <;> simp⟩
  let f (w : Vec n m) := M.joint w * ∏ i ∈ N.H, K i w
  have val (w : Vec n m) : f w = if ∀ i ∈ A, w i = x i then M.joint w else 0 := by
    split
    next h =>
      have eq : ∏ i ∈ N.H, K i w = 1 := prod_eq_one fun i _ => ite_eq_left fun j hj _ => h _ hj
      simp [f,eq]
    next h =>
      push Not at h
      obtain ⟨i,hi,ne⟩ := h
      obtain ⟨c,hc,ci⟩ := cov _ hi
      have eq : ∏ j ∈ N.H, K j w = 0 := prod_eq_zero hc
        (ite_eq_right (fun h => ne (h i hi ci)))
      simp [f,eq]
  have mass (z : Vec n m) :
      marg f A z = if ∀ i ∈ A, z i = x i then marg M.joint A z else 0 := by
    rw [marg_eq_agree,marg_eq_agree,ite_sum_zero]
    exact sum_congr rfl fun w hw => by
      rw [val]; have e := mem_agree.mp hw
      simp only [show (∀ i ∈ A, w i = x i) ↔ ∀ i ∈ A, z i = x i from
        forall₂_congr fun i hi => by rw [e i hi]]
  have rhs : rhsV N.H ∅ P = marg M.joint A x := by
    simp only [rhsV,P,M.doJoint_empty]
    change ∑ w, f w = _
    simp only [val,marg,sum_filter]
  rw [← rhs,← fullTensor hg hr hv N hn P]
  change adjusted M A B t x = ∑ z ∈ off (A ∪ B) x, cond M.joint A B z *
      (cond M.joint B {t} z * (marg f A z / marg M.joint A z))
  have sub : off B x ⊆ off (A ∪ B) x := by
    intro z hz
    simp only [off,mem_filter] at hz ⊢
    exact ⟨mem_univ _,fun j hj => hz.2 _ (fun h => hj (mem_union_right _ h))⟩
  refine Eq.trans ?_ (sum_subset sub ?_)
  · apply sum_congr rfl
    intro z hz
    rw [mass,ite_eq_left (fixed_off (hr.disjoint 3 2 (by decide)) hz),div_self (massPos _ _ _),mul_one]
  intro z hz nz
  have ne : ¬ ∀ i ∈ A, z i = x i := by
    intro h
    apply nz
    simp only [off,mem_filter,mem_univ,true_and]
    intro i hi
    by_cases ia : i ∈ A
    · exact h _ ia
    exact memOff3 hz _ (by simp [ia,hi])
  rw [mass,ite_eq_right ne,zero_div,mul_zero,mul_zero]

private theorem serialDrop (hg : Acyclic G) (hr : Binding R t y)
    (hv : Valid G t y R)
    (ra : ∀ a ∈ R 2, ¬ DSep G {y} {a} (R 2 \ {a}) ∧ ¬ DSep G (R 3) {a} (R 2 \ {a}))
    (rb : ∀ b ∈ R 3, ¬ dropB G t y b (R 2) (R 3 \ {b})) : R 2 = ∅ := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have rd (b) (hb : b ∈ R 3) : ¬ DSep G {t} {b} (R 3 \ {b}) := fun h => rb b hb (.inr h)
  have red (b) (hb : b ∈ R 3) : ¬ DSep G (R 2) {b} (R 3 \ {b}) := fun h => rb b hb (.inl h)
  obtain ⟨N,cov⟩ := Bridge.group ya (fun i hi => (ra _ hi).1)
  have hn : ∀ a ∈ N.H ∩ R 2, ¬ Silent G N.H (R 2) (R 3) t a := by
    intro a ha mu
    obtain ⟨ah,ha⟩ := mem_inter.mp ha
    exact (ra _ ha).2 (mutedSep hg ta tb ab ha (silent_stable hg ta tb ab cov ah ha mu) rd red)
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  apply (ra _ ha).2
  rw [← erase_eq]
  apply Bridge.complete hg tb ta ab.symm ha rd red
  intro m M x
  apply eraseSmooth M ta ab ha
  intro v
  have h (w) : smooth M t (R 3) (R 2) w = marg M.joint {t} w := by
    have k := smoothAdj M ab tb w
    rw [serialMass hg hr hv N cov hn,mul_comm] at k
    exact mul_right_cancel₀ (massPos M _ _) k.symm
  rw [h,h]
  exact marg_congr _ _ fun i hi => (Function.update_of_ne
    (ne_of_mem_of_not_mem hi (by simp [ne_of_mem_of_not_mem ha ta])) _ _).symm

end Serial

namespace Serial
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B X Y Z : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)} {card : Fin n → ℕ}

private theorem upstream (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    (h : a ∉ ancestors G A) (x : ∀ i, Fin (card i)) :
    marg (M.doJoint {a} x) A x = marg M.joint A x := by
  let K (i : Fin n) (z : ∀ i, Fin (card i)) (v : Fin (card i)) :=
    if i = a then (if v = x i then (1:ℝ) else 0) else M.cpt i z v
  have hK (i : Fin n) (z z' : ∀ i, Fin (card i)) (h : ∀ j ∈ G i, z j = z' j) :
      K i z = K i z' := by
    funext v
    simp [K, M.local_ i z z' h]
  have hn (i : Fin n) (z : ∀ i, Fin (card i)) : ∑ v, K i z v = 1 := by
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

private theorem stepB (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D_2 1).HoldsSets G (isolateRole R 1 v) ↔
    dropB G t y v (R 2) (R 3 \ {v}) := by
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
  simp [D_2,dropB, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h2,h3,h4]
private theorem stepA (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D_2 0).HoldsSets G (isolateRole R 0 v) ↔
    (DSep G {v} (R 3) (R 2 \ {v}) ∧ t ∉ ancestors G (R 2 \ {v}) ∧ t ∉ ancestors G {v}) ∨
    DSep (bar G {t}) {v} {y} (R 2 \ {v}) := by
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


private theorem upMono (ht : t ∉ ancestors G A) (h : B ⊆ A) : t ∉ ancestors G B := by
  intro k
  obtain ⟨b,hb,p⟩ := anc_iff_reaches.mp k
  exact ht (anc_iff_reaches.mpr ⟨_,h hb,p⟩)

private theorem upUnion (ha : t ∉ ancestors G A) (hb : t ∉ ancestors G B) :
    t ∉ ancestors G (A ∪ B) := by
  intro h
  obtain ⟨b,hb',p⟩ := anc_iff_reaches.mp h
  exact (mem_union.mp hb').elim (fun i => ha (anc_iff_reaches.mpr ⟨_,i,p⟩))
    (fun i => hb (anc_iff_reaches.mpr ⟨_,i,p⟩))

private theorem liftSep (ht : t ∉ ancestors G (X ∪ Y ∪ Z))
    (h : DSep (under G {t}) X Y Z) : DSep G X Y Z := by
  have hm := ancCut (G := G) (t := t) (S := X ∪ Y ∪ Z) (Or.inr ht)
  have s (i) (hi : i ∈ ancestors G (X ∪ Y ∪ Z)) : G i ⊆ under G {t} i :=
    fun _ e => mem_sdiff.mpr ⟨e,fun q => ht (mem_singleton.mp q ▸ ancestors_parent_closed _ _ hi e)⟩
  apply transferSep h
  intro i j _ _ h
  obtain ⟨u,v,w⟩ := h
  refine ⟨hm u,hm v,?_⟩
  rcases w with e|e|⟨c,hc,p,q⟩
  · exact .inl (s _ u e)
  · exact .inr (.inl (s _ v e))
  exact .inr (.inr ⟨c,hm hc,s c hc p,s c hc q⟩)

private theorem toBar (hg : Acyclic G) (hy : y ≠ t) (ya : y ∉ A) (ha : a ∈ A)
    (ht : t ∉ ancestors G A)
    (h : DSep (under G {t}) {y} {a} (A \ {a})) : DSep (bar G {t}) {a} {y} (A \ {a}) := by
  obtain ⟨P,py,pa,cl⟩ := Adjustment.ofSep h
  have ty : t ∉ A := fun f => ht (seed_mem_ancestors _ _ f)
  have eq : {y} ∪ {a} ∪ (A \ {a}) = insert y A := by
    rw [union_assoc,singleton_union,singleton_union,← erase_eq,insert_erase ha]
  rw [eq] at cl
  let U := ancestors (under G {t}) (insert y A)
  have reach (i) (ni : i ≠ t) (hi : Reach G t i) (p : Reach G i y) : P i := by
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact py _ (mem_singleton_self _) (fun e => ya (mem_sdiff.mp e).1)
    | @head i j e q ih =>
      have tj := hi.tail e
      have jn : j ≠ t := by
        intro h
        subst j
        exact mem_parent_no_reverse hg e hi
      have un : Reach (under G {t}) j y := reach_under_of_no_through _ q (by
        rintro k hk ⟨r,_⟩
        obtain rfl := mem_singleton.mp hk
        exact reaches_asymm_of_ne hg tj jn r)
      have n (k) (r : Reach G t k) : k ∉ A \ {a} :=
        fun h => ht (anc_iff_reaches.mpr ⟨_,(mem_sdiff.mp h).1,r⟩)
      exact (cl j (anc_iff_reaches.mpr ⟨_,mem_insert_self _ _,un⟩) i
        (mem_insert_of_mem (mem_sdiff.mpr ⟨e,by simp [ni]⟩)) j (mem_insert_self _ _)
        (n _ hi) (n _ tj)).mpr (ih jn tj)
  apply DSep.symm
  refine sep_coloring (fun i => i = t ∨ P i) ?_ ?_ ?_
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact Or.inr (py _ (mem_singleton_self _) (by simp [ya]))
  · intro i hi
    have e := mem_singleton.mp hi
    subst i
    exact not_or.mpr ⟨ne_of_mem_of_not_mem ha ty,pa _ (mem_singleton_self _) (by simp)⟩
  rw [eq]
  intro c hc i hi ni j hj nj
  by_cases ct : c = t
  · subst c
    simp [bar] at hi hj
    rw [hi,hj]
  have s : (bar G {t}).Sub G := by intro c; unfold bar; split; exact empty_subset _; exact Subset.rfl
  obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
  have pc := reaches_sub s p
  have cu : c ∈ U := by
    refine anc_iff_reaches.mpr ⟨_,hv,?_⟩
    clear pc hv
    induction p with
    | refl => exact .refl
    | @tail k l q e ih =>
      have kn : k ≠ t := by
        rintro rfl
        exact ct (root_source (G := bar G {k}) (by simp [bar]) q)
      exact ih.tail (mem_sdiff.mpr ⟨s _ e,by simp [kn]⟩)
  have f (i j) (hi : i ∈ insert c (bar G {t} c)) (ni : i ∉ A \ {a})
      (hj : j ∈ insert c (bar G {t} c)) (nj : j ∉ A \ {a}) :
      (i = t ∨ P i) → j = t ∨ P j := by
    by_cases jt : j = t
    · exact fun _ => .inl jt
    have incl (k) (hk : k ∈ insert c (bar G {t} c)) (kn : k ≠ t) :
        k ∈ insert c (under G {t} c) :=
      (mem_insert.mp hk).elim (fun h => mem_insert.mpr (.inl h))
        (fun e => mem_insert_of_mem (mem_sdiff.mpr ⟨s _ e,by simp [kn]⟩))
    intro pi
    right
    by_cases it : i = t
    · subst i
      have tc : Reach G t c := Relation.ReflTransGen.single (s c ((mem_insert.mp hi).resolve_left (Ne.symm ct)))
      rcases mem_insert.mp hv with h|h
      · subst v
        have nc : c ∉ A \ {a} := fun z => ht (anc_iff_reaches.mpr ⟨_,(mem_sdiff.mp z).1,tc⟩)
        exact (cl c cu c (mem_insert_self _ _) j (incl j hj jt) nc nj).mp (reach c ct tc pc)
      exact (ht (anc_iff_reaches.mpr ⟨v,h,tc.trans pc⟩)).elim
    exact (cl c cu i (incl i hi it) j (incl j hj jt) ni nj).mp (pi.resolve_left it)
  exact ⟨f i j hi ni hj nj,f j i hj nj hi ni⟩

private theorem pruned (hg : Acyclic G) (hr : Binding R t y)
    (ha : t ∉ ancestors G (R 2)) (hb : t ∉ ancestors G (R 3))
    (hv : Valid (under G {t}) t y R) : Crit.Pruned C_2 D_2 G R := by
  classical
  let K := under G {t}
  have hk := acyclic_subgraph hg (sub_under G {t})
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
    by_cases d : ∃ v ∈ R 2, DSep K {y} {v} (R 2 \ {v}) ∨ DSep K (R 3) {v} (R 2 \ {v})
    · obtain ⟨v,hv',d⟩ := d
      have vu : v ∈ R (0 : Fin 2).succ.succ := hv'
      refine Crit.Pruned.step R 0 v vu ((stepA G hr v).mpr ?_) ?_
      · rcases d with h|h
        · exact .inr (toBar hg ty.symm ya hv' ha h)
        exact .inl ⟨(liftSep (upUnion (upUnion hb (upMono ha (singleton_subset_iff.mpr hv')))
          (upMono ha sdiff_subset)) h).symm,upMono ha sdiff_subset,upMono ha (singleton_subset_iff.mpr hv')⟩
      refine ih _ ((size_remove 0 v vu).trans_eq hm) (removed hr 0 v) ?_ ?_ ?_ rfl
      · change t ∉ ancestors G (Function.update R 2 (R 2 \ {v}) 2)
        rw [Function.update_self]
        exact upMono ha sdiff_subset
      · change t ∉ ancestors G (Function.update R 2 (R 2 \ {v}) 3)
        rwa [Function.update_of_ne (by decide)]
      intro card M x
      rw [← hv card M x]
      change run _ _ _ (Function.update R 2 (R 2 \ {v}) 2) (Function.update R 2 (R 2 \ {v}) 3) _ = _
      rw [Function.update_self,Function.update_of_ne (by decide)]
      have e := delA hk M (by simp : v ∉ R 2 \ {v}) (disjoint_left.mp ab hv')
        (ne_of_mem_of_not_mem hv' ta) (ne_of_mem_of_not_mem hv' ya) d x
      rwa [← erase_eq,insert_erase hv',erase_eq,eq_comm] at e
    by_cases q : ∃ v ∈ R 3, dropB K t y v (R 2) (R 3 \ {v})
    · obtain ⟨v,hv',q⟩ := q
      have vu : v ∈ R (1 : Fin 2).succ.succ := hv'
      have h := upMono hb (singleton_subset_iff.mpr hv')
      refine Crit.Pruned.step R 1 v vu ((stepB G hr v).mpr ?_) ?_
      · rcases q with e|e
        · exact .inl (liftSep (upUnion (upUnion ha h) (upMono hb sdiff_subset)) e)
        exact .inr (uncutTreatment hg (upUnion h (upMono hb sdiff_subset)) e)
      refine ih _ ((size_remove 1 v vu).trans_eq hm) (removed hr 1 v) ?_ ?_ ?_ rfl
      · change t ∉ ancestors G (Function.update R 3 (R 3 \ {v}) 2)
        rwa [Function.update_of_ne (by decide)]
      · change t ∉ ancestors G (Function.update R 3 (R 3 \ {v}) 3)
        rw [Function.update_self]
        exact upMono hb sdiff_subset
      intro card M x
      rw [← hv card M x]
      change run _ _ _ (Function.update R 3 (R 3 \ {v}) 2) (Function.update R 3 (R 3 \ {v}) 3) _ = _
      rw [Function.update_self,Function.update_of_ne (by decide)]
      have e := delB hk M (disjoint_left.mp ab.symm hv') (by simp : v ∉ R 3 \ {v})
        (ne_of_mem_of_not_mem hv' tb) (ne_of_mem_of_not_mem hv' yb) q x
      rwa [← erase_eq,insert_erase hv',erase_eq,eq_comm] at e
    have emp := serialDrop hk hr hv (fun i hi => not_or.mp (fun e => d ⟨i,hi,e⟩))
      (fun i hi e => q ⟨i,hi,e⟩)
    apply Crit.Pruned.base
    simp [C_2,Crit.HoldsSets,Mut.graphSets,roleUnion,emp]

theorem sufficientStep (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ha : t ∉ ancestors G (R 2)) (hb : t ∉ ancestors G (R 3))
    (sep : DSep (under G {t}) {y} {t} (R 2)) : Via03.H n G R := by
  apply GraphCond.Pruned.base
  right; right
  constructor
  · simpa [W_2,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using sep.symm
  have eq : regroup ![[0], [1], [2], [3]] R = R := by
    funext i
    have hi := (show ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) i
    rcases hi with rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]
  rw [eq]
  apply pruned hg hr ha hb
  intro card M x
  have hk := acyclic_subgraph hg (sub_under G {t})
  have e := hv card (M.lift (sub_under G {t})) x
  rw [eval_score hr] at e
  change score M.joint t y (R 2) (R 3) x = M.effect t y x at e
  have nt : t ∉ ancestors (under G {t}) {y} := by
    intro h
    obtain ⟨i,hi,p⟩ := anc_iff_reaches.mp h
    exact (apart hr).1 ((reach_from_sink (fun i => by simp [under]) p).trans (mem_singleton.mp hi))
  rw [Model.effect,upstream hk M nt,score] at e
  simp only [← singleton_union,markov hk M sep] at e
  exact e

end Serial

section FinalReduction
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}

private theorem noDesc (hg : Acyclic G) (ta : t ∉ A) (ab : Disjoint A B)
    (ha : a ∈ A) (st : Stable3 G A B t a)
    (d : DSep G B {a} (A \ {a})) (p : Reach G a t) :
    t ∉ ancestors G A := by
  intro h
  obtain ⟨j,hj,r⟩ := anc_iff_reaches.mp h
  have ne : a ≠ j := by
    rintro rfl
    exact reaches_asymm_of_ne hg p (ne_of_mem_of_not_mem ha ta).symm r
  have nb := disjoint_left.mp ab ha
  have at' := ne_of_mem_of_not_mem ha ta
  rw [← erase_eq] at d
  have corr (M : Model G (fun _ => Fin 2)) (z : Vec n 2) (v : Fin 2) :
      let u := Function.update z a v
      marg M.joint A z * (marg (M.doJoint {a} z) (insert t A) z * marg M.joint (insert t A) u) =
      marg M.joint A u * (marg (M.doJoint {a} u) (insert t A) u * marg M.joint (insert t A) z) := by
    let u := Function.update z a v
    let S := A.erase a
    have fac (w : Vec n 2) : adjusted M A B t w =
        cond M.joint {a} S w * adjusted M S B t w := by
      rw [adjusted,adjusted,mul_sum]
      refine sum_congr rfl fun v h => ?_
      have e := chain M S B a v
      rw [show insert a S = A from insert_erase ha, union_comm S B,markov hg M d.symm] at e
      have eq : cond M.joint {a} S v = cond M.joint {a} S w :=
        cond_congr _ _ _ (fixed_off (by simpa [S,ha] using ab.symm) h)
      rw [e,eq,mul_assoc]
    have eq : adjusted M S B t u = adjusted M S B t z := by
      unfold adjusted u
      rw [Adjustment.Signed.offUpdate nb]
      refine sum_congr rfl fun w _ => ?_
      have eq (U V : Finset (Fin n)) (h : a ∉ U ∪ V) :
          cond M.joint U V (Function.update w a v) = cond M.joint U V w :=
        cond_congr _ _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi h) _ _
      rw [eq S B (by simp [S,nb]),eq B {t} (by simp [nb,at'])]
    have mg (U : Finset (Fin n)) (h : a ∉ U) : marg M.joint U u = marg M.joint U z :=
      marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi h) _ _

    have q := st 2 M z u (fun i h => Function.update_of_ne h _ _)
    rw [ratio3,ratio3,fac,fac,eq,cond,cond,singleton_union,insert_erase ha,
      mg S (notMem_erase _ _)] at q
    simp only [← mul_div_assoc,div_mul_eq_mul_div] at q
    rw [div_eq_div_iff (massPos _ _ _) (massPos _ _ _),div_mul_eq_mul_div,
      div_mul_eq_mul_div,div_left_inj₀ (massPos _ _ _)] at q
    apply mul_left_cancel₀ (adjPositive M S B t z).ne'
    linarith only [q]
  let J := bar G {a}
  have sub : J.Sub G := by intro i; unfold J bar; split; exact empty_subset _; exact Subset.rfl
  have ac := acyclic_subgraph hg sub
  obtain ⟨M,x,d,h⟩ := binary_copy J a
  let u := Function.update (x 0) a (x 1 a)
  have q := corr (M.lift sub) (x 0) (x 1 a)
  let S := A
  let L := insert t A
  have root (K : Finset (Fin n)) (h : a ∈ K) (z : Vec n 2) :
      marg (M.lift sub).joint K z = M.cpt a z (z a) * marg (M.doJoint {a} z) K z := by
    rw [marg_eq_agree,marg_eq_agree,mul_sum]
    apply sum_congr rfl
    intro w hw
    have e := mem_agree.mp hw a h
    change M.joint w = _
    rw [Model.doJoint,ite_eq_left (by simpa using e),← erase_eq,Model.joint,
      ← mul_prod_erase _ _ (mem_univ a),M.local_ a w z (by simp [J,bar]),e]
  dsimp only at q
  rw [root S ha,root S ha,
    root L (mem_insert_of_mem ha),root L (mem_insert_of_mem ha)] at q
  have eq : marg (M.doJoint {a} (x 0)) S (x 0) = marg (M.doJoint {a} u) S u := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (M.pos a (x 0) (x 0 a)).ne'
      (M.pos a u (u a)).ne') (mul_ne_zero (M.marg_doJoint_pos {a} L (x 0)).ne'
      (M.marg_doJoint_pos {a} L u).ne'))
    change M.cpt a (x 0) (x 0 a) * marg (M.doJoint {a} (x 0)) S (x 0) *
        (marg (M.doJoint {a} (x 0)) L (x 0) * (M.cpt a u (u a) * marg (M.doJoint {a} u) L u)) =
      M.cpt a u (u a) * marg (M.doJoint {a} u) S u *
        (marg (M.doJoint {a} u) L u * (M.cpt a (x 0) (x 0 a) * marg (M.doJoint {a} (x 0)) L (x 0))) at q
    linarith only [q]
  rw [M.doJoint_congr {a} (x0 := u) (x0' := x 1) (by simp [u])] at eq
  have low : (15/16 : ℝ) < marg (M.doJoint {a} (x 0)) S (x 0) := by
    refine (h 0).trans_le ?_
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => M.doJoint_nonneg _ _ _) (mem_agree.mpr fun _ _ => rfl)
  have high := marginal_lt_of_outside _ (M.doJoint_nonneg {a} (x 1)) (M.sum_doJoint ac _ _)
    S u (x 1) (fun g => d j (bar_reaches_from hg (p.trans r))
      ((g _ hj).trans (Function.update_of_ne (Ne.symm ne) _ _)).symm) (h 1)
  linarith


/-- The remaining local statement about the treatment and the two summation sets. -/
private def UpstreamTest : Prop :=
  ∀ {n : ℕ} {G : Graph (Fin n)} {t a : Fin n} {A B : Finset (Fin n)},
    Acyclic G → t ∉ A → t ∉ B → Disjoint A B → a ∈ A →
    B.Nonempty → t ∉ ancestors G B →
    (∀ v ∈ B, ¬ DSep G {t} {v} (B \ {v})) →
    (∀ v ∈ B, ¬ DSep G A {v} (B \ {v})) →
    ¬ DSep G A {t} B → Stable3 G A B t a → DSep G B {a} (A \ {a})

theorem necessary_of_upstream (test : UpstreamTest) : Formula.SetNecessary F H := by
  intro n G hg R t y hr hv
  refine reduce_necessary hg ?_ hr hv
  intro R hr hv red
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  by_cases dt : t ∈ ancestors G (R 3)
  · exact Pole.downstream hg hr hv red dt
  by_cases hb : R 3 = ∅
  · exact reducedEmpty hg hr hv red hb
  by_cases sc : DSep G (R 2) {t} (R 3)
  · exact screened hg hr hv sc
  obtain ⟨N,cov,cl,sep⟩ := anyGroup hr red
  by_cases h : ∃ a ∈ N.H ∩ R 2, Silent G N.H (R 2) (R 3) t a
  · obtain ⟨a,ha,mu⟩ := h
    obtain ⟨ah,ha⟩ := mem_inter.mp ha
    have st := silent_stable hg ta tb ab cov ah ha mu
    have d := test hg ta tb ab ha (ne_empty_iff_nonempty.mp hb) dt
      (fun i hi h => red.2 i hi (.inr h)) (fun i hi h => red.2 i hi (.inl h)) sc st
    have p : Reach G a t := by
      by_contra nt
      exact (red.1 _ ha).2 ⟨d,stableSep hg ta tb ab ha st nt d⟩
    have nt : t ∉ N.H := fun ht => leafCut hg ta tb ab ha ah mu st cl ht p
    exact Serial.sufficientStep hg hr hv (noDesc hg ta ab ha st d p) dt (sep nt)
  exact allTested hg hr hv red N cov sep h

end FinalReduction

namespace Dual
open Pole
variable {n m k : ℕ} {G : Graph (Fin n)} {t a : Fin n} {A B S : Finset (Fin n)}
private abbrev Net (G : Graph (Fin n)) (m : ℕ) := Model G (fun _ => Fin m)
private noncomputable def cross (A B : Finset (Fin n)) (t : Fin n)
    (M N : Net G m) (x : Vec n m) :=
  ∑ z ∈ off B x, cond M.joint A B z * marg N.joint (insert t B) z

private noncomputable def skip (A : Finset (Fin n)) (t a : Fin n)
    (N : Net G m) (x : Vec n m) := marg (skipLaw a N.cpt) (insert t A) x

private theorem skipPos (A : Finset (Fin n)) (t a : Fin n) (N : Net G m) (x : Vec n m) :
    0 < skip A t a N x :=
  marg_pos (fun _ => prod_nonneg fun _ _ => (N.pos _ _ _).le) _ (prod_pos fun _ _ => N.pos _ _ _)

private theorem crossPos (A B : Finset (Fin n)) (t : Fin n) (M N : Net G m) (x : Vec n m) :
    0 < cross A B t M N x := by
  apply sum_pos _ ⟨x,by simp [off]⟩
  intro z _
  exact mul_pos (div_pos (positive_margin M _ _) (positive_margin M _ _)) (positive_margin N _ _)

private theorem crossSelf (M : Net G m) (tb : t ∉ B) (x : Vec n m) :
    cross A B t M M x = adjusted M A B t x * marg M.joint {t} x := by
  rw [cross,adjusted,sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [mul_assoc,← marg_congr M.joint {t} (z := z) (z' := x) (by simpa using memOff3 hz t tb)]
  simp only [cond,union_comm B {t},singleton_union,div_mul_cancel₀ _ (massPos M _ _)]

private theorem self (ta : t ∉ A) (tb : t ∉ B) (ha : a ∈ A) (st : Stable3 G A B t a)
    (M : Net G m) (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i) :
    cross A B t M M x * skip A t a M x * marg M.joint (insert t A) u =
      cross A B t M M u * skip A t a M u * marg M.joint (insert t A) x := by
  have h := st m M x u e
  rw [ratio3,ratio3,← mul_div_assoc,← mul_div_assoc,div_eq_div_iff (massPos _ _ _) (massPos _ _ _)] at h
  rw [crossSelf M tb,crossSelf M tb,marg_congr M.joint {t} (z := u) (z' := x)
    (by simpa using e t (ne_of_mem_of_not_mem ha ta).symm),skip,skip,
    skip_eq M (mem_insert_of_mem ha),skip_eq M (mem_insert_of_mem ha)]
  linarith only [congrArg (· * marg M.joint {t} x) h]

private noncomputable def pair (M : Net G m) (N : Net G k) : Net G (Fintype.card (Fin m × Fin k)) where
  cpt := fun i z v => M.cpt i (fstV z) ((zipVal m k).symm v).1 *
    N.cpt i (sndV z) ((zipVal m k).symm v).2
  local_ := by
    intro i z w h
    rw [M.local_ i (fstV z) (fstV w) (by intro j hj; simp [fstV,h j hj]),
      N.local_ i (sndV z) (sndV w) (by intro j hj; simp [sndV,h j hj])]
  pos := fun _ _ _ => mul_pos (M.pos _ _ _) (N.pos _ _ _)
  norm := by
    intro i z
    rw [zipOne,M.norm,N.norm,one_mul]

private theorem jointPair (M : Net G m) (N : Net G k) (w : Fin n → Zip m k) :
    (pair M N).joint w = M.joint (fstV w) * N.joint (sndV w) := by
  simp only [Model.joint,pair,prod_mul_distrib,fstV,sndV]

private theorem margPair (M : Net G m) (N : Net G k) (S) (w : Fin n → Zip m k) :
    marg (pair M N).joint S w = marg M.joint S (fstV w) * marg N.joint S (sndV w) := by
  rw [← zipSum]
  exact congrArg (fun f => marg f S w) (funext (jointPair M N))

private theorem skipPair (M : Net G m) (N : Net G k) (A t a) (w : Fin n → Zip m k) :
    skip A t a (pair M N) w = skip A t a M (fstV w) * skip A t a N (sndV w) := by
  unfold skip
  rw [← zipSum]
  refine congrArg (fun f => marg f _ w) (funext fun z => ?_)
  simp only [skipLaw,pair,prod_mul_distrib,fstV,sndV]

private theorem crossPair (M U : Net G m) (N V : Net G k) (A B t) (w : Fin n → Zip m k) :
    cross A B t (pair M N) (pair U V) w =
      cross A B t M U (fstV w) * cross A B t N V (sndV w) := by
  have e {l : ℕ} (P Q : Net G l) (x : Vec n l) :
      cross A B t P Q x =
        marg (fun z => cond P.joint A B z * marg Q.joint (insert t B) z) Bᶜ x := by
    simp [cross,marg,off]
  rw [e,e,e,← zipSum]
  refine congrArg (fun f => marg f _ w) (funext fun z => ?_)
  simp only [cond,margPair,← div_mul_div_comm]
  ring

private theorem pairTwin {M U : Net G m} {N V : Net G k} (h : Twin t M.cpt U.cpt)
    (g : Twin t N.cpt V.cpt) : Twin t (pair M N).cpt (pair U V).cpt := by
  intro i hi
  funext z v
  simp [pair,h i hi,g i hi]

private noncomputable def tag (t : Fin n) (M N : Net G m) :
    Net G (Fintype.card (Fin m × Fin 2)) where
  cpt := fun i z v =>
    if i = t ∧ ((zipVal m 2).symm v).2 ≠ 0 then
      N.cpt i (fstV z) ((zipVal m 2).symm v).1 * (1/2)
    else M.cpt i (fstV z) ((zipVal m 2).symm v).1 * (1/2)
  local_ := by
    intro i z w h
    rw [M.local_ i (fstV z) (fstV w) (by intro j hj; simp [fstV,h j hj]),
      N.local_ i (fstV z) (fstV w) (by intro j hj; simp [fstV,h j hj])]
  pos := by intro i z v; split <;> exact mul_pos (Model.pos _ _ _ _) (by norm_num)
  norm := by
    intro i z
    rw [← Equiv.sum_comp (zipVal m 2)]
    by_cases h : i = t <;>
      simp [Fintype.sum_prod_type,Fin.sum_univ_two,h,sum_add_distrib,← sum_mul,M.norm,N.norm]
    · ring
    rw [← mul_sum,M.norm]; norm_num

private theorem sameB (hg : Acyclic G) (nt : t ∉ ancestors G B)
    {M N : Net G m} (tw : Twin t M.cpt N.cpt) (x) :
    marg M.joint B x = marg N.joint B x := by
  have hc (i) (hi : i ∈ ancestors G B) : G i ⊆ ancestors G B :=
    fun _ e => ancestors_parent_closed _ _ hi e
  unfold Model.joint
  rw [ancestral hg M.cpt M.local_ M.norm hc _ (seed_mem_ancestors _ _),
    ancestral hg N.cpt N.local_ N.norm hc _ (seed_mem_ancestors _ _)]
  exact sum_congr rfl fun z _ => prod_congr rfl fun i hi => by rw [tw i (ne_of_mem_of_not_mem hi nt)]

private theorem mark (t : Fin n) (M N : Net G m) (z : Fin n → Zip m 2) (hz : sndV z t = 0)
    (i : Fin n) :
    (tag t M N).cpt i z (z i) = (pair M (Binary.fair G)).cpt i z (z i) := by
  by_cases e : i = t
  · subst i; simp [tag,pair,show ((zipVal m 2).symm (z t)).2 = 0 from hz,Binary.fair]
  simp [tag,pair,e,Binary.fair]

private theorem unmark (M N : Net G m) (tw : Twin t M.cpt N.cpt)
    (z : Fin n → Zip m 2) (hz : sndV z t ≠ 0)
    (i : Fin n) :
    (tag t M N).cpt i z (z i) = (pair N (Binary.fair G)).cpt i z (z i) := by
  by_cases e : i = t
  · subst i; simp [tag,pair,show ((zipVal m 2).symm (z t)).2 ≠ 0 from hz,Binary.fair]
  simp [tag,pair,e,Binary.fair,tw i e]

private theorem tagMarg {M N : Net G m} (tw : Twin t M.cpt N.cpt) (S)
    (x : Fin n → Zip m 2) :
    marg (tag t M N).joint (insert t S) x =
    if sndV x t = 0 then marg (pair M (Binary.fair G)).joint (insert t S) x
    else marg (pair N (Binary.fair G)).joint (insert t S) x := by
  simp only [marg_eq_agree]
  split
  · next h =>
      refine sum_congr rfl fun z hz => prod_congr rfl fun i _ => mark _ _ _ _ ?_ _
      simpa only [sndV,mem_agree.mp hz _ (mem_insert_self _ _)] using (show sndV x t = 0 from h)
  · next h =>
      refine sum_congr rfl fun z hz => prod_congr rfl fun i _ => unmark _ _ tw _ ?_ _
      simpa only [sndV,mem_agree.mp hz _ (mem_insert_self _ _)] using h

private theorem fairBit (ht : t ∉ S) (x : Vec n 2) (u : Fin 2) :
    marg (Binary.fair G).joint (insert t S) (Function.update x t u) =
      marg (Binary.fair G).joint S x / 2 := by
  have e (v : Fin 2) :
      marg (Binary.fair G).joint (insert t S) (Function.update x t v) =
      marg (Binary.fair G).joint (insert t S) (Function.update x t u) := by
    rw [marg_eq_agree,marg_eq_agree]
    refine sum_nbij' (fun z => Function.update z t u) (fun z => Function.update z t v)
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro w hw
      refine mem_agree.mpr fun i hi => ?_
      by_cases h : i = t
      · simp [h]
      simpa [Function.update_of_ne h] using mem_agree.mp hw i hi
    · intro w hw
      refine mem_agree.mpr fun i hi => ?_
      by_cases h : i = t
      · simp [h]
      simpa [Function.update_of_ne h] using mem_agree.mp hw i hi
    · intro w hw
      have h : w t = v := by simpa using mem_agree.mp hw t (mem_insert_self _ _)
      rw [Function.update_idem,← h,Function.update_eq_self]
    intro w hw
    have h : w t = u := by simpa using mem_agree.mp hw t (mem_insert_self _ _)
    rw [Function.update_idem,← h,Function.update_eq_self]
  rw [← sum_marg_insert _ ht x,Fin.sum_univ_two,e 0,e 1]
  ring

private theorem baseMarg {M N : Net G m} (tw : Twin t M.cpt N.cpt) (ht : t ∉ S)
    (x : Fin n → Zip m 2) :
    marg (tag t M N).joint S x =
    (marg (pair M (Binary.fair G)).joint S x + marg (pair N (Binary.fair G)).joint S x) / 2 := by
  have ef (i : Fin m) (j : Fin 2) : fstV (Function.update x t (zipVal m 2 (i,j))) =
      Function.update (fstV x) t i := by
    funext v; by_cases h : v = t <;> simp [h,fstV]
  have es (i : Fin m) (j : Fin 2) : sndV (Function.update x t (zipVal m 2 (i,j))) =
      Function.update (sndV x) t j := by
    funext v; by_cases h : v = t <;> simp [h,sndV]
  rw [← sum_marg_insert _ ht x,← Equiv.sum_comp (zipVal m 2)]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,tagMarg tw,margPair,es,ef,Function.update_self,
    ite_true,show (1 : Fin 2) ≠ 0 by decide,ite_false,fairBit ht,sum_add_distrib,← sum_mul]
  rw [sum_marg_insert M.joint ht (fstV x),sum_marg_insert N.joint ht (fstV x)]
  ring

private theorem markedCross (hg : Acyclic G) (ht : t ∉ A) (tb : t ∉ B) (nt : t ∉ ancestors G B)
    {M N : Net G m} (tw : Twin t M.cpt N.cpt) (x : Fin n → Zip m 2) (hz : sndV x t = 0) :
    cross A B t (tag t M N) (tag t M N) x =
      (cross A B t M M (fstV x) + cross A B t N M (fstV x)) *
        cross A B t (Binary.fair G) (Binary.fair G) (sndV x) / 2 := by
  let F := Binary.fair G
  have e (z) : marg (pair M F).joint B z = marg (pair N F).joint B z := by
    rw [margPair,margPair,sameB hg nt tw]
  rw [add_mul,← crossPair M M F F,← crossPair N M F F,
    cross,cross,cross,← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro z h
  have c : sndV z t = 0 := by simp only [sndV,memOff3 h t tb] at *; exact hz
  rw [tagMarg tw,ite_eq_left c,cond,cond,cond,baseMarg tw (by simp [ht,tb] : t ∉ A ∪ B),baseMarg tw tb,e]
  change (_ / 2 / ((marg (pair N F).joint B z + marg (pair N F).joint B z) / 2)) * _ = _
  rw [show (marg (pair N F).joint B z + marg (pair N F).joint B z) / 2 =
    marg (pair N F).joint B z by ring]
  ring

private theorem balance (hg : Acyclic G) (ht : t ∉ A) (tb : t ∉ B) (nt : t ∉ ancestors G B)
    (ha : a ∈ A) (st : Stable3 G A B t a) {M N : Net G m} (tw : Twin t M.cpt N.cpt)
    (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i) :
    cross A B t N M x * skip A t a M x * marg M.joint (insert t A) u =
      cross A B t N M u * skip A t a M u * marg M.joint (insert t A) x := by
  let f := Binary.fair G
  let z : Vec n 2 := fun _ => 0
  let W := tag t M N
  have hz (w : Vec n m) : sndV (zipV w z) t = 0 := by rw [sz]
  have mw (w : Vec n m) : marg W.joint (insert t A) (zipV w z) =
      marg M.joint (insert t A) w * marg f.joint (insert t A) z := by
    rw [tagMarg tw,ite_eq_left (hz w),margPair,fz,sz]
  have sw (w : Vec n m) :
      skip A t a W (zipV w z) = skip A t a M w * skip A t a f z := by
    refine Eq.trans ?_ (show skip A t a (pair M f) (zipV w z) = _ by rw [skipPair,fz,sz])
    rw [skip,skip,marg_eq_agree,marg_eq_agree]
    refine sum_congr rfl fun v hv => prod_congr rfl fun i _ => mark _ _ _ _ ?_ _
    have eq := mem_agree.mp hv t (mem_insert_self _ _)
    exact (congrArg (fun u => ((zipVal m 2).symm u).2) eq).trans (hz w)
  have cw (w : Vec n m) :
      cross A B t W W (zipV w z) = (cross A B t M M w + cross A B t N M w) *
        cross A B t f f z / 2 := by rw [markedCross hg ht tb nt tw _ (hz w),fz,sz]
  have q := self ht tb ha st W (zipV x z) (zipV u z) (fun i hi => by simp [zipV,e i hi])
  rw [cw,cw,sw,sw,mw,mw] at q
  let r := cross A B t f f z * skip A t a f z * marg f.joint (insert t A) z
  have pr : 0 < r := mul_pos (mul_pos (crossPos _ _ _ _ _ _) (skipPos _ _ _ _ _))
    (positive_margin _ _ _)
  apply mul_right_cancel₀ pr.ne'
  unfold r f
  unfold f at q
  linarith only [q,congrArg (· * (cross A B t (Binary.fair G) (Binary.fair G) z *
    skip A t a (Binary.fair G) z * marg (Binary.fair G).joint (insert t A) z)) (self ht tb ha st M x u e)]

private theorem reverseTw {M N : Net G m} (h : Twin t M.cpt N.cpt) : Twin t N.cpt M.cpt :=
  fun i hi => (h _ hi).symm

private theorem first {q r p u v w : ℝ}
    (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      blend s 1 q * blend s 1 r * blend s 1 p = blend s 1 u * blend s 1 v * blend s 1 w) :
    q + r + p = u + v + w := by
  have x := h 1 (by norm_num) (by norm_num)
  have y := h (1/2) (by norm_num) (by norm_num)
  have z := h (1/3) (by norm_num) (by norm_num)
  unfold blend at x y z
  linarith only [x,y,z]

private theorem ratioBlend (s v u : ℝ) (p : v ≠ 0) :
    blend s 1 (u/v) = blend s v u / v := by
  unfold blend
  rw [add_div,mul_div_cancel_right₀ _ p,mul_one,mul_div_assoc]

private theorem rule (hg : Acyclic G) (ht : t ∉ A) (tb : t ∉ B) (nt : t ∉ ancestors G B)
    (ha : a ∈ A) (st : Stable3 G A B t a) {M N L : Net G m}
    (h : Twin t L.cpt M.cpt) (g : Twin t L.cpt N.cpt)
    (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i) :
    cross A B t L N x / cross A B t L M x + skip A t a N x / skip A t a M x +
        marg N.joint (insert t A) u / marg M.joint (insert t A) u =
      cross A B t L N u / cross A B t L M u + skip A t a N u / skip A t a M u +
        marg N.joint (insert t A) x / marg M.joint (insert t A) x := by
  apply first
  intro s lo hi
  let W := mixedTable M N t s lo hi
  have mw : Twin t W.cpt L.cpt := by
    intro i ne; funext z v; simp [W,mixedTable,ne,h i ne]
  have mn : Twin t M.cpt N.cpt := fun i ne => (h i ne).symm.trans (g i ne)
  have ma (S z) : blend s (marg M.joint S z) (marg N.joint S z) = marg W.joint S z := by
    rw [mixedLaw M N t _ lo hi mn,margBlend]
  have sk (z) : blend s (skip A t a M z) (skip A t a N z) = skip A t a W z := by
    unfold skip
    rw [mixedSkip M N mn (ne_of_mem_of_not_mem ha ht).symm _ lo hi,margBlend]
  have cr (z) : blend s (cross A B t L M z) (cross A B t L N z) = cross A B t L W z := by
    unfold cross
    simp only [← ma,blend,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [ratioBlend _ _ _ (crossPos _ _ _ _ _ _).ne',ratioBlend _ _ _ (skipPos _ _ _ _ _).ne',
    ratioBlend _ _ _ (massPos M _ _),ratioBlend _ _ _ (crossPos _ _ _ _ _ _).ne',
    ratioBlend _ _ _ (skipPos _ _ _ _ _).ne',ratioBlend _ _ _ (massPos M _ _),
    cr,cr,sk,sk,ma,ma,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,
    balance hg ht tb nt ha st mw x u e,balance hg ht tb nt ha st (reverseTw h) x u e]

private def Uniform (G : Graph (Fin n)) (A B : Finset (Fin n)) (t : Fin n) : Prop :=
  ∀ {m : ℕ} {L M N : Net G m}, Twin t L.cpt M.cpt → Twin t L.cpt N.cpt → ∀ x,
    cross A B t L N x / cross A B t L M x =
    marg N.joint (insert t A) x / marg M.joint (insert t A) x

private theorem twoScale {x y z b c d : ℝ} (h : x + y + z = 0)
    (h1 : b*x+c*y+d*z = 0) (h2 : b*b*x+c*c*y+d*d*z = 0) :
    (b-c)*(b-d)*x = 0 := by
  linarith only [congrArg (c*d * ·) h,congrArg ((c+d) * ·) h1,h2]

private theorem tagRule (hg : Acyclic G) (ht : t ∉ A) (tb : t ∉ B) (nt : t ∉ ancestors G B)
    (ha : a ∈ A) (st : Stable3 G A B t a) {M N L : Net G m}
    (h : Twin t L.cpt M.cpt) (g : Twin t L.cpt N.cpt)
    (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i)
    {P Q R : Net G k} (hp : Twin t P.cpt Q.cpt) (hr : Twin t P.cpt R.cpt) (z : Vec n k) :
    (cross A B t P R z / cross A B t P Q z) *
        (cross A B t L N x / cross A B t L M x - cross A B t L N u / cross A B t L M u) +
    (skip A t a R z / skip A t a Q z) * (skip A t a N x / skip A t a M x - skip A t a N u / skip A t a M u) +
    (marg R.joint (insert t A) z / marg Q.joint (insert t A) z) *
      (marg N.joint (insert t A) u / marg M.joint (insert t A) u -
       marg N.joint (insert t A) x / marg M.joint (insert t A) x) = 0 := by
  have f := rule hg ht tb nt ha st (pairTwin hp h) (pairTwin hr g) (zipV z x) (zipV z u)
    (fun i hi => by simp [zipV,e i hi])
  simp only [crossPair,skipPair,margPair,fz,sz,← div_mul_div_comm] at f
  linarith only [f]

private theorem splitDual (hg : Acyclic G) (ht : t ∉ A) (tb : t ∉ B) (nt : t ∉ ancestors G B)
    (ha : a ∈ A) (st : Stable3 G A B t a) (nu : ¬ Uniform G A B t)
    {M N L : Net G m} (h : Twin t L.cpt M.cpt) (g : Twin t L.cpt N.cpt)
    (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i) :
    cross A B t L N x / cross A B t L M x = cross A B t L N u / cross A B t L M u := by
  unfold Uniform at nu
  push Not at nu
  obtain ⟨k,P,Q,R,hp,hr,z,ne⟩ := nu
  let b := cross A B t P R z / cross A B t P Q z
  let c := skip A t a R z / skip A t a Q z
  let d := marg R.joint (insert t A) z / marg Q.joint (insert t A) z
  let i := cross A B t L N x / cross A B t L M x - cross A B t L N u / cross A B t L M u
  let j := skip A t a N x / skip A t a M x - skip A t a N u / skip A t a M u
  let l := marg N.joint (insert t A) u / marg M.joint (insert t A) u -
       marg N.joint (insert t A) x / marg M.joint (insert t A) x
  have r := tagRule hg ht tb nt ha st h g x u e hp hr z
  have e0 : i+j+l=0 := by unfold i j l; linarith only [rule hg ht tb nt ha st h g x u e]
  have e1 : b*i+c*j+d*l=0 := r
  have e2 : b*b*i+c*c*j+d*d*l=0 := by
    have f := tagRule hg ht tb nt ha st h g x u e (pairTwin hp hp) (pairTwin hr hr) (zipV z z)
    simp only [crossPair,skipPair,margPair,fz,sz,← div_mul_div_comm] at f
    exact f
  apply sub_eq_zero.mp
  change i = 0
  by_contra ni
  have bd : b - d ≠ 0 := sub_ne_zero.mpr ne
  have bc := sub_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp (twoScale e0 e1 e2)).resolve_right ni)).resolve_right bd)
  have l0 : l = 0 := by
    apply (mul_eq_zero.mp (show (b-d)*l=0 from ?_)).resolve_left bd
    rw [← bc] at e1
    linarith only [e1,congrArg (b * ·) e0]
  have ji : j = -i := by linarith only [e0,l0]
  have eq (z : Vec n m) : cross A B t L N z / cross A B t L M z =
      skip A t a N z / skip A t a M z := by
    have q := tagRule hg ht tb nt ha st h g x u e h g z
    change _ * i + _ * j + _ * l = 0 at q
    rw [ji,l0,mul_zero,add_zero,mul_neg,← sub_eq_add_neg,← sub_mul] at q
    exact sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_right ni)
  have ij : i = j := by unfold i j; rw [eq,eq]
  exact ni (by linarith only [ji,ij])

private noncomputable def blank (t : Fin n) (M : Net G m) (x : Vec n m) : Net G m where
  cpt i z := if i = t then M.cpt i x else M.cpt i z
  local_ := by intro i z w h; rw [M.local_ i z w h]
  pos := by intro i z v; split <;> apply M.pos
  norm := by intro i z; split <;> apply M.norm

private theorem blankTwin (t : Fin n) (M : Net G m) (x : Vec n m) :
    Twin t M.cpt (blank t M x).cpt := by
  intro i ne; funext z; simp [blank,ne]

private theorem blankMass (hg : Acyclic G) (nt : t ∉ ancestors G B)
    (M : Net G m) (x w : Vec n m) :
    marg (blank t M x).joint (insert t B) w =
    marg M.joint B w * marg (blank t M x).joint {t} w := by
  let K := bar G {t}
  let W := blank t M x
  let N : Net K m := {
    cpt := W.cpt
    local_ := by
      intro i v u h
      by_cases e : i = t
      · simp [W,blank,e]
      exact W.local_ i v u (by simpa [K,bar,e] using h)
    pos := W.pos
    norm := W.norm }
  have sub : K.Sub G := by intro i; unfold K bar; split; exact empty_subset _; exact Subset.rfl
  have ac := acyclic_subgraph hg sub
  have d : DSep K {t} B ∅ := by
    apply marginal_sep
    intro i p h
    have b := root_source (G := K) (by simp [K,bar]) p
    subst i
    obtain ⟨j,hj,r⟩ := anc_iff_reaches.mp h
    exact nt (anc_iff_reaches.mpr ⟨_,hj,reaches_sub sub r⟩)
  have q := markov ac N d w
  rw [cond,cond,singleton_union,union_empty,union_empty,marg_empty,← N.doJoint_empty w,
    N.sum_doJoint ac,div_one,N.doJoint_empty,div_eq_iff (massPos N _ _),mul_comm] at q
  rw [sameB hg nt (blankTwin t M x)]
  exact q

private theorem crossBlank (hg : Acyclic G) (ab : Disjoint A B)
    (nt : t ∉ ancestors G B) (tb : t ∉ B)
    (M : Net G m) (x w : Vec n m) :
    cross A B t M (blank t M x) w = marg M.joint A w * marg (blank t M x).joint {t} w := by
  rw [cross,← sumMargSet _ ab.symm w,sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [blankMass hg nt,cond,← mul_assoc,div_mul_cancel₀ _ (massPos M _ _),union_comm,
    marg_congr (blank t M x).joint {t} (z := z) (z' := w) (by simpa using memOff3 hz t tb)]

private theorem crossSmooth (M : Net G m) (ab : Disjoint A B) (tb : t ∉ B) (w) :
    cross A B t M M w = Bridge.smooth M t B A w * marg M.joint A w :=
  (crossSelf M tb _).trans (Serial.smoothAdj M ab tb w)

private theorem reduce (hg : Acyclic G) (ht : t ∉ A) (tb : t ∉ B) (nt : t ∉ ancestors G B)
    (ab : Disjoint A B) (ha : a ∈ A) (st : Stable3 G A B t a) (nu : ¬ Uniform G A B t)
    (rd : ∀ v ∈ B, ¬ DSep G {t} {v} (B \ {v})) (red : ∀ v ∈ B, ¬ DSep G A {v} (B \ {v})) :
    DSep G B {a} (A \ {a}) := by
  rw [← erase_eq]
  apply Bridge.complete hg tb ht ab.symm ha rd red
  intro m M x
  apply Serial.eraseSmooth M ht ab ha
  intro v
  let u := Function.update x a v
  have h := splitDual hg ht tb nt ha st nu (blankTwin t M x) (fun _ _ => rfl : Twin t M.cpt M.cpt)
    x u (fun i hi => Function.update_of_ne hi _ _)
  have eq (z) : cross A B t M M z / cross A B t M (blank t M x) z =
      Bridge.smooth M t B A z / marg (blank t M x).joint {t} z := by
    rw [crossSmooth M ab tb,crossBlank hg ab nt tb,mul_comm (marg M.joint A z),
      mul_div_mul_right _ _ (massPos _ _ _)]
  rw [eq,eq,marg_congr (blank t M x).joint {t} (z := u) (z' := x)
    (by simp [u,Function.update_of_ne (ne_of_mem_of_not_mem ha ht).symm]),
    div_left_inj₀ (massPos _ _ _)] at h
  exact h

end Dual

namespace Dual
open Pole Adjustment.Signed
variable {n m : ℕ} {G : Graph (Fin n)} {t a : Fin n} {A B S : Finset (Fin n)}

private theorem factorMass (hg : Acyclic G) (ab : Disjoint A B)
    (nt : t ∉ ancestors G B) (na : t ∉ ancestors G A) (tb : t ∉ B)
    (u : Uniform G A B t) (M : Net G m) (x : Vec n m) :
    cross A B t M M x = marg M.joint (insert t A) x := by
  have h := u (L := M) (M := blank t M x) (N := M) (blankTwin t M x) (fun _ _ => rfl) x
  rw [crossBlank hg ab nt tb, blankMass hg na, div_left_inj₀
    (mul_ne_zero (massPos M _ _) (massPos _ _ _))] at h
  exact h

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem generalMass (hg : Acyclic G) (ab : Disjoint A B)
    (nt : t ∉ ancestors G B) (na : t ∉ ancestors G A) (tb : t ∉ B)
    (u : Uniform G A B t) (M : LawOn G V) (x : Fin n → V) :
    (∑ z ∈ off B x, cond M.joint A B z * marg M.joint (insert t B) z) =
    marg M.joint (insert t A) x := by
  let e := fun _ : Fin n => Fintype.equivFin V
  let N := Relay.convertModel M e
  let E := Relay.changeSpace e
  have eq (z w : Fin n → V) (i) : E z i = E w i ↔ z i = w i := (e i).injective.eq_iff
  have ct (z : Fin n → V) (i) : N.cpt i (E z) (E z i) = M.cpt i z (z i) := by
    change M.cpt i (E.symm (E z)) ((e i).symm (e i (z i))) = _
    simp
  have hm (S : Finset (Fin n)) (w) : marg M.joint S w = marg N.joint S (E w) := by
    have h (z) : N.joint (E z) = M.joint z := prod_congr rfl fun i _ => ct z i
    rw [marg,marg,sum_filter,sum_filter,← E.sum_comp]
    exact sum_congr rfl fun z _ => by simp only [eq,h]; split_ifs <;> rfl
  rw [hm,← factorMass hg ab nt na tb u,cross,off,off,sum_filter,sum_filter,← E.sum_comp]
  exact sum_congr rfl fun z _ => by simp only [eq,cond,hm]

private theorem agreeOff {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset ι} {z w : ι → V}
    (h : w ∈ off S z) : ∀ i ∉ S, w i = z i := (mem_filter.mp h).2

private theorem weigh {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι} (M : LawOn G V) (f : (ι → V) → ℝ) (S : Finset ι)
    (hf : ∀ w z, (∀ i ∈ S, w i = z i) → f w = f z) (x) :
    marg (fun w => M.joint w * f w) S x = marg M.joint S x * f x := by
  rw [marg,marg,sum_mul]
  exact sum_congr rfl fun w hw => by rw [hf w x (mem_filter.mp hw).2]

private theorem allMass (P : (Fin n → V) → ℝ) (S : Finset (Fin n)) (x) :
    ∑ z ∈ off S x, marg P S z = marg P ∅ x := by
  simpa only [union_empty] using sumMargSet P (A := ∅) (B := S) (by simp) x

private theorem screen (hg : Acyclic G) (ab : Disjoint A B) (ta : t ∉ A) (tb : t ∉ B)
    (nt : t ∉ ancestors G B) (na : t ∉ ancestors G A)
    (u : Uniform G A B t) : DSep G A {t} B := by
  by_contra hn
  obtain ⟨i,hi,j,hj,link⟩ := uniformWitness hg hn
  obtain rfl := mem_singleton.mp hj
  obtain ⟨V,F,E,W,D,f,g,_,_,good⟩ := link
  let M := D.law
  let x : Fin n → V := fun _ => Classical.choice W
  let R (w : Fin n → V) := M.joint w * (f (w i) * g (w j))
  let P (w : Fin n → V) := M.joint w * f (w i)
  let Q (w : Fin n → V) := M.joint w * g (w j)
  let J (w : Fin n → V) := marg P (A ∪ B) w / marg M.joint B w * marg Q (insert j B) w
  have b1 : Disjoint {j} B := disjoint_singleton_left.mpr tb
  have b2 : Disjoint (insert j A) B := disjoint_insert_left.mpr ⟨tb,ab⟩
  have a1 : Disjoint A {j} := disjoint_singleton_right.mpr ta
  have q : marg R ∅ x = ∑ w ∈ off ((insert j A) ∪ B) x, J w := by
    rw [← allMass R (insert j A) x,splitSum b2]
    refine sum_congr rfl fun z _ => ?_
    have r : marg R (insert j A) z = marg M.joint (insert j A) z * (f (z i) * g (z j)) :=
      weigh M (fun w => f (w i) * g (w j)) _ (by
        intro w v e; rw [e i (mem_insert_of_mem hi),e j (mem_insert_self _ _)]) z
    rw [r,← generalMass hg ab nt na tb u,sum_mul]
    refine sum_congr rfl fun w hw => ?_
    have pf : marg P (A ∪ B) w = marg M.joint (A ∪ B) w * f (w i) :=
      weigh M (fun v => f (v i)) _ (by intro v d e; rw [e i (mem_union_left _ hi)]) w
    have qg : marg Q (insert j B) w = marg M.joint (insert j B) w * g (w j) :=
      weigh M (fun v => g (v j)) _ (by intro v d e; rw [e j (mem_insert_self _ _)]) w
    unfold J
    rw [pf,qg,agreeOff hw i (disjoint_left.mp ab hi),agreeOff hw j tb,cond]
    ring
  have te : insert j A ∪ B = B ∪ (A ∪ {j}) := by rw [union_comm A, singleton_union, union_comm B]
  rw [te,splitSum (show Disjoint B (A ∪ {j}) from disjoint_union_right.mpr ⟨ab.symm,b1.symm⟩),
    ← allMass R B x] at q
  apply (ne_of_gt _ q)
  apply sum_lt_sum_of_nonempty ⟨x,by simp [off]⟩
  intro z _
  rw [splitSum a1]
  have inner (w) : (∑ v ∈ off {j} w, J v) =
      marg P (A ∪ B) w / marg M.joint B w * marg Q B w := by
    rw [← sumMargSet Q b1 w, mul_sum,singleton_union]
    refine sum_congr rfl fun v hv => ?_
    have e := agreeOff hv
    unfold J
    rw [marg_congr P _ (z := v) (z' := w) (fun k hk => e k
      (disjoint_left.mp (disjoint_union_left.mpr ⟨a1,b1.symm⟩) hk)),
      marg_congr M.joint B (z := v) (z' := w) (fun k hk => e k (disjoint_left.mp b1.symm hk))]
  have outer : (∑ w ∈ off A z, ∑ v ∈ off {j} w, J v) =
      marg P B z / marg M.joint B z * marg Q B z := by
    rw [← sumMargSet P ab z,sum_div,sum_mul]
    refine sum_congr rfl fun w hw => ?_
    have e : ∀ k ∈ B, w k = z k := fun k hk => agreeOff hw k (disjoint_left.mp ab.symm hk)
    rw [inner,marg_congr M.joint B e,marg_congr Q B e]
  rw [outer,div_mul_eq_mul_div,div_lt_iff₀ (Adjustment.Signed.pos M _ _)]
  have d := good z
  rw [delta,oneMoment,sub_pos] at d
  exact d

end Dual

namespace Compare
open Bridge Pole Dual
variable {n m : ℕ} {G : Graph (Fin n)} {t y a d : Fin n} {A B H X Z : Finset (Fin n)}
private def Same (G : Graph (Fin n)) (y : Fin n) (A B : Finset (Fin n)) :=
  ∀ m (M : Model G (fun _ => Fin m)) (U : Net G m), Twin y M.cpt U.cpt → ∀ (x : Vec n m) (g : Fin m → ℝ),
    (∑ z ∈ off A x, cond M.joint A B z *
      (marg (fun w => g (w y) * M.joint w) A z / marg M.joint A z)) =
    ∑ z ∈ off A x, cond U.joint A B z *
      (marg (fun w => g (w y) * M.joint w) A z / marg M.joint A z)

private theorem transfer (hv : Same G y A B)
    (M : Model G (fun _ => Fin m)) (U : Net G m) (tw : Twin y M.cpt U.cpt) (g : Fin m → ℝ)
    (x : ∀ i, Fin m) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin m) → Fin m → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) A z = 0) :
    (∑ z ∈ off A x, cond M.joint A B z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) A z /
        marg M.joint A z)) =
    ∑ z ∈ off A x, cond U.joint A B z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) A z /
        marg M.joint A z) := by
  classical
  let f (w : ∀ i, Fin m) (i : Fin n) := L i w (w i)
  let K (s : ℝ) (w : ∀ i, Fin m) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin m) := M.joint w * ∏ i, K s w i
  let Q (s : ℝ) (w : Vec n m) := U.joint w * ∏ i ∈ univ.erase y, K s w i
  let q (z : ∀ i, Fin m) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) A z
  have expn (s : ℝ) (w : ∀ i, Fin m) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin m) :
      marg (fun w => g (w y) * P s w) A z = (1-s)^H.card * q z := by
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
      ∃ N : Model G (fun _ => Fin m), N.joint = P s ∧
          ∃ V : Net G m, V.joint = Q s ∧ Twin y N.cpt V.cpt := by
    let N : Model G (fun _ => Fin m) := {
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

    let V : Net G m := {
      cpt i := if i = y then U.cpt i else N.cpt i
      local_ := by intro i w w' h; split; exact U.local_ i w w' h; exact N.local_ i w w' h
      pos := by intro i w v; split; exact U.pos _ _ _; exact N.pos _ _ _
      norm := by intro i w; split; exact U.norm _ _; exact N.norm _ _ }
    refine ⟨N,?_,V,?_,?_⟩
    · funext w
      simp only [N, P, Model.joint,prod_mul_distrib]
      rfl
    · funext w
      unfold Q Model.joint
      rw [← mul_prod_erase _ _ (mem_univ y),← mul_prod_erase _ (fun i => U.cpt i w (w i)) (mem_univ y),
        mul_assoc,← prod_mul_distrib]
      congr 1
      · simp [V]
      exact prod_congr rfl fun i hi => by
        have ne := (mem_erase.mp hi).1
        simp [V,ne,N,tw i ne,K,f]
    intro i hi
    simp [V,hi]
  have pol (S : Finset (Fin n)) (z : ∀ i, Fin m) :
      Pol (fun s => marg (P s) S z) := by
    apply pol_sum _ (fun w s => P s w)
    intro w
    refine pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_)
    intro i
    refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
    intro s
    unfold K
    ring

  have polQ (S : Finset (Fin n)) (z : ∀ i, Fin m) :
      Pol (fun s => marg (Q s) S z) := by
    apply pol_sum _ (fun w s => Q s w)
    intro w
    refine pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_)
    intro i
    refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
    intro s
    unfold K
    ring

  let num (z : Vec n m) (s : ℝ) := (marg (P s) (A ∪ B) z * marg (Q s) B z -
    marg (Q s) (A ∪ B) z * marg (P s) B z) * q z
  let den (z : Vec n m) (s : ℝ) := (marg (P s) B z * marg (Q s) B z) * marg (P s) A z
  have frac (z s) (hs : 0 < s) (he : s ≤ 1) : num z s / den z s =
      cond (P s) A B z * (q z / marg (P s) A z) -
      cond (Q s) A B z * (q z / marg (P s) A z) := by
    obtain ⟨W,e,V,eq,_⟩ := ex s hs he
    unfold num den cond
    rw [← e,← eq,← div_mul_div_comm,← sub_mul,div_sub_div _ _ (massPos W _ _) (massPos V _ _),mul_comm (marg V.joint (A ∪ B) z)]
  have pn (z) : Pol (num z) := by
    have p := pol_mul (pol _ z) (polQ _ z) (f := fun s => marg (P s) (A ∪ B) z)
      (g := fun s => marg (Q s) B z)
    have p' := pol_mul (polQ _ z) (pol _ z) (f := fun s => marg (Q s) (A ∪ B) z)
      (g := fun s => marg (P s) B z)
    have neg := pol_mul (show Pol (fun _ => (-1:ℝ)) from ⟨0,deg_const 0 _⟩) p'
    apply pol_mul _ (show Pol (fun _ => q z) from ⟨0,deg_const 0 _⟩)
    simpa only [sub_eq_add_neg,neg_one_mul] using pol_add p neg
  have h : ∑ z ∈ off A x, num z 1 / den z 1 = 0 := by
    apply interpolate_sum _ num den (fun _ => 0) pn
      (fun z => pol_mul (pol_mul (pol _ _) (polQ _ _)) (pol _ _))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs he
      obtain ⟨N,e,V,ev,tv⟩ := ex s hs he.le
      have eq := hv m N V tv x g
      rw [e,ev] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr he) H.card).ne'
      rw [mul_zero,← sub_eq_zero.mpr eq,← sum_sub_distrib,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [frac z s hs he.le,signed]
      ring
    intro z s hs he
    obtain ⟨N,e,V,ev,tv⟩ := ex s hs he
    unfold den
    rw [← e,← ev]
    exact mul_pos (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)) (positive_margin _ _ _)
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  have eu : Q 1 = U.joint := by funext w; simp [Q,K]
  simp only [fun z => frac z 1 zero_lt_one le_rfl,ep,eu,sum_sub_distrib,sub_eq_zero] at h
  exact h


private noncomputable def other (H A B : Finset (Fin n)) (P : Test G) (U : Net G P.k) :=
  ∑ z ∈ off A P.x, cond U.joint A B z *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) A z / marg P.M.joint A z)

private theorem identity (hG : Acyclic G) (hy : y ∉ A) (ab : Disjoint A B)
    (hv : Same G y A B) (N : Group3 G A t y) (P : Test G) (U : Net G P.k) (tw : Twin y P.M.cpt U.cpt)
    (norm : ∀ a ∈ N.H ∩ A, Center P a) : left N.H A B P = other N.H A B P U := by
  classical
  let M := P.M
  let x := P.x
  let K := P.K
  have loc := P.loc
  have bound := P.bd
  let z : Scene n P.k := fun i => paint n P.k (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n P.k) (v : Colors n P.k) := flag3 N K i (Function.update w i v)
  let g (v : Colors n P.k) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply flag3_local N loc
    intro j hj
    by_cases e : j = i
    · subst j; simp
    rw [Function.update_of_ne e,Function.update_of_ne e,h j ((mem_insert.mp hj).resolve_left e)]
  have inv (i j : Fin n) (w : Scene n P.k) (a : Fin n) :
      (wide M).cpt a (reverseBit w i j) (reverseBit w i j a) = (wide M).cpt a w (w a) := by
    have e := (reverse_prop w i j).2.1
    have h : core (reverseBit w i j a) = core (w a) := congrFun e a
    simp only [wide,e,h]
  have zero (S : Finset (Fin n)) (ne : S ≠ N.H) (v : Scene n P.k) :
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) A v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG hy N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)
  have twin : Twin y (wide M).cpt (wide U).cpt := by
    intro i hi
    funext w v
    simp [wide,M,tw i hi]
  have e := transfer hv (wide M) (wide U) twin g z N.H L ll (flag3_norm hG N M K
    (fun i hi ia => norm i (mem_inter.mpr ⟨hi,ia⟩)))
    (fun i w v => flag3_bound N bound i _) zero
  let k (w : Fin n → Fin P.k) := ∏ i ∈ N.H, K i w
  have e' (W : Scene n P.k → ℝ) (w : Scene n P.k) :
      g (w y) * W w * ∏ i ∈ N.H, L i w (w i) = W w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,flag3_all]
  have ratio (u : Scene n P.k) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) A u / marg (wide M).joint A u =
        marg (fun w => M.joint w * k w) A (core ∘ u) / marg M.joint A (core ∘ u) := by
    have h := wide_marg M A u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio] at e
  rw [projected M z ab (fun v => marg (fun w => M.joint w * k w) A v / marg M.joint A v),
    projected U z ab (fun v => marg (fun w => M.joint w * k w) A v / marg M.joint A v),zx] at e
  exact e

private theorem otherPair (P Q : Test G) (U : Net G P.k) (H : Finset (Fin n)) :
    other H A B (pairTest P Q) (Dual.pair U Q.M) = other H A B P U * left H A B Q := by
  let f (T : Test G) (R : Net G T.k) (z : Vec n T.k) :=
    cond R.joint A B z *
      (marg (fun w => T.M.joint w * ∏ i ∈ H, T.K i w) A z / marg T.M.joint A z)
  have e (T : Test G) (R : Net G T.k) : other H A B T R = marg (f T R) Aᶜ T.x := by
    unfold other marg off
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
      marg (fun z => (pairTest P Q).M.joint z * ∏ i ∈ H, (pairTest P Q).K i z) A w =
      marg (fun z => P.M.joint z * ∏ i ∈ H, P.K i z) A (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) A (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g A w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib]
    ring

  have eq : f (pairTest P Q) (Dual.pair U Q.M) = fun z => f P U (fstV z) * f Q Q.M (sndV z) := by
    funext z
    simp only [f,cond,mv,mk,Dual.margPair,← div_mul_div_comm]
    ring
  change _ = _ * other H A B Q Q.M
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

private theorem tensor (hg : Acyclic G) (hy : y ∉ A) (ab : Disjoint A B)
    (hv : Same G y A B) (N : Group3 G A t y)
    (cov : ∀ a ∈ A, ∃ c ∈ N.H, a ∈ insert c (G c))
    (red : ∀ a ∈ A, ¬ DSep G B {a} (A \ {a})) (P : Test G) (U : Net G P.k) (tw : Twin y P.M.cpt U.cpt) :
    left N.H A B P = other N.H A B P U := by
  have hn : ∀ a ∈ N.H ∩ A, ¬ Muted G N.H A B a := by
    intro a ha mu
    obtain ⟨ah,ha⟩ := mem_inter.mp ha
    exact red a ha (unmutes hg ab cov ah ha mu)
  let L := left (G := G) N.H A B
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ A) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨P.k,P.M,P.x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,?_,by simp⟩
      have eq : L Q = 1 := by
        have h (x) : marg P.M.joint A x / marg P.M.joint A x = 1 :=
          div_self (positive_margin _ _ _).ne'
        simp only [L,Q,left,prod_const_one,mul_one,h]
        exact weights_one P.M ab P.x
      exact eq ▸ one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [Bridge.pair3]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl

  have tt : Twin y (pairTest P Q).M.cpt (Dual.pair U Q.M).cpt :=
    Dual.pairTwin (M := P.M) (U := U) (N := Q.M) (V := Q.M) tw (fun _ _ => rfl)
  have e := identity hg hy ab hv N (pairTest P Q) (Dual.pair U Q.M) tt
    fun a ha => pair_center P Q a (Or.inr (cq a ha))
  rw [Bridge.pair3,otherPair] at e
  exact mul_right_cancel₀ nq e

private noncomputable def mixedAvg (M : Model G (fun _ => Fin m)) (U : Net G m) (y : Fin n)
    (A B : Finset (Fin n)) (x : Vec n m) :=
  ∑ z ∈ off A x, cond U.joint A B z * cond M.joint {y} A z

private theorem equal_of (ya : y ∉ A) (yb : y ∉ B)
    (hv : ∀ m (M : Model G (fun _ => Fin m)) (U : Net G m), Twin y M.cpt U.cpt → ∀ (x : Vec n m),
      mixedAvg M M y A B x = mixedAvg M U y A B x) : Same G y A B := by
  intro m M U tw x g
  have aux (V : Net G m) :
      (∑ z ∈ off A x, cond V.joint A B z *
        (marg (fun w => g (w y) * M.joint w) A z / marg M.joint A z)) =
      ∑ v, g v * mixedAvg M V y A B (Function.update x y v) := by
    simp only [mixedAvg,Adjustment.Signed.offUpdate ya,mul_sum]
    rw [sum_comm (s := univ) (t := off _ _)]
    apply sum_congr rfl
    intro z _
    rw [← test_marginal M.joint y g ya z,sum_div,mul_sum]
    apply sum_congr rfl
    intro v _
    rw [cond_congr V.joint A B (z := Function.update z y v) (z' := z)
      (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi (by simp [ya,yb])) _ _),
      cond,cond,singleton_union,marg_congr M.joint A (z := Function.update z y v) (z' := z)
        (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ya) _ _)]
    ring
  rw [aux M,aux U]
  exact sum_congr rfl fun _ _ => by rw [hv m M U tw]

private theorem detect (hg : Acyclic G) (hy : y ∉ A) (ab : Disjoint A B)
    (hv : Same G y A B)
    (rd : ∀ a ∈ A, ¬ DSep G {y} {a} (A \ {a}))
    (red : ∀ a ∈ A, ¬ DSep G B {a} (A \ {a})) (M : Model G (fun _ => Fin m)) (U : Net G m) (tw : Twin y M.cpt U.cpt) (x : Vec n m) :
    cond M.joint A B x = cond U.joint A B x := by
  obtain ⟨N,cov⟩ := group hy rd
  let K (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ A, j ∈ insert i (G i) → w j = x j then 1 else 0
  have loc (i z w) (he : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have e : (∀ j ∈ A, j ∈ insert i (G i) → z j = x j) ↔
        (∀ j ∈ A, j ∈ insert i (G i) → w j = x j) :=
      ⟨fun h j hj ji => (he j ji).symm.trans (h j hj ji),
        fun h j hj ji => (he j ji).trans (h j hj ji)⟩
    simp only [K,e]
  let P : Test G := ⟨m,M,x,K,loc,by intros; unfold K; split_ifs <;> simp⟩
  have ex (V : Net G m) : other N.H A B P V = cond V.joint A B x := by
    let f (w : Vec n m) := M.joint w * ∏ i ∈ N.H, K i w
    unfold other
    dsimp only [P]
    rw [sum_eq_single_of_mem x (by simp [off])]
    · have e : marg f A x = marg M.joint A x := by
        rw [marg_eq_agree,marg_eq_agree]
        refine sum_congr rfl fun w hw => ?_
        have h : ∏ i ∈ N.H, K i w = 1 :=
          prod_eq_one fun i _ => ite_eq_left fun j hj _ => mem_agree.mp hw j hj
        simp only [f,h,mul_one]
      rw [e,div_self (massPos _ _ _),mul_one]
    intro z hz ne
    have e : marg f A z = 0 := by
      rw [marg_eq_agree]
      refine sum_eq_zero fun w hw => ?_
      have g : ∏ i ∈ N.H, K i w = 0 := by
        obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
        have ja : j ∈ A := by_contra fun h => hj (memOff3 hz _ h)
        obtain ⟨c,hc,jc⟩ := cov _ ja
        exact prod_eq_zero hc (ite_eq_right fun h =>
          hj ((mem_agree.mp hw _ ja).symm.trans (h _ ja jc)))
      simp only [f,g,mul_zero]
    rw [e,zero_div,mul_zero]
  exact (ex M).symm.trans ((tensor hg hy ab hv N cov red P U tw).trans (ex U))

private theorem completeSafe (xz : Disjoint X Z)
    (h : ∀ M N : Model G (fun _ => Fin 4), Twin d M.cpt N.cpt →
      ∀ w : Vec n 4, cond M.joint X Z w = cond N.joint X Z w) : Safe G d X Z := by
  by_contra no
  let x : Vec n 4 := fun _ => 0
  let u : Vec n 4 := fun i => if i ∈ Z then 0 else 1
  obtain ⟨P,Q,np,nq,pq,px,pu,_,zero⟩ := pairedSupport no x u (fun _ => 3)
    (by intro i; simp [x,u]; split <;> decide)
    (by intro i ni; simp only [x,u,ite_eq_right ni]; decide)
  have eq := duoForce (G := G) (d := d) (by decide : 0 < 4) (∅ : Finset ℕ)
    (fun _ U _ => marg (law U) Z x) (fun _ => duoLeft _ _) (by simp)
    (fun U V => marg (law U) (X ∪ Z) x * marg (law V) Z x -
       marg (law V) (X ∪ Z) x * marg (law U) Z x)
    (duoSub (duoMul (duoLeft _ _) (duoRight _ _)) (duoMul (duoRight _ _) (duoLeft _ _)))
    (fun M N e _ => sub_eq_zero.mpr ((div_eq_div_iff (positive_margin M _ _).ne'
      (positive_margin N _ _).ne').mp (h M N e x))) P Q np nq pq
  rw [zero x (fun _ _ => rfl) (fun _ _ => .inl rfl),zero_mul,sub_zero,
    marg_congr (law Q) Z (z := x) (z' := u) (by intro i hi; exact (ite_eq_left hi).symm)] at eq
  exact (mul_pos (normal_law np px _) (normal_law nq pu _)).ne' eq


theorem sepSub {H : Graph (Fin n)} (hs : H.Sub G) {X Y Z : Finset (Fin n)}
    (h : DSep G X Y Z) : DSep H X Y Z := by
  have ha (W) : ancestors H W ⊆ ancestors G W := by
    intro i hi
    obtain ⟨j,hj,e⟩ := anc_iff_reaches.mp hi
    exact anc_iff_reaches.mpr ⟨j,hj,reaches_sub hs e⟩
  apply transferSep h
  rintro i j _ _ ⟨u,v,w⟩
  refine ⟨ha _ u,ha _ v,?_⟩
  rcases w with w|w|⟨k,hk,hi,hj⟩
  · exact .inl (hs _ w)
  · exact .inr (.inl (hs _ w))
  · exact .inr (.inr ⟨k,ha _ hk,hs _ hi,hs _ hj⟩)

private theorem average (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (nt : t ∉ ancestors G B)
    (u : Uniform G A B t) : Same G t B A := by
  apply equal_of tb ta
  intro m M N tw x
  let W := blank t M x
  have always (V : Net G m) (tv : Twin t M.cpt V.cpt) :
      mixedAvg M V t B A x / marg W.joint {t} x =
      marg M.joint (insert t A) x / marg W.joint (insert t A) x := by
    have bw : Twin t V.cpt W.cpt :=
      fun i h => (tv i h).symm.trans (blankTwin t M x i h)
    have hi := u (L := V) (M := W) (N := M) bw (reverseTw tv) x
    have den : Dual.cross A B t V W x = marg V.joint A x * marg W.joint {t} x := by
      rw [Dual.cross,← sumMargSet _ ab.symm x,sum_mul]
      refine sum_congr rfl fun z hz => ?_
      rw [blankMass hg nt M x,sameB hg nt tv,cond,← mul_assoc,
        div_mul_cancel₀ _ (massPos V _ _),union_comm,
        marg_congr W.joint {t} (z := z) (z' := x) (by simpa using memOff3 hz t tb)]
    have num : Dual.cross A B t V M x = mixedAvg M V t B A x * marg V.joint A x := by
      rw [Dual.cross,mixedAvg,sum_mul]
      refine sum_congr rfl fun z hz => ?_
      rw [← marg_congr V.joint A (z := z) (z' := x) (fixed_off ab.symm hz)]
      simp only [cond,singleton_union]
      rw [union_comm B A,← sameB hg nt tv,mul_right_comm _ _ (marg V.joint A z),
        div_mul_cancel₀ _ (massPos V _ _)]
      ring
    rw [num,den,mul_comm (marg V.joint A x),mul_div_mul_right _ _ (massPos _ _ _)] at hi
    exact hi
  exact (div_left_inj₀ (massPos W _ _)).mp ((always M (fun _ _ => rfl)).trans (always N tw).symm)

private theorem impossible (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ne : B.Nonempty) (nt : t ∉ ancestors G B)
    (rd : ∀ v ∈ B, ¬ DSep G {t} {v} (B \ {v}))
    (red : ∀ v ∈ B, ¬ DSep G A {v} (B \ {v}))
    (sc : ¬ DSep G A {t} B) : ¬ Uniform G A B t := by
  intro u
  by_cases dt : t ∈ ancestors G A
  case neg => exact sc (Dual.screen hg ab ta tb nt dt u)
  have e : DSep G B {t} A := by
    by_contra h
    apply forbidSafe h dt ta
    apply completeSafe ab.symm
    exact fun M N tw => detect hg tb ab.symm (average hg ta tb ab nt u) rd red M N tw
  let K := under G {t}
  have sub : K.Sub G := sub_under G _
  have ac := acyclic_subgraph hg sub
  have down (S : Finset (Fin n)) (ts : t ∉ S) : t ∉ ancestors K S := by
    intro h
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp h
    have q := reach_from_sink (G := K) (fun j => by simp [K,under]) p
    exact ts (q.symm ▸ hv)
  have uk : Uniform K A B t := by
    intro m L M N tw tv
    exact u (L := L.lift sub) (M := M.lift sub) (N := N.lift sub) tw tv
  have da := Dual.screen ac ab ta tb (down B tb) (down A ta) uk
  have db := sepSub sub e
  obtain ⟨v,hv⟩ := ne
  apply rd v hv
  apply uncutTreatment hg (Serial.upMono nt (union_subset (singleton_subset_iff.mpr hv) sdiff_subset))
  rw [← erase_eq]
  let z := Function.update (Binary.nil (Fin n)) v 1
  apply Binary.distinguish ac tb hv (z := z) (by simp [z])
  intro M
  have eq (w) : cond M.joint {t} B w = cond M.joint {t} A w := by
    rw [← markov ac M da.symm w,union_comm,markov ac M db.symm]
  rw [eq,eq]
  exact cond_congr _ _ _ fun i hi => (Function.update_of_ne
    (ne_of_mem_of_not_mem hi (show v ∉ {t} ∪ A by
      simp [ne_of_mem_of_not_mem hv tb,disjoint_left.mp ab.symm hv])) _ _).symm

end Compare

theorem necessary : Formula.SetNecessary F H := by
  apply necessary_of_upstream
  intro n G t a A B hg ht tb ab ha ne nt rd red sc st
  exact Dual.reduce hg ht tb nt ab ha st (Compare.impossible hg ht tb ab ne nt rd red sc) rd red

end Via03

namespace Adj

private def formula : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.prob 1 {0, 2, 3}))))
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

/-- T is the set of treatment variables in the outcome conditional.
It is empty after the step to the simpler formula. -/
private noncomputable def average (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A ∅ z *
    (cond M.joint B ∅ z * cond M.joint Y (T ∪ (A ∪ B)) z)

private theorem average_swap (T Y A B : Finset ι) (x : ∀ i, V i) :
    average M T Y A B x = average M T Y B A x := by
  unfold average
  rw [union_comm A B]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem average_empty (T Y B : Finset ι) (x : ∀ i, V i) :
    average M T Y ∅ B x =
      ∑ z ∈ off B x, cond M.joint B ∅ z * cond M.joint Y (T ∪ B) z := by
  have e (z : ∀ i, V i) : cond M.joint ∅ ∅ z = 1 := by
    rw [cond, empty_union, div_self (joint_pos M _ _).ne']
  simp only [average, empty_union, e, one_mul]

end
section

variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V)  (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem eval_average (R : Fin 4 → Finset (Fin n)) (x : ∀ i, V i) :
    (formula.bindSets R).eval M.joint x = average M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [formula, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, biUnion_empty,
    average, off]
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

private theorem regroup_id (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  have hs : ∀ i : Fin 4, (![[0], [1], [2], [3]] : Fin 4 → List (Fin 4)) i = [i] :=
    by decide
  funext i
  simp only [regroup, hs, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty]

end
end Adj
namespace Direct

private def formula : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.prob 1 {0, 2}))))

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

private theorem cond_off (p : (∀ j, V j) → ℝ) {U S W : Finset ι}
    {x z : ∀ j, V j} (hz : z ∈ off U x) (hs : Disjoint U S) (hw : Disjoint U W) :
    cond p S W z = cond p S W x :=
  cond_congr p S W (Adj.agree_off hz (disjoint_union_right.mpr ⟨hs, hw⟩))

private theorem sum_normalized (p : (∀ j, V j) → ℝ)
    {U W : Finset ι} (h : Disjoint U W) (x : ∀ j, V j)
    (hp : 0 < marg p W x) :
    ∑ z ∈ off U x, cond p U W z = 1 := by
  unfold cond
  calc
    _ = ∑ z ∈ off U x, marg p (U ∪ W) z / marg p W x := by
      refine sum_congr rfl fun z hz => ?_
      rw [marg_congr p W (Adj.agree_off hz h)]
    _ = 1 := by rw [← Finset.sum_div, Adj.sum_marg_set p h, div_self hp.ne']

/-- Average a conditional over U. Either the conditional ignores U, or
    the weight is the conditional distribution of U given W. -/
private theorem average (M : Model G V) {U Y H W : Finset ι}
    (hy : Disjoint U Y) (hh : Disjoint U H) (hw : Disjoint U W)
    (h : (∀ z, cond M.joint Y (U ∪ W) z = cond M.joint Y W z) ∨
         (∀ z, cond M.joint U H z = cond M.joint U W z)) (x : ∀ j, V j) :
    ∑ z ∈ off U x, cond M.joint U H z * cond M.joint Y (U ∪ W) z =
      cond M.joint Y W x := by
  rcases h with h | h
  · calc
      _ = ∑ z ∈ off U x, cond M.joint U H z * cond M.joint Y W x := by
        refine sum_congr rfl fun z hz => ?_
        rw [h z, cond_off M.joint hz hy hw]
      _ = _ := by
        rw [← Finset.sum_mul, sum_normalized _ hh x (Adj.joint_pos M _ _), one_mul]
  · simp only [h]
    exact Adj.total_set _ hy hw x fun _ _ => Adj.joint_pos M _ _

private theorem markov  (hg : Acyclic G) (M : Model G V)
    {Y U W : Finset ι} (hyu : Disjoint Y U) (hyw : Disjoint Y W)
    (huw : Disjoint U W) (h : DSep G Y U W) (z : ∀ j, V j) :
    cond M.joint Y (U ∪ W) z = cond M.joint Y W z := by
  exact SetTools.markov hg M h z
private structure Apart (T Y A B : Finset ι) : Prop where
  ty : Disjoint T Y
  ta : Disjoint T A
  tb : Disjoint T B
  ya : Disjoint Y A
  yb : Disjoint Y B
  ab : Disjoint A B

private noncomputable def value (p : (∀ j, V j) → ℝ) (T Y A B : Finset ι)
    (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x,
    cond p A B z * (cond p B T z * cond p Y (A ∪ T) z)
end

section
variable {n : ℕ} {G : Graph (Fin n)}
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem eval_bound (R : Fin 4 → Finset (Fin n)) (p : (∀ j, V j) → ℝ)
    (x : ∀ j, V j) :
    (formula.bindSets R).eval p x = value p (R 0) (R 1) (R 2) (R 3) x := by
  simp only [formula, Formula.bindSets, biUnion_insert, singleton_biUnion,
    biUnion_empty, SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob,
    value, off, Finset.union_comm (R 0) (R 3), Finset.union_comm (R 0) (R 2)]

private theorem apart_of_binding (hr : Binding R t y) :
    Apart (R 0) (R 1) (R 2) (R 3) :=
  ⟨hr.disjoint 0 1 (by decide), hr.disjoint 0 2 (by decide),
   hr.disjoint 0 3 (by decide), hr.disjoint 1 2 (by decide),
   hr.disjoint 1 3 (by decide), hr.disjoint 2 3 (by decide)⟩

end
end Direct
/- Normalization over the outcome. All functions here take full assignments.
The sum in the denominator also respects agreement outside the removed block. -/
noncomputable section

open Direct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B U K : Finset ι}

private def normY (Y : Finset ι) (f : (∀ j, V j) → ℝ) (x : ∀ j, V j) : ℝ :=
  f x / ∑ z ∈ off Y x, f z

private def ratio (T Y A B : Finset ι) : (∀ j, V j) → ℝ :=
  normY Y fun z =>
    cond M.joint T (Y ∪ (A ∪ B)) z * cond M.joint Y A z

private def estimate (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A B z *
    (cond M.joint B T z * ratio M T Y A B z)

private theorem eval_estimate (R : Fin 4 → Finset ι) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = estimate M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_div, SetFormula.eval_prob,
    estimate, ratio, normY, off]

private theorem sum_off_congr (Y : Finset ι) (f : (∀ j, V j) → ℝ)
    (hf : ∀ x z, z ∈ off U x → f z = f x) {x z : ∀ j, V j} (hz : z ∈ off U x) :
    ∑ w ∈ off Y z, f w = ∑ w ∈ off Y x, f w := by
  induction Y using Finset.induction_on generalizing f with
  | empty => simpa only [off_empty, sum_singleton] using hf x z hz
  | @insert i Y hi ih =>
    rw [sum_off_insert hi, sum_off_insert hi]
    apply ih
    intro a b hb
    refine sum_congr rfl fun u _ => hf _ _ ?_
    apply mem_filter.mpr
    refine ⟨mem_univ _, fun j hj => ?_⟩
    by_cases he : j = i
    · subst j
      simp
    · rw [Function.update_of_ne he, Function.update_of_ne he]
      exact (mem_filter.mp hb).2 j hj

private theorem ratio_off (ut : Disjoint U T) (uy : Disjoint U Y)
    (ua : Disjoint U A) (ub : Disjoint U B) {x z : ∀ j, V j} (hz : z ∈ off U x) :
    ratio M T Y A B z = ratio M T Y A B x := by
  let f := fun w => cond M.joint T (Y ∪ (A ∪ B)) w * cond M.joint Y A w
  have hf (a b : ∀ j, V j) (hb : b ∈ off U a) : f b = f a := by
    unfold f
    rw [cond_off _ hb ut (disjoint_union_right.mpr
      ⟨uy, disjoint_union_right.mpr ⟨ua, ub⟩⟩), cond_off _ hb uy ua]
  exact congrArg₂ (· / ·) (hf x z hz) (sum_off_congr Y f hf hz)

private theorem cond_ne (U K : Finset ι) (x : ∀ j, V j) :
    cond M.joint U K x ≠ 0 :=
  div_ne_zero (Adj.joint_pos M _ _).ne' (Adj.joint_pos M _ _).ne'

/-- A positive conditional that does not read Y cancels in normalization. -/
private theorem norm_scale (hu : Disjoint Y U) (hk : Disjoint Y K)
    (f g : (∀ j, V j) → ℝ)
    (h : ∀ z, f z = cond M.joint U K z * g z) :
    normY Y f = normY Y g := by
  funext x
  have den : ∑ z ∈ off Y x, f z = cond M.joint U K x * ∑ z ∈ off Y x, g z := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun z hz => by rw [h, cond_off _ hz hu hk]
  rw [normY, normY, den, h, mul_div_mul_left _ _ (cond_ne M _ _ _)]

private theorem norm_cond (hk : Disjoint Y K) :
    normY Y (cond M.joint Y K) = cond M.joint Y K := by
  funext x
  rw [normY, Adj.normalized M hk, div_one]

private theorem swap_cond (T Y K : Finset ι) (z : ∀ j, V j) :
    cond M.joint T (Y ∪ K) z * cond M.joint Y K z =
      cond M.joint T K z * cond M.joint Y (T ∪ K) z := by
  rw [mul_comm, ← Adj.chain _ T Y K z (Adj.joint_pos M _ _),
    ← Adj.chain _ Y T K z (Adj.joint_pos M _ _), union_comm T Y]

/-- Expose the two conditionals of Y which can ignore part of B. -/
private theorem ratio_by_outcome (yt : Disjoint Y T) (ya : Disjoint Y A)
    (yb : Disjoint Y B) :
    ratio M T Y A B = normY Y (fun z => cond M.joint Y (T ∪ (A ∪ B)) z *
      (cond M.joint Y A z / cond M.joint Y (A ∪ B) z)) := by
  apply norm_scale M yt (disjoint_union_right.mpr ⟨ya, yb⟩)
  intro z
  rw [← mul_assoc, ← swap_cond, mul_assoc, mul_comm (cond M.joint Y (A ∪ B) z),
    div_mul_cancel₀ _ (cond_ne M _ _ _)]

/-- Bayes' rule exposes the two conditionals which can ignore part of A. -/
private theorem ratio_by_block (yt : Disjoint Y T) (ya : Disjoint Y A)
    (yb : Disjoint Y B) :
    ratio M T Y A B = normY Y (fun z => cond M.joint Y (T ∪ (A ∪ B)) z /
      cond M.joint B (Y ∪ A) z) := by
  rw [ratio_by_outcome M yt ya yb]
  apply norm_scale M yb ya
  intro z
  have e : cond M.joint Y A z / cond M.joint Y (A ∪ B) z =
      cond M.joint B A z / cond M.joint B (Y ∪ A) z := by
    rw [div_eq_div_iff (cond_ne M _ _ _) (cond_ne M _ _ _), mul_comm, union_comm A B]
    exact swap_cond M B Y A z
  rw [e, ← mul_div_assoc, ← mul_div_assoc, mul_comm _ (cond M.joint B A z)]

variable  (hg : Acyclic G)

section Removal
include hg

/-- Drop U from a conditional with three conditioning blocks. -/
private theorem ignore_part {X L : Finset ι}
    (ux : Disjoint U X) (ul : Disjoint U L) (ua : Disjoint U A) (ub : Disjoint U B)
    (xl : Disjoint X L) (xa : Disjoint X A) (xb : Disjoint X B)
    (h : DSep G X U (A ∪ (B ∪ L))) :
    cond M.joint X (L ∪ (U ∪ (A ∪ B))) = cond M.joint X (L ∪ (A ∪ B)) := by
  rw [union_left_comm L U, show L ∪ (A ∪ B) = A ∪ (B ∪ L) by ac_rfl]
  exact funext (markov hg M ux.symm
    (disjoint_union_right.mpr ⟨xa, disjoint_union_right.mpr ⟨xb, xl⟩⟩)
    (disjoint_union_right.mpr ⟨ua, disjoint_union_right.mpr ⟨ub, ul⟩⟩) h)

private theorem ratio_dropA (d : Apart T Y A B)
    (ut : Disjoint U T) (uy : Disjoint U Y) (ua : Disjoint U A) (ub : Disjoint U B)
    (h : (DSep G T U (A ∪ (B ∪ Y)) ∧ DSep G Y U A) ∨
         (DSep G B U (A ∪ Y) ∧ DSep G Y U (A ∪ (B ∪ T)))) :
    ratio M T Y (U ∪ A) B = ratio M T Y A B := by
  rcases h with ⟨ht, hy⟩ | ⟨hb, hy⟩
  · simp only [ratio, union_assoc U A B,
      ignore_part M hg ut uy ua ub d.ty d.ta d.tb ht,
      markov hg M uy.symm d.ya ua hy]
  · have e : cond M.joint B (Y ∪ (U ∪ A)) = cond M.joint B (Y ∪ A) := by
      rw [union_left_comm Y U A, union_comm Y A]
      exact funext (markov hg M ub.symm
        (disjoint_union_right.mpr ⟨d.ab.symm, d.yb.symm⟩)
        (disjoint_union_right.mpr ⟨ua, uy⟩) hb)
    rw [ratio_by_block M d.ty.symm (disjoint_union_right.mpr ⟨uy.symm, d.ya⟩) d.yb,
      ratio_by_block M d.ty.symm d.ya d.yb, union_assoc U A B, e,
      ignore_part M hg uy ut ua ub d.ty.symm d.ya d.yb hy]

private theorem ratio_dropB (d : Apart T Y A B)
    (ut : Disjoint U T) (uy : Disjoint U Y) (ua : Disjoint U A) (ub : Disjoint U B)
    (h : DSep G T U (A ∪ (B ∪ Y)) ∨
         (DSep G Y U (A ∪ (B ∪ T)) ∧ DSep G Y U (A ∪ B))) :
    ratio M T Y A (U ∪ B) = ratio M T Y A B := by
  rcases h with ht | ⟨hy, hy'⟩
  · simp only [ratio, union_left_comm A U B, ignore_part M hg ut uy ua ub d.ty d.ta d.tb ht]
  · rw [ratio_by_outcome M d.ty.symm d.ya (disjoint_union_right.mpr ⟨uy.symm, d.yb⟩),
      ratio_by_outcome M d.ty.symm d.ya d.yb, union_left_comm A U B,
      ignore_part M hg uy ut ua ub d.ty.symm d.ya d.yb hy]
    simp only [markov hg M uy.symm (disjoint_union_right.mpr ⟨d.ya, d.yb⟩)
      (disjoint_union_right.mpr ⟨ua, ub⟩) hy']

/-- Once the ratio ignores a removed part of A, its conditional weight integrates to one. -/
private theorem removeA (d : Apart T Y A B)
    (ut : Disjoint U T) (uy : Disjoint U Y) (ua : Disjoint U A) (ub : Disjoint U B)
    (h : (DSep G T U (A ∪ (B ∪ Y)) ∧ DSep G Y U A) ∨
         (DSep G B U (A ∪ Y) ∧ DSep G Y U (A ∪ (B ∪ T)))) (x : ∀ j, V j) :
    estimate M T Y (U ∪ A) B x = estimate M T Y A B x := by
  have uh := disjoint_union_right.mpr ⟨ua, ub⟩
  unfold estimate
  rw [ratio_dropA M hg d ut uy ua ub h, union_assoc U A B,
    Adj.split_sum uh]
  refine sum_congr rfl fun z _ => ?_
  rw [← one_mul (cond M.joint A B z * _), ← Adj.normalized M uh z, Finset.sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [Adj.chain M.joint U A B w (Adj.joint_pos M _ _), cond_off _ hw ua ub,
    cond_off _ hw ub ut, ratio_off M ut uy ua ub hw]
  ac_rfl

/-- The B weight integrates A's conditional by either clause of its removal rule. -/
private theorem removeB (d : Apart T Y A B)
    (ut : Disjoint U T) (uy : Disjoint U Y) (ua : Disjoint U A) (ub : Disjoint U B)
    (h : (DSep G T U (A ∪ (B ∪ Y)) ∨
         (DSep G Y U (A ∪ (B ∪ T)) ∧ DSep G Y U (A ∪ B))) ∧
         (DSep G A U B ∨ DSep G T U B)) (x : ∀ j, V j) :
    estimate M T Y A (U ∪ B) x = estimate M T Y A B x := by
  have uw := disjoint_union_right.mpr ⟨ub, ut⟩
  have hm : ∀ z, ∑ w ∈ off U z, cond M.joint U (B ∪ T) w *
      cond M.joint A (U ∪ B) w = cond M.joint A B z := by
    apply Direct.average M ua uw ub
    rcases h.2 with ha | ht
    · exact Or.inl (markov hg M ua.symm d.ab ub ha)
    · right
      rw [union_comm B T]
      exact fun z => markov hg M ut ub d.tb ht.symm z
  unfold estimate
  rw [ratio_dropB M hg d ut uy ua ub h.1, union_left_comm A U B,
    Adj.split_sum (disjoint_union_right.mpr ⟨ua, ub⟩)]
  refine sum_congr rfl fun z _ => ?_
  rw [← hm z, Finset.sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [Adj.chain M.joint U B T w (Adj.joint_pos M _ _),
    cond_off _ hw ub ut, ratio_off M ut uy ua ub hw]
  ac_rfl

end Removal
end

section Steps
open Direct
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (hg : Acyclic G)
variable {T Y A B : Finset ι}
include hg

/-- Step 1: Bayes' rule when T is independent of B given A and Y. -/
theorem posterior_step_one (d : Apart T Y A B) (h : DSep G T B (A ∪ Y)) :
    ratio M T Y A B = cond M.joint Y (T ∪ A) := by
  refine Eq.trans ?_ (norm_cond M (disjoint_union_right.mpr ⟨d.ty.symm, d.ya⟩))
  apply norm_scale M d.ty.symm d.ya
  intro z
  rw [union_comm A Y] at h
  rw [union_comm A B, union_left_comm Y B,
    markov hg M d.tb (disjoint_union_right.mpr ⟨d.ty, d.ta⟩)
      (disjoint_union_right.mpr ⟨d.yb.symm, d.ab.symm⟩) h, swap_cond]

/-- Step 2: Bayes' rule when Y is independent of B given A. -/
theorem posterior_step_two (d : Apart T Y A B) (h : DSep G Y B A) :
    ratio M T Y A B = cond M.joint Y (T ∪ (A ∪ B)) := by
  have yab := disjoint_union_right.mpr ⟨d.ya, d.yb⟩
  refine Eq.trans ?_ (norm_cond M (disjoint_union_right.mpr ⟨d.ty.symm, yab⟩))
  apply norm_scale M d.ty.symm yab
  intro z
  have e : cond M.joint Y (A ∪ B) z = cond M.joint Y A z := by
    rw [union_comm]
    exact markov hg M d.yb d.ya d.ab.symm h z
  rw [← e, swap_cond]

/-- Step 3: the treatment conditional cancels when it is independent of Y given A and B. -/
theorem posterior_step_three (d : Apart T Y A B) (h : DSep G T Y (A ∪ B)) :
    ratio M T Y A B = cond M.joint Y A := by
  have yab := disjoint_union_right.mpr ⟨d.ya, d.yb⟩
  refine Eq.trans ?_ (norm_cond M d.ya)
  apply norm_scale M d.ty.symm yab
  intro z
  rw [markov hg M d.ty (disjoint_union_right.mpr ⟨d.ta, d.tb⟩) yab h]

end Steps

section Bindings
open Direct
variable {n : ℕ} {G : Graph (Fin n)}
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Every stated removal preserves Shape64 on every positive model, for arbitrary disjoint sets. -/
theorem removal_preserves (hg : Acyclic G)
    (hr : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_estimate, eval_estimate]
  have d := apart_of_binding hr
  have dr := apart_of_binding (Adj.binding_remove hr i v)
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · have sub : {v} ⊆ R 2 := singleton_subset_iff.mpr hv
    change Apart (R 0) (R 1) (R 2 \ {v}) (R 3) at dr
    have ei : isolateRole R 0 v = ![R 0, R 1, R 2 \ {v}, R 3, {v}] := by
      funext j
      rcases (show ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by decide) j with
        rfl | rfl | rfl | rfl | rfl <;> rfl
    simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, ei] at hd
    have e := removeA M hg dr (disjoint_of_subset_left sub d.ta.symm)
      (disjoint_of_subset_left sub d.ya.symm) disjoint_sdiff
      (disjoint_of_subset_left sub d.ab)
      (by simpa [union_assoc, union_comm, union_left_comm] using hd) x
    rw [Finset.union_sdiff_of_subset sub] at e
    exact e
  · have sub : {v} ⊆ R 3 := singleton_subset_iff.mpr hv
    change Apart (R 0) (R 1) (R 2) (R 3 \ {v}) at dr
    have ei : isolateRole R 1 v = ![R 0, R 1, R 2, R 3 \ {v}, {v}] := by
      funext j
      rcases (show ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by decide) j with
        rfl | rfl | rfl | rfl | rfl <;> rfl
    simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, ei] at hd
    have e := removeB M hg dr (disjoint_of_subset_left sub d.tb.symm)
      (disjoint_of_subset_left sub d.yb.symm) (disjoint_of_subset_left sub d.ab.symm)
      disjoint_sdiff (by simpa [union_assoc, union_comm, union_left_comm] using hd) x
    rw [Finset.union_sdiff_of_subset sub] at e
    exact e

/-- The model-wise equality for step 1. -/
theorem formula_step_one (hg : Acyclic G) (hr : Binding R t y)
    (h : W_1.HoldsSets G R) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (Via03.F.bindSets R).eval M.joint x := by
  rw [eval_estimate]
  have d := apart_of_binding hr
  have w : DSep G (R 0) (R 3) (R 2 ∪ R 1) := by
    simpa [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion] using h
  unfold estimate
  rw [posterior_step_one M hg d w]
  simp only [Via03.F, Formula.bindSets, biUnion_insert, singleton_biUnion,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, off]

/-- The model-wise equality for step 2. -/
theorem formula_step_two (hg : Acyclic G) (hr : Binding R t y)
    (h : W_2.HoldsSets G R) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (Via02.F.bindSets R).eval M.joint x := by
  rw [eval_estimate]
  have d := apart_of_binding hr
  have w : DSep G (R 1) (R 3) (R 2) := by
    simpa [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion] using h
  unfold estimate
  rw [posterior_step_two M hg d w]
  simp only [Via02.F, Formula.bindSets, biUnion_insert, singleton_biUnion,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, off]

/-- The model-wise equality for step 3. -/
theorem formula_step_three (hg : Acyclic G) (hr : Binding R t y)
    (h : W_3.HoldsSets G R) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (Via00.F.bindSets R).eval M.joint x := by
  rw [eval_estimate]
  have d := apart_of_binding hr
  have w : DSep G (R 0) (R 1) (R 2 ∪ R 3) := by
    simpa [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion] using h
  unfold estimate
  rw [posterior_step_three M hg d w]
  simp only [Via00.F, Formula.bindSets, biUnion_insert, singleton_biUnion,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, off]

end Bindings

set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

/-- The disjunction of the three simplifications. -/
def HasRoute {n : ℕ} (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) : Prop :=
  W_1.HoldsSets G R ∨ W_2.HoldsSets G R ∨ W_3.HoldsSets G R

/-- Every base criterion branch already implies one of the three simplifications. -/
theorem criterion_has_route {n : ℕ} {G : Graph (Fin n)}
    {R : Fin 4 → Finset (Fin n)} (h : C.HoldsSets G R) : HasRoute G R := by
  simp only [C, Crit.HoldsSets] at h
  change W_1.HoldsSets G R ∨ W_2.HoldsSets G R ∨ W_3.HoldsSets G R
  simp only [W_1, W_2, W_3, Crit.HoldsSets]
  rcases h with ⟨_,ht,_⟩ | ⟨ht,_⟩ | ⟨ht,_⟩ | ⟨_,_,ht | ht⟩
  · exact Or.inr (Or.inr ht)
  · exact Or.inl ht
  · exact Or.inl ht
  · exact Or.inl ht
  · exact Or.inr (Or.inl ht.symm)

/-- Once a simplification applies, necessity follows from the accepted simpler set theorem. -/
theorem necessary_of_route {n : ℕ} {G : Graph (Fin n)}
    {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hs : HasRoute G R) : H n G R := by
  apply GraphCond.Pruned.base
  right
  rcases hs with h | h | h
  · left
    refine ⟨h, ?_⟩
    rw [Adj.regroup_id]
    change Via03.H n G R
    apply Via03.necessary n G hg R t y hr
    intro card M x
    rw [← formula_step_one hg hr h M x]
    exact hv card M x
  · right; left
    refine ⟨h, ?_⟩
    rw [Adj.regroup_id]
    change Via02.H n G R
    apply Via02.necessary n G hg R t y hr
    intro card M x
    rw [← formula_step_two hg hr h M x]
    exact hv card M x
  · right; right
    refine ⟨h, ?_⟩
    rw [Adj.regroup_id]
    change Via00.H n G R
    apply Via00.necessary n G hg R t y hr
    intro card M x
    rw [← formula_step_three hg hr h M x]
    exact hv card M x

/-- No variable can currently be removed by D. -/
def Irreducible {n : ℕ} (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) : Prop :=
  ¬ ∃ i : Fin 2, ∃ v ∈ R i.succ.succ, (D i).HoldsSets G (isolateRole R i v)

private theorem size_remove {n : ℕ} {R : Fin 4 → Finset (Fin n)}
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ) :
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

/-- The remaining obligation: an irreducible valid formula admits a simplification. -/
def IrreducibleRoutes : Prop :=
  ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
    ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Irreducible G R → HasRoute G R

/-- Strong induction reduces full necessity precisely to IrreducibleRoutes. -/
theorem necessary_of_irreducible_routes (base : IrreducibleRoutes) :
    Formula.SetNecessary F H := by
  intro n G hg R t y hr hv
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases red : Irreducible G R
    · exact necessary_of_route hg hr hv (base n G hg R t y hr hv red)
    obtain ⟨i,v,hin,hd⟩ := Classical.byContradiction red
    apply GraphCond.Pruned.step R i v hin hd
    refine ih _ ((size_remove i v hin).trans_eq hm) (remove R i v) (Adj.binding_remove hr i v) ?_ rfl
    intro card M x
    rw [← removal_preserves hg hr i v hin hd, hv card M x]

/-- On an irreducible binding, the stated graph condition already contains a simplification. -/
theorem route_of_irreducible_condition {n : ℕ} {G : Graph (Fin n)}
    {R : Fin 4 → Finset (Fin n)} (red : Irreducible G R) (h : H n G R) :
    HasRoute G R := by
  cases h with
  | base S h =>
    simp only [GraphCond.or, Crit.sets, GraphCond.viaWhole] at h
    rcases h with hc | ⟨w,_⟩ | ⟨w,_⟩ | ⟨w,_⟩
    · exact criterion_has_route hc
    · exact Or.inl w
    · exact Or.inr (Or.inl w)
    · exact Or.inr (Or.inr w)
  | step S i v hin hd _ =>
    exact (red ⟨i,v,hin,hd⟩).elim

/-- The remaining irreducible-route claim is equivalent to the requested theorem. -/
theorem necessity_iff_irreducible_routes :
    Formula.SetNecessary F H ↔ IrreducibleRoutes := by
  constructor
  · intro h n G hg R t y hr hv red
    exact route_of_irreducible_condition red (h n G hg R t y hr hv)
  · exact necessary_of_irreducible_routes

def RouteExists {n : ℕ} (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  DSep G {y} B A ∨ DSep G {t} B (A ∪ {y}) ∨ DSep G {t} {y} (A ∪ B)

theorem route_iff {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} (hr : Binding R t y) :
    HasRoute G R ↔ RouteExists G t y (R 2) (R 3) := by
  simp only [HasRoute, RouteExists, W_1, W_2, W_3, Crit.HoldsSets,
    Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
    hr.treatment, hr.outcome]
  tauto

namespace Outcome
open SetTools SetTools.Binary SetTools.Lines
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
def sw (u v : Fin 2) := if u = 0 then v else flipBit v
def perm (x z : ι → Fin 2) := fun i => sw (x i) (z i)
theorem inv (x : ι → Fin 2) : Function.Involutive (perm x) := by
  intro z
  funext i
  exact (show ∀ a b, sw a (sw a b) = b by decide) _ _

noncomputable def turn (M : Net G) (x : ι → Fin 2) : Net G where
  cpt i z u := M.cpt i (perm x z) (sw (x i) u)
  local_ i z w e := by
    have h : M.cpt i (perm x z) = M.cpt i (perm x w) :=
      M.local_ i _ _ fun j hj => by simp only [perm,e j hj]
    rw [h]
  pos i z u := M.pos _ _ _
  norm i z := by
    have e := M.norm i (perm x z)
    by_cases hi : x i = 0
    · simpa [sw,hi] using e
    · rw [Fin.sum_univ_two] at e ⊢
      simpa [sw,hi,flipBit,add_comm] using e

theorem turnMass (M : Net G) (x z : ι → Fin 2) (W : Finset ι) :
    marg (turn M x).joint W z = marg M.joint W (perm x z) := by
  have map (a b : ι → Fin 2) (h : ∀ i ∈ W, a i = b i) :
      ∀ i ∈ W, perm x a i = perm x b i := fun i hi => by simp only [perm,h i hi]
  refine sum_nbij' (perm x) (perm x) ?_ ?_ (fun w _ => inv x w) (fun w _ => inv x w)
    (fun w _ => rfl)
  · exact fun w hw => mem_filter.mpr ⟨mem_univ _,map w z (mem_filter.mp hw).2⟩
  · intro w hw
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have h := map w (perm x z) (mem_filter.mp hw).2
    rwa [inv x z] at h

theorem permSelf (x : ι → Fin 2) : perm x x = nil ι := by
  funext i
  exact (show ∀ u, sw u u = 0 by decide) _

end Outcome
namespace Outcome
open SetTools SetTools.Binary SetTools.Lines

/- With binary Y let p, q, r denote the three probabilities of its first
value given AB, A and TAB. Randomizing that value sends each u to
(x+u)/(x+y). After Bayes' rule and normalization there is a pole in y
at p - (r-p)(q-p)/(x+p). The identity for the effect rules it out. -/

private theorem polyId : Poly (fun x => x) := by
  simpa only [blend,mul_zero,mul_one,zero_add] using linear 0 1

private theorem avoid {κ : Type} (S : Finset κ) (p k : κ → ℝ) (a : κ)
    (hk : k a ≠ 0) :
    ∃ x : ℝ, 0 < x ∧ ∀ i ∈ S,
      (p a - p i) * ((x + p a)*(x + p i)) - k a*(x+p i) + k i*(x+p a) = 0 →
      p a = p i ∧ k a = k i := by
  classical
  let f (i : κ) (x : ℝ) := (p a - p i) * ((x + p a)*(x + p i)) - k a*(x+p i) + k i*(x+p a)
  have fin (i : κ) : {x | f i x = 0 ∧ ¬ (p a = p i ∧ k a = k i)}.Finite := by
    by_contra hn
    have h := Set.not_finite.mp hn
    have hp : Poly (f i) :=
      (((const _).mul ((polyId.add (const _)).mul (polyId.add (const _)))).sub
        ((const _).mul (polyId.add (const _)))).add ((const _).mul (polyId.add (const _)))
    have z := hp.zero h (fun _ hx => hx.1)
    obtain ⟨x,_,ne⟩ := h.nonempty
    apply ne
    have eq : p a = p i := by
      have e := z (-p a)
      unfold f at e
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show k a * (p a - p i) = 0 by linarith only [e])).resolve_left hk
    refine ⟨eq,?_⟩
    have e := z (1 - p a)
    unfold f at e
    rw [← eq] at e
    linarith only [e]
  have fe (U : Finset κ) : {x | ∃ i ∈ U, f i x = 0 ∧ ¬ (p a = p i ∧ k a = k i)}.Finite := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert i U _ ih =>
      apply ((fin i).union ih).subset
      rintro x ⟨j,hj,e⟩
      rcases mem_insert.mp hj with rfl | h
      · exact Or.inl e
      · exact Or.inr ⟨j,h,e⟩
  have inf : {x : ℝ | 0 < x}.Infinite := by
    apply (infiniteLine.sdiff (Set.finite_singleton 0)).mono
    exact fun x hx => lt_of_le_of_ne hx.1.1 (Ne.symm (show x ≠ 0 from hx.2))
  obtain ⟨x,hx,hn⟩ := (inf.sdiff (fe S)).nonempty
  refine ⟨x,hx,fun i hi he => by_contra fun ne => hn ?_⟩
  exact ⟨i,hi,he,ne⟩

private theorem grouped {κ : Type} [DecidableEq κ] (S : Finset κ) (D N : κ → ℝ → ℝ)
    (a : κ) (ha : a ∈ S) (c : ℝ) (u : ℝ)
    (hd : ∀ i, Poly (D i)) (hn : ∀ i, Poly (N i))
    (eq : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∑ i ∈ S, N i s / D i s = c)
    (hp : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ i ∈ S, D i s ≠ 0)
    (hu : D a u = 0) (same : ∀ i ∈ S, D i u = 0 → D i = D a) :
    ∑ i ∈ S.filter (fun i => D i u = 0), N i u = 0 := by
  classical
  let T := S.filter fun i => D i u = 0
  let R := S.filter fun i => ¬ D i u = 0
  let L := insert a R
  have ha' : a ∉ R := fun h => (mem_filter.mp h).2 hu
  let M (i : κ) (s : ℝ) := if i = a then ∑ j ∈ T, N j s else N i s
  have pm (i : κ) : Poly (M i) := by
    by_cases e : i = a
    · simpa only [M,ite_eq_left e] using sumP T N (fun j _ => hn j)
    simpa only [M,ite_eq_right e] using hn i
  have hl : L ⊆ S := insert_subset ha (filter_subset _ _)
  have z := isolateRatio (S := L) (mem_insert_self a R) D M (fun _ => c) u (const c)
    hd pm (by
      intro s hs he
      rw [← eq s hs he,← sum_filter_add_sum_filter_not S (fun i => D i u = 0),
          show L = insert a R from rfl,sum_insert ha']
      congr 1
      · simp only [M, ite_true, sum_div]
        exact sum_congr rfl fun i hi => by rw [same i (mem_filter.mp hi).1 (mem_filter.mp hi).2]
      · exact sum_congr rfl fun i hi => by unfold M; rw [ite_eq_right (ne_of_mem_of_not_mem hi ha')])
    (fun s hs he i hi => hp s hs he i (hl hi)) hu (by
      intro i hi
      have m := (mem_insert.mp (mem_of_mem_erase hi)).resolve_left (ne_of_mem_erase hi)
      exact (mem_filter.mp m).2)
  simpa only [M,ite_true,T] using z

theorem pole {κ : Type} [DecidableEq κ] (S : Finset κ) (w p q r : κ → ℝ)
    (hw : ∀ i ∈ S, 0 < w i) (hp : ∀ i ∈ S, 0 < p i)
    (hq : ∀ i ∈ S, 0 < q i) (hr : ∀ i ∈ S, 0 < r i)
    (eff : ℝ)
    (pos : ∀ x : ℝ, 0 < x → ∀ y : ℝ, 1 < y → ∀ i ∈ S,
      0 < (x+p i)*(y-p i)+(r i-p i)*(q i-p i))
    (eq : ∀ x : ℝ, 0 < x → ∀ y : ℝ, 1 < y →
      ∑ i ∈ S, w i * (x+r i)*(x+q i)*(y-p i) /
        ((x+p i)*(y-p i)+(r i-p i)*(q i-p i)) = x + eff)
    (a : κ) (ha : a ∈ S) : r a = p a ∨ q a = p a := by
  classical
  by_contra! he
  let k := fun i => (r i-p i)*(q i-p i)
  have ka : k a ≠ 0 := mul_ne_zero (sub_ne_zero.mpr he.1) (sub_ne_zero.mpr he.2)
  obtain ⟨x,hx,uniq⟩ := avoid S p k a ka
  let D (i : κ) (s : ℝ) := (x+p i)*(2+s-p i)+k i
  let N (i : κ) (s : ℝ) := w i * (x+r i)*(x+q i)*(2+s-p i)
  let u := p a - k a / (x+p a) - 2
  have hxp := add_pos hx (hp _ ha)
  have hu : D a u = 0 := by
    unfold D u
    rw [show 2 + (p a - k a / (x+p a) - 2) - p a = -(k a / (x+p a)) by ring,
      mul_neg,mul_div_cancel₀ _ hxp.ne',neg_add_cancel]
  have matchP (i) (hi : i ∈ S) (h : D i u = 0) : p a = p i ∧ k a = k i := by
    apply uniq i hi
    unfold D at h hu
    linarith only [congrArg (fun z => (x+p a)*z) h,congrArg (fun z => (x+p i)*z) hu]
  have e := grouped S D N a ha (x+eff) u
    (fun i => ((const _).mul (((const _).add polyId).sub (const _))).add (const _))
    (fun i => (const _).mul (((const _).add polyId).sub (const _)))
    (fun s hs _ => eq _ hx _ (by show 1 < 2+s; linarith))
    (fun s hs _ i hi => (pos _ hx (2+s) (by linarith) i hi).ne') hu (by
      intro i hi h
      obtain ⟨pp,kk⟩ := matchP i hi h
      funext z; unfold D; rw [pp,kk])
  let T := S.filter fun i => D i u = 0
  have z : (∑ i ∈ T, w i * (x+r i)*(x+q i)) * (2+u-p a) = 0 := by
    rw [sum_mul,← e]
    refine sum_congr rfl fun i hi => ?_
    rw [(matchP i (mem_filter.mp hi).1 (mem_filter.mp hi).2).1]
  have hpos : 0 < ∑ i ∈ T, w i * (x+r i)*(x+q i) := by
    apply sum_pos _ ⟨a,mem_filter.mpr ⟨ha,hu⟩⟩
    intro i hi
    have h := (mem_filter.mp hi).1
    exact mul_pos (mul_pos (hw i h) (add_pos hx (hr i h))) (add_pos hx (hq i h))
  have hh := (mul_eq_zero.mp z).resolve_left hpos.ne'
  unfold D at hu
  exact ka (by rwa [hh,mul_zero,zero_add] at hu)

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι} {t y : ι}
abbrev Row (α : Type) := α → Fin 2
def SinglePort (G : Graph ι) (y : ι) :=
  ∀ i, y ∈ G i → G y = ∅ ∧ ∀ j, y ∈ G j → j = i

variable (M : Net G) {x b : ℝ}

def noise (x b : ℝ) (v : Fin 2) := if v = 0 then x else b-1
theorem npos (v : Fin 2) (hx : 0 < x) (hb : 1 < b) : 0 < noise x b v := by
  unfold noise; split <;> linarith

def factor (M : Net G) (y i : ι) (x b : ℝ) (w : Row ι) (v : Fin 2) :=
  if i = y then (noise x b v + M.cpt y w v)/(x+b)
  else if y ∈ G i then
    (noise x b (w y) * (∑ j, M.cpt y w j * M.cpt i (Function.update w y j) v) +
      M.cpt y w (w y) * M.cpt i w v) / (noise x b (w y) + M.cpt y w (w y))
  else M.cpt i w v

def smear (M : Net G) (h : SinglePort G y) (hx : 0 < x) (hb : 1 < b) : Net G where
  cpt i := factor M y i x b
  local_ i z w e := by
    funext v
    unfold factor
    by_cases hi : i = y
    · subst i; simp only [ite_true,M.local_ y z w e]
    by_cases hj : y ∈ G i
    · have eq : M.cpt y z = M.cpt y w := M.local_ _ _ _ (by simp [(h i hj).1])
      have ec (j : Fin 2) : M.cpt i (Function.update z y j) = M.cpt i (Function.update w y j) := by
        apply M.local_
        intro a ha
        by_cases a = y
        · subst a; simp
        next ne => rw [Function.update_of_ne ne,Function.update_of_ne ne,e a ha]
      simp only [eq,e y hj,ec,M.local_ _ z w e]
    simp [hi,hj,M.local_ _ z w e]
  pos i w v := by
    unfold factor
    split
    · exact div_pos (add_pos (npos _ hx hb) (M.pos _ _ _)) (by linarith)
    split
    · exact div_pos (add_pos (mul_pos (npos _ hx hb)
        (sum_pos (fun _ _ => mul_pos (M.pos _ _ _) (M.pos _ _ _)) univ_nonempty))
        (mul_pos (M.pos _ _ _) (M.pos _ _ _))) (add_pos (npos _ hx hb) (M.pos _ _ _))
    exact M.pos _ _ _
  norm i w := by
    by_cases e : i = y
    · subst i
      simp only [factor,ite_true,← sum_div,sum_add_distrib,M.norm]
      rw [Fin.sum_univ_two,show noise x b 0 = x from rfl,
        show noise x b 1 = b-1 from rfl]
      exact (div_eq_iff (by linarith : x+b ≠ 0)).mpr (by ring)
    by_cases j : y ∈ G i
    · simp only [factor,ite_eq_right e,ite_eq_left j,← sum_div,sum_add_distrib,← mul_sum,M.norm]
      rw [sum_comm]
      simp only [← mul_sum,M.norm,mul_one]
      exact div_self (add_pos (npos _ hx hb) (M.pos _ _ _)).ne'
    simp [factor,e,j,M.norm]

theorem smearProd (hg : Acyclic G) (S : Finset ι) (hy : y ∈ S) (w : Row ι)
    (h : SinglePort G y) (hx : 0 < x) (hb : 1 < b) :
    (∏ i ∈ S, (smear M h hx hb).cpt i w (w i)) =
      (noise x b (w y) * (∑ j, ∏ i ∈ S, M.cpt i (Function.update w y j) ((Function.update w y j) i))
       + ∏ i ∈ S, M.cpt i w (w i)) / (x+b) := by
  let L (w : Row ι) i := M.cpt i w (w i)
  let K (i : ι) := (smear M h hx hb).cpt i w (w i)
  let u (j : Fin 2) := Function.update w y j
  let c := noise x b (w y)
  have loc (j) (i) (hi : y ∉ G i) : M.cpt i (u j) = M.cpt i w :=
    M.local_ i _ _ fun k hk => Function.update_of_ne (ne_of_mem_of_not_mem hk hi) _ _
  have eq (i) (hi : i ≠ y) (hn : y ∉ G i) : K i = L w i ∧ ∀ j, L (u j) i = L w i := by
    refine ⟨by simp [K,L,smear,factor,hi,hn],fun j => ?_⟩
    unfold L
    rw [loc _ i hn,show u j i = w i from Function.update_of_ne hi _ _]
  have hy' : y ∉ G y := by obtain ⟨r,e⟩ := hg; exact fun a => lt_irrefl _ (e _ _ a)
  have ly (j) : L (u j) y = M.cpt y w j := by
    unfold L; rw [loc _ _ hy',show u j y = j from Function.update_self ..]
  have ky : K y = (c + L w y)/(x+b) := by simp [K,L,c,smear,factor]
  change (∏ i ∈ S, K i) = (c * (∑ j, ∏ i ∈ S, L (u j) i) + ∏ i ∈ S, L w i) / (x+b)
  rw [← mul_prod_erase _ K hy,← mul_prod_erase _ (L w) hy,ky]
  simp only [← mul_prod_erase S (L (u _)) hy,ly]
  by_cases hc : ∃ i ∈ S.erase y, y ∈ G i
  · obtain ⟨i,hi,hyi⟩ := hc
    let R := (S.erase y).erase i
    have hrest (j) (hj : j ∈ R) := eq j (ne_of_mem_erase (mem_of_mem_erase hj))
      (fun ej => ne_of_mem_erase hj ((h i hyi).2 j ej))
    have k : (∏ j ∈ R, K j) = ∏ j ∈ R, L w j := prod_congr rfl fun j hj => (hrest j hj).1
    have l (a) : (∏ j ∈ R, L (u a) j) = ∏ j ∈ R, L w j :=
      prod_congr rfl fun j hj => (hrest j hj).2 _
    have ki : K i = (c * (∑ a, M.cpt y w a * L (u a) i) + L w y * L w i) / (c + L w y) := by
      simp [K,smear,factor,ne_of_mem_erase hi,hyi,L,c,u,Function.update_of_ne (ne_of_mem_erase hi)]
    rw [← mul_prod_erase _ K hi,← mul_prod_erase _ (L w) hi,ki,k]
    unfold R at l
    simp only [← mul_prod_erase (S.erase y) (L (u _)) hi,l,← mul_assoc,← sum_mul]
    have nn : c + L w y ≠ 0 := (add_pos (npos _ hx hb) (M.pos _ _ _)).ne'
    rw [div_mul_eq_mul_div,mul_div_cancel₀ _ nn]
    ring
  · have hr (j) (hj : j ∈ S.erase y) := eq j (ne_of_mem_erase hj) (fun e => hc ⟨j,hj,e⟩)
    have k : (∏ j ∈ S.erase y, K j) = ∏ j ∈ S.erase y, L w j := prod_congr rfl fun j hj => (hr j hj).1
    have l (a) : (∏ j ∈ S.erase y, L (u a) j) = ∏ j ∈ S.erase y, L w j :=
      prod_congr rfl fun j hj => (hr j hj).2 _
    rw [k]
    simp only [l,← sum_mul,M.norm]
    ring

def channel (y : ι) (x b : ℝ) (P Q : Law ι) :=
  ∀ w : Row ι, Q w = (noise x b (w y) * (∑ j, P (Function.update w y j)) + P w)/(x+b)

theorem channelCell {P Q : Law ι} (ch : channel y x b P Q)
    {S : Finset ι} (hy : y ∉ S) (z : Row ι) :
    marg Q (insert y S) z =
      (noise x b (z y)*marg P S z + marg P (insert y S) z)/(x+b) := by
  have split : (∑ w ∈ univ.filter (fun w : Row ι => ∀ i ∈ insert y S, w i = z i),
      ∑ j, P (Function.update w y j)) = marg P S z := by
    rw [sum_comm,← sum_marg_insert P hy z]
    refine sum_congr rfl fun j _ => ?_
    refine sum_nbij' (fun w => Function.update w y j)
      (fun w => Function.update w y (z y)) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro w hw
      refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
      by_cases e : i = y
      · subst i; simp
      rw [Function.update_of_ne e,Function.update_of_ne e,(mem_filter.mp hw).2 _ hi]
    · intro w hw
      refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
      by_cases e : i = y
      · subst i; simp
      rw [Function.update_of_ne e,(mem_filter.mp hw).2 _ hi,Function.update_of_ne e]
    · intro w hw
      have e := (mem_filter.mp hw).2 y (mem_insert_self _ _)
      rw [Function.update_idem,← e,Function.update_eq_self]
    · intro w hw
      have e := (mem_filter.mp hw).2 y (mem_insert_self _ _)
      rw [Function.update_self] at e
      rw [Function.update_idem,← e,Function.update_eq_self]
  rw [← split,marg,marg,mul_sum,← sum_add_distrib,sum_div]
  refine sum_congr rfl fun w hw => ?_
  rw [ch w,(mem_filter.mp hw).2 y (mem_insert_self _ _)]

theorem channelKeep {P Q : Law ι} (ch : channel y x b P Q)
    (hx : 0 < x) (hb : 1 < b) {S : Finset ι} (hy : y ∉ S) (z : Row ι) :
    marg Q S z = marg P S z := by
  have e (j : Fin 2) : marg P S (Function.update z y j) = marg P S z :=
    marg_congr _ _ fun _ hi => Function.update_of_ne (ne_of_mem_of_not_mem hi hy) _ _
  rw [← sum_marg_insert Q hy z]
  simp only [channelCell ch hy,e,Function.update_self,← sum_div,sum_add_distrib,← sum_mul,
    sum_marg_insert P hy]
  rw [Fin.sum_univ_two,show noise x b 0 = x from rfl,show noise x b 1 = b-1 from rfl]
  exact (div_eq_iff (by linarith : x+b ≠ 0)).mpr (by ring)

theorem obsChannel (hg : Acyclic G) (h : SinglePort G y) (hx : 0 < x) (hb : 1 < b) :
    channel y x b M.joint (smear M h hx hb).joint :=
  fun w => smearProd M hg univ (mem_univ _) w h hx hb

theorem effectChange (hg : Acyclic G) (h : SinglePort G y) (hx : 0 < x) (hb : 1 < b)
    (ht : t ≠ y) (z : Row ι) (hz : z y = 0) :
    (smear M h hx hb).effect t y z = (x + M.effect t y z)/(x+b) := by
  have ch : channel y x b (M.doJoint {t} z) ((smear M h hx hb).doJoint {t} z) := by
    intro w
    simp only [Model.doJoint,mem_singleton,forall_eq,Function.update_of_ne ht]
    by_cases e : w t = z t
    · simp only [e,ite_true]
      exact smearProd M hg _ (by simp [Ne.symm ht]) w h hx hb
    simp [e]
  simpa only [marg_empty,M.sum_doJoint hg,mul_one,hz,show noise x b 0 = x from rfl,
    Model.effect,insert_empty] using channelCell ch (notMem_empty y) z

theorem shifted (hg : Acyclic G) (h : SinglePort G y) (hx : 0 < x) (hb : 1 < b)
    {S : Finset ι} (hy : y ∉ S) (z : Row ι) :
    cond (smear M h hx hb).joint {y} S z =
      (noise x b (z y) + cond M.joint {y} S z)/(x+b) := by
  have e := obsChannel M hg h hx hb
  rw [cond,singleton_union,channelCell e hy,channelKeep e hx hb hy,cond,singleton_union,
    div_right_comm,add_div,mul_div_cancel_right₀ _ (Adj.joint_pos M _ _).ne']

theorem complement {S : Finset ι} (hy : y ∉ S) (z : Row ι) (hz : z y = 0) :
    cond M.joint {y} S (Function.update z y 1) = 1 - cond M.joint {y} S z := by
  have e := sum_cond_one M.joint hy z (Adj.joint_pos M _ _)
  rw [Fin.sum_univ_two, show Function.update z y 0 = z by rw [← hz,Function.update_eq_self]] at e
  exact eq_sub_of_add_eq' e

private theorem scalar {p q r x b : ℝ}
    (hx : 0 < x) (hb : 1 < b) (p₀ : 0 < p) (p₁ : 0 < 1-p)
    (q₀ : 0 < q) (q₁ : 0 < 1-q) (r₀ : 0 < r) (r₁ : 0 < 1-r) :
    let f := (x+r)/(x+b) * ((x+q)/(x+b) / ((x+p)/(x+b)))
    let g := (b-r)/(x+b) * ((b-q)/(x+b) / ((b-p)/(x+b)))
    let d := (x+p)*(b-p)+(r-p)*(q-p)
    0 < d ∧ f / (f + g) = (x+r)*(x+q)*(b-p)/d/(x+b) := by
  intro f g d
  have hxb : 0 < x+b := by linarith
  have hxp := add_pos hx p₀
  have hbp : 0 < b-p := by linarith
  have total : (x+r)*(x+q)*(b-p)+(b-r)*(b-q)*(x+p) = d*(x+b) := by unfold d; ring
  have hp : 0 < d*(x+b) := by
    rw [← total]
    exact add_pos (mul_pos (mul_pos (add_pos hx r₀) (add_pos hx q₀)) hbp)
      (mul_pos (mul_pos (by linarith) (by linarith)) hxp)
  refine ⟨pos_of_mul_pos_left hp hxb.le,?_⟩
  unfold f g
  rw [div_div_div_cancel_right₀ hxb.ne', div_div_div_cancel_right₀ hxb.ne',
    div_mul_div_comm,div_mul_div_comm,div_mul_eq_div_div,div_mul_eq_div_div,
    div_right_comm _ (x+b) (x+p),div_right_comm _ (x+b) (b-p),
    ← add_div,div_div_div_cancel_right₀ hxb.ne',div_add_div _ _ hxp.ne' hbp.ne',
    mul_comm (x+p) ((b-r)*(b-q)),total, div_div_eq_mul_div,← mul_assoc,div_mul_cancel₀ _ hxp.ne',div_mul_eq_div_div]

private theorem cp (S D : Finset ι) (z : Row ι) : 0 < cond M.joint S D z :=
  div_pos (Adj.joint_pos M _ _) (Adj.joint_pos M _ _)

theorem ratioShift (hg : Acyclic G) (h : SinglePort G y) (hx : 0 < x) (hb : 1 < b)
    {A B : Finset ι} (ht : t ≠ y) (ha : y ∉ A) (hb' : y ∉ B) (z : Row ι) (hz : z y = 0) :
    let p := cond M.joint {y} (A ∪ B) z
    let q := cond M.joint {y} A z
    let r := cond M.joint {y} ({t} ∪ (A ∪ B)) z
    let d := (x+p)*(b-p)+(r-p)*(q-p)
    0 < d ∧ ratio (smear M h hx hb) {t} {y} A B z =
      (x+r)*(x+q)*(b-p)/d/(x+b) := by
  have hab : y ∉ A ∪ B := by simp [ha,hb']
  have ht' : y ∉ {t} ∪ (A ∪ B) := by simp [Ne.symm ht,ha,hb']
  have neg {S : Finset ι} (hs : y ∉ S) : 0 < 1 - cond M.joint {y} S z := by
    rw [← complement M hs z hz]
    apply cp
  have sh {S : Finset ι} (hs : y ∉ S) :
      cond (smear M h hx hb).joint {y} S (Function.update z y 1) =
        (b-cond M.joint {y} S z)/(x+b) := by
    rw [shifted M hg h hx hb hs,Function.update_self,show noise x b 1 = b-1 from rfl,complement M hs z hz]
    ring
  have s0 {S : Finset ι} (hs : y ∉ S) :
      cond (smear M h hx hb).joint {y} S z =
        (x+cond M.joint {y} S z)/(x+b) := by
    rw [shifted M hg h hx hb hs,hz]; rfl
  dsimp only
  rw [ratio_by_outcome _ (by simp [Ne.symm ht]) (disjoint_singleton_left.mpr ha)
    (disjoint_singleton_left.mpr hb'), normY, show ({y} : Finset ι) = insert y ∅ from rfl, sum_off_insert (notMem_empty y),
    off_empty,sum_singleton,Fin.sum_univ_two,show Function.update z y 0 = z by rw [← hz,Function.update_eq_self]]
  rw [insert_empty]
  simp only [sh ha,sh hab,sh ht',s0 ha,s0 hab,s0 ht']
  exact scalar hx hb (cp M _ _ _) (neg hab) (cp M _ _ _) (neg ha) (cp M _ _ _) (neg ht')

theorem condComplete (hg : Acyclic G) {S B : Finset ι}
    (hy : y ∉ B) (hd : Disjoint B S)
    (h : ∀ M : Net G, cond M.joint {y} (B ∪ S) (nil ι) =
      cond M.joint {y} S (nil ι)) : DSep G {y} B S := by
  apply complete hg
  intro i hi j hj P
  obtain rfl := mem_singleton.mp hi
  let E := B.erase j
  have dis : Disjoint E ({j} ∪ S) := disjoint_union_right.mpr
    ⟨disjoint_singleton_right.mpr (notMem_erase _ _),disjoint_of_subset_left (erase_subset _ _) hd⟩
  have dy : Disjoint E {i} := disjoint_singleton_right.mpr (notMem_mono (erase_subset _ _) hy)
  have e (z : Row ι) : cond P.joint {i} (E ∪ ({j} ∪ S)) z = cond P.joint {i} S z := by
    have a : E ∪ ({j} ∪ S) = B ∪ S := by rw [← union_assoc,union_comm E,singleton_union,insert_erase hj]
    have b : perm z (nil ι) = z := by rw [← permSelf z,inv]
    rw [a]
    simpa only [cond,turnMass,b] using h (turn P z)
  have u := Adj.total_set P.joint dy dis (nil ι) (fun _ _ => Adj.joint_pos P _ _)
  have k (w) (hw : w ∈ off E (nil ι)) :
      cond P.joint {i} (E ∪ ({j} ∪ S)) w = cond P.joint {i} S (nil ι) :=
    (e w).trans (Direct.cond_off P.joint hw dy (disjoint_union_right.mp dis).2)
  rw [sum_congr rfl (fun w hw => congrArg (_ * ·) (k w hw)),← sum_mul,Adj.normalized P dis,one_mul] at u
  symm at u
  rw [cond,cond,div_eq_div_iff (Adj.joint_pos P _ _).ne' (Adj.joint_pos P _ _).ne',
      singleton_union,singleton_union,singleton_union] at u
  rw [cross,sub_eq_zero]
  exact u

theorem genericCond (G : Graph ι) (y : ι) (S D : Finset ι) :
    Generic G (fun M => cond M.joint {y} S (nil ι) ≠ cond M.joint {y} D (nil ι)) := by
  apply genLaw _ (fun P => mass P ({y} ∪ S)*mass P D - mass P ({y} ∪ D)*mass P S)
  · intro P
    rw [ne_eq,cond,cond,div_eq_div_iff (Adj.joint_pos P _ _).ne' (Adj.joint_pos P _ _).ne',ne_eq,sub_eq_zero]
    rfl
  exact fun P Q => ((massPoly P Q _).mul (massPoly P Q _)).sub
    ((massPoly P Q _).mul (massPoly P Q _))

end

section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
  {R : Fin 4 → Finset (Fin n)}

theorem splitPoint (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (h : SinglePort G y) (M : Net G) :
    let z := nil (Fin n)
    let U := R 2 ∪ R 3
    cond M.joint {y} ({t} ∪ U) z = cond M.joint {y} U z ∨
    cond M.joint {y} (R 2) z = cond M.joint {y} U z := by
  intro z U
  have d := Direct.apart_of_binding hr
  rw [hr.treatment,hr.outcome] at d
  have ht : t ≠ y := by simpa using d.ty
  have ha := disjoint_singleton_left.mp d.ya
  have hb' := disjoint_singleton_left.mp d.yb
  have hy : y ∉ U := by simp [U,ha,hb']
  let S := off U z
  let w := fun i : Row (Fin n) => cond M.joint (R 2) (R 3) i * cond M.joint (R 3) {t} i
  have hz (i) (hi : i ∈ S) : i y = 0 := Adj.agree_off hi (disjoint_singleton_right.mpr hy) y (mem_singleton_self _)
  apply pole S w (cond M.joint {y} U) (cond M.joint {y} (R 2))
    (cond M.joint {y} ({t} ∪ U)) (fun _ _ => mul_pos (cp M _ _ _) (cp M _ _ _))
    (fun _ _ => cp M _ _ _) (fun _ _ => cp M _ _ _) (fun _ _ => cp M _ _ _)
    (M.effect t y z) (fun x hx b hb i hi =>
      (ratioShift M hg h hx hb ht ha hb' i (hz i hi)).1) _ _ (by simp [S,off])
  intro x hx b hb
  let N := smear M h hx hb
  have e := hv (fun _ => 2) N z
  rw [eval_estimate,hr.treatment,hr.outcome,effectChange M hg h hx hb ht z rfl] at e
  apply (div_left_inj₀ (by linarith : x+b ≠ 0)).mp
  rw [← e,estimate,sum_div]
  have keep {L K : Finset (Fin n)} (hl : y ∉ L) (hk : y ∉ K) (i : Row (Fin n)) :
      cond N.joint L K i = cond M.joint L K i := by
    have ch := obsChannel M hg h hx hb
    rw [cond,channelKeep ch hx hb (by simp [hl,hk]),channelKeep ch hx hb hk,cond]
  refine sum_congr rfl fun i hi => ?_
  rw [keep ha hb',keep hb' (by simp [Ne.symm ht]),
    (ratioShift M hg h hx hb ht ha hb' i (hz i hi)).2]
  unfold w U
  ring

theorem splitGraph (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (h : SinglePort G y) :
    DSep G {y} (R 3) (R 2) ∨ DSep G {t} {y} (R 2 ∪ R 3) := by
  have d := Direct.apart_of_binding hr
  rw [hr.treatment,hr.outcome] at d
  let U := R 2 ∪ R 3
  by_contra! hn
  have p : ∃ M : Net G, cond M.joint {y} ({t} ∪ U) (nil _) ≠ cond M.joint {y} U (nil _) := by
    by_contra! he
    exact hn.2 (condComplete hg (disjoint_singleton_left.mp d.ty.symm)
      (disjoint_union_right.mpr ⟨d.ta,d.tb⟩) he).symm
  have q : ∃ M : Net G, cond M.joint {y} (R 2) (nil _) ≠ cond M.joint {y} U (nil _) := by
    by_contra! he
    apply hn.1
    apply condComplete hg (disjoint_singleton_left.mp d.yb) d.ab.symm
    rw [union_comm]
    exact fun M => (he M).symm
  obtain ⟨M,mp,mq⟩ := meet (genericCond _ _ _ _) (genericCond _ _ _ _) p q
  exact (splitPoint hg hr hv h M).elim mp mq
end
end Outcome

namespace Outcome
open SetTools SetTools.Binary Via03.Adjustment
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
  {R : Fin 4 → Finset (Fin n)} {U X Z A B : Finset (Fin n)}

/-- The moral component of t outside U has no family touching X. -/
def Shield (G : Graph (Fin n)) (U : Finset (Fin n)) (t : Fin n) (X : Finset (Fin n)) :=
  ∃ P : Fin n → Prop, P t ∧
    ∀ k ∈ ancestors G (insert t U), ∀ i ∈ insert k (G k), i ∉ U → P i →
      ∀ j ∈ insert k (G k), j ∉ X ∧ (j ∉ U → P j)

theorem shield_iff (ht : t ∉ U) (h : X ∪ Z = U) (d : Disjoint X Z) :
    Shield G U t X ↔ DSep G {t} X Z := by
  have e : {t} ∪ X ∪ Z = insert t U := by rw [union_assoc,h,singleton_union]
  have xu : X ⊆ U := h ▸ subset_union_left
  have zu : Z ⊆ U := h ▸ subset_union_right
  constructor
  · rintro ⟨P,pt,cl⟩
    apply paintSep (L := ancestors G (insert t U)) _ (by rw [e])
    refine ⟨fun i => i ∉ U ∧ P i, ?_, fun j hj _ u => u.1 (xu hj),?_⟩
    · intro i hi _
      obtain rfl := mem_singleton.mp hi
      exact ⟨ht,pt⟩
    intro k hk i hi j hj a b
    have step (i) (hi : i ∈ insert k (G k)) (j) (hj : j ∈ insert k (G k)) (b : j ∉ Z)
        (p : i ∉ U ∧ P i) : j ∉ U ∧ P j := by
      have m := cl k hk i hi p.1 p.2 j hj
      have nj : j ∉ U := by rw [← h,mem_union]; exact not_or.mpr ⟨m.1,b⟩
      exact ⟨nj,m.2 nj⟩
    exact ⟨step i hi j hj b,step j hj i hi a⟩
  intro s
  have m := ofSep s
  rw [e] at m
  obtain ⟨P,p,q,cl⟩ := m
  refine ⟨P,p t (mem_singleton_self _) (notMem_mono zu ht),?_⟩
  intro k hk i hi a pi j hj
  have go (v : j ∉ Z) := (cl k hk i hi j hj (notMem_mono zu a) v).mp pi
  exact ⟨fun x => q _ x (disjoint_left.mp d x) (go (disjoint_left.mp d x)),
    fun b => go (notMem_mono zu b)⟩

def Ends (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  Shield G (insert y (A ∪ B)) t {y} ∨ Shield G (insert y (A ∪ B)) t B

theorem portEnds (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (h : SinglePort G y)
    (ht : t ∈ ancestors G (insert y (R 2 ∪ R 3))) :
    Ends G t y (R 2) (R 3) := by
  have d := Direct.apart_of_binding hr
  rw [hr.treatment,hr.outcome] at d
  have nt : t ∉ insert y (R 2 ∪ R 3) := by
    simpa [disjoint_singleton_left] using
      (disjoint_union_right.mpr ⟨d.ty,disjoint_union_right.mpr ⟨d.ta,d.tb⟩⟩)
  have ny := disjoint_union_right.mpr ⟨d.ya,d.yb⟩
  have alt := (shield_iff nt (singleton_union y _) ny (G := G)).mpr
  rcases splitGraph hg hr hv h with e|e
  · have w := ofSep e
    rw [union_assoc,union_comm (R 3),singleton_union] at w
    obtain ⟨P,p,q,cl⟩ := w
    have sub := ancMon (insert_subset ht (ancSelf G _))
    by_cases a : P t
    · right
      refine ⟨P,a,?_⟩
      intro k hk i hi ni pi j hj
      have f := not_or.mp (fun m : i ∈ R 2 ∨ i ∈ R 3 => ni (mem_insert_of_mem (mem_union.mpr m)))
      have pj (nj : j ∉ R 2) := (cl _ (sub hk) _ hi _ hj f.1 nj).mp pi
      exact ⟨fun b => q _ b (disjoint_left.mp d.ab.symm b) (pj (disjoint_left.mp d.ab.symm b)),
        fun nj => pj (fun c => nj (mem_insert_of_mem (mem_union_left _ c)))⟩
    left
    apply alt
    apply paintSep (L := ancestors G (insert y (R 2 ∪ R 3))) _
      (by rw [union_assoc,singleton_union,singleton_union]; exact sub)
    refine ⟨fun i => ¬ P i,?_,?_,?_⟩
    · simpa using (fun _ : t ∉ R 2 ∪ R 3 => a)
    · intro i hi _ np
      exact np (p i hi (fun h' => disjoint_left.mp d.ya hi h'))
    exact fun k hk i hi j hj u v => not_congr (cl k hk i hi j hj
      (fun a => u (mem_union_left _ a)) (fun b => v (mem_union_left _ b)))
  exact .inl (alt e)

def oneEdge (G : Graph (Fin n)) (y k : Fin n) : Graph (Fin n) :=
  fun i => if i = k then G i else G i \ {y}

theorem oneSub (G : Graph (Fin n)) (y k : Fin n) : (oneEdge G y k).Sub G := by
  intro i; unfold oneEdge; split
  · exact Subset.rfl
  exact sdiff_subset

theorem keepAnc (G : Graph (Fin n)) (k : Fin n) (hy : y ∈ U) :
    ancestors G U ⊆ ancestors (oneEdge G y k) U := by
  intro i hi
  obtain ⟨a,ha,p⟩ := anc_iff_reaches.mp (ancCut (Or.inl hy) hi)
  refine anc_iff_reaches.mpr ⟨a,ha,reaches_sub ?_ p⟩
  intro j; unfold oneEdge under; split
  · exact sdiff_subset
  exact Subset.rfl

theorem roots (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (h : G y = ∅)
    (ht : t ∈ ancestors G (insert y (R 2 ∪ R 3))) :
    Ends G t y (R 2) (R 3) := by
  classical
  let U := insert y (R 2 ∪ R 3)
  have yu : y ∈ U := mem_insert_self _ _
  have ye : y ∈ insert t U := mem_insert_of_mem yu
  have e (k) : Ends (oneEdge G y k) t y (R 2) (R 3) := by
    have hs := oneSub G y k
    refine portEnds (acyclic_subgraph hg hs) hr (fun c => (hv c).anti hs) ?_ (keepAnc G k yu ht)
    have id (i) (hi : y ∈ oneEdge G y k i) : i = k := by
      by_contra n
      simp [oneEdge,n] at hi
    intro i hi
    exact ⟨by simp [oneEdge,h],fun j hj => (id j hj).trans (id i hi).symm⟩
  by_cases all : ∀ k, Shield (oneEdge G y k) U t {y}
  · left
    choose P pt cl using all
    refine ⟨fun i => ∀ k, P k i,pt,?_⟩
    intro l hl i hi ni pi j hj
    have b := cl l l (keepAnc G l ye hl) i (by simpa [oneEdge] using hi) ni
      (pi l) j (by simpa [oneEdge] using hj)
    refine ⟨b.1,fun nj k => ?_⟩
    have lift (v) (hv : v ∈ insert l (G l)) (nv : v ∉ U) :
        v ∈ insert l (oneEdge G y k l) := by
      unfold oneEdge
      split
      · exact hv
      exact (mem_insert.mp hv).elim (fun e => e ▸ mem_insert_self _ _)
        fun a => mem_insert_of_mem (mem_sdiff.mpr ⟨a,fun e => nv (mem_singleton.mp e ▸ yu)⟩)
    exact (cl k l (keepAnc G k ye hl) i (lift i hi ni) ni (pi k) j (lift j hj nj)).2 nj
  push Not at all
  obtain ⟨k,nk⟩ := all
  obtain ⟨P,pt,cl⟩ := (e k).resolve_left nk
  right
  refine ⟨P,pt,?_⟩
  intro l hl i hi ni pi j hj
  have lift (v) (hv : v ∈ insert l (G l)) (nv : v ≠ y) :
      v ∈ insert l (oneEdge G y k l) := by
    unfold oneEdge
    split
    · exact hv
    simpa [nv] using hv
  by_cases jy : j = y
  · subst j
    have nb : y ∉ R 3 := by simpa [hr.outcome] using hr.disjoint 1 3 (by decide)
    exact ⟨nb,fun e => (e yu).elim⟩
  exact cl l (keepAnc G k ye hl) i (lift i hi (ne_of_mem_of_not_mem yu ni).symm) ni pi j (lift j hj jy)

theorem restore (yu : y ∈ U) (nt : t ∉ U)
    (h : Shield (under G {y}) U t {y}) :
    (t ∈ ancestors G U → t ∈ ancestors (bar G {y}) U) ∧
    ∀ X, Shield (bar G {y}) U t X → Shield G U t X := by
  obtain ⟨P,pt,cl⟩ := h
  have lift (S) (low : U ⊆ S) (high : S ⊆ insert t U) (k)
      (hk : k ∈ ancestors G S) (i) (hi : i ∈ insert k (G k)) (ni : i ∉ U) (pi : P i) :
      k ≠ y ∧ k ∈ ancestors (bar G {y}) S := by
    obtain ⟨s,hs,path⟩ := anc_iff_reaches.mp hk
    induction path using Relation.ReflTransGen.head_induction_on generalizing i with
    | refl =>
      have hy : s ≠ y := by
        intro e
        subst s
        have hiy : i ≠ y := fun a => ni (a ▸ yu)
        have a : i ∈ insert y (under G {y} y) := by simpa [under,hiy] using hi
        exact (cl _ (ancSelf _ _ (mem_insert_of_mem yu)) _ a ni pi _ (mem_insert_self _ _)).1
          (mem_singleton_self _)
      exact ⟨hy,ancSelf _ _ hs⟩
    | @head a b e p ih =>
      have ha : a ∈ ancestors G (insert t U) := anc_iff_reaches.mpr ⟨s,high hs,p.head e⟩
      have hiy : i ≠ y := fun a => ni (a ▸ yu)
      have hia : i ∈ insert a (under G {y} a) := by simpa [under,hiy] using hi
      have u := cl a (ancCut (Or.inl (mem_insert_of_mem yu)) ha) i hia ni pi a (mem_insert_self _ _)
      refine ⟨fun q => u.1 (mem_singleton.mpr q),?_⟩
      by_cases l : a ∈ S
      · exact ancSelf _ _ l
      have na := notMem_mono low l
      obtain ⟨by',hb⟩ := ih (anc_iff_reaches.mpr ⟨s,hs,p⟩) a (mem_insert_of_mem e) na (u.2 na)
      apply paClosed _ _ hb
      simpa [bar,by'] using e
  refine ⟨fun ht => (lift U Subset.rfl (subset_insert _ _) t ht t (mem_insert_self _ _) nt pt).2,?_⟩
  rintro X ⟨Q,qt,kq⟩
  refine ⟨fun i => P i ∧ Q i,⟨pt,qt⟩,?_⟩
  rintro k hk i hi ni ⟨pi,qi⟩ j hj
  obtain ⟨ne,hkb⟩ := lift _ (subset_insert _ _) Subset.rfl k hk i hi ni pi
  have e : bar G {y} k = G k := by simp [bar,ne]
  have s := kq k hkb i (by rwa [e]) ni qi j (by rwa [e])
  refine ⟨s.1,fun nj => ⟨?_,s.2 nj⟩⟩
  have l (v) (hv : v ∈ insert k (G k)) (nv : v ∉ U) : v ∈ insert k (under G {y} k) := by
    have vy : v ≠ y := fun q => nv (q ▸ yu)
    simpa [under,vy] using hv
  exact (cl k (ancCut (Or.inl (mem_insert_of_mem yu)) hk) i (l i hi ni) ni pi j (l j hj nj)).2 nj

theorem ancestorRoutes (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ht : t ∈ ancestors G (insert y (R 2 ∪ R 3))) :
    RouteExists G t y (R 2) (R 3) := by
  let U := insert y (R 2 ∪ R 3)
  have d := Direct.apart_of_binding hr
  rw [hr.treatment,hr.outcome] at d
  have nt : t ∉ U := by
    simpa [U,disjoint_singleton_left] using
      (disjoint_union_right.mpr ⟨d.ty,disjoint_union_right.mpr ⟨d.ta,d.tb⟩⟩)
  have out : (under G {y}).Sub G := fun _ => sdiff_subset
  have inn : (bar G {y}).Sub G := by intro i; unfold bar; split <;> simp
  have a := portEnds (acyclic_subgraph hg out) hr (fun c => (hv c).anti out)
    (fun i hi => False.elim ((mem_sdiff.mp hi).2 (mem_singleton_self _)))
    (ancCut (Or.inl (mem_insert_self y _)) ht)
  have b : Ends G t y (R 2) (R 3) := by
    rcases a with h|⟨P,pt,cl⟩
    · have e := restore (mem_insert_self _ _) nt h
      exact (roots (acyclic_subgraph hg inn) hr (fun c => (hv c).anti inn) (by simp [bar])
        (e.1 ht)).imp (e.2 _) (e.2 _)
    right
    refine ⟨P,pt,?_⟩
    intro k hk i hi ni pi j hj
    have l (v) (hv : v ∈ insert k (G k)) (vy : v ≠ y) : v ∈ insert k (under G {y} k) := by
      simpa [under,vy] using hv
    by_cases e : j = y
    · subst j
      exact ⟨disjoint_singleton_left.mp d.yb,fun n => (n (mem_insert_self _ _)).elim⟩
    have yu : y ∈ U := mem_insert_self _ _
    exact cl k (ancCut (Or.inl (mem_insert_of_mem yu)) hk) i
      (l i hi (ne_of_mem_of_not_mem yu ni).symm) ni pi j (l j hj e)
  right
  rcases b with a|a
  · exact Or.inr ((shield_iff nt (singleton_union y _) (disjoint_union_right.mpr ⟨d.ya,d.yb⟩)).mp a)
  exact Or.inl ((shield_iff nt (show R 3 ∪ (R 2 ∪ {y}) = U by
    unfold U; rw [← singleton_union]; ac_rfl)
    (disjoint_union_right.mpr ⟨d.ab.symm,d.yb.symm⟩)).mp a)
end Outcome

namespace Outcome
open SetTools SetTools.Binary Via03.Adjustment
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
  {R : Fin 4 → Finset (Fin n)} {U X Z A B : Finset (Fin n)}

def Active (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  ∀ b ∈ B, (¬ DSep G {t} {b} (A ∪ (B.erase b ∪ {y}))) ∨
    (¬ DSep G {t} {b} (B.erase b))

theorem activeCut (hg : Acyclic G) (hr : Binding R t y)
    (ht : t ∉ ancestors G (insert y (R 2 ∪ R 3))) (red : Irreducible G R) :
    Active (under G {t}) t y (R 2) (R 3) := by
  intro b hb
  by_contra! e
  have sub : {b} ∪ (R 2 ∪ ((R 3).erase b ∪ {y})) ⊆ insert y (R 2 ∪ R 3) := by
    intro i hi
    simp only [mem_union,mem_singleton,mem_insert,mem_erase] at hi ⊢
    rcases hi with rfl|hi
    · exact .inr (.inr hb)
    tauto
  have u := uncutTreatment hg (notMem_mono (ancMon (sub.trans (ancSelf G _))) ht) e.1
  have s : {b} ∪ (R 3).erase b ⊆ insert y (R 2 ∪ R 3) := by
    rw [singleton_union,insert_erase hb]
    exact subset_union_right.trans (subset_insert _ _)
  have v := uncutTreatment hg (notMem_mono (ancMon (s.trans (ancSelf G _))) ht) e.2
  apply red
  refine ⟨1,b,hb,?_⟩
  have a : isolateRole R 1 b = ![R 0,R 1,R 2,R 3 \ {b},{b}] := by
    funext i
    rcases (show ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by decide) i with
      rfl|rfl|rfl|rfl|rfl <;> rfl
  simp [D,Crit.HoldsSets,Mut.graphSets,roleUnion,a,hr.outcome,hr.treatment,← erase_eq]
  exact ⟨Or.inl (by simpa [union_comm] using u),Or.inr v⟩

theorem uncutRoutes (hg : Acyclic G)
    (ht : t ∉ ancestors G (insert y (A ∪ B)))
    (e : RouteExists (under G {t}) t y A B) : RouteExists G t y A B := by
  rcases e with e|e|e
  · left
    have sub : {y} ∪ B ∪ A = insert y (A ∪ B) := by rw [union_assoc,union_comm B,singleton_union]
    have na : t ∉ ancestors G ({y} ∪ B ∪ A) := by rwa [sub]
    have lift (i) (hi : i ∈ ancestors G ({y} ∪ B ∪ A)) : G i ⊆ under G {t} i :=
      fun j hj => mem_sdiff.mpr ⟨hj,fun a => na (mem_singleton.mp a ▸ paClosed G _ hi hj)⟩
    have hs := ancCut (Or.inr na)
    apply transferSep e
    rintro i j _ _ ⟨hi,hj,m⟩
    refine ⟨hs hi,hs hj,?_⟩
    rcases m with h|h|⟨k,hk,u,v⟩
    · exact .inl (lift i hi h)
    · exact .inr (.inl (lift j hj h))
    · exact .inr (.inr ⟨k,hs hk,lift k hk u,lift k hk v⟩)
  · exact .inr (.inl (uncutTreatment hg (by
      rw [show B ∪ (A ∪ {y}) = insert y (A ∪ B) by rw [← singleton_union]; ac_rfl]
      exact ht) e))
  exact .inr (.inr (uncutTreatment hg (by rwa [singleton_union]) e))


end Outcome

/-- Necessity is established whenever the outcome has no children, or has one child and no parents. -/
theorem necessary_single_port {n : ℕ} {G : Graph (Fin n)}
    {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (port : Outcome.SinglePort G y) :
    H n G R := by
  apply necessary_of_route hg hr hv
  apply (route_iff hr).mpr
  rcases Outcome.splitGraph hg hr hv port with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

/-- Necessity when T is an ancestor of a variable occurring in A, B, or Y. -/
theorem necessary_ancestor {n : ℕ} {G : Graph (Fin n)}
    {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ht : t ∈ ancestors G (insert y (R 2 ∪ R 3))) : H n G R :=
  necessary_of_route hg hr hv ((route_iff hr).mpr (Outcome.ancestorRoutes hg hr hv ht))

/-- The remaining terminal-treatment case after removals and the ancestor reduction. -/
def TerminalRoutes : Prop :=
  ∀ (n : ℕ) (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) (t y : Fin n),
    Acyclic G → Binding R t y → SetFormula.ValidAll G (F.bindSets R) t y →
    (∀ i, t ∉ G i) → Outcome.Active G t y (R 2) (R 3) →
      RouteExists G t y (R 2) (R 3)

/-- Completing TerminalRoutes would complete the requested theorem. -/
theorem necessary_of_terminal_routes (sink : TerminalRoutes) : Formula.SetNecessary F H := by
  apply necessary_of_irreducible_routes
  intro m K hg R a b hr hv red
  apply (route_iff hr).mpr
  by_cases ht : a ∈ ancestors K (insert b (R 2 ∪ R 3))
  · exact Outcome.ancestorRoutes hg hr hv ht
  have hs : (under K {a}).Sub K := fun _ => sdiff_subset
  exact Outcome.uncutRoutes hg ht (sink m (under K {a}) R a b
    (SetTools.acyclic_subgraph hg hs) hr (fun c => (hv c).anti hs)
    (fun _ => by simp [under]) (Outcome.activeCut hg hr ht red))

-- The remaining terminal-treatment obligation is refined below.

/- Further terminal-case tools, adapted from the accepted SetShape66 proof. -/
namespace Outcome
open SetTools SetTools.Binary Via03.Adjustment
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
  {R : Fin 4 → Finset (Fin n)} {U X Z A B : Finset (Fin n)}

/-- An association with y can be witnessed using only the incoming
arrows, or only a single outgoing arrow, at y. -/
theorem locate (hy : y ∉ Z) (nt : t ∉ insert y Z)
    (ne : ¬ DSep G {t} {y} Z) :
    ¬ DSep (under G {y}) {t} {y} Z ∨
    ∃ k, ¬ DSep (oneEdge (bar G {y}) y k) {t} {y} Z := by
  let U := insert y Z
  have yu : y ∈ U := mem_insert_self _ _
  have ye : y ∈ insert t U := mem_insert_of_mem yu
  have e (J : Graph (Fin n)) := shield_iff (G := J) nt (singleton_union y Z) (disjoint_singleton_left.mpr hy)
  by_contra! h
  have all (k) := (e _).mpr (h.2 k)
  apply ne
  apply (e G).mp
  apply (restore yu nt ((e _).mpr h.1)).2
  let K := bar G {y}
  choose P pt cl using all
  refine ⟨fun i => ∀ k, P k i,pt,?_⟩
  intro l hl i hi ni pi j hj
  have b := cl l l (keepAnc K l ye hl) i (by simpa [oneEdge] using hi) ni
    (pi l) j (by simpa [oneEdge] using hj)
  refine ⟨b.1,fun nj k => ?_⟩
  have lift (v) (hv : v ∈ insert l (K l)) (nv : v ∉ U) :
      v ∈ insert l (oneEdge K y k l) := by
    unfold oneEdge
    split
    · exact hv
    exact (mem_insert.mp hv).elim (fun e => e ▸ mem_insert_self _ _)
      fun a => mem_insert_of_mem (mem_sdiff.mpr ⟨a,fun e => nv (mem_singleton.mp e ▸ yu)⟩)
  exact (cl k l (keepAnc K k ye hl) i (lift i hi ni) ni (pi k) j (lift j hj nj)).2 nj

theorem source (hg : Acyclic G) (hy : y ∉ Z) (dy : y ∉ X) (dx : Disjoint X Z)
    (ne : ¬ DSep G X {y} Z) :
    ∃ J : Graph (Fin n), J.Sub G ∧ SinglePort J y ∧ ¬ DSep J X {y} Z := by
  have h : ∃ t ∈ X, ¬ DSep G {t} {y} Z := by
    by_contra! k
    apply ne
    apply complete hg
    intro i hi j hj M
    have q := markov hg M (k i hi) (nil _)
    rw [cond,cond,div_eq_div_iff (Adj.joint_pos M _ _).ne' (Adj.joint_pos M _ _).ne',
      singleton_union,singleton_union,singleton_union] at q
    obtain rfl := mem_singleton.mp hj
    rw [cross,sub_eq_zero]
    exact q
  obtain ⟨t,ht,e⟩ := h
  have a : t ∉ insert y Z := by
    simp [ne_of_mem_of_not_mem ht dy,disjoint_left.mp dx ht]
  rcases locate hy a e with p|⟨k,p⟩
  · refine ⟨_,fun _ => sdiff_subset,fun i hi => (absurd (mem_singleton_self _) (mem_sdiff.mp hi).2),?_⟩
    intro v
    exact p (sepPart v.symm (singleton_subset_iff.mpr ht)).symm
  let K := bar G {y}
  have s : K.Sub G := by intro i; unfold K bar; split <;> simp
  refine ⟨oneEdge K y k,fun i => (oneSub K y k i).trans (s i),?_,?_⟩
  · have id (i) (hi : y ∈ oneEdge K y k i) : i = k := by
      by_contra m
      simp [oneEdge,m] at hi
    intro i hi
    exact ⟨by simp [oneEdge,K,bar],fun j hj => (id j hj).trans (id i hi).symm⟩
  exact fun v => p (sepPart v.symm (singleton_subset_iff.mpr ht)).symm

structure Remaining (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) (t y : Fin n) : Prop where
  dag : Acyclic G
  bind : Binding R t y
  valid : SetFormula.ValidAll G (F.bindSets R) t y
  terminal : ∀ i, t ∉ G i
  active : Active G t y (R 2) (R 3)
  linksB : ¬ DSep G {y} (R 3) (R 2)
  linksT : ¬ DSep G {t} {y} (R 2 ∪ R 3)
  linksTB : ¬ DSep G {t} (R 3) (R 2 ∪ {y})

theorem Remaining.branches (r : Remaining G R t y) :
    (∃ J : Graph (Fin n), J.Sub G ∧ SinglePort J y ∧
      (¬ DSep J {t} {y} (R 2 ∪ R 3)) ∧ DSep J {y} (R 3) (R 2)) ∧
    (∃ J : Graph (Fin n), J.Sub G ∧ SinglePort J y ∧
      (¬ DSep J {y} (R 3) (R 2)) ∧ DSep J {t} {y} (R 2 ∪ R 3)) := by
  have d := Direct.apart_of_binding r.bind
  rw [r.bind.treatment,r.bind.outcome] at d
  have run {J : Graph (Fin n)} (s : J.Sub G) (h : SinglePort J y) :=
    splitGraph (acyclic_subgraph r.dag s) r.bind (fun c => (r.valid c).anti s) h
  have ya := disjoint_singleton_left.mp d.ya
  have yb := disjoint_singleton_left.mp d.yb
  constructor
  · obtain ⟨J,s,h,e⟩ := source r.dag (show y ∉ R 2 ∪ R 3 by simp [ya,yb])
      (disjoint_singleton_left.mp d.ty.symm) (disjoint_union_right.mpr ⟨d.ta,d.tb⟩) r.linksT
    exact ⟨J,s,h,e,(run s h).resolve_right e⟩
  obtain ⟨J,s,h,e⟩ := source r.dag ya yb d.ab.symm (fun m => r.linksB m.symm)
  have v := fun m => e (DSep.symm m)
  exact ⟨J,s,h,v,(run s h).resolve_left v⟩

theorem necessary_of_remaining
    (h : ∀ {m : ℕ} {K : Graph (Fin m)} {S : Fin 4 → Finset (Fin m)}
      {a b : Fin m}, Remaining K S a b → False) :
    Formula.SetNecessary F H := by
  apply necessary_of_terminal_routes
  intro m K S a b hg hr hv hs ha
  by_contra ne
  exact h ⟨hg,hr,hv,hs,ha,fun e => ne (.inl e),fun e => ne (.inr (.inr e)),
    fun e => ne (.inr (.inl e))⟩

end Outcome
namespace Outcome
open SetTools SetTools.Binary Via03.Adjustment
variable {n : ℕ} {G : Graph (Fin n)} {t y b : Fin n}
  {R : Fin 4 → Finset (Fin n)} {U X Z A B : Finset (Fin n)}

theorem combine (hg : Acyclic G) (by' : b ≠ y) (ty : t ≠ y) (tb : t ≠ b) (yz : y ∉ Z) (bz : b ∉ Z)
    (e : DSep G {t} {b} Z)
    (f : DSep G {y} {b} Z ∨ DSep G {t} {y} (insert b Z)) :
    DSep G {t} {b} (insert y Z) := by
  rcases f with f|f
  · have d : DSep G {b} {t,y} Z := by
      have single {v} (h : DSep G {b} {v} Z) (M : Net G) :
          cross M.joint Z b v = 0 := by
        have q := markov hg M h (nil _)
        rw [cond,cond,div_eq_div_iff (Adj.joint_pos M _ _).ne' (Adj.joint_pos M _ _).ne',
          singleton_union,singleton_union,singleton_union] at q
        rw [cross,sub_eq_zero]
        exact q
      apply complete hg
      intro i hi j hj M
      obtain rfl := mem_singleton.mp hi
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl
      · exact single e.symm M
      · exact single f.symm M
    simpa [ty,Ne.symm ty] using (sepMove d (mem_insert_self _ _)).symm
  have hh : DSep G {t} ({b} ∪ {y}) Z := by
    apply condComplete hg (by simp [ty,tb]) (by simp [bz,yz])
    intro N
    rw [union_comm {b},union_assoc,singleton_union,singleton_union]
    have u := markov hg N f (nil _)
    have v := markov hg N e (nil _)
    rw [singleton_union] at u v
    exact u.trans v
  simpa [by',Ne.symm by'] using sepMove hh (mem_union_left _ (mem_singleton_self b))

theorem Remaining.marked (r : Remaining G R t y) (hb : b ∈ R 3) :
    (¬ DSep (under G {y}) {t} {b} (R 2 ∪ (R 3).erase b)) ∨
    (¬ DSep G {t} {b} ((R 3).erase b)) := by
  have d := Direct.apart_of_binding r.bind
  rw [r.bind.treatment,r.bind.outcome] at d
  have sub : (under G {y}).Sub G := fun _ => sdiff_subset
  have hg := acyclic_subgraph r.dag sub
  have sy := splitGraph hg r.bind (fun c => (r.valid c).anti sub)
    (fun i hi => False.elim ((mem_sdiff.mp hi).2 (mem_singleton_self _)))
  have ny := disjoint_singleton_left.mp d.yb
  have nb := disjoint_left.mp d.ab.symm hb
  have by' := ne_of_mem_of_not_mem hb ny
  have ty : t ≠ y := by simpa using d.ty
  have tb := (ne_of_mem_of_not_mem hb (disjoint_singleton_left.mp d.tb)).symm
  rcases r.active b hb with h|h
  · left
    intro e
    apply h
    apply uncutCond (t := y) (by simp)
    rw [union_comm _ {y},singleton_union,union_insert]
    apply combine hg by' ty tb (by simp [disjoint_singleton_left.mp d.ya,ny]) (by simp [nb]) e
    rcases sy with u|u
    · exact Or.inl (by rw [union_comm]; exact sepMove u hb)
    right
    rwa [← union_insert,insert_erase hb]
  exact .inr h

end Outcome
namespace Outcome
open SetTools SetTools.Binary SetTools.Lines Via03.Adjustment
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {t y : ι} {A B : Finset ι}

def den (P : Law ι) (t y : ι) (A B : Finset ι) (z : Row ι) :=
  ∑ w ∈ off {y} z, cond P {t} ({y} ∪ (A ∪ B)) w * cond P {y} A w

def baseWt (P : Law ι) (y : ι) (A B : Finset ι) (z : Row ι) :=
  cond P A B z * (cond P B ∅ z * cond P {y} A z)

theorem den_pos (M : Net G) (z : Row ι) : 0 < den M.joint t y A B z :=
  sum_pos (fun _ _ => mul_pos (cp M _ _ _) (cp M _ _ _)) ⟨z,by simp [off]⟩

theorem wt_pos (M : Net G) (z : Row ι) : 0 < baseWt M.joint y A B z :=
  mul_pos (cp M _ _ _) (mul_pos (cp M _ _ _) (cp M _ _ _))

theorem den_total (M : Net G) (ty : t ≠ y) (ya : y ∉ A) (yb : y ∉ B) (z : Row ι) :
    (∑ w ∈ off {y} z, cond M.joint {t} ({y} ∪ (A ∪ B)) w *
      cond M.joint {y} (A ∪ B) w) = cond M.joint {t} (A ∪ B) z := by
  simp only [mul_comm (cond M.joint {t} _ _)]
  exact Adj.total_set _ (by simp [Ne.symm ty]) (by simp [ya,yb]) _ (fun _ _ => Adj.joint_pos M _ _)


end
end Outcome
namespace Outcome
open SetTools SetTools.Binary SetTools.Lines Via03.Adjustment
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {t y : ι} {A B : Finset ι}

/-- A rational function in observational margins with no zero
denominator on the positive models. -/
def RatLaw (G : Graph ι) (f : Law ι → ℝ) :=
  ∃ p q : Law ι → ℝ, (∀ M N : Net G, Poly (fun s => p (line M N s))) ∧
    (∀ M N : Net G, Poly (fun s => q (line M N s))) ∧
    ∀ M : Net G, q M.joint ≠ 0 ∧ f M.joint = p M.joint / q M.joint

variable {f g : Law ι → ℝ}

theorem RatLaw.cond (G : Graph ι) (A B : Finset ι) (z : Row ι) :
    RatLaw G (fun P => IdTheory.cond P A B z) :=
  ⟨_,_,fun M N => margPoly M N _ _,fun M N => margPoly M N _ _,
    fun M => ⟨(Adj.joint_pos M _ _).ne',rfl⟩⟩

theorem RatLaw.mul (hf : RatLaw G f) (hg : RatLaw G g) :
    RatLaw G (fun P => f P * g P) := by
  obtain ⟨p,q,hp,hq,r⟩ := hf
  obtain ⟨a,b,ha,hb,s⟩ := hg
  exact ⟨fun P => p P * a P,fun P => q P * b P,fun M N => (hp M N).mul (ha M N), fun M N => (hq M N).mul (hb M N),
    fun M => ⟨mul_ne_zero (r M).1 (s M).1, by dsimp only; rw [(r M).2,(s M).2,div_mul_div_comm]⟩⟩

theorem RatLaw.add (hf : RatLaw G f) (hg : RatLaw G g) :
    RatLaw G (fun P => f P + g P) := by
  obtain ⟨p,q,hp,hq,r⟩ := hf
  obtain ⟨a,b,ha,hb,s⟩ := hg
  exact ⟨fun P => p P * b P + q P * a P,fun P => q P * b P,fun M N => ((hp M N).mul (hb M N)).add ((hq M N).mul (ha M N)),
    fun M N => (hq M N).mul (hb M N),
    fun M => ⟨mul_ne_zero (r M).1 (s M).1, by dsimp only; rw [(r M).2,(s M).2,div_add_div _ _ (r M).1 (s M).1]⟩⟩

theorem RatLaw.diff (hf : RatLaw G f) (hg : RatLaw G g) :
    Generic G (fun M => f M.joint ≠ g M.joint) := by
  obtain ⟨p,q,hp,hq,r⟩ := hf
  obtain ⟨a,b,ha,hb,s⟩ := hg
  apply genLaw _ (fun P => p P * b P - a P * q P)
  · intro M
    rw [(r M).2,(s M).2,ne_eq,div_eq_div_iff (r M).1 (s M).1,ne_eq,sub_eq_zero]
  exact fun M N => ((hp M N).mul (hb M N)).sub ((ha M N).mul (hq M N))

theorem denLaw (G : Graph ι) (t y : ι) (A B : Finset ι) (z : Row ι) :
    RatLaw G (fun P => den P t y A B z) := by
  unfold den
  have e (f : Row ι → ℝ) : ∑ w ∈ off {y} z, f w =
      f (Function.update z y 0) + f (Function.update z y 1) := by
    simpa only [insert_empty,off_empty,sum_singleton,Fin.sum_univ_two] using
      sum_off_insert (notMem_empty y) z f
  simp only [e]
  exact ((RatLaw.cond _ _ _ _).mul (RatLaw.cond _ _ _ _)).add
    ((RatLaw.cond _ _ _ _).mul (RatLaw.cond _ _ _ _))

theorem denDiff (M : Net G) (ty : t ≠ y) (ya : y ∉ A) (yb : y ∉ B)
    (h : cond M.joint {t} ({y} ∪ (A ∪ B)) (nil _) ≠ cond M.joint {t} (A ∪ B) (nil _))
    (k : cond M.joint {y} (A ∪ B) (nil _) ≠ cond M.joint {y} A (nil _)) :
    let d := den M.joint t y A B (nil _)
    cond M.joint {t} (A ∪ B) (nil _) ≠ d ∧
      cond M.joint {t} ({y} ∪ (A ∪ B)) (nil _) ≠ d := by
  let z := nil ι
  let w := Function.update z y 1
  let u := cond M.joint {t} (A ∪ B) z
  let l := cond M.joint {t} ({y} ∪ (A ∪ B))
  let p := cond M.joint {y} (A ∪ B) z
  let q := cond M.joint {y} A z
  let d := den M.joint t y A B z
  have e (f : Row ι → ℝ) : ∑ v ∈ off {y} z, f v = f z + f w := by
    simpa only [insert_empty,off_empty,sum_singleton,Fin.sum_univ_two,
      show Function.update z y 0 = z from Function.update_eq_self _ _] using
      sum_off_insert (notMem_empty y) z f
  have hab : y ∉ A ∪ B := by simp [ya,yb]
  have hu : l z * p + l w * (1-p) = u := by
    have a := den_total M ty ya yb z
    rw [e,complement M hab z rfl] at a
    exact a
  have hd : l z * q + l w * (1-q) = d := by
    unfold d den
    rw [e,complement M ya z rfl]
  have hl : l z ≠ l w := fun eq => h (show l z = u by rw [← hu,← eq]; ring)
  have hq : 0 < 1-q := by unfold q; rw [← complement M ya z rfl]; exact cp M _ _ _
  constructor
  · intro eq
    change u = d at eq
    exact mul_ne_zero (sub_ne_zero.mpr hl) (sub_ne_zero.mpr (show p ≠ q from k))
      (by linarith only [hu,hd,eq])
  intro eq
  change l z = d at eq
  exact mul_ne_zero (sub_ne_zero.mpr hl) hq.ne' (by linarith only [hd,eq])
end
end Outcome
namespace Outcome
open SetTools SetTools.Binary Via03.Adjustment
variable {n : ℕ} {G J K : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
  {A B U : Finset (Fin n)}

/-- On families accessible from t, the ancestral part of J contains
the families needed for propagation in G outside U. -/
def Scope (G J : Graph (Fin n)) (t y : Fin n) (U : Finset (Fin n)) :=
  ∃ P : Fin n → Prop, P t ∧
    ∀ k ∈ ancestors G (insert t U), ∀ i ∈ insert k (G k), i ∉ U → P i →
      (∀ j ∈ insert k (G k), j ∉ U → P j) ∧
      (k ∈ ancestors G U → k ∈ ancestors J U ∧
        ∀ j ∈ insert k (G k), j ≠ y → j ∈ insert k (J k))

theorem scopeIn (yu : y ∈ U) (t : Fin n) (G : Graph (Fin n)) :
    Scope G (under G {y}) t y U := by
  exact ⟨fun _ => True,trivial,fun _ _ _ _ _ _ =>
    ⟨fun _ _ _ => trivial,fun h => ⟨ancCut (.inl yu) h,fun _ a b => by simpa [under,b] using a⟩⟩⟩

theorem scopeOut (yu : y ∈ U) (l : Fin n)
    (h : Shield (under G {y}) U t {y}) : Scope G (oneEdge (bar G {y}) y l) t y U := by
  obtain ⟨P,pt,cl⟩ := h
  have lift (S) (low : U ⊆ S) (high : S ⊆ insert t U) (k)
      (hk : k ∈ ancestors G S) (i) (hi : i ∈ insert k (G k)) (ni : i ∉ U) (pi : P i) :
      k ≠ y ∧ k ∈ ancestors (bar G {y}) S := by
    obtain ⟨s,hs,path⟩ := anc_iff_reaches.mp hk
    induction path using Relation.ReflTransGen.head_induction_on generalizing i with
    | refl =>
      have hy : s ≠ y := by
        intro e
        subst s
        have hiy : i ≠ y := fun a => ni (a ▸ yu)
        have a : i ∈ insert y (under G {y} y) := by simpa [under,hiy] using hi
        exact (cl _ (ancSelf _ _ (mem_insert_of_mem yu)) _ a ni pi _ (mem_insert_self _ _)).1
          (mem_singleton_self _)
      exact ⟨hy,ancSelf _ _ hs⟩
    | @head a b e p ih =>
      have ha : a ∈ ancestors G (insert t U) := anc_iff_reaches.mpr ⟨s,high hs,p.head e⟩
      have hiy : i ≠ y := fun a => ni (a ▸ yu)
      have hia : i ∈ insert a (under G {y} a) := by simpa [under,hiy] using hi
      have u := cl a (ancCut (Or.inl (mem_insert_of_mem yu)) ha) i hia ni pi a (mem_insert_self _ _)
      refine ⟨fun q => u.1 (mem_singleton.mpr q),?_⟩
      by_cases l : a ∈ S
      · exact ancSelf _ _ l
      have na := notMem_mono low l
      obtain ⟨by',hb⟩ := ih (anc_iff_reaches.mpr ⟨s,hs,p⟩) a (mem_insert_of_mem e) na (u.2 na)
      apply paClosed _ _ hb
      simpa [bar,by'] using e
  refine ⟨P,pt,?_⟩
  intro k hk i hi ni pi
  constructor
  · intro j hj nj
    have f (a) (u : a ∈ insert k (G k)) (na : a ∉ U) : a ∈ insert k (under G {y} k) := by
      have ny := ne_of_mem_of_not_mem yu na
      simpa [under,Ne.symm ny] using u
    exact (cl k (ancCut (.inl (mem_insert_of_mem yu)) hk) i (f i hi ni) ni pi j (f j hj nj)).2 nj
  intro kg
  obtain ⟨ky,m⟩ := lift U Subset.rfl (subset_insert _ _) k kg i hi ni pi
  refine ⟨keepAnc _ l yu m,?_⟩
  intro j hj jy
  unfold oneEdge; split <;> simpa [bar,ky,jy] using hj

theorem ancUp (s : J.Sub G) : ancestors J U ⊆ ancestors G U := by
  intro i hi
  obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hi
  exact anc_iff_reaches.mpr ⟨_,hj,reaches_sub s p⟩

theorem closedAnc (G : Graph (Fin n)) (U : Finset (Fin n)) {k : Fin n}
    (hk : k ∈ ancestors G U) : insert k (G k) ⊆ ancestors G U :=
  insert_subset hk (paClosed G _ hk)

theorem terminalOut (sink : ∀ i, t ∉ G i) (nt : t ∉ U) : t ∉ ancestors G U := by
  intro h
  obtain ⟨i,hi,p⟩ := anc_iff_reaches.mp h
  cases Relation.ReflTransGen.cases_head p with
  | inl e => exact nt (e.symm ▸ hi)
  | inr h =>
    obtain ⟨j,e,_⟩ := h
    exact sink j e

/-- Outside the ancestors of U only retain inputs from the chosen
side of the separating partition, and retain all exterior inputs. -/
noncomputable def trim (G : Graph (Fin n)) (U : Finset (Fin n)) (P : Fin n → Prop) : Graph (Fin n) :=
  by
    classical
    exact fun k => if k ∈ ancestors G U then G k else
      (G k).filter fun j => j ∈ ancestors G U → P j

theorem trimIn {P : Fin n → Prop} (k : Fin n) (hk : k ∈ ancestors G U) :
    trim G U P k = G k := by simp [trim,hk]

theorem trimOut {P : Fin n → Prop} {k j : Fin n} (hk : k ∉ ancestors G U) :
    j ∈ trim G U P k ↔ j ∈ G k ∧ (j ∈ ancestors G U → P j) := by simp [trim,hk]

theorem trimSub (G : Graph (Fin n)) (U : Finset (Fin n)) (P : Fin n → Prop) :
    (trim G U P).Sub G := by
  intro i
  classical
  unfold trim; split
  · exact Subset.rfl
  exact filter_subset _ _

theorem trimAnc {P : Fin n → Prop} :
    ancestors G U ⊆ ancestors (trim G U P) (insert t U) := by
  intro k hk
  obtain ⟨a,ha,p⟩ := anc_iff_reaches.mp hk
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact ancSelf _ _ (mem_insert_of_mem ha)
  | @head i j e p ih =>
    have u : j ∈ ancestors G U := anc_iff_reaches.mpr ⟨a,ha,p⟩
    exact paClosed _ _ (ih u) (by rw [trimIn j u]; exact e)

theorem outside {P Q : Fin n → Prop} (qt : Q t)
    (cl : ∀ k ∈ ancestors (trim G U P) (insert t U), ∀ i ∈ insert k (trim G U P k),
      i ∉ U → Q i → ∀ j ∈ insert k (trim G U P k), j ∉ ({y} : Finset (Fin n)) ∧ (j ∉ U → Q j))
    {k : Fin n} (hk : k ∈ ancestors G (insert t U)) (nk : k ∉ ancestors G U) :
    k ∈ ancestors (trim G U P) (insert t U) ∧ Q k := by
  obtain ⟨a,ha,p⟩ := anc_iff_reaches.mp hk
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have e := (mem_insert.mp ha).resolve_right (fun h => nk (ancSelf G _ h))
    exact ⟨ancSelf _ _ ha,e.symm ▸ qt⟩
  | @head i j e p ih =>
    have nj : j ∉ ancestors G U := fun hj => nk (paClosed _ _ hj e)
    obtain ⟨aj,qj⟩ := ih (anc_iff_reaches.mpr ⟨a,ha,p⟩) nj
    have ij : i ∈ trim G U P j := (trimOut nj).mpr ⟨e,fun h => (nk h).elim⟩
    exact ⟨paClosed _ _ aj ij,(cl j aj j (mem_insert_self _ _) (notMem_mono (ancSelf _ _) nj)
      qj i (mem_insert_of_mem ij)).2 (notMem_mono (ancSelf _ _) nk)⟩

theorem trimChoice (s : J.Sub G) (nt : t ∉ ancestors G U)
    (u : U = insert y (A ∪ B)) (ya : y ∉ A) (ab : Disjoint A B)
    (sc : Scope G J t y U) (w : DSep J {y} B A)
    (bad : ¬ Shield J U t {y}) :
    ∃ K : Graph (Fin n), K.Sub G ∧ (∀ k ∈ ancestors G U, K k = G k) ∧
      Shield K U t B ∧ ¬ Shield K U t {y} := by
  have yu : y ∈ U := by rw [u]; simp
  have au : A ⊆ U := by rw [u]; exact subset_union_left.trans (subset_insert _ _)
  have bu : B ⊆ U := by rw [u]; exact subset_union_right.trans (subset_insert _ _)
  have ub : B ⊆ ancestors G U := bu.trans (ancSelf G U)
  obtain ⟨R,rt,r⟩ := sc
  have f := ofSep w
  rw [union_assoc,union_comm B A,singleton_union,← u] at f
  obtain ⟨P,a,b,p⟩ := f
  have py := a y (mem_singleton_self _) ya
  let K := trim G U P
  have sub : K.Sub G := trimSub _ _ _
  have lift (k) (hk : k ∈ ancestors G U) (i) (hi : i ∈ insert k (G k))
      (ni : i ∉ U) (ri : R i) :
      ∀ j ∈ insert k (G k), j ∉ A → j ≠ y → (P i ↔ P j) := by
    have kk := ancMon ((subset_insert t U).trans (ancSelf G _)) hk
    obtain ⟨m,e⟩ := (r k kk i hi ni ri).2 hk
    exact fun j hj nj jy => p k m i (e i hi (ne_of_mem_of_not_mem yu ni).symm)
      j (e j hj jy) (notMem_mono au ni) nj
  refine ⟨K,sub,trimIn,?_,?_⟩
  · refine ⟨fun i => R i ∧ (i ∈ ancestors G U → P i),⟨rt,fun h => (nt h).elim⟩,?_⟩
    rintro k hk i hi ni ⟨ri,pi⟩ j hj
    have su : insert k (K k) ⊆ insert k (G k) := insert_subset_insert k (sub k)
    have q := (r k (ancUp sub hk) i (su hi) ni ri).1 j (su hj)
    have pj (h : j ∈ ancestors G U) (nj : j ∉ A) (jy : j ≠ y) : P j := by
      by_cases m : k ∈ ancestors G U
      · exact (lift _ m _ (su hi) ni ri _ (su hj) nj jy).mp (pi (closedAnc G U m (su hi)))
      have e := (mem_insert.mp hj).resolve_left (fun a => m (a ▸ h))
      exact ((trimOut m).mp e).2 h
    refine ⟨fun jb => ?_,fun nj => ⟨q nj,fun h => pj h (notMem_mono au nj)
      (ne_of_mem_of_not_mem yu nj).symm⟩⟩
    have ja := disjoint_left.mp ab.symm jb
    exact b _ jb ja (by
      by_cases jy : j = y
      · exact jy.symm ▸ py
      exact pj (ub jb) ja jy)
  rintro ⟨Q,qt,cl⟩
  apply bad
  refine ⟨fun i => R i ∧ (i ∈ ancestors G U → P i → Q i),⟨rt,fun h => (nt h).elim⟩,?_⟩
  rintro k hk i hi ni ⟨ri,qi⟩ j hj
  have su : insert k (J k) ⊆ insert k (G k) := insert_subset_insert k (s k)
  have gk := ancUp s hk
  have rj := (r k gk i (su hi) ni ri).1 j (su hj)
  have reach (hj' : j ∈ ancestors G U) (nj : j ∉ A) (pj : P j) :
      j ∉ ({y} : Finset (Fin n)) ∧ (j ∉ U → Q j) := by
    by_cases m : k ∈ ancestors G U
    · have kj := (r k gk i (su hi) ni ri).2 m
      have pi := (p k kj.1 i hi j hj (notMem_mono au ni) nj).mpr pj
      have eq : K k = G k := trimIn k m
      exact cl k (trimAnc m) i (by rw [eq]; exact su hi) ni (qi (closedAnc G U m (su hi)) pi)
        j (by rw [eq]; exact su hj)
    have a := outside qt cl gk m
    have jk : j ∈ G k := (mem_insert.mp (su hj)).resolve_left (fun h => m (h ▸ hj'))
    exact cl k a.1 k (mem_insert_self _ _) (notMem_mono (ancSelf _ _) m) a.2 j
      (mem_insert_of_mem ((trimOut m).mpr ⟨jk,fun _ => pj⟩))
  refine ⟨fun he => ?_,fun nj => ⟨rj nj,fun h pj => (reach h (notMem_mono au nj) pj).2 nj⟩⟩
  obtain rfl := mem_singleton.mp he
  exact (reach (ancSelf _ _ yu) ya py).1 (mem_singleton_self _)


end Outcome

namespace Outcome
open SetTools SetTools.Binary SetTools.Lines Via03.Adjustment
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {t y : ι} {A B : Finset ι}

/-- Shape64's summand after mixing a terminal treatment with noise. -/
theorem sinkCell64 (M : Net G) (hg : Acyclic G) (h : SinglePort G t)
    (ty : t ≠ y) (ta : t ∉ A) (tb : t ∉ B) (ya : y ∉ A)
    (z : Row ι) (hz : z t = 0) {x : ℝ} (hx : 0 < x) :
    let P := M.joint
    let N := smear M h hx (show (1:ℝ) < 2 by norm_num)
    cond N.joint A B z * (cond N.joint B {t} z * ratio N {t} {y} A B z) =
      baseWt P y A B z * (x + cond P {t} B z) *
        (x + cond P {t} ({y} ∪ (A ∪ B)) z) /
        ((x + cond P {t} ∅ z) * (x + den P t y A B z)) := by
  intro P N
  have hb : (1:ℝ) < 2 := by norm_num
  have ch := obsChannel M hg h hx hb
  have keep {L K : Finset ι} (hl : t ∉ L) (hk : t ∉ K) (i : Row ι) :
      cond N.joint L K i = cond M.joint L K i := by
    rw [cond,channelKeep ch hx hb (by simp [hl,hk]),channelKeep ch hx hb hk,cond]
  have sh {L : Finset ι} (hl : t ∉ L) {w : Row ι} (hw : w t = 0) :
      cond N.joint {t} L w = (x + cond P {t} L w)/(x+2) := by
    rw [shifted M hg h hx hb hl,hw]; rfl
  have tty : t ∉ ({y} : Finset ι) := by simp [ty]
  have ts : t ∉ {y} ∪ (A ∪ B) := by simp [ta,tb,ty]
  have nn : x+2 ≠ 0 := by linarith
  have a : cond N.joint B {t} z = cond P B ∅ z *
      ((x + cond P {t} B z) / (x + cond P {t} ∅ z)) := by
    have k := swap_cond N {t} B ∅ z
    rw [union_empty,union_empty,sh tb hz,sh (notMem_empty _) hz,keep tb (notMem_empty _)] at k
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_left_inj₀ nn] at k
    rw [← mul_div_assoc]
    exact (eq_div_iff (add_pos hx (cp M _ _ _)).ne').mpr (by
      rw [mul_comm,← k,mul_comm])
  have e : den N.joint t y A B z = (x + den P t y A B z)/(x+2) := by
    unfold den
    have u (w) (hw : w ∈ off {y} z) : w t = 0 := ((mem_filter.mp hw).2 _ tty).trans hz
    have k := Adj.normalized M (disjoint_singleton_left.mpr ya) z
    rw [sum_congr rfl fun w hw => congrArg₂ (· * ·) (sh ts (u w hw)) (keep tty ta w)]
    simp only [div_mul_eq_mul_div,← sum_div,add_mul,sum_add_distrib,← mul_sum]
    unfold P
    rw [k,mul_one]
  rw [a,keep ta tb]
  change _ * (_ * ((cond N.joint {t} _ z * cond N.joint {y} A z) / den N.joint t y A B z)) = _
  rw [e,keep tty ta,sh ts hz,div_mul_eq_mul_div,div_div_div_cancel_right₀ nn]
  unfold baseWt P
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end

section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
  {R : Fin 4 → Finset (Fin n)}

/-- Multiplying by the marginal treatment probability leaves a sum
with one affine denominator per assignment to A and B. -/
theorem Remaining.pencil64 (r : Remaining G R t y) (M : Net G) (x : ℝ) (hx : 0 < x) :
    let P := M.joint
    let A := R 2
    let B := R 3
    let z := nil (Fin n)
    (∑ i ∈ off (A ∪ B) z, baseWt P y A B i *
      (x + cond P {t} B i) * (x + cond P {t} ({y} ∪ (A ∪ B)) i) /
      (x + den P t y A B i)) =
        (x + cond P {t} ∅ z) * M.effect t y z := by
  intro P A B z
  have d := Direct.apart_of_binding r.bind
  rw [r.bind.treatment,r.bind.outcome] at d
  have ty : t ≠ y := by simpa using d.ty
  have ta := disjoint_singleton_left.mp d.ta
  have tb := disjoint_singleton_left.mp d.tb
  have ya := disjoint_singleton_left.mp d.ya
  have h : SinglePort G t := fun i hi => (r.terminal i hi).elim
  let N := smear M h hx (show (1:ℝ) < 2 by norm_num)
  have same : N.effect t y z = M.effect t y z := by
    have doEq : N.doJoint {t} z = M.doJoint {t} z := by
      funext w
      unfold Model.doJoint
      split
      · refine prod_congr rfl fun i hi => ?_
        have ne := (mem_sdiff.mp hi).2
        rw [mem_singleton] at ne
        simp [N,smear,factor,ne,r.terminal i]
      · rfl
    rw [Model.effect,doEq]; rfl
  have eq := r.valid (fun _ => 2) N z
  rw [eval_estimate,r.bind.treatment,r.bind.outcome,same,estimate] at eq
  have nt : t ∉ A ∪ B := by simp [A,B,ta,tb]
  have cell (i) (hi : i ∈ off (A ∪ B) z) := sinkCell64 M r.dag h ty ta tb ya i
    (Adj.agree_off hi (disjoint_singleton_right.mpr nt) t (mem_singleton_self _)) hx
  have ct (i) (hi : i ∈ off (A ∪ B) z) : cond P {t} ∅ i = cond P {t} ∅ z :=
    Direct.cond_off _ hi (disjoint_singleton_right.mpr nt) (disjoint_empty_right _)
  have ne := (add_pos hx (cp M {t} ∅ z)).ne'
  rw [mul_comm (x + cond P {t} ∅ z)]
  apply (div_eq_iff ne).mp
  rw [sum_div]
  refine Eq.trans (sum_congr rfl fun i hi => ?_) eq
  rw [div_div,← ct i hi,mul_comm (x + den P t y A B i)]
  exact (cell i hi).symm

/-- The residue at any denominator value has to vanish, including
when several assignments have exactly the same denominator. -/
theorem Remaining.residue64 (r : Remaining G R t y) (M : Net G) :
    let z := nil (Fin n)
    let P := M.joint
    let A := R 2
    let B := R 3
    let S := off (A ∪ B) z
    let d := den P t y A B z
    (∑ i ∈ S.filter (fun i => den P t y A B i = d),
      baseWt P y A B i * (cond P {t} B i - d) *
        (cond P {t} ({y} ∪ (A ∪ B)) i - d)) = 0 := by
  classical
  intro z P A B S d
  let f (s : ℝ) := 1+s
  let D := fun i s => f s + den P t y A B i
  let N := fun i s => baseWt P y A B i * (f s + cond P {t} B i) *
    (f s + cond P {t} ({y} ∪ (A ∪ B)) i)
  let C := fun s => (f s + cond P {t} ∅ z) * M.effect t y z
  let a := -d-1
  have pf : Poly f := (const 1).add polyId
  have pd (i) : Poly (D i) := pf.add (const _)
  have pn (i) : Poly (N i) := ((const _).mul (pf.add (const _))).mul (pf.add (const _))
  have pc : Poly C := (pf.add (const _)).mul (const _)
  have hz : z ∈ S := by simp [S,off]
  have fa : f a = -d := by unfold f a; ring
  have de (i) : D i a = 0 ↔ den P t y A B i = d := by
    unfold D; rw [fa]; constructor <;> intro e <;> linarith
  let N' := fun i s => if i = z then N i s - C s * D i s else N i s
  have pn' (i) : Poly (N' i) := by
    by_cases h : i = z
    · simpa only [N',ite_eq_left h] using (pn i).sub (pc.mul (pd i))
    simpa only [N',ite_eq_right h] using pn i
  have pos (s : ℝ) (hs : 0 ≤ s) (i) : D i s ≠ 0 :=
    (add_pos (show 0 < f s by unfold f; linarith) (den_pos M i)).ne'
  have eq (s : ℝ) (hs : 0 ≤ s) (_ : s ≤ 1) : ∑ i ∈ S, N' i s / D i s = 0 := by
    have q (i) : N' i s / D i s = N i s / D i s - (if i = z then C s else 0) := by
      unfold N'
      split
      · rw [sub_div,mul_div_cancel_right₀ _ (pos s hs i)]
      rw [sub_zero]
    rw [sum_congr rfl (fun i _ => q i),sum_sub_distrib,sum_ite_eq',ite_eq_left hz,sub_eq_zero]
    exact r.pencil64 M (f s) (by unfold f; linarith)
  have e := grouped S D N' z hz 0 a pd pn' eq
    (fun s hs _ i _ => pos s hs i) ((de z).mpr rfl) (fun i _ hi => by
      funext s; unfold D; rw [(de i).mp hi])
  have es : S.filter (fun i => den P t y A B i = d) = S.filter (fun i => D i a = 0) :=
    filter_congr fun i _ => (de i).symm
  rw [es]
  apply Eq.trans ?_ e
  refine sum_congr rfl fun i hi => ?_
  have hn : N' i a = N i a := by
    unfold N'; rw [(mem_filter.mp hi).2,mul_zero,sub_zero,ite_self]
  rw [hn]
  unfold N
  rw [fa]
  ring

end
end Outcome

namespace Outcome
open SetTools SetTools.Binary Via03.Adjustment
variable {n : ℕ} {G : Graph (Fin n)}
theorem keepSep {H : Graph (Fin n)} {X Y Z L : Finset (Fin n)}
    (h : DSep H X Y Z) (hu : X ∪ Y ∪ Z ⊆ L) (hl : ∀ i ∈ L, G i ⊆ L)
    (he : ∀ i ∈ L, H i = G i) : DSep G X Y Z := by
  have hp {i j} (p : Reaches G i j) : j ∈ L → i ∈ L ∧ Reaches H i j := by
    induction p with
    | refl => exact fun e => ⟨e,.refl⟩
    | @tail a b _ e ih =>
      intro hb
      obtain ⟨hi,q⟩ := ih (hl b hb e)
      exact ⟨hi,q.tail (by rw [he _ hb]; exact e)⟩
  have hs (i) (hi : i ∈ ancestors G (X ∪ Y ∪ Z)) :
      i ∈ L ∧ i ∈ ancestors H (X ∪ Y ∪ Z) := by
    obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hi
    exact ⟨(hp p (hu hj)).1,anc_iff_reaches.mpr ⟨j,hj,(hp p (hu hj)).2⟩⟩
  apply transferSep h
  rintro i j _ _ ⟨u,v,w⟩
  refine ⟨(hs i u).2,(hs j v).2,?_⟩
  rw [he i (hs i u).1,he j (hs j v).1]
  rcases w with w|w|⟨c,a,b,d⟩
  · exact .inl w
  · exact .inr (.inl w)
  · exact .inr (.inr ⟨c,(hs c a).2,by rw [he _ (hs c a).1]; exact b,
      by rw [he _ (hs c a).1]; exact d⟩)

end Outcome

namespace Outcome
open SetTools SetTools.Binary Via03.Adjustment
variable {n : ℕ} {G K : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
  {A B I : Finset (Fin n)}
theorem denEq (hg : Acyclic G) (M : Net G) (ty : t ≠ y) (ya : y ∉ A) (yb : y ∉ B)
    (p : DSep G {y} B A ∨ DSep G {t} {y} (A ∪ B)) (i : Row (Fin n)) :
    den M.joint t y A B i = cond M.joint {t} (A ∪ B) i := by
  unfold den
  rcases p with h|h
  · have a (w) : cond M.joint {y} A w = cond M.joint {y} (A ∪ B) w := by
      rw [union_comm,markov hg M h]
    simp only [a]
    exact den_total M ty ya yb i
  simp only [markov hg M h]
  have e (v) (hv : v ∈ off {y} i) :=
    Direct.cond_off M.joint hv (show Disjoint {y} {t} by simp [Ne.symm ty])
      (show Disjoint {y} (A ∪ B) by simp [ya,yb])
  rw [sum_congr rfl (fun v hv => congrArg (· * _) (e v hv)),← mul_sum,
    Adj.normalized M (disjoint_singleton_left.mpr ya),mul_one]

theorem Remaining.detect (r : Remaining G R t y) (w : Row (Fin n))
    (h : ∀ M : Net G, den M.joint t y (R 2) (R 3) w = den M.joint t y (R 2) (R 3) (nil _))
    (v : ∀ M : Net G, cond M.joint {t} (R 3) w = cond M.joint {t} (R 3) (nil _)) :
    ∀ i ∈ R 3, w i = 0 := by
  have d := Direct.apart_of_binding r.bind
  rw [r.bind.treatment,r.bind.outcome] at d
  have ty : t ≠ y := by simpa using d.ty
  have tb := disjoint_singleton_left.mp d.tb
  have ta := disjoint_singleton_left.mp d.ta
  have ya := disjoint_singleton_left.mp d.ya
  have yb := disjoint_singleton_left.mp d.yb
  intro i hi
  by_contra he
  rcases r.marked hi with p|p
  · apply p
    have s : (under G {y}).Sub G := fun _ => sdiff_subset
    have ac := acyclic_subgraph r.dag s
    have m := splitGraph ac r.bind (fun c => (r.valid c).anti s)
      (fun i hi => False.elim ((mem_sdiff.mp hi).2 (mem_singleton_self _)))
    rw [show R 2 ∪ (R 3).erase i = (R 2 ∪ R 3).erase i by
      ext j
      have k := disjoint_left.mp d.ab.symm hi
      by_cases e : j = i
      · simp [e,k]
      simp [e]]
    apply distinguish ac (by simp [ta,tb]) (mem_union_right _ hi) he
    intro M
    rw [← denEq ac M ty ya yb m,← denEq ac M ty ya yb m]
    exact (h (M.lift s)).symm
  exact p (distinguish r.dag tb hi he fun M => (v M).symm)

end Outcome

namespace Outcome
open SetTools SetTools.Binary SetTools.Lines Via03.Adjustment
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {R : Fin 4 → Finset (Fin n)}

/-- An obstruction requires an identity between denominators on all
binary models, or an identity between a denominator and P(t | b). -/
theorem Remaining.collision64 (r : Remaining G R t y) :
    let z := nil (Fin n)
    let A := R 2
    let B := R 3
    let S := off (A ∪ B) z
    (∀ M : Net G, cond M.joint {t} B z = den M.joint t y A B z) ∨
    (∃ w ∈ S.erase z, ∀ M : Net G,
      den M.joint t y A B w = den M.joint t y A B z) := by
  classical
  intro z A B S
  have d := Direct.apart_of_binding r.bind
  rw [r.bind.treatment,r.bind.outcome] at d
  have ty : t ≠ y := by simpa using d.ty
  have ya := disjoint_singleton_left.mp d.ya
  have yb := disjoint_singleton_left.mp d.yb
  let U := A ∪ B
  have e1 : ∃ M : Net G, cond M.joint {t} ({y} ∪ U) z ≠ cond M.joint {t} U z := by
    by_contra! h
    exact r.linksT (condComplete r.dag (disjoint_singleton_left.mp d.ty)
      (disjoint_union_right.mpr ⟨d.ya,d.yb⟩) h)
  have e2 : ∃ M : Net G, cond M.joint {y} U z ≠ cond M.joint {y} A z := by
    by_contra! h
    apply r.linksB
    apply condComplete r.dag yb d.ab.symm
    rw [union_comm]
    exact h
  by_contra! ne
  let D := fun w (M : Net G) => den M.joint t y A B w
  have l := genericCond G t ({y} ∪ U) U
  have a := genericCond G y U A
  have p := (RatLaw.cond G {t} B z).diff (denLaw G t y A B z)
  have q := genMany (S.erase z) (fun w M => D w M ≠ D z M)
    (fun w _ => (denLaw G t y A B w).diff (denLaw G t y A B z)) ne.2
  obtain ⟨M,⟨m1,m2⟩,v,e⟩ := meet (genAnd l a) (genAnd p q.1)
    (meet l a e1 e2) (meet p q.1 ne.1 q.2)
  have f := denDiff M ty ya yb m1 m2
  have hz : z ∈ S := by simp [S,off]
  have c := r.residue64 M
  have same : S.filter (fun i => D i M = D z M) = {z} := by
    ext i
    rw [mem_filter,mem_singleton]
    exact ⟨fun h => by_contra fun x => e i (mem_erase.mpr ⟨x,h.1⟩) h.2,
      by rintro rfl; exact ⟨hz,rfl⟩⟩
  unfold D at same
  dsimp only at c
  rw [same,sum_singleton] at c
  exact mul_ne_zero (mul_ne_zero (wt_pos M _).ne' (sub_ne_zero.mpr v))
    (sub_ne_zero.mpr f.2) c

/-- The final algebraic obstruction can be localized to a subgraph
where the first simplification holds while the other two do not. -/
def Exclusion64 : Prop :=
  ∀ {n : ℕ} {G K : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n},
    Remaining G R t y → K.Sub G →
    DSep K {t} (R 3) (R 2 ∪ {y}) →
    (¬ DSep K {y} (R 3) (R 2)) →
    (¬ DSep K {t} {y} (R 2 ∪ R 3)) → False

theorem Remaining.impossible_of_exclusion (r : Remaining G R t y)
    (exclusion : Exclusion64) : False := by
  let U := insert y (R 2 ∪ R 3)
  have d := Direct.apart_of_binding r.bind
  rw [r.bind.treatment,r.bind.outcome] at d
  have ya := disjoint_singleton_left.mp d.ya
  have ny := disjoint_union_right.mpr ⟨d.ya,d.yb⟩
  have nt : t ∉ U := by
    simpa [U,disjoint_singleton_left] using
      (disjoint_union_right.mpr ⟨d.ty,disjoint_union_right.mpr ⟨d.ta,d.tb⟩⟩)
  have yu : y ∈ U := mem_insert_self _ _
  have e (L : Graph (Fin n)) := shield_iff (G := L) nt (singleton_union y _) ny
  have run (J : Graph (Fin n)) (s : J.Sub G) (h : SinglePort J y) (sc : Scope G J t y U)
      (a : ¬ DSep J {t} {y} (R 2 ∪ R 3)) : False := by
    have w := (splitGraph (acyclic_subgraph r.dag s) r.bind (fun c => (r.valid c).anti s) h).resolve_right a
    obtain ⟨K,k,eq,q,p⟩ := trimChoice s (terminalOut r.terminal nt) rfl ya d.ab sc w
      (fun m => a ((e J).mp m))
    have u : R 3 ∪ (R 2 ∪ {y}) = U := by
      rw [union_comm (R 2),← union_assoc,union_comm _ {y},union_assoc,union_comm (R 3),singleton_union]
    apply exclusion r k ((shield_iff nt u (disjoint_union_right.mpr ⟨d.ab.symm,d.yb.symm⟩)).mp q)
      _ (fun m => p ((e K).mpr m))
    intro m
    apply r.linksB
    exact keepSep m (by rw [union_assoc,union_comm (R 3),singleton_union]; exact ancSelf G U)
      (fun i hi => paClosed G U hi) eq
  by_cases v : DSep (under G {y}) {t} {y} (R 2 ∪ R 3)
  · obtain ⟨l,b⟩ := (locate (disjoint_singleton_left.mp ny) nt r.linksT).resolve_left (fun h => h v)
    let J := bar G {y}
    have s : J.Sub G := by intro i; unfold J bar; split <;> simp
    apply run (oneEdge J y l) (fun i => (oneSub J y l i).trans (s i)) _
      (scopeOut yu l ((e _).mpr v)) b
    have id (i) (hi : y ∈ oneEdge J y l i) : i = l := by
      by_contra m
      simp [oneEdge,m] at hi
    intro i hi
    exact ⟨by simp [oneEdge,J,bar],fun j hj => (id j hj).trans (id i hi).symm⟩
  exact run (under G {y}) (fun _ => sdiff_subset)
    (fun _ hi => False.elim ((mem_sdiff.mp hi).2 (mem_singleton_self y))) (scopeIn yu _ _) v

end Outcome

/-- Proving the localized terminal obstruction completes necessity. -/
theorem necessary_of_exclusion (h : Outcome.Exclusion64) : Formula.SetNecessary F H := by
  apply Outcome.necessary_of_remaining
  intro n G R t y r
  exact r.impossible_of_exclusion h

namespace Outcome
open SetTools SetTools.Binary SetTools.Lines Via03.Adjustment
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {f g : Law ι → ℝ}

theorem RatLaw.const (c : ℝ) : RatLaw G (fun _ => c) :=
  ⟨fun _ => c,fun _ => 1,fun _ _ => SetTools.Lines.const _,
    fun _ _ => SetTools.Lines.const _,fun _ => by simp⟩

theorem RatLaw.sub (hf : RatLaw G f) (hg : RatLaw G g) :
    RatLaw G (fun P => f P - g P) := by
  obtain ⟨p,q,hp,hq,r⟩ := hf
  obtain ⟨a,b,ha,hb,s⟩ := hg
  exact ⟨fun P => p P * b P - q P * a P,fun P => q P * b P,
    fun M N => ((hp M N).mul (hb M N)).sub ((hq M N).mul (ha M N)),
    fun M N => (hq M N).mul (hb M N),
    fun M => ⟨mul_ne_zero (r M).1 (s M).1, by
      dsimp only; rw [(r M).2,(s M).2,div_sub_div _ _ (r M).1 (s M).1]⟩⟩

theorem sumRat {κ : Type} (S : Finset κ) (f : κ → Law ι → ℝ)
    (h : ∀ i, RatLaw G (f i)) : RatLaw G (fun P => ∑ i ∈ S, f i P) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using (RatLaw.const (G := G) 0)
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

end

variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {R : Fin 4 → Finset (Fin n)}

/-- The residue can be taken over the class of assignments whose
denominators agree identically, rather than merely on a chosen model. -/
theorem Remaining.fixedResidue64 (r : Remaining G R t y) :
    let z := nil (Fin n)
    let A := R 2
    let B := R 3
    let S := off (A ∪ B) z
    ∃ T ⊆ S, z ∈ T ∧
      (∀ i ∈ T, ∀ M : Net G, den M.joint t y A B i = den M.joint t y A B z) ∧
      (∀ i ∈ S \ T, ∃ M : Net G, den M.joint t y A B i ≠ den M.joint t y A B z) ∧
      ∀ M : Net G, ∑ i ∈ T, baseWt M.joint y A B i *
        (cond M.joint {t} B i - den M.joint t y A B z) *
        (cond M.joint {t} ({y} ∪ (A ∪ B)) i - den M.joint t y A B z) = 0 := by
  classical
  intro z A B S
  let d := fun i (P : Law (Fin n)) => den P t y A B i
  let T := S.filter fun i => ∀ M : Net G, d i M.joint = d z M.joint
  have sub : T ⊆ S := filter_subset _ _
  have hz : z ∈ T := by simp [T,S,off]
  have hd (i) (hi : i ∈ T) := (mem_filter.mp hi).2
  refine ⟨T,sub,hz,hd,?_,?_⟩
  · intro i hi
    have h := (mem_sdiff.mp hi).2
    exact not_forall.mp (fun u => h (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,u⟩))
  have det := genMany (S \ T) (fun i (M : Net G) => d i M.joint ≠ d z M.joint)
    (fun i _ => (denLaw G t y A B i).diff (denLaw G t y A B z)) (by
      intro i hi
      have h := (mem_sdiff.mp hi).2
      exact not_forall.mp (fun u => h (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,u⟩)))
  let f := fun i (P : Law (Fin n)) => baseWt P y A B i *
    (cond P {t} B i - d z P) * (cond P {t} ({y} ∪ (A ∪ B)) i - d z P)
  have law (i) : RatLaw G (f i) :=
    (((RatLaw.cond G A B i).mul ((RatLaw.cond G B ∅ i).mul (RatLaw.cond G {y} A i))).mul
      ((RatLaw.cond G {t} B i).sub (denLaw G t y A B z))).mul
        ((RatLaw.cond G {t} ({y} ∪ (A ∪ B)) i).sub (denLaw G t y A B z))
  have gen := (sumRat T f law).diff (RatLaw.const (G := G) 0)
  intro M
  by_contra ne
  obtain ⟨N,p,q⟩ := meet gen det.1 ⟨M,ne⟩ det.2
  have mask : S.filter (fun i => d i N.joint = d z N.joint) = T := by
    ext i
    constructor
    · intro hi
      by_contra hn
      exact q i (mem_sdiff.mpr ⟨(mem_filter.mp hi).1,hn⟩) (mem_filter.mp hi).2
    intro hi
    exact mem_filter.mpr ⟨sub hi,hd i hi N⟩
  apply p
  have e := r.residue64 N
  change ∑ i ∈ S.filter (fun i => d i N.joint = d z N.joint), f i N.joint = 0 at e
  rwa [mask] at e

end Outcome


namespace Outcome
namespace Coupled64
open SetTools SetTools.Binary Via03.Adjustment Via03.Adjustment.Signed Via03.Adjustment.Relay
noncomputable section

theorem anySpace {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    (r : Remaining G R t y) {V : Type} [Fintype V] [DecidableEq V] (M : LawOn G V)
    (x : Fin n → V) : estimate M {t} {y} (R 2) (R 3) x = M.effect t y x := by
  let e : ∀ i : Fin n, V ≃ Fin (Fintype.card V) := fun _ => Fintype.equivFin V
  let N := Via03.Relay.convertModel M e
  let E := Via03.Relay.changeSpace e
  have eq (z w : Fin n → V) (i) : E z i = E w i ↔ z i = w i := (e i).injective.eq_iff
  have ct (z : Fin n → V) (i) : N.cpt i (E z) (E z i) = M.cpt i z (z i) := by
    change M.cpt i (E.symm (E z)) ((e i).symm (e i (z i))) = _
    simp
  have mg (P : (Fin n → V) → ℝ) (Q : (Fin n → Fin (Fintype.card V)) → ℝ) (h : ∀ z, Q (E z) = P z)
      (S : Finset (Fin n)) (w) : marg P S w = marg Q S (E w) := by
    rw [marg,marg,sum_filter,sum_filter,← E.sum_comp]
    exact sum_congr rfl fun z _ => by simp only [eq,h]; split <;> simp_all only [ite_true,ite_false]
  have pc (S W : Finset (Fin n)) (w) : cond M.joint S W w = cond N.joint S W (E w) := by
    have hm := mg M.joint N.joint (fun z => prod_congr rfl fun i _ => ct z i)
    rw [cond,cond,hm,hm]
  have ef : M.effect t y x = N.effect t y (E x) := by
    apply mg
    intro z
    simp only [Model.doJoint,eq,ct]; split <;> simp_all only [ite_true,ite_false]
  have u := r.valid (fun _ => Fintype.card V) N (E x)
  rw [eval_estimate,r.bind.treatment,r.bind.outcome] at u
  rw [ef,← u]
  simp only [estimate,ratio,normY,off,sum_filter]
  rw [← E.sum_comp]
  refine sum_congr rfl fun z _ => ?_
  rw [← E.sum_comp]
  simp only [eq,pc]

abbrev Bit := Fin 2
abbrev Two := Bit × Bit
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {t y : ι} {A B Z : Finset ι} {x s : ℝ}

def zip (i j : Row ι) := fun k => (i k,j k)

theorem offPair (Z : Finset ι) (a b : Row ι) (f : (ι → Two) → ℝ) :
    ∑ w ∈ off Z (zip a b), f w =
      ∑ p ∈ off Z a ×ˢ off Z b, f (zip p.1 p.2) := by
  symm
  apply sum_nbij' (unzip ι Bit Bit) (unzip ι Bit Bit).symm
    _ _ (fun i _ => rfl) (fun i _ => rfl) (fun i _ => rfl)
  · intro p hp
    obtain ⟨i,j⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_univ _,fun k h => Prod.ext ((mem_filter.mp i).2 k h) ((mem_filter.mp j).2 k h)⟩
  intro p hp
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun k h => congrArg Prod.fst ((mem_filter.mp hp).2 k h)⟩,
    mem_filter.mpr ⟨mem_univ _,fun k h => congrArg Prod.snd ((mem_filter.mp hp).2 k h)⟩⟩

variable (M N : Net G)

def couple (t : ι) (hx : 0 < x) (hs : 0 < s) : LawOn G Two where
  cpt k w u := if k = t then
    (x + M.cpt k (fun i => (w i).1) u.1 + s * N.cpt k (fun i => (w i).2) u.2) / (4*x+2+2*s)
    else (tensor M N).cpt k w u
  local_ k w z h := by
    funext a
    rw [M.local_ k _ (fun i => (z i).1) (fun i hi => by rw [h i hi]),
      N.local_ k _ (fun i => (z i).2) (fun i hi => by rw [h i hi]), (tensor M N).local_ k _ z h]
  pos k w u := by
    split
    · exact div_pos (add_pos (add_pos hx (M.pos _ _ _)) (mul_pos hs (N.pos _ _ _))) (by linarith)
    exact (tensor M N).pos _ _ _
  norm k w := by
    by_cases e : k = t
    · simp only [e,ite_true,Fintype.sum_prod_type,← sum_div,sum_add_distrib,← mul_sum,
        M.norm,N.norm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      apply (div_eq_iff (by linarith : 4*x+2+2*s ≠ 0)).mpr
      rw [show Fintype.card Two = 4 by decide]; push_cast; ring
    simpa only [ite_eq_right e] using (tensor M N).norm k w

variable (hg : Acyclic G) (sink : ∀ k, t ∉ G k) (hx : 0 < x) (hs : 0 < s)

def prior (t : ι) (w : Row ι) := ∏ i ∈ univ.erase t, M.cpt i w (w i)

include hg sink in
theorem preSum (ht : t ∉ Z) (i : Row ι) :
    ∑ w ∈ off (univ.erase t \ Z) i, prior M t w = marg M.joint Z i := by
  have h (i) (_ : i ∈ univ.erase t) : G i ⊆ univ.erase t :=
    fun j hj => mem_erase.mpr ⟨fun e => sink i (e ▸ hj),mem_univ _⟩
  rw [marginalAnc hg M h (show Z ⊆ univ.erase t from fun j hj =>
    mem_erase.mpr ⟨ne_of_mem_of_not_mem hj ht,mem_univ _⟩)]
  rfl

include hg in
theorem postSum (t : ι) (Z : Finset ι) (i : Row ι) :
    ∑ w ∈ off (univ.erase t \ Z) i, M.cpt t w (w t) * prior M t w =
      marg M.joint ({t} ∪ Z) i := by
  have e : univ \ ({t} ∪ Z) = univ.erase t \ Z := by ext; simp
  rw [marginalAnc hg M (fun _ _ => subset_univ _) (subset_univ _), e]
  exact sum_congr rfl fun a _ => mul_prod_erase _ _ (mem_univ _)

include hg sink in
theorem pairPre (ht : t ∉ Z) (i j : Row ι) :
    marg (couple M N t hx hs).joint Z (zip i j) = marg M.joint Z i * marg N.joint Z j := by
  have h (i) (_ : i ∈ univ.erase t) : G i ⊆ univ.erase t :=
    fun j hj => mem_erase.mpr ⟨fun e => sink i (e ▸ hj),mem_univ _⟩
  rw [marginalAnc hg _ h (show Z ⊆ univ.erase t from fun j hj =>
    mem_erase.mpr ⟨ne_of_mem_of_not_mem hj ht,mem_univ _⟩),offPair, sum_product,
    ← preSum M hg sink ht, ← preSum N hg sink ht,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [prior,prior,← prod_mul_distrib]
  exact prod_congr rfl fun k hk => by simp [couple,ne_of_mem_erase hk,tensor,zip]

include hg sink in
theorem pairT (ht : t ∉ Z) (i j : Row ι) :
    cond (couple M N t hx hs).joint {t} Z (zip i j) =
      (x + cond M.joint {t} Z i + s * cond N.joint {t} Z j) / (4*x+2+2*s) := by
  have e : univ \ ({t} ∪ Z) = univ.erase t \ Z := by ext; simp
  let S := univ.erase t \ Z
  have k (a b : Row ι) :
      (∏ l, (couple M N t hx hs).cpt l (zip a b) (zip a b l)) =
        (x * prior M t a * prior N t b + M.cpt t a (a t) * prior M t a * prior N t b +
         s * prior M t a * (N.cpt t b (b t) * prior N t b)) / (4*x+2+2*s) := by
    rw [← mul_prod_erase _ _ (mem_univ t)]
    have p : (∏ l ∈ univ.erase t, (couple M N t hx hs).cpt l (zip a b) (zip a b l)) =
        prior M t a * prior N t b := by
      rw [prior,prior,← prod_mul_distrib]
      exact prod_congr rfl fun l hl => by simp [couple,ne_of_mem_erase hl,tensor,zip]
    rw [p]
    simp only [couple,ite_true,zip]
    ring
  rw [cond,pairPre M N hg sink hx hs ht,marginalAnc hg _ (fun _ _ => subset_univ _) (subset_univ _),e,
    offPair,sum_product]
  simp only [k,← sum_div,sum_add_distrib,← mul_sum,postSum M hg,postSum N hg,preSum M hg sink ht,preSum N hg sink ht]
  simp only [← sum_mul,← mul_sum,postSum M hg,preSum M hg sink ht]
  rw [cond,cond]
  have u := (Adj.joint_pos M Z i).ne'
  have v := (Adj.joint_pos N Z j).ne'
  rw [div_right_comm]
  congr 1
  apply (div_eq_iff (mul_ne_zero u v)).mpr
  generalize marg M.joint Z i = a at *
  generalize marg N.joint Z j = b at *
  rw [add_mul,add_mul,mul_assoc s (_ / _),← mul_assoc (_ / _) a, div_mul_cancel₀ _ u,
    mul_comm a b, ← mul_assoc (_ / _) b,div_mul_cancel₀ _ v]
  ring

include hg sink in
theorem pairPlain (ha : t ∉ A) (hb : t ∉ B) (i j : Row ι) :
    cond (couple M N t hx hs).joint A B (zip i j) =
      cond M.joint A B i * cond N.joint A B j := by
  rw [cond,cond,cond,pairPre M N hg sink hx hs (by simp [ha,hb]),
    pairPre M N hg sink hx hs hb,div_mul_div_comm]

theorem ladder (i j : Row ι) (ya : y ∉ A) (x s : ℝ) :
    ∑ a ∈ off {y} i, ∑ b ∈ off {y} j,
      (x + cond M.joint {t} ({y} ∪ (A ∪ B)) a +
        s * cond N.joint {t} ({y} ∪ (A ∪ B)) b) *
      (cond M.joint {y} A a * cond N.joint {y} A b) =
      x + den M.joint t y A B i + s * den N.joint t y A B j := by
  have k (a b c d : ℝ) :
      (x + a + s*b)*(c*d) = (x*c+a*c)*d + s*c*(b*d) := by ring
  simp only [k,sum_add_distrib,← mul_sum,Adj.normalized M (disjoint_singleton_left.mpr ya),
    Adj.normalized N (disjoint_singleton_left.mpr ya), mul_one]
  simp only [← sum_mul,← mul_sum,Adj.normalized M (disjoint_singleton_left.mpr ya),mul_one,den]

def massAB (P : Law ι) (A B : Finset ι) (i : Row ι) := cond P A B i * cond P B ∅ i

include hg sink in
theorem pairCell (ty : t ≠ y) (ta : t ∉ A) (tb : t ∉ B) (ya : y ∉ A)
    (i j : Row ι) :
    let K := couple M N t hx hs
    let P := M.joint
    let Q := N.joint
    let U := A ∪ B
    let L := {y} ∪ U
    cond K.joint A B (zip i j) * (cond K.joint B {t} (zip i j) *
      ratio K {t} {y} A B (zip i j)) =
    massAB P A B i * baseWt Q y A B j *
      (x + cond P {t} B i + s * cond Q {t} B j) *
      ((x + cond P {t} L i + s * cond Q {t} L j) * cond P {y} A i) /
      ((x + cond P {t} ∅ i + s * cond Q {t} ∅ j) *
      (x + den P t y A B i + s * den Q t y A B j)) := by
  intro K P Q U L
  have u {Z} (m : t ∉ Z) := pairT M N hg sink hx hs m
  have v {W Z} (m : t ∉ W) (k : t ∉ Z) := pairPlain M N hg sink hx hs m k
  have n : 4*x+2+2*s ≠ 0 := by linarith
  have h : t ∉ U := by simp [U,ta,tb]
  have l : t ∉ L := by simp [L,ty,h]
  have yt : t ∉ ({y} : Finset ι) := by simp [ty]
  have a := swap_cond K {t} B ∅ (zip i j)
  unfold K at *
  unfold U at h
  unfold L U at l
  rw [union_empty,union_empty,u tb,u (notMem_empty _),v tb (notMem_empty _),
    div_mul_eq_mul_div,div_mul_eq_mul_div,div_left_inj₀ n] at a
  have pos := (add_pos (add_pos hx (cp M {t} ∅ i)) (mul_pos hs (cp N {t} ∅ j))).ne'
  have b := (eq_div_iff pos).mpr ((mul_comm _ _).trans a.symm)
  rw [b,v ta tb,ratio,normY,offPair,sum_product]
  simp only [u l,v yt ta,div_mul_eq_mul_div,← sum_div]
  rw [ladder M N i j ya, div_div_div_cancel_right₀ n]
  simp only [massAB,baseWt,P,Q,L,U]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- A two-copy terminal-treatment perturbation, with the first outcome
averaged away. Its only assignment-dependent denominator is the sum of
the two original normalizers. -/
theorem Remaining.twice64 (r : Remaining G R t y) (M N : Net G) (s : ℝ) (hs : 0 < s) :
    let z := nil (Fin n)
    let P := M.joint
    let Q := N.joint
    let A := R 2
    let B := R 3
    let U := A ∪ B
    let L := {y} ∪ U
    let S := off U z
    ∃ c : ℝ, ∀ x : ℝ, 0 < x →
    (∑ p ∈ S ×ˢ S, massAB P A B p.1 * baseWt Q y A B p.2 *
      (x + cond P {t} B p.1 + s * cond Q {t} B p.2) *
      (x + den P t y A B p.1 + s * cond Q {t} L p.2) /
      (x + den P t y A B p.1 + s * den Q t y A B p.2)) =
      (x + cond P {t} ∅ z + s * cond Q {t} ∅ z) * c := by
  intro z P Q A B U L S
  have d := Direct.apart_of_binding r.bind
  rw [r.bind.treatment,r.bind.outcome] at d
  have ty : t ≠ y := by simpa using d.ty
  have tb := disjoint_singleton_left.mp d.tb
  have ta := disjoint_singleton_left.mp d.ta
  have ya := disjoint_singleton_left.mp d.ya
  have dt : Disjoint {t} U := disjoint_union_right.mpr ⟨d.ta,d.tb⟩
  have dy : Disjoint {y} U := disjoint_union_right.mpr ⟨d.ya,d.yb⟩
  refine ⟨∑ i ∈ off {y} z, (tensor M N).effect t y (zip i z),fun x hx => ?_⟩
  let K := couple M N t hx hs
  let g := x + cond P {t} ∅ z + s * cond Q {t} ∅ z
  have gn : g ≠ 0 := (add_pos (add_pos hx (cp M _ _ _)) (mul_pos hs (cp N _ _ _))).ne'
  have e (i : Row (Fin n)) : (tensor M N).effect t y (zip i z) =
      estimate K {t} {y} A B (zip i z) := by
    rw [anySpace r K]
    unfold Model.effect
    congr 1
    funext w
    unfold Model.doJoint
    split
    · exact prod_congr rfl fun k hk => by
        have h := (mem_sdiff.mp hk).2
        rw [mem_singleton] at h
        simp only [K,couple,ite_eq_right h]
    rfl
  let f (i j : Row (Fin n)) := cond K.joint A B (zip i j) *
    (cond K.joint B {t} (zip i j) * ratio K {t} {y} A B (zip i j))
  have eq (i : Row (Fin n)) : g * (tensor M N).effect t y (zip i z) =
      ∑ a ∈ off U i, ∑ b ∈ S, g * f a b := by
    rw [e,estimate,offPair,sum_product,mul_sum]
    exact sum_congr rfl fun _ _ => mul_sum _ _ _
  rw [mul_sum,sum_congr rfl (fun i _ => eq i),← Adj.split_sum dy.symm,
    union_comm U,Adj.split_sum dy,sum_product]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have pc := pairCell M N r.dag r.terminal hx hs ty ta tb ya
  have same (a) (ha : a ∈ off {y} i) : den P t y A B a = den P t y A B i := by
    have u : off {y} a = off {y} i := by
      ext w
      simp only [off,mem_filter,mem_univ,true_and]
      simp only [off,mem_filter,mem_univ,true_and] at ha
      exact forall_congr' fun k => forall_congr' fun hk => by rw [ha k hk]
    unfold den; rw [u]
  have w (a) (ha : a ∈ off {y} i) : g * f a j =
      massAB P A B i * baseWt Q y A B j *
      (x + cond P {t} B i + s * cond Q {t} B j) *
      ((x + cond P {t} L a + s * cond Q {t} L j) * cond P {y} A a) /
      (x + den P t y A B i + s * den Q t y A B j) := by
    unfold f K
    rw [pc]
    change g * (massAB P A B a * _ * (x + cond P {t} B a + _) * _ /
      ((x + cond P {t} ∅ a + s * cond Q {t} ∅ j) *
        (x + den P t y A B a + _))) = _
    rw [same a ha,Direct.cond_off _ ha d.ty.symm d.yb]
    have ca : cond P {t} ∅ a = cond P {t} ∅ z :=
      (Direct.cond_off _ ha d.ty.symm (disjoint_empty_right _)).trans
        (Direct.cond_off _ hi dt.symm (disjoint_empty_right _))
    have cj : cond Q {t} ∅ j = cond Q {t} ∅ z :=
      Direct.cond_off _ hj dt.symm (disjoint_empty_right _)
    rw [ca,cj,← mul_div_assoc]
    change (g * (massAB P A B a * baseWt Q y A B j *
      (x + cond P {t} B i + s * cond Q {t} B j) *
      ((x + cond P {t} L a + s * cond Q {t} L j) * cond P {y} A a))) /
      (g * (x + den P t y A B i + s * den Q t y A B j)) = _
    rw [mul_div_mul_left _ _ gn]
    unfold massAB
    rw [Direct.cond_off _ ha d.ya d.yb,Direct.cond_off _ ha d.yb (disjoint_empty_right _)]
  rw [sum_congr rfl w,← sum_div,← mul_sum]
  have u (a : Row (Fin n)) :
      (x + cond P {t} L a + s * cond Q {t} L j) * cond P {y} A a =
      (x+s*cond Q {t} L j)*cond P {y} A a + cond P {t} L a*cond P {y} A a := by ring
  simp only [u,sum_add_distrib,← mul_sum]
  have k : ∑ a ∈ off {y} i, cond P {y} A a = 1 := Adj.normalized M d.ya _
  rw [k,mul_one,add_right_comm x (den P t y A B i)]
  rfl
end
end Coupled64
end Outcome


namespace Outcome
namespace Coupled64
open SetTools SetTools.Binary SetTools.Lines Via03.Adjustment
private theorem polyId : Poly (fun x => x) := by
  simpa only [blend,mul_zero,mul_one,zero_add] using linear 0 1

private theorem grouped {κ : Type} [DecidableEq κ] (S : Finset κ) (D N : κ → ℝ → ℝ)
    (a : κ) (ha : a ∈ S) (c : ℝ) (u : ℝ)
    (hd : ∀ i, Poly (D i)) (hn : ∀ i, Poly (N i))
    (eq : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∑ i ∈ S, N i s / D i s = c)
    (hp : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ i ∈ S, D i s ≠ 0)
    (hu : D a u = 0) (same : ∀ i ∈ S, D i u = 0 → D i = D a) :
    ∑ i ∈ S.filter (fun i => D i u = 0), N i u = 0 := by
  classical
  let T := S.filter fun i => D i u = 0
  let R := S.filter fun i => ¬ D i u = 0
  let L := insert a R
  have ha' : a ∉ R := fun h => (mem_filter.mp h).2 hu
  let M (i : κ) (s : ℝ) := if i = a then ∑ j ∈ T, N j s else N i s
  have pm (i : κ) : Poly (M i) := by
    by_cases e : i = a
    · simpa only [M,ite_eq_left e] using sumP T N (fun j _ => hn j)
    simpa only [M,ite_eq_right e] using hn i
  have hl : L ⊆ S := insert_subset ha (filter_subset _ _)
  have z := isolateRatio (S := L) (mem_insert_self a R) D M (fun _ => c) u (const c)
    hd pm (by
      intro s hs he
      rw [← eq s hs he,← sum_filter_add_sum_filter_not S (fun i => D i u = 0),
          show L = insert a R from rfl,sum_insert ha']
      congr 1
      · simp only [M, ite_true, sum_div]
        exact sum_congr rfl fun i hi => by rw [same i (mem_filter.mp hi).1 (mem_filter.mp hi).2]
      · exact sum_congr rfl fun i hi => by unfold M; rw [ite_eq_right (ne_of_mem_of_not_mem hi ha')])
    (fun s hs he i hi => hp s hs he i (hl hi)) hu (by
      intro i hi
      have m := (mem_insert.mp (mem_of_mem_erase hi)).resolve_left (ne_of_mem_erase hi)
      exact (mem_filter.mp m).2)
  simpa only [M,ite_true,T] using z

noncomputable section
variable {κ : Type} [DecidableEq κ]

/-- The residue formula allows an arbitrary affine right hand side. -/
theorem singleResidue64 (S : Finset κ) (w v l d : κ → ℝ) (z : κ) (hz : z ∈ S)
    (pdpos : ∀ i, 0 < d i) (c0 c1 : ℝ)
    (identity : ∀ x : ℝ, 0 < x →
      ∑ i ∈ S, w i * (x + v i) * (x + l i) / (x + d i) = x*c1+c0) :
    ∑ i ∈ S.filter (fun i => d i = d z), w i * (v i-d z) * (l i-d z) = 0 := by
  classical
  let f (s : ℝ) := 1+s
  let D := fun i s => f s + d i
  let N := fun i s => w i * (f s + v i) *
    (f s + l i)
  let C := fun s => f s * c1 + c0
  let a := -d z-1
  have pf : Poly f := (const 1).add polyId
  have pd (i) : Poly (D i) := pf.add (const _)
  have pn (i) : Poly (N i) := ((const _).mul (pf.add (const _))).mul (pf.add (const _))
  have pc : Poly C := (pf.mul (const _)).add (const _)
  have fa : f a = -d z := by unfold f a; ring
  have de (i) : D i a = 0 ↔ d i = d z := by
    unfold D; rw [fa]; constructor <;> intro e <;> linarith
  let N' := fun i s => if i = z then N i s - C s * D i s else N i s
  have pn' (i) : Poly (N' i) := by
    by_cases h : i = z
    · simpa only [N',ite_eq_left h] using (pn i).sub (pc.mul (pd i))
    simpa only [N',ite_eq_right h] using pn i
  have pos (s : ℝ) (hs : 0 ≤ s) (i) : D i s ≠ 0 :=
    (add_pos (show 0 < f s by unfold f; linarith) (pdpos i)).ne'
  have eq (s : ℝ) (hs : 0 ≤ s) (_ : s ≤ 1) : ∑ i ∈ S, N' i s / D i s = 0 := by
    have q (i) : N' i s / D i s = N i s / D i s - (if i = z then C s else 0) := by
      unfold N'
      split
      · rw [sub_div,mul_div_cancel_right₀ _ (pos s hs i)]
      rw [sub_zero]
    rw [sum_congr rfl (fun i _ => q i),sum_sub_distrib,sum_ite_eq',ite_eq_left hz,sub_eq_zero]
    exact identity (f s) (by unfold f; linarith)
  have e := grouped S D N' z hz 0 a pd pn' eq
    (fun s hs _ i _ => pos s hs i) ((de z).mpr rfl) (fun i _ hi => by
      funext s; unfold D; rw [(de i).mp hi])
  have es : S.filter (fun i => d i = d z) = S.filter (fun i => D i a = 0) :=
    filter_congr fun i _ => (de i).symm
  rw [es]
  apply Eq.trans ?_ e
  refine sum_congr rfl fun i hi => ?_
  have hn : N' i a = N i a := by
    unfold N'; rw [(mem_filter.mp hi).2,mul_zero,sub_zero,ite_self]
  rw [hn]
  unfold N
  rw [fa]
  ring


theorem goodLines (S : Finset κ) (a b : κ → ℝ) :
    {x : ℝ | ∃ i ∈ S, a i + x*b i = 0 ∧ ¬(a i = 0 ∧ b i = 0)}.Finite := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S h ih =>
    apply ((Set.finite_singleton (-a i / b i)).union ih).subset
    rintro x ⟨j,hj,e,f⟩
    rcases mem_insert.mp hj with rfl|h
    · left
      have ne : b j ≠ 0 := fun q => f ⟨by simpa [q] using e,q⟩
      exact (eq_div_iff ne).mpr (by linarith)
    exact .inr ⟨j,h,e,f⟩


/-- Averaging one copy turns the quadratic residue into a product of two
linear residues. Generic slopes separate the pairs of denominator classes. -/
theorem factor64 (S : Finset κ) (z : κ) (hz : z ∈ S)
    (w v d a b l m : κ → ℝ) (pd : ∀ i, 0 < d i) (pm : ∀ j, 0 < m j)
    (res : ∑ j ∈ S.filter (fun j => m j = m z),
      a j * (b j-m z) * (l j-m z) = 0)
    (h : ∀ s : ℝ, 0 < s → ∃ c0 c1 : ℝ, ∀ x : ℝ, 0 < x →
      (∑ p ∈ S ×ˢ S, w p.1 * a p.2 *
        (x + v p.1 + s*b p.2) * (x + d p.1 + s*l p.2) /
        (x + d p.1 + s*m p.2)) = x*c1+c0) :
    (∑ i ∈ S.filter (fun i => d i = d z), w i * (v i-d z)) *
      (∑ j ∈ S.filter (fun j => m j = m z), a j * (l j-m z)) = 0 := by
  classical
  let D := S.filter (fun i => d i = d z)
  let E := S.filter (fun j => m j = m z)
  let f := fun p : κ × κ => d p.1-d z
  let g := fun p : κ × κ => m p.2-m z
  let I := {s : ℝ | 0 < s ∧ ∀ p ∈ S ×ˢ S,
    f p+s*g p = 0 → f p = 0 ∧ g p = 0}
  have inf : I.Infinite := by
    apply ((infiniteLine.sdiff (Set.finite_singleton 0)).sdiff
      (goodLines (S ×ˢ S) f g)).mono
    intro s hs
    refine ⟨lt_of_le_of_ne hs.1.1.1 (Ne.symm (show s ≠ 0 from hs.1.2)),?_⟩
    exact fun p hp he => by_contra fun n => hs.2 ⟨p,hp,he,n⟩
  obtain ⟨s,hs⟩ := inf.nonempty
  obtain ⟨c0,c1,eq⟩ := h s hs.1
  let dd := fun p : κ × κ => d p.1+s*m p.2
  let vv := fun p : κ × κ => v p.1+s*b p.2
  let ll := fun p : κ × κ => d p.1+s*l p.2
  have k := singleResidue64 (S ×ˢ S) (fun p => w p.1*a p.2) vv ll dd (z,z)
    (mem_product.mpr ⟨hz,hz⟩) (fun p => add_pos (pd _) (mul_pos hs.1 (pm _)))
    c0 c1 (fun x hx => by simpa only [vv,ll,dd,←add_assoc] using eq x hx)
  have mask : (S ×ˢ S).filter (fun p => dd p = dd (z,z)) = D ×ˢ E := by
    ext p
    simp only [mem_filter,mem_product,D,E,dd]
    constructor
    · rintro ⟨⟨i,j⟩,e⟩
      have q := hs.2 p (mem_product.mpr ⟨i,j⟩) (by unfold f g; linarith)
      exact ⟨⟨i,sub_eq_zero.mp q.1⟩,j,sub_eq_zero.mp q.2⟩
    rintro ⟨⟨i,e⟩,j,u⟩
    exact ⟨⟨i,j⟩,by rw [e,u]⟩
  rw [mask,sum_product] at k
  have each (i) (hi : i ∈ D) :
      (∑ j ∈ E, w i*a j * (vv (i,j)-dd (z,z)) * (ll (i,j)-dd (z,z))) =
      s * (w i*(v i-d z)) * (∑ j ∈ E, a j*(l j-m z)) +
      s*s*w i * (∑ j ∈ E, a j*(b j-m z)*(l j-m z)) := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have di : d i = d z := (mem_filter.mp hi).2
    simp only [vv,ll,dd,di]
    ring
  rw [sum_congr rfl each] at k
  simp only [show (∑ j ∈ E, a j*(b j-m z)*(l j-m z)) = 0 from res,
    mul_zero,add_zero] at k
  rw [←sum_mul,←mul_sum,mul_assoc] at k
  exact (mul_eq_zero.mp k).resolve_left hs.1.ne'

end

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The linear drift of the B-only treatment probability on a normalizer class. -/
def massDrift (P : Law ι) (t y : ι) (A B : Finset ι) (z : Row ι) : ℝ :=
  ∑ i ∈ (off (A ∪ B) z).filter (fun i => den P t y A B i = den P t y A B z),
    massAB P A B i * (cond P {t} B i-den P t y A B z)

/-- The linear outcome response on a normalizer class. -/
def outcomeDrift (P : Law ι) (t y : ι) (A B : Finset ι) (z : Row ι) : ℝ :=
  ∑ i ∈ (off (A ∪ B) z).filter (fun i => den P t y A B i = den P t y A B z),
    baseWt P y A B i * (cond P {t} ({y} ∪ (A ∪ B)) i-den P t y A B z)

end

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- The paired-model perturbation forces these two linear drifts to
annihilate one another even when they are evaluated on different models. -/
theorem Remaining.factorized64 (r : Remaining G R t y) (M N : Net G) :
    massDrift M.joint t y (R 2) (R 3) (nil _) *
      outcomeDrift N.joint t y (R 2) (R 3) (nil _) = 0 := by
  unfold massDrift outcomeDrift
  apply factor64 _ (nil _) (by simp [off]) _ _ _ _ _ _ _
    (fun _ => den_pos M _) (fun _ => den_pos N _) (r.residue64 N)
  intro s hs
  obtain ⟨c,e⟩ := Remaining.twice64 r M N s hs
  refine ⟨(cond M.joint {t} ∅ (nil _) + s*cond N.joint {t} ∅ (nil _))*c,c,?_⟩
  intro x hx
  rw [e x hx]
  ring

/-- One of the linear drift identities holds universally over all binary
models, rather than only for the quadratic residue of each one model. -/
theorem Remaining.driftDichotomy64 (r : Remaining G R t y) :
    (∀ M : Net G, massDrift M.joint t y (R 2) (R 3) (nil _) = 0) ∨
    (∀ N : Net G, outcomeDrift N.joint t y (R 2) (R 3) (nil _) = 0) := by
  by_cases h : ∀ M : Net G, massDrift M.joint t y (R 2) (R 3) (nil _) = 0
  · exact Or.inl h
  right
  obtain ⟨M,ne⟩ := not_forall.mp h
  intro N
  exact (mul_eq_zero.mp (Remaining.factorized64 r M N)).resolve_left ne

end Coupled64
end Outcome


namespace Outcome
open SetTools SetTools.Binary SetTools.Lines Via03.Adjustment
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {t y : ι} {A B : Finset ι}

/-- Equality at the zero row, if universal over models, holds at every row. -/
theorem turnCond (M : Net G) (z w : Row ι) (U V : Finset ι) :
    cond (turn M z).joint U V w = cond M.joint U V (perm z w) := by
  simp only [cond,turnMass]

/-- Disjoint conditioning sets cannot give universally equal, nonconstant
conditionals. -/
theorem commonConditional (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B)
    (e : ∀ M : Net G, cond M.joint {t} A (nil ι) = cond M.joint {t} B (nil ι)) :
    DSep G {t} (A ∪ B) ∅ := by
  have all (M : Net G) (w : Row ι) :
      cond M.joint {t} A w = cond M.joint {t} B w := by
    have p : perm w (nil ι) = w := by rw [← permSelf w,inv]
    simpa only [turnCond,p] using e (turn M w)
  have sep (A B : Finset ι) (ta : t ∉ A) (ab : Disjoint A B)
      (h : ∀ (M : Net G) (w : Row ι),
        cond M.joint {t} A w = cond M.joint {t} B w) : DSep G {t} A ∅ := by
    apply condComplete hg ta (disjoint_empty_right _)
    intro M
    rw [union_empty]
    have eq (w) (hw : w ∈ off A (nil ι)) :
        cond M.joint {t} A w = cond M.joint {t} A (nil ι) := by
      rw [h M w,h M (nil ι)]
      apply cond_congr
      intro i hi
      exact (mem_filter.mp hw).2 i
        (disjoint_left.mp (disjoint_union_right.mpr
          ⟨disjoint_singleton_right.mpr ta,ab⟩) · hi)
    have total : (∑ w ∈ off A (nil ι),
        cond M.joint A ∅ w * cond M.joint {t} A w) = cond M.joint {t} ∅ (nil ι) := by
      unfold cond
      simp only [union_empty]
      rw [sum_congr rfl (fun w _ =>
        show (marg M.joint A w / marg M.joint ∅ w) *
          (marg M.joint ({t} ∪ A) w / marg M.joint A w) =
          marg M.joint (A ∪ {t}) w / marg M.joint ∅ (nil ι) by
          rw [div_mul_div_comm,mul_comm (marg M.joint ∅ w) (marg M.joint A w),
            mul_div_mul_left _ _ (massPos M _ _),union_comm A {t},
            marg_congr M.joint ∅ (fun _ hi => (notMem_empty _ hi).elim)]),
        ← sum_div,sumMargSet M.joint (disjoint_singleton_right.mpr ta)]
    have normalized : ∑ w ∈ off A (nil ι), cond M.joint A ∅ w = 1 := by
      unfold cond
      simp only [union_empty]
      rw [sum_congr rfl (fun w _ => congrArg (marg M.joint A w / ·)
        (marg_congr M.joint ∅ (fun _ hi => (notMem_empty _ hi).elim))),
        ← sum_div,show (∑ w ∈ off A (nil ι), marg M.joint A w) = marg M.joint ∅ (nil ι) by
          simpa only [union_empty] using sumMargSet M.joint (disjoint_empty_right A) (nil ι),
        div_self (massPos M ∅ (nil ι))]
    rw [sum_congr rfl (fun w hw => congrArg (cond M.joint A ∅ w * ·) (eq w hw)),
      ← sum_mul,normalized,one_mul] at total
    exact total
  have sa := sep A B ta ab all
  have sb := sep B A tb ab.symm (fun M w => (all M w).symm)
  apply complete hg
  intro i hi j hj M
  exact (mem_union.mp hj).elim (fun h => sa |> fun s => by
      have q := (sepPart s (singleton_subset_iff.mpr h))
      have z := markov hg M q (nil ι)
      obtain rfl := mem_singleton.mp hi
      simp only [cond,union_empty,singleton_union] at z
      rw [cross,sub_eq_zero]
      exact (div_eq_div_iff (massPos M _ _) (massPos M _ _)).mp z)
    (fun h => sb |> fun s => by
      have q := (sepPart s (singleton_subset_iff.mpr h))
      have z := markov hg M q (nil ι)
      obtain rfl := mem_singleton.mp hi
      simp only [cond,union_empty,singleton_union] at z
      rw [cross,sub_eq_zero]
      exact (div_eq_div_iff (massPos M _ _) (massPos M _ _)).mp z)

end

variable {n : ℕ} {G K : Graph (Fin n)} {t y : Fin n}
  {R : Fin 4 → Finset (Fin n)} {A B : Finset (Fin n)}

/-- The normalizer is the full treatment conditional on every binary
model exactly when simplification 2 or simplification 3 holds. -/
theorem denFull_iff (hg : Acyclic G) (ty : t ≠ y) (ya : y ∉ A) (yb : y ∉ B)
    (ab : Disjoint A B) :
    (∀ M : Net G, den M.joint t y A B (nil _) = cond M.joint {t} (A ∪ B) (nil _)) ↔
      DSep G {y} B A ∨ DSep G {t} {y} (A ∪ B) := by
  constructor
  · intro he
    by_contra! no
    have first : ∃ M : Net G,
        cond M.joint {t} ({y} ∪ (A ∪ B)) (nil _) ≠
          cond M.joint {t} (A ∪ B) (nil _) := by
      by_contra! eq
      exact no.2 (condComplete hg (by simp [ty])
        (disjoint_singleton_left.mpr (by simp [ya,yb])) eq)
    have second : ∃ M : Net G,
        cond M.joint {y} (A ∪ B) (nil _) ≠ cond M.joint {y} A (nil _) := by
      by_contra! eq
      apply no.1
      apply condComplete hg yb ab.symm
      rw [union_comm]
      exact eq
    obtain ⟨M,f,s⟩ := meet (genericCond G t ({y} ∪ (A ∪ B)) (A ∪ B))
      (genericCond G y (A ∪ B) A) first second
    exact (denDiff M ty ya yb f s).1 (he M).symm
  · intro p M
    exact denEq hg M ty ya yb p _

/-- Under simplification 1, the normalizer is P(t | A). -/
theorem denFirst (hg : Acyclic K) (ty : t ≠ y) (ya : y ∉ A)
    (e : DSep K {t} B (A ∪ {y})) (N : Net K) (i : Row (Fin n)) :
    den N.joint t y A B i = cond N.joint {t} A i := by
  have k (w) : cond N.joint {t} ({y} ∪ (A ∪ B)) w = cond N.joint {t} ({y} ∪ A) w := by
    rw [union_comm A B,← union_assoc,union_comm {y} B,union_assoc,union_comm {y} A,markov hg N e]
  unfold den
  simp only [k]
  simpa only [union_empty] using den_total N ty ya (notMem_empty y) i

/-- On the localized obstruction graph the normalizer cannot universally
coincide with the B-only treatment conditional. -/
theorem Remaining.noLinearCollision64 (r : Remaining G R t y) (s : K.Sub G)
    (e : DSep K {t} (R 3) (R 2 ∪ {y}))
    (b : ¬ DSep K {y} (R 3) (R 2))
    (a : ¬ DSep K {t} {y} (R 2 ∪ R 3)) :
    ¬ ∀ M : Net G, cond M.joint {t} (R 3) (nil _) = den M.joint t y (R 2) (R 3) (nil _) := by
  intro collision
  have hg := acyclic_subgraph r.dag s
  have ty : t ≠ y := by
    have h := r.bind.disjoint 0 1 (by decide)
    rw [r.bind.treatment,r.bind.outcome] at h
    simpa using h
  have ta : t ∉ R 2 := by
    have h := r.bind.disjoint 0 2 (by decide)
    rwa [r.bind.treatment,disjoint_singleton_left] at h
  have tb : t ∉ R 3 := by
    have h := r.bind.disjoint 0 3 (by decide)
    rwa [r.bind.treatment,disjoint_singleton_left] at h
  have ya : y ∉ R 2 := by
    have h := r.bind.disjoint 1 2 (by decide)
    rwa [r.bind.outcome,disjoint_singleton_left] at h
  have yb : y ∉ R 3 := by
    have h := r.bind.disjoint 1 3 (by decide)
    rwa [r.bind.outcome,disjoint_singleton_left] at h
  have ab := r.bind.disjoint 2 3 (by decide)
  have h : DSep K {t} (R 2 ∪ R 3) ∅ := by
    apply commonConditional hg ta tb ab
    intro M
    rw [← denFirst hg ty ya e]
    exact (collision (M.lift s)).symm
  have full : ∀ M : Net K,
      den M.joint t y (R 2) (R 3) (nil _) = cond M.joint {t} (R 2 ∪ R 3) (nil _) := by
    intro M
    rw [denFirst hg ty ya e]
    have pa := markov hg M (sepPart h (subset_union_left : R 2 ⊆ R 2 ∪ R 3)) (nil _)
    have pab := markov hg M h (nil _)
    simpa only [union_empty] using pa.trans pab.symm
  exact (denFull_iff hg ty ya yb ab).mp full |>.elim b a

/-- Only repeated universal normalizers remain on the localized graph. -/
theorem Remaining.repeatDen64 (r : Remaining G R t y) (s : K.Sub G)
    (e : DSep K {t} (R 3) (R 2 ∪ {y}))
    (b : ¬ DSep K {y} (R 3) (R 2))
    (a : ¬ DSep K {t} {y} (R 2 ∪ R 3)) :
    ∃ w ∈ (off (R 2 ∪ R 3) (nil (Fin n))).erase (nil _), ∀ M : Net G,
      den M.joint t y (R 2) (R 3) w = den M.joint t y (R 2) (R 3) (nil _) :=
  r.collision64.resolve_left (r.noLinearCollision64 s e b a)

end Outcome

namespace Outcome
open SetTools SetTools.Binary SetTools.Lines Via03.Adjustment
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {R : Fin 4 → Finset (Fin n)}

/-- Every remaining case has a localized subgraph where step 1 holds,
but steps 2 and 3 do not. -/
theorem Remaining.localize64 (r : Remaining G R t y) :
    ∃ K : Graph (Fin n), K.Sub G ∧
      DSep K {t} (R 3) (R 2 ∪ {y}) ∧
      (¬ DSep K {y} (R 3) (R 2)) ∧
      (¬ DSep K {t} {y} (R 2 ∪ R 3)) := by
  let U := insert y (R 2 ∪ R 3)
  have d : Disjoint ({t} : Finset (Fin n)) {y} ∧ Disjoint {t} (R 2) ∧ Disjoint {t} (R 3) ∧
      Disjoint {y} (R 2) ∧ Disjoint {y} (R 3) ∧ Disjoint (R 2) (R 3) := by
    constructor
    · simpa [r.bind.treatment,r.bind.outcome] using r.bind.disjoint 0 1 (by decide)
    constructor
    · simpa [r.bind.treatment] using r.bind.disjoint 0 2 (by decide)
    constructor
    · simpa [r.bind.treatment] using r.bind.disjoint 0 3 (by decide)
    constructor
    · simpa [r.bind.outcome] using r.bind.disjoint 1 2 (by decide)
    constructor
    · simpa [r.bind.outcome] using r.bind.disjoint 1 3 (by decide)
    exact r.bind.disjoint 2 3 (by decide)
  have ya := disjoint_singleton_left.mp d.2.2.2.1
  have ny := disjoint_union_right.mpr ⟨d.2.2.2.1,d.2.2.2.2.1⟩
  have nt : t ∉ U := by
    simpa [U,disjoint_singleton_left] using
      (disjoint_union_right.mpr ⟨d.1,disjoint_union_right.mpr ⟨d.2.1,d.2.2.1⟩⟩)
  have yu : y ∈ U := mem_insert_self _ _
  have e (L : Graph (Fin n)) := shield_iff (G := L) nt (singleton_union y _) ny
  have run (J : Graph (Fin n)) (s : J.Sub G) (h : SinglePort J y) (sc : Scope G J t y U)
      (a : ¬ DSep J {t} {y} (R 2 ∪ R 3)) :
      ∃ K : Graph (Fin n), K.Sub G ∧ DSep K {t} (R 3) (R 2 ∪ {y}) ∧
        (¬ DSep K {y} (R 3) (R 2)) ∧ (¬ DSep K {t} {y} (R 2 ∪ R 3)) := by
    have w := (splitGraph (acyclic_subgraph r.dag s) r.bind (fun c => (r.valid c).anti s) h).resolve_right a
    obtain ⟨K,k,eq,q,p⟩ := trimChoice s (terminalOut r.terminal nt) rfl ya d.2.2.2.2.2 sc w
      (fun m => a ((e J).mp m))
    have u : R 3 ∪ (R 2 ∪ {y}) = U := by
      rw [union_comm (R 2),← union_assoc,union_comm _ {y},union_assoc,union_comm (R 3),singleton_union]
    refine ⟨K,k,((shield_iff nt u (disjoint_union_right.mpr ⟨d.2.2.2.2.2.symm,d.2.2.2.2.1.symm⟩)).mp q),
      ?_,fun m => p ((e K).mpr m)⟩
    intro m
    apply r.linksB
    exact keepSep m (by rw [union_assoc,union_comm (R 3),singleton_union]; exact ancSelf G U)
      (fun i hi => paClosed G U hi) eq
  by_cases v : DSep (under G {y}) {t} {y} (R 2 ∪ R 3)
  · obtain ⟨l,b⟩ := (locate (disjoint_singleton_left.mp ny) nt r.linksT).resolve_left (fun h => h v)
    let J := bar G {y}
    have s : J.Sub G := by intro i; unfold J bar; split <;> simp
    apply run (oneEdge J y l) (fun i => (oneSub J y l i).trans (s i)) _
      (scopeOut yu l ((e _).mpr v)) b
    have id (i) (hi : y ∈ oneEdge J y l i) : i = l := by
      by_contra m
      simp [oneEdge,m] at hi
    intro i hi
    exact ⟨by simp [oneEdge,J,bar],fun j hj => (id j hj).trans (id i hi).symm⟩
  exact run (under G {y}) (fun _ => sdiff_subset)
    (fun _ hi => False.elim ((mem_sdiff.mp hi).2 (mem_singleton_self y))) (scopeIn yu _ _) v

/-- The exceptional B-only normalizer is excluded on the original graph. -/
theorem Remaining.notLinear64 (r : Remaining G R t y) :
    ¬ ∀ M : Net G, cond M.joint {t} (R 3) (nil _) = den M.joint t y (R 2) (R 3) (nil _) := by
  obtain ⟨K,s,e,b,a⟩ := r.localize64
  exact r.noLinearCollision64 s e b a

/-- Every terminal obstruction requires a genuine universal collision
between two different assignments. -/
theorem Remaining.repeated64 (r : Remaining G R t y) :
    ∃ w ∈ (off (R 2 ∪ R 3) (nil (Fin n))).erase (nil _), ∀ M : Net G,
      den M.joint t y (R 2) (R 3) w = den M.joint t y (R 2) (R 3) (nil _) :=
  r.collision64.resolve_left r.notLinear64

/-- The fixed universal class has at least two members. On a localized
step-1 graph, every A-coordinate that changes in the class is irrelevant
to the treatment conditional P(t | A). -/
theorem Remaining.fixedNontrivial64 (r : Remaining G R t y) :
    let z := nil (Fin n)
    let A := R 2
    let B := R 3
    let S := off (A ∪ B) z
    ∃ K : Graph (Fin n), K.Sub G ∧ DSep K {t} B (A ∪ {y}) ∧
      (¬ DSep K {y} B A) ∧ (¬ DSep K {t} {y} (A ∪ B)) ∧
      ∃ T ⊆ S, z ∈ T ∧ 1 < T.card ∧
      (∀ i ∈ T, ∀ M : Net G, den M.joint t y A B i = den M.joint t y A B z) ∧
      (∀ w ∈ T, ∀ i ∈ A, w i ≠ 0 → DSep K {t} {i} (A.erase i)) ∧
      ∀ M : Net G, ∑ i ∈ T, baseWt M.joint y A B i *
        (cond M.joint {t} B i - den M.joint t y A B z) *
        (cond M.joint {t} ({y} ∪ (A ∪ B)) i - den M.joint t y A B z) = 0 := by
  intro z A B S
  obtain ⟨K,s,e,b,a⟩ := r.localize64
  obtain ⟨T,sub,hz,hd,out,bal⟩ := r.fixedResidue64
  obtain ⟨w,hw,he⟩ := r.repeated64
  have hwT : w ∈ T := by
    by_contra ne
    obtain ⟨M,neq⟩ := out w (mem_sdiff.mpr ⟨(mem_erase.mp hw).2,ne⟩)
    exact neq (he M)
  have nt : z ≠ w := (mem_erase.mp hw).1.symm
  have size : 1 < T.card := by
    have h : {z,w} ⊆ T := by simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨hz,hwT⟩
    have c := card_le_card h
    rw [card_pair nt] at c
    omega
  refine ⟨K,s,e,b,a,T,sub,hz,size,hd,?_,bal⟩
  have ty : t ≠ y := by
    have h := r.bind.disjoint 0 1 (by decide)
    rw [r.bind.treatment,r.bind.outcome] at h
    simpa using h
  have ta : t ∉ A := by
    have h := r.bind.disjoint 0 2 (by decide)
    rwa [r.bind.treatment,disjoint_singleton_left] at h
  have ya : y ∉ A := by
    have h := r.bind.disjoint 1 2 (by decide)
    rwa [r.bind.outcome,disjoint_singleton_left] at h
  have hg := acyclic_subgraph r.dag s
  intro v hv i hi ne
  apply distinguish hg ta hi ne
  intro M
  rw [← denFirst hg ty ya e,← denFirst hg ty ya e]
  exact (hd v hv (M.lift s)).symm

end Outcome


namespace Outcome
open SetTools SetTools.Binary SetTools.Lines Via03.Adjustment
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {t y : ι} {A B : Finset ι} {z : Row ι}

/-- A rational identity on each model's denominator class also holds on
the class of assignments whose denominators agree on every model. -/
theorem fixedClassZero64 (S T : Finset (Row ι)) (sub : T ⊆ S)
    (hd : ∀ i ∈ T, ∀ M : Net G, den M.joint t y A B i = den M.joint t y A B z)
    (out : ∀ i ∈ S \ T, ∃ M : Net G, den M.joint t y A B i ≠ den M.joint t y A B z)
    (f : Row ι → Law ι → ℝ) (law : ∀ i, RatLaw G (f i))
    (zero : ∀ M : Net G,
      ∑ i ∈ S.filter (fun i => den M.joint t y A B i = den M.joint t y A B z), f i M.joint = 0) :
    ∀ M : Net G, ∑ i ∈ T, f i M.joint = 0 := by
  classical
  have det := genMany (S \ T)
    (fun i (M : Net G) => den M.joint t y A B i ≠ den M.joint t y A B z)
    (fun i _ => (denLaw G t y A B i).diff (denLaw G t y A B z)) out
  have gen := (sumRat T f law).diff (RatLaw.const (G := G) 0)
  intro M
  by_contra ne
  obtain ⟨N,p,q⟩ := meet gen det.1 ⟨M,ne⟩ det.2
  have mask : S.filter (fun i => den N.joint t y A B i = den N.joint t y A B z) = T := by
    ext i
    constructor
    · intro hi
      by_contra hn
      exact q i (mem_sdiff.mpr ⟨(mem_filter.mp hi).1,hn⟩) (mem_filter.mp hi).2
    intro hi
    exact mem_filter.mpr ⟨sub hi,hd i hi N⟩
  apply p
  simpa only [mask] using zero N

end

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- The two linear alternatives can be fixed on one universal class with
at least two assignments. This removes accidental numerical collisions
from the paired-model dichotomy. -/
theorem Remaining.fixedLinear64 (r : Remaining G R t y) :
    let z := nil (Fin n)
    let A := R 2
    let B := R 3
    let S := off (A ∪ B) z
    ∃ T ⊆ S, z ∈ T ∧ 1 < T.card ∧
      (∀ i ∈ T, ∀ M : Net G, den M.joint t y A B i = den M.joint t y A B z) ∧
      ((∀ M : Net G, ∑ i ∈ T, Coupled64.massAB M.joint A B i *
        (cond M.joint {t} B i-den M.joint t y A B z) = 0) ∨
       (∀ M : Net G, ∑ i ∈ T, baseWt M.joint y A B i *
        (cond M.joint {t} ({y} ∪ (A ∪ B)) i-den M.joint t y A B z) = 0)) := by
  intro z A B S
  obtain ⟨T,sub,hz,hd,out,_⟩ := r.fixedResidue64
  obtain ⟨w,hw,he⟩ := r.repeated64
  have hwT : w ∈ T := by
    by_contra ne
    obtain ⟨M,neq⟩ := out w (mem_sdiff.mpr ⟨(mem_erase.mp hw).2,ne⟩)
    exact neq (he M)
  have nt : z ≠ w := (mem_erase.mp hw).1.symm
  have size : 1 < T.card := by
    have h : {z,w} ⊆ T := by simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨hz,hwT⟩
    have c := card_le_card h
    rw [card_pair nt] at c
    omega
  refine ⟨T,sub,hz,size,hd,?_⟩
  rcases Coupled64.Remaining.driftDichotomy64 r with drift|response
  · left
    apply fixedClassZero64 S T sub hd out
      (fun i P => Coupled64.massAB P A B i * (cond P {t} B i-den P t y A B z))
    · intro i
      exact ((RatLaw.cond _ _ _ _).mul (RatLaw.cond _ _ _ _)).mul
        ((RatLaw.cond _ _ _ _).sub (denLaw _ _ _ _ _ _))
    exact drift
  right
  apply fixedClassZero64 S T sub hd out
    (fun i P => baseWt P y A B i *
      (cond P {t} ({y} ∪ (A ∪ B)) i-den P t y A B z))
  · intro i
    exact ((RatLaw.cond _ _ _ _).mul ((RatLaw.cond _ _ _ _).mul (RatLaw.cond _ _ _ _))).mul
      ((RatLaw.cond _ _ _ _).sub (denLaw _ _ _ _ _ _))
  exact response

end Outcome


/- Completion. Two independent copies of a model, with the outcomes of both
copies kept, turn the quadratic residue of the pencil identity into a
symmetric product of linear residues. Hence one linear residue vanishes on
every class of every model. On the localized step-1 graph either case gives
a separation which contradicts the choice of that graph. -/
namespace Outcome
namespace Coupled64
open SetTools SetTools.Binary SetTools.Lines Via03.Adjustment Via03.Adjustment.Signed
section
variable {κ : Type} [DecidableEq κ]

/-- A sum which vanishes on every level set of d is orthogonal to functions of d. -/
theorem overClasses64 (S : Finset κ) (d f : κ → ℝ) (h : ℝ → ℝ)
    (e : ∀ z ∈ S, ∑ i ∈ S.filter (fun i => d i = d z), f i = 0) :
    ∑ i ∈ S, f i * h (d i) = 0 := by
  classical
  rw [← sum_fiberwise_of_maps_to (t := S.image d) (g := d)
    (fun i hi => mem_image_of_mem d hi)]
  refine sum_eq_zero fun c hc => ?_
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
  rw [sum_congr rfl (fun i hi => show f i * h (d i) = f i * h (d z) by
    rw [(mem_filter.mp hi).2]),← sum_mul,e z hz,zero_mul]

/-- Without the residues at v only the constant term of the pencil is left. -/
theorem constantTerm64 (S : Finset κ) (w v l d : κ → ℝ) (pd : ∀ i, 0 < d i) (p E : ℝ)
    (id : ∀ x : ℝ, 0 < x →
      ∑ i ∈ S, w i * (x + v i) * (x + l i) / (x + d i) = (x+p)*E)
    (flat : ∀ z ∈ S, ∑ i ∈ S.filter (fun i => d i = d z), w i * (v i - d z) = 0) :
    ∑ i ∈ S, w i = E ∧ ∑ i ∈ S, w i * l i = p * E := by
  have res (z) (hz : z ∈ S) := singleResidue64 S w v l d z hz pd (p*E) E
    (fun x hx => by rw [id x hx]; ring)
  have a : ∑ i ∈ S, (w i * (v i - d i)) * 1 = 0 :=
    overClasses64 S d (fun i => w i * (v i - d i)) (fun _ => 1) (fun z hz => by
      rw [← flat z hz]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2])
  have b (x : ℝ) : ∑ i ∈ S, (w i * (v i-d i) * (l i-d i)) * (1/(x + d i)) = 0 :=
    overClasses64 S d (fun i => w i * (v i-d i)*(l i-d i)) (fun c => 1/(x+c)) (fun z hz => by
      rw [← res z hz]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2])
  have lin (x : ℝ) (hx : 0 < x) :
      x * ∑ i ∈ S, w i + ∑ i ∈ S, w i * l i = (x+p)*E := by
    rw [← id x hx,mul_sum]
    have q : ∑ i ∈ S, w i * (x+v i)*(x+l i)/(x+d i) =
        ∑ i ∈ S, ((x * w i + w i * l i) + (w i*(v i-d i))*1 +
          (w i*(v i-d i)*(l i-d i))*(1/(x+d i))) := by
      refine sum_congr rfl fun i _ => ?_
      have ne : x + d i ≠ 0 := (add_pos hx (pd i)).ne'
      rw [div_eq_iff ne,add_mul,mul_assoc _ (1/(x+d i)),one_div_mul_cancel ne]
      ring
    rw [q]
    simp only [sum_add_distrib]
    rw [a,b x,add_zero,add_zero]
  have u := lin 1 one_pos
  have v := lin 2 two_pos
  constructor <;> linarith

/-- The mixed residue of two copies. -/
theorem cross64 (S : Finset κ) (z z' : κ) (hz : z ∈ S) (hz' : z' ∈ S)
    (w v l d w' v' l' d' : κ → ℝ) (pd : ∀ i, 0 < d i) (pd' : ∀ j, 0 < d' j)
    (res : ∑ i ∈ S.filter (fun i => d i = d z), w i * (v i-d z) * (l i-d z) = 0)
    (res' : ∑ j ∈ S.filter (fun j => d' j = d' z'),
      w' j * (v' j-d' z') * (l' j-d' z') = 0)
    (h : ∀ s : ℝ, 0 < s → ∃ c0 c1 : ℝ, ∀ x : ℝ, 0 < x →
      (∑ p ∈ S ×ˢ S, w p.1 * w' p.2 *
        (x + v p.1 + s*v' p.2) * (x + l p.1 + s*l' p.2) /
        (x + d p.1 + s*d' p.2)) = x*c1+c0) :
    (∑ i ∈ S.filter (fun i => d i = d z), w i * (v i-d z)) *
      (∑ j ∈ S.filter (fun j => d' j = d' z'), w' j * (l' j-d' z')) +
    (∑ i ∈ S.filter (fun i => d i = d z), w i * (l i-d z)) *
      (∑ j ∈ S.filter (fun j => d' j = d' z'), w' j * (v' j-d' z')) = 0 := by
  classical
  let D := S.filter (fun i => d i = d z)
  let E := S.filter (fun j => d' j = d' z')
  let f := fun p : κ × κ => d p.1-d z
  let g := fun p : κ × κ => d' p.2-d' z'
  let I := {s : ℝ | 0 < s ∧ ∀ p ∈ S ×ˢ S,
    f p+s*g p = 0 → f p = 0 ∧ g p = 0}
  have inf : I.Infinite := by
    apply ((infiniteLine.sdiff (Set.finite_singleton 0)).sdiff
      (goodLines (S ×ˢ S) f g)).mono
    intro s hs
    refine ⟨lt_of_le_of_ne hs.1.1.1 (Ne.symm (show s ≠ 0 from hs.1.2)),?_⟩
    exact fun p hp he => by_contra fun n => hs.2 ⟨p,hp,he,n⟩
  obtain ⟨s,hs⟩ := inf.nonempty
  obtain ⟨c0,c1,eq⟩ := h s hs.1
  let dd := fun p : κ × κ => d p.1+s*d' p.2
  let vv := fun p : κ × κ => v p.1+s*v' p.2
  let ll := fun p : κ × κ => l p.1+s*l' p.2
  have k := singleResidue64 (S ×ˢ S) (fun p => w p.1*w' p.2) vv ll dd (z,z')
    (mem_product.mpr ⟨hz,hz'⟩) (fun p => add_pos (pd _) (mul_pos hs.1 (pd' _)))
    c0 c1 (fun x hx => by simpa only [vv,ll,dd,←add_assoc] using eq x hx)
  have mask : (S ×ˢ S).filter (fun p => dd p = dd (z,z')) = D ×ˢ E := by
    ext p
    simp only [mem_filter,mem_product,D,E,dd]
    constructor
    · rintro ⟨⟨i,j⟩,e⟩
      have q := hs.2 p (mem_product.mpr ⟨i,j⟩) (by unfold f g; linarith)
      exact ⟨⟨i,sub_eq_zero.mp q.1⟩,j,sub_eq_zero.mp q.2⟩
    rintro ⟨⟨i,e⟩,j,u⟩
    exact ⟨⟨i,j⟩,by rw [e,u]⟩
  rw [mask,sum_product] at k
  have each (i) (_ : i ∈ D) :
      (∑ j ∈ E, w i*w' j * (vv (i,j)-dd (z,z')) * (ll (i,j)-dd (z,z'))) =
      s * ((w i*(v i-d z)) * (∑ j ∈ E, w' j*(l' j-d' z'))) +
      s * ((w i*(l i-d z)) * (∑ j ∈ E, w' j*(v' j-d' z'))) +
      (w i*(v i-d z)*(l i-d z)) * (∑ j ∈ E, w' j) +
      (s*s*w i) * (∑ j ∈ E, w' j*(v' j-d' z')*(l' j-d' z')) := by
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [vv,ll,dd]
    ring
  rw [sum_congr rfl each,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,← sum_mul,← sum_mul,← sum_mul,← sum_mul,
    show (∑ i ∈ D, w i*(v i-d z)*(l i-d z)) = 0 from res,
    show (∑ j ∈ E, w' j*(v' j-d' z')*(l' j-d' z')) = 0 from res',
    zero_mul,mul_zero,add_zero,add_zero,← mul_add] at k
  exact (mul_eq_zero.mp k).resolve_left hs.1.ne'

end

noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- The two-copy pencil identity with both outcomes kept. -/
theorem Remaining.paired64 (r : Remaining G R t y) (M N : Net G) (s : ℝ) (hs : 0 < s) :
    let z := nil (Fin n)
    let P := M.joint
    let Q := N.joint
    let A := R 2
    let B := R 3
    let U := A ∪ B
    let L := {y} ∪ U
    let S := off U z
    ∃ c : ℝ, ∀ x : ℝ, 0 < x →
    (∑ p ∈ S ×ˢ S, baseWt P y A B p.1 * baseWt Q y A B p.2 *
      (x + cond P {t} B p.1 + s * cond Q {t} B p.2) *
      (x + cond P {t} L p.1 + s * cond Q {t} L p.2) /
      (x + den P t y A B p.1 + s * den Q t y A B p.2)) =
      (x + cond P {t} ∅ z + s * cond Q {t} ∅ z) * c := by
  intro z P Q A B U L S
  have d := Direct.apart_of_binding r.bind
  rw [r.bind.treatment,r.bind.outcome] at d
  have ty : t ≠ y := by simpa using d.ty
  have tb := disjoint_singleton_left.mp d.tb
  have ta := disjoint_singleton_left.mp d.ta
  have ya := disjoint_singleton_left.mp d.ya
  have dt : Disjoint {t} U := disjoint_union_right.mpr ⟨d.ta,d.tb⟩
  refine ⟨(tensor M N).effect t y (zip z z),fun x hx => ?_⟩
  let K := couple M N t hx hs
  let g := x + cond P {t} ∅ z + s * cond Q {t} ∅ z
  have gn : g ≠ 0 := (add_pos (add_pos hx (cp M _ _ _)) (mul_pos hs (cp N _ _ _))).ne'
  have e : (tensor M N).effect t y (zip z z) = estimate K {t} {y} A B (zip z z) := by
    rw [anySpace r K]
    unfold Model.effect
    congr 1
    funext w
    unfold Model.doJoint
    split
    · exact prod_congr rfl fun k hk => by
        have h := (mem_sdiff.mp hk).2
        rw [mem_singleton] at h
        simp only [K,couple,ite_eq_right h]
    rfl
  rw [e,estimate,offPair,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hi,hj⟩ := mem_product.mp hp
  have pc := pairCell M N r.dag r.terminal hx hs ty ta tb ya p.1 p.2
  have ci : cond P {t} ∅ p.1 = cond P {t} ∅ z :=
    Direct.cond_off _ hi dt.symm (disjoint_empty_right _)
  have cj : cond Q {t} ∅ p.2 = cond Q {t} ∅ z :=
    Direct.cond_off _ hj dt.symm (disjoint_empty_right _)
  dsimp only at pc
  rw [pc]
  change _ = g * (massAB P A B p.1 * baseWt Q y A B p.2 *
      (x + cond P {t} B p.1 + s * cond Q {t} B p.2) *
      ((x + cond P {t} L p.1 + s * cond Q {t} L p.2) * cond P {y} A p.1) /
      ((x + cond P {t} ∅ p.1 + s * cond Q {t} ∅ p.2) *
      (x + den P t y A B p.1 + s * den Q t y A B p.2)))
  rw [ci,cj,← mul_div_assoc]
  change _ = _ / (g * _)
  rw [mul_div_mul_left _ _ gn]
  congr 1
  unfold massAB
  rw [show baseWt P y A B p.1 = cond P A B p.1 * (cond P B ∅ p.1 * cond P {y} A p.1) from rfl]
  ring

/-- The linear residue of g on the denominator class of z. -/
def classSum64 (P : Law (Fin n)) (t y : Fin n) (A B : Finset (Fin n))
    (g : Row (Fin n) → ℝ) (z : Row (Fin n)) : ℝ :=
  ∑ i ∈ (off (A ∪ B) (nil _)).filter (fun i => den P t y A B i = den P t y A B z),
    baseWt P y A B i * (g i - den P t y A B z)

/-- One of the two linear residues vanishes on all classes of all models. -/
theorem Remaining.dichotomy64 (r : Remaining G R t y) :
    (∀ M : Net G, ∀ z ∈ off (R 2 ∪ R 3) (nil _),
      classSum64 M.joint t y (R 2) (R 3) (cond M.joint {t} (R 3)) z = 0) ∨
    (∀ M : Net G, ∀ z ∈ off (R 2 ∪ R 3) (nil _),
      classSum64 M.joint t y (R 2) (R 3)
        (cond M.joint {t} ({y} ∪ (R 2 ∪ R 3))) z = 0) := by
  have res (M : Net G) (z) (hz : z ∈ off (R 2 ∪ R 3) (nil _)) :=
    singleResidue64 (off (R 2 ∪ R 3) (nil _)) (baseWt M.joint y (R 2) (R 3))
      (cond M.joint {t} (R 3)) (cond M.joint {t} ({y} ∪ (R 2 ∪ R 3)))
      (den M.joint t y (R 2) (R 3)) z hz (fun _ => den_pos M _)
      (cond M.joint {t} ∅ (nil _) * M.effect t y (nil _)) (M.effect t y (nil _))
      (fun x hx => (r.pencil64 M x hx).trans (by ring))
  have cr (M N : Net G) (z z') (hz : z ∈ off (R 2 ∪ R 3) (nil _))
      (hz' : z' ∈ off (R 2 ∪ R 3) (nil _)) :
      classSum64 M.joint t y (R 2) (R 3) (cond M.joint {t} (R 3)) z *
        classSum64 N.joint t y (R 2) (R 3) (cond N.joint {t} ({y} ∪ (R 2 ∪ R 3))) z' +
      classSum64 M.joint t y (R 2) (R 3) (cond M.joint {t} ({y} ∪ (R 2 ∪ R 3))) z *
        classSum64 N.joint t y (R 2) (R 3) (cond N.joint {t} (R 3)) z' = 0 := by
    unfold classSum64
    apply cross64 _ z z' hz hz' _ _ _ _ _ _ _ _ (fun _ => den_pos M _) (fun _ => den_pos N _)
      (res M z hz) (res N z' hz')
    intro s hs
    obtain ⟨c,e⟩ := Remaining.paired64 r M N s hs
    refine ⟨(cond M.joint {t} ∅ (nil _) + s*cond N.joint {t} ∅ (nil _))*c,c,?_⟩
    intro x hx
    rw [e x hx]
    ring
  by_cases h : ∀ M : Net G, ∀ z ∈ off (R 2 ∪ R 3) (nil _),
      classSum64 M.joint t y (R 2) (R 3)
        (cond M.joint {t} ({y} ∪ (R 2 ∪ R 3))) z = 0
  · exact Or.inr h
  left
  obtain ⟨N,h⟩ := not_forall.mp h
  obtain ⟨z',h⟩ := not_forall.mp h
  obtain ⟨hz',ne⟩ := Classical.not_imp.mp h
  have v0 : classSum64 N.joint t y (R 2) (R 3) (cond N.joint {t} (R 3)) z' = 0 := by
    have c := cr N N z' z' hz' hz'
    rw [mul_comm (classSum64 N.joint t y (R 2) (R 3)
      (cond N.joint {t} ({y} ∪ (R 2 ∪ R 3))) z'),← two_mul] at c
    exact (mul_eq_zero.mp ((mul_eq_zero.mp c).resolve_left two_ne_zero)).resolve_right ne
  intro M z hz
  have c := cr M N z z' hz hz'
  rw [v0,mul_zero,add_zero] at c
  exact (mul_eq_zero.mp c).resolve_right ne

/-- When the residues of P(t | B) vanish, the constant term survives. -/
theorem Remaining.constant64 (r : Remaining G R t y) (M : Net G)
    (h : ∀ z ∈ off (R 2 ∪ R 3) (nil _),
      classSum64 M.joint t y (R 2) (R 3) (cond M.joint {t} (R 3)) z = 0) :
    (∑ i ∈ off (R 2 ∪ R 3) (nil _), baseWt M.joint y (R 2) (R 3) i = M.effect t y (nil _)) ∧
    ∑ i ∈ off (R 2 ∪ R 3) (nil _), baseWt M.joint y (R 2) (R 3) i *
      cond M.joint {t} ({y} ∪ (R 2 ∪ R 3)) i =
        cond M.joint {t} ∅ (nil _) * M.effect t y (nil _) :=
  constantTerm64 _ _ _ _ _ (fun _ => den_pos M _) _ _ (r.pencil64 M) h

end
end Coupled64

theorem cancelA64 {x b m a c : ℝ} (hb : b ≠ 0) :
    x/b*(b/m*(c/a)) = (x/a*c)/m := by
  have e : x/b*(b/m*(c/a)) = (b*b⁻¹)*((x/a*c)/m) := by
    simp only [div_eq_mul_inv]; ring
  rw [e,mul_inv_cancel₀ hb,one_mul]

theorem cancelB64 {x b m a c : ℝ} (hb : b ≠ 0) :
    (x/a*b)/m*(c/b) = (x/a*c)/m := by
  have e : (x/a*b)/m*(c/b) = (b*b⁻¹)*((x/a*c)/m) := by
    simp only [div_eq_mul_inv]; ring
  rw [e,mul_inv_cancel₀ hb,one_mul]

theorem memOff64 {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset ι} {z x : ι → Fin 2} :
    z ∈ off S x ↔ ∀ i ∉ S, z i = x i := by simp [off]

section
open SetTools SetTools.Binary SetTools.Lines Via03.Adjustment
variable {n : ℕ} {K : Graph (Fin n)} {t y : Fin n} {A B J A' W X Y Z : Finset (Fin n)}

theorem collapse64 (M : Net K) (z : Row (Fin n)) (jb : Disjoint J B)
    (ab : Disjoint B (J ∪ A')) (wb : Disjoint B W) (wj : Disjoint J W) (ja : Disjoint J A') :
    ∑ i ∈ off (J ∪ B) z, marg M.joint ((J ∪ A') ∪ B) i / marg M.joint (J ∪ A') i *
      marg M.joint (W ∪ (J ∪ A')) i = marg M.joint (W ∪ A') z := by
  rw [splitSum jb]
  have e (w : Row (Fin n)) : ∑ u ∈ off B w, marg M.joint ((J ∪ A') ∪ B) u /
      marg M.joint (J ∪ A') u * marg M.joint (W ∪ (J ∪ A')) u =
        marg M.joint (W ∪ (J ∪ A')) w := by
    have a (u) (hu : u ∈ off B w) : marg M.joint (J ∪ A') u = marg M.joint (J ∪ A') w :=
      marg_congr _ _ (Adj.agree_off hu ab)
    have b (u) (hu : u ∈ off B w) :
        marg M.joint (W ∪ (J ∪ A')) u = marg M.joint (W ∪ (J ∪ A')) w :=
      marg_congr _ _ (Adj.agree_off hu (disjoint_union_right.mpr ⟨wb,ab⟩))
    rw [sum_congr rfl (fun u hu => by rw [a u hu,b u hu]),← sum_mul,← sum_div,
      union_comm (J ∪ A') B,sumMargSet _ ab.symm.symm,div_self (massPos M _ _),one_mul]
  rw [sum_congr rfl fun w _ => e w,union_left_comm W J A',
    sumMargSet _ (disjoint_union_right.mpr ⟨wj,ja⟩)]

theorem weights64 (hg : Acyclic K) (M : Net K) (z : Row (Fin n))
    (ab : Disjoint (J ∪ A') B) (ja : Disjoint J A') (ta : t ∉ J ∪ A') (tb : t ∉ B)
    (ya : y ∉ J ∪ A') (yb : y ∉ B) (e : DSep K {t} B ((J ∪ A') ∪ {y})) :
    (∑ i ∈ off (J ∪ B) z, baseWt M.joint y (J ∪ A') B i =
      marg M.joint ({y} ∪ A') z / marg M.joint ∅ z) ∧
    (∑ i ∈ off (J ∪ B) z, baseWt M.joint y (J ∪ A') B i *
        cond M.joint {t} ({y} ∪ ((J ∪ A') ∪ B)) i =
      marg M.joint (({t} ∪ {y}) ∪ A') z / marg M.joint ∅ z) := by
  have jb := (disjoint_union_left.mp ab).1
  have tj : t ∉ J := fun h => ta (mem_union_left _ h)
  have yj : y ∉ J := fun h => ya (mem_union_left _ h)
  have w (i) : baseWt M.joint y (J ∪ A') B i =
      (marg M.joint ((J ∪ A') ∪ B) i / marg M.joint (J ∪ A') i *
        marg M.joint ({y} ∪ (J ∪ A')) i) / marg M.joint ∅ z := by
    have o : marg M.joint ∅ i = marg M.joint ∅ z :=
      marg_congr _ _ (fun _ h => (notMem_empty _ h).elim)
    have p := massPos M B i
    have q := massPos M (J ∪ A') i
    have q0 := massPos M ∅ z
    rw [baseWt,cond,cond,cond,union_empty,o]
    exact cancelA64 p
  constructor
  · rw [sum_congr rfl fun i _ => w i,← sum_div,
      collapse64 M z jb ab.symm (disjoint_singleton_right.mpr yb)
        (disjoint_singleton_right.mpr yj) ja]
  have v (i) : baseWt M.joint y (J ∪ A') B i *
        cond M.joint {t} ({y} ∪ ((J ∪ A') ∪ B)) i =
      (marg M.joint ((J ∪ A') ∪ B) i / marg M.joint (J ∪ A') i *
        marg M.joint (({t} ∪ {y}) ∪ (J ∪ A')) i) / marg M.joint ∅ z := by
    have k := markov hg M e i
    rw [show B ∪ ((J ∪ A') ∪ {y}) = {y} ∪ ((J ∪ A') ∪ B) by
        rw [union_comm (J ∪ A') B,union_comm (J ∪ A') {y},union_left_comm],
      union_comm (J ∪ A') {y}] at k
    have p := massPos M ({y} ∪ (J ∪ A')) i
    have q := massPos M (J ∪ A') i
    have q0 := massPos M ∅ z
    rw [w,k,cond,← union_assoc {t} {y}]
    exact cancelB64 p
  rw [sum_congr rfl fun i _ => v i,← sum_div,
    collapse64 M z jb ab.symm
      (disjoint_union_right.mpr ⟨disjoint_singleton_right.mpr tb,disjoint_singleton_right.mpr yb⟩)
      (disjoint_union_right.mpr ⟨disjoint_singleton_right.mpr tj,disjoint_singleton_right.mpr yj⟩) ja]

/-- Composition of separations from one vertex. -/
theorem both64 (hg : Acyclic K) (h : DSep K {t} X Z) (k : DSep K {t} Y Z) :
    DSep K {t} (X ∪ Y) Z := by
  have single {S : Finset (Fin n)} (h : DSep K {t} S Z) {v} (hv : v ∈ S) (M : Net K) :
      cross M.joint Z t v = 0 := by
    have q := markov hg M (sepPart h (singleton_subset_iff.mpr hv)) (nil _)
    rw [cond,cond,div_eq_div_iff (massPos M _ _) (massPos M _ _),
      singleton_union,singleton_union,singleton_union] at q
    rw [cross,sub_eq_zero]
    exact q
  apply complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  exact (mem_union.mp hj).elim (fun a => single h a M) (fun a => single k a M)

/-- With T separated from B given A and Y, it is enough to separate T and Y by A. -/
theorem close64 (hg : Acyclic K) (ty : t ≠ y) (tb : t ∉ B) (ya : y ∉ A) (yb : y ∉ B)
    (ab : Disjoint A B) (h : DSep K {t} {y} A) (e : DSep K {t} B (A ∪ {y})) :
    DSep K {t} {y} (A ∪ B) := by
  have j : DSep K {t} ({y} ∪ B) A := by
    apply condComplete hg (by simp [ty,tb])
      (disjoint_union_left.mpr ⟨disjoint_singleton_left.mpr ya,ab.symm⟩)
    intro M
    rw [union_comm {y} B,union_assoc,union_comm {y} A,markov hg M e,union_comm A {y},
      markov hg M h]
  have m := sepMove j (mem_union_left _ (mem_singleton_self y))
  rwa [singleton_union,erase_insert yb,union_comm] at m

/-- The outcome residues force a separation of T and Y by A. -/
theorem outcomeSide64 (hg : Acyclic K) (ty : t ≠ y) (ta : t ∉ A) (tb : t ∉ B)
    (ya : y ∉ A) (yb : y ∉ B) (ab : Disjoint A B) (e : DSep K {t} B (A ∪ {y}))
    (hL : ∀ M : Net K, Coupled64.classSum64 M.joint t y A B
      (cond M.joint {t} ({y} ∪ (A ∪ B))) (nil _) = 0) :
    DSep K {t} {y} A := by
  classical
  obtain ⟨C,hC,least⟩ := exists_min_image
    (A.powerset.filter fun C => DSep K {t} (A \ C) C) card
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,by
      rw [_root_.sdiff_self]; exact sepEmpty K _ _⟩⟩
  obtain ⟨sub,sep⟩ := mem_filter.mp hC
  rw [mem_powerset] at sub
  have ja : Disjoint (A \ C) C := sdiff_disjoint
  have eA : (A \ C) ∪ C = A := sdiff_union_of_subset sub
  have tc : t ∉ C := fun h => ta (sub h)
  have full (M : Net K) (i) : cond M.joint {t} A i = cond M.joint {t} C i := by
    have q := markov hg M sep i
    rwa [eA] at q
  have needed (i) (hi : i ∈ C) : ¬ DSep K {t} {i} (C.erase i) := by
    intro h
    have se : C.erase i ⊆ A := (erase_subset _ _).trans sub
    have k : DSep K {t} (A \ C.erase i) (C.erase i) := by
      apply condComplete hg (fun m => ta (mem_sdiff.mp m).1) sdiff_disjoint
      intro M
      rw [sdiff_union_of_subset se,full M]
      have q := markov hg M h (nil _)
      rwa [singleton_union,insert_erase hi] at q
    have c := least (C.erase i) (mem_filter.mpr ⟨mem_powerset.mpr se,k⟩)
    exact absurd (card_erase_lt_of_mem hi) (not_lt.mpr c)
  let S := off (A ∪ B) (nil (Fin n))
  let T := S.filter fun i => ∀ M : Net K, den M.joint t y A B i = den M.joint t y A B (nil _)
  have cls : T = off ((A \ C) ∪ B) (nil _) := by
    ext i
    constructor
    · intro h
      obtain ⟨hs,h⟩ := mem_filter.mp h
      refine memOff64.mpr fun k hk => ?_
      by_cases ka : k ∈ C
      · by_contra ne
        exact needed k ka (distinguish hg tc ka ne fun M => by
          rw [← full M,← full M,← denFirst hg ty ya e,← denFirst hg ty ya e]
          exact (h M).symm)
      refine memOff64.mp hs k fun m => hk ?_
      exact (mem_union.mp m).elim (fun u => mem_union_left _ (mem_sdiff.mpr ⟨u,ka⟩))
        (mem_union_right _)
    intro hi
    refine mem_filter.mpr ⟨memOff64.mpr fun k hk =>
      memOff64.mp hi k fun m => hk ?_,fun M => ?_⟩
    · exact (mem_union.mp m).elim (fun u => mem_union_left _ (mem_sdiff.mp u).1)
        (mem_union_right _)
    rw [denFirst hg ty ya e,denFirst hg ty ya e,full,full]
    exact Direct.cond_off _ hi
      (disjoint_singleton_right.mpr fun m => (mem_union.mp m).elim
        (fun u => ta (mem_sdiff.mp u).1) tb)
      (disjoint_union_left.mpr ⟨ja,disjoint_of_subset_right sub ab.symm⟩)
  have zero := fixedClassZero64 (G := K) (t := t) (y := y) (A := A) (B := B) (z := nil _)
    S T (filter_subset _ _) (fun i hi => (mem_filter.mp hi).2)
    (fun i hi => not_forall.mp fun h => (mem_sdiff.mp hi).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩))
    (fun i P => baseWt P y A B i *
      (cond P {t} ({y} ∪ (A ∪ B)) i - den P t y A B (nil _)))
    (fun i => ((RatLaw.cond _ _ _ _).mul ((RatLaw.cond _ _ _ _).mul (RatLaw.cond _ _ _ _))).mul
      ((RatLaw.cond _ _ _ _).sub (denLaw _ _ _ _ _ _))) hL
  have sy : DSep K {t} {y} C := by
    apply condComplete hg (by simp [ty]) (disjoint_singleton_left.mpr fun h => ya (sub h))
    intro M
    have q := zero M
    obtain ⟨u,v⟩ := weights64 (t := t) (y := y) (B := B) hg M (nil _)
      (by rw [eA]; exact ab) ja (by rwa [eA]) tb (by rwa [eA]) yb (by rwa [eA])
    rw [eA] at u v
    simp only [cls,mul_sub,sum_sub_distrib,← sum_mul] at q
    rw [u,v,denFirst hg ty ya e,full M] at q
    have m0 := massPos M ∅ (nil _)
    have m1 := massPos M ({y} ∪ C) (nil _)
    generalize cond M.joint {t} C (nil _) = c at q ⊢
    rw [cond,← union_assoc,div_eq_iff m1]
    rw [div_mul_eq_mul_div,← sub_div] at q
    have k := (div_eq_zero_iff.mp q).resolve_right m0
    linarith
  have m := sepMove (both64 hg sy sep) (mem_union_left _ (mem_singleton_self y))
  rwa [singleton_union,erase_insert (fun h => ya (mem_sdiff.mp h).1),eA] at m

theorem apart64 (h : DSep K {t} X ∅) {i : Fin n} (a : i ∈ ancestors K {t})
    (b : i ∈ ancestors K X) : False := by
  obtain ⟨P,p,q,k⟩ := ofSep h
  rw [union_empty] at k
  have go (S : Finset (Fin n)) (low : S ⊆ {t} ∪ X) (c : Prop)
      (base : ∀ j ∈ S, (P j ↔ c)) (j) (hj : j ∈ ancestors K S) : P j ↔ c := by
    obtain ⟨w,hw,path⟩ := anc_iff_reaches.mp hj
    clear hj
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact base _ hw
    | @head u v e path ih =>
      have hv : v ∈ ancestors K ({t} ∪ X) := anc_iff_reaches.mpr ⟨w,low hw,path⟩
      exact (k v hv u (mem_insert_of_mem e) v (mem_insert_self _ _)
        (notMem_empty _) (notMem_empty _)).trans ih
  have u := (go {t} subset_union_left True
    (fun j hj => iff_true_intro (p j hj (notMem_empty _))) i a).mpr trivial
  exact (go X subset_union_right False
    (fun j hj => iff_false_intro (q j hj (notMem_empty _))) i b).mp u

theorem disjointAnc64 (no : ∀ i ∈ ancestors K {t}, i ∉ ancestors K X) : DSep K {t} X ∅ := by
  apply paintSep (L := ancestors K ({t} ∪ X)) _ (by rw [union_empty])
  refine ⟨fun i => i ∈ ancestors K {t},fun i hi _ => ancSelf _ _ hi,
    fun j hj _ h => no j h (ancSelf _ _ hj),?_⟩
  intro k hk i hi j hj _ _
  by_cases c : k ∈ ancestors K {t}
  · exact iff_of_true (closedAnc K _ c hi) (closedAnc K _ c hj)
  have kx : k ∈ ancestors K X := by
    obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hk
    rcases mem_union.mp hw with h|h
    · exact (c (anc_iff_reaches.mpr ⟨w,h,p⟩)).elim
    exact anc_iff_reaches.mpr ⟨w,h,p⟩
  exact iff_of_false (fun h => no i h (closedAnc K _ kx hi))
    (fun h => no j h (closedAnc K _ kx hj))

theorem avoidAnc64 {i : Fin n} (a : i ∈ ancestors K W) (ni : i ∉ ancestors K {y}) :
    i ∈ ancestors (under K {y}) W := by
  obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp a
  clear a
  revert ni
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ => ancSelf _ _ hw
  | @head u v e p ih =>
    intro ni
    have uy : u ∉ ({y} : Finset (Fin n)) := fun h => ni (ancSelf _ _ h)
    exact paClosed _ _ (ih fun h => ni (paClosed _ _ h e)) (mem_sdiff.mpr ⟨e,uy⟩)

/-- A maximum principle: P(t | B) averages P(t | A), so its residue on the
class with the largest value can vanish only when P(t | A) is constant. -/
theorem maximum64 (hg : Acyclic K) (ty : t ≠ y) (ta : t ∉ A) (tb : t ∉ B)
    (ya : y ∉ A) (ab : Disjoint A B) (e : DSep K {t} B (A ∪ {y})) (f : DSep K {t} B A)
    (hV : ∀ M : Net K, ∀ z ∈ off (A ∪ B) (nil _),
      Coupled64.classSum64 M.joint t y A B (cond M.joint {t} B) z = 0) :
    DSep K {t} A ∅ := by
  apply condComplete hg ta (disjoint_empty_right _)
  intro M
  rw [union_empty]
  let g := cond M.joint {t} A
  let S := off (A ∪ B) (nil (Fin n))
  have dn (i) : den M.joint t y A B i = g i := denFirst hg ty ya e M i
  have ab' (i) : cond M.joint {t} (A ∪ B) i = g i := by
    rw [union_comm]
    exact markov hg M f i
  obtain ⟨z,hz,mx⟩ := exists_max_image S g ⟨nil _,by simp [S,off]⟩
  have dt : Disjoint A {t} := disjoint_singleton_right.mpr ta
  have avg (i) : ∑ w ∈ off A i, cond M.joint A B w * g w = cond M.joint {t} B i := by
    rw [← Adj.total_set M.joint dt ab i (fun _ _ => Adj.joint_pos M _ _)]
    exact sum_congr rfl fun w _ => by rw [ab']
  have inS (i) (hi : i ∈ S) (w) (hw : w ∈ off A i) : w ∈ S :=
    memOff64.mpr fun k hk =>
      (memOff64.mp hw k (fun h => hk (mem_union_left _ h))).trans (memOff64.mp hi k hk)
  have le (i) (hi : i ∈ S) : cond M.joint {t} B i ≤ g z := by
    rw [← avg i]
    calc
      _ ≤ ∑ w ∈ off A i, cond M.joint A B w * g z :=
        sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (mx w (inS i hi w hw)) (cp M _ _ _).le
      _ = g z := by rw [← sum_mul,Adj.normalized M ab i,one_mul]
  have top : cond M.joint {t} B z = g z := by
    have c := hV M z hz
    unfold Coupled64.classSum64 at c
    have k := (sum_eq_zero_iff_of_nonpos (fun i hi =>
      mul_nonpos_of_nonneg_of_nonpos (wt_pos M i).le
        (by rw [dn]; exact sub_nonpos.mpr (le i (mem_filter.mp hi).1)))).mp c z
      (mem_filter.mpr ⟨hz,rfl⟩)
    have h := (mul_eq_zero.mp k).resolve_left (wt_pos M z).ne'
    rw [dn] at h
    exact sub_eq_zero.mp h
  have flat (w) (hw : w ∈ off A z) : g w = g z := by
    have u : ∑ w ∈ off A z, cond M.joint A B w * (g w - g z) = 0 := by
      simp only [mul_sub,sum_sub_distrib]
      rw [avg z,← sum_mul,Adj.normalized M ab z,one_mul,top,sub_self]
    have k := (sum_eq_zero_iff_of_nonpos (fun w hw =>
      mul_nonpos_of_nonneg_of_nonpos (cp M _ _ _).le
        (sub_nonpos.mpr (mx w (inS z hz w hw))))).mp u w hw
    exact sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_left (cp M _ _ _).ne')
  have any (w) (hw : w ∈ off A (nil _)) : cond M.joint {t} A w = g z := by
    let v : Row (Fin n) := fun i => if i ∈ A then w i else z i
    rw [← flat v (memOff64.mpr fun i hi => by simp [v,hi])]
    apply cond_congr
    intro i hi
    rcases mem_union.mp hi with h|h
    · obtain rfl := mem_singleton.mp h
      have a := memOff64.mp hw _ ta
      have b := memOff64.mp hz i (by simp [ta,tb])
      simp only [v,ite_eq_right ta]
      rw [a,b]
    simp [v,h]
  have tot := Adj.total_set M.joint dt (disjoint_empty_right A) (nil _)
    (fun _ _ => Adj.joint_pos M _ _)
  simp only [union_empty] at tot
  rw [← tot,any (nil _) (by simp [off]),
    sum_congr rfl (fun w hw => congrArg (_ * ·) (any w hw)),
    ← sum_mul,Adj.normalized M (disjoint_empty_right _),one_mul]

/-- The treatment residues, with the constant term, force the same separation. -/
theorem treatmentSide64 (hg : Acyclic K) (ty : t ≠ y) (ta : t ∉ A) (tb : t ∉ B)
    (ya : y ∉ A) (yb : y ∉ B) (ab : Disjoint A B) (e : DSep K {t} B (A ∪ {y}))
    (hV : ∀ M : Net K, ∀ z ∈ off (A ∪ B) (nil _),
      Coupled64.classSum64 M.joint t y A B (cond M.joint {t} B) z = 0)
    (hc : ∀ M : Net K, ∃ E : ℝ,
      (∑ i ∈ off (A ∪ B) (nil _), baseWt M.joint y A B i = E) ∧
      ∑ i ∈ off (A ∪ B) (nil _), baseWt M.joint y A B i *
        cond M.joint {t} ({y} ∪ (A ∪ B)) i = cond M.joint {t} ∅ (nil _) * E) :
    DSep K {t} {y} A := by
  have hy : DSep K {t} {y} ∅ := by
    apply condComplete hg (by simp [ty]) (disjoint_empty_right _)
    intro M
    obtain ⟨E,a,b⟩ := hc M
    obtain ⟨u,v⟩ := weights64 (t := t) (y := y) (B := B) (J := A) (A' := ∅) hg M (nil _)
      (by rwa [union_empty]) (disjoint_empty_right _) (by rwa [union_empty]) tb
      (by rwa [union_empty]) yb (by rwa [union_empty])
    simp only [union_empty] at u v
    rw [u] at a
    rw [v,← a] at b
    have m0 := massPos M ∅ (nil _)
    have m1 := massPos M {y} (nil _)
    generalize cond M.joint {t} ∅ (nil _) = c at b ⊢
    rw [union_empty,cond,div_eq_iff m1]
    rw [← mul_div_assoc,div_left_inj₀ m0] at b
    exact b
  let H := under K {y}
  have hs : H.Sub K := fun _ => sdiff_subset
  have hh : Acyclic H := acyclic_subgraph hg hs
  have e' : DSep H {t} B (A ∪ {y}) :=
    condComplete hh tb (disjoint_union_right.mpr ⟨ab.symm,disjoint_singleton_right.mpr yb⟩)
      fun M => markov hg (M.lift hs) e _
  have f : DSep H {t} B A := by
    obtain ⟨P,p,q,k⟩ := ofSep e'
    have ny (i) (hi : i ∈ ancestors H ({t} ∪ B ∪ A)) : i ≠ y := by
      rintro rfl
      obtain ⟨w,hw,path⟩ := anc_iff_reaches.mp hi
      rcases path.cases_head with h|⟨j,hj,_⟩
      · rw [← h] at hw
        simp only [mem_union,mem_singleton] at hw
        exact hw.elim (fun a => a.elim (fun b => ty b.symm) yb) ya
      exact (mem_sdiff.mp hj).2 (mem_singleton_self _)
    have lift {i : Fin n} (a : i ∉ A) (b : i ≠ y) : i ∉ A ∪ {y} := by simp [a,b]
    have self {i : Fin n} (hi : i ∈ {t} ∪ B ∪ A) := ny i (ancSelf _ _ hi)
    refine paintSep (L := ancestors H ({t} ∪ B ∪ A)) ⟨P,
      fun i hi ni => p i hi (lift ni (self (mem_union_left _ (mem_union_left _ hi)))),
      fun j hj nj => q j hj (lift nj (self (mem_union_left _ (mem_union_right _ hj)))),?_⟩
      Subset.rfl
    intro l hl i hi j hj ni nj
    have cl := closedAnc H _ hl
    exact k l (ancMon ((union_subset_union Subset.rfl subset_union_left).trans (ancSelf _ _)) hl)
      i hi j hj (lift ni (ny i (cl hi))) (lift nj (ny j (cl hj)))
  have ha : DSep H {t} A ∅ := maximum64 hh ty ta tb ya ab e' f
    fun M z hz => hV (M.lift hs) z hz
  have hA : DSep K {t} A ∅ := by
    apply disjointAnc64
    intro i a b
    have ni : i ∉ ancestors K {y} := fun c => apart64 hy a c
    exact apart64 ha (avoidAnc64 a ni) (avoidAnc64 b ni)
  have m := sepMove (both64 hg hy hA) (mem_union_left _ (mem_singleton_self y))
  rwa [singleton_union,erase_insert ya,union_empty] at m

/-- No terminal obstruction remains. -/
theorem Remaining.impossible64 {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    (r : Remaining G R t y) : False := by
  obtain ⟨K,s,e,_,a⟩ := r.localize64
  have d := Direct.apart_of_binding r.bind
  rw [r.bind.treatment,r.bind.outcome] at d
  have ty : t ≠ y := by simpa using d.ty
  have ta := disjoint_singleton_left.mp d.ta
  have tb := disjoint_singleton_left.mp d.tb
  have ya := disjoint_singleton_left.mp d.ya
  have yb := disjoint_singleton_left.mp d.yb
  have hg := acyclic_subgraph r.dag s
  apply a
  apply close64 hg ty tb ya yb d.ab _ e
  rcases Coupled64.Remaining.dichotomy64 r with h|h
  · exact treatmentSide64 hg ty ta tb ya yb d.ab e (fun M z hz => h (M.lift s) z hz)
      fun M => ⟨_,Coupled64.Remaining.constant64 r (M.lift s) (h (M.lift s))⟩
  exact outcomeSide64 hg ty ta tb ya yb d.ab e
    fun M => h (M.lift s) (nil _) (by simp [off])

end
end Outcome

/-- **Necessity for sets.** If the bound formula of Shape64 identifies the
effect, then after removals the criterion or one of the steps holds. -/
theorem necessary : Formula.SetNecessary F H := by
  apply Outcome.necessary_of_remaining
  intro m K S a b r
  exact r.impossible64

end IdTheory.Discovered.Shape64

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape64.F IdTheory.Discovered.Shape64.H :=
  IdTheory.Discovered.Shape64.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape64.F IdTheory.Discovered.Shape64.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape64.necessary

#print axioms IdTheory.Discovered.Shape64.necessary
