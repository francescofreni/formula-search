import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia

namespace IdTheory.Discovered.Shape65

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) (P(t | a, y) P(y | a, b)) / ((sum_{y} P(t | a, y) P(y | a, b)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.div (.mul (.prob 0 {1, 2}) (.prob 1 {2, 3})) (.sum {1} (.mul (.prob 0 {1, 2}) (.prob 1 {2, 3})))))))

/-- The criterion: ((({T} ⊥ {Y} | {A} in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {} in G)) ∧ ¬(T ∈ An(Y) in G)) ∨ (({T} ⊥ {Y} | {A} in G) ∧ ({T} ⊥ {Y} | {B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {B} | {A, Y} in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {T, B} in G)) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({B} ⊥ {Y} | {A} in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({T} ⊥ {Y} | {A} in G[under T]) ∧ ¬(T ∈ An(A) in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.and (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [3] [])) (.not (.anc ⟨[], []⟩ 0 1)))) (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.and (.dsep ⟨[], []⟩ [0] [1] [3]) (.dsep ⟨[], [0]⟩ [0] [1] []))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [0, 3])) (.dsep ⟨[], [0]⟩ [0] [1] []))) (.and (.dsep ⟨[], []⟩ [3] [1] [2]) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2]) (.not (.anc ⟨[], []⟩ 0 2))))))))

/-- When a variable `C` may be removed, from A: ((({T} ⊥ {C} | {A, Y} in G) ∧ ({Y} ⊥ {C} | {B, A} in G)) ∨ (({B} ⊥ {C} | {A, Y} in G) ∧ ({Y} ⊥ {C} | {A, T} in G))); from B: (({Y} ⊥ {C} | {B, A} in G) ∧ (({A} ⊥ {C} | {B} in G) ∨ ({T} ⊥ {C} | {B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 1]) (.dsep ⟨[], []⟩ [1] [4] [3, 2])) (.and (.dsep ⟨[], []⟩ [3] [4] [2, 1]) (.dsep ⟨[], []⟩ [1] [4] [2, 0]))), (.and (.dsep ⟨[], []⟩ [1] [4] [3, 2]) (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3])))]

/-- A step to Σ_{a, b} P(a | b) P(b | t) P(y | a, b, t): ({T} ⊥ {B} | {A, Y} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [0] [3] [2, 1])

/-- Its criterion: ((({Y} ⊥ {T} | {} in G[under T]) ∧ ({A} ⊥ {T} | {B} in G)) ∨ (({Y} ⊥ {T} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {B, T} in G)) ∨ (({Y} ⊥ {T} | {A, B} in G[under T]) ∧ (({A} ⊥ {T} | {B} in G) ∨ (¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[bar T]))) ∧ ({B} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {T} | {A, B} in G[under T]) ∧ (({A} ⊥ {T} | {B} in G) ∨ (¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[bar T]))) ∧ ({Y} ⊥ {B} | {T} in G[bar T]))). -/
def C_1 : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] []) (.dsep ⟨[], []⟩ [2] [0] [3])) (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] []) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] [2, 3]) (.and (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[0], []⟩ [2] [0] [3]))) (.dsep ⟨[], [0]⟩ [3] [0] []))) (.and (.dsep ⟨[], [0]⟩ [1] [0] [2, 3]) (.and (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[0], []⟩ [2] [0] [3]))) (.dsep ⟨[0], []⟩ [1] [3] [0]))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])))))]

/-- A step to the effect: ({T} ⊥ {Y} | {A, B} in G[under T]). -/
def W_1_1 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_1_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: ((¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(C) in G)) ∨ ({C} ⊥ {T} | {A, B} in G) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {B} in G[bar T]) ∧ ({C} ⊥ {T} | {B} in G[under T])) ∨ (({C} ⊥ {Y} | {A, B} in G[bar T]) ∧ (({A} ⊥ {C} | {B} in G) ∨ ({T} ⊥ {C} | {B} in G)))). -/
def D_1_1 : Fin 2 → Crit 5 := ![(.or (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 4)))) (.or (.dsep ⟨[], []⟩ [4] [0] [2, 3]) (.dsep ⟨[0], []⟩ [4] [1] [2, 3]))), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.and (.dsep ⟨[0], []⟩ [2] [4] [3]) (.dsep ⟨[], [0]⟩ [4] [0] [3]))) (.and (.dsep ⟨[0], []⟩ [4] [1] [2, 3]) (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3]))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_1.sets
    (GraphCond.viaWhole W_1_1 ![[0], [1], [2], [3]] (C_1_1.pruned D_1_1))) D_1

/-- A step to Σ_{a, b} P(a | b) P(b | t) P(y | a, t): ({Y} ⊥ {B} | {A} in G). -/
def W_2 : Crit 4 := (.dsep ⟨[], []⟩ [1] [3] [2])

/-- Its criterion: ((({Y} ⊥ {A} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({A} ⊥ {T} | {B} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {T} | {A} in G[under T]) ∧ ({A} ⊥ {T} | {} in G[bar T]) ∧ ({A} ⊥ {B} | {} in G)) ∨ (({Y} ⊥ {T} | {A} in G[under T]) ∧ ({A} ⊥ {T} | {} in G[bar T]) ∧ ({B} ⊥ {T} | {} in G))). -/
def C_2 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [2] [0] [3]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] [2]) (.and (.dsep ⟨[0], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.and (.dsep ⟨[], [0]⟩ [1] [0] [2]) (.and (.dsep ⟨[0], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [3] [0] []))))))

/-- Its removals: (({Y} ⊥ {C} | {T, A} in G) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A} in G))); (({A} ⊥ {C} | {B} in G) ∨ ({T} ⊥ {C} | {B} in G)). -/
def D_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [0, 2]) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2]))), (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3]))]

/-- A step to Σ_{a, b} P(a | b) P(b | t) P(y | a): ({Y} ⊥ {T} | {A} in G). -/
def W_2_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({B} ⊥ {A} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(Y) in G[bar B]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ (B ∈ An(A) in G) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {A} | {} in G[under B]) ∧ ({A} ⊥ {Y} | {} in G[under A]))). -/
def C_2_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [3] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [3] [2] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[3], []⟩ 0 1)) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.anc ⟨[], []⟩ 3 2) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.and (.dsep ⟨[], [3]⟩ [3] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] []))))))))))

/-- Its removals: (({B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {A} in G)); (({A} ⊥ {C} | {B} in G) ∨ ({T} ⊥ {C} | {B} in G)). -/
def D_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [2])), (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3]))]

/-- A step to Σ_{a} P(a | t) P(y | a): ({A} ⊥ {T} | {B} in G). -/
def W_2_1_1 : Crit 4 := (.dsep ⟨[], []⟩ [2] [0] [3])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C_2_1_1 : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- Its removals: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D_2_1_1 : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_2_1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2_1.sets
    (GraphCond.viaWhole W_2_1_1 ![[0], [1], [2]] (C_2_1_1.pruned D_2_1_1))) D_2_1

/-- A step to the effect: P(y | a, do(t)) averaged: ({T} ⊥ {Y} | {A} in G[under T]). -/
def W_2_2 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2])

/-- Its criterion: ¬(A ∈ An(A) in G). -/
def C_2_2 : Crit 4 := (.not (.anc ⟨[], []⟩ 2 2))

/-- Its removals: ((({C} ⊥ {B} | {A} in G) ∧ (¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A} in G[bar T])); (({A} ⊥ {C} | {B} in G) ∨ ({T} ⊥ {C} | {B} in G)). -/
def D_2_2 : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [4] [3] [2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2])), (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2.sets
    (GraphCond.or (GraphCond.viaWhole W_2_1 ![[0], [1], [2], [3]] H_2_1)
    (GraphCond.viaWhole W_2_2 ![[0], [1], [2], [3]] (C_2_2.pruned D_2_2)))) D_2

/-- A step to Σ_{a, b} P(a | b) P(b | t) P(y | a, b): ({T} ⊥ {Y} | {A} in G). -/
def W_3 : Crit 4 := (.dsep ⟨[], []⟩ [0] [1] [2])

/-- Its criterion: (¬(T ∈ An(Y) in G) ∧ ¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_3 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3))))

/-- Its removals: true; (({T} ⊥ {C} | {B} in G) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G))). -/
def D_3 : Fin 2 → Crit 5 := ![.tt, (.or (.dsep ⟨[], []⟩ [0] [4] [3]) (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])))]

/-- A step to Σ_{a, b} P(a | b) P(b | t) P(y | a, b, t): ({T} ⊥ {Y} | {A, B} in G). -/
def W_3_1 : Crit 4 := (.dsep ⟨[], []⟩ [0] [1] [2, 3])

/-- Its criterion: ((({Y} ⊥ {T} | {} in G[under T]) ∧ ({A} ⊥ {T} | {B} in G)) ∨ (({Y} ⊥ {T} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {B, T} in G)) ∨ (({Y} ⊥ {T} | {A, B} in G[under T]) ∧ (({A} ⊥ {T} | {B} in G) ∨ (¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[bar T]))) ∧ ({B} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {T} | {A, B} in G[under T]) ∧ (({A} ⊥ {T} | {B} in G) ∨ (¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[bar T]))) ∧ ({Y} ⊥ {B} | {T} in G[bar T]))). -/
def C_3_1 : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] []) (.dsep ⟨[], []⟩ [2] [0] [3])) (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] []) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] [2, 3]) (.and (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[0], []⟩ [2] [0] [3]))) (.dsep ⟨[], [0]⟩ [3] [0] []))) (.and (.dsep ⟨[], [0]⟩ [1] [0] [2, 3]) (.and (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[0], []⟩ [2] [0] [3]))) (.dsep ⟨[0], []⟩ [1] [3] [0]))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_3_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])))))]

/-- A step to the effect: ({T} ⊥ {Y} | {A, B} in G[under T]). -/
def W_3_1_1 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_3_1_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: ((¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(C) in G)) ∨ ({C} ⊥ {T} | {A, B} in G) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {B} in G[bar T]) ∧ ({C} ⊥ {T} | {B} in G[under T])) ∨ (({C} ⊥ {Y} | {A, B} in G[bar T]) ∧ (({A} ⊥ {C} | {B} in G) ∨ ({T} ⊥ {C} | {B} in G)))). -/
def D_3_1_1 : Fin 2 → Crit 5 := ![(.or (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 4)))) (.or (.dsep ⟨[], []⟩ [4] [0] [2, 3]) (.dsep ⟨[0], []⟩ [4] [1] [2, 3]))), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.and (.dsep ⟨[0], []⟩ [2] [4] [3]) (.dsep ⟨[], [0]⟩ [4] [0] [3]))) (.and (.dsep ⟨[0], []⟩ [4] [1] [2, 3]) (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3]))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_3_1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_3_1.sets
    (GraphCond.viaWhole W_3_1_1 ![[0], [1], [2], [3]] (C_3_1_1.pruned D_3_1_1))) D_3_1

/-- A step to Σ_{a} P(a | t) P(y | a): ({A} ⊥ {T} | {B} in G). -/
def W_3_2 : Crit 4 := (.dsep ⟨[], []⟩ [2] [0] [3])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C_3_2 : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- Its removals: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D_3_2 : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_3 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_3.sets
    (GraphCond.or (GraphCond.viaWhole W_3_1 ![[0], [1], [2], [3]] H_3_1)
    (GraphCond.viaWhole W_3_2 ![[0], [1], [2, 3]] (C_3_2.pruned D_3_2)))) D_3

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] H_1)
    (GraphCond.or (GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] H_2)
    (GraphCond.viaWhole W_3 ![[0], [1], [2], [3]] H_3)))) D
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

namespace Two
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
theorem iterate_subset {ι : Type*} [DecidableEq ι]
    {f g : Finset ι → Finset ι} (step : ∀ {S U}, S ⊆ U → f S ⊆ g U)
    (S : Finset ι) (n : ℕ) : f^[n] S ⊆ g^[n] S := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact step ih

-- Deleting edges can only shrink the ancestral set and moral reachability.
theorem dsep_of_subgraph {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G H : Graph ι} (hGH : G.Sub H) {X Y Z : Finset ι} (h : DSep H X Y Z) :
    DSep G X Y Z := by
  have ha (S : Finset ι) : ancestors G S ⊆ ancestors H S := by
    unfold ancestors
    apply iterate_subset
    intro U W hUW j hj
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hj ⊢
    rcases hj with hj | ⟨i, hi, hj⟩
    · exact Or.inl (hUW hj)
    · exact Or.inr ⟨i, hUW hi, hGH i hj⟩
  have reach (S U : Finset ι) :
      (addNeighbours G (ancestors G S) Z)^[Fintype.card ι] U ⊆
        (addNeighbours H (ancestors H S) Z)^[Fintype.card ι] U := by
    apply iterate_subset
    intro R R' hRR' j hj
    simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj ⊢
    rcases hj with hj | ⟨hjZ, i, hiR, hi, hj, hadj⟩
    · exact Or.inl (hRR' hj)
    · refine Or.inr ⟨hjZ, i, hRR' hiR, ha S hi, ha S hj, ?_⟩
      rcases hadj with hj | hi | ⟨c, hc, hi, hj⟩
      · exact Or.inl (hGH i hj)
      · exact Or.inr (Or.inl (hGH j hi))
      · exact Or.inr (Or.inr ⟨c, ha S hc, hGH c hi, hGH c hj⟩)
  exact ⟨disjoint_of_subset_left (reach _ _) h.1, disjoint_of_subset_left (reach _ _) h.2⟩

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {X Y Z W K T A B : Finset ι}

-- Partition each sum into assignments of the outer and inner blocks.
theorem split_sum (h : Disjoint A B) (x : ∀ j, V j)
    (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off (A ∪ B) x, f z =
      ∑ z ∈ off B x, ∑ w ∈ off A z, f w := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert a A ha ih =>
    obtain ⟨hb, hab⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_off_insert (by simp [ha, hb]), ih hab]
    exact sum_congr rfl fun z _ => (sum_off_insert ha z f).symm

theorem sum_margin (h : Disjoint A B) (x : ∀ j, V j)
    (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off A x, marg f (A ∪ B) z = marg f B x := by
  induction A using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert a A ha ih =>
    obtain ⟨hb, hab⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_off_insert ha]
    have hn : a ∉ A ∪ B := by simp [ha, hb]
    simp only [sum_marg_insert f hn, ih hab]

variable (M : Model G V)

-- The intervention, if present, uses the current assignment.
def pr (X Y W : Finset ι) (x : ∀ j, V j) : ℝ :=
  cond (M.doJoint X x) Y W x

theorem fixed_off {z x : ∀ j, V j} (hz : z ∈ off Z x)
    (hd : Disjoint Z W) : ∀ i ∈ W, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_right.mp hd hi)

theorem pr_fixed {z x : ∀ j, V j} (hz : z ∈ off Z x)
    (hd : Disjoint Z (X ∪ (Y ∪ W))) :
    pr M X Y W z = pr M X Y W x := by
  obtain ⟨hx, hyw⟩ := disjoint_union_right.mp hd
  unfold pr
  rw [M.doJoint_congr X (fixed_off hz hx)]
  exact cond_congr _ _ _ (fixed_off hz hyw)

theorem chain (X Z Y W : Finset ι) (x : ∀ j, V j) :
    pr M X Z W x * pr M X Y (Z ∪ W) x = pr M X (Z ∪ Y) W x := by
  unfold pr cond
  rw [union_assoc, union_left_comm Z Y W, div_mul_div_comm,
    mul_comm (marg _ W x), mul_div_mul_left _ _ (M.marg_doJoint_pos X (Z ∪ W) x).ne']

theorem sum_joint (hzx : Disjoint Z X) (hzy : Disjoint Z Y)
    (hzw : Disjoint Z W) (x : ∀ j, V j) :
    ∑ z ∈ off Z x, pr M X (Z ∪ Y) W z = pr M X Y W x := by
  unfold pr cond
  rw [union_assoc, ← sum_margin (disjoint_union_right.mpr ⟨hzy, hzw⟩) x
    (M.doJoint X x), Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [M.doJoint_congr X (fixed_off hz hzx), marg_congr _ W (fixed_off hz hzw)]

theorem normalized (hzk : Disjoint Z K) (x : ∀ j, V j) :
    ∑ z ∈ off Z x, pr M ∅ Z K z = 1 := by
  have h := sum_joint M (disjoint_empty_right Z) (disjoint_empty_right Z) hzk x
  rw [union_empty] at h
  rw [h]
  unfold pr cond
  rw [empty_union, div_self (M.marg_doJoint_pos _ _ _).ne']

-- Averaging works either by matching the mixing distribution to the
-- conditional law of Z or by showing the outcome ignores Z.
theorem average (hzx : Disjoint Z X) (hzy : Disjoint Z Y)
    (hzw : Disjoint Z W) (hzk : Disjoint Z K)
    (h : pr M ∅ Z K = pr M X Z W ∨ pr M X Y (Z ∪ W) = pr M X Y W)
    (x : ∀ j, V j) :
    ∑ z ∈ off Z x, pr M ∅ Z K z * pr M X Y (Z ∪ W) z =
      pr M X Y W x := by
  rcases h with h | h
  · simp only [h, chain, sum_joint M hzx hzy hzw]
  · rw [h]
    calc
      _ = ∑ z ∈ off Z x, pr M ∅ Z K z * pr M X Y W x := by
        refine sum_congr rfl fun z hz => ?_
        rw [pr_fixed M hz (X := X) (Y := Y) (W := W)
          (disjoint_union_right.mpr ⟨hzx, disjoint_union_right.mpr ⟨hzy, hzw⟩⟩)]
      _ = _ := by rw [← sum_mul, normalized M hzk, one_mul]

theorem reduce_sum {S : Finset ι} (hzs : Disjoint Z S)
    (hzx : Disjoint Z X) (hzy : Disjoint Z Y) (hzw : Disjoint Z W)
    (hzk : Disjoint Z K)
    (h : pr M ∅ Z K = pr M X Z W ∨ pr M X Y (Z ∪ W) = pr M X Y W)
    (x : ∀ j, V j) (g w : (∀ j, V j) → ℝ)
    (hw : ∀ z u, u ∈ off Z z → w u = w z)
    (hg : ∀ u, g u = w u * (pr M ∅ Z K u * pr M X Y (Z ∪ W) u)) :
    ∑ u ∈ off (Z ∪ S) x, g u = ∑ z ∈ off S x, w z * pr M X Y W z := by
  rw [split_sum hzs]
  refine sum_congr rfl fun z _ => ?_
  rw [← average M hzx hzy hzw hzk h z, Finset.mul_sum]
  exact sum_congr rfl fun u hu => by rw [hg, hw z u hu]

def weight (T A B : Finset ι) (z : ∀ j, V j) : ℝ :=
  pr M ∅ A B z * pr M ∅ B T z

theorem weight_fixed (hzt : Disjoint Z T) (hzab : Disjoint Z (A ∪ B))
    (hzb : Disjoint Z B) (z u : ∀ j, V j) (hu : u ∈ off Z z) :
    weight M T A B u = weight M T A B z := by
  unfold weight
  have hab : Disjoint Z (∅ ∪ (A ∪ B)) := by rwa [empty_union]
  have hbt : Disjoint Z (∅ ∪ (B ∪ T)) := by
    rw [empty_union]
    exact disjoint_union_right.mpr ⟨hzb, hzt⟩
  rw [pr_fixed M hu hab, pr_fixed M hu hbt]

def value (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, weight M T A B z * pr M ∅ Y (T ∪ (A ∪ B)) z

theorem eval_value (R : Fin 4 → Finset ι) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = value M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob,
    value, weight, off, pr, M.doJoint_empty, mul_assoc]

-- The same first reduction applies in the observational and interventional cases.
theorem collapse_A (hab : Disjoint A B) (hat : Disjoint A T)
    (hay : Disjoint A Y) (hax : Disjoint A X) (haw : Disjoint A W)
    (he : pr M ∅ Y (T ∪ (A ∪ B)) = pr M X Y (A ∪ W))
    (h : pr M ∅ A B = pr M X A W ∨ pr M X Y (A ∪ W) = pr M X Y W)
    (x : ∀ j, V j) :
    value M T Y A B x = ∑ z ∈ off B x, pr M ∅ B T z * pr M X Y W z := by
  unfold value
  refine reduce_sum M hab hax hay haw hab h x _ (pr M ∅ B T) ?_ ?_
  · intro z u hu
    exact pr_fixed M hu (by rw [empty_union]; exact disjoint_union_right.mpr ⟨hab, hat⟩)
  · intro u
    unfold weight
    rw [he, mul_assoc, mul_left_comm]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem ignore_obs (hyz : Disjoint Y Z) (hyw : Disjoint Y W)
    (hzw : Disjoint Z W) (hs : DSep G Y Z W) :
    pr M ∅ Y (Z ∪ W) = pr M ∅ Y W := by
  funext x
  exact dc.rule1 G hG M ∅ Y Z W x x (fun _ _ => rfl)
    (disjoint_empty_left _) (disjoint_empty_left _) (disjoint_empty_left _)
    hyz hyw hzw (by simpa only [bar_empty, empty_union])

theorem exchange (hyt : Disjoint Y T) (hyw : Disjoint Y W)
    (htw : Disjoint T W) (hs : DSep (under G T) Y T W) :
    pr M ∅ Y (T ∪ W) = pr M T Y W := by
  funext x
  have e := dc.rule2 G hG M ∅ Y T W x x (fun _ _ => rfl)
    (disjoint_empty_left _) (disjoint_empty_left _) (disjoint_empty_left _)
    hyt hyw htw (by simpa only [bar_empty, empty_union])
  rw [empty_union] at e
  exact e

theorem remove_action (hat : Disjoint A T) (hab : Disjoint A B)
    (htb : Disjoint T B)
    (hs : DSep G A T B ∨
      (¬ (∃ i ∈ T, i ∈ ancestors G B)) ∧ DSep (bar G T) A T B) :
    pr M ∅ A B = pr M T A B := by
  have hs' : DSep (bar G (T \ ancestors G B)) A T B := by
    rcases hs with hs | ⟨hn, hs⟩
    · apply dsep_of_subgraph _ hs
      intro i
      by_cases hi : i ∈ T \ ancestors G B <;> simp [bar, hi]
    · have hd : Disjoint T (ancestors G B) :=
        disjoint_left.mpr fun i hi him => hn ⟨i, hi, him⟩
      rwa [sdiff_eq_self_of_disjoint hd]
  funext x
  have e := dc.rule3 G hG M ∅ A T B x x (fun _ _ => rfl)
    (disjoint_empty_left _) (disjoint_empty_left _) (disjoint_empty_left _)
    hat hab htb (by simpa only [bar_empty, empty_union])
  rw [empty_union] at e
  exact e.symm

theorem base_value
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hc :
      (DSep (under G T) Y T ∅ ∧ (DSep G A T B ∨ DSep G Y A (B ∪ T))) ∨
      (DSep (under G T) Y T (A ∪ B) ∧
        (DSep G A T B ∨
          (¬ (∃ i ∈ T, i ∈ ancestors G B)) ∧ DSep (bar G T) A T B) ∧
        (DSep (under G T) B T ∅ ∨ DSep (bar G T) Y B T)))
    (x : ∀ j, V j) :
    value M T Y A B x = pr M T Y ∅ x := by
  rcases hc with ⟨hy, h⟩ | ⟨hy, ha, hb⟩
  · -- Exchange the action on Y first, then average observationally.
    have he := exchange M dc hG hty.symm (disjoint_empty_right _)
      (disjoint_empty_right _) hy
    rw [union_empty] at he
    have h1 : pr M ∅ A B = pr M ∅ A (B ∪ T) ∨
        pr M ∅ Y (A ∪ (B ∪ T)) = pr M ∅ Y (B ∪ T) := by
      rcases h with ha | hya'
      · left
        rw [union_comm B T]
        exact (ignore_obs M dc hG hta.symm hab htb ha).symm
      · exact Or.inr (ignore_obs M dc hG hya
          (disjoint_union_right.mpr ⟨hyb, hty.symm⟩)
          (disjoint_union_right.mpr ⟨hab, hta.symm⟩) hya')
    have h2 : pr M ∅ Y (T ∪ (A ∪ B)) = pr M ∅ Y (A ∪ (B ∪ T)) := by
      rw [union_left_comm T, union_comm T B]
    rw [collapse_A M hab hta.symm hya.symm (disjoint_empty_right _)
      (disjoint_union_right.mpr ⟨hab, hta.symm⟩) h2 h1 x, ← he]
    exact average M (disjoint_empty_right _) hyb.symm htb.symm htb.symm (Or.inl rfl) x
  · -- Keep the action while summing over A. For B either exchange the
    -- action in its law or use independence of Y and B after intervention.
    have he := exchange M dc hG hty.symm (disjoint_union_right.mpr ⟨hya, hyb⟩)
      (disjoint_union_right.mpr ⟨hta, htb⟩) hy
    have ha' := remove_action M dc hG hta.symm hab htb ha
    rw [collapse_A M hab hta.symm hya.symm hta.symm hab he (Or.inl ha') x]
    have h2 : pr M ∅ B T = pr M T B ∅ ∨ pr M T Y (B ∪ ∅) = pr M T Y ∅ := by
      rcases hb with hb | hb
      · left
        simpa only [union_empty] using exchange M dc hG htb.symm
          (disjoint_empty_right _) (disjoint_empty_right _) hb
      · right
        funext z
        exact dc.rule1 G hG M T Y B ∅ z z (fun _ _ => rfl) hty htb
          (disjoint_empty_right _) hyb (disjoint_empty_right _) (disjoint_empty_right _)
          (by simpa only [union_empty])
    simpa only [union_empty] using
      average M htb.symm hyb.symm (disjoint_empty_right _) htb.symm h2 x

omit dc hG

-- A removal factors the original weight into the smaller weight and
-- one conditional law for the removed block Z.
theorem reduce_weight {A' B' : Finset ι}
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y)
    (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hs : A' ∪ B' = Z ∪ (A ∪ B)) (hzk : Disjoint Z K)
    (hw : ∀ u, weight M T A' B' u = weight M T A B u * pr M ∅ Z K u)
    (h : pr M ∅ Z K = pr M ∅ Z (T ∪ (A ∪ B)) ∨
      pr M ∅ Y (Z ∪ (T ∪ (A ∪ B))) = pr M ∅ Y (T ∪ (A ∪ B)))
    (x : ∀ j, V j) :
    value M T Y A' B' x = value M T Y A B x := by
  have hzab := disjoint_union_right.mpr ⟨hza, hzb⟩
  unfold value
  rw [hs, union_left_comm T Z]
  refine reduce_sum M hzab (disjoint_empty_right _) hzy
    (disjoint_union_right.mpr ⟨hzt, hzab⟩) hzk h x _ (weight M T A B) ?_ ?_
  · exact weight_fixed M hzt hzab hzb
  · intro u
    rw [hw, mul_assoc]

theorem extend_A (T Z A B : Finset ι) (u : ∀ j, V j) :
    weight M T (Z ∪ A) B u = weight M T A B u * pr M ∅ Z (A ∪ B) u := by
  unfold weight
  rw [union_comm Z A, ← chain M ∅ A Z B, mul_right_comm]

theorem extend_B_given_A (h : pr M ∅ A (Z ∪ B) = pr M ∅ A B)
    (T : Finset ι) (u : ∀ j, V j) :
    weight M T A (Z ∪ B) u = weight M T A B u * pr M ∅ Z (T ∪ B) u := by
  unfold weight
  rw [h, union_comm Z B, ← chain M ∅ B Z T, union_comm T B, mul_assoc]

theorem extend_B_given_T (h : pr M ∅ Z (T ∪ B) = pr M ∅ Z B)
    (A : Finset ι) (u : ∀ j, V j) :
    weight M T A (Z ∪ B) u = weight M T A B u * pr M ∅ Z (A ∪ B) u := by
  have hb : pr M ∅ (Z ∪ B) T u = pr M ∅ B T u * pr M ∅ Z B u := by
    rw [union_comm Z B, ← chain M ∅ B Z T, union_comm B T, h]
  unfold weight
  rw [hb, mul_comm (pr M ∅ B T u), ← mul_assoc,
    mul_comm (pr M ∅ A (Z ∪ B) u), chain, union_comm Z A,
    ← chain M ∅ A Z B, mul_right_comm]

include dc hG

theorem drop_A (hta : Disjoint T A) (htb : Disjoint T B)
    (hy : Disjoint Y (T ∪ (A ∪ B))) (hzt : Disjoint Z T)
    (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hd : DSep G T Z (A ∪ B) ∨ DSep G Y Z (T ∪ (A ∪ B)))
    (x : ∀ j, V j) :
    value M T Y (Z ∪ A) B x = value M T Y A B x := by
  have hzab := disjoint_union_right.mpr ⟨hza, hzb⟩
  refine reduce_weight M hzt hzy hza hzb (union_assoc Z A B) hzab
    (extend_A M T Z A B) ?_ x
  rcases hd with ht | hy'
  · exact Or.inl (ignore_obs M dc hG hzt hzab
      (disjoint_union_right.mpr ⟨hta, htb⟩) ht.symm).symm
  · exact Or.inr (ignore_obs M dc hG hzy.symm hy
      (disjoint_union_right.mpr ⟨hzt, hzab⟩) hy')

theorem drop_B (hta : Disjoint T A) (htb : Disjoint T B)
    (hab : Disjoint A B) (hy : Disjoint Y (T ∪ (A ∪ B)))
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A)
    (hzb : Disjoint Z B)
    (hd : (DSep G A Z B ∧ DSep G A Z (T ∪ B)) ∨
      (DSep G A Z B ∧ DSep G Y Z (T ∪ (A ∪ B))) ∨
      (DSep G T Z (A ∪ B) ∧ DSep G T Z B) ∨
      (DSep G T Z B ∧ DSep G Y Z (T ∪ (A ∪ B))))
    (x : ∀ j, V j) :
    value M T Y A (Z ∪ B) x = value M T Y A B x := by
  have hzab := disjoint_union_right.mpr ⟨hza, hzb⟩
  have hztb := disjoint_union_right.mpr ⟨hzt, hzb⟩
  have e := union_left_comm A Z B
  have ignoreY := ignore_obs M dc hG hzy.symm hy
    (disjoint_union_right.mpr ⟨hzt, hzab⟩)
  have factorA (ha : DSep G A Z B) :=
    extend_B_given_A M (ignore_obs M dc hG hza.symm hab hzb ha) T
  have factorT (ht : DSep G T Z B) :=
    extend_B_given_T M (ignore_obs M dc hG hzt hzb htb ht.symm) A
  rcases hd with ⟨ha, ha'⟩ | ⟨ha, hy'⟩ | ⟨ht', ht⟩ | ⟨ht, hy'⟩
  · refine reduce_weight M hzt hzy hza hzb e hztb (factorA ha) (Or.inl ?_) x
    rw [union_left_comm T A B]
    exact (ignore_obs M dc hG hza hztb
      (disjoint_union_right.mpr ⟨hta.symm, hab⟩) ha'.symm).symm
  · exact reduce_weight M hzt hzy hza hzb e hztb (factorA ha) (Or.inr (ignoreY hy')) x
  · refine reduce_weight M hzt hzy hza hzb e hzab (factorT ht) (Or.inl ?_) x
    exact (ignore_obs M dc hG hzt hzab
      (disjoint_union_right.mpr ⟨hta, htb⟩) ht'.symm).symm
  · exact reduce_weight M hzt hzy hza hzb e hzab (factorT ht) (Or.inr (ignoreY hy')) x

omit dc hG

end

section Bindings

variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem roles_cons {k : ℕ} (U : Fin k → Finset (Fin n)) (i : Fin k)
    (l : List (Fin k)) : roleUnion U (i :: l) = U i ∪ roleUnion U l := by
  simp only [roleUnion, List.toFinset_cons, biUnion_insert]

theorem roles_nil {k : ℕ} (U : Fin k → Finset (Fin n)) :
    roleUnion U [] = ∅ := by simp [roleUnion]

theorem base_case (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (M : Model G V) (x : ∀ j, V j) (hr : Binding R t y)
    (hc : C.HoldsSets G R) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  rw [eval_value, M.effect_eq_cond hG]
  change _ = pr M {t} {y} ∅ x
  rw [← hr.treatment, ← hr.outcome]
  refine base_value M dc hG (hr.disjoint 0 1 (by decide))
    (hr.disjoint 0 2 (by decide)) (hr.disjoint 0 3 (by decide))
    (hr.disjoint 1 2 (by decide)) (hr.disjoint 1 3 (by decide))
    (hr.disjoint 2 3 (by decide)) ?_ x
  simp only [C, Crit.HoldsSets, Mut.graphSets, roles_cons, roles_nil,
    union_empty, bar_empty, under_empty] at hc
  rcases hc with ⟨hy, ha⟩ | ⟨hy, ha⟩ | ⟨hy, ha, hb⟩ | ⟨hy, ha, hb⟩
  · exact Or.inl ⟨hy, Or.inl ha⟩
  · exact Or.inl ⟨hy, Or.inr ha⟩
  · exact Or.inr ⟨hy, ha, Or.inl hb⟩
  · exact Or.inr ⟨hy, ha, Or.inr hb⟩

theorem binding_remove (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have sub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases hj : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact sdiff_subset
    · rw [remove, Function.update_of_ne hj]
  constructor
  · have h0 : ∀ j : Fin 2, (0 : Fin 4) ≠ j.succ.succ := by decide
    rw [remove, Function.update_of_ne (h0 i), hr.treatment]
  · have h1 : ∀ j : Fin 2, (1 : Fin 4) ≠ j.succ.succ := by decide
    rw [remove, Function.update_of_ne (h1 i), hr.outcome]
  · exact fun j k hjk => (hr.disjoint j k hjk).mono (sub j) (sub k)

end Bindings

section RootSeparation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G J : Graph ι} {Y Z W K : Finset ι}

-- Closure lemmas from IdTheory.SetTools.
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

theorem paClosed (G : Graph ι) (S : Finset ι)
    {i : ι} (hi : i ∈ ancestors G S) : G i ⊆ ancestors G S := by
  intro j hj
  have h : addParents G (ancestors G S) = ancestors G S :=
    iterate_finset_fixed _ (fun _ => subset_union_left) _
  rw [← h]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

theorem ancSelf (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S :=
  subset_iterate_finset (addParents G) (fun _ => subset_union_left) _ _

-- The component of Y avoids Z as well as the conditioning set K.
theorem component (hy : Disjoint Y K) (hs : DSep J Y Z K) :
    ∃ R : Finset ι, Y ⊆ R ∧ Disjoint R (K ∪ Z) ∧
      ∀ i ∈ R, ∀ j, j ∉ K →
        moralAdj J (ancestors J (Y ∪ Z ∪ K)) i j → j ∈ R := by
  let L := ancestors J (Y ∪ Z ∪ K)
  let U := (addNeighbours J L K)^[Fintype.card ι] (Y \ K)
  have hu : Y \ K ⊆ U :=
    subset_iterate_finset (addNeighbours J L K) (fun _ => subset_union_left) _ _
  have hd : Disjoint U (Z \ K) := hs.1
  have fixed : addNeighbours J L K U = U :=
    iterate_finset_fixed _ (fun _ => subset_union_left) _
  refine ⟨U \ K, ?_, ?_, ?_⟩
  · intro i hi
    have hn := disjoint_left.mp hy hi
    exact mem_sdiff.mpr ⟨hu (mem_sdiff.mpr ⟨hi,hn⟩),hn⟩
  · apply disjoint_left.mpr
    intro i hi h
    obtain ⟨hiu,hik⟩ := mem_sdiff.mp hi
    exact disjoint_left.mp hd hiu (mem_sdiff.mpr ⟨(mem_union.mp h).resolve_left hik,hik⟩)
  · intro i hi j hj e
    refine mem_sdiff.mpr ⟨?_,hj⟩
    rw [← fixed]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hj,i,(mem_sdiff.mp hi).1,e⟩)

-- When edges into T have been cut, adding T to an ancestral set
-- requires no further parents.
theorem anc_bar_bound {S L T : Finset ι}
    (hs : S ⊆ L ∪ T) (hl : ∀ i ∈ L, bar G T i ⊆ L) :
    ancestors (bar G T) S ⊆ L ∪ T := by
  unfold ancestors
  generalize Fintype.card ι = n
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hj
    rcases hj with h | ⟨i,hi,hji⟩
    · exact ih h
    rcases mem_union.mp (ih hi) with h | h
    · exact mem_union_left _ (hl i h hji)
    · simp [bar, h] at hji

theorem reachable_subset {S U L W : Finset ι} (hs : S ⊆ U)
    (step : ∀ i ∈ U, ∀ j, j ∉ W → moralAdj G L i j → j ∈ U) :
    (addNeighbours G L W)^[Fintype.card ι] S ⊆ U := by
  generalize Fintype.card ι = n
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj
    rcases hj with h | ⟨hj,i,hi,e⟩
    · exact ih h
    · exact step i (ih hi) j hj e

-- For Rule 1 the intervention variables must also be conditioned on.
-- They are roots, so they cannot create new edges between other
-- vertices in the moral graph.
theorem condition_roots {T : Finset ι}
    (hy : Disjoint Y W) (hs : DSep (bar G T) Y Z W) :
    DSepDir (bar G T) Y Z (T ∪ W) := by
  let J := bar G T
  let L := ancestors J (Y ∪ Z ∪ W)
  have sub : ancestors J (Y ∪ Z ∪ (T ∪ W)) ⊆ L ∪ T := by
    refine anc_bar_bound ?_ (fun _ => paClosed J _)
    have h : Y ∪ Z ∪ W ⊆ L := ancSelf _ _
    rw [union_comm T W, ← union_assoc]
    exact union_subset_union h Subset.rfl
  obtain ⟨R,hr,hd,step⟩ := component hy hs
  have hR : Y \ (T ∪ W) ⊆ R \ T := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hr hi, fun h => hn (mem_union_left _ h)⟩
  refine disjoint_of_subset_left (reachable_subset hR ?_) ?_
  · intro i hi j hj e
    obtain ⟨ir,it⟩ := mem_sdiff.mp hi
    simp only [mem_union,not_or] at hj
    refine mem_sdiff.mpr ⟨step i ir j hj.2 ?_,hj.1⟩
    refine ⟨(mem_union.mp (sub e.1)).resolve_right it,
      (mem_union.mp (sub e.2.1)).resolve_right hj.1, ?_⟩
    rcases e.2.2 with h | h | ⟨c,hc,hic,hjc⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases mem_union.mp (sub hc) with h | h
      · exact Or.inr (Or.inr ⟨c,h,hic,hjc⟩)
      · simp [bar,h] at hic
  · exact hd.mono sdiff_subset (sdiff_subset.trans subset_union_right)

-- If L contains all ancestors of Z and W and is disjoint from T,
-- the roots in T are isolated in the relevant moral graph.
theorem isolated_roots {T L : Finset ι}
    (hz : Z ⊆ L) (hw : W ⊆ L) (hl : ∀ i ∈ L, G i ⊆ L)
    (hd : Disjoint L T) : DSep (bar G T) Z T W := by
  let J := bar G T
  let U := ancestors J (Z ∪ T ∪ W)
  have sub : U ⊆ L ∪ T := by
    refine anc_bar_bound (union_subset (union_subset_union hz Subset.rfl)
      (hw.trans subset_union_left)) ?_
    intro i hi
    simpa only [bar, ite_eq_right (disjoint_left.mp hd hi)] using hl i hi
  have edge (i j) (hi : i ∈ U) (hj : j ∈ J i) : i ∈ L ∧ j ∈ L := by
    have hn : i ∉ T := by
      intro h
      simp [J, bar, h] at hj
    have hi' := (mem_union.mp (sub hi)).resolve_right hn
    exact ⟨hi', hl i hi' (by simpa only [J,bar,ite_eq_right hn] using hj)⟩
  have adj (i j) (e : moralAdj J U i j) : i ∈ L ∧ j ∈ L := by
    rcases e with ⟨hi,hj,h | h | ⟨c,hc,hic,hjc⟩⟩
    · exact edge i j hi h
    · exact (edge j i hj h).symm
    · exact ⟨(edge c i hc hic).2, (edge c j hc hjc).2⟩
  constructor
  · exact hd.mono (reachable_subset (sdiff_subset.trans hz)
      (fun i _ j _ e => (adj i j e).2)) sdiff_subset
  · unfold DSepDir
    rw [union_comm T Z]
    exact hd.symm.mono (reachable_subset sdiff_subset
      (fun i hi j _ e => (disjoint_right.mp hd hi (adj i j e).1).elim)) (sdiff_subset.trans hz)

end RootSeparation

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {T Y Z W A B K : Finset ι} (M : Model G V)

-- The outcome kernel after W_1 has been used.
def inner (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, weight M T A B z * pr M T Y (A ∪ B) z

theorem reduce_inner {A' B' : Finset ι}
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y)
    (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hs : A' ∪ B' = Z ∪ (A ∪ B)) (hzk : Disjoint Z K)
    (hw : ∀ u, weight M T A' B' u = weight M T A B u * pr M ∅ Z K u)
    (h : pr M ∅ Z K = pr M T Z (A ∪ B) ∨
      pr M T Y (Z ∪ (A ∪ B)) = pr M T Y (A ∪ B))
    (x : ∀ j, V j) : inner M T Y A' B' x = inner M T Y A B x := by
  have hzab := disjoint_union_right.mpr ⟨hza, hzb⟩
  unfold inner
  rw [hs]
  refine reduce_sum M hzab hzt hzy hzab hzk h x _ (weight M T A B) ?_ ?_
  · exact weight_fixed M hzt hzab hzb
  · intro u
    rw [hw, mul_assoc]

variable (hG : Acyclic G) (dc : DoCalculus ι V)
include hG dc

theorem ignore_do (hty : Disjoint T Y) (htz : Disjoint T Z)
    (htw : Disjoint T W) (hyz : Disjoint Y Z)
    (hyw : Disjoint Y W) (hzw : Disjoint Z W) (hs : DSep (bar G T) Y Z W) :
    pr M T Y (Z ∪ W) = pr M T Y W := by
  funext x
  exact dc.rule1 G hG M T Y Z W x x (fun _ _ => rfl) hty htz htw hyz hyw hzw
    ⟨condition_roots hyw hs, condition_roots hzw hs.symm⟩

theorem unaffected (hzab : Disjoint Z (A ∪ B))
    (ha : ¬ ∃ i ∈ T, i ∈ ancestors G A)
    (hb : ¬ ∃ i ∈ T, i ∈ ancestors G B)
    (hz : ¬ ∃ i ∈ T, i ∈ ancestors G Z) :
    pr M ∅ Z (A ∪ B) = pr M T Z (A ∪ B) := by
  let L := ancestors G Z ∪ (ancestors G A ∪ ancestors G B)
  have hl : ∀ i ∈ L, G i ⊆ L := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · exact (paClosed G Z h).trans subset_union_left
    rcases mem_union.mp h with h | h
    · exact (paClosed G A h).trans (subset_union_left.trans subset_union_right)
    · exact (paClosed G B h).trans (subset_union_right.trans subset_union_right)
  have hd : Disjoint L T := by
    apply disjoint_left.mpr
    intro i hi hit
    rcases mem_union.mp hi with h | h
    · exact hz ⟨i,hit,h⟩
    rcases mem_union.mp h with h | h
    · exact ha ⟨i,hit,h⟩
    · exact hb ⟨i,hit,h⟩
  have ab : A ∪ B ⊆ L := (union_subset_union (ancSelf _ _) (ancSelf _ _)).trans subset_union_right
  have zl : Z ⊆ L := (ancSelf _ _).trans subset_union_left
  have hw : ancestors G (A ∪ B) ⊆ L := by
    simpa only [bar_empty, union_empty] using
      (anc_bar_bound (G := G) (T := ∅) (ab.trans subset_union_left)
        (by simpa only [bar_empty] using hl))
  refine remove_action M dc hG (disjoint_of_subset_left zl hd) hzab
    (disjoint_of_subset_right ab hd.symm) (Or.inr ⟨?_, isolated_roots zl ab hl hd⟩)
  rintro ⟨i,hi,hi'⟩
  exact disjoint_right.mp hd hi (hw hi')

theorem inner_A (hta : Disjoint T A) (htb : Disjoint T B)
    (hy : Disjoint Y (T ∪ (A ∪ B))) (hzt : Disjoint Z T)
    (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hd : ((¬ ∃ i ∈ T, i ∈ ancestors G A) ∧ (¬ ∃ i ∈ T, i ∈ ancestors G B) ∧
        (¬ ∃ i ∈ T, i ∈ ancestors G Z)) ∨
       DSep G Z T (A ∪ B) ∨ DSep (bar G T) Z Y (A ∪ B))
    (x : ∀ j, V j) : inner M T Y (Z ∪ A) B x = inner M T Y A B x := by
  have hzab := disjoint_union_right.mpr ⟨hza,hzb⟩
  refine reduce_inner M hzt hzy hza hzb (union_assoc Z A B) hzab (extend_A M T Z A B) ?_ x
  rcases hd with ⟨ha,hb,hz⟩ | h | h
  · exact Or.inl (unaffected M hG dc hzab ha hb hz)
  · exact Or.inl (remove_action M dc hG hzt hzab (disjoint_union_right.mpr ⟨hta,htb⟩) (Or.inl h))
  · obtain ⟨hyt,hyab⟩ := disjoint_union_right.mp hy
    exact Or.inr (ignore_do M hG dc hyt.symm hzt.symm
      (disjoint_union_right.mpr ⟨hta,htb⟩) hzy.symm hyab hzab h.symm)

theorem inner_B (hta : Disjoint T A) (htb : Disjoint T B)
    (hab : Disjoint A B) (hy : Disjoint Y (T ∪ (A ∪ B)))
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hd : (DSep G A Z B ∧ DSep (bar G T) A Z B ∧ DSep (under G T) Z T B) ∨
      (DSep (bar G T) Z Y (A ∪ B) ∧ (DSep G A Z B ∨ DSep G T Z B)))
    (x : ∀ j, V j) : inner M T Y A (Z ∪ B) x = inner M T Y A B x := by
  have hzab := disjoint_union_right.mpr ⟨hza,hzb⟩
  have hztb := disjoint_union_right.mpr ⟨hzt,hzb⟩
  have e := union_left_comm A Z B
  have factorA (ha : DSep G A Z B) :=
    extend_B_given_A M (ignore_obs M dc hG hza.symm hab hzb ha) T
  -- The first branch matches the conditional law of Z under do(T).
  -- In the second branch Y ignores Z, and either independence gives
  -- a normalized conditional for Z times the remaining weight.
  rcases hd with ⟨ha,ha',ht⟩ | ⟨hy',guarded⟩
  · have h₁ := exchange M dc hG hzt hzb htb ht
    have h₂ := ignore_do M hG dc hzt.symm hta htb hza hzb hab ha'.symm
    exact reduce_inner M hzt hzy hza hzb e hztb (factorA ha) (Or.inl (h₁.trans h₂.symm)) x
  · obtain ⟨hyt,hyab⟩ := disjoint_union_right.mp hy
    have h₁ := ignore_do M hG dc hyt.symm hzt.symm
      (disjoint_union_right.mpr ⟨hta,htb⟩) hzy.symm hyab hzab hy'.symm
    rcases guarded with ha | ht
    · exact reduce_inner M hzt hzy hza hzb e hztb (factorA ha) (Or.inr h₁) x
    · have factorT := extend_B_given_T M (ignore_obs M dc hG hzt hzb htb ht.symm) A
      exact reduce_inner M hzt hzy hza hzb e hzab factorT (Or.inr h₁) x

omit hG dc

theorem empty_inner (T Y : Finset ι) (x : ∀ j, V j) :
    inner M T Y ∅ ∅ x = pr M T Y ∅ x := by
  have h (K : Finset ι) : pr M ∅ ∅ K x = 1 := by
    simpa only [off_empty,sum_singleton] using normalized M (disjoint_empty_left K) x
  simp only [inner,weight,empty_union,off_empty,sum_singleton,h,one_mul]

end

section
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

-- The two pruning inductions use the same binding after isolating v.
-- The first implication handles the original formula. The second
-- handles its value after exchanging observation for intervention.
theorem removal (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (M : Model G V) (x : ∀ j, V j) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ) :
    ((D i).HoldsSets G (isolateRole R i v) →
      (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x) ∧
    ((D_1 i).HoldsSets G (isolateRole R i v) →
      inner M {t} {y} (R 2) (R 3) x =
        inner M {t} {y} (remove R i v 2) (remove R i v 3) x) := by
  let S := remove R i v
  have hS : Binding S t y := binding_remove hr i v
  have same (j : Fin 4) (hj : j ≠ i.succ.succ) : R j = S j :=
    (Function.update_of_ne hj _ R).symm
  have rebuild : R i.succ.succ = {v} ∪ S i.succ.succ := by
    unfold S remove
    rw [Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  have dz (j : Fin 4) : Disjoint ({v} : Finset (Fin n)) (S j) := by
    by_cases hj : j = i.succ.succ
    · subst j
      unfold S remove
      rw [Function.update_self]
      exact disjoint_sdiff
    · rw [← same j hj]
      exact disjoint_of_subset_left (singleton_subset_iff.mpr hv)
        (hr.disjoint _ _ (Ne.symm hj))
  have hy : Disjoint (S 1) (S 0 ∪ (S 2 ∪ S 3)) :=
    disjoint_union_right.mpr ⟨hS.disjoint _ _ (by decide), disjoint_union_right.mpr
      ⟨hS.disjoint _ _ (by decide), hS.disjoint _ _ (by decide)⟩⟩
  have hta := hS.disjoint 0 2 (by decide)
  have htb := hS.disjoint 0 3 (by decide)
  have hab := hS.disjoint 2 3 (by decide)
  have init (j : Fin 4) : isolateRole R i v j.castSucc = S j :=
    Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) {v} S j
  have e0 : isolateRole R i v 0 = S 0 := init 0
  have e1 : isolateRole R i v 1 = S 1 := init 1
  have e2 : isolateRole R i v 2 = S 2 := init 2
  have e3 : isolateRole R i v 3 = S 3 := init 3
  have e4 : isolateRole R i v 4 = {v} :=
    Fin.snoc_last (α := fun _ => Finset (Fin n)) {v} S
  rw [eval_value, eval_value, hr.treatment, hr.outcome, ← hS.treatment, ← hS.outcome]
  have hi : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  rcases hi i with rfl | rfl
  · have ha : R 2 = {v} ∪ S 2 := rebuild
    rw [ha, same 3 (by decide)]
    constructor <;> intro hd <;>
      simp only [D, D_1, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
        roles_cons, roles_nil, union_empty, bar_empty, under_empty, e0, e1, e2, e3, e4] at hd
    exact drop_A M dc hG hta htb hy (dz 0) (dz 1) (dz 2) (dz 3) hd x
    exact inner_A M hG dc hta htb hy (dz 0) (dz 1) (dz 2) (dz 3) hd x
  · have hb : R 3 = {v} ∪ S 3 := rebuild
    rw [same 2 (by decide), hb]
    constructor <;> intro hd <;>
      simp only [D, D_1, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
        roles_cons, roles_nil, union_empty, bar_empty, under_empty, e0, e1, e2, e3, e4] at hd
    exact drop_B M dc hG hta htb hab hy (dz 0) (dz 1) (dz 2) (dz 3) hd x
    exact inner_B M hG dc hta htb hab hy (dz 0) (dz 1) (dz 2) (dz 3) hd x

theorem inner_effect (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (M : Model G V) (x : ∀ j, V j) (hr : Binding R t y)
    (hp : Crit.Pruned C_1 D_1 G R) :
    inner M {t} {y} (R 2) (R 3) x = M.effect t y x := by
  induction hp with
  | base R h =>
    simp only [C_1,Crit.HoldsSets,Mut.graphSets,roles_nil,bar_empty,under_empty] at h
    have empty (U : Finset (Fin n)) (hu : ¬ ∃ i ∈ U, i ∈ ancestors G U) : U = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun i hi => hu ⟨i,hi,ancSelf G U hi⟩
    rw [empty _ h.1, empty _ h.2, empty_inner, M.effect_eq_cond hG]
    rfl
  | step R i v hv hd _ ih =>
    exact ((removal dc hG M x hr i v hv).2 hd).trans (ih (binding_remove hr i v))

theorem via_effect (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (M : Model G V) (x : ∀ j, V j) (hr : Binding R t y)
    (h : GraphCond.viaWhole W_1 ![[0],[1],[2],[3]] (C_1.pruned D_1) n G R) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  obtain ⟨hw,hp⟩ := h
  have same : regroup ![[0],[1],[2],[3]] R = R := by
    funext i
    have cases4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases cases4 i with rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]
  rw [same] at hp
  simp only [W_1,Crit.HoldsSets,Mut.graphSets,roles_cons,roles_nil,union_empty,bar_empty] at hw
  have e := exchange M dc hG (hr.disjoint 1 0 (by decide))
    (disjoint_union_right.mpr ⟨hr.disjoint 1 2 (by decide),hr.disjoint 1 3 (by decide)⟩)
    (disjoint_union_right.mpr ⟨hr.disjoint 0 2 (by decide),hr.disjoint 0 3 (by decide)⟩) hw.symm
  rw [eval_value]
  unfold value
  rw [e,hr.treatment,hr.outcome]
  exact inner_effect dc hG M x hr hp

end

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hr hc card M x
  unfold H at hc
  induction hc with
  | base R h =>
    rcases h with h | h
    · exact base_case (dc n card) hG M x hr h
    · exact via_effect (dc n card) hG M x hr h
  | step R i v hv hd _ ih =>
    exact ((removal (dc n card) hG M x hr i v hv).1 hd).trans (ih (binding_remove hr i v))

end Two

namespace Three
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
/- The step W_1 leads to Shape00. We adapt its set proof here, with
the criteria and removal rules numbered as in H_1. -/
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

theorem chain (A Y W : Finset ι) (z : ∀ j, V j) :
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
  simp only [chain]
  exact sum_cond_set M hAY hAW x

theorem weights_one {A W : Finset ι} (hAW : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A W z = 1 := by
  simpa [cond, div_self (marg_ne M W x)] using
    sum_cond_set M (disjoint_empty_right A) hAW x

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem obs_rule1 {Y Z W : Finset ι} (hYZ : Disjoint Y Z)
    (hYW : Disjoint Y W) (hZW : Disjoint Z W) (hs : DSep G Y Z W)
    (x : ∀ j, V j) :
    cond M.joint Y (Z ∪ W) x = cond M.joint Y W x := by
  have h := dc.rule1 G hG M ∅ Y Z W x x (fun _ _ => rfl)
    (disjoint_empty_left _) (disjoint_empty_left _) (disjoint_empty_left _)
    hYZ hYW hZW (by simpa using hs)
  simpa only [Model.doJoint_empty] using h

/-- The weights may condition on S instead of W if the two weights
agree, or if the outcome ignores the variable being averaged out. -/
theorem average_between {Y A W S : Finset ι}
    (hYA : Disjoint Y A) (hYW : Disjoint Y W) (hAW : Disjoint A W)
    (hAS : Disjoint A S)
    (hs : DSep G Y A W ∨ ∀ z, cond M.joint A S z = cond M.joint A W z)
    (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A S z * cond M.joint Y (A ∪ W) z =
      cond M.joint Y W x := by
  rcases hs with hy | he
  · calc
      _ = ∑ z ∈ off A x, cond M.joint A S z * cond M.joint Y W x := by
        refine sum_congr rfl fun z hz => ?_
        rw [obs_rule1 M dc hG hYA hYW hAW hy z,
          cond_congr M.joint Y W (fixed_off (disjoint_union_right.mpr ⟨hYA.symm, hAW⟩) hz)]
      _ = _ := by rw [← Finset.sum_mul, weights_one M hAS, one_mul]
  · simp only [he]
    exact total M hYA.symm hAW x

theorem average {T Y A W : Finset ι}
    (hTA : Disjoint T A) (hYA : Disjoint Y A) (hTW : Disjoint T W)
    (hYW : Disjoint Y W) (hAW : Disjoint A W)
    (hs : DSep G T A W ∨ DSep G Y A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A (T ∪ W) z * cond M.joint Y (A ∪ W) z =
      cond M.joint Y W x := by
  apply average_between M dc hG hYA hYW hAW (disjoint_union_right.mpr ⟨hTA.symm, hAW⟩)
  exact hs.symm.imp_right fun ht => obs_rule1 M dc hG hTA.symm hAW hTW ht.symm

noncomputable def adjust (T Y A : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off A x, cond M.joint A T z * cond M.joint Y A z

omit dc hG in
theorem split_off {A : Finset ι} {v : ι} (hv : v ∉ A) (x : ∀ j, V j)
    (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off ({v} ∪ A) x, f z = ∑ z ∈ off A x, ∑ w ∈ off {v} z, f w := by
  have one (z : ∀ j, V j) :
      ∑ w ∈ off {v} z, f w = ∑ u : V v, f (Function.update z v u) := by
    simpa [off_empty] using sum_off_insert (notMem_empty v) z f
  rw [singleton_union, sum_off_insert hv]
  simp only [one]

noncomputable def weighted (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off A x, cond M.joint A B z * cond M.joint Y (T ∪ A) z

/-- Split P(v,A | B) by the chain rule and average over v first. -/
theorem weighted_remove {T Y A B : Finset ι} {v : ι}
    (hv : v ∉ A) (ht : Disjoint T ({v} ∪ A)) (hy : Disjoint Y ({v} ∪ A))
    (hb : Disjoint B ({v} ∪ A)) (hyt : Disjoint Y T)
    (hs : DSep G Y {v} (T ∪ A) ∨
      ∀ z, cond M.joint {v} (B ∪ A) z = cond M.joint {v} (T ∪ A) z)
    (x : ∀ j, V j) :
    weighted M T Y ({v} ∪ A) B x = weighted M T Y A B x := by
  obtain ⟨htv, _⟩ := disjoint_union_right.mp ht
  obtain ⟨hyv, hya⟩ := disjoint_union_right.mp hy
  obtain ⟨hbv, _⟩ := disjoint_union_right.mp hb
  have hva : Disjoint {v} A := disjoint_singleton_left.mpr hv
  have hvb : Disjoint {v} (B ∪ A) := disjoint_union_right.mpr ⟨hbv.symm, hva⟩
  have hav := average_between M dc hG hyv (disjoint_union_right.mpr ⟨hyt, hya⟩)
    (disjoint_union_right.mpr ⟨htv.symm, hva⟩) hvb hs
  unfold weighted
  rw [split_off hv, union_left_comm T {v} A]
  refine sum_congr rfl fun z _ => ?_
  rw [← hav z, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have e := cond_congr M.joint A B (fixed_off (disjoint_union_right.mpr ⟨hva, hbv.symm⟩) hw)
  rw [← e, union_comm B A, ← mul_assoc, chain, union_comm A {v}]

theorem adjust_remove {T Y A : Finset ι} {v : ι}
    (hv : v ∉ A) (ht : Disjoint T ({v} ∪ A)) (hy : Disjoint Y ({v} ∪ A))
    (hs : DSep G T {v} A ∨ DSep G Y {v} A) (x : ∀ j, V j) :
    adjust M T Y ({v} ∪ A) x = adjust M T Y A x := by
  obtain ⟨htv, hta⟩ := disjoint_union_right.mp ht
  have hva : Disjoint {v} A := disjoint_singleton_left.mpr hv
  simpa only [weighted, adjust, empty_union] using
    weighted_remove M dc hG hv (disjoint_empty_left _) hy ht (disjoint_empty_right _)
      (by rw [empty_union]; exact hs.symm.imp_right fun h =>
        obs_rule1 M dc hG htv.symm hva hta h.symm) x

theorem adjust_erase {T Y A : Finset ι} {v : ι}
    (hv : v ∈ A) (ht : Disjoint T A) (hy : Disjoint Y A)
    (hs : DSep G T {v} (A \ {v}) ∨ DSep G Y {v} (A \ {v})) (x : ∀ j, V j) :
    adjust M T Y A x = adjust M T Y (A \ {v}) x := by
  have eu : {v} ∪ (A \ {v}) = A := by
    rw [sdiff_singleton_eq_erase, singleton_union, insert_erase hv]
  have e := adjust_remove M dc hG (v := v) (A := A \ {v}) (by simp)
    (by rw [eu]; exact ht) (by rw [eu]; exact hy) hs x
  rwa [eu] at e

theorem adjust_base {t y : ι} {A : Finset ι} (hty : Disjoint ({t} : Finset ι) {y})
    (hta : Disjoint {t} A) (hya : Disjoint {y} A)
    (hc : (DSep (bar G {t}) {t} {y} ∅ ∧ DSep G {t} A ∅) ∨
          (DSep (bar G {t}) {t} {y} ∅ ∧ DSep G A {y} ∅) ∨
          (DSep (under G {t}) {t} {y} ∅ ∧ DSep G {t} {y} A)) (x : ∀ j, V j) :
    adjust M {t} {y} A x = M.effect t y x := by
  rw [M.effect_eq_cond hG]
  have drop (hb : DSep (bar G {t}) {t} {y} ∅)
      (hs : DSep G {t} A ∅ ∨ DSep G {y} A ∅) :
      adjust M {t} {y} A x = cond (M.doJoint {t} x) {y} ∅ x := by
    have h3 := dc.rule3 G hG M ∅ {y} {t} ∅ x x (fun _ _ => rfl)
      (by simp) (by simp) (by simp) hty.symm (by simp) (by simp) (by simpa using hb.symm)
    have hav := average M dc hG hta hya (disjoint_empty_right _) (disjoint_empty_right _)
      (disjoint_empty_right _) hs x
    simp only [empty_union, Model.doJoint_empty] at h3
    simpa only [adjust, union_empty] using hav.trans h3.symm
  rcases hc with ⟨hb, ht⟩ | ⟨hb, hy⟩ | ⟨hu, hs⟩
  · exact drop hb (.inl ht)
  · exact drop hb (.inr hy.symm)
  · have h2 := dc.rule2 G hG M ∅ {y} {t} ∅ x x (fun _ _ => rfl)
      (by simp) (by simp) (by simp) hty.symm (by simp) (by simp) (by simpa using hu.symm)
    simp only [empty_union, union_empty, Model.doJoint_empty] at h2
    have hall := total M hya.symm hta.symm x
    rw [union_comm A {t}] at hall
    simp only [obs_rule1 M dc hG hty.symm hya hta hs.symm] at hall
    exact hall.trans h2

end Probability

theorem binding_remove {k n : ℕ} {R : Fin (k + 2) → Finset (Fin n)}
    {t y : Fin n} (hb : Binding R t y) (i : Fin k) (v : Fin n) :
    Binding (remove R i v) t y := by
  have sub (j : Fin (k + 2)) : remove R i v j ⊆ R j := by
    unfold remove
    by_cases hj : j = i.succ.succ
    · subst j
      rw [Function.update_self]
      exact sdiff_subset
    · rw [Function.update_of_ne hj]
  refine ⟨?_, ?_, fun j l hjl => disjoint_of_subset_left (sub j)
    (disjoint_of_subset_right (sub l) (hb.disjoint j l hjl))⟩
  · unfold remove
    rw [Function.update_of_ne (show (0 : Fin (k+2)) ≠ i.succ.succ by
      intro e
      have he := congrArg Fin.val e
      change 0 = i.val + 1 + 1 at he
      omega)]
    exact hb.treatment
  · unfold remove
    rw [Function.update_of_ne (show (1 : Fin (k+2)) ≠ i.succ.succ by
      intro e
      have he := congrArg Fin.val e
      change 1 = i.val + 1 + 1 at he
      omega)]
    exact hb.outcome

theorem simpler (dc : DoCalculusAll) {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) {R : Fin 3 → Finset (Fin n)} {t y : Fin n} (hb : Binding R t y)
    (hp : C_1_1.pruned D_1_1 n G R) (card : Fin n → ℕ)
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    adjust M (R 0) (R 1) (R 2) x = M.effect t y x := by
  change Crit.Pruned C_1_1 D_1_1 G R at hp
  induction hp with
  | base R hc =>
    have hty := hb.disjoint 0 1 (by decide)
    have hta := hb.disjoint 0 2 (by decide)
    have hya := hb.disjoint 1 2 (by decide)
    simp [C_1_1, Crit.HoldsSets, Mut.graphSets, roleUnion] at hc
    simp only [hb.treatment, hb.outcome] at hty hta hya hc ⊢
    exact adjust_base M (dc n card) hG hty hta hya hc x
  | step R i v hv hd _ ih =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change v ∈ R 2 at hv
    have hs : DSep G (R 0) {v} (R 2 \ {v}) ∨ DSep G (R 1) {v} (R 2 \ {v}) := by
      simp [D_1_1, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      exact hd
    rw [adjust_erase M (dc n card) hG hv (hb.disjoint 0 2 (by decide))
      (hb.disjoint 1 2 (by decide)) hs x]
    exact ih (binding_remove hb 0 v)

section GraphLemmas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem iterate_fixed_card (f : Finset ι → Finset ι) (S : Finset ι)
    (hf : ∀ U, U ⊆ f U) :
    f ((f^[Fintype.card ι]) S) = (f^[Fintype.card ι]) S := by
  have lower : ∀ m, f ((f^[m]) S) ≠ (f^[m]) S → m ≤ ((f^[m]) S).card := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro hn
      have hm : f ((f^[m]) S) ≠ (f^[m]) S := fun e => hn (by rw [e, e])
      have ht := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hf ((f^[m]) S), Ne.symm hm⟩)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hm) ht)
  by_contra h
  have ht := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨hf ((f^[Fintype.card ι]) S), Ne.symm h⟩)
  exact (not_lt_of_ge (Finset.card_le_univ _)) (lt_of_le_of_lt (lower _ h) ht)

theorem mem_ancestors_iff {G : Graph ι} {S : Finset ι} {u : ι} :
    u ∈ ancestors G S ↔ ∃ v ∈ S, Relation.ReflTransGen (fun i j => j ∈ G i) v u := by
  have grow (m : ℕ) : ∀ i ∈ (addParents G)^[m] S,
      ∃ v ∈ S, Relation.ReflTransGen (fun i j => j ∈ G i) v i := by
    induction m with
    | zero => exact fun i hi => ⟨i, hi, .refl⟩
    | succ m ih =>
      intro i hi
      rw [Function.iterate_succ_apply', addParents, mem_union, mem_filter] at hi
      rcases hi with hi | ⟨_, j, hj, he⟩
      · exact ih i hi
      · obtain ⟨v, hv, hp⟩ := ih j hj
        exact ⟨v, hv, hp.tail he⟩
  refine ⟨grow _ u, ?_⟩
  rintro ⟨v, hv, hp⟩
  have base (m : ℕ) : S ⊆ (addParents G)^[m] S := by
    induction m with
    | zero => exact Subset.rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (subset_union_left)
  have fixed : addParents G (ancestors G S) = ancestors G S :=
    iterate_fixed_card (addParents G) S (fun _ => subset_union_left)
  induction hp with
  | refl => exact base _ hv
  | tail _ he ih =>
    rw [← fixed]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, _, ih, he⟩)

omit [Fintype ι] [DecidableEq ι] in
theorem path_from_root {G : Graph ι} {v u : ι}
    (hr : G v = ∅) (hp : Relation.ReflTransGen (fun i j => j ∈ G i) v u) : u = v := by
  induction hp with
  | refl => rfl
  | tail _ he ih => simp [ih, hr] at he

theorem ancestors_roots_sub {G H : Graph ι} (hGH : G.Sub H)
    {U S : Finset ι} (hr : ∀ v ∈ S, G v = ∅) :
    ancestors G (U ∪ S) ⊆ ancestors H U ∪ S := by
  intro u hu
  obtain ⟨v, hv, hp⟩ := mem_ancestors_iff.mp hu
  rcases mem_union.mp hv with hv | hv
  · exact mem_union_left _ (mem_ancestors_iff.mpr
      ⟨v, hv, Relation.ReflTransGen.mono (fun i _ he => hGH i he) _ _ hp⟩)
  · exact mem_union_right _ ((path_from_root (hr v hv) hp).symm ▸ hv)

/-- Adding roots to the conditioning set preserves separation. In the
ancestral graph this adds at most the roots themselves, which have no
parents to join by moralization. -/
theorem dsep_add_roots {G H : Graph ι} (hGH : G.Sub H)
    {X Y S Z : Finset ι} (hr : ∀ v ∈ S, G v = ∅) (hd : DSep H X Y Z) :
    DSep G X Y (S ∪ Z) := by
  have go (U W : Finset ι) (h : DSepDir H U W Z) : DSepDir G U W (S ∪ Z) := by
    let D := ancestors G (U ∪ W ∪ (S ∪ Z))
    let E := ancestors H (U ∪ W ∪ Z)
    have hDE : D ⊆ E ∪ S := by
      unfold D E
      rw [union_comm S Z, ← union_assoc]
      exact ancestors_roots_sub hGH hr
    have edge {i j : ι} (hi : i ∉ S) (hj : j ∉ S) (he : moralAdj G D i j) :
        moralAdj H E i j := by
      refine ⟨(mem_union.mp (hDE he.1)).resolve_right hi,
        (mem_union.mp (hDE he.2.1)).resolve_right hj, ?_⟩
      rcases he.2.2 with hij | hji | ⟨c, hc, hic, hjc⟩
      · exact Or.inl (hGH i hij)
      · exact Or.inr (Or.inl (hGH j hji))
      · have hcS : c ∉ S := fun h => by simp [hr c h] at hic
        exact Or.inr (Or.inr ⟨c, (mem_union.mp (hDE hc)).resolve_right hcS,
          hGH c hic, hGH c hjc⟩)
    have reach (m : ℕ) : ∀ j ∈ (addNeighbours G D (S ∪ Z))^[m] (U \ (S ∪ Z)),
        j ∉ S ∧ j ∈ (addNeighbours H E Z)^[m] (U \ Z) := by
      induction m with
      | zero =>
        intro j hj
        obtain ⟨hu, hn⟩ := mem_sdiff.mp hj
        exact ⟨fun hs => hn (mem_union_left _ hs),
          mem_sdiff.mpr ⟨hu, fun hz => hn (mem_union_right _ hz)⟩⟩
      | succ m ih =>
        intro j hj
        rw [Function.iterate_succ_apply', addNeighbours, mem_union, mem_filter] at hj
        rw [Function.iterate_succ_apply']
        rcases hj with hj | ⟨_, hjS, i, hi, hij⟩
        · exact ⟨(ih j hj).1, mem_union_left _ (ih j hj).2⟩
        · rw [mem_union, not_or] at hjS
          exact ⟨hjS.1, mem_union_right _ (mem_filter.mpr
            ⟨mem_univ _, hjS.2, i, (ih i hi).2, edge (ih i hi).1 hjS.1 hij⟩)⟩
    apply Finset.disjoint_left.mpr
    intro j h1 h2
    obtain ⟨hw, hn⟩ := mem_sdiff.mp h2
    exact Finset.disjoint_left.mp h (reach _ j h1).2
      (mem_sdiff.mpr ⟨hw, fun hz => hn (mem_union_right _ hz)⟩)
  exact ⟨go X Y hd.1, go Y X hd.2⟩

theorem dsep_with_roots {G H : Graph ι} (hGH : G.Sub H)
    {X Y S : Finset ι} (hr : ∀ v ∈ S, G v = ∅) (hd : DSep H X Y ∅) :
    DSep G X Y S := by
  simpa only [union_empty] using dsep_add_roots hGH hr hd

theorem dsep_root {G : Graph ι} {u : ι} {V : Finset ι} (hu : G u = ∅)
    (hn : u ∉ ancestors G V) : DSep G V {u} ∅ := by
  have iso (W : Finset ι) (hW : W ⊆ V ∪ {u}) (i : ι) :
      ¬ moralAdj G (ancestors G W) u i := by
    have noChild {c : ι} (hc : c ∈ ancestors G W) (he : u ∈ G c) : False := by
      obtain ⟨w, hw, hp⟩ := mem_ancestors_iff.mp hc
      rcases mem_union.mp (hW hw) with hv | hw'
      · exact hn (mem_ancestors_iff.mpr ⟨w, hv, hp.tail he⟩)
      · have e := (path_from_root (v := w) (by rw [mem_singleton.mp hw', hu]) hp).trans
          (mem_singleton.mp hw')
        simp [e, hu] at he
    rintro ⟨_, hi, he | he | ⟨c, hc, he, _⟩⟩
    · simp [hu] at he
    · exact noChild hi he
    · exact noChild hc he
  have dir (X Y : Finset ι) (hXY : X ∪ Y ⊆ V ∪ {u}) (hd : Disjoint X Y)
      (hside : X = {u} ∨ Y = {u}) : DSepDir G X Y ∅ := by
    let W := ancestors G (X ∪ Y ∪ ∅)
    have hi (i : ι) : ¬ moralAdj G W u i := iso _ (by simpa only [union_empty] using hXY) i
    have hj (i : ι) : ¬ moralAdj G W i u := by
      rintro ⟨h1, h2, he | he | ⟨c, hc, hci, hcu⟩⟩
      · exact hi i ⟨h2, h1, Or.inr (Or.inl he)⟩
      · exact hi i ⟨h2, h1, Or.inl he⟩
      · exact hi i ⟨h2, h1, Or.inr (Or.inr ⟨c, hc, hcu, hci⟩)⟩
    rcases hside with rfl | rfl
    · have fixed : addNeighbours G W ∅ {u} = {u} := by
        ext i
        simp [addNeighbours, hi]
      unfold DSepDir
      change Disjoint ((addNeighbours G W ∅)^[Fintype.card ι] ({u} \ ∅)) (Y \ ∅)
      simpa only [sdiff_empty, Function.iterate_fixed fixed] using hd
    · have hnX : u ∉ X := disjoint_singleton_right.mp hd
      have reach (m : ℕ) : u ∉ (addNeighbours G W ∅)^[m] (X \ ∅) := by
        induction m with
        | zero => simpa using hnX
        | succ m ih => simpa [Function.iterate_succ_apply', addNeighbours, hj] using ih
      unfold DSepDir
      simpa only [sdiff_empty, disjoint_singleton_right] using (show
        u ∉ (addNeighbours G W ∅)^[Fintype.card ι] (X \ ∅) from reach _)
  have hd : Disjoint V {u} := disjoint_singleton_right.mpr fun huv =>
    hn (mem_ancestors_iff.mpr ⟨u, huv, .refl⟩)
  exact ⟨dir _ _ Subset.rfl hd (Or.inr rfl),
    dir _ _ (by rw [union_comm]) hd.symm (Or.inl rfl)⟩

omit [Fintype ι] in
theorem bar_sub (G : Graph ι) (S : Finset ι) : (bar G S).Sub G := by
  intro i
  by_cases h : i ∈ S <;> simp [bar, h]


theorem dsep_drop {G : Graph ι} {t : ι} {U : Finset ι}
    (hn : t ∉ ancestors G U) : DSep (bar G {t}) U {t} ∅ := by
  apply dsep_root (by simp [bar])
  intro ht
  obtain ⟨v, hv, hp⟩ := mem_ancestors_iff.mp ht
  exact hn (mem_ancestors_iff.mpr
    ⟨v, hv, Relation.ReflTransGen.mono (fun i _ h => bar_sub G {t} i h) _ _ hp⟩)

theorem dsep_drop_after {G : Graph ι} {t : ι} {W U : Finset ι}
    (hn : t ∉ ancestors (bar G W) U) :
    DSep (bar (bar G W) {t}) U {t} W := by
  refine dsep_with_roots (fun _ => Subset.rfl) ?_ (dsep_drop hn)
  intro i hi
  simp [bar, hi]

theorem dsep_exchange {G : Graph ι} {T W U : Finset ι}
    (hs : DSep (under G W) U W ∅) :
    DSep (under (bar G T) W) U W T := by
  refine dsep_with_roots (G := under (bar G T) W) (H := under G W) ?_ ?_ hs
  · intro i j hj
    exact mem_sdiff.mpr ⟨bar_sub G T i (mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2⟩
  intro i hi
  simp [bar, under, hi]

/-- With no conditioning, moral reachability from X includes its ancestors
and cannot meet the ancestors of a separated set Y. -/
theorem no_common {G : Graph ι} {X Y : Finset ι}
    (hs : DSep G X Y ∅) : Disjoint (ancestors G X) (ancestors G Y) := by
  let D := ancestors G (X ∪ Y ∪ ∅)
  let f := addNeighbours G D ∅
  let R := f^[Fintype.card ι] (X \ ∅)
  have start (m : ℕ) : X ⊆ f^[m] (X \ ∅) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans subset_union_left
  have stop : Disjoint R (Y \ ∅) := hs.1
  have fixed : f R = R := iterate_fixed_card f _ (fun _ => subset_union_left)
  have step {i j : ι} (hi : i ∈ R) (he : moralAdj G D i j) : j ∈ R := by
    rw [← fixed]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, notMem_empty _, i, hi, he⟩)
  have same {v u : ι} (hv : v ∈ X ∪ Y ∪ ∅)
      (p : Relation.ReflTransGen (fun i j => j ∈ G i) v u) :
      u ∈ R ↔ v ∈ R := by
    induction p with
    | refl => exact Iff.rfl
    | @tail i j p he ih =>
      have hi : i ∈ D := mem_ancestors_iff.mpr ⟨v, hv, p⟩
      have hj : j ∈ D := mem_ancestors_iff.mpr ⟨v, hv, p.tail he⟩
      exact Iff.trans ⟨fun h => step h ⟨hj, hi, .inr (.inl he)⟩,
        fun h => step h ⟨hi, hj, .inl he⟩⟩ ih
  refine disjoint_left.mpr ?_
  intro u hx hy
  obtain ⟨v, hv, pv⟩ := mem_ancestors_iff.mp hx
  obtain ⟨w, hw, pw⟩ := mem_ancestors_iff.mp hy
  have hu : u ∈ R := (same (mem_union_left _ (mem_union_left _ hv)) pv).mpr (start _ hv)
  have hwr := (same (mem_union_left _ (mem_union_right _ hw)) pw).mp hu
  exact disjoint_left.mp stop hwr (by simpa using hw)

/-- Follow a path backwards. Each ancestor either still reaches the target
after cutting incoming edges to B, or reaches B without leaving B again. -/
theorem cut_path {G : Graph ι} {t : ι} {B Y : Finset ι}
    (ht : t ∈ ancestors G Y) :
    t ∈ ancestors (bar G B) Y ∨ t ∈ ancestors (under G B) B := by
  obtain ⟨y, hy, p⟩ := mem_ancestors_iff.mp ht
  clear ht
  induction p with
  | refl => exact .inl (mem_ancestors_iff.mpr ⟨y, hy, .refl⟩)
  | @tail i j p he ih =>
    by_cases hj : j ∈ B
    · exact .inr (mem_ancestors_iff.mpr ⟨j, hj, .refl⟩)
    have e : j ∈ under G B i := mem_sdiff.mpr ⟨he, hj⟩
    by_cases hi : i ∈ B
    · exact .inr (mem_ancestors_iff.mpr ⟨i, hi, .single e⟩)
    rcases ih with h | h
    · obtain ⟨v, hv, q⟩ := mem_ancestors_iff.mp h
      exact .inl (mem_ancestors_iff.mpr ⟨v, hv, q.tail (by simpa [bar, hi] using he)⟩)
    · obtain ⟨v, hv, q⟩ := mem_ancestors_iff.mp h
      exact .inr (mem_ancestors_iff.mpr ⟨v, hv, q.tail e⟩)

/-- A path to A in the graph with incoming edges to B cut would make
t a common ancestor of B and A in the graph with outgoing edges cut. -/
theorem cut_middle {G : Graph ι} {t : ι} {A B Y : Finset ι}
    (htb : t ∉ B) (hy : t ∈ ancestors G Y) (hby : t ∉ ancestors (bar G B) Y)
    (hs : DSep (under G B) B A ∅) : t ∉ ancestors (bar G B) A := by
  have ht := (cut_path (B := B) hy).resolve_left hby
  intro hpath
  apply disjoint_left.mp (no_common hs) ht
  obtain ⟨a, ha, p⟩ := mem_ancestors_iff.mp hpath
  refine mem_ancestors_iff.mpr ⟨a, ha, ?_⟩
  clear hy hby ht hpath
  induction p with
  | refl => exact .refl
  | @tail i j p he ih =>
    have hi : i ∉ B := fun h => by simp [bar, h] at he
    exact (ih hi).tail (mem_sdiff.mpr ⟨bar_sub G B i he, htb⟩)

end GraphLemmas


section Serial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

theorem sum_off_union {A B : Finset ι} (hab : Disjoint A B)
    (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ w ∈ off (A ∪ B) x, f w = ∑ z ∈ off B x, ∑ w ∈ off A z, f w := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert v A hv ih =>
    obtain ⟨hvb, hab'⟩ := disjoint_insert_left.mp hab
    have hv' : v ∉ A ∪ B := by simp [hv, hvb]
    rw [insert_union, sum_off_insert hv', ih hab']
    exact sum_congr rfl fun z _ => (sum_off_insert hv z f).symm

/-- The two formulas differ only in the additional conditioning set U
of the outcome. U is T for F, and empty after applying W_1. -/
noncomputable def twoStage (T Y A B U : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A B z *
    (cond M.joint B T z * cond M.joint Y (U ∪ A) z)

theorem twoStage_sum_B {T Y A B U : Finset ι} (hab : Disjoint A B)
    (hyb : Disjoint Y B) (hub : Disjoint U B) (x : ∀ j, V j) :
    twoStage M T Y A B U x =
      ∑ z ∈ off A x, adjust M T A B z * cond M.joint Y (U ∪ A) z := by
  unfold twoStage adjust
  rw [union_comm A B, sum_off_union hab.symm]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun w hw => ?_
  have hd : Disjoint B (Y ∪ (U ∪ A)) :=
    disjoint_union_right.mpr ⟨hyb.symm, disjoint_union_right.mpr ⟨hub.symm, hab.symm⟩⟩
  rw [cond_congr M.joint Y (U ∪ A) (fixed_off hd hw), ← mul_assoc,
    mul_comm (cond M.joint A B w)]

theorem twoStage_sum_A {T Y A B U : Finset ι} (hab : Disjoint A B)
    (hta : Disjoint T A) (x : ∀ j, V j) :
    twoStage M T Y A B U x =
      ∑ z ∈ off B x, cond M.joint B T z * weighted M U Y A B z := by
  unfold twoStage weighted
  rw [sum_off_union hab]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [cond_congr M.joint B T (fixed_off (disjoint_union_right.mpr ⟨hab, hta.symm⟩) hw),
    mul_left_comm]

noncomputable def serial (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  twoStage M T Y A B ∅ x

theorem sum_B {T Y A B : Finset ι} (hab : Disjoint A B) (hyb : Disjoint Y B)
    (x : ∀ j, V j) :
    serial M T Y A B x =
      ∑ z ∈ off A x, adjust M T A B z * cond M.joint Y A z := by
  simpa only [serial, empty_union] using
    twoStage_sum_B M (T := T) hab hyb (disjoint_empty_left _) x

theorem sum_A {T Y A B : Finset ι} (hab : Disjoint A B) (hta : Disjoint T A)
    (x : ∀ j, V j) :
    serial M T Y A B x =
      ∑ z ∈ off B x, cond M.joint B T z * adjust M B Y A z := by
  simpa only [serial, weighted, adjust, empty_union] using
    twoStage_sum_A M (Y := Y) (U := ∅) hab hta x

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem adjust_cond {T A B : Finset ι}
    (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hs : DSep G A T B) (x : ∀ j, V j) :
    adjust M T A B x = cond M.joint A T x := by
  have e := total M hab.symm htb.symm x
  rw [union_comm B T] at e
  simp only [obs_rule1 M dc hG hta.symm hab htb hs] at e
  exact e

theorem via_adjust {T Y A B : Finset ι} (hta : Disjoint T A)
    (htb : Disjoint T B) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hs : DSep G A T B) (x : ∀ j, V j) :
    serial M T Y A B x = adjust M T Y A x := by
  rw [sum_B M hab hyb]
  simp only [adjust_cond M dc hG hta htb hab hs]
  rfl

theorem adjust_ignore {T Y A : Finset ι}
    (hta : Disjoint T A) (hya : Disjoint Y A)
    (hs : DSep G T A ∅ ∨ DSep G Y A ∅) (x : ∀ j, V j) :
    adjust M T Y A x = cond M.joint Y ∅ x := by
  simpa only [adjust, union_empty] using average M dc hG hta hya
    (disjoint_empty_right _) (disjoint_empty_right _) (disjoint_empty_right _) hs x

theorem serial_ignore {T Y A B : Finset ι}
    (hta : Disjoint T A) (htb : Disjoint T B) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hs : DSep G T B ∅ ∨ DSep G B A ∅ ∨ DSep G A Y ∅) (x : ∀ j, V j) :
    serial M T Y A B x = cond M.joint Y ∅ x := by
  rcases or_assoc.mpr hs with hs | hs
  · have hd : DSep G T B ∅ ∨ DSep G A B ∅ := hs.imp_right DSep.symm
    rw [sum_B M hab hyb]
    simp only [adjust_ignore M dc hG htb hab hd]
    simpa only [union_empty] using total M hya.symm (disjoint_empty_right _) x
  · rw [sum_A M hab hta]
    have const (z : ∀ j, V j) (hz : z ∈ off B x) :
        adjust M B Y A z = cond M.joint Y ∅ x := by
      rw [adjust_ignore M dc hG hab.symm hya (.inr hs.symm)]
      exact cond_congr _ _ _ (fixed_off (by simpa using hyb.symm) hz)
    calc
      _ = ∑ z ∈ off B x, cond M.joint B T z * cond M.joint Y ∅ x :=
        sum_congr rfl fun z hz => by rw [const z hz]
      _ = _ := by rw [← Finset.sum_mul, weights_one M htb.symm, one_mul]


/- Total probability under an intervention. The assignments summed over
agree on the intervention, so they all give the same truncated law. -/
omit dc hG in
theorem do_total_given {T A U W : Finset ι} (hta : Disjoint T A)
    (hau : Disjoint A U) (haw : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond (M.doJoint T z) A W z * cond (M.doJoint T z) U (A ∪ W) z =
      cond (M.doJoint T x) U W x := by
  unfold cond
  rw [← sum_marg_set (M.doJoint T x) (disjoint_union_right.mpr ⟨hau, haw⟩) x,
    Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  have he := M.doJoint_congr T (fixed_off hta.symm hz)
  have hn := (M.marg_doJoint_pos T (A ∪ W) z).ne'
  rw [he] at hn ⊢
  rw [marg_congr _ W (fixed_off haw hz), union_left_comm U A W, div_mul_div_comm,
    mul_comm (marg (M.doJoint T x) W x), mul_div_mul_left _ _ hn]

omit dc hG in
theorem do_total {T A U : Finset ι} (hta : Disjoint T A) (hau : Disjoint A U)
    (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond (M.doJoint T z) A ∅ z * cond (M.doJoint T z) U A z =
      cond (M.doJoint T x) U ∅ x := by
  simpa only [union_empty] using do_total_given M hta hau (disjoint_empty_right _) x

theorem exchange_obs {T U : Finset ι} (htu : Disjoint T U)
    (hs : DSep (under G T) T U ∅) (z : ∀ j, V j) :
    cond M.joint U T z = cond (M.doJoint T z) U ∅ z := by
  have h := dc.rule2 G hG M ∅ U T ∅ z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) htu.symm (by simp) (by simp) (by simpa using hs.symm)
  simpa only [union_empty, empty_union, Model.doJoint_empty] using h

/-- Intervene on the conditioning set W, drop t, then return to
observations. This works for an arbitrary set of targets U. -/
theorem serial_exchange {t : ι} {W U : Finset ι}
    (htw : Disjoint {t} W) (htu : Disjoint {t} U) (hwu : Disjoint W U)
    (hs : DSep (under G W) W U ∅) (hn : t ∉ ancestors (bar G W) U)
    (z : ∀ j, V j) :
    cond M.joint U W z = cond (M.doJoint {t} z) U W z := by
  have hin := dc.rule2 G hG M {t} U W ∅ z z (fun _ _ => rfl)
    htu htw (by simp) hwu.symm (by simp) (by simp)
    (by simpa only [union_empty] using dsep_exchange (T := {t}) hs.symm)
  have hdrop := dc.rule3 G hG M W U {t} ∅ z z (fun _ _ => rfl)
    hwu htw.symm (by simp) htu.symm (by simp) (by simp)
    (by simpa using dsep_drop_after hn)
  rw [union_empty, union_comm {t} W, hdrop] at hin
  exact (exchange_obs M dc hG hwu hs z).trans hin.symm

theorem serial_causal {t : ι} {Y A B : Finset ι}
    (hty : Disjoint {t} Y) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hy : t ∈ ancestors G Y) (hby : t ∉ ancestors (bar G B) Y)
    (hay : t ∉ ancestors (bar G A) Y)
    (hsTB : DSep (under G {t}) {t} B ∅) (hsBA : DSep (under G B) B A ∅)
    (hsAY : DSep (under G A) A Y ∅) (x : ∀ j, V j) :
    serial M {t} Y A B x = cond (M.doJoint {t} x) Y ∅ x := by
  have hba := cut_middle (disjoint_singleton_left.mp htb) hy hby hsBA
  have ha (z : ∀ j, V j) : adjust M {t} A B z = cond (M.doJoint {t} z) A ∅ z := by
    unfold adjust
    simp only [exchange_obs M dc hG htb hsTB, serial_exchange M dc hG htb hta hab.symm hsBA hba]
    exact do_total M htb hab.symm z
  rw [sum_B M hab hyb]
  simp only [ha, serial_exchange M dc hG hta hty hya.symm hsAY hay]
  exact do_total M hta hya.symm x

theorem serial_null {t : ι} {Y A B : Finset ι}
    (hty : Disjoint {t} Y) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hn : t ∉ ancestors G Y)
    (hs : DSep G {t} B ∅ ∨ DSep G B A ∅ ∨ DSep G A Y ∅)
    (x : ∀ j, V j) :
    serial M {t} Y A B x = cond (M.doJoint {t} x) Y ∅ x := by
  rw [serial_ignore M dc hG hta htb hya hyb hab hs]
  have h := dc.rule3 G hG M ∅ Y {t} ∅ x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hty.symm (by simp) (by simp) (by simpa using dsep_drop hn)
  simpa only [empty_union, Model.doJoint_empty] using h.symm

end Serial


section BindingProofs

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
variable (M : Model G (fun i => Fin (card i))) (dc : DoCalculusAll) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n} (hb : Binding R t y)
include dc hG hb

theorem serial_direct_case (hc : C_1.sets n G R) (x : ∀ j, Fin (card j)) :
    serial M (R 0) (R 1) (R 2) (R 3) x = M.effect t y x := by
  have hty := hb.disjoint 0 1 (by decide)
  have hta := hb.disjoint 0 2 (by decide)
  have htb := hb.disjoint 0 3 (by decide)
  have hya := hb.disjoint 1 2 (by decide)
  have hyb := hb.disjoint 1 3 (by decide)
  have hab := hb.disjoint 2 3 (by decide)
  simp only [hb.treatment, hb.outcome] at hty hta htb hya hyb ⊢
  rw [M.effect_eq_cond hG]
  simp [Crit.sets, C_1, Crit.HoldsSets, Mut.graphSets, roleUnion, hb.treatment, hb.outcome] at hc
  have drop := serial_null M (dc n card) hG hty hta htb hya hyb hab
  rcases hc with ⟨hn, hs⟩ | ⟨hn, hs⟩ | ⟨hn, hs⟩ | ⟨hy, hby, hay, _, hsTB, hsBA, hsAY⟩
  · exact drop hn (.inl hs) x
  · exact drop hn (.inr (.inl hs)) x
  · exact drop hn (.inr (.inr hs)) x
  · exact serial_causal M (dc n card) hG hty hta htb hya hyb hab
      hy hby hay hsTB hsBA hsAY x

theorem serial_via_case
    (hc : GraphCond.viaWhole W_1_1 ![[0], [1], [2]] (C_1_1.pruned D_1_1) n G R)
    (x : ∀ j, Fin (card j)) :
    serial M (R 0) (R 1) (R 2) (R 3) x = M.effect t y x := by
  obtain ⟨hw, hp⟩ := hc
  simp [W_1_1, Crit.HoldsSets, Mut.graphSets, roleUnion] at hw
  rw [via_adjust M (dc n card) hG (hb.disjoint 0 2 (by decide))
    (hb.disjoint 0 3 (by decide)) (hb.disjoint 1 3 (by decide))
    (hb.disjoint 2 3 (by decide)) hw]
  let S : Fin 3 → Finset (Fin n) := fun i => R i.castSucc
  have he : regroup ![[0], [1], [2]] R = S := by
    funext i
    have hi := (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i
    rcases hi with rfl | rfl | rfl <;> simp [regroup, roleUnion, S]
  rw [he] at hp
  have hb' : Binding S t y :=
    ⟨hb.treatment, hb.outcome, fun i j hij =>
      hb.disjoint i.castSucc j.castSucc (fun e => hij (Fin.castSucc_injective _ e))⟩
  exact simpler dc hG hb' hp card M x

theorem serial_remove_case (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D_1 i).HoldsSets G (isolateRole R i v)) (x : ∀ j, Fin (card j)) :
    serial M (R 0) (R 1) (R 2) (R 3) x =
      serial M (remove R i v 0) (remove R i v 1) (remove R i v 2) (remove R i v 3) x := by
  have hb' := binding_remove hb i v
  have hab := hb.disjoint 2 3 (by decide)
  have hab' := hb'.disjoint 2 3 (by decide)
  have hi := (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i
  rcases hi with rfl | rfl
  · change v ∈ R 2 at hv
    have hs : DSep G (R 3) {v} (R 2 \ {v}) ∨ DSep G (R 1) {v} (R 2 \ {v}) := by
      simp [D_1, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      exact hd
    rw [sum_A M hab (hb.disjoint 0 2 (by decide)),
      sum_A M hab' (hb'.disjoint 0 2 (by decide))]
    refine sum_congr rfl fun z _ => ?_
    rw [adjust_erase M (dc n card) hG hv hab.symm (hb.disjoint 1 2 (by decide)) hs]
    rfl
  · change v ∈ R 3 at hv
    have hs : DSep G (R 2) {v} (R 3 \ {v}) ∨ DSep G (R 0) {v} (R 3 \ {v}) := by
      simp [D_1, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      exact hd
    rw [sum_B M hab (hb.disjoint 1 3 (by decide)),
      sum_B M hab' (hb'.disjoint 1 3 (by decide))]
    refine sum_congr rfl fun z _ => ?_
    rw [adjust_erase M (dc n card) hG hv (hb.disjoint 0 3 (by decide)) hab hs.symm]
    rfl

end BindingProofs

theorem serial_sufficient (dc : DoCalculusAll) {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) {R : Fin 4 → Finset (Fin n)} {t y : Fin n} (hb : Binding R t y)
    (hp : H_1 n G R) (card : Fin n → ℕ)
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    serial M (R 0) (R 1) (R 2) (R 3) x = M.effect t y x := by
  unfold H_1 at hp
  induction hp with
  | base R hc =>
    rcases hc with hc | hc
    · exact serial_direct_case M dc hG hb hc x
    · exact serial_via_case M dc hG hb hc x
  | step R i v hv hd _ ih =>
    exact (serial_remove_case M dc hG hb i v hv hd x).trans (ih (binding_remove hb i v))

section Shape03Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

/-- When the outcome ignores A given T, the inner average is constant
on all assignments of B. -/
theorem outcome_ignores_A {T Y A B : Finset ι}
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hs : DSep G Y A T) (x : ∀ j, V j) :
    twoStage M T Y A B T x = cond M.joint Y T x := by
  rw [twoStage_sum_A M hab hta]
  have hav (z : ∀ j, V j) : weighted M T Y A B z = cond M.joint Y T z := by
    unfold weighted
    rw [union_comm T A]
    exact average_between M dc hG hya hty.symm hta.symm hab (.inl hs) z
  calc
    _ = ∑ z ∈ off B x, cond M.joint B T z * cond M.joint Y T x := by
      refine sum_congr rfl fun z hz => ?_
      rw [hav, cond_congr M.joint Y T
        (fixed_off (disjoint_union_right.mpr ⟨hyb.symm, htb.symm⟩) hz)]
    _ = _ := by rw [← Finset.sum_mul, weights_one M htb.symm, one_mul]

/-- When B screens A from T, the B sum gives P(A | T). -/
theorem screened {T Y A B : Finset ι}
    (hta : Disjoint T A) (htb : Disjoint T B) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (hab : Disjoint A B) (hs : DSep G A T B)
    (x : ∀ j, V j) :
    twoStage M T Y A B T x = cond M.joint Y T x := by
  rw [twoStage_sum_B M hab hyb htb]
  simp only [adjust_cond M dc hG hta htb hab hs]
  rw [union_comm T A]
  exact total M hya.symm hta.symm x

/-- In the last two branches the B sum gives P(A). Rule 3 identifies
this with the law of A under intervention, and Rule 2 identifies the
conditional outcome law under that same intervention. -/
theorem adjusted {T Y A B : Finset ι}
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hyt : DSep (under G T) Y T A) (hat : DSep (bar G T) A T ∅)
    (hs : DSep G T B ∅ ∨ DSep G A B ∅) (x : ∀ j, V j) :
    twoStage M T Y A B T x = cond (M.doJoint T x) Y ∅ x := by
  have ha (z : ∀ j, V j) : adjust M T A B z = cond (M.doJoint T z) A ∅ z := by
    rw [adjust_ignore M dc hG htb hab hs]
    have h := dc.rule3 G hG M ∅ A T ∅ z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) hta.symm (by simp) (by simp) (by simpa using hat)
    simpa only [empty_union, Model.doJoint_empty] using h.symm
  have hy (z : ∀ j, V j) : cond M.joint Y (T ∪ A) z = cond (M.doJoint T z) Y A z := by
    have h := dc.rule2 G hG M ∅ Y T A z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) hty.symm hya hta (by simpa using hyt)
    simpa only [empty_union, Model.doJoint_empty] using h
  rw [twoStage_sum_B M hab hyb htb]
  simp only [ha, hy]
  exact do_total M hta hya.symm x

/-- The second removal rule for A equates the weights on v given
B and the remaining A, and given T and the remaining A. -/
theorem weighted_erase {T Y A B : Finset ι} {v : ι}
    (hv : v ∈ A) (hta : Disjoint T A) (hya : Disjoint Y A)
    (hba : Disjoint B A) (hyt : Disjoint Y T)
    (hs : DSep G Y {v} (T ∪ (A \ {v})) ∨
      (DSep G B {v} (A \ {v}) ∧ DSep G T {v} (A \ {v})))
    (x : ∀ j, V j) :
    weighted M T Y A B x = weighted M T Y (A \ {v}) B x := by
  have eu : {v} ∪ (A \ {v}) = A := by
    rw [sdiff_singleton_eq_erase, singleton_union, insert_erase hv]
  have drop {S : Finset ι} (hsa : Disjoint S A) (h : DSep G S {v} (A \ {v}))
      (z : ∀ j, V j) :
      cond M.joint {v} (S ∪ (A \ {v})) z = cond M.joint {v} (A \ {v}) z :=
    obs_rule1 M dc hG (disjoint_singleton_left.mpr (disjoint_right.mp hsa hv))
      disjoint_sdiff (disjoint_of_subset_right sdiff_subset hsa) h.symm z
  have e := weighted_remove M dc hG (v := v) (A := A \ {v}) (by simp)
    (by rw [eu]; exact hta) (by rw [eu]; exact hya) (by rw [eu]; exact hba) hyt
    (hs.imp_right fun h z => (drop hba h.1 z).trans (drop hta h.2 z).symm) x
  rwa [eu] at e

end Shape03Probability

/- W_2 changes only the outcome factor. During the subsequent removals
we keep that factor under intervention, even if W_2 ceases to hold. -/
section InterventionalAverage

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

noncomputable def doAverage (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off A x, adjust M T A B z * cond (M.doJoint T z) Y A z

noncomputable def doWeighted (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off A x, cond M.joint A B z * cond (M.doJoint T z) Y A z

/-- Sum over A first so a variable of A can be integrated out at fixed B. -/
theorem doAverage_sum_A {T Y A B : Finset ι}
    (hta : Disjoint T A) (htb : Disjoint T B) (hyb : Disjoint Y B)
    (hab : Disjoint A B) (x : ∀ j, V j) :
    doAverage M T Y A B x =
      ∑ z ∈ off B x, cond M.joint B T z * doWeighted M T Y A B z := by
  unfold doAverage adjust doWeighted
  calc
    _ = ∑ w ∈ off (B ∪ A) x, cond M.joint B T w *
        (cond M.joint A B w * cond (M.doJoint T w) Y A w) := by
      rw [sum_off_union hab.symm]
      refine sum_congr rfl fun z _ => ?_
      rw [Finset.sum_mul]
      refine sum_congr rfl fun w hw => ?_
      rw [M.doJoint_congr T (fixed_off htb.symm hw),
        cond_congr _ Y A (fixed_off (disjoint_union_right.mpr ⟨hyb.symm, hab.symm⟩) hw),
        mul_assoc]
    _ = _ := by
      rw [union_comm B A, sum_off_union hab]
      refine sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun w hw => ?_
      rw [cond_congr M.joint B T (fixed_off (disjoint_union_right.mpr ⟨hab, hta.symm⟩) hw)]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem unchanged_marg {t : ι} {U : Finset ι}
    (htu : Disjoint {t} U) (hu : t ∉ ancestors G U) (z : ∀ j, V j) :
    marg M.joint U z = marg (M.doJoint {t} z) U z := by
  have h := dc.rule3 G hG M ∅ U {t} ∅ z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) htu.symm (by simp) (by simp)
    (by simpa using dsep_drop hu)
  simp only [empty_union, cond, union_empty, marg_empty, M.sum_doJoint hG, div_one] at h
  simpa only [Model.doJoint_empty] using h.symm

/-- In the first case of D_2, Rule 1 drops B and Rule 3 preserves
both margins in the conditional weight. In the second case Rule 1
under intervention makes the outcome independent of the removed block. -/
theorem integrate_block {t : ι} {Y A B U : Finset ι}
    (hty : Disjoint {t} Y) (hta : Disjoint {t} A) (htu : Disjoint {t} U)
    (hya : Disjoint Y A) (hyu : Disjoint Y U) (hba : Disjoint B A)
    (hbu : Disjoint B U) (hua : Disjoint U A)
    (hs : (DSep G U B A ∧ t ∉ ancestors G A ∧ t ∉ ancestors G U) ∨
      DSep (bar G {t}) U Y A) (x : ∀ j, V j) :
    ∑ z ∈ off U x, cond M.joint U (B ∪ A) z *
      cond (M.doJoint {t} z) Y (U ∪ A) z = cond (M.doJoint {t} x) Y A x := by
  rcases hs with ⟨hs, ha, hu⟩ | hs
  · have hn : t ∉ ancestors G (U ∪ A) := by
      intro h
      obtain ⟨i, hi, hp⟩ := mem_ancestors_iff.mp h
      rcases mem_union.mp hi with hi | hi
      · exact hu (mem_ancestors_iff.mpr ⟨i, hi, hp⟩)
      · exact ha (mem_ancestors_iff.mpr ⟨i, hi, hp⟩)
    have he (z : ∀ j, V j) : cond M.joint U (B ∪ A) z =
        cond (M.doJoint {t} z) U A z := by
      rw [obs_rule1 M dc hG hbu.symm hua hba hs]
      unfold cond
      rw [unchanged_marg M dc hG (disjoint_union_right.mpr ⟨htu, hta⟩) hn,
        unchanged_marg M dc hG hta ha]
    simp only [he]
    exact do_total_given M htu hyu.symm hua x
  · have hd : DSep (bar G {t}) Y U ({t} ∪ A) :=
      dsep_add_roots (fun _ => Subset.rfl) (by intro i hi; simp [bar, hi]) hs.symm
    calc
      _ = ∑ z ∈ off U x, cond M.joint U (B ∪ A) z * cond (M.doJoint {t} x) Y A x := by
        refine sum_congr rfl fun z hz => ?_
        rw [dc.rule1 G hG M {t} Y U A z z (fun _ _ => rfl)
            hty htu hta hyu hya hua hd,
          M.doJoint_congr {t} (fixed_off htu.symm hz),
          cond_congr _ Y A (fixed_off (disjoint_union_right.mpr ⟨hyu.symm, hua⟩) hz)]
      _ = _ := by
        rw [← Finset.sum_mul, weights_one M (disjoint_union_right.mpr ⟨hbu.symm, hua⟩), one_mul]

theorem doWeighted_erase {t v : ι} {Y A B : Finset ι}
    (hv : v ∈ A) (hty : Disjoint {t} Y) (hta : Disjoint {t} A)
    (hya : Disjoint Y A) (hba : Disjoint B A)
    (hs : (DSep G {v} B (A \ {v}) ∧ t ∉ ancestors G (A \ {v}) ∧ t ∉ ancestors G {v}) ∨
      DSep (bar G {t}) {v} Y (A \ {v})) (x : ∀ j, V j) :
    doWeighted M {t} Y A B x = doWeighted M {t} Y (A \ {v}) B x := by
  let S := A \ {v}
  have eu : {v} ∪ S = A := by
    unfold S
    rw [sdiff_singleton_eq_erase, singleton_union, insert_erase hv]
  have split {D : Finset ι} (hd : Disjoint D A) : Disjoint D {v} ∧ Disjoint D S :=
    disjoint_union_right.mp (by rw [eu]; exact hd)
  obtain ⟨htv, hts⟩ := split hta
  obtain ⟨hyv, hys⟩ := split hya
  obtain ⟨hbv, hbs⟩ := split hba
  have hvs : Disjoint {v} S := disjoint_sdiff
  have hav := integrate_block M dc hG hty hts htv hys hyv hbs hbv hvs hs
  change doWeighted M {t} Y A B x = doWeighted M {t} Y S B x
  conv_lhs => rw [← eu]
  unfold doWeighted
  rw [split_off (show v ∉ S by simp [S])]
  refine sum_congr rfl fun z _ => ?_
  rw [← hav z, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have e := cond_congr M.joint S B (fixed_off (disjoint_union_right.mpr ⟨hvs, hbv.symm⟩) hw)
  rw [← e, union_comm B S, ← mul_assoc, chain, union_comm S {v}]

end InterventionalAverage

section Shape03Binding

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
variable (M : Model G (fun i => Fin (card i))) (dc : DoCalculusAll) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n} (hb : Binding R t y)
include dc hG hb

theorem direct_case (hc : C.sets n G R) (x : ∀ j, Fin (card j)) :
    twoStage M (R 0) (R 1) (R 2) (R 3) (R 0) x = M.effect t y x := by
  have hty := hb.disjoint 0 1 (by decide)
  have hta := hb.disjoint 0 2 (by decide)
  have htb := hb.disjoint 0 3 (by decide)
  have hya := hb.disjoint 1 2 (by decide)
  have hyb := hb.disjoint 1 3 (by decide)
  have hab := hb.disjoint 2 3 (by decide)
  simp [Crit.sets, C, Crit.HoldsSets, Mut.graphSets, roleUnion] at hc
  simp only [hb.treatment, hb.outcome] at hty hta htb hya hyb hc ⊢
  rw [M.effect_eq_cond hG]
  rcases hc with ⟨hYA, hYT⟩ | ⟨hAT, hYT⟩ | ⟨hYT, hAT, hAB⟩ | ⟨hYT, hAT, hBT⟩
  · exact (outcome_ignores_A M (dc n card) hG hty hta htb hya hyb hab hYA x).trans
      (exchange_obs M (dc n card) hG hty hYT.symm x)
  · exact (screened M (dc n card) hG hta htb hya hyb hab hAT x).trans
      (exchange_obs M (dc n card) hG hty hYT.symm x)
  · exact adjusted M (dc n card) hG hty hta htb hya hyb hab hYT hAT (.inr hAB) x
  · exact adjusted M (dc n card) hG hty hta htb hya hyb hab hYT hAT (.inl hBT.symm) x

omit dc hG hb in
theorem regroup_identity : regroup ![[0], [1], [2], [3]] R = R := by
  funext i
  have hi := (show ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) i
  rcases hi with rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]

theorem via_case
    (hc : GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] H_1 n G R)
    (x : ∀ j, Fin (card j)) :
    twoStage M (R 0) (R 1) (R 2) (R 3) (R 0) x = M.effect t y x := by
  obtain ⟨hw, hp⟩ := hc
  rw [regroup_identity] at hp
  simp [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion] at hw
  refine Eq.trans ?_ (serial_sufficient dc hG hb hp card M x)
  have drop := obs_rule1 M (dc n card) hG (hb.disjoint 1 0 (by decide))
    (hb.disjoint 1 2 (by decide)) (hb.disjoint 0 2 (by decide)) hw
  simp only [serial, twoStage, empty_union, drop]

theorem remove_case (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (x : ∀ j, Fin (card j)) :
    twoStage M (R 0) (R 1) (R 2) (R 3) (R 0) x =
      twoStage M (remove R i v 0) (remove R i v 1) (remove R i v 2)
        (remove R i v 3) (remove R i v 0) x := by
  have hb' := binding_remove hb i v
  have hab := hb.disjoint 2 3 (by decide)
  have hab' := hb'.disjoint 2 3 (by decide)
  have hi := (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i
  rcases hi with rfl | rfl
  · change v ∈ R 2 at hv
    have hs : DSep G (R 1) {v} (R 0 ∪ (R 2 \ {v})) ∨
        (DSep G (R 3) {v} (R 2 \ {v}) ∧ DSep G (R 0) {v} (R 2 \ {v})) := by
      simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      exact hd
    rw [twoStage_sum_A M hab (hb.disjoint 0 2 (by decide)),
      twoStage_sum_A M hab' (hb'.disjoint 0 2 (by decide))]
    refine sum_congr rfl fun z _ => ?_
    rw [weighted_erase M (dc n card) hG hv (hb.disjoint 0 2 (by decide))
      (hb.disjoint 1 2 (by decide)) hab.symm (hb.disjoint 1 0 (by decide)) hs]
    rfl
  · change v ∈ R 3 at hv
    have hs : DSep G (R 2) {v} (R 3 \ {v}) ∨ DSep G (R 0) {v} (R 3 \ {v}) := by
      simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      exact hd
    rw [twoStage_sum_B M hab (hb.disjoint 1 3 (by decide)) (hb.disjoint 0 3 (by decide)),
      twoStage_sum_B M hab' (hb'.disjoint 1 3 (by decide)) (hb'.disjoint 0 3 (by decide))]
    refine sum_congr rfl fun z _ => ?_
    rw [adjust_erase M (dc n card) hG hv (hb.disjoint 0 3 (by decide)) hab hs.symm]
    rfl

theorem doAverage_remove_case (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D_2 i).HoldsSets G (isolateRole R i v)) (x : ∀ j, Fin (card j)) :
    doAverage M (R 0) (R 1) (R 2) (R 3) x =
      doAverage M (remove R i v 0) (remove R i v 1) (remove R i v 2) (remove R i v 3) x := by
  have hab := hb.disjoint 2 3 (by decide)
  have hi := (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i
  rcases hi with rfl | rfl
  · change v ∈ R 2 at hv
    have hs : (DSep G {v} (R 3) (R 2 \ {v}) ∧
        (∀ j ∈ R 0, j ∉ ancestors G (R 2 \ {v})) ∧ (∀ j ∈ R 0, j ∉ ancestors G {v})) ∨
        DSep (bar G (R 0)) {v} (R 1) (R 2 \ {v}) := by
      simp [D_2, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      exact hd
    have hty := hb.disjoint 0 1 (by decide)
    have hta := hb.disjoint 0 2 (by decide)
    have htb := hb.disjoint 0 3 (by decide)
    have hyb := hb.disjoint 1 3 (by decide)
    change doAverage M (R 0) (R 1) (R 2) (R 3) x =
      doAverage M (R 0) (R 1) (R 2 \ {v}) (R 3) x
    rw [doAverage_sum_A M hta htb hyb hab,
      doAverage_sum_A M (disjoint_of_subset_right sdiff_subset hta) htb hyb
        (disjoint_of_subset_left sdiff_subset hab)]
    simp only [hb.treatment, mem_singleton, forall_eq] at hty hta hs ⊢
    refine sum_congr rfl fun z _ => ?_
    rw [doWeighted_erase M (dc n card) hG hv hty hta (hb.disjoint 1 2 (by decide)) hab.symm hs]
  · change v ∈ R 3 at hv
    have hs : DSep G (R 2) {v} (R 3 \ {v}) ∨ DSep G (R 0) {v} (R 3 \ {v}) := by
      simp [D_2, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      exact hd
    unfold doAverage
    refine sum_congr rfl fun z _ => ?_
    rw [adjust_erase M (dc n card) hG hv (hb.disjoint 0 3 (by decide)) hab hs.symm]
    rfl

theorem doAverage_sufficient (hp : C_2.pruned D_2 n G R) (x : ∀ j, Fin (card j)) :
    doAverage M (R 0) (R 1) (R 2) (R 3) x = M.effect t y x := by
  change Crit.Pruned C_2 D_2 G R at hp
  induction hp with
  | base R hc =>
    -- Every member of A is its own ancestor, so C_2 forces A to be empty.
    simp [C_2, Crit.HoldsSets, Mut.graphSets, roleUnion] at hc
    have ha : R 2 = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj =>
      hc j hj (mem_ancestors_iff.mpr ⟨j, hj, .refl⟩)
    have he (z : ∀ j, Fin (card j)) : cond M.joint ∅ (R 3) z = 1 := by
      rw [cond, empty_union, div_self (marg_ne M _ _)]
    simp only [doAverage, ha, off_empty, sum_singleton, adjust, he, mul_one,
      weights_one M (hb.disjoint 3 0 (by decide)), one_mul]
    rw [hb.treatment, hb.outcome, M.effect_eq_cond hG]
  | step R i v hv hd _ ih =>
    exact (doAverage_remove_case M dc hG hb i v hv hd x).trans (ih (binding_remove hb i v))

theorem via_intervention
    (hc : GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2) n G R)
    (x : ∀ j, Fin (card j)) :
    twoStage M (R 0) (R 1) (R 2) (R 3) (R 0) x = M.effect t y x := by
  obtain ⟨hw, hp⟩ := hc
  rw [regroup_identity] at hp
  simp [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion] at hw
  refine Eq.trans ?_ (doAverage_sufficient M dc hG hb hp x)
  rw [twoStage_sum_B M (hb.disjoint 2 3 (by decide))
    (hb.disjoint 1 3 (by decide)) (hb.disjoint 0 3 (by decide))]
  unfold doAverage
  refine sum_congr rfl fun z _ => ?_
  have h := (dc n card).rule2 G hG M ∅ (R 1) (R 0) (R 2) z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (hb.disjoint 1 0 (by decide))
    (hb.disjoint 1 2 (by decide)) (hb.disjoint 0 2 (by decide)) (by simpa using hw.symm)
  simp only [empty_union, Model.doJoint_empty] at h
  rw [h]

end Shape03Binding

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hb hp card M x
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion]
  change twoStage M (R 0) (R 1) (R 2) (R 3) (R 0) x = M.effect t y x
  unfold H at hp
  induction hp with
  | base R hc =>
    rcases hc with hc | hc | hc
    · exact direct_case M dc hG hb hc x
    · exact via_case M dc hG hb hc x
    · exact via_intervention M dc hG hb hc x
  | step R i v hv hd _ ih =>
    exact (remove_case M dc hG hb i v hv hd x).trans (ih (binding_remove hb i v))

end Three

noncomputable section
section Algebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

 def num (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  cond M.joint T (Y ∪ A) x * cond M.joint Y (A ∪ B) x
 def norm (Y : Finset ι) (f : (∀ j, V j) → ℝ) (x : ∀ j, V j) : ℝ :=
  f x / ∑ z ∈ off Y x, f z
 def ratio (T Y A B : Finset ι) := norm Y (num M T Y A B)
 def avg (T A B : Finset ι) (f : (∀ j, V j) → ℝ) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A B z * (cond M.joint B T z * f z)
 def value (T Y A B : Finset ι) := avg M T A B (ratio M T Y A B)
 def plain (T Y A B : Finset ι) := avg M T A B (cond M.joint Y (A ∪ B))

 theorem norm_scale {Y : Finset ι} {f g k : (∀ j, V j) → ℝ}
    (he : ∀ z, f z = k z * g z) (hk : ∀ z, k z ≠ 0)
    (hc : ∀ z w, w ∈ off Y z → k w = k z) (x : ∀ j, V j) :
    norm Y f x = norm Y g x := by
  have hd : (∑ z ∈ off Y x, f z) = k x * ∑ z ∈ off Y x, g z := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun z hz => by rw [he, hc x z hz]
  rw [norm, norm, hd, he, mul_div_mul_left _ _ (hk x)]

 theorem normalize {T Y D E : Finset ι} (hty : Disjoint T Y)
    (hdy : Disjoint D Y) (hey : Disjoint E Y)
    (f : (∀ j, V j) → ℝ)
    (he : ∀ z, f z = cond M.joint T D z * cond M.joint Y E z)
    (x : ∀ j, V j) : norm Y f x = cond M.joint Y E x := by
  have hd : (∑ z ∈ off Y x, f z) = cond M.joint T D x := by
    calc
      _ = ∑ z ∈ off Y x, cond M.joint T D x * cond M.joint Y E z := by
        refine sum_congr rfl fun z hz => ?_
        rw [he, cond_congr M.joint T D
          (Three.fixed_off (disjoint_union_right.mpr ⟨hty.symm, hdy.symm⟩) hz)]
      _ = _ := by rw [← Finset.mul_sum, Three.weights_one M hey.symm, mul_one]
  have hp : cond M.joint T D x ≠ 0 :=
    div_ne_zero (Three.marg_ne M _ _) (Three.marg_ne M _ _)
  rw [norm, hd, he, mul_div_cancel_left₀ _ hp]

 theorem bayes {T Y D : Finset ι} (hty : Disjoint T Y)
    (hyd : Disjoint Y D) (htd : Disjoint T D)
    (f : (∀ j, V j) → ℝ)
    (he : ∀ z, f z = cond M.joint T (Y ∪ D) z * cond M.joint Y D z)
    (x : ∀ j, V j) : norm Y f x = cond M.joint Y (T ∪ D) x := by
  apply normalize M hty hyd.symm (disjoint_union_left.mpr ⟨hty, hyd.symm⟩) f _ x
  intro z
  rw [he, mul_comm, Three.chain, union_comm Y T, ← Three.chain]

 theorem avg_A {T A B : Finset ι} (hab : Disjoint A B) (hta : Disjoint T A)
    (f : (∀ j, V j) → ℝ) (x : ∀ j, V j) :
    avg M T A B f x = ∑ z ∈ off B x, cond M.joint B T z *
      ∑ w ∈ off A z, cond M.joint A B w * f w := by
  unfold avg
  rw [Three.sum_off_union hab]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [cond_congr M.joint B T
    (Three.fixed_off (disjoint_union_right.mpr ⟨hab, hta.symm⟩) hw), mul_left_comm]

 theorem plain_collapse {T Y A B : Finset ι} (hab : Disjoint A B)
    (hta : Disjoint T A) (hya : Disjoint Y A) (x : ∀ j, V j) :
    plain M T Y A B x = Three.adjust M T Y B x := by
  rw [plain, avg_A M hab hta]
  simp only [Three.total M hya.symm hab]
  rfl

 theorem avg_erase {T A B Z : Finset ι} {f g k : (∀ j, V j) → ℝ}
    (hz : Disjoint Z (A ∪ B)) (hu : ∀ x, ∑ z ∈ off Z x, k z = 1)
    (hc : ∀ x z, z ∈ off Z x →
      cond M.joint A B z * (cond M.joint B T z * g z) =
      cond M.joint A B x * (cond M.joint B T x * g x))
    (hw : ∀ z, f z = (cond M.joint A B z *
      (cond M.joint B T z * g z)) * k z) (x : ∀ j, V j) :
    (∑ z ∈ off (Z ∪ (A ∪ B)) x, f z) = avg M T A B g x := by
  rw [Three.sum_off_union hz]
  refine sum_congr rfl fun z _ => ?_
  calc
    _ = ∑ w ∈ off Z z, (cond M.joint A B z * (cond M.joint B T z * g z)) * k w :=
      sum_congr rfl fun w hw' => by rw [hw, hc z w hw']
    _ = _ := by rw [← Finset.mul_sum, hu, mul_one]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

 theorem ratio_step1 {T Y A B : Finset ι}
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hs : DSep G T B (A ∪ Y)) (x : ∀ j, V j) :
    ratio M T Y A B x = cond M.joint Y (T ∪ (A ∪ B)) x := by
  apply bayes M hty (disjoint_union_right.mpr ⟨hya, hyb⟩)
    (disjoint_union_right.mpr ⟨hta, htb⟩) _ _ x
  intro z
  have e := Three.obs_rule1 M dc hG htb
    (disjoint_union_right.mpr ⟨hta, hty⟩)
    (disjoint_union_right.mpr ⟨hab.symm, hyb.symm⟩) hs z
  have eu : B ∪ (A ∪ Y) = Y ∪ (A ∪ B) := by ext i; simp; tauto
  rw [eu, union_comm A Y] at e
  rw [num, ← e]

 theorem ratio_step2 {T Y A B : Finset ι}
    (hty : Disjoint T Y) (hta : Disjoint T A)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hs : DSep G Y B A) (x : ∀ j, V j) :
    ratio M T Y A B x = cond M.joint Y (T ∪ A) x := by
  apply bayes M hty hya hta _ _ x
  intro z
  rw [num, union_comm A B, Three.obs_rule1 M dc hG hyb hya hab.symm hs]

 theorem ratio_step3 {T Y A B : Finset ι}
    (hty : Disjoint T Y) (hta : Disjoint T A)
    (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hs : DSep G T Y A) (x : ∀ j, V j) :
    ratio M T Y A B x = cond M.joint Y (A ∪ B) x := by
  apply normalize M hty hya.symm (disjoint_union_left.mpr ⟨hya.symm, hyb.symm⟩) _ _ x
  intro z
  rw [num, Three.obs_rule1 M dc hG hty hta hya hs]

end Algebra
section Removals
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

 theorem num_congr {T Y A B : Finset ι} {x z : ∀ j, V j}
    (he : ∀ i ∈ T ∪ (Y ∪ (A ∪ B)), z i = x i) :
    num M T Y A B z = num M T Y A B x := by
  unfold num
  congr 1
  · apply cond_congr
    intro i hi
    apply he i
    simp only [mem_union] at hi ⊢
    tauto
  · apply cond_congr
    intro i hi
    apply he i
    simp only [mem_union] at hi ⊢
    tauto

 theorem ratio_fixed {T A B Z : Finset ι} {y : ι}
    (hd : Disjoint Z (T ∪ ({y} ∪ (A ∪ B)))) {x z : ∀ j, V j}
    (hz : z ∈ off Z x) : ratio M T {y} A B z = ratio M T {y} A B x := by
  have he := Three.fixed_off hd hz
  have single (w : ∀ j, V j) :
      (∑ q ∈ off {y} w, num M T {y} A B q) =
      ∑ u : V y, num M T {y} A B (Function.update w y u) := by
    simpa [off_empty] using sum_off_insert (notMem_empty y) w (num M T {y} A B)
  unfold ratio norm
  rw [num_congr M he, single, single]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  apply num_congr
  intro i hi
  by_cases e : i = y
  · subst i; simp
  · simp only [Function.update_of_ne e, he i hi]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

 theorem ratio_addA {T Y A B Z : Finset ι}
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hs : (DSep G T Z (A ∪ Y) ∧ DSep G Y Z (B ∪ A)) ∨
      (DSep G B Z (A ∪ Y) ∧ DSep G Y Z (A ∪ T))) (x : ∀ j, V j) :
    ratio M T Y (Z ∪ A) B x = ratio M T Y A B x := by
  rcases hs with ⟨ht, hy⟩ | ⟨hb, hy⟩
  · have he (z : ∀ j, V j) : num M T Y (Z ∪ A) B z = num M T Y A B z := by
      have eT := Three.obs_rule1 M dc hG hzt.symm
        (disjoint_union_right.mpr ⟨hta, hty⟩)
        (disjoint_union_right.mpr ⟨hza, hzy⟩) ht z
      have eY := Three.obs_rule1 M dc hG hzy.symm
        (disjoint_union_right.mpr ⟨hyb, hya⟩)
        (disjoint_union_right.mpr ⟨hzb, hza⟩) hy z
      simpa only [num, union_assoc, union_left_comm, union_comm] using
        congrArg₂ (· * ·) eT eY
    unfold ratio norm
    simp only [he]
  · have eB (z : ∀ j, V j) : cond M.joint Z (Y ∪ (A ∪ B)) z =
        cond M.joint Z (Y ∪ A) z := by
      have e := Three.obs_rule1 M dc hG hzb
        (disjoint_union_right.mpr ⟨hza, hzy⟩)
        (disjoint_union_right.mpr ⟨hab.symm, hyb.symm⟩) hb.symm z
      simpa only [union_assoc, union_left_comm, union_comm] using e
    have eY (z : ∀ j, V j) : cond M.joint Z (T ∪ (Y ∪ A)) z =
        cond M.joint Z (T ∪ A) z := by
      have e := Three.obs_rule1 M dc hG hzy
        (disjoint_union_right.mpr ⟨hza, hzt⟩)
        (disjoint_union_right.mpr ⟨hya, hty.symm⟩) hy.symm z
      simpa only [union_assoc, union_left_comm, union_comm] using e
    have hprod (z : ∀ j, V j) : num M T Y (Z ∪ A) B z * cond M.joint Z (A ∪ B) z =
        num M T Y A B z * cond M.joint Z (T ∪ A) z := by
      have ch (U W D : Finset ι) : cond M.joint U D z * cond M.joint W (U ∪ D) z =
          cond M.joint W D z * cond M.joint U (W ∪ D) z := by
        rw [Three.chain, Three.chain, union_comm U W]
      have h1 := ch Z Y (A ∪ B)
      have h2 := ch Z T (Y ∪ A)
      rw [eB] at h1
      rw [eY] at h2
      unfold num
      rw [union_assoc Z A B, union_left_comm Y Z A]
      calc
        _ = cond M.joint T (Z ∪ (Y ∪ A)) z *
          (cond M.joint Z (A ∪ B) z * cond M.joint Y (Z ∪ (A ∪ B)) z) := by ring
        _ = cond M.joint Y (A ∪ B) z *
            (cond M.joint Z (Y ∪ A) z * cond M.joint T (Z ∪ (Y ∪ A)) z) := by rw [h1]; ring
        _ = _ := by rw [h2]; ring
    refine norm_scale (k := fun z => cond M.joint Z (T ∪ A) z / cond M.joint Z (A ∪ B) z) ?_ ?_ ?_ x
    · intro z
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff (div_ne_zero (Three.marg_ne M _ _) (Three.marg_ne M _ _))).mpr
      simpa only [cond, mul_comm] using hprod z
    · intro z
      exact div_ne_zero
        (div_ne_zero (Three.marg_ne M _ _) (Three.marg_ne M _ _))
        (div_ne_zero (Three.marg_ne M _ _) (Three.marg_ne M _ _))
    · intro z w hw
      rw [cond_congr M.joint Z (T ∪ A)
          (Three.fixed_off (disjoint_union_right.mpr ⟨hzy.symm, disjoint_union_right.mpr ⟨hty.symm, hya⟩⟩) hw),
        cond_congr M.joint Z (A ∪ B)
          (Three.fixed_off (disjoint_union_right.mpr ⟨hzy.symm, disjoint_union_right.mpr ⟨hya, hyb⟩⟩) hw)]

 theorem value_addA {T A B : Finset ι} {y : ι} {Z : Finset ι}
    (hty : Disjoint T {y}) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (hzt : Disjoint Z T) (hzy : Disjoint Z {y}) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hs : (DSep G T Z (A ∪ {y}) ∧ DSep G {y} Z (B ∪ A)) ∨
      (DSep G B Z (A ∪ {y}) ∧ DSep G {y} Z (A ∪ T))) (x : ∀ j, V j) :
    value M T {y} (Z ∪ A) B x = value M T {y} A B x := by
  have hr := ratio_addA M dc hG hty hta htb hya hyb hab hzt hzy hza hzb hs
  unfold value avg
  simp only [hr, union_assoc Z A B]
  apply avg_erase M (disjoint_union_right.mpr ⟨hza, hzb⟩)
    (Three.weights_one M (disjoint_union_right.mpr ⟨hza, hzb⟩))
  · intro z w hw
    rw [cond_congr M.joint A B (Three.fixed_off (disjoint_union_right.mpr ⟨hza, hzb⟩) hw),
      cond_congr M.joint B T (Three.fixed_off (disjoint_union_right.mpr ⟨hzb, hzt⟩) hw),
      ratio_fixed M (disjoint_union_right.mpr ⟨hzt, disjoint_union_right.mpr ⟨hzy, disjoint_union_right.mpr ⟨hza, hzb⟩⟩⟩) hw]
  · intro z
    rw [union_comm Z A, ← Three.chain]
    ring

 theorem ratio_addB {T Y A B Z : Finset ι}
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hs : DSep G Y Z (B ∪ A)) (x : ∀ j, V j) :
    ratio M T Y A (Z ∪ B) x = ratio M T Y A B x := by
  have he (z : ∀ j, V j) : num M T Y A (Z ∪ B) z = num M T Y A B z := by
    have e := Three.obs_rule1 M dc hG hzy.symm
      (disjoint_union_right.mpr ⟨hyb, hya⟩)
      (disjoint_union_right.mpr ⟨hzb, hza⟩) hs z
    unfold num
    simpa only [union_assoc, union_left_comm, union_comm] using
      congrArg (fun q => cond M.joint T (Y ∪ A) z * q) e
  unfold ratio norm
  simp only [he]

 theorem value_addB {T A B : Finset ι} {y : ι} {Z : Finset ι}
    (hty : Disjoint T {y}) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (hzt : Disjoint Z T) (hzy : Disjoint Z {y}) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hs : DSep G {y} Z (B ∪ A)) (hw : DSep G A Z B ∨ DSep G T Z B)
    (x : ∀ j, V j) : value M T {y} A (Z ∪ B) x = value M T {y} A B x := by
  have hr := ratio_addB M dc hG (T := T) hya hyb hab hzy hza hzb hs
  have wh : ∃ K, Disjoint Z K ∧ ∀ z,
      cond M.joint A (Z ∪ B) z * cond M.joint (Z ∪ B) T z =
      (cond M.joint A B z * cond M.joint B T z) * cond M.joint Z K z := by
    rcases hw with ha | ht
    · refine ⟨T ∪ B, disjoint_union_right.mpr ⟨hzt, hzb⟩, ?_⟩
      intro z
      rw [Three.obs_rule1 M dc hG hza.symm hab hzb ha,
        union_comm Z B, ← Three.chain, union_comm B T]
      ring
    · refine ⟨A ∪ B, disjoint_union_right.mpr ⟨hza, hzb⟩, ?_⟩
      intro z
      have e := Three.obs_rule1 M dc hG hzt hzb htb ht.symm z
      have c : cond M.joint A (B ∪ Z) z * cond M.joint Z B z =
          cond M.joint A B z * cond M.joint Z (A ∪ B) z := by
        rw [union_comm B Z, mul_comm, Three.chain, union_comm Z A, ← Three.chain]
      rw [union_comm Z B, ← Three.chain, union_comm B T, e]
      calc
        _ = cond M.joint B T z * (cond M.joint A (B ∪ Z) z * cond M.joint Z B z) := by ring
        _ = _ := by rw [c]; ring
  obtain ⟨K, hk, wh⟩ := wh
  unfold value avg
  simp only [hr]
  rw [union_left_comm A Z B]
  apply avg_erase M (disjoint_union_right.mpr ⟨hza, hzb⟩) (Three.weights_one M hk)
  · intro z w hw
    rw [cond_congr M.joint A B (Three.fixed_off (disjoint_union_right.mpr ⟨hza, hzb⟩) hw),
      cond_congr M.joint B T (Three.fixed_off (disjoint_union_right.mpr ⟨hzb, hzt⟩) hw),
      ratio_fixed M (disjoint_union_right.mpr ⟨hzt, disjoint_union_right.mpr ⟨hzy, disjoint_union_right.mpr ⟨hza, hzb⟩⟩⟩) hw]
  · intro z
    rw [← mul_assoc, wh]
    ring
end Removals
section Further
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

 theorem no_effect {t : ι} {Y : Finset ι} (hty : Disjoint {t} Y)
    (hn : t ∉ ancestors G Y) (x : ∀ j, V j) :
    cond M.joint Y ∅ x = cond (M.doJoint {t} x) Y ∅ x := by
  have h := dc.rule3 G hG M ∅ Y {t} ∅ x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hty.symm (by simp) (by simp)
    (by simpa using Three.dsep_drop hn)
  simpa only [empty_union, Model.doJoint_empty] using h.symm

 theorem plain_addB {T Y A B Z : Finset ι}
    (htb : Disjoint T B) (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (ha : DSep G A Z B) (hy : DSep G Y Z (A ∪ B)) (x : ∀ j, V j) :
    plain M T Y A (Z ∪ B) x = plain M T Y A B x := by
  have ea := Three.obs_rule1 M dc hG hza.symm hab hzb ha
  have ey := Three.obs_rule1 M dc hG hzy.symm
    (disjoint_union_right.mpr ⟨hya, hyb⟩)
    (disjoint_union_right.mpr ⟨hza, hzb⟩) hy
  unfold plain avg
  rw [union_left_comm A Z B]
  apply avg_erase M (disjoint_union_right.mpr ⟨hza, hzb⟩)
    (Three.weights_one M (disjoint_union_right.mpr ⟨hzt, hzb⟩))
  · intro z w hw
    rw [cond_congr M.joint A B (Three.fixed_off (disjoint_union_right.mpr ⟨hza, hzb⟩) hw),
      cond_congr M.joint B T (Three.fixed_off (disjoint_union_right.mpr ⟨hzb, hzt⟩) hw),
      cond_congr M.joint Y (A ∪ B)
        (Three.fixed_off (disjoint_union_right.mpr ⟨hzy, disjoint_union_right.mpr ⟨hza, hzb⟩⟩) hw)]
  · intro z
    rw [ea, ey, union_comm Z B, ← Three.chain]
    rw [union_comm B T]
    ring

 theorem direct_value {t : ι} {Y A B : Finset ι}
    (hty : Disjoint {t} Y) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hc : (DSep G {t} Y A ∧ (DSep G {t} B ∅ ∨ DSep G Y B ∅) ∧ t ∉ ancestors G Y) ∨
      (DSep G {t} Y A ∧ DSep G {t} Y B ∧ DSep (under G {t}) {t} Y ∅) ∨
      (DSep G {t} B (A ∪ Y) ∧ (DSep G {t} A B ∨ DSep G Y A ({t} ∪ B)) ∧
        DSep (under G {t}) {t} Y ∅) ∨
      (DSep G B Y A ∧ DSep G {t} B ∅ ∧ DSep (under G {t}) {t} Y A ∧ t ∉ ancestors G A))
    (x : ∀ j, V j) : value M {t} Y A B x = cond (M.doJoint {t} x) Y ∅ x := by
  rcases hc with ⟨hs, hi, hn⟩ | ⟨hs, hb, hu⟩ | ⟨hs, ha, hu⟩ | ⟨hb, hi, hs, hn⟩
  · unfold value avg
    simp only [ratio_step3 M dc hG hty hta hya hyb hs]
    change plain M {t} Y A B x = _
    rw [plain_collapse M hab hta hya,
      Three.adjust_ignore M dc hG htb hyb hi, no_effect M dc hG hty hn]
  · unfold value avg
    simp only [ratio_step3 M dc hG hty hta hya hyb hs]
    change plain M {t} Y A B x = _
    rw [plain_collapse M hab hta hya]
    have e := Three.obs_rule1 M dc hG hty.symm hyb htb hb.symm
    have tot := Three.total M hyb.symm htb.symm x
    rw [union_comm B {t}] at tot
    simp only [e] at tot
    exact tot.trans (Three.exchange_obs M dc hG hty hu x)
  · have hr := ratio_step1 M dc hG hty hta htb hya hyb hab hs
    have h : (DSep (under G {t}) Y {t} ∅ ∧ (DSep G A {t} B ∨ DSep G Y A (B ∪ {t}))) ∨
      (DSep (under G {t}) Y {t} (A ∪ B) ∧
        (DSep G A {t} B ∨ (¬ ∃ i ∈ ({t} : Finset ι), i ∈ ancestors G B) ∧ DSep (bar G {t}) A {t} B) ∧
        (DSep (under G {t}) B {t} ∅ ∨ DSep (bar G {t}) Y B {t})) := by
      left
      refine ⟨hu.symm, ?_⟩
      rcases ha with ha | ha
      · exact .inl ha.symm
      · exact .inr (by simpa only [union_comm] using ha)
    have ev := Two.base_value M dc hG hty hta htb hya hyb hab h x
    simpa only [value, avg, hr, Two.value, Two.weight, Two.pr, Model.doJoint_empty, mul_assoc] using ev
  · have hr := ratio_step2 M dc hG hty hta hya hyb hab hb.symm
    have ev := Three.adjusted M dc hG hty hta htb hya hyb hab hs.symm
      (Three.dsep_drop hn) (.inl hi) x
    simpa only [value, avg, hr, Three.twoStage] using ev
end Further

section Bindings
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
variable (M : Model G (fun i => Fin (card i))) (dc : DoCalculusAll) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n} (hb : Binding R t y)
include dc hG hb

 theorem remove_value (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (x : ∀ j, Fin (card j)) :
    value M (R 0) (R 1) (R 2) (R 3) x =
      value M (remove R i v 0) (remove R i v 1) (remove R i v 2) (remove R i v 3) x := by
  have hty := hb.disjoint 0 1 (by decide)
  have hta := hb.disjoint 0 2 (by decide)
  have htb := hb.disjoint 0 3 (by decide)
  have hya := hb.disjoint 1 2 (by decide)
  have hyb := hb.disjoint 1 3 (by decide)
  have hab := hb.disjoint 2 3 (by decide)
  have hi := (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i
  rcases hi with rfl | rfl
  · change v ∈ R 2 at hv
    have eu : {v} ∪ (R 2 \ {v}) = R 2 := by
      rw [sdiff_singleton_eq_erase, singleton_union, insert_erase hv]
    have split {S : Finset (Fin n)} (h : Disjoint S (R 2)) :
        Disjoint {v} S ∧ Disjoint S (R 2 \ {v}) := by
      rw [← eu] at h
      exact ⟨(disjoint_union_right.mp h).1.symm, (disjoint_union_right.mp h).2⟩
    obtain ⟨hvt, hts⟩ := split hta
    obtain ⟨hvy, hys⟩ := split hya
    obtain ⟨hvb, hbs⟩ := split hab.symm
    have hs : (DSep G (R 0) {v} ((R 2 \ {v}) ∪ R 1) ∧
        DSep G (R 1) {v} (R 3 ∪ (R 2 \ {v}))) ∨
      (DSep G (R 3) {v} ((R 2 \ {v}) ∪ R 1) ∧
        DSep G (R 1) {v} ((R 2 \ {v}) ∪ R 0)) := by
      simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      exact hd
    change value M (R 0) (R 1) (R 2) (R 3) x = value M (R 0) (R 1) (R 2 \ {v}) (R 3) x
    rw [hb.outcome] at hty hya hyb hs hvy hys ⊢
    have he := value_addA M (dc n card) hG hty hts htb hys hyb hbs.symm
      hvt hvy disjoint_sdiff hvb hs x
    rwa [eu] at he
  · change v ∈ R 3 at hv
    have eu : {v} ∪ (R 3 \ {v}) = R 3 := by
      rw [sdiff_singleton_eq_erase, singleton_union, insert_erase hv]
    have split {S : Finset (Fin n)} (h : Disjoint S (R 3)) :
        Disjoint {v} S ∧ Disjoint S (R 3 \ {v}) := by
      rw [← eu] at h
      exact ⟨(disjoint_union_right.mp h).1.symm, (disjoint_union_right.mp h).2⟩
    obtain ⟨hvt, hts⟩ := split htb
    obtain ⟨hvy, hys⟩ := split hyb
    obtain ⟨hva, has⟩ := split hab
    have hs : DSep G (R 1) {v} ((R 3 \ {v}) ∪ R 2) ∧
      (DSep G (R 2) {v} (R 3 \ {v}) ∨ DSep G (R 0) {v} (R 3 \ {v})) := by
      simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      exact hd
    change value M (R 0) (R 1) (R 2) (R 3) x = value M (R 0) (R 1) (R 2) (R 3 \ {v}) x
    rw [hb.outcome] at hty hya hyb hs hvy hys ⊢
    have he := value_addB M (dc n card) hG hty hta hts hya hys has
      hvt hvy hva disjoint_sdiff hs.1 hs.2 x
    rwa [eu] at he

 theorem remove_plain (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D_3 i).HoldsSets G (isolateRole R i v)) (x : ∀ j, Fin (card j)) :
    plain M (R 0) (R 1) (R 2) (R 3) x =
      plain M (remove R i v 0) (remove R i v 1) (remove R i v 2) (remove R i v 3) x := by
  have hb' := Three.binding_remove hb i v
  have hi := (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i
  rcases hi with rfl | rfl
  · rw [plain_collapse M (hb.disjoint 2 3 (by decide)) (hb.disjoint 0 2 (by decide))
      (hb.disjoint 1 2 (by decide)),
      plain_collapse M (hb'.disjoint 2 3 (by decide)) (hb'.disjoint 0 2 (by decide))
      (hb'.disjoint 1 2 (by decide))]
    rfl
  · change v ∈ R 3 at hv
    have hs : DSep G (R 0) {v} (R 3 \ {v}) ∨
      (DSep G (R 2) {v} (R 3 \ {v}) ∧ DSep G (R 1) {v} (R 2 ∪ (R 3 \ {v}))) := by
      simp [D_3, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      exact hd
    rcases hs with hs | ⟨ha, hy⟩
    · rw [plain_collapse M (hb.disjoint 2 3 (by decide)) (hb.disjoint 0 2 (by decide))
        (hb.disjoint 1 2 (by decide)),
        plain_collapse M (hb'.disjoint 2 3 (by decide)) (hb'.disjoint 0 2 (by decide))
        (hb'.disjoint 1 2 (by decide))]
      exact Three.adjust_erase M (dc n card) hG hv (hb.disjoint 0 3 (by decide))
        (hb.disjoint 1 3 (by decide)) (.inl hs) x
    · have eu : {v} ∪ (R 3 \ {v}) = R 3 := by
        rw [sdiff_singleton_eq_erase, singleton_union, insert_erase hv]
      have split {S : Finset (Fin n)} (h : Disjoint S (R 3)) :
          Disjoint {v} S ∧ Disjoint S (R 3 \ {v}) := by
        rw [← eu] at h
        exact ⟨(disjoint_union_right.mp h).1.symm, (disjoint_union_right.mp h).2⟩
      obtain ⟨hvt, hts⟩ := split (hb.disjoint 0 3 (by decide))
      obtain ⟨hvy, hys⟩ := split (hb.disjoint 1 3 (by decide))
      obtain ⟨hva, has⟩ := split (hb.disjoint 2 3 (by decide))
      have he := plain_addB M (dc n card) hG hts (hb.disjoint 1 2 (by decide)) hys has
        hvt hvy hva disjoint_sdiff ha hy x
      rw [eu] at he
      exact he

 theorem plain_via1
    (hc : GraphCond.viaWhole W_3_1 ![[0], [1], [2], [3]] H_3_1 n G R)
    (x : ∀ j, Fin (card j)) : plain M (R 0) (R 1) (R 2) (R 3) x = M.effect t y x := by
  obtain ⟨hw, hp⟩ := hc
  rw [Three.regroup_identity] at hp
  have hp' : Two.H n G R := hp
  have ev := Two.sufficient dc n G hG R t y hb hp' card M x
  have hs : DSep G (R 0) (R 1) (R 2 ∪ R 3) := by
    simpa [W_3_1, Crit.HoldsSets, Mut.graphSets, roleUnion] using hw
  have e := Three.obs_rule1 M (dc n card) hG (hb.disjoint 1 0 (by decide))
    (disjoint_union_right.mpr ⟨hb.disjoint 1 2 (by decide), hb.disjoint 1 3 (by decide)⟩)
    (disjoint_union_right.mpr ⟨hb.disjoint 0 2 (by decide), hb.disjoint 0 3 (by decide)⟩) hs.symm
  rw [Two.eval_value] at ev
  simpa only [Two.value, Two.weight, Two.pr, Model.doJoint_empty, e, plain, avg, mul_assoc] using ev

 theorem plain_via2
    (hc : GraphCond.viaWhole W_3_2 ![[0], [1], [2, 3]] (C_3_2.pruned D_3_2) n G R)
    (x : ∀ j, Fin (card j)) : plain M (R 0) (R 1) (R 2) (R 3) x = M.effect t y x := by
  obtain ⟨hw, hp⟩ := hc
  have hs : DSep G (R 2) (R 0) (R 3) := by
    simpa [W_3_2, Crit.HoldsSets, Mut.graphSets, roleUnion] using hw
  let S : Fin 3 → Finset (Fin n) := ![R 0, R 1, R 2 ∪ R 3]
  have he : regroup ![[0], [1], [2, 3]] R = S := by
    funext i
    rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl | rfl | rfl <;>
      simp [regroup, roleUnion, S]
  rw [he] at hp
  have hb' : Binding S t y := by
    refine ⟨hb.treatment, hb.outcome, ?_⟩
    intro i j hij
    rcases (show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) i with rfl | rfl | rfl <;>
      rcases (show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) j with rfl | rfl | rfl <;>
      try exact False.elim (hij rfl)
    · exact hb.disjoint 0 1 (by decide)
    · exact disjoint_union_right.mpr ⟨hb.disjoint 0 2 (by decide), hb.disjoint 0 3 (by decide)⟩
    · exact hb.disjoint 1 0 (by decide)
    · exact disjoint_union_right.mpr ⟨hb.disjoint 1 2 (by decide), hb.disjoint 1 3 (by decide)⟩
    · exact disjoint_union_left.mpr ⟨hb.disjoint 2 0 (by decide), hb.disjoint 3 0 (by decide)⟩
    · exact disjoint_union_left.mpr ⟨hb.disjoint 2 1 (by decide), hb.disjoint 3 1 (by decide)⟩
  have ev := Three.simpler dc hG hb' hp card M x
  change Three.adjust M (R 0) (R 1) (R 2 ∪ R 3) x = M.effect t y x at ev
  have ea := Three.obs_rule1 M (dc n card) hG (hb.disjoint 2 0 (by decide))
    (hb.disjoint 2 3 (by decide)) (hb.disjoint 0 3 (by decide)) hs
  unfold plain avg
  calc
    _ = Three.adjust M (R 0) (R 1) (R 2 ∪ R 3) x := by
      unfold Three.adjust
      refine sum_congr rfl fun z _ => ?_
      rw [← ea z, ← mul_assoc,
        mul_comm (cond M.joint (R 2) (R 0 ∪ R 3) z) (cond M.joint (R 3) (R 0) z),
        union_comm (R 0) (R 3), Three.chain, union_comm (R 3) (R 2)]
    _ = _ := ev
end Bindings

 theorem plain_sufficient (dc : DoCalculusAll) {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) {R : Fin 4 → Finset (Fin n)} {t y : Fin n} (hb : Binding R t y)
    (hp : H_3 n G R) (card : Fin n → ℕ)
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    plain M (R 0) (R 1) (R 2) (R 3) x = M.effect t y x := by
  unfold H_3 at hp
  induction hp with
  | base R hc =>
    rcases hc with hc | hc | hc
    · simp [C_3, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion] at hc
      have empty (U : Finset (Fin n)) (hu : ∀ i ∈ U, i ∉ ancestors G U) : U = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun i hi => hu i hi (Two.ancSelf G U hi)
      have ha := empty (R 2) hc.2.1
      have hb0 := empty (R 3) hc.2.2
      have hn : t ∉ ancestors G {y} := by simpa [hb.treatment, hb.outcome] using hc.1
      rw [ha, hb0, hb.treatment, hb.outcome, M.effect_eq_cond hG]
      have hcond (U : Finset (Fin n)) (z : ∀ j, Fin (card j)) : cond M.joint ∅ U z = 1 := by
        rw [cond, empty_union, div_self (Three.marg_ne M _ _)]
      simp only [plain, avg, union_empty, off_empty, sum_singleton, hcond, one_mul]
      exact no_effect M (dc n card) hG
        (by simpa [hb.treatment, hb.outcome] using hb.disjoint 0 1 (by decide)) hn x
    · exact plain_via1 M dc hG hb hc x
    · exact plain_via2 M dc hG hb hc x
  | step R i v hv hd _ ih =>
    exact (remove_plain M dc hG hb i v hv hd x).trans (ih (Three.binding_remove hb i v))

section FinalBinding
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
variable (M : Model G (fun i => Fin (card i))) (dc : DoCalculusAll) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n} (hb : Binding R t y)
include dc hG hb

 theorem direct_case65 (hc : C.sets n G R) (x : ∀ j, Fin (card j)) :
    value M (R 0) (R 1) (R 2) (R 3) x = M.effect t y x := by
  have hty := hb.disjoint 0 1 (by decide)
  have hta := hb.disjoint 0 2 (by decide)
  have htb := hb.disjoint 0 3 (by decide)
  have hya := hb.disjoint 1 2 (by decide)
  have hyb := hb.disjoint 1 3 (by decide)
  have hab := hb.disjoint 2 3 (by decide)
  simp [Crit.sets, C, Crit.HoldsSets, Mut.graphSets, roleUnion, hb.treatment, hb.outcome] at hc
  simp only [hb.treatment, hb.outcome] at hty hta htb hya hyb ⊢
  rw [M.effect_eq_cond hG]
  exact direct_value M (dc n card) hG hty hta htb hya hyb hab
    (by simpa only [union_singleton, singleton_union] using hc) x

 theorem via1_case65
    (hc : GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] H_1 n G R)
    (x : ∀ j, Fin (card j)) : value M (R 0) (R 1) (R 2) (R 3) x = M.effect t y x := by
  obtain ⟨hw, hp⟩ := hc
  rw [Three.regroup_identity] at hp
  have hp' : Two.H n G R := hp
  have ev := Two.sufficient dc n G hG R t y hb hp' card M x
  have hs : DSep G (R 0) (R 3) (R 2 ∪ R 1) := by
    simpa [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion] using hw
  have hr := ratio_step1 M (dc n card) hG (hb.disjoint 0 1 (by decide))
    (hb.disjoint 0 2 (by decide)) (hb.disjoint 0 3 (by decide))
    (hb.disjoint 1 2 (by decide)) (hb.disjoint 1 3 (by decide))
    (hb.disjoint 2 3 (by decide)) hs
  rw [Two.eval_value] at ev
  simpa only [Two.value, Two.weight, Two.pr, Model.doJoint_empty, value, avg, hr, mul_assoc] using ev

 theorem via2_case65
    (hc : GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] H_2 n G R)
    (x : ∀ j, Fin (card j)) : value M (R 0) (R 1) (R 2) (R 3) x = M.effect t y x := by
  obtain ⟨hw, hp⟩ := hc
  rw [Three.regroup_identity] at hp
  have hp' : Three.H n G R := hp
  have ev := Three.sufficient dc n G hG R t y hb hp' card M x
  have hs : DSep G (R 1) (R 3) (R 2) := by
    simpa [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion] using hw
  have hr := ratio_step2 M (dc n card) hG (hb.disjoint 0 1 (by decide))
    (hb.disjoint 0 2 (by decide)) (hb.disjoint 1 2 (by decide))
    (hb.disjoint 1 3 (by decide)) (hb.disjoint 2 3 (by decide)) hs
  simp only [Three.F, Formula.bindSets, biUnion_insert, singleton_biUnion] at ev
  change Three.twoStage M (R 0) (R 1) (R 2) (R 3) (R 0) x = M.effect t y x at ev
  simpa only [Three.twoStage, value, avg, hr] using ev

 theorem via3_case65
    (hc : GraphCond.viaWhole W_3 ![[0], [1], [2], [3]] H_3 n G R)
    (x : ∀ j, Fin (card j)) : value M (R 0) (R 1) (R 2) (R 3) x = M.effect t y x := by
  obtain ⟨hw, hp⟩ := hc
  rw [Three.regroup_identity] at hp
  have hs : DSep G (R 0) (R 1) (R 2) := by
    simpa [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion] using hw
  have hr := ratio_step3 M (dc n card) hG (hb.disjoint 0 1 (by decide))
    (hb.disjoint 0 2 (by decide)) (hb.disjoint 1 2 (by decide)) (hb.disjoint 1 3 (by decide)) hs
  have ev := plain_sufficient dc hG hb hp card M x
  simpa only [value, plain, avg, hr] using ev
end FinalBinding

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hb hp card M x
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion]
  change value M (R 0) (R 1) (R 2) (R 3) x = M.effect t y x
  unfold H at hp
  induction hp with
  | base R hc =>
    rcases hc with hc | hc | hc | hc
    · exact direct_case65 M dc hG hb hc x
    · exact via1_case65 M dc hG hb hc x
    · exact via2_case65 M dc hG hb hc x
    · exact via3_case65 M dc hG hb hc x
  | step R i v hv hd _ ih =>
    exact (remove_value M dc hG hb i v hv hd x).trans (ih (Three.binding_remove hb i v))
end

end IdTheory.Discovered.Shape65

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape65.F IdTheory.Discovered.Shape65.H :=
  IdTheory.Discovered.Shape65.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape65.F IdTheory.Discovered.Shape65.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape65.sufficient

#print axioms IdTheory.Discovered.Shape65.sufficient
