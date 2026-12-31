import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetPart

namespace IdTheory.Discovered.Shape33

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b) P(t | a, b) P(y | b, t))) / ((sum_{b, y} P(b) P(t | a, b) P(y | b, t)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 3})))) (.sum {1, 3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 3})))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({B} ⊥ {Y} | {T} in G) ∨ ({A} ⊥ {T} | {B} in G))) ∨ (({T} ⊥ {B} | {A} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [3] [1] [0]) (.dsep ⟨[], []⟩ [2] [0] [3]))) (.and (.dsep ⟨[], []⟩ [0] [3] [2]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))))

/-- When a variable `C` may be removed, from A: (({T} ⊥ {C} | {A, B} in G) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({B} ⊥ {C} | {A, T} in G))); from B: ((({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({Y} ⊥ {C} | {B, T} in G)) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {B, T} in G)) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {B, T} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [3] [4] [2, 0]))), (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [3, 0])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [3, 0])) (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [3, 0])))))]

/-- A step to Σ_{a} P(a) [[Σ_{b} P(b) P(t | a, b) P(y | a, b, t)] / [Σ_{b, y'} P(b) P(t | a, b) P(y' | a, b, t)]]: ({Y} ⊥ {A} | {B, T} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [2] [3, 0])

/-- Its criterion: false. -/
def C_1 : Crit 4 := .ff

/-- Its removals: (({T, Y} ⊥ {C} | {A, B} in G) ∨ ({C} ⊥ {T, B} | {A} in G)); (({T, Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 1] [4] [2, 3]) (.dsep ⟨[], []⟩ [4] [0, 3] [2])), (.or (.dsep ⟨[], []⟩ [0, 1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the ratio with P(t, y | c, b, do(a)) in the place of P(t, y | a, c, b): ({A} ⊥ {T, Y} | {B, C} in G[under A]). -/
def W_1_1 : Crit 5 := (.dsep ⟨[], [2]⟩ [2] [0, 1] [3, 4])

/-- Its criterion: false. -/
def C_1_1 : Crit 5 := .ff

/-- Its removals: false; false; (({T, Y} ⊥ {D} | {A, B, C} in G[bar A]) ∨ (for some part E of A: ((({D} ⊥ {E} | {C} in G) ∧ ¬(A ∈ An(C) in G) ∧ ({D} ⊥ {A} | {C} in G[bar A])) ∧ ({D} ⊥ {B} | {A, C, E} in G[bar A,E])))). -/
def D_1_1 : Fin 3 → GraphCond 6 := ![(Crit.sets (.ff : Crit 6)),
  (Crit.sets (.ff : Crit 6)),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2], []⟩ [0, 1] [5] [2, 3, 4]) : Crit 6))
    (GraphCond.somePart 0 (.and (.and (.dsep ⟨[], []⟩ [5] [6] [4]) (.and (.not (.anc ⟨[], []⟩ 2 4)) (.dsep ⟨[2], []⟩ [5] [2] [4]))) (.dsep ⟨[2, 6], []⟩ [5] [3] [2, 4, 6]))))]

/-- A step to P(y | c, b, do(a, t)) averaged over P(a, c) P(b): (({T} ⊥ {Y} | {A, B, C, D} in G[bar A; under T]) ∧ ({T} ⊥ {C} | {A, B, D} in G[bar A]) ∧ ({Y} ⊥ {D} | {A, B, C, T} in G[bar A,T]) ∧ ({C} ⊥ {D} | {} in G)). -/
def W_1_1_1 : Crit 6 := (.and (.dsep ⟨[2], [0]⟩ [0] [1] [2, 3, 4, 5]) (.and (.dsep ⟨[2], []⟩ [0] [4] [2, 3, 5]) (.and (.dsep ⟨[2, 0], []⟩ [1] [5] [2, 3, 4, 0]) (.dsep ⟨[], []⟩ [4] [5] []))))

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G) ∧ ¬(C ∈ An(C) in G)). -/
def C_1_1_1 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.not (.anc ⟨[], []⟩ 3 3)) (.not (.anc ⟨[], []⟩ 4 4))))

/-- Its removals: (((¬(D ∈ An(B) in G) ∧ ¬(D ∈ An(C) in G)) ∧ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T,D])) ∨ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T])); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (({D} ⊥ {A} | {B} in G[under A]) ∧ ((¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(D) in G)) ∨ ({D} ⊥ {T} | {A, B} in G[bar A])) ∧ ({D} ⊥ {C} | {A, B, T} in G[bar A,T]))); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (for some part E of A: ((({D} ⊥ {E} | {C} in G) ∧ ¬(A ∈ An(C) in G) ∧ ({D} ⊥ {A} | {C} in G[bar A])) ∧ ((¬(T ∈ An(C) in G) ∧ ¬(T ∈ An(D) in G)) ∨ ({D} ⊥ {T} | {A, C, E} in G[bar A,E])) ∧ ({D} ⊥ {B} | {A, C, E, T} in G[bar A,E,T])))). -/
def D_1_1_1 : Fin 3 → GraphCond 6 := ![(GraphCond.or (Crit.sets ((.and (.and (.not (.anc ⟨[], []⟩ 5 3)) (.not (.anc ⟨[], []⟩ 5 4))) (.dsep ⟨[2, 0, 5], []⟩ [1] [5] [0, 2, 3, 4])) : Crit 6))
    (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (Crit.sets ((.and (.dsep ⟨[], [2]⟩ [5] [2] [3]) (.and (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 5))) (.dsep ⟨[2], []⟩ [5] [0] [2, 3])) (.dsep ⟨[2, 0], []⟩ [5] [4] [2, 3, 0]))) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (GraphCond.somePart 0 (.and (.and (.dsep ⟨[], []⟩ [5] [6] [4]) (.and (.not (.anc ⟨[], []⟩ 2 4)) (.dsep ⟨[2], []⟩ [5] [2] [4]))) (.and (.or (.and (.not (.anc ⟨[], []⟩ 0 4)) (.not (.anc ⟨[], []⟩ 0 5))) (.dsep ⟨[2, 6], []⟩ [5] [0] [2, 4, 6])) (.dsep ⟨[2, 6, 0], []⟩ [5] [3] [2, 4, 6, 0])))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_1_1 : GraphCond 5 := GraphCond.PrunedBy
  (GraphCond.or C_1_1.sets
    (GraphCond.via 2 W_1_1_1 ![[0], [1], [2], [3], [4]] (GraphCond.PrunedBy C_1_1_1.sets D_1_1_1))) D_1_1

/-- After removals, the criterion or one of the steps holds. -/
def H_1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_1.sets
    (GraphCond.via 0 W_1_1 ![[0], [1], [2], [4], [3]] H_1_1)) D_1

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): ({T} ⊥ {B} | {A} in G). -/
def W_2 : Crit 4 := (.dsep ⟨[], []⟩ [0] [3] [2])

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

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a, t): ({A} ⊥ {B} | {} in G). -/
def W_3 : Crit 4 := (.dsep ⟨[], []⟩ [2] [3] [])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {B} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({B} ⊥ {Y} | {A, T} in G))). -/
def C_3 : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [3] [])) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [3] [0])) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [0])) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [3] [1] [2, 0]))))))

/-- Its removals: (({Y} ⊥ {C} | {A, T} in G) ∨ ({C} ⊥ {B} | {A, T} in G)); (({T} ⊥ {C} | {B} in G) ∨ ({A} ⊥ {C} | {B, T} in G)). -/
def D_3 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 0]) (.dsep ⟨[], []⟩ [4] [3] [2, 0])), (.or (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [3, 0]))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): ({T} ⊥ {A} | {B} in G). -/
def W_4 : Crit 4 := (.dsep ⟨[], []⟩ [0] [2] [3])

/-- Its criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({Y} ⊥ {T} | {A} in G[under T])) ∨ (({Y} ⊥ {A} | {T, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T])) ∨ (({A} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {A, B} in G[under T]))). -/
def C_4 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [1] [0] [2]))) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [3]))) (.and (.dsep ⟨[], []⟩ [2] [3] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3])))))))

/-- Its removals: (({T, B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_4 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_4_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: (¬(T ∈ An(Y) in G) ∧ ¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_4_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_4_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the effect: P(y | a, b, do(t)) averaged: ({T} ⊥ {Y} | {A, B} in G[under T]). -/
def W_4_2 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_4_2 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: ((({C} ⊥ {B} | {A} in G[bar T]) ∧ (¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])); ((({C} ⊥ {A} | {B} in G[bar T]) ∧ (¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])). -/
def D_4_2 : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[0], []⟩ [4] [3] [2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3])), (.or (.and (.dsep ⟨[0], []⟩ [4] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_4 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_4.sets
    (GraphCond.or (GraphCond.viaWhole W_4_1 ![[0], [1], [2], [3]] (C_4_1.pruned D_4_1))
    (GraphCond.viaWhole W_4_2 ![[0], [1], [2], [3]] (C_4_2.pruned D_4_2)))) D_4

/-- A step to R(y | a, t) = sum_b P(b) P(t | a, b, do(c)) P(y | b, do(t)), divided by its sum over y: (({Y} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {C} | {A, B} in G[under C])). -/
def W_5 : Crit 5 := (.and (.dsep ⟨[], [0]⟩ [1] [0] [3]) (.dsep ⟨[], [4]⟩ [0] [4] [2, 3]))

/-- Its criterion: ({Y} ⊥ {B} | {T} in G[bar T]). -/
def C_5 : Crit 5 := (.dsep ⟨[0], []⟩ [1] [3] [0])

/-- Its removals: ({T} ⊥ {D} | {A, B, C} in G[bar C]); ((({T} ⊥ {D} | {A, B, C} in G[bar C]) ∧ ((¬(T ∈ An(B) in G) ∧ ({D} ⊥ {T} | {B} in G[bar T])) ∨ (({D} ⊥ {T} | {B} in G) ∧ ({D} ⊥ {T} | {B} in G[under T])))) ∨ (for some part E of C: (({D} ⊥ {C} | {B} in G) ∧ ({D} ⊥ {C} | {B} in G[under C]) ∧ ¬(E ∈ An(B) in G[bar C]) ∧ ({D} ⊥ {E} | {B, C} in G[bar C,E]) ∧ ({D} ⊥ {A} | {B, C, E} in G[bar C,E]) ∧ ({Y} ⊥ {D} | {T, B} in G[bar T])))); false. -/
def D_5 : Fin 3 → GraphCond 6 := ![(Crit.sets ((.dsep ⟨[4], []⟩ [0] [5] [2, 3, 4]) : Crit 6)),
  (GraphCond.or (Crit.sets ((.and (.dsep ⟨[4], []⟩ [0] [5] [2, 3, 4]) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[0], []⟩ [5] [0] [3])) (.and (.dsep ⟨[], []⟩ [5] [0] [3]) (.dsep ⟨[], [0]⟩ [5] [0] [3])))) : Crit 6))
    (GraphCond.somePart 2 (.and (.dsep ⟨[], []⟩ [5] [4] [3]) (.and (.dsep ⟨[], [4]⟩ [5] [4] [3]) (.and (.not (.anc ⟨[4], []⟩ 6 3)) (.and (.dsep ⟨[4, 6], []⟩ [5] [6] [3, 4]) (.and (.dsep ⟨[4, 6], []⟩ [5] [2] [3, 4, 6]) (.dsep ⟨[0], []⟩ [1] [5] [0, 3])))))))),
  (Crit.sets (.ff : Crit 6))]

/-- A step to P(y | do(t)), the effect: (({T} ⊥ {B} | {A, D, C} in G[bar C]) ∧ ({Y} ⊥ {D} | {T, B} in G[bar T]) ∧ ({B} ⊥ {D} | {} in G) ∧ ({B} ⊥ {T} | {} in G[bar T])). -/
def W_5_1 : Crit 6 := (.and (.dsep ⟨[4], []⟩ [0] [3] [2, 5, 4]) (.and (.dsep ⟨[0], []⟩ [1] [5] [0, 3]) (.and (.dsep ⟨[], []⟩ [3] [5] []) (.dsep ⟨[0], []⟩ [3] [0] []))))

/-- Its criterion: true. -/
def C_5_1 : Crit 5 := .tt

/-- Its removals: false; false; false. -/
def D_5_1 : Fin 3 → Crit 6 := ![.ff, .ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H_5 : GraphCond 5 := GraphCond.PrunedBy
  (GraphCond.or C_5.sets
    (GraphCond.via 1 W_5_1 ![[0], [1], [2], [3], [4]] (C_5_1.pruned D_5_1))) D_5

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] H_1)
    (GraphCond.or (GraphCond.viaWhole W_2 ![[0], [1], [3], []] H_2)
    (GraphCond.or (GraphCond.viaWhole W_3 ![[0], [1], [3], [2]] (C_3.pruned D_3))
    (GraphCond.or (GraphCond.viaWhole W_4 ![[0], [1], [], []] H_4)
    (GraphCond.via 0 W_5 ![[0], [1], [2], [3], [4]] H_5)))))) D
namespace Copy32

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

end Copy32

namespace Copy13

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

end Copy13

namespace Copy08

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) P(y | a, t)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.prob 1 {0, 2}))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {B} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({B} ⊥ {Y} | {A, T} in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [3] [])) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [3] [0])) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [0])) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [3] [1] [2, 0]))))))

/-- When a variable `C` may be removed, from A: (({Y} ⊥ {C} | {A, T} in G) ∨ ({C} ⊥ {B} | {A, T} in G)); from B: (({T} ⊥ {C} | {B} in G) ∨ ({A} ⊥ {C} | {B, T} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 0]) (.dsep ⟨[], []⟩ [4] [3] [2, 0])), (.or (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [3, 0]))]
theorem addParents_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) : Monotone (addParents G) := by
  intro S U hSU j hj
  rcases mem_union.mp hj with hj | hj
  · exact mem_union_left _ (hSU hj)
  · obtain ⟨i, hi, hp⟩ := (mem_filter.mp hj).2
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hSU hi, hp⟩)

theorem parents_mem_ancestors {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {S : Finset ι} {i j : ι}
    (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S := by
  let A (k : ℕ) := (addParents G)^[k] S
  have step (k : ℕ) : A (k + 1) = addParents G (A k) :=
    Function.iterate_succ_apply' _ k S
  have inc (k : ℕ) : A k ⊆ A (k + 1) := by
    rw [step]
    exact subset_union_left
  have stable (k : ℕ) (h : (A k).card = (A (k + 1)).card) :
      (A (k + 1)).card = (A (k + 2)).card := by
    have e := eq_of_subset_of_card_le (inc k) h.ge
    rw [step (k + 1), ← e, ← step k]
    exact h
  -- The increasing parent closure has stabilized after at most |ι| steps.
  have eqCard : (A (Fintype.card ι + 1)).card = (A (Fintype.card ι)).card :=
    Nat.stabilises_of_monotone
      (monotone_nat_of_le_succ fun k => card_le_card (inc k))
      (fun k => card_le_univ (A k)) stable (Nat.le_succ _)
  have fixed := eq_of_subset_of_card_le (inc (Fintype.card ι)) eqCard.le
  change j ∈ A (Fintype.card ι)
  rw [fixed, step]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

theorem dsep_bar_of_not_ancestor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {t : ι} {B : Finset ι} (htb : Disjoint {t} B) (h : t ∉ ancestors G B) :
    DSep (bar G {t}) B {t} ∅ := by
  let H := bar G {t}
  let K := insert t (ancestors G B)
  have root : H t = ∅ := by simp [H, bar]
  have parent {i j : ι} (hi : i ∈ K) (hj : j ∈ H i) : j ∈ ancestors G B := by
    have hit : i ≠ t := by
      rintro rfl
      simp [root] at hj
    have hi' := (mem_insert.mp hi).resolve_left hit
    exact parents_mem_ancestors hi' (by simpa [H, bar, hit] using hj)
  have closed : addParents H K ⊆ K := by
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact hj
    · obtain ⟨i, hi, hp⟩ := (mem_filter.mp hj).2
      exact mem_insert_of_mem (parent hi hp)
  have seed : ({t} ∪ B : Finset ι) ⊆ K := by
    have self (k : ℕ) : B ⊆ (addParents G)^[k] (B : Finset ι) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans subset_union_left
    exact union_subset (singleton_subset_iff.mpr (mem_insert_self _ _))
      ((self _).trans (subset_insert _ _))
  have contained (k : ℕ) : (addParents H)^[k] ({t} ∪ B) ⊆ K := by
    induction k with
    | zero => exact seed
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (addParents_mono H ih).trans closed
  let A := ancestors H ({t} ∪ B)
  -- Every parent of a node in A is an ancestor of a node of B in G, so t is isolated.
  have noAdj (i : ι) : ¬ moralAdj H A t i := by
    rintro ⟨_, hi, hp | hp | ⟨c, hc, hp, _⟩⟩
    · simp [root] at hp
    · exact h (parent (contained _ hi) hp)
    · exact h (parent (contained _ hc) hp)
  have fromRoot : addNeighbours H A ∅ {t} = {t} := by
    ext i
    simp [addNeighbours, noAdj]
  have avoidsRoot (k : ℕ) : t ∉ (addNeighbours H A ∅)^[k] (B : Finset ι) := by
    induction k with
    | zero => exact disjoint_singleton_left.mp htb
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro ht
      rcases mem_union.mp ht with ht | ht
      · exact ih ht
      · obtain ⟨i, _, ha⟩ := (mem_filter.mp ht).2.2
        exact noAdj i ⟨ha.2.1, ha.1, by
          rcases ha.2.2 with hp | hp | ⟨c, hc, hp, hq⟩
          · exact Or.inr (Or.inl hp)
          · exact Or.inl hp
          · exact Or.inr (Or.inr ⟨c, hc, hq, hp⟩)⟩
  simp only [DSep, DSepDir, sdiff_empty, union_empty, union_comm (B : Finset ι) {t}]
  change Disjoint ((addNeighbours H A ∅)^[Fintype.card ι] B) {t} ∧
    Disjoint ((addNeighbours H A ∅)^[Fintype.card ι] {t}) B
  rw [Function.iterate_fixed fromRoot]
  exact ⟨disjoint_singleton_right.mpr (avoidsRoot _), htb⟩

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

/- Sums over disjoint blocks of variables. -/
theorem sum_union_off {U S : Finset ι} (h : Disjoint U S)
    (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ w ∈ off (U ∪ S) x, f w = ∑ z ∈ off S x, ∑ w ∈ off U z, f w := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i U hi ih =>
    obtain ⟨his, hus⟩ := disjoint_insert_left.mp h
    have hi' : i ∉ U ∪ S := by simp [hi, his]
    rw [insert_union, sum_off_insert hi', ih hus]
    exact sum_congr rfl fun z _ => (sum_off_insert hi z f).symm

theorem sum_margin (p : (∀ j, V j) → ℝ)
    {U S : Finset ι} (h : Disjoint U S) (x : ∀ j, V j) :
    ∑ z ∈ off U x, marg p (U ∪ S) z = marg p S x := by
  induction U using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i U hi ih =>
    obtain ⟨his, hus⟩ := disjoint_insert_left.mp h
    have hi' : i ∉ U ∪ S := by simp [hi, his]
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert p hi']
    exact ih hus

theorem agree_off {U S : Finset ι} {x z : ∀ j, V j}
    (hz : z ∈ off U x) (h : Disjoint U S) : ∀ i ∈ S, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_right.mp h hi)

theorem cond_off (p : (∀ j, V j) → ℝ) {U S W : Finset ι}
    {x z : ∀ j, V j} (hz : z ∈ off U x) (hs : Disjoint U S) (hw : Disjoint U W) :
    cond p S W z = cond p S W x :=
  cond_congr p S W (agree_off hz (disjoint_union_right.mpr ⟨hs, hw⟩))

theorem sum_normalized (p : (∀ j, V j) → ℝ)
    {U W : Finset ι} (h : Disjoint U W) (x : ∀ j, V j)
    (hp : 0 < marg p W x) :
    ∑ z ∈ off U x, cond p U W z = 1 := by
  unfold cond
  calc
    _ = ∑ z ∈ off U x, marg p (U ∪ W) z / marg p W x := by
      refine sum_congr rfl fun z hz => ?_
      rw [marg_congr p W (agree_off hz h)]
    _ = 1 := by rw [← Finset.sum_div, sum_margin p h, div_self hp.ne']

theorem chain (p : (∀ j, V j) → ℝ) (U S W : Finset ι)
    (x : ∀ j, V j) (hp : 0 < marg p (S ∪ W) x) :
    cond p (U ∪ S) W x = cond p S W x * cond p U (S ∪ W) x := by
  unfold cond
  rw [Finset.union_assoc, div_mul_div_comm, mul_comm (marg p W x),
    mul_div_mul_left _ _ hp.ne']

theorem total (p : (∀ j, V j) → ℝ) {U Y W : Finset ι}
    (hy : Disjoint U Y) (hw : Disjoint U W) (x : ∀ j, V j)
    (hp : ∀ z ∈ off U x, 0 < marg p (U ∪ W) z) :
    ∑ z ∈ off U x, cond p U W z * cond p Y (U ∪ W) z = cond p Y W x := by
  calc
    _ = ∑ z ∈ off U x, marg p (U ∪ (Y ∪ W)) z / marg p W x := by
      refine sum_congr rfl fun z hz => ?_
      rw [← chain p Y U W z (hp z hz), cond, Finset.union_assoc,
        Finset.union_left_comm Y U, marg_congr p W (agree_off hz hw)]
    _ = _ := by
      rw [← Finset.sum_div, sum_margin p (disjoint_union_right.mpr ⟨hy, hw⟩)]
      rfl

theorem joint_pos (M : Model G V) (S : Finset ι) (x : ∀ j, V j) :
    0 < marg M.joint S x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos _ _ _

/-- Average a conditional over U. Either the conditional ignores U, or
    the weight is the conditional distribution of U given W. -/
theorem average (M : Model G V) {U Y H W : Finset ι}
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
        rw [← Finset.sum_mul, sum_normalized _ hh x (joint_pos M _ _), one_mul]
  · simp only [h]
    exact total _ hy hw x fun _ _ => joint_pos M _ _

theorem markov (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    {Y U W : Finset ι} (hyu : Disjoint Y U) (hyw : Disjoint Y W)
    (huw : Disjoint U W) (h : DSep G Y U W) (z : ∀ j, V j) :
    cond M.joint Y (U ∪ W) z = cond M.joint Y W z := by
  simpa only [M.doJoint_empty] using dc.rule1 G hg M ∅ Y U W z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hyu hyw huw (by simpa using h)

structure Apart (T Y A B : Finset ι) : Prop where
  ty : Disjoint T Y
  ta : Disjoint T A
  tb : Disjoint T B
  ya : Disjoint Y A
  yb : Disjoint Y B
  ab : Disjoint A B

noncomputable def value (p : (∀ j, V j) → ℝ) (T Y A B : Finset ι)
    (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x,
    cond p A (B ∪ T) z * (cond p B ∅ z * cond p Y (A ∪ T) z)

/-- Split U out of A and sum over it first. -/
theorem dropA (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    {T Y A B U : Finset ι} (d : Apart T Y A B)
    (ut : Disjoint U T) (uy : Disjoint U Y) (ua : Disjoint U A) (ub : Disjoint U B)
    (h : DSep G Y U (A ∪ T) ∨ DSep G U B (A ∪ T)) (x : ∀ j, V j) :
    value M.joint T Y (U ∪ A) B x = value M.joint T Y A B x := by
  have uw := disjoint_union_right.mpr ⟨ua, ut⟩
  have uh := disjoint_union_right.mpr ⟨ua, disjoint_union_right.mpr ⟨ub, ut⟩⟩
  have hm : ∀ z, ∑ w ∈ off U z, cond M.joint U (A ∪ (B ∪ T)) w *
      cond M.joint Y (U ∪ (A ∪ T)) w = cond M.joint Y (A ∪ T) z := by
    apply average M uy uh uw
    rcases h with h | h
    · exact Or.inl (markov dc hg M uy.symm
        (disjoint_union_right.mpr ⟨d.ya, d.ty.symm⟩) uw h)
    · right
      rw [Finset.union_left_comm A B]
      exact markov dc hg M ub uw (disjoint_union_right.mpr ⟨d.ab.symm, d.tb.symm⟩) h
  unfold value
  rw [Finset.union_assoc U A B, sum_union_off (disjoint_union_right.mpr ⟨ua, ub⟩)]
  refine sum_congr rfl fun z _ => ?_
  rw [← hm z, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [chain M.joint U A _ w (joint_pos M _ _), Finset.union_assoc U A T,
    cond_off M.joint hw ua (disjoint_union_right.mpr ⟨ub, ut⟩),
    cond_off M.joint hw ub (disjoint_empty_right U)]
  ring

/-- Split U out of B and sum over it first. -/
theorem dropB (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    {T Y A B U : Finset ι} (d : Apart T Y A B)
    (ut : Disjoint U T) (uy : Disjoint U Y) (ua : Disjoint U A) (ub : Disjoint U B)
    (h : DSep G T U B ∨ DSep G A U (B ∪ T)) (x : ∀ j, V j) :
    value M.joint T Y A (U ∪ B) x = value M.joint T Y A B x := by
  have uw := disjoint_union_right.mpr ⟨ub, ut⟩
  have hm : ∀ z, ∑ w ∈ off U z, cond M.joint U B w *
      cond M.joint A (U ∪ (B ∪ T)) w = cond M.joint A (B ∪ T) z := by
    apply average M ua ub uw
    rcases h with h | h
    · right
      rw [Finset.union_comm B T]
      exact fun z => (markov dc hg M ut ub d.tb h.symm z).symm
    · exact Or.inl (markov dc hg M ua.symm
        (disjoint_union_right.mpr ⟨d.ab, d.ta.symm⟩) uw h)
  unfold value
  rw [Finset.union_left_comm A U B, sum_union_off (disjoint_union_right.mpr ⟨ua, ub⟩)]
  refine sum_congr rfl fun z _ => ?_
  rw [← hm z, Finset.sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [chain M.joint U B ∅ w (joint_pos M _ _), Finset.union_empty B,
    Finset.union_assoc U B T, cond_off M.joint hw ub (disjoint_empty_right U),
    cond_off M.joint hw uy (disjoint_union_right.mpr ⟨ua, ut⟩)]
  ring

theorem cond_none (M : Model G V) (W : Finset ι) (z : ∀ j, V j) :
    cond M.joint ∅ W z = 1 := by
  rw [cond, Finset.empty_union, div_self (joint_pos M _ _).ne']

/-- In the first two cases of C, the whole block B can be removed.
    In the third case the whole block A can be removed. -/
theorem observational (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    {T Y A B : Finset ι} (d : Apart T Y A B)
    (h : DSep G T B ∅ ∨ DSep G A B T ∨ DSep G A Y T) (x : ∀ j, V j) :
    value M.joint T Y A B x = cond M.joint Y T x := by
  rcases or_assoc.mpr h with hb | ha
  · have d' : Apart T Y A ∅ := ⟨d.ty, d.ta, by simp, d.ya, by simp, by simp⟩
    have e := dropB dc hg M d' d.tb.symm d.yb.symm d.ab.symm (disjoint_empty_right B)
      (by simpa only [Finset.empty_union] using hb) x
    rw [Finset.union_empty] at e
    rw [e]
    simp only [value, Finset.union_empty, Finset.empty_union, cond_none, one_mul]
    exact total _ d.ya.symm d.ta.symm x fun _ _ => joint_pos M _ _
  · have d' : Apart T Y ∅ B := ⟨d.ty, by simp, d.tb, by simp, d.yb, by simp⟩
    have e := dropA dc hg M d' d.ta.symm d.ya.symm (disjoint_empty_right A) d.ab
      (Or.inl (by simpa only [Finset.empty_union] using ha.symm)) x
    rw [Finset.union_empty] at e
    rw [e]
    simp only [value, Finset.empty_union, cond_none, one_mul]
    calc
      _ = ∑ z ∈ off B x, cond M.joint B ∅ z * cond M.joint Y T x := by
        refine sum_congr rfl fun z hz => ?_
        rw [cond_off M.joint hz d.yb.symm d.tb.symm]
      _ = _ := by
        rw [← Finset.sum_mul, sum_normalized _ (disjoint_empty_right B) x
          (joint_pos M _ _), one_mul]

theorem exchange (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    {T Y W : Finset ι} (ty : Disjoint T Y) (tw : Disjoint T W) (yw : Disjoint Y W)
    (h : DSep (under G T) T Y W) (z : ∀ j, V j) :
    cond M.joint Y (W ∪ T) z = cond (M.doJoint T z) Y W z := by
  rw [Finset.union_comm W T]
  simpa only [M.doJoint_empty, Finset.empty_union] using
    dc.rule2 G hg M ∅ Y T W z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) ty.symm yw tw (by simpa using h.symm)

/-- In the last case, summing over A produces the adjustment formula
    for B. Rules 2 and 3 turn both factors into interventional ones. -/
theorem adjusted (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    {t : ι} {Y A B : Finset ι} (d : Apart {t} Y A B) (hn : t ∉ ancestors G B)
    (h : DSep (under G {t}) {t} Y B) (hs : DSep G B Y (A ∪ {t})) (x : ∀ j, V j) :
    value M.joint {t} Y A B x = cond (M.doJoint {t} x) Y ∅ x := by
  have hb (z : ∀ j, V j) : cond (M.doJoint {t} z) B ∅ z = cond M.joint B ∅ z := by
    simpa only [Finset.empty_union, M.doJoint_empty] using
      dc.rule3 G hg M ∅ B {t} ∅ z z (fun _ _ => rfl)
        (by simp) (by simp) (by simp) d.tb.symm (by simp) (by simp)
        (by simpa using dsep_bar_of_not_ancestor d.tb hn)
  have hy (w : ∀ j, V j) :
      cond M.joint Y (A ∪ (B ∪ {t})) w = cond M.joint Y (A ∪ {t}) w := by
    rw [Finset.union_left_comm A B]
    exact markov dc hg M d.yb (disjoint_union_right.mpr ⟨d.ya, d.ty.symm⟩)
      (disjoint_union_right.mpr ⟨d.ab.symm, d.tb.symm⟩) hs.symm w
  have hdo (z : ∀ j, V j) (hz : z ∈ off B x) : M.doJoint {t} z = M.doJoint {t} x :=
    M.doJoint_congr _ (agree_off hz d.tb.symm)
  have hp (z : ∀ j, V j) (hz : z ∈ off B x) :
      0 < marg (M.doJoint {t} x) (B ∪ ∅) z := by
    rw [← hdo z hz]
    exact M.marg_doJoint_pos _ _ _
  unfold value
  rw [sum_union_off d.ab, ← total _ d.yb.symm (disjoint_empty_right B) x hp]
  refine sum_congr rfl fun z hz => ?_
  rw [← hdo z hz, hb z, Finset.union_empty,
    ← exchange dc hg M d.ty d.tb d.yb h z,
    ← total M.joint d.ya.symm (disjoint_union_right.mpr ⟨d.ab, d.ta.symm⟩)
      z (fun _ _ => joint_pos M _ _), Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [hy w, cond_off M.joint hw d.ab (disjoint_empty_right A)]
  ring

end

section
variable {n : ℕ} {G : Graph (Fin n)}
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem eval_bound (R : Fin 4 → Finset (Fin n)) (p : (∀ j, V j) → ℝ)
    (x : ∀ j, V j) :
    (F.bindSets R).eval p x = value p (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion,
    biUnion_empty, SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob,
    value, off, Finset.union_comm (R 0) (R 3), Finset.union_comm (R 0) (R 2)]

theorem apart_of_binding (hr : Binding R t y) :
    Apart (R 0) (R 1) (R 2) (R 3) :=
  ⟨hr.disjoint 0 1 (by decide), hr.disjoint 0 2 (by decide),
   hr.disjoint 0 3 (by decide), hr.disjoint 1 2 (by decide),
   hr.disjoint 1 3 (by decide), hr.disjoint 2 3 (by decide)⟩

theorem base_case (dc : DoCalculus (Fin n) V) (hg : Acyclic G)
    (hr : Binding R t y) (hc : C.HoldsSets G R) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  have d := apart_of_binding hr
  rw [hr.treatment, hr.outcome] at d
  rw [eval_bound, hr.treatment, hr.outcome, M.effect_eq_cond hg]
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, Finset.union_empty,
    bar_empty, under_empty, hr.treatment, hr.outcome, Finset.mem_singleton,
    exists_eq_left] at hc
  have simple (h : DSep (under G {t}) {t} {y} ∅)
      (hs : DSep G {t} (R 3) ∅ ∨ DSep G (R 2) (R 3) {t} ∨ DSep G (R 2) {y} {t}) :
      value M.joint {t} {y} (R 2) (R 3) x = cond (M.doJoint {t} x) {y} ∅ x := by
    rw [observational dc hg M d hs]
    simpa only [Finset.empty_union] using
      exchange dc hg M d.ty (by simp) (by simp) h x
  rcases hc with ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨hn, h, hs⟩
  · exact simple h (.inl hs)
  · exact simple h (.inr (.inl hs))
  · exact simple h (.inr (.inr hs))
  · exact adjusted dc hg M d hn h hs x

theorem binding_remove (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have sub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases h : j = i.succ.succ
    · subst j
      simpa only [remove, Function.update_self] using
        (sdiff_subset : R i.succ.succ \ {v} ⊆ R i.succ.succ)
    · simp [remove, Function.update_of_ne h]
  refine ⟨?_, ?_, fun j k h => (hr.disjoint j k h).mono (sub j) (sub k)⟩
  · rw [remove, Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i.succ)), hr.treatment]
  · have h1 : (1 : Fin 4) ≠ i.succ.succ :=
      Ne.symm ((Fin.succ_injective 3).ne (Fin.succ_ne_zero i))
    rw [remove, Function.update_of_ne h1, hr.outcome]

theorem remove_value (dc : DoCalculus (Fin n) V) (hg : Acyclic G)
    (hr : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_bound, eval_bound]
  have d := apart_of_binding hr
  have dr := apart_of_binding (binding_remove hr i v)
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · have sub : {v} ⊆ R 2 := singleton_subset_iff.mpr hv
    change Apart (R 0) (R 1) (R 2 \ {v}) (R 3) at dr
    simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
    have e := dropA dc hg M dr (disjoint_of_subset_left sub d.ta.symm)
      (disjoint_of_subset_left sub d.ya.symm) disjoint_sdiff
      (disjoint_of_subset_left sub d.ab) hd x
    rw [Finset.union_sdiff_of_subset sub] at e
    exact e
  · have sub : {v} ⊆ R 3 := singleton_subset_iff.mpr hv
    change Apart (R 0) (R 1) (R 2) (R 3 \ {v}) at dr
    simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
    have e := dropB dc hg M dr (disjoint_of_subset_left sub d.tb.symm)
      (disjoint_of_subset_left sub d.yb.symm) (disjoint_of_subset_left sub d.ab.symm)
      disjoint_sdiff hd x
    rw [Finset.union_sdiff_of_subset sub] at e
    exact e

end

theorem sufficient : Formula.SetSufficient F (C.pruned D) := by
  intro dc n G hg R t y hr hc card M x
  change Crit.Pruned C D G R at hc
  induction hc with
  | base R h =>
    exact base_case (dc n card) hg hr h M x
  | step R i v hv hd _ ih =>
    rw [remove_value (dc n card) hg hr i v hv hd M x]
    exact ih (binding_remove hr i v)

end Copy08

noncomputable section
set_option maxHeartbeats 100000
open Copy32
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}
variable {A B S U Z X Y T J K : Finset ι} {f g c : Fn V}
variable (M : Model G V)

def inner (T Y A B : Finset ι) : Fn V :=
  weighted M B (P M T (A ∪ B)) (P M Y (T ∪ B))
def value (T Y A B : Finset ι) : Fn V := av M A ∅ (inner M T Y A B)

theorem av_one (h : Disjoint A S) : av M A S (1 : Fn V) = 1 :=
  av_const M h (fun _ _ _ => rfl)

theorem total_response (hyt : Disjoint Y T) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) :
    total (Y ∪ B) (P M B ∅ * (P M T (A ∪ B) * P M Y (T ∪ B))) =
      av M B ∅ (P M T (A ∪ B)) := by
  rw [union_comm Y B, total_union hyb.symm,
    ← mul_assoc, total_mul (Pfree M (de hyb) |>.mul (Pfree M (dj hyt (dj hya hyb))))]
  have e : total Y (P M Y (T ∪ B)) = 1 := by
    have e := total_cond M.joint (A := Y) (B := ∅) (S := T ∪ B) (by simpa using dj hyt hyb)
    rw [union_empty] at e
    funext x
    rw [P, e, cond, empty_union, div_self (obs_pos M _ _).ne']
    rfl
  rw [e, mul_one]
  rfl

theorem eval_value {n : ℕ} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    (hr : Binding R t y) {G' : Graph (Fin n)}
    {V' : Fin n → Type} [∀ i, Fintype (V' i)] [∀ i, DecidableEq (V' i)]
    (N : Model G' V') (x : ∀ j, V' j) :
    (F.bindSets R).eval N.joint x = value N (R 0) (R 1) (R 2) (R 3) x := by
  have den := total_response N (hr.disjoint 1 0 (by decide))
    (hr.disjoint 1 2 (by decide)) (hr.disjoint 1 3 (by decide))
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, SetFormula.eval_div]
  change av N (R 2) ∅
    (total (R 3) (P N (R 3) ∅ * (P N (R 0) (R 2 ∪ R 3) * P N (R 1) (R 0 ∪ R 3))) /
     total (R 1 ∪ R 3) (P N (R 3) ∅ * (P N (R 0) (R 2 ∪ R 3) * P N (R 1) (R 0 ∪ R 3)))) x = _
  rw [den]
  rfl

theorem weighted_scale (hc : ∀ z, 0 < c z)
    (hf : Free B c) : weighted M B (c * f) g = weighted M B f g := by
  rw [weighted, mul_assoc, av_mul M hf, av_mul M hf, weighted]
  funext x
  exact mul_div_mul_left _ _ (hc x).ne'

theorem weighted_const (hc : ∀ z, 0 < c z)
    (hf : Free B c) : weighted M B c g = av M B ∅ g := by
  rw [weighted, av_mul M hf, av_const M (disjoint_empty_right _) hf]
  exact div_cancel _ _ hc

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

omit dc hG in
theorem swap_bayes (A B S : Finset ι) :
    P M A S * P M B (A ∪ S) = P M B S * P M A (B ∪ S) := by
  rw [← Pchain, union_comm A B, Pchain]

theorem inner_dropA (hta : Disjoint T A) (htb : Disjoint T B)
    (hab : Disjoint A B) (hxt : Disjoint X T) (hxa : Disjoint X A) (hxb : Disjoint X B)
    (ci : DSep G T X (A ∪ B) ∨
      (DSep G B X A ∧ DSep G B X (A ∪ T))) :
    inner M T Y (A ∪ X) B = inner M T Y A B := by
  have sh : A ∪ X ∪ B = X ∪ (A ∪ B) := by ac_rfl
  unfold inner
  rw [sh]
  rcases ci with hs | ⟨hb,hbt⟩
  · rw [obs M dc hG hs hxt.symm (dj hta htb) (dj hxa hxb)]
  · have e1 := obs M dc hG hb hxb.symm hab.symm hxa
    have e2 := obs M dc hG hbt hxb.symm (dj hab.symm htb.symm) (dj hxa hxt)
    have factor : P M T (X ∪ (A ∪ B)) =
        (P M T (X ∪ A) / P M T A) * P M T (A ∪ B) := by
      have e := swap_bayes M B T (X ∪ A)
      rw [show B ∪ (X ∪ A) = X ∪ (A ∪ B) by ac_rfl,
        show T ∪ (X ∪ A) = X ∪ (A ∪ T) by ac_rfl, e2, e1] at e
      have e' := swap_bayes M B T A
      rw [union_comm B A, union_comm T A] at e'
      funext x
      have h := congrFun e x
      have h' := congrFun e' x
      have hb := (Ppos M B A x).ne'
      have ht := (Ppos M T A x).ne'
      simp only [Pi.mul_apply] at h h'
      change P M T (X ∪ (A ∪ B)) x =
        (P M T (X ∪ A) x / P M T A x) * P M T (A ∪ B) x
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff ht).mpr
      apply mul_left_cancel₀ hb
      calc
        P M B A x * (P M T (X ∪ (A ∪ B)) x * P M T A x) =
            (P M T (X ∪ A) x * P M B (A ∪ T) x) * P M T A x := by rw [← mul_assoc, h]
        _ = P M B A x * (P M T (X ∪ A) x * P M T (A ∪ B) x) := by
          rw [mul_assoc, mul_comm (P M B (A ∪ T) x), ← h']; ring

    rw [factor]
    apply weighted_scale M
    · exact fun z => div_pos (Ppos M _ _ _) (Ppos M _ _ _)
    · exact (Pfree M (dj htb.symm (dj hxb.symm hab.symm))).div
        (Pfree M (dj htb.symm hab.symm))

theorem remove_outer (hta : Disjoint T A) (htb : Disjoint T B)
    (hab : Disjoint A B) (hxt : Disjoint X T) (hxy : Disjoint X Y)
    (hxa : Disjoint X A) (hxb : Disjoint X B)
    (ci : DSep G T X (A ∪ B) ∨ (DSep G B X A ∧ DSep G B X (A ∪ T))) :
    value M T Y (A ∪ X) B = value M T Y A B := by
  have hf : Free X (inner M T Y A B) := by
    unfold inner weighted
    exact (av_free M (de hxb)
      ((Pfree M (dj hxt (dj hxa hxb))).mul (Pfree M (dj hxy (dj hxt hxb))))).div
      (av_free M (de hxb) (Pfree M (dj hxt (dj hxa hxb))))
  rw [value, inner_dropA M dc hG hta htb hab hxt hxa hxb ci,
    av_split0 M hxa.symm, av_const M hxa hf]
  rfl



theorem weighted_bayes (htb : Disjoint T B) (g : Fn V) :
    weighted M B (P M T B) g = av M B T g := by
  have e := swap_bayes M B T ∅
  simp only [union_empty] at e
  have ht := Pfree M (de htb.symm)
  rw [weighted, av, av, ← mul_assoc, e, mul_assoc, total_mul ht,
    total_mul ht]
  have eb : total B (P M B T) = 1 := by
    have h := av_one M htb.symm
    simpa only [av, mul_one] using h
  rw [eb, mul_one]
  exact div_cancel _ _ (Ppos M _ _)

theorem inner_irrelevant (hta : Disjoint T A) (htb : Disjoint T B)
    (hab : Disjoint A B) (hyb : Disjoint Y B) (hyt : Disjoint Y T)
    (hs : DSep G A T B) : inner M T Y A B = P M Y T := by
  rw [inner, obs M dc hG hs.symm hta htb hab,
    weighted_bayes M dc hG htb, union_comm T B,
    av_total M (dj hyb.symm htb.symm)]

theorem value_irrelevant (hta : Disjoint T A) (htb : Disjoint T B)
    (hab : Disjoint A B) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hyt : Disjoint Y T) (hs : DSep G A T B) : value M T Y A B = P M Y T := by
  rw [value, inner_irrelevant M dc hG hta htb hab hyb hyt hs,
    av_const M (disjoint_empty_right _) (Pfree M (dj hya.symm hta.symm))]

theorem value_adjust (hta : Disjoint T A) (htb : Disjoint T B)
    (hab : Disjoint A B) (hya : Disjoint Y A)
    (hs : DSep G T B A) : value M T Y A B = av M B ∅ (P M Y (T ∪ B)) := by
  have et := obs M dc hG hs htb hta hab.symm
  rw [union_comm B A] at et
  rw [value, inner, et, weighted_const M (Ppos M _ _)
    (Pfree M (dj htb.symm hab.symm)),
    av_const M (disjoint_empty_right _) (av_free M (de hab)
      (Pfree M (dj hya.symm (dj hta.symm hab))))]

theorem adjusted_sets {t : ι} (ht : T = {t})
    (hty : Disjoint T Y) (htb : Disjoint T B) (hyb : Disjoint Y B)
    (hn : ¬ ∃ i ∈ T, i ∈ ancestors G B)
    (hs : DSep (under G T) T Y B) :
    av M B ∅ (P M Y (T ∪ B)) = act M T Y ∅ := by
  have hp := preserve_after M dc hG (A := ∅) (Y := B) (S := ∅) ht (disjoint_empty_left _)
    (disjoint_empty_left _) (disjoint_empty_left _)
    htb (disjoint_empty_right _) (disjoint_empty_right _) (by simpa using hn)
  rw [act_empty, empty_union] at hp
  rw [exchange M dc hG hs.symm hty.symm hyb htb]
  simpa only [union_empty] using
    av_act M (A := B) (T := T) (Y := Y) (S := ∅) htb.symm (de hyb.symm) hp

end

noncomputable section
set_option maxHeartbeats 100000
open Copy32
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

theorem criterion_valid {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (hc : C.HoldsSets G R) :
    value M (R 0) (R 1) (R 2) (R 3) = act M (R 0) (R 1) ∅ := by
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hc
  have d := h.disjoint
  rcases hc with ⟨hu, hy | ha⟩ | ⟨hb, hn, hu⟩
  · have e := obs M dc hG hy.symm (d 1 3 (by decide)) (d 1 0 (by decide)) (d 3 0 (by decide))
    rw [union_comm (R 3) (R 0)] at e
    rw [value, inner, e, weighted_out M (Ppos M _ _)
      (Pfree M (dj (d 3 1 (by decide)) (d 3 0 (by decide)))),
      av_const M (disjoint_empty_right _) (Pfree M (dj (d 2 1 (by decide)) (d 2 0 (by decide))))]
    simpa only [union_empty] using exchange M dc hG hu.symm (d 1 0 (by decide)) (disjoint_empty_right _) (disjoint_empty_right _)
  · rw [value_irrelevant M dc hG (d 0 2 (by decide)) (d 0 3 (by decide))
      (d 2 3 (by decide)) (d 1 2 (by decide)) (d 1 3 (by decide)) (d 1 0 (by decide)) ha]
    simpa only [union_empty] using exchange M dc hG hu.symm (d 1 0 (by decide)) (disjoint_empty_right _) (disjoint_empty_right _)
  · rw [value_adjust M dc hG (d 0 2 (by decide)) (d 0 3 (by decide))
      (d 2 3 (by decide)) (d 1 2 (by decide)) hb]
    exact adjusted_sets M dc hG h.treatment (d 0 1 (by decide)) (d 0 3 (by decide))
      (d 1 3 (by decide)) hn hu

theorem step_one_eq {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (hw : W_1.HoldsSets G R) :
    value M (R 0) (R 1) (R 2) (R 3) = Copy32.shape M (R 0) (R 1) (R 2) (R 3) := by
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  have d := h.disjoint
  have e := obs M dc hG hw (d 1 2 (by decide))
    (dj (d 1 3 (by decide)) (d 1 0 (by decide)))
    (dj (d 2 3 (by decide)) (d 2 0 (by decide)))
  rw [show R 2 ∪ (R 3 ∪ R 0) = R 0 ∪ (R 2 ∪ R 3) by ac_rfl,
    union_comm (R 3) (R 0)] at e
  rw [value, inner, ← e, Copy32.shape, ratio, q, q, Pchain]
  rfl

omit dc hG in
theorem regroup_id4 (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases hi with rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]

end

noncomputable section
set_option maxHeartbeats 100000
open Copy32
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {T Y A B X : Finset ι}
variable (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem inner_dropB (hta : Disjoint T A) (htb : Disjoint T B)
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hab : Disjoint A B) (hxt : Disjoint X T) (hxy : Disjoint X Y)
    (hxa : Disjoint X A) (hxb : Disjoint X B)
    (ci : (DSep G T X (A ∪ B) ∧ DSep G T X B) ∨
      (DSep G T X (A ∪ B) ∧ DSep G Y X (B ∪ T)) ∨
      (DSep G A X B ∧ DSep G Y X (B ∪ T)) ∨
      (DSep G A X B ∧ DSep G A X (B ∪ T))) :
    inner M T Y A (B ∪ X) = inner M T Y A B := by
  have fx : Free X (P M T (A ∪ B)) := Pfree M (dj hxt (dj hxa hxb))
  have gy : Free X (P M Y (T ∪ B)) := Pfree M (dj hxy (dj hxt hxb))
  have sh : A ∪ (B ∪ X) = X ∪ (A ∪ B) := by ac_rfl
  have sy : T ∪ (B ∪ X) = X ∪ (T ∪ B) := by ac_rfl
  have marginal (ht : P M T (X ∪ (A ∪ B)) = P M T (A ∪ B) ∨
      P M X B = P M X (A ∪ B)) :
      av M X B (P M T (X ∪ (A ∪ B))) = P M T (A ∪ B) := by
    rcases ht with ht | ht
    · rw [ht, av_const M hxb fx]
    · rw [av_change M ht, av_total M (dj hxt (dj hxa hxb))]
  have balance (ht : (DSep G T X (A ∪ B) ∧ DSep G T X B) ∨
      (DSep G A X B ∧ DSep G A X (B ∪ T))) :
      P M X B * P M T (X ∪ (A ∪ B)) =
        P M T (A ∪ B) * P M X (T ∪ B) := by
    rcases ht with ⟨ht,hx⟩ | ⟨ha,hat⟩
    · rw [obs M dc hG ht hxt.symm (dj hta htb) (dj hxa hxb),
        obs M dc hG hx.symm hxt hxb htb, mul_comm]
    · have ex := obs M dc hG ha.symm hxa hxb hab
      have ext := obs M dc hG hat.symm hxa (dj hxb hxt) (dj hab hta.symm)
      rw [union_comm B T, show A ∪ (T ∪ B) = T ∪ (A ∪ B) by ac_rfl] at ext
      have e := swap_bayes M X T (A ∪ B)
      rw [ex, ext] at e
      exact e
  have en : av M X B (P M T (X ∪ (A ∪ B)) * P M Y (X ∪ (T ∪ B))) =
      P M T (A ∪ B) * P M Y (T ∪ B) := by
    rcases ci with ht | ⟨ht,hy⟩ | ⟨ha,hy⟩ | ha
    · rw [av, ← mul_assoc, balance (Or.inl ht), mul_assoc, total_mul fx,
        ← av, av_total M (dj hxy (dj hxt hxb))]
    · have ey := obs M dc hG hy hxy.symm (dj hyb hyt) (dj hxb hxt)
      rw [union_comm B T] at ey
      rw [ey, mul_comm _ (P M Y (T ∪ B)), av_mul M gy,
        marginal (Or.inl (obs M dc hG ht hxt.symm (dj hta htb) (dj hxa hxb))), mul_comm]
    · have ey := obs M dc hG hy hxy.symm (dj hyb hyt) (dj hxb hxt)
      rw [union_comm B T] at ey
      rw [ey, mul_comm _ (P M Y (T ∪ B)), av_mul M gy,
        marginal (Or.inr (obs M dc hG ha.symm hxa hxb hab).symm), mul_comm]
    · rw [av, ← mul_assoc, balance (Or.inr ha), mul_assoc, total_mul fx,
        ← av, av_total M (dj hxy (dj hxt hxb))]
  have ed : av M X B (P M T (X ∪ (A ∪ B))) = P M T (A ∪ B) := by
    rcases ci with ⟨ht,_⟩ | ⟨ht,_⟩ | ⟨ha,_⟩ | ⟨ha,_⟩
    · exact marginal (Or.inl (obs M dc hG ht hxt.symm (dj hta htb) (dj hxa hxb)))
    · exact marginal (Or.inl (obs M dc hG ht hxt.symm (dj hta htb) (dj hxa hxb)))
    · exact marginal (Or.inr (obs M dc hG ha.symm hxa hxb hab).symm)
    · exact marginal (Or.inr (obs M dc hG ha.symm hxa hxb hab).symm)
  rw [inner, weighted, av_split0 M hxb.symm, av_split0 M hxb.symm, sh, sy, en, ed]
  rfl

end

noncomputable section
set_option maxHeartbeats 100000
open Copy32
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {A B T S : Finset ι} {f g c : Fn V}
variable (M : Model G V)

theorem normalized_weights (hc : ∀ z, 0 < c z) (hf : Free B c)
    (hbs : Disjoint B S) (he : P M B ∅ * f = c * P M B S) :
    weighted M B f g = av M B S g := by
  rw [weighted, av, av, ← mul_assoc, he, mul_assoc, total_mul hf, total_mul hf]
  have eb : total B (P M B S) = 1 := by
    have h := av_one M hbs
    simpa only [av, mul_one] using h
  rw [eb, mul_one]
  exact div_cancel _ _ hc

theorem weighted_given (dc : DoCalculus ι V) (hG : Acyclic G)
    (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hs : DSep G A B ∅) :
    weighted M B (P M T (A ∪ B)) g = av M B (T ∪ A) g := by
  apply normalized_weights M (Ppos M T A)
    (Pfree M (dj htb.symm hab.symm)) (dj htb.symm hab.symm)
  have e := swap_bayes M B T A
  rw [union_comm B A, indep M dc hG hs.symm hab.symm] at e
  exact e

theorem P_empty (S : Finset ι) : P M ∅ S = 1 := by
  funext x
  change cond M.joint ∅ S x = 1
  rw [cond, empty_union, div_self (obs_pos M _ _).ne']

end

noncomputable section
set_option maxHeartbeats 100000
open Copy32
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V)

theorem four_roles (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide

theorem regroup_two (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [3], []] R = ![R 0, R 1, R 3, ∅] := by
  funext i
  rcases four_roles i with rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]

theorem regroup_three (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [3], [2]] R = ![R 0, R 1, R 3, R 2] := by
  funext i
  rcases four_roles i with rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]

theorem regroup_four (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [], []] R = ![R 0, R 1, ∅, ∅] := by
  funext i
  rcases four_roles i with rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]

theorem eval_product (R : Fin 4 → Finset (Fin n)) (hab : Disjoint (R 2) (R 3))
    (x : ∀ j, V j) :
    (Copy13.F.bindSets R).eval M.joint x =
      av M (R 2) ∅ (av M (R 3) ∅ (P M (R 1) (R 0 ∪ (R 2 ∪ R 3)))) x := by
  simp only [Copy13.F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob]
  change total (R 2 ∪ R 3) (P M (R 2) ∅ * (P M (R 3) ∅ * P M (R 1) (R 0 ∪ (R 2 ∪ R 3)))) x = _
  rw [total_union hab, total_mul (Pfree M (de hab.symm))]
  rfl

variable (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

theorem step_two_eq {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (hw : W_2.HoldsSets G R) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x =
      (Copy13.F.bindSets (regroup ![[0], [1], [3], []] R)).eval M.joint x := by
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  rw [regroup_two]
  rw [eval_value h, value_adjust M dc hG (h.disjoint 0 2 (by decide))
    (h.disjoint 0 3 (by decide)) (h.disjoint 2 3 (by decide)) (h.disjoint 1 2 (by decide)) hw,
    eval_product M _ (disjoint_empty_right _)]
  change av M (R 3) ∅ (P M (R 1) (R 0 ∪ R 3)) x =
    av M (R 3) ∅ (av M ∅ ∅ (P M (R 1) (R 0 ∪ (R 3 ∪ ∅)))) x
  rw [union_empty, av_empty]

theorem step_four_eq {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (hw : W_4.HoldsSets G R) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x =
      (Copy13.F.bindSets (regroup ![[0], [1], [], []] R)).eval M.joint x := by
  simp only [W_4, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  rw [regroup_four]
  rw [eval_value h, value_irrelevant M dc hG (h.disjoint 0 2 (by decide))
    (h.disjoint 0 3 (by decide)) (h.disjoint 2 3 (by decide)) (h.disjoint 1 2 (by decide))
    (h.disjoint 1 3 (by decide)) (h.disjoint 1 0 (by decide)) hw.symm,
    eval_product M _ (disjoint_empty_right _)]
  change P M (R 1) (R 0) x =
    av M ∅ ∅ (av M ∅ ∅ (P M (R 1) (R 0 ∪ (∅ ∪ ∅)))) x
  rw [empty_union, union_empty, av_empty, av_empty]

theorem step_three_eq {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (hw : W_3.HoldsSets G R) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x =
      (Copy08.F.bindSets (regroup ![[0], [1], [3], [2]] R)).eval M.joint x := by
  simp only [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  have d := h.disjoint
  rw [regroup_three]
  rw [eval_value h, value, inner,
    weighted_given M dc hG (d 0 2 (by decide)) (d 0 3 (by decide)) (d 2 3 (by decide)) hw]
  simp only [Copy08.F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob]
  change av M (R 2) ∅ (av M (R 3) (R 0 ∪ R 2) (P M (R 1) (R 0 ∪ R 3))) x =
    total (R 3 ∪ R 2) (P M (R 3) (R 0 ∪ R 2) * (P M (R 2) ∅ * P M (R 1) (R 0 ∪ R 3))) x
  rw [union_comm (R 3) (R 2), total_union (d 2 3 (by decide)),
    mul_left_comm (P M (R 3) _) (P M (R 2) _),
    total_mul (Pfree M (de (d 3 2 (by decide))))]
  rfl

end

noncomputable section
set_option maxHeartbeats 150000
open Copy32
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {A B C X Y T E : Finset ι}
variable (M : Model G V)

def fifth (T Y A B C : Finset ι) : Fn V :=
  av M (A ∪ C) ∅ (weighted M B (act M C T (A ∪ B)) (act M T Y B))

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem fifth_outer (hct : Disjoint C T) (hcy : Disjoint C Y)
    (hca : Disjoint C A) (hcb : Disjoint C B)
    (hta : Disjoint T A) (htb : Disjoint T B)
    (hxt : Disjoint X T) (hxy : Disjoint X Y) (hxa : Disjoint X A)
    (hxb : Disjoint X B) (hxc : Disjoint X C)
    (hs : DSep (bar G C) T X (A ∪ (B ∪ C))) :
    fifth M T Y (A ∪ X) B C = fifth M T Y A B C := by
  have e := act_obs M dc hG hct hxc.symm (dj hca hcb) hxt.symm
    (dj hta htb) (dj hxa hxb)
    (by simpa only [show C ∪ (A ∪ B) = A ∪ (B ∪ C) by ac_rfl] using hs)
  have hf : Free X (weighted M B (act M C T (A ∪ B)) (act M T Y B)) :=
    ((av_free M (de hxb) ((act_free M hxc (dj hxt (dj hxa hxb))).mul
      (act_free M hxt (dj hxy hxb)))).div
      (av_free M (de hxb) (act_free M hxc (dj hxt (dj hxa hxb)))))
  rw [fifth, show A ∪ X ∪ B = X ∪ (A ∪ B) by ac_rfl, e,
    show A ∪ X ∪ C = (A ∪ C) ∪ X by ac_rfl,
    av_split0 M (dj hxa hxc).symm, av_const M (dj hxa hxc) hf]
  rfl

theorem fifth_inner (hct : Disjoint C T) (hcy : Disjoint C Y)
    (hca : Disjoint C A) (hcb : Disjoint C B)
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hxt : Disjoint X T) (hxy : Disjoint X Y) (hxa : Disjoint X A)
    (hxb : Disjoint X B) (hxc : Disjoint X C)
    (ci : (DSep (bar G C) T X (A ∪ (B ∪ C)) ∧ P M X B = act M T X B) ∨
      (P M X B = act M C X (A ∪ B) ∧ DSep (bar G T) Y X (T ∪ B))) :
    fifth M T Y A (B ∪ X) C = fifth M T Y A B C := by
  have fx : Free X (act M C T (A ∪ B)) := act_free M hxc (dj hxt (dj hxa hxb))
  have gx : Free X (act M T Y B) := act_free M hxt (dj hxy hxb)
  have en : av M X B (act M C T (X ∪ (A ∪ B)) * act M T Y (X ∪ B)) =
      act M C T (A ∪ B) * act M T Y B := by
    rcases ci with ⟨hs,hw⟩ | ⟨hw,hs⟩
    · have e := act_obs M dc hG hct hxc.symm (dj hca hcb) hxt.symm
        (dj hta htb) (dj hxa hxb)
        (by simpa only [show C ∪ (A ∪ B) = A ∪ (B ∪ C) by ac_rfl] using hs)
      rw [e, av_mul M fx, av_act M hxt (dj hxy hxb) hw]
    · rw [act_obs M dc hG hty hxt.symm htb hxy.symm hyb hxb hs,
        mul_comm _ (act M T Y B), av_mul M gx,
        av_act M hxc (dj hxt (dj hxa hxb)) hw, mul_comm]
  have ed : av M X B (act M C T (X ∪ (A ∪ B))) = act M C T (A ∪ B) := by
    rcases ci with ⟨hs,_⟩ | ⟨hw,_⟩
    · rw [act_obs M dc hG hct hxc.symm (dj hca hcb) hxt.symm
        (dj hta htb) (dj hxa hxb)
        (by simpa only [show C ∪ (A ∪ B) = A ∪ (B ∪ C) by ac_rfl] using hs), av_const M hxb fx]
    · exact av_act M hxc (dj hxt (dj hxa hxb)) hw
  rw [fifth, weighted, av_split0 M hxb.symm, av_split0 M hxb.symm,
    show A ∪ (B ∪ X) = X ∪ (A ∪ B) by ac_rfl,
    union_comm B X, en, ed]
  rfl

theorem action_weight (hxt : Disjoint X T) (hxb : Disjoint X B) (htb : Disjoint T B)
    (ci : ((¬ ∃ i ∈ T, i ∈ ancestors G B) ∧ DSep (bar G T) X T B) ∨
      (DSep G X T B ∧ DSep (under G T) X T B)) :
    P M X B = act M T X B := by
  rcases ci with ⟨hn,hs⟩ | ⟨ho,hs⟩
  · have e := act_drop M dc hG (T := ∅) (X := T) (Y := X) (S := B)
      (disjoint_empty_left _) (disjoint_empty_left _) (disjoint_empty_left _)
      hxt hxb htb (noAncBar hn ∅) (by simpa only [union_empty, empty_union] using hs)
    simpa only [union_empty, act_empty] using e.symm
  · exact (obs M dc hG ho hxt hxb htb).symm.trans (exchange M dc hG hs hxt hxb htb)

theorem fifth_part_weight (he : E ⊆ C) (hxc : Disjoint X C)
    (hxb : Disjoint X B) (hca : Disjoint C A) (hcb : Disjoint C B)
    (hxa : Disjoint X A) (hab : Disjoint A B)
    (hs : DSep G X (C \ E) B ∧ DSep (under G (C \ E)) X (C \ E) B ∧
      (¬ ∃ i ∈ E, i ∈ ancestors (bar G (C \ E)) B) ∧
      DSep (bar G (C \ E ∪ E)) X E (B ∪ (C \ E)) ∧
      DSep (bar G (C \ E ∪ E)) X A (B ∪ (C \ E ∪ E))) :
    P M X B = act M C X (A ∪ B) := by
  have hxr : Disjoint X (C \ E) := disjoint_of_subset_right sdiff_subset hxc
  have hxe := disjoint_of_subset_right he hxc
  have hrb : Disjoint (C \ E) B := disjoint_of_subset_left sdiff_subset hcb
  have heb := disjoint_of_subset_left he hcb
  have e1 := (obs M dc hG hs.1 hxr hxb hrb).symm.trans
    (exchange M dc hG hs.2.1 hxr hxb hrb)
  have e2 := act_drop M dc hG (T := C \ E) (X := E) (Y := X) (S := B)
    hxr.symm sdiff_disjoint hrb hxe hxb heb hs.2.2.1
    (by simpa only [union_comm B (C \ E), union_comm E (C \ E)] using hs.2.2.2.1)
  rw [union_sdiff_of_subset he] at e2
  have e3 := act_obs M dc hG (T := C) (Y := X) (X := A) (S := B)
    hxc.symm hca hcb hxa hxb hab
    (by simpa only [sdiff_union_of_subset he, union_comm B C] using hs.2.2.2.2)
  exact e1.trans (e2.symm.trans e3.symm)

end

noncomputable section
set_option maxHeartbeats 200000
open Copy32
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

omit dc hG in
theorem ancestors_empty_set : ancestors G ∅ = ∅ := by
  unfold ancestors
  exact Function.iterate_fixed (by simp [addParents]) _

theorem fifth_base {R : Fin 5 → Finset (Fin n)} (h : Binding R t y)
    (hc : C_5.HoldsSets G R) :
    fifth M (R 0) (R 1) (R 2) (R 3) (R 4) = act M (R 0) (R 1) ∅ := by
  simp only [C_5, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, under_empty] at hc
  have d := h.disjoint
  have e := act_obs M dc hG (T := R 0) (Y := R 1) (X := R 3) (S := ∅)
    (d 0 1 (by decide)) (d 0 3 (by decide)) (disjoint_empty_right _)
    (d 1 3 (by decide)) (disjoint_empty_right _) (disjoint_empty_right _)
    (by simpa only [union_empty] using hc)
  simp only [union_empty] at e
  rw [fifth, e, weighted_out M (act_pos M _ _ _)
    (act_free M (d 3 0 (by decide)) (de (d 3 1 (by decide)))),
    av_const M (disjoint_empty_right _) (act_free M
      (jd (d 2 0 (by decide)) (d 4 0 (by decide)))
      (de (jd (d 2 1 (by decide)) (d 4 1 (by decide)))))]

theorem fifth_final {R : Fin 6 → Finset (Fin n)} (h : Binding R t y)
    (hw : W_5_1.HoldsSets G R) :
    fifth M (R 0) (R 1) (R 2) (R 3 ∪ R 5) (R 4) = act M (R 0) (R 1) ∅ := by
  simp only [W_5_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, under_empty, bar_empty] at hw
  have d := h.disjoint
  have hf := treatment_free M dc hG (A := R 4) (T := R 0)
    (J := R 2 ∪ R 5) (K := R 3) (d 4 0 (by decide))
    (dj (d 4 2 (by decide)) (d 4 5 (by decide))) (d 4 3 (by decide))
    (dj (d 0 2 (by decide)) (d 0 5 (by decide))) (d 0 3 (by decide))
    (jd (d 2 3 (by decide)) (d 5 3 (by decide)))
    (by simpa only [show R 4 ∪ (R 2 ∪ R 5) = R 2 ∪ (R 5 ∪ R 4) by ac_rfl] using hw.1)
  rw [show R 2 ∪ R 5 ∪ R 3 = R 2 ∪ (R 3 ∪ R 5) by ac_rfl] at hf
  have ey := act_obs M dc hG (d 0 1 (by decide)) (d 0 5 (by decide))
    (d 0 3 (by decide)) (d 1 5 (by decide)) (d 1 3 (by decide))
    (d 5 3 (by decide)) hw.2.1
  rw [union_comm (R 5) (R 3)] at ey
  have hg := act_free M (d 5 0 (by decide))
    (dj (d 5 1 (by decide)) (d 5 3 (by decide)))
  have wb := action_weight M dc hG (X := R 3) (T := R 0) (B := ∅)
    (d 3 0 (by decide)) (disjoint_empty_right _) (disjoint_empty_right _)
    (Or.inl ⟨by simp [ancestors_empty_set], hw.2.2.2⟩)
  have avg := av_act M (A := R 3) (T := R 0) (Y := R 1) (S := ∅)
    (d 3 0 (by decide)) (de (d 3 1 (by decide))) wb
  simp only [union_empty] at avg
  rw [fifth, ey, weighted_split M dc hG (d 3 5 (by decide)) hw.2.2.1
    (act_pos M _ _ _) hf hg, avg,
    av_const M (disjoint_empty_right _) (act_free M
      (jd (d 2 0 (by decide)) (d 4 0 (by decide)))
      (de (jd (d 2 1 (by decide)) (d 4 1 (by decide)))))]

theorem fifth_inner_step {R : Fin 6 → Finset (Fin n)} (h : Binding R t y)
    (hd : D_5 1 n G R) :
    fifth M (R 0) (R 1) (R 2) (R 3 ∪ R 5) (R 4) =
      fifth M (R 0) (R 1) (R 2) (R 3) (R 4) := by
  have d := h.disjoint
  apply fifth_inner M dc hG (d 4 0 (by decide)) (d 4 1 (by decide))
    (d 4 2 (by decide)) (d 4 3 (by decide)) (d 0 1 (by decide))
    (d 0 2 (by decide)) (d 0 3 (by decide)) (d 1 3 (by decide))
    (d 2 3 (by decide)) (d 5 0 (by decide)) (d 5 1 (by decide))
    (d 5 2 (by decide)) (d 5 3 (by decide)) (d 5 4 (by decide))
  simp only [D_5, Matrix.cons_val_one, Matrix.cons_val_zero,
    GraphCond.or, GraphCond.somePart, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion,
    List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty] at hd
  rcases hd with ⟨ht,hi⟩ | ⟨E,he,hs⟩
  · exact Or.inl ⟨ht, action_weight M dc hG (d 5 0 (by decide)) (d 5 3 (by decide))
      (d 0 3 (by decide)) hi⟩
  · change E ⊆ R 4 at he
    refine Or.inr ⟨?_, hs.2.2.2.2.2⟩
    exact fifth_part_weight M dc hG he (d 5 4 (by decide)) (d 5 3 (by decide))
      (d 4 2 (by decide)) (d 4 3 (by decide)) (d 5 2 (by decide))
      (d 2 3 (by decide)) ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1⟩

theorem fifth_step {R : Fin 5 → Finset (Fin n)} (h : Binding R t y)
    (i : Fin 3) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : D_5 i n G (isolateRole R i v)) :
    fifth M (R 0) (R 1) (R 2) (R 3) (R 4) =
      fifth M (R 0) (R 1) (remove R i v 2) (remove R i v 3) (remove R i v 4) := by
  have d := (iso_bind h hv).disjoint
  have eq := (sdiff_union_of_subset (singleton_subset_iff.mpr hv)).symm
  rcases three i with rfl | rfl | rfl
  · change R 2 = R 2 \ {v} ∪ {v} at eq
    rw [eq]
    simp only [D_5, Matrix.cons_val_zero, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty] at hd
    exact fifth_outer M dc hG (d 4 0 (by decide)) (d 4 1 (by decide))
      (d 4 2 (by decide)) (d 4 3 (by decide)) (d 0 2 (by decide)) (d 0 3 (by decide))
      (d 5 0 (by decide)) (d 5 1 (by decide)) (d 5 2 (by decide)) (d 5 3 (by decide))
      (d 5 4 (by decide)) hd
  · change R 3 = R 3 \ {v} ∪ {v} at eq
    have e := fifth_inner_step M dc hG (iso_bind h hv) hd
    change fifth M (R 0) (R 1) (R 2) (R 3 \ {v} ∪ {v}) (R 4) =
      fifth M (R 0) (R 1) (R 2) (R 3 \ {v}) (R 4) at e
    rw [← eq] at e
    exact e
  · exact False.elim hd

theorem fifth_valid {R : Fin 5 → Finset (Fin n)} (h : Binding R t y)
    (hc : H_5 n G R) :
    fifth M (R 0) (R 1) (R 2) (R 3) (R 4) = act M (R 0) (R 1) ∅ := by
  unfold H_5 at hc
  induction hc with
  | base R hc =>
    rcases hc with hc | ⟨S,hs,hw,hp⟩
    · exact fifth_base M dc hG h hc
    have e := fifth_final M dc hG (split_bind (i := 1) h hs) hw
    change fifth M (R 0) (R 1) (R 2) (R 3 \ S ∪ S) (R 4) = act M (R 0) (R 1) ∅ at e
    change S ⊆ R 3 at hs
    rwa [sdiff_union_of_subset hs] at e
  | step R i v hv hd _ ih =>
    rw [fifth_step M dc hG h i v hv hd]
    have e := ih (rem_bind h hv)
    rcases three i with rfl | rfl | rfl <;> exact e

theorem step_five_eq {R : Fin 5 → Finset (Fin n)} (h : Binding R t y)
    (hw : W_5.HoldsSets G R) :
    value M (R 0) (R 1) (R 2 ∪ R 4) (R 3) =
      fifth M (R 0) (R 1) (R 2) (R 3) (R 4) := by
  simp only [W_5, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  have d := h.disjoint
  have et := exchange M dc hG hw.2 (d 0 4 (by decide))
    (dj (d 0 2 (by decide)) (d 0 3 (by decide)))
    (dj (d 4 2 (by decide)) (d 4 3 (by decide)))
  have ey := exchange M dc hG hw.1 (d 1 0 (by decide)) (d 1 3 (by decide)) (d 0 3 (by decide))
  rw [value, inner, show R 2 ∪ R 4 ∪ R 3 = R 4 ∪ (R 2 ∪ R 3) by ac_rfl, et, ey]
  rfl

end

noncomputable section
set_option maxHeartbeats 200000
open Copy32
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem four (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide

theorem regroup_id5 (R : Fin 5 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3], [4]] R = R := by
  funext i
  rcases five i with rfl | rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]

theorem binding_restrict {k l : ℕ} {R : Fin (k+2) → Finset (Fin n)}
    (h : Binding R t y) (Q : Fin (l+2) → Finset (Fin n))
    (f : Fin (l+2) → Fin (k+2)) (hf : Function.Injective f)
    (ht : Q 0 = R 0) (hy : Q 1 = R 1) (hs : ∀ i, Q i ⊆ R (f i)) : Binding Q t y :=
  ⟨ht.trans h.treatment,hy.trans h.outcome, fun i j hij =>
    disjoint_of_subset_left (hs i) (disjoint_of_subset_right (hs j) (h.disjoint _ _ (hf.ne hij)))⟩

theorem bind_two {R : Fin 4 → Finset (Fin n)} (h : Binding R t y) :
    Binding (regroup ![[0], [1], [3], []] R) t y := by
  let f : Fin 4 → Fin 4 := ![0,1,3,2]
  have hf : Function.Injective f := by decide
  apply binding_restrict h _ f hf
  · simp [regroup, roleUnion]
  · simp [regroup, roleUnion]
  · intro i
    rcases four i with rfl | rfl | rfl | rfl <;> simp [regroup,roleUnion,f]

theorem bind_three {R : Fin 4 → Finset (Fin n)} (h : Binding R t y) :
    Binding (regroup ![[0], [1], [3], [2]] R) t y := by
  let f : Fin 4 → Fin 4 := ![0,1,3,2]
  have hf : Function.Injective f := by decide
  apply binding_restrict h _ f hf
  · simp [regroup, roleUnion]
  · simp [regroup, roleUnion]
  · intro i
    rcases four i with rfl | rfl | rfl | rfl <;> simp [regroup,roleUnion,f]

theorem bind_four {R : Fin 4 → Finset (Fin n)} (h : Binding R t y) :
    Binding (regroup ![[0], [1], [], []] R) t y := by
  apply binding_restrict h _ id Function.injective_id
  · simp [regroup, roleUnion]
  · simp [regroup, roleUnion]
  · intro i
    rcases four i with rfl | rfl | rfl | rfl <;> simp [regroup,roleUnion]

variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

theorem removal_value {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) :
    value M (R 0) (R 1) (R 2) (R 3) =
      value M (R 0) (R 1) (remove R i v 2) (remove R i v 3) := by
  have d := (iso_bind h hv).disjoint
  have eq := (sdiff_union_of_subset (singleton_subset_iff.mpr hv)).symm
  rcases two i with rfl | rfl
  · change R 2 = R 2 \ {v} ∪ {v} at eq
    rw [eq]
    simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty] at hd
    exact remove_outer M dc hG (d 0 2 (by decide)) (d 0 3 (by decide)) (d 2 3 (by decide))
      (d 4 0 (by decide)) (d 4 1 (by decide)) (d 4 2 (by decide)) (d 4 3 (by decide)) hd
  · change R 3 = R 3 \ {v} ∪ {v} at eq
    simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty] at hd
    have e := inner_dropB M dc hG (d 0 2 (by decide)) (d 0 3 (by decide))
      (d 1 0 (by decide)) (d 1 2 (by decide)) (d 1 3 (by decide)) (d 2 3 (by decide))
      (d 4 0 (by decide)) (d 4 1 (by decide)) (d 4 2 (by decide)) (d 4 3 (by decide)) hd
    change inner M (R 0) (R 1) (R 2) (R 3 \ {v} ∪ {v}) =
      inner M (R 0) (R 1) (R 2) (R 3 \ {v}) at e
    rw [eq, value, e]
    rfl


end

open Copy32

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y h hc card M x
  unfold H at hc
  induction hc with
  | base R hc =>
    rcases hc with hc | ⟨hw,hp⟩ | ⟨hw,hp⟩ | ⟨hw,hp⟩ | ⟨hw,hp⟩ | ⟨S,hs,hw,hp⟩
    · rw [eval_value h, criterion_valid M (dc n card) hG h hc, h.treatment, h.outcome,
        Model.effect_eq_cond M hG]
      rfl
    · rw [regroup_id4] at hp
      rw [eval_value h, step_one_eq M (dc n card) hG h hw]
      have e := Copy32.sufficient dc n G hG R t y h hp card M x
      rwa [Copy32.eval_shape h M] at e
    · rw [step_two_eq M (dc n card) hG h hw]
      exact Copy13.sufficient dc n G hG _ t y (bind_two h) hp card M x
    · rw [step_three_eq M (dc n card) hG h hw]
      exact Copy08.sufficient dc n G hG _ t y (bind_three h) hp card M x
    · rw [step_four_eq M (dc n card) hG h hw]
      exact Copy13.sufficient dc n G hG _ t y (bind_four h) hp card M x
    · have hb := split_bind (i := 0) h hs
      have e := step_five_eq M (dc n card) hG hb hw
      change S ⊆ R 2 at hs
      change value M (R 0) (R 1) (R 2 \ S ∪ S) (R 3) = _ at e
      rw [sdiff_union_of_subset hs] at e
      rw [regroup_id5] at hp
      have ev := fifth_valid M (dc n card) hG hb hp
      rw [eval_value h, e, ev, hb.treatment, hb.outcome, Model.effect_eq_cond M hG]
      rfl
  | step R i v hv hd _ ih =>
    rw [eval_value h, removal_value M (dc n card) hG h i v hv hd]
    have e := ih (rem_bind h hv)
    rw [eval_value (rem_bind h hv) M] at e
    rcases two i with rfl | rfl <;> exact e

end IdTheory.Discovered.Shape33

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape33.F IdTheory.Discovered.Shape33.H :=
  IdTheory.Discovered.Shape33.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape33.F IdTheory.Discovered.Shape33.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape33.sufficient

#print axioms IdTheory.Discovered.Shape33.sufficient
