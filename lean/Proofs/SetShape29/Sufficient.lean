import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetJoint
import IdTheory.SetPart

namespace IdTheory.Discovered.Shape29

open IdTheory Finset

/-- The shape: (sum_{a} P(a | t) ((sum_{b} P(b) P(t | a, b) P(y | b, t))) / ((sum_{b, y} P(b) P(t | a, b) P(y | b, t)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 {0}) (.div (.sum {3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 3})))) (.sum {1, 3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 3})))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({Y} ⊥ {B} | {T} in G) ∨ ({A} ⊥ {B} | {} in G) ∨ ({T} ⊥ {A} | {B} in G))) ∨ (({T} ⊥ {B} | {A} in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ¬(T ∈ An(B) in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [1] [3] [0]) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [0] [2] [3])))) (.and (.dsep ⟨[], []⟩ [0] [3] [2]) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.not (.anc ⟨[], []⟩ 0 3)))))

/-- When a variable `C` may be removed, from A: (({T} ⊥ {C} | {A, B} in G) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({B} ⊥ {C} | {A, T} in G))); from B: ((({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({Y} ⊥ {C} | {B, T} in G)) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {B, T} in G)) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {B, T} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [3] [4] [2, 0]))), (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [3, 0])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [3, 0])) (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [3, 0])))))]

/-- A step to Σ_{a} P(a | t) [[Σ_{b} P(b) P(t | a, b) P(y | a, b, t)] / [Σ_{b, y'} P(b) P(t | a, b) P(y' | a, b, t)]]: ({Y} ⊥ {A} | {B, T} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [2] [3, 0])

/-- Its criterion: false. -/
def C_1 : Crit 4 := .ff

/-- Its removals: (({T, Y} ⊥ {C} | {A, B} in G) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({B} ⊥ {C} | {A, T} in G))); (({T, Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 1] [4] [2, 3]) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [3] [4] [2, 0]))), (.or (.dsep ⟨[], []⟩ [0, 1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the ratio with P(t, y | c, b, do(a)) in the place of P(t, y | a, c, b): ({A} ⊥ {T, Y} | {B, C} in G[under A]). -/
def W_1_1 : Crit 5 := (.dsep ⟨[], [2]⟩ [2] [0, 1] [3, 4])

/-- Its criterion: false. -/
def C_1_1 : Crit 5 := .ff

/-- Its removals: false; (({D} ⊥ {C} | {B} in G[bar A]) ∧ ({D} ⊥ {C} | {A, B, T} in G[bar A]) ∧ ({D} ⊥ {A} | {B, T} in G[under A])); (({T, Y} ⊥ {D} | {A, B, C} in G[bar A]) ∨ (for some part E of A: ((({D} ⊥ {E} | {C} in G) ∧ ¬(A ∈ An(C) in G) ∧ ({D} ⊥ {A} | {C} in G[bar A])) ∧ ({D} ⊥ {B} | {A, C, E} in G[bar A,E])))). -/
def D_1_1 : Fin 3 → GraphCond 6 := ![(Crit.sets (.ff : Crit 6)),
  (Crit.sets ((.and (.dsep ⟨[2], []⟩ [5] [4] [3]) (.and (.dsep ⟨[2], []⟩ [5] [4] [2, 3, 0]) (.dsep ⟨[], [2]⟩ [5] [2] [3, 0]))) : Crit 6)),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2], []⟩ [0, 1] [5] [2, 3, 4]) : Crit 6))
    (GraphCond.somePart 0 (.and (.and (.dsep ⟨[], []⟩ [5] [6] [4]) (.and (.not (.anc ⟨[], []⟩ 2 4)) (.dsep ⟨[2], []⟩ [5] [2] [4]))) (.dsep ⟨[2, 6], []⟩ [5] [3] [2, 4, 6]))))]

/-- A step to P(y | c, b, do(a, t)) averaged over P(a, c | t) P(b): (({T} ⊥ {Y} | {A, B, C, D} in G[bar A; under T]) ∧ ({T} ⊥ {C} | {A, B, D} in G[bar A]) ∧ ({Y} ⊥ {D} | {A, B, C, T} in G[bar A,T]) ∧ ({C} ⊥ {D} | {} in G)). -/
def W_1_1_1 : Crit 6 := (.and (.dsep ⟨[2], [0]⟩ [0] [1] [2, 3, 4, 5]) (.and (.dsep ⟨[2], []⟩ [0] [4] [2, 3, 5]) (.and (.dsep ⟨[2, 0], []⟩ [1] [5] [2, 3, 4, 0]) (.dsep ⟨[], []⟩ [4] [5] []))))

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G) ∧ ¬(C ∈ An(C) in G)). -/
def C_1_1_1 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.not (.anc ⟨[], []⟩ 3 3)) (.not (.anc ⟨[], []⟩ 4 4))))

/-- Its removals: (((¬(D ∈ An(B) in G) ∧ ¬(D ∈ An(C) in G)) ∧ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T,D])) ∨ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T])); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (({D} ⊥ {A, T} | {B} in G[under A,T]) ∧ ({D} ⊥ {C} | {A, B, T} in G[bar A,T]))); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (for some part E of A: ((({D} ⊥ {E} | {C} in G) ∧ ¬(A ∈ An(C) in G) ∧ ({D} ⊥ {A} | {C} in G[bar A])) ∧ ((¬(T ∈ An(C) in G) ∧ ¬(T ∈ An(D) in G)) ∨ ({D} ⊥ {T} | {A, C, E} in G[bar A,E])) ∧ ({D} ⊥ {B} | {A, C, E, T} in G[bar A,E,T])))). -/
def D_1_1_1 : Fin 3 → GraphCond 6 := ![(GraphCond.or (Crit.sets ((.and (.and (.not (.anc ⟨[], []⟩ 5 3)) (.not (.anc ⟨[], []⟩ 5 4))) (.dsep ⟨[2, 0, 5], []⟩ [1] [5] [0, 2, 3, 4])) : Crit 6))
    (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (Crit.sets ((.and (.dsep ⟨[], [2, 0]⟩ [5] [2, 0] [3]) (.dsep ⟨[2, 0], []⟩ [5] [4] [2, 3, 0])) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (GraphCond.somePart 0 (.and (.and (.dsep ⟨[], []⟩ [5] [6] [4]) (.and (.not (.anc ⟨[], []⟩ 2 4)) (.dsep ⟨[2], []⟩ [5] [2] [4]))) (.and (.or (.and (.not (.anc ⟨[], []⟩ 0 4)) (.not (.anc ⟨[], []⟩ 0 5))) (.dsep ⟨[2, 6], []⟩ [5] [0] [2, 4, 6])) (.dsep ⟨[2, 6, 0], []⟩ [5] [3] [2, 4, 6, 0])))))]

/-- A step to P(y | t), the effect: ((¬(C ∈ An(C) in G) ∨ ({Y} ⊥ {C} | {A, B, T} in G[bar A])) ∧ ({A} ⊥ {Y} | {B, T} in G[under A]) ∧ ({T} ⊥ {Y} | {} in G[under T])). -/
def W_1_1_2 : Crit 5 := (.and (.or (.not (.anc ⟨[], []⟩ 4 4)) (.dsep ⟨[2], []⟩ [1] [4] [2, 3, 0])) (.and (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]) (.dsep ⟨[], [0]⟩ [0] [1] [])))

/-- Its criterion: true. -/
def C_1_1_2 : Crit 5 := .tt

/-- Its removals: false; false; false. -/
def D_1_1_2 : Fin 3 → Crit 6 := ![.ff, .ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H_1_1 : GraphCond 5 := GraphCond.PrunedBy
  (GraphCond.or C_1_1.sets
    (GraphCond.or (GraphCond.via 2 W_1_1_1 ![[0], [1], [2], [3], [4]] (GraphCond.PrunedBy C_1_1_1.sets D_1_1_1))
    (GraphCond.viaWhole W_1_1_2 ![[0], [1], [2], [3], [4]] (C_1_1_2.pruned D_1_1_2)))) D_1_1

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): (({A} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {A, T} in G)). -/
def W_1_2 : Crit 4 := (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [1] [3] [2, 0]))

/-- Its criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({Y} ⊥ {T} | {A} in G[under T])) ∨ (({Y} ⊥ {A} | {T, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T])) ∨ (({A} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {A, B} in G[under T]))). -/
def C_1_2 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [1] [0] [2]))) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [3]))) (.and (.dsep ⟨[], []⟩ [2] [3] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3])))))))

/-- Its removals: (({T, B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_1_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_1_2_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: (¬(T ∈ An(Y) in G) ∧ ¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_1_2_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_1_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the effect: P(y | a, b, do(t)) averaged: ({T} ⊥ {Y} | {A, B} in G[under T]). -/
def W_1_2_2 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_1_2_2 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: ((({C} ⊥ {B} | {A} in G[bar T]) ∧ (¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])); ((({C} ⊥ {A} | {B} in G[bar T]) ∧ (¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])). -/
def D_1_2_2 : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[0], []⟩ [4] [3] [2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3])), (.or (.and (.dsep ⟨[0], []⟩ [4] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_1_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_1_2.sets
    (GraphCond.or (GraphCond.viaWhole W_1_2_1 ![[0], [1], [2], [3]] (C_1_2_1.pruned D_1_2_1))
    (GraphCond.viaWhole W_1_2_2 ![[0], [1], [2], [3]] (C_1_2_2.pruned D_1_2_2)))) D_1_2

/-- After removals, the criterion or one of the steps holds. -/
def H_1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_1.sets
    (GraphCond.or (GraphCond.via 0 W_1_1 ![[0], [1], [2], [4], [3]] H_1_1)
    (GraphCond.viaWhole W_1_2 ![[0], [1], [], []] H_1_2))) D_1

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

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): (({A} ⊥ {B} | {} in G) ∨ ({T} ⊥ {A} | {B} in G)). -/
def W_3 : Crit 4 := (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [0] [2] [3]))

/-- Its criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({Y} ⊥ {T} | {A} in G[under T])) ∨ (({Y} ⊥ {A} | {T, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T])) ∨ (({A} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {A, B} in G[under T]))). -/
def C_3 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [1] [0] [2]))) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [3]))) (.and (.dsep ⟨[], []⟩ [2] [3] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3])))))))

/-- Its removals: (({T, B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_3 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_3_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: (¬(T ∈ An(Y) in G) ∧ ¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_3_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_3_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the effect: P(y | a, b, do(t)) averaged: ({T} ⊥ {Y} | {A, B} in G[under T]). -/
def W_3_2 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_3_2 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: ((({C} ⊥ {B} | {A} in G[bar T]) ∧ (¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])); ((({C} ⊥ {A} | {B} in G[bar T]) ∧ (¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])). -/
def D_3_2 : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[0], []⟩ [4] [3] [2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3])), (.or (.and (.dsep ⟨[0], []⟩ [4] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_3 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_3.sets
    (GraphCond.or (GraphCond.viaWhole W_3_1 ![[0], [1], [2], [3]] (C_3_1.pruned D_3_1))
    (GraphCond.viaWhole W_3_2 ![[0], [1], [2], [3]] (C_3_2.pruned D_3_2)))) D_3

/-- A step to R(y | a, t) = sum_b P(b) P(t | a, b, do(c)) P(y | b, do(t)), divided by its sum over y: (({Y} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {C} | {A, B} in G[under C])). -/
def W_4 : Crit 5 := (.and (.dsep ⟨[], [0]⟩ [1] [0] [3]) (.dsep ⟨[], [4]⟩ [0] [4] [2, 3]))

/-- Its criterion: ({Y} ⊥ {B} | {T} in G[bar T]). -/
def C_4 : Crit 5 := (.dsep ⟨[0], []⟩ [1] [3] [0])

/-- Its removals: ({T} ⊥ {D} | {A, B, C} in G[bar C]); ((({T} ⊥ {D} | {A, B, C} in G[bar C]) ∧ ((¬(T ∈ An(B) in G) ∧ ({D} ⊥ {T} | {B} in G[bar T])) ∨ (({D} ⊥ {T} | {B} in G) ∧ ({D} ⊥ {T} | {B} in G[under T])))) ∨ (for some part E of C: (({D} ⊥ {C} | {B} in G) ∧ ({D} ⊥ {C} | {B} in G[under C]) ∧ ¬(E ∈ An(B) in G[bar C]) ∧ ({D} ⊥ {E} | {B, C} in G[bar C,E]) ∧ ({D} ⊥ {A} | {B, C, E} in G[bar C,E]) ∧ ({Y} ⊥ {D} | {T, B} in G[bar T])))); false. -/
def D_4 : Fin 3 → GraphCond 6 := ![(Crit.sets ((.dsep ⟨[4], []⟩ [0] [5] [2, 3, 4]) : Crit 6)),
  (GraphCond.or (Crit.sets ((.and (.dsep ⟨[4], []⟩ [0] [5] [2, 3, 4]) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[0], []⟩ [5] [0] [3])) (.and (.dsep ⟨[], []⟩ [5] [0] [3]) (.dsep ⟨[], [0]⟩ [5] [0] [3])))) : Crit 6))
    (GraphCond.somePart 2 (.and (.dsep ⟨[], []⟩ [5] [4] [3]) (.and (.dsep ⟨[], [4]⟩ [5] [4] [3]) (.and (.not (.anc ⟨[4], []⟩ 6 3)) (.and (.dsep ⟨[4, 6], []⟩ [5] [6] [3, 4]) (.and (.dsep ⟨[4, 6], []⟩ [5] [2] [3, 4, 6]) (.dsep ⟨[0], []⟩ [1] [5] [0, 3])))))))),
  (Crit.sets (.ff : Crit 6))]

/-- A step to P(y | do(t)), the effect: (({T} ⊥ {B} | {A, D, C} in G[bar C]) ∧ ({Y} ⊥ {D} | {T, B} in G[bar T]) ∧ ({B} ⊥ {D} | {} in G) ∧ ({B} ⊥ {T} | {} in G[bar T])). -/
def W_4_1 : Crit 6 := (.and (.dsep ⟨[4], []⟩ [0] [3] [2, 5, 4]) (.and (.dsep ⟨[0], []⟩ [1] [5] [0, 3]) (.and (.dsep ⟨[], []⟩ [3] [5] []) (.dsep ⟨[0], []⟩ [3] [0] []))))

/-- Its criterion: true. -/
def C_4_1 : Crit 5 := .tt

/-- Its removals: false; false; false. -/
def D_4_1 : Fin 3 → Crit 6 := ![.ff, .ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H_4 : GraphCond 5 := GraphCond.PrunedBy
  (GraphCond.or C_4.sets
    (GraphCond.via 1 W_4_1 ![[0], [1], [2], [3], [4]] (C_4_1.pruned D_4_1))) D_4

/-- A step to [Σ_{a, b} P(a) P(b) P(t | a, b) P(y | a, t)] / [Σ_{a, b, y'} P(a) P(b) P(t | a, b) P(y' | a, t)]: true. -/
def W_5 : Crit 4 := .tt

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({A} ⊥ {Y} | {T} in G) ∨ ({A} ⊥ {B} | {} in G) ∨ ({T} ⊥ {B} | {A} in G))) ∨ (({T} ⊥ {A} | {B} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T]))). -/
def C_5 : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [2] [1] [0]) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [0] [3] [2])))) (.and (.dsep ⟨[], []⟩ [0] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2]))))

/-- Its removals: ((({T} ⊥ {C} | {B, A} in G) ∧ ({T} ⊥ {C} | {A} in G)) ∨ (({T} ⊥ {C} | {B, A} in G) ∧ ({Y} ⊥ {C} | {A, T} in G)) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {A, T} in G)) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({B} ⊥ {C} | {A, T} in G))); (({T} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_5 : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [0] [4] [3, 2]) (.dsep ⟨[], []⟩ [0] [4] [2])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [3, 2]) (.dsep ⟨[], []⟩ [1] [4] [2, 0])) (.or (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [2, 0])) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [3] [4] [2, 0]))))), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to [Σ_{a, b} P(a) P(b) P(t | a, b) P(y | a, b, t)] / [Σ_{a, b, y'} P(a) P(b) P(t | a, b) P(y' | a, b, t)]: ({Y} ⊥ {B} | {A, T} in G). -/
def W_5_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [3] [2, 0])

/-- Its criterion: false. -/
def C_5_1 : Crit 4 := .ff

/-- Its removals: (({T, Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); (({T, Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_5_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [0, 1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the ratio with P(t, y | c, d, do(a, b)) in the place of P(t, y | a, b, c, d): ({A, B} ⊥ {T, Y} | {C, D} in G[under A,B]). -/
def W_5_1_1 : Crit 6 := (.dsep ⟨[], [2, 3]⟩ [2, 3] [0, 1] [4, 5])

/-- Its criterion: false. -/
def C_5_1_1 : Crit 6 := .ff

/-- Its removals: false; false; (({T, Y} ⊥ {E} | {A, B, C, D} in G[bar A,B]) ∨ (for some part F of B: (({E} ⊥ {A} | {C} in G[under A]) ∧ ¬(F ∈ An(C) in G[bar A]) ∧ ({E} ⊥ {B, F} | {C, A} in G[bar A,F]) ∧ ({E} ⊥ {D} | {C, A, B, F} in G[bar A,B,F])))); (({T, Y} ⊥ {E} | {A, B, C, D} in G[bar A,B]) ∨ (for some part F of A: (({E} ⊥ {B} | {D} in G[under B]) ∧ ¬(F ∈ An(D) in G[bar B]) ∧ ({E} ⊥ {A, F} | {D, B} in G[bar B,F]) ∧ ({E} ⊥ {C} | {D, B, A, F} in G[bar B,A,F])))). -/
def D_5_1_1 : Fin 4 → GraphCond 7 := ![(Crit.sets (.ff : Crit 7)),
  (Crit.sets (.ff : Crit 7)),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 3], []⟩ [0, 1] [6] [2, 3, 4, 5]) : Crit 7))
    (GraphCond.somePart 1 (.and (.dsep ⟨[], [2]⟩ [6] [2] [4]) (.and (.not (.anc ⟨[2], []⟩ 7 4)) (.and (.dsep ⟨[2, 7], []⟩ [6] [3, 7] [4, 2]) (.dsep ⟨[2, 3, 7], []⟩ [6] [5] [4, 2, 3, 7])))))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 3], []⟩ [0, 1] [6] [2, 3, 4, 5]) : Crit 7))
    (GraphCond.somePart 0 (.and (.dsep ⟨[], [3]⟩ [6] [3] [5]) (.and (.not (.anc ⟨[3], []⟩ 7 5)) (.and (.dsep ⟨[3, 7], []⟩ [6] [2, 7] [5, 3]) (.dsep ⟨[3, 2, 7], []⟩ [6] [4] [5, 3, 2, 7]))))))]

/-- A step to the same ratio, with the parts of a and b: true. -/
def W_5_1_1_1 : Crit 8 := .tt

/-- Its criterion: false. -/
def C_5_1_1_1 : Crit 8 := .ff

/-- Its removals: false; false; false; false; false; false. -/
def D_5_1_1_1 : Fin 6 → Crit 9 := ![.ff, .ff, .ff, .ff, .ff, .ff]

/-- A step to P(y | c, d, do(a, b, t)) averaged over P(a, c) P(b, d): (({T} ⊥ {Y} | {A, B, C, D, E, F, G, H} in G[bar A,B,E,F; under T]) ∧ ({T} ⊥ {A, B, C, D} | {E, F, G, H} in G[bar A,B,E,F]) ∧ ({Y} ⊥ {E, F, G, H} | {A, B, C, D, T} in G[bar A,B,E,F,T]) ∧ ({A, C} ⊥ {E, G} | {} in G) ∧ ({B, D} ⊥ {F, H} | {} in G)). -/
def W_5_1_1_1_1 : Crit 10 := (.and (.dsep ⟨[2, 3, 6, 7], [0]⟩ [0] [1] [2, 3, 4, 5, 6, 7, 8, 9]) (.and (.dsep ⟨[2, 3, 6, 7], []⟩ [0] [2, 3, 4, 5] [6, 7, 8, 9]) (.and (.dsep ⟨[2, 3, 6, 7, 0], []⟩ [1] [6, 7, 8, 9] [2, 3, 4, 5, 0]) (.and (.dsep ⟨[], []⟩ [2, 4] [6, 8] []) (.dsep ⟨[], []⟩ [3, 5] [7, 9] [])))))

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G) ∧ ¬(C ∈ An(C) in G) ∧ ¬(D ∈ An(D) in G)). -/
def C_5_1_1_1_1 : Crit 6 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.not (.anc ⟨[], []⟩ 3 3)) (.and (.not (.anc ⟨[], []⟩ 4 4)) (.not (.anc ⟨[], []⟩ 5 5)))))

/-- Its removals: (({Y} ⊥ {E} | {T, A, B, C, D} in G[bar A,B,T]) ∨ ((¬(E ∈ An(C) in G) ∧ ¬(E ∈ An(D) in G)) ∧ ({Y} ⊥ {E} | {T, A, B, C, D} in G[bar A,B,T,E]))); (({Y} ⊥ {E} | {T, A, B, C, D} in G[bar A,B,T]) ∨ ((¬(E ∈ An(C) in G) ∧ ¬(E ∈ An(D) in G)) ∧ ({Y} ⊥ {E} | {T, A, B, C, D} in G[bar A,B,T,E]))); (({Y} ⊥ {E} | {T, A, B, C, D} in G[bar A,B,T]) ∨ (for some part F of B: (({E} ⊥ {A} | {C} in G[under A]) ∧ ¬(F ∈ An(C) in G[bar A]) ∧ ({E} ⊥ {B, F} | {C, A} in G[bar A,F]) ∧ ((¬(T ∈ An(C) in G[bar A,B,F]) ∧ ({E} ⊥ {T} | {C, A, B, F} in G[bar A,B,F,T])) ∨ ({E} ⊥ {T} | {C, A, B, F} in G[bar A,B,F])) ∧ ({E} ⊥ {D} | {C, A, B, F, T} in G[bar A,B,F,T])))); (({Y} ⊥ {E} | {T, A, B, C, D} in G[bar A,B,T]) ∨ (for some part F of A: (({E} ⊥ {B} | {D} in G[under B]) ∧ ¬(F ∈ An(D) in G[bar B]) ∧ ({E} ⊥ {A, F} | {D, B} in G[bar B,F]) ∧ ((¬(T ∈ An(D) in G[bar B,A,F]) ∧ ({E} ⊥ {T} | {D, B, A, F} in G[bar B,A,F,T])) ∨ ({E} ⊥ {T} | {D, B, A, F} in G[bar B,A,F])) ∧ ({E} ⊥ {C} | {D, B, A, F, T} in G[bar B,A,F,T])))). -/
def D_5_1_1_1_1 : Fin 4 → GraphCond 7 := ![(GraphCond.or (Crit.sets ((.dsep ⟨[2, 3, 0], []⟩ [1] [6] [0, 2, 3, 4, 5]) : Crit 7))
    (Crit.sets ((.and (.and (.not (.anc ⟨[], []⟩ 6 4)) (.not (.anc ⟨[], []⟩ 6 5))) (.dsep ⟨[2, 3, 0, 6], []⟩ [1] [6] [0, 2, 3, 4, 5])) : Crit 7))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 3, 0], []⟩ [1] [6] [0, 2, 3, 4, 5]) : Crit 7))
    (Crit.sets ((.and (.and (.not (.anc ⟨[], []⟩ 6 4)) (.not (.anc ⟨[], []⟩ 6 5))) (.dsep ⟨[2, 3, 0, 6], []⟩ [1] [6] [0, 2, 3, 4, 5])) : Crit 7))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 3, 0], []⟩ [1] [6] [0, 2, 3, 4, 5]) : Crit 7))
    (GraphCond.somePart 1 (.and (.dsep ⟨[], [2]⟩ [6] [2] [4]) (.and (.not (.anc ⟨[2], []⟩ 7 4)) (.and (.dsep ⟨[2, 7], []⟩ [6] [3, 7] [4, 2]) (.and (.or (.and (.not (.anc ⟨[2, 3, 7], []⟩ 0 4)) (.dsep ⟨[2, 3, 7, 0], []⟩ [6] [0] [4, 2, 3, 7])) (.dsep ⟨[2, 3, 7], []⟩ [6] [0] [4, 2, 3, 7])) (.dsep ⟨[2, 3, 7, 0], []⟩ [6] [5] [4, 2, 3, 7, 0]))))))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 3, 0], []⟩ [1] [6] [0, 2, 3, 4, 5]) : Crit 7))
    (GraphCond.somePart 0 (.and (.dsep ⟨[], [3]⟩ [6] [3] [5]) (.and (.not (.anc ⟨[3], []⟩ 7 5)) (.and (.dsep ⟨[3, 7], []⟩ [6] [2, 7] [5, 3]) (.and (.or (.and (.not (.anc ⟨[3, 2, 7], []⟩ 0 5)) (.dsep ⟨[3, 2, 7, 0], []⟩ [6] [0] [5, 3, 2, 7])) (.dsep ⟨[3, 2, 7], []⟩ [6] [0] [5, 3, 2, 7])) (.dsep ⟨[3, 2, 7, 0], []⟩ [6] [4] [5, 3, 2, 7, 0])))))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_5_1_1_1 : GraphCond 8 := GraphCond.Pruned
  (GraphCond.or C_5_1_1_1.sets
    (GraphCond.viaTwo 2 3 W_5_1_1_1_1 ![[0], [1], [2, 6], [3, 7], [4], [5]] (GraphCond.PrunedBy C_5_1_1_1_1.sets D_5_1_1_1_1))) D_5_1_1_1

/-- After removals, the criterion or one of the steps holds. -/
def H_5_1_1 : GraphCond 6 := GraphCond.PrunedBy
  (GraphCond.or C_5_1_1.sets
    (GraphCond.viaTwo 0 1 W_5_1_1_1 ![[0], [1], [2], [3], [4], [5], [6], [7]] H_5_1_1_1)) D_5_1_1

/-- After removals, the criterion or one of the steps holds. -/
def H_5_1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_5_1.sets
    (GraphCond.viaTwo 0 1 W_5_1_1 ![[0], [1], [2], [3], [4], [5]] H_5_1_1)) D_5_1

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): ({T} ⊥ {A} | {B} in G). -/
def W_5_2 : Crit 4 := (.dsep ⟨[], []⟩ [0] [2] [3])

/-- Its criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({Y} ⊥ {T} | {A} in G[under T])) ∨ (({Y} ⊥ {A} | {T, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T])) ∨ (({A} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {A, B} in G[under T]))). -/
def C_5_2 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [1] [0] [2]))) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [3]))) (.and (.dsep ⟨[], []⟩ [2] [3] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3])))))))

/-- Its removals: (({T, B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_5_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_5_2_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: (¬(T ∈ An(Y) in G) ∧ ¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_5_2_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_5_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the effect: P(y | a, b, do(t)) averaged: ({T} ⊥ {Y} | {A, B} in G[under T]). -/
def W_5_2_2 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_5_2_2 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: ((({C} ⊥ {B} | {A} in G[bar T]) ∧ (¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])); ((({C} ⊥ {A} | {B} in G[bar T]) ∧ (¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])). -/
def D_5_2_2 : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[0], []⟩ [4] [3] [2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3])), (.or (.and (.dsep ⟨[0], []⟩ [4] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_5_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_5_2.sets
    (GraphCond.or (GraphCond.viaWhole W_5_2_1 ![[0], [1], [2], [3]] (C_5_2_1.pruned D_5_2_1))
    (GraphCond.viaWhole W_5_2_2 ![[0], [1], [2], [3]] (C_5_2_2.pruned D_5_2_2)))) D_5_2

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): (({A} ⊥ {B} | {} in G) ∨ ({T} ⊥ {B} | {A} in G)). -/
def W_5_3 : Crit 4 := (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [0] [3] [2]))

/-- Its criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({Y} ⊥ {T} | {A} in G[under T])) ∨ (({Y} ⊥ {A} | {T, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T])) ∨ (({A} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {A, B} in G[under T]))). -/
def C_5_3 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [1] [0] [2]))) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [3]))) (.and (.dsep ⟨[], []⟩ [2] [3] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3])))))))

/-- Its removals: (({T, B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_5_3 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_5_3_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: (¬(T ∈ An(Y) in G) ∧ ¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_5_3_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_5_3_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the effect: P(y | a, b, do(t)) averaged: ({T} ⊥ {Y} | {A, B} in G[under T]). -/
def W_5_3_2 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_5_3_2 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: ((({C} ⊥ {B} | {A} in G[bar T]) ∧ (¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])); ((({C} ⊥ {A} | {B} in G[bar T]) ∧ (¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])). -/
def D_5_3_2 : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[0], []⟩ [4] [3] [2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3])), (.or (.and (.dsep ⟨[0], []⟩ [4] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_5_3 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_5_3.sets
    (GraphCond.or (GraphCond.viaWhole W_5_3_1 ![[0], [1], [2], [3]] (C_5_3_1.pruned D_5_3_1))
    (GraphCond.viaWhole W_5_3_2 ![[0], [1], [2], [3]] (C_5_3_2.pruned D_5_3_2)))) D_5_3

/-- A step to R(y | t) = sum_{a, b, c} P(a) P(b, c) P(t | a, b, do(c)) P(y | a, do(t)), divided by its sum over y: (({Y} ⊥ {T} | {A} in G[under T]) ∧ ({T} ⊥ {C} | {A, B} in G[under C])). -/
def W_5_4 : Crit 5 := (.and (.dsep ⟨[], [0]⟩ [1] [0] [2]) (.dsep ⟨[], [4]⟩ [0] [4] [2, 3]))

/-- Its criterion: ({Y} ⊥ {A} | {T} in G[bar T]). -/
def C_5_4 : Crit 5 := (.dsep ⟨[0], []⟩ [1] [2] [0])

/-- Its removals: ((({T} ⊥ {D} | {A, B, C} in G[bar C]) ∧ ((¬(T ∈ An(A) in G) ∧ ({D} ⊥ {T} | {A} in G[bar T])) ∨ (({D} ⊥ {T} | {A} in G) ∧ ({D} ⊥ {T} | {A} in G[under T])))) ∨ (for some part E of C: (({D} ⊥ {C} | {A} in G) ∧ ({D} ⊥ {C} | {A} in G[under C]) ∧ ¬(E ∈ An(A) in G[bar C]) ∧ ({D} ⊥ {E} | {A, C} in G[bar C,E]) ∧ ({D} ⊥ {B} | {A, C, E} in G[bar C,E]) ∧ ({Y} ⊥ {D} | {T, A} in G[bar T])))); (({T} ⊥ {D} | {A, B, C} in G[bar C]) ∨ (for some part E of C: (({D} ⊥ {E} | {B, C} in G) ∧ ({D} ⊥ {C} | {B} in G[under C]) ∧ ¬(E ∈ An(B) in G[bar C]) ∧ ({D} ⊥ {E} | {B, C} in G[bar C,E]) ∧ ({D} ⊥ {A} | {B, C, E} in G[bar C,E])))); false. -/
def D_5_4 : Fin 3 → GraphCond 6 := ![(GraphCond.or (Crit.sets ((.and (.dsep ⟨[4], []⟩ [0] [5] [2, 3, 4]) (.or (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[0], []⟩ [5] [0] [2])) (.and (.dsep ⟨[], []⟩ [5] [0] [2]) (.dsep ⟨[], [0]⟩ [5] [0] [2])))) : Crit 6))
    (GraphCond.somePart 2 (.and (.dsep ⟨[], []⟩ [5] [4] [2]) (.and (.dsep ⟨[], [4]⟩ [5] [4] [2]) (.and (.not (.anc ⟨[4], []⟩ 6 2)) (.and (.dsep ⟨[4, 6], []⟩ [5] [6] [2, 4]) (.and (.dsep ⟨[4, 6], []⟩ [5] [3] [2, 4, 6]) (.dsep ⟨[0], []⟩ [1] [5] [0, 2])))))))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[4], []⟩ [0] [5] [2, 3, 4]) : Crit 6))
    (GraphCond.somePart 2 (.and (.dsep ⟨[], []⟩ [5] [6] [3, 4]) (.and (.dsep ⟨[], [4]⟩ [5] [4] [3]) (.and (.not (.anc ⟨[4], []⟩ 6 3)) (.and (.dsep ⟨[4, 6], []⟩ [5] [6] [3, 4]) (.dsep ⟨[4, 6], []⟩ [5] [2] [3, 4, 6]))))))),
  (Crit.sets (.ff : Crit 6))]

/-- A step to P(y | do(t)), the effect: (({T} ⊥ {A} | {B, D, C} in G[bar C]) ∧ ({Y} ⊥ {D} | {T, A} in G[bar T]) ∧ ({A} ⊥ {D} | {} in G) ∧ ({A} ⊥ {T} | {} in G[bar T])). -/
def W_5_4_1 : Crit 6 := (.and (.dsep ⟨[4], []⟩ [0] [2] [3, 5, 4]) (.and (.dsep ⟨[0], []⟩ [1] [5] [0, 2]) (.and (.dsep ⟨[], []⟩ [2] [5] []) (.dsep ⟨[0], []⟩ [2] [0] []))))

/-- Its criterion: true. -/
def C_5_4_1 : Crit 5 := .tt

/-- Its removals: false; false; false. -/
def D_5_4_1 : Fin 3 → Crit 6 := ![.ff, .ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H_5_4 : GraphCond 5 := GraphCond.PrunedBy
  (GraphCond.or C_5_4.sets
    (GraphCond.via 0 W_5_4_1 ![[0], [1], [2], [3], [4]] (C_5_4_1.pruned D_5_4_1))) D_5_4

/-- After removals, the criterion or one of the steps holds. -/
def H_5 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_5.sets
    (GraphCond.or (GraphCond.viaWhole W_5_1 ![[0], [1], [2], [3]] H_5_1)
    (GraphCond.or (GraphCond.viaWhole W_5_2 ![[0], [1], [2], []] H_5_2)
    (GraphCond.or (GraphCond.viaWhole W_5_3 ![[0], [1], [], []] H_5_3)
    (GraphCond.via 1 W_5_4 ![[0], [1], [2], [3], [4]] H_5_4))))) D_5

/-- When a variable may leave the role B: (({T} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def O_5 : Crit 5 := (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] H_1)
    (GraphCond.or (GraphCond.viaWhole W_2 ![[0], [1], [3], []] H_2)
    (GraphCond.or (GraphCond.viaWhole W_3 ![[0], [1], [], []] H_3)
    (GraphCond.or (GraphCond.via 0 W_4 ![[0], [1], [2], [3], [4]] H_4)
    (GraphCond.viaEmptied 1 O_5 W_5 ![[0], [1], [3], [2]] H_5)))))) D
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

namespace Proven27

open IdTheory Finset

/-- The shape: ((sum_{a, b} P(a) P(b) P(t | a, b) P(y | a, t))) / ((sum_{a, b, y} P(a) P(b) P(t | a, b) P(y | a, t))). -/
def F : Formula (Fin 4) := (.div (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2}))))) (.sum {1, 2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2}))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({A} ⊥ {Y} | {T} in G) ∨ ({A} ⊥ {B} | {} in G) ∨ ({T} ⊥ {B} | {A} in G))) ∨ (({T} ⊥ {A} | {B} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [2] [1] [0]) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [0] [3] [2])))) (.and (.dsep ⟨[], []⟩ [0] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2]))))

/-- When a variable `C` may be removed, from A: ((({T} ⊥ {C} | {B, A} in G) ∧ ({T} ⊥ {C} | {A} in G)) ∨ (({T} ⊥ {C} | {B, A} in G) ∧ ({Y} ⊥ {C} | {A, T} in G)) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {A, T} in G)) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({B} ⊥ {C} | {A, T} in G))); from B: (({T} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [0] [4] [3, 2]) (.dsep ⟨[], []⟩ [0] [4] [2])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [3, 2]) (.dsep ⟨[], []⟩ [1] [4] [2, 0])) (.or (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [2, 0])) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [3] [4] [2, 0]))))), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to [Σ_{a, b} P(a) P(b) P(t | a, b) P(y | a, b, t)] / [Σ_{a, b, y'} P(a) P(b) P(t | a, b) P(y' | a, b, t)]: ({Y} ⊥ {B} | {A, T} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [3] [2, 0])

/-- Its criterion: false. -/
def C_1 : Crit 4 := .ff

/-- Its removals: (({T, Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); (({T, Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [0, 1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the ratio with P(t, y | c, d, do(a, b)) in the place of P(t, y | a, b, c, d): ({A, B} ⊥ {T, Y} | {C, D} in G[under A,B]). -/
def W_1_1 : Crit 6 := (.dsep ⟨[], [2, 3]⟩ [2, 3] [0, 1] [4, 5])

/-- Its criterion: false. -/
def C_1_1 : Crit 6 := .ff

/-- Its removals: false; false; (({T, Y} ⊥ {E} | {A, B, C, D} in G[bar A,B]) ∨ (for some part F of B: (({E} ⊥ {A} | {C} in G[under A]) ∧ ¬(F ∈ An(C) in G[bar A]) ∧ ({E} ⊥ {B, F} | {C, A} in G[bar A,F]) ∧ ({E} ⊥ {D} | {C, A, B, F} in G[bar A,B,F])))); (({T, Y} ⊥ {E} | {A, B, C, D} in G[bar A,B]) ∨ (for some part F of A: (({E} ⊥ {B} | {D} in G[under B]) ∧ ¬(F ∈ An(D) in G[bar B]) ∧ ({E} ⊥ {A, F} | {D, B} in G[bar B,F]) ∧ ({E} ⊥ {C} | {D, B, A, F} in G[bar B,A,F])))). -/
def D_1_1 : Fin 4 → GraphCond 7 := ![(Crit.sets (.ff : Crit 7)),
  (Crit.sets (.ff : Crit 7)),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 3], []⟩ [0, 1] [6] [2, 3, 4, 5]) : Crit 7))
    (GraphCond.somePart 1 (.and (.dsep ⟨[], [2]⟩ [6] [2] [4]) (.and (.not (.anc ⟨[2], []⟩ 7 4)) (.and (.dsep ⟨[2, 7], []⟩ [6] [3, 7] [4, 2]) (.dsep ⟨[2, 3, 7], []⟩ [6] [5] [4, 2, 3, 7])))))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 3], []⟩ [0, 1] [6] [2, 3, 4, 5]) : Crit 7))
    (GraphCond.somePart 0 (.and (.dsep ⟨[], [3]⟩ [6] [3] [5]) (.and (.not (.anc ⟨[3], []⟩ 7 5)) (.and (.dsep ⟨[3, 7], []⟩ [6] [2, 7] [5, 3]) (.dsep ⟨[3, 2, 7], []⟩ [6] [4] [5, 3, 2, 7]))))))]

/-- A step to the same ratio, with the parts of a and b: true. -/
def W_1_1_1 : Crit 8 := .tt

/-- Its criterion: false. -/
def C_1_1_1 : Crit 8 := .ff

/-- Its removals: false; false; false; false; false; false. -/
def D_1_1_1 : Fin 6 → Crit 9 := ![.ff, .ff, .ff, .ff, .ff, .ff]

/-- A step to P(y | c, d, do(a, b, t)) averaged over P(a, c) P(b, d): (({T} ⊥ {Y} | {A, B, C, D, E, F, G, H} in G[bar A,B,E,F; under T]) ∧ ({T} ⊥ {A, B, C, D} | {E, F, G, H} in G[bar A,B,E,F]) ∧ ({Y} ⊥ {E, F, G, H} | {A, B, C, D, T} in G[bar A,B,E,F,T]) ∧ ({A, C} ⊥ {E, G} | {} in G) ∧ ({B, D} ⊥ {F, H} | {} in G)). -/
def W_1_1_1_1 : Crit 10 := (.and (.dsep ⟨[2, 3, 6, 7], [0]⟩ [0] [1] [2, 3, 4, 5, 6, 7, 8, 9]) (.and (.dsep ⟨[2, 3, 6, 7], []⟩ [0] [2, 3, 4, 5] [6, 7, 8, 9]) (.and (.dsep ⟨[2, 3, 6, 7, 0], []⟩ [1] [6, 7, 8, 9] [2, 3, 4, 5, 0]) (.and (.dsep ⟨[], []⟩ [2, 4] [6, 8] []) (.dsep ⟨[], []⟩ [3, 5] [7, 9] [])))))

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G) ∧ ¬(C ∈ An(C) in G) ∧ ¬(D ∈ An(D) in G)). -/
def C_1_1_1_1 : Crit 6 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.not (.anc ⟨[], []⟩ 3 3)) (.and (.not (.anc ⟨[], []⟩ 4 4)) (.not (.anc ⟨[], []⟩ 5 5)))))

/-- Its removals: (({Y} ⊥ {E} | {T, A, B, C, D} in G[bar A,B,T]) ∨ ((¬(E ∈ An(C) in G) ∧ ¬(E ∈ An(D) in G)) ∧ ({Y} ⊥ {E} | {T, A, B, C, D} in G[bar A,B,T,E]))); (({Y} ⊥ {E} | {T, A, B, C, D} in G[bar A,B,T]) ∨ ((¬(E ∈ An(C) in G) ∧ ¬(E ∈ An(D) in G)) ∧ ({Y} ⊥ {E} | {T, A, B, C, D} in G[bar A,B,T,E]))); (({Y} ⊥ {E} | {T, A, B, C, D} in G[bar A,B,T]) ∨ (for some part F of B: (({E} ⊥ {A} | {C} in G[under A]) ∧ ¬(F ∈ An(C) in G[bar A]) ∧ ({E} ⊥ {B, F} | {C, A} in G[bar A,F]) ∧ ((¬(T ∈ An(C) in G[bar A,B,F]) ∧ ({E} ⊥ {T} | {C, A, B, F} in G[bar A,B,F,T])) ∨ ({E} ⊥ {T} | {C, A, B, F} in G[bar A,B,F])) ∧ ({E} ⊥ {D} | {C, A, B, F, T} in G[bar A,B,F,T])))); (({Y} ⊥ {E} | {T, A, B, C, D} in G[bar A,B,T]) ∨ (for some part F of A: (({E} ⊥ {B} | {D} in G[under B]) ∧ ¬(F ∈ An(D) in G[bar B]) ∧ ({E} ⊥ {A, F} | {D, B} in G[bar B,F]) ∧ ((¬(T ∈ An(D) in G[bar B,A,F]) ∧ ({E} ⊥ {T} | {D, B, A, F} in G[bar B,A,F,T])) ∨ ({E} ⊥ {T} | {D, B, A, F} in G[bar B,A,F])) ∧ ({E} ⊥ {C} | {D, B, A, F, T} in G[bar B,A,F,T])))). -/
def D_1_1_1_1 : Fin 4 → GraphCond 7 := ![(GraphCond.or (Crit.sets ((.dsep ⟨[2, 3, 0], []⟩ [1] [6] [0, 2, 3, 4, 5]) : Crit 7))
    (Crit.sets ((.and (.and (.not (.anc ⟨[], []⟩ 6 4)) (.not (.anc ⟨[], []⟩ 6 5))) (.dsep ⟨[2, 3, 0, 6], []⟩ [1] [6] [0, 2, 3, 4, 5])) : Crit 7))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 3, 0], []⟩ [1] [6] [0, 2, 3, 4, 5]) : Crit 7))
    (Crit.sets ((.and (.and (.not (.anc ⟨[], []⟩ 6 4)) (.not (.anc ⟨[], []⟩ 6 5))) (.dsep ⟨[2, 3, 0, 6], []⟩ [1] [6] [0, 2, 3, 4, 5])) : Crit 7))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 3, 0], []⟩ [1] [6] [0, 2, 3, 4, 5]) : Crit 7))
    (GraphCond.somePart 1 (.and (.dsep ⟨[], [2]⟩ [6] [2] [4]) (.and (.not (.anc ⟨[2], []⟩ 7 4)) (.and (.dsep ⟨[2, 7], []⟩ [6] [3, 7] [4, 2]) (.and (.or (.and (.not (.anc ⟨[2, 3, 7], []⟩ 0 4)) (.dsep ⟨[2, 3, 7, 0], []⟩ [6] [0] [4, 2, 3, 7])) (.dsep ⟨[2, 3, 7], []⟩ [6] [0] [4, 2, 3, 7])) (.dsep ⟨[2, 3, 7, 0], []⟩ [6] [5] [4, 2, 3, 7, 0]))))))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 3, 0], []⟩ [1] [6] [0, 2, 3, 4, 5]) : Crit 7))
    (GraphCond.somePart 0 (.and (.dsep ⟨[], [3]⟩ [6] [3] [5]) (.and (.not (.anc ⟨[3], []⟩ 7 5)) (.and (.dsep ⟨[3, 7], []⟩ [6] [2, 7] [5, 3]) (.and (.or (.and (.not (.anc ⟨[3, 2, 7], []⟩ 0 5)) (.dsep ⟨[3, 2, 7, 0], []⟩ [6] [0] [5, 3, 2, 7])) (.dsep ⟨[3, 2, 7], []⟩ [6] [0] [5, 3, 2, 7])) (.dsep ⟨[3, 2, 7, 0], []⟩ [6] [4] [5, 3, 2, 7, 0])))))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_1_1_1 : GraphCond 8 := GraphCond.Pruned
  (GraphCond.or C_1_1_1.sets
    (GraphCond.viaTwo 2 3 W_1_1_1_1 ![[0], [1], [2, 6], [3, 7], [4], [5]] (GraphCond.PrunedBy C_1_1_1_1.sets D_1_1_1_1))) D_1_1_1

/-- After removals, the criterion or one of the steps holds. -/
def H_1_1 : GraphCond 6 := GraphCond.PrunedBy
  (GraphCond.or C_1_1.sets
    (GraphCond.viaTwo 0 1 W_1_1_1 ![[0], [1], [2], [3], [4], [5], [6], [7]] H_1_1_1)) D_1_1

/-- After removals, the criterion or one of the steps holds. -/
def H_1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_1.sets
    (GraphCond.viaTwo 0 1 W_1_1 ![[0], [1], [2], [3], [4], [5]] H_1_1)) D_1

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): ({T} ⊥ {A} | {B} in G). -/
def W_2 : Crit 4 := (.dsep ⟨[], []⟩ [0] [2] [3])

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

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): (({A} ⊥ {B} | {} in G) ∨ ({T} ⊥ {B} | {A} in G)). -/
def W_3 : Crit 4 := (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [0] [3] [2]))

/-- Its criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({Y} ⊥ {T} | {A} in G[under T])) ∨ (({Y} ⊥ {A} | {T, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T])) ∨ (({A} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {A, B} in G[under T]))). -/
def C_3 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [1] [0] [2]))) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [3]))) (.and (.dsep ⟨[], []⟩ [2] [3] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3])))))))

/-- Its removals: (({T, B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_3 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_3_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: (¬(T ∈ An(Y) in G) ∧ ¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_3_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_3_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the effect: P(y | a, b, do(t)) averaged: ({T} ⊥ {Y} | {A, B} in G[under T]). -/
def W_3_2 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_3_2 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: ((({C} ⊥ {B} | {A} in G[bar T]) ∧ (¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])); ((({C} ⊥ {A} | {B} in G[bar T]) ∧ (¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])). -/
def D_3_2 : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[0], []⟩ [4] [3] [2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3])), (.or (.and (.dsep ⟨[0], []⟩ [4] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_3 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_3.sets
    (GraphCond.or (GraphCond.viaWhole W_3_1 ![[0], [1], [2], [3]] (C_3_1.pruned D_3_1))
    (GraphCond.viaWhole W_3_2 ![[0], [1], [2], [3]] (C_3_2.pruned D_3_2)))) D_3

/-- A step to R(y | t) = sum_{a, b, c} P(a) P(b, c) P(t | a, b, do(c)) P(y | a, do(t)), divided by its sum over y: (({Y} ⊥ {T} | {A} in G[under T]) ∧ ({T} ⊥ {C} | {A, B} in G[under C])). -/
def W_4 : Crit 5 := (.and (.dsep ⟨[], [0]⟩ [1] [0] [2]) (.dsep ⟨[], [4]⟩ [0] [4] [2, 3]))

/-- Its criterion: ({Y} ⊥ {A} | {T} in G[bar T]). -/
def C_4 : Crit 5 := (.dsep ⟨[0], []⟩ [1] [2] [0])

/-- Its removals: ((({T} ⊥ {D} | {A, B, C} in G[bar C]) ∧ ((¬(T ∈ An(A) in G) ∧ ({D} ⊥ {T} | {A} in G[bar T])) ∨ (({D} ⊥ {T} | {A} in G) ∧ ({D} ⊥ {T} | {A} in G[under T])))) ∨ (for some part E of C: (({D} ⊥ {C} | {A} in G) ∧ ({D} ⊥ {C} | {A} in G[under C]) ∧ ¬(E ∈ An(A) in G[bar C]) ∧ ({D} ⊥ {E} | {A, C} in G[bar C,E]) ∧ ({D} ⊥ {B} | {A, C, E} in G[bar C,E]) ∧ ({Y} ⊥ {D} | {T, A} in G[bar T])))); (({T} ⊥ {D} | {A, B, C} in G[bar C]) ∨ (for some part E of C: (({D} ⊥ {E} | {B, C} in G) ∧ ({D} ⊥ {C} | {B} in G[under C]) ∧ ¬(E ∈ An(B) in G[bar C]) ∧ ({D} ⊥ {E} | {B, C} in G[bar C,E]) ∧ ({D} ⊥ {A} | {B, C, E} in G[bar C,E])))); false. -/
def D_4 : Fin 3 → GraphCond 6 := ![(GraphCond.or (Crit.sets ((.and (.dsep ⟨[4], []⟩ [0] [5] [2, 3, 4]) (.or (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[0], []⟩ [5] [0] [2])) (.and (.dsep ⟨[], []⟩ [5] [0] [2]) (.dsep ⟨[], [0]⟩ [5] [0] [2])))) : Crit 6))
    (GraphCond.somePart 2 (.and (.dsep ⟨[], []⟩ [5] [4] [2]) (.and (.dsep ⟨[], [4]⟩ [5] [4] [2]) (.and (.not (.anc ⟨[4], []⟩ 6 2)) (.and (.dsep ⟨[4, 6], []⟩ [5] [6] [2, 4]) (.and (.dsep ⟨[4, 6], []⟩ [5] [3] [2, 4, 6]) (.dsep ⟨[0], []⟩ [1] [5] [0, 2])))))))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[4], []⟩ [0] [5] [2, 3, 4]) : Crit 6))
    (GraphCond.somePart 2 (.and (.dsep ⟨[], []⟩ [5] [6] [3, 4]) (.and (.dsep ⟨[], [4]⟩ [5] [4] [3]) (.and (.not (.anc ⟨[4], []⟩ 6 3)) (.and (.dsep ⟨[4, 6], []⟩ [5] [6] [3, 4]) (.dsep ⟨[4, 6], []⟩ [5] [2] [3, 4, 6]))))))),
  (Crit.sets (.ff : Crit 6))]

/-- A step to P(y | do(t)), the effect: (({T} ⊥ {A} | {B, D, C} in G[bar C]) ∧ ({Y} ⊥ {D} | {T, A} in G[bar T]) ∧ ({A} ⊥ {D} | {} in G) ∧ ({A} ⊥ {T} | {} in G[bar T])). -/
def W_4_1 : Crit 6 := (.and (.dsep ⟨[4], []⟩ [0] [2] [3, 5, 4]) (.and (.dsep ⟨[0], []⟩ [1] [5] [0, 2]) (.and (.dsep ⟨[], []⟩ [2] [5] []) (.dsep ⟨[0], []⟩ [2] [0] []))))

/-- Its criterion: true. -/
def C_4_1 : Crit 5 := .tt

/-- Its removals: false; false; false. -/
def D_4_1 : Fin 3 → Crit 6 := ![.ff, .ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H_4 : GraphCond 5 := GraphCond.PrunedBy
  (GraphCond.or C_4.sets
    (GraphCond.via 0 W_4_1 ![[0], [1], [2], [3], [4]] (C_4_1.pruned D_4_1))) D_4

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] H_1)
    (GraphCond.or (GraphCond.viaWhole W_2 ![[0], [1], [2], []] H_2)
    (GraphCond.or (GraphCond.viaWhole W_3 ![[0], [1], [], []] H_3)
    (GraphCond.via 1 W_4 ![[0], [1], [2], [3], [4]] H_4))))) D
namespace Auxiliary13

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
private theorem seed_subset_ancestors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S := by
  unfold ancestors
  generalize Fintype.card ι = m
  induction m with
  | zero => exact Subset.rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans subset_union_left

private theorem parentClosure_fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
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

private theorem parentClosure_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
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

/-- Conditioning on a root preserves separation. In the enlarged ancestral
graph the only possible new vertex is the root itself. It is blocked, and
has no parents to connect by moralization. -/
private theorem condition_root {ι : Type*} [Fintype ι] [DecidableEq ι]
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
private theorem separated_after_cut {ι : Type*} [Fintype ι] [DecidableEq ι]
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

variable (dc : DoCalculus ι V) (hG : Acyclic G)

include dc hG in
private theorem markov {Y Z K : Finset ι} (hyz : Disjoint Y Z)
    (hyk : Disjoint Y K) (hzk : Disjoint Z K) (hs : DSep G Y Z K)
    (z : ∀ i, V i) :
    cond M.joint Y (Z ∪ K) z = cond M.joint Y K z := by
  simpa only [Model.doJoint_empty] using
    dc.rule1 G hG M ∅ Y Z K z z (fun _ _ => rfl) (by simp) (by simp)
      (by simp) hyz hyk hzk (by simpa only [bar_empty, empty_union] using hs)

/- The weight of S can be conditioned on L as well as K, or the
outcome can ignore S. Both allow us to sum out S. -/
include dc hG in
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

/- Split S off from the first role, factor its weight by the chain rule
and sum it out under either of the two removal conditions. -/
include dc hG in
private theorem drop_part {S T Y A B : Finset ι}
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
private theorem unchanged {t : ι} {B : Finset ι} (htb : Disjoint {t} B)
    (hn : t ∉ ancestors G B) (z : ∀ i, V i) :
    cond (M.doJoint {t} z) B ∅ z = cond M.joint B ∅ z := by
  have sep : DSep (bar G {t}) B {t} ∅ :=
    separated_after_cut (by simpa only [union_empty] using hn)
  simpa only [empty_union, Model.doJoint_empty] using
    dc.rule3 G hG M ∅ B {t} ∅ z z (fun _ _ => rfl) (by simp) (by simp)
      (by simp) htb.symm (by simp) (by simp) (by
        simpa only [bar_empty, ancestors_empty, sdiff_empty, empty_union] using sep)

include dc hG in
private theorem observe {t y : ι} {B : Finset ι} (hyt : Disjoint ({y} : Finset ι) {t})
    (hyb : Disjoint {y} B) (htb : Disjoint {t} B)
    (hs : DSep (under G {t}) {y} {t} B) (z : ∀ i, V i) :
    cond M.joint {y} ({t} ∪ B) z = cond (M.doJoint {t} z) {y} B z := by
  simpa only [Model.doJoint_empty, empty_union] using
    dc.rule2 G hG M ∅ {y} {t} B z z (fun _ _ => rfl) (by simp) (by simp)
      (by simp) hyt hyb htb (by simpa only [bar_empty, empty_union] using hs)

/- In the second step the two weights are still observational. Only the
outcome conditional uses the interventional law. -/
private noncomputable def doAverage (t : ι) (Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A ∅ z *
    (cond M.joint B ∅ z * cond (M.doJoint {t} z) Y (A ∪ B) z)

private theorem doAverage_swap (t : ι) (Y A B : Finset ι) (x : ∀ i, V i) :
    doAverage M t Y A B x = doAverage M t Y B A x := by
  unfold doAverage
  rw [union_comm A B]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

include dc hG in
private theorem do_markov {t : ι} {Y Z K : Finset ι}
    (hty : Disjoint {t} Y) (htz : Disjoint {t} Z) (htk : Disjoint {t} K)
    (hyz : Disjoint Y Z) (hyk : Disjoint Y K) (hzk : Disjoint Z K)
    (hs : DSep (bar G {t}) Y Z K) (z : ∀ i, V i) :
    cond (M.doJoint {t} z) Y (Z ∪ K) z = cond (M.doJoint {t} z) Y K z :=
  dc.rule1 G hG M {t} Y Z K z z (fun _ _ => rfl) hty htz htk hyz hyk hzk
    (condition_root (by simp [bar]) hs)

/- If S and A are both non-descendants, Rule 3 also applies to the
conditional weight of S given A. -/
include dc hG in
private theorem unchanged_given {t : ι} {S A : Finset ι}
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
private theorem do_collapse {t : ι} {S Y A B : Finset ι}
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
private theorem do_drop_part {t : ι} {S Y A B : Finset ι}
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
private theorem adjust {t y : ι} {B : Finset ι} (hyt : Disjoint ({y} : Finset ι) {t})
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
private theorem adjust_one {t y : ι} {A B : Finset ι}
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
private theorem ignore_both {T Y A B : Finset ι}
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

private theorem eval_average (R : Fin 4 → Finset (Fin n)) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = average M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, biUnion_empty,
    average, off]

include dc hG in
private theorem base_case (hR : Binding (k := 2) R t y) (hc : C.HoldsSets G R)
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

/- Removals for both formulas. In the simpler formula the conditioning
set T is empty and the two alternatives occur in reverse order. -/
include dc hG in
private theorem removal (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n)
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
private theorem empty_of_no_ancestor {S : Finset (Fin n)}
    (h : ¬ ∃ i ∈ S, i ∈ ancestors G S) : S = ∅ := by
  ext i
  simp only [notMem_empty, iff_false]
  exact fun hi => h ⟨i, hi, seed_subset_ancestors G S hi⟩

include dc hG in
private theorem simpler (hR : Binding (k := 2) R t y)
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

private theorem regroup_id (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  have hs : ∀ i : Fin 4, (![[0], [1], [2], [3]] : Fin 4 → List (Fin 4)) i = [i] :=
    by decide
  funext i
  simp only [regroup, hs, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty]

include dc hG in
private theorem via_simpler (hR : Binding (k := 2) R t y)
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
private theorem do_removal (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n)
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
private theorem do_pruned (hR : Binding (k := 2) R t y)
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
private theorem via_do (hR : Binding (k := 2) R t y)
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

end Auxiliary13

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

section SetRatio
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B S K : Finset ι}

private def mass (T A B : Finset ι) (z : ∀ i, V i) : ℝ :=
  cond M.joint A ∅ z * (cond M.joint B ∅ z * cond M.joint T (A ∪ B) z)

private def weight (T A B : Finset ι) (z : ∀ i, V i) : ℝ :=
  ∑ w ∈ off B z, mass M T A B w

private def average (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  (∑ z ∈ off A x, weight M T A B z * cond M.joint Y (T ∪ A) z) /
    (∑ z ∈ off A x, weight M T A B z)

private def raw (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, mass M T A B z * cond M.joint Y (T ∪ A) z

private def ratio (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  raw M T Y A B x /
    (∑ z ∈ off (Y ∪ (A ∪ B)) x, mass M T A B z * cond M.joint Y (T ∪ A) z)

private lemma cp_pos (S K : Finset ι) (z : ∀ i, V i) :
    0 < cond M.joint S K z :=
  div_pos (Auxiliary13.joint_pos M _ _) (Auxiliary13.joint_pos M _ _)

private lemma cond_fixed {w z : ∀ i, V i} (hw : w ∈ off S z)
    (hs : Disjoint S (Y ∪ K)) : cond M.joint Y K w = cond M.joint Y K z :=
  cond_congr _ _ _ (Auxiliary13.agree_off hw hs)

private lemma weight_eq (hab : Disjoint A B) (z : ∀ i, V i) :
    weight M T A B z = cond M.joint A ∅ z *
      (∑ w ∈ off B z, cond M.joint B ∅ w * cond M.joint T (A ∪ B) w) := by
  unfold weight mass
  rw [Finset.mul_sum]
  exact sum_congr rfl fun w hw => by
    rw [cond_fixed M hw (by simpa using hab.symm)]

private lemma denominator_pos (T A B : Finset ι) (x : ∀ i, V i) :
    0 < ∑ z ∈ off A x, weight M T A B z := by
  have wm (z : ∀ i, V i) : 0 < weight M T A B z := by
    apply Finset.sum_pos'
    · intro w _
      exact (mul_pos (cp_pos M _ _ _) (mul_pos (cp_pos M _ _ _) (cp_pos M _ _ _))).le
    · exact ⟨z, by simp [off], mul_pos (cp_pos M _ _ _)
        (mul_pos (cp_pos M _ _ _) (cp_pos M _ _ _))⟩
  exact Finset.sum_pos' (fun z _ => (wm z).le) ⟨x, by simp [off], wm x⟩

private lemma reduce_ratio (hab : Disjoint A B) (hbt : Disjoint B T)
    (hby : Disjoint B Y) (hy : Disjoint Y (T ∪ (A ∪ B))) (x : ∀ i, V i) :
    ratio M T Y A B x = average M T Y A B x := by
  have hf (z : ∀ i, V i) (w : ∀ i, V i) (hw : w ∈ off Y z) :
      mass M T A B w = mass M T A B z := by
    unfold mass
    rw [cond_fixed M hw (by simpa using (disjoint_union_right.mp
        (disjoint_union_right.mp hy).2).1),
      cond_fixed M hw (by simpa using (disjoint_union_right.mp
        (disjoint_union_right.mp hy).2).2), cond_fixed M hw hy]
  have den : (∑ z ∈ off (Y ∪ (A ∪ B)) x,
      mass M T A B z * cond M.joint Y (T ∪ A) z) =
      ∑ z ∈ off (A ∪ B) x, mass M T A B z := by
    rw [Auxiliary13.split_sum (disjoint_union_right.mp hy).2]
    refine sum_congr rfl fun z _ => ?_
    have e : (∑ w ∈ off Y z, mass M T A B w * cond M.joint Y (T ∪ A) w) =
        mass M T A B z * ∑ w ∈ off Y z, cond M.joint Y (T ∪ A) w := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun w hw => by rw [hf z w hw]
    rw [e, Auxiliary13.normalized M (disjoint_union_right.mpr
      ⟨(disjoint_union_right.mp hy).1,
        (disjoint_union_right.mp (disjoint_union_right.mp hy).2).1⟩), mul_one]
  unfold ratio raw average
  rw [den, union_comm A B, Auxiliary13.split_sum hab.symm,
    Auxiliary13.split_sum hab.symm]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  unfold weight
  rw [Finset.sum_mul]
  exact sum_congr rfl fun w hw => by
    rw [cond_fixed M hw (disjoint_union_right.mpr
      ⟨hby, disjoint_union_right.mpr ⟨hbt, hab.symm⟩⟩)]

private lemma average_const (c : ℝ) (x : ∀ i, V i)
    (hc : ∀ z ∈ off A x, cond M.joint Y (T ∪ A) z = c) :
    average M T Y A B x = c := by
  unfold average
  have e : (∑ z ∈ off A x, weight M T A B z * cond M.joint Y (T ∪ A) z) =
      (∑ z ∈ off A x, weight M T A B z) * c := by
    rw [Finset.sum_mul]
    exact sum_congr rfl fun z hz => by rw [hc z hz]
  rw [e]
  exact mul_div_cancel_left₀ _ (denominator_pos M T A B x).ne'

private lemma average_scaled (hta : Disjoint A T) (ha : Disjoint A K)
    (hw : ∀ z, weight M T A B z = cond M.joint T ∅ z * cond M.joint A K z)
    (x : ∀ i, V i) :
    average M T Y A B x =
      ∑ z ∈ off A x, cond M.joint A K z * cond M.joint Y (T ∪ A) z := by
  have ht (z) (hz : z ∈ off A x) : cond M.joint T ∅ z = cond M.joint T ∅ x :=
    cond_fixed M hz (by simpa using hta)
  unfold average
  simp only [hw]
  have num : (∑ z ∈ off A x, cond M.joint T ∅ z * cond M.joint A K z *
      cond M.joint Y (T ∪ A) z) = cond M.joint T ∅ x *
      (∑ z ∈ off A x, cond M.joint A K z * cond M.joint Y (T ∪ A) z) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun z hz => by rw [ht z hz, mul_assoc]
  have den : (∑ z ∈ off A x, cond M.joint T ∅ z * cond M.joint A K z) =
      cond M.joint T ∅ x := by
    calc
      _ = cond M.joint T ∅ x * ∑ z ∈ off A x, cond M.joint A K z := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun z hz => by rw [ht z hz]
      _ = _ := by rw [Auxiliary13.normalized M ha, mul_one]
  rw [num, den, mul_div_cancel_left₀ _ (cp_pos M _ _ _).ne']

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private lemma weight_adj (hta : Disjoint T A) (htb : Disjoint T B)
    (hab : Disjoint A B) (hs : DSep G T A B) (x : ∀ i, V i) :
    weight M T A B x = cond M.joint T ∅ x * cond M.joint A ∅ x := by
  have drop (z) : cond M.joint T (A ∪ B) z = cond M.joint T B z :=
    Auxiliary13.markov M dc hG hta htb hab hs z
  rw [weight_eq M hab]
  simp only [drop]
  rw [show (∑ w ∈ off B x, cond M.joint B ∅ w * cond M.joint T B w) =
      cond M.joint T ∅ x from by
    simpa only [union_empty] using Auxiliary13.total_set M.joint htb.symm
      (disjoint_empty_right B) x (fun _ _ => Auxiliary13.joint_pos M _ _)]
  exact mul_comm _ _

private lemma weight_obs (hta : Disjoint T A) (htb : Disjoint T B)
    (hab : Disjoint A B) (hs : DSep G A B ∅ ∨ DSep G T B A)
    (x : ∀ i, V i) :
    weight M T A B x = cond M.joint T ∅ x * cond M.joint A T x := by
  have e : (∑ z ∈ off B x, cond M.joint B ∅ z * cond M.joint T (A ∪ B) z) =
      cond M.joint T A x := by
    rcases hs with hs | hs
    · have drop (z) : cond M.joint B A z = cond M.joint B ∅ z := by
        simpa only [union_empty] using
          Auxiliary13.markov M dc hG hab.symm (by simp) (by simp) hs.symm z
      have tot := Auxiliary13.total_set M.joint htb.symm hab.symm x
        (fun _ _ => Auxiliary13.joint_pos M _ _)
      simpa only [drop, union_comm B A] using tot
    · have drop (z) : cond M.joint T (A ∪ B) z = cond M.joint T A z := by
        rw [union_comm]
        exact Auxiliary13.markov M dc hG htb hta hab.symm hs z
      calc
        _ = (∑ z ∈ off B x, cond M.joint B ∅ z) * cond M.joint T A x := by
          rw [Finset.sum_mul]
          exact sum_congr rfl fun z hz => by
            rw [drop, cond_fixed M hz (disjoint_union_right.mpr ⟨htb.symm, hab.symm⟩)]
        _ = _ := by rw [Auxiliary13.normalized M (by simp), one_mul]
  rw [weight_eq M hab, e]
  have c₁ := Auxiliary13.chain M.joint T A ∅ x (Auxiliary13.joint_pos M _ _)
  have c₂ := Auxiliary13.chain M.joint A T ∅ x (Auxiliary13.joint_pos M _ _)
  rw [union_comm T A] at c₁
  simpa only [union_empty] using c₁.symm.trans c₂

private lemma average_obs (hta : Disjoint T A) (htb : Disjoint T B)
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hab : Disjoint A B)
    (hs : DSep G A Y T ∨ DSep G A B ∅ ∨ DSep G T B A) (x : ∀ i, V i) :
    average M T Y A B x = cond M.joint Y T x := by
  rcases hs with hs | hs
  · apply average_const
    intro z hz
    rw [union_comm, Auxiliary13.markov M dc hG hya hyt hta.symm hs.symm]
    exact cond_fixed M hz (disjoint_union_right.mpr ⟨hya.symm, hta.symm⟩)
  · rw [average_scaled M hta.symm hta.symm (weight_obs M dc hG hta htb hab hs)]
    simpa only [union_comm A T] using Auxiliary13.total_set M.joint hya.symm hta.symm
      x (fun _ _ => Auxiliary13.joint_pos M _ _)
end SetRatio

section Base
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private lemma eval_ratio (R : Fin 4 → Finset (Fin n)) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = ratio M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_div, SetFormula.eval_sum,
    SetFormula.eval_mul, SetFormula.eval_prob, biUnion_insert, singleton_biUnion,
    biUnion_empty, union_empty, ratio, raw, mass, off, mul_assoc]

include dc hG in
private lemma base_case (hr : Binding R t y) (hc : C.HoldsSets G R) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  have hty : Disjoint ({t} : Finset (Fin n)) {y} := by
    simpa only [hr.treatment, hr.outcome] using hr.disjoint 0 1 (by decide)
  have hta : Disjoint {t} (R 2) := by
    simpa only [hr.treatment] using hr.disjoint 0 2 (by decide)
  have htb : Disjoint {t} (R 3) := by
    simpa only [hr.treatment] using hr.disjoint 0 3 (by decide)
  have hya : Disjoint {y} (R 2) := by
    simpa only [hr.outcome] using hr.disjoint 1 2 (by decide)
  have hyb : Disjoint {y} (R 3) := by
    simpa only [hr.outcome] using hr.disjoint 1 3 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  rw [eval_ratio, hr.treatment, hr.outcome,
    reduce_ratio M hab htb.symm hyb.symm
      (disjoint_union_right.mpr ⟨hty.symm, disjoint_union_right.mpr ⟨hya, hyb⟩⟩)]
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty, hr.treatment, hr.outcome, mem_singleton, exists_eq_left] at hc
  rcases hc with ⟨hs, ho⟩ | ⟨hs, hn, he⟩
  · rw [average_obs M dc hG hta htb hty.symm hya hab ho, M.effect_eq_cond hG]
    simpa only [union_empty] using
      Auxiliary13.observe M dc hG hty.symm (by simp) (by simp) hs.symm x
  · rw [average_scaled M hta.symm (disjoint_empty_right _) (weight_adj M dc hG hta htb hab hs)]
    exact Auxiliary13.adjust M dc hG hty.symm hya hta hn he.symm x
end Base

/-- Sufficiency of the unpruned set criterion, including empty summed sets. -/
theorem sufficient_core : Formula.SetSufficient F C.sets := by
  intro dc n G hG R t y hR hc card M x
  exact base_case M (dc n card) hG hR hc x

section RemovalAlgebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
variable {T Y A B S : Finset ι}
include dc hG

private lemma inner_remove_A
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hts : Disjoint T S) (hya : Disjoint Y A) (hys : Disjoint Y S)
    (hab : Disjoint A B) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hd : (DSep G T S (A ∪ B) ∧ DSep G T S A) ∨
      (DSep G T S (A ∪ B) ∧ DSep G Y S (T ∪ A)) ∨
      (DSep G B S A ∧ DSep G Y S (T ∪ A)) ∨
      (DSep G B S A ∧ DSep G B S (T ∪ A))) (x : ∀ i, V i) :
    (∑ z ∈ off S x, cond M.joint S A z *
      (cond M.joint T (S ∪ (A ∪ B)) z * cond M.joint Y (S ∪ (T ∪ A)) z)) =
      cond M.joint T (A ∪ B) x * cond M.joint Y (T ∪ A) x := by
  have hsab := disjoint_union_right.mpr ⟨hsa, hsb⟩
  have hsta := disjoint_union_right.mpr ⟨hts.symm, hsa⟩
  have htab := disjoint_union_right.mpr ⟨hta, htb⟩
  have collapseY (hh : DSep G T S A ∨ DSep G Y S (A ∪ T)) :
      (∑ z ∈ off S x, cond M.joint S A z * cond M.joint Y (S ∪ (T ∪ A)) z) =
        cond M.joint Y (T ∪ A) x := by
    simpa only [union_comm A T] using
      Auxiliary13.collapse M dc hG hsa hts.symm hta.symm hys.symm
        (disjoint_union_right.mpr ⟨hya, hty.symm⟩) hh x
  rcases hd with ⟨hd, hy⟩ | ⟨hd, hy⟩ | ⟨hb, hy⟩ | ⟨hb, hbt⟩
  · have drop (z) := Auxiliary13.markov M dc hG hts htab hsab hd z
    have fixed (z) (hz : z ∈ off S x) := cond_fixed M hz
      (disjoint_union_right.mpr ⟨hts.symm, hsab⟩)
    calc
      _ = cond M.joint T (A ∪ B) x *
          (∑ z ∈ off S x, cond M.joint S A z * cond M.joint Y (S ∪ (T ∪ A)) z) := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun z hz => by rw [drop z, fixed z hz]; ring
      _ = _ := by rw [collapseY (Or.inl hy)]
  · have drop (z) := Auxiliary13.markov M dc hG hts htab hsab hd z
    have fixed (z) (hz : z ∈ off S x) := cond_fixed M hz
      (disjoint_union_right.mpr ⟨hts.symm, hsab⟩)
    calc
      _ = cond M.joint T (A ∪ B) x *
          (∑ z ∈ off S x, cond M.joint S A z * cond M.joint Y (S ∪ (T ∪ A)) z) := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun z hz => by rw [drop z, fixed z hz]; ring
      _ = _ := by rw [collapseY (Or.inr (by simpa [union_comm] using hy))]
  · have drop (z) := Auxiliary13.markov M dc hG hys
      (disjoint_union_right.mpr ⟨hty.symm, hya⟩) hsta hy z
    have fixed (z) (hz : z ∈ off S x) := cond_fixed M hz
      (disjoint_union_right.mpr ⟨hys.symm, hsta⟩)
    calc
      _ = (∑ z ∈ off S x, cond M.joint S A z * cond M.joint T (S ∪ (A ∪ B)) z) *
          cond M.joint Y (T ∪ A) x := by
        rw [Finset.sum_mul]
        exact sum_congr rfl fun z hz => by rw [drop z, fixed z hz]; ring
      _ = _ := by
        rw [Auxiliary13.collapse M dc hG hsa hsb hab hts.symm htab
          (Or.inl hb) x]
  · have bayes (z : ∀ i, V i) :
        cond M.joint S A z * cond M.joint T (S ∪ (A ∪ B)) z =
          cond M.joint T (A ∪ B) z * cond M.joint S (T ∪ A) z := by
      have hs (z) : cond M.joint S (A ∪ B) z = cond M.joint S A z := by
        rw [union_comm]
        exact Auxiliary13.markov M dc hG hsb hsa hab.symm hb.symm z
      have hs' (z) : cond M.joint S (T ∪ (A ∪ B)) z = cond M.joint S (T ∪ A) z := by
        rw [show T ∪ (A ∪ B) = B ∪ (T ∪ A) by ac_rfl]
        exact Auxiliary13.markov M dc hG hsb hsta
          (disjoint_union_right.mpr ⟨htb.symm, hab.symm⟩) hbt.symm z
      have c₁ := Auxiliary13.chain M.joint T S (A ∪ B) z (Auxiliary13.joint_pos M _ _)
      have c₂ := Auxiliary13.chain M.joint S T (A ∪ B) z (Auxiliary13.joint_pos M _ _)
      rw [union_comm T S] at c₁
      rw [← hs z, ← hs' z]
      exact c₁.symm.trans c₂
    calc
      _ = cond M.joint T (A ∪ B) x *
          (∑ z ∈ off S x, cond M.joint S (T ∪ A) z * cond M.joint Y (S ∪ (T ∪ A)) z) := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun z hz => by
          rw [← mul_assoc, bayes z, cond_fixed M hz
            (disjoint_union_right.mpr ⟨hts.symm, hsab⟩), mul_assoc]
      _ = _ := by rw [Auxiliary13.total_set M.joint hys.symm hsta x
          (fun _ _ => Auxiliary13.joint_pos M _ _)]

private lemma raw_remove_A
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hts : Disjoint T S) (hya : Disjoint Y A) (hys : Disjoint Y S)
    (hab : Disjoint A B) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hd : (DSep G T S (A ∪ B) ∧ DSep G T S A) ∨
      (DSep G T S (A ∪ B) ∧ DSep G Y S (T ∪ A)) ∨
      (DSep G B S A ∧ DSep G Y S (T ∪ A)) ∨
      (DSep G B S A ∧ DSep G B S (T ∪ A))) (x : ∀ i, V i) :
    raw M T Y (S ∪ A) B x = raw M T Y A B x := by
  unfold raw mass
  rw [union_assoc S A B, Auxiliary13.split_sum (disjoint_union_right.mpr ⟨hsa, hsb⟩)]
  refine sum_congr rfl fun z _ => ?_
  have hi := inner_remove_A M dc hG hty hta htb hts hya hys hab hsa hsb hd z
  calc
    _ = cond M.joint A ∅ z * (cond M.joint B ∅ z *
        (∑ w ∈ off S z, cond M.joint S A w *
          (cond M.joint T (S ∪ (A ∪ B)) w * cond M.joint Y (S ∪ (T ∪ A)) w))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun w hw => ?_
      rw [Auxiliary13.chain M.joint S A ∅ w (Auxiliary13.joint_pos M _ _),
        union_empty, cond_fixed (Y := A) (K := ∅) M hw (by simpa using hsa),
        cond_fixed (Y := B) (K := ∅) M hw (by simpa using hsb), union_left_comm T S A]
      ring
    _ = _ := by rw [hi]; ring

private lemma raw_remove_B
    (htb : Disjoint T B) (hta : Disjoint T A) (hts : Disjoint T S)
    (hab : Disjoint A B) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hsy : Disjoint S Y)
    (hd : DSep G T S (A ∪ B) ∨ DSep G A S B) (x : ∀ i, V i) :
    raw M T Y A (S ∪ B) x = raw M T Y A B x := by
  have hi (z) : (∑ w ∈ off S z, cond M.joint S B w *
      cond M.joint T (S ∪ (B ∪ A)) w) = cond M.joint T (B ∪ A) z := by
    apply Auxiliary13.collapse M dc hG hsb hsa hab.symm hts.symm
      (disjoint_union_right.mpr ⟨htb, hta⟩)
    rcases hd with hd | hd
    · exact Or.inr (by simpa only [union_comm A B] using hd)
    · exact Or.inl hd
  unfold raw mass
  rw [show A ∪ (S ∪ B) = S ∪ (A ∪ B) by ac_rfl,
    Auxiliary13.split_sum (disjoint_union_right.mpr ⟨hsa, hsb⟩)]
  refine sum_congr rfl fun z _ => ?_
  calc
    _ = cond M.joint A ∅ z * ((∑ w ∈ off S z, cond M.joint S B w *
        cond M.joint T (S ∪ (B ∪ A)) w) * cond M.joint B ∅ z) *
          cond M.joint Y (T ∪ A) z := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine sum_congr rfl fun w hw => ?_
      rw [Auxiliary13.chain M.joint S B ∅ w (Auxiliary13.joint_pos M _ _),
        union_empty, cond_fixed (Y := A) (K := ∅) M hw (by simpa using hsa),
        cond_fixed (Y := B) (K := ∅) M hw (by simpa using hsb),
        cond_fixed (Y := Y) (K := T ∪ A) M hw (disjoint_union_right.mpr
          ⟨hsy, disjoint_union_right.mpr ⟨hts.symm, hsa⟩⟩)]
      rw [show S ∪ (A ∪ B) = S ∪ (B ∪ A) by ac_rfl]
      ring
    _ = _ := by rw [hi, union_comm B A]; ring

end RemovalAlgebra

section Normalization
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B A' B' : Finset ι}

private lemma ratio_normalized (hy : Disjoint Y (A ∪ B)) (x : ∀ i, V i) :
    ratio M T Y A B x = raw M T Y A B x / (∑ z ∈ off Y x, raw M T Y A B z) := by
  unfold ratio raw
  rw [union_comm Y (A ∪ B), Auxiliary13.split_sum hy.symm]

private lemma ratio_of_raw (hy : Disjoint Y (A ∪ B))
    (hy' : Disjoint Y (A' ∪ B'))
    (he : ∀ x, raw M T Y A B x = raw M T Y A' B' x) (x : ∀ i, V i) :
    ratio M T Y A B x = ratio M T Y A' B' x := by
  rw [ratio_normalized M hy, ratio_normalized M hy', he]
  congr 1
  exact sum_congr rfl fun z _ => he z
end Normalization

section BoundRemovals
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

include dc hG in
lemma removal_value (hr : Binding R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (hd : (D i).HoldsSets G (isolateRole R i v))
    (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  let P := remove R i v
  have hp : Binding P t y := Auxiliary13.binding_remove hr i v
  have hs : ∀ j, Disjoint {v} (P j) := Auxiliary13.isolated_disjoint hr hv
  have orig (j : Fin 4) (hj : j ≠ i.succ.succ) : R j = P j := by
    unfold P remove
    rw [Function.update_of_ne hj]
  have restore : R i.succ.succ = {v} ∪ P i.succ.succ := by
    unfold P remove
    rw [Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  have hty := hp.disjoint 0 1 (by decide)
  have hta := hp.disjoint 0 2 (by decide)
  have htb := hp.disjoint 0 3 (by decide)
  have hya := hp.disjoint 1 2 (by decide)
  have hyb := hp.disjoint 1 3 (by decide)
  have hab := hp.disjoint 2 3 (by decide)
  have hn := Auxiliary13.treatment_ne i
  have hny := Auxiliary13.outcome_ne i
  rw [eval_ratio, eval_ratio, orig 0 hn, orig 1 hny]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · change R 2 = {v} ∪ P 2 at restore
    rw [restore, orig 3 (by decide)]
    apply ratio_of_raw M
      (disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨(hs 1).symm, hya⟩, hyb⟩)
      (disjoint_union_right.mpr ⟨hya, hyb⟩)
    intro z
    apply raw_remove_A M dc hG hty hta htb (hs 0).symm hya (hs 1).symm hab (hs 2) (hs 3)
    simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    have hd' :
        (DSep G (P 0) {v} (P 3 ∪ P 2) ∧ DSep G (P 0) {v} (P 2)) ∨
        (DSep G (P 0) {v} (P 3 ∪ P 2) ∧ DSep G (P 1) {v} (P 2 ∪ P 0)) ∨
        (DSep G (P 3) {v} (P 2) ∧ DSep G (P 1) {v} (P 2 ∪ P 0)) ∨
        (DSep G (P 3) {v} (P 2) ∧ DSep G (P 3) {v} (P 2 ∪ P 0)) := hd
    simpa only [union_comm (P 3) (P 2), union_comm (P 2) (P 0)] using hd' 
  · change R 3 = {v} ∪ P 3 at restore
    rw [restore, orig 2 (by decide)]
    apply ratio_of_raw M
      (disjoint_union_right.mpr ⟨hya, disjoint_union_right.mpr ⟨(hs 1).symm, hyb⟩⟩)
      (disjoint_union_right.mpr ⟨hya, hyb⟩)
    intro z
    apply raw_remove_B M dc hG htb hta (hs 0).symm hab (hs 2) (hs 3) (hs 1)
    simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
    exact hd
end BoundRemovals

/-- The original criterion remains sufficient after all permitted removals. -/
theorem sufficient_pruned_core : Formula.SetSufficient F (C.pruned D) := by
  intro dc n G hG R t y hr hc card M x
  induction hc with
  | base R hc => exact base_case M (dc n card) hG hr hc x
  | step R i v hv hd _ ih =>
    rw [removal_value M (dc n card) hG hr i v hv hd]
    exact ih (Auxiliary13.binding_remove hr i v)

section Steps
variable {n : ℕ} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private lemma binding_sub {P : Fin 4 → Finset (Fin n)} (hR : Binding R t y)
    (ht : P 0 = R 0) (hy : P 1 = R 1) (hs : ∀ i, P i ⊆ R i) : Binding P t y where
  treatment := ht.trans hR.treatment
  outcome := hy.trans hR.outcome
  disjoint i j hij := disjoint_of_subset_left (hs i)
    (disjoint_of_subset_right (hs j) (hR.disjoint i j hij))

private lemma regroup_one (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], []] R = ![R 0, R 1, R 2, ∅] := by
  funext j
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
  rcases hj with rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]

private lemma regroup_none (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [], []] R = ![R 0, R 1, ∅, ∅] := by
  funext j
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
  rcases hj with rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]

private lemma binding_one (hR : Binding R t y) : Binding ![R 0, R 1, R 2, ∅] t y := by
  apply binding_sub (P := ![R 0, R 1, R 2, ∅]) hR rfl rfl
  intro j
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
  rcases hj with rfl | rfl | rfl | rfl <;> simp

private lemma binding_none (hR : Binding R t y) : Binding ![R 0, R 1, ∅, ∅] t y := by
  apply binding_sub (P := ![R 0, R 1, ∅, ∅]) hR rfl rfl
  intro j
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
  rcases hj with rfl | rfl | rfl | rfl <;> simp

end Steps

theorem sufficient_step2 : Formula.SetSufficient F
    (GraphCond.viaWhole W_2 ![[0], [1], [2], []] H_2) := by
  intro dc n G hG R t y hr hc card M x
  obtain ⟨hw, hc⟩ := hc
  rw [regroup_one] at hc
  change Auxiliary13.H n G ![R 0, R 1, R 2, ∅] at hc
  have hv := Auxiliary13.sufficient dc n G hG _ t y (binding_one hr) hc card M x
  rw [Auxiliary13.eval_average] at hv
  change Auxiliary13.average M (R 0) (R 1) (R 2) ∅ x = M.effect t y x at hv
  rw [Auxiliary13.average_swap, Auxiliary13.average_empty] at hv
  have hta := hr.disjoint 0 2 (by decide)
  have htb := hr.disjoint 0 3 (by decide)
  have hty := hr.disjoint 0 1 (by decide)
  have hya := hr.disjoint 1 2 (by decide)
  have hyb := hr.disjoint 1 3 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hw
  rw [eval_ratio, reduce_ratio M hab htb.symm hyb.symm
    (disjoint_union_right.mpr ⟨hty.symm, disjoint_union_right.mpr ⟨hya, hyb⟩⟩),
    average_scaled M hta.symm (disjoint_empty_right _)
      (weight_adj M (dc n card) hG hta htb hab hw)]
  exact hv

theorem sufficient_step3 : Formula.SetSufficient F
    (GraphCond.viaWhole W_3 ![[0], [1], [], []] H_3) := by
  intro dc n G hG R t y hr hc card M x
  obtain ⟨hw, hc⟩ := hc
  rw [regroup_none] at hc
  change Auxiliary13.H n G ![R 0, R 1, ∅, ∅] at hc
  have hv := Auxiliary13.sufficient dc n G hG _ t y (binding_none hr) hc card M x
  rw [Auxiliary13.eval_average] at hv
  change Auxiliary13.average M (R 0) (R 1) ∅ ∅ x = M.effect t y x at hv
  rw [Auxiliary13.average_empty] at hv
  simp only [off_empty, sum_singleton, union_empty] at hv
  have he : cond M.joint ∅ ∅ x = 1 := by
    rw [cond, empty_union, div_self (Auxiliary13.joint_pos M _ _).ne']
  rw [he, one_mul] at hv
  have hta := hr.disjoint 0 2 (by decide)
  have htb := hr.disjoint 0 3 (by decide)
  have hty := hr.disjoint 0 1 (by decide)
  have hya := hr.disjoint 1 2 (by decide)
  have hyb := hr.disjoint 1 3 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  simp only [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hw
  rw [eval_ratio, reduce_ratio M hab htb.symm hyb.symm
    (disjoint_union_right.mpr ⟨hty.symm, disjoint_union_right.mpr ⟨hya, hyb⟩⟩),
    average_obs M (dc n card) hG hta htb hty.symm hya hab (Or.inr hw)]
  exact hv

/-- Combine the interventional branches with the outer removal induction. -/
theorem sufficient_of_interventional_steps
    (h₁ : Formula.SetSufficient F
      (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] H_1))
    (h₄ : Formula.SetSufficient F
      (GraphCond.via 1 W_4 ![[0], [1], [2], [3], [4]] H_4)) :
    Formula.SetSufficient F H := by
  intro dc n G hG R t y hr hc card M x
  unfold H at hc
  induction hc with
  | base R hc =>
    rcases hc with hc | hc | hc | hc | hc
    · exact sufficient_core dc n G hG R t y hr hc card M x
    · exact h₁ dc n G hG R t y hr hc card M x
    · exact sufficient_step2 dc n G hG R t y hr hc card M x
    · exact sufficient_step3 dc n G hG R t y hr hc card M x
    · exact h₄ dc n G hG R t y hr hc card M x
  | step R i v hv hd _ ih =>
    rw [removal_value M (dc n card) hG hr i v hv hd]
    exact ih (Auxiliary13.binding_remove hr i v)

/-- The observational ratio used by the first step. -/
def jointFormula : Formula (Fin 4) :=
  .div
    (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅)
      (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3})))))
    (.sum {1, 2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅)
      (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3})))))

section RemainingSteps
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

include dc hG in
lemma step1_value (hr : Binding R t y) (hw : W_1.HoldsSets G R) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (jointFormula.bindSets R).eval M.joint x := by
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hw
  have drop (z) : cond M.joint (R 1) (R 0 ∪ (R 2 ∪ R 3)) z =
      cond M.joint (R 1) (R 0 ∪ R 2) z := by
    rw [show R 0 ∪ (R 2 ∪ R 3) = R 3 ∪ (R 2 ∪ R 0) by ac_rfl]
    have e := Auxiliary13.markov M dc hG (hr.disjoint 1 3 (by decide))
      (disjoint_union_right.mpr ⟨hr.disjoint 1 2 (by decide), hr.disjoint 1 0 (by decide)⟩)
      (disjoint_union_right.mpr ⟨hr.disjoint 3 2 (by decide), hr.disjoint 3 0 (by decide)⟩)
      hw z
    simpa only [union_comm (R 2) (R 0)] using e
  simp only [F, jointFormula, Formula.bindSets, SetFormula.eval_div,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob,
    biUnion_insert, singleton_biUnion, biUnion_empty, drop]

end RemainingSteps

/-- The branches whose sufficiency has been established here. -/
def availableCondition : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_2 ![[0], [1], [2], []] H_2)
      (GraphCond.viaWhole W_3 ![[0], [1], [], []] H_3))) D

/-- Sufficiency for the base criterion and steps 2 and 3, after removals. -/
theorem sufficient_available : Formula.SetSufficient F availableCondition := by
  intro dc n G hG R t y hr hc card M x
  unfold availableCondition at hc
  induction hc with
  | base R hc =>
    rcases hc with hc | hc | hc
    · exact sufficient_core dc n G hG R t y hr hc card M x
    · exact sufficient_step2 dc n G hG R t y hr hc card M x
    · exact sufficient_step3 dc n G hG R t y hr hc card M x
  | step R i v hv hd _ ih =>
    rw [removal_value M (dc n card) hG hr i v hv hd]
    exact ih (Auxiliary13.binding_remove hr i v)

/-- The first branch needs only the remaining proof for its joint ratio. -/
theorem sufficient_step1_of_joint (hj : Formula.SetSufficient jointFormula H_1) :
    Formula.SetSufficient F (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] H_1) := by
  intro dc n G hG R t y hr hc card M x
  obtain ⟨hw, hc⟩ := hc
  rw [Auxiliary13.regroup_id] at hc
  rw [step1_value M (dc n card) hG hr hw]
  exact hj dc n G hG R t y hr hc card M x

namespace Auxiliary26

/-- The shape: ((sum_{a, b} P(a) P(b) P(t | a, b) P(y | a, b, t))) / ((sum_{a, b, y} P(a) P(b) P(t | a, b) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.div (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3}))))) (.sum {1, 2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: false. -/
def C : Crit 4 := .ff

/-- When a variable `C` may be removed, from A: (({T, Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); from B: (({T, Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [0, 1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the ratio with P(t, y | c, d, do(a, b)) in the place of P(t, y | a, b, c, d): ({A, B} ⊥ {T, Y} | {C, D} in G[under A,B]). -/
def W_1 : Crit 6 := (.dsep ⟨[], [2, 3]⟩ [2, 3] [0, 1] [4, 5])

/-- Its criterion: false. -/
def C_1 : Crit 6 := .ff

/-- Its removals: false; false; (({T, Y} ⊥ {E} | {A, B, C, D} in G[bar A,B]) ∨ (for some part F of B: (({E} ⊥ {A} | {C} in G[under A]) ∧ ¬(F ∈ An(C) in G[bar A]) ∧ ({E} ⊥ {B, F} | {C, A} in G[bar A,F]) ∧ ({E} ⊥ {D} | {C, A, B, F} in G[bar A,B,F])))); (({T, Y} ⊥ {E} | {A, B, C, D} in G[bar A,B]) ∨ (for some part F of A: (({E} ⊥ {B} | {D} in G[under B]) ∧ ¬(F ∈ An(D) in G[bar B]) ∧ ({E} ⊥ {A, F} | {D, B} in G[bar B,F]) ∧ ({E} ⊥ {C} | {D, B, A, F} in G[bar B,A,F])))). -/
def D_1 : Fin 4 → GraphCond 7 := ![(Crit.sets (.ff : Crit 7)),
  (Crit.sets (.ff : Crit 7)),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 3], []⟩ [0, 1] [6] [2, 3, 4, 5]) : Crit 7))
    (GraphCond.somePart 1 (.and (.dsep ⟨[], [2]⟩ [6] [2] [4]) (.and (.not (.anc ⟨[2], []⟩ 7 4)) (.and (.dsep ⟨[2, 7], []⟩ [6] [3, 7] [4, 2]) (.dsep ⟨[2, 3, 7], []⟩ [6] [5] [4, 2, 3, 7])))))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 3], []⟩ [0, 1] [6] [2, 3, 4, 5]) : Crit 7))
    (GraphCond.somePart 0 (.and (.dsep ⟨[], [3]⟩ [6] [3] [5]) (.and (.not (.anc ⟨[3], []⟩ 7 5)) (.and (.dsep ⟨[3, 7], []⟩ [6] [2, 7] [5, 3]) (.dsep ⟨[3, 2, 7], []⟩ [6] [4] [5, 3, 2, 7]))))))]

/-- A step to the same ratio, with the parts of a and b: true. -/
def W_1_1 : Crit 8 := .tt

/-- Its criterion: false. -/
def C_1_1 : Crit 8 := .ff

/-- Its removals: false; false; false; false; false; false. -/
def D_1_1 : Fin 6 → Crit 9 := ![.ff, .ff, .ff, .ff, .ff, .ff]

/-- A step to P(y | c, d, do(a, b, t)) averaged over P(a, c) P(b, d): (({T} ⊥ {Y} | {A, B, C, D, E, F, G, H} in G[bar A,B,E,F; under T]) ∧ ({T} ⊥ {A, B, C, D} | {E, F, G, H} in G[bar A,B,E,F]) ∧ ({Y} ⊥ {E, F, G, H} | {A, B, C, D, T} in G[bar A,B,E,F,T]) ∧ ({A, C} ⊥ {E, G} | {} in G) ∧ ({B, D} ⊥ {F, H} | {} in G)). -/
def W_1_1_1 : Crit 10 := (.and (.dsep ⟨[2, 3, 6, 7], [0]⟩ [0] [1] [2, 3, 4, 5, 6, 7, 8, 9]) (.and (.dsep ⟨[2, 3, 6, 7], []⟩ [0] [2, 3, 4, 5] [6, 7, 8, 9]) (.and (.dsep ⟨[2, 3, 6, 7, 0], []⟩ [1] [6, 7, 8, 9] [2, 3, 4, 5, 0]) (.and (.dsep ⟨[], []⟩ [2, 4] [6, 8] []) (.dsep ⟨[], []⟩ [3, 5] [7, 9] [])))))

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G) ∧ ¬(C ∈ An(C) in G) ∧ ¬(D ∈ An(D) in G)). -/
def C_1_1_1 : Crit 6 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.not (.anc ⟨[], []⟩ 3 3)) (.and (.not (.anc ⟨[], []⟩ 4 4)) (.not (.anc ⟨[], []⟩ 5 5)))))

/-- Its removals: (({Y} ⊥ {E} | {T, A, B, C, D} in G[bar A,B,T]) ∨ ((¬(E ∈ An(C) in G) ∧ ¬(E ∈ An(D) in G)) ∧ ({Y} ⊥ {E} | {T, A, B, C, D} in G[bar A,B,T,E]))); (({Y} ⊥ {E} | {T, A, B, C, D} in G[bar A,B,T]) ∨ ((¬(E ∈ An(C) in G) ∧ ¬(E ∈ An(D) in G)) ∧ ({Y} ⊥ {E} | {T, A, B, C, D} in G[bar A,B,T,E]))); (({Y} ⊥ {E} | {T, A, B, C, D} in G[bar A,B,T]) ∨ (for some part F of B: (({E} ⊥ {A} | {C} in G[under A]) ∧ ¬(F ∈ An(C) in G[bar A]) ∧ ({E} ⊥ {B, F} | {C, A} in G[bar A,F]) ∧ ((¬(T ∈ An(C) in G[bar A,B,F]) ∧ ({E} ⊥ {T} | {C, A, B, F} in G[bar A,B,F,T])) ∨ ({E} ⊥ {T} | {C, A, B, F} in G[bar A,B,F])) ∧ ({E} ⊥ {D} | {C, A, B, F, T} in G[bar A,B,F,T])))); (({Y} ⊥ {E} | {T, A, B, C, D} in G[bar A,B,T]) ∨ (for some part F of A: (({E} ⊥ {B} | {D} in G[under B]) ∧ ¬(F ∈ An(D) in G[bar B]) ∧ ({E} ⊥ {A, F} | {D, B} in G[bar B,F]) ∧ ((¬(T ∈ An(D) in G[bar B,A,F]) ∧ ({E} ⊥ {T} | {D, B, A, F} in G[bar B,A,F,T])) ∨ ({E} ⊥ {T} | {D, B, A, F} in G[bar B,A,F])) ∧ ({E} ⊥ {C} | {D, B, A, F, T} in G[bar B,A,F,T])))). -/
def D_1_1_1 : Fin 4 → GraphCond 7 := ![(GraphCond.or (Crit.sets ((.dsep ⟨[2, 3, 0], []⟩ [1] [6] [0, 2, 3, 4, 5]) : Crit 7))
    (Crit.sets ((.and (.and (.not (.anc ⟨[], []⟩ 6 4)) (.not (.anc ⟨[], []⟩ 6 5))) (.dsep ⟨[2, 3, 0, 6], []⟩ [1] [6] [0, 2, 3, 4, 5])) : Crit 7))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 3, 0], []⟩ [1] [6] [0, 2, 3, 4, 5]) : Crit 7))
    (Crit.sets ((.and (.and (.not (.anc ⟨[], []⟩ 6 4)) (.not (.anc ⟨[], []⟩ 6 5))) (.dsep ⟨[2, 3, 0, 6], []⟩ [1] [6] [0, 2, 3, 4, 5])) : Crit 7))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 3, 0], []⟩ [1] [6] [0, 2, 3, 4, 5]) : Crit 7))
    (GraphCond.somePart 1 (.and (.dsep ⟨[], [2]⟩ [6] [2] [4]) (.and (.not (.anc ⟨[2], []⟩ 7 4)) (.and (.dsep ⟨[2, 7], []⟩ [6] [3, 7] [4, 2]) (.and (.or (.and (.not (.anc ⟨[2, 3, 7], []⟩ 0 4)) (.dsep ⟨[2, 3, 7, 0], []⟩ [6] [0] [4, 2, 3, 7])) (.dsep ⟨[2, 3, 7], []⟩ [6] [0] [4, 2, 3, 7])) (.dsep ⟨[2, 3, 7, 0], []⟩ [6] [5] [4, 2, 3, 7, 0]))))))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 3, 0], []⟩ [1] [6] [0, 2, 3, 4, 5]) : Crit 7))
    (GraphCond.somePart 0 (.and (.dsep ⟨[], [3]⟩ [6] [3] [5]) (.and (.not (.anc ⟨[3], []⟩ 7 5)) (.and (.dsep ⟨[3, 7], []⟩ [6] [2, 7] [5, 3]) (.and (.or (.and (.not (.anc ⟨[3, 2, 7], []⟩ 0 5)) (.dsep ⟨[3, 2, 7, 0], []⟩ [6] [0] [5, 3, 2, 7])) (.dsep ⟨[3, 2, 7], []⟩ [6] [0] [5, 3, 2, 7])) (.dsep ⟨[3, 2, 7, 0], []⟩ [6] [4] [5, 3, 2, 7, 0])))))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_1_1 : GraphCond 8 := GraphCond.Pruned
  (GraphCond.or C_1_1.sets
    (GraphCond.viaTwo 2 3 W_1_1_1 ![[0], [1], [2, 6], [3, 7], [4], [5]] (GraphCond.PrunedBy C_1_1_1.sets D_1_1_1))) D_1_1

/-- After removals, the criterion or one of the steps holds. -/
def H_1 : GraphCond 6 := GraphCond.PrunedBy
  (GraphCond.or C_1.sets
    (GraphCond.viaTwo 0 1 W_1_1 ![[0], [1], [2], [3], [4], [5], [6], [7]] H_1_1)) D_1

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.viaTwo 0 1 W_1 ![[0], [1], [2], [3], [4], [5]] H_1)) D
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


end

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}
variable {A B C D E X U T Y : Finset ι}
variable (M : Model G V)

def value (X U A B C D : Finset ι) : Fn V :=
  av M (A ∪ C) ∅ (av M (B ∪ D) ∅ (act M (A ∪ B ∪ X) U (C ∪ D)))

theorem value_swap (X U A B C D : Finset ι)
    (h : Disjoint (A ∪ C) (B ∪ D)) :
    value M X U A B C D = value M X U B A D C := by
  unfold value
  rw [av_comm0 M h, union_comm A B, union_comm C D]

theorem value_context
    (he : Disjoint E (A ∪ (B ∪ (C ∪ (D ∪ (X ∪ U))))))
    (hb : Disjoint (B ∪ D) (A ∪ C))
    (hw : P M E (A ∪ C) = act M (A ∪ B ∪ X) E (C ∪ D)) :
    value M X U A B (C ∪ E) D = value M X U A B C D := by
  have ea : A ∪ (C ∪ E) = (A ∪ C) ∪ E := by ac_rfl
  have ec : (C ∪ E) ∪ D = E ∪ (C ∪ D) := by ac_rfl
  have h := he
  simp only [disjoint_union_right] at h
  unfold value
  rw [ea, ec, av_split0 M (jd h.1.symm h.2.2.1.symm),
    av_comm M (A := E) (B := B ∪ D) (S := ∅) (Z := A ∪ C)
      (de (dj h.2.1 h.2.2.2.1)) (by simpa using jd (dj h.2.1.symm (disjoint_union_left.mp hb).1) (dj h.2.2.2.1.symm (disjoint_union_left.mp hb).2)),
    av_act M (dj (dj h.1 h.2.1) h.2.2.2.2.1) (dj h.2.2.2.2.2 (dj h.2.2.1 h.2.2.2.1)) hw]

theorem value_action
    (he : Disjoint E (A ∪ (B ∪ (C ∪ (D ∪ (X ∪ U))))))
    (hk : act M ((A ∪ E) ∪ B ∪ X) U (C ∪ D) = act M (A ∪ B ∪ X) U (C ∪ D)) :
    value M X U (A ∪ E) B C D = value M X U A B C D := by
  have h := he
  simp only [disjoint_union_right] at h
  unfold value
  rw [hk, show (A ∪ E) ∪ C = (A ∪ C) ∪ E by ac_rfl,
    av_split0 M (jd h.1.symm h.2.2.1.symm),
    av_const M (dj h.1 h.2.2.1)
      (av_free M (de (dj h.2.1 h.2.2.2.1))
        (act_free M (dj (dj h.1 h.2.1) h.2.2.2.2.1)
          (dj h.2.2.2.2.2 (dj h.2.2.1 h.2.2.2.1))))]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem partWeight {F : Finset ι}
    (hEA : Disjoint E A) (hEB : Disjoint E B) (hEF : Disjoint E F)
    (hEC : Disjoint E C) (hED : Disjoint E D)
    (hAB : Disjoint A B) (hAF : Disjoint A F) (hAC : Disjoint A C)
    (hAD : Disjoint A D) (hBF : Disjoint B F) (hBC : Disjoint B C)
    (hBD : Disjoint B D) (hFC : Disjoint F C) (hFD : Disjoint F D)
    (hCD : Disjoint C D)
    (h₁ : DSep (under G A) E A C)
    (hn : ¬ ∃ i ∈ F, i ∈ ancestors (bar G A) C)
    (h₂ : DSep (bar G (A ∪ F)) E (B ∪ F) (C ∪ A))
    (h₃ : DSep (bar G (A ∪ B ∪ F)) E D (C ∪ A ∪ B ∪ F)) :
    P M E (A ∪ C) = act M (A ∪ B ∪ F) E (C ∪ D) := by
  have e₁ := exchange M dc hG h₁ hEA hEC hAC
  have e₂ := act_drop M dc hG hEA.symm hAF hAC hEF hEC hFC hn
    (by rw [union_comm F A]; exact sepFirst (A := F) (B := B) (by simpa only [union_comm B F, union_comm C A] using h₂))
  have s₂ : DSep (bar G (A ∪ F)) E B ((A ∪ F) ∪ C) := by
    exact sepPart h₂ subset_union_left (by intro i hi; simp only [mem_union] at hi ⊢; tauto)
      (by intro i hi; simp only [mem_union] at hi ⊢; tauto)
  have e₃ := irrelevant_action M dc hG (jd hEA.symm hEF.symm)
    (jd hAB hBF.symm) (jd hAC hFC) hEB hEC hBC s₂
  have e₄ := act_obs M dc hG (jd (jd hEA.symm hEB.symm) hEF.symm)
    (jd (jd hAD hBD) hFD) (jd (jd hAC hBC) hFC) hED hEC hCD.symm
    (by simpa only [show C ∪ A ∪ B ∪ F = (A ∪ B ∪ F) ∪ C by ac_rfl] using h₃)
  rw [union_comm D C] at e₄
  rw [e₁, ← e₂, union_comm F A, e₃, show (A ∪ F) ∪ B = A ∪ B ∪ F by ac_rfl, ← e₄]

end

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {A B C D E X U T S : Finset ι}
variable (M : Model G V)

theorem value_contextIgnore
    (he : Disjoint E (A ∪ (B ∪ (C ∪ (D ∪ (X ∪ U))))))
    (hk : act M (A ∪ B ∪ X) U (E ∪ (C ∪ D)) = act M (A ∪ B ∪ X) U (C ∪ D)) :
    value M X U A B (C ∪ E) D = value M X U A B C D := by
  have h := he
  simp only [disjoint_union_right] at h
  unfold value
  rw [show (C ∪ E) ∪ D = E ∪ (C ∪ D) by ac_rfl, hk,
    show A ∪ (C ∪ E) = (A ∪ C) ∪ E by ac_rfl,
    av_split0 M (jd h.1.symm h.2.2.1.symm),
    av_const M (dj h.1 h.2.2.1)
      (av_free M (de (dj h.2.1 h.2.2.2.1))
        (act_free M (dj (dj h.1 h.2.1) h.2.2.2.2.1)
          (dj h.2.2.2.2.2 (dj h.2.2.1 h.2.2.2.1))))]

private def randomized (A : Finset ι) (x : ∀ i, V i) : Model (bar G A) V where
  cpt i w := if i ∈ A then M.cpt i x else M.cpt i w
  local_ i w w' e := by
    by_cases h : i ∈ A
    · simp [h]
    · simp only [ite_eq_right h]
      exact M.local_ i w w' (by simpa [bar,h] using e)
  pos i w v := by split <;> exact M.pos _ _ _
  norm i w := by split <;> exact M.norm _ _

private theorem randomized_do (A X : Finset ι) (x z : ∀ i, V i) :
    (randomized M A x).doJoint (A ∪ X) z = M.doJoint (A ∪ X) z := by
  funext w
  unfold Model.doJoint
  split
  · apply prod_congr rfl
    intro i hi
    have hit : i ∉ A := fun h => (mem_sdiff.mp hi).2 (mem_union_left _ h)
    simp [randomized,hit]
  · rfl

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem action_free_subset
    (hAU : Disjoint A U) (hAX : Disjoint A X) (hAS : Disjoint A S)
    (hXU : Disjoint X U) (hXS : Disjoint X S) (hUS : Disjoint U S)
    (hs : DSep (bar G (A ∪ X)) U A (X ∪ S)) :
    Free A (act M (A ∪ X) U S) := by
  intro x z hz
  let N := randomized M A x
  have hk : Acyclic (bar G A) := by
    obtain ⟨r,hr⟩ := hG
    exact ⟨r,fun i j hj => hr i j (barSub G A i hj)⟩
  have cut : bar (bar (bar G A) X) (A \ ancestors (bar (bar G A) X) S) =
      bar G (A ∪ X) := by
    funext i
    by_cases ha : i ∈ A <;> by_cases hx : i ∈ X <;> simp [bar, ha, hx]
  have eq : act M (A ∪ X) U S = act N X U S := by
    funext w
    have e := dc.rule3 (bar G A) hk N X U A S w w (fun _ _ => rfl)
      hXU hAX.symm hXS hAU.symm hUS hAS (by rw [cut]; exact hs)
    rw [union_comm X A, randomized_do M A X x w] at e
    exact e
  rw [eq]
  exact act_free N hAX (dj hAU hAS) x z hz

end

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
private theorem bind_remove {k : ℕ} {R : Fin (k+2) → Finset (Fin n)}
    (h : Binding R t y) (i : Fin k) (v : Fin n) : Binding (remove R i v) t y := by
  have sub (j) : remove R i v j ⊆ R j := by
    unfold remove
    by_cases e : j = i.succ.succ
    · subst j; rw [Function.update_self]; exact sdiff_subset
    · rw [Function.update_of_ne e]
  constructor
  · rw [remove, Function.update_of_ne (Fin.succ_ne_zero _).symm, h.treatment]
  · rw [remove, Function.update_of_ne (show (1 : Fin (k+2)) ≠ i.succ.succ from fun e => Fin.succ_ne_zero i (Fin.succ_inj.mp e.symm)), h.outcome]
  · exact fun a b e => disjoint_of_subset_left (sub a)
      (disjoint_of_subset_right (sub b) (h.disjoint a b e))

private theorem empty_of_not_anc {S : Finset (Fin n)}
    (h : ¬ ∃ i ∈ S, i ∈ ancestors G S) : S = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  apply h
  refine ⟨i, hi, ?_⟩
  unfold ancestors
  induction Fintype.card (Fin n) with
  | zero => exact hi
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact mem_union_left _ ih

private theorem bind_split {k : ℕ} {Q : Fin (k + 2) → Finset (Fin n)}
    (h : Binding Q t y) (i : Fin k) {J : Finset (Fin n)} (hj : J ⊆ Q i.succ.succ) :
    Binding (isolateSet Q i J) t y := by
  let Q' := Function.update Q i.succ.succ (Q i.succ.succ \ J)
  have old (a : Fin (k+2)) : isolateSet Q i J a.castSucc = Q' a := by
    unfold isolateSet
    rw [Fin.snoc_castSucc]
  have new : isolateSet Q i J (Fin.last (k+2)) = J := by
    unfold isolateSet
    rw [Fin.snoc_last]
  have sub (a) : Q' a ⊆ Q a := by
    unfold Q'
    by_cases e : a = i.succ.succ
    · subst a; rw [Function.update_self]; exact sdiff_subset
    · rw [Function.update_of_ne e]
  have sep (a) : Disjoint (Q' a) J := by
    unfold Q'
    by_cases e : a = i.succ.succ
    · subst a; rw [Function.update_self]; exact sdiff_disjoint
    · rw [Function.update_of_ne e]
      exact disjoint_of_subset_right hj (h.disjoint _ _ e)
  constructor
  · refine (old 0).trans ?_
    unfold Q'
    rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, h.treatment]
  · refine (old 1).trans ?_
    unfold Q'
    rw [Function.update_of_ne (show (1 : Fin (k+2)) ≠ i.succ.succ from
      fun e => Fin.succ_ne_zero i (Fin.succ_inj.mp e.symm)), h.outcome]
  · intro a b
    refine Fin.lastCases ?_ (fun j => ?_) a
    · refine Fin.lastCases ?_ (fun l => ?_) b
      · exact fun h => (h rfl).elim
      · intro _
        rw [new, old]
        exact (sep l).symm
    · refine Fin.lastCases ?_ (fun l => ?_) b
      · intro _
        rw [new, old]
        exact sep j
      · intro he
        rw [old, old]
        exact disjoint_of_subset_left (sub j) (disjoint_of_subset_right (sub l)
          (h.disjoint j l (fun e => he (congrArg Fin.castSucc e))))

end

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n k : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)

private theorem bind_isolate {R : Fin (k+2) → Finset (Fin n)}
    (h : Binding R t y) {i : Fin k} {v : Fin n} (hv : v ∈ R i.succ.succ) :
    Binding (isolateRole R i v) t y :=
  bind_split h i (singleton_subset_iff.mpr hv)

include hG in
private theorem deep_base {R : Fin 6 → Finset (Fin n)}
    (hr : Binding R t y) (hc : C_1_1_1.HoldsSets G R) :
    value M {t} {y} (R 2) (R 3) (R 4) (R 5) = M.effect t y := by
  simp only [C_1_1_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_nil,
    biUnion_empty, bar_empty, under_empty] at hc
  rw [empty_of_not_anc hc.1, empty_of_not_anc hc.2.1,
    empty_of_not_anc hc.2.2.1, empty_of_not_anc hc.2.2.2]
  simp only [value, empty_union, av_empty]
  funext x
  exact (M.effect_eq_cond hG t y x).symm

end

noncomputable section
set_option maxHeartbeats 2000000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {A B C D E X U : Finset ι}
variable (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem value_action_rule
    (he : Disjoint E (A ∪ (B ∪ (C ∪ (D ∪ (X ∪ U))))))
    (hiU : Disjoint (A ∪ B ∪ X) U) (hiS : Disjoint (A ∪ B ∪ X) (C ∪ D))
    (huS : Disjoint U (C ∪ D))
    (hc : DSep (bar G (A ∪ B ∪ X)) U E ((A ∪ B ∪ X) ∪ (C ∪ D)) ∨
      ((¬ ∃ i ∈ E, i ∈ ancestors G C) ∧ (¬ ∃ i ∈ E, i ∈ ancestors G D)) ∧
      DSep (bar G (E ∪ (A ∪ B ∪ X))) U E ((A ∪ B ∪ X) ∪ (C ∪ D))) :
    value M X U (A ∪ E) B C D = value M X U A B C D := by
  apply value_action M he
  have h := he
  simp only [disjoint_union_right] at h
  have hei := dj (dj h.1 h.2.1) h.2.2.2.2.1
  have hes := dj h.2.2.1 h.2.2.2.1
  rw [show (A ∪ E) ∪ B ∪ X = E ∪ (A ∪ B ∪ X) by ac_rfl]
  rcases hc with hs | ⟨⟨hnc,hnd⟩,hs⟩
  · rw [union_comm E]
    exact (irrelevant_action M dc hG hiU hei.symm hiS h.2.2.2.2.2.symm huS hes hs).symm
  · exact act_drop M dc hG hiU hei.symm hiS h.2.2.2.2.2.symm huS hes
      (noAncBar (noAncUnion hnc hnd) _) hs

theorem value_context_rule
    (he : Disjoint E (A ∪ (B ∪ (C ∪ (D ∪ (X ∪ U))))))
    (hb : Disjoint (B ∪ D) (A ∪ C))
    (hiU : Disjoint (A ∪ B ∪ X) U) (hiS : Disjoint (A ∪ B ∪ X) (C ∪ D))
    (huS : Disjoint U (C ∪ D))
    (hc : DSep (bar G (A ∪ B ∪ X)) U E ((A ∪ B ∪ X) ∪ (C ∪ D)) ∨
      P M E (A ∪ C) = act M (A ∪ B ∪ X) E (C ∪ D)) :
    value M X U A B (C ∪ E) D = value M X U A B C D := by
  rcases hc with hs | hw
  · apply value_contextIgnore M he
    have h := he
    simp only [disjoint_union_right] at h
    exact act_obs M dc hG hiU (dj (dj h.1 h.2.1) h.2.2.2.2.1).symm hiS
      h.2.2.2.2.2.symm huS (dj h.2.2.1 h.2.2.2.1) hs
  · exact value_context M he hb hw

end

noncomputable section
set_option maxHeartbeats 2000000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {A B C D E F T : Finset ι}
variable (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem partWeightCore
    (hEA : Disjoint E A) (hEB : Disjoint E B) (hEF : Disjoint E F)
    (hEC : Disjoint E C) (hAB : Disjoint A B) (hAF : Disjoint A F)
    (hAC : Disjoint A C) (hBF : Disjoint B F) (hBC : Disjoint B C)
    (hFC : Disjoint F C)
    (h₁ : DSep (under G A) E A C)
    (hn : ¬ ∃ i ∈ F, i ∈ ancestors (bar G A) C)
    (h₂ : DSep (bar G (A ∪ F)) E (B ∪ F) (C ∪ A)) :
    P M E (A ∪ C) = act M (A ∪ B ∪ F) E C := by
  have e₁ := exchange M dc hG h₁ hEA hEC hAC
  have e₂ := act_drop M dc hG hEA.symm hAF hAC hEF hEC hFC hn
    (by rw [union_comm F A]; exact sepFirst (A := F) (B := B) (by simpa only [union_comm B F, union_comm C A] using h₂))
  have s₂ : DSep (bar G (A ∪ F)) E B ((A ∪ F) ∪ C) := by
    exact sepPart h₂ subset_union_left (by intro i hi; simp only [mem_union] at hi ⊢; tauto)
      (by intro i hi; simp only [mem_union] at hi ⊢; tauto)
  have e₃ := irrelevant_action M dc hG (jd hEA.symm hEF.symm)
    (jd hAB hBF.symm) (jd hAC hFC) hEB hEC hBC s₂
  rw [e₁, ← e₂, union_comm F A, e₃, show (A ∪ F) ∪ B = A ∪ B ∪ F by ac_rfl]

theorem partWeightPost
    (hEA : Disjoint E A) (hEB : Disjoint E B) (hEF : Disjoint E F)
    (hEC : Disjoint E C) (hED : Disjoint E D) (hET : Disjoint E T)
    (hAB : Disjoint A B) (hAF : Disjoint A F) (hAC : Disjoint A C)
    (hAD : Disjoint A D) (hAT : Disjoint A T)
    (hBF : Disjoint B F) (hBC : Disjoint B C) (hBD : Disjoint B D)
    (hBT : Disjoint B T) (hFC : Disjoint F C) (hFD : Disjoint F D)
    (hFT : Disjoint F T) (hCD : Disjoint C D) (hCT : Disjoint C T)
    (hDT : Disjoint D T)
    (h₁ : DSep (under G A) E A C)
    (hn : ¬ ∃ i ∈ F, i ∈ ancestors (bar G A) C)
    (h₂ : DSep (bar G (A ∪ F)) E (B ∪ F) (C ∪ A))
    (ht : ((¬ ∃ i ∈ T, i ∈ ancestors (bar G (A ∪ B ∪ F)) C) ∧
      DSep (bar G (A ∪ B ∪ F ∪ T)) E T (C ∪ A ∪ B ∪ F)) ∨
      DSep (bar G (A ∪ B ∪ F)) E T (C ∪ A ∪ B ∪ F))
    (h₃ : DSep (bar G (A ∪ B ∪ F ∪ T)) E D (C ∪ A ∪ B ∪ F ∪ T)) :
    P M E (A ∪ C) = act M (A ∪ (B ∪ F) ∪ T) E (C ∪ D) := by
  have e₁ := partWeightCore M dc hG hEA hEB hEF hEC hAB hAF hAC hBF hBC hFC h₁ hn h₂
  have e₂ : act M (A ∪ B ∪ F) E C = act M (A ∪ B ∪ F ∪ T) E C := by
    have hIE := jd (jd hEA.symm hEB.symm) hEF.symm
    have hIT := jd (jd hAT hBT) hFT
    have hIC := jd (jd hAC hBC) hFC
    rcases ht with ⟨hnt,hst⟩ | hst
    · rw [union_comm (A ∪ B ∪ F) T]
      exact (act_drop M dc hG hIE hIT hIC hET hEC hCT.symm hnt
        (by simpa only [union_comm T (A ∪ B ∪ F), show C ∪ A ∪ B ∪ F = (A ∪ B ∪ F) ∪ C by ac_rfl] using hst)).symm
    · exact irrelevant_action M dc hG hIE hIT hIC hET hEC hCT.symm
        (by simpa only [show C ∪ A ∪ B ∪ F = (A ∪ B ∪ F) ∪ C by ac_rfl] using hst)
  have e₃ := act_obs M dc hG (jd (jd (jd hEA.symm hEB.symm) hEF.symm) hET.symm)
    (jd (jd (jd hAD hBD) hFD) hDT.symm)
    (jd (jd (jd hAC hBC) hFC) hCT.symm) hED hEC hCD.symm
    (by simpa only [show C ∪ A ∪ B ∪ F ∪ T = (A ∪ B ∪ F ∪ T) ∪ C by ac_rfl] using h₃)
  rw [union_comm D C] at e₃
  rw [e₁,e₂,← e₃, show A ∪ (B ∪ F) ∪ T = A ∪ B ∪ F ∪ T by ac_rfl]

end

noncomputable section
set_option maxHeartbeats 2000000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {A B E U T Y : Finset ι}
variable (M : Model G V)

def qObs (U A B : Finset ι) : Fn V := av M A ∅ (av M B ∅ (P M U (A ∪ B)))

theorem qObs_total (hAB : Disjoint A B) (U : Finset ι) :
    qObs M U A B = total (A ∪ B) (P M A ∅ * (P M B ∅ * P M U (A ∪ B))) := by
  unfold qObs av
  rw [← total_mul (Pfree M (by simpa using hAB.symm)), ← total_union hAB]

theorem qObs_swap (hAB : Disjoint A B) (U : Finset ι) :
    qObs M U A B = qObs M U B A := by
  unfold qObs
  rw [av_comm0 M hAB, union_comm A B]

theorem qObs_pos (U A B : Finset ι) (x : ∀ i, V i) : 0 < qObs M U A B x :=
  av_pos M _ _ (av_pos M _ _ (Ppos M _ _)) x

theorem total_qObs (hYT : Disjoint Y T) (hYA : Disjoint Y A) (hYB : Disjoint Y B) :
    total Y (qObs M (T ∪ Y) A B) = qObs M T A B := by
  unfold qObs av
  rw [total_comm hYA, total_mul (Pfree M (de hYA)),
    total_comm hYB, total_mul (Pfree M (de hYB))]
  simp only [P]
  rw [union_comm T Y, total_cond M.joint (dj hYT (dj hYA hYB))]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem qObs_drop
    (hEA : Disjoint E A) (hEB : Disjoint E B) (hEU : Disjoint E U)
    (hAB : Disjoint A B) (hUA : Disjoint U A) (hUB : Disjoint U B)
    (hc : DSep G U E (A ∪ B) ∨ DSep G E B A) :
    qObs M U (A ∪ E) B = qObs M U A B := by
  unfold qObs
  rw [av_split0 M hEA.symm, show (A ∪ E) ∪ B = E ∪ (B ∪ A) by ac_rfl,
    av_comm M (A := E) (B := B) (Z := A) (S := ∅) (de hEB) (by simpa using dj hEB.symm hAB.symm),
    collapse M dc hG (dj hEU (dj hEB hEA)) (dj hUB hUA) hAB.symm
      (by simpa only [union_comm A B] using hc), union_comm B A]

end

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)

private theorem eval_F {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y) :
    (F.bindSets R).eval M.joint =
      qObs M ({t} ∪ {y}) (R 2) (R 3) / qObs M {t} (R 2) (R 3) := by
  have hab := hr.disjoint 2 3 (by decide)
  have hya : Disjoint ({y} : Finset (Fin n)) (R 2) := by
    rw [← hr.outcome]; exact hr.disjoint 1 2 (by decide)
  have hyb : Disjoint ({y} : Finset (Fin n)) (R 3) := by
    rw [← hr.outcome]; exact hr.disjoint 1 3 (by decide)
  have hyt : Disjoint ({y} : Finset (Fin n)) {t} := by
    rw [← hr.treatment, ← hr.outcome]; exact hr.disjoint 1 0 (by decide)
  have num : (SetFormula.sum (R 2 ∪ R 3)
      (.mul (.prob (R 2) ∅) (.mul (.prob (R 3) ∅)
      (.mul (.prob {t} (R 2 ∪ R 3)) (.prob {y} ({t} ∪ (R 2 ∪ R 3))))))).eval M.joint =
      qObs M ({t} ∪ {y}) (R 2) (R 3) := by
    rw [qObs_total M hab]
    funext x
    simp only [SetFormula.eval, total, off, P, Pi.mul_apply]
    apply sum_congr rfl
    intro z hz
    rw [chain _ _ _ _ z (obs_pos M _ _)]
  have den : (SetFormula.sum ({y} ∪ (R 2 ∪ R 3))
      (.mul (.prob (R 2) ∅) (.mul (.prob (R 3) ∅)
      (.mul (.prob {t} (R 2 ∪ R 3)) (.prob {y} ({t} ∪ (R 2 ∪ R 3))))))).eval M.joint =
      qObs M {t} (R 2) (R 3) := by
    rw [← total_qObs M hyt hya hyb, ← num]
    change total ({y} ∪ (R 2 ∪ R 3)) _ = total {y} (total (R 2 ∪ R 3) _)
    exact total_union (dj hya hyb) _
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion,
    biUnion_empty, union_empty, hr.treatment, hr.outcome]
  funext x
  change _ / _ = _
  rw [congrFun num x, congrFun den x]
  rfl

include dc hG in
private theorem outer_remove {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (U : Finset (Fin n)) (hu : U ⊆ {t} ∪ {y}) :
    qObs M U (R 2) (R 3) = qObs M U (remove R i v 2) (remove R i v 3) := by
  have hP := bind_isolate hr hv
  have d := hP.disjoint
  have hU (j : Fin 5) (hj : j ≠ 0) (hj' : j ≠ 1) : Disjoint U (isolateRole R i v j) := by
    apply disjoint_of_subset_left hu
    rw [disjoint_union_left, ← hP.treatment, ← hP.outcome]
    exact ⟨d 0 j hj.symm, d 1 j hj'.symm⟩
  have hs : DSep G U {v} (remove R i v 2 ∪ remove R i v 3) ∨
      DSep G (R (if i = 0 then 3 else 2)) {v} (remove R i v i.succ.succ) := by
    have shr (Z S : Finset (Fin n)) (h : DSep G ({t} ∪ {y}) Z S) : DSep G U Z S := by
      exact (sepPart h.symm hu Subset.rfl (union_subset_union hu Subset.rfl)).symm
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    all_goals
      simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
        biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
        hP.treatment, hP.outcome] at hd
      exact hd.imp_left (shr _ _)
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change qObs M U (R 2) (R 3) = qObs M U (R 2 \ {v}) (R 3)
    have ea : (R 2 \ {v}) ∪ {v} = R 2 := sdiff_union_of_subset (singleton_subset_iff.mpr hv)
    conv_lhs => rw [← ea]
    apply qObs_drop M dc hG
      (by exact d 4 2 (by decide)) (by exact d 4 3 (by decide))
      (hU 4 (by decide) (by decide)).symm (by exact d 2 3 (by decide))
      (hU 2 (by decide) (by decide)) (hU 3 (by decide) (by decide))
    exact hs.imp_right DSep.symm
  · change qObs M U (R 2) (R 3) = qObs M U (R 2) (R 3 \ {v})
    rw [qObs_swap M (hr.disjoint 2 3 (by decide)),
      qObs_swap M (disjoint_of_subset_right sdiff_subset (hr.disjoint 2 3 (by decide)))]
    have ea : (R 3 \ {v}) ∪ {v} = R 3 := sdiff_union_of_subset (singleton_subset_iff.mpr hv)
    conv_lhs => rw [← ea]
    apply qObs_drop M dc hG
      (by exact d 4 3 (by decide)) (by exact d 4 2 (by decide))
      (hU 4 (by decide) (by decide)).symm (by exact d 3 2 (by decide))
      (hU 3 (by decide) (by decide)) (hU 2 (by decide) (by decide))
    change DSep G U {v} ((R 3 \ {v}) ∪ R 2) ∨ DSep G {v} (R 2) (R 3 \ {v})
    change DSep G U {v} (R 2 ∪ (R 3 \ {v})) ∨ DSep G (R 2) {v} (R 3 \ {v}) at hs
    exact hs.imp (fun h => by simpa only [union_comm] using h) DSep.symm

end

noncomputable section
set_option maxHeartbeats 2000000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {A B C D U : Finset ι}
variable (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem qObs_to_value
    (huI : Disjoint U (A ∪ B)) (huS : Disjoint U (C ∪ D))
    (hiS : Disjoint (A ∪ B) (C ∪ D))
    (h : DSep (under G (A ∪ B)) U (A ∪ B) (C ∪ D)) :
    qObs M U (A ∪ C) (B ∪ D) = value M ∅ U A B C D := by
  unfold qObs value
  rw [union_empty, show (A ∪ C) ∪ (B ∪ D) = (A ∪ B) ∪ (C ∪ D) by ac_rfl,
    exchange M dc hG h huI huS hiS]

end

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)

private theorem regroup_six (P : Fin 6 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3], [4], [5]] P = P := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by revert i; decide
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]

include dc hG in
private theorem outer_step {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (hstep : ∀ (Q : Fin 6 → Finset (Fin n)), Binding Q t y → H_1 n G Q →
      value M ∅ ({t} ∪ {y}) (Q 2) (Q 3) (Q 4) (Q 5) =
        value M ∅ {t} (Q 2) (Q 3) (Q 4) (Q 5) * M.effect t y)
    (hc : GraphCond.viaTwo 0 1 W_1 ![[0], [1], [2], [3], [4], [5]] H_1 n G R) :
    qObs M ({t} ∪ {y}) (R 2) (R 3) = qObs M {t} (R 2) (R 3) * M.effect t y := by
  obtain ⟨S,hS,S',hS',hw,hm⟩ := hc
  let P := isolateSet (isolateSet R 0 S) 1 S'
  have hp : Binding P t y := bind_split (bind_split hr 0 hS) 1 hS'
  change W_1.HoldsSets G P at hw
  change H_1 n G (regroup ![[0],[1],[2],[3],[4],[5]] P) at hm
  rw [regroup_six] at hm
  have ea : P 2 ∪ P 4 = R 2 := by
    change (R 2 \ S) ∪ S = R 2
    exact sdiff_union_of_subset hS
  have eb : P 3 ∪ P 5 = R 3 := by
    change (R 3 \ S') ∪ S' = R 3
    exact sdiff_union_of_subset hS'
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    hp.treatment, hp.outcome] at hw
  have d := hp.disjoint
  have red (U : Finset (Fin n)) (hu : U ⊆ {t} ∪ {y}) :
      qObs M U (R 2) (R 3) = value M ∅ U (P 2) (P 3) (P 4) (P 5) := by
    rw [← ea, ← eb]
    apply qObs_to_value M dc hG
    · apply disjoint_of_subset_left hu
      rw [← hp.treatment, ← hp.outcome]
      exact jd (dj (d 0 2 (by decide)) (d 0 3 (by decide)))
        (dj (d 1 2 (by decide)) (d 1 3 (by decide)))
    · apply disjoint_of_subset_left hu
      rw [← hp.treatment, ← hp.outcome]
      exact jd (dj (d 0 4 (by decide)) (d 0 5 (by decide)))
        (dj (d 1 4 (by decide)) (d 1 5 (by decide)))
    · exact jd (dj (d 2 4 (by decide)) (d 2 5 (by decide)))
        (dj (d 3 4 (by decide)) (d 3 5 (by decide)))
    · exact (sepPart hw hu Subset.rfl (union_subset_union hu Subset.rfl)).symm
  rw [red _ Subset.rfl, red _ subset_union_left]
  exact hstep P hp hm

include dc hG in
theorem outer_pruned {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (hstep : ∀ (Q : Fin 6 → Finset (Fin n)), Binding Q t y → H_1 n G Q →
      value M ∅ ({t} ∪ {y}) (Q 2) (Q 3) (Q 4) (Q 5) =
        value M ∅ {t} (Q 2) (Q 3) (Q 4) (Q 5) * M.effect t y)
    (hc : H n G R) :
    qObs M ({t} ∪ {y}) (R 2) (R 3) = qObs M {t} (R 2) (R 3) * M.effect t y := by
  induction hc with
  | base R hc =>
    rcases hc with hfalse | hs
    · exact hfalse.elim
    · exact outer_step M dc hG hr hstep hs
  | step R i v hv hd _ ih =>
    rw [outer_remove M dc hG hr i v hv hd _ Subset.rfl,
      outer_remove M dc hG hr i v hv hd _ subset_union_left]
    exact ih (bind_remove hr i v)

/-- The remaining proof obligation is precisely the six-role interventional stage. -/
theorem sufficient_of_interventional_stage
    (hstage : DoCalculusAll → ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (Q : Fin 6 → Finset (Fin n)) (t y : Fin n), Binding Q t y → H_1 n G Q →
      ∀ (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))),
        value M ∅ ({t} ∪ {y}) (Q 2) (Q 3) (Q 4) (Q 5) =
          value M ∅ {t} (Q 2) (Q 3) (Q 4) (Q 5) * M.effect t y) :
    Formula.SetSufficient F H := by
  intro hdo n G hG R t y hr hc card M x
  have hs := outer_pruned M (hdo n card) hG hr
    (fun Q hQ hH => hstage hdo n G hG Q t y hQ hH card M) hc
  rw [congrFun (eval_F M hr) x]
  simp only [Pi.div_apply]
  rw [congrFun hs x]
  exact mul_div_cancel_left₀ _ (qObs_pos M _ _ _ x).ne'

end

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)

include dc hG in
private theorem deep_remove {R : Fin 6 → Finset (Fin n)} (hr : Binding R t y)
    (i : Fin 4) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : D_1_1_1 i n G (isolateRole R i v)) :
    value M {t} {y} (R 2) (R 3) (R 4) (R 5) =
      value M {t} {y} (remove R i v 2) (remove R i v 3)
        (remove R i v 4) (remove R i v 5) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · let Q := isolateRole R (0 : Fin 4) v
    have hq : Binding Q t y := bind_isolate hr hv
    have d := hq.disjoint
    change D_1_1_1 0 n G Q at hd
    simp only [D_1_1_1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_succ,
      GraphCond.or, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, under_empty, bar_empty] at hd
    have ea : Q 2 ∪ Q 6 = R 2 := by
      change (R 2 \ {v}) ∪ {v} = R 2
      exact sdiff_union_of_subset (singleton_subset_iff.mpr hv)
    change value M {t} {y} (R 2) (R 3) (R 4) (R 5) =
      value M {t} {y} (Q 2) (Q 3) (Q 4) (Q 5)
    conv_lhs => rw [← ea]
    change value M {t} {y} (Q 2 ∪ Q 6) (Q 3) (Q 4) (Q 5) = _
    rw [← hq.treatment, ← hq.outcome]
    apply value_action_rule M dc hG
    all_goals
      try { (try simp only [disjoint_union_left, disjoint_union_right,
        disjoint_empty_left, disjoint_empty_right]); repeat' first | apply And.intro | (apply d; decide) }
    simpa only [union_assoc, union_left_comm, union_comm] using hd
  · let Q := isolateRole R (1 : Fin 4) v
    have hq : Binding Q t y := bind_isolate hr hv
    have d := hq.disjoint
    change D_1_1_1 1 n G Q at hd
    simp only [D_1_1_1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_succ,
      GraphCond.or, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, under_empty, bar_empty] at hd
    have ea : Q 3 ∪ Q 6 = R 3 := by
      change (R 3 \ {v}) ∪ {v} = R 3
      exact sdiff_union_of_subset (singleton_subset_iff.mpr hv)
    change value M {t} {y} (R 2) (R 3) (R 4) (R 5) =
      value M {t} {y} (Q 2) (Q 3) (Q 4) (Q 5)
    rw [value_swap M _ _ _ _ _ _ (by
      simp only [disjoint_union_left, disjoint_union_right]
      exact ⟨⟨hr.disjoint 2 3 (by decide), hr.disjoint 4 3 (by decide)⟩,
        ⟨hr.disjoint 2 5 (by decide), hr.disjoint 4 5 (by decide)⟩⟩),
      value_swap M _ _ (Q 2) (Q 3) _ _ (by
      simp only [disjoint_union_left, disjoint_union_right]
      exact ⟨⟨d 2 3 (by decide), d 4 3 (by decide)⟩,
        ⟨d 2 5 (by decide), d 4 5 (by decide)⟩⟩)]
    conv_lhs => rw [← ea]
    change value M {t} {y} (Q 3 ∪ Q 6) (Q 2) (Q 5) (Q 4) = _
    rw [← hq.treatment, ← hq.outcome]
    apply value_action_rule M dc hG
    all_goals
      try { (try simp only [disjoint_union_left, disjoint_union_right,
        disjoint_empty_left, disjoint_empty_right]); repeat' first | apply And.intro | (apply d; decide) }
    rcases hd with hs | ⟨⟨h1,h2⟩,hs⟩
    · left; simpa only [union_assoc, union_left_comm, union_comm] using hs
    · right; refine ⟨⟨h2,h1⟩, ?_⟩
      simpa only [union_assoc, union_left_comm, union_comm] using hs
  · let Q := isolateRole R (2 : Fin 4) v
    have hq : Binding Q t y := bind_isolate hr hv
    have d := hq.disjoint
    change D_1_1_1 2 n G Q at hd
    simp only [D_1_1_1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_succ,
      GraphCond.or, Crit.sets, GraphCond.somePart] at hd
    have ec : Q 4 ∪ Q 6 = R 4 := by
      change (R 4 \ {v}) ∪ {v} = R 4
      exact sdiff_union_of_subset (singleton_subset_iff.mpr hv)
    change value M {t} {y} (R 2) (R 3) (R 4) (R 5) =
      value M {t} {y} (Q 2) (Q 3) (Q 4) (Q 5)
    conv_lhs => rw [← ec]
    change value M {t} {y} (Q 2) (Q 3) (Q 4 ∪ Q 6) (Q 5) = _
    rw [← hq.treatment, ← hq.outcome]
    apply value_context_rule M dc hG
    all_goals
      try { (try simp only [disjoint_union_left, disjoint_union_right,
        disjoint_empty_left, disjoint_empty_right]); repeat' first | apply And.intro | (apply d; decide) }
    rcases hd with hs | ⟨S, hS, hw⟩
    · left
      simp only [Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, under_empty, bar_empty] at hs
      simpa only [union_assoc, union_left_comm, union_comm] using hs
    · right
      change S ⊆ Q 3 at hS
      let Qp := isolateSet Q (1 : Fin 5) S
      have hp : Binding Qp t y := bind_split hq _ hS
      have dp := hp.disjoint
      change Crit.HoldsSets G Qp _ at hw
      simp only [Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, under_empty, bar_empty] at hw
      have weight : P M (Qp 6) (Qp 2 ∪ Qp 4) =
          act M (Qp 2 ∪ (Qp 3 ∪ Qp 7) ∪ Qp 0) (Qp 6) (Qp 4 ∪ Qp 5) := by
        apply partWeightPost M dc hG
        all_goals
          try { apply dp; decide }
        · simpa only [union_assoc] using hw.1
        · simpa only [union_assoc] using hw.2.1
        · simpa only [union_assoc] using hw.2.2.1
        · simpa only [union_assoc] using hw.2.2.2.1
        · simpa only [union_assoc] using hw.2.2.2.2
      change P M (Q 6) (Q 2 ∪ Q 4) =
        act M (Q 2 ∪ ((Q 3 \ S) ∪ S) ∪ Q 0) (Q 6) (Q 4 ∪ Q 5) at weight
      rw [sdiff_union_of_subset hS] at weight
      exact weight
  · let Q := isolateRole R (3 : Fin 4) v
    have hq : Binding Q t y := bind_isolate hr hv
    have d := hq.disjoint
    change D_1_1_1 3 n G Q at hd
    simp only [D_1_1_1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_succ,
      GraphCond.or, Crit.sets, GraphCond.somePart] at hd
    have ec : Q 5 ∪ Q 6 = R 5 := by
      change (R 5 \ {v}) ∪ {v} = R 5
      exact sdiff_union_of_subset (singleton_subset_iff.mpr hv)
    change value M {t} {y} (R 2) (R 3) (R 4) (R 5) =
      value M {t} {y} (Q 2) (Q 3) (Q 4) (Q 5)
    rw [value_swap M _ _ _ _ _ _ (by
      simp only [disjoint_union_left, disjoint_union_right]
      exact ⟨⟨hr.disjoint 2 3 (by decide), hr.disjoint 4 3 (by decide)⟩,
        ⟨hr.disjoint 2 5 (by decide), hr.disjoint 4 5 (by decide)⟩⟩),
      value_swap M _ _ (Q 2) (Q 3) _ _ (by
      simp only [disjoint_union_left, disjoint_union_right]
      exact ⟨⟨d 2 3 (by decide), d 4 3 (by decide)⟩,
        ⟨d 2 5 (by decide), d 4 5 (by decide)⟩⟩)]
    conv_lhs => rw [← ec]
    change value M {t} {y} (Q 3) (Q 2) (Q 5 ∪ Q 6) (Q 4) = _
    rw [← hq.treatment, ← hq.outcome]
    apply value_context_rule M dc hG
    all_goals
      try { (try simp only [disjoint_union_left, disjoint_union_right,
        disjoint_empty_left, disjoint_empty_right]); repeat' first | apply And.intro | (apply d; decide) }
    rcases hd with hs | ⟨S, hS, hw⟩
    · left
      simp only [Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, under_empty, bar_empty] at hs
      simpa only [union_assoc, union_left_comm, union_comm] using hs
    · right
      change S ⊆ Q 2 at hS
      let Qp := isolateSet Q (0 : Fin 5) S
      have hp : Binding Qp t y := bind_split hq _ hS
      have dp := hp.disjoint
      change Crit.HoldsSets G Qp _ at hw
      simp only [Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, under_empty, bar_empty] at hw
      have weight : P M (Qp 6) (Qp 3 ∪ Qp 5) =
          act M (Qp 3 ∪ (Qp 2 ∪ Qp 7) ∪ Qp 0) (Qp 6) (Qp 5 ∪ Qp 4) := by
        apply partWeightPost M dc hG
        all_goals
          try { apply dp; decide }
        · simpa only [union_assoc] using hw.1
        · simpa only [union_assoc] using hw.2.1
        · simpa only [union_assoc] using hw.2.2.1
        · simpa only [union_assoc] using hw.2.2.2.1
        · simpa only [union_assoc] using hw.2.2.2.2
      change P M (Q 6) (Q 3 ∪ Q 5) =
        act M (Q 3 ∪ ((Q 2 \ S) ∪ S) ∪ Q 0) (Q 6) (Q 5 ∪ Q 4) at weight
      rw [sdiff_union_of_subset hS] at weight
      exact weight

include dc hG in
private theorem deep_pruned {R : Fin 6 → Finset (Fin n)} (hr : Binding R t y)
    (hc : GraphCond.PrunedBy C_1_1_1.sets D_1_1_1 n G R) :
    value M {t} {y} (R 2) (R 3) (R 4) (R 5) = M.effect t y := by
  induction hc with
  | base R hc => exact deep_base M hG hr hc
  | step R i v hv hd _ ih =>
    rw [deep_remove M dc hG hr i v hv hd]
    exact ih (bind_remove hr i v)

end

noncomputable section
set_option maxHeartbeats 200000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {A B C D : Finset ι} {f g : Fn V}
variable (M : Model G V)

theorem av_independent (hab : Disjoint A B) (hw : P M B A = P M B ∅)
    (f : Fn V) : av M (A ∪ B) ∅ f = av M A ∅ (av M B ∅ f) := by
  rw [av_split0 M hab, av_change M hw]

theorem four_average
    (hab : Disjoint A B) (hcd : Disjoint C D) (hbc : Disjoint B C)
    (hw : P M B A = P M B ∅) (hv : P M D C = P M D ∅) (f : Fn V) :
    av M (A ∪ B) ∅ (av M (C ∪ D) ∅ f) =
      av M A ∅ (av M C ∅ (av M B ∅ (av M D ∅ f))) := by
  rw [av_independent M hab hw, av_independent M hcd hv, av_comm0 M hbc]

theorem four_product
    (hab : Disjoint A B) (hcd : Disjoint C D) (hbc : Disjoint B C)
    (hba : Disjoint B A) (hda : Disjoint D A) (hdc : Disjoint D C)
    (hac : Disjoint A C) (hbd : Disjoint B D)
    (hw : P M B A = P M B ∅) (hv : P M D C = P M D ∅)
    (hfA : Free A f) (hfC : Free C f) (hgB : Free B g) (hgD : Free D g) :
    av M (A ∪ B) ∅ (av M (C ∪ D) ∅ (f * g)) =
      av M (A ∪ B) ∅ (av M (C ∪ D) ∅ f) * av M A ∅ (av M C ∅ g) := by
  rw [four_average M hab hcd hbc hw hv,
    show f * g = g * f by exact mul_comm _ _,
    av_mul M hgD, av_mul M hgB,
    mul_comm g,
    av_mul M (av_free M (de hbc.symm)
      (av_free M (de hdc.symm) hfC)),
    av_mul M (av_free M (de hba.symm)
      (av_free M (de hda.symm) hfA)),
    four_average M hab hcd hbc hw hv,
    av_const M (disjoint_empty_right _) (av_free M (de hbc.symm)
      (av_free M (de hdc.symm) hfC)),
    av_const M (disjoint_empty_right _) (av_free M (de hba.symm)
      (av_free M (de hda.symm) hfA))]

end

noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)

include dc hG in
private theorem joint_context_left {Q : Fin 7 → Finset (Fin n)}
    (hq : Binding Q t y) (hd : D_1 2 n G Q)
    (U : Finset (Fin n)) (hu : U ⊆ {t} ∪ {y}) :
    value M ∅ U (Q 2) (Q 3) (Q 4 ∪ Q 6) (Q 5) =
      value M ∅ U (Q 2) (Q 3) (Q 4) (Q 5) := by
  have d := hq.disjoint
  have hU (j : Fin 7) (hj : j ≠ 0) (hj' : j ≠ 1) : Disjoint U (Q j) := by
    apply disjoint_of_subset_left hu
    rw [← hq.treatment, ← hq.outcome]
    exact jd (d 0 j hj.symm) (d 1 j hj'.symm)
  simp only [D_1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    GraphCond.or, Crit.sets, GraphCond.somePart] at hd
  refine value_context_rule (A := Q 2) (B := Q 3) (C := Q 4)
    (D := Q 5) (E := Q 6) (X := ∅) (U := U) M dc hG ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [empty_union]
    exact dj (d 6 2 (by decide)) (dj (d 6 3 (by decide))
      (dj (d 6 4 (by decide)) (dj (d 6 5 (by decide))
        (hU 6 (by decide) (by decide)).symm)))
  · exact jd (dj (d 3 2 (by decide)) (d 3 4 (by decide)))
      (dj (d 5 2 (by decide)) (d 5 4 (by decide)))
  · simp only [union_empty]
    exact jd (hU 2 (by decide) (by decide)).symm (hU 3 (by decide) (by decide)).symm
  · simp only [union_empty]
    exact jd (dj (d 2 4 (by decide)) (d 2 5 (by decide)))
      (dj (d 3 4 (by decide)) (d 3 5 (by decide)))
  · exact dj (hU 4 (by decide) (by decide)) (hU 5 (by decide) (by decide))
  · rcases hd with hs | ⟨S, hS, hw⟩
    · left
      simp only [Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, under_empty, bar_empty, hq.treatment, hq.outcome] at hs
      have hs' := (sepPart hs.symm hu Subset.rfl (union_subset_union hu Subset.rfl)).symm
      simpa only [empty_union, union_empty, union_assoc, union_left_comm, union_comm] using hs'
    · right
      change S ⊆ Q 3 at hS
      let Qp := isolateSet Q (1 : Fin 5) S
      have hp : Binding Qp t y := bind_split hq _ hS
      have dp := hp.disjoint
      change Crit.HoldsSets G Qp _ at hw
      simp only [Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, under_empty, bar_empty] at hw
      have weight : P M (Qp 6) (Qp 2 ∪ Qp 4) =
          act M (Qp 2 ∪ Qp 3 ∪ Qp 7) (Qp 6) (Qp 4 ∪ Qp 5) := by
        apply partWeight (A := Qp 2) (B := Qp 3) (F := Qp 7) M dc hG
          (dp 6 2 (by decide)) (dp 6 3 (by decide)) (dp 6 7 (by decide))
          (dp 6 4 (by decide)) (dp 6 5 (by decide)) (dp 2 3 (by decide))
          (dp 2 7 (by decide)) (dp 2 4 (by decide)) (dp 2 5 (by decide))
          (dp 3 7 (by decide)) (dp 3 4 (by decide)) (dp 3 5 (by decide))
          (dp 7 4 (by decide)) (dp 7 5 (by decide)) (dp 4 5 (by decide))
        · simpa only [union_assoc] using hw.1
        · simpa only [union_assoc] using hw.2.1
        · simpa only [union_assoc] using hw.2.2.1
        · simpa only [union_assoc] using hw.2.2.2
      change P M (Q 6) (Q 2 ∪ Q 4) =
        act M (Q 2 ∪ (Q 3 \ S) ∪ S) (Q 6) (Q 4 ∪ Q 5) at weight
      rw [union_assoc, sdiff_union_of_subset hS] at weight
      simpa only [union_empty] using weight

include dc hG in
private theorem joint_context_right {Q : Fin 7 → Finset (Fin n)}
    (hq : Binding Q t y) (hd : D_1 3 n G Q)
    (U : Finset (Fin n)) (hu : U ⊆ {t} ∪ {y}) :
    value M ∅ U (Q 3) (Q 2) (Q 5 ∪ Q 6) (Q 4) =
      value M ∅ U (Q 3) (Q 2) (Q 5) (Q 4) := by
  have d := hq.disjoint
  have hU (j : Fin 7) (hj : j ≠ 0) (hj' : j ≠ 1) : Disjoint U (Q j) := by
    apply disjoint_of_subset_left hu
    rw [← hq.treatment, ← hq.outcome]
    exact jd (d 0 j hj.symm) (d 1 j hj'.symm)
  simp only [D_1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    GraphCond.or, Crit.sets, GraphCond.somePart] at hd
  refine value_context_rule (A := Q 3) (B := Q 2) (C := Q 5)
    (D := Q 4) (E := Q 6) (X := ∅) (U := U) M dc hG ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [empty_union]
    exact dj (d 6 3 (by decide)) (dj (d 6 2 (by decide))
      (dj (d 6 5 (by decide)) (dj (d 6 4 (by decide))
        (hU 6 (by decide) (by decide)).symm)))
  · exact jd (dj (d 2 3 (by decide)) (d 2 5 (by decide)))
      (dj (d 4 3 (by decide)) (d 4 5 (by decide)))
  · simp only [union_empty]
    exact jd (hU 3 (by decide) (by decide)).symm (hU 2 (by decide) (by decide)).symm
  · simp only [union_empty]
    exact jd (dj (d 3 5 (by decide)) (d 3 4 (by decide)))
      (dj (d 2 5 (by decide)) (d 2 4 (by decide)))
  · exact dj (hU 5 (by decide) (by decide)) (hU 4 (by decide) (by decide))
  · rcases hd with hs | ⟨S, hS, hw⟩
    · left
      simp only [Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, under_empty, bar_empty, hq.treatment, hq.outcome] at hs
      have hs' := (sepPart hs.symm hu Subset.rfl (union_subset_union hu Subset.rfl)).symm
      simpa only [empty_union, union_empty, union_assoc, union_left_comm, union_comm] using hs'
    · right
      change S ⊆ Q 2 at hS
      let Qp := isolateSet Q (0 : Fin 5) S
      have hp : Binding Qp t y := bind_split hq _ hS
      have dp := hp.disjoint
      change Crit.HoldsSets G Qp _ at hw
      simp only [Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, under_empty, bar_empty] at hw
      have weight : P M (Qp 6) (Qp 3 ∪ Qp 5) =
          act M (Qp 3 ∪ Qp 2 ∪ Qp 7) (Qp 6) (Qp 5 ∪ Qp 4) := by
        apply partWeight (A := Qp 3) (B := Qp 2) (F := Qp 7) M dc hG
          (dp 6 3 (by decide)) (dp 6 2 (by decide)) (dp 6 7 (by decide))
          (dp 6 5 (by decide)) (dp 6 4 (by decide)) (dp 3 2 (by decide))
          (dp 3 7 (by decide)) (dp 3 5 (by decide)) (dp 3 4 (by decide))
          (dp 2 7 (by decide)) (dp 2 5 (by decide)) (dp 2 4 (by decide))
          (dp 7 5 (by decide)) (dp 7 4 (by decide)) (dp 5 4 (by decide))
        · simpa only [union_assoc] using hw.1
        · simpa only [union_assoc] using hw.2.1
        · simpa only [union_assoc] using hw.2.2.1
        · simpa only [union_assoc] using hw.2.2.2
      change P M (Q 6) (Q 3 ∪ Q 5) =
        act M (Q 3 ∪ (Q 2 \ S) ∪ S) (Q 6) (Q 5 ∪ Q 4) at weight
      rw [union_assoc, sdiff_union_of_subset hS] at weight
      simpa only [union_empty] using weight

include dc hG in
private theorem joint_remove {R : Fin 6 → Finset (Fin n)} (hr : Binding R t y)
    (i : Fin 4) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : D_1 i n G (isolateRole R i v))
    (U : Finset (Fin n)) (hu : U ⊆ {t} ∪ {y}) :
    value M ∅ U (R 2) (R 3) (R 4) (R 5) =
      value M ∅ U (remove R i v 2) (remove R i v 3)
        (remove R i v 4) (remove R i v 5) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · exact hd.elim
  · exact hd.elim
  · let Q := isolateRole R (2 : Fin 4) v
    have hq : Binding Q t y := bind_isolate hr hv
    have d := hq.disjoint
    have ec : Q 4 ∪ Q 6 = R 4 := by
      change (R 4 \ {v}) ∪ {v} = R 4
      exact sdiff_union_of_subset (singleton_subset_iff.mpr hv)
    change value M ∅ U (R 2) (R 3) (R 4) (R 5) =
      value M ∅ U (Q 2) (Q 3) (Q 4) (Q 5)
    conv_lhs => rw [← ec]
    change value M ∅ U (Q 2) (Q 3) (Q 4 ∪ Q 6) (Q 5) = _
    exact joint_context_left M dc hG hq hd U hu
  · let Q := isolateRole R (3 : Fin 4) v
    have hq : Binding Q t y := bind_isolate hr hv
    have d := hq.disjoint
    have ec : Q 5 ∪ Q 6 = R 5 := by
      change (R 5 \ {v}) ∪ {v} = R 5
      exact sdiff_union_of_subset (singleton_subset_iff.mpr hv)
    change value M ∅ U (R 2) (R 3) (R 4) (R 5) =
      value M ∅ U (Q 2) (Q 3) (Q 4) (Q 5)
    rw [value_swap M _ _ _ _ _ _ (by
      simp only [disjoint_union_left, disjoint_union_right]
      exact ⟨⟨hr.disjoint 2 3 (by decide), hr.disjoint 4 3 (by decide)⟩,
        ⟨hr.disjoint 2 5 (by decide), hr.disjoint 4 5 (by decide)⟩⟩),
      value_swap M _ _ (Q 2) (Q 3) _ _ (by
      simp only [disjoint_union_left, disjoint_union_right]
      exact ⟨⟨d 2 3 (by decide), d 4 3 (by decide)⟩,
        ⟨d 2 5 (by decide), d 4 5 (by decide)⟩⟩)]
    conv_lhs => rw [← ec]
    change value M ∅ U (Q 3) (Q 2) (Q 5 ∪ Q 6) (Q 4) = _
    exact joint_context_right M dc hG hq hd U hu

end

noncomputable section
set_option maxHeartbeats 200000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {A B X U S : Finset ι} {f : Fn V}

theorem Free.subset (hf : Free A f) (h : B ⊆ A) : Free B f := by
  intro x z hz
  exact hf x z (mem_filter.mpr ⟨mem_univ _, fun j hj => (mem_filter.mp hz).2 j (fun e => hj (h e))⟩)

theorem Free.union (hf : Free A f) (hg : Free B f) : Free (A ∪ B) f := by
  intro x z hz
  let w : ∀ j, V j := fun j => if j ∈ A then z j else x j
  have e₁ : w ∈ off A x := mem_filter.mpr ⟨mem_univ _, fun j hj => by simp [w, hj]⟩
  have e₂ : z ∈ off B w := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, fun j hj => ?_⟩
    by_cases ha : j ∈ A
    · simp [w, ha]
    · simpa [w, ha] using (mem_filter.mp hz).2 j (by simp [ha,hj])
  exact (hg w z e₂).trans (hf x w e₁)

variable (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem kernel_reduce
    (hAX : Disjoint A X) (hAU : Disjoint A U) (hAB : Disjoint A B)
    (hAS : Disjoint A S) (hXU : Disjoint X U) (hXB : Disjoint X B)
    (hXS : Disjoint X S) (hUB : Disjoint U B) (hUS : Disjoint U S)
    (hBS : Disjoint B S)
    (hs : DSep (bar G (A ∪ X)) U (A ∪ B) (X ∪ S)) :
    act M (A ∪ X) U (B ∪ S) = act M (A ∪ X) U S ∧
      Free A (act M (A ∪ X) U S) := by
  constructor
  · apply act_obs M dc hG (jd hAU hXU) (jd hAB hXB) (jd hAS hXS) hUB hUS hBS
    apply sepPart hs subset_union_right
    · intro i hi; simp only [mem_union] at hi ⊢; tauto
    · intro i hi; simp only [mem_union] at hi ⊢; tauto
  · apply action_free_subset M dc hG hAU hAX hAS hXU hXS hUS
    exact sepFirst hs

end

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)

include dc hG in
private theorem cancellation_kernels {Q : Fin 10 → Finset (Fin n)}
    (hq : Binding Q t y) (hw : W_1_1_1.HoldsSets G Q) :
    let I := (Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7)
    let f := act M I (Q 0) (Q 8 ∪ Q 9)
    let g := act M (I ∪ Q 0) (Q 1) (Q 4 ∪ Q 5)
    (act M I (Q 0 ∪ Q 1) ((Q 4 ∪ Q 5) ∪ (Q 8 ∪ Q 9)) = f * g) ∧
    (act M I (Q 0) ((Q 4 ∪ Q 5) ∪ (Q 8 ∪ Q 9)) = f) ∧
    Free (Q 2 ∪ Q 4) f ∧ Free (Q 3 ∪ Q 5) f ∧
    Free (Q 6 ∪ Q 8) g ∧ Free (Q 7 ∪ Q 9) g := by
  dsimp only
  have d := hq.disjoint
  simp only [W_1_1_1, Crit.HoldsSets, Mut.graphSets, roleUnion,
    List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
    union_empty, under_empty, bar_empty] at hw
  have hF := hw.2.1
  have hK := hw.2.2.1
  have redF : act M ((Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7)) (Q 0)
      ((Q 4 ∪ Q 5) ∪ (Q 8 ∪ Q 9)) =
      act M ((Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7)) (Q 0) (Q 8 ∪ Q 9) ∧
      Free (Q 2 ∪ Q 3)
        (act M ((Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7)) (Q 0) (Q 8 ∪ Q 9)) := by
    apply kernel_reduce M dc hG
    all_goals
      try { (try simp only [disjoint_union_left, disjoint_union_right]); repeat' first | apply And.intro | (apply d; decide) }
    simpa only [union_assoc, union_left_comm, union_comm] using hF
  have redK : act M ((Q 6 ∪ Q 7) ∪ (Q 2 ∪ Q 3 ∪ Q 0)) (Q 1)
      ((Q 8 ∪ Q 9) ∪ (Q 4 ∪ Q 5)) =
      act M ((Q 6 ∪ Q 7) ∪ (Q 2 ∪ Q 3 ∪ Q 0)) (Q 1) (Q 4 ∪ Q 5) ∧
      Free (Q 6 ∪ Q 7)
        (act M ((Q 6 ∪ Q 7) ∪ (Q 2 ∪ Q 3 ∪ Q 0)) (Q 1) (Q 4 ∪ Q 5)) := by
    apply kernel_reduce M dc hG
    all_goals
      try { (try simp only [disjoint_union_left, disjoint_union_right]); repeat' first | apply And.intro | (apply d; decide) }
    simpa only [union_assoc, union_left_comm, union_comm] using hK
  have redK' : act M (((Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7)) ∪ Q 0) (Q 1)
      ((Q 4 ∪ Q 5) ∪ (Q 8 ∪ Q 9)) =
      act M (((Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7)) ∪ Q 0) (Q 1) (Q 4 ∪ Q 5) := by
    simpa only [union_assoc, union_left_comm, union_comm] using redK.1
  have fg : act M ((Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7)) (Q 1)
      (Q 0 ∪ ((Q 4 ∪ Q 5) ∪ (Q 8 ∪ Q 9))) =
      act M (((Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7)) ∪ Q 0) (Q 1)
        ((Q 4 ∪ Q 5) ∪ (Q 8 ∪ Q 9)) := by
    apply act_exchange M dc hG
    all_goals
      try { (try simp only [disjoint_union_left, disjoint_union_right]); repeat' first | apply And.intro | (apply d; decide) }
    simpa only [union_assoc, union_left_comm, union_comm] using hw.1.symm
  refine ⟨?_, redF.1, ?_, ?_, ?_, ?_⟩
  · rw [act_chain, redF.1, fg, redK']
  · apply Free.union (redF.2.subset subset_union_left)
    apply act_free M
    all_goals
      simp only [disjoint_union_left, disjoint_union_right]
      repeat' first | apply And.intro | (apply d; decide)
  · apply Free.union (redF.2.subset subset_union_right)
    apply act_free M
    all_goals
      simp only [disjoint_union_left, disjoint_union_right]
      repeat' first | apply And.intro | (apply d; decide)
  · have h : Free (Q 6)
        (act M (((Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7)) ∪ Q 0) (Q 1) (Q 4 ∪ Q 5)) := by
      simpa only [union_assoc, union_left_comm, union_comm] using redK.2.subset subset_union_left
    apply Free.union h
    apply act_free M
    all_goals
      simp only [disjoint_union_left, disjoint_union_right]
      repeat' first | apply And.intro | (apply d; decide)
  · have h : Free (Q 7)
        (act M (((Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7)) ∪ Q 0) (Q 1) (Q 4 ∪ Q 5)) := by
      simpa only [union_assoc, union_left_comm, union_comm] using redK.2.subset subset_union_right
    apply Free.union h
    apply act_free M
    all_goals
      simp only [disjoint_union_left, disjoint_union_right]
      repeat' first | apply And.intro | (apply d; decide)

end

noncomputable section
set_option maxHeartbeats 1000000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {A B C D : Finset ι} {g : Fn V}
variable (M : Model G V)

theorem four_drop (hab : Disjoint A B) (hcd : Disjoint C D) (hbc : Disjoint B C)
    (hw : P M B A = P M B ∅) (hv : P M D C = P M D ∅)
    (hgB : Free B g) (hgD : Free D g) :
    av M (A ∪ B) ∅ (av M (C ∪ D) ∅ g) = av M A ∅ (av M C ∅ g) := by
  rw [four_average M hab hcd hbc hw hv,
    av_const M (disjoint_empty_right _) hgD,
    av_const M (disjoint_empty_right _) hgB]

end

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)

include dc hG in
private theorem cancellation_value {Q : Fin 10 → Finset (Fin n)}
    (hq : Binding Q t y) (hw : W_1_1_1.HoldsSets G Q) :
    value M ∅ ({t} ∪ {y}) (Q 2 ∪ Q 6) (Q 3 ∪ Q 7) (Q 4 ∪ Q 8) (Q 5 ∪ Q 9) =
      value M ∅ {t} (Q 2 ∪ Q 6) (Q 3 ∪ Q 7) (Q 4 ∪ Q 8) (Q 5 ∪ Q 9) *
        value M {t} {y} (Q 2 ∪ Q 6) (Q 3 ∪ Q 7) (Q 4) (Q 5) := by
  have d := hq.disjoint
  have hk := cancellation_kernels M dc hG hq hw
  dsimp only at hk
  have hab := hw
  simp only [W_1_1_1, Crit.HoldsSets, Mut.graphSets, roleUnion,
    List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
    union_empty, under_empty, bar_empty] at hab
  have w₁ : P M (Q 6 ∪ Q 8) (Q 2 ∪ Q 4) = P M (Q 6 ∪ Q 8) ∅ := by
    apply indep M dc hG hab.2.2.2.1.symm
    simp only [disjoint_union_left, disjoint_union_right]
    repeat' first | apply And.intro | (apply d; decide)
  have w₂ : P M (Q 7 ∪ Q 9) (Q 3 ∪ Q 5) = P M (Q 7 ∪ Q 9) ∅ := by
    apply indep M dc hG hab.2.2.2.2.symm
    simp only [disjoint_union_left, disjoint_union_right]
    repeat' first | apply And.intro | (apply d; decide)
  have w₃ : P M (Q 6) (Q 2 ∪ Q 4) = P M (Q 6) ∅ := by
    apply indep M dc hG (sepFirst hab.2.2.2.1).symm
    simp only [disjoint_union_left, disjoint_union_right]
    repeat' first | apply And.intro | (apply d; decide)
  have w₄ : P M (Q 7) (Q 3 ∪ Q 5) = P M (Q 7) ∅ := by
    apply indep M dc hG (sepFirst hab.2.2.2.2).symm
    simp only [disjoint_union_left, disjoint_union_right]
    repeat' first | apply And.intro | (apply d; decide)
  have drop : value M {t} {y} (Q 2 ∪ Q 6) (Q 3 ∪ Q 7) (Q 4) (Q 5) =
      av M (Q 2 ∪ Q 4) ∅ (av M (Q 3 ∪ Q 5) ∅
        (act M (((Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7)) ∪ Q 0) (Q 1) (Q 4 ∪ Q 5))) := by
    rw [← hq.treatment, ← hq.outcome]
    unfold value
    rw [show (Q 2 ∪ Q 6) ∪ Q 4 = (Q 2 ∪ Q 4) ∪ Q 6 by ac_rfl,
      show (Q 3 ∪ Q 7) ∪ Q 5 = (Q 3 ∪ Q 5) ∪ Q 7 by ac_rfl,
      show (Q 2 ∪ Q 6) ∪ (Q 3 ∪ Q 7) ∪ Q 0 =
        ((Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7)) ∪ Q 0 by ac_rfl]
    apply four_drop M _ _ _ w₃ w₄ (hk.2.2.2.2.1.subset subset_union_left)
      (hk.2.2.2.2.2.subset subset_union_left)
    all_goals
      simp only [disjoint_union_left, disjoint_union_right]
      repeat' first | apply And.intro | (apply d; decide)
  rw [drop, ← hq.treatment, ← hq.outcome]
  unfold value
  rw [show (Q 2 ∪ Q 6) ∪ (Q 4 ∪ Q 8) = (Q 2 ∪ Q 4) ∪ (Q 6 ∪ Q 8) by ac_rfl,
    show (Q 3 ∪ Q 7) ∪ (Q 5 ∪ Q 9) = (Q 3 ∪ Q 5) ∪ (Q 7 ∪ Q 9) by ac_rfl,
    show (Q 2 ∪ Q 6) ∪ (Q 3 ∪ Q 7) ∪ ∅ = (Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7) by simp only [union_empty]; ac_rfl,
    show (Q 4 ∪ Q 8) ∪ (Q 5 ∪ Q 9) = (Q 4 ∪ Q 5) ∪ (Q 8 ∪ Q 9) by ac_rfl,
    hk.1, hk.2.1]
  apply four_product M _ _ _ _ _ _ _ _ w₁ w₂ hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2.1 hk.2.2.2.2.2
  all_goals
    simp only [disjoint_union_left, disjoint_union_right]
    repeat' first | apply And.intro | (apply d; decide)

end

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)

private theorem bind_ten {Q : Fin 10 → Finset (Fin n)} (hq : Binding Q t y) :
    Binding (regroup ![[0], [1], [2, 6], [3, 7], [4], [5]] Q) t y := by
  constructor
  · simpa [regroup, roleUnion] using hq.treatment
  · simpa [regroup, roleUnion] using hq.outcome
  · intro i j hij
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by revert i j; decide) with
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by revert j; decide) with
        rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first | exact (hij rfl).elim |
        (try simp [regroup, roleUnion, disjoint_union_left, disjoint_union_right];
         repeat' first | apply And.intro | (apply hq.disjoint; decide))


include dc hG in
private theorem middle_base {R : Fin 8 → Finset (Fin n)} (hr : Binding R t y)
    (hc : GraphCond.viaTwo 2 3 W_1_1_1 ![[0], [1], [2, 6], [3, 7], [4], [5]]
      (GraphCond.PrunedBy C_1_1_1.sets D_1_1_1) n G R) :
    value M ∅ ({t} ∪ {y}) (R 2 ∪ R 6) (R 3 ∪ R 7) (R 4) (R 5) =
      value M ∅ {t} (R 2 ∪ R 6) (R 3 ∪ R 7) (R 4) (R 5) * M.effect t y := by
  obtain ⟨S,hS,S',hS',hw,hm⟩ := hc
  let Q := isolateSet (isolateSet R 2 S) 3 S'
  have hq : Binding Q t y := bind_split (bind_split hr 2 hS) 3 hS'
  change W_1_1_1.HoldsSets G Q at hw
  change GraphCond.PrunedBy C_1_1_1.sets D_1_1_1 n G
    (regroup ![[0], [1], [2,6], [3,7], [4], [5]] Q) at hm
  have he := deep_pruned M dc hG (bind_ten hq) hm
  have he' : value M {t} {y} (Q 2 ∪ Q 6) (Q 3 ∪ Q 7) (Q 4) (Q 5) = M.effect t y := by
    simpa [regroup, roleUnion] using he
  have h := cancellation_value M dc hG hq hw
  rw [he'] at h
  have ea : Q 4 ∪ Q 8 = R 4 := by
    change (R 4 \ S) ∪ S = R 4
    exact sdiff_union_of_subset hS
  have eb : Q 5 ∪ Q 9 = R 5 := by
    change (R 5 \ S') ∪ S' = R 5
    exact sdiff_union_of_subset hS'
  rw [ea,eb] at h
  exact h

include dc hG in
private theorem middle_pruned {R : Fin 8 → Finset (Fin n)} (hr : Binding R t y)
    (hc : H_1_1 n G R) :
    value M ∅ ({t} ∪ {y}) (R 2 ∪ R 6) (R 3 ∪ R 7) (R 4) (R 5) =
      value M ∅ {t} (R 2 ∪ R 6) (R 3 ∪ R 7) (R 4) (R 5) * M.effect t y := by
  induction hc with
  | base R hc =>
    rcases hc with hf | hs
    · exact hf.elim
    · exact middle_base M dc hG hr hs
  | step R i v hv hd _ ih =>
    have hf : D_1_1 i = .ff := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hf] at hd
    exact hd.elim

private theorem regroup_eight (Q : Fin 8 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3], [4], [5], [6], [7]] Q = Q := by
  funext i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by revert i; decide) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]

include dc hG in
private theorem joint_base {R : Fin 6 → Finset (Fin n)} (hr : Binding R t y)
    (hc : GraphCond.viaTwo 0 1 W_1_1 ![[0],[1],[2],[3],[4],[5],[6],[7]] H_1_1 n G R) :
    value M ∅ ({t} ∪ {y}) (R 2) (R 3) (R 4) (R 5) =
      value M ∅ {t} (R 2) (R 3) (R 4) (R 5) * M.effect t y := by
  obtain ⟨S,hS,S',hS',_,hm⟩ := hc
  let Q := isolateSet (isolateSet R 0 S) 1 S'
  have hq : Binding Q t y := bind_split (bind_split hr 0 hS) 1 hS'
  change H_1_1 n G (regroup ![[0],[1],[2],[3],[4],[5],[6],[7]] Q) at hm
  rw [regroup_eight] at hm
  have h := middle_pruned M dc hG hq hm
  have ea : Q 2 ∪ Q 6 = R 2 := by
    change (R 2 \ S) ∪ S = R 2
    exact sdiff_union_of_subset hS
  have eb : Q 3 ∪ Q 7 = R 3 := by
    change (R 3 \ S') ∪ S' = R 3
    exact sdiff_union_of_subset hS'
  rw [ea,eb] at h
  exact h

include dc hG in
private theorem joint_pruned {R : Fin 6 → Finset (Fin n)} (hr : Binding R t y)
    (hc : H_1 n G R) :
    value M ∅ ({t} ∪ {y}) (R 2) (R 3) (R 4) (R 5) =
      value M ∅ {t} (R 2) (R 3) (R 4) (R 5) * M.effect t y := by
  induction hc with
  | base R hc =>
    rcases hc with hf | hs
    · exact hf.elim
    · exact joint_base M dc hG hr hs
  | step R i v hv hd _ ih =>
    rw [joint_remove M dc hG hr i v hv hd _ Subset.rfl,
      joint_remove M dc hG hr i v hv hd _ subset_union_left]
    exact ih (bind_remove hr i v)

end

theorem sufficient : Formula.SetSufficient F H := by
  apply sufficient_of_interventional_stage
  intro hdo n G hG Q t y hq hc card M
  exact joint_pruned M (hdo n card) hG hq hc


end Auxiliary26

theorem sufficient_step1 : Formula.SetSufficient F
    (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] H_1) :=
  sufficient_step1_of_joint Auxiliary26.sufficient

namespace Fourth
open Auxiliary26
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B E : Finset ι}

def num (T Y A B : Finset ι) : Fn V :=
  av M A ∅ (av M B ∅ (P M T (A ∪ B) * act M T Y A))
def rat (T Y A B : Finset ι) : Fn V := num M T Y A B / qObs M T A B

theorem num_total (hab : Disjoint A B) : num M T Y A B =
    total (A ∪ B) (P M A ∅ * (P M B ∅ * (P M T (A ∪ B) * act M T Y A))) := by
  unfold num av
  rw [← total_mul (Pfree M (de hab.symm)), ← total_union hab]

theorem total_num (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B) :
    total Y (num M T Y A B) = qObs M T A B := by
  unfold num av qObs
  rw [total_comm hya, total_mul (Pfree M (de hya)),
    total_comm hyb, total_mul (Pfree M (de hyb)),
    total_mul (Pfree M (dj hyt (dj hya hyb)))]
  have e : total Y (act M T Y A) = 1 := by
    have h := total_act M hyt (by simpa using hya) (Y := ∅) (S := A)
    rw [union_empty] at h
    rw [h]
    funext x
    simp only [act, cond, empty_union, Pi.one_apply]
    exact div_self (M.marg_doJoint_pos _ _ _).ne'
  rw [e, mul_one]
  rfl

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG in
theorem inner_drop
    (het : Disjoint E T) (hey : Disjoint E Y) (hea : Disjoint E A)
    (heb : Disjoint E B) (hta : Disjoint T A) (htb : Disjoint T B)
    (hab : Disjoint A B)
    (hc : (DSep G T E (A ∪ B) ∧ P M E A = act M T E A) ∨
      (act M T Y (E ∪ A) = act M T Y A ∧ DSep G E B A)) :
    av M E A (P M T (E ∪ (B ∪ A)) * act M T Y (E ∪ A)) =
      P M T (B ∪ A) * act M T Y A := by
  rcases hc with ⟨hs,hw⟩ | ⟨hy,hs⟩
  · have ht := obs M dc hG (by simpa only [union_comm A B] using hs)
      het.symm (dj htb hta) (dj heb hea)
    rw [ht, av_mul M (Pfree M (dj het (dj heb hea))) A,
      av_act M het (dj hey hea) hw]
  · rw [hy, mul_comm, av_mul M (act_free M het (dj hey hea)) A,
      collapse M dc hG (dj het (dj heb hea)) (dj htb hta) hab.symm (Or.inr hs),
      mul_comm]

include dc hG in
theorem num_dropA
    (het : Disjoint E T) (hey : Disjoint E Y) (hea : Disjoint E A)
    (heb : Disjoint E B) (hta : Disjoint T A) (htb : Disjoint T B)
    (hab : Disjoint A B)
    (hc : (DSep G T E (A ∪ B) ∧ P M E A = act M T E A) ∨
      (act M T Y (E ∪ A) = act M T Y A ∧ DSep G E B A)) :
    num M T Y (A ∪ E) B = num M T Y A B := by
  unfold num
  rw [av_split0 M hea.symm,
    show (A ∪ E) ∪ B = E ∪ (B ∪ A) by ac_rfl, union_comm A E,
    av_comm M (A := E) (B := B) (Z := A) (S := ∅)
      (de heb) (by simpa using dj heb.symm hab.symm),
    inner_drop M dc hG het hey hea heb hta htb hab hc, union_comm B A]

include dc hG in
theorem num_dropB
    (het : Disjoint E T) (hey : Disjoint E Y) (hea : Disjoint E A)
    (heb : Disjoint E B) (hta : Disjoint T A) (htb : Disjoint T B)
    (hab : Disjoint A B)
    (hc : DSep G T E (A ∪ B) ∨ DSep G E A B) :
    num M T Y A (B ∪ E) = num M T Y A B := by
  unfold num
  rw [av_split0 M heb.symm, show A ∪ (B ∪ E) = E ∪ (A ∪ B) by ac_rfl,
    mul_comm (P M T _) _, av_mul M (act_free M het (dj hey hea)) B,
    collapse M dc hG (dj het (dj hea heb)) (dj hta htb) hab hc, mul_comm]

include dc hG in
theorem constant (hty : Disjoint T Y) (hta : Disjoint T A)
    (htb : Disjoint T B) (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hs : DSep (bar G T) Y A T) :
    rat M T Y A B = act M T Y ∅ := by
  have hy := act_obs M dc hG hty hta (disjoint_empty_right _)
    hya (disjoint_empty_right _) (disjoint_empty_right _)
    (by simpa only [union_empty] using hs)
  rw [union_empty] at hy
  unfold rat num qObs
  rw [hy, mul_comm (P M T _) _,
    av_mul M (act_free M htb.symm (de hyb.symm)) ∅,
    av_mul M (act_free M hta.symm (de hya.symm)) ∅]
  rw [mul_comm]
  exact div_cancel _ _ (qObs_pos M T A B)

variable {S : Finset ι}

include dc hG in
theorem split_ratio
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hts : Disjoint T S) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hys : Disjoint Y S) (hab : Disjoint A B) (has : Disjoint A S)
    (hsb : Disjoint S B)
    (hw : DSep G T A (B ∪ S))
    (hy : DSep (bar G T) Y S (T ∪ A))
    (hi : DSep G A S ∅) (ha : DSep (bar G T) A T ∅) :
    rat M T Y (A ∪ S) B = act M T Y ∅ := by
  have eT : P M T ((A ∪ S) ∪ B) = P M T (S ∪ B) := by
    rw [show (A ∪ S) ∪ B = A ∪ (B ∪ S) by ac_rfl,
      obs M dc hG hw hta (dj htb hts) (dj hab has), union_comm B S]
  have eY := act_obs M dc hG hty hts hta hys hya has.symm hy
  have eS := indep M dc hG hi.symm has.symm
  have eA : P M A ∅ = act M T A ∅ := by
    have e := act_drop M dc hG (T := ∅) (X := T) (Y := A) (S := ∅)
      (by simp) (by simp) (by simp) hta.symm (by simp) (by simp)
      (by simp only [bar_empty, ancestors_empty, notMem_empty, and_false, exists_false, not_false_eq_true])
      (by simpa only [union_empty, empty_union] using ha)
    simpa only [union_empty, act_empty] using e.symm
  let k := av M S ∅ (av M B ∅ (P M T (S ∪ B)))
  have hk : Free A k :=
    av_free M (de has) (av_free M (de hab) (Pfree M (dj hta.symm (dj has hab))))
  have den : qObs M T (A ∪ S) B = k := by
    unfold qObs
    rw [av_split0 M has, eT, av_change M eS, av_const M (by simp) hk]
  have en : num M T Y (A ∪ S) B = k * act M T Y ∅ := by
    unfold num
    rw [av_split0 M has, eT, union_comm A S, eY,
      mul_comm (P M T _) _, av_mul M (act_free M htb.symm (dj hyb.symm hab.symm)) ∅,
      av_change M eS,
      av_mul M (act_free M hts.symm (dj hys.symm has.symm)) ∅]
    change av M A ∅ (act M T Y A * k) = _
    rw [mul_comm, av_mul M hk ∅]
    congr 1
    have h := av_act M hta.symm (de hya.symm) eA
    simpa only [union_empty] using h
  rw [rat, en, den]
  exact div_cancel k _ (av_pos M S ∅ (av_pos M B ∅ (Ppos M T (S ∪ B))))

include dc hG in
theorem weight_action
    (het : Disjoint E T) (hea : Disjoint E A) (hta : Disjoint T A)
    (hc : ((¬ ∃ i ∈ T, i ∈ ancestors G A) ∧ DSep (bar G T) E T A) ∨
      (DSep G E T A ∧ DSep (under G T) E T A)) :
    P M E A = act M T E A := by
  rcases hc with ⟨hn,hs⟩ | ⟨hs,hu⟩
  · have e := act_drop M dc hG (T := ∅) (X := T) (Y := E) (S := A)
      (by simp) (by simp) (by simp) het hea hta
      (by simpa only [bar_empty] using hn) (by simpa only [union_empty, empty_union] using hs)
    simpa only [union_empty, act_empty] using e.symm
  · rw [← exchange M dc hG hu het hea hta,
      obs M dc hG hs het hea hta]

include dc hG in
theorem rat_dropA
    (het : Disjoint E T) (hey : Disjoint E Y) (hea : Disjoint E A)
    (heb : Disjoint E B) (hta : Disjoint T A) (htb : Disjoint T B)
    (hty : Disjoint T Y) (hya : Disjoint Y A) (hab : Disjoint A B)
    (hd : (DSep G T E (A ∪ B) ∧
      (((¬ ∃ i ∈ T, i ∈ ancestors G A) ∧ DSep (bar G T) E T A) ∨
        (DSep G E T A ∧ DSep (under G T) E T A))) ∨
      (DSep (bar G T) Y E (T ∪ A) ∧ DSep G E B A)) :
    rat M T Y (A ∪ E) B = rat M T Y A B := by
  have hc : (DSep G T E (A ∪ B) ∧ P M E A = act M T E A) ∨
      (act M T Y (E ∪ A) = act M T Y A ∧ DSep G E B A) := by
    rcases hd with ⟨hs,hw⟩ | ⟨hs,hb⟩
    · exact Or.inl ⟨hs, weight_action M dc hG het hea hta hw⟩
    · exact Or.inr ⟨act_obs M dc hG hty het.symm hta hey.symm hya hea hs, hb⟩
  have hd' : DSep G T E (A ∪ B) ∨ DSep G E B A :=
    hd.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  unfold rat
  rw [num_dropA M dc hG het hey hea heb hta htb hab hc,
    qObs_drop M dc hG hea heb het hab hta htb hd']

include dc hG in
theorem rat_dropB
    (het : Disjoint E T) (hey : Disjoint E Y) (hea : Disjoint E A)
    (heb : Disjoint E B) (hta : Disjoint T A) (htb : Disjoint T B)
    (hab : Disjoint A B)
    (hc : DSep G T E (A ∪ B) ∨ DSep G E A B) :
    rat M T Y A (B ∪ E) = rat M T Y A B := by
  unfold rat
  rw [num_dropB M dc hG het hey hea heb hta htb hab hc,
    qObs_swap M (dj hab hea.symm),
    qObs_drop M dc hG heb hea het hab.symm htb hta
      (by simpa only [union_comm A B] using hc), qObs_swap M hab.symm]

end

end Fourth

namespace FourthNew
open Auxiliary26
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B C E S F' : Finset ι}

def den (T A B C : Finset ι) : Fn V :=
  av M A ∅ (av M (B ∪ C) ∅ (act M C T (A ∪ B)))
def num (T Y A B C : Finset ι) : Fn V :=
  av M A ∅ (av M (B ∪ C) ∅ (act M C T (A ∪ B) * act M T Y A))
def rat (T Y A B C : Finset ι) : Fn V := num M T Y A B C / den M T A B C

theorem num_total (hab : Disjoint A (B ∪ C)) : num M T Y A B C =
    total (A ∪ (B ∪ C)) (P M A ∅ *
      (P M (B ∪ C) ∅ * (act M C T (A ∪ B) * act M T Y A))) := by
  unfold num av
  rw [← total_mul (Pfree M (de hab.symm)), ← total_union hab]

theorem total_num (hyt : Disjoint Y T) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (hyc : Disjoint Y C) :
    total Y (num M T Y A B C) = den M T A B C := by
  unfold num den av
  rw [total_comm hya, total_mul (Pfree M (de hya)),
    total_comm (dj hyb hyc), total_mul (Pfree M (de (dj hyb hyc))),
    total_mul (act_free M hyc (dj hyt (dj hya hyb)))]
  have e : total Y (act M T Y A) = 1 := by
    have h := total_act M hyt (by simpa using hya) (Y := ∅) (S := A)
    rw [union_empty] at h
    rw [h]
    funext x
    simp only [act, cond, empty_union, Pi.one_apply]
    exact div_self (M.marg_doJoint_pos _ _ _).ne'
  rw [e, mul_one]

theorem den_pos (T A B C : Finset ι) (x : ∀ j, V j) :
    0 < den M T A B C x :=
  av_pos M _ _ (av_pos M _ _ (act_pos M _ _ _)) x

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG in
theorem constant (hty : Disjoint T Y) (hta : Disjoint T A)
    (htb : Disjoint T B) (htc : Disjoint T C) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (hyc : Disjoint Y C)
    (hs : DSep (bar G T) Y A T) :
    rat M T Y A B C = act M T Y ∅ := by
  have hy := act_obs M dc hG hty hta (disjoint_empty_right _)
    hya (disjoint_empty_right _) (disjoint_empty_right _)
    (by simpa only [union_empty] using hs)
  rw [union_empty] at hy
  unfold rat num den
  rw [hy, mul_comm (act M C T _) _,
    av_mul M (act_free M (jd htb.symm htc.symm) (de (jd hyb.symm hyc.symm))) ∅,
    av_mul M (act_free M hta.symm (de hya.symm)) ∅, mul_comm]
  exact div_cancel _ _ (den_pos M T A B C)

include dc hG in
theorem part_weight
    (hec : Disjoint E C) (hef : Disjoint E F') (hea : Disjoint E A)
    (heb : Disjoint E B) (hcf : Disjoint C F') (hca : Disjoint C A)
    (hcb : Disjoint C B) (hfa : Disjoint F' A) (hfb : Disjoint F' B)
    (hab : Disjoint A B)
    (hn : ¬ ∃ i ∈ F', i ∈ ancestors (bar G C) A)
    (hs : DSep (bar G (C ∪ F')) E F' (A ∪ C))
    (hb : DSep (bar G (C ∪ F')) E B (A ∪ C ∪ F')) :
    act M C E A = act M (C ∪ F') E (A ∪ B) := by
  have e₁ := act_drop M dc hG hec.symm hcf hca hef hea hfa hn
    (by simpa only [union_comm F' C, union_comm A C] using hs)
  have e₂ := act_obs M dc hG (jd hec.symm hef.symm) (jd hcb hfb)
    (jd hca hfa) heb hea hab.symm
    (by simpa only [show A ∪ C ∪ F' = (C ∪ F') ∪ A by ac_rfl] using hb)
  rw [union_comm F' C] at e₁
  rw [union_comm B A] at e₂
  exact e₁.symm.trans e₂.symm

include dc hG in
theorem inner_dropA
    (het : Disjoint E T) (hey : Disjoint E Y) (hea : Disjoint E A)
    (heb : Disjoint E B) (hec : Disjoint E C) (hta : Disjoint T A)
    (htb : Disjoint T B) (htc : Disjoint T C) (hca : Disjoint C A)
    (hcb : Disjoint C B) (hab : Disjoint A B)
    (hc : (DSep (bar G C) T E (C ∪ (A ∪ B)) ∧
        P M E A = act M T E A) ∨
      (act M T Y (E ∪ A) = act M T Y A ∧
        P M E A = act M C E (A ∪ B))) :
    av M E A (act M C T (E ∪ (A ∪ B)) * act M T Y (E ∪ A)) =
      act M C T (A ∪ B) * act M T Y A := by
  rcases hc with ⟨hs,hw⟩ | ⟨hy,hw⟩
  · have ht := act_obs M dc hG htc.symm hec.symm (dj hca hcb)
      het.symm (dj hta htb) (dj hea heb) hs
    rw [ht, av_mul M (act_free M hec (dj het (dj hea heb))) A,
      av_act M het (dj hey hea) hw]
  · rw [hy, mul_comm, av_mul M (act_free M het (dj hey hea)) A,
      av_act M hec (dj het (dj hea heb)) hw, mul_comm]

include dc hG in
theorem num_dropA
    (het : Disjoint E T) (hey : Disjoint E Y) (hea : Disjoint E A)
    (heb : Disjoint E B) (hec : Disjoint E C) (hta : Disjoint T A)
    (htb : Disjoint T B) (htc : Disjoint T C) (hca : Disjoint C A)
    (hcb : Disjoint C B) (hab : Disjoint A B)
    (hc : (DSep (bar G C) T E (C ∪ (A ∪ B)) ∧
        P M E A = act M T E A) ∨
      (act M T Y (E ∪ A) = act M T Y A ∧
        P M E A = act M C E (A ∪ B))) :
    num M T Y (A ∪ E) B C = num M T Y A B C := by
  unfold num
  rw [av_split0 M hea.symm, show (A ∪ E) ∪ B = E ∪ (A ∪ B) by ac_rfl,
    union_comm A E,
    av_comm M (A := E) (B := B ∪ C) (Z := A) (S := ∅)
      (de (dj heb hec)) (by simpa using jd (dj heb.symm hab.symm) (dj hec.symm hca)),
    inner_dropA M dc hG het hey hea heb hec hta htb htc hca hcb hab hc]

include dc hG in
theorem num_dropB
    (het : Disjoint E T) (hey : Disjoint E Y) (hea : Disjoint E A)
    (heb : Disjoint E B) (hec : Disjoint E C) (hta : Disjoint T A)
    (htb : Disjoint T B) (htc : Disjoint T C) (hca : Disjoint C A)
    (hcb : Disjoint C B) (hab : Disjoint A B)
    (hc : DSep (bar G C) T E (C ∪ (A ∪ B)) ∨
      P M E (B ∪ C) = act M C E (A ∪ B)) :
    num M T Y A (B ∪ E) C = num M T Y A B C := by
  unfold num
  rw [show (B ∪ E) ∪ C = (B ∪ C) ∪ E by ac_rfl,
    av_split0 M (jd heb.symm hec.symm),
    show A ∪ (B ∪ E) = E ∪ (A ∪ B) by ac_rfl,
    mul_comm (act M C T _) _, av_mul M (act_free M het (dj hey hea)) (B ∪ C)]
  rcases hc with hs | hw
  · have ht := act_obs M dc hG htc.symm hec.symm (dj hca hcb)
      het.symm (dj hta htb) (dj hea heb) hs
    rw [ht, av_const M (dj heb hec) (act_free M hec (dj het (dj hea heb))), mul_comm]
  · rw [av_act M hec (dj het (dj hea heb)) hw, mul_comm]

include dc hG in
theorem rat_of_num (hy : Disjoint Y (A ∪ (B ∪ C)))
    {A' B' : Finset ι} (hyt : Disjoint Y T)
    (hy' : Disjoint Y (A' ∪ (B' ∪ C)))
    (he : num M T Y A B C = num M T Y A' B' C) :
    rat M T Y A B C = rat M T Y A' B' C := by
  obtain ⟨hya,hyb,hyc⟩ := (by simpa only [disjoint_union_right] using hy)
  obtain ⟨hya',hyb',_⟩ := (by simpa only [disjoint_union_right] using hy')
  unfold rat
  rw [← total_num M hyt hya hyb hyc, ← total_num M hyt hya' hyb' hyc, he]

include dc hG in
theorem split_ratio
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (htc : Disjoint T C) (hts : Disjoint T S) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (hyc : Disjoint Y C) (hys : Disjoint Y S)
    (hab : Disjoint A B) (hac : Disjoint A C) (has : Disjoint A S)
    (hbc : Disjoint B C) (hsb : Disjoint S B) (hsc : Disjoint S C)
    (hw : DSep (bar G C) T A (B ∪ S ∪ C))
    (hy : DSep (bar G T) Y S (T ∪ A))
    (hi : DSep G A S ∅) (ha : DSep (bar G T) A T ∅) :
    rat M T Y (A ∪ S) B C = act M T Y ∅ := by
  have eT : act M C T ((A ∪ S) ∪ B) = act M C T (S ∪ B) := by
    rw [show (A ∪ S) ∪ B = A ∪ (S ∪ B) by ac_rfl]
    exact act_obs M dc hG htc.symm hac.symm (dj hsc.symm hbc.symm)
      hta (dj hts htb) (dj has hab)
      (by simpa only [show B ∪ S ∪ C = C ∪ (S ∪ B) by ac_rfl] using hw)
  have eY := act_obs M dc hG hty hts hta hys hya has.symm hy
  have eS := indep M dc hG hi.symm has.symm
  have eA : P M A ∅ = act M T A ∅ := by
    have e := act_drop M dc hG (T := ∅) (X := T) (Y := A) (S := ∅)
      (by simp) (by simp) (by simp) hta.symm (by simp) (by simp)
      (by simp only [bar_empty, ancestors_empty, notMem_empty, and_false, exists_false, not_false_eq_true])
      (by simpa only [union_empty, empty_union] using ha)
    simpa only [union_empty, act_empty] using e.symm
  let k := av M S ∅ (av M (B ∪ C) ∅ (act M C T (S ∪ B)))
  have hk : Free A k :=
    av_free M (de has) (av_free M (de (dj hab hac))
      (act_free M hac (dj hta.symm (dj has hab))))
  have ed : den M T (A ∪ S) B C = k := by
    unfold den
    rw [av_split0 M has, eT, av_change M eS, av_const M (by simp) hk]
  have en : num M T Y (A ∪ S) B C = k * act M T Y ∅ := by
    unfold num
    rw [av_split0 M has, eT, union_comm A S, eY,
      mul_comm (act M C T _) _,
      av_mul M (act_free M (jd htb.symm htc.symm)
        (dj (jd hyb.symm hyc.symm) (jd hab.symm hac.symm))) ∅,
      av_change M eS, av_mul M (act_free M hts.symm (dj hys.symm has.symm)) ∅]
    change av M A ∅ (act M T Y A * k) = _
    rw [mul_comm, av_mul M hk ∅]
    congr 1
    have h := av_act M hta.symm (de hya.symm) eA
    simpa only [union_empty] using h
  rw [rat, en, ed]
  exact div_cancel k _ (av_pos M S ∅ (av_pos M (B ∪ C) ∅ (act_pos M C T (S ∪ B))))
end
end FourthNew
namespace FourthNew
open Auxiliary26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {t y : Fin n}

include dc hG in
theorem someA {Q : Fin 6 → Finset (Fin n)} (hq : Binding Q t y)
    (hc : GraphCond.somePart 2
      (.and (.dsep ⟨[], []⟩ [5] [4] [2])
        (.and (.dsep ⟨[], [4]⟩ [5] [4] [2])
          (.and (.not (.anc ⟨[4], []⟩ 6 2))
            (.and (.dsep ⟨[4, 6], []⟩ [5] [6] [2, 4])
              (.and (.dsep ⟨[4, 6], []⟩ [5] [3] [2, 4, 6])
                (.dsep ⟨[0], []⟩ [1] [5] [0, 2])))))) n G Q) :
    act M (Q 0) (Q 1) (Q 5 ∪ Q 2) = act M (Q 0) (Q 1) (Q 2) ∧
      P M (Q 5) (Q 2) = act M (Q 4) (Q 5) (Q 2 ∪ Q 3) := by
  obtain ⟨S,hS,hs⟩ := hc
  let R := isolateSet Q 2 S
  have hr : Binding R t y := Auxiliary26.bind_split hq 2 hS
  have old (j : Fin 6) (hj : j ≠ 4) : R j.castSucc = Q j := by
    simp only [R, isolateSet, Fin.snoc_castSucc]
    exact Function.update_of_ne hj _ _
  have r₀ : R 0 = Q 0 := old 0 (by decide)
  have r₁ : R 1 = Q 1 := old 1 (by decide)
  have r₂ : R 2 = Q 2 := old 2 (by decide)
  have r₃ : R 3 = Q 3 := old 3 (by decide)
  have r₅ : R 5 = Q 5 := old 5 (by decide)
  change Crit.HoldsSets G R _ at hs
  simp only [Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, under_empty,
    bar_empty] at hs
  have d := hr.disjoint
  constructor
  · simpa only [r₀, r₁, r₂, r₅] using
      act_obs M dc hG (d 0 1 (by decide)) (d 0 5 (by decide))
        (d 0 2 (by decide)) (d 1 5 (by decide)) (d 1 2 (by decide))
        (d 5 2 (by decide)) hs.2.2.2.2.2
  · have e₁ := Fourth.weight_action M dc hG (d 5 4 (by decide))
      (d 5 2 (by decide)) (d 4 2 (by decide)) (Or.inr ⟨hs.1,hs.2.1⟩)
    have e₂ := part_weight M dc hG (d 5 4 (by decide)) (d 5 6 (by decide))
      (d 5 2 (by decide)) (d 5 3 (by decide)) (d 4 6 (by decide))
      (d 4 2 (by decide)) (d 4 3 (by decide)) (d 6 2 (by decide))
      (d 6 3 (by decide)) (d 2 3 (by decide)) hs.2.2.1 hs.2.2.2.1
      (by simpa only [union_assoc] using hs.2.2.2.2.1)
    have er : R 4 ∪ R 6 = Q 4 := sdiff_union_of_subset hS
    rw [er] at e₂
    simpa only [r₂, r₃, r₅] using e₁.trans e₂

include dc hG in
theorem someB {Q : Fin 6 → Finset (Fin n)} (hq : Binding Q t y)
    (hc : GraphCond.somePart 2
      (.and (.dsep ⟨[], []⟩ [5] [6] [3, 4])
        (.and (.dsep ⟨[], [4]⟩ [5] [4] [3])
          (.and (.not (.anc ⟨[4], []⟩ 6 3))
            (.and (.dsep ⟨[4, 6], []⟩ [5] [6] [3, 4])
              (.dsep ⟨[4, 6], []⟩ [5] [2] [3, 4, 6]))))) n G Q) :
    P M (Q 5) (Q 3 ∪ Q 4) = act M (Q 4) (Q 5) (Q 2 ∪ Q 3) := by
  obtain ⟨S,hS,hs⟩ := hc
  let R := isolateSet Q 2 S
  have hr : Binding R t y := Auxiliary26.bind_split hq 2 hS
  have old (j : Fin 6) (hj : j ≠ 4) : R j.castSucc = Q j := by
    simp only [R, isolateSet, Fin.snoc_castSucc]
    exact Function.update_of_ne hj _ _
  have r₀ : R 0 = Q 0 := old 0 (by decide)
  have r₁ : R 1 = Q 1 := old 1 (by decide)
  have r₂ : R 2 = Q 2 := old 2 (by decide)
  have r₃ : R 3 = Q 3 := old 3 (by decide)
  have r₅ : R 5 = Q 5 := old 5 (by decide)
  change Crit.HoldsSets G R _ at hs
  simp only [Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, under_empty,
    bar_empty] at hs
  have d := hr.disjoint
  have e₁ := obs M dc hG hs.1 (d 5 6 (by decide))
    (dj (d 5 3 (by decide)) (d 5 4 (by decide)))
    (dj (d 6 3 (by decide)) (d 6 4 (by decide)))
  have e₂ := exchange M dc hG hs.2.1 (d 5 4 (by decide))
    (d 5 3 (by decide)) (d 4 3 (by decide))
  have e₃ := part_weight M dc hG (d 5 4 (by decide)) (d 5 6 (by decide))
    (d 5 3 (by decide)) (d 5 2 (by decide)) (d 4 6 (by decide))
    (d 4 3 (by decide)) (d 4 2 (by decide)) (d 6 3 (by decide))
    (d 6 2 (by decide)) (d 3 2 (by decide)) hs.2.2.1 hs.2.2.2.1
    (by simpa only [union_assoc] using hs.2.2.2.2)
  have er : R 4 ∪ R 6 = Q 4 := sdiff_union_of_subset hS
  have eq : Q 3 ∪ Q 4 = R 6 ∪ (R 3 ∪ R 4) := by
    rw [← er]
    change R 3 ∪ (R 4 ∪ R 6) = _
    ac_rfl
  rw [eq, ← r₅, e₁, union_comm (R 3) (R 4), e₂, e₃, er, r₂, r₃, r₅,
    union_comm (Q 3) (Q 2)]

include dc hG in
theorem removal {R : Fin 5 → Finset (Fin n)} (hr : Binding R t y)
    (i : Fin 3) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : D_4 i n G (isolateRole R i v)) :
    rat M (R 0) (R 1) (R 2) (R 3) (R 4) =
      rat M (remove R i v 0) (remove R i v 1) (remove R i v 2)
        (remove R i v 3) (remove R i v 4) := by
  let Q := remove R i v
  let I := isolateRole R i v
  have hq : Binding Q t y := Auxiliary26.bind_remove hr i v
  have hi : Binding I t y := Auxiliary26.bind_isolate hr hv
  have d := hq.disjoint
  have ip (j : Fin 5) : I j.castSucc = Q j := by
    simp only [I, isolateRole, Fin.snoc_castSucc]
    rfl
  have i₀ : I 0 = Q 0 := ip 0
  have i₁ : I 1 = Q 1 := ip 1
  have i₂ : I 2 = Q 2 := ip 2
  have i₃ : I 3 = Q 3 := ip 3
  have i₄ : I 4 = Q 4 := ip 4
  have iv : I 5 = {v} := by
    change I (Fin.last 5) = {v}
    simp only [I, isolateRole, Fin.snoc_last]
  have he (j : Fin 5) : Disjoint {v} (Q j) := by
    have h := hi.disjoint (Fin.last 5) j.castSucc (Fin.castSucc_ne_last j).symm
    rw [ip j] at h
    change Disjoint (I 5) (Q j) at h
    rw [iv] at h
    exact h
  change D_4 i n G I at hd
  have orig (j : Fin 5) (hj : j ≠ i.succ.succ) : R j = Q j := by
    unfold Q remove
    rw [Function.update_of_ne hj]
  have restore : R i.succ.succ = Q i.succ.succ ∪ {v} := by
    unfold Q remove
    rw [Function.update_self, sdiff_union_of_subset (singleton_subset_iff.mpr hv)]
  have ht : (0 : Fin 5) ≠ i.succ.succ := (show ∀ j : Fin 3, (0 : Fin 5) ≠ j.succ.succ by decide) i
  have hy : (1 : Fin 5) ≠ i.succ.succ := (show ∀ j : Fin 3, (1 : Fin 5) ≠ j.succ.succ by decide) i
  rw [orig 0 ht, orig 1 hy]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · change R 2 = Q 2 ∪ {v} at restore
    rw [restore, orig 3 (by decide), orig 4 (by decide)]
    apply rat_of_num M dc hG
      (dj (dj (d 1 2 (by decide)) (he 1).symm) (dj (d 1 3 (by decide)) (d 1 4 (by decide))))
      (d 1 0 (by decide))
      (dj (d 1 2 (by decide)) (dj (d 1 3 (by decide)) (d 1 4 (by decide))))
    apply num_dropA M dc hG (he 0) (he 1) (he 2) (he 3) (he 4)
      (d 0 2 (by decide)) (d 0 3 (by decide)) (d 0 4 (by decide))
      (d 4 2 (by decide)) (d 4 3 (by decide)) (d 2 3 (by decide))
    simp only [D_4, Matrix.cons_val_zero, GraphCond.or, Crit.sets] at hd
    rcases hd with ⟨hs,hw⟩ | hs
    · apply Or.inl
      constructor
      · simpa only [Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
          List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, under_empty,
          i₀, i₂, i₃, i₄, iv,
          show Q 2 ∪ (Q 3 ∪ Q 4) = Q 4 ∪ (Q 2 ∪ Q 3) by ac_rfl] using hs
      · apply Fourth.weight_action M dc hG (he 0) (he 2) (d 0 2 (by decide))
        simpa only [Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
          List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
          bar_empty, under_empty, i₀, i₂, iv] using hw
    · apply Or.inr
      simpa only [i₀, i₁, i₂, i₃, i₄, iv] using someA M dc hG hi hs
  · change R 3 = Q 3 ∪ {v} at restore
    rw [restore, orig 2 (by decide), orig 4 (by decide)]
    apply rat_of_num M dc hG
      (dj (d 1 2 (by decide)) (dj (dj (d 1 3 (by decide)) (he 1).symm) (d 1 4 (by decide))))
      (d 1 0 (by decide))
      (dj (d 1 2 (by decide)) (dj (d 1 3 (by decide)) (d 1 4 (by decide))))
    apply num_dropB M dc hG (he 0) (he 1) (he 2) (he 3) (he 4)
      (d 0 2 (by decide)) (d 0 3 (by decide)) (d 0 4 (by decide))
      (d 4 2 (by decide)) (d 4 3 (by decide)) (d 2 3 (by decide))
    simp only [D_4, Matrix.cons_val_one, Matrix.cons_val_zero, GraphCond.or, Crit.sets] at hd
    rcases hd with hs | hs
    · apply Or.inl
      simpa only [Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, under_empty,
        i₀, i₂, i₃, i₄, iv,
        show Q 2 ∪ (Q 3 ∪ Q 4) = Q 4 ∪ (Q 2 ∪ Q 3) by ac_rfl] using hs
    · apply Or.inr
      simpa only [i₀, i₂, i₃, i₄, iv] using someB M dc hG hi hs
  · change Crit.HoldsSets G I .ff at hd
    exact hd.elim

include dc hG in
theorem via_value {R : Fin 5 → Finset (Fin n)} (hr : Binding R t y)
    (hc : GraphCond.via 0 W_4_1 ![[0], [1], [2], [3], [4]]
      (C_4_1.pruned D_4_1) n G R) :
    rat M (R 0) (R 1) (R 2) (R 3) (R 4) = act M (R 0) (R 1) ∅ := by
  obtain ⟨S,hS,hw,_⟩ := hc
  let Q := isolateSet R 0 S
  have hq : Binding Q t y := Auxiliary26.bind_split hr 0 hS
  change W_4_1.HoldsSets G Q at hw
  simp only [W_4_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, under_empty,
    bar_empty] at hw
  have d := hq.disjoint
  have e := split_ratio M dc hG (d 0 1 (by decide)) (d 0 2 (by decide))
    (d 0 3 (by decide)) (d 0 4 (by decide)) (d 0 5 (by decide))
    (d 1 2 (by decide)) (d 1 3 (by decide)) (d 1 4 (by decide))
    (d 1 5 (by decide)) (d 2 3 (by decide)) (d 2 4 (by decide))
    (d 2 5 (by decide)) (d 3 4 (by decide)) (d 5 3 (by decide))
    (d 5 4 (by decide)) (by simpa only [union_assoc] using hw.1) hw.2.1 hw.2.2.1 hw.2.2.2
  have ea : Q 2 ∪ Q 5 = R 2 := sdiff_union_of_subset hS
  rw [ea] at e
  exact e

include dc hG in
theorem pruned_value {R : Fin 5 → Finset (Fin n)} (hr : Binding R t y)
    (hc : H_4 n G R) :
    rat M (R 0) (R 1) (R 2) (R 3) (R 4) = act M (R 0) (R 1) ∅ := by
  induction hc with
  | base R hc =>
    rcases hc with hc | hc
    · simp only [C_4, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, under_empty] at hc
      exact constant M dc hG (hr.disjoint 0 1 (by decide)) (hr.disjoint 0 2 (by decide))
        (hr.disjoint 0 3 (by decide)) (hr.disjoint 0 4 (by decide))
        (hr.disjoint 1 2 (by decide)) (hr.disjoint 1 3 (by decide))
        (hr.disjoint 1 4 (by decide)) hc
    · exact via_value M dc hG hr hc
  | step R i v hv hd _ ih =>
    rw [removal M dc hG hr i v hv hd]
    have ht : (0 : Fin 5) ≠ i.succ.succ := (show ∀ j : Fin 3, (0 : Fin 5) ≠ j.succ.succ by decide) i
    have hy : (1 : Fin 5) ≠ i.succ.succ := (show ∀ j : Fin 3, (1 : Fin 5) ≠ j.succ.succ by decide) i
    simpa only [remove, Function.update_of_ne ht, Function.update_of_ne hy] using
      ih (Auxiliary26.bind_remove hr i v)
end
end FourthNew
namespace FourthNew
open Auxiliary26
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {t y : Fin n}

include dc hG in
theorem transport {Q : Fin 5 → Finset (Fin n)} (hq : Binding Q t y)
    (hw : W_4.HoldsSets G Q) (x : ∀ j, V j) :
    (F.bindSets ![Q 0, Q 1, Q 2, Q 3 ∪ Q 4]).eval M.joint x =
      rat M (Q 0) (Q 1) (Q 2) (Q 3) (Q 4) x := by
  have d := hq.disjoint
  simp only [W_4, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty] at hw
  have eC := exchange M dc hG hw.2 (d 0 4 (by decide))
    (dj (d 0 2 (by decide)) (d 0 3 (by decide)))
    (dj (d 4 2 (by decide)) (d 4 3 (by decide)))
  have eY := exchange M dc hG hw.1 (d 1 0 (by decide))
    (d 1 2 (by decide)) (d 0 2 (by decide))
  have he : raw M (Q 0) (Q 1) (Q 2) (Q 3 ∪ Q 4) =
      num M (Q 0) (Q 1) (Q 2) (Q 3) (Q 4) := by
    rw [num_total M (dj (d 2 3 (by decide)) (d 2 4 (by decide)))]
    funext z
    unfold raw mass total
    refine sum_congr rfl fun w _ => ?_
    change P M (Q 2) ∅ w * (P M (Q 3 ∪ Q 4) ∅ w *
        P M (Q 0) (Q 2 ∪ (Q 3 ∪ Q 4)) w) * P M (Q 1) (Q 0 ∪ Q 2) w = _
    rw [show Q 2 ∪ (Q 3 ∪ Q 4) = Q 4 ∪ (Q 2 ∪ Q 3) by ac_rfl, eC, eY]
    simp only [Pi.mul_apply, mul_assoc]
  rw [eval_ratio]
  change ratio M (Q 0) (Q 1) (Q 2) (Q 3 ∪ Q 4) x = _
  rw [ratio_normalized M (dj (d 1 2 (by decide)) (dj (d 1 3 (by decide)) (d 1 4 (by decide)))),
    he]
  change num M (Q 0) (Q 1) (Q 2) (Q 3) (Q 4) x /
    total (Q 1) (num M (Q 0) (Q 1) (Q 2) (Q 3) (Q 4)) x = _
  rw [total_num M (d 1 0 (by decide)) (d 1 2 (by decide))
    (d 1 3 (by decide)) (d 1 4 (by decide))]
  rfl
end
end FourthNew

theorem sufficient_step4 : Formula.SetSufficient F
    (GraphCond.via 1 W_4 ![[0], [1], [2], [3], [4]] H_4) := by
  intro dc n G hG R t y hr hc card M x
  obtain ⟨S,hS,hw,hc⟩ := hc
  let Q := isolateSet R 1 S
  have hq : Binding Q t y := Auxiliary26.bind_split hr 1 hS
  change W_4.HoldsSets G Q at hw
  change H_4 n G (regroup ![[0],[1],[2],[3],[4]] Q) at hc
  have eq : regroup ![[0],[1],[2],[3],[4]] Q = Q := by
    funext j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by revert j; decide) with
      rfl | rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]
  rw [eq] at hc
  have er : ![Q 0, Q 1, Q 2, Q 3 ∪ Q 4] = R := by
    funext j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by revert j; decide) with
      rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact sdiff_union_of_subset hS
  rw [← er, FourthNew.transport M (dc n card) hG hq hw,
    FourthNew.pruned_value M (dc n card) hG hq hc]
  simpa only [Auxiliary26.act, hq.treatment, hq.outcome] using
    (M.effect_eq_cond hG t y x).symm

theorem sufficient : Formula.SetSufficient F H :=
  sufficient_of_interventional_steps sufficient_step1 sufficient_step4

end

end Proven27

namespace Proven28
open IdTheory Finset


/-- The shape: (sum_{a} P(a | t) ((sum_{b} P(b) P(t | a, b) P(y | a, b, t))) / ((sum_{b, y} P(b) P(t | a, b) P(y | a, b, t)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 {0}) (.div (.sum {3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3})))) (.sum {1, 3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3})))))))

/-- The criterion: false. -/
def C : Crit 4 := .ff

/-- When a variable `C` may be removed, from A: (({T, Y} ⊥ {C} | {A, B} in G) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({B} ⊥ {C} | {A, T} in G))); from B: (({T, Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 1] [4] [2, 3]) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [3] [4] [2, 0]))), (.or (.dsep ⟨[], []⟩ [0, 1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the ratio with P(t, y | c, b, do(a)) in the place of P(t, y | a, c, b): ({A} ⊥ {T, Y} | {B, C} in G[under A]). -/
def W_1 : Crit 5 := (.dsep ⟨[], [2]⟩ [2] [0, 1] [3, 4])

/-- Its criterion: false. -/
def C_1 : Crit 5 := .ff

/-- Its removals: false; (({D} ⊥ {C} | {B} in G[bar A]) ∧ ({D} ⊥ {C} | {A, B, T} in G[bar A]) ∧ ({D} ⊥ {A} | {B, T} in G[under A])); (({T, Y} ⊥ {D} | {A, B, C} in G[bar A]) ∨ (for some part E of A: ((({D} ⊥ {E} | {C} in G) ∧ ¬(A ∈ An(C) in G) ∧ ({D} ⊥ {A} | {C} in G[bar A])) ∧ ({D} ⊥ {B} | {A, C, E} in G[bar A,E])))). -/
def D_1 : Fin 3 → GraphCond 6 := ![(Crit.sets (.ff : Crit 6)),
  (Crit.sets ((.and (.dsep ⟨[2], []⟩ [5] [4] [3]) (.and (.dsep ⟨[2], []⟩ [5] [4] [2, 3, 0]) (.dsep ⟨[], [2]⟩ [5] [2] [3, 0]))) : Crit 6)),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2], []⟩ [0, 1] [5] [2, 3, 4]) : Crit 6))
    (GraphCond.somePart 0 (.and (.and (.dsep ⟨[], []⟩ [5] [6] [4]) (.and (.not (.anc ⟨[], []⟩ 2 4)) (.dsep ⟨[2], []⟩ [5] [2] [4]))) (.dsep ⟨[2, 6], []⟩ [5] [3] [2, 4, 6]))))]

/-- A step to P(y | c, b, do(a, t)) averaged over P(a, c | t) P(b): (({T} ⊥ {Y} | {A, B, C, D} in G[bar A; under T]) ∧ ({T} ⊥ {C} | {A, B, D} in G[bar A]) ∧ ({Y} ⊥ {D} | {A, B, C, T} in G[bar A,T]) ∧ ({C} ⊥ {D} | {} in G)). -/
def W_1_1 : Crit 6 := (.and (.dsep ⟨[2], [0]⟩ [0] [1] [2, 3, 4, 5]) (.and (.dsep ⟨[2], []⟩ [0] [4] [2, 3, 5]) (.and (.dsep ⟨[2, 0], []⟩ [1] [5] [2, 3, 4, 0]) (.dsep ⟨[], []⟩ [4] [5] []))))

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G) ∧ ¬(C ∈ An(C) in G)). -/
def C_1_1 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.not (.anc ⟨[], []⟩ 3 3)) (.not (.anc ⟨[], []⟩ 4 4))))

/-- Its removals: (((¬(D ∈ An(B) in G) ∧ ¬(D ∈ An(C) in G)) ∧ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T,D])) ∨ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T])); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (({D} ⊥ {A, T} | {B} in G[under A,T]) ∧ ({D} ⊥ {C} | {A, B, T} in G[bar A,T]))); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (for some part E of A: ((({D} ⊥ {E} | {C} in G) ∧ ¬(A ∈ An(C) in G) ∧ ({D} ⊥ {A} | {C} in G[bar A])) ∧ ((¬(T ∈ An(C) in G) ∧ ¬(T ∈ An(D) in G)) ∨ ({D} ⊥ {T} | {A, C, E} in G[bar A,E])) ∧ ({D} ⊥ {B} | {A, C, E, T} in G[bar A,E,T])))). -/
def D_1_1 : Fin 3 → GraphCond 6 := ![(GraphCond.or (Crit.sets ((.and (.and (.not (.anc ⟨[], []⟩ 5 3)) (.not (.anc ⟨[], []⟩ 5 4))) (.dsep ⟨[2, 0, 5], []⟩ [1] [5] [0, 2, 3, 4])) : Crit 6))
    (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (Crit.sets ((.and (.dsep ⟨[], [2, 0]⟩ [5] [2, 0] [3]) (.dsep ⟨[2, 0], []⟩ [5] [4] [2, 3, 0])) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (GraphCond.somePart 0 (.and (.and (.dsep ⟨[], []⟩ [5] [6] [4]) (.and (.not (.anc ⟨[], []⟩ 2 4)) (.dsep ⟨[2], []⟩ [5] [2] [4]))) (.and (.or (.and (.not (.anc ⟨[], []⟩ 0 4)) (.not (.anc ⟨[], []⟩ 0 5))) (.dsep ⟨[2, 6], []⟩ [5] [0] [2, 4, 6])) (.dsep ⟨[2, 6, 0], []⟩ [5] [3] [2, 4, 6, 0])))))]

/-- A step to P(y | t), the effect: ((¬(C ∈ An(C) in G) ∨ ({Y} ⊥ {C} | {A, B, T} in G[bar A])) ∧ ({A} ⊥ {Y} | {B, T} in G[under A]) ∧ ({T} ⊥ {Y} | {} in G[under T])). -/
def W_1_2 : Crit 5 := (.and (.or (.not (.anc ⟨[], []⟩ 4 4)) (.dsep ⟨[2], []⟩ [1] [4] [2, 3, 0])) (.and (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]) (.dsep ⟨[], [0]⟩ [0] [1] [])))

/-- Its criterion: true. -/
def C_1_2 : Crit 5 := .tt

/-- Its removals: false; false; false. -/
def D_1_2 : Fin 3 → Crit 6 := ![.ff, .ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H_1 : GraphCond 5 := GraphCond.PrunedBy
  (GraphCond.or C_1.sets
    (GraphCond.or (GraphCond.via 2 W_1_1 ![[0], [1], [2], [3], [4]] (GraphCond.PrunedBy C_1_1.sets D_1_1))
    (GraphCond.viaWhole W_1_2 ![[0], [1], [2], [3], [4]] (C_1_2.pruned D_1_2)))) D_1

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): (({A} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {A, T} in G)). -/
def W_2 : Crit 4 := (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [1] [3] [2, 0]))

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
    (GraphCond.or (GraphCond.via 0 W_1 ![[0], [1], [2], [4], [3]] H_1)
    (GraphCond.viaWhole W_2 ![[0], [1], [], []] H_2))) D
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

def shape (T Y A B : Finset ι) := av M A T (ratio M T Y A B)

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
  change av N (R 2) (R 0) (total (R 3) f / total (R 1 ∪ R 3) f) x = _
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
  av M (A ∪ B) T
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
omit dc hG [Fintype ι] [DecidableEq ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem ratio_balance {n d d₀ w₀ w₁ : Fn V}
    (hd : ∀ x, 0 < d x) (h₀ : ∀ x, 0 < d₀ x)
    (he : d * w₀ = d₀ * w₁) :
    w₁ * (n / d) = (w₀ * n) / d₀ := by
  funext x
  apply (eq_div_iff (h₀ x).ne').2
  change w₁ x * (n x / d x) * d₀ x = w₀ x * n x
  calc
    _ = (d₀ x * w₁ x) * n x / d x := by ring
    _ = (d x * w₀ x) * n x / d x := by
      have he' : d x * w₀ x = d₀ x * w₁ x := congrFun he x
      rw [← he']
    _ = w₀ x * n x := by
      rw [mul_assoc, mul_div_cancel_left₀ _ (hd x).ne']

omit dc hG in
theorem total_div (hg : Free X g) (f : Fn V) :
    total X (f / g) = total X f / g := by
  funext x
  simp only [total, Pi.div_apply, sum_div]
  exact sum_congr rfl fun z hz => by rw [hg x z hz]

omit dc hG in
theorem act_ratio_remove
    (hxa : Disjoint X A) (hxt : Disjoint X T) (hxy : Disjoint X Y)
    (hxb : Disjoint X B) (hxk : Disjoint X K)
    (hka : Disjoint K A) (hkt : Disjoint K T) (hkb : Disjoint K B)
    (e₀ : act M A X (B ∪ K) = act M A X B)
    (e₁ : act M A X (T ∪ (B ∪ K)) = act M A X (T ∪ B))
    (hw : P M X Z = act M A X (T ∪ B)) :
    av M X Z
      (av M K ∅ (act M A (T ∪ Y) (X ∪ (B ∪ K))) /
       av M K ∅ (act M A T (X ∪ (B ∪ K)))) =
      av M K ∅ (act M A (T ∪ Y) (B ∪ K)) /
       av M K ∅ (act M A T (B ∪ K)) := by
  have f₀ := act_free M hka (dj hxk.symm hkb)
  have f₁ := act_free M hka (dj hxk.symm (dj hkt hkb))
  have bayes : act M A T (X ∪ (B ∪ K)) * act M A X B =
      act M A T (B ∪ K) * act M A X (T ∪ B) := by
    have h := act_chain M A X T (B ∪ K)
    rw [union_comm X T, act_chain, e₀, e₁, mul_comm] at h
    simpa only [mul_comm] using h.symm
  have hb : av M K ∅ (act M A T (X ∪ (B ∪ K))) * act M A X B =
      av M K ∅ (act M A T (B ∪ K)) * act M A X (T ∪ B) := by
    rw [mul_comm _ (act M A X B), ← av_mul M f₀, mul_comm (act M A X B), bayes,
      mul_comm _ (act M A X (T ∪ B)), av_mul M f₁, mul_comm]
  have hn : total X (act M A X B *
      av M K ∅ (act M A (T ∪ Y) (X ∪ (B ∪ K)))) =
      av M K ∅ (act M A (T ∪ Y) (B ∪ K)) := by
    rw [← av_mul M f₀, av, total_comm hxk,
      total_mul (Pfree M (de hxk)), ← e₀, ← act_chain,
      total_act M hxa (dj (dj hxt hxy) (dj hxb hxk))]
    rfl
  rw [av, hw, ratio_balance (av_pos M _ _ (act_pos M _ _ _))
    (av_pos M _ _ (act_pos M _ _ _)) hb,
    total_div (av_free M (de hxk) (act_free M hxa (dj hxt (dj hxb hxk)))), hn]

theorem removeA (hyt : Disjoint Y T) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hxt : Disjoint X T) (hxy : Disjoint X Y) (hxa : Disjoint X A) (hxb : Disjoint X B)
    (ci : DSep G (T ∪ Y) X (A ∪ B) ∨
      (DSep G B X A ∧ DSep G B X (A ∪ T))) :
    shape M T Y (A ∪ X) B = shape M T Y A B := by
  rw [shape, av_split M (dj hxa hxt), shape]
  apply congrArg (av M A T)
  unfold ratio q
  rw [show A ∪ X ∪ B = X ∪ (A ∪ B) by ac_rfl]
  rcases ci with hi | ⟨h₀,h₁⟩
  · rw [obs M dc hG hi (dj hxt hxy).symm (jd (dj hta htb) (dj hya hyb)) (dj hxa hxb),
      obs M dc hG (sepFirst hi.symm).symm hxt.symm (dj hta htb) (dj hxa hxb)]
    exact av_const M (dj hxa hxt)
      ((av_free M (de hxb) (Pfree M (dj (dj hxt hxy) (dj hxa hxb)))).div
       (av_free M (de hxb) (Pfree M (dj hxt (dj hxa hxb)))))
  · have e₀ : act M ∅ X (A ∪ B) = act M ∅ X A := by
      rw [act_empty, act_empty, union_comm A B]
      exact obs M dc hG h₀.symm hxb hxa hab.symm
    have e₁ : act M ∅ X (T ∪ (A ∪ B)) = act M ∅ X (T ∪ A) := by
      rw [act_empty, act_empty]
      rw [show T ∪ (A ∪ B) = B ∪ (A ∪ T) by ac_rfl, union_comm T A]
      exact obs M dc hG h₁.symm hxb (dj hxa hxt) (dj hab.symm htb.symm)
    simpa only [act_empty] using act_ratio_remove M
      (A := ∅) (T := T) (Y := Y) (B := A) (K := B) (Z := A ∪ T)
      (by simp) hxt hxy hxa hxb (by simp) htb.symm hab.symm e₀ e₁
      (by rw [act_empty, union_comm T A])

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
  av M (A ∪ B) T (av M K ∅ (act M (A ∪ T) Y (B ∪ K)))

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
    av_split M (dj (dj hxa hxb) hxt), av_const M (dj (dj hxa hxb) hxt)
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
      (DSep (under G (A ∪ T)) X (A ∪ T) B ∧
        DSep (bar G (A ∪ T)) X K (A ∪ (B ∪ T)))) :
    viaAvg M T Y A (B ∪ X) K = viaAvg M T Y A B K := by
  have h : av M X (A ∪ B ∪ T) (act M (A ∪ T) Y (X ∪ (B ∪ K))) =
      act M (A ∪ T) Y (B ∪ K) := by
    rcases ci with hs | ⟨he,hs⟩
    · rw [show T ∪ (A ∪ (B ∪ K)) = A ∪ T ∪ (B ∪ K) by ac_rfl] at hs
      rw [act_obs M dc hG (jd hay hty) (dj hxa hxt).symm
        (jd (dj hab hak) (dj htb htk)) hxy.symm (dj hyb hyk) (dj hxb hxk) hs]
      exact av_const M (dj (dj hxa hxb) hxt)
        (act_free M (dj hxa hxt) (dj hxy (dj hxb hxk)))
    · have hw : P M X (A ∪ B ∪ T) = act M (A ∪ T) X (B ∪ K) := by
        have he' := exchange M dc hG he (dj hxa hxt) hxb (jd hab htb)
        rw [show A ∪ T ∪ B = A ∪ B ∪ T by ac_rfl] at he'
        rw [show A ∪ (B ∪ T) = A ∪ T ∪ B by ac_rfl] at hs
        rw [he', union_comm B K,
          act_obs M dc hG (jd hxa.symm hxt.symm) (jd hak htk) (jd hab htb)
            hxk hxb hbk.symm hs]
      exact av_act M (dj hxa hxt) (dj hxy (dj hxb hxk)) hw
  rw [viaAvg, ← union_assoc A B X, av_split M (dj (dj hxa hxb) hxt),
    av_comm M (de hxk) (dj hxk.symm (dj (dj hak.symm hbk.symm) htk.symm)),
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
  exact congrArg (av M (R 2 ∪ R 3) (R 0))
    (weighted_split M dc hG (d 4 5 (by decide)) hw.2.2.2 (act_pos M _ _ _) hf hg)

theorem middle_final {R : Fin 6 → Finset (Fin n)} (h : Binding R t y)
    (hw : W_1_1.HoldsSets G R)
    (hp : GraphCond.PrunedBy C_1_1.sets D_1_1 n G (fun i : Fin 5 => R i.castSucc)) :
    middle M (R 0) (R 1) (R 2) (R 3) (R 4 ∪ R 5) = act M (R 0) (R 1) ∅ := by
  rw [middle_split M dc hG h hw]
  have e := via_pruned M dc hG (R := fun i : Fin 5 => R i.castSucc)
    (trim_bind (k := 3) h) hp
  exact e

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


theorem middle_removeB {R : Fin 6 → Finset (Fin n)} (h : Binding R t y)
    (hd : D_1 1 n G R) :
    middle M (R 0) (R 1) (R 2) (R 3 ∪ R 5) (R 4) =
      middle M (R 0) (R 1) (R 2) (R 3) (R 4) := by
  have d := h.disjoint
  simp only [D_1, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.sets, Crit.HoldsSets,
    Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
    biUnion_empty, union_empty, bar_empty, under_empty] at hd
  have e₀ : act M (R 2) (R 5) (R 3 ∪ R 4) = act M (R 2) (R 5) (R 3) := by
    rw [union_comm (R 3) (R 4)]
    exact act_obs M dc hG (d 2 5 (by decide)) (d 2 4 (by decide)) (d 2 3 (by decide))
      (d 5 4 (by decide)) (d 5 3 (by decide)) (d 4 3 (by decide)) (sepRoot hd.1)
  have e₁ : act M (R 2) (R 5) (R 0 ∪ (R 3 ∪ R 4)) =
      act M (R 2) (R 5) (R 0 ∪ R 3) := by
    rw [show R 0 ∪ (R 3 ∪ R 4) = R 4 ∪ (R 0 ∪ R 3) by ac_rfl]
    apply act_obs M dc hG (d 2 5 (by decide)) (d 2 4 (by decide))
      (dj (d 2 0 (by decide)) (d 2 3 (by decide))) (d 5 4 (by decide))
      (dj (d 5 0 (by decide)) (d 5 3 (by decide)))
      (dj (d 4 0 (by decide)) (d 4 3 (by decide)))
    simpa only [union_comm (R 0) (R 3)] using hd.2.1
  have hw : P M (R 5) (R 2 ∪ R 3 ∪ R 0) = act M (R 2) (R 5) (R 0 ∪ R 3) := by
    rw [show R 2 ∪ R 3 ∪ R 0 = R 2 ∪ (R 3 ∪ R 0) by ac_rfl,
      exchange M dc hG hd.2.2 (d 5 2 (by decide))
        (dj (d 5 3 (by decide)) (d 5 0 (by decide)))
        (dj (d 2 3 (by decide)) (d 2 0 (by decide))), union_comm (R 3) (R 0)]
  rw [middle, ← union_assoc (R 2) (R 3) (R 5),
    av_split M (dj (dj (d 5 2 (by decide)) (d 5 3 (by decide))) (d 5 0 (by decide))),
    show (R 3 ∪ R 5) ∪ R 4 = R 5 ∪ (R 3 ∪ R 4) by ac_rfl]
  exact congrArg (av M (R 2 ∪ R 3) (R 0))
    (act_ratio_remove M (d 5 2 (by decide)) (d 5 0 (by decide)) (d 5 1 (by decide))
      (d 5 3 (by decide)) (d 5 4 (by decide)) (d 4 2 (by decide))
      (d 4 0 (by decide)) (d 4 3 (by decide)) e₀ e₁ hw)

theorem middle_observational {R : Fin 5 → Finset (Fin n)} (h : Binding R t y)
    (hw : W_1_2.HoldsSets G R) :
    middle M (R 0) (R 1) (R 2) (R 3) (R 4) = act M (R 0) (R 1) ∅ := by
  simp only [W_1_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  have d := h.disjoint
  have ey : act M (R 2) (R 1) (R 0 ∪ (R 3 ∪ R 4)) =
      act M (R 2) (R 1) (R 0 ∪ R 3) := by
    rcases hw.1 with he | hs
    · rw [self_empty he, union_empty]
    · rw [show R 0 ∪ (R 3 ∪ R 4) = R 4 ∪ (R 3 ∪ R 0) by ac_rfl,
        union_comm (R 0) (R 3)]
      exact act_obs M dc hG (d 2 1 (by decide)) (d 2 4 (by decide))
        (dj (d 2 3 (by decide)) (d 2 0 (by decide))) (d 1 4 (by decide))
        (dj (d 1 3 (by decide)) (d 1 0 (by decide)))
        (dj (d 4 3 (by decide)) (d 4 0 (by decide))) hs
  have ee : act M (R 2) (R 1) (R 0 ∪ R 3) = P M (R 1) ((R 2 ∪ R 3) ∪ R 0) := by
    have he := exchange M dc hG hw.2.1.symm (d 1 2 (by decide))
      (dj (d 1 3 (by decide)) (d 1 0 (by decide)))
      (dj (d 2 3 (by decide)) (d 2 0 (by decide)))
    rw [union_comm (R 3) (R 0)] at he
    simpa only [union_assoc, union_comm (R 0) (R 3)] using he.symm
  rw [middle, act_chain, ey]
  change av M (R 2 ∪ R 3) (R 0)
    (weighted M (R 4) (act M (R 2) (R 0) (R 3 ∪ R 4))
      (act M (R 2) (R 1) (R 0 ∪ R 3))) = _
  rw [weighted_out M (act_pos M _ _ _)
      (act_free M (d 4 2 (by decide))
        (dj (d 4 1 (by decide)) (dj (d 4 0 (by decide)) (d 4 3 (by decide))))),
    ee, av_total M (dj (jd (d 2 1 (by decide)) (d 3 1 (by decide)))
      (jd (d 2 0 (by decide)) (d 3 0 (by decide))))]
  simpa only [union_empty] using exchange M dc hG hw.2.2.symm (d 1 0 (by decide))
    (disjoint_empty_right _) (disjoint_empty_right _)

theorem middle_valid {R : Fin 5 → Finset (Fin n)} (h : Binding R t y)
    (hc : H_1 n G R) :
    middle M (R 0) (R 1) (R 2) (R 3) (R 4) = act M (R 0) (R 1) ∅ := by
  unfold H_1 at hc
  induction hc with
  | base R hc =>
    rcases hc with hf | ⟨S, hs, hw, hp⟩ | ⟨hw, _⟩
    · exact False.elim hf
    case inr.inr => exact middle_observational M dc hG h hw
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
    · have e := middle_removeB M dc hG (iso_bind h hv) hd
      change middle M (R 0) (R 1) (R 2) (R 3 \ {v} ∪ {v}) (R 4) =
        middle M (R 0) (R 1) (R 2) (R 3 \ {v}) (R 4) at e
      change v ∈ R 3 at hv
      rw [sdiff_union_of_subset (singleton_subset_iff.mpr hv)] at e
      exact e.trans (ih (rem_bind h hv))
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

omit dc hG in
theorem emptyH2 {R : Fin 4 → Finset (Fin n)}
    (ha : R 2 = ∅) (hb : R 3 = ∅) (hc : H_2 n G R) :
    DSep (under G (R 0)) (R 1) (R 0) ∅ := by
  unfold H_2 at hc
  induction hc with
  | base R hc =>
    rcases hc with hc | ⟨hw, _⟩ | ⟨hw, _⟩
    · simp only [Crit.sets, C_2, Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, bar_empty, under_empty, ha, hb, empty_union] at hc
      rcases hc with ⟨_,hs⟩ | ⟨_,_,hs⟩ | ⟨_,_,hs⟩ | ⟨_,_,_,hs⟩ <;> exact hs
    · simp only [W_2_1, Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, bar_empty, under_empty, ha, hb, empty_union] at hw
      exact sepUnder hw
    · simp only [W_2_2, Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, bar_empty, ha, hb, empty_union] at hw
      exact hw.symm
  | step R i v hv hd hp ih =>
    rcases two i with rfl | rfl
    · change v ∈ R 2 at hv
      rw [ha] at hv
      exact (notMem_empty _ hv).elim
    · change v ∈ R 3 at hv
      rw [hb] at hv
      exact (notMem_empty _ hv).elim

theorem shape_observational {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (hw : W_2.HoldsSets G R) :
    shape M (R 0) (R 1) (R 2) (R 3) = P M (R 1) (R 0) := by
  have d := h.disjoint
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion,
    List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
    union_empty, bar_empty, under_empty] at hw
  have er : ratio M (R 0) (R 1) (R 2) (R 3) = P M (R 1) (R 2 ∪ R 0) := by
    rcases hw with hi | hi
    · have eb : P M (R 3) (R 2) = P M (R 3) ∅ :=
        indep M dc hG hi.symm (d 3 2 (by decide))
      have ej : q M (R 0 ∪ R 1) (R 2) (R 3) = P M (R 0 ∪ R 1) (R 2) := by
        rw [q, ← av_change M eb, union_comm (R 2) (R 3)]
        exact av_total M (dj (dj (d 3 0 (by decide)) (d 3 1 (by decide))) (d 3 2 (by decide)))
      have et : q M (R 0) (R 2) (R 3) = P M (R 0) (R 2) := by
        rw [q, ← av_change M eb, union_comm (R 2) (R 3)]
        exact av_total M (dj (d 3 0 (by decide)) (d 3 2 (by decide)))
      rw [ratio, ej, et, Pchain, div_cancel _ _ (Ppos M _ _), union_comm (R 0) (R 2)]
    · have ey : P M (R 1) (R 0 ∪ (R 2 ∪ R 3)) = P M (R 1) (R 2 ∪ R 0) := by
        rw [show R 0 ∪ (R 2 ∪ R 3) = R 3 ∪ (R 2 ∪ R 0) by ac_rfl]
        exact obs M dc hG hi (d 1 3 (by decide))
          (dj (d 1 2 (by decide)) (d 1 0 (by decide)))
          (dj (d 3 2 (by decide)) (d 3 0 (by decide)))
      have ej : q M (R 0 ∪ R 1) (R 2) (R 3) =
          q M (R 0) (R 2) (R 3) * P M (R 1) (R 2 ∪ R 0) := by
        rw [q, Pchain, ey, mul_comm, av_mul M
          (Pfree M (dj (d 3 1 (by decide))
            (dj (d 3 2 (by decide)) (d 3 0 (by decide))))), mul_comm]
        rfl
      rw [ratio, ej]
      exact div_cancel _ _ (av_pos M _ _ (Ppos M _ _))
  rw [shape, er]
  exact av_total M (dj (d 2 1 (by decide)) (d 2 0 (by decide)))

theorem shape_second {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (hv : GraphCond.viaWhole W_2 ![[0], [1], [], []] H_2 n G R) :
    shape M (R 0) (R 1) (R 2) (R 3) = act M (R 0) (R 1) ∅ := by
  obtain ⟨hw,hc⟩ := hv
  have re : regroup ![[0], [1], [], []] R = ![R 0, R 1, ∅, ∅] := by
    funext i
    rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with
      rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]
  rw [re] at hc
  have hs := emptyH2 (R := ![R 0, R 1, ∅, ∅]) rfl rfl hc
  change DSep (under G (R 0)) (R 1) (R 0) ∅ at hs
  rw [shape_observational M dc hG h hw]
  simpa only [union_empty] using exchange M dc hG hs (h.disjoint 1 0 (by decide))
    (disjoint_empty_right _) (disjoint_empty_right _)

theorem pruned_valid {R : Fin 4 → Finset (Fin n)} (h : Binding R t y) (hc : H n G R) :
    shape M (R 0) (R 1) (R 2) (R 3) = act M (R 0) (R 1) ∅ := by
  unfold H at hc
  induction hc with
  | base R hc =>
    rcases hc with hf | ⟨S, hs, hw, hp⟩ | hv
    · exact False.elim hf
    case inr.inr => exact shape_second M dc hG h hv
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


end Proven28

namespace Proven13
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


end Proven13

open Proven28 hiding F C D H sufficient eval_shape shape ratio

noncomputable section
set_option maxHeartbeats 800000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B X S Z : Finset ι} {f g c : Fn V}

def response (T Y A B : Finset ι) :=
  weighted M B (P M T (A ∪ B)) (P M Y (T ∪ B))
def value (T Y A B : Finset ι) := av M A T (response M T Y A B)

theorem eval_value {n : ℕ} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    (hr : Binding R t y) {G' : Graph (Fin n)}
    {V' : Fin n → Type} [∀ i, Fintype (V' i)] [∀ i, DecidableEq (V' i)]
    (N : Model G' V') (x : ∀ j, V' j) :
    (F.bindSets R).eval N.joint x = value N (R 0) (R 1) (R 2) (R 3) x := by
  have d := hr.disjoint
  have e : total (R 1) (P N (R 3) ∅ * (P N (R 0) (R 2 ∪ R 3) *
      P N (R 1) (R 0 ∪ R 3))) = P N (R 3) ∅ * P N (R 0) (R 2 ∪ R 3) := by
    rw [← mul_assoc, total_mul ((Pfree N (de (d 1 3 (by decide)))).mul
      (Pfree N (dj (d 1 0 (by decide)) (dj (d 1 2 (by decide)) (d 1 3 (by decide)))))),
      show total (R 1) (P N (R 1) (R 0 ∪ R 3)) = 1 from by
        have h := av_const N (dj (d 1 0 (by decide)) (d 1 3 (by decide)))
          (f := (1 : Fn V')) (fun _ _ _ => rfl)
        simpa only [av, mul_one] using h,
      mul_one]
  have den : total (R 1 ∪ R 3) (P N (R 3) ∅ * (P N (R 0) (R 2 ∪ R 3) *
      P N (R 1) (R 0 ∪ R 3))) = av N (R 3) ∅ (P N (R 0) (R 2 ∪ R 3)) := by
    rw [union_comm, total_union (d 3 1 (by decide)), e]
    rfl
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_div, SetFormula.eval_prob,
    union_empty]
  change total (R 2) (P N (R 2) (R 0) *
    (total (R 3) (P N (R 3) ∅ * (P N (R 0) (R 2 ∪ R 3) * P N (R 1) (R 0 ∪ R 3))) /
     total (R 1 ∪ R 3) (P N (R 3) ∅ * (P N (R 0) (R 2 ∪ R 3) * P N (R 1) (R 0 ∪ R 3))))) x = _
  rw [den]
  rfl

theorem weighted_factor (h : Disjoint B S) (hf : Free B c)
    (hp : ∀ x, 0 < c x)
    (he : P M B ∅ * f = c * P M B S) :
    weighted M B f g = av M B S g := by
  have hn : total B (P M B S) = 1 := by
    simpa only [av, mul_one] using
      av_const M h (f := (1 : Fn V)) (fun _ _ _ => rfl)
  rw [weighted, av, av, ← mul_assoc, he, mul_assoc, total_mul hf,
    total_mul hf, hn, mul_one, div_cancel _ _ hp]
  rfl

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem response_AB (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hs : DSep G A B ∅) :
    response M T Y A B = av M B (A ∪ T) (P M Y (T ∪ B)) := by
  apply weighted_factor M (dj hab.symm htb.symm)
    (Pfree M (dj htb.symm hab.symm)) (Ppos M T A)
  rw [← indep M dc hG hs.symm hab.symm, union_comm A B, ← Pchain,
    union_comm B T, Pchain, union_comm T A]

theorem response_TA (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hs : DSep G T A B) :
    response M T Y A B = av M B T (P M Y (T ∪ B)) := by
  unfold response
  rw [obs M dc hG hs hta htb hab]
  apply weighted_factor M htb.symm (Pfree M (de htb.symm)) (Ppos M T ∅)
  have e := Pchain M B T ∅
  have e' := Pchain M T B ∅
  rw [union_comm B T] at e
  simpa only [union_empty] using e.symm.trans e'

theorem response_TB (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hs : DSep G T B A) :
    response M T Y A B = av M B ∅ (P M Y (T ∪ B)) := by
  unfold response
  rw [union_comm A B, obs M dc hG hs htb hta hab.symm]
  apply weighted_factor M (disjoint_empty_right _) (Pfree M (dj htb.symm hab.symm))
    (Ppos M T A)
  exact mul_comm _ _

theorem value_AB (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hay : Disjoint A Y) (hyb : Disjoint Y B) (hs : DSep G A B ∅) :
    value M T Y A B = P M Y T := by
  rw [value, response_AB M dc hG hta htb hab hs]
  have tower : av M A T (av M B (A ∪ T) (P M Y (T ∪ B))) =
      av M B T (P M Y (T ∪ B)) := by
    rw [← av_split M (dj hab.symm htb.symm), union_comm A B,
      av_split M (dj hab hta.symm), av_const M (dj hab hta.symm)
        (Pfree M (dj hay (dj hta.symm hab)))]
  rw [tower, union_comm T B, av_total M (dj hyb.symm htb.symm)]

theorem value_TA (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hay : Disjoint A Y) (hyb : Disjoint Y B) (hs : DSep G T A B) :
    value M T Y A B = P M Y T := by
  rw [value, response_TA M dc hG hta htb hab hs, union_comm T B,
    av_total M (dj hyb.symm htb.symm), av_const M hta.symm (Pfree M (dj hay hta.symm))]

theorem value_TB (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hay : Disjoint A Y) (hs : DSep G T B A) :
    value M T Y A B = av M B ∅ (P M Y (T ∪ B)) := by
  rw [value, response_TB M dc hG hta htb hab hs,
    av_const M hta.symm (av_free M (de hab) (Pfree M (dj hay (dj hta.symm hab))))]

end

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B X : Finset ι}
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem to_shape28 (hta : Disjoint T A) (htb : Disjoint T B)
    (hay : Disjoint A Y) (hab : Disjoint A B) (hyt : Disjoint Y T)
    (hyb : Disjoint Y B) (hs : DSep G Y A (B ∪ T)) :
    value M T Y A B = Proven28.shape M T Y A B := by
  have e : P M Y (T ∪ (A ∪ B)) = P M Y (T ∪ B) := by
    rw [show T ∪ (A ∪ B) = A ∪ (B ∪ T) by ac_rfl, union_comm T B]
    exact obs M dc hG hs hay.symm (dj hyb hyt) (dj hab hta.symm)
  unfold value response Proven28.shape Proven28.ratio q weighted
  rw [Pchain, e]

end

noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

theorem criterion_valid {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (hc : C.HoldsSets G R) :
    value M (R 0) (R 1) (R 2) (R 3) = act M (R 0) (R 1) ∅ := by
  have d := h.disjoint
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hc
  rcases hc with ⟨hs, hi | hi | hi⟩ | ⟨hi, hs, hn⟩
  · have e : P M (R 1) (R 0 ∪ R 3) = P M (R 1) (R 0) := by
      rw [union_comm]
      exact obs M dc hG hi (d 1 3 (by decide)) (d 1 0 (by decide)) (d 3 0 (by decide))
    rw [value, response, e, weighted_out M (Ppos M _ _)
      (Pfree M (dj (d 3 1 (by decide)) (d 3 0 (by decide)))),
      av_const M (d 2 0 (by decide)) (Pfree M (dj (d 2 1 (by decide)) (d 2 0 (by decide))))]
    simpa only [union_empty] using exchange M dc hG hs.symm (d 1 0 (by decide))
      (disjoint_empty_right _) (disjoint_empty_right _)
  · rw [value_AB M dc hG (d 0 2 (by decide)) (d 0 3 (by decide))
      (d 2 3 (by decide)) (d 2 1 (by decide)) (d 1 3 (by decide)) hi]
    simpa only [union_empty] using exchange M dc hG hs.symm (d 1 0 (by decide))
      (disjoint_empty_right _) (disjoint_empty_right _)
  · rw [value_TA M dc hG (d 0 2 (by decide)) (d 0 3 (by decide))
      (d 2 3 (by decide)) (d 2 1 (by decide)) (d 1 3 (by decide)) hi]
    simpa only [union_empty] using exchange M dc hG hs.symm (d 1 0 (by decide))
      (disjoint_empty_right _) (disjoint_empty_right _)
  · rw [value_TB M dc hG (d 0 2 (by decide)) (d 0 3 (by decide))
      (d 2 3 (by decide)) (d 2 1 (by decide)) hi,
      exchange M dc hG hs.symm (d 1 0 (by decide)) (d 1 3 (by decide)) (d 0 3 (by decide))]
    have eb : P M (R 3) ∅ = act M (R 0) (R 3) ∅ := by
      have e := preserve_after M dc hG (A := ∅) (S := ∅) h.treatment
        (by simp) (by simp) (by simp) (d 0 3 (by decide)) (by simp) (by simp)
        (by simpa only [union_empty] using hn)
      simpa only [act_empty, empty_union] using e
    simpa only [union_empty] using
      av_act M (d 3 0 (by decide)) (dj (d 3 1 (by decide)) (disjoint_empty_right _)) eb

theorem first_branch {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (hw : W_1.HoldsSets G R) (hc : H_1 n G R) :
    value M (R 0) (R 1) (R 2) (R 3) = act M (R 0) (R 1) ∅ := by
  have d := h.disjoint
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  rw [to_shape28 M dc hG (d 0 2 (by decide)) (d 0 3 (by decide))
    (d 2 1 (by decide)) (d 2 3 (by decide)) (d 1 0 (by decide)) (d 1 3 (by decide)) hw]
  exact Proven28.pruned_valid M dc hG h hc

theorem third_branch {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (hw : W_3.HoldsSets G R)
    (hc : H_3 n G (regroup ![[0], [1], [], []] R)) :
    value M (R 0) (R 1) (R 2) (R 3) = act M (R 0) (R 1) ∅ := by
  have d := h.disjoint
  have re : regroup ![[0], [1], [], []] R = ![R 0, R 1, ∅, ∅] := by
    funext i
    rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with
      rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]
  rw [re] at hc
  have hs := Proven28.emptyH2 (R := ![R 0, R 1, ∅, ∅]) rfl rfl hc
  change DSep (under G (R 0)) (R 1) (R 0) ∅ at hs
  simp only [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  have e : value M (R 0) (R 1) (R 2) (R 3) = P M (R 1) (R 0) := by
    rcases hw with hw | hw
    · exact value_AB M dc hG (d 0 2 (by decide)) (d 0 3 (by decide))
        (d 2 3 (by decide)) (d 2 1 (by decide)) (d 1 3 (by decide)) hw
    · exact value_TA M dc hG (d 0 2 (by decide)) (d 0 3 (by decide))
        (d 2 3 (by decide)) (d 2 1 (by decide)) (d 1 3 (by decide)) hw
  rw [e]
  simpa only [union_empty] using exchange M dc hG hs (d 1 0 (by decide))
    (disjoint_empty_right _) (disjoint_empty_right _)

end

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B X Z : Finset ι} {g : Fn V}

theorem weighted_outer
    (hxt : Disjoint X T) (hxa : Disjoint X A) (hxb : Disjoint X B)
    (htb : Disjoint T B) (hab : Disjoint A B)
    (e₀ : P M X (A ∪ B) = P M X A)
    (e₁ : P M X (T ∪ (A ∪ B)) = P M X (T ∪ A))
    (hg : Free X g) :
    av M X (T ∪ A) (weighted M B (P M T (X ∪ (A ∪ B))) g) =
      weighted M B (P M T (A ∪ B)) g := by
  have f₀ := Pfree M (dj hxb.symm hab.symm)
  have f₁ := Pfree M (dj hxb.symm (dj htb.symm hab.symm))
  have bayes : P M T (X ∪ (A ∪ B)) * P M X A =
      P M T (A ∪ B) * P M X (T ∪ A) := by
    have h := Pchain M X T (A ∪ B)
    rw [union_comm X T, Pchain, e₀, e₁, mul_comm] at h
    simpa only [mul_comm] using h.symm
  have hb : av M B ∅ (P M T (X ∪ (A ∪ B))) * P M X A =
      av M B ∅ (P M T (A ∪ B)) * P M X (T ∪ A) := by
    rw [mul_comm _ (P M X A), ← av_mul M f₀, mul_comm (P M X A), bayes,
      mul_comm _ (P M X (T ∪ A)), av_mul M f₁, mul_comm]
  have hn : total X (P M X A * av M B ∅ (P M T (X ∪ (A ∪ B)) * g)) =
      av M B ∅ (P M T (A ∪ B) * g) := by
    rw [← av_mul M f₀, av, total_comm hxb, total_mul (Pfree M (de hxb)),
      ← mul_assoc, ← e₀, ← Pchain, mul_comm _ g,
      total_mul hg]
    have ep : total X (P M (X ∪ T) (A ∪ B)) = P M T (A ∪ B) :=
      total_cond M.joint (dj hxt (dj hxa hxb))
    rw [ep, mul_comm g]
    rfl
  rw [weighted, av, ratio_balance (av_pos M _ _ (Ppos M _ _))
    (av_pos M _ _ (Ppos M _ _)) hb,
    total_div (av_free M (de hxb) (Pfree M (dj hxt (dj hxa hxb)))), hn]
  rfl

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem remove_outer (hta : Disjoint T A) (htb : Disjoint T B)
    (hab : Disjoint A B) (hxy : Disjoint X Y) (hxt : Disjoint X T)
    (hxa : Disjoint X A) (hxb : Disjoint X B)
    (ci : DSep G T X (A ∪ B) ∨ (DSep G B X A ∧ DSep G B X (A ∪ T))) :
    value M T Y (A ∪ X) B = value M T Y A B := by
  rw [value, av_split M (dj hxa hxt), value]
  apply congrArg (av M A T)
  unfold response
  rw [show A ∪ X ∪ B = X ∪ (A ∪ B) by ac_rfl]
  have hg := Pfree M (dj hxy (dj hxt hxb))
  rcases ci with hs | ⟨h₀, h₁⟩
  · rw [obs M dc hG hs hxt.symm (dj hta htb) (dj hxa hxb)]
    exact av_const M (dj hxa hxt)
      ((av_free M (de hxb) ((Pfree M (dj hxt (dj hxa hxb))).mul hg)).div
        (av_free M (de hxb) (Pfree M (dj hxt (dj hxa hxb)))))
  · rw [union_comm A T]
    apply weighted_outer M hxt hxa hxb htb hab
    · rw [union_comm A B]
      exact obs M dc hG h₀.symm hxb hxa hab.symm
    · rw [show T ∪ (A ∪ B) = B ∪ (A ∪ T) by ac_rfl, union_comm T A]
      exact obs M dc hG h₁.symm hxb (dj hxa hxt) (dj hab.symm htb.symm)
    · exact hg

end

noncomputable section
theorem second_branch {n : ℕ} {G' : Graph (Fin n)} {t y : Fin n}
    {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (dcAll : DoCalculusAll) (hG' : Acyclic G')
    (hw : W_2.HoldsSets G' R)
    (hc : H_2 n G' (regroup ![[0], [1], [3], []] R)) :
    SetFormula.ValidAll G' (F.bindSets R) t y := by
  let Q : Fin 4 → Finset (Fin n) := ![R 0, R 1, R 3, ∅]
  have re : regroup ![[0], [1], [3], []] R = Q := by
    funext i
    rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with
      rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion, Q]
  rw [re] at hc
  have hq : Binding Q t y := by
    refine ⟨h.treatment, h.outcome, ?_⟩
    intro i j hij
    rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with
      rfl | rfl | rfl | rfl <;>
      rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) j with
      rfl | rfl | rfl | rfl <;> simp_all [Q]
    all_goals exact h.disjoint _ _ (by decide)
  have hv := Proven13.sufficient dcAll n G' hG' Q t y hq hc
  intro card N x
  have d := h.disjoint
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  rw [eval_value h N, value_TB N (dcAll n card) hG' (d 0 2 (by decide))
    (d 0 3 (by decide)) (d 2 3 (by decide)) (d 2 1 (by decide)) hw]
  have e := hv card N x
  rw [Proven13.eval_average] at e
  change (∑ z ∈ off (R 3 ∪ ∅) x,
    cond N.joint (R 3) ∅ z * (cond N.joint ∅ ∅ z *
      cond N.joint (R 1) (R 0 ∪ (R 3 ∪ ∅)) z)) = _ at e
  have one : P N ∅ ∅ = 1 := by
    funext z
    exact div_self (obs_pos N ∅ z).ne'
  change total (R 3 ∪ ∅) (P N (R 3) ∅ * (P N ∅ ∅ * P N (R 1) (R 0 ∪ (R 3 ∪ ∅)))) x = _ at e
  simpa only [union_empty, one, one_mul, av] using e

end

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B X : Finset ι} {f f₀ g g₀ : Fn V}

theorem weighted_inner (hbx : Disjoint B X)
    (hn : av M X B (f * g) = f₀ * g₀) (hd : av M X B f = f₀) :
    weighted M (B ∪ X) f g = weighted M B f₀ g₀ := by
  rw [weighted, av_split0 M hbx, av_split0 M hbx, hn, hd]
  rfl

theorem inner_balance (hxs : Disjoint X T) (hf : Free X f₀)
    (he : P M X B * f = f₀ * P M X T) :
    av M X B (f * g) = f₀ * av M X T g ∧ av M X B f = f₀ := by
  constructor
  · rw [av, ← mul_assoc, he, mul_assoc, total_mul hf]
    rfl
  · have hn : total X (P M X T) = 1 := by
      simpa only [av, mul_one] using av_const M hxs (f := (1 : Fn V)) (fun _ _ _ => rfl)
    rw [av, he, total_mul hf, hn, mul_one]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem remove_inner29 (hta : Disjoint T A) (htb : Disjoint T B)
    (hab : Disjoint A B) (hyt : Disjoint Y T) (hyb : Disjoint Y B)
    (hxy : Disjoint X Y) (hxt : Disjoint X T) (hxa : Disjoint X A) (hxb : Disjoint X B)
    (ci : (DSep G T X (A ∪ B) ∧ DSep G T X B) ∨
      (DSep G T X (A ∪ B) ∧ DSep G Y X (B ∪ T)) ∨
      (DSep G A X B ∧ DSep G Y X (B ∪ T)) ∨
      (DSep G A X B ∧ DSep G A X (B ∪ T))) :
    value M T Y A (B ∪ X) = value M T Y A B := by
  apply congrArg (av M A T)
  unfold response
  rw [show A ∪ (B ∪ X) = X ∪ (A ∪ B) by ac_rfl,
    show T ∪ (B ∪ X) = X ∪ (T ∪ B) by ac_rfl]
  have ff := Pfree M (dj hxt (dj hxa hxb))
  have gg := Pfree M (dj hxy (dj hxt hxb))
  have eT (hs : DSep G T X (A ∪ B)) :
      P M T (X ∪ (A ∪ B)) = P M T (A ∪ B) :=
    obs M dc hG hs hxt.symm (dj hta htb) (dj hxa hxb)
  have eY (hs : DSep G Y X (B ∪ T)) :
      P M Y (X ∪ (T ∪ B)) = P M Y (T ∪ B) := by
    rw [union_comm T B]
    exact obs M dc hG hs hxy.symm (dj hyb hyt) (dj hxb hxt)
  rcases ci with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · rw [eT h₀]
    have ex : P M X B = P M X (T ∪ B) :=
      (obs M dc hG h₁.symm hxt hxb htb).symm
    apply weighted_inner M hxb.symm
    · rw [av_mul M ff, av_change M ex,
        av_total M (dj hxy (dj hxt hxb))]
    · exact av_const M hxb ff
  · rw [eT h₀, eY h₁]
    apply weighted_inner M hxb.symm
    · exact av_const M hxb (ff.mul gg)
    · exact av_const M hxb ff
  · rw [eY h₁]
    have ex : P M X B = P M X (A ∪ B) :=
      (obs M dc hG h₀.symm hxa hxb hab).symm
    have et : av M X B (P M T (X ∪ (A ∪ B))) = P M T (A ∪ B) := by
      rw [av_change M ex]
      exact av_total M (dj hxt (dj hxa hxb))
    apply weighted_inner M hxb.symm
    · rw [mul_comm, av_mul M gg, et, mul_comm]
    · exact et
  · have e₀ : P M X (A ∪ B) = P M X B :=
      obs M dc hG h₀.symm hxa hxb hab
    have e₁ : P M X (T ∪ (A ∪ B)) = P M X (T ∪ B) := by
      rw [show T ∪ (A ∪ B) = A ∪ (B ∪ T) by ac_rfl, union_comm T B]
      exact obs M dc hG h₁.symm hxa (dj hxb hxt) (dj hab hta.symm)
    have ew : P M X B * P M T (X ∪ (A ∪ B)) =
        P M T (A ∪ B) * P M X (T ∪ B) := by
      have e := Pchain M X T (A ∪ B)
      rw [union_comm X T, Pchain, e₀, e₁] at e
      exact e.symm
    have ⟨en,ed⟩ := inner_balance M (dj hxt hxb) ff ew
      (g := P M Y (X ∪ (T ∪ B)))
    rw [av_total M (dj hxy (dj hxt hxb))] at en
    exact weighted_inner M hxb.symm en ed

end

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B C X : Finset ι}

def rvalue (T Y A B C : Finset ι) :=
  av M (A ∪ C) T (weighted M B (act M C T (A ∪ B)) (act M T Y B))

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem start_rvalue
    (hta : Disjoint T A) (htb : Disjoint T B) (htc : Disjoint T C)
    (hyt : Disjoint Y T) (hyb : Disjoint Y B)
    (hca : Disjoint C A) (hcb : Disjoint C B)
    (h₀ : DSep (under G T) Y T B)
    (h₁ : DSep (under G C) T C (A ∪ B)) :
    value M T Y (A ∪ C) B = rvalue M T Y A B C := by
  unfold value response rvalue
  rw [exchange M dc hG h₀ hyt hyb htb,
    show A ∪ C ∪ B = C ∪ (A ∪ B) by ac_rfl,
    exchange M dc hG h₁ htc (dj hta htb) (dj hca hcb)]

end

noncomputable section
theorem rvalue_base {n : ℕ} {G' : Graph (Fin n)} {t y : Fin n}
    {V' : Fin n → Type} [∀ i, Fintype (V' i)] [∀ i, DecidableEq (V' i)]
    (N : Model G' V') (dc' : DoCalculus (Fin n) V') (hG' : Acyclic G')
    {R : Fin 5 → Finset (Fin n)} (h : Binding R t y)
    (hc : C_4.HoldsSets G' R) :
    rvalue N (R 0) (R 1) (R 2) (R 3) (R 4) = act N (R 0) (R 1) ∅ := by
  have d := h.disjoint
  simp only [C_4, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, under_empty] at hc
  have ey : act N (R 0) (R 1) (R 3) = act N (R 0) (R 1) ∅ := by
    simpa only [union_empty] using act_obs N dc' hG' (d 0 1 (by decide))
      (d 0 3 (by decide)) (disjoint_empty_right _) (d 1 3 (by decide))
      (disjoint_empty_right _) (disjoint_empty_right _) (by simpa only [union_empty] using hc)
  rw [rvalue, ey, weighted_out N (act_pos N _ _ _)
    (act_free N (d 3 0 (by decide)) (de (d 3 1 (by decide)))),
    av_const N (jd (d 2 0 (by decide)) (d 4 0 (by decide)))
      (act_free N (jd (d 2 0 (by decide)) (d 4 0 (by decide)))
        (de (jd (d 2 1 (by decide)) (d 4 1 (by decide)))))]

theorem rvalue_split {n : ℕ} {G' : Graph (Fin n)} {t y : Fin n}
    {V' : Fin n → Type} [∀ i, Fintype (V' i)] [∀ i, DecidableEq (V' i)]
    (N : Model G' V') (dc' : DoCalculus (Fin n) V') (hG' : Acyclic G')
    {R : Fin 6 → Finset (Fin n)} (h : Binding R t y)
    (hw : W_4_1.HoldsSets G' R) :
    rvalue N (R 0) (R 1) (R 2) (R 3 ∪ R 5) (R 4) = act N (R 0) (R 1) ∅ := by
  have d := h.disjoint
  simp only [W_4_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, under_empty, bar_empty] at hw
  obtain ⟨ht,hy,hi,hb⟩ := hw
  have ef : act N (R 4) (R 0) (R 2 ∪ (R 3 ∪ R 5)) =
      act N (R 4) (R 0) (R 2 ∪ R 5) := by
    rw [show R 2 ∪ (R 3 ∪ R 5) = R 3 ∪ (R 2 ∪ R 5) by ac_rfl]
    exact act_obs N dc' hG' (d 4 0 (by decide)) (d 4 3 (by decide))
      (dj (d 4 2 (by decide)) (d 4 5 (by decide))) (d 0 3 (by decide))
      (dj (d 0 2 (by decide)) (d 0 5 (by decide)))
      (dj (d 3 2 (by decide)) (d 3 5 (by decide)))
      (by rwa [show R 4 ∪ (R 2 ∪ R 5) = R 2 ∪ (R 5 ∪ R 4) by ac_rfl])
  have eg : act N (R 0) (R 1) (R 3 ∪ R 5) = act N (R 0) (R 1) (R 3) := by
    rw [union_comm]
    exact act_obs N dc' hG' (d 0 1 (by decide)) (d 0 5 (by decide)) (d 0 3 (by decide))
      (d 1 5 (by decide)) (d 1 3 (by decide)) (d 5 3 (by decide)) hy
  have eb : P N (R 3) ∅ = act N (R 0) (R 3) ∅ := by
    have e := act_drop N dc' hG' (T := ∅) (S := ∅) (X := R 0) (Y := R 3)
      (by simp) (by simp) (by simp) (d 3 0 (by decide)) (by simp) (by simp)
      (by simp) (by simpa only [bar_empty, empty_union, union_empty] using hb)
    simpa only [empty_union, union_empty, act_empty] using e.symm
  have ea : av N (R 3) ∅ (act N (R 0) (R 1) (R 3)) = act N (R 0) (R 1) ∅ := by
    simpa only [union_empty] using av_act N (d 3 0 (by decide))
      (de (d 3 1 (by decide))) eb
  rw [rvalue, ef, eg, weighted_split N dc' hG' (d 3 5 (by decide)) hi
    (act_pos N _ _ _)
    (act_free N (d 3 4 (by decide))
      (dj (d 3 0 (by decide)) (dj (d 3 2 (by decide)) (d 3 5 (by decide)))))
    (act_free N (d 5 0 (by decide)) (dj (d 5 1 (by decide)) (d 5 3 (by decide)))), ea,
    av_const N (jd (d 2 0 (by decide)) (d 4 0 (by decide)))
      (act_free N (jd (d 2 0 (by decide)) (d 4 0 (by decide)))
        (de (jd (d 2 1 (by decide)) (d 4 1 (by decide)))))]

end

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B C X E : Finset ι}
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem rremoveA (hct : Disjoint C T) (hca : Disjoint C A) (hcb : Disjoint C B)
    (hxt : Disjoint X T) (hxy : Disjoint X Y) (hxa : Disjoint X A)
    (hxb : Disjoint X B) (hxc : Disjoint X C)
    (hta : Disjoint T A) (htb : Disjoint T B)
    (hs : DSep (bar G C) T X (C ∪ (A ∪ B))) :
    rvalue M T Y (A ∪ X) B C = rvalue M T Y A B C := by
  unfold rvalue
  rw [show A ∪ X ∪ C = (A ∪ C) ∪ X by ac_rfl,
    av_split M (dj (dj hxa hxc) hxt),
    show (A ∪ X) ∪ B = X ∪ (A ∪ B) by ac_rfl,
    act_obs M dc hG hct hxc.symm (dj hca hcb) hxt.symm (dj hta htb) (dj hxa hxb) hs]
  apply congrArg (av M (A ∪ C) T)
  exact av_const M (dj (dj hxa hxc) hxt)
    (((av_free M (de hxb)
      ((act_free M hxc (dj hxt (dj hxa hxb))).mul
        (act_free M hxt (dj hxy hxb))))).div
      (av_free M (de hxb) (act_free M hxc (dj hxt (dj hxa hxb)))))

theorem rremoveB1 (hct : Disjoint C T) (hca : Disjoint C A) (hcb : Disjoint C B)
    (hta : Disjoint T A) (htb : Disjoint T B)
    (hxt : Disjoint X T) (hxy : Disjoint X Y) (hxa : Disjoint X A)
    (hxb : Disjoint X B) (hxc : Disjoint X C)
    (hs : DSep (bar G C) T X (C ∪ (A ∪ B)))
    (ex : P M X B = act M T X B) :
    rvalue M T Y A (B ∪ X) C = rvalue M T Y A B C := by
  apply congrArg (av M (A ∪ C) T)
  rw [show A ∪ (B ∪ X) = X ∪ (A ∪ B) by ac_rfl,
    act_obs M dc hG hct hxc.symm (dj hca hcb) hxt.symm (dj hta htb) (dj hxa hxb) hs,
    show act M T Y (B ∪ X) = act M T Y (X ∪ B) by rw [union_comm]]
  have ff := act_free M hxc (dj hxt (dj hxa hxb))
  apply weighted_inner M hxb.symm
  · rw [av_mul M ff, av_act M hxt (dj hxy hxb) ex]
  · exact av_const M hxb ff

theorem rremoveB2 (hxt : Disjoint X T) (hxy : Disjoint X Y)
    (hxa : Disjoint X A) (hxb : Disjoint X B) (hxc : Disjoint X C)
    (hty : Disjoint T Y) (htb : Disjoint T B) (hyb : Disjoint Y B)
    (hs : DSep (bar G T) Y X (T ∪ B))
    (ex : P M X B = act M C X (A ∪ B)) :
    rvalue M T Y A (B ∪ X) C = rvalue M T Y A B C := by
  apply congrArg (av M (A ∪ C) T)
  rw [show act M T Y (B ∪ X) = act M T Y (X ∪ B) by rw [union_comm],
    act_obs M dc hG hty hxt.symm htb hxy.symm hyb hxb hs]
  rw [show A ∪ (B ∪ X) = X ∪ (A ∪ B) by ac_rfl]
  have et := av_act M hxc (dj hxt (dj hxa hxb)) ex
  apply weighted_inner M hxb.symm
  · rw [mul_comm, av_mul M (act_free M hxt (dj hxy hxb)), et, mul_comm]
  · exact et

theorem rpart_weight
    (hcx : Disjoint C X) (hce : Disjoint C E) (hcb : Disjoint C B)
    (hxe : Disjoint X E) (hxb : Disjoint X B) (heb : Disjoint E B)
    (hca : Disjoint C A) (hea : Disjoint E A) (hxa : Disjoint X A) (hab : Disjoint A B)
    (h₀ : DSep G X C B) (h₁ : DSep (under G C) X C B)
    (hn : ¬ ∃ i ∈ E, i ∈ ancestors (bar G C) B)
    (h₂ : DSep (bar G (C ∪ E)) X E (B ∪ C))
    (h₃ : DSep (bar G (C ∪ E)) X A (B ∪ (C ∪ E))) :
    P M X B = act M (C ∪ E) X (A ∪ B) := by
  have e₀ := obs M dc hG h₀ hcx.symm hxb hcb
  have e₁ := exchange M dc hG h₁ hcx.symm hxb hcb
  have e₂ := act_drop M dc hG hcx hce hcb hxe hxb heb hn
    (by simpa only [union_comm C E, union_comm B C] using h₂)
  have e₃ := act_obs M dc hG (jd hcx hxe.symm) (jd hca hea) (jd hcb heb)
    hxa hxb hab (by simpa only [union_comm B (C ∪ E)] using h₃)
  rw [union_comm E C] at e₂
  rw [e₃, e₂, ← e₁, e₀]

end

noncomputable section
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

theorem value_step {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) :
    value M (R 0) (R 1) (R 2) (R 3) =
      value M (R 0) (R 1) (remove R i v 2) (remove R i v 3) := by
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
    exact remove_outer M dc hG hta htb hab hxy hxt hxa hxb hd
  · change R 3 = R 3 \ {v} ∪ {v} at eq
    rw [eq]
    simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty] at hd
    exact remove_inner29 M dc hG hta htb hab hyt hyb hxy hxt hxa hxb hd

theorem rstepA {R : Fin 6 → Finset (Fin n)} (h : Binding R t y)
    (hd : D_4 0 n G R) :
    rvalue M (R 0) (R 1) (R 2 ∪ R 5) (R 3) (R 4) =
      rvalue M (R 0) (R 1) (R 2) (R 3) (R 4) := by
  have d := h.disjoint
  simp only [D_4, Matrix.cons_val_zero, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion,
    List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    under_empty] at hd
  apply rremoveA M dc hG (d 4 0 (by decide)) (d 4 2 (by decide)) (d 4 3 (by decide))
    (d 5 0 (by decide)) (d 5 1 (by decide)) (d 5 2 (by decide)) (d 5 3 (by decide))
    (d 5 4 (by decide)) (d 0 2 (by decide)) (d 0 3 (by decide))
  rwa [show R 4 ∪ (R 2 ∪ R 3) = R 2 ∪ (R 3 ∪ R 4) by ac_rfl]

theorem rstepB {R : Fin 6 → Finset (Fin n)} (h : Binding R t y)
    (hd : D_4 1 n G R) :
    rvalue M (R 0) (R 1) (R 2) (R 3 ∪ R 5) (R 4) =
      rvalue M (R 0) (R 1) (R 2) (R 3) (R 4) := by
  have d := h.disjoint
  simp only [D_4, Matrix.cons_val_one, Matrix.cons_val_zero, GraphCond.or, Crit.sets,
    Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty, under_empty, bar_empty] at hd
  rcases hd with ⟨hs, ⟨hn,hx⟩ | ⟨hx,hxu⟩⟩ | hp
  · apply rremoveB1 M dc hG (d 4 0 (by decide)) (d 4 2 (by decide)) (d 4 3 (by decide))
      (d 0 2 (by decide)) (d 0 3 (by decide)) (d 5 0 (by decide)) (d 5 1 (by decide))
      (d 5 2 (by decide)) (d 5 3 (by decide)) (d 5 4 (by decide))
      (by rwa [show R 4 ∪ (R 2 ∪ R 3) = R 2 ∪ (R 3 ∪ R 4) by ac_rfl])
    have e := act_drop M dc hG (T := ∅) (Y := R 5) (X := R 0) (S := R 3)
      (by simp) (by simp) (by simp) (d 5 0 (by decide)) (d 5 3 (by decide))
      (d 0 3 (by decide)) (by simpa only [bar_empty] using hn)
      (by simpa only [bar_empty, union_empty, empty_union] using hx)
    simpa only [union_empty, act_empty] using e.symm
  · apply rremoveB1 M dc hG (d 4 0 (by decide)) (d 4 2 (by decide)) (d 4 3 (by decide))
      (d 0 2 (by decide)) (d 0 3 (by decide)) (d 5 0 (by decide)) (d 5 1 (by decide))
      (d 5 2 (by decide)) (d 5 3 (by decide)) (d 5 4 (by decide))
      (by rwa [show R 4 ∪ (R 2 ∪ R 3) = R 2 ∪ (R 3 ∪ R 4) by ac_rfl])
    exact (obs M dc hG hx (d 5 0 (by decide)) (d 5 3 (by decide)) (d 0 3 (by decide))).symm.trans
      (exchange M dc hG hxu (d 5 0 (by decide)) (d 5 3 (by decide)) (d 0 3 (by decide)))
  · obtain ⟨E, he, hp⟩ := hp
    have hd := (split_bind (i := 2) h he).disjoint
    let Q := isolateSet R 2 E
    change Crit.HoldsSets G Q _ at hp
    simp only [Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty, under_empty, bar_empty] at hp
    obtain ⟨h₀,h₁,hn,h₂,h₃,hy⟩ := hp
    have ex := rpart_weight M dc hG
      (hd 4 5 (by decide)) (hd 4 6 (by decide)) (hd 4 3 (by decide))
      (hd 5 6 (by decide)) (hd 5 3 (by decide)) (hd 6 3 (by decide))
      (hd 4 2 (by decide)) (hd 6 2 (by decide)) (hd 5 2 (by decide)) (hd 2 3 (by decide))
      h₀ h₁ hn h₂ h₃
    change P M (R 5) (R 3) = act M (R 4 \ E ∪ E) (R 5) (R 2 ∪ R 3) at ex
    change E ⊆ R 4 at he
    rw [sdiff_union_of_subset he] at ex
    apply rremoveB2 M dc hG (d 5 0 (by decide)) (d 5 1 (by decide)) (d 5 2 (by decide))
      (d 5 3 (by decide)) (d 5 4 (by decide)) (d 0 1 (by decide)) (d 0 3 (by decide))
      (d 1 3 (by decide)) hy ex

end

noncomputable section
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

theorem rvalue_step {R : Fin 5 → Finset (Fin n)} (h : Binding R t y)
    (i : Fin 3) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : D_4 i n G (isolateRole R i v)) :
    rvalue M (R 0) (R 1) (R 2) (R 3) (R 4) =
      rvalue M (R 0) (R 1) (remove R i v 2) (remove R i v 3) (remove R i v 4) := by
  have eq := (sdiff_union_of_subset (singleton_subset_iff.mpr hv)).symm
  rcases three i with rfl | rfl | rfl
  · change R 2 = R 2 \ {v} ∪ {v} at eq
    rw [eq]
    exact rstepA M dc hG (R := isolateRole R 0 v) (iso_bind (i := 0) h hv) hd
  · change R 3 = R 3 \ {v} ∪ {v} at eq
    rw [eq]
    exact rstepB M dc hG (R := isolateRole R 1 v) (iso_bind (i := 1) h hv) hd
  · exact False.elim hd

theorem rvalue_valid {R : Fin 5 → Finset (Fin n)} (h : Binding R t y)
    (hc : H_4 n G R) :
    rvalue M (R 0) (R 1) (R 2) (R 3) (R 4) = act M (R 0) (R 1) ∅ := by
  unfold H_4 at hc
  induction hc with
  | base R hc =>
    rcases hc with hc | ⟨S,hs,hw,hp⟩
    · exact rvalue_base M dc hG h hc
    · have e := rvalue_split M dc hG (split_bind (i := 1) h hs) hw
      change rvalue M (R 0) (R 1) (R 2) (R 3 \ S ∪ S) (R 4) = act M (R 0) (R 1) ∅ at e
      change S ⊆ R 3 at hs
      rwa [sdiff_union_of_subset hs] at e
  | step R i v hv hd _ ih =>
    rw [rvalue_step M dc hG h i v hv hd]
    have e := ih (rem_bind h hv)
    rcases three i with rfl | rfl | rfl <;> exact e

theorem fourth_branch {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (hc : GraphCond.via 0 W_4 ![[0], [1], [2], [3], [4]] H_4 n G R) :
    value M (R 0) (R 1) (R 2) (R 3) = act M (R 0) (R 1) ∅ := by
  obtain ⟨S,hs,hw,hp⟩ := hc
  let Q := isolateSet R 0 S
  have hq : Binding Q t y := split_bind h hs
  have re : regroup ![[0], [1], [2], [3], [4]] Q = Q := by
    funext i
    rcases five i with rfl | rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]
  change H_4 n G (regroup ![[0], [1], [2], [3], [4]] Q) at hp
  rw [re] at hp
  change W_4.HoldsSets G Q at hw
  simp only [W_4, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  have d := hq.disjoint
  have e := (start_rvalue M dc hG (d 0 2 (by decide)) (d 0 3 (by decide)) (d 0 4 (by decide))
    (d 1 0 (by decide)) (d 1 3 (by decide)) (d 4 2 (by decide)) (d 4 3 (by decide))
    hw.1 hw.2).trans (rvalue_valid M dc hG hq hp)
  change value M (R 0) (R 1) (R 2 \ S ∪ S) (R 3) = act M (R 0) (R 1) ∅ at e
  change S ⊆ R 2 at hs
  rwa [sdiff_union_of_subset hs] at e

end

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B X : Finset ι}

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG in
theorem q_remove29 (hta : Disjoint T A) (htb : Disjoint T B)
    (hab : Disjoint A B) (hxt : Disjoint X T) (hxa : Disjoint X A)
    (hxb : Disjoint X B)
    (ci : DSep G T X (A ∪ B) ∨ DSep G A X B) :
    q M T A (B ∪ X) = q M T A B := by
  rw [q, av_split0 M hxb.symm, union_comm B X, union_left_comm A X,
    collapse M dc hG (dj hxt (dj hxa hxb)) (dj hta htb) hab
      (ci.imp_right DSep.symm)]
  rfl

end

noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG in
theorem emptied_q29 {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (hc : Emptied O_5 1 n G R) :
    q M (R 0) (R 2) (R 3) = P M (R 0) (R 2) := by
  induction hc with
  | done R he =>
    change R 3 = ∅ at he
    rw [he, q, av_empty, union_empty]
  | step R v hv hd _ ih =>
    change v ∈ R 3 at hv
    have d := (iso_bind (i := 1) h hv).disjoint
    simp only [O_5, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty] at hd
    have e := q_remove29 M dc hG
      (d 0 2 (by decide)) (d 0 3 (by decide)) (d 2 3 (by decide))
      (d 4 0 (by decide)) (d 4 2 (by decide)) (d 4 3 (by decide)) hd
    change q M (R 0) (R 2) (R 3 \ {v} ∪ {v}) =
      q M (R 0) (R 2) (R 3 \ {v}) at e
    rw [sdiff_union_of_subset (singleton_subset_iff.mpr hv)] at e
    exact e.trans (ih (rem_bind h hv))
end

noncomputable section
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V)
variable {T Y A B : Finset (Fin n)}

theorem eval27_swapped29 (hta : Disjoint T A) (htb : Disjoint T B)
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hab : Disjoint A B) (x : ∀ j, V j) :
    (Proven27.F.bindSets ![T,Y,B,A]).eval M.joint x =
      (av M A ∅ (av M B ∅ (P M T (A ∪ B) * P M Y (T ∪ B))) /
        av M A ∅ (q M T A B)) x := by
  let f := P M T (A ∪ B)
  let g := P M Y (T ∪ B)
  let w := P M B ∅ * (P M A ∅ * f)
  have eg : total Y g = 1 := by
    have e := av_const M (dj hyt hyb) (f := (1 : Fn V)) (fun _ _ _ => rfl)
    simpa only [av, mul_one] using e
  have ew : Free Y w :=
    (Pfree M (de hyb)).mul ((Pfree M (de hya)).mul (Pfree M (dj hyt (dj hya hyb))))
  have ey : total Y (w * g) = w := by rw [total_mul ew, eg, mul_one]
  have rearr (k : Fn V) : total (B ∪ A) (w * k) =
      av M A ∅ (av M B ∅ (f * k)) := by
    rw [union_comm B A, total_union hab]
    have e : w * k = P M A ∅ * (P M B ∅ * (f * k)) := by
      dsimp [w]
      ac_rfl
    rw [e, total_mul (Pfree M (de hab.symm))]
    rfl
  have en := rearr g
  have ed : total (Y ∪ (B ∪ A)) (w * g) = av M A ∅ (q M T A B) := by
    rw [union_comm Y (B ∪ A), total_union (jd hyb.symm hya.symm), ey]
    have e : total (B ∪ A) w = av M A ∅ (av M B ∅ f) := by
      simpa only [mul_one] using rearr (1 : Fn V)
    exact e
  simp only [Proven27.F, Formula.bindSets, SetFormula.eval_div, SetFormula.eval_sum,
    SetFormula.eval_mul, SetFormula.eval_prob, biUnion_insert, singleton_biUnion,
    biUnion_empty, union_empty, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  change total (B ∪ A) (P M B ∅ * (P M A ∅ *
      (P M T (B ∪ A) * g))) x /
    total (Y ∪ (B ∪ A)) (P M B ∅ * (P M A ∅ *
      (P M T (B ∪ A) * g))) x = _
  rw [union_comm B A]
  have ei : P M B ∅ * (P M A ∅ * (f * g)) = w * g := by
    dsimp [w]
    ac_rfl
  change total (A ∪ B) (P M B ∅ * (P M A ∅ * (f * g))) x /
    total (Y ∪ (A ∪ B)) (P M B ∅ * (P M A ∅ * (f * g))) x = _
  rw [ei]
  conv_lhs => rw [← union_comm B A]
  rw [en, ed]
  rfl

theorem value27_eq29 (hta : Disjoint T A) (htb : Disjoint T B)
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hab : Disjoint A B)
    (hq : q M T A B = P M T A) (x : ∀ j, V j) :
    value M T Y A B x = (Proven27.F.bindSets ![T,Y,B,A]).eval M.joint x := by
  rw [eval27_swapped29 M hta htb hyt hya hyb hab, hq]
  have ed : av M A ∅ (P M T A) = P M T ∅ := by
    simpa only [union_empty] using av_total M (de hta.symm)
  rw [ed]
  let k := av M B ∅ (P M T (A ∪ B) * P M Y (T ∪ B))
  have e : P M A T * (k / P M T A) = P M A ∅ * k / P M T ∅ := by
    have hc := Pchain M A T ∅
    rw [union_comm A T, Pchain] at hc
    simp only [union_empty] at hc
    funext z
    have hp := congrFun hc z
    simp only [Pi.mul_apply] at hp
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [← mul_div_assoc]
    apply (div_eq_div_iff (Ppos M T A z).ne' (Ppos M T ∅ z).ne').mpr
    calc
      _ = (P M T ∅ z * P M A T z) * k z := by ac_rfl
      _ = (P M A ∅ z * P M T A z) * k z := congrArg (· * k z) hp
      _ = _ := by ac_rfl
  change total A (P M A T * (k / q M T A B)) x =
    (av M A ∅ k / P M T ∅) x
  rw [hq, e, total_div (Pfree M (de hta.symm))]
  rfl
end

noncomputable section
theorem fifth_branch {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (dc : DoCalculusAll) (hG : Acyclic G)
    (hc : GraphCond.viaEmptied 1 O_5 W_5 ![[0], [1], [3], [2]] H_5 n G R)
    (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    value M (R 0) (R 1) (R 2) (R 3) x = M.effect t y x := by
  obtain ⟨_,he,hc⟩ := hc
  have d := h.disjoint
  have hq := emptied_q29 M (dc n card) hG h he
  rw [value27_eq29 M (d 0 2 (by decide)) (d 0 3 (by decide))
    (d 1 0 (by decide)) (d 1 2 (by decide)) (d 1 3 (by decide)) (d 2 3 (by decide)) hq]
  have re : regroup ![[0], [1], [3], [2]] R = ![R 0, R 1, R 3, R 2] := by
    funext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by revert i; decide) with
      rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]
  rw [re] at hc
  have hR : Binding ![R 0, R 1, R 3, R 2] t y := by
    constructor
    · exact h.treatment
    · exact h.outcome
    · intro i j hij
      rcases (show ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by decide) i with
        rfl | rfl | rfl | rfl <;>
      rcases (show ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by decide) j with
        rfl | rfl | rfl | rfl <;> simp_all
  exact Proven27.sufficient dc n G hG _ t y hR hc card M x
end
theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hR hc card M x
  rw [eval_value hR M]
  unfold H at hc
  induction hc with
  | base R hc =>
    rcases hc with hc | ⟨hw,hc⟩ | ⟨hw,hc⟩ | ⟨hw,hc⟩ | hc | hc
    · rw [criterion_valid M (dc n card) hG hR hc, hR.treatment, hR.outcome,
        M.effect_eq_cond hG]
      rfl
    · have re : regroup ![[0], [1], [2], [3]] R = R := by
        funext i
        rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with
          rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]
      rw [re] at hc
      rw [first_branch M (dc n card) hG hR hw hc, hR.treatment, hR.outcome,
        M.effect_eq_cond hG]
      rfl
    · have e := second_branch hR dc hG hw hc card M x
      rwa [eval_value hR M] at e
    · rw [third_branch M (dc n card) hG hR hw hc, hR.treatment, hR.outcome,
        M.effect_eq_cond hG]
      rfl
    · rw [fourth_branch M (dc n card) hG hR hc, hR.treatment, hR.outcome,
        M.effect_eq_cond hG]
      rfl
    · exact fifth_branch hR dc hG hc card M x
  | step R i v hv hd _ ih =>
    rw [value_step M (dc n card) hG hR i v hv hd]
    have e := ih (rem_bind hR hv)
    rcases two i with rfl | rfl <;> exact e

end IdTheory.Discovered.Shape29

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape29.F IdTheory.Discovered.Shape29.H :=
  IdTheory.Discovered.Shape29.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape29.F IdTheory.Discovered.Shape29.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape29.sufficient

#print axioms IdTheory.Discovered.Shape29.sufficient
