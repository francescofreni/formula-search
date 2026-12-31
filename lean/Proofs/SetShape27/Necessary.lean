import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetPart
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape27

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
-- Copied from the permitted set proof for shape 26.
namespace Auxiliary26


open IdTheory Finset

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
/-
First prove that either of the two elementary deletions preserves
the ratio. The induction in necessary_of_reduced then leaves a binding
at which neither deletion is available.

For a positive model write V for the union of the two blocks. Weighting
its joint distribution by P(A) P(B) / P(V) gives a probability law.
Validity specifies its conditional outcome law given treatment. The
proof tests this identity on enlarged finite spaces and on subgraphs.
The resulting ancestor restrictions determine the parts to use in the
three successive viaTwo steps.
-/
noncomputable section

open IdTheory.SetTools

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

section Averaging

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

def score26 (P : (∀ i, V i) → ℝ) (A B X : Finset ι) (z : ∀ i, V i) : ℝ :=
  cond P A ∅ z * (cond P B ∅ z * cond P X (A ∪ B) z)

def sum26 (P : (∀ i, V i) → ℝ) (A B X S : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off S x, score26 P A B X z

theorem score26_swap (P : (∀ i, V i) → ℝ) (A B X : Finset ι) (z : ∀ i, V i) :
    score26 P A B X z = score26 P B A X z := by
  unfold score26
  rw [union_comm A B]
  ring

theorem sum26_swap (P : (∀ i, V i) → ℝ) (A B X S : Finset ι) (x : ∀ i, V i) :
    sum26 P A B X S x = sum26 P B A X S x := by
  unfold sum26
  exact sum_congr rfl (fun z _ => score26_swap P A B X z)

theorem score26_removeA (hG : Acyclic G) (M : Model G V)
    {A B X : Finset ι} {c : ι} (ha : c ∉ A) (hb : c ∉ B) (hx : c ∉ X)
    (hd : DSep G X {c} (A ∪ B) ∨ DSep G B {c} A) (z : ∀ i, V i) :
    (∑ u : V c, score26 M.joint (insert c A) B X (Function.update z c u)) =
      score26 M.joint A B X z := by
  have he := eliminatePair M (A := A) (D := ∅) (Y := X) (E := A ∪ B)
    (c := c) (by simp [ha]) (by simp [hx,ha,hb])
  have hc : (∀ w, cond M.joint X (insert c (A ∪ B)) w = cond M.joint X (A ∪ B) w) ∨
      (∀ w, cond M.joint {c} (A ∪ ∅) w = cond M.joint {c} (A ∪ B) w) := by
    rcases hd with hd | hd
    · left
      intro w
      simpa only [singleton_union] using markov hG M hd w
    · right
      intro w
      simpa only [union_empty, union_comm B A] using (markov hG M hd.symm w).symm
  have hbu (u : V c) : cond M.joint B ∅ (Function.update z c u) = cond M.joint B ∅ z :=
    condEq M.joint (by simpa using hb) z u
  unfold score26
  simp only [insert_union, hbu, mul_left_comm (cond M.joint (insert c A) ∅ _)
    (cond M.joint B ∅ z), ← mul_sum]
  rw [he hc z]
  ring

theorem sum26_removeA (hG : Acyclic G) (M : Model G V)
    {A B X S : Finset ι} {c : ι} (ha : c ∉ A) (hb : c ∉ B) (hx : c ∉ X)
    (hs : c ∉ S) (hd : DSep G X {c} (A ∪ B) ∨ DSep G B {c} A)
    (x : ∀ i, V i) :
    sum26 M.joint (insert c A) B X (insert c S) x = sum26 M.joint A B X S x := by
  unfold sum26
  rw [sum_off_insert hs]
  exact sum_congr rfl (fun z _ => score26_removeA hG M ha hb hx hd z)

theorem sum26_removeB (hG : Acyclic G) (M : Model G V)
    {A B X S : Finset ι} {c : ι} (ha : c ∉ A) (hb : c ∉ B) (hx : c ∉ X)
    (hs : c ∉ S) (hd : DSep G X {c} (A ∪ B) ∨ DSep G A {c} B)
    (x : ∀ i, V i) :
    sum26 M.joint A (insert c B) X (insert c S) x = sum26 M.joint A B X S x := by
  rw [sum26_swap M.joint A, sum26_swap M.joint A B]
  exact sum26_removeA hG M hb ha hx hs (by simpa only [union_comm B A] using hd) x

def ratio26 (P : (∀ i, V i) → ℝ) (A B : Finset ι) (t y : ι)
    (x : ∀ i, V i) : ℝ :=
  sum26 P A B {t,y} (A ∪ B) x / sum26 P A B {t,y} (insert y (A ∪ B)) x

theorem ratio26_removeA (hG : Acyclic G) (M : Model G V)
    {A B : Finset ι} {c t y : ι} (ha : c ∉ A) (hb : c ∉ B)
    (ht : c ≠ t) (hy : c ≠ y)
    (hd : DSep G {t,y} {c} (A ∪ B) ∨ DSep G B {c} A) (x : ∀ i, V i) :
    ratio26 M.joint (insert c A) B t y x = ratio26 M.joint A B t y x := by
  unfold ratio26
  simp only [insert_union, insert_comm y c]
  rw [sum26_removeA hG M ha hb (by simp [ht,hy]) (by simp [ha,hb]) hd,
    sum26_removeA hG M ha hb (by simp [ht,hy]) (by simp [ha,hb,hy]) hd]

theorem ratio26_removeB (hG : Acyclic G) (M : Model G V)
    {A B : Finset ι} {c t y : ι} (ha : c ∉ A) (hb : c ∉ B)
    (ht : c ≠ t) (hy : c ≠ y)
    (hd : DSep G {t,y} {c} (A ∪ B) ∨ DSep G A {c} B) (x : ∀ i, V i) :
    ratio26 M.joint A (insert c B) t y x = ratio26 M.joint A B t y x := by
  unfold ratio26
  simp only [union_insert, insert_comm y c]
  rw [sum26_removeB hG M ha hb (by simp [ht,hy]) (by simp [ha,hb]) hd,
    sum26_removeB hG M ha hb (by simp [ht,hy]) (by simp [ha,hb,hy]) hd]

theorem eval_ratio26 {n : ℕ} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    (hr : Binding R t y) {V : Fin n → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {G : Graph (Fin n)}
    (M : Model G V) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = ratio26 M.joint (R 2) (R 3) t y x := by
  have he (z : ∀ i, V i) :
      cond M.joint {t} (R 2 ∪ R 3) z * cond M.joint {y} ({t} ∪ (R 2 ∪ R 3)) z =
        cond M.joint {t,y} (R 2 ∪ R 3) z := by
    simpa only [singleton_union, pair_comm y t] using
      (condChain M {t} {y} (R 2 ∪ R 3) z).symm
  simp only [F, Formula.bindSets, SetFormula.eval, biUnion_insert, singleton_biUnion,
    biUnion_empty, hr.treatment, hr.outcome]
  simp only [he]
  rfl

end Averaging

section Bindings

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem binding_removed {k n : ℕ} {R : Fin (k + 2) → Finset (Fin n)}
    {t y : Fin n} (hr : Binding R t y) (i : Fin k) (v : Fin n) :
    Binding (remove R i v) t y := by
  have hsub (j : Fin (k + 2)) : remove R i v j ⊆ R j := by
    by_cases h : j = i.succ.succ
    · subst j
      simpa only [remove, Function.update_self] using
        (sdiff_subset : R i.succ.succ \ {v} ⊆ R i.succ.succ)
    · simp [remove, Function.update_of_ne h]
  refine ⟨?_,?_,fun j l hjl => (hr.disjoint j l hjl).mono (hsub j) (hsub l)⟩
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.treatment]
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.outcome]

theorem binding_apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa [hr.treatment,hr.outcome] using hr.disjoint 0 1 (by decide)
  · simpa [hr.treatment] using hr.disjoint 0 2 (by decide)
  · simpa [hr.treatment] using hr.disjoint 0 3 (by decide)
  · simpa [hr.outcome] using hr.disjoint 1 2 (by decide)
  · simpa [hr.outcome] using hr.disjoint 1 3 (by decide)

theorem dropA_iff (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
      DSep G {t,y} {v} ((R 2 \ {v}) ∪ R 3) ∨ DSep G (R 3) {v} (R 2 \ {v}) := by
  have h0 : isolateRole R 0 v 0 = {t} := (binding_removed hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (binding_removed hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = R 3 := by
    change Function.update R 2 (R 2 \ {v}) 3 = _
    simp
  have h4 : isolateRole R 0 v 4 = {v} := Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

theorem dropB_iff (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
      DSep G {t,y} {v} (R 2 ∪ (R 3 \ {v})) ∨ DSep G (R 2) {v} (R 3 \ {v}) := by
  have h0 : isolateRole R 1 v 0 = {t} := (binding_removed hr 1 v).treatment
  have h1 : isolateRole R 1 v 1 = {y} := (binding_removed hr 1 v).outcome
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    simp
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

theorem removal_preserves (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hin : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    {V : Fin n → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_ratio26 hr, eval_ratio26 (binding_removed hr i v)]
  obtain ⟨_,htA,htB,hyA,hyB⟩ := binding_apart hr
  rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 from by decide) i with rfl|rfl
  · change ratio26 _ (R 2) (R 3) t y x =
      ratio26 _ (Function.update R 2 (R 2 \ {v}) 2)
        (Function.update R 2 (R 2 \ {v}) 3) t y x
    simp only [Function.update_self, Function.update_of_ne (show (3 : Fin 4) ≠ 2 by decide)]
    have he := ratio26_removeA hG M (A := R 2 \ {v}) (B := R 3)
      (by simp) (fun h => disjoint_left.mp (hr.disjoint 2 3 (by decide)) hin h)
      (ne_of_mem_of_not_mem hin htA) (ne_of_mem_of_not_mem hin hyA)
      ((dropA_iff hr v).mp hd) x
    rwa [← erase_eq, insert_erase (show v ∈ R 2 from hin), erase_eq] at he
  · change ratio26 _ (R 2) (R 3) t y x =
      ratio26 _ (Function.update R 3 (R 3 \ {v}) 2)
        (Function.update R 3 (R 3 \ {v}) 3) t y x
    simp only [Function.update_self, Function.update_of_ne (show (2 : Fin 4) ≠ 3 by decide)]
    have he := ratio26_removeB hG M (A := R 2) (B := R 3 \ {v})
      (fun h => disjoint_left.mp (hr.disjoint 3 2 (by decide)) hin h) (by simp)
      (ne_of_mem_of_not_mem hin htB) (ne_of_mem_of_not_mem hin hyB)
      ((dropB_iff hr v).mp hd) x
    rwa [← erase_eq, insert_erase (show v ∈ R 3 from hin), erase_eq] at he

theorem removal_valid (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hin : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    SetFormula.ValidAll G (F.bindSets (remove R i v)) t y := by
  intro card M x
  rw [← removal_preserves hG hr i v hin hd M x]
  exact hv card M x

def Reduced26 (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) : Prop :=
  ∀ i : Fin 2, ∀ v ∈ R i.succ.succ, ¬ (D i).HoldsSets G (isolateRole R i v)

def Core26 : GraphCond 4 :=
  GraphCond.or C.sets
    (GraphCond.viaTwo 0 1 W_1 ![[0], [1], [2], [3], [4], [5]] H_1)

theorem necessary_of_reduced
    (core : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Reduced26 G R → Core26 n G R) :
    Formula.SetNecessary F H := by
  intro n G hG R t y hr hv
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases hd : ∃ (i : Fin 2) (v : Fin n), v ∈ R i.succ.succ ∧
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := hd
      apply GraphCond.Pruned.step R i v hin hd
      have lt : (remove R i v 2).card + (remove R i v 3).card < m := by
        have hc := card_erase_lt_of_mem hin
        rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 from by decide) i with rfl|rfl <;> simp [remove, ← erase_eq] at hc ⊢ <;> omega
      exact ih _ lt (remove R i v) (binding_removed hr i v)
        (removal_valid hG hr i v hin hd hv) rfl
    · apply GraphCond.Pruned.base
      apply core n G hG R t y hr hv
      exact fun i v hin he => hd ⟨i,v,hin,he⟩

end Bindings

section OutcomeCancellation

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

theorem sum26_outcome (M : Model G V) {A B : Finset ι} {t y : ι}
    (hy : y ∉ A ∪ B) (hyt : y ≠ t) (x : ∀ i, V i) :
    sum26 M.joint A B {t,y} (insert y (A ∪ B)) x =
      sum26 M.joint A B {t} (A ∪ B) x := by
  unfold sum26
  rw [sum_off_insert hy]
  refine sum_congr rfl fun z _ => ?_
  have ha : y ∉ A := fun h => hy (mem_union_left _ h)
  have hb : y ∉ B := fun h => hy (mem_union_right _ h)
  simp only [score26, condEq M.joint (U := A) (W := ∅) (by simpa using ha),
    condEq M.joint (U := B) (W := ∅) (by simpa using hb), ← mul_sum]
  congr 2
  simpa only [pair_comm t y] using
    sumCond M (A := {t}) (D := A ∪ B) (c := y) (by simp [hyt,hy]) z

theorem sum26_pos (M : Model G V) (A B X S : Finset ι) (x : ∀ i, V i) :
    0 < sum26 M.joint A B X S x := by
  have hmass (U : Finset ι) (z : ∀ i, V i) : 0 < marg M.joint U z :=
    marg_pos (fun w => (prod_pos fun i _ => M.pos i w (w i)).le) U
      (prod_pos fun i _ => M.pos i z (z i))
  have hp (z : ∀ i, V i) : 0 < score26 M.joint A B X z :=
    mul_pos (div_pos (hmass _ _) (hmass _ _))
      (mul_pos (div_pos (hmass _ _) (hmass _ _))
        (div_pos (hmass _ _) (hmass _ _)))
  exact sum_pos' (fun z _ => (hp z).le) ⟨x,by simp [off],hp x⟩

end OutcomeCancellation

section SeparationTools

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G K : Graph ι}

theorem sep_sub26 (hsub : K.Sub G) {X Y Z : Finset ι} (h : DSep G X Y Z) :
    DSep K X Y Z := by
  apply transferSep h
  have ha {S : Finset ι} : ancestors K S ⊆ ancestors G S := by
    intro i hi
    obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hi
    exact anc_iff_reaches.mpr ⟨j,hj,reaches_sub hsub p⟩
  intro i j _ _ he
  refine ⟨ha he.1,ha he.2.1,?_⟩
  rcases he.2.2 with e | e | ⟨c,hc,e,f⟩
  · exact Or.inl (hsub i e)
  · exact Or.inr (Or.inl (hsub j e))
  · exact Or.inr (Or.inr ⟨c,ha hc,hsub c e,hsub c f⟩)

end SeparationTools

end

section IndependentBlocks

open IdTheory.SetTools

variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- With independent blocks, the artificial product of their marginals
is their actual joint law. Summing the score then gives a marginal. -/
theorem sum26_independent (hG : Acyclic G) (M : Model G V)
    {A B X : Finset (Fin n)} (hs : DSep G A B ∅)
    (hd : Disjoint (A ∪ B) X) (x : ∀ i, V i) :
    sum26 M.joint A B X (A ∪ B) x = marg M.joint X x := by
  have hzero (z : ∀ i, V i) : marg M.joint ∅ z = 1 := by
    rw [marg_empty, ← M.doJoint_empty z, M.sum_doJoint hG]
  have hw (z : ∀ i, V i) :
      score26 M.joint A B X z = marg M.joint ((A ∪ B) ∪ X) z := by
    have h₁ := condChain M A B ∅ z
    have h₂ := markov hG M hs.symm z
    simp only [union_empty] at h₁ h₂
    rw [h₂, union_comm B A] at h₁
    have h₃ := condChain M (A ∪ B) X ∅ z
    simp only [union_empty] at h₃
    unfold score26
    rw [← mul_assoc, ← h₁, ← h₃]
    simp only [cond, union_empty, hzero, div_one, union_comm X (A ∪ B)]
  simp only [sum26, hw]
  exact sumMargSet M.joint hd x

theorem ratio26_independent (hG : Acyclic G) (M : Model G V)
    {A B : Finset (Fin n)} {t y : Fin n}
    (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B) (hyt : y ≠ t)
    (hs : DSep G A B ∅) (x : ∀ i, V i) :
    ratio26 M.joint A B t y x = cond M.joint {y} {t} x := by
  unfold ratio26
  rw [sum26_outcome M hy hyt,
    sum26_independent hG M hs (by simpa only [disjoint_insert_right,
      disjoint_singleton_right] using And.intro ht hy),
    sum26_independent hG M hs (disjoint_singleton_right.mpr ht)]
  simp only [cond, singleton_union, pair_comm y t]

/-- In particular, no back-door bias can survive when the two blocks
are independent and the ratio is valid. -/
theorem independent_forces_backdoor26 {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    (hG : Acyclic G) (hr : Binding R t y)
    (hs : DSep G (R 2) (R 3) ∅)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    DSep (under G {t}) {t} {y} ∅ := by
  obtain ⟨hty,htA,htB,hyA,hyB⟩ := binding_apart hr
  apply noObsBias hG hty.symm
  intro M x
  have he := hv (fun _ => 2) M x
  rwa [eval_ratio26 hr, ratio26_independent hG M
    (by simp [htA,htB]) (by simp [hyA,hyB]) hty.symm hs] at he

end IndependentBlocks

section GraphObstructions

open IdTheory.SetTools

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Graph ι}

theorem ancestors_mono26 {S U : Finset ι} (h : S ⊆ U) :
    ancestors G S ⊆ ancestors G U := by
  intro i hi
  obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hi
  exact anc_iff_reaches.mpr ⟨j,h hj,p⟩

/-- Distinct blocks of root variables are independent, even if their
descendants overlap. -/
theorem sep_roots26 {A B : Finset ι} (hd : Disjoint A B)
    (hr : ∀ i ∈ A ∪ B, G i = ∅) : DSep G A B ∅ := by
  have ha : ancestors G (A ∪ B ∪ ∅) = A ∪ B := by
    apply Subset.antisymm
    · intro i hi
      obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hi
      simp only [union_empty] at hj
      rcases p.cases_tail with e | ⟨k,_,e⟩
      · simpa only [e] using hj
      · rw [hr j hj] at e
        exact (notMem_empty k e).elim
    · simpa only [union_empty] using ancSelf G (A ∪ B)
  have hn (i j : ι) : ¬ moralAdj G (A ∪ B) i j := by
    intro he
    rcases he.2.2 with e | e | ⟨c,hc,e,_⟩
    · rw [hr i he.1] at e; exact notMem_empty _ e
    · rw [hr j he.2.1] at e; exact notMem_empty _ e
    · rw [hr c hc] at e; exact notMem_empty _ e
  have step (S : Finset ι) : addNeighbours G (A ∪ B) ∅ S = S := by
    ext i
    simp [addNeighbours,hn]
  have it (k : ℕ) (S : Finset ι) :
      (addNeighbours G (A ∪ B) ∅)^[k] S = S := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,step]
  constructor
  · simpa only [DSepDir,ha,sdiff_empty,it] using hd
  · simpa only [DSepDir,union_comm B A,ha,sdiff_empty,it] using hd.symm

end GraphObstructions

section CutBackdoors

open IdTheory.SetTools

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- Cutting incoming edges to all summed variables is enough to expose
an obstruction; outgoing edges of the summed variables stay available. -/
theorem cut_backdoor_absent26 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    DSep (under (bar G (R 2 ∪ R 3)) {t}) {t} {y} ∅ := by
  have sub : (bar G (R 2 ∪ R 3)).Sub G := by
    intro i j hj
    by_cases hi : i ∈ R 2 ∪ R 3
    · simp [bar,hi] at hj
    · simpa [bar,hi] using hj
  apply independent_forces_backdoor26 (acyclic_subgraph hG sub) hr
  · exact sep_roots26 (hr.disjoint 2 3 (by decide))
      (fun i hi => by simp [bar,hi])
  · exact fun card => (hv card).anti sub

theorem cut_common_source_absent26 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (q : Fin n) :
    ¬ (Reaches (under (bar G (R 2 ∪ R 3)) {t}) q t ∧
       Reaches (under (bar G (R 2 ∪ R 3)) {t}) q y) := by
  rintro ⟨ht,hy⟩
  let J := under (bar G (R 2 ∪ R 3)) {t}
  exact not_sep_of_common_source J J (fun _ => Subset.rfl) t y ∅
    (notMem_empty _) (notMem_empty _) (by simp) q ht hy
    (cut_backdoor_absent26 hG hr hv)

end CutBackdoors

section RatioResponse

open IdTheory.SetTools

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem valid_score_identity26 (_hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.Valid G V (F.bindSets R) t y) (M : Model G V) (x : ∀ i, V i) :
    sum26 M.joint (R 2) (R 3) {t,y} (R 2 ∪ R 3) x =
      M.effect t y x * sum26 M.joint (R 2) (R 3) {t} (R 2 ∪ R 3) x := by
  have he := hv M x
  obtain ⟨hty,_,_,hyA,hyB⟩ := binding_apart hr
  rw [eval_ratio26 hr] at he
  unfold ratio26 at he
  rw [sum26_outcome M (by simp [hyA,hyB]) hty.symm] at he
  exact (div_eq_iff (sum26_pos M _ _ _ _ x).ne').mp he

end RatioResponse

/- Finite model tests adapted from SetShape13. We test the unnormalized
joint law of the treatment and outcome, and sum out treatment only after
the signed outcome has vanished under every treatment intervention. -/
namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
section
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

theorem reach_rank_strict {n : ℕ} {G : Graph (Fin n)} {rank : Fin n → ℕ}
    (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {s v : Fin n} (p : Reach G s v) (hsv : s ≠ v) : rank s < rank v := by
  cases p with
  | refl => exact (hsv rfl).elim
  | tail p he => exact (reach_rank hRank p).trans_lt (hRank _ _ he)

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

theorem reach_under_of_no_through {n : ℕ} {G : Graph (Fin n)}
    (S : Finset (Fin n)) {s v : Fin n} (p : Reach G s v)
    (hS : ∀ u ∈ S, ¬ (Reach G s u ∧ Reach G u v)) :
    Reach (under G S) s v := by
  rcases reach_under_or_through S p with ph | ⟨u, hu, hs, hv⟩
  · exact ph
  · exact (hS u hu ⟨hs, hv⟩).elim

theorem reach_from_sink {n : ℕ} {G : Graph (Fin n)} {s v : Fin n}
    (hs : ∀ i, s ∉ G i) (p : Reach G s v) : s = v := by
  rcases p.cases_head with h | ⟨i, hi, _⟩
  · exact h
  · exact (hs i hi).elim

theorem reach_mono {n : ℕ} {G H : Graph (Fin n)} (h : G.Sub H)
    {s v : Fin n} (p : Reach G s v) : Reach H s v :=
  Relation.ReflTransGen.mono (fun _ j hj => h j hj) s v p

section Sets

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)

theorem sum_cond_added (P : (∀ i, Fin (card i)) → ℝ)
    (S H : Finset (Fin n)) {v : Fin n} (hv : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) :
    ∑ u, cond P (insert v S) H (Function.update x v u) = cond P S H x := by
  have he (u : Fin (card v)) : marg P H (Function.update x v u) = marg P H x :=
    marg_congr _ _ fun i hi => Function.update_of_ne (by rintro rfl; exact hh hi) _ _
  simp only [cond, insert_union, he, ← sum_div]
  rw [sum_marg_insert P (by simp [hv,hh])]

theorem const_cond (P : (∀ i, Fin (card i)) → ℝ)
    {S H : Finset (Fin n)} {v : Fin n} (hs : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) (u : Fin (card v)) :
    cond P S H (Function.update x v u) = cond P S H x :=
  cond_congr _ _ _ fun i hi => Function.update_of_ne
    (fun e : i = v => (show v ∉ S ∪ H by simp [hs,hh]) (e ▸ hi)) _ _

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

theorem weight_sum (P : (∀ i, Fin (card i)) → ℝ) (hp : ∀ w, 0 < P w)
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

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
-- Testing the formula against any real function of the outcome.
theorem test_marginal (P : (∀ i, Fin (card i)) → ℝ)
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

theorem weighted_valid (hG : Acyclic G) (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ) (x : ∀ i, Fin (card i)) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w y) * M.joint w) (insert t (R 2 ∪ R 3)) z / marg M.joint (R 2 ∪ R 3) z))) =

      (∑ w, g (w y) * M.doJoint {t} x w) * sum26 M.joint (R 2) (R 3) {t} (R 2 ∪ R 3) x := by
  classical
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have yu : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  have yn : y ∉ (insert t (R 2 ∪ R 3)) := by simp [yu, Ne.symm ty]
  have eq (v : Fin (card y)) :
      (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
        (cond M.joint (R 3) ∅ z *
          (marg M.joint (insert y (insert t (R 2 ∪ R 3))) (Function.update z y v) /
            marg M.joint (R 2 ∪ R 3) z))) =
      marg (M.doJoint {t} x) (insert y ∅) (Function.update x y v) * sum26 M.joint (R 2) (R 3) {t} (R 2 ∪ R 3) x := by

    let d := sum26 M.joint (R 2) (R 3) {t} (R 2 ∪ R 3)
    have dy : d (Function.update x y v) = d x := by
      unfold d sum26
      symm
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

        unfold score26
        rw [cm (R 2) _ (by simp [ya]),cm (R 3) _ (by simp [yb]),cm {t} _ (by simp [yu,ty.symm])]
    have e := valid_score_identity26 hG hr (hv card) M (Function.update x y v)
    unfold d at dy
    rw [dy,Model.effect,M.doJoint_congr {t} (x0' := x)
      (by simp [Function.update_of_ne ty])] at e
    rw [insert_empty,← e]
    unfold sum26 score26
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

      simp only [cond, insert_union,singleton_union]
      rw [insert_comm t y,marg_congr M.joint (R 2 ∪ R 3) (z' := z)
        (z := Function.update z y v) (fun i hi => Function.update_of_ne
          (ne_of_mem_of_not_mem hi yu) _ _)]
  have e := congrArg (fun f : Fin (card y) → ℝ => ∑ v, g v * f v) (funext eq)

  simp only [← mul_assoc,← sum_mul] at e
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

theorem weighted_zero (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ) (x : ∀ i, Fin (card i))
    (hz : ∀ u, (∑ w, g (w y) * M.doJoint {t} u w) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w y) * M.joint w) (R 2 ∪ R 3) z / marg M.joint (R 2 ∪ R 3) z))) = 0 := by
  obtain ⟨_,ta,tb,_,_,_⟩ := apart hr
  have ts : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
  have e (v : Fin (card t)) := weighted_valid hG hr hv M g (Function.update x t v)
  simp only [hz,zero_mul] at e
  refine Eq.trans ?_ ((sum_congr (s₁ := univ) rfl (fun v _ => e v)).trans (sum_const_zero))
  have point (f : (∀ i, Fin (card i)) → ℝ) :
      (∑ v, ∑ z ∈ off (R 2 ∪ R 3) (Function.update x t v), f z) =
      ∑ z ∈ off (insert t (R 2 ∪ R 3)) x, f z := by
    rw [← sum_biUnion]
    · congr 1
      ext z
      simp only [mem_biUnion,off,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨v,h⟩ i hi
        obtain ⟨ne,ns⟩ := not_or.mp (mt mem_insert.mpr hi)
        exact (h i ns).trans (Function.update_of_ne ne _ _)
      · intro h
        refine ⟨z t,fun i hi => ?_⟩
        by_cases eq : i = t
        · subst i; simp
        rw [Function.update_of_ne eq,h i (by simp [eq,hi])]
    intro v _ w _ ne
    exact disjoint_left.mpr fun z hv hw => ne (by
      simp only [off,mem_filter,mem_univ,true_and] at hv hw
      have h := (hv t ts).symm.trans (hw t ts)
      simpa only [Function.update_self] using h)
  rw [point,sum_off_insert ts]
  apply sum_congr rfl
  intro z _
  have et (v : Fin (card t)) :
      marg M.joint (R 2 ∪ R 3) (Function.update z t v) = marg M.joint (R 2 ∪ R 3) z :=
    marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ts) _ _
  simp only [const_cond M.joint ta (notMem_empty _),const_cond M.joint tb (notMem_empty _),
    et,← mul_sum,← sum_div]
  rw [sum_marg_insert (fun w => g (w y) * M.joint w) ts z]

theorem test_transfer (hG : Acyclic G) (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ)
    (x : ∀ i, Fin (card i)) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (R 2 ∪ R 3) z = 0)

    (target : ∀ x S, Disjoint S ({t} : Finset (Fin n)) →
      ∑ w, g (w y) * M.doJoint {t} x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (R 2 ∪ R 3) z /
        marg M.joint (R 2 ∪ R 3) z))) =
      0 := by
  let D : Finset (Fin n) := {t}
  classical
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (R 2 ∪ R 3) z
  let goal : ℝ := 0
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) (R 2 ∪ R 3) z = (1-s)^H.card * q z := by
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
        ∀ x, (∑ w, g (w y) * N.doJoint {t} x w) = 0 := by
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
    intro x
    change (∑ w, g (w y) * N.doJoint D x w) = 0
    have ed (w) : N.doJoint D x w = M.doJoint D x w * ∏ i ∈ U, K s w i := by
      simp only [Model.doJoint,N,prod_mul_distrib]
      split
      · rfl
      · rw [zero_mul]
    simp only [ed,expn,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro J hJ
    have dj : Disjoint J D := disjoint_left.mpr fun _ hi =>
      (mem_sdiff.mp (mem_powerset.mp hJ hi)).2
    have h := congrArg ((1-s)^J.card * ·) (target x J dj)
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
    marg (P s) d z * (marg (P s) ∅ z * marg (P s) (a ∪ b) z)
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
        (cond (P s) b ∅ z * (q z / marg (P s) (a ∪ b) z)) := by
    simp only [numer,denom,cond,div_mul_div_comm]
  have h : ∑ z ∈ off (a ∪ b) x, numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) ⟨0,deg_const _ _⟩))
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) (pol _ _)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le

      have eq := weighted_zero hG hr hv N g x he
      rw [e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [show goal = 0 from rfl,mul_zero,← eq,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [frac,signed]
      change _ = cond (P s) a d z * (cond (P s) b ∅ z * (_ / marg (P s) (a ∪ b) z))
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (mul_pos (positive_margin _ _ _) (positive_margin _ _ _))
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [frac,ep] at h
  exact h

end
end
end Nets26

/- Each marked arrow carries an independent sign. Summing over its
two values cancels a product if the marked rows include just one end.
Connectivity leaves only the full product in the observational test. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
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

    (S : Finset (Fin n)) (ok : Fin n → Prop) (oy : ok y)
    (cut : S ⊆ N.H → y ∈ S → ∃ e ∈ N.E, ok e.1 ∧ ¬ (e.1 ∈ S ↔ e.2 ∈ S))
    (D : Finset (Scene n m)) (P : Scene n m → ℝ)
    (hD : ∀ i ∉ A, i ∈ N.H → ok i → ∀ j w, w ∈ D → reverseBit w i j ∈ D)
    (hP : ∀ i ∉ A, i ∈ N.H → ok i → ∀ j w, P (reverseBit w i j) = P w) :
    ∑ w ∈ D, tint (w y) y * P w * ∏ i ∈ S, marked N K i w = 0 := by
  classical
  by_cases sub : S ⊆ N.H
  case neg =>
    obtain ⟨i,hi,ni⟩ := not_subset.mp sub
    exact sum_eq_zero fun w _ => by rw [prod_eq_zero hi (by simp [marked,ni]),mul_zero]
  have nt (i) (h : i ∈ N.H) := h
  by_cases ys : y ∈ S

  · obtain ⟨⟨i,j⟩,e,oi,cut⟩ := cut sub ys
    have ia : i ∉ A := (N.edge _ e).2.2.1
    have it : i ∈ N.H := nt i (N.edge _ e).1
    apply vanish D _ (fun w => reverseBit w i j) (fun w => (reverse_prop w i j).1) (hD i ia it oi j)
    intro w
    have r := reverse_prop w i j
    have yy : (y,y) ≠ (i,j) := fun h => not_loop hG N y (h.symm ▸ e)
    rw [marked_prod _ _ _ sub,marked_prod N K S sub w, hP i ia it oi, r.2.1, r.2.2.2 _ _ yy,
      sign_cut (bit' := tint ∘ reverseBit w i j) (bit := tint ∘ w) S e cut r.2.2.1 r.2.2.2]
    ring
  · have yt := nt y N.start
    apply vanish D _ (fun w => reverseBit w y y) (fun w => (reverse_prop w y y).1) (hD y hy yt oy y)
    intro w
    have r := reverse_prop w y y
    rw [marked_prod _ _ _ sub,marked_prod N K S sub w, hP y hy yt oy, r.2.1, r.2.2.1,ite_eq_right ys]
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

theorem projected_do (hG : Acyclic G) (M : Model G (fun _ => Fin m))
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

theorem projected_adjust (M : Model G (fun _ => Fin m))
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

theorem tagged_sum (S : Finset (Fin n)) (x : Scene n m)
    (f : (Fin n → Fin m) → ℝ) (g : (Fin n → Shade n) → ℝ)
    (hz : marg f S (core ∘ x) = 0) :
    (∑ z ∈ agree S x, f (core ∘ z) * g (fun i => ((paint n m).symm (z i)).2)) = 0 := by
  classical
  let enc := paint n m
  let tag (z : Scene n m) (i : Fin n) := (enc.symm (z i)).2
  let pack (w : Fin n → Fin m) (b : Fin n → Shade n) (i : Fin n) :=
    enc (w i,if i ∈ S then tag x i else b i)
  let unpack (z : Scene n m) (i : Fin n) := if i ∈ S then (fun _ => false) else tag z i
  have cp (w b) : core ∘ pack w b = w := by funext i; simp [core,pack,enc]

  let val (b : Fin n → Shade n) (i : Fin n) := if i ∈ S then tag x i else b i
  have zer : (∑ b ∈ tagSet S, ∑ u ∈ agree S (core ∘ x), f u * g (val b)) = 0 := by
    rw [marg_eq_agree] at hz
    simp only [← sum_mul,hz,zero_mul,sum_const_zero]
  rw [← zer,← sum_product']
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

  · intro z hz
    have eq : val (unpack z) = tag z := by
      funext i
      by_cases h : i ∈ S
      · simp [val,tag,h,mem_agree.mp hz i h]
      · simp [val,unpack,h]
    dsimp only
    rw [eq]

theorem tags_zero (N : Network G A t y) (M : Model G (fun _ => Fin m))
    (K : Fin n → (Fin n → Fin m) → ℝ) (S : Finset (Fin n)) (sub : S ⊆ N.H)
    (z : Scene n m)
    (hz : (∑ w, M.doJoint {t} (core ∘ z) w * ∏ i ∈ S, K i w) = 0) :
    (∑ w, tint (w y) y * (wide M).doJoint {t} z w * ∏ i ∈ S, marked N K i w) = 0 := by
  let U := univ \ ({t} : Finset (Fin n))
  let f (w : Fin n → Fin m) := (∏ i ∈ U, M.cpt i w (w i)) * ∏ i ∈ S, K i w
  have eq : marg f {t} (core ∘ z) = 0 := by
    simpa only [Model.doJoint,marg,f,U,sum_filter,ite_mul,zero_mul] using hz
  let q (b : Fin n → Shade n) (i j : Fin n) : ℝ := if b i j then 1 else -1
  let g (b : Fin n → Shade n) := q b y y *
    ((if y ∈ S then q b y y else 1) * ∏ i ∈ S, signs N.E (q b) i) /
        (Fintype.card (Shade n) : ℝ)^U.card
  have e := tagged_sum {t} z f g eq
  have qt (w : Scene n m) : q (fun i => ((paint n m).symm (w i)).2) = tint ∘ w := by rfl
  rw [← e]
  simp only [Model.doJoint,ite_mul,mul_ite,mul_zero,zero_mul,agree,sum_filter]
  apply sum_congr rfl
  intro w _
  split
  · rw [marked_prod _ _ _ sub]
    simp only [f,g,qt,U,wide,prod_div_distrib,prod_const,Function.comp_apply]
    ring
  rfl

/-- Every set of marked rows containing Y and closed along all arrows
except those leaving T must contain a marked summed variable. -/
def Contact (N : Network G A t y) :=
  ∀ S ⊆ N.H, y ∈ S → (∀ e ∈ N.E, e.1 ≠ t → (e.1 ∈ S ↔ e.2 ∈ S)) →
    ∃ a ∈ S, a ∈ A

theorem network_identity (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (R 2 ∪ R 3) t y)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ (R 2 ∪ R 3) → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0)

    (meet : Contact N)
    (silence : ∀ S ⊆ N.H, ∀ a ∈ S, a ∈ R 2 ∪ R 3 → ∀ u,
      (∑ w, M.doJoint {t} u w * ∏ i ∈ S, K i w) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (R 2 ∪ R 3) z /
        marg M.joint (R 2 ∪ R 3) z))) =

      0 := by
  classical
  obtain ⟨ty,ta,_,ya',yb,ab⟩ := apart hr
  have ya : y ∉ (R 2 ∪ R 3) := by simp [ya',yb]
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
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (R 2 ∪ R 3) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S
      (fun _ => True) trivial (fun sub ys => by
        by_contra hn
        exact ne (N.connected _ sub ys fun e he => by_contra fun n => hn ⟨e,he,trivial,n⟩))
    · intro i hi _ _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)

  have target (u : Scene n m) (S : Finset (Fin n)) (_ : Disjoint S ({t} : Finset (Fin n))) :
      ∑ w, g (w y) * (wide M).doJoint {t} u w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    by_cases h : S ⊆ N.H ∧ ∃ a ∈ S, a ∈ R 2 ∪ R 3
    · obtain ⟨sub,a,ha,aa⟩ := h
      exact tags_zero N M K S sub u (silence S sub a ha aa _)
    apply marked_zero hG ya N K S (· ≠ t) ty.symm _ _ _ (fun _ _ _ _ _ _ _ => mem_univ _)
    · intro i ni it ne j w
      have h : (∀ a ∈ ({t} : Finset (Fin n)), reverseBit w i j a = u a) ↔
          ∀ a ∈ ({t} : Finset (Fin n)), w a = u a :=
        forall₂_congr fun a ha => by
          rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ ({t} : Finset (Fin n)) by simp [ne]))]
      simp only [Model.doJoint,h,inv]
      split <;> rfl
    · intro sub ys
      by_contra hn
      exact h ⟨sub,meet S sub ys fun e he ne => by_contra fun n => hn ⟨e,he,ne,n⟩⟩
  have e := test_transfer hG hr hv (wide M) g z N.H L ll (marked_norm hG N M K norm)
    (fun i w v => marked_bound N bound i _) zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,marked_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) (R 2 ∪ R 3) u / marg (wide M).joint (R 2 ∪ R 3) u =
        marg (fun w => M.joint w * k w) (R 2 ∪ R 3) (core ∘ u) / marg M.joint (R 2 ∪ R 3) (core ∘ u) := by
    have h := wide_marg M (R 2 ∪ R 3) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio] at e
  rw [projected_adjust M z ta ab (fun v => marg (fun w => M.joint w * k w) (R 2 ∪ R 3) v /
    marg M.joint (R 2 ∪ R 3) v),zx] at e
  exact e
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

noncomputable def lhsV (H A B : Finset (Fin n)) (P : Test G) :=
  ∑ z ∈ off (A ∪ B) P.x, cond P.M.joint A ∅ z * (cond P.M.joint B ∅ z *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) (A ∪ B) z / marg P.M.joint (A ∪ B) z))

noncomputable def rhsV (H D : Finset (Fin n)) (P : Test G) :=
  ∑ w, P.M.doJoint D P.x w * ∏ i ∈ H, P.K i w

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

theorem pair_lhs (P Q : Test G) (H : Finset (Fin n)) :
    lhsV H A B (pairTest P Q) = lhsV H A B P * lhsV H A B Q := by
  let f (U : Test G) (z : Vec n U.k) :=
    cond U.M.joint A ∅ z * (cond U.M.joint B ∅ z *
      (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) (A ∪ B) z / marg U.M.joint (A ∪ B) z))
  have e (U : Test G) : lhsV H A B U = marg (f U) (A ∪ B)ᶜ U.x := by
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
      marg (fun z => (pairTest P Q).M.joint z * ∏ i ∈ H, (pairTest P Q).K i z) (A ∪ B) w =
      marg (fun z => P.M.joint z * ∏ i ∈ H, P.K i z) (A ∪ B) (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) (A ∪ B) (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g (A ∪ B) w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib]
    ring
  have eq : f (pairTest P Q) = fun z => f P (fstV z) * f Q (sndV z) := by
    funext z
    simp only [f,cond,mv,mk,← div_mul_div_comm]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

theorem pair_rhs (P Q : Test G) (H D : Finset (Fin n)) :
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

end
end Nets26

/- A product of independent copies lets each row use a different
centering test. At least one row must then annihilate every such test.
Fixing the other arguments of the local tables compares the weights
at two assignments differing only in that row. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}

def Quiet (P : Test G) (t a : Fin n) :=
  Center P a ∧ ∀ S : Finset (Fin n), a ∈ S → ∀ u,
    (∑ w, P.M.doJoint {t} u w * ∏ i ∈ S, P.K i w) = 0

theorem pair_quiet (P Q : Test G) (h : Quiet P t a ∨ Quiet Q t a) :
    Quiet (pairTest P Q) t a := by
  refine ⟨pair_center _ _ _ (h.imp And.left And.left),?_⟩
  intro S ha u
  let U : Test G := {P with x := fstV u}
  let W : Test G := {Q with x := sndV u}
  have he := pair_rhs U W S {t}
  have eq : zipV (fstV u) (sndV u) = u := by funext i; simp [zipV,fstV,sndV]
  change (∑ w, (pairTest P Q).M.doJoint {t} (zipV (fstV u) (sndV u)) w *
    ∏ i ∈ S, (pairTest P Q).K i w) = _ at he
  rw [eq] at he
  rw [he]
  rcases h with h|h
  · exact mul_eq_zero_of_left (h.2 S ha _) _
  · exact mul_eq_zero_of_right _ (h.2 S ha _)

def Muted (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Quiet P t a → lhsV H A B P = 0

theorem muted_exists (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (R 2 ∪ R 3) t y) (meet : Contact N) :
    ∃ a ∈ N.H ∩ (R 2 ∪ R 3), Muted G N.H (R 2) (R 3) t a := by
  by_contra non
  have hn (a) (ha : a ∈ N.H ∩ (R 2 ∪ R 3)) : ¬ Muted G N.H (R 2) (R 3) t a :=
    fun h => non ⟨a,ha,h⟩
  let L := lhsV (G := G) N.H (R 2) (R 3)
  let P : Test G := ⟨2,SetTools.Binary.fair G,fun _ => 0,fun _ _ => 1,by intros; rfl,by intros; simp⟩
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ (R 2 ∪ R 3)) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Quiet Q t a := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨P.k,P.M,P.x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,?_,by simp⟩
      have eq : L Q = 1 := by
        have h (x) : marg P.M.joint (R 2 ∪ R 3) x / marg P.M.joint (R 2 ∪ R 3) x = 1 :=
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
      apply pair_quiet
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)

  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl
  exact nq (network_identity hG hr hv N Q.M Q.x Q.K Q.loc Q.bd
    (fun a ha h => (cq a (mem_inter.mpr ⟨ha,h⟩)).1) meet
    (fun S sub a ha h => (cq a (mem_inter.mpr ⟨sub ha,h⟩)).2 S ha))

abbrev State (n : ℕ) := Fin n → Fin 4
theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

theorem sub_ac {J : Graph (Fin n)} (hG : Acyclic G) (s : J.Sub G) : Acyclic J := by
  obtain ⟨r,h⟩ := hG
  exact ⟨r, fun i j e => h i j (s _ e)⟩

theorem moral_region (G : Graph (Fin n)) {X Y Z : Finset (Fin n)}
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

def scope (G : Graph (Fin n)) (H : Finset (Fin n)) :=
  H.biUnion fun c => insert c (G c)
theorem in_scope {i : Fin n} : i ∈ scope G H ↔ ∃ c ∈ H, i ∈ insert c (G c) :=
  mem_biUnion
theorem self_scope : H ⊆ scope G H :=
  fun i hi => in_scope.mpr ⟨i,hi,mem_insert_self _ _⟩

noncomputable def bias (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (w : Vec n m) :=
  marg M.joint A w * marg M.joint B w / marg M.joint (A ∪ B) w

theorem mass_identity (hG : Acyclic G)
    (P : Test G) :
    lhsV H A B P =
    marg (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B w) ∅ P.x := by
  classical

  have splitM (f : Vec n P.k → ℝ) (S : Finset (Fin n)) :
      ∑ z ∈ off S P.x, marg f S z = marg f ∅ P.x := by
    simpa only [union_empty] using SetTools.sumMargSet f (A := ∅) (B := S) (by simp) P.x
  rw [← splitM (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B w) (A ∪ B),lhsV]
  apply sum_congr rfl
  intro z hz
  let V := A ∪ B
  have eq (w : Vec n P.k) (hw : w ∈ agree V z) : bias P.M A B w = bias P.M A B z := by
    have e (S : Finset (Fin n)) (s : S ⊆ V) : marg P.M.joint S w = marg P.M.joint S z :=
      marg_congr _ _ fun _ hi => mem_agree.mp hw _ (s hi)
    rw [bias,bias,e A subset_union_left,
      e B subset_union_right, e V Subset.rfl]
  have norm : marg P.M.joint ∅ z = 1 := by
    rw [marg_empty,← P.M.doJoint_empty z,P.M.sum_doJoint hG]
  rw [marg_eq_agree (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B w)]
  rw [sum_congr rfl (fun w hw => congrArg ((P.M.joint w * ∏ i ∈ H, P.K i w) * ·) (eq w hw)),
    ← sum_mul,← marg_eq_agree,cond,cond,union_empty,union_empty,norm,div_one,div_one]
  unfold V bias
  ring

theorem sep_out {X Y Z : Finset (Fin n)}
    (sub : ∀ i j, j ∈ J i → i ∈ U ∧ j ∈ U)
    (u : X ⊆ U) (v : Disjoint Y U) : DSep J X Y Z := by
  refine sep_coloring (· ∈ U) (fun _ h => u h) (fun _ h => disjoint_left.mp v h) ?_
  intro c _ i hi _ j hj _
  have step (i) (hi : i ∈ insert c (J c)) : i ∈ U ↔ c ∈ U := by
    rcases mem_insert.mp hi with rfl|e
    · rfl
    exact iff_of_true (sub _ _ e).2 (sub _ _ e).1
  exact (step _ hi).trans (step _ hj).symm

theorem bias_congr (hJ : Acyclic J) (M : Model J (fun _ => Fin m))
    (sub : ∀ i j, j ∈ J i → i ∈ U ∧ j ∈ U)
    (ab : Disjoint A B)
    {x z : Vec n m} (e : ∀ i ∈ U, x i = z i) : bias M A B x = bias M A B z := by
  let L := A
  have part (S : Finset (Fin n)) (w : Vec n m) :
      marg M.joint S w = marg M.joint (S ∩ U) w * marg M.joint (S \ U) w := by
    have ds : DSep J (S ∩ U) (S \ U) ∅ := sep_out sub inter_subset_right
      (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
    have h := SetTools.markov hJ M ds w
    have norm : marg M.joint ∅ w = 1 := by rw [marg_empty,← M.doJoint_empty w,M.sum_doJoint hJ]
    rw [cond,cond,union_empty,union_empty,norm,div_one,show S ∩ U ∪ S \ U = S by ext; simp] at h
    exact (div_eq_iff (positive_margin _ _ _).ne').mp h
  have red (w : Vec n m) : bias M A B w =
      marg M.joint (L ∩ U) w * marg M.joint (B ∩ U) w / marg M.joint ((L ∪ B) ∩ U) w := by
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
    have h := SetTools.markov hJ M ds w
    have norm : marg M.joint ∅ w = 1 := by rw [marg_empty,← M.doJoint_empty w,M.sum_doJoint hJ]
    rw [cond,cond,union_empty,union_empty,norm,div_one,← union_sdiff_distrib] at h
    change marg M.joint L w * marg M.joint B w / marg M.joint (A ∪ B) w = _
    rw [part L,part B,part ((L ∪ B)),(div_eq_iff (positive_margin _ _ _).ne').mp h,
      mul_mul_mul_comm, mul_div_mul_right _ _ (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)).ne']
  have f (S : Finset (Fin n)) : marg M.joint (S ∩ U) x = marg M.joint (S ∩ U) z :=
    marg_congr _ _ fun _ h => e _ (mem_inter.mp h).2
  rw [red,red,f,f,f]

theorem quiet_sink (P : Test G) (ne : a ≠ t) (cen : Center P a)
    (localK : ∀ i, i ≠ a → ∀ w v, P.K i (Function.update w a v) = P.K i w)
    (localM : ∀ i w v, P.M.cpt i (Function.update w a v) = P.M.cpt i w) : Quiet P t a := by
  refine ⟨cen,?_⟩
  intro S ha u
  have ofu : off univ u = univ := by ext; simp [off]
  rw [← ofu]
  conv_lhs => arg 1; arg 1; rw [← insert_erase (mem_univ a)]
  rw [sum_off_insert (notMem_erase _ _)]
  apply sum_eq_zero
  intro z _
  let D := univ \ ({t} : Finset (Fin n))
  have ad : a ∈ D := by simp [D,ne]
  let c := (if z t = u t then ∏ i ∈ D.erase a, P.M.cpt i z (z i) else 0) *
    ∏ i ∈ S.erase a, P.K i z
  rw [← zero_mul c,← cen z,sum_mul]
  apply sum_congr rfl
  intro v _
  have p : (∏ i ∈ D.erase a, P.M.cpt i (Function.update z a v) (Function.update z a v i)) =
      ∏ i ∈ D.erase a, P.M.cpt i z (z i) :=
    prod_congr rfl fun i hi => by rw [localM,Function.update_of_ne (ne_of_mem_erase hi)]
  have q : (∏ i ∈ S.erase a, P.K i (Function.update z a v)) = ∏ i ∈ S.erase a, P.K i z :=
    prod_congr rfl fun i hi => localK i (ne_of_mem_erase hi) _ _
  simp only [Model.doJoint,mem_singleton,forall_eq,Function.update_of_ne ne.symm]
  rw [← mul_prod_erase _ _ ad,← mul_prod_erase _ _ ha,p,q,localM,Function.update_self]
  unfold c
  split <;> ring

/- Pin all variables in the marked families except a, then contrast two
values of a. The two coefficients make the test centered in the row of a. -/

theorem pinned {M : Model J (fun _ => Fin m)} {x u : Vec n m}
    (hG : Acyclic G) (ha : a ∈ H) (e : ∀ i, i ≠ a → u i = x i)
    (sub : J.Sub G) (sink : ∀ i, a ∉ J i) (ne : a ≠ t) :
    ∃ P : Test G, Quiet P t a ∧
      ∀ A B : Finset (Fin n), lhsV H A B P =
        marg (fun w => M.joint w * bias M A B w) (scope G H) x * M.cpt a x (u a) -
        marg (fun w => M.joint w * bias M A B w) (scope G H) u * M.cpt a x (x a) := by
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
  let P : Test G := ⟨m,M.lift sub,x,K,loc,bd⟩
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
        h j (mem_insert_of_mem (sub a hj)) (ne_of_apply_ne r (hr _ _ (sub a hj)).ne)
      simp [show f a z = 1 from ite_eq_left h,he,d,mul_sub,mul_ite,sum_sub_distrib]; ring
    simp [show f a z = 0 from ite_eq_right h]

  refine ⟨P,quiet_sink P ne cen ?_ ?_,?_⟩
  · intro i hi w v
    change K i (Function.update w a v) = K i w
    simp only [K,ite_eq_right hi]
    have he : f i (Function.update w a v) = f i w := by
      unfold f
      congr 1
      exact propext (forall₂_congr fun j hj => forall_congr' fun h => by rw [Function.update_of_ne h])
    rw [he]
  · exact fun i w v => M.local_ _ _ _ fun j hj =>
      Function.update_of_ne (ne_of_mem_of_not_mem hj (sink _)) _ _
  · intro A B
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

    rw [mass_identity hG,marg_empty]
    change (∑ w, (M.joint w * ∏ i ∈ H, K i w) * bias M A B w) = _
    simp only [marg,sum_filter,prodK,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro w _
    simp only [p]
    split_ifs <;> ring

theorem sink_prop (M : Model J (fun _ => Fin m))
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
theorem weak_bias (hG : Acyclic G) (_ta : t ∉ A) (_tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (at' : a ≠ t)
    (weak : Muted G H A B t a) (sub : J.Sub G)
    (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i)
    (M : Model J (fun _ => Fin m)) {x u : Vec n m} (e : ∀ i, i ≠ a → u i = x i) :
    bias M A B x = bias M A B u := by
  classical

  obtain ⟨P,c,l⟩ := pinned (M := M) hG ha e sub sink at'
  let U := scope G H
  have up : J a ⊆ scope G H := fun _ hj => in_scope.mpr ⟨_,ha,mem_insert_of_mem (sub a hj)⟩
  have q := l A B
  rw [weak P c,eq_comm,sub_eq_zero] at q
  have bb (w : Vec n m) :
      marg (fun v => M.joint v * bias M A B v) U w = marg M.joint U w * bias M A B w := by
    rw [marg_eq_agree,marg_eq_agree,sum_mul]
    apply sum_congr rfl; intro z hz
    congr 1

    apply bias_congr (sub_ac hG sub) M _ ab (mem_agree.mp hz)
    intro i j hj
    have hi := inside i j hj
    exact ⟨self_scope hi,in_scope.mpr ⟨_,hi,mem_insert_of_mem (sub _ hj)⟩⟩
  have q' := sink_prop M sink (self_scope ha) up ∅ (notMem_empty _) e
  rw [M.doJoint_empty] at q'
  change marg (fun v => M.joint v * bias M A B v) U x * M.cpt a x (u a) =
    marg (fun v => M.joint v * bias M A B v) U u * M.cpt a x (x a) at q
  rw [bb,bb,mul_right_comm,mul_right_comm (marg M.joint U u),q'] at q
  exact mul_left_cancel₀ (mul_pos (positive_margin M _ _) (M.pos _ _ _)).ne' q

end
end Nets26

/- Binary completeness turns constancy of the weight into separation.
A band is a connected component in the ancestors of V after deleting
arrows out of V. Its scope includes its observed parents. The conclusion
band_pure concerns every band that touches the outcome above V and T. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}

theorem completeSep (hg : Acyclic G) {Y Z : Finset (Fin n)} (ay : a ∉ Y)
    (yz : Disjoint Y Z)
    (hc : ∀ (M : Model G (fun _ => Fin 2)) (w : Vec n 2),
      cond M.joint {a} (Y ∪ Z) w = cond M.joint {a} Z w) :
    DSep G {a} Y Z := by
  apply SetTools.Binary.complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  let w : Vec n 2 := fun _ => 0
  have e (S : Finset (Fin n)) (hs : S ⊆ Y) (h : j ∈ S)
      (he : ∀ x, marg M.joint (insert i (S ∪ Z)) x * marg M.joint Z x =
        marg M.joint (insert i Z) x * marg M.joint (S ∪ Z) x) :
      marg M.joint (insert i (insert j Z)) w * marg M.joint Z w =
        marg M.joint (insert i Z) w * marg M.joint (insert j Z) w := by
    induction S using Finset.strongInduction with
    | H S ih =>
      by_cases eq : S = {j}
      · simpa only [eq,singleton_union] using he w
      obtain ⟨k,hk,ne⟩ : ∃ k ∈ S, k ≠ j := by
        by_contra hn
        exact eq (Subset.antisymm (fun k hk => mem_singleton.mpr
          (by_contra fun ne => hn ⟨k,hk,ne⟩)) (singleton_subset_iff.mpr h))
      apply ih (S.erase k) (erase_ssubset hk) ((erase_subset _ _).trans hs) (mem_erase.mpr ⟨ne.symm,h⟩)
      intro x
      have kz := disjoint_left.mp yz (hs hk)
      have ki := ne_of_mem_of_not_mem (hs hk) ay
      have m (T : Finset (Fin n)) (nt : k ∉ T) (v : Fin 2) :
          marg M.joint T (Function.update x k v) = marg M.joint T x :=
        marg_congr _ _ fun l hl => Function.update_of_ne (ne_of_mem_of_not_mem hl nt) _ _
      have q := sum_congr (s₁ := univ) rfl (fun v _ => he (Function.update x k v))
      simp only [m Z kz,m (insert i Z) (by simp [ki,kz]),← sum_mul,← mul_sum] at q
      have ks : k ∉ S.erase k ∪ Z := by simp [kz]
      have eqs : S ∪ Z = insert k (S.erase k ∪ Z) := by rw [← insert_union,insert_erase hk]
      rw [eqs,insert_comm i k,sum_marg_insert M.joint (by simp [ki,kz]),sum_marg_insert M.joint ks x] at q
      exact q
  apply sub_eq_zero.mpr
  apply e Y Subset.rfl hj
  intro x
  have q := hc M x
  rw [cond,cond,singleton_union,singleton_union,div_eq_div_iff
    (positive_margin _ _ _).ne' (positive_margin _ _ _).ne'] at q
  exact q

theorem flat_sep (hg : Acyclic J) {X Y : Finset (Fin n)} (ax : a ∈ X)
    (xy : Disjoint X Y)
    (eq : ∀ (M : Model J (fun _ => Fin 2)) (x u : Vec n 2), (∀ i, i ≠ a → u i = x i) →
      marg M.joint X x * marg M.joint Y x / marg M.joint (X ∪ Y) x =
      marg M.joint X u * marg M.joint Y u / marg M.joint (X ∪ Y) u) :
    DSep J Y {a} (X \ {a}) := by
  have ay := disjoint_left.mp xy ax
  apply DSep.symm
  apply completeSep hg ay (xy.symm.mono_right sdiff_subset)
  intro M w
  let p := marg M.joint
  have pos (S z) : 0 < p S z := positive_margin M _ _
  have e (v : Fin 2) :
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

theorem flat_block (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (weak : Muted G H A B t a)
    (sub : J.Sub G) (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i)
    (aa : a ∈ A) : DSep J B {a} (A \ {a}) := by

  apply flat_sep (sub_ac hG sub) aa ab
  intro M x u e
  exact weak_bias hG ta tb ab ha (ne_of_mem_of_not_mem aa ta) weak sub inside sink M e

theorem weak_sep (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (weak : Muted G H A B t a)
    (sub : J.Sub G) (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i) :
    (a ∈ A → DSep J B {a} (A \ {a})) ∧
    (a ∈ B → DSep J A {a} (B \ {a})) := by
  refine ⟨flat_block hG ta tb ab ha weak sub inside sink,?_⟩
  have sw : Muted G H B A t a := by
    intro P c
    have eq : lhsV H B A P = lhsV H A B P := by
      unfold lhsV
      rw [union_comm B A]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [eq]
    exact weak P c
  exact flat_block hG tb ta ab.symm ha sw sub inside sink
variable {V : Finset (Fin n)} {h i j : Fin n}

/- These are the nodes that can reach Y without using an arrow out of
V. A tip is a variable in V with an arrow into this set. -/
def canopy (G : Graph (Fin n)) (V : Finset (Fin n)) (y : Fin n) :=
  ancestors (under G V) {y}

def Tip (G : Graph (Fin n)) (V : Finset (Fin n)) (y i : Fin n) :=
  i ∈ V ∧ ∃ c ∈ canopy G V y, i ∈ G c

theorem hidden_top (ny : y ∉ V) (hi : i ∈ canopy G V y) : i ∉ V := by
  intro iv
  have p := (mem_ancestors_singleton_iff _ _ _).mp hi
  exact ny ((reach_from_sink (fun _ e => (mem_sdiff.mp e).2 iv) p) ▸ iv)

theorem cut_anc (G : Graph (Fin n)) (V : Finset (Fin n)) :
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
def Clan (G : Graph (Fin n)) (V : Finset (Fin n)) (h i : Fin n) :=
  ∀ P : Fin n → Prop, P h →
    (∀ c ∈ ancestors G V, ∀ p ∈ G c, p ∉ V → (P p ↔ P c)) → P i

theorem clan_self : Clan G V h h := fun _ h _ => h
theorem clan_edge (hc : j ∈ ancestors G V) (e : i ∈ G j) (ni : i ∉ V) :
    Clan G V h i ↔ Clan G V h j :=
  ⟨fun l P a b => (b _ hc _ e ni).mp (l P a b),fun l P a b => (b _ hc _ e ni).mpr (l P a b)⟩
theorem clan_sub (hh : h ∈ ancestors G V) (l : Clan G V h i) :
    i ∈ ancestors G V :=
  l _ hh (fun _ hc _ hp _ => iff_of_true (ancestors_parent_closed _ _ hc hp) hc)

noncomputable def band (G : Graph (Fin n)) (V : Finset (Fin n)) (h : Fin n) : Finset (Fin n) := by
  classical
  exact (univ : Finset (Fin n)).filter (Clan G V h)

theorem in_band : i ∈ band G V h ↔ Clan G V h i := by
  classical
  simp [band]

theorem band_child (hh : h ∈ ancestors G V) (hi : i ∈ band G V h)
    (ni : i ∉ V) : ∃ c ∈ band G V h, i ∈ G c := by
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp (clan_sub hh (in_band.mp hi))
  rcases p.cases_head with rfl|⟨c,e,q⟩
  · exact (ni hv).elim
  have hc := (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,q⟩
  exact ⟨c,in_band.mpr ((clan_edge hc e ni).mp (in_band.mp hi)),e⟩

theorem build_contact (G : Graph (Fin n)) (V H : Finset (Fin n)) (t y : Fin n)
    (start : y ∈ H) (out : ∀ i ∈ H, i ∉ V → i ≠ y → ∃ c ∈ H, i ∈ G c)
    (conn : ∀ P : Fin n → Prop, P y →
      (∀ c ∈ H, ∀ i ∈ G c, i ∉ V → i ∈ H → (P i ↔ P c)) → ∀ i ∈ H, P i)
    (touch : ∀ P : Fin n → Prop, P y →
      (∀ c ∈ H, ∀ i ∈ G c, i ∉ V → i ∈ H → i ≠ t → (P i ↔ P c)) → ∃ a ∈ H, P a ∧ a ∈ V) :
    ∃ N : Network G V t y, N.H = H ∧ Contact N := by
  let E := (univ : Finset (Fin n × Fin n)).filter fun e =>
    e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ V ∧ e.1 ∈ G e.2
  refine ⟨⟨H,E,start,fun e he => (mem_filter.mp he).2,?_,?_⟩,rfl,?_⟩
  · intro i hi ni ne
    obtain ⟨c,hc,e⟩ := out i hi ni ne
    exact ⟨c,mem_filter.mpr ⟨mem_univ _,hi,hc,ni,e⟩⟩
  · intro S ss sy se
    exact Subset.antisymm ss (fun i hi => conn (· ∈ S) sy
      (fun c hc i e ni hi => se (i,c) (mem_filter.mpr ⟨mem_univ _,hi,hc,ni,e⟩)) i hi)

  intro S _ sy se
  obtain ⟨a,_,sa,va⟩ := touch (· ∈ S) sy (fun c hc i e ni hi ne =>
    se (i,c) (mem_filter.mpr ⟨mem_univ _,hi,hc,ni,e⟩) ne)
  exact ⟨a,sa,va⟩

theorem clan_ind (_hh : h ∈ ancestors G V) (P : Fin n → Prop)
    (cl : ∀ c ∈ band G V h, ∀ p ∈ G c, p ∉ V → (P p ↔ P c))
    (hi : i ∈ band G V h) (hj : j ∈ band G V h) : P i ↔ P j := by
  have eq (c) (_hc : i ∈ band G V h) (b : c ∈ band G V h) : P h ↔ P c := by
    refine in_band.mp b (fun k => Clan G V h k → (P h ↔ P k)) (fun _ => Iff.rfl) ?_ (in_band.mp b)
    intro d hd p e np
    have link : Clan G V h p ↔ Clan G V h d := clan_edge hd e np
    exact ⟨fun f l => (f (link.mpr l)).trans (cl _ (in_band.mpr l) _ e np),
      fun f l => (f (link.mp l)).trans (cl _ (in_band.mpr (link.mp l)) _ e np).symm⟩
  exact (eq _ hi hi).symm.trans (eq _ hi hj)

theorem band_no {X Z : Finset (Fin n)} (hh : h ∈ ancestors G V)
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

theorem under_to_bar (p : Reach (under G (insert t V)) i j) (nj : j ∉ V) :
    Reach (under (bar G V) {t}) i j := by
  induction p with
  | refl => exact .refl
  | @tail a b _ e ih =>
    obtain ⟨g,n⟩ := mem_sdiff.mp e
    have na := not_or.mp (mt mem_insert.mpr n)
    exact (ih na.2).tail (by simp [under,bar,nj,g,na.1])

theorem touch_band (hh : h ∈ ancestors G V) (ht : h ∈ canopy G (insert t V) y)
    (nt : ¬ Reach (under G (insert t V)) h t) :
    ∃ N : Network G V t y, N.H = canopy G (insert t V) y ∪ band G V h ∧ Contact N := by
  let L := canopy G (insert t V) y
  let E := band G V h
  have top (P : Fin n → Prop) (py : P y)
      (cl : ∀ c ∈ L ∪ E, ∀ i ∈ G c, i ∉ V → i ∈ L ∪ E → i ≠ t → (P i ↔ P c)) :
      ∀ i ∈ L, P i := by
    intro i hi
    have aux (i) (p : Reach (under G (insert t V)) i y) : P i := by
      induction p using Relation.ReflTransGen.head_induction_on with
      | refl => exact py
      | head e q ih =>
        have hc := (mem_ancestors_singleton_iff _ _ _).mpr q
        obtain ⟨g,n⟩ := mem_sdiff.mp e
        obtain ⟨ne,nv⟩ := not_or.mp (mt mem_insert.mpr n)
        exact (cl _ (mem_union_left _ hc) _ g nv
          (mem_union_left _ (ancestors_parent_closed _ _ hc e)) ne).mpr ih
    exact aux _ ((mem_ancestors_singleton_iff _ _ _).mp hi)
  apply build_contact
  · exact mem_union_left _ (seed_mem_ancestors _ _ (mem_singleton_self _))
  · intro i hi ni ne
    rcases mem_union.mp hi with hi|hi
    · rcases ((mem_ancestors_singleton_iff _ _ _).mp hi).cases_head with e|⟨c,e,q⟩
      · exact (ne e).elim
      exact ⟨c,mem_union_left _ ((mem_ancestors_singleton_iff _ _ _).mpr q),(mem_sdiff.mp e).1⟩
    obtain ⟨c,hc,e⟩ := band_child hh hi ni
    exact ⟨c,mem_union_right _ hc,e⟩
  · intro P py cl i hi
    have f := top P py (fun c hc i e n b _ => cl c hc i e n b)
    rcases mem_union.mp hi with l|b
    · exact f i l
    exact (clan_ind hh P (fun c hc p e np => cl _ (mem_union_right _ hc) _ e np
      (mem_union_right _ (in_band.mpr ((clan_edge (clan_sub hh (in_band.mp hc)) e np).mpr
        (in_band.mp hc))))) (in_band.mpr clan_self) b).mp (f _ ht)
  · intro P py cl
    have ph := top P py cl h ht
    have hh' := hh
    rw [← cut_anc] at hh'
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hh'
    have b (i) (r : Reach (under G V) h i) (q : Reach (under G V) i v) :
        i ∈ band G V h ∧ Reach (under G (insert t V)) h i ∧ P i := by
      induction r with
      | refl => exact ⟨in_band.mpr clan_self,.refl,ph⟩
      | @tail a d _ e ih =>
        obtain ⟨ba,ra,pa⟩ := ih (q.head e)
        obtain ⟨g,na⟩ := mem_sdiff.mp e
        have ne : a ≠ t := fun he => nt (he ▸ ra)
        have hc := (mem_ancestors_iff_reaches _ _ _).mpr
          ⟨v,hv,reach_mono (sub_under _ _) q⟩
        have bd := in_band.mpr ((clan_edge hc g na).mp (in_band.mp ba))
        exact ⟨bd,ra.tail (mem_sdiff.mpr ⟨g,by simp [na,ne]⟩),
          (cl _ (mem_union_right _ bd) _ g na (mem_union_right _ ba) ne).mp pa⟩
    exact ⟨v,mem_union_right _ (b v p .refl).1,(b v p .refl).2.2,hv⟩

/-- An ancestral component linked to the outcome without passing the
treatment or summed variables can involve only one of the two blocks.
The restriction includes the observed parents of that component. -/
theorem band_pure (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = R 2 ∪ R 3) (hh : h ∈ ancestors G V) (ht : h ∈ canopy G (insert t V) y) :
    Disjoint (scope G (band G V h)) (R 3) ∨
    Disjoint (scope G (band G V h)) (R 2) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ insert t V := by simp [ev,ty.symm,ya,yb]

  have nt : ¬ Reach (under G (insert t V)) h t := by
    intro p
    have e := cut_common_source_absent26 hG hr hv h
    rw [← ev] at e
    exact e ⟨under_to_bar p (by simp [ev,ta,tb]),
      under_to_bar ((mem_ancestors_singleton_iff _ _ _).mp ht) (by simp [ev,ya,yb])⟩
  obtain ⟨N,en,meet⟩ := touch_band hh ht nt
  subst V
  obtain ⟨a,h1,weak⟩ := muted_exists hG hr hv N meet
  obtain ⟨ah,av⟩ := mem_inter.mp h1
  rw [en] at ah
  have ha := (mem_union.mp ah).resolve_left (fun h => hidden_top ny h (mem_insert_of_mem av))
  let E := band G (R 2 ∪ R 3) h
  let J : Graph (Fin n) := fun i => if i ∈ E then G i \ {a} else ∅
  have keep (i) (hi : i ∈ E) (p) (e : p ∈ G i) (n : p ≠ a) : p ∈ J i := by simp [J,hi,e,n]
  have s : J.Sub G := by intro i; unfold J; split; exact sdiff_subset; exact empty_subset _
  have d := weak_sep hG ta tb ab (by rw [en]; exact ah) weak s
    (by intro i j e; rw [en]; apply mem_union_right; by_contra ni; simp [J,show i ∉ E from ni] at e)
    (by intro i; unfold J; split <;> simp)

  rcases mem_union.mp av with aa|bb
  · left
    have dj := ab.symm
    refine band_no hh ha av (by simp) (dj.mono_right sdiff_subset) (disjoint_right.mp dj aa)
      ?_ keep (d.1 aa)
    ext i
    have : i = a → i ∈ R 2 := by rintro rfl; exact aa
    simp only [mem_union,mem_singleton,mem_sdiff]; tauto
  right
  have dj := ab
  refine band_no hh ha av (by simp) (dj.mono_right sdiff_subset) (disjoint_right.mp dj bb)
    ?_ keep (d.2 bb)
  ext i
  have : i = a → i ∈ R 3 := by rintro rfl; exact bb
  simp only [mem_union,mem_singleton,mem_sdiff]; tauto

end
end Nets26

/- Keep the treatment level fixed during the marked test. This retains
the denominator of the ratio and allows functions of the arguments of
outcome tables to replace functions of the outcome. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
theorem build_net (G : Graph (Fin n)) (V H : Finset (Fin n)) (t y : Fin n)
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

theorem top_net (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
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

theorem band_net (t : Fin n) (hh : h ∈ ancestors G V) (ht : h ∈ canopy G V y) :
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

/-- Keep the treatment slice in the signed identity. The polynomial
numerator subtracts the target moment times the treatment mass. -/
theorem slice_transfer (hG : Acyclic G) (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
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
        marg M.joint (R 2 ∪ R 3) z))) =

      (if Disjoint H D then ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, L i w (w i) else 0) *
        sum26 M.joint (R 2) (R 3) {t} (R 2 ∪ R 3) x := by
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

    marg (P s) (a ∪ d) z * (marg (P s) (b ∪ ∅) z *
      (q z + (-goal) * marg (P s) (insert t (a ∪ b)) z))
  let denom (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) d z * (marg (P s) ∅ z * marg (P s) (a ∪ b) z)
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
        (cond (P s) b ∅ z * (q z / marg (P s) (a ∪ b) z)) -
        goal * score26 (P s) a b {t} z := by
    simp only [numer,denom,score26,cond,div_mul_div_comm,singleton_union]
    ring
  have h : ∑ z ∈ off (a ∪ b) x, numer z 1 / denom z 1 = 0 := by
    apply interpolate_sum _ numer denom (fun _ => 0)
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _)
        (pol_add ⟨0,deg_const _ _⟩ (pol_mul ⟨0,deg_const _ _⟩ (pol _ _)))))
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) (pol _ _)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le

      have eq := weighted_valid hG hr hv N g x
      rw [hd,he,e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [mul_zero,← sub_eq_zero.mpr eq]
      unfold sum26
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro z _
      rw [frac,signed]
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (mul_pos (positive_margin _ _ _) (positive_margin _ _ _))
  have ep : P 1 = M.joint := by funext w; simp [P,K]

  simp only [frac,ep,sum_sub_distrib,← mul_sum] at h
  exact sub_eq_zero.mp h

theorem slice_identity (hG : Acyclic G) (hr : Binding R t y)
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
        marg M.joint (R 2 ∪ R 3) z))) =

      (if t ∈ N.H then 0 else ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w) *
        sum26 M.joint (R 2) (R 3) {t} (R 2 ∪ R 3) x := by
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
    apply marked_zero hG ya N K S
      (fun _ => True) trivial (fun sub ys => by
        by_contra hn
        exact ne (N.connected _ sub ys fun e he => by_contra fun n => hn ⟨e,he,trivial,n⟩))
    · intro i hi _ _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)
  let D : Finset (Fin n) := {t}
  have hd (W : Model G (fun _ => Colors n m)) :
      (∑ w, g (w y) * W.doJoint {t} z w) = ∑ w, g (w y) * W.doJoint D z w := rfl
  have target (S : Finset (Fin n)) (_ : Disjoint S D) (ne : S ≠ N.H) :
      ∑ w, g (w y) * (wide M).doJoint D z w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S (fun _ => True) trivial
      (fun sub ys => by
        by_contra hn
        exact ne (N.connected _ sub ys fun e he => by_contra fun n => hn ⟨e,he,trivial,n⟩))
      _ _ (fun _ _ _ _ _ _ _ => mem_univ _)
    intro i ni it _ j w
    have h : (∀ a ∈ D, reverseBit w i j a = z a) ↔ ∀ a ∈ D, w a = z a :=
      forall₂_congr fun a ha => by
        rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ D from fun h => ni (mem_insert.mpr (Or.inl (mem_singleton.mp h)))))]
    simp only [Model.doJoint,h,inv]
    split <;> rfl
  have e := slice_transfer hG hr hv (wide M) g z N.H L ll (marked_norm hG N M K norm)
    (fun i w v => marked_bound N bound i _) D hd zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,marked_all]

  let S := R 2 ∪ R 3
  let V := insert t S
  let r (U : Finset (Fin n)) := (tagSet U).card / (Fintype.card (Shade n) : ℝ)^n
  let c := r V / r S
  have pos (U : Finset (Fin n)) : 0 < r U := by
    have h := wide_marg M U z (fun _ => 1)
    simp only [mul_one] at h
    exact pos_of_mul_pos_left (h ▸ positive_margin (wide M) U z :
      0 < r U * marg M.joint U (core ∘ z)) (positive_margin _ _ _).le
  have cp : 0 < c := div_pos (pos V) (pos S)
  let mass (P : (Fin n → Fin m) → ℝ) (u : Fin n → Fin m) :=
    marg P V u / marg M.joint S u
  have proj (f : (Fin n → Fin m) → ℝ) :
      (∑ u ∈ off S z, cond (wide M).joint (R 2) ∅ u *
        (cond (wide M).joint (R 3) ∅ u *
        (marg (fun w => (wide M).joint w * f (core ∘ w)) V u / marg (wide M).joint S u))) =
      c * ∑ u ∈ off S x, cond M.joint (R 2) ∅ u *
        (cond M.joint (R 3) ∅ u * mass (fun w => M.joint w * f w) u) := by
    have ratio (u : Scene n m) :
        marg (fun w => (wide M).joint w * f (core ∘ w)) V u / marg (wide M).joint S u =
        c * mass (fun w => M.joint w * f w) (core ∘ u) := by
      have h := wide_marg M S u (fun _ => 1)
      simp only [mul_one] at h
      rw [wide_marg,h]
      exact div_mul_div_comm _ _ _ _ |>.symm
    simp only [ratio,mul_left_comm (cond _ _ _ _) c,← mul_sum]
    rw [projected_adjust M z ta ab (mass (fun w => M.joint w * f w)),zx]
  have den : sum26 (wide M).joint (R 2) (R 3) {t} S z =
      c * sum26 M.joint (R 2) (R 3) {t} S x := by
    simpa only [sum26,score26,cond,singleton_union,mass,S,V,mul_one] using proj (fun _ => 1)
  simp only [e',projected_do hG,zx] at e
  rw [proj k,den,mul_left_comm] at e
  simpa only [D,disjoint_singleton_right,ite_not] using mul_left_cancel₀ cp.ne' e

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

/-- Functions on any single variable feeding the outcome can be used
as tests in place of functions of the outcome itself. -/
theorem slice_one (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hi : i ∈ scope G (canopy G (insert t (R 2 ∪ R 3)) y))
    (M : Model G (fun _ => Fin m)) (f : Fin m → ℝ) (fb : ∀ v, |f v| ≤ 1)
    (x : Vec n m) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => f (w i) * M.joint w) (insert t (R 2 ∪ R 3)) z /
        marg M.joint (R 2 ∪ R 3) z))) =
      (∑ w, f (w i) * M.doJoint {t} x w) * sum26 M.joint (R 2) (R 3) {t} (R 2 ∪ R 3) x := by
  let V := insert t (R 2 ∪ R 3)
  have ev : V = insert t (R 2 ∪ R 3) := rfl
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨N,en⟩ := top_net G V t y ∅ (by simp) (by simp)
  rw [union_empty] at en
  have avoid (i) (hi : i ∈ N.H) := hidden_top ny (show i ∈ canopy G V y from en ▸ hi)

  obtain ⟨c,hc,ic⟩ := in_scope.mp hi
  let K (a : Fin n) (w : Vec n m) := if a = c then f (w i) else 1
  have loc (a w z) (h : ∀ j ∈ insert a (G a), w j = z j) : K a w = K a z := by
    by_cases e : a = c
    · subst a
      simp [K,h i ic]
    simp [K,e]
  have bd (a w) : |K a w| ≤ 1 := by unfold K; split <;> simp [fb]
  have e := slice_identity hG hr hv N M x K loc bd
    (fun a ha h => (avoid _ ha h).elim)
  have et : t ∉ N.H := fun h => avoid _ h (mem_insert_self _ _)
  have val (w : Vec n m) : (∏ i ∈ N.H, K i w) = f (w i) := by
    simp only [K,prod_ite_eq',ite_eq_left (show c ∈ N.H by rw [en]; exact hc)]
  simp only [val,ite_eq_right et,mul_comm _ (f _)] at e
  exact e

theorem inst_zero (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hi : i ∈ scope G (canopy G (insert t (R 2 ∪ R 3)) y))
    (M : Model G (fun _ => Fin m)) (f : Fin m → ℝ) (fb : ∀ v, |f v| ≤ 1)
    (g : Fin m → ℝ)
    (x : Vec n m) (hz : ∀ u, (∑ w, g (w t) * f (w i) * M.doJoint {t} u w) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w t) * f (w i) * M.joint w) (R 2 ∪ R 3) z /
        marg M.joint (R 2 ∪ R 3) z))) = 0 := by
  obtain ⟨_,ta,tb,_,_,_⟩ := apart hr
  have ts : t ∉ R 2 ∪ R 3 := by simp [ta,tb]

  have e (v : Fin m) :
      (∑ z ∈ off (R 2 ∪ R 3) (Function.update x t v), cond M.joint (R 2) ∅ z *
        (cond M.joint (R 3) ∅ z *
        (marg (fun w => g (w t) * f (w i) * M.joint w) (insert t (R 2 ∪ R 3)) z /
          marg M.joint (R 2 ∪ R 3) z))) = 0 := by
    let u := Function.update x t v
    have q := congrArg (g (u t) * ·) (slice_one hG hr hv hi M f fb u)
    have d : g (u t) * (∑ w, f (w i) * M.doJoint {t} u w) = 0 := by
      rw [mul_sum,← hz u]
      apply sum_congr rfl
      intro w _
      by_cases ht : w t = u t
      · rw [ht,mul_assoc]
      simp [Model.doJoint,ht]
    rw [← mul_assoc,d,zero_mul,mul_sum] at q
    rw [← q]
    apply sum_congr rfl
    intro z hz
    have zt : z t = u t := by
      simp only [off,mem_filter,mem_univ,true_and] at hz
      exact hz _ ts
    have me : marg (fun w => g (w t) * f (w i) * M.joint w) (insert t (R 2 ∪ R 3)) z =
        g (u t) * marg (fun w => f (w i) * M.joint w) (insert t (R 2 ∪ R 3)) z := by
      rw [marg_eq_agree,marg_eq_agree,mul_sum]
      apply sum_congr rfl
      intro w hw
      rw [mem_agree.mp hw t (mem_insert_self _ _),zt,mul_assoc]
    rw [me]
    ring
  refine Eq.trans ?_ ((sum_congr (s₁ := univ) rfl (fun v _ => e v)).trans (sum_const_zero))
  have point (f : (Vec n m) → ℝ) :
      (∑ v, ∑ z ∈ off (R 2 ∪ R 3) (Function.update x t v), f z) =
      ∑ z ∈ off (insert t (R 2 ∪ R 3)) x, f z := by
    rw [← sum_biUnion]
    · congr 1
      ext z
      simp only [mem_biUnion,off,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨v,h⟩ i hi
        obtain ⟨ne,ns⟩ := not_or.mp (mt mem_insert.mpr hi)
        exact (h i ns).trans (Function.update_of_ne ne _ _)
      · intro h
        refine ⟨z t,fun i hi => ?_⟩
        by_cases eq : i = t
        · subst i; simp
        rw [Function.update_of_ne eq,h i (by simp [eq,hi])]
    intro v _ w _ ne
    exact disjoint_left.mpr fun z hv hw => ne (by
      simp only [off,mem_filter,mem_univ,true_and] at hv hw
      have h := (hv t ts).symm.trans (hw t ts)
      simpa only [Function.update_self] using h)
  rw [point,sum_off_insert ts]
  apply sum_congr rfl
  intro z _
  have et (v : Fin m) :
      marg M.joint (R 2 ∪ R 3) (Function.update z t v) = marg M.joint (R 2 ∪ R 3) z :=
    marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ts) _ _
  simp only [const_cond M.joint ta (notMem_empty _),const_cond M.joint tb (notMem_empty _),
    et,← mul_sum,← sum_div]
  rw [sum_marg_insert (fun w => g (w t) * f (w i) * M.joint w) ts z]

theorem inst_transfer (hG : Acyclic G) (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun _ => Fin m)) (p g : Fin m → ℝ)
    (hi : i ∈ scope G (canopy G (insert t (R 2 ∪ R 3)) y))
    (pb : ∀ v, |p v| ≤ 1)
    (x : Vec n m) (H : Finset (Fin n))
    (L : (i : Fin n) → (Vec n m) → Fin m → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w t) * p (w i) * M.joint w * ∏ i ∈ S, L i w (w i)) (R 2 ∪ R 3) z = 0)

    (target : ∀ x S, Disjoint S ({t} : Finset (Fin n)) →
      ∑ w, g (w t) * p (w i) * M.doJoint {t} x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w t) * p (w i) * M.joint w * ∏ i ∈ H, L i w (w i)) (R 2 ∪ R 3) z /
        marg M.joint (R 2 ∪ R 3) z))) =
      0 := by
  let D : Finset (Fin n) := {t}
  classical
  let f (w : Vec n m) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : Vec n m) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : Vec n m) := M.joint w * ∏ i, K s w i
  let q (z : Vec n m) :=
    marg (fun w => g (w t) * p (w i) * M.joint w * ∏ i ∈ H, f w i) (R 2 ∪ R 3) z
  let goal : ℝ := 0
  have expn (s : ℝ) (w : Vec n m) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : Vec n m) :
      marg (fun w => g (w t) * p (w i) * P s w) (R 2 ∪ R 3) z = (1-s)^H.card * q z := by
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
        ∀ x, (∑ w, g (w t) * p (w i) * N.doJoint {t} x w) = 0 := by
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
    refine ⟨N,?_,?_⟩
    · funext w
      simp only [N, P, Model.joint,prod_mul_distrib]
      rfl
    intro x
    change (∑ w, g (w t) * p (w i) * N.doJoint D x w) = 0
    have ed (w) : N.doJoint D x w = M.doJoint D x w * ∏ i ∈ U, K s w i := by
      simp only [Model.doJoint,N,prod_mul_distrib]
      split
      · rfl
      · rw [zero_mul]
    simp only [ed,expn,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro J hJ
    have dj : Disjoint J D := disjoint_left.mpr fun _ hi =>
      (mem_sdiff.mp (mem_powerset.mp hJ hi)).2
    have h := congrArg ((1-s)^J.card * ·) (target x J dj)
    simp only [mul_sum,mul_zero] at h
    rw [← h]
    apply sum_congr rfl
    intro w _
    change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
    ring
  let a := R 2
  let b := R 3
  let d : Finset (Fin n) := ∅
  let numer (z : Vec n m) (s : ℝ) :=
    marg (P s) (a ∪ d) z * (marg (P s) (b ∪ ∅) z * q z)
  let denom (z : Vec n m) (s : ℝ) :=
    marg (P s) d z * (marg (P s) ∅ z * marg (P s) (a ∪ b) z)
  have pol (S : Finset (Fin n)) (z : Vec n m) :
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
        (cond (P s) b ∅ z * (q z / marg (P s) (a ∪ b) z)) := by
    simp only [numer,denom,cond,div_mul_div_comm]
  have h : ∑ z ∈ off (a ∪ b) x, numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) ⟨0,deg_const _ _⟩))
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) (pol _ _)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le

      have eq := inst_zero hG hr hv hi N p pb g x he
      rw [e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [show goal = 0 from rfl,mul_zero,← eq,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [frac,signed]
      change _ = cond (P s) a d z * (cond (P s) b ∅ z * (_ / marg (P s) (a ∪ b) z))
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (mul_pos (positive_margin _ _ _) (positive_margin _ _ _))
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [frac,ep] at h
  exact h

end
end Nets26

/- Mark treatment tables as well. Centering the outcome test under
every treatment intervention makes the treatment normalizer cancel. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
theorem probe_zero (N : Network G A t y) (M : Model G (fun _ => Fin m))
    (K : Fin n → (Fin n → Fin m) → ℝ) (S : Finset (Fin n)) (sub : S ⊆ N.H)
    (z : Scene n m) (p : Fin m → ℝ) (a : Fin n)
    (hz : (∑ w, p (w a) * M.doJoint {t} (core ∘ z) w * ∏ i ∈ S, K i w) = 0) :
    (∑ w, tint (w y) y * p (core (w a)) * (wide M).doJoint {t} z w * ∏ i ∈ S, marked N K i w) = 0 := by
  let U := univ \ ({t} : Finset (Fin n))
  let f (w : Fin n → Fin m) := p (w a) * (∏ i ∈ U, M.cpt i w (w i)) * ∏ i ∈ S, K i w
  have eq : marg f {t} (core ∘ z) = 0 := by
    simpa only [Model.doJoint,marg,f,U,sum_filter,ite_mul,zero_mul,mul_ite,mul_zero] using hz
  let q (b : Fin n → Shade n) (i j : Fin n) : ℝ := if b i j then 1 else -1
  let g (b : Fin n → Shade n) := q b y y *
    ((if y ∈ S then q b y y else 1) * ∏ i ∈ S, signs N.E (q b) i) /
        (Fintype.card (Shade n) : ℝ)^U.card
  have e := tagged_sum {t} z f g eq
  have qt (w : Scene n m) : q (fun i => ((paint n m).symm (w i)).2) = tint ∘ w := by rfl
  rw [← e]
  simp only [Model.doJoint,ite_mul,mul_ite,mul_zero,zero_mul,agree,sum_filter]
  apply sum_congr rfl
  intro w _
  split
  · rw [marked_prod _ _ _ sub]
    simp only [f,g,qt,U,wide,prod_div_distrib,prod_const,Function.comp_apply]
    ring
  rfl

/-- A treatment test can be paired with a response variable whose
mean under intervention is zero at each treatment level. -/
theorem probe_identity (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (R 2 ∪ R 3) t t)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ (R 2 ∪ R 3) → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0)

    (p : Fin m → ℝ) (pb : ∀ v, |p v| ≤ 1)
    (ha : a ∈ scope G (canopy G (insert t (R 2 ∪ R 3)) y))
    (cen : ∀ u, (∑ w, p (w a) * M.doJoint {t} u w) = 0)
    (silence : ∀ S ⊆ N.H, ∀ j ∈ S, j ∈ R 2 ∪ R 3 → ∀ u,
      (∑ w, p (w a) * M.doJoint {t} u w * ∏ i ∈ S, K i w) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => M.joint w * (p (w a) * ∏ i ∈ N.H, K i w)) (R 2 ∪ R 3) z /
        marg M.joint (R 2 ∪ R 3) z))) =

      0 := by
  classical

  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  have ya : t ∉ (R 2 ∪ R 3) := by simp [ta,tb]
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := marked N K i (Function.update w i v)
  let g (v : Colors n m) := tint v t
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
      marg (fun w => g (w t) * p (core (w a)) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (R 2 ∪ R 3) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]

    simp only [mul_assoc (g _) (p _) ((wide M).joint _)]
    refine marked_zero hG ya N K S
      (fun _ => True) trivial (fun sub ys => by
        by_contra hn
        exact ne (N.connected _ sub ys fun e he => by_contra fun n => hn ⟨e,he,trivial,n⟩))
      _ (fun w => p (core (w a)) * (wide M).joint w) ?_ ?_
    · intro i hi _ _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ _ j w

    rw [show core (reverseBit w i j a) = core (w a) from congrFun (reverse_prop w i j).2.1 a]
    exact congrArg (_ * ·) (prod_congr rfl (fun b _ => inv i j w b))
  have target (u : Scene n m) (S : Finset (Fin n)) (ds : Disjoint S ({t} : Finset (Fin n))) :
      ∑ w, g (w t) * p (core (w a)) * (wide M).doJoint {t} u w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]

    by_cases sub : S ⊆ N.H
    case neg =>
      obtain ⟨i,hi,ni⟩ := not_subset.mp sub
      exact sum_eq_zero fun w _ => by rw [prod_eq_zero hi (by simp [marked,ni]),mul_zero]
    by_cases h : ∃ j ∈ S, j ∈ R 2 ∪ R 3
    · obtain ⟨j,hj,aj⟩ := h
      exact probe_zero N M K S sub u p a (silence S sub j hj aj _)
    rcases eq_empty_or_nonempty S with rfl|neS
    · exact probe_zero N M K _ sub u p a (by simpa using cen (core ∘ u))
    obtain ⟨r,hr⟩ := hG
    obtain ⟨i,hi,mx⟩ := exists_max_image S r neS
    have ne : i ≠ t := fun e => disjoint_left.mp ds hi (mem_singleton.mpr e)
    obtain ⟨j,e⟩ := N.exit i (sub hi) (fun h' => h ⟨_,hi,h'⟩) ne
    have cut : ¬ (i ∈ S ↔ j ∈ S) := fun f =>
      (hr _ _ (N.edge _ e).2.2.2).not_ge (mx _ (f.mp hi))
    apply vanish univ _ (fun w => reverseBit w i j) (fun w => (reverse_prop w i j).1)
      (fun _ _ => mem_univ _)
    intro w
    have eq : (wide M).doJoint {t} u (reverseBit w i j) = (wide M).doJoint {t} u w := by
      have h : (∀ a ∈ ({t} : Finset (Fin n)), reverseBit w i j a = u a) ↔
          ∀ a ∈ ({t} : Finset (Fin n)), w a = u a :=
        forall₂_congr fun a ha => by
          rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ ({t} : Finset (Fin n)) by simp [ne]))]
      simp only [Model.doJoint,h,inv]
      split <;> rfl

    have r' := reverse_prop w i j
    have tt : (t,t) ≠ (i,j) := fun h => ne (congrArg Prod.fst h.symm)
    unfold g
    rw [eq,show core (reverseBit w i j a) = core (w a) from congrFun r'.2.1 a,
      marked_prod _ _ _ sub,marked_prod N K S sub w,r'.2.1,r'.2.2.2 _ _ tt,
      sign_cut (bit' := tint ∘ reverseBit w i j) (bit := tint ∘ w) S e cut r'.2.2.1 r'.2.2.2]
    ring
  have e := inst_transfer hG hr hv (wide M) (p ∘ core) g ha (fun v => pb _) z N.H L ll
    (marked_norm hG N M K norm) (fun i w v => marked_bound N bound i _) zero target
  let k (w : Fin n → Fin m) := p (w a) * ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w t) * (p ∘ core) (w a) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,k]
    rw [← marked_all N K w]
    simp only [Function.comp_apply]
    ring
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) (R 2 ∪ R 3) u / marg (wide M).joint (R 2 ∪ R 3) u =
        marg (fun w => M.joint w * k w) (R 2 ∪ R 3) (core ∘ u) / marg M.joint (R 2 ∪ R 3) (core ∘ u) := by
    have h := wide_marg M (R 2 ∪ R 3) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio] at e
  rw [projected_adjust M z ta ab (fun v => marg (fun w => M.joint w * k w) (R 2 ∪ R 3) v /
    marg M.joint (R 2 ∪ R 3) v),zx] at e
  exact e

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

def moment (H A B : Finset (Fin n)) (P : Test G) (p : Vec n P.k → ℝ) :=
  ∑ z ∈ off (A ∪ B) P.x, cond P.M.joint A ∅ z * (cond P.M.joint B ∅ z *
    (marg (fun w => P.M.joint w * (p w * ∏ i ∈ H, P.K i w)) (A ∪ B) z / marg P.M.joint (A ∪ B) z))

theorem moment_pair (P Q : Test G) (H : Finset (Fin n)) (p : Vec n P.k → ℝ) :
    moment H A B (pairTest P Q) (p ∘ fstV) = moment H A B P p * lhsV H A B Q := by
  let f (U : Test G) (q : Vec n U.k → ℝ) (z : Vec n U.k) :=
    cond U.M.joint A ∅ z * (cond U.M.joint B ∅ z *
      (marg (fun w => U.M.joint w * (q w * ∏ i ∈ H, U.K i w)) (A ∪ B) z / marg U.M.joint (A ∪ B) z))
  have e (U : Test G) (q : Vec n U.k → ℝ) :
      moment H A B U q = marg (f U q) (A ∪ B)ᶜ U.x := by
    unfold moment marg off
    simp [f,marg]
  have eQ : lhsV H A B Q = marg (f Q (fun _ => 1)) (A ∪ B)ᶜ Q.x := by
    simp only [← e,moment,one_mul]; rfl
  have val (w : Fin n → Zip P.k Q.k) :
      (pairTest P Q).M.joint w = P.M.joint (fstV w) * Q.M.joint (sndV w) := by
    simp only [Model.joint,prod_mul_distrib,fstV,sndV]
  have mv (S) (w : Fin n → Zip P.k Q.k) :
      marg (pairTest P Q).M.joint S w =
      marg P.M.joint S (fstV w) * marg Q.M.joint S (sndV w) := by
    rw [← zipSum]
    exact congrArg (fun g => marg g S w) (funext val)
  have mk (w : Fin n → Zip P.k Q.k) :

      marg (fun z => (pairTest P Q).M.joint z * ((p ∘ fstV) z * ∏ i ∈ H, (pairTest P Q).K i z)) (A ∪ B) w =
      marg (fun z => P.M.joint z * (p z * ∏ i ∈ H, P.K i z)) (A ∪ B) (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) (A ∪ B) (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g (A ∪ B) w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib,Function.comp_apply]
    ring

  have eq : f (pairTest P Q) (p ∘ fstV) = fun z => f P p (fstV z) * f Q (fun _ => 1) (sndV z) := by
    funext z
    simp only [f,cond,mv,mk,one_mul,← div_mul_div_comm]
    ring
  rw [e,e,eQ,eq,zipSum]
  simp [fz,sz]

theorem moment_do (P Q : Test G) (H D : Finset (Fin n)) (p : Vec n P.k → ℝ)
    (x : Vec n (pairTest P Q).k) :
    (∑ w, p (fstV w) * (pairTest P Q).M.doJoint D x w * ∏ i ∈ H, (pairTest P Q).K i w) =
    (∑ w, p w * P.M.doJoint D (fstV x) w * ∏ i ∈ H, P.K i w) *
      ∑ w, Q.M.doJoint D (sndV x) w * ∏ i ∈ H, Q.K i w := by
  let g (U : Test G) (q : Vec n U.k → ℝ) (z : Vec n U.k) :=
    q z * (∏ i ∈ univ \ D, U.M.cpt i z (z i)) * ∏ i ∈ H, U.K i z
  have eq : g (pairTest P Q) (p ∘ fstV) =
      fun z => g P p (fstV z) * g Q (fun _ => 1) (sndV z) := by
    funext z
    simp only [g,pairTest,prod_mul_distrib,fstV,sndV,Function.comp_apply]
    ring
  have e := zipSum x D (g P p) (g Q (fun _ => 1))
  rw [← eq] at e
  simpa only [Model.doJoint,marg,g,sum_filter,ite_mul,mul_ite,mul_zero,zero_mul,
    one_mul,Function.comp_apply] using e

def Live (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t : Fin n) :=
  ∀ a ∈ H ∩ (A ∪ B), ¬ Muted G H A B t a

theorem live_test (hr : Binding R t y) (hn : Live G H (R 2) (R 3) t) :
    ∃ Q : Test G, lhsV H (R 2) (R 3) Q ≠ 0 ∧ ∀ a ∈ H ∩ (R 2 ∪ R 3), Quiet Q t a := by
  let L := lhsV (G := G) H (R 2) (R 3)
  let P : Test G := ⟨2,SetTools.Binary.fair G,fun _ => 0,fun _ _ => 1,by intros; rfl,by intros; simp⟩
  have work (S : Finset (Fin n)) (hs : S ⊆ H ∩ (R 2 ∪ R 3)) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Quiet Q t a := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨P.k,P.M,P.x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,?_,by simp⟩
      have eq : L Q = 1 := by
        have h (x) : marg P.M.joint (R 2 ∪ R 3) x / marg P.M.joint (R 2 ∪ R 3) x = 1 :=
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
      apply pair_quiet
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)

  exact work _ Subset.rfl

theorem live_probe (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (R 2 ∪ R 3) t t)
    (hn : Live G N.H (R 2) (R 3) t)
    (ha : a ∈ scope G (canopy G (insert t (R 2 ∪ R 3)) y))
    (P : Test G) (p : Fin P.k → ℝ) (pb : ∀ v, |p v| ≤ 1)
    (cen : ∀ u, (∑ w, p (w a) * P.M.doJoint {t} u w) = 0) :
    moment N.H (R 2) (R 3) P (fun w => p (w a)) = 0 := by
  obtain ⟨Q,nq,cq⟩ := live_test hr hn
  apply mul_right_cancel₀ nq
  rw [zero_mul]
  rw [← moment_pair]
  let U := pairTest P Q
  let f (v : Zip P.k Q.k) := p ((zipVal P.k Q.k).symm v).1
  refine probe_identity hG hr hv N U.M U.x U.K U.loc U.bd
    (fun i hi h => pair_center P Q i (Or.inr (cq i (mem_inter.mpr ⟨hi,h⟩)).1))
    f (fun v => pb _) ha ?_ ?_
  · intro u
    have e := moment_do P Q ∅ {t} (fun w => p (w a)) u
    simp only [prod_empty,mul_one,cen,zero_mul] at e
    exact e
  intro S sub i hi ia u
  have e := moment_do P Q S {t} (fun w => p (w a)) u
  rw [(cq i (mem_inter.mpr ⟨sub hi,ia⟩)).2 _ hi,mul_zero] at e
  exact e

end
end Nets26

/- Specialize the moment tests to binary events. The adjusted law
preserves the ordinary marginal on either block and on variables whose
conditional probabilities use just that block. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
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

theorem marg_no_source (hG : Acyclic G) (M : Model G (fun _ => Fin m))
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

theorem action_sink (hJ : Acyclic J) (M : Model J (fun _ => Fin 2))
    (sink : ∀ i, t ∉ J i) (nt : t ∉ A) (x : Vec n 2) :
    marg (M.doJoint {t} x) A x = marg M.joint A x := by
  apply marg_no_source hJ
  intro h
  obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  exact nt ((reach_from_sink sink p).symm ▸ hj)

theorem clash (hJ : Acyclic J) (h : ∀ (M : Model J (fun _ => Fin 2)) (x : Vec n 2),
    marg M.joint ({i} ∪ {j}) x = marg M.joint {i} x * marg M.joint {j} x)
    (ne : i ≠ j) (p : Reach J a i) (q : Reach J a j) : False := by
  have ds : DSep J {i} {j} ∅ := by
    apply completeSep hJ (by simp [ne]) (by simp)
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

theorem tip_scope (hi : Tip G V y i) : i ∈ scope G (canopy G V y) := by
  obtain ⟨_,c,hc,e⟩ := hi
  exact in_scope.mpr ⟨_,hc,mem_insert_of_mem e⟩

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
end
noncomputable def restricted (P : Vec n 2 → ℝ) (X : Finset (Fin n)) (x w : Vec n 2) :=
  if ∀ i ∈ X, w i = x i then P w else 0

noncomputable def probAt (P : Vec n 2 → ℝ) (X : Finset (Fin n)) (x : Vec n 2)
    (S : Finset (Fin n)) (w : Vec n 2) :=
  marg (restricted P X x) S w / marg P S w

theorem event_product (M : Model J (fun _ => Fin 2)) (x z : Vec n 2)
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

theorem event_less (hJ : Acyclic J) (M : Model J (fun _ => Fin 2))
    {X S D : Finset (Fin n)} (h : X ⊆ S ∨ (Disjoint X (D ∪ S) ∧ DSep J X D S))
    (x z : Vec n 2) :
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
  rw [eq _ Subset.rfl,eq _ subset_union_right,SetTools.markov hJ M ds]

/-- An event whose probability is computed after reweighting the two blocks. -/
def adjusted (M : Model J (fun _ => Fin 2)) (A B X : Finset (Fin n)) (x : Vec n 2) :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A ∅ z * (cond M.joint B ∅ z *
    probAt M.joint X x (A ∪ B) z)

theorem adjusted_pair (ac : Acyclic J) (M : Model J (fun _ => Fin 2))
    (ab : Disjoint A B) (x : Vec n 2) (X Y : Finset (Fin n))
    (one : X ⊆ A ∪ B ∨ Y ⊆ A ∪ B)
    (ex : ∀ z, probAt M.joint X x (A ∪ B) z = probAt M.joint X x A z)
    (ey : ∀ z, probAt M.joint Y x (A ∪ B) z = probAt M.joint Y x B z) :
    adjusted M A B (X ∪ Y) x = marg M.joint X x * marg M.joint Y x := by
  have norm (z) : marg M.joint ∅ z = 1 := by rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint ac]

  have pair (z) : cond M.joint A ∅ z * (cond M.joint B ∅ z *
      probAt M.joint (X ∪ Y) x (A ∪ B) z) =
      marg (restricted M.joint X x) A z * marg (restricted M.joint Y x) B z := by
    rw [event_product _ _ _ _ _ _ one,ex,ey,probAt,probAt,cond,cond,union_empty,union_empty,norm,div_one,div_one]
    rw [mul_left_comm (marg M.joint B z),mul_div_cancel₀ _ (positive_margin _ _ _).ne',
      ← mul_assoc,mul_div_cancel₀ _ (positive_margin _ _ _).ne']
  have total (U S : Finset (Fin n)) :
      ∑ z ∈ off S x, marg (restricted M.joint U x) S z = marg M.joint U x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint U x) (show Disjoint S ∅ by simp) x
  unfold adjusted
  rw [split_sum ab,← total X A,← total Y B,mul_sum]
  simp only [pair]
  apply sum_congr rfl
  intro z hz
  rw [sum_mul]
  have e (w : Vec n 2) (hw : w ∈ off A z) :
      marg (restricted M.joint Y x) B w = marg (restricted M.joint Y x) B z := by
    simp only [off,mem_filter] at hw
    exact marg_congr _ _ (fun i hi => hw.2 i (disjoint_right.mp ab hi))
  rw [sum_congr rfl (fun w hw => congrArg (marg (restricted M.joint X x) A w * ·) (e w hw))]
  have zs : ∑ w ∈ off A z, marg (restricted M.joint X x) A w = marg M.joint X x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint X x) (show Disjoint A ∅ by simp) z
  rw [← sum_mul,← sum_mul,zs,total]

theorem adjusted_one (ac : Acyclic J) (M : Model J (fun _ => Fin 2))
    (ab : Disjoint A B) (x : Vec n 2) (X : Finset (Fin n))
    (ex : ∀ z, probAt M.joint X x (A ∪ B) z = probAt M.joint X x A z) :
    adjusted M A B X x = marg M.joint X x := by
  have e := adjusted_pair ac M ab x X ∅ (.inr (empty_subset _)) ex
    (fun z => event_less ac M (.inl (empty_subset _)) _ _)
  rw [union_empty,marg_empty,← M.doJoint_empty x,M.sum_doJoint ac,mul_one,M.doJoint_empty] at e
  exact e

theorem adjusted_swap (M : Model J (fun _ => Fin 2)) (x : Vec n 2) :
    adjusted M A B H x = adjusted M B A H x := by
  unfold adjusted; rw [union_comm B]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem sum_slices (hr : Binding R t y) (M : Model J (fun _ => Fin m))
    (x : Vec n m) (P : Vec n m → ℝ) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg P (R 2 ∪ R 3) z /
        marg M.joint (R 2 ∪ R 3) z))) =
      ∑ v, ∑ z ∈ off (R 2 ∪ R 3) (Function.update x t v), cond M.joint (R 2) ∅ z *
        (cond M.joint (R 3) ∅ z *
        (marg P (insert t (R 2 ∪ R 3)) z /
          marg M.joint (R 2 ∪ R 3) z)) := by
  obtain ⟨_,ta,tb,_,_,_⟩ := apart hr
  have ts : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
  have point (f : (Vec n m) → ℝ) :
      (∑ v, ∑ z ∈ off (R 2 ∪ R 3) (Function.update x t v), f z) =
      ∑ z ∈ off (insert t (R 2 ∪ R 3)) x, f z := by
    rw [← sum_biUnion]
    · congr 1
      ext z
      simp only [mem_biUnion,off,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨v,h⟩ i hi
        obtain ⟨ne,ns⟩ := not_or.mp (mt mem_insert.mpr hi)
        exact (h i ns).trans (Function.update_of_ne ne _ _)
      · intro h
        refine ⟨z t,fun i hi => ?_⟩
        by_cases eq : i = t
        · subst i; simp
        rw [Function.update_of_ne eq,h i (by simp [eq,hi])]
    intro v _ w _ ne
    exact disjoint_left.mpr fun z hv hw => ne (by
      simp only [off,mem_filter,mem_univ,true_and] at hv hw
      have h := (hv t ts).symm.trans (hw t ts)
      simpa only [Function.update_self] using h)
  rw [point,sum_off_insert ts]
  apply sum_congr rfl
  intro z _
  have et (v : Fin m) :
      marg M.joint (R 2 ∪ R 3) (Function.update z t v) = marg M.joint (R 2 ∪ R 3) z :=
    marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ts) _ _
  simp only [const_cond M.joint ta (notMem_empty _),const_cond M.joint tb (notMem_empty _),
    et,← mul_sum,← sum_div]
  rw [sum_marg_insert P ts z]

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

theorem pre_margin (ac : Acyclic J) (M : Model J (fun _ => Fin 2))
    (nt : t ∉ ancestors J A) (x u : Vec n 2) :
    marg (M.doJoint {t} u) A x = marg M.joint A x := by
  let z := Function.update x t (u t)
  have e (P : Vec n 2 → ℝ) : marg P A z = marg P A x :=
    marg_congr _ _ fun i hi => Function.update_of_ne
      (ne_of_mem_of_not_mem (seed_mem_ancestors J A hi) nt) _ _
  rw [M.doJoint_congr {t} (x0' := z) (by simp [z]),← e,marg_no_source ac M nt,e]

theorem sink_margin (ac : Acyclic J) (M : Model J (fun _ => Fin 2))
    (sink : ∀ i, t ∉ J i) (nt : t ∉ A) (x u : Vec n 2) :
    marg (M.doJoint {t} u) A x = marg M.joint A x := by
  let z := Function.update x t (u t)
  have e (P : Vec n 2 → ℝ) : marg P A z = marg P A x :=
    marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi nt) _ _
  rw [M.doJoint_congr {t} (x0' := z) (by simp [z]),← e,action_sink ac M sink nt,e]

theorem adj_top (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (sj : J.Sub G) (sink : ∀ i, t ∉ J i)
    (M : Model J (fun _ => Fin 2)) (x : Vec n 2)
    (X : Finset (Fin n)) (cov : X ⊆ scope G (canopy G (insert t (R 2 ∪ R 3)) y))
    (nt : t ∉ X) : adjusted M (R 2) (R 3) X x = marg M.joint X x := by
  classical
  let V := insert t (R 2 ∪ R 3)
  have ev : V = insert t (R 2 ∪ R 3) := rfl
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨N,en⟩ := top_net G V t y ∅ (by simp) (by simp)
  rw [union_empty] at en
  have avoid (i) (hi : i ∈ N.H) := hidden_top ny (show i ∈ canopy G V y from en ▸ hi)
  let K (i : Fin n) (w : Vec n 2) : ℝ :=
    if ∀ j ∈ X, j ∈ insert i (G i) → w j = x j then 1 else 0
  have loc (i w z) (h : ∀ j ∈ insert i (G i), w j = z j) : K i w = K i z := by
    unfold K; congr 1
    exact propext (forall₂_congr fun j _ => forall_congr' fun e => by rw [h _ e])
  let P : Test G := ⟨2,M.lift sj,x,K,loc,by intro i w; unfold K; split <;> simp⟩
  have pe (f : Vec n 2 → ℝ) (w : Vec n 2) :
      f w * (∏ i ∈ N.H, K i w) = restricted f (X) x w := by
    unfold restricted
    split
    next h => rw [prod_eq_one (fun i _ => show K i w = 1 from ite_eq_left fun j hj _ => h j hj),mul_one]
    next h =>
      obtain ⟨i,hi,ne⟩ : ∃ i ∈ X, w i ≠ x i := by
        by_contra hn; exact h fun i hi => by_contra fun ne => hn ⟨i,hi,ne⟩
      obtain ⟨c,hc,e⟩ := in_scope.mp (cov hi)
      rw [prod_eq_zero (show c ∈ N.H by rw [en]; exact hc)
        (show K c w = 0 from ite_eq_right fun g => ne (g i hi e)),mul_zero]
  have et : t ∉ N.H := fun h => avoid _ h (by simp [ev])

  have ac := sub_ac hG sj
  have mass : (∑ v, sum26 M.joint (R 2) (R 3) {t} (R 2 ∪ R 3) (Function.update x t v)) = 1 := by
    have h := sum_slices hr M x M.joint
    have e (z) : marg M.joint (R 2 ∪ R 3) z / marg M.joint (R 2 ∪ R 3) z = 1 :=
      div_self (positive_margin _ _ _).ne'
    simp only [e,mul_one,weight_sum _ (joint_pos _) ta ab] at h
    simpa only [sum26,score26,cond,singleton_union] using h.symm
  unfold adjusted probAt
  rw [sum_slices hr M x,← mul_one (marg M.joint X x),← mass,mul_sum]
  apply sum_congr rfl
  intro v _
  let u := Function.update x t v
  have k := slice_identity hG hr hv N (M.lift sj) u K loc P.bd
    (fun i hi h => (avoid _ hi h).elim)
  rw [ite_eq_right et] at k
  have ep (f : Vec n 2 → ℝ) :
      (fun w => f w * ∏ i ∈ N.H, K i w) = restricted f X x := funext (pe f)
  change (∑ z ∈ off (R 2 ∪ R 3) u, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z * (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w)
        (insert t (R 2 ∪ R 3)) z / marg M.joint (R 2 ∪ R 3) z))) =
        (∑ w, M.doJoint {t} u w * ∏ i ∈ N.H, K i w) *
        sum26 M.joint (R 2) (R 3) {t} (R 2 ∪ R 3) u at k
  rw [ep,ep] at k
  have em : (∑ w, restricted (M.doJoint {t} u) X x w) = marg M.joint X x := by
    rw [← sink_margin ac M sink nt x u,marg,sum_filter]
    apply sum_congr rfl; intro w _; unfold restricted; split_ifs <;> rfl
  rw [em] at k
  exact k

theorem adj_live (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (sj : J.Sub G) (np : ¬ Reach J t i)
    (N : Network G (R 2 ∪ R 3) t t)
    (hn : Live G N.H (R 2) (R 3) t)
    (hi : i ∈ scope G (canopy G (insert t (R 2 ∪ R 3)) y))
    (hj : j ∈ scope G N.H)
    (M : Model J (fun _ => Fin 2)) (x : Vec n 2) :
    adjusted M (R 2) (R 3) ({i} ∪ {j}) x =
      marg M.joint {i} x * adjusted M (R 2) (R 3) {j} x := by
  classical
  obtain ⟨c,hc,jc⟩ := in_scope.mp hj
  let K (a : Fin n) (w : Vec n 2) : ℝ := if a = c then (if w j = x j then 1 else 0) else 1
  have loc (a w z) (h : ∀ k ∈ insert a (G a), w k = z k) : K a w = K a z := by
    by_cases e : a = c
    · subst a; simp [K,h j jc]
    simp [K,e]
  let P : Test G := ⟨2,M.lift sj,x,K,loc,by intro i w; unfold K; split_ifs <;> simp⟩
  let d := marg M.joint {i} x
  let p (v : Fin 2) : ℝ := (if v = x i then 1 else 0) - d
  have ac := sub_ac hG sj
  have norm : (∑ w, M.joint w) = 1 := by rw [← M.doJoint_empty x,M.sum_doJoint ac]
  have pb (v) : |p v| ≤ 1 := by
    have pos : 0 < d := positive_margin _ _ _
    have le : d ≤ 1 := by
      rw [← norm]
      unfold d
      rw [marg_eq_agree]
      apply sum_le_sum_of_subset_of_nonneg
      · exact subset_univ _
      exact (fun i _ _ => (joint_pos _ _).le)
    unfold p; rw [abs_le]; split <;> constructor <;> linarith
  have cen (u : Vec n 2) : (∑ w, p (w i) * M.doJoint {t} u w) = 0 := by
    simp only [p,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,← mul_sum,M.sum_doJoint ac,mul_one]
    have e := pre_margin ac M (show t ∉ ancestors J {i} by rwa [mem_ancestors_singleton_iff]) x u
    apply sub_eq_zero.mpr
    simpa only [marg,sum_filter,mem_singleton,forall_eq,d] using e
  have l := live_probe hG hr hv N hn hi P p pb cen
  have pr (w : Vec n 2) :
      M.joint w * (p (w i) * ∏ a ∈ N.H, K a w) =
      restricted M.joint ({i} ∪ {j}) x w - d * restricted M.joint {j} x w := by
    simp only [p,K,prod_ite_eq',ite_eq_left hc,restricted,forall_mem_union,mem_singleton,forall_eq]
    split_ifs <;> first | tauto | ring
  change (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
    (cond M.joint (R 3) ∅ z * (marg (fun w => M.joint w * (p (w i) * ∏ a ∈ N.H, K a w))
      (R 2 ∪ R 3) z / marg M.joint (R 2 ∪ R 3) z))) = 0 at l
  apply sub_eq_zero.mp
  rw [← l]
  unfold adjusted probAt
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  have r : marg (fun w => M.joint w * (p (w i) * ∏ a ∈ N.H, K a w)) (R 2 ∪ R 3) z =
      marg (restricted M.joint ({i} ∪ {j}) x) (R 2 ∪ R 3) z -
        d * marg (restricted M.joint {j} x) (R 2 ∪ R 3) z := by
    simp only [marg_eq_agree,pr,sum_sub_distrib,mul_sum]
  rw [r]
  change _ - d * _ = _
  rw [sub_div,mul_sub,mul_sub,mul_div_assoc,mul_left_comm _ d,mul_left_comm _ d]

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

/-- Variables whose conditional distributions given both blocks can
be computed by conditioning only on the first block. -/
def Inner (G : Graph (Fin n)) (V B : Finset (Fin n)) (i : Fin n) :=
  i ∉ V ∧ ∃ h ∈ ancestors G V, i ∈ band G V h ∧ Disjoint (scope G (band G V h)) B

def Side (G : Graph (Fin n)) (V A B : Finset (Fin n)) (i : Fin n) :=
  i ∈ A ∨ Inner G V B i

theorem side_sep (ev : V = A ∪ B) (hx : ∀ i ∈ H, Inner G V B i) :
    DSep G H B A := by
  have sub : H ⊆ ancestors G V := by
    intro i hi
    obtain ⟨_,_,h,b,_⟩ := hx _ hi
    exact clan_sub h (in_band.mp b)
  apply sep_coloring (Inner G V B) hx (fun i hi h => h.1 (ev ▸ mem_union_right _ hi))
  intro c hc i hi ni j hj nj
  have ca : c ∈ ancestors G V := by
    apply back_prop G (H ∪ B ∪ A) (· ∈ ancestors G V) _ (fun _ ha _ e =>
      ancestors_parent_closed G _ ha e) c hc
    intro k hk
    rcases mem_union.mp hk with u|a
    · rcases mem_union.mp u with h|b
      · exact sub h
      exact seed_mem_ancestors _ _ (ev ▸ mem_union_right _ b)
    exact seed_mem_ancestors _ _ (ev ▸ mem_union_left _ a)
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A) :
      Inner G V B k ↔ ∃ h ∈ ancestors G V, c ∈ band G V h ∧ Disjoint (scope G (band G V h)) B := by
    have eq (h) (nv : k ∉ V) : k ∈ band G V h ↔ c ∈ band G V h := by
      rcases mem_insert.mp hk with rfl|e
      · rfl
      rw [in_band,in_band]; exact clan_edge ca e nv
    constructor
    · rintro ⟨nv,h,ah,b,d⟩
      exact ⟨h,ah,(eq h nv).mp b,d⟩
    rintro ⟨h,ah,b,d⟩
    have nv : k ∉ V := by
      rw [ev]
      exact fun v => disjoint_left.mp d (in_scope.mpr ⟨_,b,hk⟩) ((mem_union.mp v).resolve_left nk)
    exact ⟨nv,h,ah,(eq h nv).mpr b,d⟩
  exact (aux i hi ni).trans (aux j hj nj).symm

theorem side_event (ac : Acyclic J) (sj : J.Sub G) (M : Model J (fun _ => Fin 2))
    (ev : V = A ∪ B) (hx : ∀ i ∈ H, Side G V A B i) (x z : Vec n 2) :
    probAt M.joint H x V z = probAt M.joint H x A z := by
  let D := H ∩ A
  let X := H \ A
  have da : D ⊆ A := inter_subset_right
  have dv : D ⊆ V := da.trans (ev ▸ subset_union_left)
  have inn (i) (hi : i ∈ X) := (hx i (mem_sdiff.mp hi).1).resolve_left (mem_sdiff.mp hi).2
  have ds := sep_sub26 sj (side_sep ev inn)
  have d : Disjoint X V := disjoint_left.mpr (fun i hi => (inn i hi).1)
  have f (Y) (hy : Y ⊆ A ∨ (Disjoint Y V ∧ DSep J Y B A)) :
      probAt M.joint Y x V z = probAt M.joint Y x A z := by
    have e : V = B ∪ A := ev.trans (union_comm _ _)
    rw [e] at hy ⊢
    exact event_less ac M hy _ _
  have e : H = D ∪ X := by ext i; simp only [D,X,mem_union,mem_inter,mem_sdiff]; tauto
  rw [e,event_product _ _ _ _ _ _ (.inl dv),event_product _ _ _ _ _ A (.inl da),
    f D (.inl da),f X (.inr ⟨d,ds⟩)]

theorem side_marg (ac : Acyclic J) (sj : J.Sub G) (M : Model J (fun _ => Fin 2))
    (ab : Disjoint A B) (ev : V = A ∪ B) (hx : ∀ i ∈ H, Side G V A B i) (x : Vec n 2) :
    adjusted M A B H x = marg M.joint H x :=
  adjusted_one ac M ab x H (fun z => ev ▸ side_event ac sj M ev hx x z)

theorem no_trek (ac : Acyclic J) (p : Reach J a i) (q : Reach J a j)
    (h : ∀ (M : Model J (fun _ => Fin 2)) (x : Vec n 2),
      marg M.joint ({i} ∪ {j}) x = marg M.joint {i} x * marg M.joint {j} x) : False := by
  by_cases e : i = j
  · subst j
    let M := SetTools.Binary.fair J
    let x : Vec n 2 := fun _ => 0
    have norm : marg M.joint ∅ x = 1 := by rw [marg_empty,← M.doJoint_empty x,M.sum_doJoint ac]
    apply SetTools.Binary.noSelf (notMem_empty i) M
    apply sub_eq_zero.mpr
    change marg M.joint (insert i (insert i ∅)) x * marg M.joint ∅ x =
      marg M.joint (insert i ∅) x * marg M.joint (insert i ∅) x
    rw [norm,mul_one,insert_idem]
    simpa only [union_self,insert_empty] using h M x
  exact clash ac h e p q

theorem sink_under (G : Graph (Fin n)) (t : Fin n) (i) : t ∉ under G {t} i := by
  simp [under]

def Oriented (R : Fin 4 → Finset (Fin n)) (A B : Finset (Fin n)) :=
  (A = R 2 ∧ B = R 3) ∨ (A = R 3 ∧ B = R 2)

theorem orient (hr : Binding R t y) (or : Oriented R A B) :
    R 2 ∪ R 3 = A ∪ B ∧ Disjoint A B ∧ t ∉ A ∧ t ∉ B := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  rcases or with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨rfl,ab,ta,tb⟩
  exact ⟨union_comm _ _,ab.symm,tb,ta⟩

theorem swap_adjust (or : Oriented R A B) (M : Model J (fun _ => Fin 2)) (x : Vec n 2) :
    adjusted M (R 2) (R 3) H x = adjusted M A B H x := by
  rcases or with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact adjusted_swap _ _

theorem live_disjoint_sub (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (R 2 ∪ R 3) t t)
    (hn : Live G N.H (R 2) (R 3) t)
    (hi : i ∈ scope G (canopy G (insert t (R 2 ∪ R 3)) y))
    (hj : j ∈ scope G N.H) (o : Oriented R A B)
    (si : Side G (R 2 ∪ R 3) A B i) (sj : Side G (R 2 ∪ R 3) A B j)
    (sub : J.Sub G) (np : ¬ Reach J t i) (p : Reach J a i) (q : Reach J a j) : False := by
  obtain ⟨ev,ab,_⟩ := orient hr o
  have ac := sub_ac hG sub
  apply no_trek ac p q
  intro M x
  have e := adj_live hG hr hv sub np N hn hi hj M x
  have l : ∀ k ∈ ({i} ∪ {j} : Finset (Fin n)), Side G (R 2 ∪ R 3) A B k := by
    simp only [forall_mem_union,mem_singleton,forall_eq]; exact ⟨si,sj⟩
  have r : ∀ k ∈ ({j} : Finset (Fin n)), Side G (R 2 ∪ R 3) A B k := by simpa
  rw [swap_adjust o,swap_adjust o,side_marg ac sub M ab ev l,side_marg ac sub M ab ev r] at e
  exact e

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

theorem band_of_mem (ha : a ∈ band G V h) : band G V a = band G V h := by
  ext i; rw [in_band,in_band]
  have ah : Clan G V a h :=
    (in_band.mp ha (fun j => Clan G V j h) clan_self fun c hc p e np =>
      ⟨fun f P pc cl => f P ((cl c hc p e np).mpr pc) cl,
       fun f P pp cl => f P ((cl c hc p e np).mp pp) cl⟩)
  exact ⟨fun f P ph cl => f P (in_band.mp ha _ ph cl) cl,
    fun f P pa cl => f P (ah _ pa cl) cl⟩

theorem band_hit (hh : h ∈ ancestors G V) : ∃ a ∈ V, a ∈ band G V h := by
  rw [← cut_anc] at hh
  obtain ⟨a,ha,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp hh
  have f (j) (p : Reach (under G V) h j) (q : Reach (under G V) j a) : Clan G V h j := by
    induction p with
    | refl => exact clan_self
    | tail p e ih =>
      obtain ⟨g,n⟩ := mem_sdiff.mp e
      exact (clan_edge ((mem_ancestors_iff_reaches G V _).mpr
        ⟨_,ha,reach_mono (sub_under _ _) q⟩) g n).mp (ih (q.head e))
  exact ⟨a,ha,in_band.mpr (f a r .refl)⟩

theorem inner_sep (ev : V = A ∪ B) (u : Inner G V B i) (v : Inner G V A j) :
    DSep G {i} {j} V := by
  obtain ⟨ni,h,hh,ih,dh⟩ := u
  obtain ⟨nj,k,hk,jk,dk⟩ := v
  have n : j ∉ band G V h := by
    intro jh
    obtain ⟨a,ha,b⟩ := band_hit hh
    rw [← band_of_mem jk,band_of_mem jh] at dk
    exact (mem_union.mp (ev ▸ ha)).elim (disjoint_left.mp dk (self_scope b))
      (disjoint_left.mp dh (self_scope b))
  apply sep_coloring (· ∈ band G V h) (by simpa) (by simpa)
  intro c hc p hp np q hq nq
  have ca : c ∈ ancestors G V := by
    apply back_prop _ _ (· ∈ ancestors G V) _ (fun _ ha _ e =>
      ancestors_parent_closed _ _ ha e) c hc
    simp only [forall_mem_union,mem_singleton,forall_eq]
    exact ⟨⟨clan_sub hh (in_band.mp ih),clan_sub hk (in_band.mp jk)⟩,
      fun _ h => seed_mem_ancestors _ _ h⟩
  have aux (l) (hl : l ∈ insert c (G c)) (nl : l ∉ V) :
      l ∈ band G V h ↔ c ∈ band G V h := by
    rcases mem_insert.mp hl with rfl|e
    · rfl
    rw [in_band,in_band]; exact clan_edge ca e nl
  exact (aux _ hp np).trans (aux _ hq nq).symm

theorem event_sep (ac : Acyclic J) (M : Model J (fun _ => Fin 2))
    (x z : Vec n 2) (ds : DSep J A B V) (av : Disjoint A V) (bv : Disjoint B V) :
    probAt M.joint (A ∪ B) x V z = probAt M.joint A x V z * probAt M.joint B x V z := by
  let u (i : Fin n) := if i ∈ V then z i else x i
  have eq (X) (d : Disjoint X V) : probAt M.joint X x V z = cond M.joint X V u := by
    have eu (i) (hi : i ∈ V) : u i = z i := ite_eq_left hi
    rw [probAt,cond,marg_congr M.joint V eu]
    congr 1
    simp only [marg,sum_filter,restricted,forall_mem_union]
    apply sum_congr rfl; intro w _
    have a : (∀ i ∈ X, w i = u i) ↔ ∀ i ∈ X, w i = x i :=
      forall₂_congr fun i hi => by simp [u,disjoint_left.mp d hi]
    have b : (∀ i ∈ V, w i = u i) ↔ ∀ i ∈ V, w i = z i :=
      forall₂_congr fun i hi => by rw [eu _ hi]
    simp only [a,b]; split_ifs <;> tauto
  rw [eq _ (disjoint_union_left.mpr ⟨av,bv⟩),eq _ av,eq _ bv,← SetTools.markov ac M ds]
  unfold cond
  rw [union_assoc,div_mul_div_cancel₀ (positive_margin _ _ _).ne']

theorem adjusted_both (ac : Acyclic J) (M : Model J (fun _ => Fin 2))
    (ab : Disjoint A B) (x : Vec n 2) (X Y : Finset (Fin n))
    (one : ∀ z, probAt M.joint (X ∪ Y) x (A ∪ B) z =
      probAt M.joint X x (A ∪ B) z * probAt M.joint Y x (A ∪ B) z)
    (ex : ∀ z, probAt M.joint X x (A ∪ B) z = probAt M.joint X x A z)
    (ey : ∀ z, probAt M.joint Y x (A ∪ B) z = probAt M.joint Y x B z) :
    adjusted M A B (X ∪ Y) x = marg M.joint X x * marg M.joint Y x := by
  have norm (z) : marg M.joint ∅ z = 1 := by rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint ac]

  have pair (z) : cond M.joint A ∅ z * (cond M.joint B ∅ z *
      probAt M.joint (X ∪ Y) x (A ∪ B) z) =
      marg (restricted M.joint X x) A z * marg (restricted M.joint Y x) B z := by
    rw [one,ex,ey,probAt,probAt,cond,cond,union_empty,union_empty,norm,div_one,div_one]
    rw [mul_left_comm (marg M.joint B z),mul_div_cancel₀ _ (positive_margin _ _ _).ne',
      ← mul_assoc,mul_div_cancel₀ _ (positive_margin _ _ _).ne']
  have total (U S : Finset (Fin n)) :
      ∑ z ∈ off S x, marg (restricted M.joint U x) S z = marg M.joint U x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint U x) (show Disjoint S ∅ by simp) x
  unfold adjusted
  rw [split_sum ab,← total X A,← total Y B,mul_sum]
  simp only [pair]
  apply sum_congr rfl
  intro z hz
  rw [sum_mul]
  have e (w : Vec n 2) (hw : w ∈ off A z) :
      marg (restricted M.joint Y x) B w = marg (restricted M.joint Y x) B z := by
    simp only [off,mem_filter] at hw
    exact marg_congr _ _ (fun i hi => hw.2 i (disjoint_right.mp ab hi))
  rw [sum_congr rfl (fun w hw => congrArg (marg (restricted M.joint X x) A w * ·) (e w hw))]
  have zs : ∑ w ∈ off A z, marg (restricted M.joint X x) A w = marg M.joint X x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint X x) (show Disjoint A ∅ by simp) z

  rw [← sum_mul,← sum_mul,zs,total]

theorem opposite_disjoint (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hi : i ∈ scope G (canopy G (insert t (R 2 ∪ R 3)) y)) (ne : t ≠ i)
    (hj : j ∈ scope G (canopy G (insert t (R 2 ∪ R 3)) y)) (nf : t ≠ j)
    (o : Oriented R A B)
    (si : Side G (R 2 ∪ R 3) A B i) (sj : Side G (R 2 ∪ R 3) B A j)
    (p : Reach (under G {t}) a i) (q : Reach (under G {t}) a j) : False := by
  obtain ⟨ev,ab,_⟩ := orient hr o
  have sub := sub_under G {t}
  have ac := sub_ac hG sub
  apply no_trek ac p q
  intro M x
  have cov : ({i} ∪ {j} : Finset _) ⊆ scope G (canopy G (insert t (R 2 ∪ R 3)) y) :=
    union_subset (singleton_subset_iff.mpr hi) (singleton_subset_iff.mpr hj)
  rw [← adj_top hG hr hv sub (sink_under _ _) M x _ cov (by simp [ne,nf]),swap_adjust o]
  apply adjusted_both ac M ab
  · intro z
    rcases si with ia|iu
    · exact event_product _ _ _ _ _ _ (.inl (singleton_subset_iff.mpr (mem_union_left _ ia)))
    rcases sj with jb|ju
    · exact event_product _ _ _ _ _ _ (.inr (singleton_subset_iff.mpr (mem_union_right _ jb)))
    rw [← ev]
    exact event_sep ac _ _ _ (sep_sub26 sub (inner_sep ev iu ju))
      (disjoint_singleton_left.mpr iu.1) (disjoint_singleton_left.mpr ju.1)
  · intro z
    rw [← ev]
    exact side_event ac sub M ev (by simpa) _ _
  intro z
  rw [← ev]
  exact side_event ac sub M (ev.trans (union_comm _ _)) (by simpa) _ _

end
end Nets26

/- An outcome input belongs to the scope of an outcome table above
the cut. The treatment tests also access whole mixed bands attached
to treatment. The next lemmas exclude shared ancestors of inputs. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

def MixedBand (G : Graph (Fin n)) (V A B : Finset (Fin n)) (h : Fin n) :=
  ¬ Disjoint (scope G (band G V h)) A ∧ ¬ Disjoint (scope G (band G V h)) B

def YInput (G : Graph (Fin n)) (V A B : Finset (Fin n)) (t y i : Fin n) :=
  i ∈ scope G (canopy G (insert t V) y) ∧ t ≠ i ∧ Side G V A B i

def TInput (G : Graph (Fin n)) (V A B : Finset (Fin n)) (t i : Fin n) :=
  Side G V A B i ∧ (i ∈ scope G (canopy G V t) ∨
    ∃ h ∈ canopy G V t, h ∈ ancestors G V ∧ MixedBand G V A B h ∧ i ∈ scope G (band G V h))

theorem Oriented.flip (o : Oriented R A B) : Oriented R B A :=
  Or.elim o (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)

theorem t_live (hG : Acyclic G) (hr : Binding R t y) (o : Oriented R A B)
    (ev : V = R 2 ∪ R 3) (hj : TInput G V A B t j) :
    ∃ N : Network G (R 2 ∪ R 3) t t, Live G N.H (R 2) (R 3) t ∧ j ∈ scope G N.H := by
  subst V
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  have nt : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
  rcases hj.2 with top|⟨h,ht,hh,mix,bj⟩
  · obtain ⟨N,en⟩ := top_net G (R 2 ∪ R 3) t t ∅ (by simp) (by simp)
    rw [union_empty] at en
    refine ⟨N,?_,by rw [en]; exact top⟩
    intro a ha
    rw [en] at ha
    exact (hidden_top nt (mem_inter.mp ha).1 (mem_inter.mp ha).2).elim
  obtain ⟨N,en⟩ := band_net t hh ht
  refine ⟨N,?_,?_⟩
  case refine_2 =>
    obtain ⟨c,hc,e⟩ := in_scope.mp bj
    exact in_scope.mpr ⟨c,by rw [en]; exact mem_union_right _ hc,e⟩
  intro a h1 weak
  obtain ⟨ah,av⟩ := mem_inter.mp h1
  rw [en] at ah
  have ha := (mem_union.mp ah).resolve_left (fun h => hidden_top nt h av)
  have contra : ¬ (Disjoint (scope G (band G (R 2 ∪ R 3) h)) (R 3) ∨
      Disjoint (scope G (band G (R 2 ∪ R 3) h)) (R 2)) := by
    unfold MixedBand at mix
    rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact not_or.mpr mix.symm
    exact not_or.mpr mix
  apply contra
  let E := band G (R 2 ∪ R 3) h
  let J : Graph (Fin n) := fun i => if i ∈ E then G i \ {a} else ∅
  have keep (i) (hi : i ∈ E) (p) (e : p ∈ G i) (n : p ≠ a) : p ∈ J i := by simp [J,hi,e,n]
  have s : J.Sub G := by intro i; unfold J; split; exact sdiff_subset; exact empty_subset _
  have d := weak_sep hG ta tb ab (by rw [en]; exact ah) weak s
    (by intro i j e; rw [en]; apply mem_union_right; by_contra ni; simp [J,show i ∉ E from ni] at e)
    (by intro i; unfold J; split <;> simp)

  rcases mem_union.mp av with aa|bb
  · left
    have dj := ab.symm
    refine band_no hh ha av (by simp) (dj.mono_right sdiff_subset) (disjoint_right.mp dj aa)
      ?_ keep (d.1 aa)
    ext i
    have : i = a → i ∈ R 2 := by rintro rfl; exact aa
    simp only [mem_union,mem_singleton,mem_sdiff]; tauto
  right
  have dj := ab
  refine band_no hh ha av (by simp) (dj.mono_right sdiff_subset) (disjoint_right.mp dj bb)
    ?_ keep (d.2 bb)
  ext i
  have : i = a → i ∈ R 3 := by rintro rfl; exact bb
  simp only [mem_union,mem_singleton,mem_sdiff]; tauto

theorem input_exclusion (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (hi : YInput G V A B t y i) (hj : TInput G V A B t j)
    (sub : J.Sub G) (np : ¬ Reach J t i) (p : Reach J a i) (q : Reach J a j) : False := by
  subst V
  obtain ⟨N,hn,nj⟩ := t_live hG hr o rfl hj
  exact live_disjoint_sub hG hr hv N hn hi.1 nj o hi.2.2 hj.1 sub np p q

theorem input_exclusion_under (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (hi : YInput G V A B t y i) (hj : TInput G V A B t j)
    (p : Reach (under G {t}) a i) (q : Reach (under G {t}) a j) : False :=
  input_exclusion hG hr hv o ev hi hj (sub_under G {t})
    (fun r => hi.2.1 (reach_from_sink (sink_under _ _) r)) p q

theorem y_exclusion_under (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (hi : YInput G V A B t y i) (hj : YInput G V B A t y j)
    (p : Reach (under G {t}) a i) (q : Reach (under G {t}) a j) : False := by
  subst V
  exact opposite_disjoint hG hr hv hi.1 hi.2.1 hj.1 hj.2.1 o hi.2.2 hj.2.2 p q

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

theorem adj_treat (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hi : i ∈ scope G (canopy G (insert t (R 2 ∪ R 3)) y))
    (s : J.Sub G) (M : Model J (fun _ => Fin 2)) (x : Vec n 2) :
    adjusted M (R 2) (R 3) ({i} ∪ {t}) x =
      marg (M.doJoint {t} x) {i} x * adjusted M (R 2) (R 3) {t} x := by
  let V := R 2 ∪ R 3
  obtain ⟨_,ta,tb,_⟩ := apart hr
  have nt : t ∉ V := by simp [V,ta,tb]
  let f (v : Fin 2) : ℝ := if v = x i then 1 else 0
  have e := slice_one hG hr hv hi (M.lift s) f (by intro v; unfold f; split <;> simp) x
  let P (w : Vec n 2) := f (w i) * M.joint w
  have et (z) (hz : z ∈ off V x) : z t = x t := by
    simp only [off,mem_filter] at hz
    exact hz.2 _ nt
  have z1 (z) (hz : z ∈ off V x) :
      marg (restricted M.joint ({i} ∪ {t}) x) V z = marg P (insert t V) z := by
    simp only [marg,sum_filter,restricted,forall_mem_union,mem_singleton,forall_eq,
      forall_mem_insert,et _ hz,P,f]
    apply sum_congr rfl; intro w _; split_ifs <;> first | tauto | simp only [zero_mul,one_mul]
  have z2 (z) (hz : z ∈ off V x) :
      marg (restricted M.joint {t} x) V z = marg M.joint (insert t V) z := by
    simp only [marg,sum_filter,restricted,mem_singleton,forall_eq,forall_mem_insert,et _ hz]
    apply sum_congr rfl; intro w _; split_ifs <;> tauto
  have q : adjusted M (R 2) (R 3) {t} x = sum26 M.joint (R 2) (R 3) {t} V x := by
    apply sum_congr rfl
    intro z hz
    unfold probAt score26 cond
    rw [singleton_union,z2 z hz]
  have r : marg (M.doJoint {t} x) {i} x = ∑ w, f (w i) * M.doJoint {t} x w := by
    simp only [marg,sum_filter,mem_singleton,forall_eq,f,ite_mul,one_mul,zero_mul]
  rw [q,r]
  refine Eq.trans ?_ e
  apply sum_congr rfl
  intro z hz
  unfold probAt
  rw [z1 z hz]
  rfl

theorem exclude_path (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (hi : YInput G V A B t y i)
    (s : J.Sub G) (root : J t = ∅) (p : Reach J t i)
    (ds : DSep J {t} A B)
    (dt : DSep J {i} {t} V) : False := by
  subst V
  obtain ⟨ev,ab,ta,tb⟩ := orient hr o
  have ac := sub_ac hG s
  apply no_trek ac p (Relation.ReflTransGen.refl)
  intro M x
  have e := adj_treat hG hr hv hi.1 s M x
  have d (z) : probAt M.joint {t} x (A ∪ B) z = probAt M.joint {t} x B z :=
    event_less ac M (Or.inr ⟨by simp [ta,tb],ds⟩) _ _
  have obs : marg (M.doJoint {t} x) {i} x = marg M.joint {i} x := by
    rw [swap_adjust o,swap_adjust o] at e
    have u : ∀ k ∈ ({i} : Finset _), Side G (R 2 ∪ R 3) A B k := by simpa using hi.2.2
    have g : adjusted M A B {t} x = marg M.joint {t} x := by
      rw [adjusted_swap]
      exact adjusted_one ac M ab.symm _ _ (by rw [union_comm B]; exact d)
    have q : adjusted M A B ({i} ∪ {t}) x = marg M.joint {i} x * marg M.joint {t} x := by
      apply adjusted_both ac M ab
      · intro z
        by_cases ia : i ∈ A ∪ B
        · exact event_product _ _ _ _ _ _ (.inl (singleton_subset_iff.mpr ia))
        exact event_sep ac M x z (ev ▸ dt) (disjoint_singleton_left.mpr ia) (by simp [ta,tb])
      · intro z; rw [← ev]; exact side_event ac s M ev u x z
      exact d
    rw [q,g] at e
    exact mul_right_cancel₀ (positive_margin _ _ _).ne' e.symm
  have fac (w : Vec n 2) :
      (if ∀ k ∈ ({i} ∪ {t} : Finset _), w k = x k then M.joint w else 0) =
      (if ∀ k ∈ ({i} : Finset _), w k = x k then M.doJoint {t} x w else 0) * M.cpt t x (x t) := by
    have e := M.local_ t w x (by simp [root])
    by_cases h : w t = x t
    · simp only [Model.doJoint,Model.joint,← erase_eq,← mul_prod_erase univ _ (mem_univ t),
        forall_mem_union,mem_singleton,forall_eq,h,e,ite_true,and_true]
      split <;> simp [mul_comm]
    simp [Model.doJoint,h]
  have ft : marg M.joint {t} x = M.cpt t x (x t) := by
    have eq (w : Vec n 2) : (if ∀ j ∈ ({t} : Finset _), w j = x j then M.joint w else 0) =
        M.doJoint {t} x w * M.cpt t x (x t) := by
      by_cases e : w t = x t
      · have et := M.local_ t w x (by simp [root])
        simp [Model.doJoint,e,Model.joint,← erase_eq,← mul_prod_erase univ _ (mem_univ t),et,mul_comm]
      simp [Model.doJoint,e]
    rw [marg,sum_filter]
    simp only [mem_singleton,forall_eq] at eq ⊢
    simp only [eq,← sum_mul,M.sum_doJoint (sub_ac hG s),one_mul]
  rw [ft,← obs]
  simp only [marg,sum_filter,sum_mul]
  exact sum_congr rfl fun w _ => fac w

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

theorem first_opposite (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (hi : YInput G V A B t y i)
    (hb : j ∈ B) (r : Reach (under G V) t j) (q : Reach G j i) : False := by
  obtain ⟨vu,ab,ta,tb⟩ := orient hr o
  have vv := ev.trans vu
  have jv : j ∈ V := vv ▸ mem_union_right _ hb
  have tj := (ne_of_mem_of_not_mem hb tb).symm
  obtain ⟨rank,rk⟩ := id hG
  let U := canopy G V j
  let L := U.erase j
  have g (u) (hu : u ∈ U) : Reach G u j :=
    reach_mono (sub_under G V) ((mem_ancestors_singleton_iff _ _ _).mp hu)
  have nv (u) (hu : u ∈ L) : u ∉ V :=
    fun h => ne_of_mem_erase hu (reach_from_sink (fun _ e => (mem_sdiff.mp e).2 h)
      ((mem_ancestors_singleton_iff _ _ _).mp (mem_of_mem_erase hu)))
  have tl : t ∈ L := mem_erase.mpr ⟨tj,(mem_ancestors_singleton_iff _ _ _).mpr r⟩
  have ju : j ∈ U := seed_mem_ancestors _ _ (mem_singleton_self _)
  have ni : i ∉ L := fun e =>
    (reach_rank_strict rk (g _ (mem_of_mem_erase e)) (ne_of_mem_erase e)).not_ge (reach_rank rk q)
  let J : Graph (Fin n) := fun c =>
    if c = t then ∅ else if c ∈ U then G c ∩ L else G c \ L
  have sub : J.Sub G := by intro c; unfold J; split_ifs; exact empty_subset _; exact inter_subset_left; exact sdiff_subset
  have p : Reach J t j := by
    have aux (u) (p : Reach (under G V) t u) (d : Reach (under G V) u j) : Reach J t u := by
      induction p with
      | refl => exact .refl
      | @tail a b p e ih =>
        have bu : b ∈ U := (mem_ancestors_singleton_iff _ _ _).mpr d
        have au : a ∈ U := ancestors_parent_closed _ _ bu e
        obtain ⟨e',na⟩ := mem_sdiff.mp e
        have al : a ∈ L := mem_erase.mpr ⟨ne_of_mem_of_not_mem jv na |>.symm,au⟩
        have bt : b ≠ t := ne_of_apply_ne rank
          ((reach_rank rk (reach_mono (sub_under _ _) p)).trans_lt (rk _ _ e')).ne'
        exact (ih (d.head e)).tail (by simp [J,bt,bu,al,e'])
    exact aux _ r .refl
  have w : Reach J j i := by
    clear hi ni
    induction q with
    | refl => exact .refl
    | @tail a b q e ih =>
      have nu : b ∉ U := fun h => ((reach_rank rk q).trans_lt (rk _ _ e)).not_ge
        (reach_rank rk (g _ h))
      have bt := ne_of_mem_of_not_mem (mem_of_mem_erase tl) nu
      have al : a ∉ L := fun h =>
        (reach_rank_strict rk (g _ (mem_of_mem_erase h)) (ne_of_mem_erase h)).not_ge (reach_rank rk q)
      exact ih.tail (by simp [J,bt.symm,nu,al,e])
  have sep (X Z : Finset (Fin n)) (jz : j ∈ Z) (no : ∀ k ∈ X, k ∉ L) :
      DSep J {t} X Z := by
    apply sep_coloring (· ∈ L) (by simpa) no
    intro c _ k hk nk l hl nl
    have aux (a) (ha : a ∈ insert c (J c)) (nz : a ∉ Z) : a ∈ L ↔ c ∈ U := by
      rcases mem_insert.mp ha with rfl | e
      · simp [L,ne_of_mem_of_not_mem jz nz |>.symm]
      unfold J at e
      split_ifs at e with et ec
      · exact (notMem_empty _ e).elim
      · exact iff_of_true (mem_inter.mp e).2 ec
      exact iff_of_false (mem_sdiff.mp e).2 ec
    exact (aux _ hk nk).trans (aux _ hl nl).symm
  exact exclude_path hG hr hv o ev hi sub (by simp [J]) (p.trans w)
    (sep A B hb fun a ha h => nv _ h (vv ▸ mem_union_left _ ha))
    (sep {i} V jv (by simpa)).symm

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

theorem first_hit (p : Reach G a i) :
    Reach (under G V) a i ∨ ∃ v ∈ V, Reach (under G V) a v ∧ Reach G v i := by
  induction p with
  | refl => exact Or.inl .refl
  | @tail b c p e ih =>
    rcases ih with f|⟨u,hu,f,g⟩
    · by_cases bv : b ∈ V
      · exact Or.inr ⟨b,bv,f,.single e⟩
      exact Or.inl (f.tail (mem_sdiff.mpr ⟨e,bv⟩))
    exact Or.inr ⟨u,hu,f,g.tail e⟩

theorem band_path (p : Reach (under G V) a i) (hi : i ∈ ancestors G V) :
    i ∈ band G V a := by
  apply in_band.mpr
  induction p with
  | refl => exact clan_self
  | tail p e ih =>
    obtain ⟨g,n⟩ := mem_sdiff.mp e
    exact (clan_edge hi g n).mp (ih (ancestors_parent_closed _ _ hi g))

theorem under_after (hG : Acyclic G) (p : Reach G t j) (ne : t ≠ j)
    (q : Reach G j i) : Reach (under G {t}) j i := by
  obtain ⟨r,rk⟩ := hG
  apply reach_under_of_no_through _ q
  intro a ha h
  obtain rfl := mem_singleton.mp ha
  exact (reach_rank_strict rk p ne).not_ge (reach_rank rk h.1)

theorem post_pure (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (hi : YInput G V A B t y i) (p : Reach G t i) :
    t ∈ ancestors G V ∧ Disjoint (scope G (band G V t)) B := by
  obtain ⟨vu,ab,ta,tb⟩ := orient hr o
  have vv := ev.trans vu
  have aux (j) (ha : j ∈ A) (r : Reach (under G V) t j) (q : Reach G j i) :
      t ∈ ancestors G V ∧ Disjoint (scope G (band G V t)) B := by
    have jv := show j ∈ V from vv ▸ mem_union_left _ ha
    have rt := reach_mono (sub_under _ _) r
    have ht := (mem_ancestors_iff_reaches _ _ _).mpr ⟨_,jv,rt⟩
    have bj := self_scope (G := G) (band_path r (seed_mem_ancestors _ _ jv))
    refine ⟨ht,?_⟩
    by_contra nb
    have tj : TInput G V A B t j := ⟨Or.inl ha,Or.inr
      ⟨t,seed_mem_ancestors _ _ (mem_singleton_self _),ht,
        ⟨fun d => disjoint_left.mp d bj ha,nb⟩,bj⟩⟩
    exact input_exclusion_under hG hr hv o ev hi tj
      (under_after hG rt (ne_of_mem_of_not_mem ha ta).symm q) .refl
  rcases first_hit (V := V) p with r|⟨v,hv',r,q⟩
  · rcases hi.2.2 with ha|⟨_,h,ah,b,d⟩
    · exact aux _ ha r .refl
    have ai := clan_sub ah (in_band.mp b)
    have bt := band_path r ai
    rw [← band_of_mem b,band_of_mem bt] at d
    obtain ⟨v,hv',s⟩ := (mem_ancestors_iff_reaches _ _ _).mp ai
    exact ⟨(mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv',p.trans s⟩,d⟩
  rcases mem_union.mp (show v ∈ A ∪ B from vv ▸ hv') with ha|hb
  · exact aux _ ha r q
  exact (first_opposite hG hr hv o ev hi hb r q).elim

theorem same_band_t (ht : t ∈ ancestors G V) (h : i ∈ canopy G V t) :
    band G V i = band G V t :=
  (band_of_mem (band_path ((mem_ancestors_singleton_iff _ _ _).mp h) ht)).symm

theorem pure_t_block (ev : V = A ∪ B) (_nt : t ∉ V) (ht : t ∈ ancestors G V)
    (d : Disjoint (scope G (band G V t)) B) (hi : TInput G V B A t i) : False := by
  have no (c) (hc : c ∈ canopy G V t) : Disjoint (scope G (band G V c)) B := by
    rw [same_band_t ht hc]; exact d
  rcases hi.2 with s|⟨h,hh,_,m,_⟩
  · obtain ⟨c,hc,e⟩ := in_scope.mp s
    rcases hi.1 with b|⟨ni,h,ah,bi,di⟩
    · exact disjoint_left.mp (no _ hc) (in_scope.mpr ⟨_,in_band.mpr clan_self,e⟩) b
    have ti : i ∈ canopy G V t := by
      rcases mem_insert.mp e with rfl|e
      · exact hc
      exact ancestors_parent_closed _ _ hc (mem_sdiff.mpr ⟨e,ni⟩)
    obtain ⟨a,ha,ba⟩ := band_hit ah
    have eq : band G V h = band G V t := (band_of_mem bi).symm.trans (same_band_t ht ti)
    rw [eq] at di ba
    exact (mem_union.mp (ev ▸ ha)).elim (disjoint_left.mp di (self_scope ba))
      (disjoint_left.mp d (self_scope ba))
  exact m.1 (no _ hh)

end
end Nets26

/- When elementary deletions are exhausted, every remaining variable
is attached to a treatment or outcome table, possibly through a band.
A terminal variable in the ancestors of V must itself be an input. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

def Top (G : Graph (Fin n)) (V : Finset (Fin n)) (t y i : Fin n) :=
  i ∈ canopy G V t ∨ i ∈ canopy G (insert t V) y

def Zone (G : Graph (Fin n)) (V : Finset (Fin n)) (t y i : Fin n) :=
  Top G V t y i ∨ ∃ h, Top G V t y h ∧ h ∈ ancestors G V ∧ i ∈ band G V h

theorem head_top (hc : Top G V t y j) (e : i ∈ G j) (ni : i ∉ V) :
    Top G V t y i := by
  by_cases it : i = t
  · subst i; exact Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))
  exact hc.imp (fun h => ancestors_parent_closed _ _ h (mem_sdiff.mpr ⟨e,ni⟩))
    (fun h => ancestors_parent_closed _ _ h (mem_sdiff.mpr ⟨e,by simp [ni,it]⟩))

theorem top_cover (hc : i ∈ ancestors G ({t,y} ∪ V)) :
    Top G V t y i ∨ i ∈ ancestors G V := by
  apply back_prop _ _ (fun i => Top G V t y i ∨ i ∈ ancestors G V) _ _ i hc
  · intro j hj
    rcases mem_union.mp hj with h|h
    · rcases mem_insert.mp h with rfl|e
      · exact Or.inl (Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _)))
      obtain rfl := mem_singleton.mp e
      exact Or.inl (Or.inr (seed_mem_ancestors _ _ (mem_singleton_self _)))
    exact Or.inr (seed_mem_ancestors _ _ h)
  intro j hj k e
  by_cases kv : k ∈ V
  · exact Or.inr (seed_mem_ancestors _ _ kv)
  exact hj.imp (fun h => head_top h e kv) (fun h => ancestors_parent_closed _ _ h e)

theorem zone_edge (hc : j ∈ ancestors G ({t,y} ∪ V)) (e : i ∈ G j)
    (ni : i ∉ V) : Zone G V t y i ↔ Zone G V t y j := by
  have top (h : Top G V t y j) := head_top h e ni
  rcases top_cover hc with h|h
  · exact iff_of_true (Or.inl (top h)) (Or.inl h)
  constructor
  · rintro (hi|⟨v,hv,av,bi⟩)
    · exact Or.inr ⟨i,hi,ancestors_parent_closed _ _ h e,
        in_band.mpr ((clan_edge h e ni).mp clan_self)⟩
    exact Or.inr ⟨v,hv,av,in_band.mpr ((clan_edge h e ni).mp (in_band.mp bi))⟩
  rintro (hj|⟨v,hv,av,bj⟩)
  · exact Or.inl (top hj)
  exact Or.inr ⟨v,hv,av,in_band.mpr ((clan_edge h e ni).mpr (in_band.mp bj))⟩

theorem zone_cover (nt : t ∉ V) (ny : y ∉ V) (ha : a ∈ V)
    (sep : ¬ DSep G {t,y} {a} (V \ {a})) :
    ∃ c, Zone G V t y c ∧ a ∈ insert c (G c) := by
  by_contra hn
  apply sep
  apply sep_coloring (fun i => Zone G V t y i ∧ i ∉ V)
  · intro i hi
    rcases mem_insert.mp hi with rfl|e
    · exact ⟨Or.inl (Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))),nt⟩
    obtain rfl := mem_singleton.mp e
    exact ⟨Or.inl (Or.inr (seed_mem_ancestors _ _ (mem_singleton_self _))),ny⟩
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact fun h => h.2 ha
  rw [union_assoc,singleton_union a,← erase_eq,insert_erase ha,erase_eq]
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ V \ {a}) :
      (Zone G V t y k ∧ k ∉ V) ↔ Zone G V t y c := by
    have f (z : Zone G V t y c) : k ∉ V := by
      intro kv
      have e : k = a := by_contra fun ne => nk (mem_sdiff.mpr ⟨kv,by simp [ne]⟩)
      exact hn ⟨c,z,e ▸ hk⟩
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun z => ⟨z,f z⟩⟩
    exact ⟨fun z => (zone_edge hc e z.2).mp z.1,fun z => ⟨(zone_edge hc e (f z)).mpr z,f z⟩⟩
  exact (aux _ hi ni).trans (aux _ hj nj).symm
theorem sink_block {X : Finset (Fin n)}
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

theorem red_facts (hr : Binding R t y) (red : Reduced26 G R)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3) (ha : a ∈ A) :
    (¬ DSep G {t,y} {a} (V \ {a})) ∧ ¬ DSep G B {a} (A \ {a}) := by
  obtain ⟨vu,ab,_⟩ := orient hr o
  have eq : V \ {a} = A \ {a} ∪ B := by
    ext k
    have : k ∈ B → k ≠ a := fun h => ne_of_mem_of_not_mem h (disjoint_left.mp ab ha)
    rw [ev,vu]; simp only [mem_union,mem_sdiff,mem_singleton]; tauto
  rw [eq]
  rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact not_or.mp fun u => red 0 a ha ((dropA_iff hr _).mpr u)
  rw [union_comm]
  exact not_or.mp fun u => red 1 a ha ((dropB_iff hr _).mpr u)

theorem red_terminal (hr : Binding R t y) (red : Reduced26 G R)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3) (ha : a ∈ A)
    (sink : ∀ c ∈ ancestors G V, a ∉ G c) :
    MixedBand G V A B a := by
  obtain ⟨vu,ab,_⟩ := orient hr o
  have av : a ∈ V := (ev.trans vu) ▸ mem_union_left _ ha
  have ba : a ∈ band G V a := in_band.mpr clan_self
  refine ⟨fun d => disjoint_left.mp d (self_scope ba) ha,fun d => (red_facts hr red o ev ha).2 ?_⟩
  have eq : A \ {a} = V \ insert a B := by
    ext k
    have : k ∈ A → k ∉ B := fun h => disjoint_left.mp ab h
    rw [ev,vu]; simp only [mem_union,mem_insert,mem_sdiff,mem_singleton]; tauto
  rw [eq]
  exact sink_block (seed_mem_ancestors _ _ av) ba av sink (by rw [ev,vu]; exact subset_union_right) d

theorem dates (hr : Binding R t y) (ev : V = R 2 ∪ R 3) : t ∉ V ∧ y ∉ insert t V := by
  obtain ⟨ty,ta,tb,ya,yb,_⟩ := apart hr
  simp [ev,ty.symm,ta,tb,ya,yb]

theorem attached (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced26 G R)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3) (ha : a ∈ A) :
    YInput G V A B t y a ∨ TInput G V A B t a ∨
    ∃ h ∈ ancestors G V, a ∈ scope G (band G V h) ∧ Disjoint (scope G (band G V h)) B ∧
      (YInput G V A B t y h ∨ TInput G V A B t h) := by
  obtain ⟨vu,ab,ta,_⟩ := orient hr o
  obtain ⟨nt,ny⟩ := dates hr ev
  have av : a ∈ V := (ev.trans vu) ▸ mem_union_left _ ha
  obtain ⟨c,hc,e⟩ := zone_cover nt (fun h => ny (mem_insert_of_mem h)) av (red_facts hr red o ev ha).1
  rcases hc with (tc|yc)|⟨h,top,hh,b⟩
  · exact Or.inr (Or.inl ⟨Or.inl ha,Or.inl (in_scope.mpr ⟨_,tc,e⟩)⟩)
  · exact Or.inl ⟨in_scope.mpr ⟨_,yc,e⟩,(ne_of_mem_of_not_mem ha ta).symm,Or.inl ha⟩
  have sh := in_scope.mpr ⟨_,b,e⟩
  have na : ¬ Disjoint (scope G (band G V h)) A := fun d => disjoint_left.mp d sh ha
  rcases top with th|yh
  · by_cases d : Disjoint (scope G (band G V h)) B
    · exact Or.inr (Or.inr ⟨h,hh,sh,d,Or.inr
        ⟨Or.inr ⟨hidden_top nt th,h,hh,in_band.mpr clan_self,d⟩,Or.inl (self_scope th)⟩⟩)
    exact Or.inr (Or.inl ⟨Or.inl ha,Or.inr ⟨h,th,hh,⟨na,d⟩,sh⟩⟩)
  have d : Disjoint (scope G (band G V h)) B := by
    have dh := band_pure hG hr hv ev hh yh
    rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact dh.resolve_right na
    exact dh.resolve_left na
  have nh := hidden_top ny yh
  exact Or.inr (Or.inr ⟨h,hh,sh,d,Or.inl
    ⟨self_scope yh,ne_of_mem_of_not_mem (mem_insert_self _ _) nh,
      Or.inr ⟨fun v => nh (mem_insert_of_mem v),h,hh,in_band.mpr clan_self,d⟩⟩⟩)

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

def An (J : Graph (Fin n)) (P : Fin n → Prop) (i : Fin n) :=
  ∃ a, P a ∧ Reach J i a

theorem an_self {P : Fin n → Prop} (hi : P i) : An G P i := ⟨_,hi,.refl⟩

theorem an_up {P : Fin n → Prop} (r : Reach G i j) (h : An G P j) : An G P i := by
  obtain ⟨a,ha,p⟩ := h
  exact ⟨_,ha,r.trans p⟩

theorem an_mono {P : Fin n → Prop} (s : J.Sub G) (h : An J P i) : An G P i := by
  obtain ⟨a,ha,p⟩ := h
  exact ⟨_,ha,reach_mono s p⟩

theorem terminal_reach (hG : Acyclic G) (hi : i ∈ ancestors G V) :
    ∃ a ∈ V, Reach G i a ∧ ∀ c ∈ ancestors G V, a ∉ G c := by
  classical
  obtain ⟨r,rk⟩ := hG
  let S := V.filter (Reach G i)
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  obtain ⟨a,ha,mx⟩ := exists_max_image S r ⟨v,mem_filter.mpr ⟨hv,p⟩⟩
  obtain ⟨av,q⟩ := mem_filter.mp ha
  refine ⟨_,av,q,?_⟩
  intro c hc e
  obtain ⟨w,hw,d⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  exact ((rk _ _ e).trans_le (reach_rank rk d)).not_ge (mx w (mem_filter.mpr ⟨hw,(q.tail e).trans d⟩))

theorem term_input (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced26 G R)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3) (ha : a ∈ A)
    (sink : ∀ c ∈ ancestors G V, a ∉ G c) :
    YInput G V A B t y a ∨ TInput G V A B t a := by
  rcases attached hG hr hv red o ev ha with e|e|⟨h,hh,sh,d,_⟩
  · exact Or.inl e
  · exact Or.inr e
  obtain ⟨c,hc,e⟩ := in_scope.mp sh
  obtain rfl := (mem_insert.mp e).resolve_right (sink c (clan_sub hh (in_band.mp hc)))
  rw [← band_of_mem hc] at d
  exact ((red_terminal hr red o ev ha sink).2 d).elim

theorem port_reach (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced26 G R)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3) (hi : i ∈ ancestors G V) :
    An G (YInput G V A B t y) i ∨ An G (YInput G V B A t y) i ∨
    An G (TInput G V A B t) i ∨ An G (TInput G V B A t) i := by
  obtain ⟨a,ha,p,s⟩ := terminal_reach hG hi
  rw [ev,(orient hr o).1] at ha
  rcases mem_union.mp ha with aa|bb
  · rcases term_input hG hr hv red o ev aa s with y|t
    · exact Or.inl ⟨_,y,p⟩
    exact Or.inr (Or.inr (Or.inl ⟨_,t,p⟩))
  rcases term_input hG hr hv red o.flip ev bb s with y|t
  · exact Or.inr (Or.inl ⟨_,y,p⟩)
  exact Or.inr (Or.inr (Or.inr ⟨_,t,p⟩))

theorem under_self (hG : Acyclic G) (p : Reach G i t) : Reach (under G {t}) i t := by
  obtain ⟨r,rk⟩ := hG
  have aux (j) (q : Reach G i j) (s : Reach G j t) : Reach (under G {t}) i j := by
    induction q with
    | refl => exact .refl
    | tail q e ih =>
      have ne := ne_of_apply_ne r ((rk _ _ e).trans_le (reach_rank rk s)).ne
      exact (ih (s.head e)).tail (mem_sdiff.mpr ⟨e,by simp [ne]⟩)
  exact aux _ p .refl

theorem avoid_out {P : Fin n → Prop} (no : ¬ Reach G i t) (h : An G P i) :
    An (under G {t}) P i := by
  obtain ⟨a,ha,p⟩ := h
  exact ⟨_,ha,reach_under_of_no_through _ p (by simp [no])⟩

theorem pure_edge (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced26 G R)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (ht : t ∈ ancestors G V) (d : Disjoint (scope G (band G V t)) B)

    {k c : Fin n} (et : Reach (under G {t}) k c) (hc : c ∈ ancestors G V) :
    An (under G {t}) (YInput G V A B t y) k ↔ An (under G {t}) (YInput G V A B t y) c := by
  have tain : TInput G V A B t t :=
    ⟨Or.inr ⟨(dates hr ev).1,t,ht,in_band.mpr clan_self,d⟩,
      Or.inl (self_scope (seed_mem_ancestors _ _ (mem_singleton_self _)))⟩
  refine ⟨?_,an_up et⟩
  rintro ⟨v,yv,p⟩
  have no : ¬ Reach G c t := fun q =>
    input_exclusion_under hG hr hv o ev yv tain p (et.trans (under_self hG q))
  rcases port_reach hG hr hv red o ev hc with ya|yb|ta|tb
  · exact avoid_out no ya
  · obtain ⟨w,yw,q⟩ := avoid_out no yb
    exact (y_exclusion_under hG hr hv o ev yv yw p (et.trans q)).elim
  · obtain ⟨w,tw,q⟩ := avoid_out no ta
    exact (input_exclusion_under hG hr hv o ev yv tw p (et.trans q)).elim
  obtain ⟨w,tw,_⟩ := tb
  exact (pure_t_block (ev.trans (orient hr o).1) (dates hr ev).1 ht d tw).elim
theorem pure_color (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced26 G R)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (ht : t ∈ ancestors G V) (d : Disjoint (scope G (band G V t)) B)
    (hh : h ∈ ancestors G V) (nh : t ∉ band G V h)
    (bi : i ∈ band G V h) (bj : j ∈ band G V h) :
    An (under G {t}) (YInput G V A B t y) i ↔ An (under G {t}) (YInput G V A B t y) j := by
  refine clan_ind hh _ ?_ bi bj
  intro c hc k e nk
  have ck : k ∈ band G V h :=
    in_band.mpr ((clan_edge (clan_sub hh (in_band.mp hc)) e nk).mpr (in_band.mp hc))
  have et : Reach (under G {t}) k c :=
    .single (mem_sdiff.mpr ⟨e,by simp [ne_of_mem_of_not_mem ck nh]⟩)
  exact pure_edge hG hr hv red o ev ht d et (clan_sub hh (in_band.mp hc))

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

theorem scope_lead (s : i ∈ scope G (band G V h)) (ne : i ≠ t) :
    ∃ c ∈ band G V h, Reach (under G {t}) i c := by
  obtain ⟨c,hc,e⟩ := in_scope.mp s
  refine ⟨c,hc,?_⟩
  rcases mem_insert.mp e with rfl|e
  · exact .refl
  exact .single (mem_sdiff.mpr ⟨e,by simp [ne]⟩)

theorem pure_no_other (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced26 G R)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (ht : t ∈ ancestors G V) (d : Disjoint (scope G (band G V t)) B)
    (b : a ∈ B) (l : An (under G {t}) (YInput G V A B t y) a) : False := by
  obtain ⟨vu,_,ta,tb⟩ := orient hr o
  have f {i} (h : TInput G V B A t i) := pure_t_block (ev.trans vu) (dates hr ev).1 ht d h
  rcases attached hG hr hv red o.flip ev b with yb|bt|⟨h,hh,sh,_,yh|th⟩
  · obtain ⟨v,hv',p⟩ := l
    exact y_exclusion_under hG hr hv o ev hv' yb p .refl
  · exact f bt
  · have nh : t ∉ band G V h := fun e => disjoint_left.mp d (by rwa [band_of_mem e]) b
    obtain ⟨c,hc,q⟩ := scope_lead sh (ne_of_mem_of_not_mem b tb)
    have z := (pure_edge hG hr hv red o ev ht d q (clan_sub hh (in_band.mp hc))).mp l
    obtain ⟨v,hv',p⟩ := (pure_color hG hr hv red o ev ht d hh nh hc (in_band.mpr clan_self)).mp z
    exact y_exclusion_under hG hr hv o ev hv' yh p .refl
  exact f th

theorem top_before (hG : Acyclic G) (ne : t ≠ a)
    (s : a ∈ scope G (canopy G V t)) (p : Reach G t a) : False := by
  obtain ⟨c,hc,e⟩ := in_scope.mp s
  have q := reach_mono (sub_under _ _) ((mem_ancestors_singleton_iff _ _ _).mp hc)
  obtain ⟨r,rk⟩ := hG
  apply (reach_rank_strict rk p ne).not_ge
  apply reach_rank rk
  rcases mem_insert.mp e with rfl|e
  · exact q
  exact q.head e

theorem mixed_no_post (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced26 G R)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (ht : t ∈ ancestors G V) (d : Disjoint (scope G (band G V t)) B)
    (av : a ∈ V) (p : Reach G t a) (sink : ∀ c ∈ ancestors G V, a ∉ G c) : False := by
  obtain ⟨vu,ab,ta,tb⟩ := orient hr o
  have vv := ev.trans vu
  rcases mem_union.mp (show a ∈ A ∪ B by rwa [← vv]) with aa|bb
  · rcases term_input hG hr hv red o ev aa sink with ya|⟨_,top|⟨h,th,_,m,_⟩⟩
    · obtain ⟨v,sh,b⟩ := not_disjoint_iff.mp (red_terminal hr red o ev aa sink).2
      have nh : t ∉ band G V a := fun e => disjoint_left.mp d (by rwa [band_of_mem e]) b
      obtain ⟨c,hc,q⟩ := scope_lead sh (ne_of_mem_of_not_mem b tb)
      have f := pure_color hG hr hv red o ev ht d (seed_mem_ancestors G V av) nh
        (in_band.mpr clan_self) hc
      exact pure_no_other hG hr hv red o ev ht d b (an_up q (f.mp (an_self ya)))
    · exact top_before hG (ne_of_mem_of_not_mem aa ta).symm top p
    exact m.2 (by rw [same_band_t ht th]; exact d)
  rcases term_input hG hr hv red o.flip ev bb sink with yb|bt
  · obtain ⟨_,da⟩ := post_pure hG hr hv o.flip ev yb p
    obtain ⟨v,hv',b⟩ := band_hit ht
    exact (mem_union.mp (vv ▸ hv')).elim (disjoint_left.mp da (self_scope b))
      (disjoint_left.mp d (self_scope b))
  exact pure_t_block vv (dates hr ev).1 ht d bt

/-- Every outcome input is a nondescendant of treatment at a reduced binding. -/
theorem y_pre (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced26 G R)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (hi : YInput G V A B t y i) : ¬ Reach G t i := by
  intro p
  obtain ⟨ht,d⟩ := post_pure hG hr hv o ev hi p
  obtain ⟨a,ha,q,s⟩ := terminal_reach hG ht
  exact mixed_no_post hG hr hv red o ev ht d ha q s

theorem y_y_disjoint (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced26 G R)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (l : An G (YInput G V A B t y) a) (r : An G (YInput G V B A t y) a) : False := by
  obtain ⟨i,hi,p⟩ := l
  obtain ⟨j,hj,q⟩ := r
  exact y_exclusion_under hG hr hv o ev hi hj
    (reach_under_of_no_through _ p (by simp [y_pre hG hr hv red o ev hi]))
    (reach_under_of_no_through _ q (by simp [y_pre hG hr hv red o.flip ev hj]))

theorem y_t_disjoint (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced26 G R)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (l : An G (YInput G V A B t y) a) (r : An G (TInput G V A B t) a) : False := by
  obtain ⟨i,hi,p⟩ := l
  obtain ⟨j,hj,q⟩ := r
  exact input_exclusion hG hr hv o ev hi hj (fun _ => Subset.rfl)
    (y_pre hG hr hv red o ev hi) p q

end
end Nets26

/- We can now choose the parts for the graphical criterion.
For the first block, Y and T denote ancestry of an outcome or treatment
input on that side. The opposite orientation gives the second block.
The set key consists of variables in the block with property Y.
We keep both blocks' outcome ancestors and each block's own treatment
ancestors. The set act consists of the latter outside the active bands.
All other variables start as contexts. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

/-- The orientation just selects which block is under consideration. -/
structure Plan (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (A B : Finset (Fin n)) : Prop where
  ac : Acyclic G
  data : ∃ R : Fin 4 → Finset (Fin n), Binding R t y ∧
    SetFormula.ValidAll G (F.bindSets R) t y ∧ Reduced26 G R ∧ Oriented R A B ∧ V = R 2 ∪ R 3

theorem sub_bar (G : Graph (Fin n)) (X : Finset (Fin n)) : (bar G X).Sub G := by
  intro i; unfold bar; split; exact empty_subset _; exact Subset.rfl

theorem bar_avoid {X : Finset (Fin n)} (e : i ∈ bar G X j) : j ∉ X := by
  intro h; simp [bar,h] at e

theorem anc_sub (s : J.Sub G) {X Z : Finset (Fin n)} (h : X ⊆ Z) :
    ancestors J X ⊆ ancestors G Z := by
  intro i hi
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,h hv,reach_mono s p⟩

theorem scope_band_self (G : Graph (Fin n)) (V : Finset (Fin n)) (i) :
    i ∈ scope G (band G V i) := self_scope (in_band.mpr clan_self)

namespace Plan
variable (s : Plan G V t y A B)
include s

theorem flip : Plan G V t y B A := by
  obtain ⟨R,b,v,r,o,e⟩ := s.data
  exact ⟨s.ac,R,b,v,r,o.flip,e⟩

theorem facts : V = A ∪ B ∧ Disjoint A B ∧ t ∉ V ∧ y ∉ insert t V := by
  obtain ⟨R,b,_,_,o,e⟩ := s.data
  exact ⟨e.trans (orient b o).1,(orient b o).2.1,dates b e⟩

theorem eq : V = A ∪ B := s.facts.1
theorem ab : Disjoint A B := s.facts.2.1
theorem nt : t ∉ V := s.facts.2.2.1
theorem ny : y ∉ V := fun h => s.facts.2.2.2 (mem_insert_of_mem h)
theorem ty : t ≠ y := fun e => s.facts.2.2.2 (mem_insert.mpr (Or.inl e.symm))
theorem av : A ⊆ V := by rw [s.eq]; exact subset_union_left
theorem casesV (iv : i ∈ V) : i ∈ A ∨ i ∈ B := mem_union.mp (s.eq ▸ iv)

abbrev Y (_s : Plan G V t y A B) := An G (YInput G V A B t y)
abbrev T (_s : Plan G V t y A B) := An G (TInput G V A B t)

theorem yy (u : s.Y i) (v : s.flip.Y i) : False := by
  obtain ⟨R,b,h,r,o,e⟩ := s.data
  exact y_y_disjoint s.ac b h r o e u v

theorem yt (u : s.Y i) (v : s.T i) : False := by
  obtain ⟨R,b,h,r,o,e⟩ := s.data
  exact y_t_disjoint s.ac b h r o e u v

theorem pre : ¬ s.Y t := by
  obtain ⟨R,b,h,r,o,e⟩ := s.data
  rintro ⟨i,hi,p⟩
  exact y_pre s.ac b h r o e hi p

theorem cover (vi : i ∈ ancestors G V) :
    s.Y i ∨ s.flip.Y i ∨ s.T i ∨ s.flip.T i := by
  obtain ⟨R,b,h,r,o,e⟩ := s.data
  exact port_reach s.ac b h r o e vi

theorem no_both (u : i ∈ canopy G V t) (v : i ∈ canopy G (insert t V) y) : False := by
  obtain ⟨R,b,h,_,_,e⟩ := s.data
  have n := cut_common_source_absent26 s.ac b h i
  rw [← e] at n
  have p : Reach (under G (insert t V)) i t := by
    have r := (mem_ancestors_singleton_iff _ _ _).mp u
    have ac := sub_ac s.ac (sub_under G V)
    have h := under_self ac r
    apply reach_mono _ h
    intro i j hj
    simp only [under,mem_sdiff,mem_insert,mem_singleton] at hj ⊢
    tauto
  exact n ⟨under_to_bar p s.nt,under_to_bar ((mem_ancestors_singleton_iff _ _ _).mp v) s.ny⟩

theorem top_out (top : Top G V t y i) : i ∉ V :=
  top.elim (hidden_top s.nt) (fun h v => hidden_top s.facts.2.2.2 h (mem_insert_of_mem v))

/-- A mixed component that is connected to either top can only be a
treatment component. All its observed arguments are treatment inputs. -/
theorem mixed (zi : Zone G V t y i) (vi : i ∈ ancestors G V)
    (m : MixedBand G V A B i) (aA : a ∈ A) (as' : a ∈ scope G (band G V i)) : s.T a := by
  obtain ⟨R,b,h,r,o,e⟩ := s.data
  obtain ⟨j,top,hj,ij⟩ : ∃ j, Top G V t y j ∧ j ∈ ancestors G V ∧ i ∈ band G V j :=
    zi.elim (fun z => ⟨_,z,vi,in_band.mpr clan_self⟩) id
  rw [band_of_mem ij] at as'
  unfold MixedBand at m
  rw [band_of_mem ij] at m
  rcases top with tj|yj
  · exact an_self ⟨Or.inl aA,Or.inr ⟨_,tj,hj,m,as'⟩⟩
  have d := band_pure s.ac b h e hj yj
  exfalso
  rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact d.elim m.2 m.1
  exact d.elim m.1 m.2

omit s in
noncomputable def key (s : Plan G V t y A B) : Finset (Fin n) := by
  classical
  exact A.filter s.Y

omit s in
noncomputable def act (s : Plan G V t y A B) : Finset (Fin n) := by
  classical
  exact A.filter (fun i => s.T i ∧ ¬ Zone G V t y i)

omit s in
noncomputable def keep (s : Plan G V t y A B) : Finset (Fin n) := by
  classical
  exact V.filter (fun i => s.Y i ∨ s.flip.Y i ∨ (i ∈ A ∧ s.T i) ∨ (i ∈ B ∧ s.flip.T i))

omit s in
noncomputable def X (s : Plan G V t y A B) := s.act ∪ s.flip.act
omit s in
noncomputable def K (s : Plan G V t y A B) := s.key ∪ s.flip.key

theorem key_iff : i ∈ s.key ↔ i ∈ A ∧ s.Y i := by classical simp [key]
theorem act_iff : i ∈ s.act ↔ i ∈ A ∧ s.T i ∧ ¬ Zone G V t y i := by classical simp [act]
theorem keep_iff : i ∈ s.keep ↔ i ∈ V ∧
    (s.Y i ∨ s.flip.Y i ∨ (i ∈ A ∧ s.T i) ∨ (i ∈ B ∧ s.flip.T i)) := by classical simp [keep]
theorem flip_keep : s.flip.keep = s.keep := by
  ext i; rw [s.flip.keep_iff,s.keep_iff]
  change (i ∈ V ∧ (s.flip.Y i ∨ s.Y i ∨ (i ∈ B ∧ s.flip.T i) ∨ (i ∈ A ∧ s.T i))) ↔ _
  tauto
theorem flip_X : s.flip.X = s.X := union_comm _ _
theorem flip_K : s.flip.K = s.K := union_comm _ _
theorem keep_sub : s.keep ⊆ V := fun _ h => (s.keep_iff.mp h).1
theorem act_sub : s.act ⊆ A := fun _ h => (s.act_iff.mp h).1
theorem key_sub : s.key ⊆ A := fun _ h => (s.key_iff.mp h).1
theorem X_sub : s.X ⊆ s.keep := by
  intro i hi
  apply s.keep_iff.mpr
  rcases mem_union.mp hi with a|b
  · obtain ⟨ia,t,_⟩ := s.act_iff.mp a
    exact ⟨s.av ia,Or.inr (Or.inr (Or.inl ⟨ia,t⟩))⟩
  obtain ⟨ib,t,_⟩ := s.flip.act_iff.mp b
  exact ⟨s.flip.av ib,Or.inr (Or.inr (Or.inr ⟨ib,t⟩))⟩
theorem K_sub : s.K ⊆ s.keep := by
  intro i hi
  apply s.keep_iff.mpr
  rcases mem_union.mp hi with a|b
  · exact ⟨s.av (s.key_sub a),Or.inl (s.key_iff.mp a).2⟩
  exact ⟨s.flip.av (s.flip.key_sub b),Or.inr (Or.inl (s.flip.key_iff.mp b).2)⟩
theorem no_X (ix : i ∈ s.X) : ¬ Zone G V t y i :=
  (mem_union.mp ix).elim (fun h => (s.act_iff.mp h).2.2) (fun h => (s.flip.act_iff.mp h).2.2)
theorem keep_A (ai : i ∈ A) (ik : i ∈ s.keep) : s.Y i ∨ s.flip.Y i ∨ s.T i := by
  rcases (s.keep_iff.mp ik).2 with h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h.2)
  exact (disjoint_left.mp s.ab ai h.1).elim
theorem notkeep (ai : i ∈ A) (nk : i ∉ s.keep) : ¬s.Y i ∧ ¬s.flip.Y i ∧ ¬s.T i := by
  rw [s.keep_iff] at nk
  have := s.av ai
  tauto
theorem kA (ai : i ∈ A) : i ∈ s.K ↔ s.Y i := by
  rw [K,mem_union,s.key_iff,s.flip.key_iff]
  simp [ai,disjoint_left.mp s.ab ai]

end Plan

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

namespace Plan
variable (s : Plan G V t y A B)
include s

theorem mix_scoped (zi : Zone G V t y i) (vi : i ∈ ancestors G V)
    (aA : a ∈ A) (as' : a ∈ scope G (band G V i))
    (jB : j ∈ B) (js : j ∈ scope G (band G V i)) : s.T a :=
  s.mixed zi vi ⟨fun d => disjoint_left.mp d as' aA,fun d => disjoint_left.mp d js jB⟩ aA as'

theorem top_key (ai : i ∈ A) (hc : j ∈ canopy G (insert t V) y) (e : i ∈ G j) :
    s.Y i :=
  an_self ⟨in_scope.mpr ⟨j,hc,mem_insert_of_mem e⟩,(ne_of_mem_of_not_mem (s.av ai) s.nt).symm,
    Or.inl ai⟩

theorem top_t (ai : i ∈ A) (hc : j ∈ canopy G V t) (e : i ∈ G j) : s.T i :=
  an_self ⟨Or.inl ai,Or.inl (in_scope.mpr ⟨j,hc,mem_insert_of_mem e⟩)⟩

theorem top_keep (iv : i ∈ V) (hc : Top G V t y j) (e : i ∈ G j) : i ∈ s.keep := by
  apply s.keep_iff.mpr
  refine ⟨iv,?_⟩
  rcases s.casesV iv with a|b <;> rcases hc with f|g
  · exact Or.inr (Or.inr (Or.inl ⟨a,s.top_t a f e⟩))
  · exact Or.inl (s.top_key a g e)
  · exact Or.inr (Or.inr (Or.inr ⟨b,s.flip.top_t b f e⟩))
  exact Or.inr (Or.inl (s.flip.top_key b g e))

theorem ctx_keep_A (ai : i ∈ A) (hj : j ∈ s.keep) (nj : j ∉ s.X)
    (r : Reach G i j) (si : i ∈ scope G (band G V j)) : i ∈ s.keep := by
  by_contra n
  obtain ⟨ya,yb,ta⟩ := s.notkeep ai n
  rcases (s.keep_iff.mp hj).2 with u|u|u|⟨b,tb⟩
  · exact ya (an_up r u)
  · exact yb (an_up r u)
  · exact ta (an_up r u.2)
  have z : Zone G V t y j := by
    by_contra nz
    exact nj (mem_union_right _ (s.flip.act_iff.mpr ⟨b,tb,nz⟩))
  exact ta (s.mix_scoped z (seed_mem_ancestors _ _ (s.flip.av b)) ai si b (scope_band_self _ _ _))

theorem ctx_keep (iv : i ∈ V) (hj : j ∈ s.keep) (nj : j ∉ s.X)
    (r : Reach G i j) (si : i ∈ scope G (band G V j)) : i ∈ s.keep := by
  rcases s.casesV iv with a|b
  · exact s.ctx_keep_A a hj nj r si
  rw [← s.flip_keep]
  exact s.flip.ctx_keep_A b (by rwa [s.flip_keep]) (by rwa [s.flip_X]) r si

omit s in
def ToContext (s : Plan G V t y A B) (i : Fin n) :=
  ∃ v ∈ s.keep, v ∉ s.X ∧ Reach G i v ∧ i ∈ band G V v

theorem ctx_anc (h : s.ToContext i) : i ∈ ancestors G V := by
  obtain ⟨v,k,_,r,_⟩ := h
  exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,s.keep_sub k,r⟩

theorem ctx_up (h : s.ToContext j) (e : i ∈ G j) :
    i ∈ s.keep ∨ (i ∉ V ∧ s.ToContext i) := by
  have ca := s.ctx_anc h
  obtain ⟨v,k,n,r,b⟩ := h
  by_cases iv : i ∈ V
  · exact Or.inl (s.ctx_keep iv k n (r.head e) (in_scope.mpr ⟨j,b,mem_insert_of_mem e⟩))
  exact Or.inr ⟨iv,v,k,n,r.head e,in_band.mpr ((clan_edge ca e iv).mpr (in_band.mp b))⟩

theorem ctx_start (h : i ∈ s.keep) (nx : i ∉ s.X) : s.ToContext i :=
  ⟨i,h,nx,.refl,in_band.mpr clan_self⟩

theorem classify (sub : J.Sub (bar G s.X)) (hi : i ∈ ancestors J ({t,y} ∪ s.keep)) :
    i ∈ s.keep ∨ Top G V t y i ∨ (i ∉ V ∧ s.ToContext i) := by
  apply back_prop J _ (fun i => i ∈ s.keep ∨ Top G V t y i ∨ (i ∉ V ∧ s.ToContext i)) _ _ i hi
  · intro k h
    rcases mem_union.mp h with h|h
    · right; left; rcases mem_insert.mp h with rfl|e
      · exact Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))
      obtain rfl := mem_singleton.mp e
      exact Or.inr (seed_mem_ancestors _ _ (mem_singleton_self _))
    exact Or.inl h
  intro c hc k e
  have g := sub_bar _ _ _ (sub _ e)
  rcases hc with h|h|h
  · exact (s.ctx_up (s.ctx_start h (bar_avoid (sub _ e))) g).imp_right Or.inr
  · by_cases kv : k ∈ V
    · exact Or.inl (s.top_keep kv h g)
    exact Or.inr (Or.inl (head_top h g kv))
  exact (s.ctx_up h.2 g).imp_right Or.inr

theorem closed (iv : i ∈ V) (hi : i ∈ ancestors (bar G s.X) ({t,y} ∪ s.keep)) :
    i ∈ s.keep := by
  rcases s.classify (J := bar G s.X) (fun _ => Subset.rfl) hi with k|h|h
  · exact k
  · exact (s.top_out h iv).elim
  exact (h.1 iv).elim

theorem kx : Disjoint s.K s.X := by
  apply disjoint_left.mpr
  intro i k x
  rcases mem_union.mp k with k|k <;> rcases mem_union.mp x with x|x
  · exact s.yt (s.key_iff.mp k).2 (s.act_iff.mp x).2.1
  · exact disjoint_left.mp s.ab (s.key_sub k) (s.flip.act_sub x)
  · exact disjoint_left.mp s.ab (s.act_sub x) (s.flip.key_sub k)
  exact s.flip.yt (s.flip.key_iff.mp k).2 (s.flip.act_iff.mp x).2.1

theorem W1 :
    DSep (under G s.X) s.X {t,y} (V \ s.X) := by
  apply DSep.symm
  apply sep_coloring (fun i => Zone G V t y i ∧ i ∉ V)
  · intro k h; rcases mem_insert.mp h with rfl|e
    · exact ⟨Or.inl (Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))),s.nt⟩
    obtain rfl := mem_singleton.mp e
    exact ⟨Or.inl (Or.inr (seed_mem_ancestors _ _ (mem_singleton_self _))),s.ny⟩
  · exact fun i hi h => s.no_X hi h.1
  intro c hc i hi ni j hj nj
  have cg : c ∈ ancestors G ({t,y} ∪ V) := by
    refine anc_sub (sub_under _ _) ?_ hc
    exact union_subset (union_subset subset_union_left ((s.X_sub.trans s.keep_sub).trans subset_union_right))
      (sdiff_subset.trans subset_union_right)
  have aux (k) (hk : k ∈ insert c (under G s.X c)) (nk : k ∉ V \ s.X) :
      (Zone G V t y k ∧ k ∉ V) ↔ Zone G V t y c := by
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun z => ⟨z,fun v => nk (mem_sdiff.mpr ⟨v,fun x => s.no_X x z⟩)⟩⟩
    obtain ⟨e,nx⟩ := mem_sdiff.mp e
    have nv : k ∉ V := fun v => nk (mem_sdiff.mpr ⟨v,nx⟩)
    rw [and_iff_left nv]
    exact zone_edge cg e nv
  exact (aux _ hi ni).trans (aux _ hj nj).symm

end Plan

end
end Nets26

/- Color the relevant families in the moral graphs for the innermost
split. Within an active band touching a retained context, an outcome
ancestor on the band's side cannot also lead to an input of the other
outcome side or the same treatment side. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

namespace Plan
variable (s : Plan G V t y A B)
include s

omit s in
def ShadeY (s : Plan G V t y A B) (i : Fin n) :=
  s.Y i ∧ Disjoint (scope G (band G V i)) B

omit s in
def Light (s : Plan G V t y A B) (i : Fin n) :=
  i ∈ canopy G (insert t V) y ∨ (i ∈ ancestors G V ∧ (s.ShadeY i ∨ s.flip.ShadeY i))

theorem pure_y (yc : i ∈ canopy G (insert t V) y) (ac : i ∈ ancestors G V) :
    s.ShadeY i ∨ s.flip.ShadeY i := by
  obtain ⟨R,b,h,_,o,e⟩ := s.data
  have p : Disjoint (scope G (band G V i)) B ∨ Disjoint (scope G (band G V i)) A := by
    have d := band_pure s.ac b h e ac yc
    rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact d
    exact d.symm
  have n := hidden_top s.facts.2.2.2 yc
  have ne : t ≠ i := ne_of_mem_of_not_mem (mem_insert_self _ _) n
  have nv : i ∉ V := fun v => n (mem_insert_of_mem v)
  rcases p with d|d
  · exact Or.inl ⟨an_self ⟨self_scope yc,ne,Or.inr ⟨nv,_,ac,in_band.mpr clan_self,d⟩⟩,d⟩
  exact Or.inr ⟨an_self ⟨self_scope yc,ne,Or.inr ⟨nv,_,ac,in_band.mpr clan_self,d⟩⟩,d⟩

theorem light_iff (ac : i ∈ ancestors G V) : s.Light i ↔ s.ShadeY i ∨ s.flip.ShadeY i :=
  ⟨fun h => h.elim (fun f => s.pure_y f ac) And.right,fun u => Or.inr ⟨ac,u⟩⟩

theorem dark (tc : i ∈ canopy G V t) : ¬ s.Light i := by
  rintro (yc|⟨ac,h|h⟩)
  · exact s.no_both tc yc
  · exact s.yt h.1 (an_self ⟨Or.inr ⟨hidden_top s.nt tc,_,ac,in_band.mpr clan_self,h.2⟩,
      Or.inl (self_scope tc)⟩)
  exact s.flip.yt h.1 (an_self ⟨Or.inr ⟨hidden_top s.nt tc,_,ac,in_band.mpr clan_self,h.2⟩,
      Or.inl (self_scope tc)⟩)

theorem shade_down (cj : s.ToContext j) (e : Reach G i j)
    (p : s.Y i) (d : Disjoint (scope G (band G V j)) B) : s.Y j := by
  obtain ⟨v,hv,_,r,b⟩ := cj
  rw [band_of_mem b] at d
  have a := (s.casesV (s.keep_sub hv)).resolve_right
    (disjoint_left.mp d (scope_band_self _ _ _))
  rcases s.keep_A a hv with q|q|q
  · exact an_up r q
  · exact (s.yy p (an_up (e.trans r) q)).elim
  exact (s.yt p (an_up (e.trans r) q)).elim

theorem ctx_flip (h : s.ToContext j) : s.flip.ToContext j := by
  unfold ToContext
  rw [s.flip_keep,s.flip_X]; exact h

theorem shade_edge (cj : s.ToContext j) (e : i ∈ G j) (ni : i ∉ V) :
    s.ShadeY i ↔ s.ShadeY j := by
  have bi : i ∈ band G V j := in_band.mpr ((clan_edge (s.ctx_anc cj) e ni).mpr clan_self)
  unfold ShadeY
  rw [band_of_mem bi]
  exact ⟨fun h => ⟨s.shade_down cj (.single e) h.1 h.2,h.2⟩,
    fun h => ⟨an_up (.single e) h.1,h.2⟩⟩

theorem light_edge (cj : s.ToContext j) (e : i ∈ G j) (ni : i ∉ V) :
    s.Light i ↔ s.Light j := by
  have aj := s.ctx_anc cj
  rw [s.light_iff (ancestors_parent_closed _ _ aj e),s.light_iff aj,
    s.shade_edge cj e ni,s.flip.shade_edge (s.ctx_flip cj) e ni]

theorem shade_adj (z : Zone G V t y j) (cj : s.ToContext j)
    (ai : i ∈ A) (e : i ∈ insert j (G j)) :
    s.ShadeY j ↔ s.Y i := by
  have r : Reach G i j := (mem_insert.mp e).elim (fun h => h ▸ Relation.ReflTransGen.refl)
    (fun e => .single e)
  have sh : i ∈ scope G (band G V j) := in_scope.mpr ⟨j,in_band.mpr clan_self,e⟩
  refine ⟨fun h => an_up r h.1,fun p => ?_⟩
  have d : Disjoint (scope G (band G V j)) B :=
    disjoint_left.mpr fun _ b hb => s.yt p (s.mix_scoped z (s.ctx_anc cj) ai sh hb b)
  exact ⟨s.shade_down cj r p d,d⟩

theorem light_adj (z : Zone G V t y j) (cj : s.ToContext j)
    (iv : i ∈ V) (e : i ∈ insert j (G j)) : s.Light j ↔ i ∈ s.K := by
  have sh : i ∈ scope G (band G V j) := in_scope.mpr ⟨j,in_band.mpr clan_self,e⟩
  rw [s.light_iff (s.ctx_anc cj)]
  rcases s.casesV iv with a|b
  · have n : ¬ s.flip.ShadeY j := fun h => disjoint_left.mp h.2 sh a
    rw [or_iff_left n,s.shade_adj z cj a e,s.kA a]
  have n : ¬ s.ShadeY j := fun h => disjoint_left.mp h.2 sh b
  rw [or_iff_right n,s.flip.shade_adj z (s.ctx_flip cj) b e,← s.flip_K,s.flip.kA b]

theorem top_col (top : Top G V t y j) (e : i ∈ G j) (ni : i ∉ V) (ne : i ≠ t) :
    s.Light i ↔ s.Light j := by
  rcases top with tc|yc
  · exact iff_of_false (s.dark (ancestors_parent_closed _ _ tc (mem_sdiff.mpr ⟨e,ni⟩))) (s.dark tc)
  exact iff_of_true (Or.inl (ancestors_parent_closed _ _ yc (mem_sdiff.mpr ⟨e,by simp [ni,ne]⟩)))
    (Or.inl yc)

theorem top_adj (top : Top G V t y j) (e : i ∈ G j) (iv : i ∈ V) :
    s.Light j ↔ i ∈ s.K := by
  rcases s.casesV iv with a|b
  · rw [s.kA a]
    rcases top with tc|yc
    · exact iff_of_false (s.dark tc) (fun l => s.yt l (s.top_t a tc e))
    exact iff_of_true (Or.inl yc) (s.top_key a yc e)
  rw [← s.flip_K,s.flip.kA b]
  rcases top with tc|yc
  · exact iff_of_false (s.dark tc) (fun l => s.flip.yt l (s.flip.top_t b tc e))
  exact iff_of_true (Or.inl yc) (s.flip.top_key b yc e)

end Plan

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

namespace Plan
variable (s : Plan G V t y A B)
include s

theorem split_sep {Z D L : Finset (Fin n)} (b : Prop) (sub : J.Sub (bar G s.X))
    (inc : L ∪ D ∪ Z ⊆ {t,y} ∪ s.keep)
    (start : ∀ i ∈ L, Zone G V t y i ∧ i ∉ V ∧ (s.Light i ↔ b))
    (stop : ∀ i ∈ D, ¬ (i ∉ V ∧ (s.Light i ↔ b)))
    (masked : ∀ i ∈ s.keep, (i ∈ s.K ↔ b) → i ∈ Z)
    (cut : ∀ c ∈ ancestors J (L ∪ D ∪ Z), t ∈ J c → t ∉ Z → ¬ s.Light c) :
    DSep J L D Z := by
  let P (i) := i ∉ V ∧ (s.Light i ↔ b)
  apply sep_coloring (fun i => Zone G V t y i ∧ P i) start (fun i hi h => stop _ hi h.2)
  intro c hc i hi ni j hj nj
  have sub' : J.Sub G := fun i => (sub i).trans (sub_bar _ _ _)
  have ac : c ∈ ancestors J ({t,y} ∪ s.keep) := anc_sub (fun _ => Subset.rfl) inc hc
  have cg := anc_sub sub' (union_subset_union Subset.rfl s.keep_sub) ac
  have member (k) (hk : k ∈ insert c (J c)) (kv : k ∈ V) : k ∈ s.keep := by
    apply s.closed kv
    apply anc_sub sub Subset.rfl
    rcases mem_insert.mp hk with rfl|e
    · exact ac
    exact ancestors_parent_closed _ _ ac e
  have tag (z : Zone G V t y c) : Top G V t y c ∨ s.ToContext c := by
    rcases s.classify sub ac with k|h|h
    · exact Or.inr (s.ctx_start k (fun x => s.no_X x z))
    · exact Or.inl h
    exact Or.inr h.2
  have aux (k) (hk : k ∈ insert c (J c)) (nk : k ∉ Z) :
      (Zone G V t y k ∧ P k) ↔ (Zone G V t y c ∧ (s.Light c ↔ b)) := by
    by_cases kv : k ∈ V
    · apply iff_of_false (fun u => u.2.1 kv)
      rintro ⟨zc,l⟩
      apply nk
      apply masked k (member _ hk kv)
      refine Iff.trans ?_ l
      symm
      have e : k ∈ insert c (G c) :=
        mem_insert.mpr ((mem_insert.mp hk).imp_right fun g => sub' _ g)
      rcases tag zc with top|a
      · exact s.top_adj top ((mem_insert.mp e).resolve_left (fun h => s.top_out top (h ▸ kv))) kv
      exact s.light_adj zc a kv e
    unfold P
    rw [and_iff_right kv]
    rcases mem_insert.mp hk with rfl|e
    · rfl
    have g := sub' _ e
    rw [zone_edge cg g kv]
    apply and_congr_right
    intro z
    suffices l : s.Light k ↔ s.Light c by rw [l]
    by_cases kt : k = t
    · subst k
      exact iff_of_false (s.dark (seed_mem_ancestors _ _ (mem_singleton_self _))) (cut c hc e nk)
    rcases tag z with top|a
    · exact s.top_col top g kv kt
    exact s.light_edge a g kv
  exact (aux _ hi ni).trans (aux _ hj nj).symm

theorem Wt :
    DSep (bar G s.X) {t} s.K (s.keep \ s.K) := by
  apply s.split_sep False (fun _ => Subset.rfl)
  · exact union_subset (union_subset (singleton_subset_iff.mpr (mem_union_left _ (by simp)))
      (s.K_sub.trans subset_union_right)) (sdiff_subset.trans subset_union_right)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    have p : i ∈ canopy G V i := seed_mem_ancestors _ _ (mem_singleton_self _)
    exact ⟨Or.inl (Or.inl p),s.nt,iff_false_intro (s.dark p)⟩
  · exact fun _ k h => h.1 (s.keep_sub (s.K_sub k))
  · exact fun _ k l => mem_sdiff.mpr ⟨k,fun h => l.mp h⟩
  intro c hc e _ l
  have g := sub_bar _ _ _ e
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  have q := reach_mono (sub_bar _ _) p
  have av : c ∈ ancestors G V := by
    rcases mem_union.mp hv with u|k
    · rcases mem_union.mp u with z|k
      · have et := mem_singleton.mp z
        obtain ⟨r,rk⟩ := s.ac
        subst v
        exact ((rk _ _ g).not_ge (reach_rank rk q)).elim
      exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨_,s.keep_sub (s.K_sub k),q⟩
    exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨_,s.keep_sub (mem_sdiff.mp k).1,q⟩
  rcases (s.light_iff av).mp l with h|h
  · exact s.pre (an_up (.single g) h.1)
  exact s.flip.pre (an_up (.single g) h.1)

theorem Wy :
    DSep (bar G (insert t s.X)) {y} (s.keep \ s.K) (insert t s.K) := by
  have sb : (bar G (insert t s.X)).Sub (bar G s.X) := by
    intro i; by_cases it : i = t
    · simp [bar,it]
    simp [bar,it]
  apply s.split_sep True sb
  · exact union_subset (union_subset (singleton_subset_iff.mpr (mem_union_left _ (by simp)))
      (sdiff_subset.trans subset_union_right)) (insert_subset (mem_union_left _ (by simp))
        (s.K_sub.trans subset_union_right))
  · intro i hi; obtain rfl := mem_singleton.mp hi
    have p : i ∈ canopy G (insert t V) i := seed_mem_ancestors _ _ (mem_singleton_self _)
    exact ⟨Or.inl (Or.inr p),s.ny,iff_true_intro (Or.inl p)⟩
  · exact fun _ k h => h.1 (s.keep_sub (mem_sdiff.mp k).1)
  · exact fun _ _ l => mem_insert_of_mem (l.mpr trivial)
  exact fun _ _ _ n => (n (mem_insert_self _ _)).elim

theorem Wty :
    DSep (under (bar G s.X) {t}) {t} {y} s.keep := by
  apply s.split_sep False (sub_under _ _)
  · exact union_subset (union_subset (singleton_subset_iff.mpr (mem_union_left _ (by simp)))
      (singleton_subset_iff.mpr (mem_union_left _ (by simp)))) subset_union_right
  · intro i hi; obtain rfl := mem_singleton.mp hi
    have p : i ∈ canopy G V i := seed_mem_ancestors _ _ (mem_singleton_self _)
    exact ⟨Or.inl (Or.inl p),s.nt,iff_false_intro (s.dark p)⟩
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact fun h => h.2.mp (Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _)))
  · exact fun _ h _ => h
  exact fun _ _ e => ((mem_sdiff.mp e).2 (mem_singleton_self _)).elim

end Plan

end
end Nets26

/- Disjoint ancestry gives the two unconditional separations and
the final context deletions. The actions from the first split remain
in the regrouped formula and have their own deletion proof. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

theorem color_sep {X Y Z : Finset (Fin n)} (P Q : Fin n → Prop)
    (cp : ∀ i, P i → ∀ j ∈ G i, P j) (cq : ∀ i, Q i → ∀ j ∈ G i, Q j)
    (d : ∀ i, P i → Q i → False) (px : ∀ i ∈ X, P i) (qy : ∀ i ∈ Y, Q i)
    (z : ∀ i ∈ Z, P i ∨ Q i) : DSep G X Y Z := by
  apply sep_coloring P px (fun i h p => d i p (qy _ h))
  intro c hc i hi _ j hj _
  have f : P c ∨ Q c := by
    apply back_prop _ _ (fun i => P i ∨ Q i) _ _ c hc
    · intro k h
      rcases mem_union.mp h with x|x
      · exact (mem_union.mp x).imp (px _) (qy _)
      exact z k x
    exact fun i h j e => h.imp (fun p => cp _ p _ e) (fun q => cq _ q _ e)
  have aux (k) (h : k ∈ insert c (G c)) : P k ↔ P c := by
    rcases mem_insert.mp h with rfl|e
    · rfl
    exact ⟨fun p => f.resolve_right (fun q => d _ p (cq _ q _ e)),fun p => cp _ p _ e⟩
  exact (aux _ hi).trans (aux _ hj).symm

def roles4 (t y : Fin n) (A B C D : Finset (Fin n)) : Fin 6 → Finset (Fin n) :=
  ![{t},{y},A,B,C,D]

theorem isoC (t y : Fin n) (A B C D : Finset (Fin n)) (a : Fin n) :
    isolateRole (roles4 t y A B C D) 2 a =
      ![{t},{y},A,B,C \ {a},D,{a}] := by
  funext i
  rcases (show ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem isoD (t y : Fin n) (A B C D : Finset (Fin n)) (a : Fin n) :
    isolateRole (roles4 t y A B C D) 3 a =
      ![{t},{y},A,B,C,D \ {a},{a}] := by
  funext i
  rcases (show ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem remC (t y : Fin n) (A B C D : Finset (Fin n)) (a : Fin n) :
    remove (roles4 t y A B C D) 2 a = roles4 t y A B (C \ {a}) D := by
  funext i
  rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem remD (t y : Fin n) (A B C D : Finset (Fin n)) (a : Fin n) :
    remove (roles4 t y A B C D) 3 a = roles4 t y A B C (D \ {a}) := by
  funext i
  rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

namespace Plan
variable (s : Plan G V t y A B)
include s

theorem ind (d : ∀ i ∈ H, i ∈ A ∧ i ∈ s.keep ∧ i ∉ s.key) :
    DSep G s.key H ∅ := by
  apply color_sep s.Y (fun i => s.flip.Y i ∨ s.T i)
  · exact fun _ h _ e => an_up (.single e) h
  · exact fun _ h _ e => h.imp (an_up (.single e)) (an_up (.single e))
  · exact fun _ p h => h.elim (s.yy p) (s.yt p)
  · exact fun _ h => (s.key_iff.mp h).2
  · intro i hi
    obtain ⟨ia,k,n⟩ := d _ hi
    exact (s.keep_A ia k).resolve_left (fun p => n (s.key_iff.mpr ⟨ia,p⟩))
  simp

variable {C D : Finset (Fin n)}

theorem last_terms (ak : a ∈ s.key) (ck : C ⊆ s.key) (dk : D ⊆ s.flip.key) :
    (t ∉ ancestors G C ∧ DSep (bar G {t}) {a} {t} C) ∧
      DSep (bar G {t}) {a} D (C ∪ {t}) := by
  have p : s.Y a := (s.key_iff.mp ak).2
  have pc (i) (ic : i ∈ C) : s.Y i := (s.key_iff.mp (ck ic)).2
  have q (i) (h : i ∈ D) : s.flip.Y i := (s.flip.key_iff.mp (dk h)).2
  let Q (i) := i = t ∨ s.flip.Y i
  have cp (i) (h : s.Y i) (j) (e : j ∈ bar G {t} i) := an_up (.single (sub_bar _ _ _ e)) h
  have cq (i) (h : Q i) (j) (e : j ∈ bar G {t} i) : Q j :=
    Or.inr (an_up (.single (sub_bar _ _ _ e))
      (h.resolve_left fun a => bar_avoid e (mem_singleton.mpr a)))
  have ds (i) (h : s.Y i) (l : Q i) : False :=
    l.elim (fun e => s.pre (e ▸ h)) (s.yy h)
  refine ⟨⟨?_,color_sep s.Y Q cp cq ds (by simpa) (by simp [Q]) (fun i h => Or.inl (pc i h))⟩,
    color_sep s.Y Q cp cq ds (by simpa) (fun i h => Or.inr (q i h)) ?_⟩
  · intro h
    obtain ⟨i,m,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    exact s.pre (an_up r (pc _ m))
  intro i h
  exact (mem_union.mp h).imp (pc _) (fun e => Or.inl (mem_singleton.mp e))

theorem last (ck : C ⊆ s.key) (dk : D ⊆ s.flip.key) :
    GraphCond.PrunedBy C_1_1_1.sets D_1_1_1 n G (roles4 t y ∅ ∅ C D) := by
  induction C using Finset.induction_on with
  | @insert a C ha ih =>
    obtain ⟨ak,k⟩ := insert_subset_iff.mp ck
    apply GraphCond.PrunedBy.step _ 2 a (show a ∈ insert a C from mem_insert_self _ _)
    · rw [isoC]
      right
      refine ⟨∅,empty_subset _,?_⟩
      obtain ⟨⟨nt,dt⟩,dd⟩ := s.last_terms ak k dk
      have e : insert a C \ {a} = C := by rw [← erase_eq,erase_insert ha]
      simp [isolateSet,Crit.HoldsSets,Mut.graphSets,roleUnion,e,nt,SetTools.sepEmpty]
      exact ⟨Or.inl dt,by simpa using dd⟩
    rw [remC,← erase_eq,erase_insert ha]
    exact ih k
  | empty =>
    induction D using Finset.induction_on with
    | empty =>
      apply GraphCond.PrunedBy.base
      simp [Crit.sets,C_1_1_1,Crit.HoldsSets,roles4]
    | @insert a D ha ih =>
      obtain ⟨ak,k⟩ := insert_subset_iff.mp dk
      apply GraphCond.PrunedBy.step _ 3 a (show a ∈ insert a D from mem_insert_self _ _)
      · rw [isoD]
        right
        refine ⟨∅,empty_subset _,?_⟩
        obtain ⟨⟨nt,dt⟩,dd⟩ := s.flip.last_terms ak k (empty_subset _)
        have e : insert a D \ {a} = D := by rw [← erase_eq,erase_insert ha]
        simp [isolateSet,Crit.HoldsSets,Mut.graphSets,roleUnion,e,nt,SetTools.sepEmpty]
        exact Or.inl dt
      rw [remD,← erase_eq,erase_insert ha]
      exact ih k

end Plan

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

namespace Plan
variable (s : Plan G V t y A B)
include s

theorem anc_key_keep (iv : i ∈ V) (hi : i ∈ ancestors G s.K) : i ∈ s.keep := by
  obtain ⟨a,ha,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  refine s.keep_iff.mpr ⟨iv,?_⟩
  rcases mem_union.mp ha with h|h
  · exact Or.inl (an_up r (s.key_iff.mp h).2)
  exact Or.inr (Or.inl (an_up r (s.flip.key_iff.mp h).2))

theorem anc_key_ctx (z : Zone G V t y i) (hi : i ∈ ancestors G s.K) :
    s.ToContext i := by
  obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  obtain ⟨v,hv,r,q⟩ : ∃ v ∈ V, Reach (under G V) i v ∧ Reach G v a := by
    rcases first_hit (V := V) p with h|h
    · exact ⟨_,s.keep_sub (s.K_sub ha),h,.refl⟩
    exact h
  have bv := band_path r (seed_mem_ancestors G V hv)
  have nv : v ∉ s.X := by
    intro h
    apply s.no_X h
    rcases z with top|⟨u,t',au,b⟩
    · exact Or.inr ⟨_,top,(mem_ancestors_iff_reaches _ _ _).mpr
        ⟨_,hv,reach_mono (sub_under _ _) r⟩,bv⟩
    exact Or.inr ⟨u,t',au,by rwa [band_of_mem b] at bv⟩
  exact ⟨v,s.anc_key_keep hv ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,ha,q⟩),nv,
    reach_mono (sub_under _ _) r,by rw [band_of_mem bv]; exact in_band.mpr clan_self⟩

theorem key_parent (yc : j ∈ canopy G (insert t V) y) (e : i ∈ G j) (iv : i ∈ V) :
    i ∈ s.K := by
  rcases s.casesV iv with a|b
  · exact (s.kA a).mpr (s.top_key a yc e)
  rw [← s.flip_K]
  exact (s.flip.kA b).mpr (s.flip.top_key b yc e)

theorem action_sep (ai : a ∈ s.X) (hu : U ⊆ s.X)
    (cut : U ⊆ H) (ea : a ∈ H ∨ a ∈ ancestors G s.K) :
    DSep (bar G (insert t H)) {y} {a} (insert t (U ∪ s.K)) := by
  let J := bar G (insert t H)
  let Z := insert t (U ∪ s.K)
  let P (i : Fin n) := Zone G V t y i ∧ i ∉ V ∧ s.Light i
  have root (i) (hi : i ∈ insert t H) : J i = ∅ := by simp [J,bar,hi]
  have sub : J.Sub G := sub_bar _ _
  apply sep_coloring P
  · intro i hi; obtain rfl := mem_singleton.mp hi
    have h : i ∈ canopy G (insert t V) i := seed_mem_ancestors _ _ (mem_singleton_self _)
    exact ⟨Or.inl (Or.inr h),s.ny,Or.inl h⟩
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact fun h => s.no_X ai h.1
  intro c hc i hi ni j hj nj
  by_cases r : c ∈ insert t H
  · change i ∈ insert c (J c) at hi
    change j ∈ insert c (J c) at hj
    simp [root c r] at hi hj
    rw [hi,hj]
  have ac : c ∈ canopy G (insert t V) y ∨ c ∈ ancestors G s.K := by
    have h : c ∈ insert t H ∨ c ∈ canopy G (insert t V) y ∨ c ∈ ancestors G s.K := by
      apply back_prop J _ (fun i => i ∈ insert t H ∨ i ∈ canopy G (insert t V) y ∨
        i ∈ ancestors G s.K) _ _ c hc
      · intro k hk
        rcases mem_union.mp hk with m|m
        · rcases mem_union.mp m with h|h
          · obtain rfl := mem_singleton.mp h
            exact Or.inr (Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _)))
          obtain rfl := mem_singleton.mp h
          exact ea.imp mem_insert_of_mem Or.inr
        rcases mem_insert.mp m with rfl|m
        · exact Or.inl (mem_insert_self _ _)
        rcases mem_union.mp m with u|k
        · exact Or.inl (mem_insert_of_mem (cut u))
        exact Or.inr (Or.inr (seed_mem_ancestors _ _ k))
      intro d hd k e
      have g := sub _ e
      rcases hd with h|h|h
      · rw [root d h] at e; exact (notMem_empty _ e).elim
      · by_cases kv : k ∈ insert t V
        · rcases mem_insert.mp kv with rfl|kv
          · exact Or.inl (mem_insert_self _ _)
          exact Or.inr (Or.inr (seed_mem_ancestors _ _ (s.key_parent h g kv)))
        exact Or.inr (Or.inl (ancestors_parent_closed _ _ h (mem_sdiff.mpr ⟨g,kv⟩)))
      exact Or.inr (Or.inr (ancestors_parent_closed _ _ h g))
    exact h.resolve_left r
  have cg : c ∈ ancestors G ({t,y} ∪ V) := by
    rcases ac with h|h
    · exact anc_sub (sub_under _ _) (singleton_subset_iff.mpr (mem_union_left _ (by simp))) h
    exact ancestors_mono26 ((s.K_sub.trans s.keep_sub).trans subset_union_right) h
  have aux (k) (hk : k ∈ insert c (J c)) (nk : k ∉ Z) :
      P k ↔ (Zone G V t y c ∧ s.Light c) := by
    have e := mem_insert.mpr ((mem_insert.mp hk).imp_right (fun g => sub _ g))
    by_cases kv : k ∈ V
    · apply iff_of_false (fun h => h.2.1 kv)
      rintro ⟨z,l⟩
      apply nk; apply mem_insert_of_mem; apply mem_union_right
      rcases ac with h|h
      · exact s.key_parent h ((mem_insert.mp e).resolve_left
          (fun q => s.top_out (Or.inr h) (q ▸ kv))) kv
      exact (s.light_adj z (s.anc_key_ctx z h) kv e).mp l
    simp only [P,kv,not_false_eq_true,true_and]
    rcases mem_insert.mp e with rfl|g
    · rfl
    rw [zone_edge cg g kv]
    apply and_congr_right
    intro z
    rcases ac with h|h
    · exact s.top_col (Or.inr h) g kv (fun e => nk (mem_insert.mpr (Or.inl e)))
    exact s.light_edge (s.anc_key_ctx z h) g kv
  exact (aux _ hi ni).trans (aux _ hj nj).symm

theorem action_drop (ai : a ∈ s.X) (hu : U ⊆ s.X) :
    DSep (bar G (insert t U)) {y} {a} (insert t (U ∪ s.K)) ∨
    ((a ∉ ancestors G s.key ∧ a ∉ ancestors G s.flip.key) ∧
     DSep (bar G (insert t (insert a U))) {y} {a} (insert t (U ∪ s.K))) := by
  by_cases k : a ∈ ancestors G s.K
  · exact Or.inl (s.action_sep ai hu Subset.rfl (Or.inr k))
  exact Or.inr ⟨⟨fun h => k (ancestors_mono26 subset_union_left h),
    fun h => k (ancestors_mono26 subset_union_right h)⟩,
    s.action_sep ai hu (subset_insert _ _) (Or.inl (mem_insert_self _ _))⟩

end Plan

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

theorem isoA (t y : Fin n) (A B C D : Finset (Fin n)) (a : Fin n) :
    isolateRole (roles4 t y A B C D) 0 a =
      ![{t},{y},A \ {a},B,C,D,{a}] := by
  funext i
  rcases (show ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem isoB (t y : Fin n) (A B C D : Finset (Fin n)) (a : Fin n) :
    isolateRole (roles4 t y A B C D) 1 a =
      ![{t},{y},A,B \ {a},C,D,{a}] := by
  funext i
  rcases (show ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem remA (t y : Fin n) (A B C D : Finset (Fin n)) (a : Fin n) :
    remove (roles4 t y A B C D) 0 a = roles4 t y (A \ {a}) B C D := by
  funext i
  rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem remB (t y : Fin n) (A B C D : Finset (Fin n)) (a : Fin n) :
    remove (roles4 t y A B C D) 1 a = roles4 t y A (B \ {a}) C D := by
  funext i
  rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

namespace Plan
variable (s : Plan G V t y A B)
include s

theorem last_full (u : U ⊆ s.act) (v : H ⊆ s.flip.act) :
    GraphCond.PrunedBy C_1_1_1.sets D_1_1_1 n G (roles4 t y U H s.key s.flip.key) := by
  induction U using Finset.induction_on with
  | @insert a U na ih =>
    obtain ⟨xa,u⟩ := insert_subset_iff.mp u
    apply GraphCond.PrunedBy.step _ 0 a (show a ∈ insert a U from mem_insert_self _ _)
    · rw [isoA]
      have h := s.action_drop (mem_union_left _ xa) (union_subset_union u v)
      have e : insert a U \ {a} = U := by rw [← erase_eq,erase_insert na]
      simpa [D_1_1_1,GraphCond.or,Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,e,
        K,union_assoc,insert_comm] using h
    rw [remA,← erase_eq,erase_insert na]
    exact ih u
  | empty =>
    induction H using Finset.induction_on with
    | empty => exact s.last Subset.rfl Subset.rfl
    | @insert a H na ih =>
      obtain ⟨xa,v⟩ := insert_subset_iff.mp v
      apply GraphCond.PrunedBy.step _ 1 a (show a ∈ insert a H from mem_insert_self _ _)
      · rw [isoB]
        have h := s.action_drop (mem_union_right _ xa) (v.trans subset_union_right)
        have e : insert a H \ {a} = H := by rw [← erase_eq,erase_insert na]
        simpa [D_1_1_1,GraphCond.or,Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,e,
          K,union_assoc,insert_comm] using h
      rw [remB,← erase_eq,erase_insert na]
      exact ih v

end Plan

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

theorem via_mid {C D E L : Finset (Fin n)} (de : Disjoint C E) (dl : Disjoint D L)
    (bt : DSep (under (bar G (A ∪ B)) {t}) {t} {y} ((C ∪ D) ∪ ((A ∪ B) ∪ (E ∪ L))))
    (ct : DSep (bar G (A ∪ B)) {t} (C ∪ D) ((A ∪ B) ∪ (E ∪ L)))
    (cy : DSep (bar G (insert t (A ∪ B))) {y} ((A ∪ B) ∪ (E ∪ L)) (insert t (C ∪ D)))
    (ia : DSep G C (A ∪ E) ∅) (ib : DSep G D (B ∪ L) ∅)
    (last : GraphCond.PrunedBy C_1_1_1.sets D_1_1_1 n G (roles4 t y A B C D)) :
    H_1 n G (roles4 t y A B (C ∪ E) (D ∪ L)) := by
  let Q := roles4 t y A B (C ∪ E) (D ∪ L)
  let U : Fin 8 → Finset (Fin n) := ![{t},{y},∅,∅,C ∪ E,D ∪ L,A,B]
  let Z : Fin 10 → Finset (Fin n) := ![{t},{y},∅,∅,C,D,A,B,E,L]
  have hi : isolateSet (isolateSet Q 0 A) 1 B = U := by
    funext i
    rcases (show ∀ i : Fin 8, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | rfl | (change A \ A = ∅; exact sdiff_self) | (change B \ B = ∅; exact sdiff_self)
  have hz : isolateSet (isolateSet U 2 E) 3 L = Z := by
    funext i
    rcases (show ∀ i : Fin 10, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | rfl | (change (C ∪ E) \ E = C; exact union_sdiff_cancel_right de) |
      (change (D ∪ L) \ L = D; exact union_sdiff_cancel_right dl)
  have rg : regroup ![[0],[1],[2],[3],[4],[5],[6],[7]] U = U := by
    funext i
    rcases (show ∀ i : Fin 8, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [regroup,roleUnion]
  have rg' : regroup ![[0],[1],[2,6],[3,7],[4],[5]] Z = roles4 t y A B C D := by
    funext i
    rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [regroup,roleUnion,Z,roles4]
  have w : W_1_1_1.HoldsSets G Z := by
    simpa [W_1_1_1,Crit.HoldsSets,Mut.graphSets,roleUnion,Z,union_assoc] using
      And.intro bt (And.intro ct (And.intro cy (And.intro ia ib)))
  have u : H_1_1 n G U := by
    apply GraphCond.Pruned.base
    right
    refine ⟨E,show E ⊆ C ∪ E from subset_union_right,L,show L ⊆ D ∪ L from subset_union_right,?_⟩
    dsimp only
    change W_1_1_1.HoldsSets G (isolateSet (isolateSet U 2 E) 3 L) ∧
      GraphCond.PrunedBy C_1_1_1.sets D_1_1_1 n G
        (regroup ![[0],[1],[2,6],[3,7],[4],[5]] (isolateSet (isolateSet U 2 E) 3 L))
    rw [hz,rg']
    exact ⟨w,last⟩
  apply GraphCond.PrunedBy.base
  right
  refine ⟨A,show A ⊆ A from Subset.rfl,B,show B ⊆ B from Subset.rfl,?_⟩
  dsimp only
  change W_1_1.HoldsSets G (isolateSet (isolateSet Q 0 A) 1 B) ∧
    H_1_1 n G (regroup ![[0],[1],[2],[3],[4],[5],[6],[7]]
      (isolateSet (isolateSet Q 0 A) 1 B))
  rw [hi,rg]
  exact ⟨trivial,u⟩

namespace Plan
variable (s : Plan G V t y A B)
include s

omit s in
noncomputable def ctx (s : Plan G V t y A B) (U : Finset (Fin n)) :=
  (A ∩ U) \ s.act

omit s in
noncomputable def rest (s : Plan G V t y A B) := s.ctx s.keep \ s.key

theorem act_keep : s.act ⊆ s.keep := subset_union_left.trans s.X_sub

theorem ctx_iff : i ∈ s.ctx U ↔ i ∈ A ∧ i ∈ U ∧ i ∉ s.act := by
  simp only [ctx,mem_sdiff,mem_inter,and_assoc]

theorem ctx_x (h : i ∈ s.ctx U) : i ∉ s.X := by
  obtain ⟨a,_,na⟩ := s.ctx_iff.mp h
  exact fun x => disjoint_left.mp s.ab a (s.flip.act_sub ((mem_union.mp x).resolve_left na))

theorem ctx_all (u : U ⊆ V) :
    s.ctx U ∪ s.flip.ctx U = U \ s.X := by
  ext i
  rw [mem_union,s.ctx_iff,s.flip.ctx_iff,mem_sdiff,X,mem_union]
  have av : i ∈ s.act → i ∈ A := fun h => s.act_sub h
  have bv : i ∈ s.flip.act → i ∈ B := fun h => s.flip.act_sub h
  have ab : i ∈ A → i ∉ B := fun h => disjoint_left.mp s.ab h
  have v : i ∈ U → i ∈ A ∨ i ∈ B := fun h => s.casesV (u h)
  tauto

theorem key_ctx : s.key ⊆ s.ctx s.keep := by
  intro i h
  have k : i ∈ s.K := mem_union_left _ h
  exact s.ctx_iff.mpr ⟨s.key_sub h,s.K_sub k,fun e => disjoint_left.mp s.kx k (mem_union_left _ e)⟩

theorem ctx_last : s.ctx s.keep = s.key ∪ s.rest := by
  ext i
  have k : i ∈ s.key → i ∈ s.ctx s.keep := fun h => s.key_ctx h
  simp only [rest,mem_union,mem_sdiff]; tauto

theorem ind_last : DSep G s.key (s.act ∪ s.rest) ∅ := by
  apply s.ind
  intro i hi
  rcases mem_union.mp hi with h|h
  · exact ⟨s.act_sub h,s.act_keep h,fun k => (s.ctx_iff.mp (s.key_ctx k)).2.2 h⟩
  obtain ⟨u,n⟩ := mem_sdiff.mp h
  obtain ⟨a,k,_⟩ := s.ctx_iff.mp u
  exact ⟨a,k,n⟩

theorem parts_eq : s.X ∪ (s.rest ∪ s.flip.rest) = s.keep \ s.K := by
  ext i
  have av : i ∈ s.act → i ∈ A := fun h => s.act_sub h
  have bv : i ∈ s.flip.act → i ∈ B := fun h => s.flip.act_sub h
  have ak : i ∈ s.key → i ∈ A := fun h => s.key_sub h
  have bk : i ∈ s.flip.key → i ∈ B := fun h => s.flip.key_sub h
  have ab : i ∈ A → i ∉ B := fun h => disjoint_left.mp s.ab h
  have f : i ∈ s.keep → i ∈ A ∨ i ∈ B := fun h => s.casesV (s.keep_sub h)
  have g : i ∈ s.X → i ∈ s.keep ∧ i ∉ s.K := fun h => ⟨s.X_sub h,disjoint_right.mp s.kx h⟩
  rw [X,mem_union] at g
  simp only [K,mem_union] at g
  simp only [X,K,rest,s.flip_keep,ctx,mem_union,mem_sdiff,mem_inter]
  tauto

theorem middle :
    H_1 n G (roles4 t y s.act s.flip.act (s.ctx s.keep) (s.flip.ctx s.keep)) := by
  rw [s.ctx_last,← s.flip_keep,s.flip.ctx_last]
  have de : Disjoint s.key s.rest := disjoint_left.mpr (fun _ k r => (mem_sdiff.mp r).2 k)
  have dl : Disjoint s.flip.key s.flip.rest := disjoint_left.mpr (fun _ k r => (mem_sdiff.mp r).2 k)
  refine via_mid de dl ?_ ?_ ?_ s.ind_last s.flip.ind_last (s.last_full Subset.rfl Subset.rfl)
  · change DSep (under (bar G s.X) {t}) {t} {y} (s.K ∪ (s.X ∪ (s.rest ∪ s.flip.rest)))
    rw [s.parts_eq,union_sdiff_of_subset s.K_sub]
    exact s.Wty
  · change DSep (bar G s.X) {t} s.K (s.X ∪ (s.rest ∪ s.flip.rest))
    rw [s.parts_eq]
    exact s.Wt
  change DSep (bar G (insert t s.X)) {y} (s.X ∪ (s.rest ∪ s.flip.rest)) (insert t s.K)
  rw [s.parts_eq]
  exact s.Wy

end Plan

end
end Nets26

/- The intermediate deletions run in reverse topological order
among variables outside keep. A stage records the remaining variables.
The barrier lemma checks the moral families of a variable that has no
children in the relevant ancestral graph. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

theorem no_emit (ac : Acyclic J) (no : a ∉ ancestors J H)
    (hc : i ∈ ancestors J (insert a H)) : a ∉ J i := by
  intro e
  obtain ⟨v,hv,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  rcases mem_insert.mp hv with rfl|h
  · obtain ⟨k,f⟩ := ac
    exact (f _ _ e).not_ge (reach_rank f r)
  exact no ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,h,r.head e⟩)

theorem barrier {X Z : Finset (Fin n)} (ac : Acyclic G) (sub : J.Sub G)
    (av : a ∈ V) (ax : a ∉ X) (iv : X ∪ Z ⊆ V) (na : a ∉ ancestors J (X ∪ Z))
    (shield : ∀ c ∈ ancestors J (insert a (X ∪ Z)), c ∈ band G V a →
      ∀ i ∈ insert c (J c), i ∈ V → i ≠ a → i ∈ Z) :
    DSep J {a} X Z := by
  apply sep_coloring (fun i => i ∈ band G V a ∧ (i = a ∨ i ∉ V))
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact ⟨in_band.mpr clan_self,Or.inl rfl⟩
  · intro i hi p
    exact p.2.elim (ne_of_mem_of_not_mem hi ax) (fun n => n (iv (mem_union_left _ hi)))
  rw [union_assoc,singleton_union]
  intro c hc i hi ni j hj nj
  have cg := anc_sub sub (insert_subset av iv) hc
  have aux (k) (hk : k ∈ insert c (J c)) (nk : k ∉ Z) :
      (k ∈ band G V a ∧ (k = a ∨ k ∉ V)) ↔ c ∈ band G V a := by
    by_cases kv : k ∈ V
    · by_cases ka : k = a
      · subst k
        have e := (mem_insert.mp hk).resolve_right (no_emit (sub_ac ac sub) na hc)
        rw [← e]; simp
      exact iff_of_false (by simp [ka,kv]) (fun b => nk (shield _ hc b k hk kv ka))
    rw [or_iff_right (ne_of_mem_of_not_mem av kv).symm,and_iff_left kv]
    rcases mem_insert.mp hk with rfl|e
    · rfl
    rw [in_band,in_band]; exact clan_edge cg (sub _ e) kv
  exact (aux _ hi ni).trans (aux _ hj nj).symm

namespace Plan
variable (s : Plan G V t y A B)
include s

omit s in
structure Stage (s : Plan G V t y A B) (U : Finset (Fin n)) : Prop where
  lower : s.keep ⊆ U
  upper : U ⊆ V
  order : ∀ i ∈ V, i ∉ U → ∀ j ∈ U, j ∉ s.keep → ¬ Reach G i j

theorem stage_flip (q : s.Stage U) : s.flip.Stage U := by
  exact ⟨by rw [s.flip_keep]; exact q.lower,q.upper,by rw [s.flip_keep]; exact q.order⟩

theorem stage_anc (q : s.Stage U) (iv : i ∈ V)
    (hi : i ∈ ancestors (bar G s.X) ({t,y} ∪ U)) : i ∈ U := by
  by_contra ni
  obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  have f (k : j ∈ {t,y} ∪ s.keep) := ni (q.lower (s.closed iv
    ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,k,p⟩)))
  rcases mem_union.mp hj with m|m
  · exact f (mem_union_left _ m)
  exact q.order _ iv ni _ m (fun h => f (mem_union_right _ h)) (reach_mono (sub_bar _ _) p)

theorem stage_own (q : s.Stage U) (ai : i ∈ A) (ni : i ∉ U)
    (aj : j ∈ A) (ju : j ∈ U) (r : Reach G i j) : False := by
  by_cases k : j ∈ s.keep
  · obtain ⟨ya,yb,ta⟩ := s.notkeep ai (fun h => ni (q.lower h))
    rcases s.keep_A aj k with h|h|h
    · exact ya (an_up r h)
    · exact yb (an_up r h)
    exact ta (an_up r h)
  exact q.order _ (s.av ai) ni _ ju k r

theorem drop_inactive (q : s.Stage U) (q' : s.Stage (insert a U))
    (av : a ∈ V) (na : a ∉ U) (nz : ¬ Zone G V t y a) :
    DSep (bar G s.X) {t,y} {a} U := by
  apply sep_coloring (fun i => Zone G V t y i ∧ i ∉ V)
  · intro k h; rcases mem_insert.mp h with rfl|e
    · exact ⟨Or.inl (Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))),s.nt⟩
    obtain rfl := mem_singleton.mp e
    exact ⟨Or.inl (Or.inr (seed_mem_ancestors _ _ (mem_singleton_self _))),s.ny⟩
  · intro i hi; obtain rfl := mem_singleton.mp hi; exact fun h => nz h.1
  rw [union_assoc,singleton_union a,union_insert]
  intro c hc i hi ni j hj nj
  have no : a ∉ ancestors (bar G s.X) ({t,y} ∪ U) := fun h => na (s.stage_anc q av h)
  have sink := no_emit (sub_ac s.ac (sub_bar _ _)) no hc
  rw [← union_insert] at hc
  have cg := anc_sub (sub_bar _ _) (union_subset_union Subset.rfl q'.upper) hc
  have aux (k) (hk : k ∈ insert c (bar G s.X c)) (nk : k ∉ U) :
      (Zone G V t y k ∧ k ∉ V) ↔ Zone G V t y c := by
    have f (z : Zone G V t y c) : k ∉ V := by
      intro kv
      have h : k ∈ ancestors (bar G s.X) ({t,y} ∪ insert a U) := by
        rcases mem_insert.mp hk with rfl|e
        · exact hc
        exact ancestors_parent_closed _ _ hc e
      have e := (mem_insert.mp (s.stage_anc q' kv h)).resolve_right nk
      subst k
      have ec := (mem_insert.mp hk).resolve_right sink
      exact nz (ec.symm ▸ z)
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun z => ⟨z,f z⟩⟩
    have g := sub_bar _ _ _ e
    exact ⟨fun z => (zone_edge cg g z.2).mp z.1,fun z => ⟨(zone_edge cg g (f z)).mpr z,f z⟩⟩
  exact (aux _ hi ni).trans (aux _ hj nj).symm

end Plan

end
end Nets26

/- For a variable in an active band, split off the opposite actions
outside the ancestors of the remaining contexts on its own side. This
choice supplies the witness for somePart in the deletion rule. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

namespace Plan
variable (s : Plan G V t y A B)
include s

theorem zone_band (av : a ∈ V) (z : Zone G V t y a) (b : i ∈ band G V a) :
    Zone G V t y i := by
  rcases z with top|⟨h,ht,ah,bh⟩
  · exact (s.top_out top av).elim
  exact Or.inr ⟨_,ht,ah,by rwa [band_of_mem bh] at b⟩

theorem active_sep {D Z : Finset (Fin n)} (q : s.Stage U) (q' : s.Stage (insert a U))
    (aa : a ∈ A) (na : a ∉ U) (z : Zone G V t y a)
    (sub : J.Sub G) (dv : D ∪ Z ⊆ V) (da : a ∉ D)
    (late : ∀ i ∈ A, i ∉ U → i ∉ ancestors J (D ∪ Z))
    (ctx : s.ctx U ⊆ Z) (act : s.act ⊆ Z ∨ J.Sub (under G s.act)) :
    DSep J {a} D Z := by
  have av := s.av aa
  have ev := seed_mem_ancestors G V av
  have nk : a ∉ s.keep := fun h => na (q.lower h)
  have d : Disjoint (scope G (band G V a)) B :=
    disjoint_left.mpr fun _ b ib => (s.notkeep aa nk).2.2
      (s.mix_scoped z ev aa (scope_band_self _ _ _) ib b)
  apply barrier s.ac sub av da dv (late a aa na)
  intro c hc bc k hk kv ne
  have ka := (s.casesV kv).resolve_right (disjoint_left.mp d (in_scope.mpr
    ⟨_,bc,mem_insert.mpr ((mem_insert.mp hk).imp_right fun e => sub _ e)⟩))
  have ku : k ∈ U := by
    by_contra nu
    have ha : k ∈ ancestors J (insert a (D ∪ Z)) := by
      rcases mem_insert.mp hk with rfl|e
      · exact hc
      exact ancestors_parent_closed _ _ hc e
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ha
    rcases mem_insert.mp hv with rfl|v'
    · exact q'.order k kv (by simp [nu,ne]) _ (mem_insert_self _ _) nk (reach_mono sub p)
    exact late _ ka nu ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,v',p⟩)
  by_cases ak : k ∈ s.act
  · rcases act with h|h
    · exact h ak
    rcases mem_insert.mp hk with rfl|e
    · exact ((s.act_iff.mp ak).2.2 (s.zone_band av z bc)).elim
    exact ((mem_sdiff.mp (h _ e)).2 ak).elim
  exact ctx (s.ctx_iff.mpr ⟨ka,ku,ak⟩)

theorem ctx_side : s.ctx U ⊆ A := fun _ h => (s.ctx_iff.mp h).1
theorem ctx_sub : s.ctx U ⊆ U := fun _ h => (s.ctx_iff.mp h).2.1

theorem act_ctx (q : s.Stage U) : s.act ∪ s.ctx U = A ∩ U := by
  ext i
  rw [mem_union,s.ctx_iff,mem_inter]
  have : i ∈ s.act → i ∈ A ∧ i ∈ U := fun h => ⟨s.act_sub h,q.lower (s.act_keep h)⟩
  tauto

theorem ctx_cover (q : s.Stage U) :
    s.X ∪ (s.ctx U ∪ s.flip.ctx U) = U := by
  rw [s.ctx_all q.upper,union_sdiff_of_subset (s.X_sub.trans q.lower)]

omit s in
def Drop (G : Graph (Fin n)) (t y a : Fin n) (A B C D : Finset (Fin n)) :=
  DSep (bar G (A ∪ B)) {t,y} {a} ((A ∪ B) ∪ (C ∪ D)) ∨
  ∃ F ⊆ B, DSep (under G A) {a} A C ∧
    (¬ ∃ i ∈ F, i ∈ ancestors (bar G A) C) ∧
    DSep (bar G (A ∪ F)) {a} B (C ∪ A) ∧
    DSep (bar G (A ∪ B)) {a} D (C ∪ (A ∪ B))

theorem drop (q : s.Stage U) (q' : s.Stage (insert a U)) (aa : a ∈ A) (na : a ∉ U) :
    Drop G t y a s.act s.flip.act (s.ctx U) (s.flip.ctx U) := by
  have av := s.av aa
  have nk : a ∉ s.keep := fun h => na (q.lower h)
  by_cases z : Zone G V t y a
  case neg =>
    left
    change DSep (bar G s.X) {t,y} {a} (s.X ∪ (s.ctx U ∪ s.flip.ctx U))
    rw [s.ctx_cover q]
    exact s.drop_inactive q q' av na z
  let F := s.flip.act \ ancestors G (s.ctx U)
  have ab : a ∉ B := disjoint_left.mp s.ab aa
  have iv : s.act ∪ s.ctx U ⊆ V := by rw [s.act_ctx q]; exact inter_subset_left.trans s.av
  have own (i) (ai : i ∈ A) (ni : i ∉ U) : i ∉ ancestors G (s.act ∪ s.ctx U) := by
    rw [s.act_ctx q]
    intro h
    obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    exact s.stage_own q ai ni (mem_inter.mp hj).1 (mem_inter.mp hj).2 p
  right
  refine ⟨F,sdiff_subset,?_,?_,?_,?_⟩
  · apply s.active_sep q q' aa na z (sub_under _ _) iv
      (fun h => nk (s.act_keep h)) _ Subset.rfl (Or.inr (fun _ => Subset.rfl))
    exact fun i ai ni h => own i ai ni (anc_sub (sub_under _ _) Subset.rfl h)
  · rintro ⟨i,hf,h⟩
    exact (mem_sdiff.mp hf).2 (anc_sub (sub_bar _ _) Subset.rfl h)
  · have sub : s.flip.act ∪ (s.ctx U ∪ s.act) ⊆ V := by
      rw [union_comm (s.ctx U)]
      exact union_subset (s.flip.act_sub.trans s.flip.av) iv
    apply s.active_sep q q' aa na z (sub_bar _ _) sub (fun h => ab (s.flip.act_sub h))
      _ subset_union_left (Or.inl subset_union_right)
    intro i ai ni h
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    have g := reach_mono (sub_bar _ _) p
    rcases mem_union.mp hv with b|c
    · have f : v ∈ F := by
        refine mem_sdiff.mpr ⟨b,?_⟩
        intro hv
        obtain ⟨j,hj,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp hv
        exact s.stage_own q ai ni (s.ctx_side hj) (s.ctx_sub hj) (g.trans r)
      rcases p.cases_tail with e|⟨_,_,e⟩
      · exact disjoint_left.mp s.ab ai (e.symm ▸ s.flip.act_sub b)
      exact bar_avoid e (mem_union_right _ f)
    rw [union_comm] at c
    exact own i ai ni ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,c,g⟩)
  · have eq : s.flip.ctx U ∪ (s.ctx U ∪ s.X) = U := by
      exact (show s.flip.ctx U ∪ (s.ctx U ∪ s.X) = s.X ∪ (s.ctx U ∪ s.flip.ctx U) by ac_rfl).trans (s.ctx_cover q)
    unfold X at eq
    apply s.active_sep q q' aa na z (sub_bar _ _) (by rw [eq]; exact q.upper)
      (fun h => ab (s.flip.ctx_side h)) _ subset_union_left (Or.inl (subset_union_left.trans subset_union_right))
    intro i ai ni h
    rw [eq] at h
    exact ni (s.stage_anc q (s.av ai) (ancestors_mono26 subset_union_right h))

end Plan

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

namespace Plan
variable {C D : Finset (Fin n)}

theorem dropC (h : Drop G t y a A B (C \ {a}) D) :
    D_1 2 n G (isolateRole (roles4 t y A B C D) 2 a) := by
  rw [isoC]
  rcases h with h|⟨F,f,h⟩
  · left
    simpa [Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,union_assoc] using h
  right
  refine ⟨F,show F ⊆ B from f,?_⟩
  have e : B \ F ∪ F = B := sdiff_union_of_subset f
  simpa [Crit.HoldsSets,Mut.graphSets,roleUnion,isolateSet,union_assoc,e] using h

theorem dropD (h : Drop G t y a B A (D \ {a}) C) :
    D_1 3 n G (isolateRole (roles4 t y A B C D) 3 a) := by
  rw [isoD]
  rcases h with h|⟨F,f,h⟩
  · left
    rw [union_comm B A,union_comm (D \ {a}) C] at h
    simpa [Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,union_assoc] using h
  right
  refine ⟨F,show F ⊆ A from f,?_⟩
  have e : A \ F ∪ F = A := sdiff_union_of_subset f
  simpa [Crit.HoldsSets,Mut.graphSets,roleUnion,isolateSet,union_assoc,e] using h

variable (s : Plan G V t y A B)
include s

theorem stage_step (q : s.Stage U) (ne : U ≠ s.keep) :
    ∃ a ∈ U, a ∉ s.keep ∧ s.Stage (U.erase a) := by
  have h : (U \ s.keep).Nonempty := by
    obtain ⟨i,hi,k⟩ := not_subset.mp (show ¬ U ⊆ s.keep from fun e => ne (Subset.antisymm e q.lower))
    exact ⟨_,mem_sdiff.mpr ⟨hi,k⟩⟩
  obtain ⟨r,rk⟩ := s.ac
  obtain ⟨a,ha,mx⟩ := exists_max_image _ r h
  obtain ⟨au,ak⟩ := mem_sdiff.mp ha
  refine ⟨a,au,ak,⟨fun i hi => mem_erase.mpr ⟨ne_of_mem_of_not_mem hi ak,q.lower hi⟩,
    (erase_subset _ _).trans q.upper,?_⟩⟩
  intro i iv ni j hj jk p
  by_cases e : i = a
  · subst i
    exact (reach_rank_strict rk p (ne_of_mem_erase hj).symm).not_ge
      (mx j (mem_sdiff.mpr ⟨mem_of_mem_erase hj,jk⟩))
  exact q.order i iv (fun h => ni (mem_erase.mpr ⟨e,h⟩)) j (mem_of_mem_erase hj) jk p

theorem ctx_erase (U : Finset (Fin n)) (a : Fin n) :
    s.ctx (U.erase a) = s.ctx U \ {a} := by
  ext i; rw [s.ctx_iff,mem_sdiff,s.ctx_iff,mem_erase,mem_singleton]
  tauto

theorem ctx_other (U : Finset (Fin n)) (aa : a ∈ B) :
    s.ctx (U.erase a) = s.ctx U := by
  ext i; rw [s.ctx_iff,s.ctx_iff,mem_erase]
  have : i ∈ A → i ≠ a := fun h => ne_of_mem_of_not_mem h (disjoint_right.mp s.ab aa)
  tauto

theorem stage_done (q : s.Stage U) :
    H_1 n G (roles4 t y s.act s.flip.act (s.ctx U) (s.flip.ctx U)) := by
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases ne : U = s.keep
    · rw [ne]; exact s.middle
    obtain ⟨a,au,nk,p⟩ := s.stage_step q ne
    have q' : s.Stage (insert a (U.erase a)) := by rwa [insert_erase au]
    have h := ih _ (erase_ssubset au) p
    rcases s.casesV (q.upper au) with aa|bb
    · have ca := s.ctx_iff.mpr ⟨aa,au,fun x => nk (s.act_keep x)⟩
      apply GraphCond.PrunedBy.step _ 2 a ca
      · apply dropC
        have e := s.drop p q' aa (notMem_erase _ _)
        rwa [s.ctx_erase,s.flip.ctx_other U aa] at e
      rw [remC]
      rwa [s.ctx_erase,s.flip.ctx_other U aa] at h
    have cb := s.flip.ctx_iff.mpr ⟨bb,au,fun x => nk (by rw [← s.flip_keep]; exact s.flip.act_keep x)⟩
    apply GraphCond.PrunedBy.step _ 3 a cb
    · apply dropD
      have e := s.flip.drop (s.stage_flip p) (s.stage_flip q') bb (notMem_erase _ _)
      rw [s.flip.ctx_erase,s.flip.flip.ctx_other U bb] at e
      exact e
    rw [remD]
    rwa [s.ctx_other U bb,s.flip.ctx_erase] at h

end Plan

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

namespace Plan
variable (s : Plan G V t y A B)
include s

theorem start : s.Stage V :=
  ⟨s.keep_sub,Subset.rfl,fun _ h n => (n h).elim⟩

theorem ctx_compl : A \ s.ctx V = s.act := by
  ext i
  rw [mem_sdiff,s.ctx_iff]
  have v : i ∈ A → i ∈ V := fun h => s.av h
  have a : i ∈ s.act → i ∈ A := fun h => s.act_sub h
  tauto

theorem solve (hr : Binding R t y) (a : R 2 = A) (b : R 3 = B) : Core26 n G R := by
  let Q := roles4 t y s.act s.flip.act (s.ctx V) (s.flip.ctx V)
  have hi : isolateSet (isolateSet R 0 (s.ctx V)) 1 (s.flip.ctx V) = Q := by
    funext i
    rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl
    · change R 0 = {t}; exact hr.treatment
    · change R 1 = {y}; exact hr.outcome
    · change R 2 \ s.ctx V = s.act; rw [a,s.ctx_compl]
    · change R 3 \ s.flip.ctx V = s.flip.act; rw [b,s.flip.ctx_compl]
    · rfl
    · rfl
  have rg : regroup ![[0],[1],[2],[3],[4],[5]] Q = Q := by
    funext i
    rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [regroup,roleUnion]
  have w : W_1.HoldsSets G Q := by
    have h := s.W1
    rw [← s.ctx_all (U := V) Subset.rfl] at h
    simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,Q,roles4,X] using h
  right
  refine ⟨s.ctx V,show s.ctx V ⊆ R 2 by rw [a]; exact s.ctx_side,
    s.flip.ctx V,show s.flip.ctx V ⊆ R 3 by rw [b]; exact s.flip.ctx_side,?_⟩
  dsimp only
  change W_1.HoldsSets G (isolateSet (isolateSet R 0 (s.ctx V)) 1 (s.flip.ctx V)) ∧
    H_1 n G (regroup ![[0],[1],[2],[3],[4],[5]]
      (isolateSet (isolateSet R 0 (s.ctx V)) 1 (s.flip.ctx V)))
  rw [hi,rg]
  exact ⟨w,s.stage_done s.start⟩

end Plan

end
end Nets26

/-- Necessity for arbitrary finite disjoint blocks, including empty ones. -/
theorem necessary : Formula.SetNecessary F H := by
  apply necessary_of_reduced
  intro n G hG R t y hr hv red
  have s : Nets26.Plan G (R 2 ∪ R 3) t y (R 2) (R 3) :=
    ⟨hG,R,hr,hv,red,Or.inl ⟨rfl,rfl⟩,rfl⟩
  exact s.solve hr rfl rfl


end Auxiliary26

-- Copied from the permitted set proof for shape 13.
namespace Auxiliary13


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

private theorem weighted_valid {states : ℕ} (hr : Binding R t y) (hv : ∀ d : ℕ, SetFormula.Valid G (fun _ => Fin d) (F.bindSets R) t y)
    (M : Model G (fun i => Fin states)) (g : Fin states → ℝ) (x : ∀ i, Fin states) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w y) * M.joint w) (insert t (R 2 ∪ R 3)) z / marg M.joint (insert t (R 2 ∪ R 3)) z))) =
      ∑ w, g (w y) * M.doJoint {t} x w := by
  classical
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have yu : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  have yn : y ∉ (insert t (R 2 ∪ R 3)) := by simp [yu, Ne.symm ty]
  have eq (v : Fin states) :
      (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
        (cond M.joint (R 3) ∅ z *
          (marg M.joint (insert y (insert t (R 2 ∪ R 3))) (Function.update z y v) /
            marg M.joint (insert t (R 2 ∪ R 3)) z))) =
      marg (M.doJoint {t} x) (insert y ∅) (Function.update x y v) := by
    have e := hv states M (Function.update x y v)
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
  have e := congrArg (fun f : Fin states → ℝ => ∑ v, g v * f v) (funext eq)
  rw [test_marginal (card := fun _ => states) _ _ _ (notMem_empty _) _,marg_empty] at e
  rw [← e]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := off _ _)]
  apply sum_congr rfl
  intro z _
  rw [← test_marginal (card := fun _ => states) M.joint y g yn z, sum_div, mul_sum, mul_sum]
  apply sum_congr rfl
  intro v _
  ring

private theorem test_transfer {states : ℕ} (hr : Binding R t y) (hv : ∀ d : ℕ, SetFormula.Valid G (fun _ => Fin d) (F.bindSets R) t y)
    (M : Model G (fun i => Fin states)) (g : Fin states → ℝ)
    (x : ∀ i, Fin states) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin states) → Fin states → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (D : Finset (Fin n))
    (hd : ∀ N : Model G (fun i => Fin states),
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
  let f (w : ∀ i, Fin states) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin states) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin states) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin states) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (insert t (R 2 ∪ R 3)) z
  let goal := if Disjoint H D then ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, f w i else 0
  have expn (s : ℝ) (w : ∀ i, Fin states) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin states) :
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
      ∃ N : Model G (fun i => Fin states), N.joint = P s ∧
        ∑ w, g (w y) * N.doJoint D x w = (1-s)^H.card * goal := by
    let N : Model G (fun i => Fin states) := {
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
  let numer (z : ∀ i, Fin states) (s : ℝ) :=
    marg (P s) (a ∪ d) z * (marg (P s) (b ∪ ∅) z * q z)
  let denom (z : ∀ i, Fin states) (s : ℝ) :=
    marg (P s) d z * (marg (P s) ∅ z * marg (P s) (insert t (a ∪ b)) z)
  have pol (S : Finset (Fin n)) (z : ∀ i, Fin states) :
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
    (hv : ∀ d : ℕ, SetFormula.Valid G (fun _ => Fin d) (F.bindSets R) t y)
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
    (hv : ∀ d : ℕ, SetFormula.Valid G (fun _ => Fin d) (F.bindSets R) t y)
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
    (hv : ∀ d : ℕ, SetFormula.Valid G (fun _ => Fin d) (F.bindSets R) t y)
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
theorem band_pure (hG : Acyclic G) (hr : Binding R t y)
    (hv : ∀ d : ℕ, SetFormula.Valid G (fun _ => Fin d) (F.bindSets R) t y)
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
    have k := tensor_reduction hG hr (fun d => hv (fun _ => d)) N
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
  have pure := band_pure hG hr (fun d => hv (fun _ => d)) ev hh ht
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
  rcases band_pure hG hr (fun d => hv (fun _ => d)) ev hh ht with d|d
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
    rcases band_pure hG hr (fun d => hv (fun _ => d)) v ah ht with d|d <;>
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


end Auxiliary13

-- Shape27-specific lemmas.
noncomputable section

open IdTheory.SetTools

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

section Averaging

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

def score27 (P : (∀ i, V i) → ℝ) (A B : Finset ι) (t y : ι)
    (z : ∀ i, V i) : ℝ :=
  cond P A ∅ z * (cond P B ∅ z *
    (cond P {t} (A ∪ B) z * cond P {y} (A ∪ {t}) z))

def sum27 (P : (∀ i, V i) → ℝ) (A B S : Finset ι) (t y : ι)
    (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off S x, score27 P A B t y z

def ratio27 (P : (∀ i, V i) → ℝ) (A B : Finset ι) (t y : ι)
    (x : ∀ i, V i) : ℝ :=
  sum27 P A B (A ∪ B) t y x / sum27 P A B (insert y (A ∪ B)) t y x

theorem chain_swap27 (M : Model G V) (c t : ι) (D : Finset ι) (z : ∀ i, V i) :
    cond M.joint {c} D z * cond M.joint {t} (insert c D) z =
      cond M.joint {t} D z * cond M.joint {c} (insert t D) z := by
  have h := condChain M {c} {t} D z
  have h' := condChain M {t} {c} D z
  rw [union_comm {c} {t}] at h'
  simpa only [singleton_union] using h.symm.trans h'

theorem score27_removeA_treatment (hG : Acyclic G) (M : Model G V)
    {A B : Finset ι} {c t y : ι} (ha : c ∉ A) (hb : c ∉ B)
    (ht : c ≠ t) (hy : c ≠ y)
    (hT : DSep G {t} {c} (A ∪ B))
    (h : DSep G {t} {c} A ∨ DSep G {y} {c} (A ∪ {t}))
    (z : ∀ i, V i) :
    (∑ u : V c, score27 M.joint (insert c A) B t y (Function.update z c u)) =
      score27 M.joint A B t y z := by
  have hdrop (w : ∀ i, V i) :
      cond M.joint {t} (insert c (A ∪ B)) w = cond M.joint {t} (A ∪ B) w := by
    simpa only [singleton_union] using markov hG M hT w
  have hbu (u : V c) := condEq M.joint (U := B) (W := ∅)
    (c := c) (by simp [hb]) z u
  have htu (u : V c) := condEq M.joint (U := {t}) (W := A ∪ B)
    (c := c) (by simp [ht,ha,hb]) z u
  have hp := eliminatePair M (A := A) (D := ∅) (Y := {y}) (E := A ∪ {t})
    (c := c) (by simp [ha]) (by simp [hy,ha,ht])
  have hh : (∀ w, cond M.joint {y} (insert c (A ∪ {t})) w =
        cond M.joint {y} (A ∪ {t}) w) ∨
      (∀ w, cond M.joint {c} (A ∪ ∅) w = cond M.joint {c} (A ∪ {t}) w) := by
    rcases h with h | h
    · right
      intro w
      simpa only [union_empty, union_comm A {t}] using (markov hG M h.symm w).symm
    · left
      intro w
      simpa only [singleton_union] using markov hG M h w
  unfold score27
  simp only [insert_union, hdrop, hbu, htu]
  have e (a b : ℝ) :
      a * (cond M.joint B ∅ z * (cond M.joint {t} (A ∪ B) z * b)) =
        (cond M.joint B ∅ z * cond M.joint {t} (A ∪ B) z) * (a * b) := by ring
  simp only [e, ← mul_sum]
  rw [hp hh z]

theorem score27_removeA_outcome (hG : Acyclic G) (M : Model G V)
    {A B : Finset ι} {c t y : ι} (ha : c ∉ A) (hb : c ∉ B)
    (ht : c ≠ t) (hy : c ≠ y)
    (hB : DSep G B {c} A) (hY : DSep G {y} {c} (A ∪ {t}))
    (z : ∀ i, V i) :
    (∑ u : V c, score27 M.joint (insert c A) B t y (Function.update z c u)) =
      score27 M.joint A B t y z := by
  have hdrop (w : ∀ i, V i) :
      cond M.joint {y} (insert c (A ∪ {t})) w = cond M.joint {y} (A ∪ {t}) w := by
    simpa only [singleton_union] using markov hG M hY w
  have hbu (u : V c) := condEq M.joint (U := B) (W := ∅)
    (c := c) (by simp [hb]) z u
  have hyu (u : V c) := condEq M.joint (U := {y}) (W := A ∪ {t})
    (c := c) (by simp [hy,ha,ht]) z u
  have hp := eliminatePair M (A := A) (D := ∅) (Y := {t}) (E := A ∪ B)
    (c := c) (by simp [ha]) (by simp [ht,ha,hb])
    (Or.inr (fun w => by
      simpa only [union_empty, union_comm B A] using (markov hG M hB.symm w).symm)) z
  unfold score27
  simp only [insert_union, hdrop, hbu, hyu]
  have e (a b : ℝ) :
      a * (cond M.joint B ∅ z * (b * cond M.joint {y} (A ∪ {t}) z)) =
        (a * b) * (cond M.joint B ∅ z * cond M.joint {y} (A ∪ {t}) z) := by ring
  simp only [e, ← sum_mul]
  rw [hp]

theorem score27_removeA_bayes (hG : Acyclic G) (M : Model G V)
    {A B : Finset ι} {c t y : ι} (ha : c ∉ A) (hb : c ∉ B)
    (ht : c ≠ t) (hy : c ≠ y)
    (hB : DSep G B {c} A) (hBT : DSep G B {c} (A ∪ {t}))
    (z : ∀ i, V i) :
    (∑ u : V c, score27 M.joint (insert c A) B t y (Function.update z c u)) =
      score27 M.joint A B t y z := by
  have hprior (w : ∀ i, V i) :
      cond M.joint {c} A w = cond M.joint {c} (A ∪ B) w := by
    simpa only [union_comm B A] using (markov hG M hB.symm w).symm
  have hpost (w : ∀ i, V i) :
      cond M.joint {c} (insert t (A ∪ B)) w = cond M.joint {c} (A ∪ {t}) w := by
    have he : B ∪ (A ∪ {t}) = insert t (A ∪ B) := by ext i; simp; tauto
    simpa only [he] using markov hG M hBT.symm w
  have hreweight (w : ∀ i, V i) :
      cond M.joint (insert c A) ∅ w * cond M.joint {t} (insert c (A ∪ B)) w =
        cond M.joint A ∅ w * cond M.joint {t} (A ∪ B) w *
          cond M.joint {c} (A ∪ {t}) w := by
    have hchain := condChain M A {c} ∅ w
    simp only [singleton_union, union_empty] at hchain
    rw [hchain, hprior, mul_assoc, chain_swap27, hpost, ← mul_assoc]
  have hbu (u : V c) := condEq M.joint (U := B) (W := ∅)
    (c := c) (by simp [hb]) z u
  have hau (u : V c) := condEq M.joint (U := A) (W := ∅)
    (c := c) (by simp [ha]) z u
  have htu (u : V c) := condEq M.joint (U := {t}) (W := A ∪ B)
    (c := c) (by simp [ht,ha,hb]) z u
  have hsum :
      (∑ u : V c, cond M.joint {c} (A ∪ {t}) (Function.update z c u) *
        cond M.joint {y} (insert c (A ∪ {t})) (Function.update z c u)) =
          cond M.joint {y} (A ∪ {t}) z := by
    have hp := eliminatePair M (A := ∅) (D := A ∪ {t}) (Y := {y})
      (E := A ∪ {t}) (c := c) (by simp [ha,ht]) (by simp [ha,ht,hy])
      (Or.inr (fun _ => by rw [empty_union])) z
    have hnorm : cond M.joint ∅ (A ∪ {t}) z = 1 := by
      simp only [cond, empty_union, div_self (massPos M _ _)]
    simpa only [insert_empty_eq, hnorm, one_mul] using hp
  have fact (w : ∀ i, V i) :
      score27 M.joint (insert c A) B t y w =
        (cond M.joint B ∅ w * (cond M.joint A ∅ w * cond M.joint {t} (A ∪ B) w)) *
          (cond M.joint {c} (A ∪ {t}) w * cond M.joint {y} (insert c (A ∪ {t})) w) := by
    unfold score27
    simp only [insert_union]
    calc
      _ = cond M.joint B ∅ w *
          ((cond M.joint (insert c A) ∅ w * cond M.joint {t} (insert c (A ∪ B)) w) *
            cond M.joint {y} (insert c (A ∪ {t})) w) := by ring
      _ = _ := by rw [hreweight]; ring
  simp only [fact, hbu, hau, htu, ← mul_sum]
  rw [hsum]
  unfold score27
  ring

theorem score27_removeA (hG : Acyclic G) (M : Model G V)
    {A B : Finset ι} {c t y : ι} (ha : c ∉ A) (hb : c ∉ B)
    (ht : c ≠ t) (hy : c ≠ y)
    (hd : (DSep G {t} {c} (A ∪ B) ∧ DSep G {t} {c} A) ∨
      (DSep G {t} {c} (A ∪ B) ∧ DSep G {y} {c} (A ∪ {t})) ∨
      (DSep G B {c} A ∧ DSep G {y} {c} (A ∪ {t})) ∨
      (DSep G B {c} A ∧ DSep G B {c} (A ∪ {t})))
    (z : ∀ i, V i) :
    (∑ u : V c, score27 M.joint (insert c A) B t y (Function.update z c u)) =
      score27 M.joint A B t y z := by
  rcases hd with ⟨hT,h⟩ | ⟨hT,h⟩ | ⟨hB,h⟩ | ⟨hB,h⟩
  · exact score27_removeA_treatment hG M ha hb ht hy hT (Or.inl h) z
  · exact score27_removeA_treatment hG M ha hb ht hy hT (Or.inr h) z
  · exact score27_removeA_outcome hG M ha hb ht hy hB h z
  · exact score27_removeA_bayes hG M ha hb ht hy hB h z

theorem score27_removeB (hG : Acyclic G) (M : Model G V)
    {A B : Finset ι} {c t y : ι} (ha : c ∉ A) (hb : c ∉ B)
    (ht : c ≠ t) (hy : c ≠ y)
    (hd : DSep G {t} {c} (A ∪ B) ∨ DSep G A {c} B)
    (z : ∀ i, V i) :
    (∑ u : V c, score27 M.joint A (insert c B) t y (Function.update z c u)) =
      score27 M.joint A B t y z := by
  have hp := eliminatePair M (A := B) (D := ∅) (Y := {t}) (E := A ∪ B)
    (c := c) (by simp [hb]) (by simp [ht,ha,hb])
  have hh : (∀ w, cond M.joint {t} (insert c (A ∪ B)) w =
        cond M.joint {t} (A ∪ B) w) ∨
      (∀ w, cond M.joint {c} (B ∪ ∅) w = cond M.joint {c} (A ∪ B) w) := by
    rcases hd with hd | hd
    · left; intro w; simpa only [singleton_union] using markov hG M hd w
    · right; intro w; simpa only [union_empty] using (markov hG M hd.symm w).symm
  have hau (u : V c) := condEq M.joint (U := A) (W := ∅)
    (c := c) (by simp [ha]) z u
  have hyu (u : V c) := condEq M.joint (U := {y}) (W := A ∪ {t})
    (c := c) (by simp [hy,ha,ht]) z u
  unfold score27
  simp only [union_insert, hau, hyu]
  have e (a b : ℝ) :
      cond M.joint A ∅ z * (a * (b * cond M.joint {y} (A ∪ {t}) z)) =
        (cond M.joint A ∅ z * cond M.joint {y} (A ∪ {t}) z) * (a * b) := by ring
  simp only [e, ← mul_sum]
  rw [hp hh z]

theorem sum27_removeA (hG : Acyclic G) (M : Model G V)
    {A B S : Finset ι} {c t y : ι} (ha : c ∉ A) (hb : c ∉ B)
    (ht : c ≠ t) (hy : c ≠ y) (hs : c ∉ S)
    (hd : (DSep G {t} {c} (A ∪ B) ∧ DSep G {t} {c} A) ∨
      (DSep G {t} {c} (A ∪ B) ∧ DSep G {y} {c} (A ∪ {t})) ∨
      (DSep G B {c} A ∧ DSep G {y} {c} (A ∪ {t})) ∨
      (DSep G B {c} A ∧ DSep G B {c} (A ∪ {t}))) (x : ∀ i, V i) :
    sum27 M.joint (insert c A) B (insert c S) t y x = sum27 M.joint A B S t y x := by
  unfold sum27
  rw [sum_off_insert hs]
  exact sum_congr rfl (fun z _ => score27_removeA hG M ha hb ht hy hd z)

theorem sum27_removeB (hG : Acyclic G) (M : Model G V)
    {A B S : Finset ι} {c t y : ι} (ha : c ∉ A) (hb : c ∉ B)
    (ht : c ≠ t) (hy : c ≠ y) (hs : c ∉ S)
    (hd : DSep G {t} {c} (A ∪ B) ∨ DSep G A {c} B) (x : ∀ i, V i) :
    sum27 M.joint A (insert c B) (insert c S) t y x = sum27 M.joint A B S t y x := by
  unfold sum27
  rw [sum_off_insert hs]
  exact sum_congr rfl (fun z _ => score27_removeB hG M ha hb ht hy hd z)

theorem ratio27_removeA (hG : Acyclic G) (M : Model G V)
    {A B : Finset ι} {c t y : ι} (ha : c ∉ A) (hb : c ∉ B)
    (ht : c ≠ t) (hy : c ≠ y)
    (hd : (DSep G {t} {c} (A ∪ B) ∧ DSep G {t} {c} A) ∨
      (DSep G {t} {c} (A ∪ B) ∧ DSep G {y} {c} (A ∪ {t})) ∨
      (DSep G B {c} A ∧ DSep G {y} {c} (A ∪ {t})) ∨
      (DSep G B {c} A ∧ DSep G B {c} (A ∪ {t}))) (x : ∀ i, V i) :
    ratio27 M.joint (insert c A) B t y x = ratio27 M.joint A B t y x := by
  unfold ratio27
  simp only [insert_union, insert_comm y c]
  rw [sum27_removeA hG M ha hb ht hy (by simp [ha,hb]) hd,
    sum27_removeA hG M ha hb ht hy (by simp [ha,hb,hy]) hd]

theorem ratio27_removeB (hG : Acyclic G) (M : Model G V)
    {A B : Finset ι} {c t y : ι} (ha : c ∉ A) (hb : c ∉ B)
    (ht : c ≠ t) (hy : c ≠ y)
    (hd : DSep G {t} {c} (A ∪ B) ∨ DSep G A {c} B) (x : ∀ i, V i) :
    ratio27 M.joint A (insert c B) t y x = ratio27 M.joint A B t y x := by
  unfold ratio27
  simp only [union_insert, insert_comm y c]
  rw [sum27_removeB hG M ha hb ht hy (by simp [ha,hb]) hd,
    sum27_removeB hG M ha hb ht hy (by simp [ha,hb,hy]) hd]

theorem eval_ratio27 {n : ℕ} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    (hr : Binding R t y) {V : Fin n → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {G : Graph (Fin n)}
    (M : Model G V) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = ratio27 M.joint (R 2) (R 3) t y x := by
  simp only [F, Formula.bindSets, SetFormula.eval, biUnion_insert, singleton_biUnion,
    biUnion_empty, hr.treatment, hr.outcome]
  simp only [union_comm ({t} : Finset (Fin n)) (R 2)]
  rfl

end Averaging


section Bindings

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem binding_removed {k n : ℕ} {R : Fin (k + 2) → Finset (Fin n)}
    {t y : Fin n} (hr : Binding R t y) (i : Fin k) (v : Fin n) :
    Binding (remove R i v) t y := by
  have hsub (j : Fin (k + 2)) : remove R i v j ⊆ R j := by
    by_cases h : j = i.succ.succ
    · subst j
      simpa only [remove, Function.update_self] using
        (sdiff_subset : R i.succ.succ \ {v} ⊆ R i.succ.succ)
    · simp [remove, Function.update_of_ne h]
  refine ⟨?_,?_,fun j l hjl => (hr.disjoint j l hjl).mono (hsub j) (hsub l)⟩
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.treatment]
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.outcome]

theorem binding_apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa [hr.treatment,hr.outcome] using hr.disjoint 0 1 (by decide)
  · simpa [hr.treatment] using hr.disjoint 0 2 (by decide)
  · simpa [hr.treatment] using hr.disjoint 0 3 (by decide)
  · simpa [hr.outcome] using hr.disjoint 1 2 (by decide)
  · simpa [hr.outcome] using hr.disjoint 1 3 (by decide)

theorem dropA_iff (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
      (DSep G {t} {v} ((R 2 \ {v}) ∪ R 3) ∧ DSep G {t} {v} (R 2 \ {v})) ∨
      (DSep G {t} {v} ((R 2 \ {v}) ∪ R 3) ∧ DSep G {y} {v} ((R 2 \ {v}) ∪ {t})) ∨
      (DSep G (R 3) {v} (R 2 \ {v}) ∧ DSep G {y} {v} ((R 2 \ {v}) ∪ {t})) ∨
      (DSep G (R 3) {v} (R 2 \ {v}) ∧ DSep G (R 3) {v} ((R 2 \ {v}) ∪ {t})) := by
  have h0 : isolateRole R 0 v 0 = {t} := (binding_removed hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (binding_removed hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = R 3 := by
    change Function.update R 2 (R 2 \ {v}) 3 = _
    simp
  have h4 : isolateRole R 0 v 4 = {v} := Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4, union_comm]

theorem dropB_iff (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
      DSep G {t} {v} (R 2 ∪ (R 3 \ {v})) ∨ DSep G (R 2) {v} (R 3 \ {v}) := by
  have h0 : isolateRole R 1 v 0 = {t} := (binding_removed hr 1 v).treatment
  have h1 : isolateRole R 1 v 1 = {y} := (binding_removed hr 1 v).outcome
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    simp
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

theorem removal_preserves (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hin : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    {V : Fin n → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_ratio27 hr, eval_ratio27 (binding_removed hr i v)]
  obtain ⟨_,htA,htB,hyA,hyB⟩ := binding_apart hr
  rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 from by decide) i with rfl|rfl
  · change ratio27 _ (R 2) (R 3) t y x =
      ratio27 _ (Function.update R 2 (R 2 \ {v}) 2)
        (Function.update R 2 (R 2 \ {v}) 3) t y x
    simp only [Function.update_self, Function.update_of_ne (show (3 : Fin 4) ≠ 2 by decide)]
    have he := ratio27_removeA hG M (A := R 2 \ {v}) (B := R 3)
      (by simp) (fun h => disjoint_left.mp (hr.disjoint 2 3 (by decide)) hin h)
      (ne_of_mem_of_not_mem hin htA) (ne_of_mem_of_not_mem hin hyA)
      ((dropA_iff hr v).mp hd) x
    rwa [← erase_eq, insert_erase (show v ∈ R 2 from hin), erase_eq] at he
  · change ratio27 _ (R 2) (R 3) t y x =
      ratio27 _ (Function.update R 3 (R 3 \ {v}) 2)
        (Function.update R 3 (R 3 \ {v}) 3) t y x
    simp only [Function.update_self, Function.update_of_ne (show (2 : Fin 4) ≠ 3 by decide)]
    have he := ratio27_removeB hG M (A := R 2) (B := R 3 \ {v})
      (fun h => disjoint_left.mp (hr.disjoint 3 2 (by decide)) hin h) (by simp)
      (ne_of_mem_of_not_mem hin htB) (ne_of_mem_of_not_mem hin hyB)
      ((dropB_iff hr v).mp hd) x
    rwa [← erase_eq, insert_erase (show v ∈ R 3 from hin), erase_eq] at he

theorem removal_valid (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hin : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    SetFormula.ValidAll G (F.bindSets (remove R i v)) t y := by
  intro card M x
  rw [← removal_preserves hG hr i v hin hd M x]
  exact hv card M x

def Reduced27 (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) : Prop :=
  ∀ i : Fin 2, ∀ v ∈ R i.succ.succ, ¬ (D i).HoldsSets G (isolateRole R i v)

def Core27 : GraphCond 4 :=
  GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] H_1)
    (GraphCond.or (GraphCond.viaWhole W_2 ![[0], [1], [2], []] H_2)
    (GraphCond.or (GraphCond.viaWhole W_3 ![[0], [1], [], []] H_3)
    (GraphCond.via 1 W_4 ![[0], [1], [2], [3], [4]] H_4))))

theorem necessary_of_reduced
    (core : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Reduced27 G R → Core27 n G R) :
    Formula.SetNecessary F H := by
  intro n G hG R t y hr hv
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases hd : ∃ (i : Fin 2) (v : Fin n), v ∈ R i.succ.succ ∧
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := hd
      apply GraphCond.Pruned.step R i v hin hd
      have lt : (remove R i v 2).card + (remove R i v 3).card < m := by
        have hc := card_erase_lt_of_mem hin
        rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 from by decide) i with rfl|rfl <;> simp [remove, ← erase_eq] at hc ⊢ <;> omega
      exact ih _ lt (remove R i v) (binding_removed hr i v)
        (removal_valid hG hr i v hin hd hv) rfl
    · apply GraphCond.Pruned.base
      apply core n G hG R t y hr hv
      exact fun i v hin he => hd ⟨i,v,hin,he⟩

end Bindings

section FirstStep

def formula26 : Formula (Fin 4) :=
  .div
    (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅)
      (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3})))))
    (.sum {1, 2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅)
      (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3})))))

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem regroup_identity27 (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  funext i
  rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 from by decide) i with
    rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]

theorem step1_preserves (hG : Acyclic G) (hr : Binding R t y)
    (hw : W_1.HoldsSets G R) {V : Fin n → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = (formula26.bindSets R).eval M.joint x := by
  have hs : DSep G {y} (R 3) (R 2 ∪ {t}) := by
    simpa [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment, hr.outcome,
      union_comm] using hw
  have he : R 3 ∪ (R 2 ∪ {t}) = insert t (R 2 ∪ R 3) := by
    ext i; simp; tauto
  have hdrop (z : ∀ i, V i) :
      cond M.joint {y} (insert t (R 2 ∪ R 3)) z =
        cond M.joint {y} (insert t (R 2)) z := by
    have hh := markov hG M hs z
    rw [he] at hh
    simpa only [union_comm (R 2) {t}, singleton_union] using hh
  simp only [F, formula26, Formula.bindSets, SetFormula.eval, biUnion_insert,
    singleton_biUnion, biUnion_empty, hr.treatment, hr.outcome, singleton_union]
  simp only [hdrop]

theorem step1_valid (hG : Acyclic G) (hr : Binding R t y)
    (hw : W_1.HoldsSets G R) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    SetFormula.ValidAll G (formula26.bindSets R) t y := by
  intro card M x
  rw [← step1_preserves hG hr hw M x]
  exact hv card M x

theorem core_of_step1_given
    (h26 : Formula.SetNecessary formula26 H_1) (hG : Acyclic G)
    (hr : Binding R t y) (hw : W_1.HoldsSets G R)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) : Core27 n G R := by
  right; left
  exact ⟨hw, by
    rw [regroup_identity27]
    exact h26 n G hG R t y hr (step1_valid hG hr hw hv)⟩

end FirstStep

section SetAveraging

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

theorem cond_off27 (P : (∀ i, V i) → ℝ) {S U D : Finset ι}
    (hd : Disjoint S (U ∪ D)) {x z : ∀ i, V i} (hz : z ∈ off S x) :
    cond P U D z = cond P U D x := by
  apply cond_congr
  intro i hi
  exact (mem_filter.mp hz).2 i (fun hs => disjoint_left.mp hd hs hi)

theorem sum_cond_set27 (M : Model G V) {S U D : Finset ι}
    (hd : Disjoint S (U ∪ D)) (x : ∀ i, V i) :
    (∑ z ∈ off S x, cond M.joint (S ∪ U) D z) = cond M.joint U D x := by
  have hden (z) (hz : z ∈ off S x) : marg M.joint D z = marg M.joint D x := by
    apply marg_congr
    intro i hi
    exact (mem_filter.mp hz).2 i (fun hs => disjoint_left.mp hd hs (mem_union_right _ hi))
  unfold cond
  simp only [union_assoc]
  calc
    _ = (∑ z ∈ off S x, marg M.joint (S ∪ (U ∪ D)) z) / marg M.joint D x := by
      rw [sum_div]
      exact sum_congr rfl (fun z hz => by rw [hden z hz])
    _ = _ := by rw [sumMargSet M.joint hd]

theorem total_set27 (M : Model G V) {S U D : Finset ι}
    (hd : Disjoint S (U ∪ D)) (x : ∀ i, V i) :
    (∑ z ∈ off S x, cond M.joint S D z * cond M.joint U (S ∪ D) z) =
      cond M.joint U D x := by
  simp only [← condChain M S U D]
  rw [union_comm U S]
  exact sum_cond_set27 M hd x

theorem sum27_outcome (M : Model G V) {A B : Finset ι} {t y : ι}
    (hy : y ∉ A ∪ B) (hyt : y ≠ t) (x : ∀ i, V i) :
    sum27 M.joint A B (insert y (A ∪ B)) t y x =
      ∑ z ∈ off (A ∪ B) x,
        cond M.joint A ∅ z * (cond M.joint B ∅ z * cond M.joint {t} (A ∪ B) z) := by
  unfold sum27
  rw [sum_off_insert hy]
  refine sum_congr rfl (fun z _ => ?_)
  have ha : y ∉ A := fun h => hy (mem_union_left _ h)
  have hb : y ∉ B := fun h => hy (mem_union_right _ h)
  have hmass : 0 < marg M.joint (A ∪ {t}) z := by
    simpa only [Model.doJoint_empty] using M.marg_doJoint_pos ∅ (A ∪ {t}) z
  simp only [score27, condEq M.joint (U := A) (W := ∅) (c := y) (by simpa using ha),
    condEq M.joint (U := B) (W := ∅) (c := y) (by simpa using hb),
    condEq M.joint (U := {t}) (W := A ∪ B) (c := y) (by simp [hyt,hy]),
    ← mul_sum, sum_cond_one M.joint (v := y) (C := A ∪ {t}) (by simp [ha,hyt]) z
      hmass, mul_one]

def adjustment27 (P : (∀ i, V i) → ℝ) (A : Finset ι) (t y : ι)
    (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off A x, cond P A ∅ z * cond P {y} (A ∪ {t}) z

theorem sum27_step2 (hG : Acyclic G) (M : Model G V)
    {A B : Finset ι} {t y : ι} (hab : Disjoint A B)
    (htA : t ∉ A) (htB : t ∉ B) (hyB : y ∉ B)
    (hw : DSep G {t} A B) (x : ∀ i, V i) :
    sum27 M.joint A B (A ∪ B) t y x =
      cond M.joint {t} ∅ x * adjustment27 M.joint A t y x := by
  have hdrop (z) : cond M.joint {t} (A ∪ B) z = cond M.joint {t} B z :=
    markov hG M hw z
  unfold sum27 adjustment27
  rw [splitSum hab]
  have he (z : ∀ i, V i) :
      (∑ w ∈ off B z, score27 M.joint A B t y w) =
        cond M.joint {t} ∅ z *
          (cond M.joint A ∅ z * cond M.joint {y} (A ∪ {t}) z) := by
    have hfactor (w) (hw : w ∈ off B z) :
        score27 M.joint A B t y w =
          (cond M.joint A ∅ z * cond M.joint {y} (A ∪ {t}) z) *
            (cond M.joint B ∅ w * cond M.joint {t} B w) := by
      unfold score27
      rw [hdrop, cond_off27 M.joint (U := A) (D := ∅) (by simpa using hab.symm) hw,
        cond_off27 M.joint (U := {y}) (D := A ∪ {t})
          (by simp [disjoint_union_right, hab.symm, htB, hyB]) hw]
      ring
    rw [sum_congr rfl hfactor, ← mul_sum]
    have h := total_set27 M (S := B) (U := {t}) (D := ∅) (by simp [htB]) z
    simp only [union_empty] at h
    rw [h]
    ring
  simp only [he]
  have hf (z) (hz : z ∈ off A x) :
      cond M.joint {t} ∅ z = cond M.joint {t} ∅ x :=
    cond_off27 M.joint (by simp [htA]) hz
  calc
    _ = ∑ z ∈ off A x, cond M.joint {t} ∅ x *
        (cond M.joint A ∅ z * cond M.joint {y} (A ∪ {t}) z) :=
      sum_congr rfl (fun z hz => by rw [hf z hz])
    _ = _ := (mul_sum ..).symm

theorem denominator27_step2 (hG : Acyclic G) (M : Model G V)
    {A B : Finset ι} {t y : ι} (hab : Disjoint A B)
    (htA : t ∉ A) (htB : t ∉ B) (hy : y ∉ A ∪ B) (hyt : y ≠ t)
    (hw : DSep G {t} A B) (x : ∀ i, V i) :
    sum27 M.joint A B (insert y (A ∪ B)) t y x = cond M.joint {t} ∅ x := by
  rw [sum27_outcome M hy hyt]
  rw [splitSum hab]
  have hdrop (z) : cond M.joint {t} (A ∪ B) z = cond M.joint {t} B z :=
    markov hG M hw z
  have inner (z : ∀ i, V i) :
      (∑ w ∈ off B z, cond M.joint A ∅ w *
        (cond M.joint B ∅ w * cond M.joint {t} (A ∪ B) w)) =
          cond M.joint A ∅ z * cond M.joint {t} ∅ z := by
    have hf (w) (hw : w ∈ off B z) : cond M.joint A ∅ w = cond M.joint A ∅ z :=
      cond_off27 M.joint (by simpa using hab.symm) hw
    calc
      _ = cond M.joint A ∅ z *
          ∑ w ∈ off B z, cond M.joint B ∅ w * cond M.joint {t} B w := by
        rw [mul_sum]; exact sum_congr rfl (fun w hw => by rw [hf w hw, hdrop])
      _ = _ := by
        have h := total_set27 M (S := B) (U := {t}) (D := ∅) (by simp [htB]) z
        simpa only [union_empty] using congrArg (cond M.joint A ∅ z * ·) h
  simp only [inner]
  have hf (z) (hz : z ∈ off A x) : cond M.joint {t} ∅ z = cond M.joint {t} ∅ x :=
    cond_off27 M.joint (by simp [htA]) hz
  calc
    _ = (∑ z ∈ off A x, cond M.joint A ∅ z) * cond M.joint {t} ∅ x := by
      rw [sum_mul]; exact sum_congr rfl (fun z hz => by rw [hf z hz])
    _ = _ := by
      have h := sum_cond_set27 M (S := A) (U := ∅) (D := ∅) (by simp) x
      have hnorm : cond M.joint ∅ ∅ x = 1 := by
        simp only [cond, empty_union, div_self (massPos M _ _)]
      simpa only [union_empty, hnorm, one_mul] using congrArg (· * cond M.joint {t} ∅ x) h

theorem ratio27_step2 (hG : Acyclic G) (M : Model G V)
    {A B : Finset ι} {t y : ι} (hab : Disjoint A B)
    (htA : t ∉ A) (htB : t ∉ B) (hy : y ∉ A ∪ B) (hyt : y ≠ t)
    (hw : DSep G {t} A B) (x : ∀ i, V i) :
    ratio27 M.joint A B t y x = adjustment27 M.joint A t y x := by
  unfold ratio27
  rw [sum27_step2 hG M hab htA htB (fun h => hy (mem_union_right _ h)) hw,
    denominator27_step2 hG M hab htA htB hy hyt hw]
  exact mul_div_cancel_left₀ _ (div_ne_zero (massPos M _ _) (massPos M _ _))

end SetAveraging

section SecondStep

def formula13 : Formula (Fin 4) :=
  .sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.prob 1 {0, 2, 3})))

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem binding_regroup_emptyB27 (hr : Binding R t y) :
    Binding (regroup ![[0], [1], [2], []] R) t y := by
  have hs (i : Fin 4) : regroup ![[0], [1], [2], []] R i ⊆ R i := by
    rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 from by decide) i with
      rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]
  refine ⟨?_, ?_, fun i j hn => (hr.disjoint i j hn).mono (hs i) (hs j)⟩
  · simpa [regroup, roleUnion] using hr.treatment
  · simpa [regroup, roleUnion] using hr.outcome

theorem eval_formula13_emptyB (hr : Binding R t y) (hb : R 3 = ∅)
    {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (x : ∀ i, V i) :
    (formula13.bindSets R).eval M.joint x = adjustment27 M.joint (R 2) t y x := by
  have hnorm (z : ∀ i, V i) : cond M.joint ∅ ∅ z = 1 := by
    simp only [cond, empty_union, div_self (massPos M _ _)]
  simp only [formula13, Formula.bindSets, SetFormula.eval, biUnion_insert,
    singleton_biUnion, biUnion_empty, hr.treatment, hr.outcome, hb, union_empty,
    hnorm, one_mul, union_comm ({t} : Finset (Fin n)) (R 2)]
  rfl

theorem step2_preserves (hG : Acyclic G) (hr : Binding R t y)
    (hw : W_2.HoldsSets G R) {V : Fin n → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x =
      (formula13.bindSets (regroup ![[0], [1], [2], []] R)).eval M.joint x := by
  have hs : DSep G {t} (R 2) (R 3) := by
    simpa [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment] using hw
  obtain ⟨_,htA,htB,hyA,hyB⟩ := binding_apart hr
  rw [eval_ratio27 hr, eval_formula13_emptyB (binding_regroup_emptyB27 hr)
    (by simp [regroup, roleUnion])]
  simpa [regroup, roleUnion] using
    ratio27_step2 hG M (hr.disjoint 2 3 (by decide)) htA htB
      (by simp [hyA,hyB]) (binding_apart hr).1.symm hs x

theorem core_of_step2_given
    (h13 : Formula.SetNecessary formula13 H_2) (hG : Acyclic G)
    (hr : Binding R t y) (hw : W_2.HoldsSets G R)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) : Core27 n G R := by
  right; right; left
  refine ⟨hw, h13 n G hG _ t y (binding_regroup_emptyB27 hr) ?_⟩
  intro card M x
  rw [← step2_preserves hG hr hw M x]
  exact hv card M x

end SecondStep

section ThirdStep

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

theorem prior_sum27 (M : Model G V) (S : Finset ι) (x : ∀ i, V i) :
    (∑ z ∈ off S x, cond M.joint S ∅ z) = 1 := by
  have h := sum_cond_set27 M (S := S) (U := ∅) (D := ∅) (by simp) x
  simpa only [union_empty, cond, div_self (massPos M _ _)] using h

theorem step3_weight27 (hG : Acyclic G) (M : Model G V)
    {A B : Finset ι} {t : ι} (hab : Disjoint A B) (htB : t ∉ B)
    (hw : DSep G A B ∅ ∨ DSep G {t} B A) (z : ∀ i, V i) :
    (∑ w ∈ off B z, cond M.joint B ∅ w * cond M.joint {t} (A ∪ B) w) =
      cond M.joint {t} A z := by
  rcases hw with hw | hw
  · have hprior (w) : cond M.joint B ∅ w = cond M.joint B A w := by
      simpa only [union_empty] using (markov hG M hw.symm w).symm
    simp only [hprior, union_comm A B]
    have h := total_set27 M (S := B) (U := {t}) (D := A)
      (by simp [disjoint_union_right, htB, hab.symm]) z
    exact h
  · have hdrop (w) : cond M.joint {t} (A ∪ B) w = cond M.joint {t} A w := by
      simpa only [union_comm B A] using markov hG M hw w
    have hf (w) (hw : w ∈ off B z) : cond M.joint {t} A w = cond M.joint {t} A z :=
      cond_off27 M.joint (by simp [disjoint_union_right, htB, hab.symm]) hw
    calc
      _ = (∑ w ∈ off B z, cond M.joint B ∅ w) * cond M.joint {t} A z := by
        rw [sum_mul]
        exact sum_congr rfl (fun w hw => by rw [hdrop, hf w hw])
      _ = _ := by rw [prior_sum27, one_mul]

theorem step3_average27 (hG : Acyclic G) (M : Model G V)
    {A B : Finset ι} {t : ι} (hab : Disjoint A B) (htB : t ∉ B)
    (hw : DSep G A B ∅ ∨ DSep G {t} B A) (Q : (∀ i, V i) → ℝ)
    (hQ : ∀ z w, w ∈ off B z → Q w = Q z) (x : ∀ i, V i) :
    (∑ z ∈ off (A ∪ B) x, cond M.joint A ∅ z *
      (cond M.joint B ∅ z * (cond M.joint {t} (A ∪ B) z * Q z))) =
        ∑ z ∈ off A x, cond M.joint A ∅ z * (cond M.joint {t} A z * Q z) := by
  rw [splitSum hab]
  refine sum_congr rfl (fun z _ => ?_)
  have hf (w) (hw : w ∈ off B z) : cond M.joint A ∅ w = cond M.joint A ∅ z :=
    cond_off27 M.joint (by simpa using hab.symm) hw
  calc
    _ = (cond M.joint A ∅ z * Q z) *
        ∑ w ∈ off B z, cond M.joint B ∅ w * cond M.joint {t} (A ∪ B) w := by
      rw [mul_sum]
      refine sum_congr rfl (fun w hw => ?_)
      rw [hf w hw, hQ z w hw]
      ring
    _ = _ := by rw [step3_weight27 hG M hab htB hw]; ring

theorem ratio27_step3 (hG : Acyclic G) (M : Model G V)
    {A B : Finset ι} {t y : ι} (hab : Disjoint A B)
    (htA : t ∉ A) (htB : t ∉ B) (hyA : y ∉ A) (hyB : y ∉ B) (hyt : y ≠ t)
    (hw : DSep G A B ∅ ∨ DSep G {t} B A) (x : ∀ i, V i) :
    ratio27 M.joint A B t y x = cond M.joint {y} {t} x := by
  have hnum : sum27 M.joint A B (A ∪ B) t y x = cond M.joint {t,y} ∅ x := by
    unfold sum27 score27
    rw [step3_average27 hG M hab htB hw _ (fun z w hw =>
      cond_off27 M.joint (by simp [disjoint_union_right, hab.symm, hyB, htB]) hw)]
    have hc (z : ∀ i, V i) :
        cond M.joint {t} A z * cond M.joint {y} (A ∪ {t}) z =
          cond M.joint {t,y} A z := by
      simpa only [singleton_union, union_comm A {t}, pair_comm y t] using
        (condChain M {t} {y} A z).symm
    simp only [hc]
    have h := total_set27 M (S := A) (U := {t,y}) (D := ∅)
      (by simp [htA,hyA]) x
    simpa only [union_empty] using h
  have hden : sum27 M.joint A B (insert y (A ∪ B)) t y x =
      cond M.joint {t} ∅ x := by
    rw [sum27_outcome M (by simp [hyA,hyB]) hyt]
    have h := step3_average27 hG M hab htB hw (fun _ => 1) (fun _ _ _ => rfl) x
    simp only [mul_one] at h
    rw [h]
    have h' := total_set27 M (S := A) (U := {t}) (D := ∅) (by simp [htA]) x
    simpa only [union_empty] using h'
  have hc : cond M.joint {t,y} ∅ x =
      cond M.joint {t} ∅ x * cond M.joint {y} {t} x := by
    simpa only [union_empty, singleton_union, pair_comm y t] using condChain M {t} {y} ∅ x
  unfold ratio27
  rw [hnum, hden, hc]
  exact mul_div_cancel_left₀ _ (div_ne_zero (massPos M _ _) (massPos M _ _))

end ThirdStep

section ThirdStepBinding

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem binding_regroup_emptyAB27 (hr : Binding R t y) :
    Binding (regroup ![[0], [1], [], []] R) t y := by
  have hs (i : Fin 4) : regroup ![[0], [1], [], []] R i ⊆ R i := by
    rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 from by decide) i with
      rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]
  refine ⟨?_, ?_, fun i j hn => (hr.disjoint i j hn).mono (hs i) (hs j)⟩
  · simpa [regroup, roleUnion] using hr.treatment
  · simpa [regroup, roleUnion] using hr.outcome

theorem step3_preserves (hG : Acyclic G) (hr : Binding R t y)
    (hw : W_3.HoldsSets G R) {V : Fin n → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x =
      (formula13.bindSets (regroup ![[0], [1], [], []] R)).eval M.joint x := by
  have hs : DSep G (R 2) (R 3) ∅ ∨ DSep G {t} (R 3) (R 2) := by
    simpa [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment] using hw
  obtain ⟨_,htA,htB,hyA,hyB⟩ := binding_apart hr
  rw [eval_ratio27 hr, ratio27_step3 hG M (hr.disjoint 2 3 (by decide))
    htA htB hyA hyB (binding_apart hr).1.symm hs]
  rw [eval_formula13_emptyB (binding_regroup_emptyAB27 hr) (by simp [regroup, roleUnion])]
  have hnorm : cond M.joint ∅ ∅ x = 1 := by
    simp only [cond, empty_union, div_self (massPos M _ _)]
  simp [regroup, roleUnion, adjustment27, off_empty, hnorm]

theorem core_of_step3_given
    (h13 : Formula.SetNecessary formula13 H_3) (hG : Acyclic G)
    (hr : Binding R t y) (hw : W_3.HoldsSets G R)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) : Core27 n G R := by
  right; right; right; left
  refine ⟨hw, h13 n G hG _ t y (binding_regroup_emptyAB27 hr) ?_⟩
  intro card M x
  rw [← step3_preserves hG hr hw M x]
  exact hv card M x

end ThirdStepBinding

section CompletedBranches

theorem formula26_necessary : Formula.SetNecessary formula26 H_1 :=
  Auxiliary26.necessary

theorem formula13_necessary_H2 : Formula.SetNecessary formula13 H_2 :=
  Auxiliary13.necessary

theorem formula13_necessary_H3 : Formula.SetNecessary formula13 H_3 :=
  Auxiliary13.necessary

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem core_of_step1 (hG : Acyclic G) (hr : Binding R t y)
    (hw : W_1.HoldsSets G R) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    Core27 n G R :=
  core_of_step1_given formula26_necessary hG hr hw hv

theorem core_of_step2 (hG : Acyclic G) (hr : Binding R t y)
    (hw : W_2.HoldsSets G R) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    Core27 n G R :=
  core_of_step2_given formula13_necessary_H2 hG hr hw hv

theorem core_of_step3 (hG : Acyclic G) (hr : Binding R t y)
    (hw : W_3.HoldsSets G R) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    Core27 n G R :=
  core_of_step3_given formula13_necessary_H3 hG hr hw hv

theorem necessary_when_step123 (hG : Acyclic G) (hr : Binding R t y)
    (hw : W_1.HoldsSets G R ∨ W_2.HoldsSets G R ∨ W_3.HoldsSets G R)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) : H n G R := by
  apply GraphCond.Pruned.base
  rcases hw with hw | hw | hw
  · exact core_of_step1 hG hr hw hv
  · exact core_of_step2 hG hr hw hv
  · exact core_of_step3 hG hr hw hv

/-- The remaining obligation: the case with no removal, no direct
criterion and none of the first three steps. -/
def Residual27 : Prop :=
  ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
    ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Reduced27 G R →
      ¬ C.HoldsSets G R → ¬ W_1.HoldsSets G R →
      ¬ W_2.HoldsSets G R → ¬ W_3.HoldsSets G R →
      GraphCond.via 1 W_4 ![[0], [1], [2], [3], [4]] H_4 n G R

/-- Once the residual graphical implication is proved, all remaining
assembly and the induction on the total size of the sets are complete. -/
theorem necessary_of_residual (hres : Residual27) : Formula.SetNecessary F H := by
  apply necessary_of_reduced
  intro n G hG R t y hr hv red
  by_cases hc : C.HoldsSets G R
  · exact Or.inl hc
  by_cases h1 : W_1.HoldsSets G R
  · exact core_of_step1 hG hr h1 hv
  by_cases h2 : W_2.HoldsSets G R
  · exact core_of_step2 hG hr h2 hv
  by_cases h3 : W_3.HoldsSets G R
  · exact core_of_step3 hG hr h3 hv
  exact Or.inr (Or.inr (Or.inr (Or.inr (hres n G hG R t y hr hv red hc h1 h2 h3))))

end CompletedBranches

section NormalizedTests27

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

/-- The denominator after the outcome has been summed out. -/
def denominator27 (P : (∀ i, V i) → ℝ) (A B : Finset ι) (t : ι)
    (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x,
    cond P A ∅ z * (cond P B ∅ z * cond P {t} (A ∪ B) z)

theorem denominator27_pos (M : Model G V) (A B : Finset ι) (t : ι)
    (x : ∀ i, V i) : 0 < denominator27 M.joint A B t x := by
  have hp (U D : Finset ι) (z : ∀ i, V i) : 0 < cond M.joint U D z :=
    div_pos (by simpa only [Model.doJoint_empty] using M.marg_doJoint_pos ∅ (U ∪ D) z)
      (by simpa only [Model.doJoint_empty] using M.marg_doJoint_pos ∅ D z)
  exact sum_pos' (fun z _ => (mul_pos (hp _ _ z) (mul_pos (hp _ _ z) (hp _ _ z))).le)
    ⟨x, by simp [off], mul_pos (hp _ _ x) (mul_pos (hp _ _ x) (hp _ _ x))⟩

/-- Reindex an assignment sum when changing a free coordinate. -/
theorem sum_off_update27 {c : ι} {S : Finset ι} (hc : c ∉ S)
    (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) (v : V c) :
    (∑ z ∈ off S (Function.update x c v), f z) =
      ∑ z ∈ off S x, f (Function.update z c v) := by
  symm
  apply sum_nbij' (fun z => Function.update z c v)
    (fun z => Function.update z c (x c))
  · intro z hz
    simp only [off, mem_filter, mem_univ, true_and] at hz ⊢
    intro i hi
    by_cases e : i = c
    · subst i; simp
    simp [Function.update_of_ne e, hz i hi]
  · intro z hz
    simp only [off, mem_filter, mem_univ, true_and] at hz ⊢
    intro i hi
    by_cases e : i = c
    · subst i; simp
    simpa [Function.update_of_ne e] using hz i hi
  · intro z hz
    have he := (mem_filter.mp hz).2 c hc
    simp [← he]
  · intro z hz
    have he := (mem_filter.mp hz).2 c hc
    rw [Function.update_self] at he
    simp [← he]
  · intro z _; rfl

theorem denominator27_update {c : ι} {A B : Finset ι} {t : ι}
    (hc : c ∉ insert t (A ∪ B)) (P : (∀ i, V i) → ℝ)
    (x : ∀ i, V i) (v : V c) :
    denominator27 P A B t (Function.update x c v) = denominator27 P A B t x := by
  have cu : c ∉ A ∪ B := fun h => hc (mem_insert_of_mem h)
  have ct : c ≠ t := fun e => hc (e ▸ mem_insert_self _ _)
  unfold denominator27
  rw [sum_off_update27 cu]
  apply sum_congr rfl
  intro z _
  rw [condEq P (U := A) (W := ∅) (by simp_all),
    condEq P (U := B) (W := ∅) (by simp_all),
    condEq P (U := {t}) (W := A ∪ B) (by simp_all)]

theorem weighted_margin27 (P : (∀ i, V i) → ℝ) {y : ι} {D : Finset ι}
    (hy : y ∉ D) (g : V y → ℝ) (z : ∀ i, V i) :
    (∑ v, g v * marg P (insert y D) (Function.update z y v)) =
      marg (fun w => g (w y) * P w) D z := by
  simp only [marg, sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  have he (v : V y) : (∀ i ∈ insert y D, w i = Function.update z y v i) ↔
      w y = v ∧ (∀ i ∈ D, w i = z i) := by
    simp only [forall_mem_insert, Function.update_self]
    exact and_congr_right fun _ => forall₂_congr fun i hi => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hy)]
  simp only [he, ite_and, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]

theorem weighted_cond27 (P : (∀ i, V i) → ℝ) {y : ι} {D : Finset ι}
    (hy : y ∉ D) (g : V y → ℝ) (z : ∀ i, V i) :
    (∑ v, g v * cond P {y} D (Function.update z y v)) =
      marg (fun w => g (w y) * P w) D z / marg P D z := by
  have den (v : V y) : marg P D (Function.update z y v) = marg P D z :=
    marg_congr _ _ (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi hy) _ _)
  simp only [cond, singleton_union, den, ← mul_div_assoc, ← sum_div]
  rw [weighted_margin27 P hy g z]

end NormalizedTests27

section ValidNormalizedTests27

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Validity is an identity of unnormalized scores, with positive denominator. -/
theorem valid_score_identity27 (hr : Binding R t y)
    (hv : SetFormula.Valid G V (F.bindSets R) t y) (M : Model G V) (x : ∀ i, V i) :
    sum27 M.joint (R 2) (R 3) (R 2 ∪ R 3) t y x =
      M.effect t y x * denominator27 M.joint (R 2) (R 3) t x := by
  have he := hv M x
  obtain ⟨hty,_,_,hyA,hyB⟩ := binding_apart hr
  rw [eval_ratio27 hr] at he
  unfold ratio27 at he
  rw [sum27_outcome M (by simp [hyA,hyB]) hty.symm] at he
  exact (div_eq_iff (denominator27_pos M _ _ _ x).ne').mp he

/-- A signed outcome may replace the outcome probability in the score identity. -/
theorem weighted_valid27 (hr : Binding R t y)
    (hv : SetFormula.Valid G V (F.bindSets R) t y)
    (M : Model G V) (g : V y → ℝ) (x : ∀ i, V i) :
    (∑ z ∈ off (R 2 ∪ R 3) x,
      cond M.joint (R 2) ∅ z * (cond M.joint (R 3) ∅ z *
        (cond M.joint {t} (R 2 ∪ R 3) z *
          (marg (fun w => g (w y) * M.joint w) (R 2 ∪ {t}) z /
            marg M.joint (R 2 ∪ {t}) z)))) =
      (∑ w, g (w y) * M.doJoint {t} x w) *
        denominator27 M.joint (R 2) (R 3) t x := by
  obtain ⟨ty,_,_,ya,yb⟩ := binding_apart hr
  have yu : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  have yn : y ∉ insert t (R 2 ∪ R 3) := by simp [yu, ty.symm]
  have eq (v : V y) := valid_score_identity27 hr hv M (Function.update x y v)
  have e := congrArg (fun f : V y → ℝ => ∑ v, g v * f v) (funext eq)
  simp only [denominator27_update yn] at e
  have action (v : V y) : M.doJoint {t} (Function.update x y v) = M.doJoint {t} x :=
    M.doJoint_congr {t} (by simp [Function.update_of_ne ty])
  simp only [Model.effect, action, ← mul_assoc, ← sum_mul] at e
  have signed : (∑ v, g v * marg (M.doJoint {t} x) {y} (Function.update x y v)) =
      ∑ w, g (w y) * M.doJoint {t} x w := by
    simpa only [insert_empty, marg_empty] using
      weighted_margin27 (M.doJoint {t} x) (D := ∅) (notMem_empty _) g x
  rw [signed] at e
  rw [← e]
  simp only [sum27, sum_off_update27 yu, mul_sum]
  rw [sum_comm (s := univ) (t := off _ _)]
  apply sum_congr rfl
  intro z _
  have cm (U D : Finset (Fin n)) (h : y ∉ U ∪ D) (v : V y) :
      cond M.joint U D (Function.update z y v) = cond M.joint U D z :=
    condEq M.joint h z v
  simp only [score27, cm (R 2) ∅ (by simp [ya]),
    cm (R 3) ∅ (by simp [yb]), cm {t} (R 2 ∪ R 3) (by simp [yu,ty.symm])]
  rw [← weighted_cond27 M.joint (by simp [ya,ty.symm]) g z]
  simp only [mul_sum]
  apply sum_congr rfl
  intro v _
  ring

/-- The denominator cancels from every centered signed-outcome test. -/
theorem weighted_zero27 (hr : Binding R t y)
    (hv : SetFormula.Valid G V (F.bindSets R) t y)
    (M : Model G V) (g : V y → ℝ) (x : ∀ i, V i)
    (hz : (∑ w, g (w y) * M.doJoint {t} x w) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x,
      cond M.joint (R 2) ∅ z * (cond M.joint (R 3) ∅ z *
        (cond M.joint {t} (R 2 ∪ R 3) z *
          (marg (fun w => g (w y) * M.joint w) (R 2 ∪ {t}) z /
            marg M.joint (R 2 ∪ {t}) z)))) = 0 := by
  rw [weighted_valid27 hr hv M g x, hz, zero_mul]

end ValidNormalizedTests27

section PerturbationTests27

open Auxiliary26.Nets26

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {R : Fin 4 → Finset (Fin n)}

/-- Extract a marked coefficient from centered outcome tests, extending
the identity from strictly positive tables along polynomial families. -/
theorem test_transfer27 (_hG : Acyclic G) (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ)
    (x : ∀ i, Fin (card i)) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (R 2 ∪ {t}) z = 0)

    (target : ∀ x S, Disjoint S ({t} : Finset (Fin n)) →
      ∑ w, g (w y) * M.doJoint {t} x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (cond M.joint {t} (R 2 ∪ R 3) z * (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (R 2 ∪ {t}) z /
        marg M.joint (R 2 ∪ {t}) z)))) =
      0 := by
  let D : Finset (Fin n) := {t}
  classical
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (R 2 ∪ {t}) z
  let goal : ℝ := 0
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) (R 2 ∪ {t}) z = (1-s)^H.card * q z := by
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
        ∀ x, (∑ w, g (w y) * N.doJoint {t} x w) = 0 := by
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
    intro x
    change (∑ w, g (w y) * N.doJoint D x w) = 0
    have ed (w) : N.doJoint D x w = M.doJoint D x w * ∏ i ∈ U, K s w i := by
      simp only [Model.doJoint,N,prod_mul_distrib]
      split
      · rfl
      · rw [zero_mul]
    simp only [ed,expn,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro J hJ
    have dj : Disjoint J D := disjoint_left.mpr fun _ hi =>
      (mem_sdiff.mp (mem_powerset.mp hJ hi)).2
    have h := congrArg ((1-s)^J.card * ·) (target x J dj)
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
    marg (P s) (a ∪ d) z * (marg (P s) (b ∪ ∅) z *
      (marg (P s) ({t} ∪ (a ∪ b)) z * q z))
  let denom (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) d z * (marg (P s) ∅ z *
      (marg (P s) (a ∪ b) z * marg (P s) (a ∪ {t}) z))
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
        (cond (P s) b ∅ z *
          (cond (P s) {t} (a ∪ b) z * (q z / marg (P s) (a ∪ {t}) z))) := by
    simp only [numer,denom,cond,div_mul_div_comm]
  have h : ∑ z ∈ off (a ∪ b) x, numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) (pol_mul (pol _ _) ⟨0,deg_const _ _⟩)))
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) (pol_mul (pol _ _) (pol _ _))))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le

      have eq := weighted_zero27 hr (hv card) N g x (he x)
      rw [e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [show goal = 0 from rfl,mul_zero,← eq,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [frac,signed]
      change _ = cond (P s) a d z * (cond (P s) b ∅ z *
        (cond (P s) {t} (a ∪ b) z * (_ / marg (P s) (a ∪ {t}) z)))
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (mul_pos (positive_margin _ _ _)
        (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)))
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [frac,ep] at h
  exact h


end PerturbationTests27

section NetworkTests27

open Auxiliary26.Nets26

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} {m : ℕ}

/-- A connected marked network gives a centered identity with precisely
A and T, rather than A and B, in the outcome conditioning set. -/
theorem network_identity27 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (R 2 ∪ {t}) t y)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ (R 2 ∪ {t}) → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0)

    (meet : Contact N)
    (silence : ∀ S ⊆ N.H, ∀ a ∈ S, a ∈ R 2 ∪ {t} → ∀ u,
      (∑ w, M.doJoint {t} u w * ∏ i ∈ S, K i w) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (cond M.joint {t} (R 2 ∪ R 3) z *
        (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (R 2 ∪ {t}) z /
          marg M.joint (R 2 ∪ {t}) z)))) =

      0 := by
  classical
  obtain ⟨ty,ta,_,ya',yb,ab⟩ := apart hr
  have ya : y ∉ (R 2 ∪ {t}) := by simp [ya',ty.symm]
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
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (R 2 ∪ {t}) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S
      (fun _ => True) trivial (fun sub ys => by
        by_contra hn
        exact ne (N.connected _ sub ys fun e he => by_contra fun n => hn ⟨e,he,trivial,n⟩))
    · intro i hi _ _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)

  have target (u : Scene n m) (S : Finset (Fin n)) (_ : Disjoint S ({t} : Finset (Fin n))) :
      ∑ w, g (w y) * (wide M).doJoint {t} u w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    by_cases h : S ⊆ N.H ∧ ∃ a ∈ S, a ∈ R 2 ∪ {t}
    · obtain ⟨sub,a,ha,aa⟩ := h
      exact tags_zero N M K S sub u (silence S sub a ha aa _)
    apply marked_zero hG ya N K S (· ≠ t) ty.symm _ _ _ (fun _ _ _ _ _ _ _ => mem_univ _)
    · intro i ni it ne j w
      have h : (∀ a ∈ ({t} : Finset (Fin n)), reverseBit w i j a = u a) ↔
          ∀ a ∈ ({t} : Finset (Fin n)), w a = u a :=
        forall₂_congr fun a ha => by
          rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ ({t} : Finset (Fin n)) by simp [ne]))]
      simp only [Model.doJoint,h,inv]
      split <;> rfl
    · intro sub ys
      by_contra hn
      exact h ⟨sub,meet S sub ys fun e he ne => by_contra fun n => hn ⟨e,he,ne,n⟩⟩
  have e := test_transfer27 hG hr hv (wide M) g z N.H L ll (marked_norm hG N M K norm)
    (fun i w v => marked_bound N bound i _) zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,marked_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) (R 2 ∪ {t}) u / marg (wide M).joint (R 2 ∪ {t}) u =
        marg (fun w => M.joint w * k w) (R 2 ∪ {t}) (core ∘ u) / marg M.joint (R 2 ∪ {t}) (core ∘ u) := by
    have h := wide_marg M (R 2 ∪ {t}) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  let r (S : Finset (Fin n)) : ℝ := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n
  have rp (S : Finset (Fin n)) : 0 < r S := by
    have hh : 0 < r S * marg M.joint S (core ∘ z) := by
      have hm := wide_marg M S z (fun _ => 1)
      simp only [mul_one] at hm
      rw [← hm]
      exact positive_margin _ _ _
    exact ((mul_pos_iff.mp hh).resolve_right (fun h => (positive_margin M S _).not_gt h.2)).1
  let c := r ({t} ∪ (R 2 ∪ R 3)) / r (R 2 ∪ R 3)
  have cp : 0 < c := div_pos (rp _) (rp _)
  have wc (u : Scene n m) : cond (wide M).joint {t} (R 2 ∪ R 3) u =
      c * cond M.joint {t} (R 2 ∪ R 3) (core ∘ u) := by
    have hm (S : Finset (Fin n)) : marg (wide M).joint S u = r S * marg M.joint S (core ∘ u) := by
      simpa only [mul_one] using wide_marg M S u (fun _ => 1)
    simp only [cond, hm, c, div_mul_div_comm]
  simp only [e',ratio,wc] at e
  let f (v : Fin n → Fin m) := cond M.joint {t} (R 2 ∪ R 3) v *
    (marg (fun w => M.joint w * k w) (R 2 ∪ {t}) v / marg M.joint (R 2 ∪ {t}) v)
  have eq : c * (∑ u ∈ off (R 2 ∪ R 3) z,
      cond (wide M).joint (R 2) ∅ u * (cond (wide M).joint (R 3) ∅ u * f (core ∘ u))) = 0 := by
    rw [mul_sum]
    convert e using 1
    apply sum_congr rfl
    intro u _
    dsimp [f]
    ring
  have ez := (mul_eq_zero.mp eq).resolve_left cp.ne'
  rw [projected_adjust M z ta ab f,zx] at ez
  exact ez


end NetworkTests27

section TensorTests27

open Auxiliary26.Nets26

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} {A B H : Finset (Fin n)}

/-- The marked expectation in the normalized score. -/
def lhsV27 (H A B : Finset (Fin n)) (t : Fin n) (P : Test G) : ℝ :=
  ∑ z ∈ off (A ∪ B) P.x, cond P.M.joint A ∅ z *
    (cond P.M.joint B ∅ z * (cond P.M.joint {t} (A ∪ B) z *
      (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) (A ∪ {t}) z /
        marg P.M.joint (A ∪ {t}) z)))

theorem pair_lhs27 (P Q : Test G) (H : Finset (Fin n)) :
    lhsV27 H A B t (pairTest P Q) = lhsV27 H A B t P * lhsV27 H A B t Q := by
  let f (U : Test G) (z : Vec n U.k) :=
    cond U.M.joint A ∅ z * (cond U.M.joint B ∅ z *
      (cond U.M.joint {t} (A ∪ B) z *
        (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) (A ∪ {t}) z / marg U.M.joint (A ∪ {t}) z)))
  have e (U : Test G) : lhsV27 H A B t U = marg (f U) (A ∪ B)ᶜ U.x := by
    unfold lhsV27 marg off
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
      marg (fun z => (pairTest P Q).M.joint z * ∏ i ∈ H, (pairTest P Q).K i z) (A ∪ {t}) w =
      marg (fun z => P.M.joint z * ∏ i ∈ H, P.K i z) (A ∪ {t}) (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) (A ∪ {t}) (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g (A ∪ {t}) w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib]
    ring
  have eq : f (pairTest P Q) = fun z => f P (fstV z) * f Q (sndV z) := by
    funext z
    simp only [f,cond,mv,mk,← div_mul_div_comm]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

/-- A centered row that kills every test of this marked expectation. -/
def Muted27 (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) : Prop :=
  ∀ P : Test G, Quiet P t a → lhsV27 H A B t P = 0

/-- Validity forces a connected outcome network to have a muted row.
Independent products allow each of its rows to be centered separately. -/
theorem muted_exists27 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (R 2 ∪ {t}) t y) (meet : Contact N) :
    ∃ a ∈ N.H ∩ (R 2 ∪ {t}), Muted27 G N.H (R 2) (R 3) t a := by
  by_contra non
  have hn (a) (ha : a ∈ N.H ∩ (R 2 ∪ {t})) : ¬ Muted27 G N.H (R 2) (R 3) t a :=
    fun h => non ⟨a,ha,h⟩
  let L := lhsV27 (G := G) N.H (R 2) (R 3) t
  let P : Test G := ⟨2, Binary.fair G, fun _ => 0, fun _ _ => 1,
    by intros; rfl, by intros; simp⟩
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ (R 2 ∪ {t})) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Quiet Q t a := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨P, ?_, by simp⟩
      have eq : L P = denominator27 P.M.joint (R 2) (R 3) t P.x := by
        simp only [L, P, lhsV27, prod_const_one, mul_one,
          div_self (positive_margin _ _ _).ne', denominator27]
      rw [eq]
      exact (denominator27_pos P.M _ _ _ _).ne'
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q, ?_, ?_⟩
      · unfold L
        rw [pair_lhs27]
        exact mul_ne_zero nu hQ
      intro i hi
      apply pair_quiet
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl
  exact nq (network_identity27 hG hr hv N Q.M Q.x Q.K Q.loc Q.bd
    (fun a ha h => (cq a (mem_inter.mpr ⟨ha,h⟩)).1) meet
    (fun S sub a ha h => (cq a (mem_inter.mpr ⟨sub ha,h⟩)).2 S ha))

end TensorTests27

section FurtherReductions27

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem ratio27_outcome_independent (hG : Acyclic G) (hr : Binding R t y)
    (hs : DSep G {y} (R 2) {t}) (M : Model G V) (x : ∀ i, V i) :
    ratio27 M.joint (R 2) (R 3) t y x = cond M.joint {y} {t} x := by
  obtain ⟨ty,ta,tb,ya,yb⟩ := binding_apart hr
  have point (z : ∀ i, V i) :
      cond M.joint {y} (R 2 ∪ {t}) z = cond M.joint {y} {t} z :=
    markov hG M hs z
  have num : sum27 M.joint (R 2) (R 3) (R 2 ∪ R 3) t y x =
      denominator27 M.joint (R 2) (R 3) t x * cond M.joint {y} {t} x := by
    unfold sum27 denominator27
    rw [sum_mul]
    apply sum_congr rfl
    intro z hz
    unfold score27
    rw [point z, cond_off27 M.joint (S := R 2 ∪ R 3) (U := {y}) (D := {t})
      (by simp [ya,yb,ta,tb]) hz]
    ring
  unfold ratio27
  rw [num, sum27_outcome M (by simp [ya,yb]) ty.symm]
  exact mul_div_cancel_left₀ _ (denominator27_pos M _ _ _ x).ne'

/-- If the outcome factor loses A, validity forces the direct criterion. -/
theorem criterion_of_outcome_independent27 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hs : DSep G (R 2) {y} {t}) : C.HoldsSets G R := by
  have back : DSep (under G {t}) {t} {y} ∅ := by
    apply noObsBias hG (binding_apart hr).1.symm
    intro M x
    have e := hv (fun _ => 2) M x
    rwa [eval_ratio27 hr, ratio27_outcome_independent hG hr hs.symm M x] at e
  apply Or.inl
  constructor
  · simpa [Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment, hr.outcome] using back
  · left
    simpa [Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment, hr.outcome] using hs

/-- Empty blocks are already covered by the completed steps. -/
theorem necessary_when_empty27 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (he : R 2 = ∅ ∨ R 3 = ∅) :
    H n G R := by
  apply necessary_when_step123 hG hr _ hv
  right; right
  have hs : DSep G (R 2) (R 3) ∅ := by
    rcases he with he | he
    · rw [he]; exact (sepEmpty G _ _).symm
    · rw [he]; exact sepEmpty G _ _
  left
  simpa [Crit.HoldsSets, Mut.graphSets, roleUnion] using hs

/-- Each remaining B variable is linked both to A and to treatment. -/
theorem reduced27_B_links (hr : Binding R t y) (red : Reduced27 G R)
    {v : Fin n} (hv : v ∈ R 3) :
    ¬ DSep G {t} {v} (R 2 ∪ (R 3 \ {v})) ∧
    ¬ DSep G (R 2) {v} (R 3 \ {v}) := by
  have h := red 1 v hv
  rw [dropB_iff hr v] at h
  exact not_or.mp h

/-- Each remaining A variable fails all four preservation alternatives. -/
theorem reduced27_A_links (hr : Binding R t y) (red : Reduced27 G R)
    {v : Fin n} (hv : v ∈ R 2) :
    (¬ DSep G {t} {v} (R 3 ∪ (R 2 \ {v})) ∨
      ¬ DSep G {t} {v} (R 2 \ {v})) ∧
    (¬ DSep G {t} {v} (R 3 ∪ (R 2 \ {v})) ∨
      ¬ DSep G {y} {v} ((R 2 \ {v}) ∪ {t})) ∧
    (¬ DSep G (R 3) {v} (R 2 \ {v}) ∨
      ¬ DSep G {y} {v} ((R 2 \ {v}) ∪ {t})) ∧
    (¬ DSep G (R 3) {v} (R 2 \ {v}) ∨
      ¬ DSep G (R 3) {v} ((R 2 \ {v}) ∪ {t})) := by
  have h := red 0 v hv
  rw [dropA_iff hr v] at h
  rw [union_comm (R 3) (R 2 \ {v})]
  tauto

/-- Every unresolved reduced binding has nonempty blocks and all five
observational connections used by the remaining witness argument. -/
theorem residual_obstructions27 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hc : ¬ C.HoldsSets G R) (h1 : ¬ W_1.HoldsSets G R)
    (h2 : ¬ W_2.HoldsSets G R) (h3 : ¬ W_3.HoldsSets G R) :
    (R 2).Nonempty ∧ (R 3).Nonempty ∧
    ¬ DSep G (R 2) {y} {t} ∧ ¬ DSep G {y} (R 3) (R 2 ∪ {t}) ∧
    ¬ DSep G {t} (R 2) (R 3) ∧ ¬ DSep G (R 2) (R 3) ∅ ∧
    ¬ DSep G {t} (R 3) (R 2) := by
  have nab : ¬ DSep G (R 2) (R 3) ∅ := by
    intro h
    apply h3
    left
    simpa [Crit.HoldsSets, Mut.graphSets, roleUnion] using h
  have na : (R 2).Nonempty := by
    by_contra h
    exact nab (by rw [not_nonempty_iff_eq_empty.mp h]; exact (sepEmpty G _ _).symm)
  have nb : (R 3).Nonempty := by
    by_contra h
    exact nab (by rw [not_nonempty_iff_eq_empty.mp h]; exact sepEmpty G _ _)
  refine ⟨na, nb, fun hs => hc (criterion_of_outcome_independent27 hG hr hv hs), ?_, ?_, nab, ?_⟩
  · intro hs
    apply h1
    simpa [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment, hr.outcome] using hs
  · intro hs
    apply h2
    simpa [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment] using hs
  · intro hs
    apply h3
    right
    simpa [Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment] using hs

end FurtherReductions27

section CutObstructions27

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem step3_forces_backdoor27 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hs : DSep G (R 2) (R 3) ∅ ∨ DSep G {t} (R 3) (R 2)) :
    DSep (under G {t}) {t} {y} ∅ := by
  obtain ⟨ty,ta,tb,ya,yb⟩ := binding_apart hr
  apply noObsBias hG ty.symm
  intro M x
  have e := hv (fun _ => 2) M x
  rwa [eval_ratio27 hr, ratio27_step3 hG M (hr.disjoint 2 3 (by decide))
    ta tb ya yb ty.symm hs] at e

/-- Every back-door path remaining after cutting into both blocks
is an obstruction to validity. -/
theorem cut_backdoor_absent27 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    DSep (under (bar G (R 2 ∪ R 3)) {t}) {t} {y} ∅ := by
  have sub : (bar G (R 2 ∪ R 3)).Sub G := by
    intro i j hj
    by_cases hi : i ∈ R 2 ∪ R 3
    · simp [bar,hi] at hj
    · simpa [bar,hi] using hj
  apply step3_forces_backdoor27 (acyclic_subgraph hG sub) hr
    (fun card => (hv card).anti sub)
  left
  exact Auxiliary26.sep_roots26 (hr.disjoint 2 3 (by decide))
    (fun i hi => by simp [bar,hi])

theorem cut_common_source_absent27 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (q : Fin n) :
    ¬ (Reaches (under (bar G (R 2 ∪ R 3)) {t}) q t ∧
       Reaches (under (bar G (R 2 ∪ R 3)) {t}) q y) := by
  rintro ⟨ht,hy⟩
  let J := under (bar G (R 2 ∪ R 3)) {t}
  exact not_sep_of_common_source J J (fun _ => Subset.rfl) t y ∅
    (notMem_empty _) (notMem_empty _) (by simp) q ht hy
    (cut_backdoor_absent27 hG hr hv)

/-- A fully isolated block is separated from every disjoint set. -/
theorem isolated_set_sep27 (G : Graph (Fin n)) (A X Z : Finset (Fin n))
    (ha : Disjoint A X) : DSep (under (bar G A) A) A X Z := by
  apply Auxiliary26.Nets26.sep_coloring (· ∈ A) (fun _ h => h)
    (fun _ h => fun e => disjoint_left.mp ha e h)
  intro c _ i hi _ j hj _
  have one (v : Fin n) (hv : v ∈ insert c ((under (bar G A) A) c)) :
      v ∈ A ↔ c ∈ A := by
    rcases mem_insert.mp hv with rfl | hv
    · rfl
    have nv : v ∉ A := (mem_sdiff.mp hv).2
    have nc : c ∉ A := by
      intro hc
      simpa [bar,hc] using (mem_sdiff.mp hv).1
    exact iff_of_false nv nc
  exact (one i hi).trans (one j hj).symm

/-- No unblocked back-door path can avoid the outcome-conditioning block. -/
theorem isolateA_backdoor_absent27 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    DSep (under (under (bar G (R 2)) (R 2)) {t}) {t} {y} ∅ := by
  let J := under (bar G (R 2)) (R 2)
  have sub : J.Sub G := by
    intro i j hj
    have h := (mem_sdiff.mp hj).1
    by_cases hi : i ∈ R 2
    · simp [bar,hi] at h
    · simpa [bar,hi] using h
  have sep : DSep J (R 2) {y} {t} :=
    isolated_set_sep27 G (R 2) {y} {t}
      (disjoint_singleton_right.mpr (binding_apart hr).2.2.2.1)
  apply noObsBias (acyclic_subgraph hG sub) (binding_apart hr).1.symm
  intro M x
  have e := hv (fun _ => 2) (M.lift sub) x
  rw [eval_ratio27 hr] at e
  change ratio27 M.joint (R 2) (R 3) t y x = M.effect t y x at e
  rwa [ratio27_outcome_independent (acyclic_subgraph hG sub) hr sep.symm M x] at e

end CutObstructions27

end


-- Adapted from SetShape52. The obstruction now uses a *fixed*
-- treatment value. The prior on A is unconditional, and the likelihood
-- normalizer is at most one. The pole argument below clears this
-- normalizer by moving the effect inside the sum as a subtraction.
namespace Back27
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
namespace Front
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section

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
theorem flipLaw (M : Net G) (t : Fin n) :
    ∃ N : Net G, ∀ S, mass N.joint S = marg M.joint S (flipAt t (nil _)) := by
  let N : Net G := {
    cpt := fun i z u => M.cpt i (flipAt t z) (if i = t then u else flipBit u)
    local_ := by
      intro i z w e
      have h : M.cpt i (flipAt t z) = M.cpt i (flipAt t w) :=
        M.local_ _ _ _ fun j hj => by simp [flipAt,e j hj]
      rw [h]
    pos := fun _ _ _ => M.pos _ _ _
    norm := by
      intro i z
      have h := M.norm i (flipAt t z)
      by_cases e : i = t
      · simpa [e] using h
      rw [Fin.sum_univ_two] at h ⊢
      simpa [e,flipBit,add_comm] using h }
  refine ⟨N,fun S => ?_⟩
  unfold mass marg
  rw [sum_filter,sum_filter]
  apply Fintype.sum_equiv (flipEquiv t)
  intro z
  have eq : flipEquiv t z = flipAt t z := rfl
  rw [eq]
  have same (i) : flipAt t z i = flipAt t (nil _) i ↔ z i = 0 := by
    by_cases e : i = t
    · simp [e,flipAt,nil]
    simp only [flipAt,e,ite_false,nil]
    exact (show Function.Involutive flipBit from flipBit_flipBit).injective.eq_iff
  split_ifs with h h' h'
  · rfl
  · exact (h' (fun i hi => (same i).mpr (h i hi))).elim
  · exact (h (fun i hi => (same i).mp (h' i hi))).elim
  · rfl

theorem differs (hg : Acyclic G) (ht : t ∉ Z) (hk : k ∈ Z)
    (h : ¬ DSep G {t} {k} (Z.erase k)) :
    ∃ M : Net G, cond M.joint {t} Z (nil _) ≠ marg M.joint {t} (nil _) := by
  by_contra! he
  have kt : k ≠ t := by rintro rfl; contradiction
  apply h
  apply distinguish hg ht hk (z := flipAt t (nil _)) (by simp [kt,flipAt,nil,flipBit])
  intro M
  obtain ⟨N,hn⟩ := flipLaw M t
  have e := he N
  unfold cond at e
  change mass N.joint _ / mass N.joint _ = mass N.joint _ at e
  rw [hn,hn,hn] at e
  rw [he M,cond,e]
  exact marg_congr _ _ (by simp [flipAt,nil])

end

end Front
open IdTheory.SetTools
-- Ancestral sets and moral separation, adapted from SetShape20.
section GraphFacts

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G H : Graph ι} {A X Y Z S : Finset ι} {i j : ι}

/- The two closures used in moralization stabilize after at most |ι| steps. -/
private lemma saturated (f : Finset ι → Finset ι) (hf : ∀ s, s ⊆ f s) (s : Finset ι) :
    f (f^[Fintype.card ι] s) ⊆ f^[Fintype.card ι] s := by
  have bound (k : ℕ) (hne : f (f^[k] s) ≠ f^[k] s) : k < (f (f^[k] s)).card := by
    induction k with
    | zero =>
      exact lt_of_le_of_lt (Nat.zero_le _) (card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm hne⟩))
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at hne ⊢
      have prev := ih (fun e => hne (by rw [e, e]))
      exact lt_of_le_of_lt prev (card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm hne⟩))
  by_cases h : f (f^[Fintype.card ι] s) = f^[Fintype.card ι] s
  · exact h.subset
  · exact ((card_le_univ _).not_gt (bound _ h)).elim

private lemma seed (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S := by
  unfold ancestors
  generalize Fintype.card ι = k
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ hi => mem_union_left _ (ih hi)

private lemma parentAnc (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S := by
  apply saturated (addParents G) (fun _ _ h => mem_union_left _ h) S
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

private lemma ancInd {P : ι → Prop} (start : ∀ i ∈ S, P i)
    (step : ∀ i j, P i → j ∈ G i → P j) : ∀ i ∈ ancestors G S, P i := by
  unfold ancestors
  generalize Fintype.card ι = k
  induction k with
  | zero => exact start
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with old | new
    · exact ih j old
    · obtain ⟨_, i, hi, hij⟩ := mem_filter.mp new
      exact step i j (ih i hi) hij

private lemma ancMono (hg : G.Sub H) (hs : X ⊆ Y) : ancestors G X ⊆ ancestors H Y :=
  fun _ hi => ancInd (G := G) (S := X) (P := fun i => i ∈ ancestors H Y)
    (fun _ h => seed H Y (hs h)) (fun i _ h e => parentAnc h (hg i e)) _ hi

omit [Fintype ι] in
private lemma cutSub (G : Graph ι) (X : Finset ι) : (bar G X).Sub G := by
  intro i
  unfold bar
  split <;> simp

private def reachSet (G : Graph ι) (A Z S : Finset ι) :=
  (addNeighbours G A Z)^[Fintype.card ι] S

private lemma reachStart (G : Graph ι) (A Z S : Finset ι) : S ⊆ reachSet G A Z S := by
  unfold reachSet
  generalize Fintype.card ι = k
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ hi => mem_union_left _ (ih hi)

private lemma reachStep (hi : i ∈ reachSet G A Z S) (hz : j ∉ Z) (e : moralAdj G A i j) :
    j ∈ reachSet G A Z S := by
  apply saturated (addNeighbours G A Z) (fun _ _ h => mem_union_left _ h) S
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hz, i, hi, e⟩)

private lemma reachInd {P : ι → Prop} (start : ∀ i ∈ S, P i)
    (step : ∀ i j, P i → j ∉ Z → moralAdj G A i j → P j) :
    ∀ i ∈ reachSet G A Z S, P i := by
  unfold reachSet
  generalize Fintype.card ι = k
  induction k with
  | zero => exact start
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with old | new
    · exact ih j old
    · obtain ⟨_, hz, i, hi, hij⟩ := mem_filter.mp new
      exact step i j (ih i hi) hz hij

private lemma dirShrink {U V W : Finset ι} (d : DSepDir G X Y Z) (hg : H.Sub G)
    (hu : U ⊆ X) (hv : V ⊆ Y) (hz : Z ⊆ W) (hw : W ⊆ X ∪ Y ∪ Z) :
    DSepDir H U V W := by
  have ha := ancMono hg (union_subset
    (show U ∪ V ⊆ X ∪ Y ∪ Z from fun k h =>
      mem_union_left _ ((mem_union.mp h).elim
        (fun e => mem_union_left _ (hu e)) (fun e => mem_union_right _ (hv e)))) hw)
  let R := reachSet G (ancestors G (X ∪ Y ∪ Z)) Z (X \ Z)
  apply disjoint_left.mpr
  intro k hk he
  have hr : k ∈ R := by
    refine reachInd (G := H) (A := ancestors H (U ∪ V ∪ W)) (Z := W)
      (S := U \ W) (P := fun l => l ∈ R) ?_ ?_ k hk
    · intro l hl
      obtain ⟨hl, hn⟩ := mem_sdiff.mp hl
      exact reachStart _ _ _ _ (mem_sdiff.mpr ⟨hu hl, fun h => hn (hz h)⟩)
    · rintro l m hl hm ⟨al, am, e⟩
      refine reachStep hl (fun h => hm (hz h)) ⟨ha al, ha am, ?_⟩
      rcases e with e | e | ⟨c, ac, p, q⟩
      · exact .inl (hg _ e)
      · exact .inr (.inl (hg _ e))
      · exact .inr (.inr ⟨c, ha ac, hg _ p, hg _ q⟩)
  obtain ⟨hy, hn⟩ := mem_sdiff.mp he
  exact disjoint_left.mp d hr (mem_sdiff.mpr ⟨hv hy, fun h => hn (hz h)⟩)

private lemma sepShrink {U V W : Finset ι} (d : DSep G X Y Z) (hg : H.Sub G)
    (hu : U ⊆ X) (hv : V ⊆ Y) (hz : Z ⊆ W) (hw : W ⊆ X ∪ Y ∪ Z) :
    DSep H U V W :=
  ⟨dirShrink d.1 hg hu hv hz hw,
    dirShrink d.2 hg hv hu hz (by rw [union_comm Y X]; exact hw)⟩

private lemma sepDelete (d : DSep G X Y Z) (hg : H.Sub G) : DSep H X Y Z :=
  sepShrink d hg Subset.rfl Subset.rfl Subset.rfl (fun _ h => mem_union_right _ h)
end GraphFacts
-- Sums over assignments and averages, adapted from SetShape28.
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {A B U X Y Z T S : Finset ι}
variable {f g : (∀ i, V i) → ℝ}

/- Sums and dependence on coordinates. -/
/-- Sum over all values on A, leaving the other coordinates fixed. -/
private def sm (A : Finset ι) (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) :=
  ∑ z ∈ off A x, f z

/-- Changing values within A cannot change the value of f. -/
private def Free (A : Finset ι) (f : (∀ i, V i) → ℝ) : Prop :=
  ∀ x z, (∀ i ∉ A, z i = x i) → f z = f x

private lemma sm_empty (f : (∀ i, V i) → ℝ) : sm ∅ f = f := by
  funext x
  simp [sm, off_empty]

private lemma sm_union (h : Disjoint A B) (f : (∀ i, V i) → ℝ) :
    sm (A ∪ B) f = sm A (sm B f) := by
  induction B using Finset.induction_on generalizing f with
  | empty => rw [union_empty, sm_empty]
  | @insert b B hb ih =>
    obtain ⟨ha, h⟩ := disjoint_insert_right.mp h
    rw [union_insert]
    funext x
    have e := congrFun (ih h (fun z => ∑ u : V b, f (Function.update z b u))) x
    simpa only [sm, sum_off_insert hb, sum_off_insert (show b ∉ A ∪ B by simp [ha, hb])]
      using e

private lemma sm_comm (h : Disjoint A B) (f : (∀ i, V i) → ℝ) :
    sm A (sm B f) = sm B (sm A f) := by
  rw [← sm_union h, union_comm, sm_union h.symm]

private lemma Free.sm {A B : Finset ι} (hf : Free A f) (h : Disjoint A B) :
    Free A (sm B f) := by
  induction B using Finset.induction_on generalizing f with
  | empty => rwa [sm_empty]
  | @insert b B hb ih =>
    obtain ⟨_, h⟩ := disjoint_insert_right.mp h
    have aux : Free A (fun z => ∑ u : V b, f (Function.update z b u)) := by
      intro x z e
      refine sum_congr rfl fun u _ => hf _ _ ?_
      intro i hi
      by_cases he : i = b
      · subst i; simp
      · simp only [Function.update_of_ne he, e i hi]
    intro x z e
    simpa only [sm, sum_off_insert hb] using ih aux h x z e

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
private lemma Free.mul (hf : Free A f) (hg : Free A g) : Free A (f * g) := by
  intro x z e
  simp only [Pi.mul_apply, hf x z e, hg x z e]

private lemma sm_mul (hf : Free A f) (g : (∀ i, V i) → ℝ) :
    sm A (f * g) = f * sm A g := by
  funext x
  simp only [sm, Pi.mul_apply, Finset.mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [hf x z (mem_filter.mp hz).2]

private lemma sm_marg (h : Disjoint A B) (f : (∀ i, V i) → ℝ) :
    sm A (marg f (A ∪ B)) = marg f B := by
  induction A using Finset.induction_on with
  | empty => rw [empty_union, sm_empty]
  | @insert a A ha ih =>
    obtain ⟨hb, h⟩ := disjoint_insert_left.mp h
    funext x
    rw [← ih h]
    simp only [sm, insert_union, sum_off_insert ha,
      sum_marg_insert f (show a ∉ A ∪ B by simp [ha, hb])]

/- Conditional kernels and their averages. -/
private def p (X Y U : Finset ι) (z : ∀ i, V i) : ℝ :=
  cond (M.doJoint X z) Y U z

private lemma p_obs (Y U : Finset ι) (z : ∀ i, V i) :
    p M ∅ Y U z = cond M.joint Y U z := by rw [p, M.doJoint_empty]

private lemma pf (hx : Disjoint A X) (hy : Disjoint A Y) (hu : Disjoint A U) :
    Free A (p M X Y U) := by
  intro x z e
  unfold p
  rw [M.doJoint_congr X (x0' := x) fun i hi => e i (disjoint_left.mp hx.symm hi)]
  apply cond_congr
  exact fun i hi => e i (disjoint_left.mp (disjoint_union_right.mpr ⟨hy,hu⟩).symm hi)

private lemma chain (X T Y U : Finset ι) :
    p M X T U * p M X Y (T ∪ U) = p M X (T ∪ Y) U := by
  funext x
  simp only [Pi.mul_apply, p, cond]
  rw [div_mul_div_comm, mul_comm (marg _ U x),
    mul_div_mul_left _ _ (M.marg_doJoint_pos X (T ∪ U) x).ne',
    union_left_comm Y T, union_assoc]

private lemma sm_p (hx : Disjoint A X) (hy : Disjoint A Y) (hu : Disjoint A U) :
    sm A (p M X (A ∪ Y) U) = p M X Y U := by
  funext x
  have h := congrFun (sm_marg (disjoint_union_right.mpr ⟨hy,hu⟩) (M.doJoint X x)) x
  simp only [p, cond, union_assoc, sm] at h ⊢
  rw [← h, Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  have e := (mem_filter.mp hz).2
  rw [M.doJoint_congr X (x0' := x) fun i hi => e i (disjoint_left.mp hx.symm hi),
    marg_congr _ U (z' := x) fun i hi => e i (disjoint_left.mp hu.symm hi)]

private lemma p_empty (X U : Finset ι) : p M X ∅ U = 1 := by
  funext z
  simp only [p, cond, empty_union, Pi.one_apply, div_self (M.marg_doJoint_pos X U z).ne']

private lemma sm_one (hx : Disjoint A X) (hu : Disjoint A U) :
    sm A (p M X A U) = 1 := by
  simpa only [union_empty, p_empty] using sm_p M hx (Y := ∅) (by simp) hu

private lemma total (hx : Disjoint A X) (hy : Disjoint A Y) (hu : Disjoint A U) :
    sm A (p M X A U * p M X Y (A ∪ U)) = p M X Y U := by
  rw [chain, sm_p M hx hy hu]

/-- Average f over A with observational weights P(A | U). -/
private def av (A U : Finset ι) (f : (∀ i, V i) → ℝ) := sm A (p M ∅ A U * f)

private lemma av_free (ha : Disjoint Z A) (hu : Disjoint Z U) (hf : Free Z f) :
    Free Z (av M A U f) :=
  ((pf M (by simp) ha hu).mul hf).sm ha

private lemma av_const (hu : Disjoint A U) (hf : Free A f) : av M A U f = f := by
  rw [av, mul_comm, sm_mul hf, sm_one M (by simp) hu, mul_one]

private lemma av_total (hy : Disjoint A Y) (hu : Disjoint A U) :
    av M A U (p M ∅ Y (A ∪ U)) = p M ∅ Y U :=
  total M (by simp) hy hu

private lemma av_mul (hf : Free A f) (U : Finset ι) (g : (∀ i, V i) → ℝ) :
    av M A U (f * g) = f * av M A U g := by
  rw [av, av, mul_left_comm, sm_mul hf]

private lemma av_split (hab : Disjoint A B) (hbu : Disjoint B U)
    (f : (∀ i, V i) → ℝ) :
    av M (A ∪ B) U f = av M A U (av M B (A ∪ U) f) := by
  unfold av
  rw [← sm_mul (pf M (by simp) hab.symm hbu), ← mul_assoc, chain, sm_union hab]

private lemma av_comm (hab : Disjoint A B) (hbu : Disjoint B U) (haz : Disjoint A Z)
    (f : (∀ i, V i) → ℝ) :
    av M A U (av M B Z f) = av M B Z (av M A U f) := by
  unfold av
  rw [← sm_mul (pf M (by simp) hab.symm hbu), ← sm_mul (pf M (by simp) hab haz),
    sm_comm hab, mul_left_comm]

omit [Fintype ι] in
private lemma du (h : Disjoint A B) (k : Disjoint A U) : Disjoint A (B ∪ U) :=
  disjoint_union_right.mpr ⟨h,k⟩

private structure Sep (T Y A B : Finset ι) : Prop where
  ty : Disjoint T Y
  ta : Disjoint T A
  tb : Disjoint T B
  ya : Disjoint Y A
  yb : Disjoint Y B
  ab : Disjoint A B

section Rules
variable (hG : Acyclic G)
include hG

private lemma obs (_hyz : Disjoint Y Z) (_hyu : Disjoint Y U) (_hzu : Disjoint Z U)
    (h : DSep G Y Z U) : p M ∅ Y (Z ∪ U) = p M ∅ Y U := by
  funext z
  simp only [p_obs]
  exact markov hG M h z

private lemma obs0 (hyz : Disjoint Y Z) (h : DSep G Y Z ∅) :
    p M ∅ Y Z = p M ∅ Y ∅ := by
  simpa only [union_empty] using obs M hG hyz (by simp) (by simp) h

omit hG in
private lemma tot0 (hy : Disjoint A Y) : av M A ∅ (p M ∅ Y A) = p M ∅ Y ∅ := by
  simpa only [union_empty] using av_total M hy (U := ∅) (by simp)

private lemma av_drop (hyz : Disjoint Y Z) (hyu : Disjoint Y U) (hzu : Disjoint Z U)
    (h : DSep G Y Z U) (f : (∀ i, V i) → ℝ) :
    av M Y (Z ∪ U) f = av M Y U f := by
  unfold av
  rw [obs M hG hyz hyu hzu h]

-- In either case, averaging the last factor removes S from its conditioning set.
private lemma average (hts : Disjoint T S) (hys : Disjoint Y S)
    (hta : Disjoint T A) (hya : Disjoint Y A) (hsa : Disjoint S A)
    (h : DSep G T S A ∨ DSep G Y S A) :
    av M S (T ∪ A) (p M ∅ Y (S ∪ A)) = p M ∅ Y A := by
  rcases h with h | h
  · rw [av_drop M hG hts.symm hsa hta h.symm, av_total M hys.symm hsa]
  · rw [obs M hG hys hya hsa h, av_const M (du hts.symm hsa)
      (pf M (by simp) hys.symm hsa)]

private def simple (T Y A : Finset ι) := av M A T (p M ∅ Y A)

-- First sum over B, so the coefficient of each copied treatment is explicit.
private def weight (T A B : Finset ι) := av M B ∅ (p M ∅ T (A ∪ B))

private lemma weight_marg (d : Sep T Y A B) (h : DSep G T A B) :
    weight M T A B = p M ∅ T ∅ := by
  rw [weight, obs M hG d.ta d.tb d.ab h, tot0 M d.tb.symm]

end Rules

end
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

private theorem reach_mono {n : ℕ} {G H : Graph (Fin n)} (h : G.Sub H)
    {s v : Fin n} (p : Reach G s v) : Reach H s v :=
  Relation.ReflTransGen.mono (fun _ j hj => h j hj) s v p

section Sets

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

private theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

private theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)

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
    {t y : Fin n} {A B S : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}


def Works (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  ∀ (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))) (z : ∀ i, Fin (card i)),
    (∑ x ∈ off (A ∪ B) z, cond M.joint A ∅ x * (cond M.joint B ∅ x *
      (cond M.joint {t} (A ∪ B) x * cond M.joint {y} (insert t A) x))) ≤ M.effect t y z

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
private theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

-- The families of ancestors of S are joined through shared nodes outside S.
private def Shut (G : Graph (Fin n)) (S : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ c ∈ ancestors G S, ∀ j ∈ G c, j ∉ S → (P j ↔ P c)
private def Link (G : Graph (Fin n)) (S : Finset (Fin n)) (u c : Fin n) :=
  ∀ P, Shut G S P → P u → P c
private def Touch (G : Graph (Fin n)) (S : Finset (Fin n)) (u v : Fin n) :=
  ∃ c, Link G S u c ∧ v ∈ insert c (G c)

variable {u c v p : Fin n}

private theorem Link.symm (h : Link G S u c) : Link G S c u := by
  intro P cl hc
  by_contra hn
  exact h (fun i => ¬ P i) (fun _ hl _ he ne => not_congr (cl _ hl _ he ne)) hn hc

private theorem Link.edge (_hu : u ∈ ancestors G S) :
    Shut G S (Link G S u) := by
  intro i hi j hj nj
  exact ⟨fun h P cl pu => (cl _ hi _ hj nj).mp (h P cl pu),
    fun h P cl pu => (cl _ hi _ hj nj).mpr (h P cl pu)⟩

private theorem Link.mem (h : Link G S u c) (hu : u ∈ ancestors G S) :
    c ∈ ancestors G S :=
  h (fun i => i ∈ ancestors G S)
    (fun _ hi _ hj _ => iff_of_true (ancestors_parent_closed _ _ hi hj) hi) hu

private theorem outside {a b : Fin n} (hb : b ∉ S) (h : Reach (under G S) a b) : a ∉ S := by
  rcases h.cases_head with rfl|⟨_,e,_⟩
  · exact hb
  · exact (mem_sdiff.mp e).2

-- A final input has a positive-length path to y with no internal node in S.
private def Last (G : Graph (Fin n)) (S : Finset (Fin n)) (y a : Fin n) :=
  ∃ i, a ∈ G i ∧ Reach (under G S) i y

private def Live (G : Graph (Fin n)) (S : Finset (Fin n)) (y u : Fin n) :=
  u ∈ ancestors G S ∧ Reach (under G S) u y

-- Failure of the first removal rule places v either on a final path
-- to Y or in a family linked to an ancestor of Y outside S.
private theorem covered (hy : y ∉ S) (hv : v ∈ S)
    (h : ¬ DSep G {y} {v} (S \ {v})) :
    Last G S y v ∨ ∃ u, Live G S y u ∧ Touch G S u v := by
  classical
  by_contra hn
  obtain ⟨nl,no⟩ := not_or.mp hn
  let Q (i) := ∃ u, Live G S y u ∧ Link G S u i
  let P (i) := i ∉ S ∧ (Reach (under G S) i y ∨ Q i)
  have edge : Shut G S Q := by
    intro c hc j hj nj
    exact exists_congr fun u => and_congr_right fun h => Link.edge h.1 c hc j hj nj
  have eq (c) (hc : c ∈ ancestors G S) (i) (hi : i ∈ insert c (G c)) (ni : i ∉ S \ {v}) :
      P i ↔ Q c := by
    by_cases h : i ∈ S
    · have e : i = v := by_contra fun ne => ni (mem_sdiff.mpr ⟨h,by simp [ne]⟩)
      exact iff_of_false (fun hp => hp.1 h) (fun ⟨u,hu,l⟩ => no ⟨u,hu,c,l,e ▸ hi⟩)
    have e : Q i ↔ Q c := by
      rcases mem_insert.mp hi with rfl|he
      · rfl
      exact edge c hc i he h
    rw [← e]
    have mi : i ∈ ancestors G S := (insert_subset hc (fun _ he =>
      ancestors_parent_closed G S hc he)) hi
    exact ⟨fun hp => hp.2.elim (fun p => ⟨i,⟨mi,p⟩,fun _ _ g => g⟩) id,
      fun q => ⟨h,.inr q⟩⟩
  apply h
  refine sep_coloring P (by intro i hi; rw [mem_singleton.mp hi]; exact ⟨hy,.inl .refl⟩)
    (by intro i hi; rw [mem_singleton.mp hi]; exact fun e => e.1 hv) ?_
  intro c hc i hi ni j hj nj
  by_cases l : c ∈ ancestors G S
  · exact (eq _ l i hi ni).trans (eq _ l j hj nj).symm
  have cy : Reach (under G S) c y := by
    rw [union_assoc,show ({v} : Finset (Fin n)) ∪ (S \ {v}) = S by rw [singleton_union,← erase_eq,insert_erase hv]] at hc
    obtain ⟨d,hd,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    rcases mem_union.mp hd with e|e
    · rw [mem_singleton.mp e] at p
      exact (reach_cut_last p).resolve_right l
    exact (l ((mem_ancestors_iff_reaches _ _ _).mpr ⟨d,e,p⟩)).elim
  have all (k) (hk : k ∈ insert c (G c)) (nk : k ∉ S \ {v}) : P k := by
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨outside hy cy,.inl cy⟩
    have ne : k ≠ v := fun a => nl ⟨c,a ▸ e,cy⟩
    have ks : k ∉ S := fun a => nk (mem_sdiff.mpr ⟨a,by simp [ne]⟩)
    exact ⟨ks,.inl (cy.head (mem_sdiff.mpr ⟨e,ks⟩))⟩
  exact iff_of_true (all i hi ni) (all j hj nj)

private theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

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


end Obstacles

section
variable {n : ℕ} {G : Graph (Fin n)}
    {t y a b u c p v : Fin n} {A B S Z : Finset (Fin n)}
-- Assign an integer cost to each local table entry. At small positive e
-- the probability of a configuration is comparable to e raised to its cost.
private abbrev State (n : ℕ) := Fin n → Fin 6
private abbrev Fee (n : ℕ) := Fin n → State n → Fin 6 → ℕ
private def totalFee (f : Fee n) (x : State n) := ∑ i, f i x (x i)

-- A minimizer for the conditioning event also realizes the specified
-- values of X. Thus the conditional has a positive lower bound independent
-- of e, even if the conditioning event has vanishing probability.
private def Best (f : Fee n) (X Z : Finset (Fin n)) (z : State n) :=
  ∃ w : State n, (∀ i ∈ X ∪ Z, w i = z i) ∧ ∀ x, (∀ i ∈ Z, x i = z i) → totalFee f w ≤ totalFee f x

private theorem cost_test (hv : Works G t y A B) (f : Fee n)
    (hloc : ∀ i x x', (∀ j ∈ G i, x j = x' j) → f i x = f i x')
    (hd : ∀ i x, f i x 0 = 0)
    (z : State n) (ha : Best f A ∅ z) (hb : Best f B ∅ z)
    (ht : Best f {t} (A ∪ B) z)
    (hy : Best f {y} (insert t A) z)
    (bad : ∀ x, x t = z t → x y = z y → (∀ i, i ≠ t → f i x (x i) = 0) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/6 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let b := L / N
  have bp : 0 < b := div_pos hl hn
  let e := min 1 ((b * (b * (b * b))) / N / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos bp (mul_pos bp (mul_pos bp bp))) hn))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*e < b*(b*(b*b)) := by
    rw [mul_comm, ← lt_div_iff₀ hn]
    exact (min_le_right _ _).trans_lt (half_lt_self (div_pos (mul_pos bp (mul_pos bp (mul_pos bp bp))) hn))
  let d (i : Fin n) (x : State n) := ∑ v, e ^ f i x v
  have dlo (i x) : 1 ≤ d i x := by
    have h := single_le_sum (s := univ) (f := fun v => e ^ f i x v)
      (fun v _ => pow_nonneg ep.le _) (mem_univ 0)
    simpa only [hd,pow_zero] using h
  have dhi (i x) : d i x ≤ 6 := by
    have h := sum_le_sum (s := univ) (fun v _ => pow_le_one₀ ep.le es (n := f i x v))
    simpa [d] using h
  have dp (i x) := zero_lt_one.trans_le (dlo i x)
  let M : Model G (fun _ => Fin 6) := {
    cpt := fun i x v => e ^ f i x v / d i x
    local_ := by intro i x x' h; simp only [d,hloc i x x' h]
    pos := fun i x v => div_pos (pow_pos ep _) (dp i x)
    norm := by intro i x; rw [← sum_div]; exact div_self (dp i x).ne'
  }
  have high (i x) : M.cpt i x (x i) ≤ e ^ f i x (x i) :=
    div_le_self (pow_nonneg ep.le _) (dlo i x)
  have upper (x) (S : Finset (Fin n)) :
      ∏ i ∈ S, M.cpt i x (x i) ≤ e ^ (∑ i ∈ S, f i x (x i)) := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod₀ (fun i _ => (M.pos _ _ _).le) fun i _ => high i x
  have lower (x) : e ^ totalFee f x * L ≤ M.joint x := by
    rw [show L = ∏ _i : Fin n, (1/6 : ℝ) by simp [L],totalFee,← prod_pow_eq_pow_sum,
      ← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => mul_nonneg (pow_nonneg ep.le _) (by norm_num)) ?_
    intro i _
    rw [← mul_div_assoc,mul_one]
    exact div_le_div₀ (pow_nonneg ep.le _) le_rfl (dp i x) (dhi i x)
  have up (z : State n) (P : State n → ℝ) (S : Finset (Fin n)) (c : ℝ) (cp : 0 ≤ c)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ c) : marg P S z ≤ N * c := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, c := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : State n, c := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => cp)
      _ = _ := by simp [N]
  have lo {z : State n} (X Z : Finset (Fin n)) (h : Best f X Z z) : b ≤ cond M.joint X Z z := by
    obtain ⟨w,hw,mn⟩ := h
    have hu : marg M.joint Z z ≤ N * e ^ totalFee f w := by
      apply up z _ _ _ (pow_nonneg ep.le _)
      intro x hx
      exact (upper x univ).trans (pow_le_pow_of_le_one ep.le es (mn x hx))
    have hw' : M.joint w ≤ marg M.joint (X ∪ Z) z := by
      rw [marg_eq_agree]
      exact single_le_sum (fun x _ => (joint_pos M x).le) (mem_agree.mpr hw)
    rw [cond,le_div_iff₀ (positive_margin M _ _)]
    apply (mul_le_mul_of_nonneg_left hu bp.le).trans
    rw [← mul_assoc,show b * N = L from div_mul_cancel₀ _ hn.ne',mul_comm]
    exact (lower w).trans hw'
  have u : M.effect t y z ≤ N*e := by
    apply up z _ _ _ ep.le
    intro x hx
    unfold Model.doJoint
    split
    next h =>
      apply (upper x _).trans
      have p : 1 ≤ ∑ i ∈ univ \ ({t} : Finset (Fin n)), f i x (x i) := by
        by_contra! hlt
        apply bad x (h _ (by simp)) (hx _ (by simp))
        intro i hi
        have le := single_le_sum (s := univ \ ({t} : Finset (Fin n)))
          (f := fun j => f j x (x j)) (fun _ _ => Nat.zero_le _) (show i ∈ _ by simp [hi])
        omega
      simpa only [pow_one] using pow_le_pow_of_le_one ep.le es p
    next => exact ep.le
  have nn (X Z) (w : State n) : 0 ≤ cond M.joint X Z w :=
    (div_pos (positive_margin M _ _) (positive_margin M _ _)).le

  have h := single_le_sum (s := off (A ∪ B) z) (f := fun x =>
      cond M.joint A ∅ x * (cond M.joint B ∅ x *
        (cond M.joint {t} (A ∪ B) x * cond M.joint {y} (insert t A) x)))
    (fun x _ => mul_nonneg (nn _ _ x) (mul_nonneg (nn _ _ x) (mul_nonneg (nn _ _ x) (nn _ _ x))))
    (show z ∈ _ by simp [off])
  exact (not_le_of_gt small) ((mul_le_mul (lo _ _ ha)
    (mul_le_mul (lo _ _ hb) (mul_le_mul (lo _ _ ht) (lo _ _ hy) bp.le (nn _ _ z))
      (mul_nonneg bp.le bp.le) (nn _ _ z))
    (mul_nonneg bp.le (mul_nonneg bp.le bp.le)) (nn _ _ z)).trans (h.trans ((hv _ M z).trans u)))

-- A collection of cost-zero rows forces choices throughout ancestral families.
private def Fits (G : Graph (Fin n)) (i : Fin n) (x w : State n) :=
  ∀ j ∈ insert i (G i), x j = w j

private theorem linkedChoice {x : State n} {Q : Fin n → Prop} {P : Fin 6 → Prop}
    (h : ∀ i ∈ ancestors G S, ∀ j ∈ insert i (G i), j ∉ S → (Q i ↔ P (x j)))
    (l : Link G S p c) (q : Q p) : Q c := by
  apply l Q _ q
  intro i hi j hj nj
  exact (h _ (ancestors_parent_closed _ _ hi hj) j (mem_insert_self _ _) nj).trans
    (h i hi j (mem_insert_of_mem hj) nj).symm

private theorem nonzeroAnc {x : State n}
    (init : ∀ i ∈ S, x i ≠ 0)
    (step : ∀ i, x i ≠ 0 → ∀ j ∈ G i, x j ≠ 0) :
    ∀ i ∈ ancestors G S, x i ≠ 0 :=
  back_prop G S _ init step

private theorem fourRows (hv : Works G t y A B)
    (z wa wb wd we : State n)
    (h₁ : ∀ i ∈ A ∪ ∅, wa i = z i) (h₂ : ∀ i ∈ B, wb i = z i)
    (h₃ : ∀ i ∈ insert t (A ∪ B), wd i = z i)
    (h₄ : ∀ i ∈ insert y (insert t A), we i = z i)
    (okD okE : Fin n → Prop)
    (badD : (∀ i, okD i) ∨ ∃ k, ∀ i, i ≠ k → okD i)
    (badE : (∀ i, okE i) ∨ ∃ k, ∀ i, i ≠ k → okE i)
    (fail : ∀ (x : State n) (H : Fin n → Prop),
      (∀ i, H i → x i ≠ 0 →
        Fits G i x wa ∨ Fits G i x wb ∨ (okD i ∧ Fits G i x wd) ∨ (okE i ∧ Fits G i x we)) →
      ((∀ i, H i) → (∀ i ∈ A ∪ B, x i = z i) → ∀ i, okD i) ∧
      ((∀ i, H i) → (∀ i ∈ insert t A, x i = z i) → ∀ i, okE i) ∧
      ((∀ i, i ≠ t → H i) → x t = z t → x y = z y → False)) : False := by
  classical
  let matchRow (i : Fin n) (x r : State n) (v : Fin 6) :=
    v = r i ∧ ∀ j ∈ G i, x j = r j
  let good (i : Fin n) (x : State n) (v : Fin 6) :=
    v = 0 ∨ matchRow i x wa v ∨ matchRow i x wb v ∨
      (okD i ∧ matchRow i x wd v) ∨ (okE i ∧ matchRow i x we v)
  let f : Fee n := fun i x v => if good i x v then 0 else 1
  have loc (i) (x x' : State n) (h : ∀ j ∈ G i, x j = x' j) : f i x = f i x' := by
    funext v
    have e (r : State n) : matchRow i x r v = matchRow i x' r v := by
      unfold matchRow
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h j hj])
    simp only [f,good,e]
  have zr (i x) : f i x (x i) = 0 ↔ good i x (x i) := by simp [f]
  have res (x : State n) := fail x (fun i => f i x (x i) = 0) (by
    intro i h ne
    have e (r) : matchRow i x r (x i) → Fits G i x r := by
      intro m j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact m.1
      exact m.2 _ hj
    exact (((zr i x).mp h).resolve_left ne).imp (e _) (Or.imp (e _)
      (Or.imp (And.imp_right (e _)) (And.imp_right (e _)))))
  have low (r x : State n) (Q : Fin n → Prop) (h : (∀ i, Q i) ∨ ∃ k, ∀ i, i ≠ k → Q i)
      (g : ∀ i, Q i → good i r (r i))
      (e : (∀ i, f i x (x i) = 0) → ∀ i, Q i) : totalFee f r ≤ totalFee f x := by
    by_cases a : ∀ i, Q i
    · have h0 : totalFee f r = 0 := sum_eq_zero fun i _ => (zr _ _).mpr (g i (a i))
      exact h0 ▸ Nat.zero_le _
    obtain ⟨k,hk⟩ := h.resolve_left a
    have l : totalFee f r = f k r (r k) :=
      sum_eq_single_of_mem k (mem_univ _) fun i _ ne => (zr _ _).mpr (g i (hk i ne))
    obtain ⟨j,hj⟩ := not_forall.mp (mt e a)
    rw [l]
    apply le_trans _ (single_le_sum (s := univ) (f := fun j => f j x (x j))
      (fun _ _ => Nat.zero_le _) (mem_univ j))
    have : f k r (r k) ≤ 1 := by unfold f; split <;> decide
    omega
  apply cost_test hv f loc (fun i x => ite_eq_left (Or.inl rfl : good i x 0)) z
    ⟨wa,h₁,fun x _ => low wa x (fun _ => True) (.inl fun _ => trivial)
      (fun _ _ => .inr (.inl ⟨rfl,fun _ _ => rfl⟩)) (fun _ _ => trivial)⟩
    ⟨wb,by simpa using h₂,fun x _ => low wb x (fun _ => True) (.inl fun _ => trivial)
      (fun _ _ => .inr (.inr (.inl ⟨rfl,fun _ _ => rfl⟩))) (fun _ _ => trivial)⟩
    ⟨wd,by simpa only [singleton_union] using h₃,fun x h => low wd x okD badD
      (fun _ hi => .inr (.inr (.inr (.inl ⟨hi,rfl,fun _ _ => rfl⟩)))) (fun eq => (res x).1 eq h)⟩
    ⟨we,by simpa only [singleton_union] using h₄,fun x h => low we x okE badE
      (fun _ hi => .inr (.inr (.inr (.inr ⟨hi,rfl,fun _ _ => rfl⟩)))) (fun eq => (res x).2.1 eq h)⟩
  exact fun x h k g => (res x).2.2 g h k
end

section
variable {n : ℕ} {G : Graph (Fin n)} {t y a b u c p v : Fin n} {A B S Z : Finset (Fin n)}

-- Two zero-cost configurations realize A and B separately. A third
-- realizes the treatment given both sets, and a fourth the outcome
-- given the copy and A. Each of the latter two may pay a single unit.
private theorem conflict (hv : Works G t y A B) (ty : t ≠ y) (ts : t ∉ A ∪ B)
    (ys : y ∉ A ∪ B) (ab : Disjoint A B)
    (path : Reach (under G (insert t A)) u y)
    (caseH : u ≠ t →
      Live G (A ∪ B) t p ∧ a ∈ A ∧ b ∈ B ∧
      Touch G (A ∪ B) p a ∧ Touch G (A ∪ B) p b ∧
      Link G (A ∪ B) p c ∧ Link G (insert t A) u c ∧
      c ∈ ancestors G (insert t A) ∧
      (t ∈ insert c (G c) ∨ Reach (under G (A ∪ B)) c t)) : False := by
  classical
  let S := A ∪ B
  let Z := insert t A
  have ta : t ∉ A := fun h => ts (mem_union_left _ h)
  have tb : t ∉ B := fun h => ts (mem_union_right _ h)
  have ya : y ∉ A := fun h => ys (mem_union_left _ h)
  have yb : y ∉ B := fun h => ys (mem_union_right _ h)
  let wa : State n := fun i => if i ∈ B then 5 else 1
  let wb : State n := fun i => if i ∈ B then 1 else 2
  let wd : State n := fun i => if i ∈ S then 1 else 3
  let we : State n := fun i => if i ∈ A then 1 else if i = t then 3 else 4
  let z : State n := fun i => if i = t then 3 else if i = y then 4 else 1
  let w := z
  have wz (i) (hi : i ∈ S) : w i = 1 := by
    simp [w,z,ne_of_mem_of_not_mem hi ts,ne_of_mem_of_not_mem hi ys]
  have wt : w t = 3 := by simp [w,z]
  have zt : z t = 3 := by simp [z]
  have zy : z y = 4 := by simp [z,ty.symm]
  let ok (j i : Fin n) := u = t ∨ i ≠ j
  refine fourRows hv w wa wb wd we ?_ ?_ ?_ ?_ (ok c) (ok u)
    (.inr ⟨c,fun _ h => .inr h⟩) (.inr ⟨u,fun _ h => .inr h⟩) ?_
  · rw [union_empty]
    intro i hi
    rw [wz i (mem_union_left _ hi)]
    simp [wa,disjoint_left.mp ab hi]
  · intro i hi
    rw [wz i (mem_union_right _ hi)]
    simp [wb,hi]
  ·
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · rw [wt]; exact ite_eq_right ts
    · rw [wz i h]; exact ite_eq_left h
  ·
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · simp [we,w,z,ya,Ne.symm ty]
    rcases mem_insert.mp h with rfl|h
    · simp [we,wt,ta]
    · rw [wz i (mem_union_left _ h)]; exact ite_eq_left h
  intro x H rows
  let FA (i) := Fits G i x wa
  let FB (i) := Fits G i x wb
  let FD (i) := ok c i ∧ Fits G i x wd
  let FE (i) := ok u i ∧ Fits G i x we
  have nonzero (h : ∀ i, H i) (K : Finset (Fin n)) (init : ∀ i ∈ K, x i ≠ 0) :=
    nonzeroAnc (G := G) init (by
      intro i ne j hj
      have e : j ∈ insert i (G i) := mem_insert_of_mem hj
      rcases rows i (h i) ne with r|r|r|r
      · rw [r j e]; unfold wa; split <;> decide
      · rw [r j e]; unfold wb; split <;> decide
      · rw [r.2 j e]; unfold wd; split <;> decide
      · rw [r.2 j e]; unfold we; split_ifs <;> decide)
  have cols (i j) (e : j ∈ insert i (G i)) (nj : j ∉ S) :
      (FA i → x j = 1) ∧ (FB i → x j = 2) ∧ (FD i → x j = 3) ∧
        (FE i → x j = 3 ∨ x j = 4) := by
    have nb : j ∉ B := fun h => nj (mem_union_right _ h)
    have na : j ∉ A := fun h => nj (mem_union_left _ h)
    refine ⟨fun h => (h j e).trans (ite_eq_right nb),fun h => (h j e).trans (ite_eq_right nb),
      fun h => (h.2 j e).trans (ite_eq_right nj),fun h => ?_⟩
    rw [h.2 j e]; simp [we,na]; exact em _
  -- In the ancestors of Z the fourth choice is recognizable outside Z.
  have fourth (h : ∀ i, H i) (nz : ∀ i ∈ ancestors G Z, x i ≠ 0)
      (i) (hi : i ∈ ancestors G Z) (j) (e : j ∈ insert i (G i)) (nj : j ∉ Z) :
      FE i ↔ x j = 4 := by
    have na : j ∉ A := fun g => nj (mem_insert_of_mem g)
    have nt : j ≠ t := by rintro rfl; exact nj (mem_insert_self _ _)
    refine ⟨fun g => by rw [g.2 j e]; simp [we,na,nt],fun eq => ?_⟩
    rcases rows i (h i) (nz i hi) with r|r|r|r
    · rw [r j e] at eq; unfold wa at eq; split at eq <;> contradiction
    · rw [r j e] at eq; unfold wb at eq; split at eq <;> contradiction
    · rw [r.2 j e] at eq; unfold wd at eq; split at eq <;> contradiction
    exact r
  have block (ut : u ≠ t) (h : ∀ i, H i) (nz : ∀ i ∈ ancestors G Z, x i ≠ 0)
      (l : Link G Z u c) (f : FE c) : False := by
    have g := linkedChoice (Q := FE) (P := fun v => v = 4) (fourth h nz) l.symm f
    exact (g.1.resolve_left ut) rfl
  refine ⟨?_,?_,?_⟩
  · intro h hx k
    by_cases ut : u = t
    · exact .inl ut
    obtain ⟨live,ha,hb,⟨d,ld,ed⟩,⟨f,lf,ef⟩,lc,lu,_,_⟩ := caseH ut
    have nz := nonzero h S (fun i hi => by rw [hx i hi,wz i hi]; decide)
    have any (i) (hi : i ∈ ancestors G S) : FA i ∨ FB i ∨ FD i ∨ FE i :=
      rows i (h i) (nz i hi)
    have col (i) (hi : i ∈ ancestors G S) (j) (e : j ∈ insert i (G i)) (nj : j ∉ S) :
        (FA i ↔ x j = 1) ∧ (FB i ↔ x j = 2) := by
      obtain ⟨e1,e2,e3,e4⟩ := cols i j e nj
      rcases any i hi with r|r|r|r
      · have := e1 r; exact ⟨iff_of_true r this, ⟨e2,by omega⟩⟩
      · have := e2 r; exact ⟨⟨e1,by omega⟩,iff_of_true r this⟩
      · have := e3 r; exact ⟨⟨e1,by omega⟩,⟨e2,by omega⟩⟩
      · have := e4 r; exact ⟨⟨e1,by omega⟩,⟨e2,by omega⟩⟩
    exfalso
    rcases any c (lc.mem live.1) with r|r|r|r
    · have g := linkedChoice (Q := FA) (P := fun v => v = 1)
        (fun i hi j e nj => (col i hi j e nj).1) (show Link G S c f from
          fun P hh => (lf P hh) ∘ (lc.symm P hh)) r
      have hh := g b ef
      rw [hx b (mem_union_right _ hb),wz b (mem_union_right _ hb)] at hh
      simp [wa,hb] at hh
    · have g := linkedChoice (Q := FB) (P := fun v => v = 2)
        (fun i hi j e nj => (col i hi j e nj).2) (show Link G S c d from
          fun P hh => (ld P hh) ∘ (lc.symm P hh)) r
      have hh := g a ed
      rw [hx a (mem_union_left _ ha),wz a (mem_union_left _ ha)] at hh
      simp [wb,disjoint_left.mp ab ha] at hh
    · exact (r.1.resolve_left ut) rfl
    by_cases ht : t ∈ ancestors G S
    · apply block ut h _ lu r
      apply back_prop
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · exact nz _ ht
        exact nz _ (seed_mem_ancestors _ _ (mem_union_left _ hi))
      · intro i hi j hj
        exact nonzero h {i} (by simpa) j
          (ancestors_parent_closed _ _ (seed_mem_ancestors _ _ (mem_singleton_self _)) hj)
    have col4 (i) (hi : i ∈ ancestors G S) (j) (e : j ∈ insert i (G i)) (nj : j ∉ S) :
        FE i ↔ x j = 4 := by
      have nt : j ≠ t := ne_of_mem_of_not_mem
        ((insert_subset hi (fun _ hp => ancestors_parent_closed G _ hi hp)) e) ht
      have na : j ∉ A := fun hh => nj (mem_union_left _ hh)
      obtain ⟨e1,e2,e3,_⟩ := cols i j e nj
      refine ⟨fun g => by rw [g.2 j e]; simp [we,nt,na],fun eq => ?_⟩
      rcases any _ hi with g|g|g|g
      · have := e1 g; omega
      · have := e2 g; omega
      · have := e3 g; omega
      exact g
    have g := linkedChoice (Q := FE) (P := fun v => v = 4) col4
      (show Link G S c f from fun P hh => (lf P hh) ∘ (lc.symm P hh)) r
    have hh := g.2 b ef
    rw [hx b (mem_union_right _ hb),wz b (mem_union_right _ hb)] at hh
    simp [we,disjoint_right.mp ab hb,ne_of_mem_of_not_mem hb tb] at hh
  · intro h hx k
    by_cases ut : u = t
    · exact .inl ut
    obtain ⟨_,_,_,_,_,_,lu,hc,ec⟩ := caseH ut
    have nz := nonzero h Z (by
      intro i hi; rw [hx i hi]
      rcases mem_insert.mp hi with rfl|hi
      · rw [wt]; decide
      · rw [wz i (mem_union_left _ hi)]; decide)
    exfalso
    have seen : ∃ j ∈ insert c (G c), j ∉ B ∧ (x j = 3 ∨ x j = 4) := by
      have tt := (hx t (mem_insert_self _ _)).trans wt
      rcases ec with ec|ec
      · exact ⟨t,ec,tb,.inl tt⟩
      have tagged : ∀ i ∈ ancestors (under G S) {t}, i ∉ B ∧ (x i = 3 ∨ x i = 4) := by
        apply back_prop
        · intro i hi; rw [mem_singleton.mp hi]; exact ⟨tb,.inl tt⟩
        intro i hi j hj
        obtain ⟨e,ns⟩ := mem_sdiff.mp hj
        refine ⟨fun hh => ns (mem_union_right _ hh),?_⟩
        obtain ⟨_,_,g3,g4⟩ := cols i j (mem_insert_of_mem e) ns
        have self := mem_insert_self i (G i)
        rcases rows i (h i) (by rcases hi.2 with v|v <;> rw [v] <;> decide) with r|r|r|r
        · have g := r i self; simp [wa,hi.1] at g; rcases hi.2 with v|v <;> omega
        · have g := r i self; simp [wb,hi.1] at g; rcases hi.2 with v|v <;> omega
        · exact .inl (g3 r)
        · exact g4 r
      exact ⟨c,mem_insert_self _ _,tagged c ((mem_ancestors_singleton_iff _ _ _).mpr ec)⟩
    obtain ⟨j,ej,nj,xj⟩ := seen
    rcases rows c (h c) (nz c hc) with r|r|r|r
    · have g := r j ej; simp [wa,nj] at g; omega
    · have g := r j ej; simp [wb,nj] at g; omega
    · exact (r.1.resolve_left ut) rfl
    exact block ut h nz lu r
  · intro h xt xy
    have tag (i) (hi : x i = 4) : FE i := by
      have it : i ≠ t := by rintro rfl; rw [xt,wt] at hi; contradiction
      rcases rows i (h i it) (by rw [hi]; decide) with r|r|r|r
      · rw [r _ (mem_insert_self _ _)] at hi; unfold wa at hi; split at hi <;> contradiction
      · rw [r _ (mem_insert_self _ _)] at hi; unfold wb at hi; split at hi <;> contradiction
      · rw [r.2 _ (mem_insert_self _ _)] at hi; unfold wd at hi; split at hi <;> contradiction
      exact r
    have all : ∀ i ∈ ancestors (under G (insert t A)) {y}, x i = 4 := by
      apply back_prop
      · simpa using xy.trans zy
      intro i hi j hj
      have g := (tag i hi).2 j (mem_insert_of_mem (mem_sdiff.mp hj).1)
      have nj := not_or.mp (mt mem_insert.mpr (mem_sdiff.mp hj).2)
      simpa [we,nj.1,nj.2] using g
    have xu := all u ((mem_ancestors_singleton_iff _ _ _).mpr path)
    have ut : u ≠ t := by rintro rfl; rw [xt,wt] at xu; contradiction
    exact ((tag u xu).1.resolve_left ut) rfl
end

section
variable {n : ℕ} {G : Graph (Fin n)} {t y a b u c p v : Fin n} {A B S Z : Finset (Fin n)}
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

private theorem Link.trans (h : Link G S u c) (k : Link G S c p) : Link G S u p :=
  fun P cl => (k P cl) ∘ (h P cl)

private theorem follow {i j : Fin n} (q : Reach (under G S) i j)
    (hj : j ∈ ancestors G S) : Link G S i j := by
  induction q with
  | refl => exact fun _ _ e => e
  | @tail v w q e ih =>
    obtain ⟨g,ne⟩ := mem_sdiff.mp e
    exact (ih (ancestors_parent_closed _ _ hj g)).trans (fun _ cl => (cl w hj v g ne).mp)

private theorem splitLive (hg : Acyclic G) (hv : Works G t y A B)
    (ty : t ≠ y) (ts : t ∉ A ∪ B) (ys : y ∉ A ∪ B) (ab : Disjoint A B)
    (bad : ¬ DSep (under G {t}) {t} {y} A)
    (live : Live G (A ∪ B) t p) (ha : a ∈ A) (hb : b ∈ B)
    (la : Touch G (A ∪ B) p a) (lb : Touch G (A ∪ B) p b) : False := by
  have ta : t ∉ A := fun h => ts (mem_union_left _ h)
  have yz : y ∉ insert t A := by simp [ty.symm,show y ∉ A from fun h => ys (mem_union_left _ h)]
  rcases covered (G := under G {t}) yz (mem_insert_self _ _) (by
      rw [← erase_eq,erase_insert ta]; exact fun d => bad d.symm) with
    ⟨i,e,q⟩|⟨u,⟨hu,uy⟩,d,l,ed⟩
  · exact ((mem_sdiff.mp e).2 (mem_singleton_self _)).elim
  have path : Reach (under G (insert t A)) u y :=
    reach_mono (fun _ _ h => mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩) uy
  have l : Link G (insert t A) u d := by
    intro P cl
    exact l P (fun c hc i e hi => cl _ (ancMono (sub_under _ _) Subset.rfl hc) _ (mem_sdiff.mp e).1 hi)
  have hu : u ∈ ancestors G (insert t A) := ancMono (sub_under _ _) Subset.rfl hu
  have ed : t ∈ insert d (G d) := insert_subset_insert _ (sub_under _ _ _) ed
  have hd := l.mem hu
  by_cases hs : t ∈ ancestors G (A ∪ B)
  · have ds : d ∈ ancestors G (A ∪ B) := by
      obtain ⟨j,hj,h⟩ := anc_iff_reaches.mp hd
      rcases mem_insert.mp hj with rfl|hj
      · obtain ⟨v,hv',g⟩ := anc_iff_reaches.mp hs
        exact anc_iff_reaches.mpr ⟨v,hv',h.trans g⟩
      exact anc_iff_reaches.mpr ⟨j,mem_union_left _ hj,h⟩
    have td : Link G (A ∪ B) t d := by
      rcases mem_insert.mp ed with e|e
      · rw [e]; exact fun _ _ g => g
      exact fun _ cl => (cl _ ds _ e ts).mp
    exact conflict hv ty ts ys ab path fun _ =>
      ⟨live,ha,hb,la,lb,(follow live.2 hs).trans td,l,hd,.inl ed⟩
  have dt : t = d := by
    rcases mem_insert.mp ed with e|e
    · exact e
    obtain ⟨j,hj,h⟩ := anc_iff_reaches.mp hd
    rcases mem_insert.mp hj with rfl|hj
    · exact (mem_parent_no_reverse hg e h).elim
    exact (hs (anc_iff_reaches.mpr ⟨j,mem_union_left _ hj,h.head e⟩)).elim
  subst d
  have pt : Reach (under G (insert t A)) p t := by
    obtain ⟨rank,r⟩ := hg
    have q := reach_under_of_rank
      (G := under G (A ∪ B)) (fun i j he => r i j (mem_sdiff.mp he).1) {t} live.2
      (fun j hj => .inl (by rw [mem_singleton.mp hj]))
    refine reach_mono ?_ q
    intro i j h
    obtain ⟨h,ne⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun k => (mem_insert.mp k).elim
      (fun eq => ne (mem_singleton.mpr eq)) (fun g => (mem_sdiff.mp h).2 (mem_union_left _ g))⟩
  exact conflict (c := p) hv ty ts ys ab path fun _ =>
    ⟨live,ha,hb,la,lb,(fun _ _ h => h),l.trans (follow pt hd).symm,
      anc_iff_reaches.mpr ⟨t,mem_insert_self _ _,reach_mono (sub_under _ _) pt⟩,.inr live.2⟩

private def Pure (G : Graph (Fin n)) (S B : Finset (Fin n)) (p : Fin n) :=
  ∀ b ∈ B, ¬ Touch G S p b

private theorem backMem (G : Graph (Fin n)) (S : Finset (Fin n)) (P : Fin n → Prop)
    (hs : ∀ i ∈ S, P i)
    (he : ∀ i ∈ ancestors G S, P i → ∀ j ∈ G i, P j) :
    ∀ i ∈ ancestors G S, P i := by
  have h := back_prop G S (fun i => i ∈ ancestors G S ∧ P i)
    (fun i hi => ⟨seed_mem_ancestors _ _ hi,hs i hi⟩)
    (fun i h j e => ⟨ancestors_parent_closed _ _ h.1 e,he i h.1 h.2 j e⟩)
  exact fun i hi => (h i hi).2

private theorem pureAnc (h : Pure G (A ∪ B) B p) (hp : p ∈ ancestors G (A ∪ B))
    (l : Link G (A ∪ B) p c) : c ∈ ancestors G A := by
  refine backMem G (A ∪ B) (fun i => Link G (A ∪ B) p i → i ∈ ancestors G A)
    ?_ ?_ c (l.mem hp) l
  · intro i hi k
    rcases mem_union.mp hi with hi|hi
    · exact seed_mem_ancestors _ _ hi
    exact (h i hi ⟨i,k,mem_insert_self _ _⟩).elim
  intro i ci ih j e lj
  by_cases js : j ∈ A ∪ B
  · rcases mem_union.mp js with ja|jb
    · exact seed_mem_ancestors _ _ ja
    exact (h j jb ⟨j,lj,mem_insert_self _ _⟩).elim
  exact ancestors_parent_closed G _ (ih ((Link.edge hp i ci j e js).mp lj)) e

private theorem pureLink (h : Pure G (A ∪ B) B p) (hp : p ∈ ancestors G (A ∪ B))
    (l : Link G (A ∪ B) p c) : Link G A p c := by
  intro P cl hP
  have aux : Shut G (A ∪ B) (fun i => Link G (A ∪ B) p i ∧ P i) := by
    intro i hi j e ne
    dsimp only
    rw [Link.edge hp i hi j e ne]
    exact and_congr_right fun li => cl _ (pureAnc h hp li) _ e (fun a => ne (mem_union_left _ a))
  exact (l _ aux ⟨fun _ _ v => v,hP⟩).2

private theorem liveDep (ta : t ∉ A) (ha : a ∈ A) (live : Live G A t p)
    (touch : Touch G A p a) : ¬ DSep G {t} {a} (A \ {a}) := by
  intro sep
  obtain ⟨P,hp,hn,cl⟩ := moral_region G sep
  rw [union_assoc,singleton_union a,← erase_eq,insert_erase ha,erase_eq] at cl
  have pos : ∀ i ∈ ancestors (under G A) {t}, i ∉ A ∧ P i := by
    apply backMem
    · intro i hi; rw [mem_singleton.mp hi]
      exact ⟨ta,hp _ (mem_singleton_self _) (fun h => ta (mem_sdiff.mp h).1)⟩
    intro i ci ih j e
    obtain ⟨e,nj⟩ := mem_sdiff.mp e
    exact ⟨nj,cl i (ancMono (sub_under G A) subset_union_left ci) i (mem_insert_self _ _) (fun h => ih.1 (mem_sdiff.mp h).1)
      j (mem_insert_of_mem e) (fun h => nj (mem_sdiff.mp h).1) ih.2⟩
  obtain ⟨np,pp⟩ := pos p (anc_iff_reaches.mpr ⟨t,mem_singleton_self _,live.2⟩)
  let Q (c) := ∀ i ∈ insert c (G c), i ∉ A \ {a} → P i
  have eq (c) (hc : c ∈ ancestors G A) (i) (hi : i ∈ insert c (G c)) (ni : i ∉ A) :
      Q c ↔ P i := by
    have g := ancMono (G := G) (H := G) (fun _ => Subset.rfl) (subset_union_right (s₁ := {t})) hc
    have e : i ∉ A \ {a} := fun m => ni (mem_sdiff.mp m).1
    exact ⟨fun q => q _ hi e,fun r j hj nj => cl _ g _ hi e _ hj nj r⟩
  have sh : Shut G A Q := fun c hc i e ni =>
    (eq i (ancestors_parent_closed _ _ hc e) i (mem_insert_self _ _) ni).trans
      (eq c hc i (mem_insert_of_mem e) ni).symm
  obtain ⟨d,l,ed⟩ := touch
  exact hn _ (mem_singleton_self _) (by simp) (l Q sh
    ((eq _ live.1 _ (mem_insert_self _ _) np).mpr pp) _ ed (by simp))

end

section
variable {n : ℕ} {G : Graph (Fin n)} {t y a b u c p v : Fin n} {A B S Z : Finset (Fin n)}

-- Intersection, by using the color of the t-component for all deletions.
private theorem allSep (ta : t ∉ A) (_ab : Disjoint A B) (tb : t ∉ B)
    (h : ∀ v ∈ A, DSep G {t} {v} ((A ∪ B) \ {v})) : DSep G {t} A B := by
  classical
  let L := ancestors G ({t} ∪ A ∪ B)
  let Good (P : Fin n → Prop) := P t ∧ ∀ c ∈ L,
    ∀ i ∈ insert c (G c), i ∉ A ∪ B → ∀ j ∈ insert c (G c), j ∉ A ∪ B → P i → P j
  let Q (i) := i ∉ A ∧ ∀ P, Good P → P i
  refine sep_coloring Q (by intro i hi; rw [mem_singleton.mp hi]; exact ⟨ta,fun _ g => g.1⟩)
    (fun _ hv g => g.1 hv) ?_
  intro c hc i hi ni j hj nj
  have step (i) (hi : i ∈ insert c (G c)) (ni : i ∉ B)
      (j) (hj : j ∈ insert c (G c)) (nj : j ∉ B) (qi : Q i) : Q j := by
    have is : i ∉ A ∪ B := fun e => (mem_union.mp e).elim qi.1 ni
    have ja : j ∉ A := by
      intro ja
      obtain ⟨P,hx,hy,cl⟩ := moral_region G (h j ja)
      have js : j ∈ A ∪ B := mem_union_left _ ja
      rw [union_assoc,singleton_union j,← erase_eq,insert_erase js,← union_assoc,erase_eq] at cl
      have gp : Good P :=
        ⟨hx _ (mem_singleton_self _) (by simp [ta,tb]),fun k hk l hl nl m hm nm =>
          cl k hk l hl (fun g => nl (mem_sdiff.mp g).1) m hm (fun g => nm (mem_sdiff.mp g).1)⟩
      exact hy _ (mem_singleton_self _) (by simp) (cl _ hc _ hi
        (fun g => is (mem_sdiff.mp g).1) _ hj (by simp) (qi.2 _ gp))
    exact ⟨ja,fun P gp => gp.2 c hc i hi is j hj (by simp [ja,nj]) (qi.2 _ gp)⟩
  exact ⟨step _ hi ni _ hj nj,step _ hj nj _ hi ni⟩

private theorem lastDep (ta : t ∉ A) (_ha : a ∈ A)
    (l : Last G (A ∪ B) t a) : ¬ DSep G {t} {a} (A \ {a}) := by
  obtain ⟨c,e,p⟩ := l
  have sub : (under G (A ∪ B)).Sub (under G (A \ {a})) :=
    fun _ _ h => mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun k =>
      (mem_sdiff.mp h).2 (mem_union_left _ (mem_sdiff.mp k).1)⟩
  exact not_sep_of_common_source G (under G (A \ {a})) (sub_under _ _) _ _ _
    (by simp [ta]) (by simp) (fun _ _ h => (mem_sdiff.mp h).2) a
    ((reach_mono sub p).head (mem_sdiff.mpr ⟨e,by simp⟩)) .refl

private theorem active (ts : t ∉ A ∪ B) (ha : a ∈ A)
    (split : ∀ p, Live G (A ∪ B) t p → Touch G (A ∪ B) p a → Pure G (A ∪ B) B p)
    (bad : ¬ DSep G {t} {a} ((A ∪ B) \ {a})) :
    ¬ DSep G {t} {a} (A \ {a}) := by
  have ta : t ∉ A := fun h => ts (mem_union_left _ h)
  rcases covered ts (mem_union_left _ ha) bad with l|⟨p,hp,touch⟩
  · exact lastDep ta ha l
  have pure := split p hp touch
  obtain ⟨c,l,e⟩ := touch
  exact liveDep ta ha ⟨pureAnc pure hp.1 (fun _ _ h => h),reach_mono
    (show (under G (A ∪ B)).Sub (under G A) from fun _ _ h =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun g => (mem_sdiff.mp h).2 (mem_union_left _ g)⟩)
    hp.2⟩ ⟨c,pureLink pure hp.1 l,e⟩

private theorem descTouch (_hg : Acyclic G) (ts : t ∉ S) (hs : t ∈ ancestors G S)
    (ha : a ∈ S) (bad : ¬ DSep G {t} {a} (S \ {a})) : Touch G S t a := by
  rcases covered ts ha bad with ⟨c,e,q⟩|⟨p,hp,c,l,e⟩
  · have hc : c ∈ ancestors G S := by
      obtain ⟨v,hv,r⟩ := anc_iff_reaches.mp hs
      exact anc_iff_reaches.mpr ⟨v,hv,(reach_mono (sub_under _ _) q).trans r⟩
    exact ⟨c,(follow q hs).symm,mem_insert_of_mem e⟩
  exact ⟨c,(follow hp.2 hs).symm.trans l,e⟩

structure Tight (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop where
  ac : Acyclic G
  ty : t ≠ y
  ts : t ∉ A ∪ B
  ys : y ∉ A ∪ B
  ab : Disjoint A B
  valid : Works G t y A B
  bad : ¬ DSep (under G {t}) {t} {y} A
  back : ¬ DSep G {t} A B
  a : ∀ v ∈ A, DSep G {t} {v} (A \ {v}) → ¬ DSep G {t} {v} ((A ∪ B) \ {v})
  b : ∀ v ∈ B, ¬ DSep G A {v} (B \ {v}) ∧ ¬ DSep G {t} {v} ((A ∪ B) \ {v})
  ne : B.Nonempty

private theorem Tight.pureA (h : Tight G t y A B) (hp : Live G (A ∪ B) t p)
    (hb : b ∈ B) (touch : Touch G (A ∪ B) p b) : Pure G (A ∪ B) A p :=
  fun _ ha l => splitLive h.ac h.valid h.ty h.ts h.ys h.ab h.bad hp ha hb l touch

private theorem Tight.full (h : Tight G t y A B) (a) (ha : a ∈ A) :
    ¬ DSep G {t} {a} (A.erase a) := by
  rw [erase_eq]
  intro d
  exact active h.ts ha (fun p hp l b hb k => h.pureA hp hb k a ha l) (h.a a ha d) d

private theorem Tight.pre (h : Tight G t y A B) : t ∉ ancestors G (A ∪ B) := by
  intro hs
  obtain ⟨b,hb⟩ := h.ne
  have l := descTouch h.ac h.ts hs (mem_union_right _ hb) (h.b b hb).2
  apply h.back
  apply allSep (fun g => h.ts (mem_union_left _ g)) h.ab (fun g => h.ts (mem_union_right _ g))
  intro a ha
  by_contra hn
  exact h.pureA ⟨hs,.refl⟩ hb l a ha (descTouch h.ac h.ts hs (mem_union_left _ ha) hn)

end

namespace Pole
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
open Front
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

def q (P : Law (Fin n)) (t : Fin n) (Z B : Finset (Fin n)) (z : X n) :=
  ∑ w ∈ off B z, marg P B w * cond P {t} (Z ∪ B) w

def K (P : Law (Fin n)) (Z B : Finset (Fin n)) (z : X n) :=
  ∏ w ∈ off B z, marg P (Z ∪ B) w

def W (P : Law (Fin n)) (t : Fin n) (Z B : Finset (Fin n)) (z : X n) :=
  ∑ w ∈ off B z, marg P B w * marg P (insert t (Z ∪ B)) w *
    ∏ v ∈ (off B z).erase w, marg P (Z ∪ B) v

theorem Wq (P : Law (Fin n)) (t : Fin n) (Z B : Finset (Fin n)) (z : X n)
    (h : ∀ w, marg P (Z ∪ B) w ≠ 0) :
    W P t Z B z = q P t Z B z * K P Z B z := by
  rw [q,sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [K,← mul_prod_erase _ _ hw,← mul_assoc,cond,singleton_union,
    mul_assoc (marg P B w) (_ / _),div_mul_cancel₀ _ (h w)]

theorem Kp (M N : Net G) (Z B : Finset (Fin n)) (z : X n) :
    Poly (fun s => K (line M N s) Z B z) :=
  prodP _ (fun v s => marg (line M N s) (Z ∪ B) v) (fun _ _ => margPoly M N _ _)

theorem Wp (M N : Net G) (t : Fin n) (Z B : Finset (Fin n)) (z : X n) :
    Poly (fun s => W (line M N s) t Z B z) :=
  sumP _ (fun w s => marg (line M N s) B w * marg (line M N s) (insert t (Z ∪ B)) w *
    ∏ v ∈ (off B z).erase w, marg (line M N s) (Z ∪ B) v)
    (fun _ _ => ((margPoly M N _ _).mul (margPoly M N _ _)).mul
      (prodP _ (fun v s => marg (line M N s) (Z ∪ B) v) (fun _ _ => margPoly M N _ _)))

theorem Kpos (M : Net G) (Z B : Finset (Fin n)) (z : X n) :
    K M.joint Z B z ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => massPos M _ _

theorem qWeight (hg : Acyclic G) (M : Net G) (t : Fin n) (Z B : Finset (Fin n)) :
    weight M {t} Z B = q M.joint t Z B := by
  funext z
  simp only [weight,av,sm,Pi.mul_apply,p_obs,q,cond,union_empty,Front.total hg,div_one]


def Identity (G : Graph (Fin n)) (t y : Fin n) (Z B : Finset (Fin n)) :=
  ∀ (M : Net G) x, (∑ z ∈ off Z x, marg M.joint Z z * q M.joint t Z B z *
    (cond M.joint {y} (insert t Z) z - M.effect t y x)) = 0

def num (P : Law (Fin n)) (t y : Fin n) (Z B : Finset (Fin n)) (z : X n) (e : ℝ) :=
  marg P Z z * W P t Z B z *
    (marg P (insert y (insert t Z)) z - e * marg P (insert t Z) z)

theorem equation (hv : Identity G t y Z B) (M : Net G) :
    let x := nil (Fin n)
    ∑ z ∈ off Z x, num M.joint t y Z B z (M.effect t y x) /
      (marg M.joint (insert t Z) z * K M.joint Z B z) = 0 := by
  intro x
  refine Eq.trans ?_ (hv M x)
  refine sum_congr rfl fun z hz => ?_
  rw [num,Wq _ _ _ _ _ (massPos M _),cond,singleton_union,
    div_eq_iff (mul_ne_zero (massPos M _ _) (Kpos M _ _ _))]
  have eq (a b c d e f : ℝ) (hd : d ≠ 0) :
      a * (b*c) * (f - e*d) = a*b*(f/d-e)*(d*c) := by
    rw [mul_assoc (a*b),← mul_assoc (_ - _),sub_mul,div_mul_cancel₀ _ hd]; ring
  exact eq _ _ _ _ _ _ (massPos M _ _)

theorem pole (ht : t ∉ Z) (tb : t ∉ B) (hg : Acyclic G) (hv : Identity G t y Z B)
    (M N : Net G) (u : ℝ)
    (hu : mass (line M N u) (insert t Z) = 0)
    (hn : ∀ z ∈ (off Z (nil (Fin n))).erase (nil _),
      marg (line M N u) (insert t Z) z ≠ 0)
    (hk : ∀ z, K (line M N u) Z B z ≠ 0) :
    marg (line M N u) Z (nil _) * W (line M N u) t Z B (nil _) *
      mass (line M N u) (insert y (insert t Z)) = 0 := by
  let D := insert t Z
  let x := nil (Fin n)
  let w := x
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
  have he (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1) : E s = (along M N s hs he).effect t y w := by
    unfold E Model.effect
    congr 1
    funext z
    simp only [Model.doJoint,along,mem_singleton,forall_eq]

  have h := isolateRatio (show x ∈ off Z x by simp [off])
    (fun z s => marg (line M N s) D z * K (line M N s) Z B z)
    (fun z s => num (line M N s) t y Z B z (E s))
    (fun _ => 0) u (const _)
    (fun z => (margPoly M N _ _).mul (Kp M N _ _ _))
    (fun z => ((margPoly M N _ _).mul (Wp M N _ _ _ _)).mul
      ((margPoly M N _ _).sub (ep.mul (margPoly M N _ _))))
    (fun s hs he' => by rw [he s hs he']; exact equation hv (along M N s hs he'))
    (fun s hs he' i _ => mul_ne_zero (massPos (along M N s hs he') _ i)
      (Kpos (along M N s hs he') _ _ _)) (mul_eq_zero_of_left hu _)
    (fun z hz => mul_ne_zero (hn z hz) (hk z))
  change marg _ _ x = _ at hu
  rw [num,hu,mul_zero,sub_zero] at h
  exact h

theorem exclude (hg : Acyclic G) (hb : t ∉ Z) (tb : t ∉ B) (hv : Identity G t y Z B)
    (ho : ∀ i, t ∉ G i) (ky : t ≠ y)
    (M : Net G) (hc : cross M.joint Z t y ≠ 0)
    (hd : ∀ z ∈ (off Z (nil (Fin n))).erase (nil _), Different Z t z M) :
    q M.joint t Z B (nil _) = cond M.joint {t} Z (nil _) := by
  let x := nil (Fin n)
  let r := cond M.joint {t} Z x
  have er : r = marg M.joint (insert t Z) x / marg M.joint Z x := by
    simp only [r,cond,singleton_union]
  have hr : 0 < r := er ▸ div_pos (pos _ _ _) (pos _ _ _)
  obtain ⟨N,u,hs,hu⟩ := shift M ho r
  have zx : x t = 0 := rfl
  have h₀ : mass (line M N u) (insert t Z) = 0 := by
    change marg _ _ x = _
    rw [hs _ hb,ite_eq_left zx,er,div_mul_cancel₀ _ (massPos M _ _),sub_self]
  have h₁ (z : X n) (hz : z ∈ off (insert t Z) x) (hn : z ≠ x) :
      marg (line M N u) (insert t Z) z ≠ 0 := by
    rw [hs _ hb]
    by_cases e : z t = 0
    · rw [ite_eq_left e]
      have h : z ∈ (off Z x).erase x := by
        refine mem_erase.mpr ⟨hn,memOff.mpr fun i hi => ?_⟩
        by_cases p : i = t
        · subst i; exact e
        · exact memOff.mp hz _ (by simp [hi,p])
      intro eq
      apply hd _ h
      change r = _
      rw [cond,singleton_union,eq_div_iff (massPos M _ _)]
      exact (sub_eq_zero.mp eq).symm
    · rw [ite_eq_right e,neg_mul,sub_neg_eq_add]
      exact (add_pos (pos M _ _) (mul_pos hr (pos M _ _))).ne'
  have h₂ : marg (line M N u) Z (nil _) ≠ 0 := by rw [hu _ hb]; exact massPos _ _ _
  have ts : t ∉ Z ∪ B := by simp [hb,tb]
  have hp (z) : marg (line M N u) (Z ∪ B) z ≠ 0 := by rw [hu _ ts]; exact massPos _ _ _
  have hk (z) : K (line M N u) Z B z ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hp i)
  have hz := pole hb tb hg hv M N u h₀ (by
    intro z hz
    exact h₁ z (memOff.mpr fun i hi =>
      memOff.mp (mem_of_mem_erase hz) i (fun h => hi (mem_insert_of_mem h))) (ne_of_mem_erase hz)) hk
  have zero : W (line M N u) t Z B x = 0 := by
    by_contra ne
    have hy := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h₂ ne)
    change marg _ _ x = 0 at hy
    rw [insert_comm y t,hs _ (by simp [ky,hb]),ite_eq_left zx,er,sub_eq_zero,div_mul_eq_mul_div,
        eq_div_iff (massPos M _ _)] at hy
    exact hc (sub_eq_zero.mpr hy)

  rw [Wq _ _ _ _ _ hp] at zero
  have eq := (mul_eq_zero.mp zero).resolve_right (hk x)
  have eq' : q (line M N u) t Z B x = q M.joint t Z B x - r := by
    have s : ∑ w ∈ off B x, marg M.joint B w = 1 := by
      simpa only [union_empty,Front.total hg] using sumMargSet M.joint (disjoint_empty_right B) x
    unfold q
    conv_rhs => rhs; rw [← one_mul r,← s,sum_mul]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun w hw => ?_
    have ew : w t = 0 := memOff.mp hw _ tb
    rw [hu B tb,cond,singleton_union,hs _ ts,ite_eq_left ew,hu _ ts,sub_div,
      mul_div_cancel_right₀ _ (massPos M _ _),mul_sub,cond,singleton_union]
  exact sub_eq_zero.mp (eq'.symm.trans eq)

-- The copied-treatment coefficient agrees at zero for every binary law.
-- Clear the denominators before combining the generic inequalities.
theorem fixed (hg : Acyclic G) (ht : t ∉ Z) (tb : t ∉ B) (ty : t ≠ y)
    (ho : ∀ i, t ∉ G i) (hv : Identity G t y Z B)
    (full : ∀ v ∈ Z, ¬ DSep G {t} {v} (Z.erase v)) (bad : ¬ DSep G {t} {y} Z)
    (L : Net G) : q L.joint t Z B (nil _) = cond L.joint {t} Z (nil _) := by
  by_contra ne
  obtain ⟨M,hc,hd⟩ := Binary.separate hg ht full bad
  have g : Generic G (fun M => cross M.joint Z t y ≠ 0) :=
    genLaw _ (fun P => cross P Z t y) (fun _ => Iff.rfl) (fun _ _ => crossPoly _ _ _ _ _)
  have e := genMany ((off Z (nil (Fin n))).erase (nil _)) (Different (G := G) Z t)
    (fun _ _ => genDiff _ _ _ _) (fun i hi => ⟨M,hd i hi⟩)
  have f : Generic G (fun M => q M.joint t Z B (nil _) ≠ cond M.joint {t} Z (nil _)) := by
    apply genLaw _ (fun P => W P t Z B (nil _) * mass P Z -
      mass P (insert t Z) * K P Z B (nil _))
    · intro N
      unfold mass
      rw [Wq _ _ _ _ _ (massPos N _),cond,singleton_union,ne_eq,
        eq_div_iff (massPos N _ _),ne_eq,sub_eq_zero,mul_right_comm]
      exact not_congr ⟨fun h => congrArg (· * _) h,fun h => mul_right_cancel₀ (Kpos N Z B (nil _)) h⟩
    · exact fun M N => ((Wp M N _ _ _ _).mul (massPoly M N _)).sub
        ((massPoly M N _).mul (Kp M N _ _ _))
  obtain ⟨N,⟨c,d⟩,p⟩ := meet (genAnd g e.1) f ⟨M,hc,hd⟩ ⟨L,ne⟩
  exact p (exclude hg ht tb hv ho ty N c d)

end
end Pole

section
variable {n : ℕ} {G J : Graph (Fin n)} {t y a b u c p v : Fin n} {A B S : Finset (Fin n)}

-- In a subgraph on which the copied treatment reads only B, its averaged
-- coefficient is marginal. The pole identity then forces marginal separation.
private theorem Tight.subSep (h : Tight G t y A B) (idn : Pole.Identity G t y A B)
    (sub : J.Sub G) (d : DSep J {t} A B) : DSep J {t} A ∅ := by
  have ta : t ∉ A := fun e => h.ts (mem_union_left _ e)
  have tb : t ∉ B := fun e => h.ts (mem_union_right _ e)
  let K := under G {t}
  let L := under J {t}
  have sk := sub_under G {t}
  have sl := sub_under J {t}
  have lk : L.Sub K := fun _ _ e => mem_sdiff.mpr ⟨sub _ (mem_sdiff.mp e).1,(mem_sdiff.mp e).2⟩
  have ak := acyclic_subgraph h.ac sk
  have al := acyclic_subgraph ak lk
  have full (a) (ha : a ∈ A) : ¬ DSep K {t} {a} (A.erase a) := by
    intro g
    apply h.full a ha
    apply uncutTreatment h.ac _ g
    rw [singleton_union,insert_erase ha]
    exact fun e => h.pre (ancMono (G := G) (fun _ => Subset.rfl) subset_union_left e)
  have bad : ¬ DSep K {t} {y} A := h.bad
  have idk : Pole.Identity K t y A B := fun M => idn (M.lift sk)
  have aux (M : Binary.Net L) :
      cond M.joint {t} A (Binary.nil _) = marg M.joint {t} (Binary.nil _) := by
    have eq := Pole.fixed ak ta tb h.ty (by simp [under]) idk full bad (M.lift lk)
    have e : Pole.q M.joint t A B (Binary.nil _) = cond M.joint {t} A (Binary.nil _) := eq
    have s : Sep {t} ∅ A B := ⟨by simp,by simp [ta],by simp [tb],by simp,by simp,h.ab⟩
    rw [← e,← Pole.qWeight al,weight_marg M al s (sepDelete d sl),p_obs,Front.margT al]
  apply uncutTreatment (acyclic_subgraph h.ac sub)
  · rw [union_empty]
    exact fun e => h.pre (ancMono sub subset_union_left e)
  apply allSep ta (disjoint_empty_right _) (notMem_empty _)
  intro a ha
  rw [union_empty,← erase_eq]
  by_contra hn
  obtain ⟨M,e⟩ := Front.differs al ta ha hn
  exact e (aux M)

private theorem pureIff (hc : c ∈ ancestors G S) (e : p ∈ G c) (np : p ∉ S) :
    Pure G S A p ↔ Pure G S A c := by
  have l : Link G S p c := fun _ cl => (cl _ hc _ e np).mp
  exact ⟨fun g a ha ⟨d,k,h⟩ => g a ha ⟨d,l.trans k,h⟩,
    fun g a ha ⟨d,k,h⟩ => g a ha ⟨d,l.symm.trans k,h⟩⟩

-- Preserve the entire ancestral graph of A and B, and pass information
-- from the B side alone to the remaining vertices.
private theorem Tight.sources (h : Tight G t y A B) (idn : Pole.Identity G t y A B) :
    (∀ b ∈ B, Last G (A ∪ B) t b →
      ∀ i ∈ ancestors G A, ¬ Reach G i b) ∧
    (∀ i, Live G (A ∪ B) t i → Pure G (A ∪ B) A i → i ∉ ancestors G A) := by
  classical
  let S := A ∪ B
  let U := ancestors G S
  let P (i) := i ∉ U ∨ (i ∉ S ∧ Pure G S A i)
  let J : Graph (Fin n) := fun i => if i ∈ U then G i else (G i).filter (fun j => j ∈ B ∨ P j)
  have sub : J.Sub G := by
    intro i; unfold J; split
    · exact Subset.rfl
    · exact filter_subset _ _
  have keep (i j) (e : j ∈ G i) (ok : i ∈ U ∨ j ∈ B ∨ P j) : j ∈ J i := by
    by_cases hi : i ∈ U
    · simpa [J,hi] using e
    simpa [J,hi,e] using ok.resolve_left hi
  have jt : P t := .inl h.pre
  have ja : ∀ i ∈ A, ¬ P i := fun i hi =>
    not_or.mpr ⟨not_not.mpr (seed_mem_ancestors _ _ (mem_union_left _ hi)),
      fun g => g.1 (mem_union_left _ hi)⟩
  have ds : DSep J {t} A B := by
    refine sep_coloring P (by simpa using jt) ja ?_
    intro c _ i hi ni j hj nj
    by_cases cu : c ∈ U
    · have test (i) (hi : i ∈ insert c (J c)) (ni : i ∉ B) : P i ↔ Pure G S A c := by
        have gi : i ∈ insert c (G c) := insert_subset_insert c (sub c) hi
        have iu : i ∈ U := (insert_subset cu (fun _ e => ancestors_parent_closed _ _ cu e)) gi
        by_cases ai : i ∈ A
        · exact iff_of_false (ja i ai) (fun g => g i ai ⟨c,fun _ _ v => v,gi⟩)
        have ns : i ∉ S := by simp [S,ai,ni]
        simp only [P,iu,not_true_eq_false,false_or,ns,not_false_eq_true,true_and]
        rcases mem_insert.mp gi with rfl|e
        · exact Iff.rfl
        exact pureIff cu e ns
      exact (test i hi ni).trans (test j hj nj).symm
    have yes (k) (hk : k ∈ insert c (J c)) (nk : k ∉ B) : P k := by
      rcases mem_insert.mp hk with rfl|e
      · exact .inl cu
      rw [show J c = _ from ite_eq_right cu] at e
      exact ((mem_filter.mp e).2).resolve_left nk
    exact iff_of_true (yes i hi ni) (yes j hj nj)
  have dep (i) (ia : i ∈ ancestors G A) (pt : Reach J i t) : False := by
    obtain ⟨a,ha,q⟩ := anc_iff_reaches.mp ia
    have aux {j} (q : Reach G i j) (hj : j ∈ U) : Reach J i j := by
      induction q with
      | refl => exact .refl
      | tail q e ih => exact (ih (ancestors_parent_closed _ _ hj e)).tail (keep _ _ e (.inl hj))
    have r := aux q (seed_mem_ancestors _ _ (mem_union_left _ ha))
    have ss := sepShrink (h.subSep idn sub ds) (H := J) (fun _ => Subset.rfl)
      Subset.rfl (singleton_subset_iff.mpr ha) Subset.rfl subset_union_right
    exact not_sep_of_common_source J J (fun _ => Subset.rfl) t a ∅ (by simp) (by simp)
      (fun _ _ _ => notMem_empty _) i pt r ss
  have lift {i} (path : Reach (under G S) i t) (ok : P i) : Reach J i t := by
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head i j e q ih =>
      obtain ⟨e,ni⟩ := mem_sdiff.mp e
      have pj : P j := by
        by_cases ju : j ∈ U
        · have iu : i ∈ U := ancestors_parent_closed _ _ ju e
          exact .inr ⟨outside h.ts q,(pureIff ju e ni).mp (ok.resolve_left (not_not.mpr iu)).2⟩
        exact .inl ju
      exact (ih pj).head (keep _ _ e (.inr (.inr ok)))
  constructor
  · rintro b hb ⟨c,e,q⟩ i ia p
    have pc : P c := by
      by_cases cu : c ∈ U
      · exact .inr ⟨outside h.ts q,h.pureA ⟨cu,q⟩ hb ⟨c,fun _ _ g => g,mem_insert_of_mem e⟩⟩
      exact .inl cu
    have r : Reach J i b := by
      have aux {j} (q : Reach G i j) (hj : j ∈ U) : Reach J i j := by
        induction q with
        | refl => exact .refl
        | tail q e ih => exact (ih (ancestors_parent_closed _ _ hj e)).tail (keep _ _ e (.inl hj))
      exact aux p (seed_mem_ancestors _ _ (mem_union_right _ hb))
    exact dep i ia (r.trans ((lift q pc).head (keep _ _ e (.inr (.inl hb)))))
  · exact fun i l pure ia => dep i ia (lift l.2 (.inr ⟨outside h.ts l.2,pure⟩))

end

section
variable {n : ℕ} {G : Graph (Fin n)} {t y a b u c p v : Fin n} {A B S : Finset (Fin n)}

-- A sink b in the ancestors of the two roles must itself feed the
-- treatment. Otherwise the component at b gives the first B removal.
private theorem Tight.sink (h : Tight G t y A B) (hb : b ∈ B)
    (sink : ∀ c ∈ ancestors G (A ∪ B), b ∉ G c) : Last G (A ∪ B) t b := by
  rcases covered h.ts (mem_union_right _ hb) (h.b b hb).2 with g|⟨u,live,touch⟩
  · exact g
  have pure := h.pureA live hb touch
  obtain ⟨c,l,e⟩ := touch
  have eq := (mem_insert.mp e).resolve_right (sink c (l.mem live.1))
  have lb : Link G (A ∪ B) u b := eq.symm ▸ l
  let P (i) := Link G (A ∪ B) u i ∧ (i ∉ A ∪ B ∨ i = b)
  exfalso
  apply (h.b b hb).1
  apply DSep.symm
  refine sep_coloring P (by intro i hi; rw [mem_singleton.mp hi]; exact ⟨lb,.inr rfl⟩)
    (fun i hi g => pure _ hi ⟨i,g.1,mem_insert_self _ _⟩) ?_
  rw [union_comm {b},union_assoc,singleton_union b,← erase_eq,insert_erase hb,erase_eq]
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ B \ {b}) :
      P k ↔ Link G (A ∪ B) u c := by
    have free (l : Link G (A ∪ B) u c) : k ∉ A ∪ B ∨ k = b := by
      by_cases kb : k = b
      · exact .inr kb
      exact .inl (fun m => (mem_union.mp m).elim (fun a => pure k a ⟨c,l,hk⟩)
        (fun d => nk (mem_sdiff.mpr ⟨d,by simp [kb]⟩)))
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun l => ⟨l,free l⟩⟩
    have ne : k ≠ b := by intro ek; exact sink _ hc (ek ▸ e)
    exact ⟨fun g => (Link.edge live.1 c hc k e (g.2.resolve_right ne)).mp g.1,
      fun l => ⟨(Link.edge live.1 c hc k e ((free l).resolve_right ne)).mpr l,free l⟩⟩
  exact (aux i hi ni).trans (aux j hj nj).symm

theorem Tight.impossible (h : Tight G t y A B) (idn : Pole.Identity G t y A B) : False := by
  classical
  obtain ⟨last,source⟩ := h.sources idn
  let L := ancestors G A
  let S := A ∪ B
  have terminal (b) (hb : b ∈ B) (bn : b ∉ L) :
      ∃ d ∈ B, Reach G b d ∧ Last G S t d := by
    obtain ⟨r,rank⟩ := h.ac
    let T := B.filter (fun i => Reach G b i)
    obtain ⟨d,hd,mx⟩ := T.exists_max_image r ⟨b,mem_filter.mpr ⟨hb,.refl⟩⟩
    obtain ⟨db,bd⟩ := mem_filter.mp hd
    refine ⟨d,db,bd,h.sink db ?_⟩
    intro c hc e
    obtain ⟨z,hz,p⟩ := anc_iff_reaches.mp hc
    have q : Reach G b z := bd.trans (p.head e)
    rcases mem_union.mp hz with za|zb
    · exact bn (anc_iff_reaches.mpr ⟨z,za,q⟩)
    exact (not_lt_of_ge (mx _ (mem_filter.mpr ⟨zb,q⟩))) ((rank _ _ e).trans_le (reach_rank rank p))
  have closed (c) (hc : c ∈ ancestors G S) (j) (e : j ∈ G c) :
      j ∈ L ↔ c ∈ L := by
    refine ⟨fun jl => ?_,fun cl => ancestors_parent_closed _ _ cl e⟩
    obtain ⟨z,hz,q⟩ := anc_iff_reaches.mp hc
    rcases mem_union.mp hz with za|zb
    · exact anc_iff_reaches.mpr ⟨z,za,q⟩
    by_cases zl : z ∈ L
    · obtain ⟨a,ha,p⟩ := anc_iff_reaches.mp zl
      exact anc_iff_reaches.mpr ⟨a,ha,q.trans p⟩
    obtain ⟨d,db,zd,k⟩ := terminal z zb zl
    exact (last d db k j jl ((q.head e).trans zd)).elim
  have all (b) (hb : b ∈ B) : b ∈ L := by
    by_contra hn
    apply (h.b b hb).1
    refine sep_coloring (· ∈ L) (seed_mem_ancestors _ _) (by simpa) ?_
    rw [union_assoc,singleton_union b,← erase_eq,insert_erase hb]
    intro c hc i hi _ j hj _
    have aux (v) (hv : v ∈ insert c (G c)) : v ∈ L ↔ c ∈ L := by
      rcases mem_insert.mp hv with rfl|e
      · rfl
      exact closed _ hc _ e
    exact (aux _ hi).trans (aux _ hj).symm
  obtain ⟨b,hb⟩ := h.ne
  rcases covered h.ts (mem_union_right _ hb) (h.b b hb).2 with l|⟨u,live,touch⟩
  · exact last b hb l b (all b hb) .refl
  apply source u live (h.pureA live hb touch)
  obtain ⟨z,hz,p⟩ := anc_iff_reaches.mp live.1
  rcases mem_union.mp hz with za|zb
  · exact anc_iff_reaches.mpr ⟨z,za,p⟩
  obtain ⟨a,ha,q⟩ := anc_iff_reaches.mp (all z zb)
  exact anc_iff_reaches.mpr ⟨a,ha,p.trans q⟩
end

end Back27

namespace Back27
open IdTheory.SetTools
open Auxiliary26.Nets26 (weight_sum split_sum)
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem works (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    Works G t y (R 2) (R 3) := by
  intro card M z
  obtain ⟨_,ta,_,_,_,ab⟩ := Auxiliary26.Nets26.apart hr
  have pos (w) : 0 < M.joint w := prod_pos fun i _ => M.pos i _ _
  have le : denominator27 M.joint (R 2) (R 3) t z ≤ 1 := by
    refine le_trans ?_ (weight_sum M.joint pos ta ab z).le
    refine sum_le_sum fun w _ => ?_
    have cp (U C) : 0 ≤ cond M.joint U C w :=
      (div_pos (Auxiliary26.Nets26.positive_margin M _ w)
        (Auxiliary26.Nets26.positive_margin M _ w)).le
    apply mul_le_mul_of_nonneg_left _ (cp _ _)
    apply mul_le_of_le_one_right (cp _ _)
    rw [cond,div_le_one (Auxiliary26.Nets26.positive_margin M _ _)]
    rw [Auxiliary26.Nets26.marg_eq_agree, Auxiliary26.Nets26.marg_eq_agree]
    exact sum_le_sum_of_subset_of_nonneg
      (fun x h => Auxiliary26.Nets26.mem_agree.mpr fun i hi => Auxiliary26.Nets26.mem_agree.mp h _ (mem_union_right _ hi))
      (fun x _ _ => (pos x).le)
  have nn : 0 ≤ M.effect t y z :=
    sum_nonneg fun _ _ => M.doJoint_nonneg _ _ _
  rw [← singleton_union,union_comm ({t} : Finset (Fin n)) (R 2)]
  exact (valid_score_identity27 hr (hv card) M z).le.trans (mul_le_of_le_one_right nn le)

theorem poleIdentity (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    Pole.Identity G t y (R 2) (R 3) := by
  intro M x
  obtain ⟨_,ta,tb,ya,yb,ab⟩ := Auxiliary26.Nets26.apart hr
  have e := sub_eq_zero.mpr (valid_score_identity27 hr (hv (fun _ => 2)) M x)
  unfold sum27 score27 denominator27 at e
  rw [mul_sum,← sum_sub_distrib,union_comm (R 2) (R 3),split_sum ab.symm] at e
  rw [← e]
  apply sum_congr rfl
  intro z _
  unfold Pole.q
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun w hw => ?_
  have d : Disjoint (R 3) ({y} ∪ (R 2 ∪ {t})) := by simp [yb,ab.symm,tb]
  have f := cond_off27 M.joint d hw
  have a := cond_off27 M.joint (show Disjoint (R 3) (R 2 ∪ ∅) by simp [ab.symm]) hw
  rw [union_comm (R 3) (R 2),f,a,← singleton_union,union_comm ({t} : Finset (Fin n)) (R 2)]
  have u (S) (v) : cond M.joint S ∅ v = marg M.joint S v := by
    rw [cond,union_empty,Front.total hg,div_one]
  rw [u,u]
  ring

/-- At every reduced binding with a nonempty second block, validity
forces either the adjustment reduction or exchange at the outcome. -/
theorem exchange (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced27 G R) (nb : (R 3).Nonempty)
    (h2 : ¬ DSep G {t} (R 2) (R 3)) :
    DSep (under G {t}) {t} {y} (R 2) := by
  by_contra bad
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := Auxiliary26.Nets26.apart hr
  refine Tight.impossible ⟨hg,ty,by simp [ta,tb],by simp [ya,yb],ab,works hr hv,
    bad,h2,?_,?_,nb⟩ (poleIdentity hg hr hv)
  · intro a ha d e
    apply red 0 a ha
    apply (dropA_iff hr a).mpr
    left
    exact ⟨by rw [union_sdiff_distrib,show R 3 \ {a} = (R 3).erase a by rw [erase_eq],
      erase_eq_of_notMem (disjoint_left.mp ab ha)] at e; exact e,d⟩
  · intro b hb
    have u := reduced27_B_links hr red hb
    rw [union_sdiff_distrib,show R 2 \ {b} = (R 2).erase b by rw [erase_eq],
      erase_eq_of_notMem (disjoint_right.mp ab hb)]
    exact u.symm

end Back27
open IdTheory Finset IdTheory.SetTools

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

section SetInterventions

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}

/-- Truncated factorization as a product of normalized tables, including
the point masses at the intervened variables. -/
theorem doJoint_product27 (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x w : ∀ i, Fin (card i)) :
    M.doJoint S x w = ∏ i, if i ∈ S then
      (if w i = x i then (1 : ℝ) else 0) else M.cpt i w (w i) := by
  classical
  unfold Model.doJoint
  by_cases h : ∀ i ∈ S, w i = x i
  · rw [if_pos h]
    calc
      (∏ i ∈ univ \ S, M.cpt i w (w i)) = ∏ i ∈ univ \ S, if i ∈ S then
          (if w i = x i then (1 : ℝ) else 0) else M.cpt i w (w i) := by
        exact prod_congr rfl (fun i hi => by simp [(mem_sdiff.mp hi).2])
      _ = _ := by
        apply prod_subset (sdiff_subset : univ \ S ⊆ univ)
        intro i hi hn
        have hs : i ∈ S := by simpa using hn
        simp [hs, h i hs]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    obtain ⟨hi, hn⟩ := not_imp.mp hi
    symm
    exact prod_eq_zero (mem_univ i) (by simp [hi, hn])

/-- Intervening on variables outside the ancestors of a margin leaves
that margin unchanged. The intervention set may be empty. -/
theorem marg_no_source_set27 (hG : Acyclic G)
    (M : Model G (fun i => Fin (card i))) {S U : Finset (Fin n)}
    (hs : Disjoint S (ancestors G U)) (x : ∀ i, Fin (card i)) :
    marg (M.doJoint S x) U x = marg M.joint U x := by
  let K (i : Fin n) (z : ∀ j, Fin (card j)) (v : Fin (card i)) :=
    if i ∈ S then (if v = x i then (1 : ℝ) else 0) else M.cpt i z v
  have loc (i : Fin n) (z z' : ∀ j, Fin (card j))
      (he : ∀ j ∈ G i, z j = z' j) : K i z = K i z' := by
    funext v
    simp only [K, M.local_ i z z' he]
  have norm (i : Fin n) (z : ∀ j, Fin (card j)) : ∑ v, K i z v = 1 := by
    by_cases hi : i ∈ S <;> simp [K, hi, M.norm]
  have eq : M.doJoint S x = fun z => ∏ i, K i z (z i) := by
    funext z
    exact doJoint_product27 M S x z
  have closed := fun i (hi : i ∈ ancestors G U) => paClosed G U hi
  rw [eq, Auxiliary26.Nets26.ancestral hG K loc norm closed U (ancSelf G U),
    show M.joint = (fun z => ∏ i, M.cpt i z (z i)) from rfl,
    Auxiliary26.Nets26.ancestral hG M.cpt M.local_ M.norm closed U (ancSelf G U)]
  refine sum_congr rfl (fun z _ => prod_congr rfl (fun i hi => ?_))
  exact if_neg (fun hm => disjoint_left.mp hs hm hi)

/-- A set of sinks cannot affect any disjoint margin. -/
theorem marg_sink_set27 (hG : Acyclic G)
    (M : Model G (fun i => Fin (card i))) {S U : Finset (Fin n)}
    (sink : ∀ i, Disjoint S (G i)) (hd : Disjoint S U)
    (x : ∀ i, Fin (card i)) :
    marg (M.doJoint S x) U x = marg M.joint U x := by
  apply marg_no_source_set27 hG M
  refine disjoint_left.mpr ?_
  intro i hi ha
  obtain ⟨j, hj, p⟩ := anc_iff_reaches.mp ha
  rcases p.cases_head with e | ⟨k, he, _⟩
  · exact disjoint_left.mp hd hi (e.symm ▸ hj)
  · exact disjoint_left.mp (sink k) hi he

/-- Freeze all parent readings in `S` at `x`. The resulting model lives
on the graph with the arrows out of `S` deleted. -/
def frozen27 (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ i, Fin (card i)) :
    Model (under G S) (fun i => Fin (card i)) where
  cpt i z v := M.cpt i (fun j => if j ∈ S then x j else z j) v
  local_ i z w he := by
    apply M.local_
    intro j hj
    by_cases hs : j ∈ S
    · simp [hs]
    · simp only [hs, if_false]
      exact he j (mem_sdiff.mpr ⟨hj, hs⟩)
  pos i z v := M.pos i _ v
  norm i z := M.norm i _

theorem frozen27_joint (M : Model G (fun i => Fin (card i)))
    {S : Finset (Fin n)} {x w : ∀ i, Fin (card i)}
    (he : ∀ i ∈ S, w i = x i) : (frozen27 M S x).joint w = M.joint w := by
  have hh : (fun j => if j ∈ S then x j else w j) = w := by
    funext j
    by_cases hj : j ∈ S <;> simp [hj, he j]
  simp only [Model.joint, frozen27, hh]

theorem frozen27_marg (M : Model G (fun i => Fin (card i)))
    {S U : Finset (Fin n)} (hs : S ⊆ U) (x : ∀ i, Fin (card i)) :
    marg (frozen27 M S x).joint U x = marg M.joint U x := by
  classical
  simp only [marg, sum_filter]
  apply sum_congr rfl
  intro w _
  split_ifs with he
  · exact frozen27_joint M (fun i hi => he i (hs hi))
  · rfl

theorem frozen27_doJoint (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ i, Fin (card i)) :
    (frozen27 M S x).doJoint S x = M.doJoint S x := by
  funext w
  unfold Model.doJoint
  split_ifs with he
  · have hh : (fun j => if j ∈ S then x j else w j) = w := by
      funext j
      by_cases hj : j ∈ S <;> simp [hj, he j]
    simp only [frozen27, hh]
  · rfl

/-- Observation/action exchange for finite sets, derived from the
proved Markov property. No do-calculus assumption is used. -/
theorem exchange_set27 (hG : Acyclic G)
    (M : Model G (fun i => Fin (card i))) {Y S U : Finset (Fin n)}
    (hy : Disjoint S Y) (hu : Disjoint S U)
    (hs : DSep (under G S) Y S U) (x : ∀ i, Fin (card i)) :
    cond M.joint Y (S ∪ U) x = cond (M.doJoint S x) Y U x := by
  have sub : (under G S).Sub G := fun _ _ hi => (mem_sdiff.mp hi).1
  have ac := acyclic_subgraph hG sub
  let N := frozen27 M S x
  have sink (i : Fin n) : Disjoint S (under G S i) := by
    exact disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp hj).2 hi)
  have fm (D : Finset (Fin n)) (hd : Disjoint S D) :
      marg N.joint D x = marg (M.doJoint S x) D x := by
    rw [← marg_sink_set27 ac N sink hd, frozen27_doJoint]
  calc
    _ = cond N.joint Y (S ∪ U) x := by
      unfold cond
      rw [frozen27_marg M (subset_union_left.trans subset_union_right),
        frozen27_marg M subset_union_left]
    _ = cond N.joint Y U x := markov ac N hs x
    _ = _ := by
      unfold cond
      rw [fm (Y ∪ U) (disjoint_union_right.mpr ⟨hy, hu⟩), fm U hu]

end SetInterventions

section InterventionalMarkov

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}

/-- Distinct from freezing outgoing readings: replace the tables at `S`
by fixed positive root distributions. -/
def rooted27 (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ i, Fin (card i)) :
    Model (bar G S) (fun i => Fin (card i)) where
  cpt i z v := if i ∈ S then M.cpt i x v else M.cpt i z v
  local_ i z w he := by
    by_cases hi : i ∈ S
    · simp [hi]
    · simp only [hi, ite_false]
      exact M.local_ i z w (by simpa [bar, hi] using he)
  pos i z v := by split_ifs <;> apply M.pos
  norm i z := by split_ifs <;> apply M.norm

theorem rooted27_doJoint (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ i, Fin (card i)) :
    (rooted27 M S x).doJoint S x = M.doJoint S x := by
  funext w
  unfold Model.doJoint
  split_ifs
  · exact prod_congr rfl (fun i hi => by
      simp only [rooted27, (mem_sdiff.mp hi).2, ite_false])
  · rfl

theorem sep_detached_set27 {S Y U : Finset (Fin n)}
    (root : ∀ i ∈ S, G i = ∅) (sink : ∀ i, Disjoint S (G i))
    (hd : Disjoint S Y) : DSep G S Y U := by
  apply Auxiliary26.Nets26.sep_coloring (fun i => i ∈ S)
    (fun _ hi => hi) (fun _ hi => disjoint_right.mp hd hi)
  intro c hc i hi ni j hj nj
  have aux (k : Fin n) (hk : k ∈ insert c (G c)) : k ∈ S ↔ c ∈ S := by
    rcases mem_insert.mp hk with rfl | hk
    · rfl
    · apply iff_of_false
      · exact fun hs => disjoint_left.mp (sink c) hs hk
      · intro hs
        rw [root c hs] at hk
        exact notMem_empty k hk
  exact (aux i hi).trans (aux j hj).symm

/-- Global Markov property for the truncated kernels, derived using
positive rooted models and observation/action exchange. -/
theorem markov_do27 (hG : Acyclic G)
    (M : Model G (fun i => Fin (card i))) {S Y Z U : Finset (Fin n)}
    (hy : Disjoint S Y) (hz : Disjoint S Z) (hu : Disjoint S U)
    (hs : DSep (bar G S) Y Z (S ∪ U)) (x : ∀ i, Fin (card i)) :
    cond (M.doJoint S x) Y (Z ∪ U) x = cond (M.doJoint S x) Y U x := by
  have sub : (bar G S).Sub G := by
    intro i j hj
    by_cases hi : i ∈ S
    · simp [bar, hi] at hj
    · simpa [bar, hi] using hj
  have ac := acyclic_subgraph hG sub
  let N := rooted27 M S x
  have sep (D : Finset (Fin n)) : DSep (under (bar G S) S) Y S D := by
    apply DSep.symm
    apply sep_detached_set27 (fun i hi => by simp [under, bar, hi])
      (fun i => disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp hj).2 hi)) hy
  have rearrange : S ∪ (Z ∪ U) = Z ∪ (S ∪ U) := by ext i; simp; tauto
  rw [← rooted27_doJoint M S x]
  change cond (N.doJoint S x) Y (Z ∪ U) x = cond (N.doJoint S x) Y U x
  calc
    _ = cond N.joint Y (S ∪ (Z ∪ U)) x :=
      (exchange_set27 ac N hy (disjoint_union_right.mpr ⟨hz, hu⟩) (sep _) x).symm
    _ = cond N.joint Y (S ∪ U) x := by
      rw [rearrange]
      exact markov ac N hs x
    _ = _ := exchange_set27 ac N hy hu (sep _) x

end InterventionalMarkov

section FourthStep

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}

/-- The unnormalized kernel in the fourth branch. -/
def score4_27 (M : Model G (fun i => Fin (card i)))
    (A B C : Finset (Fin n)) (t y : Fin n) (z : ∀ i, Fin (card i)) : ℝ :=
  cond M.joint A ∅ z * (cond M.joint (B ∪ C) ∅ z *
    (cond (M.doJoint C z) {t} (A ∪ B) z *
      cond (M.doJoint {t} z) {y} A z))

def ratio4_27 (M : Model G (fun i => Fin (card i)))
    (A B C : Finset (Fin n)) (t y : Fin n) (x : ∀ i, Fin (card i)) : ℝ :=
  (∑ z ∈ off (A ∪ (B ∪ C)) x, score4_27 M A B C t y z) /
    (∑ z ∈ off (insert y (A ∪ (B ∪ C))) x, score4_27 M A B C t y z)

theorem score_step4_27 (hG : Acyclic G)
    (M : Model G (fun i => Fin (card i)))
    {A B C : Finset (Fin n)} {t y : Fin n}
    (ha : Disjoint C A) (hb : Disjoint C B) (ht : t ∉ C)
    (htA : t ∉ A) (hyt : y ≠ t)
    (hY : DSep (under G {t}) {y} {t} A)
    (hT : DSep (under G C) {t} C (A ∪ B)) (z : ∀ i, Fin (card i)) :
    score27 M.joint A (B ∪ C) t y z = score4_27 M A B C t y z := by
  have et := exchange_set27 hG M (by simpa using ht)
    (disjoint_union_right.mpr ⟨ha, hb⟩) hT z
  have ey := exchange_set27 hG M (by simpa using hyt.symm)
    (by simpa using htA) hY z
  have eq : C ∪ (A ∪ B) = A ∪ (B ∪ C) := by ext i; simp; tauto
  simp only [eq] at et
  unfold score27 score4_27
  rw [et, union_comm A {t}, ey]

theorem ratio_step4_27 (hG : Acyclic G)
    (M : Model G (fun i => Fin (card i)))
    {A B C : Finset (Fin n)} {t y : Fin n}
    (ha : Disjoint C A) (hb : Disjoint C B) (ht : t ∉ C)
    (htA : t ∉ A) (hyt : y ≠ t)
    (hY : DSep (under G {t}) {y} {t} A)
    (hT : DSep (under G C) {t} C (A ∪ B)) (x : ∀ i, Fin (card i)) :
    ratio27 M.joint A (B ∪ C) t y x = ratio4_27 M A B C t y x := by
  unfold ratio27 sum27 ratio4_27
  simp only [score_step4_27 hG M ha hb ht htA hyt hY hT]

end FourthStep

section FourthStepBinding

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem regroup_identity5_27 (R : Fin 5 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3], [4]] R = R := by
  have hi : ∀ i : Fin 5,
      (![[0], [1], [2], [3], [4]] : Fin 5 → List (Fin 5)) i = [i] := by decide
  funext i
  simp [regroup, hi, roleUnion]

theorem splitB_criterion27 (hr : Binding R t y) (S : Finset (Fin n)) :
    W_4.HoldsSets G (isolateSet R 1 S) ↔
      DSep (under G {t}) {y} {t} (R 2) ∧
        DSep (under G S) {t} S (R 2 ∪ (R 3 \ S)) := by
  have hi : isolateSet R 1 S = ![R 0, R 1, R 2, R 3 \ S, S] := by
    funext i
    rcases (show ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 from by decide)
      i with rfl | rfl | rfl | rfl | rfl <;> rfl
  simp [W_4, Crit.HoldsSets, Mut.graphSets, roleUnion, hi,
    hr.treatment, hr.outcome]

theorem step4_preserves (hG : Acyclic G) (hr : Binding R t y)
    {S : Finset (Fin n)} (hs : S ⊆ R 3)
    (hw : W_4.HoldsSets G (isolateSet R 1 S))
    {card : Fin n → ℕ} (M : Model G (fun i => Fin (card i)))
    (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x =
      ratio4_27 M (R 2) (R 3 \ S) S t y x := by
  obtain ⟨hty, htA, htB, _, _⟩ := binding_apart hr
  obtain ⟨hY, hT⟩ := (splitB_criterion27 hr S).mp hw
  rw [eval_ratio27 hr]
  conv_lhs => rw [← sdiff_union_of_subset hs]
  apply ratio_step4_27 hG M
  · exact (hr.disjoint 3 2 (by decide)).mono_left hs
  · exact disjoint_left.mpr (fun i hi hj => (mem_sdiff.mp hj).2 hi)
  · exact fun h => htB (hs h)
  · exact htA
  · exact hty.symm
  · exact hY
  · exact hT

/-- Validity of the fourth kernel ratio, for its three disjoint summed
sets. The probability kernels are defined directly by interventions. -/
def KernelValid27 (G : Graph (Fin n))
    (A B C : Finset (Fin n)) (t y : Fin n) : Prop :=
  ∀ (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i)))
    (x : ∀ i, Fin (card i)), ratio4_27 M A B C t y x = M.effect t y x

theorem step4_valid (hG : Acyclic G) (hr : Binding R t y)
    {S : Finset (Fin n)} (hs : S ⊆ R 3)
    (hw : W_4.HoldsSets G (isolateSet R 1 S))
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    KernelValid27 G (R 2) (R 3 \ S) S t y := by
  intro card M x
  rw [← step4_preserves hG hr hs hw M x]
  exact hv card M x

end FourthStepBinding
end



open IdTheory Finset IdTheory.SetTools

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

section FourthStepAssembly

variable {n : ℕ} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem splitB_roles27 (S : Finset (Fin n)) :
    isolateSet R 1 S = ![R 0, R 1, R 2, R 3 \ S, S] := by
  funext i
  rcases (show ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 from by decide)
    i with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem binding_splitB27 (hr : Binding R t y) {S : Finset (Fin n)} (hs : S ⊆ R 3) :
    Binding (isolateSet R 1 S) t y := by
  classical
  let p : Fin 5 → Fin 4 := ![0, 1, 2, 3, 3]
  have sub (i : Fin 5) : isolateSet R 1 S i ⊆ R (p i) := by
    rw [splitB_roles27 S]
    rcases (show ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 from by decide)
      i with rfl | rfl | rfl | rfl | rfl
    · exact Subset.rfl
    · exact Subset.rfl
    · exact Subset.rfl
    · exact sdiff_subset
    · exact hs
  have cases (i j : Fin 5) (hn : i ≠ j) :
      p i ≠ p j ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) := by
    have hf : ∀ i j : Fin 5, i ≠ j →
        (![0, 1, 2, 3, 3] : Fin 5 → Fin 4) i ≠ ![0, 1, 2, 3, 3] j ∨
          (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) := by decide
    exact hf i j hn
  refine ⟨?_, ?_, fun i j hn => ?_⟩
  · rw [splitB_roles27 S]
    exact hr.treatment
  · rw [splitB_roles27 S]
    exact hr.outcome
  · rcases cases i j hn with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hr.disjoint (p i) (p j) h).mono (sub i) (sub j)
    · rw [splitB_roles27 S]
      exact disjoint_left.mpr (fun i hi hj => (mem_sdiff.mp hi).2 hj)
    · rw [splitB_roles27 S]
      exact disjoint_left.mpr (fun i hi hj => (mem_sdiff.mp hj).2 hi)

end FourthStepAssembly
end
namespace Post27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n m : ℕ} {G J : Graph (Fin n)} {V A B H U : Finset (Fin n)}
    {i j t y h a : Fin n} {R : Fin 4 → Finset (Fin n)}
theorem wide_ratio (M : Model G (fun _ => Fin m)) (V : Finset (Fin n))
    (k : Vec n m → ℝ) (u : Scene n m) :
    marg (fun w => (wide M).joint w * k (core ∘ w)) V u / marg (wide M).joint V u =
    marg (fun w => M.joint w * k w) V (core ∘ u) / marg M.joint V (core ∘ u) := by
  have h := wide_marg M V u (fun _ => 1)
  simp only [mul_one] at h
  rw [wide_marg,h]
  apply mul_div_mul_left
  intro hz
  rw [hz,zero_mul] at h
  exact (positive_margin _ _ _).ne' h

/-- Signs carried by the edges of a whole component with treatment
inside it. The diagonal bit at treatment switches off all incident
tables at the treatment level used for the effect. -/
structure Switch (G : Graph (Fin n)) (V : Finset (Fin n)) (t : Fin n)
    (D : Finset (Fin n)) where
  net : Network G V t t
  ac : Acyclic G
  nt : t ∉ V
  out : ∃ c, (t,c) ∈ net.E
  dv : D ⊆ V
  cover : ∀ i ∈ net.H, i ∈ V → i ∈ D
  point : Fin n → Fin n
  atH : ∀ i ∈ D, point i ∈ net.H
  localP : ∀ i ∈ D, i ∈ insert (point i) (G (point i))
  self : ∀ i ∈ D, i ∈ net.H → point i = i

variable {D : Finset (Fin n)}

theorem switches (ac : Acyclic G) (nt : t ∉ V) (ht : t ∈ ancestors G V)
    (dv : D ⊆ V) (cov : band G V t ∩ V ⊆ D)
    (sc : D ⊆ scope G (band G V t)) : Nonempty (Switch G V t D) := by
  classical
  have b : t ∈ band G V t := in_band.mpr clan_self
  obtain ⟨N,en⟩ := build_net G V (band G V t) t t b
    (fun i hi ni _ => band_child ht hi ni) (by
      intro P u k i hi
      exact (clan_ind ht P (fun c hc p e np => k c hc p e np
        (in_band.mpr ((clan_edge (clan_sub ht (in_band.mp hc)) e np).mpr (in_band.mp hc)))) b hi).mp u)
  have pick (i) : ∃ j, i ∈ D → j ∈ N.H ∧ i ∈ insert j (G j) ∧ (i ∈ N.H → j = i) := by
    by_cases id : i ∈ D
    case neg => exact ⟨i,fun g => (id g).elim⟩
    by_cases ih : i ∈ N.H
    · exact ⟨i,fun _ => ⟨ih,mem_insert_self _ _,fun _ => rfl⟩⟩
    obtain ⟨c,hc,e⟩ := in_scope.mp (sc id)
    exact ⟨c,fun _ => ⟨by rwa [en],e,fun h => (ih h).elim⟩⟩
  let f i := (pick i).choose
  have hf (i) := (pick i).choose_spec
  obtain ⟨c,hc,e⟩ := band_child ht b nt
  let N' : Network G V t t := {
    N with
    E := insert (t,c) N.E
    edge := by
      intro a ha; rcases mem_insert.mp ha with rfl|g
      · exact ⟨N.start,by rw [en]; exact hc,nt,e⟩
      exact N.edge a g
    exit := by
      intro i hi ni it; obtain ⟨j,hj⟩ := N.exit _ hi ni it
      exact ⟨_,mem_insert_of_mem hj⟩
    connected := fun S hs u k => N.connected S hs u (fun a ha => k a (mem_insert_of_mem ha))
  }
  exact ⟨⟨N',ac,nt,⟨c,mem_insert_self _ _⟩,dv,fun i hi vi =>
    cov (mem_inter.mpr ⟨en ▸ (show i ∈ N.H from hi),vi⟩),f,fun i hi => (hf i hi).1,
    fun i hi => (hf i hi).2.1,fun i hi => (hf i hi).2.2⟩⟩

namespace Switch
variable (s : Switch G V t D)
abbrev Bit (n : ℕ) := Fin n → Fin n → ℝ

def gate (t : Fin n) (w : Scene n m) : ℝ := if tint (w t) t = 1 then 1 else 0

def guard (G : Graph (Fin n)) (t i : Fin n) (w : Scene n m) :=
  if t ∈ insert i (G i) then gate t w else 1

def ann (k : Fin n → Fin m → ℝ) (i : Fin n) (w : Scene n m) :=
  ∏ j ∈ D, if s.point j = i then tint (w j) j * k j (core (w j)) else 1

def row (k : Fin n → Fin m → ℝ) (i : Fin n) (w : Scene n m) :=
  if i ∈ s.net.H then (guard G t i w * s.ann k i w) * signs s.net.E (tint ∘ w) i else 0

theorem row_local (k : Fin n → Fin m → ℝ) (i) (w u : Scene n m)
    (e : ∀ j ∈ insert i (G i), w j = u j) : s.row k i w = s.row k i u := by
  have a : s.ann k i w = s.ann k i u := by
    apply prod_congr rfl; intro j hj; split
    next eq => rw [e j (eq ▸ s.localP j hj)]
    rfl
  have b : guard G t i w = guard G t i u := by
    unfold guard; split
    next h => rw [gate,gate,e _ h]
    rfl
  have c : signs s.net.E (tint ∘ w) i = signs s.net.E (tint ∘ u) i := by
    apply prod_congr rfl
    intro v hv
    simp only [Function.comp_apply]
    by_cases h : i = v.1
    · rw [e _ (by rw [h]; exact mem_insert_self _ _)]
    by_cases g : i = v.2
    · rw [e _ (by rw [g]; exact mem_insert_of_mem (s.net.edge _ hv).2.2.2)]
    simp [g,h]
  unfold row
  rw [a,b,c]

theorem abs_tint (v : Colors n m) (i) : |tint v i| = 1 := by unfold tint; split <;> norm_num

theorem absprod {ι : Type} (S : Finset ι) (f : ι → ℝ)
    (b : ∀ i ∈ S, |f i| ≤ 1) : |∏ i ∈ S, f i| ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S ni ih =>
    rw [prod_insert ni,abs_mul]
    exact mul_le_one₀ (b i (mem_insert_self _ _)) (abs_nonneg _)
      (ih fun j hj => b _ (mem_insert_of_mem hj))

theorem row_bound {k : Fin n → Fin m → ℝ} (bd : ∀ j v, |k j v| ≤ 1) (i w) :
    |s.row k i w| ≤ 1 := by
  unfold row; split
  case isFalse => simp
  rw [abs_mul,abs_mul]
  refine mul_le_one₀ ?_ (abs_nonneg _) ?_
  · refine mul_le_one₀ ?_ (abs_nonneg _) ?_
    · unfold guard gate; split_ifs <;> norm_num
    apply absprod; intro j _
    split
    · rw [abs_mul,abs_tint,one_mul]; exact bd _ _
    simp
  apply absprod; intro e _
  rw [abs_mul]
  split_ifs <;> simp [abs_tint]

theorem ann_rev (k : Fin n → Fin m → ℝ) (i) (w : Scene n m)
    (ne : a ≠ j) : s.ann k i (reverseBit w a j) = s.ann k i w := by
  apply prod_congr rfl
  intro l hl
  have h : (l,l) ≠ (a,j) := by simp; grind
  have r := reverse_prop w a j
  rw [r.2.2.2 _ _ h,show core (reverseBit w a j l) = core (w l) from congrFun r.2.1 l]

theorem guard_rev (G : Graph (Fin n)) (t i) (w : Scene n m) (ne : a ≠ j) :
    guard G t i (reverseBit w a j) = guard G t i w := by
  have h : (t,t) ≠ (a,j) := by simp; grind
  unfold guard gate
  rw [(reverse_prop w a j).2.2.2 _ _ h]

theorem rev_tail (k : Fin n → Fin m → ℝ) (i j) (e : (i,j) ∈ s.net.E) (w : Scene n m) :
    s.row k i (reverseBit w i j) = -s.row k i w := by
  have ne : j ≠ i := fun f => not_loop s.ac s.net i (f ▸ e)
  have r := reverse_prop w i j
  have sig := sign_cut (bit' := tint ∘ reverseBit w i j) (bit := tint ∘ w)
    {i} e (by simp [ne]) r.2.2.1 r.2.2.2
  rw [prod_singleton,prod_singleton] at sig
  simp only [row,guard_rev G t i w ne.symm,s.ann_rev k i w ne.symm,sig]
  split <;> ring

theorem rev_diag (k : Fin n → Fin m → ℝ) (i) (hi : i ∈ s.net.H) (iv : i ∈ V) (w : Scene n m) :
    s.row k i (reverseBit w i i) = -s.row k i w := by
  have r := reverse_prop w i i
  have tn := ne_of_mem_of_not_mem iv s.nt
  have id := s.cover i hi iv
  have g : guard G t i (reverseBit w i i) = guard G t i w := by
    unfold guard gate
    rw [r.2.2.2 _ _ (by simp [tn.symm])]
  have y : signs s.net.E (tint ∘ reverseBit w i i) i = signs s.net.E (tint ∘ w) i := by
    apply prod_congr rfl
    intro e he
    have h : (e.1,e.2) ≠ (i,i) := fun h => not_loop s.ac s.net i (h ▸ he)
    simp only [Function.comp_apply,r.2.2.2 _ _ h]
  have b : s.ann k i (reverseBit w i i) = -s.ann k i w := by
    unfold ann
    rw [← mul_prod_erase _ _ id,← mul_prod_erase D _ id]
    simp only [s.self _ id hi,ite_true,r.2.2.1,
      show core (reverseBit w i i i) = core (w i) from congrFun r.2.1 i,neg_mul]
    congr 2
    apply prod_congr rfl
    intro u hu
    have u' := (mem_erase.mp hu).1
    rw [r.2.2.2 _ _ (by simp [u']),show core (reverseBit w i i u) = core (w u) from congrFun r.2.1 u]
  simp [row,hi,y,g,b]

theorem row_norm (M : Model G (fun _ => Fin m)) (k : Fin n → Fin m → ℝ) (i w) :
    ∑ v, (wide M).cpt i w v * s.row k i (Function.update w i v) = 0 := by
  by_cases hi : i ∈ s.net.H
  case neg => simp [row,hi]
  obtain ⟨j,h⟩ : ∃ j, ∀ z, s.row k i (reverseBit z i j) = -s.row k i z := by
    by_cases v : i ∈ V
    · exact ⟨_,s.rev_diag k i hi v⟩
    have f : ∃ j, (i,j) ∈ s.net.E := by
      by_cases it : i = t
      · subst i; exact s.out
      exact s.net.exit i hi v it
    obtain ⟨j,e⟩ := f
    exact ⟨_,s.rev_tail k i j e⟩
  apply vanish _ _ (fun v => toggle v j) (fun v => (toggled v j).1) (fun _ _ => mem_univ _)
  intro v
  have e : Function.update w i (toggle v j) = reverseBit (Function.update w i v) i j := by
    simp [reverseBit]
  rw [e,h]
  simp only [wide,(toggled v j).2.1,mul_neg]

def model (M : Model G (fun _ => Fin m)) (k : Fin n → Fin m → ℝ) (bd : ∀ i v, |k i v| ≤ 1) :
    Model G (fun _ => Colors n m) where
  cpt i w v := (wide M).cpt i w v * (1 + 1/2 * s.row k i (Function.update w i v))
  pos := by
    intro i w v
    apply mul_pos ((wide M).pos _ _ _)
    linarith [(abs_le.mp (s.row_bound bd i (Function.update w i v))).1]
  local_ := by
    intro i w u e
    funext v
    rw [(wide M).local_ _ _ _ e]
    have h : s.row k i (Function.update w i v) = s.row k i (Function.update u i v) := by
      apply s.row_local
      intro j hj
      by_cases eq : j = i
      · simp [eq]
      rw [Function.update_of_ne eq,Function.update_of_ne eq,e _ ((mem_insert.mp hj).resolve_left eq)]
    rw [h]
  norm := by
    intro i w
    simp only [mul_add,mul_one,mul_left_comm ((wide M).cpt i w _) (1/2),sum_add_distrib,
      ← mul_sum,s.row_norm,(wide M).norm,mul_zero,add_zero]

theorem prod_rows (k : Fin n → Fin m → ℝ) (S : Finset (Fin n)) (ss : S ⊆ s.net.H) (w : Scene n m) :
    (∏ i ∈ S, s.row k i w) =
      (∏ i ∈ S, guard G t i w * s.ann k i w) * ∏ i ∈ S, signs s.net.E (tint ∘ w) i := by
  rw [← prod_mul_distrib]
  exact prod_congr rfl (fun i hi => ite_eq_left (ss hi))

theorem boundary (S : Finset (Fin n)) (ss : S ⊆ s.net.H) (ne : S ≠ s.net.H) (ns : S ≠ ∅) :
    ∃ e ∈ s.net.E, ¬ (e.1 ∈ S ↔ e.2 ∈ S) := by
  by_contra hn
  have same (e) (he : e ∈ s.net.E) : e.1 ∈ S ↔ e.2 ∈ S := by_contra fun u => hn ⟨e,he,u⟩
  by_cases b : t ∈ S
  · exact ne (s.net.connected _ ss b same)
  have q := s.net.connected (s.net.H \ S) sdiff_subset (mem_sdiff.mpr ⟨s.net.start,b⟩)
    (fun e he => by simp [(s.net.edge _ he).1,(s.net.edge _ he).2.1,same e he])
  obtain ⟨u,hu⟩ := ne_empty_iff_nonempty.mp ns
  exact (mem_sdiff.mp (show u ∈ s.net.H \ S by rw [q]; exact ss hu)).2 hu

theorem edge_flip (k : Fin n → Fin m → ℝ) (S : Finset (Fin n)) (ss : S ⊆ s.net.H)
    (e : (i,j) ∈ s.net.E) (cut : ¬ (i ∈ S ↔ j ∈ S)) (w : Scene n m) :
    (∏ a ∈ S, s.row k a (reverseBit w i j)) = -(∏ a ∈ S, s.row k a w) := by
  have r := reverse_prop w i j
  have ne : i ≠ j := fun f => not_loop s.ac s.net _ (f ▸ e)
  rw [s.prod_rows k S ss,s.prod_rows k S ss,sign_cut (bit' := tint ∘ reverseBit w i j)
    (bit := tint ∘ w) S e cut r.2.2.1 r.2.2.2]
  simp only [guard_rev _ _ _ _ ne,s.ann_rev k _ _ ne,mul_neg]

def sig (D : Finset (Fin n)) (k : Fin n → Fin m → ℝ) (w : Scene n m) :=
  ∏ j ∈ D, tint (w j) j * k j (core (w j))

theorem total_rows (k : Fin n → Fin m → ℝ) (w : Scene n m) :
    (∏ i ∈ s.net.H, s.row k i w) = gate t w * sig D k w := by
  have e : (∏ i ∈ s.net.H, signs s.net.E (tint ∘ w) i) = 1 := by
    rw [signs_prod]
    apply prod_eq_one
    intro v hv
    rw [ite_eq_left (s.net.edge v hv).1,ite_eq_left (s.net.edge v hv).2.1]
    simp only [Function.comp_apply,tint]; split <;> norm_num
  have a : (∏ i ∈ s.net.H, s.ann k i w) = sig D k w := by
    unfold ann sig
    rw [prod_comm]
    apply prod_congr rfl
    intro i hi
    simp [prod_ite_eq,s.atH _ hi]
  have b : (∏ i ∈ s.net.H, guard G t i w) = gate t w := by
    by_cases h : tint (w t) t = 1
    · simp [guard,gate,h]
    rw [prod_eq_zero s.net.start (by simp [guard,gate,h])]
    simp [gate,h]
  rw [s.prod_rows k _ Subset.rfl,e,mul_one,prod_mul_distrib,a,b]

theorem dead (k : Fin n → Fin m → ℝ) (S : Finset (Fin n)) (w : Scene n m)
    (h : gate t w = 0) (f : ∃ i ∈ S, t ∈ insert i (G i)) :
    (∏ i ∈ S, s.row k i w) = 0 := by
  obtain ⟨i,hi,g⟩ := f
  exact prod_eq_zero hi (by simp [row,guard,g,h])

theorem partial_zero (k : Fin n → Fin m → ℝ) (S : Finset (Fin n)) (ns : S ≠ ∅)
    (ne : S ≠ s.net.H) (T : Finset (Scene n m)) (P : Scene n m → ℝ)
    (keep : ∀ i ∉ V, i ≠ t → ∀ j w, w ∈ T → reverseBit w i j ∈ T)
    (inv : ∀ i ∉ V, i ≠ t → ∀ j w, P (reverseBit w i j) = P w)
    (onT : (∀ j w, w ∈ T → reverseBit w t j ∈ T) ∧
        (∀ j w, P (reverseBit w t j) = P w) ∨
      ∀ w ∈ T, gate t w = 0 ∨ P w = 0) :
    ∑ w ∈ T, P w * ∏ i ∈ S, s.row k i w = 0 := by
  by_cases sub : S ⊆ s.net.H
  case neg =>
    obtain ⟨i,hi,ni⟩ := not_subset.mp sub
    exact sum_eq_zero fun w _ => by rw [prod_eq_zero hi (by simp [row,ni]),mul_zero]
  obtain ⟨⟨i,j⟩,e,c⟩ := s.boundary S sub ne ns
  have nv : i ∉ V := (s.net.edge _ e).2.2.1
  have go (mem : ∀ w ∈ T, reverseBit w i j ∈ T)
      (eq : ∀ w, P (reverseBit w i j) = P w) :
      ∑ w ∈ T, P w * ∏ i ∈ S, s.row k i w = 0 := by
    apply vanish _ _ (fun w => reverseBit w i j) (fun w => (reverse_prop w i j).1) mem
    intro w
    rw [eq,s.edge_flip k _ sub e c,mul_neg]
  by_cases it : i = t
  case neg => exact go (keep i nv it j) (inv i nv it j)
  subst i
  rcases onT with ⟨mem,eq⟩|off
  · exact go (mem j) (eq j)
  apply sum_eq_zero; intro w hw
  rcases off w hw with h|h
  · rw [s.dead k S w h,mul_zero]
    by_cases u : t ∈ S
    · exact ⟨_,u,mem_insert_self _ _⟩
    have v : j ∈ S := by_contra fun n => c (iff_of_false u n)
    exact ⟨j,v,mem_insert_of_mem (s.net.edge _ e).2.2.2⟩
  rw [h,zero_mul]

variable {k : Fin n → Fin m → ℝ}

def scale (s : Switch G V t D) : ℝ := (1/2 : ℝ)^s.net.H.card / 2

theorem scale_pos : 0 < s.scale := div_pos (pow_pos (by norm_num) _) (by norm_num)
theorem scale_lt : s.scale < 1 := by
  have h : (1/2 : ℝ)^s.net.H.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold scale; linarith

theorem expand (k : Fin n → Fin m → ℝ) (T : Finset (Scene n m)) (P : Scene n m → ℝ)
    (U : Finset (Fin n)) (keep : ∀ i ∉ V, i ≠ t → ∀ j w, w ∈ T → reverseBit w i j ∈ T)
    (inv : ∀ i ∉ V, i ≠ t → ∀ j w, P (reverseBit w i j) = P w)
    (onT : (∀ j w, w ∈ T → reverseBit w t j ∈ T) ∧
        (∀ j w, P (reverseBit w t j) = P w) ∨
      ∀ w ∈ T, gate t w = 0 ∨ P w = 0) :
    (∑ w ∈ T, P w * ∏ i ∈ U, (1 + 1/2 * s.row k i w)) =
    (∑ w ∈ T, P w) + if s.net.H ⊆ U then
      (1/2 : ℝ)^s.net.H.card * ∑ w ∈ T, P w * (gate t w * sig D k w) else 0 := by
  have ex (w : Scene n m) : (∏ i ∈ U, (1 + 1/2 * s.row k i w)) =
      ∑ S ∈ U.powerset, (1/2 : ℝ)^S.card * ∏ i ∈ S, s.row k i w := by
    simp only [add_comm (1 : ℝ) _,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  rw [sum_congr rfl (fun w _ => congrArg (P w * ·) (ex w))]
  simp only [mul_sum]
  rw [sum_comm,← add_sum_erase _ _ (mem_powerset.mpr (empty_subset _))]
  simp only [card_empty,pow_zero,prod_empty,one_mul,mul_one]
  apply congrArg (_ + ·)
  have ne : s.net.H ≠ ∅ := ne_empty_iff_nonempty.mpr ⟨_,s.net.start⟩
  have z (S) (hs : S ∈ U.powerset.erase ∅) (sn : S ≠ s.net.H) :
      (∑ w ∈ T, P w * ((1/2 : ℝ)^S.card * ∏ i ∈ S, s.row k i w)) = 0 := by
    simp only [mul_left_comm (P _) ((1/2 : ℝ)^S.card),← mul_sum,
      s.partial_zero k S (mem_erase.mp hs).1 sn T P keep inv onT,mul_zero]
  split
  next h =>
    rw [sum_eq_single_of_mem _ (mem_erase.mpr ⟨ne,mem_powerset.mpr h⟩) z]
    apply sum_congr rfl
    intro w _
    rw [s.total_rows,mul_left_comm]
  next h => exact sum_eq_zero fun S hs => z S hs (by rintro rfl; exact h (mem_powerset.mp (mem_erase.mp hs).2))

theorem sig_reverse (i) (hi : i ∈ D) (k : Fin n → Fin m → ℝ) (w : Scene n m) :
    sig D k (reverseBit w i i) = -sig D k w := by
  have r := reverse_prop w i i
  unfold sig
  rw [← mul_prod_erase _ _ hi,← mul_prod_erase D _ hi]
  simp only [r.2.2.1,show core (reverseBit w i i i) = core (w i) from congrFun r.2.1 i,neg_mul]
  congr 2
  apply prod_congr rfl
  intro j hj
  have n := (mem_erase.mp hj).1
  rw [r.2.2.2 _ _ (by simp [n]),show core (reverseBit w i i j) = core (w j) from congrFun r.2.1 j]

theorem inv_mass (M : Model G (fun _ => Fin m)) (i j) (w : Scene n m) :
    (wide M).joint (reverseBit w i j) = (wide M).joint w := by
  apply prod_congr rfl
  intro a _
  have e := (reverse_prop w i j).2.1
  have h : core (reverseBit w i j a) = core (w a) := congrFun e a
  simp only [wide,e,h]

theorem inv_mem (x : Scene n m) (i) (ni : i ∉ U) (j w)
    (h : w ∈ agree U x) : reverseBit w i j ∈ agree U x := by
  refine mem_agree.mpr fun a ha => ?_
  rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha ni),mem_agree.mp h a ha]

theorem joint (M : Model G (fun _ => Fin m)) (bd : ∀ i v, |k i v| ≤ 1) (w : Scene n m) :
    (s.model M k bd).joint w = (wide M).joint w * ∏ i, (1 + 1/2 * s.row k i w) := by
  simp only [Model.joint,model,prod_mul_distrib,Function.update_eq_self]

theorem marg_sub (M : Model G (fun _ => Fin m)) (bd : ∀ i v, |k i v| ≤ 1)
    (x : Scene n m) (uv : U ⊆ V) (miss : ¬ D ⊆ U) :
    marg (s.model M k bd).joint U x = marg (wide M).joint U x := by
  simp only [marg_eq_agree,s.joint M bd]
  rw [s.expand k _ _ _ (fun i ni _ => inv_mem x i (fun h => ni (uv h)))
    (fun i _ _ => inv_mass M i) (Or.inl ⟨inv_mem x t (fun h => s.nt (uv h)),inv_mass M t⟩),
    ite_eq_left (subset_univ _)]
  obtain ⟨i,hi,ni⟩ := not_subset.mp miss
  have ne := ne_of_mem_of_not_mem (s.dv hi) s.nt
  have e : (∑ w ∈ agree U x, (wide M).joint w * (gate t w * sig D k w)) = 0 := by
    apply vanish _ _ (fun w => reverseBit w i i) (fun w => (reverse_prop w i i).1) (inv_mem x i ni i)
    intro w
    have g : gate t (reverseBit w i i) = gate t w := by
      unfold gate; rw [(reverse_prop w i i).2.2.2 _ _ (by simp [ne.symm])]
    rw [inv_mass,g,sig_reverse _ hi,mul_neg,mul_neg]
  rw [e,mul_zero,add_zero]

theorem marg_V (M : Model G (fun _ => Fin m)) (bd : ∀ i v, |k i v| ≤ 1) (x : Scene n m) :
    marg (s.model M k bd).joint V x =
      marg (wide M).joint V x * (1 + s.scale * sig D k x) := by
  simp only [marg_eq_agree,s.joint M bd]
  rw [s.expand k _ _ _ (fun i ni _ => inv_mem x i ni)
    (fun i _ _ => inv_mass M i) (Or.inl ⟨inv_mem x t s.nt,inv_mass M t⟩),ite_eq_left (subset_univ _)]
  have eq (w : Scene n m) (hw : w ∈ agree V x) : sig D k w = sig D k x :=
    prod_congr rfl (fun j hj => by rw [mem_agree.mp hw j (s.dv hj)])
  have p := vanish (agree V x) (fun w => (wide M).joint w * (gate t w - 1/2))
    (fun w => reverseBit w t t) (fun w => (reverse_prop w t t).1) (inv_mem x t s.nt t) (by
      intro w
      rw [inv_mass,gate,gate,(reverse_prop w t t).2.2.1]
      unfold tint; split <;> norm_num <;> ring)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,sub_eq_zero] at p
  rw [sum_congr rfl (fun w hw => show (wide M).joint w * (gate t w * sig D k w) =
    (wide M).joint w * gate t w * sig D k x by rw [eq w hw,mul_assoc]),← sum_mul,p]
  unfold scale; ring

theorem marg_W (M : Model G (fun _ => Fin m)) (bd : ∀ i v, |k i v| ≤ 1)
    (x : Scene n m) (hx : gate t x = 0) (su : U ⊆ V) (f : Vec n m → ℝ) :
    marg (fun w => (s.model M k bd).joint w * f (core ∘ w)) (insert t U) x =
    marg (fun w => (wide M).joint w * f (core ∘ w)) (insert t U) x := by
  let W := insert t U
  let P (w : Scene n m) := (wide M).joint w * f (core ∘ w)
  have off (w) (h : w ∈ agree W x) : gate t w = 0 := by
    rw [gate,mem_agree.mp h t (mem_insert_self _ _)]
    exact hx
  have e := s.expand k (agree W x) P univ
    (fun i ni ne => inv_mem x i (by simp [W,show i ∉ U from fun a => ni (su a),ne]))
    (by intro i ni ne j w; unfold P; rw [inv_mass,(reverse_prop w i j).2.1])
    (Or.inr (fun w hw => Or.inl (off w hw)))
  have z : ∑ w ∈ agree W x, P w * (gate t w * sig D k w) = 0 :=
    sum_eq_zero (fun w hw => by rw [off w hw,zero_mul,mul_zero])
  rw [ite_eq_left (subset_univ _),z,mul_zero,add_zero] at e
  rw [marg_eq_agree,marg_eq_agree,← e]
  apply sum_congr rfl; intro w _
  rw [s.joint M bd,mul_right_comm]

theorem plain_W (M : Model G (fun _ => Fin m)) (bd : ∀ i v, |k i v| ≤ 1)
    (x : Scene n m) (hx : gate t x = 0) (su : U ⊆ V) :
    marg (s.model M k bd).joint (insert t U) x = marg (wide M).joint (insert t U) x := by
  simpa only [mul_one] using s.marg_W M bd x hx su (fun _ => 1)

theorem effect (M : Model G (fun _ => Fin m)) (bd : ∀ i v, |k i v| ≤ 1)
    (x : Scene n m) (hx : gate t x = 0) (f : Vec n m → ℝ) :
    (∑ w, (s.model M k bd).doJoint {t} x w * f (core ∘ w)) =
    ∑ w, M.doJoint {t} (core ∘ x) w * f w := by
  let P (w : Scene n m) := (wide M).doJoint {t} x w * f (core ∘ w)
  let U := univ \ ({t} : Finset (Fin n))
  have onT (w : Scene n m) (_ : w ∈ univ) : gate t w = 0 ∨ P w = 0 := by
    by_cases ht : w t = x t
    · left; rw [gate,ht]; exact hx
    right; simp [P,Model.doJoint,ht]
  have inv (i) (_ : i ∉ V) (it : i ≠ t) (j w) : P (reverseBit w i j) = P w := by
    have r := reverse_prop w i j
    have g (a) : (wide M).cpt a (reverseBit w i j) (reverseBit w i j a) =
        (wide M).cpt a w (w a) := by
      simp only [wide,r.2.1,show core (reverseBit w i j a) = core (w a) from congrFun r.2.1 a]
    simp only [P,Model.doJoint,mem_singleton,forall_eq,r.2.1,g,
      show reverseBit w i j t = w t by simp [reverseBit,it.symm]]
  have n : ¬ s.net.H ⊆ U := fun h => (mem_sdiff.mp (h s.net.start)).2 (mem_singleton_self _)
  have e := s.expand k univ P U (fun _ _ _ _ _ _ => mem_univ _) inv (Or.inr onT)
  rw [ite_eq_right n,add_zero] at e
  rw [← projected_do s.ac,← e]
  apply sum_congr rfl
  intro w _
  simp only [P,Model.doJoint,model,Function.update_eq_self,prod_mul_distrib]
  split
  · rw [mul_right_comm]
  simp

theorem core_mean (M : Model G (fun _ => Fin m)) (bd : ∀ i v, |k i v| ≤ 1)
    (x : Scene n m) (hx : gate t x = 0) (su : U ⊆ V) (f : Vec n m → ℝ) :
    marg (fun w => (s.model M k bd).joint w * f (core ∘ w)) (insert t U) x /
      marg (s.model M k bd).joint (insert t U) x =
    marg (fun w => M.joint w * f w) (insert t U) (core ∘ x) / marg M.joint (insert t U) (core ∘ x) := by
  rw [s.marg_W M bd x hx su,s.plain_W M bd x hx su,wide_ratio]

theorem sign_square (k : Fin n → Fin m → ℝ) (w : Scene n m) :
    sig D k w * sig D k w = ∏ i ∈ D, (k i (core (w i)) * k i (core (w i))) := by
  unfold sig
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  unfold tint; split <;> ring


def boost (D : Finset (Fin n)) (k : Fin n → Fin m → ℝ) (l : ℝ) (u : Vec n m) :=
  1 / (1 - l*l * ∏ i ∈ D, (k i (u i) * k i (u i)))

theorem twice {k : Fin n → Fin m → ℝ} (bd : ∀ i v, |k i v| ≤ 1) (w : Scene n m) :
    1 / (1 + s.scale * sig D k w) + 1 / (1 - s.scale * sig D k w) =
      2 * boost D k s.scale (core ∘ w) := by
  let u := s.scale * sig D k w
  have sq : u*u = s.scale*s.scale * ∏ i ∈ D, k i (core (w i)) * k i (core (w i)) := by
    unfold u; rw [mul_mul_mul_comm,sign_square]
  have h : |u| < 1 := by
    unfold u; rw [abs_mul,abs_of_pos s.scale_pos]
    refine lt_of_le_of_lt (mul_le_of_le_one_right s.scale_pos.le ?_) s.scale_lt
    apply absprod
    intro i _; rw [abs_mul,abs_tint,one_mul]; exact bd _ _
  have a : 0 < 1+u := by linarith [(abs_lt.mp h).1]
  have b : 0 < 1-u := by linarith [(abs_lt.mp h).2]
  change 1 / (1+u) + 1 / (1-u) = _
  rw [div_add_div _ _ a.ne' b.ne',show (1+u)*(1-u) = 1-u*u by ring,
    show 1*(1-u) + (1+u)*1 = 2 by ring,sq]
  simp only [boost,Function.comp_apply]; ring

theorem average_bit (jd : j ∈ D) (jb : j ∈ B) (bd : ∀ i v, |k i v| ≤ 1) (x : Scene n m)
    (F : Scene n m → ℝ) (same : ∀ w, F (reverseBit w j j) = F w) :
    (∑ w ∈ off B x, F w * (1 / (1 + s.scale * sig D k w))) =
    ∑ w ∈ off B x, F w * boost D k s.scale (core ∘ w) := by
  let g (w : Scene n m) := F w * (1 / (1 + s.scale * sig D k w))
  have mem (w : Scene n m) (hw : w ∈ off B x) : reverseBit w j j ∈ off B x := by
    simp only [off,mem_filter,mem_univ,true_and] at hw ⊢
    intro a ha
    rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem jb ha).symm,hw _ ha]
  have flip : ∑ w ∈ off B x, g (reverseBit w j j) = ∑ w ∈ off B x, g w :=
    sum_nbij' (fun w => reverseBit w j j) (fun w => reverseBit w j j) mem mem
      (fun w _ => (reverse_prop w j j).1) (fun w _ => (reverse_prop w j j).1) (fun _ _ => rfl)
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [two_mul]
  conv_lhs => lhs; rw [← flip]
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl; intro w _
  unfold g
  rw [same,sig_reverse _ jd,mul_neg,← sub_eq_add_neg,add_comm,← mul_add,s.twice bd,mul_left_comm]

theorem cond_invariant (ev : V = A ∪ B) (M : Model G (fun _ => Fin m))
    (bd : ∀ i v, |k i v| ≤ 1) (miss : ¬ D ⊆ B) (x : Scene n m) :
    cond (s.model M k bd).joint B ∅ x = cond (wide M).joint B ∅ x := by
  rw [cond,cond,union_empty,s.marg_sub M bd x (by rw [ev]; exact subset_union_right) miss,
    s.marg_sub M bd x (empty_subset _) (fun h => miss (h.trans (empty_subset _)))]

def flag (U : Finset (Fin n)) (x w : Vec n m) (z : ℝ) : ℝ :=
  if ∀ i ∈ U, w i = x i then 1 else 1 - z*z

def mask (U : Finset (Fin n)) (x : Vec n m) (j : Fin n) (r : ℝ) (i : Fin n) (v : Fin m) : ℝ :=
  if i ∈ U ∧ v ≠ x i then 0 else if i = j then r else 1

theorem mask_bd (U : Finset (Fin n)) (x : Vec n m) (j : Fin n) {r : ℝ}
    (h : |r| ≤ 1) (i v) : |mask U x j r i v| ≤ 1 := by
  unfold mask; split_ifs <;> simp [h]

theorem flag_eq (d : U ⊆ D) (jd : j ∈ D) (x w : Vec n m) (z : ℝ) (hz : 0 < z) (zl : z < s.scale) :
    boost D (mask U x j (z / s.scale)) s.scale w = (1 / (1-z*z)) * flag U x w z := by
  have lt := zl.trans s.scale_lt
  have ne := (sub_pos.mpr ((mul_lt_mul_of_pos_left lt hz).trans (by simpa using lt))).ne'
  unfold boost flag
  split
  next h =>
    have a (i) : mask U x j (z / s.scale) i (w i) = if i = j then z / s.scale else 1 := by
      simp [mask,show ¬ (i ∈ U ∧ w i ≠ x i) from fun g => g.2 (h i g.1)]
    simp only [a]
    have e : (∏ i ∈ D, (if i = j then z / s.scale else 1) * (if i = j then z / s.scale else 1)) =
        (z / s.scale) * (z / s.scale) := by rw [prod_mul_distrib]; simp [prod_ite_eq',jd]
    rw [e,mul_mul_mul_comm,mul_div_cancel₀ _ s.scale_pos.ne',mul_one]
  next h =>
    obtain ⟨i,hi,ne'⟩ : ∃ i ∈ U, w i ≠ x i := by
      by_contra hn; exact h fun i hi => by_contra fun u => hn ⟨i,hi,u⟩
    rw [prod_eq_zero (d hi) (by simp [mask,hi,ne']),mul_zero,sub_zero,div_mul_cancel₀ _ ne]
    norm_num


end Switch
end
end Post27
namespace Post27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n m : ℕ} {G J : Graph (Fin n)} {V A B H U : Finset (Fin n)}
    {i j t y h a : Fin n} {R : Fin 4 → Finset (Fin n)}
variable {D : Finset (Fin n)}

def delta (M : Model G (fun _ => Fin m)) (t y : Fin n) (A : Finset (Fin n))
    (g : Fin m → ℝ) (x z : Vec n m) :=
  marg (fun w => M.joint w * g (w y)) (insert t A) z / marg M.joint (insert t A) z -
    ∑ w, M.doJoint {t} x w * g (w y)

def cost (M : Model G (fun _ => Fin m)) (t y : Fin n) (A B : Finset (Fin n))
    (g : Fin m → ℝ) (x z : Vec n m) :=
  cond M.joint A ∅ z * (cond M.joint B ∅ z *
    (cond M.joint {t} (A ∪ B) z * delta M t y A g x z))

theorem cost_sum (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun _ => Fin m)) (g : Fin m → ℝ) (x : Vec n m) :
    ∑ z ∈ off (R 2 ∪ R 3) x, cost M t y (R 2) (R 3) g x z = 0 := by
  have e := sub_eq_zero.mpr (weighted_valid27 hr (hv (fun _ => m)) M g x)
  unfold denominator27 at e
  rw [mul_sum,← sum_sub_distrib] at e
  rw [← e]
  refine sum_congr rfl fun z _ => ?_
  simp only [cost,delta,union_comm (R 2) ({t} : Finset _),singleton_union,
    mul_comm (g _)]
  ring

namespace Switch
variable (s : Switch G V t D)
theorem boosted (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = R 2 ∪ R 3) (ma : ¬ D ⊆ R 2) (mb : ¬ D ⊆ R 3)
    (M : Model G (fun _ => Fin m)) (g : Fin m → ℝ) (x : Vec n m)
    {k : Fin n → Fin m → ℝ} (bd : ∀ i v, |k i v| ≤ 1) :
    ∑ z ∈ off (R 2 ∪ R 3) x, cost M t y (R 2) (R 3) g x z *
      boost D k s.scale z = 0 := by
  let u : Scene n m := fun i => paint n m (x i,fun _ => false)
  have ux : core ∘ u = x := by ext; simp [u,core]
  have gu : gate t u = 0 := by norm_num [u,gate,tint]
  let N := s.model M k bd
  have nv := s.nt
  rw [ev] at nv
  have gu' (z) (hz : z ∈ off (R 2 ∪ R 3) u) : gate t z = 0 := by
    simp only [off,mem_filter] at hz
    rw [gate,hz.2 t nv]
    exact gu
  let r (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n
  let c := r (insert t V) / r V
  have wc (z : Scene n m) :
      cond (wide M).joint {t} V z = c * cond M.joint {t} V (core ∘ z) := by
    have e (S : Finset (Fin n)) : marg (wide M).joint S z = r S * marg M.joint S (core ∘ z) := by
      simpa only [mul_one] using wide_marg M S z (fun _ => 1)
    rw [cond,cond,singleton_union,e,e,div_mul_div_comm]
  have ne : c ≠ 0 := by
    intro h
    have e := wc u
    rw [h,zero_mul,cond] at e
    exact (div_pos (positive_margin _ _ _) (positive_margin _ _ _)).ne' e
  have tr (z : Scene n m) (hz : gate t z = 0) :
      cond N.joint {t} (R 2 ∪ R 3) z =
      c * cond M.joint {t} (R 2 ∪ R 3) (core ∘ z) * (1 / (1 + s.scale * sig D k z)) := by
    rw [← ev,← wc,cond,cond,singleton_union,s.plain_W M bd z hz Subset.rfl,s.marg_V M bd]
    simp only [div_eq_mul_inv,mul_inv,one_mul,mul_assoc]
  have dt (z : Scene n m) (hz : gate t z = 0) :
      delta N t y (R 2) (g ∘ core) u z = delta M t y (R 2) g x (core ∘ z) := by
    have h := s.core_mean M bd z hz (show R 2 ⊆ V by rw [ev]; exact subset_union_left)
      (fun w => g (w y))
    have q := s.effect M bd u gu (fun w => g (w y))
    rw [ux] at q
    exact congrArg₂ (· - ·) h q
  let f (w) := cond M.joint {t} (R 2 ∪ R 3) w * delta M t y (R 2) g x w
  let L (w : Scene n m) := cond (wide M).joint (R 2) ∅ w *
    (cond (wide M).joint (R 3) ∅ w * f (core ∘ w))
  have same (w : Scene n m) (i) : L (reverseBit w i i) = L w := by
    have e (S : Finset (Fin n)) (z : Scene n m) :
        marg (wide M).joint S z = r S * marg M.joint S (core ∘ z) := by
      simpa only [mul_one] using wide_marg M S z (fun _ => 1)
    simp only [L,cond,e,(reverse_prop w i i).2.1]
  obtain ⟨j,jd,_⟩ := not_subset.mp ma
  have eq := cost_sum hr hv N (g ∘ core) u
  have e : (∑ z ∈ off (R 2 ∪ R 3) u, cost N t y (R 2) (R 3) (g ∘ core) u z) =
      c * ∑ z ∈ off (R 2 ∪ R 3) u, L z * (1 / (1 + s.scale * sig D k z)) := by
    rw [mul_sum]
    refine sum_congr rfl fun z hz => ?_
    rw [cost,tr z (gu' z hz),dt z (gu' z hz),
      s.cond_invariant (ev.trans (union_comm _ _)) M bd ma,
      s.cond_invariant ev M bd mb]
    unfold L f
    ring
  rw [e,s.average_bit jd (ev ▸ s.dv jd) bd u L (fun w => same w j)] at eq
  have z := (mul_eq_zero.mp eq).resolve_left ne
  have h := projected_adjust M u (binding_apart hr).2.1 (hr.disjoint 2 3 (by decide))
    (fun w => f w * boost D k s.scale w)
  rw [ux] at h
  simp only [cost,L,f,← mul_assoc] at h z ⊢
  exact h.symm.trans z

end Switch
end
end Post27
namespace Post27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n m : ℕ} {G J : Graph (Fin n)} {V A B H U : Finset (Fin n)}
    {i j t y h a : Fin n} {R : Fin 4 → Finset (Fin n)}
variable {D : Finset (Fin n)}
namespace Switch
variable (s : Switch G V t D)
include s in
theorem pin (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = R 2 ∪ R 3) (ma : ¬ D ⊆ R 2) (mb : ¬ D ⊆ R 3)
    (M : Model G (fun _ => Fin m)) (g : Fin m → ℝ) (x : Vec n m)
    (su : U ⊆ D) :
    ∑ z ∈ off (V \ U) x, cost M t y (R 2) (R 3) g x z = 0 := by
  classical
  obtain ⟨j,jd,_⟩ := not_subset.mp ma
  let r := s.scale / 2
  have rp : 0 < r := half_pos s.scale_pos
  have rl : r < s.scale := half_lt_self s.scale_pos
  have bd : |r / s.scale| ≤ 1 := by
    rw [abs_of_pos (div_pos rp s.scale_pos),div_le_one s.scale_pos]
    exact rl.le
  have e := s.boosted hr hv ev ma mb M g x (mask_bd U x j bd)
  have z := cost_sum hr hv M g x
  let f := cost M t y (R 2) (R 3) g x
  have h : off (V \ U) x = (off (R 2 ∪ R 3) x).filter (fun w => ∀ i ∈ U, w i = x i) := by
    ext w
    simp only [off,mem_filter,mem_univ,true_and,mem_sdiff,ev]
    constructor
    · exact fun g => ⟨fun i hi => g i (fun a => hi a.1),fun i hi => g i (fun a => a.2 hi)⟩
    rintro ⟨a,b⟩ i hi
    by_cases l : i ∈ U
    · exact b i l
    exact a i (fun q => hi ⟨q,l⟩)
  have l : 1-r*r ≠ 0 := (sub_pos.mpr
    ((mul_lt_mul_of_pos_left (rl.trans s.scale_lt) rp).trans (by simpa using rl.trans s.scale_lt))).ne'
  have p (w) : f w * boost D (mask U x j (r / s.scale)) s.scale w =
      f w + (r*r / (1-r*r)) * (if ∀ i ∈ U, w i = x i then f w else 0) := by
    rw [s.flag_eq su jd x w r rp rl,flag]
    split
    · rw [mul_one,← mul_div_assoc (f w) 1 (1-r*r),div_mul_eq_mul_div (r*r) (1-r*r) (f w)]
      apply (div_eq_iff l).mpr
      rw [add_mul,div_mul_cancel₀ _ l]
      ring
    · rw [div_mul_cancel₀ _ l,mul_one,mul_zero,add_zero]
  change ∑ w ∈ off (R 2 ∪ R 3) x, f w * _ = 0 at e
  simp only [p,sum_add_distrib,← mul_sum] at e
  change ∑ w ∈ off (R 2 ∪ R 3) x, f w = 0 at z
  rw [z,zero_add] at e
  rw [h,sum_filter]
  exact (mul_eq_zero.mp e).resolve_left (div_ne_zero (mul_ne_zero rp.ne' rp.ne') l)
end Switch

/-- A treatment component touching the conditioned variables. -/
def boundary (G : Graph (Fin n)) (V : Finset (Fin n)) (t : Fin n) :=
  scope G (band G V t) ∩ V

theorem outside (nt : t ∉ V) (ht : t ∈ ancestors G V) (su : U ⊆ V)
    (dis : Disjoint (scope G (band G V t)) U) :
    DSep G {t} U (V \ U) := by
  apply sep_coloring (fun i => i ∈ band G V t ∧ i ∉ V)
  · intro i hi; rw [mem_singleton.mp hi]; exact ⟨in_band.mpr clan_self,nt⟩
  · exact fun i hi g => g.2 (su hi)
  rw [union_assoc,union_sdiff_self_eq_union,union_eq_right.mpr su]
  intro c hc i hi ni j hj nj
  have cv : c ∈ ancestors G V := by
    refine back_prop G ({t} ∪ V) (fun i => i ∈ ancestors G V) ?_ ?_ c hc
    · intro i hi
      rcases mem_union.mp hi with h|h
      · rwa [mem_singleton.mp h]
      exact seed_mem_ancestors _ _ h
    exact fun _ h _ e => ancestors_parent_closed _ _ h e
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ V \ U) :
      (k ∈ band G V t ∧ k ∉ V) ↔ c ∈ band G V t := by
    have f (z : c ∈ band G V t) : k ∉ V := fun kv =>
      nk (mem_sdiff.mpr ⟨kv,disjoint_left.mp dis (in_scope.mpr ⟨c,z,hk⟩)⟩)
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun z => ⟨z,f z⟩⟩
    exact ⟨fun z => in_band.mpr ((clan_edge cv e z.2).mp (in_band.mp z.1)),
      fun z => ⟨in_band.mpr ((clan_edge cv e (f z)).mpr (in_band.mp z)),f z⟩⟩
  exact (aux _ hi ni).trans (aux _ hj nj).symm

theorem mixed (hr : Binding R t y) (ev : V = R 2 ∪ R 3) (ht : t ∈ ancestors G V)
    (h2 : ¬ DSep G {t} (R 2) (R 3)) (h3 : ¬ DSep G {t} (R 3) (R 2)) :
    ¬ boundary G V t ⊆ R 2 ∧ ¬ boundary G V t ⊆ R 3 := by
  have ab := hr.disjoint 2 3 (by decide)
  have nt := (dates hr ev).1
  constructor
  · intro h
    have e := outside (U := R 3) nt ht (by rw [ev]; exact subset_union_right)
      (disjoint_left.mpr fun i hi a => disjoint_left.mp ab
        (h (mem_inter.mpr ⟨hi,by rw [ev];exact mem_union_right _ a⟩)) a)
    rw [ev,union_sdiff_distrib,sdiff_self,bot_eq_empty,union_empty,sdiff_eq_self_of_disjoint ab] at e
    exact h3 e
  intro h
  have e := outside (U := R 2) nt ht (by rw [ev]; exact subset_union_left)
    (disjoint_left.mpr fun i hi a => disjoint_right.mp ab
      (h (mem_inter.mpr ⟨hi,by rw [ev];exact mem_union_left _ a⟩)) a)
  rw [ev,union_sdiff_distrib,sdiff_self,bot_eq_empty,empty_union,sdiff_eq_self_of_disjoint ab.symm] at e
  exact h2 e
end
end Post27
namespace Post27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n m : ℕ} {G J : Graph (Fin n)} {V A B H U : Finset (Fin n)}
    {i j t y h a : Fin n} {R : Fin 4 → Finset (Fin n)}
variable {E D : Finset (Fin n)}

theorem pin_set (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced27 G R)
    (ev : V = R 2 ∪ R 3) (ht : t ∈ ancestors G V)
    (h2 : ¬ DSep G {t} (R 2) (R 3)) (h3 : ¬ DSep G {t} (R 3) (R 2)) :
    ∃ E U, R 2 = E ∪ U ∧ Disjoint E U ∧ DSep G {t} E (U ∪ R 3) ∧
      (∀ (m : ℕ) (M : Model G (fun _ => Fin m)) (g : Fin m → ℝ) (x : Vec n m),
        ∑ z ∈ off E x, cost M t y (R 2) (R 3) g x z = 0) ∧
      E = R 2 \ scope G (band G V t) := by
  let D := boundary G V t
  have dv : D ⊆ V := inter_subset_right
  have sd : D ⊆ scope G (band G V t) := inter_subset_left
  have nd : t ∉ V := (dates hr ev).1
  have bd : R 3 ⊆ D := by
    intro b hb
    have bv : b ∈ V := by rw [ev];exact mem_union_right _ hb
    refine mem_inter.mpr ⟨?_,bv⟩
    by_contra hn
    have e := outside nd ht (singleton_subset_iff.mpr bv) (disjoint_singleton_right.mpr hn)
    rw [ev,union_sdiff_distrib,sdiff_eq_self_of_disjoint
      (disjoint_singleton_right.mpr (disjoint_right.mp (hr.disjoint 2 3 (by decide)) hb))] at e
    exact (reduced27_B_links hr red hb).1 e
  obtain ⟨s⟩ := switches hg nd ht dv
    (fun _ h => mem_inter.mpr ⟨self_scope (mem_inter.mp h).1,(mem_inter.mp h).2⟩) sd
  obtain ⟨ma,mb⟩ := mixed hr ev ht h2 h3
  let E := V \ D
  let U := R 2 ∩ D
  have ee : E = R 2 \ scope G (band G V t) := by
    ext i
    simp only [E,mem_sdiff]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨(mem_union.mp (ev ▸ a : i ∈ R 2 ∪ R 3)).resolve_right (fun h => b (bd h)),
        fun h => b (mem_inter.mpr ⟨h,a⟩)⟩
    exact fun h => ⟨by rw [ev];exact mem_union_left _ h.1,fun a => h.2 (sd a)⟩
  have de : D = U ∪ R 3 := by
    ext i
    constructor
    · intro a
      exact mem_union.mpr ((mem_union.mp (ev ▸ dv a : i ∈ R 2 ∪ R 3)).imp_left
        (fun h => mem_inter.mpr ⟨h,a⟩))
    exact fun h => (mem_union.mp h).elim (fun a => (mem_inter.mp a).2) (fun a => bd a)
  refine ⟨E,U,?_,disjoint_left.mpr (fun _ a b => (mem_sdiff.mp a).2 (mem_inter.mp b).2),?_,
    fun m M g x => s.pin hr hv ev ma mb M g x Subset.rfl,ee⟩
  · ext i; constructor
    · intro h
      by_cases q : i ∈ D
      · exact mem_union_right _ (mem_inter.mpr ⟨h,q⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨by rw [ev]; exact mem_union_left _ h,q⟩)
    intro h
    rw [ee] at h
    exact (mem_union.mp h).elim (fun q => (mem_sdiff.mp q).1) (fun q => (mem_inter.mp q).1)
  · have e := outside (U := E) nd ht sdiff_subset
      (disjoint_right.mpr fun i hi a => (mem_sdiff.mp hi).2 (mem_inter.mpr ⟨a,(mem_sdiff.mp hi).1⟩))
    rw [← de,← show V \ E = D by exact Finset.sdiff_sdiff_eq_self dv]
    exact e

theorem delta_event (M : Model G (fun _ => Fin m)) (x z : Vec n m)
    (h : z y = x y) :
    delta M t y A (fun v => if v = x y then 1 else 0) x z =
      cond M.joint {y} (insert t A) z - M.effect t y x := by
  have eq : marg (fun w => M.joint w * (if w y = x y then 1 else 0)) (insert t A) z =
      marg M.joint ({y} ∪ insert t A) z := by
    rw [← h]
    simp only [marg,sum_filter,singleton_union,forall_mem_insert,
      mul_ite,mul_one,mul_zero,ite_and]
    apply sum_congr rfl;intro w _;split_ifs <;> tauto
  unfold delta
  rw [eq,cond]
  simp [Model.effect,marg,sum_filter]

theorem pinned (hg : Acyclic G) (hr : Binding R t y) (ae : R 2 = E ∪ U)
    (du : Disjoint E U) (ds : DSep G {t} E (U ∪ R 3))
    (h : ∀ (m : ℕ) (M : Model G (fun _ => Fin m)) (g : Fin m → ℝ) (x : Vec n m),
        ∑ z ∈ off E x, cost M t y (R 2) (R 3) g x z = 0)
    (M : Model G (fun _ => Fin m)) (x : Vec n m) :
    (∑ z ∈ off E x, marg M.joint (R 2) z * cond M.joint {y} (insert t (R 2)) z) =
      marg M.joint U x * M.effect t y x := by
  have sub : E ⊆ R 2 := by rw [ae];exact subset_union_left
  have ab := (hr.disjoint 2 3 (by decide)).mono_left sub
  obtain ⟨_,ta,_,ya,_,_⟩ := apart hr
  have ne : t ∉ E := fun a => ta (sub a)
  have pos (X Z) : 0 < cond M.joint X Z x :=
    div_pos (positive_margin M _ _) (positive_margin M _ _)
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (mul_pos (pos (R 3) ∅) (pos {t} (U ∪ R 3))).ne'
  have e := h m M (fun v => if v = x y then 1 else 0) x
  have s : marg M.joint U x = ∑ z ∈ off E x, marg M.joint (R 2) z := by
    rw [ae,sum_marg_set _ du]
  rw [mul_zero,← e,s,sum_mul,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have zy : z y = x y := by
    simp only [off,mem_filter] at hz
    exact hz.2 _ (fun a => ya (sub a))
  have av : R 2 ∪ R 3 = E ∪ (U ∪ R 3) := by rw [ae,union_assoc]
  have d := cond_off27 M.joint (show Disjoint E ({t} ∪ (U ∪ R 3)) by simp [du,ab,ne]) hz
  have b := cond_off27 M.joint (show Disjoint E (R 3 ∪ ∅) by simp [ab]) hz
  have a : cond M.joint (R 2) ∅ z = marg M.joint (R 2) z := by
    rw [cond,union_empty,marg_empty,← M.doJoint_empty z,M.sum_doJoint hg,div_one]
  rw [cost,av,markov hg M ds,d,b,a,delta_event M x z zy]
  ring
end
end Post27
namespace Post27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n m : ℕ} {G J : Graph (Fin n)} {V A B H U : Finset (Fin n)}
    {i j t y h a : Fin n} {R : Fin 4 → Finset (Fin n)}
variable {E K Z : Finset (Fin n)}
private theorem pre_edge (hG : Acyclic G) (pre : t ∉ ancestors G U)
    (hc : i ∈ ancestors G (insert t U)) (e : j ∈ G i) : j ≠ t := by
  rintro rfl
  obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  rcases mem_insert.mp hk with rfl|hk
  · obtain ⟨r,d⟩ := hG
    exact (not_lt_of_ge (reach_rank d p)) (d _ _ e)
  exact pre ((mem_ancestors_iff_reaches _ _ _).mpr ⟨k,hk,p.head e⟩)
theorem local_sep (hG : Acyclic G) (pa : G t ⊆ Z) (pre : t ∉ ancestors G (K ∪ Z)) :
    DSep G {t} K Z := by
  apply sep_coloring (· = t) (by simp)
  · intro k hk eq
    exact pre (seed_mem_ancestors _ _ (mem_union_left _ (eq ▸ hk)))
  intro c hc i hi ni j hj nj
  have u (p) (hp : p ∈ insert c (G c)) (np : p ∉ Z) : p = t ↔ c = t := by
    rcases mem_insert.mp hp with rfl|e
    · rfl
    exact iff_of_false
      (pre_edge hG pre (by simpa [union_assoc] using hc) e)
      (fun ct => np (pa (ct ▸ e)))
  exact (u _ hi ni).trans (u _ hj nj).symm

theorem nonpost (hg : Acyclic G) (no : t ∉ ancestors G (E ∪ U)) :
    DSep (bar G {t}) {t} E U :=
  local_sep (sub_ac hg (sub_bar _ _)) (by simp [bar])
    (fun h => no (anc_sub (sub_bar _ _) Subset.rfl h))

theorem at_root (hg : Acyclic G) (rt : G t = ∅) (ty : t ≠ y)
    (M : Model G (fun _ => Fin m)) (x : Vec n m) :
    M.effect t y x = cond M.joint {y} {t} x := by
  have h : Detached (under G {t}) t := ⟨by simp [under,rt],by simp [under]⟩
  have e := exchange_set27 (card := fun _ => m) hg M (by simp [ty]) (by simp)
    (sepDetached h ty.symm (notMem_empty _) (notMem_empty _)) x
  rw [union_empty] at e
  conv_rhs at e => rw [cond,union_empty,marg_empty,M.sum_doJoint hg,div_one]
  exact e.symm

theorem root_sep_of_pinned (hg : Acyclic G) (hr : Binding R t y) (ae : R 2 = E ∪ U)
    (du : Disjoint E U) (ds : DSep G {t} E (U ∪ R 3))
    (h : ∀ (m : ℕ) (M : Model G (fun _ => Fin m)) (g : Fin m → ℝ) (x : Vec n m),
        ∑ z ∈ off E x, cost M t y (R 2) (R 3) g x z = 0)
    (rt : DSep (bar G {t}) {t} E U) :
    DSep (bar G {t}) {y} U {t} := by
  let J := bar G {t}
  have sj := sub_bar G {t}
  have ac := sub_ac hg sj
  obtain ⟨ty,ta,_,ya,_,_⟩ := apart hr
  rw [ae] at ta ya
  obtain ⟨te,tu⟩ := not_or.mp (mt mem_union.mpr ta)
  obtain ⟨ye,yu⟩ := not_or.mp (mt mem_union.mpr ya)
  apply completeSep ac yu (by simp [tu])
  intro M x
  have h0 := pinned hg hr ae du ds h (M.lift sj) x
  change (∑ z ∈ off E x, marg M.joint (R 2) z * cond M.joint {y} (insert t (R 2)) z) =
      marg M.joint U x * M.effect t y x at h0
  rw [at_root ac (by simp [bar]) ty] at h0
  have a : E ∪ insert y (insert t U) = {y} ∪ insert t (R 2) := by
    rw [ae,singleton_union,union_insert,union_insert]
  have eq : marg M.joint (insert y (insert t U)) x =
      marg M.joint (insert t U) x * cond M.joint {y} {t} x := by
    rw [← sum_marg_set _ (show Disjoint E (insert y (insert t U)) by simp [ye,te,du]),
      show marg M.joint (insert t U) x = cond M.joint {t} U x * marg M.joint U x by
        rw [cond,singleton_union,div_mul_cancel₀ _ (positive_margin _ _ _).ne'],
      mul_assoc,← h0,mul_sum,a]
    refine sum_congr rfl fun z hz => ?_
    have e := markov ac M rt z
    rw [← ae,cond_off27 M.joint (show Disjoint E ({t} ∪ U) by simp [du,te]) hz] at e
    rw [← e,← mul_assoc,cond,div_mul_cancel₀ _ (positive_margin _ _ _).ne',
      singleton_union t,cond,mul_div_cancel₀ _ (positive_margin _ _ _).ne']
  rw [union_comm U,singleton_union,cond,singleton_union,eq,
    mul_div_cancel_left₀ _ (positive_margin _ _ _).ne']
end
end Post27
namespace Cut27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n m : ℕ} {G J : Graph (Fin n)} {V A B H U : Finset (Fin n)}
    {i j t y h a : Fin n} {R : Fin 4 → Finset (Fin n)}
/-- A part outside all treatment-connected rows can be exchanged. -/
theorem cut (nt : t ∉ V) (s : U ⊆ V) (h : ∀ i ∈ U, ¬ Zone G V t t i) :
    DSep (under G U) {t} U (V \ U) := by
  apply sep_coloring (fun i => Zone G V t t i ∧ i ∉ V)
  · intro i hi;rw [mem_singleton.mp hi]
    exact ⟨Or.inl (Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))),nt⟩
  · exact fun i hi g => h i hi g.1
  intro c hc i hi ni j hj nj
  have cg : c ∈ ancestors G ({t,t} ∪ V) := by
    refine anc_sub (sub_under _ _) ?_ hc
    rw [insert_eq_of_mem (mem_singleton_self _)]
    exact union_subset (union_subset subset_union_left (s.trans subset_union_right))
      (sdiff_subset.trans subset_union_right)
  have aux (k) (hk : k ∈ insert c (under G U c)) (nk : k ∉ V \ U) :
      (Zone G V t t k ∧ k ∉ V) ↔ Zone G V t t c := by
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun z => ⟨z,fun v => nk (mem_sdiff.mpr ⟨v,fun x => h _ x z⟩)⟩⟩
    obtain ⟨e,nx⟩ := mem_sdiff.mp e
    have nv : k ∉ V := fun v => nk (mem_sdiff.mpr ⟨v,nx⟩)
    rw [and_iff_left nv]
    exact zone_edge cg e nv
  exact (aux _ hi ni).trans (aux _ hj nj).symm

theorem possible (hr : Binding R t y) (ds : DSep (under G {t}) {t} {y} (R 2))
    (su : U ⊆ R 3) (h : ∀ i ∈ U, ¬ Zone G (R 2 ∪ R 3) t t i) :
    W_4.HoldsSets G (isolateSet R 1 U) := by
  refine (splitB_criterion27 hr U).mpr ⟨ds.symm,?_⟩
  have e := cut (dates hr rfl).1 (su.trans subset_union_right) h
  rwa [union_sdiff_distrib,sdiff_eq_self_of_disjoint
    ((hr.disjoint 2 3 (by decide)).mono_right su)] at e

theorem via (hr : Binding R t y) (ds : DSep (under G {t}) {t} {y} (R 2))
    (su : U ⊆ R 3) (h : ∀ i ∈ U, ¬ Zone G (R 2 ∪ R 3) t t i)
    (cert : H_4 n G (isolateSet R 1 U)) :
    GraphCond.via 1 W_4 ![[0], [1], [2], [3], [4]] H_4 n G R :=
  ⟨U,su,possible hr ds su h, by rw [regroup_identity5_27]; exact cert⟩

end
end Cut27
namespace Post27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 120000
set_option maxRecDepth 4096
variable {n m : ℕ} {G J : Graph (Fin n)} {V A B H U : Finset (Fin n)}
    {i j t y h a : Fin n} {R : Fin 4 → Finset (Fin n)}
variable {E K Z : Finset (Fin n)}

theorem smaller (h : DSep G {t} E Z) (nt : t ∉ Z) (d : Disjoint E Z)
    (sub : K ⊆ E) : DSep G {t} K Z := by
  obtain ⟨P,pt,pe,cl⟩ := moral_region G h
  apply sep_coloring P
  · intro i hi; exact pt _ hi (by rwa [mem_singleton.mp hi])
  · exact fun i hi => pe _ (sub hi) (disjoint_left.mp d (sub hi))
  intro c hc i hi ni j hj nj
  have m := anc_sub (G := G) (J := G) (fun _ => Subset.rfl)
    (union_subset_union (union_subset_union (Subset.refl ({t} : Finset _)) sub) (Subset.refl Z)) hc
  exact ⟨cl _ m _ hi ni _ hj nj,cl _ m _ hj nj _ hi ni⟩

def roles (t y : Fin n) (A B : Finset (Fin n)) : Fin 5 → Finset (Fin n) :=
  ![{t},{y},A,B,∅]

theorem drop (h1 : DSep G {t} {a} ((A \ {a}) ∪ B))
    (h2 : t ∉ ancestors G (A \ {a})) (h3 : DSep (bar G {t}) {a} {t} (A \ {a})) :
    D_4 0 n G (isolateRole (roles t y A B) 0 a) := by
  have eq : isolateRole (roles t y A B) 0 a =
      ![{t},{y},A \ {a},B,∅,{a}] := by
    funext i
    rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 from by decide)
      i with rfl | rfl | rfl | rfl | rfl | rfl
      <;> rfl
  rw [eq]
  simp [D_4,GraphCond.or,Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion, h1,h2,h3]

theorem base (h : DSep (bar G {t}) {y} A {t}) :
    H_4 n G (roles t y A B) := by
  refine GraphCond.PrunedBy.base _ (Or.inl ?_)
  simpa [roles,C_4,Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion] using h

theorem discard (hg : Acyclic G) (dt : DSep G {t} E (U ∪ B))
    (du : Disjoint E (U ∪ B)) (nt : t ∉ U ∪ B)
    (np : t ∉ ancestors G (E ∪ U)) (dy : DSep (bar G {t}) {y} U {t}) :
    H_4 n G (roles t y (E ∪ U) B) := by
  induction E using Finset.induction_on with
  | empty => rw [empty_union]; exact base dy
  | @insert i E ni ih =>
    obtain ⟨nu,ds⟩ := disjoint_insert_left.mp du
    have iu : i ∉ U := fun h => nu (mem_union_left _ h)
    have eq : (insert i E ∪ U) \ {i} = E ∪ U := by
      rw [insert_union,← erase_eq,erase_insert (by simp [ni,iu])]
    have np' : t ∉ ancestors G (E ∪ U) := by
      rw [insert_union] at np
      exact fun e => np (anc_sub (G := G) (J := G) (fun _ => Subset.rfl)
        (subset_insert i _) e)
    refine GraphCond.PrunedBy.step _ 0 i (show i ∈ insert i E ∪ U from mem_union_left _ (mem_insert_self _ _))
      (drop ?_ ?_ ?_) ?_
    · rw [eq,union_assoc]
      simpa [ni] using sepMove dt (mem_insert_self i E)
    · rw [eq]; exact np'
    · rw [eq]
      apply DSep.symm
      apply nonpost hg
      rwa [singleton_union,← insert_union]
    · have er : remove (roles t y (insert i E ∪ U) B) 0 i = roles t y (E ∪ U) B := by
        change Function.update (roles t y (insert i E ∪ U) B) (2 : Fin 5) ((insert i E ∪ U) \ {i}) = _
        rw [eq]
        funext j
        rcases (show ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 from by decide)
          j with rfl | rfl | rfl | rfl | rfl
        · rfl
        · rfl
        · rw [Function.update_self];rfl
        · rfl
        · rfl
      rw [er]
      exact ih (smaller dt nt (disjoint_insert_left.mpr ⟨nu,ds⟩) (subset_insert _ _)) ds np'

end
end Post27
namespace Post27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n m : ℕ} {G J : Graph (Fin n)} {V A B H U : Finset (Fin n)}
    {i j t y h a : Fin n} {R : Fin 4 → Finset (Fin n)}
theorem post (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced27 G R)
    (ht : t ∈ ancestors G (R 2 ∪ R 3))
    (h2 : ¬ DSep G {t} (R 2) (R 3)) (h3 : ¬ DSep G {t} (R 3) (R 2))
    (ok : t ∉ ancestors G (R 2) ∨ R 2 ⊆ scope G (band G (R 2 ∪ R 3) t)) :
    H_4 n G (isolateSet R 1 ∅) := by
  obtain ⟨E,U,ae,du,ds,h,eq⟩ := pin_set hg hr hv red rfl ht h2 h3
  rw [splitB_roles27,hr.treatment,hr.outcome,sdiff_empty]
  change H_4 n G (roles t y (R 2) (R 3))
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  rcases ok with np|sub
  · rw [ae] at np ta ab ⊢
    have dy := root_sep_of_pinned hg hr ae du ds h (nonpost hg np)
    exact discard hg ds (disjoint_union_right.mpr ⟨du,(disjoint_union_left.mp ab).1⟩)
      (by simp [(not_or.mp (mt mem_union.mpr ta)).2,tb]) np dy
  have e : E = ∅ := eq.trans (sdiff_eq_empty_iff_subset.mpr sub)
  rw [e] at ae du ds h
  have dy := root_sep_of_pinned hg hr ae du ds h (sepEmpty (bar G {t}) {t} U)
  rw [empty_union] at ae
  rw [ae]
  exact base dy
end
end Post27
namespace Cut27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n m : ℕ} {G J : Graph (Fin n)} {V A B U : Finset (Fin n)}
    {i j t y h a : Fin n} {R : Fin 4 → Finset (Fin n)}
/-- The remaining cases after the exchange and treatment-component tests.
The pre-treatment case can use any eligible part of B. -/
def Remaining : Prop :=
  ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
    ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
    SetFormula.ValidAll G (F.bindSets R) t y → Reduced27 G R →
    ¬ C.HoldsSets G R → ¬ W_1.HoldsSets G R →
    ¬ W_2.HoldsSets G R → ¬ W_3.HoldsSets G R →
    DSep (under G {t}) {t} {y} (R 2) →
    (t ∉ ancestors G (R 2 ∪ R 3) ∨
      (t ∈ ancestors G (R 2) ∧ ¬ R 2 ⊆ scope G (band G (R 2 ∪ R 3) t))) →
    GraphCond.via 1 W_4 ![[0], [1], [2], [3], [4]] H_4 n G R

theorem reduce (rest : Remaining) : Residual27 := by
  intro n G hg R t y hr hv red hc h1 h2 h3
  obtain ⟨_,nb,_,_,a,_,b⟩ := residual_obstructions27 hg hr hv hc h1 h2 h3
  have ds := Back27.exchange hg hr hv red nb a
  by_cases ht : t ∈ ancestors G (R 2 ∪ R 3)
  · by_cases ok : t ∉ ancestors G (R 2) ∨ R 2 ⊆ scope G (band G (R 2 ∪ R 3) t)
    · exact via hr ds (empty_subset _) (by simp) (Post27.post hg hr hv red ht a b ok)
    exact rest n G hg R t y hr hv red hc h1 h2 h3 ds
      (Or.inr ⟨not_not.mp (not_or.mp ok).1,(not_or.mp ok).2⟩)
  exact rest n G hg R t y hr hv red hc h1 h2 h3 ds (Or.inl ht)

theorem necessary_of_remaining (rest : Remaining) : Formula.SetNecessary F H :=
  necessary_of_residual (reduce rest)

end
end Cut27
namespace Probe27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n m : ℕ} {G J : Graph (Fin n)} {V A B H U : Finset (Fin n)}
    {i j t y h a : Fin n} {R : Fin 4 → Finset (Fin n)}
def avg (P : Vec n m → ℝ) (A : Finset (Fin n)) (y : Fin n) (p : Fin m → ℝ)
    (x : Vec n m) :=
  marg (fun w => P w * p (w y)) A x / marg P A x

def resp (P : Vec n m → ℝ) (A : Finset (Fin n)) (y : Fin n) (p : Fin m → ℝ)
    (x : Vec n m) := avg P A y p x - avg P ∅ y p x

theorem avg_cond (P : Vec n m → ℝ) (ny : y ∉ A) (p : Fin m → ℝ) (x : Vec n m) :
    avg P A y p x = ∑ v, p v * cond P {y} A (Function.update x y v) := by
  rw [weighted_cond27 P ny]
  simp only [avg,mul_comm (p _)]

theorem delta_resp (hg : Acyclic G) (hr : Binding R t y) (sink : ∀ i, t ∉ G i)
    (ds : DSep G {t} {y} (R 2)) (M : Model G (fun _ => Fin m)) (p : Fin m → ℝ) (x z : Vec n m) :
    Post27.delta M t y (R 2) p x z = resp M.joint (R 2) y p z := by
  obtain ⟨ty,_,_,ya,_⟩ := apart hr
  have fst : avg M.joint (insert t (R 2)) y p z = avg M.joint (R 2) y p z := by
    rw [avg_cond _ (by simp [ty.symm,ya]),avg_cond _ ya]
    refine sum_congr rfl fun v _ => ?_
    rw [← singleton_union,markov hg M ds.symm]
  have snd : (∑ w, M.doJoint {t} x w * p (w y)) = avg M.joint ∅ y p z := by
    have e (v : Fin m) : marg (M.doJoint {t} x) {y} (Function.update x y v) =
        marg M.joint {y} (Function.update x y v) := by
      rw [M.doJoint_congr {t} (x0' := Function.update x y v) (by simp [ty]),
        marg_sink_set27 (card := fun _ => m) hg M (by simp [sink]) (by simp [ty])]
    have d := weighted_margin27 (M.doJoint {t} x) (D := ∅) (notMem_empty y) p x
    rw [insert_empty] at d
    simp only [e,marg_empty,mul_comm (p _)] at d
    rw [← d,avg_cond _ (notMem_empty _) p z]
    refine sum_congr rfl fun v _ => ?_
    rw [cond,union_empty,marg_empty,← M.doJoint_empty z,M.sum_doJoint hg,div_one]
    rw [mul_comm]
    congr 1
    apply marg_congr
    simp
  exact congrArg₂ (· - ·) fst snd

theorem resp_agree (P : Vec n m → ℝ) (p : Fin m → ℝ) (y : Fin n)
    {x z : Vec n m} (e : ∀ i ∈ A, x i = z i) :
    resp P A y p x = resp P A y p z := by
  simp only [resp,avg,marg_empty,marg_congr _ A e]

theorem test (hg : Acyclic G) (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (sink : ∀ i, t ∉ G i) (ds : DSep G {t} {y} (R 2))
    (M : Model G (fun _ => Fin m)) (p g : Fin m → ℝ) (x : Vec n m) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z * (cond M.joint (R 3) ∅ z *
      (avg M.joint (R 2 ∪ R 3) t g z * resp M.joint (R 2) y p z))) = 0 := by
  obtain ⟨_,ta,tb,_⟩ := apart hr
  have nt : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
  have eq (v) := Post27.cost_sum hr hv M p (Function.update x t v)
  have e := congrArg (fun f : Fin m → ℝ => ∑ v, g v * f v) (funext eq)
  have re (z : Vec n m) (v) : resp M.joint (R 2) y p (Function.update z t v) =
      resp M.joint (R 2) y p z :=
    resp_agree _ _ _ (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ta) _ _)
  simp only [sum_off_update27 nt,Post27.cost,delta_resp hg hr sink ds,
    const_cond M.joint ta (notMem_empty _),const_cond M.joint tb (notMem_empty _),re,
    mul_zero,sum_const_zero,mul_sum] at e
  rw [← e,sum_comm (s := univ)]
  apply sum_congr rfl
  intro z _
  rw [avg_cond _ nt, sum_mul, mul_sum,mul_sum]
  apply sum_congr rfl;intro v _;ring

end
end Probe27
namespace Probe27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n m : ℕ} {G J : Graph (Fin n)} {V A B H U : Finset (Fin n)}
    {i j t y h a : Fin n} {R : Fin 4 → Finset (Fin n)}
theorem transfer (hG : Acyclic G) (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun _ => Fin m)) (p g : Fin m → ℝ)
    (sink : ∀ i, t ∉ G i) (ds : DSep G {t} {y} (R 2))
    (x : Vec n m) (H : Finset (Fin n))
    (L : (i : Fin n) → (Vec n m) → Fin m → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w t) * M.joint w * ∏ i ∈ S, L i w (w i)) (R 2 ∪ R 3) z = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w t) * M.joint w * ∏ i ∈ H, L i w (w i)) (R 2 ∪ R 3) z /
        marg M.joint (R 2 ∪ R 3) z * resp M.joint (R 2) y p z))) =
      0 := by
  classical
  let f (w : Vec n m) (i : Fin n) := L i w (w i)
  let K (s : ℝ) (w : Vec n m) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : Vec n m) := M.joint w * ∏ i, K s w i
  let q (z : Vec n m) :=
    marg (fun w => g (w t) * M.joint w * ∏ i ∈ H, f w i) (R 2 ∪ R 3) z
  let goal : ℝ := 0
  have expn (s : ℝ) (w : Vec n m) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : Vec n m) :
      marg (fun w => g (w t) * P s w) (R 2 ∪ R 3) z = (1-s)^H.card * q z := by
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
  let a := R 2
  let b := R 3
  let T (S : Finset (Fin n)) (z : Vec n m) (s : ℝ) := marg (fun w => P s w * p (w y)) S z
  let numer (z : Vec n m) (s : ℝ) :=
    marg (P s) b z * q z * (T a z s + (-1) * (marg (P s) a z * T ∅ z s))
  let denom (z : Vec n m) (s : ℝ) := marg (P s) (a ∪ b) z
  have pw (w) : Pol (fun s => P s w) := by
    refine pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_)
    intro i
    refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
    intro s
    unfold K
    ring
  have pol (S : Finset (Fin n)) (z : Vec n m) :
      Pol (fun s => marg (P s) S z) :=
    pol_sum _ (fun w s => P s w) pw
  have wt (S : Finset (Fin n)) (z : Vec n m) : Pol (T S z) :=
    pol_sum _ (fun w s => P s w * p (w y)) (fun w => pol_mul (pw w) ⟨0,deg_const 0 _⟩)
  have frac (z s) (hs : 0 < s) (hs' : s ≤ 1) :
      numer z s / denom z s = cond (P s) a ∅ z *
        (cond (P s) b ∅ z * (q z / marg (P s) (a ∪ b) z * resp (P s) a y p z)) := by
    obtain ⟨N,e⟩ := ex s hs hs'
    have mass : marg (P s) ∅ z = 1 := by
      rw [← e,marg_empty,← N.doJoint_empty z,N.sum_doJoint hG]
    have ne : marg (P s) a z ≠ 0 := by rw [← e]; exact (positive_margin _ _ _).ne'
    have eq : marg (P s) a z * resp (P s) a y p z =
        T a z s + (-1) * (marg (P s) a z * T ∅ z s) := by
      rw [resp,avg,avg,mass,div_one,mul_sub,mul_div_cancel₀ _ ne,neg_one_mul,sub_eq_add_neg]
    unfold numer denom
    rw [← eq,cond,cond,union_empty,union_empty,mass,div_one,div_one]
    ring
  have h : ∑ z ∈ off (a ∪ b) x, numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol_mul (pol _ _) ⟨0,deg_const 0 _⟩)
        (pol_add (wt _ _) (pol_mul ⟨0,deg_const 0 _⟩ (pol_mul (pol _ _) (wt _ _)))))
      (fun z => pol _ _) ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e⟩ := ex s hs hs'.le
      have eq := test hG hr hv sink ds N p g x
      unfold avg at eq
      rw [e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [show goal = 0 from rfl,mul_zero,← eq,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [frac z s hs hs'.le]
      simp only [mul_comm (P s _) (g _), signed,a,b]
      ring
    · intro z s hs hs'
      obtain ⟨N,e⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact positive_margin _ _ _
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [fun z => frac z 1 zero_lt_one le_rfl,ep] at h
  exact h
end
end Probe27
namespace Probe27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n m : ℕ} {G J : Graph (Fin n)} {V A B H U : Finset (Fin n)}
    {i j t y h a : Fin n} {R : Fin 4 → Finset (Fin n)}

theorem identity (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (sink : ∀ i, t ∉ G i) (ds : DSep G {t} {y} (R 2))
    (N : Network G (R 2 ∪ R 3) t t)
    (P : Test G) (p : Fin P.k → ℝ)
    (norm : ∀ i ∈ N.H, i ∈ (R 2 ∪ R 3) → Center P i) :
    moment N.H (R 2) (R 3) P (resp P.M.joint (R 2) y p) = 0 := by
  classical
  let m := P.k
  let K := P.K
  let x := P.x
  let M := P.M
  have loc := P.loc
  have bound := P.bd
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  have ya : t ∉ (R 2 ∪ R 3) := by simp [ta,tb]
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := marked N K i (Function.update w i v)
  let g (v : Colors n m) := tint v t
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply marked_local N loc
    intro j hj
    by_cases e : j = i
    · subst j; simp
    rw [Function.update_of_ne e,Function.update_of_ne e,h j ((mem_insert.mp hj).resolve_left e)]
  have zero (S : Finset (Fin n)) (ne : S ≠ N.H) (v : Scene n m) :
      marg (fun w => g (w t) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (R 2 ∪ R 3) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]

    refine marked_zero hG ya N K S
      (fun _ => True) trivial (fun sub ys => by
        by_contra hn
        exact ne (N.connected _ sub ys fun e he => by_contra fun n => hn ⟨e,he,trivial,n⟩))
      _ (fun w => (wide M).joint w) ?_ ?_
    · intro i hi _ _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ _ j w
    exact Post27.Switch.inv_mass M i j w
  have e := transfer hG hr hv (wide M) (p ∘ core) g sink ds z N.H L ll
    (marked_norm hG N M K norm) (fun i w v => marked_bound N bound i _) zero
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (w : Scene n m) :
      g (w t) * (wide M).joint w * ∏ i ∈ N.H, L i w (w i) =
        (wide M).joint w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,k]
    rw [← marked_all N K w]
    ring
  have re (w : Scene n m) :
      resp (wide M).joint (R 2) y (p ∘ core) w = resp M.joint (R 2) y p (core ∘ w) :=
    congrArg₂ (· - ·) (Post27.wide_ratio M (R 2) (fun z => p (z y)) w)
      (Post27.wide_ratio M ∅ (fun z => p (z y)) w)
  simp only [e',re,Post27.wide_ratio] at e
  rw [projected_adjust M z ta ab (fun v => marg (fun w => M.joint w * k w) (R 2 ∪ R 3) v /
    marg M.joint (R 2 ∪ R 3) v * resp M.joint (R 2) y p v),zx] at e
  rw [← e]
  unfold moment
  apply sum_congr rfl
  intro v _
  congr 1
  congr 1
  rw [div_mul_eq_mul_div, marg_eq_agree, marg_eq_agree, marg_eq_agree, sum_mul]
  congr 1
  apply sum_congr rfl
  intro w hw
  have eq : resp P.M.joint (R 2) y p w = resp P.M.joint (R 2) y p v :=
    resp_agree _ _ _ (fun i hi => mem_agree.mp hw i (mem_union_left _ hi))
  rw [eq,mul_comm (resp _ _ _ _ _),← mul_assoc]

end
end Probe27
namespace Probe27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n m : ℕ} {G J : Graph (Fin n)} {V A B H U : Finset (Fin n)}
    {i j t y h a : Fin n} {R : Fin 4 → Finset (Fin n)}
theorem hidden (e : TInput G V A B t i) (ni : i ∉ A) :
    i ∈ canopy G V t := by
  obtain ⟨nv,r,_,bi,di⟩ := e.1.resolve_left ni
  rcases e.2 with h|⟨s,_,hs,ms,x⟩
  · obtain ⟨c,hc,h⟩ := in_scope.mp h
    rcases mem_insert.mp h with rfl|h
    · exact hc
    exact ancestors_parent_closed _ _ hc (mem_sdiff.mpr ⟨h,nv⟩)
  obtain ⟨c,hc,ic⟩ := in_scope.mp x
  have is : i ∈ band G V s := by
    rcases mem_insert.mp ic with rfl|k
    · exact hc
    exact in_band.mpr ((clan_edge (clan_sub hs (in_band.mp hc)) k nv).mpr (in_band.mp hc))
  rw [← band_of_mem bi,band_of_mem is] at di
  exact (ms.2 di).elim

theorem hidden_sep (hr : Binding R t y) (ds : DSep G {t} {y} (R 2))
    (e : TInput G (R 2 ∪ R 3) (R 2) (R 3) t i) (ni : i ∉ R 2) :
    DSep G {y} {i} (R 2) := by
  obtain ⟨_,ta,_,ya,_⟩ := apart hr
  obtain ⟨P,pt,py,cl⟩ := moral_region G ds
  let L := {t} ∪ {y} ∪ R 2
  have down (k) (hk : k ∈ canopy G (R 2 ∪ R 3) t) :
      k ∈ ancestors G L ∧ k ∉ R 2 ∧ P k := by
    apply back_prop (under G (R 2 ∪ R 3)) {t}
      (fun j => j ∈ ancestors G L ∧ j ∉ R 2 ∧ P j) _ _ k hk
    · intro j hj; rw [mem_singleton.mp hj]
      exact ⟨seed_mem_ancestors _ _ (by simp [L]),ta,pt _ (mem_singleton_self _) ta⟩
    intro c hc j ej
    obtain ⟨ec,nj⟩ := mem_sdiff.mp ej
    have jn : j ∉ R 2 := fun a => nj (mem_union_left _ a)
    exact ⟨ancestors_parent_closed _ _ hc.1 ec,jn,cl _ hc.1 c (mem_insert_self _ _) hc.2.1
      _ (mem_insert_of_mem ec) jn hc.2.2⟩
  have u := down i (hidden e ni)
  apply DSep.symm
  apply sep_coloring P
  · intro a ha;rw [mem_singleton.mp ha];exact u.2.2
  · intro a ha;rw [mem_singleton.mp ha];exact py _ (mem_singleton_self _) ya
  intro c hc j hj nj k hk nk
  have cv : c ∈ ancestors G L := by
    refine back_prop _ _ (· ∈ ancestors G L) ?_ (fun _ a _ e => ancestors_parent_closed _ _ a e) c hc
    intro l hl
    by_cases li : l = i
    · rw [li]; exact u.1
    exact seed_mem_ancestors _ _ (by simp [li] at hl; simp [L];tauto)
  exact ⟨cl _ cv _ hj nj _ hk nk,cl _ cv _ hk nk _ hj nj⟩
end
end Probe27
namespace Probe27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 180000
set_option maxRecDepth 4096
variable {n m : ℕ} {G J : Graph (Fin n)} {V A B H U : Finset (Fin n)}
    {i j t y h a : Fin n} {R : Fin 4 → Finset (Fin n)}
theorem live (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (sink : ∀ i, t ∉ G i) (ds : DSep G {t} {y} (R 2))
    (N : Network G (R 2 ∪ R 3) t t)
    (hn : Live G N.H (R 2) (R 3) t)
    (P : Test G) (p : Fin P.k → ℝ) :
    moment N.H (R 2) (R 3) P (resp P.M.joint (R 2) y p) = 0 := by
  obtain ⟨Q,nq,cq⟩ := live_test hr hn
  apply mul_right_cancel₀ nq
  rw [zero_mul,← moment_pair]
  let f (v : Zip P.k Q.k) := p ((zipVal P.k Q.k).symm v).1
  have val (w : Fin n → Zip P.k Q.k) :
      (pairTest P Q).M.joint w = P.M.joint (fstV w) * Q.M.joint (sndV w) := by
    simp only [Model.joint,prod_mul_distrib,fstV,sndV]
  have av (S : Finset (Fin n)) (w : Fin n → Zip P.k Q.k) :
      avg (pairTest P Q).M.joint S y f w = avg P.M.joint S y p (fstV w) := by
    have mv : marg (pairTest P Q).M.joint S w =
        marg P.M.joint S (fstV w) * marg Q.M.joint S (sndV w) := by
      rw [← zipSum]
      exact congrArg (fun g => marg g S w) (funext val)
    have e (z : Fin n → Zip P.k Q.k) :
        (pairTest P Q).M.joint z * f (z y) =
        P.M.joint (fstV z) * p (fstV z y) * Q.M.joint (sndV z) := by
      simp only [val,f,fstV,mul_right_comm]
    unfold avg
    simp only [e,mv]
    rw [zipSum w S (fun z => P.M.joint z * p (z y)) Q.M.joint,
      mul_div_mul_right _ _ (positive_margin Q.M S (sndV w)).ne']
  have a : (resp P.M.joint (R 2) y p ∘ (fstV (m := P.k) (k := Q.k))) =
      resp (pairTest P Q).M.joint (R 2) y f := by
    funext z
    rw [Function.comp_apply,resp,resp,av,av]
  rw [a]
  exact identity hG hr hv sink ds N (pairTest P Q) f
    (fun i hi h => pair_center P Q i (Or.inr (cq i (mem_inter.mpr ⟨hi,h⟩)).1))

theorem total_on (ac : Acyclic G) (M : Model G (fun _ => Fin 2)) (ab : Disjoint A B)
    (X : Finset (Fin n)) (x : Vec n 2) :
    (∑ z ∈ off (A ∪ B) x, cond M.joint A ∅ z * (cond M.joint B ∅ z *
      probAt M.joint X x A z)) = marg M.joint X x := by
  have norm (z) : marg M.joint ∅ z = 1 := by rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint ac]
  have s (z) : ∑ w ∈ off A z, marg (restricted M.joint X x) A w = marg M.joint X x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint X x) (show Disjoint A ∅ by simp) z
  have eq (z w) (hw : w ∈ off A z) :
      cond M.joint A ∅ w * (cond M.joint B ∅ w * probAt M.joint X x A w) =
        marg M.joint B z * marg (restricted M.joint X x) A w := by
    simp only [cond,union_empty,norm,div_one,probAt]
    have e : marg M.joint B w = marg M.joint B z := by
      simp only [off,mem_filter] at hw
      exact marg_congr _ _ (fun i hi => hw.2 i (disjoint_right.mp ab hi))
    rw [e,mul_left_comm,mul_div_cancel₀ _ (positive_margin _ _ _).ne']
  have b : ∑ z ∈ off B x, marg M.joint B z = 1 := by
    simpa only [union_empty,norm] using sum_marg_set M.joint (disjoint_empty_right B) x
  rw [split_sum ab]
  conv_rhs => rw [← one_mul (marg _ _ _),← b,sum_mul]
  apply sum_congr rfl; intro z _
  rw [sum_congr rfl (eq z),← mul_sum,s]

end
end Probe27
namespace Probe27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n m : ℕ} {G J : Graph (Fin n)} {V A B H U : Finset (Fin n)}
    {i j t y h a : Fin n} {R : Fin 4 → Finset (Fin n)}
theorem exclusion (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (sink : ∀ i, t ∉ G i) (ds : DSep G {t} {y} (R 2))
    (e : TInput G (R 2 ∪ R 3) (R 2) (R 3) t j)
    (r : Reach G a y) (s : Reach G a j) : False := by
  obtain ⟨N,hn,hj⟩ := t_live hg hr (Or.inl ⟨rfl,rfl⟩) rfl e
  apply no_trek hg r s
  intro M x
  obtain ⟨c,hc,jc⟩ := in_scope.mp hj
  let K (b : Fin n) (w : Vec n 2) : ℝ := if b = c then (if w j = x j then 1 else 0) else 1
  have loc (b w z) (h : ∀ k ∈ insert b (G b), w k = z k) : K b w = K b z := by
    by_cases i : b = c
    · subst b; simp [K,h j jc]
    simp [K,i]
  let P : Test G := ⟨2,M,x,K,loc,by intro i w; unfold K; split_ifs <;> simp⟩
  let p (v : Fin 2) : ℝ := if v = x y then 1 else 0
  have l := live hg hr hv sink ds N hn P p
  have py (w : Vec n 2) : M.joint w * p (w y) = restricted M.joint {y} x w := by
    simp only [p,restricted,mem_singleton,forall_eq,mul_ite,mul_one,mul_zero]
  have pj (w : Vec n 2) : M.joint w * ∏ b ∈ N.H, K b w = restricted M.joint {j} x w := by
    simp only [K,prod_ite_eq',ite_eq_left hc,restricted,mem_singleton,forall_eq,mul_ite,mul_one,mul_zero]
  have av (z) : resp M.joint (R 2) y p z =
      probAt M.joint {y} x (R 2) z - marg M.joint {y} x := by
    have q : marg M.joint ∅ z = 1 := by rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint hg]
    have g : marg (restricted M.joint {y} x) ∅ z = marg M.joint {y} x := by
      simp [restricted,marg,sum_filter]
    simp only [resp,avg,py,q,div_one,g,probAt]
  have eq (z : Vec n 2) : marg
      (fun w => M.joint w * (resp M.joint (R 2) y p w * ∏ i ∈ N.H, K i w)) (R 2 ∪ R 3) z =
      resp M.joint (R 2) y p z * marg (restricted M.joint {j} x) (R 2 ∪ R 3) z := by
    rw [marg_eq_agree,marg_eq_agree,mul_sum]
    refine sum_congr rfl fun w hw => ?_
    rw [resp_agree M.joint p y (show ∀ i ∈ R 2, w i = z i from
      fun i hi => mem_agree.mp hw i (mem_union_left _ hi)),mul_left_comm,pj]
  have side (z : Vec n 2) : probAt M.joint {j} x (R 2 ∪ R 3) z = probAt M.joint {j} x (R 2) z :=
    side_event hg (G := G) (fun _ => Subset.rfl) M rfl
      (fun i hi => by rw [mem_singleton.mp hi];exact e.1) x z
  have both (z : Vec n 2) : probAt M.joint ({y} ∪ {j}) x (R 2) z =
      probAt M.joint {y} x (R 2) z * probAt M.joint {j} x (R 2) z := by
    by_cases jA : j ∈ R 2
    · exact event_product _ _ _ _ _ _ (.inr (singleton_subset_iff.mpr jA))
    exact event_sep hg M x z (hidden_sep hr ds e jA)
      (by simp [(apart hr).2.2.2.1]) (by simp [jA])
  have ab := hr.disjoint 2 3 (by decide)
  apply sub_eq_zero.mp
  rw [← total_on hg M ab ({y} ∪ {j}) x,← total_on hg M ab {j} x, mul_sum,← sum_sub_distrib,← l]
  unfold moment
  refine sum_congr rfl fun z _ => ?_
  change _ = cond M.joint (R 2) ∅ z * (cond M.joint (R 3) ∅ z *
    (marg (fun w => M.joint w * (resp M.joint (R 2) y p w * ∏ i ∈ N.H, K i w))
      (R 2 ∪ R 3) z / marg M.joint (R 2 ∪ R 3) z))
  rw [eq,mul_div_assoc,av,both]
  change _ = _ * (_ * (_ * probAt M.joint {j} x (R 2 ∪ R 3) z))
  rw [side]
  ring
end
end Probe27
namespace Early27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {n : ℕ} {G J : Graph (Fin n)} {V A B H U X Z : Finset (Fin n)}
    {i j t y h a b c : Fin n} {R : Fin 4 → Finset (Fin n)}
structure Plan (G : Graph (Fin n)) (V A B : Finset (Fin n)) (t y : Fin n) : Prop where
  ac : Acyclic G
  eq : V = A ∪ B
  ab : Disjoint A B
  nt : t ∉ V
  ty : t ≠ y
  ya : y ∉ A
  pre : t ∉ ancestors G V
  sep : DSep (under G {t}) {t} {y} A
  no : ∀ {i j}, Reach (under G {t}) i y → Reach G i j → TInput G V A B t j → False

theorem avoid (np : t ∉ ancestors G V) (jv : j ∈ ancestors G V)
    (p : Reach G i j) : Reach (under G {t}) i j := by
  induction p with
  | refl => exact .refl
  | tail p e ih =>
    have av := ancestors_parent_closed _ _ jv e
    exact (ih av).tail (mem_sdiff.mpr ⟨e,fun h => np ((mem_singleton.mp h) ▸ av)⟩)

private theorem pre_edge (hG : Acyclic G) (pre : t ∉ ancestors G U)
    (hc : i ∈ ancestors G (insert t U)) (e : j ∈ G i) : j ≠ t := by
  rintro rfl
  obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  rcases mem_insert.mp hk with rfl|hk
  · obtain ⟨r,d⟩ := hG
    exact (not_lt_of_ge (reach_rank d p)) (d _ _ e)
  exact pre ((mem_ancestors_iff_reaches _ _ _).mpr ⟨k,hk,p.head e⟩)
theorem tinput (hg : Acyclic G) (np : t ∉ ancestors G V) (hi : TInput G V A B t i) :
    TInput (under G {t}) V A B t i := by
  let J := under G {t}
  have ea : ancestors J V = ancestors G V :=
    Subset.antisymm (anc_sub (sub_under _ _) Subset.rfl) (ancCut (Or.inr np))
  have ed (c) (hc : c ∈ ancestors G V) : J c = G c :=
    sdiff_eq_self_of_disjoint (disjoint_singleton_right.mpr (fun e =>
      np (ancestors_parent_closed _ _ hc e)))
  have eb (a) : band J V a = band G V a := by
    ext i;rw [in_band,in_band,Clan,Clan,ea]
    exact forall_congr' (fun P => imp_congr_right (fun _ => by
      have h : (∀ c ∈ ancestors G V, ∀ p ∈ J c, p ∉ V → (P p ↔ P c)) =
          (∀ c ∈ ancestors G V, ∀ p ∈ G c, p ∉ V → (P p ↔ P c)) := by
        apply propext
        exact forall₂_congr fun c hc => by rw [ed _ hc]
      rw [h]))
  have es (a) (ha : a ∈ ancestors G V) : scope J (band J V a) = scope G (band G V a) := by
    ext i;rw [eb,in_scope,in_scope]
    exact exists_congr fun c => and_congr_right fun hc => by rw [ed c (clan_sub ha (in_band.mp hc))]
  have et (a) (hc : a ∈ canopy G V t) : a ∈ canopy J V t := by
    have p := under_self (sub_ac hg (sub_under _ _)) ((mem_ancestors_singleton_iff _ _ _).mp hc)
    exact (mem_ancestors_singleton_iff _ _ _).mpr
      (reach_mono (fun _ _ e => by simp only [J,under,mem_sdiff] at e ⊢;tauto) p)
  constructor
  · rcases hi.1 with x|⟨u,h,hh,b,d⟩
    · exact Or.inl x
    exact Or.inr ⟨u,h,ea.symm ▸ hh,by change i ∈ band J V h; rwa [eb],
      by change Disjoint (scope J (band J V h)) B; rwa [es _ hh]⟩
  rcases hi.2 with x|⟨h,hh,ah,m,d⟩
  · obtain ⟨c,hc,e⟩ := in_scope.mp x
    left
    refine in_scope.mpr ⟨c,et c hc,?_⟩
    rcases mem_insert.mp e with e|e
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨e,fun u => pre_edge hg np
      (anc_sub (sub_under G V) (singleton_subset_iff.mpr (mem_insert_self _ _)) hc)
      e (mem_singleton.mp u)⟩)
  right
  refine ⟨h,et h hh,show h ∈ ancestors J V by rwa [ea],?_,?_⟩
  · change MixedBand J V A B h
    unfold MixedBand;rw [es _ ah];exact m
  · change i ∈ scope J (band J V h);rwa [es _ ah]

theorem make (hg : Acyclic G) (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (pre : t ∉ ancestors G (R 2 ∪ R 3)) (ds : DSep (under G {t}) {t} {y} (R 2)) :
    Plan G (R 2 ∪ R 3) (R 2) (R 3) t y := by
  refine ⟨hg,rfl,hr.disjoint 2 3 (by decide),(dates hr rfl).1,(apart hr).1,(apart hr).2.2.2.1,pre,ds,?_⟩
  intro i j r p e
  have sub := sub_under G {t}
  have q : Reach (under G {t}) i j := by
    rcases e.1 with a|⟨_,h,ha,b,_⟩
    · exact avoid pre (seed_mem_ancestors _ _ (mem_union_left _ a)) p
    exact avoid pre (clan_sub ha (in_band.mp b)) p
  exact Probe27.exclusion (sub_ac hg sub) hr (fun card => SetFormula.Valid.anti sub (hv card))
    (sink_under _ _) ds (tinput hg pre e) r q
end
end Early27
namespace Early27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {n : ℕ} {G J : Graph (Fin n)} {V A B H U X Z : Finset (Fin n)}
    {i j t y h a b c : Fin n} {R : Fin 4 → Finset (Fin n)}
namespace Plan
variable (s : Plan G V A B t y)
include s
theorem av : A ⊆ V := by rw [s.eq];exact subset_union_left
theorem bv : B ⊆ V := by rw [s.eq];exact subset_union_right

def P (_s : Plan G V A B t y) (i : Fin n) := An G (TInput G V A B t) i
def L (_s : Plan G V A B t y) (i : Fin n) := Reach (under G {t}) i y
def pureA (_s : Plan G V A B t y) (i : Fin n) :=
  i ∈ ancestors G V ∧ Disjoint (scope G (band G V i)) B
def cutB (_s : Plan G V A B t y) : Finset (Fin n) := by
  classical
  exact B.filter (fun i => ¬ Zone G V t t i)
theorem cb : s.cutB ⊆ B := by
  classical
  exact filter_subset _ _
theorem cut_iff : i ∈ s.cutB ↔ i ∈ B ∧ ¬ Zone G V t t i := by
  classical
  exact mem_filter

theorem pl (p : s.P i) (l : s.L i) : False := by
  obtain ⟨_,x,r⟩ := p
  exact s.no l r x

theorem l_up (v : j ∈ V) (p : Reach G i j) (l : s.L j) : s.L i :=
  (avoid s.pre (seed_mem_ancestors _ _ v) p).trans l

theorem top (u : Top G V t t i) : i ∈ canopy G V t := by
  rcases u with u|u
  · exact u
  exact anc_sub (G := under G V) (fun _ _ e => mem_sdiff.mpr
    ⟨(mem_sdiff.mp e).1,fun h => (mem_sdiff.mp e).2 (mem_insert_of_mem h)⟩) Subset.rfl u

theorem pure_top (h : s.pureA i) (u : i ∈ canopy G V t) : s.P i :=
  an_self ⟨Or.inr ⟨hidden_top s.nt u,i,h.1,in_band.mpr clan_self,h.2⟩,
    Or.inl (self_scope u)⟩

theorem pure_if (z : Zone G V t t i) (ai : i ∈ ancestors G V) (aa : a ∈ A)
    (sc : a ∈ scope G (band G V i)) (np : ¬ s.P a) : s.pureA i := by
  refine ⟨ai,?_⟩
  by_contra nd
  have m : MixedBand G V A B i := ⟨fun h => disjoint_left.mp h sc aa,nd⟩
  obtain ⟨h,w,u,e⟩ : ∃ h, Top G V t t h ∧ h ∈ ancestors G V ∧ i ∈ band G V h :=
    z.elim (fun l => ⟨i,l,ai,in_band.mpr clan_self⟩) id
  rw [band_of_mem e] at sc
  unfold MixedBand at m; rw [band_of_mem e] at m
  exact np (an_self ⟨Or.inl aa,Or.inr ⟨h,s.top w,u,m,sc⟩⟩)

omit s in
structure Stage (s : Plan G V A B t y) (U : Finset (Fin n)) : Prop where
  sub : U ⊆ A
  keep : ∀ i ∈ A, s.L i ∨ s.P i → i ∈ U
  closed : ∀ i ∈ A, i ∈ ancestors G U → i ∈ U

def Class (s : Plan G V A B t y) (U : Finset (Fin n)) (i : Fin n) :=
  i ∈ s.cutB ∨ i ∈ ancestors G U ∨ i ∈ canopy G V t ∨
    (Zone G V t t i ∧ i ∈ ancestors G V ∧ ¬ Disjoint (scope G (band G V i)) B)

theorem bclass (bb : b ∈ B) : s.Class U b := by
  by_cases z : Zone G V t t b
  · exact Or.inr (Or.inr (Or.inr ⟨z,seed_mem_ancestors _ _ (s.bv bb),
      fun h => disjoint_left.mp h (scope_band_self _ _ _) bb⟩))
  exact Or.inl (s.cut_iff.mpr ⟨bb,z⟩)

theorem classify (st : s.Stage U) (hc : c ∈ ancestors (bar G s.cutB) ({t} ∪ (U ∪ B))) :
    s.Class U c := by
  apply back_prop _ _ (s.Class U) _ _ c hc
  · intro j hj;rcases mem_union.mp hj with h|h
    · rw [mem_singleton.mp h]
      exact Or.inr (Or.inr (Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))))
    rcases mem_union.mp h with h|h
    · exact Or.inr (Or.inl (seed_mem_ancestors _ _ h))
    exact s.bclass h
  intro j hj i e
  have g := sub_bar _ _ _ e
  by_cases b : i ∈ B
  · exact s.bclass b
  rcases hj with h|h|h|⟨z,v,nd⟩
  · exact (bar_avoid e h).elim
  · exact Or.inr (Or.inl (ancestors_parent_closed _ _ h g))
  · by_cases a : i ∈ A
    · have p : s.P i := an_self ⟨Or.inl a,Or.inl (in_scope.mpr ⟨j,h,mem_insert_of_mem g⟩)⟩
      exact Or.inr (Or.inl (seed_mem_ancestors _ _ (st.keep i a (Or.inr p))))
    exact Or.inr (Or.inr (Or.inl (ancestors_parent_closed _ _ h
      (mem_sdiff.mpr ⟨g,by simp [s.eq,a,b]⟩))))
  by_cases a : i ∈ A
  · have p : s.P i := by
      by_contra np
      exact nd (s.pure_if z v a (in_scope.mpr
        ⟨j,in_band.mpr clan_self,mem_insert_of_mem g⟩) np).2
    exact Or.inr (Or.inl (seed_mem_ancestors _ _ (st.keep i a (Or.inr p))))
  have nv : i ∉ V := by simp [s.eq,a,b]
  have eq : band G V i = band G V j :=
    band_of_mem (in_band.mpr ((clan_edge v g nv).mpr clan_self))
  exact Or.inr (Or.inr (Or.inr ⟨(zone_edge (anc_sub (G := G) (J := G)
    (fun _ => Subset.rfl) subset_union_right v) g nv).mpr z,ancestors_parent_closed _ _ v g,
    by rwa [eq]⟩))

theorem stage_anc (st : s.Stage U) (aa : a ∈ A)
    (av : a ∈ ancestors (bar G s.cutB) ({t} ∪ (U ∪ B))) : a ∈ U := by
  rcases s.classify st av with h|h|h|⟨z,v,nd⟩
  · exact (disjoint_left.mp s.ab aa (s.cb h)).elim
  · exact st.closed a aa h
  · exact (hidden_top s.nt h (s.av aa)).elim
  by_contra na
  exact nd (s.pure_if z v aa (scope_band_self _ _ _)
    (fun p => na (st.keep a aa (Or.inr p)))).2

end Plan
end
end Early27
namespace Early27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {n : ℕ} {G J : Graph (Fin n)} {V A B H U X Z : Finset (Fin n)}
    {i j t y h a b c : Fin n} {R : Fin 4 → Finset (Fin n)}
namespace Plan
variable (s : Plan G V A B t y)
include s
theorem preAnc (u : i ∈ ancestors G V) : i ∈ ancestors (under G {t}) V :=
  ancCut (Or.inr s.pre) u

theorem aaAnc (p : s.pureA a) (b : c ∈ band G V a) :
    c ∈ ancestors (under G {t}) A := by
  have h := clan_sub p.1 (in_band.mp b)
  have h' := h
  rw [← cut_anc] at h'
  obtain ⟨v,hv,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp h'
  have vv := seed_mem_ancestors G V hv
  have bv := band_path r vv
  rw [band_of_mem b] at bv
  have va := (mem_union.mp (s.eq ▸ hv : v ∈ A ∪ B)).resolve_right
    (disjoint_left.mp p.2 (self_scope bv))
  exact (mem_ancestors_iff_reaches _ _ _).mpr
    ⟨v,va,avoid s.pre vv (reach_mono (sub_under _ _) r)⟩

theorem painted (p : s.pureA a) (z : Zone G V t t a)
    {Q : Fin n → Prop} (qt : Q t)
    (cl : ∀ c ∈ ancestors (under G {t}) ({t} ∪ {y} ∪ A),
      ∀ i ∈ insert c (under G {t} c), i ∉ A → ∀ j ∈ insert c (under G {t} c), j ∉ A → Q i → Q j)
    (aa : a ∈ A) :
    ∀ i ∈ G a, i ∉ A → Q i := by
  let J := under G {t}
  have ta : t ∉ A := fun h => s.nt (s.av h)
  obtain ⟨h,hc,hh,ha⟩ : ∃ h ∈ canopy G V t, h ∈ ancestors G V ∧ a ∈ band G V h := by
    rcases z with w|⟨h,u,r,b⟩
    · exact (hidden_top s.nt (s.top w) (s.av aa)).elim
    exact ⟨_,s.top u,r,b⟩
  have bh : h ∈ band G V a := by rw [band_of_mem ha]; exact in_band.mpr clan_self
  have seed (i) (hi : i ∈ canopy G V t) :
      i ∈ ancestors J ({t} ∪ {y} ∪ A) ∧ Q i := by
    apply back_prop _ _ (fun k => k ∈ canopy G V t ∧ k ∈ ancestors J ({t} ∪ {y} ∪ A) ∧ Q k)
      _ _ i hi |>.2
    · intro j hj;rw [mem_singleton.mp hj]
      exact ⟨seed_mem_ancestors _ _ (mem_singleton_self _),seed_mem_ancestors _ _ (by simp),qt⟩
    intro c w i e
    have no : c ∉ A := fun g => hidden_top s.nt w.1 (s.av g)
    have v : i ∉ V := (mem_sdiff.mp e).2
    have g := (mem_sdiff.mp e).1
    by_cases it : i = t
    · subst i
      exact ⟨seed_mem_ancestors _ _ (mem_singleton_self _),seed_mem_ancestors _ _ (by simp),qt⟩
    have ej : i ∈ J c := mem_sdiff.mpr ⟨g,by simp [it]⟩
    exact ⟨ancestors_parent_closed _ _ w.1 e,ancestors_parent_closed _ _ w.2.1 ej,
      cl _ w.2.1 c (mem_insert_self _ _) no i (mem_insert_of_mem ej) (fun g => v (s.av g)) w.2.2⟩
  let F (c : Fin n) := ∀ i ∈ insert c (G c), i ∉ A → Q i
  have all (c) (bc : c ∈ band G V a) :
      ∀ i ∈ insert c (G c), i ∉ A → Q i → F c := by
    have av := clan_sub p.1 (in_band.mp bc)
    have h : G c = J c := by
      exact (sdiff_eq_self_of_disjoint (disjoint_singleton_right.mpr
        (fun e => s.pre (ancestors_parent_closed _ _ av e)))).symm
    intro i hi ni qi j hj nj
    rw [h] at hi hj
    exact cl _ (anc_sub (J := J) (fun _ => Subset.rfl) subset_union_right (s.aaAnc p bc))
      _ hi ni _ hj nj qi
  have ed (c) (bc : c ∈ band G V a) (i) (e : i ∈ G c) (ni : i ∉ V) : F i ↔ F c := by
    have ia : i ∉ A := fun h => ni (s.av h)
    have bi := in_band.mpr ((clan_edge (clan_sub p.1 (in_band.mp bc)) e ni).mpr (in_band.mp bc))
    exact ⟨fun f => all _ bc i (mem_insert_of_mem e) ia (f _ (mem_insert_self _ _) ia),
      fun f => all _ bi i (mem_insert_self _ _) ia (f _ (mem_insert_of_mem e) ia)⟩
  have fh := all _ bh h (mem_insert_self _ _) (fun g => hidden_top s.nt hc (s.av g)) (seed _ hc).2
  have fa := (clan_ind p.1 F ed bh (in_band.mpr (clan_self (h := a)))).mp fh
  exact fun i e => fa i (mem_insert_of_mem e)

theorem dropY (st : s.Stage U) (st' : s.Stage (insert a U)) (aa : a ∈ A) (na : a ∉ U)
    (p : s.pureA a) (z : Zone G V t t a) :
    DSep (bar G {t}) {y} {a} ({t} ∪ U) := by
  let K := under (bar G {t}) {t}
  have sub : K.Sub (under G {t}) := fun _ _ h => mem_sdiff.mpr
    ⟨sub_bar _ _ _ (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have subg : K.Sub G := fun _ _ h => sub_under _ _ _ (sub _ h)
  have root (i) (ai : i ∈ A) (p : Reach K i t) : False := by
    rcases p.cases_tail with e|⟨k,_,e⟩
    · exact s.nt (e ▸ s.av ai)
    exact bar_avoid (mem_sdiff.mp e).1 (mem_singleton_self _)
  let J := under G {t}
  have ta : t ∉ A := fun h => s.nt (s.av h)
  have no : a ∉ ancestors K ({y} ∪ ({t} ∪ U)) := by
    intro h
    obtain ⟨v,hv,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    rw [singleton_union,singleton_union] at hv
    rcases mem_insert.mp hv with rfl|h
    · exact na (st.keep a aa (Or.inl (reach_mono sub r)))
    rcases mem_insert.mp h with rfl|h
    · exact root _ aa r
    exact na (st.closed a aa ((mem_ancestors_iff_reaches _ _ _).mpr
      ⟨_,h,reach_mono subg r⟩))
  obtain ⟨Q,pt,py,cl⟩ := moral_region _ s.sep
  have g := s.painted p z (pt _ (mem_singleton_self _) ta) cl aa
  apply uncutCond (mem_union_left U (mem_singleton_self t))
  apply DSep.symm
  apply sep_coloring (fun i => i = a ∨ Q i)
  · intro i hi; exact Or.inl (mem_singleton.mp hi)
  · intro i hi; rw [mem_singleton.mp hi]
    exact not_or.mpr ⟨(ne_of_mem_of_not_mem aa s.ya).symm,py _ (mem_singleton_self _) s.ya⟩
  rw [union_assoc,singleton_union]
  intro c hc i hi ni j hj nj
  have cv : c ∈ ancestors (under G {t}) ({t} ∪ {y} ∪ A) := by
    refine anc_sub sub ?_ hc
    intro k hk
    simp only [mem_insert,mem_union,mem_singleton] at hk ⊢
    rcases hk with rfl|rfl|rfl|u
    · tauto
    · tauto
    · tauto
    exact Or.inr (st.sub u)
  have protect (k) (hk : k ∈ insert c (K c)) (nk : k ∉ {t} ∪ U) (ka : k ≠ a) : k ∉ A := by
    intro ak
    have km : k ∈ ancestors K (insert a ({y} ∪ ({t} ∪ U))) :=
      (mem_insert.mp hk).elim (fun e => e.symm ▸ hc) (ancestors_parent_closed _ _ hc)
    obtain ⟨v,hv,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp km
    have f (m : v ∈ insert a U) : False := by
      have ij := st'.closed k ak ((mem_ancestors_iff_reaches _ _ _).mpr
        ⟨v,m,reach_mono subg r⟩)
      exact nk (mem_union_right _ ((mem_insert.mp ij).resolve_left ka))
    rcases mem_insert.mp hv with rfl|m
    · exact f (mem_insert_self _ _)
    rw [singleton_union,singleton_union] at m
    rcases mem_insert.mp m with rfl|m
    · exact nk (mem_union_right _ (st.keep k ak (Or.inl (reach_mono sub r))))
    rcases mem_insert.mp m with rfl|u
    · exact root _ ak r
    exact f (mem_insert_of_mem u)
  have step (i) (hi : i ∈ insert c (K c)) (ni : i ∉ {t} ∪ U)
      (j) (hj : j ∈ insert c (K c)) (nj : j ∉ {t} ∪ U) (q : i = a ∨ Q i) : j = a ∨ Q j := by
    by_cases ja : j = a
    · exact Or.inl ja
    right
    have n := protect _ hj nj ja
    by_cases ia : i = a
    · subst i
      obtain rfl := (mem_insert.mp hi).resolve_right (no_emit (sub_ac s.ac subg) no hc)
      exact g _ (subg _ ((mem_insert.mp hj).resolve_left ja)) n
    have hh : insert c (K c) ⊆ insert c (under G {t} c) := insert_subset_insert c (sub c)
    exact cl _ cv _ (hh hi) (protect _ hi ni ia) _ (hh hj) n (q.resolve_left ia)
  exact ⟨step _ hi ni _ hj nj,step _ hj nj _ hi ni⟩
end Plan
end
end Early27
namespace Early27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {n : ℕ} {G J : Graph (Fin n)} {V A B H U X Z : Finset (Fin n)}
    {i j t y h a b c : Fin n} {R : Fin 4 → Finset (Fin n)}
namespace Plan
variable (s : Plan G V A B t y)
include s
theorem shield (st : s.Stage U) (st' : s.Stage (insert a U))
    (aa : a ∈ A) (na : a ∉ U) (p : s.pureA a)
    (sub : J.Sub G) (xb : X ⊆ B) (uz : U ⊆ Z) (zv : Z ⊆ V)
    (keep : ∀ i ∈ A, i ∈ ancestors J (X ∪ Z) → i ∈ U) :
    DSep J {a} X Z := by
  apply barrier s.ac sub (s.av aa) (fun h => disjoint_left.mp s.ab aa (xb h))
    (union_subset (xb.trans s.bv) zv) (fun h => na (keep _ aa h))
  intro c hc bc i hi iv ne
  have g : i ∈ insert c (G c) := insert_subset_insert c (sub c) hi
  have ai := (mem_union.mp (s.eq ▸ iv : i ∈ A ∪ B)).resolve_right
    (disjoint_left.mp p.2 (in_scope.mpr ⟨c,bc,g⟩))
  have h : i ∈ ancestors J (insert a (X ∪ Z)) :=
    (mem_insert.mp hi).elim (fun e => e.symm ▸ hc) (ancestors_parent_closed _ _ hc)
  obtain ⟨v,hv,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  apply uz
  rcases mem_insert.mp hv with e|m
  · exact (mem_insert.mp (st'.closed _ ai ((mem_ancestors_iff_reaches _ _ _).mpr
      ⟨v,mem_insert.mpr (Or.inl e),reach_mono sub r⟩))).resolve_left ne
  exact keep _ ai ((mem_ancestors_iff_reaches _ _ _).mpr ⟨v,m,r⟩)

theorem shield_bar (st : s.Stage U) (st' : s.Stage (insert a U))
    (aa : a ∈ A) (na : a ∉ U) (p : s.pureA a)
    (xb : X ⊆ B) (uz : U ⊆ Z) (zv : Z ⊆ U ∪ B) :
    DSep (bar G s.cutB) {a} X Z := by
  refine s.shield st st' aa na p (sub_bar _ _) xb uz
    (zv.trans (union_subset (st.sub.trans s.av) s.bv)) ?_
  intro i ai h
  exact s.stage_anc st ai (anc_sub (fun _ => Subset.rfl)
    ((union_subset (xb.trans subset_union_right) zv).trans subset_union_right) h)

theorem shield_unbar (st : s.Stage U) (st' : s.Stage (insert a U))
    (aa : a ∈ A) (na : a ∉ U) (p : s.pureA a)
    (xb : X ⊆ B) (xb' : X ⊆ ancestors G U) :
    DSep G {a} X U := by
  refine s.shield st st' aa na p (fun _ => Subset.rfl) xb Subset.rfl (st.sub.trans s.av) ?_
  intro i ai h
  apply st.closed _ ai
  exact back_prop G _ (· ∈ ancestors G U) (fun j hj => (mem_union.mp hj).elim
    (fun h => xb' h) (fun h => seed_mem_ancestors _ _ h)) (fun _ e _ g => ancestors_parent_closed _ _ e g) i h

theorem quiet (st : s.Stage U) (st' : s.Stage (insert a U)) (aa : a ∈ A) (na : a ∉ U)
    (nz : ¬ Zone G V t t a) :
    DSep (bar G s.cutB) {t} {a} (U ∪ B) := by
  apply sep_coloring (fun i => Zone G V t t i ∧ i ∉ V)
  · intro k h;rw [mem_singleton.mp h]
    exact ⟨Or.inl (Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))),s.nt⟩
  · intro i hi; obtain rfl := mem_singleton.mp hi; exact fun h => nz h.1
  rw [union_assoc,singleton_union a,union_insert]
  intro c hc i hi ni j hj nj
  have no : a ∉ ancestors (bar G s.cutB) ({t} ∪ (U ∪ B)) := fun h => na (s.stage_anc st aa h)
  have sink := no_emit (sub_ac s.ac (sub_bar _ _)) no hc
  rw [← union_insert,← insert_union] at hc
  have cg : c ∈ ancestors G ({t,t} ∪ V) := by
    rw [insert_eq_of_mem (mem_singleton_self _)]
    exact anc_sub (sub_bar _ _) (union_subset_union Subset.rfl
      (union_subset (st'.sub.trans s.av) s.bv)) hc
  have aux (k) (hk : k ∈ insert c (bar G s.cutB c)) (nk : k ∉ U ∪ B) :
      (Zone G V t t k ∧ k ∉ V) ↔ Zone G V t t c := by
    have f (z : Zone G V t t c) : k ∉ V := by
      intro kv
      have ka := (mem_union.mp (s.eq ▸ kv : k ∈ A ∪ B)).resolve_right
        (fun h => nk (mem_union_right _ h))
      have h : k ∈ ancestors (bar G s.cutB) ({t} ∪ (insert a U ∪ B)) := by
        rcases mem_insert.mp hk with rfl|e
        · exact hc
        exact ancestors_parent_closed _ _ hc e
      have e := (mem_insert.mp (s.stage_anc st' ka h)).resolve_right (fun h => nk (mem_union_left _ h))
      subst k
      have ec := (mem_insert.mp hk).resolve_right sink
      exact nz (ec.symm ▸ z)
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun z => ⟨z,f z⟩⟩
    have g := sub_bar _ _ _ e
    exact ⟨fun z => (zone_edge cg g z.2).mp z.1,fun z => ⟨(zone_edge cg g (f z)).mpr z,f z⟩⟩
  exact (aux _ hi ni).trans (aux _ hj nj).symm
end Plan
end
end Early27
namespace Early27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {n : ℕ} {G J : Graph (Fin n)} {V A B H U X Z : Finset (Fin n)}
    {i j t y h a b c : Fin n} {R : Fin 4 → Finset (Fin n)}
namespace Plan
variable (s : Plan G V A B t y)
include s
def roles (s : Plan G V A B t y) (U : Finset (Fin n)) : Fin 5 → Finset (Fin n) :=
  ![{t},{y},U,B \ s.cutB,s.cutB]

theorem iso : isolateRole (s.roles (insert a U)) 0 a =
    ![{t},{y},(insert a U) \ {a},B \ s.cutB,s.cutB,{a}] := by
  funext i
  rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 from by decide)
    i with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem erase (na : a ∉ U) : remove (s.roles (insert a U)) 0 a = s.roles U := by
  have e : remove (s.roles (insert a U)) 0 a = s.roles ((insert a U) \ {a}) := by
    funext i
    rcases (show ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 from by decide)
      i with rfl|rfl|rfl|rfl|rfl <;> rfl
  rwa [← erase_eq,erase_insert na] at e

theorem drop (st : s.Stage U) (st' : s.Stage (insert a U)) (aa : a ∈ A) (na : a ∉ U) :
    D_4 0 n G (isolateRole (s.roles (insert a U)) 0 a) := by
  have eq : insert a U \ {a} = U := by rw [← erase_eq,erase_insert na]
  rw [s.iso,eq]
  have e := sdiff_union_of_subset s.cb
  by_cases z : Zone G V t t a
  case neg =>
    have h := s.quiet st st' aa na z
    have np : t ∉ ancestors G U := fun u =>
      s.pre (anc_sub (G := G) (fun _ => Subset.rfl) (st.sub.trans s.av) u)
    have np' : t ∉ ancestors G ({a} ∪ U) := fun u =>
      s.pre (anc_sub (G := G) (fun _ => Subset.rfl)
        (union_subset (singleton_subset_iff.mpr (s.av aa)) (st.sub.trans s.av)) u)
    have d := (Post27.nonpost s.ac np').symm
    left
    simpa [Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,union_assoc,e,h,np,d]
  have p := s.pure_if z (seed_mem_ancestors _ _ (s.av aa)) aa (scope_band_self _ _ _)
    (fun u => na (st.keep a aa (Or.inr u)))
  let F := s.cutB \ ancestors G U
  have f : F ⊆ s.cutB := sdiff_subset
  let C := s.cutB \ F
  have cf : C ∪ F = s.cutB := sdiff_union_of_subset f
  have cb : C ⊆ B := sdiff_subset.trans s.cb
  have ca : C ⊆ ancestors G U := by
    intro i hi
    obtain ⟨u,v⟩ := mem_sdiff.mp hi
    exact by_contra fun g => v (mem_sdiff.mpr ⟨u,g⟩)
  have d := s.shield_unbar st st' aa na p cb ca
  have u := Auxiliary26.sep_sub26 (sub_under G C) d
  have n : ¬ ∃ i ∈ F, i ∈ ancestors (bar G C) U := by
    rintro ⟨i,h,g⟩
    exact (mem_sdiff.mp h).2 (anc_sub (sub_bar _ _) Subset.rfl g)
  have g := s.shield_bar st st' aa na p (f.trans s.cb) (Z := U ∪ C)
    subset_union_left (union_subset_union Subset.rfl cb)
  have k := s.shield_bar st st' aa na p (X := B \ s.cutB) sdiff_subset
    (Z := U ∪ s.cutB) subset_union_left (union_subset_union Subset.rfl s.cb)
  have y0 := s.dropY st st' aa na p z
  right
  refine ⟨F,show F ⊆ s.cutB from f,?_⟩
  have cf' : s.cutB \ F ∪ F = s.cutB := cf
  change DSep G {a} (s.cutB \ F) U at d
  simpa [Crit.HoldsSets,Mut.graphSets,roleUnion,isolateSet,union_assoc,cf',C] using
    And.intro d (And.intro u (And.intro n (And.intro g (And.intro k y0))))

theorem finish {W : Finset (Fin n)} (wu : W ⊆ U)
    (h : DSep (bar G s.cutB) {t} (U \ W) (B ∪ W))
    (d : DSep (bar G {t}) {y} W ({t} ∪ (U \ W)))
    (a : DSep G (U \ W) W ∅)
    (r : DSep (bar G {t}) (U \ W) {t} ∅) : H_4 n G (s.roles U) := by
  refine GraphCond.PrunedBy.base _ (Or.inr ?_)
  refine ⟨W,show W ⊆ U from wu,?_,?_⟩
  · have e : B \ s.cutB ∪ (W ∪ s.cutB) = B ∪ W := by
      rw [union_comm W,← union_assoc,sdiff_union_of_subset s.cb]
    simpa [W_4_1,Crit.HoldsSets,Mut.graphSets,roleUnion,isolateSet,roles,e] using
      And.intro h (And.intro d (And.intro a r))
  apply Crit.Pruned.base
  trivial
end Plan
end
end Early27
namespace Early27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {n : ℕ} {G J : Graph (Fin n)} {V A B H U X Z : Finset (Fin n)}
    {i j t y h a b c : Fin n} {R : Fin 4 → Finset (Fin n)}
namespace Plan
variable (s : Plan G V A B t y)
include s
def Dark (s : Plan G V A B t y) (i : Fin n) := Zone G V t t i ∧ (s.pureA i → s.P i)
def Done (s : Plan G V A B t y) (U : Finset (Fin n)) :=
  ∀ i ∈ U, s.L i ∨ s.P i

theorem up (st : s.Stage U) (d : s.Done U) (v : i ∈ ancestors G U) :
    s.L i ∨ s.P i := by
  obtain ⟨j,u,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp v
  exact (d j u).imp (s.l_up (s.av (st.sub u)) r) (an_up r)

theorem pure_done (st : s.Stage U) (d : s.Done U) (p : s.pureA c) (h : s.Class U c) :
    s.L c ∨ s.P c := by
  rcases h with b|u|k|m
  · exact (disjoint_left.mp p.2 (scope_band_self _ _ _) (s.cb b)).elim
  · exact s.up st d u
  · exact Or.inr (s.pure_top p k)
  exact (m.2.2 p.2).elim

theorem dark_edge (st : s.Stage U) (d : s.Done U)
    (h : c ∈ ancestors (bar G s.cutB) ({t} ∪ (U ∪ B))) (e : i ∈ G c)
    (nv : i ∉ V) : s.Dark i ↔ s.Dark c := by
  have cg : c ∈ ancestors G ({t,t} ∪ V) := by
    rw [insert_eq_of_mem (mem_singleton_self _)]
    exact anc_sub (sub_bar _ _) (union_subset_union Subset.rfl
      (union_subset (st.sub.trans s.av) s.bv)) h
  have z := zone_edge cg e nv
  by_cases v : c ∈ ancestors G V
  · have iv := ancestors_parent_closed _ _ v e
    have eq : band G V i = band G V c :=
      band_of_mem (in_band.mpr ((clan_edge v e nv).mpr clan_self))
    constructor
    · rintro ⟨a,b⟩
      refine ⟨z.mp a,fun pc => ?_⟩
      have pi := b ⟨iv,by rw [eq];exact pc.2⟩
      refine (s.pure_done st d pc (s.classify st h)).resolve_left ?_
      exact fun l => s.pl pi (Relation.ReflTransGen.head
        (mem_sdiff.mpr ⟨e,fun k => s.pre (mem_singleton.mp k ▸ iv)⟩) l)
    rintro ⟨a,b⟩
    exact ⟨z.mpr a,fun p => an_up (.single e) (b ⟨v,by rw [← eq];exact p.2⟩)⟩
  have top := (top_cover cg).resolve_right v
  exact iff_of_true ⟨Or.inl (head_top top e nv),fun p => s.pure_top p (s.top (head_top top e nv))⟩
    ⟨Or.inl top,fun p => (v p.1).elim⟩

theorem dark_scope (h : s.Dark c) (aa : a ∈ A) (m : a ∈ insert c (G c)) : s.P a := by
  rcases h.1 with top|⟨i,hi,v,bc⟩
  · exact an_self ⟨Or.inl aa,Or.inl (in_scope.mpr ⟨c,s.top top,m⟩)⟩
  by_contra no
  have p := h.2 (s.pure_if h.1 (clan_sub v (in_band.mp bc)) aa
    (in_scope.mpr ⟨c,in_band.mpr clan_self,m⟩) no)
  exact no ((mem_insert.mp m).elim (fun e => e.symm ▸ p) (fun e => an_up (.single e) p))

theorem finalT (st : s.Stage U) (d : s.Done U) (w : X ⊆ U)
    (l : ∀ i ∈ U \ X, s.L i) :
    DSep (bar G s.cutB) {t} (U \ X) (B ∪ X) := by
  apply sep_coloring (fun i => s.Dark i ∧ i ∉ V)
  · intro i hi;rw [mem_singleton.mp hi]
    exact ⟨⟨Or.inl (Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))),
      fun p => (s.pre p.1).elim⟩,s.nt⟩
  · exact fun _ h f => f.2 (s.av (st.sub (mem_sdiff.mp h).1))
  rw [union_assoc,union_comm B,← union_assoc (U \ X),sdiff_union_of_subset w]
  intro c h i hi ni j hj nj
  have aux (k) (m : k ∈ insert c (bar G s.cutB c)) (nk : k ∉ B ∪ X) :
      (s.Dark k ∧ k ∉ V) ↔ s.Dark c := by
    have nv (p : s.Dark c) : k ∉ V := by
      intro kv
      have ka := (mem_union.mp (s.eq ▸ kv : k ∈ A ∪ B)).resolve_right
        (fun a => nk (mem_union_left _ a))
      have hk : k ∈ ancestors (bar G s.cutB) ({t} ∪ (U ∪ B)) :=
        (mem_insert.mp m).elim (fun e => e.symm ▸ h) (ancestors_parent_closed _ _ h)
      have g := s.dark_scope p ka (insert_subset_insert _ (sub_bar _ _ _) m)
      exact s.pl g (l _ (mem_sdiff.mpr ⟨s.stage_anc st ka hk,fun a => nk (mem_union_right _ a)⟩))
    rcases mem_insert.mp m with rfl|e
    · exact ⟨And.left,fun p => ⟨p,nv p⟩⟩
    have g := sub_bar _ _ _ e
    exact ⟨fun p => (s.dark_edge st d h g p.2).mp p.1,fun p => ⟨(s.dark_edge st d h g (nv p)).mpr p,nv p⟩⟩
  rw [union_comm X B] at ni nj
  exact (aux _ hi ni).trans (aux _ hj nj).symm

theorem color (st : s.Stage U) (d : s.Done U) (v : c ∈ ancestors G U)
    (e : i ∈ G c) : s.L i ↔ s.L c := by
  have cv := anc_sub (G := G) (fun _ => Subset.rfl) (st.sub.trans s.av) v
  exact ⟨fun l => (s.up st d v).resolve_right
    (fun p => s.pl (an_up (.single e) p) l),fun l => Relation.ReflTransGen.head
      (mem_sdiff.mpr ⟨e,fun h => s.pre (mem_singleton.mp h ▸ ancestors_parent_closed _ _ cv e)⟩) l⟩

theorem finalInd (st : s.Stage U) (d : s.Done U) (w : X ⊆ U)
    (l : ∀ i ∈ U \ X, s.L i) (p : ∀ i ∈ X, s.P i) :
    DSep G (U \ X) X ∅ := by
  apply sep_coloring s.L l (fun i hi => s.pl (p i hi))
  rw [union_empty,sdiff_union_of_subset w]
  intro c h i hi _ j hj _
  have a (k) (hk : k ∈ insert c (G c)) : s.L k ↔ s.L c :=
    (mem_insert.mp hk).elim (fun e => by rw [e]) (s.color st d h)
  exact (a i hi).trans (a j hj).symm

theorem finalY (st : s.Stage U) (d : s.Done U) (w : X ⊆ U)
    (p : ∀ i ∈ X, s.P i) :
    DSep (bar G {t}) {y} X ({t} ∪ (U \ X)) := by
  apply sep_coloring s.L
  · intro i hi;rw [mem_singleton.mp hi];exact .refl
  · exact fun i hi => s.pl (p i hi)
  intro c h i hi ni j hj nj
  have a (k) (hk : k ∈ insert c (bar G {t} c)) (nk : k ∉ {t} ∪ (U \ X)) : s.L k ↔ s.L c := by
    rcases mem_insert.mp hk with rfl|e
    · rfl
    have g := sub_bar _ _ _ e
    have e' : k ∈ under G {t} c := mem_sdiff.mpr ⟨g,fun h => nk (mem_union_left _ h)⟩
    refine ⟨fun kl => ?_,fun l => Relation.ReflTransGen.head e' l⟩
    obtain ⟨v,hv,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    have au (u : v ∈ U) := (s.color st d ((mem_ancestors_iff_reaches _ _ _).mpr
      ⟨v,u,reach_mono (sub_bar _ _) r⟩) g).mp kl
    have nt : ¬ Reach (bar G {t}) c t := by
      intro ct
      rcases ct.cases_tail with eq|⟨_,_,f⟩
      · exact bar_avoid e (mem_singleton.mpr eq.symm)
      exact bar_avoid f (mem_singleton_self _)
    rcases mem_union.mp hv with f|f
    · rcases mem_union.mp f with f|f
      · rw [mem_singleton.mp f] at r
        have u := reach_under_of_no_through {t} r (by simp [nt])
        refine reach_mono ?_ u
        intro i j hj
        exact mem_sdiff.mpr ⟨sub_bar _ _ _ (mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2⟩
      exact au (w f)
    rcases mem_union.mp f with f|f
    · rw [mem_singleton.mp f] at r
      exact (nt r).elim
    exact au (mem_sdiff.mp f).1
  exact (a i hi ni).trans (a j hj nj).symm
end Plan
end
end Early27
namespace Early27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {n : ℕ} {G J : Graph (Fin n)} {V A B H U X Z : Finset (Fin n)}
    {i j t y h a b c : Fin n} {R : Fin 4 → Finset (Fin n)}
namespace Plan
variable (s : Plan G V A B t y)
include s
theorem complete (st : s.Stage U) (d : s.Done U) : H_4 n G (s.roles U) := by
  classical
  let W := U.filter s.P
  have wu : W ⊆ U := filter_subset _ _
  have p : ∀ i ∈ W, s.P i := fun _ h => (mem_filter.mp h).2
  have l (i) (h : i ∈ U \ W) : s.L i := by
    obtain ⟨u,w⟩ := mem_sdiff.mp h
    exact (d _ u).resolve_right fun q => w (mem_filter.mpr ⟨u,q⟩)
  refine s.finish wu (s.finalT st d wu l) (s.finalY st d wu p) (s.finalInd st d wu l p) ?_
  apply DSep.symm
  exact Post27.nonpost s.ac (fun h => s.pre (anc_sub (G := G) (fun _ => Subset.rfl)
    (union_subset (sdiff_subset.trans (st.sub.trans s.av)) (empty_subset _)) h))

theorem next (st : s.Stage U) (nd : ¬ s.Done U) :
    ∃ a ∈ U, s.Stage (U.erase a) := by
  classical
  let W := U.filter (fun i => ¬ (s.L i ∨ s.P i))
  have nw : W.Nonempty := by
    by_contra no
    exact nd (fun i hi => by_contra (fun h => no ⟨i,mem_filter.mpr ⟨hi,h⟩⟩))
  obtain ⟨r,rk⟩ := s.ac
  obtain ⟨a,w,mx⟩ := W.exists_max_image r nw
  obtain ⟨au,neg⟩ := mem_filter.mp w
  refine ⟨a,au,fun i h => st.sub (mem_of_mem_erase h),?_,?_⟩
  · intro i ai u
    exact mem_erase.mpr ⟨fun e => neg (e ▸ u),st.keep i ai u⟩
  intro i ai u
  have iu := st.closed i ai (anc_sub (G := G) (fun _ => Subset.rfl) (erase_subset _ _) u)
  refine mem_erase.mpr ⟨?_,iu⟩
  rintro rfl
  obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp u
  obtain ⟨ne,ju⟩ := mem_erase.mp hj
  have jw : j ∈ W := mem_filter.mpr ⟨ju,fun h =>
    neg (h.imp (s.l_up (s.av (st.sub ju)) p) (an_up p))⟩
  exact (reach_rank_strict rk p ne.symm).not_ge (mx _ jw)

theorem stage (st : s.Stage U) : H_4 n G (s.roles U) := by
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases d : s.Done U
    · exact s.complete st d
    obtain ⟨a,au,h⟩ := s.next st d
    have h' : s.Stage (insert a (U.erase a)) := by rwa [insert_erase au]
    have nd := s.drop h h' (st.sub au) (notMem_erase _ _)
    have rem := s.erase (notMem_erase a U)
    rw [insert_erase au] at nd rem
    apply GraphCond.PrunedBy.step _ 0 a au nd
    rw [rem]
    exact ih _ (erase_ssubset au) h

theorem solve : H_4 n G (s.roles A) :=
  s.stage ⟨Subset.rfl,fun _ a _ => a,fun _ a _ => a⟩

end Plan

theorem pre (hg : Acyclic G) (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (np : t ∉ ancestors G (R 2 ∪ R 3)) (ds : DSep (under G {t}) {t} {y} (R 2)) :
    GraphCond.via 1 W_4 ![[0], [1], [2], [3], [4]] H_4 n G R := by
  let s := make hg hr hv np ds
  apply Cut27.via hr ds s.cb (fun _ h => (s.cut_iff.mp h).2)
  rw [splitB_roles27,hr.treatment,hr.outcome]
  exact s.solve

end
end Early27

open IdTheory.SetTools Auxiliary26.Nets26

/-- The outstanding case has a descendant of treatment in the first
block and at least one variable outside the scope of the treatment band. -/
def Last27 : Prop :=
  ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
    ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
    SetFormula.ValidAll G (F.bindSets R) t y → Reduced27 G R →
    ¬ C.HoldsSets G R → ¬ W_1.HoldsSets G R →
    ¬ W_2.HoldsSets G R → ¬ W_3.HoldsSets G R →
    DSep (under G {t}) {t} {y} (R 2) →
    t ∈ ancestors G (R 2) → ¬ R 2 ⊆ scope G (band G (R 2 ∪ R 3) t) →
    GraphCond.via 1 W_4 ![[0], [1], [2], [3], [4]] H_4 n G R

theorem necessary_of_last27 (last : Last27) : Formula.SetNecessary F H := by
  apply Cut27.necessary_of_remaining
  intro n G hg R t y hr hv red hc h1 h2 h3 ds h
  rcases h with np|⟨ht,sub⟩
  · exact Early27.pre hg hr hv np ds
  exact last n G hg R t y hr hv red hc h1 h2 h3 ds ht sub
namespace LastStep27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {n m : ℕ} {G J : Graph (Fin n)} {E V A B H U X Z : Finset (Fin n)}
    {i j t y h a b c : Fin n} {R : Fin 4 → Finset (Fin n)}
open Post27
def Tested (G : Graph (Fin n)) (A E U : Finset (Fin n)) (t y : Fin n) : Prop :=
  ∀ (m : ℕ) (M : Model G (fun _ => Fin m)) (g : Fin m → ℝ) (x : Vec n m),
    (∑ z ∈ off E x, marg M.joint A z *
      (marg (fun w => g (w y) * M.joint w) (insert t A) z / marg M.joint (insert t A) z)) =
      marg M.joint U x * ∑ w, g (w y) * M.doJoint {t} x w

theorem make_test (hg : Acyclic G) (hr : Binding R t y) (ae : R 2 = E ∪ U)
    (du : Disjoint E U) (ds : DSep G {t} E (U ∪ R 3))
    (h : ∀ (m : ℕ) (M : Model G (fun _ => Fin m)) (g : Fin m → ℝ) (x : Vec n m),
        ∑ z ∈ off E x, cost M t y (R 2) (R 3) g x z = 0)
    : Tested G (R 2) E U t y := by
  intro m M g x
  have sub : E ⊆ R 2 := by rw [ae];exact subset_union_left
  have ab := (hr.disjoint 2 3 (by decide)).mono_left sub
  obtain ⟨_,ta,_,ya,_,_⟩ := apart hr
  have ne : t ∉ E := fun a => ta (sub a)
  have pos (X Z) : 0 < cond M.joint X Z x :=
    div_pos (positive_margin M _ _) (positive_margin M _ _)
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (mul_pos (pos (R 3) ∅) (pos {t} (U ∪ R 3))).ne'
  have e := h m M g x
  have s : marg M.joint U x = ∑ z ∈ off E x, marg M.joint (R 2) z := by
    rw [ae,sum_marg_set _ du]
  rw [mul_zero,← e,s,sum_mul,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have av : R 2 ∪ R 3 = E ∪ (U ∪ R 3) := by rw [ae,union_assoc]
  have d := cond_off27 M.joint (show Disjoint E ({t} ∪ (U ∪ R 3)) by simp [du,ab,ne]) hz
  have b := cond_off27 M.joint (show Disjoint E (R 3 ∪ ∅) by simp [ab]) hz
  have a : cond M.joint (R 2) ∅ z = marg M.joint (R 2) z := by
    rw [cond,union_empty,marg_empty,← M.doJoint_empty z,M.sum_doJoint hg,div_one]
  rw [cost,av,markov hg M ds,d,b,a,delta]
  simp only [mul_comm (g _) (M.joint _),mul_comm (g _) (M.doJoint _ _ _)]
  ring
end
end LastStep27
namespace LastStep27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {n m : ℕ} {G J : Graph (Fin n)} {E V A B H U X Z : Finset (Fin n)}
    {i j t y h a b c : Fin n} {R : Fin 4 → Finset (Fin n)}
theorem test_transfer (hv : Tested G A E U t y)
    (M : Model G (fun i => Fin m)) (g : Fin m → ℝ)
    (x : ∀ i, Fin m) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin m) → Fin m → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (D : Finset (Fin n))
    (hd : ∀ N : Model G (fun i => Fin m),
      (∑ w, g (w y) * N.doJoint {t} x w) = ∑ w, g (w y) * N.doJoint D x w)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (insert t A) z = 0)
    (target : ∀ S : Finset (Fin n), Disjoint S D → S ≠ H →
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off E x, marg M.joint A z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (insert t A) z /
        marg M.joint (insert t A) z)) =
      marg M.joint U x * if Disjoint H D then ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, L i w (w i) else 0 := by
  classical
  let f (w : ∀ i, Fin m) (i : Fin n) := L i w (w i)
  let U0 := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin m) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin m) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin m) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (insert t A) z
  let goal := if Disjoint H D then ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, f w i else 0
  have expn (s : ℝ) (w : ∀ i, Fin m) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin m) :
      marg (fun w => g (w y) * P s w) (insert t A) z = (1-s)^H.card * q z := by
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
      ∃ N : Model G (fun i => Fin m), N.joint = P s ∧
        ∑ w, g (w y) * N.doJoint D x w = (1-s)^H.card * goal := by
    let N : Model G (fun i => Fin m) := {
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
    have ed (w) : N.doJoint D x w = M.doJoint D x w * ∏ i ∈ U0, K s w i := by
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
    have sub : H ⊆ U0 := fun i hi => mem_sdiff.mpr ⟨mem_univ _,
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
  let numer (z : Vec n m) (s : ℝ) := marg (P s) A z * q z
  let denom (z : Vec n m) (s : ℝ) := marg (P s) (insert t A) z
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
  have h : ∑ z ∈ off E x, numer z 1 / denom z 1 = marg (P 1) U x * goal := by
    apply interpolate_sum _ numer denom (fun s => marg (P s) U x * goal)
      (fun z => pol_mul (pol _ _) ⟨0,deg_const 0 _⟩)
      (fun z => pol _ _) (pol_mul (pol _ _) ⟨0,deg_const 0 _⟩) _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le
      have eq := hv m N g x
      rw [hd,he,e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [mul_left_comm _ (marg (P s) U x),← eq,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [signed]
      unfold numer denom
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact positive_margin _ _ _
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [numer,denom,ep,mul_div_assoc] at h
  exact h

end
end LastStep27
namespace LastStep27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {n m : ℕ} {G J : Graph (Fin n)} {E V A B H U X Z : Finset (Fin n)}
    {i j t y h a b c : Fin n} {R : Fin 4 → Finset (Fin n)}
theorem shrink (M : Model G (fun _ => Fin m)) (z : Scene n m)
    (ae : A = E ∪ U) (du : Disjoint E U)
    (f : Vec n m → ℝ) (r : ℝ)
    (eq : (∑ v ∈ off E z, marg (wide M).joint A v * f (core ∘ v)) =
       marg (wide M).joint U z * r) :
    (∑ v ∈ off E (core ∘ z), marg M.joint A v * f v) =
       marg M.joint U (core ∘ z) * r := by
  let d := ((tagSet A).card / (Fintype.card (Shade n) : ℝ)^n) * ((tagSet Eᶜ).card : ℝ)
  have tr (g : Vec n m → ℝ) :
      (∑ v ∈ off E z, marg (wide M).joint A v * g (core ∘ v)) =
        d * ∑ v ∈ off E (core ∘ z), marg M.joint A v * g v := by
    unfold d
    rw [mul_assoc,← expand_off E z (fun v => marg M.joint A v * g v),mul_sum]
    apply sum_congr rfl
    intro v _
    have h := wide_marg M A v (fun _ => 1)
    simp only [mul_one] at h
    rw [h,mul_assoc]
  have d1 := tr (fun _ => 1)
  simp only [mul_one,ae,sum_marg_set _ du] at d1
  have nd : d ≠ 0 := by
    intro h
    rw [h, zero_mul] at d1
    exact (positive_margin _ _ _).ne' d1
  apply mul_left_cancel₀ nd
  rw [← tr,eq,d1,mul_assoc]

theorem network (hG : Acyclic G) (ya : y ∉ insert t A)
    (ae : A = E ∪ U) (du : Disjoint E U) (hv : Tested G A E U t y)
    (N : Network G (insert t A) t y)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ (insert t A) → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0) :
    (∑ z ∈ off E x, marg M.joint A z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (insert t A) z /
        marg M.joint (insert t A) z)) =
      marg M.joint U x * if t ∈ N.H then 0 else ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w := by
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
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (insert t A) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    refine marked_zero hG ya N K S (fun _ => True) trivial (fun sub ys => by
        by_contra hn
        exact ne (N.connected _ sub ys fun e he => by_contra fun n => hn ⟨e,he,trivial,n⟩)) _ (fun w => (wide M).joint w) ?_ ?_
    · intro i hi _ _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)

  let D : Finset (Fin n) := {t}
  have hd (W : Model G (fun _ => Colors n m)) :
      (∑ w, g (w y) * W.doJoint {t} z w) = ∑ w, g (w y) * W.doJoint D z w := rfl
  have target (S : Finset (Fin n)) (_ : Disjoint S D) (ne : S ≠ N.H) :
      ∑ w, g (w y) * (wide M).doJoint D z w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    refine marked_zero hG ya N K S (fun _ => True) trivial (fun sub ys => by
        by_contra hn
        exact ne (N.connected _ sub ys fun e he => by_contra fun n => hn ⟨e,he,trivial,n⟩)) univ ((wide M).doJoint D z) (fun _ _ _ _ _ _ _ => mem_univ _) ?_
    intro i ni it _ j w
    have h : (∀ a ∈ D, reverseBit w i j a = z a) ↔ ∀ a ∈ D, w a = z a :=
      forall₂_congr fun a ha => by
        rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ D from fun h => ni (mem_insert.mpr (Or.inl (mem_singleton.mp h)))))]
    simp only [Model.doJoint,h,inv]
    split <;> rfl
  have e := test_transfer hv (wide M) g z N.H L ll (marked_norm hG N M K norm)
    (fun i w v => marked_bound N bound i _) D hd zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,marked_all]
  simp only [e',Post27.wide_ratio,projected_do hG,D,disjoint_singleton_right,ite_not] at e
  have q := shrink M z ae du (fun v => marg (fun w => M.joint w * k w) (insert t A) v /
    marg M.joint (insert t A) v) _ e
  rw [zx] at q
  exact q

end
end LastStep27
namespace LastStep27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {n m : ℕ} {G J : Graph (Fin n)} {E V A B H U X Z : Finset (Fin n)}
    {i j t y h a b c : Fin n} {R : Fin 4 → Finset (Fin n)}

structure Setup (G : Graph (Fin n)) (A E U : Finset (Fin n)) (t y : Fin n) : Prop where
  hg : Acyclic G
  ta : t ∉ A
  ya : y ∉ insert t A
  ae : A = E ∪ U
  du : Disjoint E U
  hv : Tested G A E U t y

namespace Setup
variable (s : Setup G A E U t y)
include s
theorem top_test (sj : J.Sub G) (M : Model J (fun _ => Fin 2))
    (cov : X ⊆ scope G (canopy G (insert t A) y))
    (less : X ⊆ A ∨ (Disjoint X (insert t A) ∧ DSep J X {t} A))
    (x r : Vec n 2) :
    marg (restricted M.joint X r) U x =
      marg M.joint U x * marg (M.doJoint {t} x) X r := by
  classical
  let V := insert t A
  have ny : y ∉ V := s.ya
  obtain ⟨N,en⟩ := top_net G V t y ∅ (by simp) (by simp)
  rw [union_empty] at en
  have avoid (i) (hi : i ∈ N.H) := hidden_top ny (show i ∈ canopy G V y from en ▸ hi)
  let K (i : Fin n) (w : Vec n 2) : ℝ :=
    if ∀ j ∈ X, j ∈ insert i (G i) → w j = r j then 1 else 0
  have loc (i w z) (h : ∀ j ∈ insert i (G i), w j = z j) : K i w = K i z := by
    unfold K; congr 1
    exact propext (forall₂_congr fun j _ => forall_congr' fun e => by rw [h _ e])
  have pe (f : Vec n 2 → ℝ) (w : Vec n 2) :
      f w * (∏ i ∈ N.H, K i w) = restricted f (X) r w := by
    unfold restricted
    split
    next h => rw [prod_eq_one (fun i _ => show K i w = 1 from ite_eq_left fun j hj _ => h j hj),mul_one]
    next h =>
      obtain ⟨i,hi,ne⟩ : ∃ i ∈ X, w i ≠ r i := by
        by_contra hn; exact h fun i hi => by_contra fun ne => hn ⟨i,hi,ne⟩
      obtain ⟨c,hc,e⟩ := in_scope.mp (cov hi)
      rw [prod_eq_zero (show c ∈ N.H by rw [en]; exact hc)
        (show K c w = 0 from ite_eq_right fun g => ne (g i hi e)),mul_zero]
  have et : t ∉ N.H := fun h => avoid _ h (mem_insert_self _ _)
  have k := network s.hg s.ya s.ae s.du s.hv N (M.lift sj) x K loc
    (by intro i w; unfold K; split <;> simp) (fun i hi iv => (avoid i hi iv).elim)
  rw [ite_eq_right et] at k
  change (∑ z ∈ off E x, marg M.joint A z * (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w)
    (insert t A) z / _)) = marg M.joint U x * ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w at k
  have pd : ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w =
      marg (M.doJoint {t} x) X r := by
    simp only [pe,marg,restricted,sum_filter]
  rw [pd,funext (pe M.joint)] at k
  rw [← k,← sum_marg_set _ s.du,← s.ae]
  refine sum_congr rfl fun z _ => ?_
  have h := event_less (sub_ac s.hg sj) M (D := {t}) (by simpa using less : X ⊆ A ∨
    (Disjoint X ({t} ∪ A) ∧ DSep J X {t} A)) r z
  rw [singleton_union] at h
  change _ = _ * probAt M.joint X r (insert t A) z
  rw [h,probAt,
    mul_div_cancel₀ _ (positive_margin _ _ _).ne']

theorem top_moment (sj : J.Sub G) (M : Model J (fun _ => Fin 2))
    (cov : X ⊆ scope G (canopy G (insert t A) y))
    (less : X ⊆ A ∨ (Disjoint X (insert t A) ∧ DSep J X {t} A))
    (zu : Z ⊆ U) (x : Vec n 2) :
    marg M.joint (X ∪ Z) x =
      marg M.joint Z x * marg (M.doJoint {t} x) X x := by
  have dz : Disjoint (U \ Z) Z := disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2)
  have tz : t ∉ U \ Z := fun h => s.ta (by rw [s.ae];exact mem_union_right _ (mem_sdiff.mp h).1)
  have q : marg (restricted M.joint X x) Z x = marg M.joint (X ∪ Z) x := by
    simp only [marg,restricted,sum_filter,Finset.forall_mem_union,ite_and]
    apply sum_congr rfl
    intro w _
    split_ifs <;> tauto
  rw [← q,← sum_marg_set _ dz,← sum_marg_set M.joint dz,sdiff_union_of_subset zu,sum_mul]
  apply sum_congr rfl
  intro z hz
  rw [s.top_test sj M cov less z x, M.doJoint_congr {t} (x0' := x)
    (by intro i hi; obtain rfl := mem_singleton.mp hi; simp only [off,mem_filter] at hz; exact hz.2 _ tz)]

end Setup
end
end LastStep27
namespace LastStep27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {n m : ℕ} {G J : Graph (Fin n)} {E V A B H U X Z : Finset (Fin n)}
    {i j t y h a b c : Fin n} {R : Fin 4 → Finset (Fin n)}
namespace Setup
variable (s : Setup G A E U t y)
include s

theorem undisturbed (sj : J.Sub G) (M : Model J (fun _ => Fin 2))
    (cov : i ∈ scope G (canopy G (insert t A) y))
    (less : i ∈ A ∨ (i ∉ insert t A ∧ DSep J {i} {t} A)) (x : Vec n 2) :
    marg M.joint {i} x = marg (M.doJoint {t} x) {i} x := by
  have q := s.top_moment sj M (singleton_subset_iff.mpr cov) (by simpa using less) (empty_subset U) x
  rw [union_empty,marg_empty,← M.doJoint_empty x,M.sum_doJoint (sub_ac s.hg sj),one_mul] at q
  simpa only [M.doJoint_empty x] using q

theorem distinct (sj : J.Sub G)
    (cov : i ∈ scope G (canopy G (insert t A) y))
    (less : i ∈ A ∨ (i ∉ insert t A ∧ DSep J {i} {t} A))
    (p : Reach J c i) (q : Reach J c j) (ju : j ∈ U) : False := by
  apply no_trek (sub_ac s.hg sj) p q
  intro M x
  rw [s.top_moment sj M (singleton_subset_iff.mpr cov) (by simpa using less)
    (singleton_subset_iff.mpr ju), ← s.undisturbed sj M cov less,mul_comm]

theorem no_tip (ia : i ∈ A) (cov : i ∈ scope G (canopy G (insert t A) y))
    (p : Reach G t i) : False := by
  let J := bar G {t}
  have sj := sub_bar G {t}
  obtain ⟨r,rank⟩ := id s.hg
  have pp : Reach J t i := by
    clear cov ia
    induction p with
    | refl => exact .refl
    | @tail v w q e ih =>
      have ne : w ≠ t := ne_of_apply_ne r ((reach_rank rank q).trans_lt (rank _ _ e)).ne'
      exact ih.tail (by simpa [J,bar,ne] using e)
  apply no_trek (sub_ac s.hg sj) pp .refl
  intro M x
  have q := s.undisturbed sj M cov (.inl ia) x
  change _ = M.effect t i x at q
  rw [Post27.at_root (sub_ac s.hg sj) (by simp [bar]) (ne_of_mem_of_not_mem ia s.ta).symm,
    cond] at q
  exact (eq_div_iff (positive_margin _ _ _).ne').mp q |>.symm
end Setup
end
end LastStep27
namespace LastStep27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {n m : ℕ} {G J : Graph (Fin n)} {E V A B H U X Z : Finset (Fin n)}
    {i j t y h a b c : Fin n} {R : Fin 4 → Finset (Fin n)}
private theorem isolate_path (hG : Acyclic G) (_av : a ∈ V)
    (_nh : h ∉ V) (p : Reach (under G V) h a) :
    ∃ J : Graph (Fin n), J.Sub G ∧ Reach J h a ∧
      (∀ j, Reach G a j → Reach J a j) ∧
      ∀ X Z, X ⊆ V → a ∉ X → a ∈ Z → DSep J {h} X Z := by
  classical
  let L := ancestors (under G V) {a}
  let J : Graph (Fin n) := fun i =>
    if i ∈ L then under G V i else G i \ (L \ {a})
  have sub : J.Sub G := by
    intro i j e
    unfold J at e; split at e
    · exact (mem_sdiff.mp e).1
    exact (mem_sdiff.mp e).1
  have la : a ∈ L := seed_mem_ancestors _ _ (mem_singleton_self _)
  have only (i) (il : i ∈ L) (iv : i ∈ V) : i = a :=
    reach_from_sink (fun _ e => (mem_sdiff.mp e).2 iv) ((mem_ancestors_singleton_iff _ _ _).mp il)
  refine ⟨J,sub,?_,?_,?_⟩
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
      have gi := q
      have ni : i ∉ L \ {a} := by
        intro hi
        exact (not_lt_of_ge (le i (mem_sdiff.mp hi).1))
          (reach_rank_strict rank gi (by simpa [eq_comm] using (mem_sdiff.mp hi).2))
      have nj : j ∉ L := fun hi => (not_lt_of_ge (le _ hi))
        ((reach_rank rank gi).trans_lt (rank _ _ e))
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

theorem no_hidden (s : Setup G A E U t y) (hi : h ∈ canopy G (insert t A) y)
    (p : Reach (under G (insert t A)) h a) (aa : a ∈ A)
    (q : a ∈ ancestors G U) : False := by
  have nh := hidden_top s.ya hi
  obtain ⟨J,sj,r,f,d⟩ := isolate_path s.hg (mem_insert_of_mem aa) nh p
  obtain ⟨j,ju,g⟩ := (mem_ancestors_iff_reaches _ _ _).mp q
  exact s.distinct sj (self_scope hi) (.inr ⟨nh,d {t} A (by simp)
    (by simpa using ne_of_mem_of_not_mem aa s.ta) aa⟩) .refl (r.trans (f j g)) ju

end
end LastStep27
namespace LastStep27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {n m : ℕ} {G J : Graph (Fin n)} {E V A B H U X Z : Finset (Fin n)}
    {i j t y h a b c : Fin n} {R : Fin 4 → Finset (Fin n)}
/-- Summing the pinned equalities over the remaining variables gives
ordinary adjustment, on all models with a common state-space size. -/
theorem adjust (hg : Acyclic G) (hr : Binding R t y)
    (ae : R 2 = E ∪ U) (du : Disjoint E U) (ds : DSep G {t} E (U ∪ R 3))
    (cost : ∀ (m : ℕ) (M : Model G (fun _ => Fin m)) (g : Fin m → ℝ) (x : Vec n m),
        ∑ z ∈ off E x, Post27.cost M t y (R 2) (R 3) g x z = 0) :
    ∀ d : ℕ, SetFormula.Valid G (fun _ => Fin d)
      (formula13.bindSets (regroup ![[0],[1],[2],[]] R)) t y := by
  intro d M x
  obtain ⟨_,ta,_,ya,_,_⟩ := apart hr
  have tu : t ∉ U := fun h => ta (by rw [ae];exact mem_union_right _ h)
  have yu : y ∉ U := fun h => ya (by rw [ae];exact mem_union_right _ h)
  have mass (z : Vec n d) : marg M.joint ∅ z = 1 := by
    rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint hg]
  have sum : ∑ z ∈ off U x, marg M.joint U z = 1 := by
    simpa only [union_empty,mass] using sum_marg_set M.joint (show Disjoint U ∅ by simp) x
  have m (z : Vec n d) : cond M.joint (R 2) ∅ z = marg M.joint (R 2) z := by
    rw [cond,union_empty,mass,div_one]
  rw [eval_formula13_emptyB (binding_regroup_emptyB27 hr) (by simp [regroup,roleUnion])]
  rw [show regroup ![[0],[1],[2],[]] R 2 = R 2 by simp [regroup,roleUnion],adjustment27]
  change (∑ z ∈ off (R 2) x, cond M.joint (R 2) ∅ z * cond M.joint {y} (R 2 ∪ {t}) z) = _
  rw [union_comm (R 2) {t},singleton_union,show off (R 2) x = off (E ∪ U) x by rw [ae],
    split_sum du,← one_mul (M.effect t y x),← sum,sum_mul]
  apply sum_congr rfl
  intro z hz
  simp only [off,mem_filter] at hz
  have fx : M.effect t y z = M.effect t y x := by
    rw [Model.effect,Model.effect,M.doJoint_congr {t} (x0' := x) (by simp [hz.2 _ tu])]
    exact marg_congr _ _ (by simp [hz.2 _ yu])
  simp only [m,Post27.pinned hg hr ae du ds cost M z,fx]

end
end LastStep27
namespace LastStep27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {n m : ℕ} {G J : Graph (Fin n)} {E V A B H U X Z : Finset (Fin n)}
    {i j t y h a b c : Fin n} {R : Fin 4 → Finset (Fin n)}
def Pure (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n) : Prop :=
  ∀ h ∈ ancestors G V, h ∈ canopy G V y → t ∉ scope G (band G V h)

theorem purity (hg : Acyclic G) (hr : Binding R t y)
    (hv : ∀ d : ℕ, SetFormula.Valid G (fun _ => Fin d)
      (formula13.bindSets (regroup ![[0],[1],[2],[]] R)) t y) : Pure G (insert t (R 2)) t y := by
  intro h hh ht
  have r := binding_regroup_emptyB27 hr
  have q := Auxiliary13.band_pure hg r hv
    (V := insert t (R 2)) (by simp [regroup,roleUnion]) hh ht
  intro x
  rcases q with d|d <;> exact disjoint_left.mp d x (mem_insert_self _ _)

end
end LastStep27
namespace LastStep27
open IdTheory.SetTools Auxiliary26.Nets26
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {n m : ℕ} {G J : Graph (Fin n)} {E V A B H U X Z : Finset (Fin n)}
    {i j t y h a b c : Fin n} {R : Fin 4 → Finset (Fin n)}
structure Situation (G : Graph (Fin n)) (A E U : Finset (Fin n)) (t y : Fin n)
    : Prop extends Setup G A E U t y where
  post : t ∈ ancestors G A
  clean : Pure G (insert t A) t y
  tlink : ∀ a ∈ E, ¬ DSep G {t} {a} (A \ {a})
  ylink : ∀ a ∈ E, ¬ DSep G {y} {a} (insert t A \ {a})

namespace Situation
theorem top (u : Top G V t t i) : i ∈ canopy G V t := by
  rcases u with u|u
  · exact u
  exact anc_sub (G := under G V) (fun _ _ e => mem_sdiff.mpr
    ⟨(mem_sdiff.mp e).1,fun h => (mem_sdiff.mp e).2 (mem_insert_of_mem h)⟩) Subset.rfl u

variable (s : Situation G A E U t y)
include s

theorem ea (e : a ∈ E) : a ∈ A := by rw [s.ae];exact mem_union_left _ e

theorem cover (e : a ∈ E) :
    a ∈ scope G (canopy G (insert t A) y) ∨
    ∃ h ∈ canopy G (insert t A) y, h ∈ ancestors G (insert t A) ∧
      ∃ c ∈ band G (insert t A) h, a ∈ insert c (G c) := by
  obtain ⟨c,z,d⟩ := zone_cover s.ya s.ya (mem_insert_of_mem (s.ea e))
    (by simpa using s.ylink a e)
  rcases z with q|⟨h,b,m,k⟩
  · exact Or.inl (in_scope.mpr ⟨c,top q,d⟩)
  exact Or.inr ⟨h,top b,m,c,k,d⟩

theorem anc (hc : c ∈ ancestors G (insert t A)) : c ∈ ancestors G A := by
  apply back_prop G (insert t A) (· ∈ ancestors G A) _ (fun _ hi _ e =>
    ancestors_parent_closed _ _ hi e) c hc
  intro i hi
  rcases mem_insert.mp hi with rfl|h
  · exact s.post
  exact seed_mem_ancestors _ _ h

theorem terminal (e : a ∈ E) (sink : ∀ c ∈ ancestors G A, a ∉ G c) :
    a ∈ scope G (canopy G (insert t A) y) := by
  rcases s.cover e with q|⟨h,ht,hh,c,bc,ac⟩
  · exact q
  have eqac := (mem_insert.mp ac).resolve_right (sink c (s.anc (clan_sub hh (in_band.mp bc))))
  subst c
  have d := sink_block hh bc (mem_insert_of_mem (s.ea e)) (fun i hi => sink i (s.anc hi))
    (show ({t} : Finset _) ⊆ insert t A by simp)
    (disjoint_singleton_right.mpr (s.clean h hh ht))
  have eq : insert t A \ insert a {t} = A \ {a} := by
    ext i
    have ta := s.ta
    simp only [mem_sdiff,mem_insert,mem_singleton]
    grind
  rw [eq] at d
  exact (s.tlink a e d).elim

theorem classify (hi : i ∈ ancestors G A) :
    i ∈ ancestors G U ∨
    ∃ a ∈ A, a ∈ scope G (canopy G (insert t A) y) ∧ Reach G i a := by
  obtain ⟨a,aa,p,sink⟩ := terminal_reach s.hg hi
  rcases mem_union.mp (s.ae ▸ aa : a ∈ E ∪ U) with e|u
  · exact Or.inr ⟨a,aa,s.terminal e sink,p⟩
  exact Or.inl ((mem_ancestors_iff_reaches _ _ _).mpr ⟨a,u,p⟩)

theorem cannot (hi : i ∈ ancestors G U)
    (aa : a ∈ A) (tip : a ∈ scope G (canopy G (insert t A) y))
    (p : Reach G i a) : False := by
  obtain ⟨j,ju,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact s.toSetup.distinct (fun _ => Subset.rfl) tip (.inl aa) p q ju

theorem lead (aa : a ∈ A) : a ∈ ancestors G U := by
  rcases mem_union.mp (s.ae ▸ aa : a ∈ E ∪ U) with e|u
  · by_contra h
    have tp : t ∈ ancestors G U := by
      rcases s.classify s.post with q|⟨b,bm,tip,p⟩
      · exact q
      exact (s.toSetup.no_tip bm tip p).elim
    apply s.tlink a e
    apply sep_coloring (· ∈ ancestors G U) (by simpa using tp) (by simpa using h)
    rw [union_assoc,singleton_union a,← erase_eq,insert_erase aa,singleton_union]
    intro c hc i hi _ j hj _
    have edge (i) (hi : i ∈ insert c (G c)) : i ∈ ancestors G U ↔ c ∈ ancestors G U := by
      rcases mem_insert.mp hi with rfl|g
      · rfl
      refine ⟨fun m => ?_,fun m => ancestors_parent_closed _ _ m g⟩
      rcases s.classify (s.anc hc) with q|⟨b,bm,tip,p⟩
      · exact q
      exact (s.cannot m bm tip (p.head g)).elim
    exact (edge i hi).trans (edge j hj).symm
  exact seed_mem_ancestors _ _ u

theorem empty (e : a ∈ E) : False := by
  rcases s.cover e with tip|⟨h,ht,hh,_⟩
  · exact s.cannot (s.lead (s.ea e)) (s.ea e) tip .refl
  have hh' := hh
  rw [← cut_anc] at hh'
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hh'
  rcases mem_insert.mp hv with rfl|va
  · exact s.clean h hh ht (self_scope (band_path p (seed_mem_ancestors _ _ (mem_insert_self _ _))))
  exact no_hidden s.toSetup ht p va (s.lead va)

end Situation
end
end LastStep27

open LastStep27
set_option maxHeartbeats 1400000 in
theorem last27 : Last27 := by
  intro n G hg R t y hr hv red hc h1 h2 h3 _ ht sub
  exfalso
  obtain ⟨_,_,_,_,a,_,b⟩ := residual_obstructions27 hg hr hv hc h1 h2 h3
  have hp : t ∈ ancestors G (R 2 ∪ R 3) :=
    anc_sub (fun _ => Subset.rfl) subset_union_left ht
  obtain ⟨E,U,ae,du,ds,cost,ee⟩ := Post27.pin_set hg hr hv red rfl hp a b
  obtain ⟨ty,ta,_,ya,_,_⟩ := apart hr
  have inA {i} (hi : i ∈ E) : i ∈ R 2 := by rw [ae]; exact mem_union_left _ hi
  have d {i} (hi : i ∈ E) : DSep G {t} {i} (R 3 ∪ (R 2 \ {i})) := by
    have m := sepMove ds hi
    have eq : R 3 ∪ (R 2 \ {i}) = E.erase i ∪ (U ∪ R 3) := by
      have ni := disjoint_left.mp du hi
      rw [ae]
      ext j
      simp only [mem_union,mem_sdiff,mem_singleton,mem_erase]
      grind
    rw [eq]
    exact m
  have s : Situation G (R 2) E U t y := by
    refine ⟨⟨hg,ta,by simp [ty.symm,ya],ae,du,make_test hg hr ae du ds cost⟩,ht,
      purity hg hr (adjust hg hr ae du ds cost),?_,?_⟩
    · intro i hi
      exact (reduced27_A_links hr red (inA hi)).1.resolve_left (not_not.mpr (d hi))
    intro i hi
    have ny := (reduced27_A_links hr red (inA hi)).2.1.resolve_left (not_not.mpr (d hi))
    have eq : insert t (R 2) \ {i} = R 2 \ {i} ∪ {t} := by
      have ne := ne_of_mem_of_not_mem (inA hi) ta
      ext j
      simp only [mem_union,mem_sdiff,mem_singleton,mem_insert]
      grind
    rwa [eq]
  obtain ⟨i,hi,ni⟩ := not_subset.mp sub
  exact s.empty (a := i) (by rw [ee]; exact mem_sdiff.mpr ⟨hi,ni⟩)

theorem necessary : Formula.SetNecessary F H :=
  necessary_of_last27 last27

end IdTheory.Discovered.Shape27

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape27.F IdTheory.Discovered.Shape27.H :=
  IdTheory.Discovered.Shape27.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape27.F IdTheory.Discovered.Shape27.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape27.necessary

#print axioms IdTheory.Discovered.Shape27.necessary
