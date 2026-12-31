import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetPart

namespace IdTheory.Discovered.Shape28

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

/-- A step to P(y | c, b, do(a, t)) averaged over P(a, c | t) P(b): ({Y} ⊥ {D} | {A, B, C, T} in G[bar A,T; under D]). -/
def W_1_1_1 : Crit 6 := (.dsep ⟨[2, 0], [5]⟩ [1] [5] [2, 3, 4, 0])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G) ∧ ¬(C ∈ An(C) in G)). -/
def C_1_1_1 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.not (.anc ⟨[], []⟩ 3 3)) (.not (.anc ⟨[], []⟩ 4 4))))

/-- Its removals: (((¬(D ∈ An(B) in G) ∧ ¬(D ∈ An(C) in G)) ∧ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T,D])) ∨ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T])); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (({D} ⊥ {A, T} | {B} in G[under A,T]) ∧ ({D} ⊥ {C} | {A, B, T} in G[bar A,T]))); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (for some part E of A: ((({D} ⊥ {E} | {C} in G) ∧ ¬(A ∈ An(C) in G) ∧ ({D} ⊥ {A} | {C} in G[bar A])) ∧ ((¬(T ∈ An(C) in G) ∧ ¬(T ∈ An(D) in G)) ∨ ({D} ⊥ {T} | {A, C, E} in G[bar A,E])) ∧ ({D} ⊥ {B} | {A, C, E, T} in G[bar A,E,T])))). -/
def D_1_1_1 : Fin 3 → GraphCond 6 := ![(GraphCond.or (Crit.sets ((.and (.and (.not (.anc ⟨[], []⟩ 5 3)) (.not (.anc ⟨[], []⟩ 5 4))) (.dsep ⟨[2, 0, 5], []⟩ [1] [5] [0, 2, 3, 4])) : Crit 6))
    (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (Crit.sets ((.and (.dsep ⟨[], [2, 0]⟩ [5] [2, 0] [3]) (.dsep ⟨[2, 0], []⟩ [5] [4] [2, 3, 0])) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (GraphCond.somePart 0 (.and (.and (.dsep ⟨[], []⟩ [5] [6] [4]) (.and (.not (.anc ⟨[], []⟩ 2 4)) (.dsep ⟨[2], []⟩ [5] [2] [4]))) (.and (.or (.and (.not (.anc ⟨[], []⟩ 0 4)) (.not (.anc ⟨[], []⟩ 0 5))) (.dsep ⟨[2, 6], []⟩ [5] [0] [2, 4, 6])) (.dsep ⟨[2, 6, 0], []⟩ [5] [3] [2, 4, 6, 0])))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_1_1 : GraphCond 5 := GraphCond.PrunedBy
  (GraphCond.or C_1_1.sets
    (GraphCond.via 0 W_1_1_1 ![[0], [1], [2], [3, 5], [4]] (GraphCond.PrunedBy C_1_1_1.sets D_1_1_1))) D_1_1

/-- A step to P(y | t), the effect: ((¬(C ∈ An(C) in G) ∨ ({Y} ⊥ {C} | {A, B, T} in G[bar A])) ∧ ({A} ⊥ {Y} | {B, T} in G[under A]) ∧ ({T} ⊥ {Y} | {} in G[under T])). -/
def W_1_2 : Crit 5 := (.and (.or (.not (.anc ⟨[], []⟩ 4 4)) (.dsep ⟨[2], []⟩ [1] [4] [2, 3, 0])) (.and (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]) (.dsep ⟨[], [0]⟩ [0] [1] [])))

/-- Its criterion: true. -/
def C_1_2 : Crit 5 := .tt

/-- Its removals: false; false; false. -/
def D_1_2 : Fin 3 → Crit 6 := ![.ff, .ff, .ff]

/-- A step to P(y | b, c, t, do(a)) averaged over P(a, b | t) P(c): (({T} ⊥ {C} | {A, B, D} in G[bar A]) ∧ ({Y} ⊥ {D} | {A, B, C, T} in G[bar A]) ∧ ({C} ⊥ {D} | {} in G)). -/
def W_1_3 : Crit 6 := (.and (.dsep ⟨[2], []⟩ [0] [4] [2, 3, 5]) (.and (.dsep ⟨[2], []⟩ [1] [5] [2, 3, 4, 0]) (.dsep ⟨[], []⟩ [4] [5] [])))

/-- Its criterion: ((¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G) ∧ ¬(C ∈ An(C) in G)) ∧ ({T} ⊥ {Y} | {} in G[under T])). -/
def C_1_3 : Crit 5 := (.and (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.not (.anc ⟨[], []⟩ 3 3)) (.not (.anc ⟨[], []⟩ 4 4)))) (.dsep ⟨[], [0]⟩ [0] [1] []))

/-- Its removals: (({Y} ⊥ {D} | {T, A, B, C} in G[bar A]) ∨ ((¬(D ∈ An(B) in G[bar A]) ∧ ¬(D ∈ An(C) in G[bar A]) ∧ ¬(D ∈ An(T) in G[bar A])) ∧ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,D]))); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A]) ∨ (({D} ⊥ {A} | {B, T} in G[under A]) ∧ ({D} ⊥ {C} | {A, B, T} in G[bar A]))); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A]) ∨ (for some part E of A: (({D} ⊥ {E} | {C} in G) ∧ ¬(A ∈ An(C) in G) ∧ ({D} ⊥ {A} | {C} in G[bar A]) ∧ ({D} ⊥ {B, T} | {A, C, E} in G[bar A,E])))). -/
def D_1_3 : Fin 3 → GraphCond 6 := ![(GraphCond.or (Crit.sets ((.dsep ⟨[2], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (Crit.sets ((.and (.and (.not (.anc ⟨[2], []⟩ 5 3)) (.and (.not (.anc ⟨[2], []⟩ 5 4)) (.not (.anc ⟨[2], []⟩ 5 0)))) (.dsep ⟨[2, 5], []⟩ [1] [5] [0, 2, 3, 4])) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (Crit.sets ((.and (.dsep ⟨[], [2]⟩ [5] [2] [3, 0]) (.dsep ⟨[2], []⟩ [5] [4] [2, 3, 0])) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (GraphCond.somePart 0 (.and (.dsep ⟨[], []⟩ [5] [6] [4]) (.and (.not (.anc ⟨[], []⟩ 2 4)) (.and (.dsep ⟨[2], []⟩ [5] [2] [4]) (.dsep ⟨[2, 6], []⟩ [5] [3, 0] [2, 4, 6]))))))]

/-- A step to P(y | c, b, do(a, t)) averaged over P(a, c | t) P(b): ({T} ⊥ {Y} | {A, B, C} in G[bar A; under T]). -/
def W_1_3_1 : Crit 5 := (.dsep ⟨[2], [0]⟩ [0] [1] [2, 3, 4])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G) ∧ ¬(C ∈ An(C) in G)). -/
def C_1_3_1 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.not (.anc ⟨[], []⟩ 3 3)) (.not (.anc ⟨[], []⟩ 4 4))))

/-- Its removals: (((¬(D ∈ An(B) in G) ∧ ¬(D ∈ An(C) in G)) ∧ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T,D])) ∨ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T])); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (({D} ⊥ {A, T} | {B} in G[under A,T]) ∧ ({D} ⊥ {C} | {A, B, T} in G[bar A,T]))); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (for some part E of A: ((({D} ⊥ {E} | {C} in G) ∧ ¬(A ∈ An(C) in G) ∧ ({D} ⊥ {A} | {C} in G[bar A])) ∧ ((¬(T ∈ An(C) in G) ∧ ¬(T ∈ An(D) in G)) ∨ ({D} ⊥ {T} | {A, C, E} in G[bar A,E])) ∧ ({D} ⊥ {B} | {A, C, E, T} in G[bar A,E,T])))). -/
def D_1_3_1 : Fin 3 → GraphCond 6 := ![(GraphCond.or (Crit.sets ((.and (.and (.not (.anc ⟨[], []⟩ 5 3)) (.not (.anc ⟨[], []⟩ 5 4))) (.dsep ⟨[2, 0, 5], []⟩ [1] [5] [0, 2, 3, 4])) : Crit 6))
    (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (Crit.sets ((.and (.dsep ⟨[], [2, 0]⟩ [5] [2, 0] [3]) (.dsep ⟨[2, 0], []⟩ [5] [4] [2, 3, 0])) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (GraphCond.somePart 0 (.and (.and (.dsep ⟨[], []⟩ [5] [6] [4]) (.and (.not (.anc ⟨[], []⟩ 2 4)) (.dsep ⟨[2], []⟩ [5] [2] [4]))) (.and (.or (.and (.not (.anc ⟨[], []⟩ 0 4)) (.not (.anc ⟨[], []⟩ 0 5))) (.dsep ⟨[2, 6], []⟩ [5] [0] [2, 4, 6])) (.dsep ⟨[2, 6, 0], []⟩ [5] [3] [2, 4, 6, 0])))))]

/-- A step to P(y | c, b, do(a, t)) averaged over P(a, c | t) P(b): ({Y} ⊥ {D} | {A, B, C, T} in G[bar A,T; under D]). -/
def W_1_3_1_1 : Crit 6 := (.dsep ⟨[2, 0], [5]⟩ [1] [5] [2, 3, 4, 0])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G) ∧ ¬(C ∈ An(C) in G)). -/
def C_1_3_1_1 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.not (.anc ⟨[], []⟩ 3 3)) (.not (.anc ⟨[], []⟩ 4 4))))

/-- Its removals: (((¬(D ∈ An(B) in G) ∧ ¬(D ∈ An(C) in G)) ∧ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T,D])) ∨ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T])); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (({D} ⊥ {A, T} | {B} in G[under A,T]) ∧ ({D} ⊥ {C} | {A, B, T} in G[bar A,T]))); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (for some part E of A: ((({D} ⊥ {E} | {C} in G) ∧ ¬(A ∈ An(C) in G) ∧ ({D} ⊥ {A} | {C} in G[bar A])) ∧ ((¬(T ∈ An(C) in G) ∧ ¬(T ∈ An(D) in G)) ∨ ({D} ⊥ {T} | {A, C, E} in G[bar A,E])) ∧ ({D} ⊥ {B} | {A, C, E, T} in G[bar A,E,T])))). -/
def D_1_3_1_1 : Fin 3 → GraphCond 6 := ![(GraphCond.or (Crit.sets ((.and (.and (.not (.anc ⟨[], []⟩ 5 3)) (.not (.anc ⟨[], []⟩ 5 4))) (.dsep ⟨[2, 0, 5], []⟩ [1] [5] [0, 2, 3, 4])) : Crit 6))
    (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (Crit.sets ((.and (.dsep ⟨[], [2, 0]⟩ [5] [2, 0] [3]) (.dsep ⟨[2, 0], []⟩ [5] [4] [2, 3, 0])) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (GraphCond.somePart 0 (.and (.and (.dsep ⟨[], []⟩ [5] [6] [4]) (.and (.not (.anc ⟨[], []⟩ 2 4)) (.dsep ⟨[2], []⟩ [5] [2] [4]))) (.and (.or (.and (.not (.anc ⟨[], []⟩ 0 4)) (.not (.anc ⟨[], []⟩ 0 5))) (.dsep ⟨[2, 6], []⟩ [5] [0] [2, 4, 6])) (.dsep ⟨[2, 6, 0], []⟩ [5] [3] [2, 4, 6, 0])))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_1_3_1 : GraphCond 5 := GraphCond.PrunedBy
  (GraphCond.or C_1_3_1.sets
    (GraphCond.via 0 W_1_3_1_1 ![[0], [1], [2], [3, 5], [4]] (GraphCond.PrunedBy C_1_3_1_1.sets D_1_3_1_1))) D_1_3_1

/-- A step to P(y | b, c, t, do(a)) averaged over P(a, b | t) P(c): ({Y} ⊥ {D} | {A, B, C, T} in G[bar A; under D]). -/
def W_1_3_2 : Crit 6 := (.dsep ⟨[2], [5]⟩ [1] [5] [2, 3, 4, 0])

/-- Its criterion: ((¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G) ∧ ¬(C ∈ An(C) in G)) ∧ ({T} ⊥ {Y} | {} in G[under T])). -/
def C_1_3_2 : Crit 5 := (.and (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.not (.anc ⟨[], []⟩ 3 3)) (.not (.anc ⟨[], []⟩ 4 4)))) (.dsep ⟨[], [0]⟩ [0] [1] []))

/-- Its removals: (({Y} ⊥ {D} | {T, A, B, C} in G[bar A]) ∨ ((¬(D ∈ An(B) in G[bar A]) ∧ ¬(D ∈ An(C) in G[bar A]) ∧ ¬(D ∈ An(T) in G[bar A])) ∧ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,D]))); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A]) ∨ (({D} ⊥ {A} | {B, T} in G[under A]) ∧ ({D} ⊥ {C} | {A, B, T} in G[bar A]))); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A]) ∨ (for some part E of A: (({D} ⊥ {E} | {C} in G) ∧ ¬(A ∈ An(C) in G) ∧ ({D} ⊥ {A} | {C} in G[bar A]) ∧ ({D} ⊥ {B, T} | {A, C, E} in G[bar A,E])))). -/
def D_1_3_2 : Fin 3 → GraphCond 6 := ![(GraphCond.or (Crit.sets ((.dsep ⟨[2], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (Crit.sets ((.and (.and (.not (.anc ⟨[2], []⟩ 5 3)) (.and (.not (.anc ⟨[2], []⟩ 5 4)) (.not (.anc ⟨[2], []⟩ 5 0)))) (.dsep ⟨[2, 5], []⟩ [1] [5] [0, 2, 3, 4])) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (Crit.sets ((.and (.dsep ⟨[], [2]⟩ [5] [2] [3, 0]) (.dsep ⟨[2], []⟩ [5] [4] [2, 3, 0])) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (GraphCond.somePart 0 (.and (.dsep ⟨[], []⟩ [5] [6] [4]) (.and (.not (.anc ⟨[], []⟩ 2 4)) (.and (.dsep ⟨[2], []⟩ [5] [2] [4]) (.dsep ⟨[2, 6], []⟩ [5] [3, 0] [2, 4, 6]))))))]

/-- A step to P(y | c, b, do(a, t)) averaged over P(a, c | t) P(b): ({T} ⊥ {Y} | {A, B, C} in G[bar A; under T]). -/
def W_1_3_2_1 : Crit 5 := (.dsep ⟨[2], [0]⟩ [0] [1] [2, 3, 4])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G) ∧ ¬(C ∈ An(C) in G)). -/
def C_1_3_2_1 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.not (.anc ⟨[], []⟩ 3 3)) (.not (.anc ⟨[], []⟩ 4 4))))

/-- Its removals: (((¬(D ∈ An(B) in G) ∧ ¬(D ∈ An(C) in G)) ∧ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T,D])) ∨ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T])); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (({D} ⊥ {A, T} | {B} in G[under A,T]) ∧ ({D} ⊥ {C} | {A, B, T} in G[bar A,T]))); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (for some part E of A: ((({D} ⊥ {E} | {C} in G) ∧ ¬(A ∈ An(C) in G) ∧ ({D} ⊥ {A} | {C} in G[bar A])) ∧ ((¬(T ∈ An(C) in G) ∧ ¬(T ∈ An(D) in G)) ∨ ({D} ⊥ {T} | {A, C, E} in G[bar A,E])) ∧ ({D} ⊥ {B} | {A, C, E, T} in G[bar A,E,T])))). -/
def D_1_3_2_1 : Fin 3 → GraphCond 6 := ![(GraphCond.or (Crit.sets ((.and (.and (.not (.anc ⟨[], []⟩ 5 3)) (.not (.anc ⟨[], []⟩ 5 4))) (.dsep ⟨[2, 0, 5], []⟩ [1] [5] [0, 2, 3, 4])) : Crit 6))
    (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (Crit.sets ((.and (.dsep ⟨[], [2, 0]⟩ [5] [2, 0] [3]) (.dsep ⟨[2, 0], []⟩ [5] [4] [2, 3, 0])) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (GraphCond.somePart 0 (.and (.and (.dsep ⟨[], []⟩ [5] [6] [4]) (.and (.not (.anc ⟨[], []⟩ 2 4)) (.dsep ⟨[2], []⟩ [5] [2] [4]))) (.and (.or (.and (.not (.anc ⟨[], []⟩ 0 4)) (.not (.anc ⟨[], []⟩ 0 5))) (.dsep ⟨[2, 6], []⟩ [5] [0] [2, 4, 6])) (.dsep ⟨[2, 6, 0], []⟩ [5] [3] [2, 4, 6, 0])))))]

/-- A step to P(y | c, b, do(a, t)) averaged over P(a, c | t) P(b): ({Y} ⊥ {D} | {A, B, C, T} in G[bar A,T; under D]). -/
def W_1_3_2_1_1 : Crit 6 := (.dsep ⟨[2, 0], [5]⟩ [1] [5] [2, 3, 4, 0])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G) ∧ ¬(C ∈ An(C) in G)). -/
def C_1_3_2_1_1 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.not (.anc ⟨[], []⟩ 3 3)) (.not (.anc ⟨[], []⟩ 4 4))))

/-- Its removals: (((¬(D ∈ An(B) in G) ∧ ¬(D ∈ An(C) in G)) ∧ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T,D])) ∨ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T])); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (({D} ⊥ {A, T} | {B} in G[under A,T]) ∧ ({D} ⊥ {C} | {A, B, T} in G[bar A,T]))); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (for some part E of A: ((({D} ⊥ {E} | {C} in G) ∧ ¬(A ∈ An(C) in G) ∧ ({D} ⊥ {A} | {C} in G[bar A])) ∧ ((¬(T ∈ An(C) in G) ∧ ¬(T ∈ An(D) in G)) ∨ ({D} ⊥ {T} | {A, C, E} in G[bar A,E])) ∧ ({D} ⊥ {B} | {A, C, E, T} in G[bar A,E,T])))). -/
def D_1_3_2_1_1 : Fin 3 → GraphCond 6 := ![(GraphCond.or (Crit.sets ((.and (.and (.not (.anc ⟨[], []⟩ 5 3)) (.not (.anc ⟨[], []⟩ 5 4))) (.dsep ⟨[2, 0, 5], []⟩ [1] [5] [0, 2, 3, 4])) : Crit 6))
    (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (Crit.sets ((.and (.dsep ⟨[], [2, 0]⟩ [5] [2, 0] [3]) (.dsep ⟨[2, 0], []⟩ [5] [4] [2, 3, 0])) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (GraphCond.somePart 0 (.and (.and (.dsep ⟨[], []⟩ [5] [6] [4]) (.and (.not (.anc ⟨[], []⟩ 2 4)) (.dsep ⟨[2], []⟩ [5] [2] [4]))) (.and (.or (.and (.not (.anc ⟨[], []⟩ 0 4)) (.not (.anc ⟨[], []⟩ 0 5))) (.dsep ⟨[2, 6], []⟩ [5] [0] [2, 4, 6])) (.dsep ⟨[2, 6, 0], []⟩ [5] [3] [2, 4, 6, 0])))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_1_3_2_1 : GraphCond 5 := GraphCond.PrunedBy
  (GraphCond.or C_1_3_2_1.sets
    (GraphCond.via 0 W_1_3_2_1_1 ![[0], [1], [2], [3, 5], [4]] (GraphCond.PrunedBy C_1_3_2_1_1.sets D_1_3_2_1_1))) D_1_3_2_1

/-- After removals, the criterion or one of the steps holds. -/
def H_1_3_2 : GraphCond 5 := GraphCond.PrunedBy
  (GraphCond.or C_1_3_2.sets
    (GraphCond.viaWhole W_1_3_2_1 ![[0], [1], [2], [3], [4]] H_1_3_2_1)) D_1_3_2

/-- After removals, the criterion or one of the steps holds. -/
def H_1_3 : GraphCond 5 := GraphCond.PrunedBy
  (GraphCond.or C_1_3.sets
    (GraphCond.or (GraphCond.viaWhole W_1_3_1 ![[0], [1], [2], [3], [4]] H_1_3_1)
    (GraphCond.via 0 W_1_3_2 ![[0], [1], [2], [3, 5], [4]] H_1_3_2))) D_1_3

/-- After removals, the criterion or one of the steps holds. -/
def H_1 : GraphCond 5 := GraphCond.PrunedBy
  (GraphCond.or C_1.sets
    (GraphCond.or (GraphCond.via 2 W_1_1 ![[0], [1], [2], [3], [4]] H_1_1)
    (GraphCond.or (GraphCond.viaWhole W_1_2 ![[0], [1], [2], [3], [4]] (C_1_2.pruned D_1_2))
    (GraphCond.via 2 W_1_3 ![[0], [1], [2], [3], [4]] H_1_3)))) D_1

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

/-- A step to Σ_{a, b} P(a | t) P(b) P(y | a, b, t): (({T} ⊥ {B} | {A, C} in G) ∧ ({Y} ⊥ {C} | {A, B, T} in G) ∧ ({B} ⊥ {C} | {} in G)). -/
def W_3 : Crit 5 := (.and (.dsep ⟨[], []⟩ [0] [3] [2, 4]) (.and (.dsep ⟨[], []⟩ [1] [4] [2, 3, 0]) (.dsep ⟨[], []⟩ [3] [4] [])))

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {A, T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({Y} ⊥ {A} | {B, T} in G))). -/
def C_3 : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [3] [2, 0])) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [2] [3] [0]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])))))

/-- Its removals: (({B} ⊥ {C} | {T, A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_3 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.via 0 W_1 ![[0], [1], [2], [4], [3]] H_1)
    (GraphCond.or (GraphCond.viaWhole W_2 ![[0], [1], [], []] H_2)
    (GraphCond.via 1 W_3 ![[0], [1], [2], [3]] (C_3.pruned D_3))))) D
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

-- Transfer the isolated part of the action role to the observed outer role.
def moveRoles (R : Fin 6 → Finset (Fin n)) : Fin 5 → Finset (Fin n) :=
  ![R 0, R 1, R 2, R 3 ∪ R 5, R 4]

theorem move_bind {R : Fin 6 → Finset (Fin n)} (h : Binding R t y) :
    Binding (moveRoles R) t y := by
  refine ⟨h.treatment, h.outcome, ?_⟩
  intro i j hij
  rcases five i with rfl | rfl | rfl | rfl | rfl <;>
    rcases five j with rfl | rfl | rfl | rfl | rfl <;>
    simp only [moveRoles, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ] <;>
    first | exact (hij rfl).elim |
      exact h.disjoint _ _ (by decide) |
      exact dj (h.disjoint _ _ (by decide)) (h.disjoint _ _ (by decide)) |
      exact jd (h.disjoint _ _ (by decide)) (h.disjoint _ _ (by decide))

theorem regroup_move (R : Fin 6 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3, 5], [4]] R = moveRoles R := by
  funext i
  rcases five i with rfl | rfl | rfl | rfl | rfl <;>
    simp [regroup, roleUnion, moveRoles]

variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

theorem via_move {R : Fin 6 → Finset (Fin n)} (h : Binding R t y)
    (hw : W_1_1_1.HoldsSets G R) :
    viaAvg M (R 0) (R 1) (R 2 ∪ R 5) (R 3) (R 4) =
      viaAvg M (R 0) (R 1) (R 2) (R 3 ∪ R 5) (R 4) := by
  simp only [W_1_1_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty] at hw
  rw [show R 2 ∪ (R 3 ∪ (R 4 ∪ R 0)) = (R 2 ∪ R 0) ∪ (R 3 ∪ R 4) by ac_rfl] at hw
  have d := h.disjoint
  have ex := act_exchange M dc hG
    (jd (d 2 1 (by decide)) (d 0 1 (by decide)))
    (jd (d 2 5 (by decide)) (d 0 5 (by decide)))
    (jd (dj (d 2 3 (by decide)) (d 2 4 (by decide)))
        (dj (d 0 3 (by decide)) (d 0 4 (by decide))))
    (d 1 5 (by decide)) (dj (d 1 3 (by decide)) (d 1 4 (by decide)))
    (dj (d 5 3 (by decide)) (d 5 4 (by decide))) hw
  rw [viaAvg, viaAvg,
    show (R 2 ∪ R 5) ∪ R 0 = (R 2 ∪ R 0) ∪ R 5 by ac_rfl,
    ← ex,
    show (R 2 ∪ R 5) ∪ R 3 = R 2 ∪ (R 3 ∪ R 5) by ac_rfl,
    show R 5 ∪ (R 3 ∪ R 4) = (R 3 ∪ R 5) ∪ R 4 by ac_rfl]

theorem via_valid {R : Fin 5 → Finset (Fin n)} (h : Binding R t y)
    (hc : H_1_1 n G R) :
    viaAvg M (R 0) (R 1) (R 2) (R 3) (R 4) = act M (R 0) (R 1) ∅ := by
  unfold H_1_1 at hc
  induction hc with
  | base R hc =>
    rcases hc with hc | ⟨S, hs, hw, hp⟩
    · exact via_pruned M dc hG h (.base R hc)
    · rw [regroup_move] at hp
      have hr := split_bind (i := 0) h hs
      have e := via_move M dc hG hr hw
      have ev := via_pruned M dc hG (move_bind hr) hp
      change viaAvg M (R 0) (R 1) (R 2 \ S ∪ S) (R 3) (R 4) =
        viaAvg M (R 0) (R 1) (R 2 \ S) (R 3 ∪ S) (R 4) at e
      change S ⊆ R 2 at hs
      rw [sdiff_union_of_subset hs] at e
      exact e.trans ev
  | step R i v hv hd _ ih =>
    rw [via_step M dc hG h i v hv hd]
    have e := ih (rem_bind h hv)
    rcases three i with rfl | rfl | rfl <;> exact e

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
    (hp : H_1_1 n G (fun i : Fin 5 => R i.castSucc)) :
    middle M (R 0) (R 1) (R 2) (R 3) (R 4 ∪ R 5) = act M (R 0) (R 1) ∅ := by
  rw [middle_split M dc hG h hw]
  have e := via_valid M dc hG (R := fun i : Fin 5 => R i.castSucc)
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

omit dc hG in
def obsAvg (T Y A B K : Finset (Fin n)) : Fn V :=
  av M (A ∪ B) T (av M K ∅ (act M A Y (T ∪ (B ∪ K))))

theorem obsAvg_exchange {R : Fin 5 → Finset (Fin n)} (h : Binding R t y)
    (hw : W_1_3_1.HoldsSets G R) :
    obsAvg M (R 0) (R 1) (R 2) (R 3) (R 4) =
      viaAvg M (R 0) (R 1) (R 2) (R 3) (R 4) := by
  simp only [W_1_3_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty] at hw
  have d := h.disjoint
  have e := act_exchange M dc hG (d 2 1 (by decide)) (d 2 0 (by decide))
    (dj (d 2 3 (by decide)) (d 2 4 (by decide))) (d 1 0 (by decide))
    (dj (d 1 3 (by decide)) (d 1 4 (by decide)))
    (dj (d 0 3 (by decide)) (d 0 4 (by decide))) hw.symm
  rw [obsAvg, e, viaAvg]

theorem obsAvg_removeA {R : Fin 6 → Finset (Fin n)} (h : Binding R t y)
    (hd : D_1_3 0 n G R) :
    obsAvg M (R 0) (R 1) (R 2 ∪ R 5) (R 3) (R 4) =
      obsAvg M (R 0) (R 1) (R 2) (R 3) (R 4) := by
  have d := h.disjoint
  simp only [D_1_3, Matrix.cons_val_zero, GraphCond.or, Crit.sets, Crit.HoldsSets,
    Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
    biUnion_empty, union_empty, bar_empty, under_empty] at hd
  have e : act M (R 2 ∪ R 5) (R 1) (R 0 ∪ (R 3 ∪ R 4)) =
      act M (R 2) (R 1) (R 0 ∪ (R 3 ∪ R 4)) := by
    rcases hd with hs | ⟨⟨hb,hk,ht⟩,hs⟩
    · rw [show R 0 ∪ (R 2 ∪ (R 3 ∪ R 4)) = R 2 ∪ (R 0 ∪ (R 3 ∪ R 4)) by ac_rfl] at hs
      exact (irrelevant_action M dc hG (d 2 1 (by decide)) (d 2 5 (by decide))
        (dj (d 2 0 (by decide)) (dj (d 2 3 (by decide)) (d 2 4 (by decide))))
        (d 1 5 (by decide)) (dj (d 1 0 (by decide)) (dj (d 1 3 (by decide)) (d 1 4 (by decide))))
        (dj (d 5 0 (by decide)) (dj (d 5 3 (by decide)) (d 5 4 (by decide)))) hs).symm
    · rw [show R 0 ∪ (R 2 ∪ (R 3 ∪ R 4)) = R 2 ∪ (R 0 ∪ (R 3 ∪ R 4)) by ac_rfl,
        union_comm (R 2) (R 5)] at hs
      rw [union_comm (R 2) (R 5)]
      exact act_drop M dc hG (d 2 1 (by decide)) (d 2 5 (by decide))
        (dj (d 2 0 (by decide)) (dj (d 2 3 (by decide)) (d 2 4 (by decide))))
        (d 1 5 (by decide)) (dj (d 1 0 (by decide)) (dj (d 1 3 (by decide)) (d 1 4 (by decide))))
        (dj (d 5 0 (by decide)) (dj (d 5 3 (by decide)) (d 5 4 (by decide))))
        (noAncUnion ht (noAncUnion hb hk)) hs
  rw [obsAvg, e, show (R 2 ∪ R 5) ∪ R 3 = R 2 ∪ R 3 ∪ R 5 by ac_rfl,
    av_split M (dj (dj (d 5 2 (by decide)) (d 5 3 (by decide))) (d 5 0 (by decide))),
    av_const M (dj (dj (d 5 2 (by decide)) (d 5 3 (by decide))) (d 5 0 (by decide)))
      (av_free M (de (d 5 4 (by decide)))
        (act_free M (d 5 2 (by decide))
          (dj (d 5 1 (by decide)) (dj (d 5 0 (by decide))
            (dj (d 5 3 (by decide)) (d 5 4 (by decide))))))), obsAvg]

theorem obsAvg_removeB {R : Fin 6 → Finset (Fin n)} (h : Binding R t y)
    (hd : D_1_3 1 n G R) :
    obsAvg M (R 0) (R 1) (R 2) (R 3 ∪ R 5) (R 4) =
      obsAvg M (R 0) (R 1) (R 2) (R 3) (R 4) := by
  have d := h.disjoint
  simp only [D_1_3, Matrix.cons_val_one, Matrix.cons_val_zero, GraphCond.or, Crit.sets,
    Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
  have e : av M (R 5) (R 2 ∪ R 3 ∪ R 0)
      (act M (R 2) (R 1) (R 5 ∪ (R 0 ∪ (R 3 ∪ R 4)))) =
      act M (R 2) (R 1) (R 0 ∪ (R 3 ∪ R 4)) := by
    rcases hd with hs | ⟨he,hs⟩
    · rw [show R 0 ∪ (R 2 ∪ (R 3 ∪ R 4)) = R 2 ∪ (R 0 ∪ (R 3 ∪ R 4)) by ac_rfl] at hs
      rw [act_obs M dc hG (d 2 1 (by decide)) (d 2 5 (by decide))
        (dj (d 2 0 (by decide)) (dj (d 2 3 (by decide)) (d 2 4 (by decide))))
        (d 1 5 (by decide)) (dj (d 1 0 (by decide)) (dj (d 1 3 (by decide)) (d 1 4 (by decide))))
        (dj (d 5 0 (by decide)) (dj (d 5 3 (by decide)) (d 5 4 (by decide)))) hs]
      exact av_const M (dj (dj (d 5 2 (by decide)) (d 5 3 (by decide))) (d 5 0 (by decide)))
        (act_free M (d 5 2 (by decide)) (dj (d 5 1 (by decide))
          (dj (d 5 0 (by decide)) (dj (d 5 3 (by decide)) (d 5 4 (by decide))))))
    · have hw : P M (R 5) (R 2 ∪ R 3 ∪ R 0) =
          act M (R 2) (R 5) (R 0 ∪ (R 3 ∪ R 4)) := by
        have hx := exchange M dc hG he (d 5 2 (by decide))
          (dj (d 5 3 (by decide)) (d 5 0 (by decide)))
          (dj (d 2 3 (by decide)) (d 2 0 (by decide)))
        rw [show R 2 ∪ R 3 ∪ R 0 = R 2 ∪ (R 3 ∪ R 0) by ac_rfl, hx]
        rw [show R 0 ∪ (R 3 ∪ R 4) = R 4 ∪ (R 3 ∪ R 0) by ac_rfl]
        exact (act_obs M dc hG (d 2 5 (by decide)) (d 2 4 (by decide))
          (dj (d 2 3 (by decide)) (d 2 0 (by decide))) (d 5 4 (by decide))
          (dj (d 5 3 (by decide)) (d 5 0 (by decide)))
          (dj (d 4 3 (by decide)) (d 4 0 (by decide))) hs).symm
      exact av_act M (d 5 2 (by decide)) (dj (d 5 1 (by decide))
        (dj (d 5 0 (by decide)) (dj (d 5 3 (by decide)) (d 5 4 (by decide))))) hw
  rw [obsAvg, ← union_assoc (R 2) (R 3) (R 5),
    av_split M (dj (dj (d 5 2 (by decide)) (d 5 3 (by decide))) (d 5 0 (by decide))),
    av_comm M (de (d 5 4 (by decide)))
      (dj (d 4 5 (by decide)) (dj (dj (d 4 2 (by decide)) (d 4 3 (by decide))) (d 4 0 (by decide)))),
    show R 0 ∪ ((R 3 ∪ R 5) ∪ R 4) = R 5 ∪ (R 0 ∪ (R 3 ∪ R 4)) by ac_rfl, e, obsAvg]

theorem obsAvg_removeK {R : Fin 6 → Finset (Fin n)} (h : Binding R t y)
    (hd : D_1_3 2 n G R) :
    obsAvg M (R 0) (R 1) (R 2) (R 3) (R 4 ∪ R 5) =
      obsAvg M (R 0) (R 1) (R 2) (R 3) (R 4) := by
  have d := h.disjoint
  simp only [D_1_3, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    GraphCond.or, GraphCond.somePart, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion,
    List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty] at hd
  rw [obsAvg, av_split0 M (d 4 5 (by decide)),
    show R 0 ∪ (R 3 ∪ (R 4 ∪ R 5)) = R 5 ∪ (R 0 ∪ (R 3 ∪ R 4)) by ac_rfl]
  apply congrArg (av M (R 2 ∪ R 3) (R 0))
  apply congrArg (av M (R 4) ∅)
  rcases hd with hs | ⟨E,he,hw,hn,ha,hb⟩
  · rw [show R 0 ∪ (R 2 ∪ (R 3 ∪ R 4)) = R 2 ∪ (R 0 ∪ (R 3 ∪ R 4)) by ac_rfl] at hs
    rw [act_obs M dc hG (d 2 1 (by decide)) (d 2 5 (by decide))
      (dj (d 2 0 (by decide)) (dj (d 2 3 (by decide)) (d 2 4 (by decide))))
      (d 1 5 (by decide)) (dj (d 1 0 (by decide)) (dj (d 1 3 (by decide)) (d 1 4 (by decide))))
      (dj (d 5 0 (by decide)) (dj (d 5 3 (by decide)) (d 5 4 (by decide)))) hs]
    exact av_const M (d 5 4 (by decide)) (act_free M (d 5 2 (by decide))
      (dj (d 5 1 (by decide)) (dj (d 5 0 (by decide))
        (dj (d 5 3 (by decide)) (d 5 4 (by decide))))))
  · change E ⊆ R 2 at he
    have weight := part_weight M dc hG he (d 5 2 (by decide)) (d 2 4 (by decide))
      (d 5 4 (by decide)) ⟨hw,hn,ha⟩
    change DSep (bar G (R 2 \ E ∪ E)) (R 5) (R 3 ∪ R 0) (R 2 \ E ∪ (R 4 ∪ E)) at hb
    rw [union_comm (R 4) E, ← union_assoc, sdiff_union_of_subset he] at hb
    have hx := act_obs M dc hG (d 2 5 (by decide))
      (dj (d 2 3 (by decide)) (d 2 0 (by decide))) (d 2 4 (by decide))
      (dj (d 5 3 (by decide)) (d 5 0 (by decide))) (d 5 4 (by decide))
      (jd (d 3 4 (by decide)) (d 0 4 (by decide))) hb
    rw [show (R 3 ∪ R 0) ∪ R 4 = R 0 ∪ (R 3 ∪ R 4) by ac_rfl] at hx
    exact av_act M (d 5 2 (by decide)) (dj (d 5 1 (by decide))
      (dj (d 5 0 (by decide)) (dj (d 5 3 (by decide)) (d 5 4 (by decide)))))
      (weight.trans hx.symm)

theorem obsAvg_step {R : Fin 5 → Finset (Fin n)} (h : Binding R t y)
    (i : Fin 3) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : D_1_3 i n G (isolateRole R i v)) :
    obsAvg M (R 0) (R 1) (R 2) (R 3) (R 4) =
      obsAvg M (R 0) (R 1) (remove R i v 2) (remove R i v 3) (remove R i v 4) := by
  have eq := (sdiff_union_of_subset (singleton_subset_iff.mpr hv)).symm
  rcases three i with rfl | rfl | rfl
  · have e := obsAvg_removeA M dc hG (iso_bind h hv) hd
    change R 2 = R 2 \ {v} ∪ {v} at eq
    change obsAvg M (R 0) (R 1) (R 2 \ {v} ∪ {v}) (R 3) (R 4) = _ at e
    rw [← eq] at e
    exact e
  · have e := obsAvg_removeB M dc hG (iso_bind h hv) hd
    change R 3 = R 3 \ {v} ∪ {v} at eq
    change obsAvg M (R 0) (R 1) (R 2) (R 3 \ {v} ∪ {v}) (R 4) = _ at e
    rw [← eq] at e
    exact e
  · have e := obsAvg_removeK M dc hG (iso_bind h hv) hd
    change R 4 = R 4 \ {v} ∪ {v} at eq
    change obsAvg M (R 0) (R 1) (R 2) (R 3) (R 4 \ {v} ∪ {v}) = _ at e
    rw [← eq] at e
    exact e

theorem obsAvg_terminal {R : Fin 5 → Finset (Fin n)} (h : Binding R t y)
    (hc : H_1_3_2 n G R) :
    obsAvg M (R 0) (R 1) (R 2) (R 3) (R 4) = act M (R 0) (R 1) ∅ := by
  unfold H_1_3_2 at hc
  induction hc with
  | base R hc =>
    rcases hc with hc | ⟨hw,hp⟩
    · simp only [Crit.sets, C_1_3_2, Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, bar_empty, under_empty] at hc
      rw [obsAvg, self_empty hc.1.1, self_empty hc.1.2.1, self_empty hc.1.2.2,
        empty_union, union_empty, av_empty, av_empty, act_empty]
      simpa only [union_empty] using exchange M dc hG hc.2.symm
        (h.disjoint 1 0 (by decide)) (disjoint_empty_right _) (disjoint_empty_right _)
    · have re : regroup ![[0], [1], [2], [3], [4]] R = R := by
        funext i
        rcases five i with rfl | rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]
      rw [re] at hp
      rw [obsAvg_exchange M dc hG h hw]
      exact via_valid M dc hG h hp
  | step R i v hv hd _ ih =>
    rw [obsAvg_step M dc hG h i v hv hd]
    have e := ih (rem_bind h hv)
    rcases three i with rfl | rfl | rfl <;> exact e

theorem obsAvg_move {R : Fin 6 → Finset (Fin n)} (h : Binding R t y)
    (hw : W_1_3_2.HoldsSets G R) :
    obsAvg M (R 0) (R 1) (R 2 ∪ R 5) (R 3) (R 4) =
      obsAvg M (R 0) (R 1) (R 2) (R 3 ∪ R 5) (R 4) := by
  simp only [W_1_3_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty] at hw
  rw [show R 2 ∪ (R 3 ∪ (R 4 ∪ R 0)) = R 2 ∪ (R 0 ∪ (R 3 ∪ R 4)) by ac_rfl] at hw
  have d := h.disjoint
  have ex := act_exchange M dc hG (d 2 1 (by decide)) (d 2 5 (by decide))
    (dj (d 2 0 (by decide)) (dj (d 2 3 (by decide)) (d 2 4 (by decide))))
    (d 1 5 (by decide))
    (dj (d 1 0 (by decide)) (dj (d 1 3 (by decide)) (d 1 4 (by decide))))
    (dj (d 5 0 (by decide)) (dj (d 5 3 (by decide)) (d 5 4 (by decide)))) hw
  rw [obsAvg, obsAvg, ← ex,
    show (R 2 ∪ R 5) ∪ R 3 = R 2 ∪ (R 3 ∪ R 5) by ac_rfl,
    show R 5 ∪ (R 0 ∪ (R 3 ∪ R 4)) = R 0 ∪ ((R 3 ∪ R 5) ∪ R 4) by ac_rfl]

theorem obsAvg_valid {R : Fin 5 → Finset (Fin n)} (h : Binding R t y)
    (hc : H_1_3 n G R) :
    obsAvg M (R 0) (R 1) (R 2) (R 3) (R 4) = act M (R 0) (R 1) ∅ := by
  unfold H_1_3 at hc
  induction hc with
  | base R hc =>
    rcases hc with hc | ⟨hw,hp⟩ | ⟨S,hs,hw,hp⟩
    · exact obsAvg_terminal M dc hG h (.base R (Or.inl hc))
    · have re : regroup ![[0], [1], [2], [3], [4]] R = R := by
        funext i
        rcases five i with rfl | rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]
      rw [re] at hp
      rw [obsAvg_exchange M dc hG h hw]
      exact via_valid M dc hG h hp
    · rw [regroup_move] at hp
      have hr := split_bind (i := 0) h hs
      have e := obsAvg_move M dc hG hr hw
      have ev := obsAvg_terminal M dc hG (move_bind hr) hp
      change obsAvg M (R 0) (R 1) (R 2 \ S ∪ S) (R 3) (R 4) =
        obsAvg M (R 0) (R 1) (R 2 \ S) (R 3 ∪ S) (R 4) at e
      change S ⊆ R 2 at hs
      rw [sdiff_union_of_subset hs] at e
      exact e.trans ev
  | step R i v hv hd _ ih =>
    rw [obsAvg_step M dc hG h i v hv hd]
    have e := ih (rem_bind h hv)
    rcases three i with rfl | rfl | rfl <;> exact e

theorem middle_split_obs {R : Fin 6 → Finset (Fin n)} (h : Binding R t y)
    (hw : W_1_3.HoldsSets G R) :
    middle M (R 0) (R 1) (R 2) (R 3) (R 4 ∪ R 5) =
      obsAvg M (R 0) (R 1) (R 2) (R 3) (R 4) := by
  simp only [W_1_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  have d := h.disjoint
  have hf := treatment_free M dc hG (d 2 0 (by decide))
    (dj (d 2 3 (by decide)) (d 2 5 (by decide))) (d 2 4 (by decide))
    (dj (d 0 3 (by decide)) (d 0 5 (by decide))) (d 0 4 (by decide))
    (jd (d 3 4 (by decide)) (d 5 4 (by decide))) hw.1
  rw [show R 3 ∪ R 5 ∪ R 4 = R 3 ∪ (R 4 ∪ R 5) by ac_rfl] at hf
  have ey : act M (R 2) (R 1) (R 0 ∪ (R 3 ∪ (R 4 ∪ R 5))) =
      act M (R 2) (R 1) (R 0 ∪ (R 3 ∪ R 4)) := by
    rw [show R 0 ∪ (R 3 ∪ (R 4 ∪ R 5)) = R 5 ∪ (R 3 ∪ (R 4 ∪ R 0)) by ac_rfl,
      show R 0 ∪ (R 3 ∪ R 4) = R 3 ∪ (R 4 ∪ R 0) by ac_rfl]
    exact act_obs M dc hG (d 2 1 (by decide)) (d 2 5 (by decide))
      (dj (d 2 3 (by decide)) (dj (d 2 4 (by decide)) (d 2 0 (by decide))))
      (d 1 5 (by decide)) (dj (d 1 3 (by decide)) (dj (d 1 4 (by decide)) (d 1 0 (by decide))))
      (dj (d 5 3 (by decide)) (dj (d 5 4 (by decide)) (d 5 0 (by decide)))) hw.2.1
  rw [middle, act_chain, ey, obsAvg]
  exact congrArg (av M (R 2 ∪ R 3) (R 0))
    (weighted_split M dc hG (d 4 5 (by decide)) hw.2.2 (act_pos M _ _ _) hf
      (act_free M (d 5 2 (by decide)) (dj (d 5 1 (by decide))
        (dj (d 5 0 (by decide)) (dj (d 5 3 (by decide)) (d 5 4 (by decide)))))))

theorem middle_valid {R : Fin 5 → Finset (Fin n)} (h : Binding R t y)
    (hc : H_1 n G R) :
    middle M (R 0) (R 1) (R 2) (R 3) (R 4) = act M (R 0) (R 1) ∅ := by
  unfold H_1 at hc
  induction hc with
  | base R hc =>
    rcases hc with hf | hv | hv | hv
    · exact False.elim hf
    · obtain ⟨S, hs, hw, hp⟩ := hv
      rw [regroup_trim] at hp
      have hr := split_bind (i := 2) h hs
      have e := middle_final M dc hG hr hw hp
      change middle M (R 0) (R 1) (R 2) (R 3) (R 4 \ S ∪ S) = act M (R 0) (R 1) ∅ at e
      change S ⊆ R 4 at hs
      rw [sdiff_union_of_subset hs] at e
      exact e
    · exact middle_observational M dc hG h hv.1
    · obtain ⟨S, hs, hw, hp⟩ := hv
      rw [regroup_trim] at hp
      have hr := split_bind (i := 2) h hs
      have e₁ := middle_split_obs M dc hG (R := isolateSet R 2 S) hr hw
      have e₂ := obsAvg_valid M dc hG
        (R := fun i : Fin 5 => isolateSet R 2 S i.castSucc)
        (trim_bind (k := 3) hr) hp
      have e := e₁.trans e₂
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

-- The third branch is the set version of Shape12.
omit dc hG in
def average12 (T Y A B : Finset (Fin n)) : Fn V :=
  av M A T (av M B ∅ (P M Y (A ∪ (B ∪ T))))

theorem average12_removeA
    {T Y A B X : Finset (Fin n)}
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hyt : Disjoint Y T)
    (hab : Disjoint A B) (hta : Disjoint T A) (htb : Disjoint T B)
    (hxa : Disjoint X A) (hxb : Disjoint X B)
    (hxt : Disjoint X T) (hxy : Disjoint X Y)
    (hc : DSep G B X (T ∪ A) ∨ DSep G Y X (T ∪ (A ∪ B))) :
    average12 M T Y (A ∪ X) B = average12 M T Y A B := by
  rw [average12, av_split M (dj hxa hxt),
    av_comm M (de hxb) (dj hxb.symm (dj hab.symm htb.symm))]
  have ci : DSep G Y X (B ∪ (A ∪ T)) ∨ DSep G X B (A ∪ T) := by
    rcases hc with hs | hs
    · exact Or.inr (by simpa only [union_comm T A] using hs.symm)
    · exact Or.inl (by simpa only [union_assoc, union_left_comm, union_comm] using hs)
  rw [show (A ∪ X) ∪ (B ∪ T) = X ∪ (B ∪ (A ∪ T)) by ac_rfl,
    collapse M dc hG (dj hxy (dj hxb (dj hxa hxt)))
      (dj hyb (dj hya hyt)) (dj hab.symm htb.symm) ci]
  rw [average12, show B ∪ (A ∪ T) = A ∪ (B ∪ T) by ac_rfl]

theorem average12_removeB
    {T Y A B X : Finset (Fin n)}
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hyt : Disjoint Y T)
    (hab : Disjoint A B) (hta : Disjoint T A) (htb : Disjoint T B)
    (hxa : Disjoint X A) (hxb : Disjoint X B)
    (hxt : Disjoint X T) (hxy : Disjoint X Y)
    (hc : DSep G (T ∪ A) X B ∨ DSep G Y X (T ∪ (A ∪ B))) :
    average12 M T Y A (B ∪ X) = average12 M T Y A B := by
  rw [average12, av_split0 M hxb.symm]
  have ci : DSep G Y X ((A ∪ T) ∪ B) ∨ DSep G X (A ∪ T) B := by
    rcases hc with hs | hs
    · exact Or.inr (by simpa only [union_comm T A] using hs.symm)
    · exact Or.inl (by simpa only [union_assoc, union_left_comm, union_comm] using hs)
  rw [show A ∪ ((B ∪ X) ∪ T) = X ∪ ((A ∪ T) ∪ B) by ac_rfl,
    collapse M dc hG (dj hxy (dj (dj hxa hxt) hxb))
      (dj (dj hya hyt) hyb) (jd hab htb) ci]
  rw [average12, show (A ∪ T) ∪ B = A ∪ (B ∪ T) by ac_rfl]

theorem adjust12 {T Y B : Finset (Fin n)} (ht : T = {t})
    (hyt : Disjoint Y T) (hyb : Disjoint Y B) (htb : Disjoint T B)
    (hn : ¬ ∃ i ∈ T, i ∈ ancestors G B)
    (hs : DSep (under G T) Y T B) :
    av M B ∅ (P M Y (B ∪ T)) = act M T Y ∅ := by
  have hw : P M B ∅ = act M T B ∅ := by
    have e := preserve_after M dc hG ht (disjoint_empty_left _)
      (disjoint_empty_left _) (disjoint_empty_left _) htb
      (disjoint_empty_right _) (disjoint_empty_right _)
      (by simpa only [union_empty] using hn)
    simpa only [act_empty, empty_union] using e
  rw [union_comm B T, exchange M dc hG hs hyt hyb htb]
  simpa only [union_empty] using av_act M htb.symm (by simpa using hyb.symm) hw

theorem average12_base {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (hc : C_3.HoldsSets G R) :
    average12 M (R 0) (R 1) (R 2) (R 3) = act M (R 0) (R 1) ∅ := by
  simp only [C_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hc
  have d := h.disjoint
  rcases hc with ⟨hs,hy⟩ | ⟨hn,hs,hi⟩ | ⟨hn,hs,hy⟩
  · have ey : P M (R 1) (R 2 ∪ (R 3 ∪ R 0)) = P M (R 1) (R 2 ∪ R 0) := by
      rw [show R 2 ∪ (R 3 ∪ R 0) = R 3 ∪ (R 2 ∪ R 0) by ac_rfl]
      exact obs M dc hG hy (d 1 3 (by decide))
        (dj (d 1 2 (by decide)) (d 1 0 (by decide)))
        (dj (d 3 2 (by decide)) (d 3 0 (by decide)))
    rw [average12, ey, av_const M (disjoint_empty_right _)
      (Pfree M (dj (d 3 1 (by decide)) (dj (d 3 2 (by decide)) (d 3 0 (by decide))))),
      av_total M (dj (d 2 1 (by decide)) (d 2 0 (by decide)))]
    simpa only [union_empty] using exchange M dc hG hs.symm
      (d 1 0 (by decide)) (disjoint_empty_right _) (disjoint_empty_right _)
  · rw [average12, av_comm M (de (d 2 3 (by decide)))
      (dj (d 3 2 (by decide)) (d 3 0 (by decide))),
      collapse M dc hG
        (dj (d 2 1 (by decide)) (dj (d 2 3 (by decide)) (d 2 0 (by decide))))
        (dj (d 1 3 (by decide)) (d 1 0 (by decide)))
        (d 3 0 (by decide)) (Or.inr hi)]
    exact adjust12 M dc hG h.treatment (d 1 0 (by decide))
      (d 1 3 (by decide)) (d 0 3 (by decide)) hn hs.symm
  · rw [average12, av_comm M (de (d 2 3 (by decide)))
      (dj (d 3 2 (by decide)) (d 3 0 (by decide))),
      collapse M dc hG
        (dj (d 2 1 (by decide)) (dj (d 2 3 (by decide)) (d 2 0 (by decide))))
        (dj (d 1 3 (by decide)) (d 1 0 (by decide)))
        (d 3 0 (by decide)) (Or.inl hy)]
    exact adjust12 M dc hG h.treatment (d 1 0 (by decide))
      (d 1 3 (by decide)) (d 0 3 (by decide)) hn hs.symm

theorem average12_step {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D_3 i).HoldsSets G (isolateRole R i v)) :
    average12 M (R 0) (R 1) (R 2) (R 3) =
      average12 M (R 0) (R 1) (remove R i v 2) (remove R i v 3) := by
  have d := (iso_bind h hv).disjoint
  have eq := (sdiff_union_of_subset (singleton_subset_iff.mpr hv)).symm
  rcases two i with rfl | rfl
  · change R 2 = R 2 \ {v} ∪ {v} at eq
    rw [eq]
    simp only [D_3, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    exact average12_removeA M dc hG (d 1 2 (by decide)) (d 1 3 (by decide))
      (d 1 0 (by decide)) (d 2 3 (by decide)) (d 0 2 (by decide)) (d 0 3 (by decide))
      (d 4 2 (by decide)) (d 4 3 (by decide)) (d 4 0 (by decide)) (d 4 1 (by decide)) hd
  · change R 3 = R 3 \ {v} ∪ {v} at eq
    rw [eq]
    simp only [D_3, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
    exact average12_removeB M dc hG (d 1 2 (by decide)) (d 1 3 (by decide))
      (d 1 0 (by decide)) (d 2 3 (by decide)) (d 0 2 (by decide)) (d 0 3 (by decide))
      (d 4 2 (by decide)) (d 4 3 (by decide)) (d 4 0 (by decide)) (d 4 1 (by decide)) hd

theorem average12_valid {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (hc : C_3.pruned D_3 n G R) :
    average12 M (R 0) (R 1) (R 2) (R 3) = act M (R 0) (R 1) ∅ := by
  induction hc with
  | base R hc => exact average12_base M dc hG h hc
  | step R i v hv hd _ ih =>
    rw [average12_step M dc hG h i v hv hd]
    have e := ih (rem_bind h hv)
    rcases two i with rfl | rfl <;> exact e

theorem shape_third_split {R : Fin 5 → Finset (Fin n)} (h : Binding R t y)
    (hw : W_3.HoldsSets G R) :
    shape M (R 0) (R 1) (R 2) (R 3 ∪ R 4) =
      average12 M (R 0) (R 1) (R 2) (R 3) := by
  simp only [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hw
  have d := h.disjoint
  have et : P M (R 0) (R 2 ∪ (R 3 ∪ R 4)) = P M (R 0) (R 2 ∪ R 4) := by
    rw [show R 2 ∪ (R 3 ∪ R 4) = R 3 ∪ (R 2 ∪ R 4) by ac_rfl]
    exact obs M dc hG hw.1 (d 0 3 (by decide))
      (dj (d 0 2 (by decide)) (d 0 4 (by decide)))
      (dj (d 3 2 (by decide)) (d 3 4 (by decide)))
  have ey : P M (R 1) (R 0 ∪ (R 2 ∪ (R 3 ∪ R 4))) =
      P M (R 1) (R 2 ∪ (R 3 ∪ R 0)) := by
    rw [show R 0 ∪ (R 2 ∪ (R 3 ∪ R 4)) = R 4 ∪ (R 2 ∪ (R 3 ∪ R 0)) by ac_rfl]
    exact obs M dc hG hw.2.1 (d 1 4 (by decide))
      (dj (d 1 2 (by decide)) (dj (d 1 3 (by decide)) (d 1 0 (by decide))))
      (dj (d 4 2 (by decide)) (dj (d 4 3 (by decide)) (d 4 0 (by decide))))
  rw [shape, ratio, q, q, Pchain, et, ey]
  change av M (R 2) (R 0)
    (weighted M (R 3 ∪ R 4) (P M (R 0) (R 2 ∪ R 4))
      (P M (R 1) (R 2 ∪ (R 3 ∪ R 0)))) = _
  rw [weighted_split M dc hG (d 3 4 (by decide)) hw.2.2
    (Ppos M _ _)
    (Pfree M (dj (d 3 0 (by decide)) (dj (d 3 2 (by decide)) (d 3 4 (by decide)))))
    (Pfree M (dj (d 4 1 (by decide))
      (dj (d 4 2 (by decide)) (dj (d 4 3 (by decide)) (d 4 0 (by decide))))))]
  rfl

theorem shape_third {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (hv : GraphCond.via 1 W_3 ![[0], [1], [2], [3]] (C_3.pruned D_3) n G R) :
    shape M (R 0) (R 1) (R 2) (R 3) = act M (R 0) (R 1) ∅ := by
  obtain ⟨S, hs, hw, hp⟩ := hv
  have hr := split_bind (i := 1) h hs
  have re : regroup ![[0], [1], [2], [3]] (isolateSet R 1 S) =
      fun i : Fin 4 => (isolateSet R 1 S) i.castSucc := by
    funext i
    rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with
      rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]
  rw [re] at hp
  have ev := average12_valid M dc hG
    (R := fun i : Fin 4 => isolateSet R 1 S i.castSucc) (trim_bind (k := 2) hr) hp
  change average12 M (R 0) (R 1) (R 2) (R 3 \ S) = act M (R 0) (R 1) ∅ at ev
  have es := shape_third_split M dc hG (R := isolateSet R 1 S) hr hw
  change shape M (R 0) (R 1) (R 2) (R 3 \ S ∪ S) =
    average12 M (R 0) (R 1) (R 2) (R 3 \ S) at es
  change S ⊆ R 3 at hs
  rw [sdiff_union_of_subset hs] at es
  exact es.trans ev


theorem pruned_valid {R : Fin 4 → Finset (Fin n)} (h : Binding R t y) (hc : H n G R) :
    shape M (R 0) (R 1) (R 2) (R 3) = act M (R 0) (R 1) ∅ := by
  unfold H at hc
  induction hc with
  | base R hc =>
    rcases hc with hf | ⟨S, hs, hw, hp⟩ | hv
    · exact False.elim hf
    case inr.inr =>
      rcases hv with hv | hv
      · exact shape_second M dc hG h hv
      · exact shape_third M dc hG h hv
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

end IdTheory.Discovered.Shape28

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape28.F IdTheory.Discovered.Shape28.H :=
  IdTheory.Discovered.Shape28.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape28.F IdTheory.Discovered.Shape28.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape28.sufficient

#print axioms IdTheory.Discovered.Shape28.sufficient
