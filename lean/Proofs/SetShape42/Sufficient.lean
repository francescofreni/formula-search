import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia

namespace IdTheory.Discovered.Shape42

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (sum_{t} P(t | a) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ((({T} ⊥ {B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({Y} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])))) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ((({T} ⊥ {B} | {A} in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B} in G))) ∨ (({Y} ⊥ {B} | {A, T} in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {} in G)))))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.or (.and (.dsep ⟨[0], []⟩ [0] [3] []) (.dsep ⟨[], [0]⟩ [0] [1] [3])) (.and (.dsep ⟨[], []⟩ [1] [3] [0]) (.dsep ⟨[], [0]⟩ [0] [1] [])))) (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.or (.and (.dsep ⟨[], []⟩ [0] [3] [2]) (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3]))) (.and (.dsep ⟨[], []⟩ [1] [3] [2, 0]) (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] []))))))

/-- When a variable `C` may be removed, from A: ((({B} ⊥ {C} | {T, A} in G) ∧ ({T, B} ⊥ {C} | {A} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T, Y, B} ⊥ {C} | {A} in G)) ∨ (({T, B} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))); from B: ((({A} ⊥ {C} | {T, B} in G) ∧ ({T, A} ⊥ {C} | {B} in G)) ∨ (({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G) ∧ ({T, Y, A} ⊥ {C} | {B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [0, 3] [4] [2])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0, 1, 3] [4] [2])) (.and (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])))))), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.and (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [0, 1, 2] [4] [3])))))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a, b): (({Y} ⊥ {T} | {A, B} in G) ∨ ({T} ⊥ {B} | {A} in G)). -/
def W_1 : Crit 4 := (.or (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.dsep ⟨[], []⟩ [0] [3] [2]))

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ ((T ∈ An(Y) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G) ∧ ({B} ⊥ {A, Y} | {T} in G))). -/
def C_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], []⟩ [3] [2, 1] [0]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G))). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: ({T} ⊥ {A} | {} in G). -/
def W_2 : Crit 4 := (.dsep ⟨[], []⟩ [0] [2] [])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C_2 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: ({T} ⊥ {C} | {B} in G). -/
def W_2_1 : Crit 5 := (.dsep ⟨[], []⟩ [0] [4] [3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C_2_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2.sets
    (GraphCond.via 0 W_2_1 ![[0], [1], [2], [3, 4]] (C_2_1.pruned D_2_1))) D_2

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a): ({Y} ⊥ {B} | {A, T} in G). -/
def W_3 : Crit 4 := (.dsep ⟨[], []⟩ [1] [3] [2, 0])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[under T])) ∨ ((T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ (T ∈ An(B) in G) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]))). -/
def C_3 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [0] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [2] [0] [3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], [0]⟩ [2] [0] []))))))))

/-- Its removals: (({Y} ⊥ {C} | {A} in G) ∨ ({C} ⊥ {T, B} | {A} in G)); (({T} ⊥ {C} | {B} in G) ∨ ({A} ⊥ {C} | {B, T} in G)). -/
def D_3 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2]) (.dsep ⟨[], []⟩ [4] [0, 3] [2])), (.or (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [3, 0]))]

/-- A step to P(y | a, d, do(b)) averaged with the weights of the formula: (({Y} ⊥ {C} | {A, B, D, T} in G) ∧ ({Y} ⊥ {B} | {A, D, T} in G[under B]) ∧ ({B} ⊥ {A, T} | {} in G[bar B]) ∧ ({T} ⊥ {B, D} | {A} in G[bar B])). -/
def W_4 : Crit 6 := (.and (.dsep ⟨[], []⟩ [1] [4] [2, 3, 5, 0]) (.and (.dsep ⟨[], [3]⟩ [1] [3] [2, 5, 0]) (.and (.dsep ⟨[3], []⟩ [3] [2, 0] []) (.dsep ⟨[3], []⟩ [0] [3, 5] [2]))))

/-- Its criterion: false. -/
def C_4 : Crit 6 := .ff

/-- Its removals: (({Y} ⊥ {E} | {A, B, C} in G[bar B]) ∨ (({E} ⊥ {D, T} | {A, B, C} in G) ∧ ({E} ⊥ {B} | {A, C} in G[under B]))); (({Y} ⊥ {E} | {A, B, C} in G[bar B]) ∨ ((¬(E ∈ An(A) in G) ∧ ¬(E ∈ An(C) in G)) ∧ ({Y} ⊥ {E} | {A, B, C} in G[bar B,E]))); (({Y} ⊥ {E} | {A, B, C} in G[bar B]) ∨ (¬(A ∈ An(A) in G) ∧ ({E} ⊥ {B} | {C} in G[under B]))); false. -/
def D_4 : Fin 4 → Crit 7 := ![(.or (.dsep ⟨[3], []⟩ [1] [6] [2, 3, 4]) (.and (.dsep ⟨[], []⟩ [6] [5, 0] [2, 3, 4]) (.dsep ⟨[], [3]⟩ [6] [3] [2, 4]))), (.or (.dsep ⟨[3], []⟩ [1] [6] [2, 3, 4]) (.and (.and (.not (.anc ⟨[], []⟩ 6 2)) (.not (.anc ⟨[], []⟩ 6 4))) (.dsep ⟨[3, 6], []⟩ [1] [6] [2, 3, 4]))), (.or (.dsep ⟨[3], []⟩ [1] [6] [2, 3, 4]) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.dsep ⟨[], [3]⟩ [6] [3] [4]))), .ff]

/-- A step to the effect: P(y | a, b, do(t)) averaged: ((¬(A ∈ An(A) in G) ∨ ({A} ⊥ {T} | {B, C, D} in G)) ∧ ((((¬(T ∈ An(A) in G[bar B]) ∧ ¬(T ∈ An(C) in G[bar B])) ∧ ({Y} ⊥ {T} | {A, C, B} in G[bar B,T])) ∨ ({Y} ⊥ {T} | {A, C, B} in G[bar B])) ∧ ({Y} ⊥ {B} | {A, C, T} in G[bar T; under B]))). -/
def W_4_1 : Crit 6 := (.and (.or (.not (.anc ⟨[], []⟩ 2 2)) (.dsep ⟨[], []⟩ [2] [0] [3, 4, 5])) (.and (.or (.and (.and (.not (.anc ⟨[3], []⟩ 0 2)) (.not (.anc ⟨[3], []⟩ 0 4))) (.dsep ⟨[3, 0], []⟩ [1] [0] [2, 4, 3])) (.dsep ⟨[3], []⟩ [1] [0] [2, 4, 3])) (.dsep ⟨[0], [3]⟩ [1] [3] [2, 4, 0])))

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_4_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: (({Y} ⊥ {C} | {A, B, T} in G[bar T]) ∨ (((¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G)) ∧ ({C} ⊥ {T} | {A, B} in G[bar T])) ∨ ({C} ⊥ {T} | {A, B} in G))); (({Y} ⊥ {C} | {A, B, T} in G[bar T]) ∨ (((¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G)) ∧ ({C} ⊥ {T} | {A, B} in G[bar T])) ∨ ({C} ⊥ {T} | {A, B} in G))). -/
def D_4_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[0], []⟩ [1] [4] [2, 3, 0]) (.or (.and (.and (.not (.anc ⟨[], []⟩ 0 2)) (.not (.anc ⟨[], []⟩ 0 3))) (.dsep ⟨[0], []⟩ [4] [0] [2, 3])) (.dsep ⟨[], []⟩ [4] [0] [2, 3]))), (.or (.dsep ⟨[0], []⟩ [1] [4] [2, 3, 0]) (.or (.and (.and (.not (.anc ⟨[], []⟩ 0 2)) (.not (.anc ⟨[], []⟩ 0 3))) (.dsep ⟨[0], []⟩ [4] [0] [2, 3])) (.dsep ⟨[], []⟩ [4] [0] [2, 3])))]

/-- After removals, the criterion or one of the steps holds. -/
def H_4 : GraphCond 6 := GraphCond.Pruned
  (GraphCond.or C_4.sets
    (GraphCond.viaWhole W_4_1 ![[0], [1], [3], [2, 4]] (C_4_1.pruned D_4_1))) D_4

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.or (GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] H_2)
    (GraphCond.or (GraphCond.viaWhole W_3 ![[0], [1], [2], [3]] (C_3.pruned D_3))
    (GraphCond.viaTwo 1 1 W_4 ![[0], [1], [2], [3], [5], [3, 4, 5]] H_4))))) D
set_option maxHeartbeats 2000000

namespace Aux07

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) P(y | a, b)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.prob 1 {2, 3}))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ ((T ∈ An(Y) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G) ∧ ({B} ⊥ {A, Y} | {T} in G))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], []⟩ [3] [2, 1] [0]))))))))

/-- When a variable `C` may be removed, from A: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)); from B: ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])))))]
section GraphLemmas

variable {ι : Type*}

theorem iterate_subset {f g : Finset ι → Finset ι}
    (h : ∀ U V, U ⊆ V → f U ⊆ g V) {U V : Finset ι} (hUV : U ⊆ V) (k : ℕ) :
    (f^[k]) U ⊆ (g^[k]) V := by
  induction k with
  | zero => exact hUV
  | succ k ih =>
    simpa only [Function.iterate_succ_apply'] using h _ _ ih

theorem iterate_subset_fixed {f : Finset ι → Finset ι} (hf : Monotone f)
    {U V : Finset ι} (hUV : U ⊆ V) (hV : f V ⊆ V) (k : ℕ) :
    (f^[k]) U ⊆ V := by
  induction k with
  | zero => exact hUV
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (hf ih).trans hV

variable [Fintype ι] [DecidableEq ι]

theorem addParents_subset {G H : Graph ι} (hGH : G.Sub H)
    {U V : Finset ι} (hUV : U ⊆ V) : addParents G U ⊆ addParents H V := by
  intro i hi
  simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hi ⊢
  rcases hi with hi | ⟨j, hj, hij⟩
  · exact Or.inl (hUV hi)
  · exact Or.inr ⟨j, hUV hj, hGH j hij⟩

theorem subset_ancestors (G : Graph ι) (U : Finset ι) : U ⊆ ancestors G U := by
  simpa [ancestors] using iterate_subset (f := id) (g := addParents G)
    (fun _ _ h => h.trans subset_union_left) Subset.rfl (Fintype.card ι)

theorem ancestors_parents (G : Graph ι) (U : Finset ι) :
    addParents G (ancestors G U) = ancestors G U := by
  let f := addParents G
  have hgrow (S : Finset ι) : S ⊆ f S := subset_union_left
  have lower (k : ℕ) : f ((f^[k]) U) ≠ (f^[k]) U → k ≤ ((f^[k]) U).card := by
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro h
      have hne : f ((f^[k]) U) ≠ (f^[k]) U := fun e => h (congrArg f e)
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hgrow ((f^[k]) U), Ne.symm hne⟩)
      have := ih hne
      omega
  change f ((f^[Fintype.card ι]) U) = (f^[Fintype.card ι]) U
  by_contra h
  have hlow := lower (Fintype.card ι) h
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨hgrow ((f^[Fintype.card ι]) U), Ne.symm h⟩)
  have hub := card_le_card (subset_univ (f ((f^[Fintype.card ι]) U)))
  rw [card_univ] at hub
  omega

theorem dsepDir_restrict {G H : Graph ι} (hGH : G.Sub H)
    {X Y Z X' Y' Z' : Finset ι} (hx : X' ⊆ X) (hy : Y' ⊆ Y) (hz : Z ⊆ Z')
    (ha : X' ∪ Y' ∪ Z' ⊆ X ∪ Y ∪ Z) (h : DSepDir H X Y Z) :
    DSepDir G X' Y' Z' := by
  have hanc : ancestors G (X' ∪ Y' ∪ Z') ⊆ ancestors H (X ∪ Y ∪ Z) :=
    iterate_subset (fun _ _ => addParents_subset hGH) ha _
  have hdiff (U V : Finset ι) (hUV : U ⊆ V) : U \ Z' ⊆ V \ Z :=
    fun _ hi => mem_sdiff.mpr ⟨hUV (mem_sdiff.mp hi).1, fun h => (mem_sdiff.mp hi).2 (hz h)⟩
  have hstep (U V : Finset ι) (hUV : U ⊆ V) :
      addNeighbours G (ancestors G (X' ∪ Y' ∪ Z')) Z' U ⊆
        addNeighbours H (ancestors H (X ∪ Y ∪ Z)) Z V := by
    intro j hj
    simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj ⊢
    rcases hj with hj | ⟨hjz, i, hi, hia, hja, he⟩
    · exact Or.inl (hUV hj)
    · refine Or.inr ⟨fun hj => hjz (hz hj), i, hUV hi, hanc hia, hanc hja, ?_⟩
      rcases he with he | he | ⟨c, hc, hi, hj⟩
      · exact Or.inl (hGH i he)
      · exact Or.inr (Or.inl (hGH j he))
      · exact Or.inr (Or.inr ⟨c, hanc hc, hGH c hi, hGH c hj⟩)
  exact h.mono (iterate_subset hstep (hdiff _ _ hx) _) (hdiff _ _ hy)

theorem dsep_restrict {G H : Graph ι} (hGH : G.Sub H)
    {X Y Z X' Y' Z' : Finset ι} (hx : X' ⊆ X) (hy : Y' ⊆ Y) (hz : Z ⊆ Z')
    (ha : X' ∪ Y' ∪ Z' ⊆ X ∪ Y ∪ Z) (h : DSep H X Y Z) :
    DSep G X' Y' Z' :=
  ⟨dsepDir_restrict hGH hx hy hz ha h.1,
    dsepDir_restrict hGH hy hx hz (by simpa only [union_comm Y' X', union_comm Y X] using ha) h.2⟩

omit [Fintype ι] in
theorem bar_sub (G : Graph ι) (S : Finset ι) : (bar G S).Sub G := by
  intro i
  unfold bar
  split
  · exact empty_subset _
  · exact Subset.rfl

theorem dsep_bar_of_dsep {G : Graph ι} {X Y Z : Finset ι}
    (h : DSep G X Y Z) (S : Finset ι) : DSep (bar G S) X Y Z :=
  dsep_restrict (bar_sub G S) Subset.rfl Subset.rfl Subset.rfl Subset.rfl h

theorem dsep_bar_of_not_ancestor {G : Graph ι} {t : ι} {V : Finset ι}
    (h : t ∉ ancestors G V) : DSep (bar G {t}) V {t} ∅ := by
  let H := bar G {t}
  let B := ancestors G V
  have ht : H t = ∅ := by simp [H, bar]
  have hv : V ⊆ B := subset_ancestors G V
  have hvt : t ∉ V := fun htV => h (hv htV)
  have hparent {j : ι} (hj : j ∈ B) : t ∉ H j := by
    intro he
    apply h
    rw [← ancestors_parents G V]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, j, hj, bar_sub G {t} j he⟩)
  have hclosed : addParents H (insert t B) ⊆ insert t B := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact hi
    · obtain ⟨_, j, hj, hij⟩ := mem_filter.mp hi
      rcases mem_insert.mp hj with rfl | hj
      · simp [ht] at hij
      · apply mem_insert_of_mem
        change i ∈ ancestors G V
        rw [← ancestors_parents G V]
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, j, hj, bar_sub G {t} j hij⟩)
  have isolated (X Y : Finset ι) (hXY : X ∪ Y ⊆ insert t B) (i : ι) :
      ¬ moralAdj H (ancestors H (X ∪ Y ∪ ∅)) t i := by
    have ha : ancestors H (X ∪ Y ∪ ∅) ⊆ insert t B :=
      iterate_subset_fixed (fun _ _ hUV => addParents_subset (fun _ => Subset.rfl) hUV)
        (by simpa only [union_empty] using hXY) hclosed _
    have noEdge {j : ι} (hj : j ∈ ancestors H (X ∪ Y ∪ ∅)) : t ∉ H j := by
      rcases mem_insert.mp (ha hj) with rfl | hj
      · simp [ht]
      · exact hparent hj
    rintro ⟨_, hi, he | he | ⟨j, hj, htj, _⟩⟩
    · simp [ht] at he
    · exact noEdge hi he
    · exact noEdge hj htj
  have hleft : V ∪ {t} ⊆ insert t B := by
    apply union_subset
    · exact fun _ hi => mem_insert_of_mem (hv hi)
    · exact singleton_subset_iff.mpr (mem_insert_self _ _)
  have hright : {t} ∪ V ⊆ insert t B := by simpa only [union_comm] using hleft
  constructor
  · change DSepDir H V {t} ∅
    unfold DSepDir
    simp only [sdiff_empty, disjoint_singleton_right]
    let Q := ancestors H (V ∪ {t} ∪ ∅)
    have fixed : addNeighbours H Q ∅ (univ.erase t) = univ.erase t := by
      ext i
      simp only [addNeighbours, mem_union, mem_filter, mem_univ, notMem_empty, not_false_eq_true, true_and]
      refine or_iff_left_of_imp ?_
      rintro ⟨j, _, hj, hi, he⟩
      apply mem_erase.mpr
      refine ⟨?_, mem_univ _⟩
      intro e
      subst i
      apply isolated V {t} hleft j
      refine ⟨hi, hj, ?_⟩
      rcases he with he | he | ⟨c, hc, hjc, htc⟩
      · exact Or.inr (Or.inl he)
      · exact Or.inl he
      · exact Or.inr (Or.inr ⟨c, hc, htc, hjc⟩)
    have hsub : V ⊆ univ.erase t := by
      intro i hi
      exact mem_erase.mpr ⟨by rintro rfl; exact hvt hi, mem_univ _⟩
    have mono : Monotone (addNeighbours H Q ∅) := by
      intro U V hUV _ hi
      rcases mem_union.mp hi with hi | hi
      · exact mem_union_left _ (hUV hi)
      · obtain ⟨_, hj, j, hjU, hadj⟩ := mem_filter.mp hi
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hj, j, hUV hjU, hadj⟩)
    have reach := iterate_subset_fixed mono hsub (le_of_eq fixed) (Fintype.card ι)
    exact fun h => notMem_erase _ _ (reach h)
  · change DSepDir H {t} V ∅
    unfold DSepDir
    simp only [sdiff_empty]
    have fixed : addNeighbours H (ancestors H ({t} ∪ V ∪ ∅)) ∅ {t} = {t} := by
      ext i
      simp only [addNeighbours, mem_union, mem_filter, mem_univ, notMem_empty, not_false_eq_true, true_and,
        mem_singleton, exists_eq_left]
      exact or_iff_left_of_imp fun hi => False.elim (isolated {t} V hright i hi)
    rw [Function.iterate_fixed fixed]
    exact disjoint_singleton_left.mpr hvt

end GraphLemmas

section Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Sum over S first, keeping the assignment outside S fixed. -/
theorem split_sum {S U : Finset ι} (h : Disjoint S U)
    (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off (S ∪ U) x, f z =
      ∑ w ∈ off U x, ∑ z ∈ off S w, f z := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    rw [disjoint_insert_left] at h
    rw [insert_union, sum_off_insert (by simp [hi, h.1] : i ∉ S ∪ U), ih h.2]
    exact sum_congr rfl fun w _ => (sum_off_insert hi w f).symm

theorem sum_margin (P : (∀ j, V j) → ℝ) {S U : Finset ι}
    (h : Disjoint S U) (x : ∀ j, V j) :
    ∑ z ∈ off S x, marg P (S ∪ U) z = marg P U x := by
  induction S using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    rw [disjoint_insert_left] at h
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert P (show i ∉ S ∪ U by simp [hi, h.1])]
    exact ih h.2

theorem agree {S U : Finset ι} {x z : ∀ j, V j}
    (hz : z ∈ off S x) (h : Disjoint S U) : ∀ i ∈ U, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i fun hs => disjoint_left.mp h hs hi

theorem normal (P : (∀ j, V j) → ℝ) {S U : Finset ι}
    (h : Disjoint S U) (x : ∀ j, V j) (hp : 0 < marg P U x) :
    ∑ z ∈ off S x, cond P S U z = 1 := by
  calc
    _ = ∑ z ∈ off S x, marg P (S ∪ U) z / marg P U x := by
      refine sum_congr rfl fun z hz => ?_
      rw [cond, marg_congr P U (agree hz h)]
    _ = 1 := by rw [← sum_div, sum_margin P h, div_self hp.ne']

theorem chain (P : (∀ j, V j) → ℝ) (S U K : Finset ι)
    (z : ∀ j, V j) (hp : 0 < marg P (S ∪ K) z) :
    cond P S K z * cond P U (S ∪ K) z = cond P (U ∪ S) K z := by
  unfold cond
  rw [union_assoc, div_mul_div_comm, mul_comm (marg P K z), mul_div_mul_left _ _ hp.ne']

theorem total (P : (∀ j, V j) → ℝ) {S U K : Finset ι}
    (hsu : Disjoint S U) (hsk : Disjoint S K) (x : ∀ j, V j)
    (hp : ∀ z ∈ off S x, 0 < marg P (S ∪ K) z) :
    ∑ z ∈ off S x, cond P S K z * cond P U (S ∪ K) z = cond P U K x := by
  calc
    _ = ∑ z ∈ off S x, marg P (S ∪ (U ∪ K)) z / marg P K x := by
      refine sum_congr rfl fun z hz => ?_
      rw [chain P S U K z (hp z hz), cond, union_comm U S, union_assoc,
        marg_congr P K (agree hz hsk)]
    _ = _ := by rw [← sum_div, sum_margin P (disjoint_union_right.mpr ⟨hsu,hsk⟩), cond]

variable {G : Graph ι} (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)

theorem positive (K : Finset ι) (z : ∀ j, V j) :
    0 < marg M.joint K z := by
  rw [← M.doJoint_empty z]
  exact M.marg_doJoint_pos ∅ K z

theorem obsChain (S U K : Finset ι) (z : ∀ j, V j) :
    cond M.joint S K z * cond M.joint U (S ∪ K) z = cond M.joint (U ∪ S) K z :=
  chain _ _ _ _ _ (positive M _ _)

include dc hG

theorem observe {U S K : Finset ι} (hus : Disjoint U S)
    (huk : Disjoint U K) (hsk : Disjoint S K) (h : DSep G U S K)
    (z : ∀ i, V i) :
    cond M.joint U (S ∪ K) z = cond M.joint U K z := by
  have e := dc.rule1 G hG M ∅ U S K z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hus huk hsk (by simpa using h)
  simpa only [M.doJoint_empty] using e

theorem exchange {U T K : Finset ι} (hut : Disjoint U T)
    (huk : Disjoint U K) (htk : Disjoint T K) (h : DSep (under G T) U T K)
    (z : ∀ i, V i) :
    cond M.joint U (T ∪ K) z = cond (M.doJoint T z) U K z := by
  have e := dc.rule2 G hG M ∅ U T K z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hut huk htk (by simpa using h)
  simpa only [M.doJoint_empty, empty_union] using e

theorem ignoreAction {U T K : Finset ι} (hut : Disjoint U T)
    (huk : Disjoint U K) (htk : Disjoint T K)
    (h : DSep (bar G (T \ ancestors G K)) U T K)
    (z : ∀ i, V i) :
    cond (M.doJoint T z) U K z = cond M.joint U K z := by
  have e := dc.rule3 G hG M ∅ U T K z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hut huk htk (by simpa only [bar_empty, empty_union] using h)
  simpa only [M.doJoint_empty, empty_union] using e

theorem unaffected {U : Finset ι} {t : ι} (h : t ∉ ancestors G U)
    (z : ∀ j, V j) :
    cond (M.doJoint {t} z) U ∅ z = cond M.joint U ∅ z := by
  apply ignoreAction dc hG M _ (by simp) (by simp)
  · simpa using dsep_bar_of_not_ancestor h
  · exact disjoint_singleton_right.mpr fun ht => h (subset_ancestors G U ht)

end Probability

section Elimination

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

noncomputable def weight (T A B : Finset ι) (z : ∀ j, V j) : ℝ :=
  cond M.joint B ∅ z * cond M.joint A (T ∪ B) z

noncomputable def value (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, weight M T A B z * cond M.joint Y (A ∪ B) z

theorem weight_const {T A B Z : Finset ι} {x z : ∀ j, V j}
    (hz : z ∈ off Z x) (hzt : Disjoint Z T) (hza : Disjoint Z A)
    (hzb : Disjoint Z B) : weight M T A B z = weight M T A B x := by
  unfold weight
  rw [cond_congr M.joint B ∅ (agree hz (by simpa using hzb)),
      cond_congr M.joint A (T ∪ B) (agree hz
        (disjoint_union_right.mpr ⟨hza, disjoint_union_right.mpr ⟨hzt, hzb⟩⟩))]

/-- If the extra weight is the conditional of Z given A and B, use
total probability. If the outcome ignores Z, use normalization instead. -/
theorem contract {T Y A B A' B' Z K : Finset ι}
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y)
    (hza : Disjoint Z A) (hzb : Disjoint Z B) (hzk : Disjoint Z K)
    (hu : A' ∪ B' = Z ∪ (A ∪ B))
    (hw : ∀ z, weight M T A' B' z = weight M T A B z * cond M.joint Z K z)
    (h : (∀ z, cond M.joint Z K z = cond M.joint Z (A ∪ B) z) ∨
         (∀ z, cond M.joint Y (Z ∪ (A ∪ B)) z = cond M.joint Y (A ∪ B) z))
    (x : ∀ j, V j) : value M T Y A' B' x = value M T Y A B x := by
  have hzab := disjoint_union_right.mpr ⟨hza, hzb⟩
  unfold value
  rw [hu, split_sum hzab]
  refine sum_congr rfl fun w _ => ?_
  calc
    _ = weight M T A B w * ∑ z ∈ off Z w,
        cond M.joint Z K z * cond M.joint Y (Z ∪ (A ∪ B)) z := by
      rw [mul_sum]
      refine sum_congr rfl fun z hz => ?_
      rw [hw, weight_const M hz hzt hza hzb, mul_assoc]
    _ = _ := by
      congr 1
      rcases h with hc | hy
      · simp only [hc]
        exact total M.joint hzy hzab w fun _ _ => positive M _ _
      · have he (z) (hz : z ∈ off Z w) :
            cond M.joint Y (Z ∪ (A ∪ B)) z = cond M.joint Y (A ∪ B) w :=
          (hy z).trans (cond_congr _ _ _ (agree hz (disjoint_union_right.mpr ⟨hzy,hzab⟩)))
        conv_rhs => rw [← one_mul (cond M.joint Y (A ∪ B) w),
          ← normal M.joint hzk w (positive M _ _), sum_mul]
        exact sum_congr rfl fun z hz => by rw [he z hz]

theorem expandA (T A B Z : Finset ι) (z : ∀ j, V j) :
    weight M T (Z ∪ A) B z =
      weight M T A B z * cond M.joint Z (T ∪ (A ∪ B)) z := by
  unfold weight
  rw [mul_assoc, union_left_comm T A B, obsChain]

theorem expandB (T A B Z : Finset ι)
    (ha : ∀ z, cond M.joint A (Z ∪ (T ∪ B)) z = cond M.joint A (T ∪ B) z)
    (z : ∀ j, V j) :
    weight M T A (Z ∪ B) z = weight M T A B z * cond M.joint Z B z := by
  have e := obsChain M B Z ∅ z
  rw [union_empty] at e
  unfold weight
  rw [union_left_comm T Z B, ha, ← e, mul_right_comm]

theorem moveB (T A B Z : Finset ι)
    (hc : ∀ z, cond M.joint Z (T ∪ B) z = cond M.joint Z B z)
    (Y : Finset ι) (x : ∀ j, V j) :
    value M T Y A (Z ∪ B) x = value M T Y (Z ∪ A) B x := by
  unfold value
  rw [union_left_comm A Z B, union_assoc Z A B]
  refine sum_congr rfl fun z _ => ?_
  congr 1
  have e := obsChain M B Z ∅ z
  rw [union_empty] at e
  unfold weight
  rw [union_left_comm T Z B, ← e, ← hc, mul_assoc, obsChain, union_comm A Z]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem dropA {T Y A B Z : Finset ι}
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (ht : Disjoint T (A ∪ B)) (hy : Disjoint Y (A ∪ B))
    (hd : DSep G T Z (A ∪ B) ∨ DSep G Y Z (A ∪ B))
    (x : ∀ j, V j) : value M T Y (Z ∪ A) B x = value M T Y A B x := by
  have hz := disjoint_union_right.mpr ⟨hza,hzb⟩
  refine contract M hzt hzy hza hzb (disjoint_union_right.mpr ⟨hzt,hz⟩)
    (union_assoc Z A B) (expandA M T A B Z) ?_ x
  exact hd.imp (fun h => observe dc hG M hzt hz ht h.symm)
    (fun h => observe dc hG M hzy.symm hy hz h)

theorem dropB {T Y A B Z : Finset ι}
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hy : Disjoint Y (A ∪ B))
    (hd : (DSep G A Z B ∧ DSep G A Z (T ∪ B)) ∨
          (DSep G A Z (T ∪ B) ∧ DSep G Y Z (A ∪ B)) ∨
          (DSep G T Z (A ∪ B) ∧ DSep G T Z B) ∨
          (DSep G T Z B ∧ DSep G Y Z (A ∪ B)))
    (x : ∀ j, V j) : value M T Y A (Z ∪ B) x = value M T Y A B x := by
  have first (ha : DSep G A Z (T ∪ B)) (h : DSep G A Z B ∨ DSep G Y Z (A ∪ B)) :
      value M T Y A (Z ∪ B) x = value M T Y A B x := by
    have ea := observe dc hG M hza.symm (disjoint_union_right.mpr ⟨hta.symm,hab⟩)
      (disjoint_union_right.mpr ⟨hzt,hzb⟩) ha
    refine contract M hzt hzy hza hzb hzb (union_left_comm A Z B)
      (expandB M T A B Z ea) ?_ x
    exact h.imp (fun hs z => (observe dc hG M hza hzb hab hs.symm z).symm)
      (fun hs => observe dc hG M hzy.symm hy (disjoint_union_right.mpr ⟨hza,hzb⟩) hs)
  have second (ht : DSep G T Z B) (h : DSep G T Z (A ∪ B) ∨ DSep G Y Z (A ∪ B)) :
      value M T Y A (Z ∪ B) x = value M T Y A B x := by
    rw [moveB M T A B Z (observe dc hG M hzt hzb htb ht.symm)]
    exact dropA M dc hG hzt hzy hza hzb (disjoint_union_right.mpr ⟨hta,htb⟩) hy h x
  rcases hd with ⟨h,ha⟩ | ⟨ha,h⟩ | ⟨h,ht⟩ | ⟨ht,h⟩
  · exact first ha (.inl h)
  · exact first ha (.inr h)
  · exact second ht (.inl h)
  · exact second ht (.inr h)

end Elimination

section Identification

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

/-- Combine the first two factors into the joint on A and B, then
marginalize in the law under X. This includes X empty. -/
theorem combine {X T Y A B : Finset ι}
    (hx : Disjoint (A ∪ B) X) (hy : Disjoint (A ∪ B) Y)
    (hb : ∀ z, cond M.joint B ∅ z = cond (M.doJoint X z) B ∅ z)
    (ha : ∀ z, cond M.joint A (T ∪ B) z = cond (M.doJoint X z) A B z)
    (ho : ∀ z, cond M.joint Y (A ∪ B) z = cond (M.doJoint X z) Y (A ∪ B) z)
    (x : ∀ j, V j) :
    value M T Y A B x = cond (M.doJoint X x) Y ∅ x := by
  have fixX (z) (hz : z ∈ off (A ∪ B) x) :
      M.doJoint X z = M.doJoint X x := M.doJoint_congr X (agree hz hx)
  have ht := total (M.doJoint X x) hy (disjoint_empty_right _) x
    (fun z hz => by rw [← fixX z hz]; exact M.marg_doJoint_pos _ _ _)
  rw [union_empty] at ht
  rw [← ht]
  unfold value
  refine sum_congr rfl fun z hz => ?_
  have hc := chain (M.doJoint X z) B A ∅ z (M.marg_doJoint_pos _ _ _)
  rw [union_empty] at hc
  unfold weight
  rw [hb, ha, ho, hc, fixX z hz]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem noEffect {t y : ι} {A B : Finset ι}
    (hy : Disjoint {y} (A ∪ B)) (hn : t ∉ ancestors G {y})
    (ha : ∀ z, cond M.joint A ({t} ∪ B) z = cond M.joint A B z)
    (x : ∀ j, V j) :
    value M {t} {y} A B x = M.effect t y x := by
  rw [M.effect_eq_cond hG, unaffected dc hG M hn, ← M.doJoint_empty x]
  apply combine M (disjoint_empty_right _) hy.symm
  · intro z; rw [M.doJoint_empty]
  · intro z; rw [M.doJoint_empty, ha]
  · intro z; rw [M.doJoint_empty]

theorem adjust {t y : ι} {A B : Finset ι}
    (hty : Disjoint ({t} : Finset ι) {y}) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hab : Disjoint A B) (hy : Disjoint {y} (A ∪ B))
    (hn : t ∉ ancestors G B) (ha : DSep (under G {t}) {t} A B)
    (ho : DSep G {t} {y} (A ∪ B)) (x : ∀ j, V j) :
    value M {t} {y} A B x = M.effect t y x := by
  have ht := disjoint_union_right.mpr ⟨hta,htb⟩
  rw [M.effect_eq_cond hG]
  exact combine M ht.symm hy.symm (fun z => (unaffected dc hG M hn z).symm)
    (exchange dc hG M hta.symm hab htb ha.symm)
    (fun z => (ignoreAction dc hG M hty.symm hy ht (dsep_bar_of_dsep ho.symm _) z).symm) x

/-- After conditioning on T and A, B can be discarded. Then T can
also be discarded. Average over T to get the result given A and B. -/
theorem outcome_eq {T Y A B : Finset ι}
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (ho : DSep G T Y A) (hb : DSep G B Y (T ∪ A)) (x : ∀ j, V j) :
    cond M.joint Y (A ∪ B) x = cond M.joint Y A x := by
  have ht := disjoint_union_right.mpr ⟨hta,htb⟩
  have he (z) (hz : z ∈ off T x) :
      cond M.joint Y (T ∪ (A ∪ B)) z = cond M.joint Y A x := by
    rw [union_comm A B, union_left_comm T B A,
      observe dc hG M hyb (disjoint_union_right.mpr ⟨hty.symm,hya⟩)
        (disjoint_union_right.mpr ⟨htb.symm,hab.symm⟩) hb.symm,
      observe dc hG M hty.symm hya hta ho.symm]
    exact cond_congr _ _ _ (agree hz (disjoint_union_right.mpr ⟨hty,hta⟩))
  rw [← total M.joint hty ht x (fun _ _ => positive M _ _)]
  conv_rhs => rw [← one_mul (cond M.joint Y A x), ← normal M.joint ht x (positive M _ _), sum_mul]
  exact sum_congr rfl fun z hz => by rw [he z hz]

theorem adjustWithoutB {t y : ι} {A B : Finset ι}
    (hty : Disjoint ({t} : Finset ι) {y}) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (ha : DSep (under G {t}) {t} A ∅) (ho : DSep G {t} {y} A)
    (hb : DSep G B (A ∪ {y}) {t}) (x : ∀ j, V j) :
    value M {t} {y} A B x = M.effect t y x := by
  have hba : DSep G B A {t} := by
    refine dsep_restrict (fun _ => Subset.rfl) Subset.rfl subset_union_left Subset.rfl ?_ hb
    intro i hi
    simp only [mem_union] at hi ⊢
    tauto
  have hby : DSep G B {y} ({t} ∪ A) := by
    refine dsep_restrict (fun _ => Subset.rfl) Subset.rfl subset_union_right subset_union_left ?_ hb
    intro i hi
    simp only [mem_union] at hi ⊢
    tauto
  have ea (z) : cond M.joint A (B ∪ ({t} ∪ ∅)) z = cond M.joint A ({t} ∪ ∅) z := by
    rw [union_empty]
    exact observe dc hG M hab hta.symm htb.symm hba.symm z
  have ey (z) : cond M.joint {y} (B ∪ (A ∪ ∅)) z = cond M.joint {y} (A ∪ ∅) z := by
    rw [union_empty, union_comm B A]
    exact outcome_eq M dc hG hty hta htb hya hyb hab ho hby z
  have e := contract M htb.symm hyb.symm hab.symm (disjoint_empty_right _)
    (disjoint_empty_right _) (union_left_comm A B ∅)
    (expandB M {t} A ∅ B ea) (.inr ey) x
  rw [union_empty] at e
  rw [e]
  exact adjust M dc hG hty hta (by simp) (by simp)
    (by simpa using hya) (by simp) ha (by simpa using ho) x

end Identification

section Bindings

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {t y : Fin n} {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem evalValue (M : Model G V) (R : Fin 4 → Finset (Fin n)) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = value M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, value, off, weight]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_assoc, mul_comm (cond _ (R 2) _ _)]

theorem baseCase (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (hc : C.HoldsSets G R) (M : Model G V) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  have hty := hr.disjoint 0 1 (by decide)
  have hta := hr.disjoint 0 2 (by decide)
  have htb := hr.disjoint 0 3 (by decide)
  have hya := hr.disjoint 1 2 (by decide)
  have hyb := hr.disjoint 1 3 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  rw [hr.treatment, hr.outcome] at hty
  rw [hr.treatment] at hta htb
  rw [hr.outcome] at hya hyb
  have hy := disjoint_union_right.mpr ⟨hya,hyb⟩
  rw [evalValue, hr.treatment, hr.outcome]
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty, hr.treatment, hr.outcome, mem_singleton, exists_eq_left] at hc
  rcases hc with ⟨hn,hs⟩ | ⟨hn,hs⟩ | ⟨_,hn,ha,ho⟩ | ⟨_,_,ha,ho,hb⟩
  · exact noEffect M dc hG hy hn (observe dc hG M hta.symm hab htb hs.symm) x
  · have e := dropA M dc hG hta.symm hya.symm (disjoint_empty_right _) hab
      (by simpa using htb) (by simpa using hyb) (.inr (by simpa using hs)) x
    rw [union_empty] at e
    rw [e]
    apply noEffect M dc hG (by simpa using hyb) hn
    intro z
    simp only [cond, empty_union, div_self (positive M _ z).ne']
  · exact adjust M dc hG hty hta htb hab hy hn ha ho x
  · exact adjustWithoutB M dc hG hty hta htb hya hyb hab ha ho hb x

theorem removeBinding (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have sub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases h : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact sdiff_subset
    · rw [remove, Function.update_of_ne h]
  refine ⟨?_, ?_, fun a b h => (hr.disjoint a b h).mono (sub a) (sub b)⟩
  · rw [remove, Function.update_of_ne ((by decide : ∀ j : Fin 2, (0 : Fin 4) ≠ j.succ.succ) i), hr.treatment]
  · rw [remove, Function.update_of_ne ((by decide : ∀ j : Fin 2, (1 : Fin 4) ≠ j.succ.succ) i), hr.outcome]

set_option maxHeartbeats 1000000 in
theorem removeValue (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [evalValue, evalValue]
  have ht := hr.disjoint 0 2 (by decide)
  have ht' := hr.disjoint 0 3 (by decide)
  have hy := hr.disjoint 1 2 (by decide)
  have hy' := hr.disjoint 1 3 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
  · change v ∈ R 2 at hv
    have hv' := singleton_subset_iff.mpr hv
    change value M (R 0) (R 1) (R 2) (R 3) x =
      value M (R 0) (R 1) (R 2 \ {v}) (R 3) x
    have e := dropA M dc hG (disjoint_of_subset_left hv' ht.symm)
      (disjoint_of_subset_left hv' hy.symm) (disjoint_sdiff (t := R 2))
      (disjoint_of_subset_left hv' hab)
      (disjoint_union_right.mpr ⟨disjoint_of_subset_right sdiff_subset ht,ht'⟩)
      (disjoint_union_right.mpr ⟨disjoint_of_subset_right sdiff_subset hy,hy'⟩)
    refine Eq.trans ?_ (e ?_ x)
    · rw [union_sdiff_of_subset hv']
    · simp only [D, Matrix.cons_val_zero, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] at hd
      exact hd
  · change v ∈ R 3 at hv
    have hv' := singleton_subset_iff.mpr hv
    change value M (R 0) (R 1) (R 2) (R 3) x =
      value M (R 0) (R 1) (R 2) (R 3 \ {v}) x
    have e := dropB M dc hG (disjoint_of_subset_left hv' ht'.symm)
      (disjoint_of_subset_left hv' hy'.symm) (disjoint_of_subset_left hv' hab.symm)
      (disjoint_sdiff (t := R 3)) ht (disjoint_of_subset_right sdiff_subset ht')
      (disjoint_of_subset_right sdiff_subset hab)
      (disjoint_union_right.mpr ⟨hy, disjoint_of_subset_right sdiff_subset hy'⟩)
    refine Eq.trans ?_ (e ?_ x)
    · rw [union_sdiff_of_subset hv']
    · simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] at hd
      exact hd

end Bindings

theorem sufficient : Formula.SetSufficient F (C.pruned D) := by
  intro dc n G hG R t y hr hc card M x
  change Crit.Pruned C D G R at hc
  induction hc with
  | base R h => exact baseCase (dc n card) hG hr h M x
  | step R i v hv hd _ ih =>
    exact (removeValue (dc n card) hG hr i v hv hd M x).trans (ih (removeBinding hr i v))



end Aux07

namespace Aux20

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (sum_{t} P(t) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- When a variable `C` may be removed, from A: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); from B: ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: ({T} ⊥ {C} | {B} in G). -/
def W_1 : Crit 5 := (.dsep ⟨[], []⟩ [0] [4] [3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.via 0 W_1 ![[0], [1], [2], [3, 4]] (C_1.pruned D_1))) D
section GraphFacts

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G H : Graph ι} {A X Y Z S : Finset ι} {i j : ι}

/- The two closures used in moralization stabilize after at most |ι| steps. -/
lemma saturated (f : Finset ι → Finset ι) (hf : ∀ s, s ⊆ f s) (s : Finset ι) :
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

lemma seed (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S := by
  unfold ancestors
  generalize Fintype.card ι = k
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ hi => mem_union_left _ (ih hi)

lemma parentAnc (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S := by
  apply saturated (addParents G) (fun _ _ h => mem_union_left _ h) S
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

lemma ancInd {P : ι → Prop} (start : ∀ i ∈ S, P i)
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

lemma ancMono (hg : G.Sub H) (hs : X ⊆ Y) : ancestors G X ⊆ ancestors H Y :=
  fun _ hi => ancInd (G := G) (S := X) (P := fun i => i ∈ ancestors H Y)
    (fun _ h => seed H Y (hs h)) (fun i _ h e => parentAnc h (hg i e)) _ hi

omit [Fintype ι] in
lemma cutSub (G : Graph ι) (X : Finset ι) : (bar G X).Sub G := by
  intro i
  unfold bar
  split <;> simp

def reachSet (G : Graph ι) (A Z S : Finset ι) :=
  (addNeighbours G A Z)^[Fintype.card ι] S

lemma reachStart (G : Graph ι) (A Z S : Finset ι) : S ⊆ reachSet G A Z S := by
  unfold reachSet
  generalize Fintype.card ι = k
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ hi => mem_union_left _ (ih hi)

lemma reachStep (hi : i ∈ reachSet G A Z S) (hz : j ∉ Z) (e : moralAdj G A i j) :
    j ∈ reachSet G A Z S := by
  apply saturated (addNeighbours G A Z) (fun _ _ h => mem_union_left _ h) S
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hz, i, hi, e⟩)

lemma reachInd {P : ι → Prop} (start : ∀ i ∈ S, P i)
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

lemma dirShrink {U V W : Finset ι} (d : DSepDir G X Y Z) (hg : H.Sub G)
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

lemma sepShrink {U V W : Finset ι} (d : DSep G X Y Z) (hg : H.Sub G)
    (hu : U ⊆ X) (hv : V ⊆ Y) (hz : Z ⊆ W) (hw : W ⊆ X ∪ Y ∪ Z) :
    DSep H U V W :=
  ⟨dirShrink d.1 hg hu hv hz hw,
    dirShrink d.2 hg hv hu hz (by rw [union_comm Y X]; exact hw)⟩

lemma sepDelete (d : DSep G X Y Z) (hg : H.Sub G) : DSep H X Y Z :=
  sepShrink d hg Subset.rfl Subset.rfl Subset.rfl (fun _ h => mem_union_right _ h)

lemma notAncUnion (hx : i ∉ ancestors G X) (hy : i ∉ ancestors G Y) :
    i ∉ ancestors G (X ∪ Y) := by
  intro h
  have both : ∀ k ∈ ancestors G (X ∪ Y), k ∈ ancestors G X ∨ k ∈ ancestors G Y := by
    apply ancInd
    · exact fun _ hk => (mem_union.mp hk).imp (fun e => seed _ _ e) (fun e => seed _ _ e)
    · exact fun _ _ ha e => ha.imp (fun h => parentAnc h e) (fun h => parentAnc h e)
  exact (both i h).elim hx hy

lemma barredAnc (hi : i ∉ X) : i ∉ ancestors (bar G X) X := by
  intro h
  apply hi
  refine ancInd (G := bar G X) (S := X) (P := fun k => k ∈ X) (fun _ e => e) ?_ i h
  intro a b ha he
  simp [bar, ha] at he

/- A path to Y from a node outside the ancestors of Z can be followed
   backwards in the moral graph without hitting Z. -/
lemma sepNoAnc (d : DSep G X Y Z) (hj : Disjoint Y Z)
    (hz : Disjoint X (ancestors G Z)) : Disjoint X (ancestors G Y) := by
  let A := ancestors G (Y ∪ X ∪ Z)
  let R := reachSet G A Z (Y \ Z)
  have cover : ∀ k ∈ ancestors G Y, k ∈ ancestors G Z ∨ (k ∈ A ∧ k ∈ R) := by
    apply ancInd
    · intro k hk
      exact Or.inr ⟨seed G _ (mem_union_left _ (mem_union_left _ hk)),
        reachStart _ _ _ _ (mem_sdiff.mpr ⟨hk, disjoint_left.mp hj hk⟩)⟩
    · intro a b ha hb
      rcases ha with ha | ⟨ha, hr⟩
      · exact Or.inl (parentAnc ha hb)
      by_cases h : b ∈ Z
      · exact Or.inl (seed G _ h)
      have hba := parentAnc ha hb
      exact Or.inr ⟨hba, reachStep hr h ⟨ha, hba, .inl hb⟩⟩
  apply disjoint_left.mpr
  intro i hi he
  have hn := disjoint_left.mp hz hi
  have hr := ((cover i he).resolve_left hn).2
  exact disjoint_left.mp d.2 hr (mem_sdiff.mpr ⟨hi, fun h => hn (seed G Z h)⟩)

lemma underNoAnc (d : DSep (under G Y) X Y Z) (hj : Disjoint Y Z)
    (hz : Disjoint X (ancestors G Z)) : Disjoint X (ancestors G Y) := by
  have sub : (under G Y).Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hn := sepNoAnc d hj (Finset.disjoint_of_subset_right (ancMono sub Subset.rfl) hz)
  apply Finset.disjoint_of_subset_right _ hn
  intro i h
  refine ancInd (G := G) (S := Y) (P := fun k => k ∈ ancestors (under G Y) Y)
    (fun _ hk => seed _ _ hk) ?_ i h
  intro a b ha he
  by_cases hb : b ∈ Y
  · exact seed _ _ hb
  · exact parentAnc ha (mem_sdiff.mpr ⟨he, hb⟩)

/- Each node of the newly intervened set X is isolated in the
   ancestral moral graph. -/
lemma isolate (hy : Disjoint X (ancestors G Y)) (hz : Disjoint X (ancestors G Z)) :
    DSep (bar G X) Y X Z := by
  let H := bar G X
  let A := ancestors H (Y ∪ X ∪ Z)
  have root : ∀ i ∈ X, H i = ∅ := fun i hi => by simp [H, bar, hi]
  have cover : ∀ k ∈ A, k ∈ X ∨ k ∈ ancestors G (Y ∪ Z) := by
    apply ancInd
    · intro k hk
      rcases mem_union.mp hk with h | h
      · exact (mem_union.mp h).elim (fun e => Or.inr (seed _ _ (mem_union_left _ e))) Or.inl
      · exact Or.inr (seed _ _ (mem_union_right _ h))
    · rintro a b (ha | ha) he
      · simp [root a ha] at he
      · exact Or.inr (parentAnc ha (cutSub G X _ he))
  have leaf (k : ι) (hk : k ∈ A) (i : ι) (hi : i ∈ X) : i ∉ H k := by
    intro he
    rcases cover k hk with h | ha
    · simp [root k h] at he
    · exact notAncUnion (disjoint_left.mp hy hi) (disjoint_left.mp hz hi)
        (parentAnc ha (cutSub G X _ he))
  constructor
  · apply disjoint_left.mpr
    intro k hk he
    have nk : k ∉ X := by
      refine reachInd (G := H) (A := A) (Z := Z) (S := Y \ Z)
        (P := fun a => a ∉ X) ?_ ?_ k hk
      · intro l hl h
        exact disjoint_left.mp hy h (seed _ _ (mem_sdiff.mp hl).1)
      · rintro a b _ _ ⟨ha, _, e⟩ hb
        rcases e with e | e | ⟨c, hc, _, e⟩
        · exact leaf _ ha b hb e
        · simp [root b hb] at e
        · exact leaf _ hc b hb e
    exact nk (mem_sdiff.mp he).1
  · unfold DSepDir
    rw [union_comm X Y]
    apply disjoint_left.mpr
    intro k hk he
    have ek : k ∈ X := by
      refine reachInd (G := H) (A := A) (Z := Z) (S := X \ Z)
        (P := fun a => a ∈ X) ?_ ?_ k hk
      · exact fun _ hl => (mem_sdiff.mp hl).1
      · rintro a b ha _ ⟨_, hb, e⟩
        rcases e with e | e | ⟨c, hc, e, _⟩
        · simp [root a ha] at e
        · exact (leaf _ hb a ha e).elim
        · exact (leaf _ hc a ha e).elim
    exact disjoint_left.mp hy ek (seed _ _ (mem_sdiff.mp he).1)

/- A closed side of the moral graph suffices for both directions. -/
lemma sepPartition (P : ι → Prop) (hx : ∀ i ∈ X, P i) (hy : ∀ i ∈ Y, ¬ P i)
    (step : ∀ i j, i ∉ Z → j ∉ Z →
      moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j → P i → P j) :
    DSep G X Y Z := by
  let D := ancestors G (X ∪ Y ∪ Z)
  constructor
  · apply disjoint_left.mpr
    intro k hk he
    apply hy k (mem_sdiff.mp he).1
    have h : k ∉ Z ∧ P k := by
      refine reachInd (G := G) (A := D) (Z := Z) (S := X \ Z)
        (P := fun i => i ∉ Z ∧ P i) ?_ ?_ k hk
      · exact fun i hi => ⟨(mem_sdiff.mp hi).2, hx i (mem_sdiff.mp hi).1⟩
      · exact fun i j hi hj e => ⟨hj, step i j hi.1 hj e hi.2⟩
    exact h.2
  · unfold DSepDir
    rw [union_comm Y X]
    apply disjoint_left.mpr
    intro k hk he
    have h : k ∉ Z ∧ ¬ P k := by
      refine reachInd (G := G) (A := D) (Z := Z) (S := Y \ Z)
        (P := fun i => i ∉ Z ∧ ¬ P i) ?_ ?_ k hk
      · exact fun i hi => ⟨(mem_sdiff.mp hi).2, hy i (mem_sdiff.mp hi).1⟩
      · rintro i j hi hj ⟨ai, aj, e⟩
        refine ⟨hj, fun p => hi.2 (step j i hj hi.1 ⟨aj, ai, ?_⟩ p)⟩
        rcases e with e | e | ⟨c, hc, u, v⟩
        · exact .inr (.inl e)
        · exact .inl e
        · exact .inr (.inr ⟨c, hc, v, u⟩)
    exact h.2 (hx k (mem_sdiff.mp he).1)

/- If X and Z have no common ancestor, separation given Z rules out
   any common ancestor of X and Y as well. -/
lemma separateAncestors (d : DSep G X Y Z)
    (hz : Disjoint (ancestors G X) (ancestors G Z)) :
    Disjoint (ancestors G X) (ancestors G Y) := by
  let D := ancestors G (X ∪ Y ∪ Z)
  let R := reachSet G D Z (X \ Z)
  have left : ∀ i ∈ ancestors G X, i ∈ D ∧ i ∈ R := by
    have walk : ∀ i ∈ ancestors G X, i ∈ ancestors G Z ∨ (i ∈ D ∧ i ∈ R) := by
      apply ancInd
      · intro i hi
        by_cases h : i ∈ Z
        · exact Or.inl (seed _ _ h)
        · exact Or.inr ⟨seed G _ (mem_union_left _ (mem_union_left _ hi)),
            reachStart _ _ _ _ (mem_sdiff.mpr ⟨hi, h⟩)⟩
      · rintro i j (hi | ⟨ai, ri⟩) e
        · exact Or.inl (parentAnc hi e)
        by_cases hj : j ∈ Z
        · exact Or.inl (seed _ _ hj)
        · exact Or.inr ⟨parentAnc ai e, reachStep ri hj ⟨ai, parentAnc ai e, .inl e⟩⟩
    exact fun i hi => (walk i hi).resolve_left (disjoint_left.mp hz hi)
  have right : ∀ i ∈ ancestors G Y, i ∈ ancestors G Z ∨ (i ∈ D ∧ i ∉ Z ∧ i ∉ R) := by
    apply ancInd
    · intro i hi
      by_cases h : i ∈ Z
      · exact Or.inl (seed _ _ h)
      · exact Or.inr ⟨seed G _ (mem_union_left _ (mem_union_right _ hi)), h,
          fun r => disjoint_left.mp d.1 r (mem_sdiff.mpr ⟨hi, h⟩)⟩
    · rintro i j (hi | ⟨ai, ni, ri⟩) e
      · exact Or.inl (parentAnc hi e)
      by_cases hj : j ∈ Z
      · exact Or.inl (seed _ _ hj)
      · exact Or.inr ⟨parentAnc ai e, hj, fun r =>
          ri (reachStep r ni ⟨parentAnc ai e, ai, .inr (.inl e)⟩)⟩
  exact disjoint_left.mpr fun i hi hy =>
    ((right i hy).resolve_left (disjoint_left.mp hz hi)).2.2 (left i hi).2

/-- The strict ancestors of the treatment in the graph with its outgoing
    arrows removed. -/
def prior (G : Graph ι) (X : Finset ι) := ancestors (under G X) X \ X

lemma priorSep (h : Disjoint (ancestors (under G X) X) (ancestors (under G X) Y)) :
    DSep G (prior G X) Y X := by
  let U := ancestors (under G X) X
  let V := ancestors (under G X) Y
  let D := ancestors G (prior G X ∪ Y ∪ X)
  have cover : ∀ i ∈ D, i ∈ U ∨ i ∈ V := by
    apply ancInd
    · intro i hi
      rcases mem_union.mp hi with hi | hi
      · rcases mem_union.mp hi with hi | hi
        · exact Or.inl (mem_sdiff.mp hi).1
        · exact Or.inr (seed _ _ hi)
      · exact Or.inl (seed _ _ hi)
    · intro i j hi e
      by_cases hj : j ∈ X
      · exact Or.inl (seed _ _ hj)
      · have ej : j ∈ under G X i := mem_sdiff.mpr ⟨e, hj⟩
        exact hi.imp (fun a => parentAnc a ej) (fun a => parentAnc a ej)
  have down (i j : ι) (ni : i ∉ X) (aj : j ∈ D) (e : i ∈ G j) (pi : i ∈ U) :
      j ∈ U :=
    (cover j aj).resolve_right fun v => disjoint_left.mp h pi
      (parentAnc v (mem_sdiff.mpr ⟨e, ni⟩))
  refine sepPartition (fun i => i ∈ U) (fun _ hi => (mem_sdiff.mp hi).1)
    (fun _ hi => disjoint_left.mp h.symm (seed _ _ hi)) ?_
  rintro i j ni nj ⟨_, aj, e⟩ pi
  rcases e with e | e | ⟨c, ac, p, q⟩
  · exact parentAnc pi (mem_sdiff.mpr ⟨e, nj⟩)
  · exact down i j ni aj e pi
  · exact parentAnc (down i c ni ac p pi) (mem_sdiff.mpr ⟨q, nj⟩)

lemma priorClosed (hG : Acyclic G) (sing : ∃ t, X = {t}) :
    ∀ i ∈ ancestors (under G X) X, G i ⊆ prior G X := by
  obtain ⟨t, rfl⟩ := sing
  obtain ⟨r, hr⟩ := hG
  have le : ∀ i ∈ ancestors (under G {t}) {t}, r i ≤ r t := by
    apply ancInd
    · intro i hi
      rw [mem_singleton.mp hi]
    · exact fun i j hi e => le_trans (hr i j (mem_sdiff.mp e).1).le hi
  intro i hi j e
  have nj : j ∉ ({t} : Finset ι) := by
    intro h
    have lt := lt_of_lt_of_le (hr i j e) (le i hi)
    rw [mem_singleton.mp h] at lt
    exact lt_irrefl _ lt
  exact mem_sdiff.mpr ⟨parentAnc hi (mem_sdiff.mpr ⟨e, nj⟩), nj⟩

/- Conditioning on the strict ancestors blocks the incoming edges of X.
   All remaining moral edges outside that conditioning set already occur
   in the ancestral moral graph for the separation in bar G X. -/
lemma restoreIncoming {E : Finset ι}
    (he : Disjoint Y E)
    (px : ∀ i ∈ X, G i ⊆ Z) (pz : ∀ i ∈ Z, G i ⊆ Z)
    (d : DSep (bar G X) X Y E) :
    DSep G X (Y \ Z) (Z ∪ E) := by
  let D := ancestors (bar G X) (X ∪ Y ∪ E)
  let L := ancestors G (X ∪ (Y \ Z) ∪ (Z ∪ E))
  let R := reachSet (bar G X) D E (X \ E)
  have cover : ∀ i ∈ L, i ∈ Z ∨ i ∈ D := by
    apply ancInd
    · intro i hi
      rcases mem_union.mp hi with h | h
      · rcases mem_union.mp h with h | h
        · exact Or.inr (seed _ _ (mem_union_left _ (mem_union_left _ h)))
        · exact Or.inr (seed _ _ (mem_union_left _ (mem_union_right _ (mem_sdiff.mp h).1)))
      · exact (mem_union.mp h).imp_right fun e => seed _ _ (mem_union_right _ e)
    · rintro i j (hi | hi) e
      · exact Or.inl (pz i hi e)
      by_cases h : i ∈ X
      · exact Or.inl (px i h e)
      · exact Or.inr (parentAnc hi (by simpa [bar, h] using e))
  have edge (i j : ι) (ni : i ∉ Z) (e : i ∈ G j) : i ∈ bar G X j := by
    have hj : j ∉ X := fun h => ni (px _ h e)
    simpa [bar, hj] using e
  refine sepPartition (fun i => i ∈ E ∨ i ∈ R) ?_ ?_ ?_
  · intro i hi
    by_cases h : i ∈ E
    · exact Or.inl h
    · exact Or.inr (reachStart _ _ _ _ (mem_sdiff.mpr ⟨hi, h⟩))
  · intro i hi h
    have yi := (mem_sdiff.mp hi).1
    have ni := disjoint_left.mp he yi
    exact disjoint_left.mp d.1 (h.resolve_left ni) (mem_sdiff.mpr ⟨yi, ni⟩)
  · rintro i j ni nj ⟨ai, aj, e⟩ hi
    have zi : i ∉ Z := fun h => ni (mem_union_left _ h)
    have zj : j ∉ Z := fun h => nj (mem_union_left _ h)
    refine Or.inr (reachStep (hi.resolve_left fun h => ni (mem_union_right _ h))
      (fun h => nj (mem_union_right _ h)) ⟨(cover _ ai).resolve_left zi,
        (cover _ aj).resolve_left zj, ?_⟩)
    rcases e with e | e | ⟨c, ac, p, q⟩
    · exact .inl (edge j i zj e)
    · exact .inr (.inl (edge i j zi e))
    · have nc : c ∉ Z := fun h => zi (pz c h p)
      exact .inr (.inr ⟨c, (cover _ ac).resolve_left nc, edge i c zi p, edge j c zj q⟩)

end GraphFacts

section Probabilities

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {X U W E T Y A B S : Finset ι}

/-- Rebind the variables in W to u, leaving all other values as in x. -/
def put (x : ∀ i, V i) (W : Finset ι) (u : ∀ i : ↥W, V i.val) : ∀ i, V i :=
  fun i => if h : i ∈ W then u ⟨i, h⟩ else x i

omit [Fintype ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
lemma put_comm (h : Disjoint U W) (x : ∀ i, V i) (u : ∀ i : ↥U, V i.val)
    (w : ∀ i : ↥W, V i.val) :
    put (put x U u) W w = put (put x W w) U u := by
  funext i
  by_cases hi : i ∈ U
  · simp [put, hi, disjoint_left.mp h hi]
  · simp [put, hi]

lemma block (W : Finset ι) (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off W x, f z = ∑ u : ∀ i : ↥W, V i.val, f (put x W u) := by
  symm
  refine sum_nbij' (put x W) (fun z i => z i.val) ?_ (fun _ _ => mem_univ _) ?_ ?_
    (fun _ _ => rfl)
  · intro u _
    exact mem_filter.mpr ⟨mem_univ _, fun i hi => dite_eq_right hi⟩
  · intro u _
    funext i
    simp [put, i.property]
  · intro z hz
    funext i
    by_cases hi : i ∈ W
    · simp [put, hi]
    · exact (dite_eq_right hi).trans ((mem_filter.mp hz).2 i hi).symm

lemma off_union (h : Disjoint U W) (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off (U ∪ W) x, f z = ∑ z ∈ off W x, ∑ w ∈ off U z, f w := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i U hi ih =>
    obtain ⟨hiw, huw⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_off_insert (by simp [hi, hiw]), ih huw]
    simp only [sum_off_insert hi]

lemma sum_marg_union (f : (∀ i, V i) → ℝ) (h : Disjoint W E) (x : ∀ i, V i) :
    ∑ z ∈ off W x, marg f (W ∪ E) z = marg f E x := by
  induction W using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i W hi ih =>
    obtain ⟨hie, hwe⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert f (show i ∉ W ∪ E by simp [hi, hie])]
    exact ih hwe

/-- Joint conditional under the intervention X. -/
noncomputable def K (X U E : Finset ι) (x : ∀ i, V i) : ℝ :=
  cond (M.doJoint X x) U E x

lemma obs (U E : Finset ι) (x : ∀ i, V i) :
    K M ∅ U E x = cond M.joint U E x := by
  rw [K, M.doJoint_empty]

lemma unchanged (hx : Disjoint W X) (hu : Disjoint W U) (he : Disjoint W E)
    (x : ∀ i, V i) (w : ∀ i : ↥W, V i.val) :
    K M X U E (put x W w) = K M X U E x := by
  unfold K
  rw [M.doJoint_congr X (x0' := x) (fun i hi => dite_eq_right (disjoint_left.mp hx.symm hi))]
  exact cond_congr _ _ _ fun i hi =>
    dite_eq_right (disjoint_left.mp (disjoint_union_left.mpr ⟨hu.symm, he.symm⟩) hi)

lemma chainDo (X U W E : Finset ι) (x : ∀ i, V i) :
    K M X (U ∪ W) E x = K M X U E x * K M X W (U ∪ E) x := by
  unfold K cond
  rw [union_assoc, union_left_comm U W, div_mul_div_comm, mul_comm (marg _ E x),
    mul_div_mul_left _ _ (M.marg_doJoint_pos _ _ _).ne']

lemma chain (U W E : Finset ι) (x : ∀ i, V i) :
    K M ∅ (U ∪ W) E x = K M ∅ U E x * K M ∅ W (U ∪ E) x :=
  chainDo M ∅ U W E x

lemma total (hx : Disjoint W X) (hu : Disjoint W U) (he : Disjoint W E)
    (x : ∀ i, V i) :
    K M X U E x = ∑ w : ∀ i : ↥W, V i.val, K M X W E (put x W w) *
      K M X U (W ∪ E) (put x W w) := by
  have eq (w : ∀ i : ↥W, V i.val) : M.doJoint X (put x W w) = M.doJoint X x :=
    M.doJoint_congr X fun _ hi => dite_eq_right (disjoint_left.mp hx.symm hi)
  let f := M.doJoint X x
  have hm (w : ∀ i : ↥W, V i.val) : marg f E (put x W w) = marg f E x :=
    marg_congr f E fun _ hi => dite_eq_right (disjoint_left.mp he.symm hi)
  have hp (w : ∀ i : ↥W, V i.val) : marg f (W ∪ E) (put x W w) ≠ 0 := by
    unfold f
    rw [← eq w]
    exact (M.marg_doJoint_pos _ _ _).ne'
  have hs := sum_marg_union f (disjoint_union_right.mpr ⟨hu, he⟩) x
  rw [block] at hs
  simp only [K, cond, eq]
  change marg f (U ∪ E) x / marg f E x = _
  rw [← hs, sum_div]
  refine sum_congr rfl fun w _ => ?_
  rw [union_left_comm W U, hm w, div_mul_div_comm, mul_comm (marg f E x),
    mul_div_mul_left _ _ (hp w)]

lemma average (he : Disjoint W E) (x : ∀ i, V i)
    (f : (∀ i : ↥W, V i.val) → ℝ) (c : ℝ) (h : ∀ w, f w = c) :
    ∑ w : ∀ i : ↥W, V i.val, K M ∅ W E (put x W w) * f w = c := by
  have hm (w : ∀ i : ↥W, V i.val) : marg M.joint E (put x W w) = marg M.joint E x :=
    marg_congr _ E fun _ hi => dite_eq_right (disjoint_left.mp he.symm hi)
  have hs := sum_marg_union M.joint he x
  rw [block] at hs
  simp only [h, obs, cond, hm, ← sum_mul, ← sum_div, hs]
  rw [← M.doJoint_empty x, div_self (M.marg_doJoint_pos _ _ _).ne', one_mul]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

lemma independent (huw : Disjoint U W) (hu : Disjoint U E) (hw : Disjoint W E)
    (d : DSep G U W E) (x : ∀ i, V i) :
    K M ∅ U (W ∪ E) x = K M ∅ U E x :=
  dc.rule1 G hG M ∅ U W E x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) huw hu hw (by simpa using d)

lemma exchange (hx : Disjoint X E) (hxu : Disjoint X U) (hxw : Disjoint X W)
    (huw : Disjoint U W) (hu : Disjoint U E) (hw : Disjoint W E)
    (d : DSep (under G W) U W (X ∪ E)) (x : ∀ i, V i) :
    K M X U (W ∪ E) x = K M (X ∪ W) U E x := by
  have sub : (under (bar G X) W).Sub (under G W) := by
    intro i j hj
    have hj' := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨cutSub G X _ hj'.1, hj'.2⟩
  exact dc.rule2 G hG M X U W E x x (fun _ _ => rfl)
    hxu hxw hx huw hu hw (sepDelete d sub)

lemma dropAction (hx : Disjoint X E) (hxu : Disjoint X U) (hxw : Disjoint X W)
    (huw : Disjoint U W) (hu : Disjoint U E) (hw : Disjoint W E)
    (hn : Disjoint W (ancestors (bar G X) U)) (hd : Disjoint W (ancestors (bar G X) E))
    (x : ∀ i, V i) :
    K M (X ∪ W) U E x = K M X U E x := by
  refine dc.rule3 G hG M X U W E x x (fun _ _ => rfl) hxu hxw hx huw hu hw ?_
  rw [sdiff_eq_self_of_disjoint hd]
  apply isolate hn
  exact disjoint_left.mpr fun _ h =>
    notAncUnion (barredAnc (disjoint_left.mp hxw.symm h)) (disjoint_left.mp hd h)

lemma noEffect (huw : Disjoint U W) (hn : Disjoint W (ancestors G U)) (x : ∀ i, V i) :
    K M W U ∅ x = K M ∅ U ∅ x := by
  simpa only [empty_union] using
    dropAction (X := ∅) (E := ∅) M dc hG (by simp) (by simp) (by simp) huw
      (by simp) (by simp) (by simpa using hn) (by simp) x

lemma actionObs (huw : Disjoint U W) (hu : Disjoint U E) (hw : Disjoint W E)
    (d : DSep (under G W) U W E) (x : ∀ i, V i) :
    K M W U E x = K M ∅ U (W ∪ E) x := by
  simpa only [empty_union] using
    (exchange (X := ∅) M dc hG (by simp) (by simp) (by simp) huw hu hw
      (by simpa using d) x).symm

omit dc hG

/-- Average over a fresh value of T. -/
noncomputable def innerK (T Y E : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ t : ∀ i : ↥T, V i.val, K M ∅ T ∅ (put x T t) * K M ∅ Y (T ∪ E) (put x T t)

noncomputable def mix (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ a : ∀ i : ↥A, V i.val, K M ∅ A (T ∪ B) (put x A a) *
    innerK M T Y (A ∪ B) (put x A a)

noncomputable def outer (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ b : ∀ i : ↥B, V i.val, K M ∅ B ∅ (put x B b) * mix M T Y A B (put x B b)

/-- Keep the outer sum flat when transferring a variable between roles. -/
noncomputable def flat (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, K M ∅ A (T ∪ B) z * (K M ∅ B ∅ z * innerK M T Y (A ∪ B) z)

lemma evalF (R : Fin 4 → Finset ι) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = flat M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob]
  have inner (T Y E : Finset ι) (z : ∀ i, V i) :
      innerK M T Y E z = ∑ w ∈ off T z,
        K M ∅ T ∅ w * K M ∅ Y (T ∪ E) w := (block T z
          (fun w => K M ∅ T ∅ w * K M ∅ Y (T ∪ E) w)).symm
  simp only [flat, inner, obs, off]

lemma flat_outer (hab : Disjoint A B) (T Y : Finset ι) (x : ∀ i, V i) :
    flat M T Y A B x = outer M T Y A B x := by
  unfold flat outer mix
  rw [off_union hab, block]
  refine sum_congr rfl fun b _ => ?_
  rw [block, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [unchanged M (disjoint_empty_right _) hab (disjoint_empty_right _)]
  exact mul_left_comm _ _ _

/- The two last cases use separation in bar G T. First prove the
   conditional identity for an enlarged outcome, then marginalize it. -/

lemma sumJoint (hx : Disjoint W X) (hu : Disjoint W U) (he : Disjoint W E)
    (x : ∀ i, V i) :
    K M X U E x = ∑ w : ∀ i : ↥W, V i.val, K M X (W ∪ U) E (put x W w) := by
  simp only [chainDo M X W U E]
  exact total M hx hu he x

lemma innerMarginal (ht : Disjoint W T) (hy : Disjoint W Y) (he : Disjoint W E)
    (h : ∀ z, innerK M T (W ∪ Y) E z = K M T (W ∪ Y) E z) (x : ∀ i, V i) :
    innerK M T Y E x = K M T Y E x := by
  rw [sumJoint M ht hy he]
  simp only [← h, innerK]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sumJoint M (disjoint_empty_right _) hy (disjoint_union_right.mpr ⟨ht, he⟩), mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [put_comm ht, unchanged M (disjoint_empty_right _) ht (disjoint_empty_right _)]

include dc hG

/-- When Z is independent of E given T and is unaffected by T, its
    distribution given E under intervention is its observational marginal.
    Given Z and E the outcome ignores T, so the average over T restores
    precisely this marginal of Z. -/
lemma innerEnlarged {Z : Finset ι}
    (hty : Disjoint T Y) (hte : Disjoint T E) (htz : Disjoint T Z)
    (hye : Disjoint Y E) (hyz : Disjoint Y Z) (hze : Disjoint Z E)
    (hn : Disjoint T (ancestors G Z)) (dz : DSep G Z E T)
    (dy : DSep G Y T (Z ∪ E)) (x : ∀ i, V i) :
    innerK M T (Z ∪ Y) E x = K M T (Z ∪ Y) E x := by
  have wt : K M T Z E x = K M ∅ Z ∅ x := by
    have h := dc.rule1 G hG M T Z E ∅ x x (fun _ _ => rfl)
      htz hte (by simp) hze (by simp) (by simp)
      (by simpa using sepDelete dz (cutSub G T))
    rw [union_empty] at h
    exact h.trans (noEffect M dc hG htz.symm hn x)
  have hy := disjoint_union_right.mpr ⟨hyz, hye⟩
  have ht := disjoint_union_right.mpr ⟨htz, hte⟩
  have same := independent M dc hG hty.symm hy ht dy
  have switched := actionObs M dc hG hty.symm hy ht
    (sepDelete dy (show (under G T).Sub G from fun _ => sdiff_subset))
  have obsZ := independent M dc hG hze htz.symm hte.symm dz
  rw [chainDo M T Z Y, wt, switched, same,
    total M (disjoint_empty_right _) htz (disjoint_empty_right _) x, sum_mul]
  unfold innerK
  refine sum_congr rfl fun t _ => ?_
  rw [chain M Z Y, union_left_comm Z T, same, union_comm T E, obsZ, union_empty,
    unchanged M (disjoint_empty_right _) hty ht, mul_assoc]

lemma innerBar (sing : ∃ t, T = {t})
    (hty : Disjoint T Y) (hte : Disjoint T E) (hye : Disjoint Y E)
    (ha : Disjoint (ancestors (under G T) T) (ancestors (under G T) E))
    (d : DSep (bar G T) T Y E) (x : ∀ i, V i) :
    innerK M T Y E x = K M T Y E x := by
  let Z := prior G T
  have hzt : Disjoint Z T := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have hze : Disjoint Z E := Finset.disjoint_of_subset_left sdiff_subset
    (Finset.disjoint_of_subset_right (seed _ _) ha)
  have hp := priorClosed hG sing
  have px : ∀ i ∈ T, G i ⊆ Z := fun i hi => hp i (seed _ _ hi)
  have pz : ∀ i ∈ Z, G i ⊆ Z := fun i hi => hp i (mem_sdiff.mp hi).1
  have hn : Disjoint T (ancestors G Z) := by
    apply Finset.disjoint_of_subset_right _ hzt.symm
    exact fun i hi => ancInd (P := fun j => j ∈ Z) (fun _ h => h)
      (fun j _ hj e => pz j hj e) i hi
  have dy := restoreIncoming hye px pz d
  have dh : Disjoint (Y \ Z) Z := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have v := innerEnlarged M dc hG (Finset.disjoint_of_subset_right sdiff_subset hty)
    hte hzt.symm (Finset.disjoint_of_subset_left sdiff_subset hye) dh hze hn (priorSep ha) dy.symm
  have eq : Z ∪ (Y \ Z) = (Z \ Y) ∪ Y := by
    ext i
    simp only [mem_union, mem_sdiff]
    tauto
  rw [eq] at v
  exact innerMarginal M (Finset.disjoint_of_subset_left sdiff_subset hzt)
    (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
    (Finset.disjoint_of_subset_left sdiff_subset hze) v x

/- In the two cases using bar G T, the copied-treatment average
   gives the conditional outcome law under do(T) for each A,B. -/
lemma mixBar (sing : ∃ t, T = {t})
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (dt : DSep G T B ∅) (hat : DSep (under G T) A T B)
    (d : DSep (bar G T) T Y (A ∪ B)) (x : ∀ i, V i) :
    mix M T Y A B x = K M T Y B x := by
  have db := sepDelete dt (show (under G T).Sub G from fun _ => sdiff_subset)
  have hb := separateAncestors db (by simp)
  have ha := separateAncestors hat.symm hb
  have both : Disjoint (ancestors (under G T) T) (ancestors (under G T) (A ∪ B)) :=
    disjoint_left.mpr fun _ hi =>
      notAncUnion (disjoint_left.mp ha hi) (disjoint_left.mp hb hi)
  have avg := innerBar M dc hG sing hty (disjoint_union_right.mpr ⟨hta, htb⟩)
    (disjoint_union_right.mpr ⟨hya, hyb⟩) both d
  unfold mix
  rw [total M hta.symm hya.symm hab x]
  simp only [actionObs M dc hG hta.symm hab htb hat, avg]

/- Conditional front-door, including the case B = ∅. -/
lemma front (hty : Disjoint T Y) (hta : Disjoint T A) (hya : Disjoint Y A)
    (ht : Disjoint T B) (hy : Disjoint Y B) (ha : Disjoint A B)
    (hat : DSep (under G T) A T B)
    (hmed : Disjoint T (ancestors (bar G A) Y))
    (hay : DSep (under G A) Y A (T ∪ B))
    (htaB : Disjoint T (ancestors G B)) (haaB : Disjoint A (ancestors G B))
    (hwt : ∀ z, K M ∅ T B z = K M ∅ T ∅ z)
    (x : ∀ i, V i) :
    mix M T Y A B x = K M T Y B x := by
  have han := underNoAnc hat ht haaB
  have weight (z : ∀ i, V i) : K M A T B z = K M ∅ T ∅ z := by
    refine Eq.trans ?_ (hwt z)
    simpa only [empty_union] using
      dropAction (X := ∅) M dc hG (by simp) (by simp) (by simp)
        hta ht ha (by simpa using han) (by simpa using haaB) z
  have med (z : ∀ i, V i) : K M T Y (A ∪ B) z = K M A Y B z := by
    rw [exchange M dc hG ht hty hta hya hy ha hay z, union_comm T A]
    exact dropAction M dc hG ha hya.symm hta.symm hty.symm hy ht hmed
      (Finset.disjoint_of_subset_right (ancMono (cutSub G A) Subset.rfl) htaB) z
  unfold mix
  rw [total M hta.symm hya.symm ha x]
  refine sum_congr rfl fun a _ => ?_
  rw [actionObs M dc hG hta.symm ha ht hat, med, total M hta hty ht]
  apply congrArg (fun q : ℝ => K M ∅ A (T ∪ B) (put x A a) * q)
  unfold innerK
  refine sum_congr rfl fun t _ => ?_
  rw [weight, actionObs M dc hG hya (disjoint_union_right.mpr ⟨hty.symm, hy⟩)
    (disjoint_union_right.mpr ⟨hta.symm, ha⟩) hay, union_left_comm A T]

lemma byB (htb : Disjoint T B) (hyb : Disjoint Y B) (hn : Disjoint T (ancestors G B))
    (hm : ∀ z, mix M T Y A B z = K M T Y B z) (x : ∀ i, V i) :
    outer M T Y A B x = K M T Y ∅ x := by
  unfold outer
  rw [total M htb.symm hyb.symm (disjoint_empty_right _) x]
  simp only [noEffect M dc hG htb.symm hn, hm, union_empty]

lemma conditionalFD (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hn : Disjoint A (ancestors G B)) (dt : DSep G T B ∅)
    (hat : DSep (under G T) A T B)
    (hmed : Disjoint T (ancestors (bar G A) Y))
    (hay : DSep (under G A) A Y (B ∪ T)) (x : ∀ i, V i) :
    outer M T Y A B x = K M T Y ∅ x := by
  have htb' := sepNoAnc dt (by simp) (by simp)
  rw [union_comm B T] at hay
  refine byB M dc hG htb hyb htb' ?_ x
  exact front M dc hG hty hta hya htb hyb hab hat hmed hay.symm htb' hn
    (by simpa only [union_empty] using
      (independent (E := ∅) M dc hG htb (by simp) (by simp) dt))

/- When Y is independent of T given A and B, the average over T
   collapses to the outcome factor at its original value of T. -/
lemma adjustment (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (d : DSep G Y T (A ∪ B)) (hn : Disjoint T (ancestors G B))
    (db : DSep (under G T) T Y B) (x : ∀ i, V i) :
    outer M T Y A B x = K M T Y ∅ x := by
  have ht := disjoint_union_right.mpr ⟨hta, htb⟩
  have ci := independent M dc hG hty.symm (disjoint_union_right.mpr ⟨hya, hyb⟩) ht d
  have collapse (z : ∀ i, V i) :
      innerK M T Y (A ∪ B) z = K M ∅ Y (T ∪ (A ∪ B)) z := by
    unfold innerK
    apply average M (disjoint_empty_right _)
    intro t
    rw [ci, ci, unchanged M (disjoint_empty_right _) hty ht]
  refine byB M dc hG htb hyb hn ?_ x
  intro z
  rw [actionObs M dc hG hty.symm hyb htb db.symm,
    total M (disjoint_empty_right _) hya.symm (disjoint_union_right.mpr ⟨hta.symm, hab⟩)]
  simp only [mix, collapse, union_left_comm A T]

/- Both cases with B independent of (A,Y) given T reduce to B empty.
   Decomposition and weak union remove B from the two conditionals. -/
lemma ignoreB (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (d : DSep G B (A ∪ Y) T)
    (fd : ∀ z, mix M T Y A ∅ z = K M T Y ∅ z) (x : ∀ i, V i) :
    outer M T Y A B x = K M T Y ∅ x := by
  have da : DSep G A B T :=
    sepShrink d.symm (fun _ => Subset.rfl) subset_union_left Subset.rfl Subset.rfl
      subset_union_right
  have dy : DSep G Y B (T ∪ A) :=
    sepShrink d.symm (fun _ => Subset.rfl) subset_union_right Subset.rfl subset_union_left
      (union_subset subset_union_right (fun _ h =>
        mem_union_left _ (mem_union_left _ (mem_union_left _ h))))
  have ca := independent M dc hG hab hta.symm htb.symm da
  have cy := independent M dc hG hyb (disjoint_union_right.mpr ⟨hty.symm, hya⟩)
    (disjoint_union_right.mpr ⟨htb.symm, hab.symm⟩) dy
  have forget (z : ∀ i, V i) : mix M T Y A B z = mix M T Y A ∅ z := by
    simp only [mix, union_empty]
    refine sum_congr rfl fun a _ => ?_
    rw [union_comm T B, ca]
    congr 1
    unfold innerK
    refine sum_congr rfl fun t _ => ?_
    rw [union_comm A B, union_left_comm T B, cy]
  unfold outer
  apply average M (disjoint_empty_right _)
  intro b
  rw [forget, fd, unchanged M htb.symm hyb.symm (disjoint_empty_right _)]

omit dc hG

/- The weight on W continues to use the original treatment when the
   outcome is evaluated at the copied treatment. -/
lemma swapInner (hwt : Disjoint W T) (E B Y : Finset ι) (x : ∀ i, V i) :
    ∑ w : ∀ i : ↥W, V i.val, K M ∅ W E (put x W w) *
        innerK M T Y (W ∪ B) (put x W w) =
    ∑ t : ∀ i : ↥T, V i.val, K M ∅ T ∅ (put x T t) *
      ∑ w : ∀ i : ↥W, V i.val, K M ∅ W E (put x W w) *
        K M ∅ Y (W ∪ (T ∪ B)) (put (put x T t) W w) := by
  simp only [innerK, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun w _ => ?_
  rw [put_comm hwt, unchanged M (disjoint_empty_right _) hwt (disjoint_empty_right _),
    union_left_comm T W, mul_left_comm]

include dc hG

lemma eraseGiven (huw : Disjoint U W) (hu : Disjoint U B) (hw : Disjoint W B)
    (he : Disjoint W E) (d : DSep G U W B) (x z : ∀ i, V i) :
    ∑ w : ∀ i : ↥W, V i.val, K M ∅ W E (put x W w) * K M ∅ U (W ∪ B) (put z W w) =
      K M ∅ U B z := by
  apply average M he
  intro w
  rw [independent M dc hG huw hu hw d, unchanged M (disjoint_empty_right _) huw.symm hw]

lemma cancelA (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B) (hty : Disjoint T Y)
    (ha : DSep G T A B ∨ DSep G Y A (T ∪ B))
    (x : ∀ i, V i) : mix M T Y A B x = innerK M T Y B x := by
  unfold mix
  rw [swapInner M hta.symm]
  unfold innerK
  refine sum_congr rfl fun t _ => ?_
  apply congrArg (fun q : ℝ => K M ∅ T ∅ (put x T t) * q)
  have hatb := disjoint_union_right.mpr ⟨hta.symm, hab⟩
  rcases ha with ha | ha
  · have ci := independent M dc hG hta.symm hab htb ha.symm
    rw [total M (disjoint_empty_right _) hya.symm hatb (put x T t)]
    refine sum_congr rfl fun a _ => ?_
    rw [ci, ci, put_comm hta, unchanged M (disjoint_empty_right _) hta htb]
  · exact eraseGiven M dc hG hya (disjoint_union_right.mpr ⟨hty.symm, hyb⟩)
      hatb hatb ha x (put x T t)

lemma cancelBT (hty : Disjoint T Y) (htb : Disjoint T B) (hyb : Disjoint Y B)
    (hb : DSep G T B ∅ ∨ DSep G Y T B ∨ DSep G Y B T)
    (x : ∀ i, V i) :
    ∑ b : ∀ i : ↥B, V i.val, K M ∅ B ∅ (put x B b) * innerK M T Y B (put x B b) =
      K M ∅ Y ∅ x := by
  rcases hb with hb | hb | hb
  · rw [total M (disjoint_empty_right _) hyb.symm (disjoint_empty_right _) x]
    refine sum_congr rfl fun b _ => ?_
    have ci : ∀ z, K M ∅ T B z = K M ∅ T ∅ z := by
      simpa only [union_empty] using
        independent (E := ∅) M dc hG htb (by simp) (by simp) hb
    rw [union_empty, total M (disjoint_empty_right _) hty htb (put x B b)]
    simp only [innerK, ci]
  · rw [total M (disjoint_empty_right _) hyb.symm (disjoint_empty_right _) x, union_empty]
    refine sum_congr rfl fun b _ => ?_
    congr 1
    exact eraseGiven M dc hG hty.symm hyb htb (disjoint_empty_right _) hb
      (put x B b) (put x B b)
  · have swap := swapInner M htb.symm ∅ ∅ Y x
    simp only [union_empty] at swap
    rw [swap, total M (disjoint_empty_right _) hty (disjoint_empty_right _) x, union_empty]
    refine sum_congr rfl fun t _ => ?_
    congr 1
    exact eraseGiven M dc hG hyb hty.symm htb.symm (disjoint_empty_right _) hb x (put x T t)

lemma cancellation (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hn : Disjoint T (ancestors G Y))
    (ha : DSep G T A B ∨ DSep G Y A (B ∪ T))
    (hb : DSep G T B ∅ ∨ DSep G Y T B ∨ DSep G Y B T)
    (x : ∀ i, V i) :
    outer M T Y A B x = K M T Y ∅ x := by
  rw [union_comm B T] at ha
  simp only [outer, cancelA M dc hG hta htb hya hyb hab hty ha,
    noEffect M dc hG hty.symm hn]
  exact cancelBT M dc hG hty htb hyb hb x

/- Pruning. Expand the A factor by the chain rule. Conditional on the
   remaining A and B, the sum over S is exactly the mix in cancelA. -/
lemma removeA (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hts : Disjoint T S) (hys : Disjoint Y S) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (d : DSep G T S (A ∪ B) ∨ DSep G Y S (T ∪ (A ∪ B)))
    (x : ∀ i, V i) : flat M T Y (A ∪ S) B x = flat M T Y A B x := by
  have hs := disjoint_union_right.mpr ⟨hsa, hsb⟩
  have hstb := disjoint_union_right.mpr ⟨hts.symm, hsb⟩
  have cancel := cancelA M dc hG hts (disjoint_union_right.mpr ⟨hta, htb⟩)
    hys (disjoint_union_right.mpr ⟨hya, hyb⟩) hs hty d
  unfold flat
  rw [show A ∪ S ∪ B = S ∪ (A ∪ B) by rw [union_comm A S, union_assoc],
    off_union hs]
  refine sum_congr rfl fun z _ => ?_
  rw [block, ← cancel z]
  unfold mix
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [chain M A S, union_left_comm A T,
    unchanged M (disjoint_empty_right _) hsa hstb,
    unchanged M (disjoint_empty_right _) hsb (disjoint_empty_right _)]
  ring

/- When S is independent of T given B, it can move from B to A. -/
lemma transfer (htb : Disjoint T B) (hts : Disjoint T S) (hsb : Disjoint S B)
    (d : DSep G T S B) (A Y : Finset ι) (x : ∀ i, V i) :
    flat M T Y A (B ∪ S) x = flat M T Y (A ∪ S) B x := by
  have ci := independent M dc hG hts.symm hsb htb d.symm
  unfold flat
  rw [show A ∪ S ∪ B = A ∪ (B ∪ S) by rw [union_assoc, union_comm S B]]
  refine sum_congr rfl fun z _ => ?_
  have eq : T ∪ (B ∪ S) = S ∪ (T ∪ B) := by rw [union_comm B S, union_left_comm]
  rw [chain M B S, union_empty, eq, union_comm A S, chain M S A, ci]
  ring

/- If neither the A factor nor the outcome factor needs S, its only
   remaining factor is its conditional given B, which sums to one. -/
lemma forgetB (hty : Disjoint T Y) (hta : Disjoint T A)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hts : Disjoint T S) (hys : Disjoint Y S) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (da : DSep G A S (T ∪ B)) (dy : DSep G Y S (T ∪ (A ∪ B)))
    (x : ∀ i, V i) : flat M T Y A (B ∪ S) x = flat M T Y A B x := by
  have hs := disjoint_union_right.mpr ⟨hsa, hsb⟩
  have hstb := disjoint_union_right.mpr ⟨hts.symm, hsb⟩
  have hstab := disjoint_union_right.mpr ⟨hts.symm, hs⟩
  have ca := independent M dc hG hsa.symm (disjoint_union_right.mpr ⟨hta.symm, hab⟩)
    hstb da
  have cy := independent M dc hG hys
    (disjoint_union_right.mpr ⟨hty.symm, disjoint_union_right.mpr ⟨hya, hyb⟩⟩) hstab dy
  have forget (z : ∀ i, V i) (s : ∀ i : ↥S, V i.val) :
      innerK M T Y (S ∪ (A ∪ B)) (put z S s) = innerK M T Y (A ∪ B) z := by
    unfold innerK
    refine sum_congr rfl fun t _ => ?_
    rw [put_comm hts.symm, union_left_comm T S, cy,
      unchanged M (disjoint_empty_right _) hts.symm (disjoint_empty_right _),
      unchanged M (disjoint_empty_right _) hys.symm hstab]
  unfold flat
  rw [show A ∪ (B ∪ S) = S ∪ (A ∪ B) by rw [union_comm B S, union_left_comm],
    off_union hs]
  refine sum_congr rfl fun z _ => ?_
  rw [block]
  have avg := average M hsb z (fun _ =>
    K M ∅ A (T ∪ B) z * (K M ∅ B ∅ z * innerK M T Y (A ∪ B) z)) _ (fun _ => rfl)
  refine Eq.trans ?_ avg
  refine sum_congr rfl fun s _ => ?_
  rw [chain M B S, union_empty, union_comm B S, union_left_comm T S, ca, forget,
    unchanged M (disjoint_empty_right _) hsa hstb,
    unchanged M (disjoint_empty_right _) hsb (disjoint_empty_right _)]
  ring

lemma removeB (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hts : Disjoint T S) (hys : Disjoint Y S) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (d : (DSep G A S (T ∪ B) ∧ DSep G Y S (T ∪ (A ∪ B))) ∨
         (DSep G T S (A ∪ B) ∧ DSep G T S B) ∨
         (DSep G T S B ∧ DSep G Y S (T ∪ (A ∪ B))))
    (x : ∀ i, V i) : flat M T Y A (B ∪ S) x = flat M T Y A B x := by
  rcases d with ⟨da, dy⟩ | d
  · exact forgetB M dc hG hty hta hya hyb hab hts hys hsa hsb da dy x
  have h : DSep G T S B ∧ (DSep G T S (A ∪ B) ∨ DSep G Y S (T ∪ (A ∪ B))) := by
    rcases d with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨h₂, Or.inl h₁⟩
    · exact ⟨h₁, Or.inr h₂⟩
  rw [transfer M dc hG htb hts hsb h.1]
  exact removeA M dc hG hty hta htb hya hyb hts hys hsa hsb h.2 x

omit dc hG

omit [Fintype ι] [DecidableEq ι] in
lemma noMeet (U W : Finset ι) : (¬ ∃ i ∈ U, i ∈ W) ↔ Disjoint U W := by
  simp only [disjoint_left, not_exists, not_and]

include dc hG

lemma baseValue (R : Fin 4 → Finset ι) (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (sing : ∃ t, R 0 = {t})
    (hc : C.HoldsSets G R) (x : ∀ i, V i) :
    flat M (R 0) (R 1) (R 2) (R 3) x = K M (R 0) (R 1) ∅ x := by
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty, noMeet] at hc
  have hty := hr 0 1 (by decide)
  have hta := hr 0 2 (by decide)
  have htb := hr 0 3 (by decide)
  have hya := hr 1 2 (by decide)
  have hyb := hr 1 3 (by decide)
  have hab := hr 2 3 (by decide)
  rw [flat_outer M hab]
  rcases hc with ⟨hn, ha, hb⟩ | ⟨d, hn, db⟩ | ⟨hn, dt, hat, hm, hay⟩ | ⟨d, hat, hm, hay⟩ |
    ⟨dt, hat, d⟩ | ⟨db, hat, d⟩
  · exact cancellation M dc hG hty hta htb hya hyb hab hn ha hb x
  · exact adjustment M dc hG hty hta htb hya hyb hab d hn db x
  · exact conditionalFD M dc hG hty hta htb hya hyb hab hn dt hat hm hay x
  · refine ignoreB M dc hG hty hta htb hya hyb hab d ?_ x
    exact front (B := ∅) M dc hG hty hta hya (by simp) (by simp) (by simp)
      hat hm (by simpa using hay.symm) (by simp) (by simp) (fun _ => rfl)
  · exact byB M dc hG htb hyb (sepNoAnc dt (by simp) (by simp))
      (mixBar M dc hG sing hty hta htb hya hyb hab dt hat d) x
  · refine ignoreB M dc hG hty hta htb hya hyb hab db ?_ x
    have empty : DSep G (R 0) ∅ ∅ := by
      apply sepPartition (fun _ => True)
      · simp
      · simp
      · simp
    exact mixBar (B := ∅) M dc hG sing hty hta (by simp) hya (by simp) (by simp)
      empty hat (by simpa using d)

omit dc hG

omit [Fintype ι] in
lemma smaller (R : Fin 4 → Finset ι) (i : Fin 2) (v : ι) (j : Fin 4) :
    remove R i v j ⊆ R j := by
  by_cases e : j = i.succ.succ
  · subst j
    simp [remove]
  · simp [remove, e]

omit [Fintype ι] in
lemma stillDisjoint (R : Fin 4 → Finset ι) (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (i : Fin 2) (v : ι) : ∀ j k, j ≠ k → Disjoint (remove R i v j) (remove R i v k) :=
  fun j k hjk => Finset.disjoint_of_subset_left (smaller R i v j)
    (Finset.disjoint_of_subset_right (smaller R i v k) (hr j k hjk))

omit [Fintype ι] in
lemma apart (R : Fin 4 → Finset ι) (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (i : Fin 2) (v : ι) (hv : v ∈ R i.succ.succ) (j : Fin 4) :
    Disjoint {v} (remove R i v j) := by
  by_cases e : j = i.succ.succ
  · subst j
    simp [remove]
  · exact Finset.disjoint_of_subset_right (smaller R i v j)
      (disjoint_singleton_left.mpr (disjoint_left.mp (hr _ _ (Ne.symm e)) hv))

include dc hG

lemma stepValue (R : Fin 4 → Finset ι) (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (i : Fin 2) (v : ι) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (x : ∀ i, V i) :
    flat M (R 0) (R 1) (R 2) (R 3) x =
      flat M (remove R i v 0) (remove R i v 1) (remove R i v 2) (remove R i v 3) x := by
  have hp := stillDisjoint R hr i v
  have hs := apart R hr i v hv
  have restore : remove R i v i.succ.succ ∪ {v} = R i.succ.succ := by
    rw [remove, Function.update_self, sdiff_union_of_subset (singleton_subset_iff.mpr hv)]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty] at hd
    change remove R (0 : Fin 2) v 2 ∪ {v} = R 2 at restore
    rw [← restore]
    exact removeA M dc hG (hp 0 1 (by decide)) (hp 0 2 (by decide)) (hp 0 3 (by decide))
      (hp 1 2 (by decide)) (hp 1 3 (by decide))
      (hs 0).symm (hs 1).symm (hs 2) (hs 3) hd x
  · simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
      roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    change remove R (1 : Fin 2) v 3 ∪ {v} = R 3 at restore
    rw [← restore]
    exact removeB M dc hG (hp 0 1 (by decide)) (hp 0 2 (by decide)) (hp 0 3 (by decide))
      (hp 1 2 (by decide)) (hp 1 3 (by decide)) (hp 2 3 (by decide))
      (hs 0).symm (hs 1).symm (hs 2) (hs 3) hd x

omit dc hG [Fintype ι] in
lemma removeTY (R : Fin 4 → Finset ι) (i : Fin 2) (v : ι) :
    remove R i v 0 = R 0 ∧ remove R i v 1 = R 1 := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> exact ⟨rfl, rfl⟩

lemma prunedValue (R : Fin 4 → Finset ι) (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (sing : ∃ t, R 0 = {t})
    (hc : Crit.Pruned C D G R) (x : ∀ i, V i) :
    flat M (R 0) (R 1) (R 2) (R 3) x = K M (R 0) (R 1) ∅ x := by
  induction hc with
  | base R hc => exact baseValue M dc hG R hr sing hc x
  | step R i v hv hd _ ih =>
    obtain ⟨ht, hy⟩ := removeTY R i v
    rw [stepValue M dc hG R hr i v hv hd x,
      ih (stillDisjoint R hr i v) (by rw [ht]; exact sing), ht, hy]

end Probabilities

section Regrouping

variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)

lemma disjointFour (Q : Fin 4 → Finset (Fin n))
    (h01 : Disjoint (Q 0) (Q 1)) (h02 : Disjoint (Q 0) (Q 2))
    (h03 : Disjoint (Q 0) (Q 3)) (h12 : Disjoint (Q 1) (Q 2))
    (h13 : Disjoint (Q 1) (Q 3)) (h23 : Disjoint (Q 2) (Q 3)) :
    ∀ i j, i ≠ j → Disjoint (Q i) (Q j) := by
  have cases4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  intro i j hij
  rcases cases4 i with rfl | rfl | rfl | rfl <;>
    rcases cases4 j with rfl | rfl | rfl | rfl <;>
    first | exact (hij rfl).elim | assumption | exact Disjoint.symm (by assumption)

include dc hG

/-- Under W_1 the chain rule moves S from A to B. The smaller criterion
    can then be applied to the disjoint roles T, Y, A ∖ S, B ∪ S. -/
lemma viaValue (R : Fin 4 → Finset (Fin n))
    (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (sing : ∃ t, R 0 = {t})
    (hc : GraphCond.via 0 W_1 ![[0], [1], [2], [3, 4]] (C_1.pruned D_1) n G R)
    (x : ∀ i, V i) :
    flat M (R 0) (R 1) (R 2) (R 3) x = K M (R 0) (R 1) ∅ x := by
  obtain ⟨S, hs, hw, hp⟩ := hc
  change S ⊆ R 2 at hs
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  change DSep G (R 0) S (R 3) at hw
  let P := isolateSet R (0 : Fin 2) S
  let Q : Fin 4 → Finset (Fin n) := regroup ![[0], [1], [2], [3, 4]] P
  change Crit.Pruned C D G Q at hp
  have one (i : Fin 5) : roleUnion P [i] = P i := by
    simp only [roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty]
  have two (i j : Fin 5) : roleUnion P [i, j] = P i ∪ P j := by
    simp only [roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty]
  have q0 : Q 0 = R 0 := one 0
  have q1 : Q 1 = R 1 := one 1
  have q2 : Q 2 = R 2 \ S := one 2
  have q3 : Q 3 = R 3 ∪ S := two 3 4
  have hta := hr 0 2 (by decide)
  have htb := hr 0 3 (by decide)
  have hya := hr 1 2 (by decide)
  have hab := hr 2 3 (by decide)
  have hts := Finset.disjoint_of_subset_right hs hta
  have hsb := Finset.disjoint_of_subset_left hs hab
  have hq : ∀ i j, i ≠ j → Disjoint (Q i) (Q j) := by
    apply disjointFour
    all_goals simp only [q0, q1, q2, q3]
    · exact hr 0 1 (by decide)
    · exact Finset.disjoint_of_subset_right sdiff_subset hta
    · exact disjoint_union_right.mpr ⟨htb, hts⟩
    · exact Finset.disjoint_of_subset_right sdiff_subset hya
    · exact disjoint_union_right.mpr ⟨hr 1 3 (by decide), Finset.disjoint_of_subset_right hs hya⟩
    · exact disjoint_union_right.mpr ⟨Finset.disjoint_of_subset_left sdiff_subset hab,
        disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2⟩
  have result := prunedValue M dc hG Q hq (by rw [q0]; exact sing) hp x
  rw [q0, q1, q2, q3, transfer M dc hG htb hts hsb hw, sdiff_union_of_subset hs] at result
  exact result

lemma fullValue (R : Fin 4 → Finset (Fin n))
    (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (sing : ∃ t, R 0 = {t})
    (hc : H n G R) (x : ∀ i, V i) :
    flat M (R 0) (R 1) (R 2) (R 3) x = K M (R 0) (R 1) ∅ x := by
  unfold H at hc
  induction hc with
  | base R hc =>
    rcases hc with h | h
    · exact baseValue M dc hG R hr sing h x
    · exact viaValue M dc hG R hr sing h x
  | step R i v hv hd _ ih =>
    obtain ⟨ht, hy⟩ := removeTY R i v
    rw [stepValue M dc hG R hr i v hv hd x,
      ih (stillDisjoint R hr i v) (by rw [ht]; exact sing), ht, hy]

end Regrouping

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hr hc card M x
  rw [evalF, fullValue M (dc n card) hG R hr.disjoint ⟨t, hr.treatment⟩ hc,
    hr.treatment, hr.outcome, M.effect_eq_cond hG]
  rfl



end Aux20

namespace Aux06

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) P(y | a)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.prob 1 {2}))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[under T])) ∨ ((T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ (T ∈ An(B) in G) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [0] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [2] [0] [3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], [0]⟩ [2] [0] []))))))))

/-- When a variable `C` may be removed, from A: (({Y} ⊥ {C} | {A} in G) ∨ ({C} ⊥ {T, B} | {A} in G)); from B: (({T} ⊥ {C} | {B} in G) ∨ ({A} ⊥ {C} | {B, T} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2]) (.dsep ⟨[], []⟩ [4] [0, 3] [2])), (.or (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [3, 0]))]
section GraphLemmas

variable {ι : Type*}

theorem iterate_subset {f g : Finset ι → Finset ι}
    (h : ∀ ⦃U W⦄, U ⊆ W → f U ⊆ g W)
    {U W : Finset ι} (hUW : U ⊆ W) (k : ℕ) :
    f^[k] U ⊆ g^[k] W := by
  induction k with
  | zero => exact hUW
  | succ k ih => simpa only [Function.iterate_succ_apply'] using h ih

theorem iterate_stays {f : Finset ι → Finset ι} {S U : Finset ι}
    (h : ∀ ⦃R⦄, R ⊆ U → f R ⊆ U) (hS : S ⊆ U) (k : ℕ) :
    f^[k] S ⊆ U := by
  induction k with
  | zero => exact hS
  | succ k ih => simpa only [Function.iterate_succ_apply'] using h ih

variable [Fintype ι] [DecidableEq ι]

theorem addParents_subset {G H : Graph ι} (hGH : G.Sub H)
    {U W : Finset ι} (hUW : U ⊆ W) : addParents G U ⊆ addParents H W := by
  intro j hj
  simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hj ⊢
  rcases hj with hj | ⟨i, hi, hji⟩
  · exact Or.inl (hUW hj)
  · exact Or.inr ⟨i, hUW hi, hGH i hji⟩

theorem neighbours_subset {G H : Graph ι} (hGH : G.Sub H)
    {U W Z R Q : Finset ι} (hUW : U ⊆ W) (hRQ : R ⊆ Q) :
    addNeighbours G U Z R ⊆ addNeighbours H W Z Q := by
  intro j hj
  simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj ⊢
  rcases hj with hj | ⟨hjZ, i, hiR, hi, hj, hEdge⟩
  · exact Or.inl (hRQ hj)
  refine Or.inr ⟨hjZ, i, hRQ hiR, hUW hi, hUW hj, ?_⟩
  rcases hEdge with hjG | hiG | ⟨c, hc, hic, hjc⟩
  · exact Or.inl (hGH i hjG)
  · exact Or.inr (Or.inl (hGH j hiG))
  · exact Or.inr (Or.inr ⟨c, hUW hc, hGH c hic, hGH c hjc⟩)

theorem dsep_of_sub {G H : Graph ι} (hGH : G.Sub H)
    {X Y Z : Finset ι} (hsep : DSep H X Y Z) : DSep G X Y Z := by
  have dir {U W : Finset ι} (hd : DSepDir H U W Z) : DSepDir G U W Z := by
    have hAnc : ancestors G (U ∪ W ∪ Z) ⊆ ancestors H (U ∪ W ∪ Z) :=
      iterate_subset (fun _ _ h => addParents_subset hGH h) Subset.rfl _
    exact Finset.disjoint_of_subset_left
      (iterate_subset (fun _ _ h => neighbours_subset hGH hAnc h) Subset.rfl _) hd
  exact ⟨dir hsep.1, dir hsep.2⟩

theorem addParents_ancestors (G : Graph ι) (S : Finset ι) :
    addParents G (ancestors G S) = ancestors G S := by
  let f := addParents G
  have step (k : ℕ) : f^[k] S ⊆ f^[k + 1] S := by
    rw [Function.iterate_succ_apply']
    exact subset_union_left
  change f (f^[Fintype.card ι] S) = f^[Fintype.card ι] S
  by_contra h
  -- If the closure still grows at the cardinality bound, every earlier step was strict.
  have strict (k : ℕ) (hk : k ≤ Fintype.card ι) : f^[k] S ⊂ f^[k + 1] S := by
    apply ssubset_of_subset_of_ne (step k)
    intro he
    have hFix : f (f^[k] S) = f^[k] S := by
      rw [← Function.iterate_succ_apply' f k S]
      exact he.symm
    apply h
    have hStable : f^[Fintype.card ι] S = f^[k] S := by
      rw [← Nat.sub_add_cancel hk, Function.iterate_add_apply, Function.iterate_fixed hFix]
    rwa [hStable]
  have size (k : ℕ) (hk : k ≤ Fintype.card ι + 1) : k ≤ (f^[k] S).card := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hl := Finset.card_lt_card (strict k (by omega))
      have hp := ih (by omega)
      omega
  have hl := size (Fintype.card ι + 1) le_rfl
  have hu := Finset.card_le_univ (f^[Fintype.card ι + 1] S)
  omega

theorem seed_subset_ancestors (G : Graph ι) (S : Finset ι) :
    S ⊆ ancestors G S := by
  have grow (k : ℕ) : S ⊆ (addParents G)^[k] S := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans subset_union_left
  exact grow _

theorem parent_mem_ancestors {G : Graph ι} {S : Finset ι} {i j : ι}
    (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S := by
  rw [← addParents_ancestors G S]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

theorem dsep_bar_of_not_ancestor {G : Graph ι} {t : ι} {S : Finset ι}
    (ht : t ∉ ancestors G S) : DSep (bar G {t}) S {t} ∅ := by
  let H := bar G {t}
  let U := ancestors G S
  let A := ancestors H (S ∪ {t} ∪ ∅)
  have hs : S ⊆ U := seed_subset_ancestors G S
  -- The mutilated ancestral graph can only contain the ancestors of S and the root t.
  have hA : A ⊆ insert t U := by
    apply iterate_stays
    · intro R hR j hj
      simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hj
      rcases hj with hj | ⟨i, hi, hji⟩
      · exact hR hj
      have hit : i ≠ t := by
        intro e
        subst i
        simp [H, bar] at hji
      have hiU := (mem_insert.mp (hR hi)).resolve_left hit
      exact mem_insert_of_mem (parent_mem_ancestors hiU (by simpa [H, bar, hit] using hji))
    · exact union_subset (union_subset (hs.trans (subset_insert _ _))
        (singleton_subset_iff.mpr (mem_insert_self t U))) (empty_subset _)
  have noParents : H t = ∅ := by simp [H, bar]
  have noChild {i : ι} (hi : i ∈ A) : t ∉ H i := by
    rcases mem_insert.mp (hA hi) with rfl | hiU
    · simp [noParents]
    · intro hti
      have hit : i ≠ t := fun e => ht (e ▸ hiU)
      exact ht (parent_mem_ancestors hiU (by simpa [H, bar, hit] using hti))
  have isolated (i : ι) : ¬ moralAdj H A t i := by
    rintro ⟨_, hi, hti | hit | ⟨c, hc, htc, _⟩⟩
    · simp [noParents] at hti
    · exact noChild hi hit
    · exact noChild hc htc
  have isolated' (i : ι) : ¬ moralAdj H A i t := by
    rintro ⟨hi, _, hit | hti | ⟨c, hc, _, htc⟩⟩
    · exact noChild hi hit
    · simp [noParents] at hti
    · exact noChild hc htc
  have hts : t ∉ S := fun h => ht (hs h)
  have forward : (addNeighbours H A ∅)^[Fintype.card ι] S ⊆ univ.erase t := by
    apply iterate_stays _ (fun i hi => mem_erase.mpr ⟨by rintro rfl; exact hts hi, mem_univ _⟩)
    intro R hR j hj
    simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj
    rcases hj with hj | ⟨_, i, _, hij⟩
    · exact hR hj
    · refine mem_erase.mpr ⟨?_, mem_univ _⟩
      rintro rfl
      exact isolated' i hij
  have backward : (addNeighbours H A ∅)^[Fintype.card ι] {t} ⊆ {t} := by
    apply iterate_stays _ Subset.rfl
    intro R hR j hj
    simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj
    rcases hj with hj | ⟨_, i, hi, hij⟩
    · exact hR hj
    · have e := mem_singleton.mp (hR hi)
      subst i
      exact (isolated j hij).elim
  constructor
  · unfold DSepDir
    simp only [sdiff_empty]
    exact Finset.disjoint_of_subset_left forward (by simp)
  · unfold DSepDir
    simp only [sdiff_empty, union_comm ({t} : Finset ι) S]
    exact Finset.disjoint_of_subset_left backward (by simp [hts])

end GraphLemmas

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

/- Splitting a sum and marginalizing a block of variables. -/
theorem sum_blocks {S L : Finset ι} (hd : Disjoint S L)
    (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off (S ∪ L) x, f z = ∑ z ∈ off S x, ∑ w ∈ off L z, f w := by
  induction L using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i L hi ih =>
    obtain ⟨hiS, hSL⟩ := disjoint_insert_right.mp hd
    rw [union_insert, sum_off_insert (by simp [hiS, hi]), ih hSL]
    exact sum_congr rfl fun z _ => (sum_off_insert hi z f).symm

theorem sum_block_marg (f : (∀ j, V j) → ℝ) {S U : Finset ι}
    (hd : Disjoint S U) (x : ∀ j, V j) :
    ∑ z ∈ off S x, marg f (S ∪ U) z = marg f U x := by
  induction S using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hiU, hSU⟩ := disjoint_insert_left.mp hd
    rw [insert_union, sum_off_insert hi]
    have hn : i ∉ S ∪ U := by simp [hi, hiU]
    simp only [sum_marg_insert f hn]
    exact ih hSU

theorem agree_off {S U : Finset ι} {x z : ∀ j, V j}
    (hz : z ∈ off S x) (hd : Disjoint S U) : ∀ i ∈ U, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_left.mp hd.symm hi)

variable (M : Model G V)

/-- Conditional of a block under an intervention at the current assignment. -/
def p (X U W : Finset ι) (z : ∀ j, V j) : ℝ :=
  cond (M.doJoint X z) U W z

theorem p_off {X U W S : Finset ι} {x z : ∀ j, V j}
    (hz : z ∈ off S x) (hX : Disjoint S X) (hU : Disjoint S U) (hW : Disjoint S W) :
    p M X U W z = p M X U W x := by
  unfold p
  rw [M.doJoint_congr X (agree_off hz hX)]
  exact cond_congr _ _ _ (agree_off hz (disjoint_union_right.mpr ⟨hU, hW⟩))

theorem p_chain (X U S W : Finset ι) (z : ∀ j, V j) :
    p M X (U ∪ S) W z = p M X S W z * p M X U (S ∪ W) z := by
  unfold p cond
  rw [union_assoc, div_mul_div_comm, mul_comm (marg _ W z),
    mul_div_mul_left _ _ (M.marg_doJoint_pos X (S ∪ W) z).ne']

theorem p_sum {S X U W : Finset ι} (hX : Disjoint S X)
    (hU : Disjoint S U) (hW : Disjoint S W) (x : ∀ j, V j) :
    ∑ z ∈ off S x, p M X (S ∪ U) W z = p M X U W x := by
  unfold p cond
  rw [union_assoc, ← sum_block_marg (M.doJoint X x)
    (disjoint_union_right.mpr ⟨hU, hW⟩) x, Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [M.doJoint_congr X (agree_off hz hX), marg_congr _ W (agree_off hz hW)]

theorem p_total {S X U W : Finset ι} (hX : Disjoint S X)
    (hU : Disjoint S U) (hW : Disjoint S W) (x : ∀ j, V j) :
    ∑ z ∈ off S x, p M X S W z * p M X U (S ∪ W) z = p M X U W x := by
  simp only [← p_chain, union_comm U S]
  exact p_sum M hX hU hW x

theorem p_one {S W : Finset ι} (hW : Disjoint S W) (x : ∀ j, V j) :
    ∑ z ∈ off S x, p M ∅ S W z = 1 := by
  have h := p_sum M (X := ∅) (U := ∅) (by simp) (by simp) hW x
  rw [union_empty] at h
  rw [h]
  unfold p cond
  rw [empty_union, div_self (M.marg_doJoint_pos ∅ W x).ne']

variable (dc : DoCalculus ι V) (hG : Acyclic G)

section Rules
include dc hG

theorem obs {U Z W : Finset ι} (hu : Disjoint U Z) (hw : Disjoint U W)
    (hz : Disjoint Z W) (hs : DSep G U Z W) (x : ∀ j, V j) :
    p M ∅ U (Z ∪ W) x = p M ∅ U W x :=
  dc.rule1 G hG M ∅ U Z W x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hu hw hz (by simpa using hs)

theorem exch {U T W : Finset ι} (hu : Disjoint U T) (hw : Disjoint U W)
    (ht : Disjoint T W) (hs : DSep (under G T) U T W) (x : ∀ j, V j) :
    p M ∅ U (T ∪ W) x = p M T U W x := by
  have h := dc.rule2 G hG M ∅ U T W x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hu hw ht (by simpa using hs)
  rw [empty_union] at h
  exact h

theorem drop_do {U : Finset ι} {t : ι} (hu : Disjoint U {t})
    (ht : t ∉ ancestors G U) (x : ∀ j, V j) :
    p M {t} U ∅ x = p M ∅ U ∅ x := by
  have h := dc.rule3 G hG M ∅ U {t} ∅ x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hu (by simp) (by simp)
    (by simpa using dsep_bar_of_not_ancestor ht)
  rw [empty_union] at h
  exact h

end Rules

theorem p_average {S X U : Finset ι} (hX : Disjoint S X)
    (hU : Disjoint S U) (x : ∀ j, V j) :
    ∑ z ∈ off S x, p M X S ∅ z * p M X U S z = p M X U ∅ x := by
  simpa only [union_empty] using p_total M hX hU (W := ∅) (by simp) x

def mix (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, p M ∅ A (T ∪ B) z * (p M ∅ B ∅ z * p M ∅ Y A z)

/-- If the outcome factor is constant in A, sum out A first, then B. -/
theorem mix_constant {T Y A B : Finset ι}
    (hat : Disjoint A T) (hay : Disjoint A Y) (hby : Disjoint B Y)
    (hab : Disjoint A B) (hy : ∀ z, p M ∅ Y A z = p M ∅ Y ∅ z)
    (x : ∀ j, V j) :
    mix M T Y A B x = p M ∅ Y ∅ x := by
  unfold mix
  rw [union_comm A B, sum_blocks hab.symm]
  calc
    _ = ∑ z ∈ off B x, p M ∅ B ∅ z * p M ∅ Y ∅ x := by
      refine sum_congr rfl fun z hz => ?_
      have hn := p_one M (disjoint_union_right.mpr ⟨hat, hab⟩) z
      rw [← one_mul (p M ∅ B ∅ z * _), ← hn, Finset.sum_mul]
      refine sum_congr rfl fun w hw => ?_
      rw [hy, p_off M hw (by simp) hab (by simp),
        p_off M hw (by simp) hay (by simp), p_off M hz (by simp) hby (by simp)]
    _ = _ := by rw [← Finset.sum_mul, p_one M (by simp), one_mul]

/-- First sum out B to recover the distribution of A, then average over A. -/
theorem mix_reduce {T Y A B X : Finset ι}
    (hax : Disjoint A X) (hay : Disjoint A Y) (hby : Disjoint B Y)
    (hab : Disjoint A B)
    (ha : ∀ z, ∑ w ∈ off B z, p M ∅ B ∅ w * p M ∅ A (T ∪ B) w = p M X A ∅ z)
    (hy : ∀ z, p M ∅ Y A z = p M X Y A z)
    (x : ∀ j, V j) :
    mix M T Y A B x = p M X Y ∅ x := by
  unfold mix
  rw [sum_blocks hab, ← p_average M hax hay x]
  refine sum_congr rfl fun z _ => ?_
  rw [← ha z, ← hy z, Finset.sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [p_off M hw (by simp) hby hab.symm]
  ring

section Base
include dc hG

theorem base_cases {t y : ι} {A B : Finset ι}
    (hty : Disjoint ({t} : Finset ι) {y}) (hat : Disjoint A {t}) (hbt : Disjoint B {t})
    (hay : Disjoint A {y}) (hby : Disjoint B {y}) (hab : Disjoint A B)
    (hc :
      (t ∉ ancestors G {y} ∧ DSep G A {y} ∅) ∨
      (t ∉ ancestors G {y} ∧ DSep G A {t} B) ∨
      (t ∈ ancestors G {y} ∧ DSep G {y} {t} A ∧ t ∉ ancestors G B ∧
        DSep (under G {t}) A {t} B) ∨
      (t ∈ ancestors G {y} ∧ DSep G {y} {t} A ∧ t ∈ ancestors G B ∧
        DSep G A B {t} ∧ DSep (under G {t}) A {t} ∅))
    (x : ∀ j, V j) :
    mix M {t} {y} A B x = M.effect t y x := by
  rw [M.effect_eq_cond hG]
  change _ = p M {t} {y} ∅ x
  have outcome (hs : DSep G {y} {t} A) (z : ∀ j, V j) :
      p M ∅ {y} A z = p M {t} {y} A z :=
    (obs M dc hG hty.symm hay.symm hat.symm hs z).symm.trans
      (exch M dc hG hty.symm hay.symm hat.symm
        (dsep_of_sub (fun _ => sdiff_subset) hs) z)
  rcases hc with ⟨hn, hs⟩ | ⟨hn, hs⟩ | ⟨_, hy, hn, hs⟩ | ⟨_, hy, _, hs, ha⟩
  · rw [drop_do M dc hG hty.symm hn]
    apply mix_constant M hat hay hby hab _ x
    intro z
    simpa only [union_empty] using
      obs M dc hG hay.symm (by simp) (by simp) hs.symm z
  · rw [drop_do M dc hG hty.symm hn]
    refine mix_reduce M (by simp) hay hby hab ?_ (fun _ => rfl) x
    intro z
    simp only [obs M dc hG hat hab hbt.symm hs]
    exact p_average M (by simp) hab.symm z
  · refine mix_reduce M hat hay hby hab ?_ (outcome hy) x
    intro z
    simp only [exch M dc hG hat hab hbt.symm hs, ← drop_do M dc hG hbt hn]
    exact p_average M hbt hab.symm z
  · refine mix_reduce M hat hay hby hab ?_ (outcome hy) x
    intro z
    have e (w : ∀ j, V j) : p M ∅ A ({t} ∪ B) w = p M {t} A ∅ w := by
      rw [union_comm, obs M dc hG hab hat hbt hs]
      simpa only [union_empty] using exch M dc hG hat (by simp) (by simp) ha w
    simp only [e]
    calc
      _ = ∑ w ∈ off B z, p M ∅ B ∅ w * p M {t} A ∅ z := by
        refine sum_congr rfl fun w hw => ?_
        rw [p_off M hw hbt hab.symm (by simp)]
      _ = _ := by rw [← Finset.sum_mul, p_one M (by simp), one_mul]

end Base

section Removal
include dc hG

/-- Removing L from the first summed role. The two alternatives respectively
make the outcome constant in L, or give the right weights to average it. -/
theorem pruneA {T Y A B L : Finset ι}
    (hlt : Disjoint L T) (hly : Disjoint L Y)
    (hla : Disjoint L A) (hlb : Disjoint L B)
    (hat : Disjoint A T) (hay : Disjoint A Y) (hab : Disjoint A B)
    (hs : DSep G Y L A ∨ DSep G L (T ∪ B) A)
    (x : ∀ j, V j) :
    mix M T Y (L ∪ A) B x = mix M T Y A B x := by
  have hltb := disjoint_union_right.mpr ⟨hlt, hlb⟩
  have avg (z : ∀ j, V j) :
      ∑ w ∈ off L z, p M ∅ L (A ∪ (T ∪ B)) w * p M ∅ Y (L ∪ A) w =
        p M ∅ Y A z := by
    rcases hs with hy | hl
    · simp only [obs M dc hG hly.symm hay.symm hla hy]
      calc
        _ = ∑ w ∈ off L z, p M ∅ L (A ∪ (T ∪ B)) w * p M ∅ Y A z := by
          refine sum_congr rfl fun w hw => ?_
          rw [p_off M hw (by simp) hly hla]
        _ = _ := by
          rw [← Finset.sum_mul, p_one M (disjoint_union_right.mpr ⟨hla, hltb⟩), one_mul]
    · have htba := disjoint_union_left.mpr ⟨hat.symm, hab.symm⟩
      simp only [union_comm A (T ∪ B), obs M dc hG hltb hla htba hl]
      exact p_total M (by simp) hly hla z
  unfold mix
  rw [union_assoc, union_comm L (A ∪ B),
    sum_blocks (disjoint_union_left.mpr ⟨hla.symm, hlb.symm⟩)]
  refine sum_congr rfl fun z _ => ?_
  rw [← avg z, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [p_chain M ∅ L A (T ∪ B), p_off M hw (by simp) hla hltb,
    p_off M hw (by simp) hlb (by simp)]
  ring

/-- Removing L from the second summed role. Either conditioning on T
preserves the weights of L, or L drops out of the conditional of A. -/
theorem pruneB {T Y A B L : Finset ι}
    (hlt : Disjoint L T) (hly : Disjoint L Y)
    (hla : Disjoint L A) (hlb : Disjoint L B)
    (hat : Disjoint A T) (hbt : Disjoint B T) (hab : Disjoint A B)
    (hs : DSep G T L B ∨ DSep G A L (B ∪ T))
    (x : ∀ j, V j) :
    mix M T Y A (L ∪ B) x = mix M T Y A B x := by
  have hltb := disjoint_union_right.mpr ⟨hlt, hlb⟩
  have avg (z : ∀ j, V j) :
      ∑ w ∈ off L z, p M ∅ L B w * p M ∅ A (L ∪ (T ∪ B)) w =
        p M ∅ A (T ∪ B) z := by
    rcases hs with ht | ha
    · simp only [← obs M dc hG hlt hlb hbt.symm ht.symm]
      exact p_total M (by simp) hla hltb z
    · rw [union_comm B T] at ha
      simp only [obs M dc hG hla.symm (disjoint_union_right.mpr ⟨hat, hab⟩) hltb ha]
      calc
        _ = ∑ w ∈ off L z, p M ∅ L B w * p M ∅ A (T ∪ B) z := by
          refine sum_congr rfl fun w hw => ?_
          rw [p_off M hw (by simp) hla hltb]
        _ = _ := by rw [← Finset.sum_mul, p_one M hlb, one_mul]
  unfold mix
  rw [union_left_comm A L B, union_comm L (A ∪ B),
    sum_blocks (disjoint_union_left.mpr ⟨hla.symm, hlb.symm⟩)]
  refine sum_congr rfl fun z _ => ?_
  rw [← avg z, Finset.sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [union_left_comm T L B, p_chain M ∅ L B ∅, union_empty,
    p_off M hw (by simp) hlb (by simp), p_off M hw (by simp) hly hla]
  ring

end Removal

theorem eval_mix (R : Fin 4 → Finset ι) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = mix M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, mix, p,
    M.doJoint_empty, off]

end

section Bindings
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem base_valid (dc : DoCalculusAll) (hG : Acyclic G)
    (hR : Binding R t y) (hc : C.HoldsSets G R) :
    SetFormula.ValidAll G (F.bindSets R) t y := by
  intro card M x
  have ht : R 0 = {t} := hR.treatment
  have hy : R 1 = {y} := hR.outcome
  rw [eval_mix, ht, hy]
  have hty := hR.disjoint 0 1 (by decide)
  have hat := hR.disjoint 2 0 (by decide)
  have hbt := hR.disjoint 3 0 (by decide)
  have hay := hR.disjoint 2 1 (by decide)
  have hby := hR.disjoint 3 1 (by decide)
  rw [ht, hy] at hty
  rw [ht] at hat hbt
  rw [hy] at hay hby
  apply base_cases M (dc n card) hG hty hat hbt hay hby (hR.disjoint 2 3 (by decide)) _ x
  simpa only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty, ht, hy, mem_singleton, exists_eq_left] using hc

theorem fixed_roles : ∀ i : Fin 2, 0 ≠ i.succ.succ ∧ 1 ≠ i.succ.succ := by
  decide

theorem remove_binding (hR : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have sub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases e : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact sdiff_subset
    · rw [remove, Function.update_of_ne e]
  constructor
  · rw [remove, Function.update_of_ne (fixed_roles i).1]
    exact hR.treatment
  · rw [remove, Function.update_of_ne (fixed_roles i).2]
    exact hR.outcome
  · intro j k hjk
    exact disjoint_of_subset_left (sub j)
      (disjoint_of_subset_right (sub k) (hR.disjoint j k hjk))

theorem remove_valid (dc : DoCalculusAll) (hG : Acyclic G)
    (hR : Binding R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (hd : (D i).HoldsSets G (isolateRole R i v))
    (hr : SetFormula.ValidAll G (F.bindSets (remove R i v)) t y) :
    SetFormula.ValidAll G (F.bindSets R) t y := by
  intro card M x
  rw [← hr card M x, eval_mix, eval_mix]
  have hS := remove_binding hR i v
  have hl (j : Fin 4) : Disjoint {v} (remove R i v j) := by
    by_cases e : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact disjoint_sdiff
    · rw [remove, Function.update_of_ne e]
      exact disjoint_singleton_left.mpr (disjoint_left.mp (hR.disjoint _ _ (Ne.symm e)) hv)
  have h0 : isolateRole R i v 0 = remove R i v 0 := by
    exact Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) {v} (remove R i v) (0 : Fin 4)
  have h1 : isolateRole R i v 1 = remove R i v 1 := by
    exact Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) {v} (remove R i v) (1 : Fin 4)
  have h2 : isolateRole R i v 2 = remove R i v 2 := by
    exact Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) {v} (remove R i v) (2 : Fin 4)
  have h3 : isolateRole R i v 3 = remove R i v 3 := by
    exact Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) {v} (remove R i v) (3 : Fin 4)
  have h4 : isolateRole R i v 4 = {v} := by
    exact Fin.snoc_last (α := fun _ => Finset (Fin n)) {v} (remove R i v)
  have same (j : Fin 4) (h : j ≠ i.succ.succ) : R j = remove R i v j :=
    (Function.update_of_ne h _ _).symm
  have restore : R i.succ.succ = {v} ∪ remove R i v i.succ.succ := by
    rw [remove, Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  rw [same 0 (fixed_roles i).1, same 1 (fixed_roles i).2]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · change R 2 = {v} ∪ remove R 0 v 2 at restore
    rw [restore, same 3 (by decide)]
    apply pruneA M (dc n card) hG (hl 0) (hl 1) (hl 2) (hl 3)
      (hS.disjoint 2 0 (by decide)) (hS.disjoint 2 1 (by decide))
      (hS.disjoint 2 3 (by decide)) _ x
    simpa [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0, h1, h2, h3, h4] using hd
  · change R 3 = {v} ∪ remove R 1 v 3 at restore
    rw [same 2 (by decide), restore]
    apply pruneB M (dc n card) hG (hl 0) (hl 1) (hl 2) (hl 3)
      (hS.disjoint 2 0 (by decide)) (hS.disjoint 3 0 (by decide))
      (hS.disjoint 2 3 (by decide)) _ x
    simpa [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0, h1, h2, h3, h4] using hd

end Bindings

theorem sufficient : Formula.SetSufficient F (C.pruned D) := by
  intro dc n G hG R t y hR hc
  change Crit.Pruned C D G R at hc
  induction hc with
  | base R h => exact base_valid dc hG hR h
  | step R i v hv hd _ ih =>
    exact remove_valid dc hG hR i v hv hd (ih (remove_binding hR i v))



end Aux06

namespace Aux44

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) (sum_{t} P(t | a) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ (((({T} ⊥ {B} | {A} in G) ∨ ({T} ⊥ {Y} | {A, B} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {} in G))) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ (({Y} ⊥ {A} | {} in G) ∨ ({A} ⊥ {B} | {} in G) ∨ ({T} ⊥ {B} | {} in G))))) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {B} in G) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ (({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[bar T; under B]) ∧ ({T} ⊥ {Y} | {B} in G[bar T,B]) ∧ (({A} ⊥ {B} | {} in G) ∨ ({A} ⊥ {Y} | {B} in G[bar B])) ∧ ({B} ⊥ {T, A} | {} in G[bar B]) ∧ ({B} ⊥ {Y} | {T, A} in G[under B]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.and (.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [3] []))) (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.or (.dsep ⟨[], []⟩ [1] [2] []) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [0] [3] [])))))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.and (.dsep ⟨[], []⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.and (.dsep ⟨[0], [3]⟩ [3] [1] [0]) (.and (.dsep ⟨[0, 3], []⟩ [0] [1] [3]) (.and (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[3], []⟩ [2] [1] [3])) (.and (.dsep ⟨[3], []⟩ [3] [0, 2] []) (.dsep ⟨[], [3]⟩ [3] [1] [0, 2]))))))))

/-- When a variable `C` may be removed, from A: ((({B} ⊥ {C} | {A} in G) ∧ ({B} ⊥ {C} | {T, A} in G)) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T, Y, B} ⊥ {C} | {A} in G))); from B: ((({A} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G) ∧ ({T, Y, A} ⊥ {C} | {B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [3] [4] [0, 2])) (.or (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0, 1, 3] [4] [2])))))), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3]))) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.and (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [0, 1, 2] [4] [3])))))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b | t) [Σ_{t'} P(t') P(y | a, b, t')]: (({T} ⊥ {A} | {} in G) ∧ ({A} ⊥ {T} | {B} in G)). -/
def W_1 : Crit 4 := (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [2] [0] [3]))

/-- Its criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_1 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to P(y | a, d, do(b)) averaged over P(a | B) P(B | t): (({Y} ⊥ {C} | {A, B, D, T} in G) ∧ ({Y} ⊥ {B} | {A, D, T} in G[under B]) ∧ ({B} ⊥ {A, T} | {} in G[bar B]) ∧ ({T} ⊥ {B, D} | {A} in G[bar B])). -/
def W_2 : Crit 6 := (.and (.dsep ⟨[], []⟩ [1] [4] [2, 3, 5, 0]) (.and (.dsep ⟨[], [3]⟩ [1] [3] [2, 5, 0]) (.and (.dsep ⟨[3], []⟩ [3] [2, 0] []) (.dsep ⟨[3], []⟩ [0] [3, 5] [2]))))

/-- Its criterion: false. -/
def C_2 : Crit 6 := .ff

/-- Its removals: (({Y} ⊥ {E} | {A, B, C} in G[bar B]) ∨ (({E} ⊥ {D} | {A, B, C} in G) ∧ ({E} ⊥ {B} | {A, C} in G[under B]))); (({Y} ⊥ {E} | {A, B, C} in G[bar B]) ∨ ((¬(E ∈ An(A) in G) ∧ ¬(E ∈ An(C) in G)) ∧ ({Y} ⊥ {E} | {A, B, C} in G[bar B,E]))); (({Y} ⊥ {E} | {A, B, C} in G[bar B]) ∨ (¬(A ∈ An(A) in G) ∧ ({E} ⊥ {T} | {B, C} in G) ∧ ({E} ⊥ {B} | {C} in G[under B]))); false. -/
def D_2 : Fin 4 → Crit 7 := ![(.or (.dsep ⟨[3], []⟩ [1] [6] [2, 3, 4]) (.and (.dsep ⟨[], []⟩ [6] [5] [2, 3, 4]) (.dsep ⟨[], [3]⟩ [6] [3] [2, 4]))), (.or (.dsep ⟨[3], []⟩ [1] [6] [2, 3, 4]) (.and (.and (.not (.anc ⟨[], []⟩ 6 2)) (.not (.anc ⟨[], []⟩ 6 4))) (.dsep ⟨[3, 6], []⟩ [1] [6] [2, 3, 4]))), (.or (.dsep ⟨[3], []⟩ [1] [6] [2, 3, 4]) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.dsep ⟨[], []⟩ [6] [0] [3, 4]) (.dsep ⟨[], [3]⟩ [6] [3] [4])))), .ff]

/-- A step to the effect: P(y | b, d, do(t)) averaged over P(b, d | t): (¬(A ∈ An(A) in G) ∧ ¬(T ∈ An(C) in G[bar B]) ∧ ({Y} ⊥ {B} | {C, T} in G[bar T; under B]) ∧ ({T} ⊥ {Y} | {B, C} in G[bar T,B])). -/
def W_2_1 : Crit 6 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.not (.anc ⟨[3], []⟩ 0 4)) (.and (.dsep ⟨[0], [3]⟩ [1] [3] [4, 0]) (.dsep ⟨[0, 3], []⟩ [0] [1] [3, 4]))))

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_2_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: (({Y} ⊥ {C} | {A, B, T} in G[bar T]) ∨ ({C} ⊥ {T} | {A, B} in G[under T])); (({Y} ⊥ {C} | {A, B, T} in G[bar T]) ∨ ({C} ⊥ {T} | {A, B} in G[under T])). -/
def D_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[0], []⟩ [1] [4] [2, 3, 0]) (.dsep ⟨[], [0]⟩ [4] [0] [2, 3])), (.or (.dsep ⟨[0], []⟩ [1] [4] [2, 3, 0]) (.dsep ⟨[], [0]⟩ [4] [0] [2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_2 : GraphCond 6 := GraphCond.Pruned
  (GraphCond.or C_2.sets
    (GraphCond.viaWhole W_2_1 ![[0], [1], [3], [4]] (C_2_1.pruned D_2_1))) D_2

/-- A step to P(y | a, b) averaged over P(a | B) P(B | t): (({Y} ⊥ {C} | {A, B, T} in G) ∧ (({T} ⊥ {B} | {A} in G) ∨ ({T} ⊥ {Y} | {A, B} in G))). -/
def W_3 : Crit 5 := (.and (.dsep ⟨[], []⟩ [1] [4] [2, 3, 0]) (.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))

/-- Its criterion: false. -/
def C_3 : Crit 5 := .ff

/-- Its removals: (({Y} ⊥ {D} | {A, B} in G) ∨ ({D} ⊥ {C} | {A, B} in G)); (({Y} ⊥ {D} | {A, B} in G) ∨ (({A} ⊥ {C, D} | {B} in G) ∧ ({D} ⊥ {T} | {B} in G))); false. -/
def D_3 : Fin 3 → Crit 6 := ![(.or (.dsep ⟨[], []⟩ [1] [5] [2, 3]) (.dsep ⟨[], []⟩ [5] [4] [2, 3])), (.or (.dsep ⟨[], []⟩ [1] [5] [2, 3]) (.and (.dsep ⟨[], []⟩ [2] [4, 5] [3]) (.dsep ⟨[], []⟩ [5] [0] [3]))), .ff]

/-- A step to Σ_{a} P(a | t) P(y | a): ({A} ⊥ {T} | {C} in G). -/
def W_3_1 : Crit 5 := (.dsep ⟨[], []⟩ [2] [0] [4])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C_3_1 : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- Its removals: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D_3_1 : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_3 : GraphCond 5 := GraphCond.Pruned
  (GraphCond.or C_3.sets
    (GraphCond.viaWhole W_3_1 ![[0], [1], [2, 3]] (C_3_1.pruned D_3_1))) D_3

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.or (GraphCond.viaTwo 1 1 W_2 ![[0], [1], [2], [3], [5], [3, 4, 5]] H_2)
    (GraphCond.via 1 W_3 ![[0], [1], [2], [3], [3, 4]] H_3)))) D
namespace Front

def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))

/-- When a variable `C` may be removed, from A: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); from B: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]
section GraphFacts

variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- The two closures in DSep use this finite bound on inflationary iteration.
omit [DecidableEq ι] in
theorem iter_closed (f : Finset ι → Finset ι) (hf : ∀ s, s ⊆ f s)
    (s : Finset ι) :
    f (f^[Fintype.card ι] s) = f^[Fintype.card ι] s := by
  have aux : ∀ k : ℕ, f (f^[k] s) = f^[k] s ∨ k < (f (f^[k] s)).card := by
    intro k
    by_cases he : f (f^[k] s) = f^[k] s
    · exact Or.inl he
    right
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hf (f^[k] s), Ne.symm he⟩)
    suffices k ≤ (f^[k] s).card from lt_of_le_of_lt this hlt
    clear hlt
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at he ⊢
      have hn : f (f^[k] s) ≠ f^[k] s := fun h => he (congrArg f h)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hn)
        (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm hn⟩)))
  exact (aux _).resolve_right (not_lt.mpr (card_le_univ _))

omit [Fintype ι] [DecidableEq ι] in
theorem iter_seed (f : Finset ι → Finset ι) (hf : ∀ s, s ⊆ f s)
    (s : Finset ι) (k : ℕ) : s ⊆ f^[k] s := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Subset.trans ih (hf _)

variable {G : Graph ι} {S A Z X Y : Finset ι} {i j : ι}

theorem anc_seed (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S :=
  iter_seed (addParents G) (fun _ => subset_union_left) S _

theorem anc_parent (hi : i ∈ ancestors G S) (hj : j ∈ G i) :
    j ∈ ancestors G S := by
  have h : addParents G (ancestors G S) = ancestors G S :=
    iter_closed _ (fun _ => subset_union_left) _
  rw [← h]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

theorem anc_ind (P : ι → Prop) (hs : ∀ i ∈ S, P i)
    (hp : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  unfold ancestors
  generalize Fintype.card ι = k
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact ih _ hi
    obtain ⟨_, j, hj, hij⟩ := mem_filter.mp hi
    exact hp _ (ih _ hj) i hij

def reach (G : Graph ι) (A Z X : Finset ι) : Finset ι :=
  (addNeighbours G A Z)^[Fintype.card ι] (X \ Z)

theorem reach_seed (G : Graph ι) (A Z X : Finset ι) :
    X \ Z ⊆ reach G A Z X :=
  iter_seed (addNeighbours G A Z) (fun _ => subset_union_left) _ _

theorem reach_step (hi : i ∈ reach G A Z X) (hj : j ∉ Z)
    (h : moralAdj G A i j) : j ∈ reach G A Z X := by
  have he : addNeighbours G A Z (reach G A Z X) = reach G A Z X :=
    iter_closed _ (fun _ => subset_union_left) _
  rw [← he]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hj, i, hi, h⟩)

theorem reach_ind (P : ι → Prop) (hs : ∀ i ∈ X \ Z, P i)
    (hp : ∀ i, P i → ∀ j, j ∉ Z → moralAdj G A i j → P j) :
    ∀ i ∈ reach G A Z X, P i := by
  unfold reach
  generalize Fintype.card ι = k
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact ih _ hi
    obtain ⟨_, hz, j, hj, hji⟩ := mem_filter.mp hi
    exact hp _ (ih _ hj) i hz hji

omit [Fintype ι] [DecidableEq ι] in
theorem adj_symm (h : moralAdj G A i j) : moralAdj G A j i := by
  refine ⟨h.2.1, h.1, ?_⟩
  rcases h.2.2 with h | h | ⟨c, hc, hi, hj⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨c, hc, hj, hi⟩)

-- A partition with no crossing moral edge away from Z proves both directions.
theorem cut_sep (P : ι → Prop) (hx : ∀ i ∈ X, P i) (hy : ∀ i ∈ Y, ¬ P i)
    (step : ∀ i, P i → ∀ j, j ∉ Z →
      moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j → P j) : DSep G X Y Z := by
  constructor
  · apply disjoint_left.mpr
    intro i hi hi'
    exact hy i (mem_sdiff.mp hi').1
      (reach_ind P (fun k hk => hx k (mem_sdiff.mp hk).1) step i hi)
  · unfold DSepDir
    rw [union_comm Y X]
    apply disjoint_left.mpr
    intro i hi hi'
    have h := reach_ind (G := G) (A := ancestors G (X ∪ Y ∪ Z)) (Z := Z) (X := Y)
      (fun k => k ∉ Z ∧ ¬ P k)
      (fun k hk => ⟨(mem_sdiff.mp hk).2, hy k (mem_sdiff.mp hk).1⟩)
      (fun k hk l hl ha => ⟨hl, fun hp => hk.2 (step l hp k hk.1 (adj_symm ha))⟩) i hi
    exact h.2 (hx i (mem_sdiff.mp hi').1)

-- Enlarge the outcome by nodes in a parent-closed set L on the far side of the cut.
theorem extend_sep {t : ι} {L U : Finset ι}
    (ht : t ∉ Z) (hy : Disjoint Y Z) (h : DSep G {t} Y Z)
    (sub : U ⊆ L) (closed : ∀ i ∈ L, ∀ j ∈ G i, j ∈ L)
    (far : ∀ i ∈ ancestors G ({t} ∪ Y ∪ Z),
      i ∈ reach G (ancestors G ({t} ∪ Y ∪ Z)) Z {t} → i ∉ L) :
    DSep G {t} (U ∪ Y) Z := by
  let D := ancestors G ({t} ∪ Y ∪ Z)
  let E := ancestors G ({t} ∪ (U ∪ Y) ∪ Z)
  let R := reach G D Z {t}
  have he : ∀ i ∈ E, i ∈ D ∨ i ∈ L := by
    apply anc_ind
    · intro i hi
      simp only [mem_union, mem_singleton] at hi
      rcases hi with ((hi | hi | hi) | hi)
      · exact Or.inl (anc_seed _ _ (by simp [hi]))
      · exact Or.inr (sub hi)
      · exact Or.inl (anc_seed _ _ (by simp [hi]))
      · exact Or.inl (anc_seed _ _ (by simp [hi]))
    · rintro i (hi|hi) j hj
      · exact Or.inl (anc_parent hi hj)
      · exact Or.inr (closed _ hi _ hj)
  apply cut_sep (fun i => i ∈ D ∧ i ∈ R)
  · intro i hi
    exact ⟨anc_seed _ _ (mem_union_left _ (mem_union_left _ hi)),
      reach_seed _ _ _ _ (mem_sdiff.mpr ⟨hi, by rwa [mem_singleton.mp hi]⟩)⟩
  · rintro i hi ⟨hiD, hiR⟩
    rcases mem_union.mp hi with hi | hi
    · exact far _ hiD hiR (sub hi)
    · exact disjoint_left.mp h.1 hiR (mem_sdiff.mpr ⟨hi, disjoint_left.mp hy hi⟩)
  · rintro i ⟨hiD, hiR⟩ j hj ⟨_, hjE, hij⟩
    have keep : ∀ k ∈ E, i ∈ G k → k ∈ D := fun k hk hik =>
      (he k hk).resolve_right fun hkL => far _ hiD hiR (closed _ hkL i hik)
    have ha : moralAdj G D i j := by
      rcases hij with hij | hij | ⟨k, hk, hik, hjk⟩
      · exact ⟨hiD, anc_parent hiD hij, Or.inl hij⟩
      · exact ⟨hiD, keep _ hjE hij, Or.inr (Or.inl hij)⟩
      · have hkD := keep _ hk hik
        exact ⟨hiD, anc_parent hkD hjk, Or.inr (Or.inr ⟨k, hkD, hik, hjk⟩)⟩
    exact ⟨ha.2.1, reach_step hiR hj ha⟩

-- In the graph without outgoing edges from t, take the nodes that are
-- connected to t in the ancestral moral graph and rank strictly below t.
-- This set contains the parents of t and stays closed under parents
-- when we restore the outgoing edges and remove the incoming edges.
theorem parents_sep {t : ι} (hG : Acyclic G) (ht : t ∉ Z)
    (hy : Disjoint Y Z) (hu : DSep (under G {t}) {t} Z ∅)
    (hb : DSep (bar G {t}) {t} Y Z) :
    Disjoint (G t) Z ∧ DSep (bar G {t}) {t} (G t ∪ Y) Z := by
  let K := under G {t}
  let H := bar G {t}
  let D := ancestors K ({t} ∪ Z ∪ ∅)
  let R := reach K D ∅ {t}
  obtain ⟨r, hr⟩ := hG
  let L := (D ∩ R).filter fun i => r i < r t
  have hz : ∀ i ∈ Z, i ∈ D ∧ i ∉ R := by
    intro i hi
    exact ⟨anc_seed _ _ (by simp [hi]), fun h =>
      disjoint_left.mp hu.1 h (mem_sdiff.mpr ⟨hi, notMem_empty _⟩)⟩
  have up : ∀ i ∈ D ∩ R, r i ≤ r t → ∀ j ∈ G i, j ∈ L := by
    intro i hi hle j hj
    obtain ⟨hiD, hiR⟩ := mem_inter.mp hi
    have hlt := lt_of_lt_of_le (hr _ _ hj) hle
    have hjt : j ≠ t := fun e => hlt.ne (congrArg r e)
    have hjK : j ∈ K i := mem_sdiff.mpr ⟨hj, by simpa⟩
    have hjD := anc_parent hiD hjK
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hjD,
      reach_step hiR (notMem_empty _) ⟨hiD, hjD, Or.inl hjK⟩⟩, hlt⟩
  have sub : G t ⊆ L := by
    have htd : t ∈ D := anc_seed _ _ (by simp)
    have htr : t ∈ R := reach_seed _ _ _ _ (by simp)
    exact fun i hi => up t (mem_inter.mpr ⟨htd, htr⟩) le_rfl i hi
  have closed : ∀ i ∈ L, ∀ j ∈ H i, j ∈ L := by
    intro i hi j hj
    obtain ⟨hi', hlt⟩ := mem_filter.mp hi
    have hit : i ≠ t := fun e => hlt.ne (congrArg r e)
    exact up _ hi' hlt.le j (by simpa [H, bar, hit] using hj)
  refine ⟨disjoint_left.mpr (fun i hi hiZ =>
    (hz _ hiZ).2 (mem_inter.mp (mem_filter.mp (sub hi)).1).2), ?_⟩
  apply extend_sep ht hy hb sub closed
  let A := ancestors H ({t} ∪ Y ∪ Z)
  let B := reach H A Z {t}
  -- A node reached from t in H, other than t, lies on the Z side in K.
  -- Propagate this invariant from children to parents in the ancestral set.
  have safe : ∀ i ∈ A, i ∈ A ∧ (i ∈ B → i ≠ t → i ∈ D ∧ i ∉ R) := by
    apply anc_ind
    · intro i hi
      refine ⟨anc_seed _ _ hi, fun hiB hit => ?_⟩
      rcases mem_union.mp hi with hi | hi
      · rcases mem_union.mp hi with hi | hi
        · exact (hit (mem_singleton.mp hi)).elim
        · exact (disjoint_left.mp hb.1 hiB (mem_sdiff.mpr
            ⟨hi, disjoint_left.mp hy hi⟩)).elim
      · exact hz _ hi
    · rintro i ⟨hiA, ih⟩ j hj
      have hjA := anc_parent hiA hj
      refine ⟨hjA, fun hjB hjt => ?_⟩
      have hit : i ≠ t := by
        rintro rfl
        simp [H, bar] at hj
      have hi : i ∈ D ∧ i ∉ R := by
        by_cases hiZ : i ∈ Z
        · exact hz _ hiZ
        · exact ih (reach_step hjB hiZ ⟨hjA, hiA, Or.inr (Or.inl hj)⟩) hit
      have hjK : j ∈ K i := by simpa [K, under, H, bar, hit, hjt] using hj
      have hjD := anc_parent hi.1 hjK
      exact ⟨hjD, fun h => hi.2 (reach_step h (notMem_empty _)
        ⟨hjD, hi.1, Or.inr (Or.inl hjK)⟩)⟩
  intro i hiA hiB hiL
  obtain ⟨hi, hlt⟩ := mem_filter.mp hiL
  have hit : i ≠ t := fun e => hlt.ne (congrArg r e)
  exact ((safe _ hiA).2 hiB hit).2 (mem_inter.mp hi).2

end GraphFacts

section Probabilities

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {t : ι} {U W Y Z : Finset ι}

theorem off_eq {z x : ∀ j, V j} (hz : z ∈ off U x) :
    ∀ i ∉ U, z i = x i := (mem_filter.mp hz).2

theorem sum_off_one (t : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {t} x, f z = ∑ s : V t, f (Function.update x t s) := by
  simpa only [off_empty, sum_singleton, LawfulSingleton.insert_empty_eq] using
    sum_off_insert (notMem_empty t) x f

theorem sum_off_marg (f : (∀ j, V j) → ℝ) (h : Disjoint U Z) (x : ∀ j, V j) :
    ∑ z ∈ off U x, marg f (U ∪ Z) z = marg f Z x := by
  induction U using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    rw [disjoint_insert_left] at h
    rw [sum_off_insert hi, insert_union]
    have hi' : i ∉ S ∪ Z := by simp [hi, h.1]
    simp only [sum_marg_insert f hi']
    exact ih h.2

theorem sum_off_cond (f : (∀ j, V j) → ℝ) (h : Disjoint U (Y ∪ Z))
    (x : ∀ j, V j) :
    ∑ z ∈ off U x, cond f (U ∪ Y) Z z = cond f Y Z x := by
  unfold cond
  rw [← sum_off_marg f h x, sum_div]
  refine sum_congr rfl fun z hz => ?_
  have e : marg f Z z = marg f Z x :=
    marg_congr _ _ fun i hi => off_eq hz i
      (fun hi' => disjoint_left.mp h hi' (mem_union_right _ hi))
  rw [e, union_assoc]

theorem total_off (f : (∀ j, V j) → ℝ) (h : Disjoint U (Y ∪ Z))
    (x : ∀ j, V j) (hp : ∀ z ∈ off U x, 0 < marg f (U ∪ Z) z) :
    ∑ z ∈ off U x, cond f U Z z * cond f Y (U ∪ Z) z = cond f Y Z x := by
  rw [← sum_off_cond f h x]
  refine sum_congr rfl fun z hz => ?_
  unfold cond
  rw [div_mul_div_comm, mul_comm (marg f Z z), mul_div_mul_left _ _ (hp z hz).ne',
    ← union_assoc, union_comm Y U]

theorem pos_joint (M : Model G V) (S : Finset ι) (x : ∀ j, V j) :
    0 < marg M.joint S x := by
  simpa only [M.doJoint_empty] using M.marg_doJoint_pos ∅ S x

theorem cond_empty_eq (M : Model G V) (hG : Acyclic G) (S : Finset ι)
    (x : ∀ j, V j) : cond M.joint S ∅ x = marg M.joint S x := by
  have hs := M.sum_doJoint hG ∅ x
  rw [M.doJoint_empty] at hs
  rw [cond, union_empty, marg_empty, hs, div_one]

theorem obs_indep (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (hty : t ∉ Y) (htz : t ∉ Z) (hyz : Disjoint Y Z)
    (h : DSep G {t} Y Z) (x : ∀ j, V j) :
    cond M.joint Y (insert t Z) x = cond M.joint Y Z x := by
  simpa only [M.doJoint_empty, singleton_union] using
    dc.rule1 G hG M ∅ Y {t} Z x x (by simp) (by simp) (by simp) (by simp)
      (by simpa) hyz (by simpa) (by simpa using h.symm)

theorem exchange (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (htz : t ∉ Z) (h : DSep (under G {t}) {t} Z ∅) (x : ∀ j, V j) :
    cond M.joint Z {t} x = cond (M.doJoint {t} x) Z ∅ x := by
  simpa only [M.doJoint_empty, union_empty, empty_union] using
    dc.rule2 G hG M ∅ Z {t} ∅ x x (by simp) (by simp) (by simp) (by simp)
      (by simpa) (by simp) (by simp) (by simpa using h.symm)

-- Once the parents are fixed, the treatment table factors out of the margin.
theorem factor_marg (M : Model G V) (h : G t ⊆ W) (x : ∀ j, V j) :
    marg M.joint (insert t W) x =
      M.cpt t x (x t) * marg (M.doJoint {t} x) W x := by
  unfold marg
  have e : (univ.filter (fun z : ∀ j, V j => ∀ i ∈ insert t W, z i = x i)) =
      (univ.filter (fun z : ∀ j, V j => ∀ i ∈ W, z i = x i)).filter
        (fun z => ∀ i ∈ ({t} : Finset ι), z i = x i) := by
    ext z
    simp [and_comm]
  rw [e, sum_filter, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  unfold Model.doJoint
  split_ifs with ht
  · have hc := M.local_ t z x fun j hj => (mem_filter.mp hz).2 j (h hj)
    unfold Model.joint
    rw [← prod_sdiff (singleton_subset_iff.mpr (mem_univ t)), prod_singleton,
      hc, ht _ (mem_singleton_self _), mul_comm]
  · rw [mul_zero]

-- Freeze only the input to the treatment table. This gives a positive
-- randomized treatment and leaves every treatment intervention unchanged.
def randomize (M : Model G V) (t : ι) (base : ∀ j, V j) :
    Model (bar G {t}) V where
  cpt i x := M.cpt i (if i = t then base else x)
  local_ i x x' hx := by
    by_cases hi : i = t
    · simp [hi]
    · simp only [ite_eq_right hi]
      apply M.local_
      simpa [bar, hi] using hx
  pos i _ v := M.pos i _ v
  norm i _ := M.norm i _

theorem randomize_do (M : Model G V) (t : ι) (base x : ∀ j, V j) :
    (randomize M t base).doJoint {t} x = M.doJoint {t} x := by
  funext w
  unfold Model.doJoint
  split_ifs
  · refine prod_congr rfl fun i hi => ?_
    have hi' : i ≠ t := by simpa using (mem_sdiff.mp hi).2
    simp [randomize, hi']
  · rfl

theorem randomize_cond (M : Model G V) (t : ι) (base x : ∀ j, V j)
    (W Z : Finset ι) :
    cond (randomize M t base).joint W (insert t Z) x =
      cond (M.doJoint {t} x) W Z x := by
  let N := randomize M t base
  have ht : bar G {t} t = ∅ := by simp [bar]
  rw [cond, union_insert, factor_marg N (by rw [ht]; exact empty_subset (W ∪ Z)),
    factor_marg N (by rw [ht]; exact empty_subset Z),
    mul_div_mul_left _ _ (N.pos t x (x t)).ne', randomize_do, cond]

theorem stable_cond (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (htw : t ∉ W) (htz : t ∉ Z) (hwz : Disjoint W Z)
    (h : DSep (bar G {t}) {t} W Z) (x z : ∀ j, V j)
    (he : ∀ i ∈ W ∪ Z, z i = x i) :
    cond (M.doJoint {t} z) W Z z = cond (M.doJoint {t} x) W Z x := by
  have hb : Acyclic (bar G {t}) := by
    obtain ⟨r, hr⟩ := hG
    refine ⟨r, fun i j hj => hr i j ?_⟩
    unfold bar at hj
    split_ifs at hj
    · exact (notMem_empty _ hj).elim
    · exact hj
  rw [← randomize_cond M t x z, ← randomize_cond M t x x,
    obs_indep dc _ hb htw htz hwz h z, obs_indep dc _ hb htw htz hwz h x]
  exact cond_congr _ _ _ he

-- Exchange gives the denominator of the observational conditional,
-- and factor_marg gives its numerator.
theorem weighted_cond (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (htz : t ∉ Z) (hu : DSep (under G {t}) {t} Z ∅)
    (hw : G t ⊆ W) (x : ∀ j, V j) :
    cond M.joint {t} ∅ x * cond M.joint W (insert t Z) x =
      M.cpt t x (x t) * cond (M.doJoint {t} x) W Z x := by
  have e := exchange dc M hG htz hu x
  rw [cond, union_comm Z, singleton_union, cond, union_empty, marg_empty,
    M.sum_doJoint hG, div_one] at e
  have denom := (div_eq_iff (pos_joint M {t} x).ne').mp e
  rw [cond_empty_eq M hG, cond, union_insert, factor_marg M
    (Subset.trans hw (subset_union_left (s₂ := Z))), denom, cond, ← mul_div_assoc,
    mul_comm (marg (M.doJoint {t} x) Z x), ← mul_div_assoc,
    mul_div_mul_left _ _ (pos_joint M {t} x).ne']

theorem update_off (ht : t ∉ U) (x : ∀ j, V j) (s : V t)
    (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off U x, f (Function.update z t s) =
      ∑ z ∈ off U (Function.update x t s), f z := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    have hit : i ≠ t := fun h => ht (mem_insert.mpr (Or.inl h.symm))
    have htS : t ∉ S := fun h => ht (mem_insert_of_mem h)
    rw [sum_off_insert hi, sum_off_insert hi]
    simp only [Function.update_comm hit]
    exact ih htS (fun z => ∑ u : V i, f (Function.update z i u))

noncomputable def avg (P : (∀ j, V j) → ℝ) (t : ι) (Y Z : Finset ι)
    (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off {t} x, cond P {t} ∅ z * cond P Y (insert t Z) z

theorem avg_marg (P : (∀ j, V j) → ℝ) (ht : t ∉ U)
    (h : Disjoint U (Y ∪ Z)) (x : ∀ j, V j) :
    ∑ z ∈ off U x, avg P t (U ∪ Y) Z z = avg P t Y Z x := by
  simp only [avg, sum_off_one]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [update_off ht x s (fun z => cond P {t} ∅ z * cond P (U ∪ Y) (insert t Z) z)]
  have hd : Disjoint U (Y ∪ insert t Z) := by
    rw [union_insert, disjoint_insert_right]
    exact ⟨ht, h⟩
  rw [← sum_off_cond P hd (Function.update x t s), mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have e : cond P {t} ∅ z = cond P {t} ∅ (Function.update x t s) := by
    apply cond_congr
    intro i hi
    simp only [union_empty, mem_singleton] at hi
    subst i
    exact off_eq hz _ ht
  rw [e]

-- Under observational separation, the average just returns the ordinary conditional.
theorem avg_obs (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (hty : t ∉ Y) (htz : t ∉ Z) (hyz : Disjoint Y Z)
    (h : DSep G {t} Y Z) (x : ∀ j, V j) :
    avg M.joint t Y Z x = cond M.joint Y (insert t Z) x := by
  have ind := obs_indep dc M hG hty htz hyz h
  have he : ∀ s : V t, cond M.joint Y Z (Function.update x t s) =
      cond M.joint Y Z x := by
    intro s
    exact cond_congr _ _ _ fun i hi => Function.update_of_ne
      (by rintro rfl; simp [hty, htz] at hi) _ _
  simp only [avg, sum_off_one, ind, he]
  rw [← sum_mul, sum_cond_one M.joint (notMem_empty t) x (pos_joint M ∅ x), one_mul]

-- For an outcome set containing all parents we can sum the table weights directly.
theorem avg_full (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (htw : t ∉ W) (htz : t ∉ Z) (hwz : Disjoint W Z) (hw : G t ⊆ W)
    (hu : DSep (under G {t}) {t} Z ∅) (hb : DSep (bar G {t}) {t} W Z)
    (x : ∀ j, V j) :
    avg M.joint t W Z x = cond (M.doJoint {t} x) W Z x := by
  have ht : t ∉ W ∪ Z := by simp [htw, htz]
  have he : ∀ s : V t, cond (M.doJoint {t} (Function.update x t s)) W Z
      (Function.update x t s) = cond (M.doJoint {t} x) W Z x := by
    intro s
    apply stable_cond dc M hG htw htz hwz hb
    exact fun i hi => Function.update_of_ne (by rintro rfl; exact ht hi) _ _
  have hc : ∀ s : V t, M.cpt t (Function.update x t s) = M.cpt t x := by
    intro s
    exact M.local_ _ _ _ fun i hi => Function.update_of_ne
      (by rintro rfl; exact htw (hw hi)) _ _
  simp only [avg, sum_off_one, weighted_cond dc M hG htz hu hw, he, hc,
    Function.update_self]
  rw [← sum_mul, M.norm, one_mul]

-- Sum out precisely the parents outside Y, since Y can itself contain parents.
theorem avg_do (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (hty : t ∉ Y) (htz : t ∉ Z) (hyz : Disjoint Y Z)
    (hu : DSep (under G {t}) {t} Z ∅) (hb : DSep (bar G {t}) {t} Y Z)
    (x : ∀ j, V j) :
    avg M.joint t Y Z x = cond (M.doJoint {t} x) Y Z x := by
  obtain ⟨hp, hs⟩ := parents_sep hG htz hyz hu hb
  have ht : t ∉ G t := by
    obtain ⟨r, hr⟩ := hG
    exact fun h => lt_irrefl _ (hr _ _ h)
  let L := G t \ Y
  have htl : t ∉ L := fun h => ht (mem_sdiff.mp h).1
  have hd : Disjoint L (Y ∪ Z) := disjoint_union_right.mpr
    ⟨sdiff_disjoint, disjoint_of_subset_left sdiff_subset hp⟩
  rw [← avg_marg M.joint htl hd x, ← sum_off_cond _ hd x]
  refine sum_congr rfl fun z hz => ?_
  have e : M.doJoint {t} x = M.doJoint {t} z := by
    apply M.doJoint_congr
    intro i hi
    rw [mem_singleton.mp hi]
    exact (off_eq hz _ htl).symm
  rw [e, show L ∪ Y = G t ∪ Y from sdiff_union_self_eq_union]
  exact avg_full dc M hG (by simp [ht, hty]) htz (disjoint_union_left.mpr ⟨hp, hyz⟩)
    subset_union_left hu hs z

theorem identify_sum (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (hty : t ∉ Y) (htz : t ∉ Z) (hyz : Disjoint Y Z)
    (h : (DSep G {t} Y Z ∧ DSep (under G {t}) {t} Y ∅) ∨
      (DSep (under G {t}) {t} Z ∅ ∧ DSep (bar G {t}) {t} Y Z))
    (x : ∀ j, V j) :
    ∑ z ∈ off Z x, cond M.joint Z {t} z * avg M.joint t Y Z z =
      cond (M.doJoint {t} x) Y ∅ x := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← exchange dc M hG hty h2 x]
    have hd : Disjoint Z (Y ∪ {t}) :=
      disjoint_union_right.mpr ⟨hyz.symm, disjoint_singleton_right.mpr htz⟩
    rw [← total_off M.joint hd x (fun z _ => pos_joint M _ z)]
    simp only [avg_obs dc M hG hty htz hyz h1, union_singleton]
  · have he : ∀ z ∈ off Z x, M.doJoint {t} z = M.doJoint {t} x := by
      intro z hz
      apply M.doJoint_congr
      intro i hi
      rw [mem_singleton.mp hi]
      exact off_eq hz _ htz
    have hd : Disjoint Z (Y ∪ ∅) := by simpa using hyz.symm
    have hp : ∀ z ∈ off Z x, 0 < marg (M.doJoint {t} x) (Z ∪ ∅) z := by
      intro z hz
      rw [← he _ hz]
      exact M.marg_doJoint_pos _ _ _
    rw [← total_off _ hd x hp]
    refine sum_congr rfl fun z hz => ?_
    rw [exchange dc M hG htz h1 z, avg_do dc M hG hty htz hyz h1 h2 z,
      he _ hz, union_empty]

-- Combine the two outer factors before considering the criterion or a removal.
theorem chain_sets (M : Model G V) (A B W : Finset ι) (x : ∀ j, V j) :
    cond M.joint A (B ∪ W) x * cond M.joint B W x =
      cond M.joint (A ∪ B) W x := by
  unfold cond
  rw [union_assoc, div_mul_div_cancel₀ (pos_joint M (B ∪ W) x).ne']

theorem chain_insert (M : Model G V) (v : ι) (A W : Finset ι)
    (x : ∀ j, V j) :
    cond M.joint {v} W x * cond M.joint A (insert v W) x =
      cond M.joint (insert v A) W x := by
  rw [mul_comm]
  simpa only [singleton_union, union_singleton] using chain_sets M A {v} W x

-- If v is independent of treatment given Z, its conditional weight is
-- the same for the outer treatment and each copy in the inner average.
theorem avg_chain (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    {v : ι} (htv : t ≠ v) (htz : t ∉ Z) (hvz : v ∉ Z)
    (h : DSep G {t} {v} Z) (Y : Finset ι) (x : ∀ j, V j) :
    cond M.joint {v} (insert t Z) x * avg M.joint t Y (insert v Z) x =
      avg M.joint t (insert v Y) Z x := by
  have hind := obs_indep dc M hG (by simpa using htv : t ∉ ({v} : Finset ι))
    htz (disjoint_singleton_left.mpr hvz) h
  unfold avg
  rw [mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have e : cond M.joint {v} Z z = cond M.joint {v} Z x := by
    apply cond_congr
    intro i hi
    exact off_eq hz i (by
      intro hit
      rw [mem_singleton.mp hit] at hi
      simp [htv, htz] at hi)
  rw [hind x, ← e, ← hind z, insert_comm t v, mul_left_comm, chain_insert]

-- For the second removal condition the outcome ignores v at every
-- value of the inner treatment.
theorem avg_ignore (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    {v : ι} (htv : t ≠ v) (hty : t ∉ Y) (hvy : v ∉ Y) (hvz : v ∉ Z)
    (hyz : Disjoint Y Z) (h : DSep G Y {v} (insert t Z))
    (x : ∀ j, V j) (u : V v) :
    avg M.joint t Y (insert v Z) (Function.update x v u) = avg M.joint t Y Z x := by
  have hv : v ∉ insert t Z := by simp [htv.symm, hvz]
  have hind := obs_indep dc M hG hvy hv (disjoint_insert_right.mpr ⟨hty, hyz⟩) h.symm
  simp only [avg, sum_off_one, insert_comm t v, hind, Function.update_comm htv.symm]
  refine sum_congr rfl fun s _ => ?_
  congr 1
  · apply cond_congr
    intro i hi
    simp only [union_empty, mem_singleton] at hi
    subst i
    exact Function.update_of_ne htv _ _
  · apply cond_congr
    intro i hi
    exact Function.update_of_ne (by rintro rfl; simp [hvy, htv.symm, hvz] at hi) _ _

noncomputable def value (M : Model G V) (t : ι) (Y Z : Finset ι)
    (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off Z x, cond M.joint Z {t} z * avg M.joint t Y Z z

theorem value_insert (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    {v : ι} (hty : t ∉ Y) (htv : t ≠ v) (htz : t ∉ Z) (hvy : v ∉ Y)
    (hvz : v ∉ Z) (hyz : Disjoint Y Z)
    (h : DSep G {t} {v} Z ∨ DSep G Y {v} (insert t Z)) (x : ∀ j, V j) :
    value M t Y (insert v Z) x = value M t Y Z x := by
  unfold value
  rw [sum_off_insert hvz]
  refine sum_congr rfl fun z _ => ?_
  have e : ∀ u : V v, cond M.joint Z {t} (Function.update z v u) =
      cond M.joint Z {t} z := fun u =>
    cond_congr _ _ _ fun i hi => Function.update_of_ne
      (by rintro rfl; simp [hvz, htv.symm] at hi) _ _
  have factor : ∀ w : ∀ j, V j, cond M.joint (insert v Z) {t} w =
      cond M.joint Z {t} w * cond M.joint {v} (insert t Z) w := by
    intro w
    rw [mul_comm]
    simpa only [union_singleton, singleton_union] using (chain_sets M {v} Z {t} w).symm
  simp only [factor, e, mul_assoc, ← mul_sum]
  rcases h with h | h
  · simp only [avg_chain dc M hG htv htz hvz h]
    have hd : Disjoint ({v} : Finset ι) (Y ∪ Z) := by simp [hvy, hvz]
    simpa only [sum_off_one, singleton_union] using congrArg
      (fun a => cond M.joint Z {t} z * a)
      (avg_marg M.joint (t := t) (by simpa using htv : t ∉ ({v} : Finset ι)) hd z)
  · simp only [avg_ignore dc M hG htv hty hvy hvz hyz h, ← sum_mul]
    rw [sum_cond_one M.joint (by simp [htv.symm, hvz] : v ∉ insert t Z) z
      (pos_joint M _ z), one_mul]

end Probabilities

section Bindings

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem eval_binding {V : Fin n → Type} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (M : Model G V) (hR : Binding R t y) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = value M t {y} (R 2 ∪ R 3) x := by
  have pair : ∀ z : ∀ j, V j, cond M.joint (R 2) (insert t (R 3)) z *
      cond M.joint (R 3) {t} z = cond M.joint (R 2 ∪ R 3) {t} z := by
    intro z
    simpa only [union_singleton] using chain_sets M (R 2) (R 3) {t} z
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    hR.treatment, hR.outcome, singleton_union, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, ← mul_assoc, pair]
  rfl

theorem binding_disjoint (hR : Binding R t y) :
    t ∉ ({y} : Finset (Fin n)) ∧ t ∉ R 2 ∪ R 3 ∧
      Disjoint ({y} : Finset (Fin n)) (R 2 ∪ R 3) := by
  rw [← disjoint_singleton_left, ← disjoint_singleton_left, ← hR.treatment,
    ← hR.outcome, disjoint_union_right, disjoint_union_right]
  exact ⟨hR.disjoint 0 1 (by decide), ⟨hR.disjoint 0 2 (by decide),
    hR.disjoint 0 3 (by decide)⟩, hR.disjoint 1 2 (by decide), hR.disjoint 1 3 (by decide)⟩

theorem binding_remove (hR : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have sub : ∀ j, remove R i v j ⊆ R j := by
    intro j
    by_cases hj : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact sdiff_subset
    · rw [remove, Function.update_of_ne hj]
  refine ⟨?_, ?_, fun j k hjk => disjoint_of_subset_left (sub j)
    (disjoint_of_subset_right (sub k) (hR.disjoint j k hjk))⟩
  · rw [remove, Function.update_of_ne, hR.treatment]
    exact fun h => (by have := congrArg Fin.val h; simp at this)
  · rw [remove, Function.update_of_ne, hR.outcome]
    exact fun h => (by have := congrArg Fin.val h; simp at this)

-- The role sets were disjoint, so precisely v was lost from their union.
theorem union_remove (hR : Binding R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) :
    R 2 ∪ R 3 = insert v (remove R i v 2 ∪ remove R i v 3) ∧
      v ∉ remove R i v 2 ∪ remove R i v 3 := by
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl | rfl
  · change v ∈ R 2 at hv
    change R 2 ∪ R 3 = insert v ((R 2 \ {v}) ∪ R 3) ∧ v ∉ (R 2 \ {v}) ∪ R 3
    have h3 := disjoint_left.mp (hR.disjoint 2 3 (by decide)) hv
    rw [sdiff_singleton_eq_erase, ← insert_union, insert_erase hv]
    simp [h3]
  · change v ∈ R 3 at hv
    change R 2 ∪ R 3 = insert v (R 2 ∪ (R 3 \ {v})) ∧ v ∉ R 2 ∪ (R 3 \ {v})
    have h2 := disjoint_left.mp (hR.disjoint 3 2 (by decide)) hv
    rw [sdiff_singleton_eq_erase, ← union_insert, insert_erase hv]
    simp [h2]

theorem drop_sep (i : Fin 2) (v : Fin n)
    (hr : Binding (remove R i v) t y) (hd : (D i).HoldsSets G (isolateRole R i v)) :
    DSep G {t} {v} (remove R i v 2 ∪ remove R i v 3) ∨
    DSep G {y} {v} (insert t (remove R i v 2 ∪ remove R i v 3)) := by
  have same : ∀ j : Fin 2, D j = D 0 := Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  rw [same i] at hd
  change (Crit.or (.dsep ⟨[], []⟩ [0] [4] [2, 3])
    (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])).HoldsSets G (isolateRole R i v) at hd
  simp only [Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hd
  rw [← singleton_union, ← hr.treatment, ← hr.outcome]
  exact hd

end Bindings

theorem sufficient : Formula.SetSufficient F (C.pruned D) := by
  intro dc n G hG R t y hR hp
  change Crit.Pruned C D G R at hp
  induction hp with
  | base R hc =>
    intro card M x
    obtain ⟨hty, htz, hyz⟩ := binding_disjoint hR
    simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
      under_empty, hR.treatment, hR.outcome] at hc
    rw [eval_binding M hR, M.effect_eq_cond hG]
    exact identify_sum (dc n card) M hG hty htz hyz hc x
  | step R i v hv hd _ ih =>
    intro card M x
    have hr := binding_remove hR i v
    obtain ⟨hty, htz, hyz⟩ := binding_disjoint hR
    obtain ⟨he, hvz⟩ := union_remove hR i v hv
    rw [he, mem_insert, not_or] at htz
    rw [he, disjoint_insert_right] at hyz
    rw [← ih hr card M x, eval_binding M hR, eval_binding M hr, he]
    exact value_insert (dc n card) M hG hty htz.1 htz.2 hyz.1 hvz hyz.2 (drop_sep i v hr hd) x

end Front

namespace Adjust

def F : Formula (Fin 3) := (.sum {2} (.mul (.prob 2 {0}) (.prob 1 {2})))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- When a variable `B` may be removed, from A: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]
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

/-- Either independence allows averaging over A given T and W, even
though the outcome factor conditions only on A and W. -/
theorem average {T Y A W : Finset ι}
    (hTA : Disjoint T A) (hYA : Disjoint Y A) (hTW : Disjoint T W)
    (hYW : Disjoint Y W) (hAW : Disjoint A W)
    (hs : DSep G T A W ∨ DSep G Y A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A (T ∪ W) z * cond M.joint Y (A ∪ W) z =
      cond M.joint Y W x := by
  rcases hs with ht | hy
  · simp only [obs_rule1 M dc hG hTA.symm hAW hTW ht.symm]
    exact total M hYA.symm hAW x
  · have hone := weights_one M (disjoint_union_right.mpr ⟨hTA.symm, hAW⟩) x
    calc
      _ = ∑ z ∈ off A x, cond M.joint A (T ∪ W) z * cond M.joint Y W x := by
        refine sum_congr rfl fun z hz => ?_
        rw [obs_rule1 M dc hG hYA hYW hAW hy z,
          cond_congr M.joint Y W (fixed_off (disjoint_union_right.mpr ⟨hYA.symm, hAW⟩) hz)]
      _ = _ := by rw [← Finset.sum_mul, hone, one_mul]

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

/-- Factor out P(A | T) and average the two remaining factors over v. -/
theorem adjust_remove {T Y A : Finset ι} {v : ι}
    (hv : v ∉ A) (ht : Disjoint T ({v} ∪ A)) (hy : Disjoint Y ({v} ∪ A))
    (hs : DSep G T {v} A ∨ DSep G Y {v} A) (x : ∀ j, V j) :
    adjust M T Y ({v} ∪ A) x = adjust M T Y A x := by
  obtain ⟨htv, hta⟩ := disjoint_union_right.mp ht
  obtain ⟨hyv, hya⟩ := disjoint_union_right.mp hy
  have hva : Disjoint {v} A := disjoint_singleton_left.mpr hv
  unfold adjust
  rw [split_off hv]
  refine sum_congr rfl fun z _ => ?_
  rw [← average M dc hG htv hyv hta hya hva hs z, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have e := cond_congr M.joint A T (fixed_off (disjoint_union_right.mpr ⟨hva, htv.symm⟩) hw)
  rw [← e, union_comm T A, ← mul_assoc, chain, union_comm A {v}]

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

theorem sufficient : Formula.SetSufficient F (C.pruned D) := by
  intro dc n G hG R t y hb hp card M x
  simp only [F, Formula.bindSets, singleton_biUnion]
  change adjust M (R 0) (R 1) (R 2) x = M.effect t y x
  change Crit.Pruned C D G R at hp
  induction hp with
  | base R hc =>
    have hty := hb.disjoint 0 1 (by decide)
    have hta := hb.disjoint 0 2 (by decide)
    have hya := hb.disjoint 1 2 (by decide)
    simp [C, Crit.HoldsSets, Mut.graphSets, roleUnion] at hc
    simp only [hb.treatment, hb.outcome] at hty hta hya hc ⊢
    exact adjust_base M (dc n card) hG hty hta hya hc x
  | step R i v hv hd _ ih =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change v ∈ R 2 at hv
    let S := remove R 0 v
    have e0 : S 0 = R 0 := rfl
    have e1 : S 1 = R 1 := rfl
    have e2 : S 2 = R 2 \ {v} := rfl
    have sub (j : Fin 3) : S j ⊆ R j := by
      by_cases hj : j = 2
      · subst j
        rw [e2]
        exact sdiff_subset
      · change Function.update R 2 (R 2 \ {v}) j ⊆ R j
        rw [Function.update_of_ne hj]
    have hb' : Binding S t y :=
      ⟨e0.trans hb.treatment, e1.trans hb.outcome, fun j k hjk =>
        disjoint_of_subset_left (sub j)
          (disjoint_of_subset_right (sub k) (hb.disjoint j k hjk))⟩
    have hs : DSep G (R 0) {v} (S 2) ∨ DSep G (R 1) {v} (S 2) := by
      simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      exact hd
    have eu : {v} ∪ S 2 = R 2 := by
      rw [e2, sdiff_singleton_eq_erase, singleton_union, insert_erase hv]
    have hv' : v ∉ S 2 := by simp [e2]
    have ht : Disjoint (R 0) ({v} ∪ S 2) := eu.symm ▸ hb.disjoint 0 2 (by decide)
    have hy : Disjoint (R 1) ({v} ∪ S 2) := eu.symm ▸ hb.disjoint 1 2 (by decide)
    rw [← eu, adjust_remove M (dc n card) hG hv' ht hy hs x]
    exact ih hb'

end Adjust

section GraphFacts

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}

-- Iterating an extensive operation on a finite set reaches a fixed point.
theorem closure_fixed (f : Finset ι → Finset ι)
    (hf : ∀ S, S ⊆ f S) (S : Finset ι) :
    f (f^[Fintype.card ι] S) = f^[Fintype.card ι] S := by
  have grow : ∀ k : ℕ, f (f^[k] S) ≠ f^[k] S → k < (f (f^[k] S)).card := by
    intro k
    induction k with
    | zero =>
      intro h
      exact lt_of_le_of_lt (Nat.zero_le _)
        (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm h⟩))
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro h
      have prev : f (f^[k] S) ≠ f^[k] S := by
        intro he
        exact h (congrArg f he)
      exact lt_of_le_of_lt (Nat.succ_le_of_lt (ih prev))
        (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm h⟩))
  by_contra h
  exact (not_lt_of_ge (card_le_univ _)) (grow _ h)

omit [Fintype ι] [DecidableEq ι] in
theorem iterate_invariant (f : Finset ι → Finset ι)
    (P : Finset ι → Prop) (step : ∀ S, P S → P (f S))
    {S : Finset ι} (start : P S) (k : ℕ) : P (f^[k] S) := by
  induction k with
  | zero => exact start
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step _ ih

-- After cutting incoming edges to t, it is isolated in the ancestral
-- moral graph whenever it is not an ancestor of y.
theorem separated_of_nonancestor {t y : ι} (hty : t ≠ y)
    (hna : t ∉ ancestors G {y}) : DSep (bar G {t}) {t} {y} ∅ := by
  let A := ancestors G {y}
  let H := bar G {t}
  let U := ancestors H {t, y}
  have hy : y ∈ A :=
    iterate_invariant (addParents G) (fun S => y ∈ S)
      (fun _ h => mem_union_left _ h) (mem_singleton_self y) _
  have closed : addParents G A = A :=
    closure_fixed (addParents G) (fun _ _ h => mem_union_left _ h) _
  have parent : ∀ {i j}, i ∈ A → j ∈ H i → j ∈ A := by
    intro i j hi hj
    have hi' : i ≠ t := fun e => hna (e ▸ hi)
    have hj' : j ∈ G i := by simpa [H, bar, hi'] using hj
    exact closed ▸ (show j ∈ addParents G A from
      mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj'⟩))
  have root : H t = ∅ := by simp [H, bar]
  have sub : U ⊆ insert t A := by
    apply iterate_invariant (addParents H) (fun S => S ⊆ insert t A)
    · intro S hS j hj
      rcases mem_union.mp hj with h | h
      · exact hS h
      obtain ⟨_, i, hi, hp⟩ := mem_filter.mp h
      rcases mem_insert.mp (hS hi) with rfl | hi'
      · simp [root] at hp
      exact mem_insert_of_mem (parent hi' hp)
    · simp [hy]
  have out : ∀ i ∈ U, t ∉ H i := by
    intro i hi ht
    rcases mem_insert.mp (sub hi) with rfl | hi'
    · simp [root] at ht
    exact hna (parent hi' ht)
  have iso : ∀ i j, moralAdj H U i j → i ≠ t ∧ j ≠ t := by
    rintro i j ⟨hi, hj, h⟩
    constructor
    · rintro rfl
      rcases h with h | h | ⟨c, hc, ht, _⟩
      · simp [root] at h
      · exact out _ hj h
      · exact out c hc ht
    · rintro rfl
      rcases h with h | h | ⟨c, hc, _, ht⟩
      · exact out _ hi h
      · simp [root] at h
      · exact out c hc ht
  have avoid : ∀ (i j : ι), i ≠ j → (i = t ∨ j = t) →
      j ∉ (addNeighbours H U ∅)^[Fintype.card ι] {i} := by
    intro i j hij h
    rcases h with rfl | rfl
    · have fix : addNeighbours H U ∅ {i} = {i} := by
        ext k
        simp [addNeighbours]
        exact fun e => ((iso i k e).1 rfl).elim
      rw [Function.iterate_fixed fix]
      exact fun e => hij (mem_singleton.mp e).symm
    · apply iterate_invariant (addNeighbours H U ∅) (fun S => j ∉ S)
      · intro S hS hj
        rcases mem_union.mp hj with h | h
        · exact hS h
        obtain ⟨_, _, k, _, e⟩ := mem_filter.mp h
        exact (iso k j e).2 rfl
      · simp [Ne.symm hij]
  unfold DSep DSepDir
  simp only [union_empty, sdiff_empty, singleton_union, disjoint_singleton_right]
  rw [show ({y, t} : Finset ι) = {t, y} by ext; simp [or_comm]]
  exact ⟨avoid t y hty (.inl rfl), avoid y t hty.symm (.inr rfl)⟩

end GraphFacts

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) {X S K W T Y A B : Finset ι}

-- Split an assignment sum into successive sums over two disjoint blocks.
lemma sum_off_union (h : Disjoint A B) (x : ∀ j, V j)
    (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off (A ∪ B) x, f z = ∑ q ∈ off A x, ∑ z ∈ off B q, f z := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp only [union_empty, off_empty, Finset.sum_singleton]
  | @insert i B hi ih =>
    obtain ⟨hiA, hab⟩ := disjoint_insert_right.mp h
    rw [union_insert, sum_off_insert (by simp [hi, hiA] : i ∉ A ∪ B), ih hab]
    simp only [sum_off_insert hi]

lemma off_agree {z x : ∀ j, V j} (hz : z ∈ off W x) (h : Disjoint W K) :
    ∀ i ∈ K, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_left.mp h.symm hi)

lemma sum_marg_union (f : (∀ j, V j) → ℝ) (h : Disjoint W K)
    (x : ∀ j, V j) :
    ∑ z ∈ off W x, marg f (W ∪ K) z = marg f K x := by
  induction W using Finset.induction_on with
  | empty => simp only [empty_union, off_empty, Finset.sum_singleton]
  | @insert i W hi ih =>
    obtain ⟨hiK, hw⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert f (by simp [hi, hiK] : i ∉ W ∪ K)]
    exact ih hw

-- Intervene on X, observe K, and evaluate the event S.
def pr (X S K : Finset ι) (z : ∀ j, V j) : ℝ :=
  cond (M.doJoint X z) S K z

lemma pr_const (hx : Disjoint W X) (hs : Disjoint W S) (hk : Disjoint W K)
    {z x : ∀ j, V j} (hz : z ∈ off W x) :
    pr M X S K z = pr M X S K x := by
  unfold pr
  rw [M.doJoint_congr X (off_agree hz hx)]
  exact cond_congr _ _ _ (off_agree hz (disjoint_union_right.mpr ⟨hs, hk⟩))

lemma pr_empty (X K : Finset ι) (z : ∀ j, V j) : pr M X ∅ K z = 1 := by
  rw [pr, cond, empty_union, div_self (M.marg_doJoint_pos X K z).ne']

lemma pr_chain (X W S K : Finset ι) (z : ∀ j, V j) :
    pr M X W K z * pr M X S (W ∪ K) z = pr M X (W ∪ S) K z := by
  unfold pr cond
  rw [union_left_comm S W K, union_assoc W S K, div_mul_div_comm,
    mul_comm (marg _ K z), mul_div_mul_left _ _ (M.marg_doJoint_pos X (W ∪ K) z).ne']

lemma pr_marg (hx : Disjoint W X) (hs : Disjoint W S) (hk : Disjoint W K)
    (x : ∀ j, V j) :
    ∑ z ∈ off W x, pr M X (W ∪ S) K z = pr M X S K x := by
  unfold pr cond
  rw [union_assoc W S K, ← sum_marg_union (M.doJoint X x)
    (disjoint_union_right.mpr ⟨hs, hk⟩) x, Finset.sum_div]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [M.doJoint_congr X (off_agree hz hx), marg_congr _ K (off_agree hz hk)]

lemma pr_total (hx : Disjoint W X) (hs : Disjoint W S) (hk : Disjoint W K)
    (x : ∀ j, V j) :
    pr M X S K x = ∑ z ∈ off W x, pr M X W K z * pr M X S (W ∪ K) z := by
  simp only [pr_chain, pr_marg M hx hs hk]

lemma pr_norm (hx : Disjoint W X) (hk : Disjoint W K) (x : ∀ j, V j) :
    ∑ z ∈ off W x, pr M X W K z = 1 := by
  simpa only [union_empty, pr_empty] using pr_marg M hx (disjoint_empty_right W) hk x

variable {C' D' E : Finset ι}

-- D-separation remains true on shrinking the endpoints and moving
-- some of them into the conditioning set.
omit [Fintype ι] [DecidableEq ι] in
lemma iter_subset {f g : Finset ι → Finset ι}
    (h : ∀ S R, S ⊆ R → f S ⊆ g R) (h₀ : X ⊆ Y) (n : ℕ) :
    f^[n] X ⊆ g^[n] Y := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h _ _ ih

lemma dir_small (h : DSepDir G X Y K) (ha : A ⊆ X) (hb : B ⊆ Y)
    (hk : K ⊆ W) (hw : W ⊆ X ∪ Y ∪ K) : DSepDir G A B W := by
  have sub : A ∪ B ∪ W ⊆ X ∪ Y ∪ K :=
    union_subset (Subset.trans (union_subset_union ha hb) subset_union_left) hw
  have anc : ancestors G (A ∪ B ∪ W) ⊆ ancestors G (X ∪ Y ∪ K) := by
    apply iter_subset _ sub
    intro S R hs j hj
    rcases mem_union.mp hj with m | m
    · exact mem_union_left _ (hs m)
    obtain ⟨_, i, hi, he⟩ := mem_filter.mp m
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hs hi, he⟩)
  refine disjoint_of_subset_right (sdiff_subset_sdiff hb hk)
    (disjoint_of_subset_left ?_ h)
  apply iter_subset _ (sdiff_subset_sdiff ha hk)
  intro S R hs j hj
  rcases mem_union.mp hj with hj | hj
  · exact mem_union_left _ (hs hj)
  obtain ⟨_, hz, i, hi, hiA, hjA, he⟩ := mem_filter.mp hj
  refine mem_union_right _ (mem_filter.mpr
    ⟨mem_univ _, fun m => hz (hk m), i, hs hi, anc hiA, anc hjA, ?_⟩)
  rcases he with he | he | ⟨c, hc, hi', hj'⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl he)
  · exact Or.inr (Or.inr ⟨c, anc hc, hi', hj'⟩)

lemma smaller (h : DSep G X Y K) (ha : A ⊆ X) (hb : B ⊆ Y)
    (hk : K ⊆ W) (hw : W ⊆ X ∪ Y ∪ K) : DSep G A B W :=
  ⟨dir_small h.1 ha hb hk hw, dir_small h.2 hb ha hk (by rwa [union_comm Y X])⟩

lemma partLeft (h : DSep G (A ∪ B) Y K) : DSep G A Y K :=
  smaller h subset_union_left Subset.rfl Subset.rfl subset_union_right

lemma partRight (h : DSep G (A ∪ B) Y K) : DSep G B Y K :=
  smaller h subset_union_right Subset.rfl Subset.rfl subset_union_right

lemma weak (h : DSep G (A ∪ B) Y K) : DSep G A Y (B ∪ K) :=
  smaller h subset_union_left Subset.rfl subset_union_right
    (union_subset_union (Subset.trans subset_union_right subset_union_left) Subset.rfl)

-- Conditional averaging as an operator on functions of the assignment.
def av (S : Finset ι) (g f : (∀ j, V j) → ℝ) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off S x, g z * f z

lemma tot (hx : Disjoint W X) (hs : Disjoint W S) (hk : Disjoint W K) :
    av W (pr M X W K) (pr M X S (W ∪ K)) = pr M X S K :=
  funext fun x => (pr_total M hx hs hk x).symm

lemma tot0 (hx : Disjoint W X) (hs : Disjoint W S) :
    av W (pr M X W ∅) (pr M X S W) = pr M X S ∅ := by
  simpa only [union_empty] using tot M hx hs (disjoint_empty_right _)

lemma kill (hk : Disjoint W K) (h : Disjoint W (X ∪ S ∪ A)) :
    av W (pr M ∅ W K) (pr M X S A) = pr M X S A := by
  obtain ⟨h', ha⟩ := disjoint_union_right.mp h
  obtain ⟨hx, hs⟩ := disjoint_union_right.mp h'
  funext x
  rw [av, ← one_mul (pr M X S A x), ← pr_norm M (disjoint_empty_right _) hk x, sum_mul]
  exact sum_congr rfl fun z hz => congrArg _ (pr_const M hx hs ha hz)

lemma flatten (h : Disjoint B (X ∪ A ∪ K))
    (g f : (∀ j, V j) → ℝ) (x : ∀ j, V j) :
    av A (pr M X A K) (av B g f) x =
      ∑ z ∈ off (A ∪ B) x, pr M X A K z * (g z * f z) := by
  obtain ⟨h', hk⟩ := disjoint_union_right.mp h
  obtain ⟨hx, ha⟩ := disjoint_union_right.mp h'
  rw [sum_off_union ha.symm]
  unfold av
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [pr_const M hx ha hk hz]

lemma swapAv (hab : Disjoint A B) (hak : Disjoint A K) (hbw : Disjoint B W)
    (f : (∀ j, V j) → ℝ) :
    av A (pr M ∅ A W) (av B (pr M ∅ B K) f) =
    av B (pr M ∅ B K) (av A (pr M ∅ A W) f) := by
  funext x
  rw [flatten M (by simpa only [empty_union, disjoint_union_right] using And.intro hab.symm hbw),
      flatten M (by simpa only [empty_union, disjoint_union_right] using And.intro hab hak),
      union_comm A B]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma splitAv (hab : Disjoint A B) (hbk : Disjoint B K)
    (f : (∀ j, V j) → ℝ) :
    av (A ∪ B) (pr M ∅ (A ∪ B) K) f =
    av A (pr M ∅ A K) (av B (pr M ∅ B (A ∪ K)) f) := by
  funext x
  rw [flatten M (by simpa only [empty_union, disjoint_union_right] using And.intro hab.symm hbk)]
  simp only [av, ← mul_assoc, pr_chain]

lemma reverseAv (hab : Disjoint A B) (hak : Disjoint A K) (hbk : Disjoint B K)
    (f : (∀ j, V j) → ℝ) :
    av A (pr M ∅ A K) (av B (pr M ∅ B (A ∪ K)) f) =
    av B (pr M ∅ B K) (av A (pr M ∅ A (B ∪ K)) f) := by
  rw [← splitAv M hab hbk, ← splitAv M hab.symm hak, union_comm]

def expr (T Y A B : Finset ι) :=
  av B (pr M ∅ B T) (av A (pr M ∅ A B)
    (av T (pr M ∅ T A) (pr M ∅ Y (T ∪ (A ∪ B)))))

lemma obs (A K : Finset ι) : pr M ∅ A K = cond M.joint A K := by
  funext x
  rw [pr, M.doJoint_empty]

lemma eval_expr {R : Fin 4 → Finset ι} (hab : Disjoint (R 2) (R 3))
    (hat : Disjoint (R 2) (R 0)) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = expr M (R 0) (R 1) (R 2) (R 3) x := by
  rw [expr, flatten M (by simpa only [empty_union, disjoint_union_right] using And.intro hab hat),
    union_comm (R 3) (R 2)]
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, SetFormula.eval_sum,
    SetFormula.eval_mul, SetFormula.eval_prob, av, obs, off]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

lemma dropO (h : DSep G S W K) (hsw : Disjoint S W) (hs : Disjoint S K)
    (hw : Disjoint W K) : pr M ∅ S (W ∪ K) = pr M ∅ S K := by
  funext z
  exact dc.rule1 G hG M ∅ S W K z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hsw hs hw (by simpa using h)

lemma indep (h : DSep G S W ∅) (hsw : Disjoint S W) :
    pr M ∅ S W = pr M ∅ S ∅ := by
  simpa only [union_empty] using dropO M dc hG h hsw (by simp) (by simp)

lemma exchangeO (h : DSep (under G W) S W K) (hsw : Disjoint S W)
    (hs : Disjoint S K) (hw : Disjoint W K) : pr M ∅ S (W ∪ K) = pr M W S K := by
  funext z
  simpa only [pr, empty_union] using dc.rule2 G hG M ∅ S W K z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hsw hs hw (by simpa using h)

lemma exch (h : DSep (under G W) S W ∅) (hsw : Disjoint S W) :
    pr M ∅ S W = pr M W S ∅ := by
  simpa only [union_empty] using exchangeO M dc hG h hsw (by simp) (by simp)

lemma dismiss (h : DSep (bar G W) S W ∅) (hsw : Disjoint S W) :
    pr M W S ∅ = pr M ∅ S ∅ := by
  funext z
  simpa only [pr, empty_union] using dc.rule3 G hG M ∅ S W ∅ z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hsw (by simp) (by simp) (by simpa using h)

lemma given (h : DSep (bar G X) S W (X ∪ K)) (hsw : Disjoint S W)
    (hs : Disjoint S K) (hw : Disjoint W K) (hxs : Disjoint X S)
    (hxw : Disjoint X W) (hxk : Disjoint X K) :
    pr M X S (W ∪ K) = pr M X S K := by
  funext z
  exact dc.rule1 G hG M X S W K z z (fun _ _ => rfl) hxs hxw hxk hsw hs hw h

lemma given0 (h : DSep (bar G X) S W X) (hsw : Disjoint S W)
    (hxs : Disjoint X S) (hxw : Disjoint X W) :
    pr M X S W = pr M X S ∅ := by
  simpa only [union_empty] using given M dc hG (K := ∅) (by simpa using h)
    hsw (by simp) (by simp) hxs hxw (by simp)

-- Invariance of the joint law implies invariance of the conditional.
lemma stableT (h : DSep (bar G B) B (T ∪ A) ∅) (hbt : Disjoint B T)
    (hba : Disjoint B A) : pr M B T A = pr M ∅ T A := by
  have both := dismiss M dc hG h.symm (disjoint_union_right.mpr ⟨hbt,hba⟩).symm
  have one := dismiss M dc hG (partRight h.symm) hba.symm
  funext z
  have eq (U : Finset ι) (e : pr M B U ∅ = pr M ∅ U ∅) :
      marg (M.doJoint B z) U z = marg (M.doJoint ∅ z) U z := by
    simpa only [pr, cond, union_empty, marg_empty, M.sum_doJoint hG, div_one]
      using congrFun e z
  rw [pr, pr, cond, cond, eq _ both, eq _ one]

-- Exchange B under do(T), then remove the action on T under do(B).
lemma mediate
    (h2 : DSep (under (bar G T) B) Y B (T ∪ K))
    (h3 : DSep (bar G (T ∪ B)) T Y (B ∪ K))
    (hn : Disjoint T (ancestors (bar G B) K))
    (hty : Disjoint T Y) (htb : Disjoint T B) (htk : Disjoint T K)
    (hyb : Disjoint Y B) (hyk : Disjoint Y K) (hbk : Disjoint B K) :
    pr M T Y (B ∪ K) = pr M B Y K := by
  have cut : bar (bar G B) T = bar G (T ∪ B) := by
    funext i
    by_cases hi : i ∈ T <;> simp [bar, hi]
  funext z
  have l := dc.rule2 G hG M T Y B K z z (fun _ _ => rfl)
    hty htb htk hyb hyk hbk h2
  have r := dc.rule3 G hG M B Y T K z z (fun _ _ => rfl)
    hyb.symm htb.symm hbk hty.symm hyk htk
    (by rw [sdiff_eq_self_of_disjoint hn, cut]; exact h3.symm)
  rw [union_comm B T] at r
  exact l.trans r

omit dc hG
/-- Randomize treatment using a fixed row of its original table. -/
noncomputable def randomized (t : Finset ι) (x : ∀ i, V i) : Model (bar G t) V where
  cpt i w := if i ∈ t then M.cpt i x else M.cpt i w
  local_ i w w' e := by
    by_cases h : i ∈ t
    · simp [h]
    · simp only [ite_eq_right h]
      exact M.local_ i w w' (by simpa [bar,h] using e)
  pos i w v := by split <;> exact M.pos _ _ _
  norm i w := by split <;> exact M.norm _ _

theorem randomized_do (t : Finset ι) (x z : ∀ i, V i) :
    (randomized M t x).doJoint t z = M.doJoint t z := by
  funext w
  unfold Model.doJoint
  split
  · apply prod_congr rfl
    intro i hi
    have hit : i ∉ t := by simpa using (mem_sdiff.mp hi).2
    simp [randomized,hit]
  · rfl

/- In the randomized model Rule 3 removes the intervention even
when S contains descendants of the randomized roots. -/
include dc hG in
theorem constant_do {t U : Finset ι}
    (htu : Disjoint t U) (hts : Disjoint t S) (hus : Disjoint U S)
    (hs : DSep (bar G t) t U S) {x z : ∀ i, V i} (hz : z ∈ off t x) :
    pr M t U S z = pr M t U S x := by
  let K := bar G t
  let N := randomized M t x
  have hk : Acyclic K := by
    obtain ⟨r,hr⟩ := hG
    refine ⟨r,fun i j hj => hr i j ?_⟩
    by_cases hi : i ∈ t <;> simp [K,bar,hi] at hj
    exact hj
  have cut : bar K (t \ ancestors K S) = K := by
    funext i
    by_cases hi : i ∈ t <;> simp [K,bar,hi]
  have eq : pr M t U S = pr N ∅ U S := by
    funext w
    have e := dc.rule3 K hk N ∅ U t S w w (fun _ _ => rfl)
      (by simp) (by simp) (by simp) htu.symm hus hts (by
        rw [bar_empty,cut,empty_union]
        exact hs.symm)
    rw [empty_union,show N.doJoint t w = M.doJoint t w from randomized_do M t x w] at e
    exact e
  rw [eq]
  exact pr_const N (disjoint_empty_right _) htu hts hz

include dc hG

-- The two B-weights agree, or the averaged function is constant on B.
lemma outer (hty : Disjoint T Y) (htb : Disjoint T B) (htk : Disjoint T K)
    (hyb : Disjoint Y B) (hyk : Disjoint Y K) (hbk : Disjoint B K)
    (hn : Disjoint T (ancestors (bar G B) K))
    (h2 : DSep (under (bar G T) B) Y B (T ∪ K))
    (h3 : DSep (bar G (T ∪ B)) T Y (B ∪ K))
    (halt : DSep (under G T) B T K ∨ DSep (bar G B) Y B K) :
    av B (pr M ∅ B (T ∪ K)) (pr M B Y K) = pr M T Y K := by
  have e := mediate M dc hG h2 h3 hn hty htb htk hyb hyk hbk
  have main := tot M htb.symm hyb.symm hbk
  rw [e] at main
  rcases halt with h | h
  · rw [exchangeO M dc hG h htb.symm hbk htk, main]
  · have c (X S : Finset ι) (hx : Disjoint B X) (hs : Disjoint B S) :
        av B (pr M X B S) (pr M B Y K) = pr M B Y K := by
      funext x
      rw [av, ← one_mul (pr M B Y K x), ← pr_norm M hx hs x, sum_mul]
      refine sum_congr rfl fun z hz => ?_
      rw [constant_do M dc hG hyb.symm hbk hyk h.symm hz]
    rw [← main, c ∅ _ (by simp) (disjoint_union_right.mpr ⟨htb.symm, hbk⟩),
      c T _ htb.symm hbk]

lemma outerB (hty : Disjoint T Y) (htb : Disjoint T B) (hyb : Disjoint Y B)
    (h2 : DSep (under (bar G T) B) Y B T) (h3 : DSep (bar G (T ∪ B)) T Y B)
    (halt : DSep (under G T) B T ∅ ∨ DSep (bar G B) Y B ∅) :
    av B (pr M ∅ B T) (pr M B Y ∅) = pr M T Y ∅ := by
  simpa only [union_empty] using outer M dc hG (K := ∅) hty htb (by simp) hyb
    (by simp) (by simp) (by simp) (by simpa using h2) (by simpa using h3) halt

omit dc hG in
lemma ignoreO (hwk : Disjoint W K) (hws : Disjoint W S) (hwa : Disjoint W A) :
    av W (pr M ∅ W K) (pr M ∅ S A) = pr M ∅ S A := by
  exact kill M hwk (by rw [empty_union]; exact disjoint_union_right.mpr ⟨hws,hwa⟩)

omit [Fintype ι] dc hG in
lemma dj (h : Disjoint X A) (g : Disjoint X B) :
    Disjoint X (A ∪ B) := disjoint_union_right.mpr ⟨h,g⟩

omit [Fintype ι] dc hG in
lemma jd (h : Disjoint A X) (g : Disjoint B X) :
    Disjoint (A ∪ B) X := disjoint_union_left.mpr ⟨h,g⟩

-- The inner treatment average reduces to the ordinary outcome given A and B.
lemma reduce (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (h : DSep G T B A ∨ DSep G T Y (A ∪ B)) :
    expr M T Y A B = Adjust.adjust M T Y B := by
  have inner : av T (pr M ∅ T A) (pr M ∅ Y (T ∪ (A ∪ B))) = pr M ∅ Y (A ∪ B) := by
    rcases h with h | h
    · have w := dropO M dc hG h htb hta hab.symm
      rw [union_comm B A] at w
      rw [← w, tot M (by simp) hty (dj hta htb)]
    · rw [dropO M dc hG h.symm hty.symm (dj hya hyb) (dj hta htb),
        ignoreO M hta hty (dj hta htb)]
  rw [expr, inner, tot M (by simp) hya.symm hab, obs, obs]
  rfl

lemma viaA (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hs : DSep G Y B (T ∪ A)) (halt : DSep G Y A ∅ ∨ DSep G A B ∅ ∨ DSep G T B ∅) :
    expr M T Y A B = pr M ∅ Y ∅ := by
  rw [expr, show T ∪ (A ∪ B) = B ∪ (T ∪ A) by ac_rfl,
    dropO M dc hG hs hyb (dj hty.symm hya) (dj htb.symm hab.symm),
    tot M (by simp) hty hta]
  have endA := tot0 M (disjoint_empty_right _) hya.symm
  have endB := ignoreO M htb.symm hyb.symm (disjoint_empty_right _)
  rcases halt with h | h | h
  · rw [indep M dc hG h hya, ignoreO M hab hya.symm (by simp), endB]
  · rw [indep M dc hG h hab, endA, endB]
  · have rev := reverseAv M hab.symm (disjoint_empty_right _) (disjoint_empty_right _)
      (pr M ∅ Y A)
    simp only [union_empty] at rev
    rw [indep M dc hG h.symm htb.symm, rev, ignoreO M hab.symm hyb.symm hab.symm, endA]

lemma directMed (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (h1 : DSep (under G T) T B ∅)
    (h2 : DSep (under (bar G T) B) B Y T)
    (h3 : DSep (bar G (T ∪ B)) T Y B)
    (h4 : DSep G A B ∅ ∨ DSep (bar G B) A Y B)
    (h5 : DSep (bar G B) B (T ∪ A) ∅)
    (h6 : DSep (under G B) B Y (T ∪ A)) :
    expr M T Y A B = pr M T Y ∅ := by
  have mid : av A (pr M ∅ A B) (pr M B Y A) = pr M B Y ∅ := by
    rcases h4 with h | h
    · rw [indep M dc hG h hab, ← dismiss M dc hG (partRight h5.symm) hab, tot0 M hab hya.symm]
    · rw [given0 M dc hG h.symm hya hyb.symm hab.symm,
        kill M hab (by rw [union_empty]; exact dj hab hya.symm)]
  rw [expr, show T ∪ (A ∪ B) = B ∪ (T ∪ A) by ac_rfl,
    exchangeO M dc hG h6.symm hyb (dj hty.symm hya) (dj htb.symm hab.symm),
    ← stableT M dc hG h5 htb.symm hab.symm, tot M htb hty hta, mid,
    outerB M dc hG hty htb hyb h2.symm h3 (.inl h1.symm)]

lemma viaFront {R : Fin 4 → Finset ι}
    (hta : Disjoint (R 0) (R 2)) (htb : Disjoint (R 0) (R 3))
    (hab : Disjoint (R 2) (R 3)) (hw : W_1.HoldsSets G R) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (Front.F.bindSets R).eval M.joint x := by
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hw
  simp only [F, Front.F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, ← obs,
    indep M dc hG hw.1 hta, dropO M dc hG hw.2 hta.symm hab htb]

lemma direct {R : Fin 4 → Finset ι} {t y : ι}
    (et : R 0 = {t}) (ey : R 1 = {y})
    (hty : Disjoint (R 0) (R 1)) (hta : Disjoint (R 0) (R 2)) (htb : Disjoint (R 0) (R 3))
    (hya : Disjoint (R 1) (R 2)) (hyb : Disjoint (R 1) (R 3)) (hab : Disjoint (R 2) (R 3))
    (hc : C.HoldsSets G R) (x : ∀ j, V j) :
    expr M (R 0) (R 1) (R 2) (R 3) x = M.effect t y x := by
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty, et, ey] at hc
  simp only [et,ey] at hty hta htb hya hyb ⊢
  have red := reduce M dc hG hty hta htb hya hyb hab
  have adj := Adjust.adjust_base M dc hG hty htb hyb
  have goal : M.effect t y x = pr M {t} {y} ∅ x := M.effect_eq_cond hG t y x
  rcases hc with ⟨hna, h⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3,h4,h5,h6⟩
  · have hn := separated_of_nonancestor (show t ≠ y by simpa using hty)
      (G := G) (fun m => hna ⟨t,mem_singleton_self _,m⟩)
    rcases h with ⟨h, ht | hy⟩ | ⟨h, halt⟩
    · rw [red h]
      exact adj (.inl ⟨hn, ht⟩) x
    · rw [red h]
      exact adj (.inr (.inl ⟨hn, hy.symm⟩)) x
    · rw [goal, dismiss M dc hG hn.symm hty.symm, viaA M dc hG hty hta htb hya hyb hab h halt]
  · rw [red (.inr h3)]
    exact adj (.inr (.inr ⟨h1,h2⟩)) x
  · rw [goal, directMed M dc hG hty hta htb hya hyb hab h1 h2 h3 h4 h5 h6]

-- Here A denotes the entire first block, K is the part D of the
-- second block, and C' is the part ignored by the outcome.
lemma splitInner
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (htc : Disjoint T C') (htk : Disjoint T K) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (hyc : Disjoint Y C') (hyk : Disjoint Y K)
    (hab : Disjoint A B) (hac : Disjoint A C') (hak : Disjoint A K)
    (hbc : Disjoint B C') (hbk : Disjoint B K) (hck : Disjoint C' K)
    (hc : DSep G Y C' (T ∪ (A ∪ (B ∪ K))))
    (hb : DSep (under G B) Y B (T ∪ (K ∪ A)))
    (hs : DSep (bar G B) B (T ∪ A) ∅)
    (ht : DSep (bar G B) T (B ∪ K) A) :
    av T (pr M ∅ T A) (pr M ∅ Y (T ∪ (A ∪ ((B ∪ K) ∪ C')))) =
      pr M B Y (A ∪ K) := by
  have eq := dropO M dc hG hc hyc (dj hty.symm (dj hya (dj hyb hyk)))
    (dj htc.symm (dj hac.symm (dj hbc.symm hck)))
  have turn := exchangeO M dc hG hb hyb (dj hty.symm (dj hyk hya))
    (dj htb.symm (dj hbk hab.symm))
  rw [union_comm B K] at ht
  have w := given M dc hG (weak ht.symm).symm htk hta hak.symm htb.symm hbk hab.symm
  rw [show T ∪ (A ∪ ((B ∪ K) ∪ C')) = C' ∪ (T ∪ (A ∪ (B ∪ K))) by ac_rfl, eq,
    show T ∪ (A ∪ (B ∪ K)) = B ∪ (T ∪ (K ∪ A)) by ac_rfl, turn,
    ← stableT M dc hG hs htb.symm hab.symm, ← w, tot M htb hty (dj htk hta),
    union_comm K A]

-- After moving the variable C' to the innermost average, its
-- conditional weight either matches the conditioning set of Y or
-- the outcome factor ignores C'.
lemma clean (hyc : Disjoint Y C') (hys : Disjoint Y S)
    (hcs : Disjoint C' S) (hck : Disjoint C' K)
    (h : pr M ∅ C' K = pr M ∅ C' S ∨ DSep G Y C' S) :
    av C' (pr M ∅ C' K) (pr M ∅ Y (C' ∪ S)) = pr M ∅ Y S := by
  rcases h with h | h
  · rw [h, tot M (by simp) hyc.symm hcs]
  · rw [dropO M dc hG h hyc hys hcs, ignoreO M hck hyc.symm hcs]

-- When T does not read C', commute the two averages.
lemma passT (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (htc : Disjoint T C') (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hyc : Disjoint Y C') (hac : Disjoint A C') (hbc : Disjoint B C')
    (h : DSep G T C' (A ∪ B) ∨ DSep G Y C' (T ∪ (A ∪ B))) :
    av C' (pr M ∅ C' (A ∪ B))
      (av T (pr M ∅ T A) (pr M ∅ Y (C' ∪ (T ∪ (A ∪ B))))) =
    av T (pr M ∅ T A) (pr M ∅ Y (T ∪ (A ∪ B))) := by
  have hc := dj hac.symm hbc.symm
  have ht := dj hta htb
  rw [swapAv M htc.symm hac.symm ht,
    clean M dc hG hyc (dj hty.symm (dj hya hyb)) (dj htc.symm hc) hc]
  exact h.imp_left fun hs => (dropO M dc hG hs.symm htc.symm hc ht).symm

lemma removeA (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (htc : Disjoint T C') (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hyc : Disjoint Y C') (hab : Disjoint A B) (hac : Disjoint A C') (hbc : Disjoint B C')
    (hd : (DSep G B C' A ∧ DSep G B C' (T ∪ A)) ∨
      (DSep G B C' A ∧ DSep G Y C' (T ∪ (A ∪ B))) ∨
      (DSep G T C' A ∧ DSep G T C' (A ∪ B)) ∨
      (DSep G T C' A ∧ DSep G Y C' (T ∪ (A ∪ B))) ∨
      (DSep G T C' (A ∪ B) ∧ DSep G (T ∪ (Y ∪ B)) C' A)) :
    expr M T Y (A ∪ C') B = expr M T Y A B := by
  have alt : (DSep G B C' A ∧ (DSep G B C' (T ∪ A) ∨ DSep G Y C' (T ∪ (A ∪ B)))) ∨
      (DSep G T C' A ∧ (DSep G T C' (A ∪ B) ∨ DSep G Y C' (T ∪ (A ∪ B)))) := by
    rcases hd with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩
    · exact .inl ⟨p,.inl q⟩
    · exact .inl ⟨p,.inr q⟩
    · exact .inr ⟨p,.inl q⟩
    · exact .inr ⟨p,.inr q⟩
    · exact .inr ⟨partLeft q,.inl p⟩
  rw [expr, expr, splitAv M hac hbc.symm,
    show T ∪ (A ∪ C' ∪ B) = C' ∪ (T ∪ (A ∪ B)) by ac_rfl,
    union_comm A C']
  rcases alt with ⟨h,h'⟩ | ⟨h,h'⟩
  · have e := dropO M dc hG h.symm hbc.symm hac.symm hab.symm
    rw [union_comm B A] at e
    have hc := dj htc.symm hac.symm
    rw [e, reverseAv M htc.symm hac.symm hta,
      clean M dc hG hyc (dj hty.symm (dj hya hyb)) (dj htc.symm (dj hac.symm hbc.symm)) hc]
    apply Or.imp_left _ h'
    intro s
    have eq := dropO M dc hG s.symm hbc.symm hc (dj htb.symm hab.symm)
    rw [show B ∪ (T ∪ A) = T ∪ (A ∪ B) by ac_rfl] at eq
    exact eq.symm
  · rw [dropO M dc hG h htc hta hac.symm,
      passT M dc hG hty hta htb htc hya hyb hyc hac hbc h']

lemma removeB (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (htc : Disjoint T C') (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hyc : Disjoint Y C') (hab : Disjoint A B) (hac : Disjoint A C') (hbc : Disjoint B C')
    (hd : (DSep G A C' B ∧ DSep G Y C' (T ∪ (A ∪ B))) ∨
      (DSep G T C' (A ∪ B) ∧ DSep G T C' B) ∨
      (DSep G T C' B ∧ DSep G Y C' (T ∪ (A ∪ B))) ∨
      (DSep G A C' B ∧ DSep G T C' B ∧ DSep G (T ∪ A) C' B) ∨
      (DSep G T C' B ∧ DSep G (T ∪ A) C' B ∧ DSep G (T ∪ (Y ∪ A)) C' B)) :
    expr M T Y A (B ∪ C') = expr M T Y A B := by
  have alt : (DSep G A C' B ∧ DSep G Y C' (T ∪ (A ∪ B))) ∨
      (DSep G T C' B ∧ (DSep G T C' (A ∪ B) ∨ DSep G Y C' (T ∪ (A ∪ B)))) := by
    rcases hd with h | ⟨p,q⟩ | ⟨p,q⟩ | ⟨_,p,q⟩ | ⟨p,q,_⟩
    · exact .inl h
    · exact .inr ⟨q,.inl p⟩
    · exact .inr ⟨p,.inr q⟩
    · exact .inr ⟨p,.inl (weak q)⟩
    · exact .inr ⟨p,.inl (weak q)⟩
  rw [expr, expr, splitAv M hbc htc.symm,
    show T ∪ (A ∪ (B ∪ C')) = C' ∪ (T ∪ (A ∪ B)) by ac_rfl,
    union_comm B C', union_comm B T]
  rcases alt with ⟨ha,hy⟩ | ⟨ht,h⟩
  · have hc := dj htc.symm hbc.symm
    -- The outer treatment is fixed in C' given T and B, so normalize
    -- its weight before evaluating the inner treatment average.
    have eq : av C' (pr M ∅ C' (T ∪ B))
        (av T (pr M ∅ T A) (pr M ∅ Y (T ∪ (A ∪ B)))) =
        av T (pr M ∅ T A) (pr M ∅ Y (T ∪ (A ∪ B))) := by
      funext x
      let f := av T (pr M ∅ T A) (pr M ∅ Y (T ∪ (A ∪ B)))
      have fixed (z : ∀ j, V j) (hz : z ∈ off C' x) : f z = f x := by
        let put (q u : ∀ j, V j) := fun i => if i ∈ T then u i else q i
        have mem (q u : ∀ j, V j) : put q u ∈ off T q :=
          mem_filter.mpr ⟨mem_univ _, fun i hi => ite_eq_right hi⟩
        have inv (q r u : ∀ j, V j) (hu : u ∈ off T q) : put q (put r u) = u := by
          funext i
          by_cases hi : i ∈ T
          · simp [put, hi]
          simp [put, hi, (mem_filter.mp hu).2 i hi]
        unfold f av
        refine Finset.sum_nbij' (put x) (put z) (fun u _ => mem x u) (fun u _ => mem z u)
          (inv z x) (inv x z) ?_
        intro u hu
        have hu' : u ∈ off C' (put x u) := by
          refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
          by_cases hit : i ∈ T
          · simp [put, hit]
          rw [(mem_filter.mp hu).2 i hit, (mem_filter.mp hz).2 i hi]
          exact (ite_eq_right hit).symm
        rw [pr_const M (disjoint_empty_right _) htc.symm hac.symm hu',
          pr_const M (disjoint_empty_right _) hyc.symm
            (dj htc.symm (dj hac.symm hbc.symm)) hu']
      change av C' (pr M ∅ C' (T ∪ B)) f x = f x
      rw [av, ← one_mul (f x), ← pr_norm M (disjoint_empty_right _) hc x, sum_mul]
      refine sum_congr rfl fun z hz => ?_
      rw [fixed z hz]
    rw [dropO M dc hG ha hac hab hbc.symm,
      dropO M dc hG hy hyc (dj hty.symm (dj hya hyb)) (dj htc.symm (dj hac.symm hbc.symm)),
      swapAv M hac.symm hbc.symm (dj hta.symm hab), eq]
  · rw [dropO M dc hG ht.symm htc.symm hbc.symm htb,
      reverseAv M hac.symm hbc.symm hab,
      passT M dc hG hty hta htb htc hya hyb hyc hac hbc h]

end

section Bindings

variable {k n : ℕ} {G : Graph (Fin n)} {t y : Fin n}

-- Isolating a subset preserves disjointness, including when either
-- of the new pieces is empty.
lemma bindSplit {R : Fin (k+2) → Finset (Fin n)} (hr : Binding R t y)
    (i : Fin k) {U : Finset (Fin n)} (hu : U ⊆ R i.succ.succ) :
    Binding (isolateSet R i U) t y := by
  let Q := Function.update R i.succ.succ (R i.succ.succ \ U)
  have sub (a : Fin (k+2)) : Q a ⊆ R a := by
    by_cases h : a = i.succ.succ
    · subst a
      rw [show Q i.succ.succ = R i.succ.succ \ U by simp [Q]]
      exact sdiff_subset
    · simp [Q, h]
  have apart (a : Fin (k+2)) : Disjoint (Q a) U := by
    by_cases h : a = i.succ.succ
    · subst a
      simp only [Q, Function.update_self]
      exact sdiff_disjoint
    · exact disjoint_of_subset_left (sub a) (disjoint_of_subset_right hu (hr.disjoint _ _ h))
  let Z := isolateSet R i U
  have old (a : Fin (k+2)) : Z a.castSucc = Q a := Fin.snoc_castSucc _ _ _
  have last : Z (Fin.last (k+2)) = U := Fin.snoc_last _ _
  refine ⟨?_, ?_, ?_⟩
  · change Z (0 : Fin (k+2)).castSucc = _
    rw [old]
    exact (Function.update_of_ne (show (0 : Fin (k+2)) ≠ i.succ.succ by intro h; have := congrArg Fin.val h; simp at this)
      _ _).trans hr.treatment
  · change Z (1 : Fin (k+2)).castSucc = _
    rw [old]
    exact (Function.update_of_ne (show (1 : Fin (k+2)) ≠ i.succ.succ by intro h; have := congrArg Fin.val h; simp at this)
      _ _).trans hr.outcome
  · change ∀ a b : Fin ((k+2)+1), a ≠ b → Disjoint (Z a) (Z b)
    intro a b
    cases a using Fin.lastCases <;> cases b using Fin.lastCases
    · exact fun h => (h rfl).elim
    · intro _
      rw [last, old]
      exact (apart _).symm
    · intro _
      rw [old, last]
      exact apart _
    · intro h
      rw [old, old]
      exact disjoint_of_subset_left (sub _) (disjoint_of_subset_right (sub _)
        (hr.disjoint _ _ fun e => h (congrArg Fin.castSucc e)))

lemma regroup4 (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  funext j
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide +revert
  rcases h with rfl|rfl|rfl|rfl <;> simp [regroup, roleUnion]

lemma bindThree {Q : Fin 3 → Finset (Fin n)}
    (ht : Q 0 = {t}) (hy : Q 1 = {y}) (hty : Disjoint (Q 0) (Q 1))
    (hts : Disjoint (Q 0) (Q 2)) (hys : Disjoint (Q 1) (Q 2)) :
    Binding Q t y := by
  refine ⟨ht, hy, ?_⟩
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  intro i j h
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
    first | exact (h rfl).elim | exact hty | exact hts | exact hys |
      exact hty.symm | exact hts.symm | exact hys.symm

variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

set_option maxHeartbeats 1200000 in
lemma removeEq {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  have hr' := Front.binding_remove hr i v
  rw [eval_expr M (hr.disjoint 2 3 (by decide)) (hr.disjoint 2 0 (by decide)),
      eval_expr M (hr'.disjoint 2 3 (by decide)) (hr'.disjoint 2 0 (by decide))]
  have hi := (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i
  rcases hi with rfl | rfl
  · have hq : Binding (isolateRole R 0 v) t y :=
      bindSplit hr 0 (singleton_subset_iff.mpr hv)
    have d := hq.disjoint
    simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
    have eq := removeA M dc hG
      (d 0 1 (by decide)) (d 0 2 (by decide)) (d 0 3 (by decide)) (d 0 4 (by decide))
      (d 1 2 (by decide)) (d 1 3 (by decide)) (d 1 4 (by decide))
      (d 2 3 (by decide)) (d 2 4 (by decide)) (d 3 4 (by decide)) hd
    change expr M (R 0) (R 1) ((R 2 \ {v}) ∪ {v}) (R 3) =
      expr M (R 0) (R 1) (R 2 \ {v}) (R 3) at eq
    rw [sdiff_union_of_subset (singleton_subset_iff.mpr (show v ∈ R 2 from hv))] at eq
    exact congrFun eq x
  · have hq : Binding (isolateRole R 1 v) t y :=
      bindSplit hr 1 (singleton_subset_iff.mpr hv)
    have d := hq.disjoint
    simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
    have eq := removeB M dc hG
      (d 0 1 (by decide)) (d 0 2 (by decide)) (d 0 3 (by decide)) (d 0 4 (by decide))
      (d 1 2 (by decide)) (d 1 3 (by decide)) (d 1 4 (by decide))
      (d 2 3 (by decide)) (d 2 4 (by decide)) (d 3 4 (by decide)) hd
    change expr M (R 0) (R 1) (R 2) ((R 3 \ {v}) ∪ {v}) =
      expr M (R 0) (R 1) (R 2) (R 3 \ {v}) at eq
    rw [sdiff_union_of_subset (singleton_subset_iff.mpr (show v ∈ R 3 from hv))] at eq
    exact congrFun eq x

end Bindings

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) {X S K W T Y A B L E U : Finset ι}

-- L is the original second block. It stays fixed while the two parts
-- X and K read by the outcome shrink. In the observational case X is empty.
def stage (T Y A X K L : Finset ι) :=
  av L (pr M ∅ L T) (av A (pr M ∅ A L) (pr M X Y (A ∪ K)))

lemma noAverage (K : Finset ι) (f : (∀ j, V j) → ℝ) :
    av ∅ (pr M ∅ ∅ K) f = f := by
  funext z
  simp only [av, off_empty, sum_singleton, pr_empty, one_mul]

lemma trim (hs : S ⊆ L) (ht : Disjoint T L) (hy : Disjoint Y L)
    (hx : X ⊆ S) (hk : K ⊆ S) :
    av L (pr M ∅ L T) (pr M X Y K) = av S (pr M ∅ S T) (pr M X Y K) := by
  have d : Disjoint (L \ S) S := sdiff_disjoint
  have dt := disjoint_of_subset_left (sdiff_subset (s := L) (t := S)) ht.symm
  have dy := disjoint_of_subset_left (sdiff_subset (s := L) (t := S)) hy.symm
  have e := splitAv M d.symm dt (pr M X Y K)
  rw [union_comm S (L \ S), sdiff_union_of_subset hs,
    kill M (dj d dt) (dj (dj (disjoint_of_subset_right hx d) dy)
      (disjoint_of_subset_right hk d))] at e
  exact e

lemma emptyStage (hx : X ⊆ L) (hk : K ⊆ L) (ht : Disjoint T L) (hy : Disjoint Y L) :
    stage M T Y ∅ X K L = av (X ∪ K) (pr M ∅ (X ∪ K) T) (pr M X Y K) := by
  rw [stage, noAverage, empty_union]
  exact trim M (union_subset hx hk) ht hy subset_union_left subset_union_right

lemma empty_of_noAnc (h : ¬ ∃ i ∈ A, i ∈ ancestors G A) : A = ∅ := by
  exact eq_empty_iff_forall_notMem.mpr (fun i hi => h ⟨i, hi, Front.anc_seed G A hi⟩)

omit [Fintype ι] in
lemma bar_sub (G : Graph ι) (X : Finset ι) : (bar G X).Sub G := by
  intro i
  by_cases h : i ∈ X <;> simp [bar, h]

lemma cut_dir {J : Graph ι} (sub : J.Sub G) (h : DSepDir G X Y K) :
    DSepDir J X Y K := by
  have anc : ancestors J (X ∪ Y ∪ K) ⊆ ancestors G (X ∪ Y ∪ K) := by
    apply iter_subset _ Subset.rfl
    intro S R hs j hj
    rcases mem_union.mp hj with m | m
    · exact mem_union_left _ (hs m)
    obtain ⟨_, i, hi, he⟩ := mem_filter.mp m
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hs hi, sub i he⟩)
  refine disjoint_of_subset_left ?_ h
  apply iter_subset _ Subset.rfl
  intro S R hs j hj
  rcases mem_union.mp hj with hj | hj
  · exact mem_union_left _ (hs hj)
  obtain ⟨_, hz, i, hi, hiA, hjA, he⟩ := mem_filter.mp hj
  refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hz, i, hs hi, anc hiA, anc hjA, ?_⟩)
  rcases he with he | he | ⟨c, hc, hi', hj'⟩
  · exact Or.inl (sub i he)
  · exact Or.inr (Or.inl (sub j he))
  · exact Or.inr (Or.inr ⟨c, anc hc, sub c hi', sub c hj'⟩)

lemma noAncUnion (B : Finset ι)
    (ha : ¬ ∃ i ∈ E, i ∈ ancestors G A) (hk : ¬ ∃ i ∈ E, i ∈ ancestors G K) :
    Disjoint E (ancestors (bar G B) (A ∪ K)) := by
  have sub : ancestors (bar G B) (A ∪ K) ⊆ ancestors G A ∪ ancestors G K := by
    have s := union_subset_union (Front.anc_seed G A) (Front.anc_seed G K)
    intro i hi
    refine Front.anc_ind (G := bar G B) (S := A ∪ K)
      (fun j => j ∈ ancestors G A ∪ ancestors G K) (fun _ hm => s hm) ?_ i hi
    intro j hj l hl
    rcases mem_union.mp hj with m | m
    · exact mem_union_left _ (Front.anc_parent m (bar_sub G B j hl))
    · exact mem_union_right _ (Front.anc_parent m (bar_sub G B j hl))
  exact disjoint_of_subset_right sub (dj
    (disjoint_left.mpr fun i hi m => ha ⟨i,hi,m⟩)
    (disjoint_left.mpr fun i hi m => hk ⟨i,hi,m⟩))

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

-- The right endpoint L may contain some of the conditioning variables.
lemma dropOverlap (h : DSep G E L K) (hel : Disjoint E L) (hek : Disjoint E K) :
    pr M ∅ E (L ∪ K) = pr M ∅ E K := by
  have d := smaller h (A := E) (B := L \ K) Subset.rfl sdiff_subset
    (W := K) Subset.rfl subset_union_right
  have e := dropO M dc hG d (disjoint_of_subset_right sdiff_subset hel) hek sdiff_disjoint
  rwa [sdiff_union_self_eq_union] at e

lemma thin (h : DSep G E L (A ∪ S)) (hs : S ⊆ L)
    (hel : Disjoint E L) (hea : Disjoint E A) :
    pr M ∅ E (A ∪ L) = pr M ∅ E (A ∪ S) := by
  have e := dropOverlap M dc hG h hel (dj hea (disjoint_of_subset_right hs hel))
  rwa [union_left_comm, union_eq_left.mpr hs] at e

lemma stageA (hxk : Disjoint X K) (hx : X ⊆ L) (hk : K ⊆ L) (hy : Disjoint Y L)
    (hya : Disjoint Y A) (hye : Disjoint Y E)
    (hal : Disjoint A L) (hel : Disjoint E L) (hae : Disjoint A E)
    (h : DSep (bar G X) Y E (X ∪ (A ∪ K)) ∨ pr M ∅ E (A ∪ L) = pr M X E (A ∪ K)) :
    stage M T Y (A ∪ E) X K L = stage M T Y A X K L := by
  have he := dj hae.symm (disjoint_of_subset_right hk hel)
  have hex := disjoint_of_subset_right hx hel
  rw [stage, stage, splitAv M hae hel, show A ∪ E ∪ K = E ∪ (A ∪ K) by ac_rfl]
  rcases h with h | h
  · have hxa := (disjoint_of_subset_right hx hal).symm
    rw [given M dc hG h hye (dj hya (disjoint_of_subset_right hk hy)) he
      (disjoint_of_subset_right hx hy).symm hex.symm (dj hxa hxk),
      kill M (dj hae.symm hel) (dj (dj hex hye.symm) he)]
  · rw [h, tot M hex hye.symm he]

lemma removeAction
    (hby : Disjoint B Y) (hbe : Disjoint B E) (hba : Disjoint B A) (hbk : Disjoint B K)
    (hye : Disjoint Y E) (hya : Disjoint Y A) (hyk : Disjoint Y K)
    (hea : Disjoint E A) (hek : Disjoint E K)
    (hd : DSep (bar G B) Y E (A ∪ (B ∪ K)) ∨
      ((¬ ∃ i ∈ E, i ∈ ancestors G A) ∧ (¬ ∃ i ∈ E, i ∈ ancestors G K)) ∧
        DSep (bar G (B ∪ E)) Y E (A ∪ (B ∪ K))) :
    pr M (B ∪ E) Y (A ∪ K) = pr M B Y (A ∪ K) := by
  rw [union_left_comm A B K] at hd
  funext z
  refine dc.rule3 G hG M B Y E (A ∪ K) z z (fun _ _ => rfl)
    hby hbe (dj hba hbk) hye (dj hya hyk) (dj hea hek) ?_
  rcases hd with h | ⟨⟨ha,hk⟩,h⟩
  · exact ⟨cut_dir (bar_sub _ _) h.1, cut_dir (bar_sub _ _) h.2⟩
  · have cut : bar (bar G B) E = bar G (B ∪ E) := by
      funext i
      by_cases hi : i ∈ E <;> simp [bar,hi]
    rwa [sdiff_eq_self_of_disjoint (noAncUnion B ha hk), cut]

lemma stageK (hb : B ⊆ L) (hk : K ⊆ L) (he : E ⊆ L)
    (ht : Disjoint T L) (hy : Disjoint Y L) (hal : Disjoint A L) (hya : Disjoint Y A)
    (hbk : Disjoint B K) (hbe : Disjoint B E) (hke : Disjoint K E)
    (hd : DSep (bar G B) Y E (A ∪ (B ∪ K)) ∨
      (¬ ∃ i ∈ A, i ∈ ancestors G A) ∧ DSep G E T (B ∪ K) ∧ DSep (under G B) E B K) :
    stage M T Y A B (K ∪ E) L = stage M T Y A B K L := by
  have hye := disjoint_of_subset_right he hy
  have hyk := disjoint_of_subset_right hk hy
  have hyb := disjoint_of_subset_right hb hy
  rcases hd with h | ⟨ha,h1,h2⟩
  · rw [union_left_comm A B K] at h
    rw [stage, stage, show A ∪ (K ∪ E) = E ∪ (A ∪ K) by ac_rfl,
      given M dc hG h hye (dj hya hyk) (dj (disjoint_of_subset_right he hal).symm hke.symm)
        hyb.symm hbe (dj (disjoint_of_subset_right hb hal).symm hbk)]
  · have het := (disjoint_of_subset_right he ht).symm
    have htk := disjoint_of_subset_right (union_subset hb hk) ht
    rw [empty_of_noAnc ha, emptyStage M hb (union_subset hk he) ht hy, emptyStage M hb hk ht hy,
      ← union_assoc B K E, splitAv M (jd hbe hke) het,
      union_comm (B ∪ K) T, dropO M dc hG h1 het (dj hbe.symm hke.symm) htk,
      exchangeO M dc hG h2 hbe.symm hke.symm hbk, union_comm K E,
      tot M hbe.symm hye.symm hke.symm]

lemma stageObsK (hk : K ⊆ L) (he : E ⊆ L) (ht : Disjoint T L)
    (hy : Disjoint Y L) (hal : Disjoint A L) (hya : Disjoint Y A) (hke : Disjoint K E)
    (hd : DSep G Y E (A ∪ K) ∨ (DSep G A (L ∪ E) K ∧ DSep G E T K)) :
    stage M T Y A ∅ (K ∪ E) L = stage M T Y A ∅ K L := by
  have hye := disjoint_of_subset_right he hy
  have hyk := disjoint_of_subset_right hk hy
  have hak := disjoint_of_subset_right hk hal
  have hae := disjoint_of_subset_right he hal
  rw [stage, stage, show A ∪ (K ∪ E) = E ∪ (A ∪ K) by ac_rfl]
  rcases hd with h | ⟨h1,h2⟩
  · rw [dropO M dc hG h hye (dj hya hyk) (dj hae.symm hke.symm)]
  · have w := dropOverlap M dc hG (partLeft h1.symm).symm hal hak
    rw [union_eq_left.mpr hk] at w
    have het := (disjoint_of_subset_right he ht).symm
    have htk := disjoint_of_subset_right hk ht
    have wa := dropO M dc hG (partRight h1.symm).symm hae hak hke.symm
    have left : av A (pr M ∅ A K) (pr M ∅ Y (A ∪ (E ∪ K))) = pr M ∅ Y (E ∪ K) := by
      rw [← wa, tot M (by simp) hya.symm (dj hae hak)]
    rw [w, union_left_comm E A K, left, tot M (by simp) hya.symm hak,
      trim M (union_subset he hk) ht hy (empty_subset _) Subset.rfl,
      trim M hk ht hy (empty_subset _) Subset.rfl, union_comm E K,
      splitAv M hke het, union_comm K T, dropO M dc hG h2 het hke.symm htk,
      union_comm K E, tot M (by simp) hye.symm hke.symm]

lemma stageFinish (hk : K ⊆ L) (ht : Disjoint T L) (hy : Disjoint Y L)
    (hat : Disjoint A T) (hal : Disjoint A L) (hya : Disjoint Y A)
    (h : DSep G A T L) :
    stage M T Y A ∅ K L = Adjust.adjust M T Y (A ∪ K) := by
  have wa := dropO M dc hG h hat hal ht
  rw [union_comm T L] at wa
  rw [stage, ← wa, ← splitAv M hal.symm hat,
    trim M (union_subset subset_union_right (Subset.trans hk subset_union_left))
      (dj ht hat.symm) (dj hy hya) (empty_subset _) Subset.rfl, obs, obs]
  rfl

lemma stageStart (hty : Disjoint T Y) (hta : Disjoint T A)
    (htb : Disjoint T B) (htu : Disjoint T U) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (hyu : Disjoint Y U) (hab : Disjoint A B)
    (hau : Disjoint A U) (hbu : Disjoint B U)
    (hc : DSep G Y U (A ∪ (B ∪ T)))
    (h : DSep G T B A ∨ DSep G T Y (A ∪ B)) :
    expr M T Y A (B ∪ U) = stage M T Y A ∅ B (B ∪ U) := by
  rw [show A ∪ (B ∪ T) = T ∪ (A ∪ B) by ac_rfl] at hc
  rw [expr, stage, show T ∪ (A ∪ (B ∪ U)) = U ∪ (T ∪ (A ∪ B)) by ac_rfl,
    dropO M dc hG hc hyu (dj hty.symm (dj hya hyb)) (dj htu.symm (dj hau.symm hbu.symm)),
    clean M dc hG hty.symm (dj hya hyb) (dj hta htb) hta]
  rcases h with h | h
  · left
    rw [union_comm A B, dropO M dc hG h htb hta hab.symm]
  · exact .inr h.symm

-- Last stage under do(T), with the union S of all remaining variables.
def lastAvg (T Y S : Finset ι) :=
  av S (pr M ∅ S T) (pr M T Y S)

lemma lastErase (hty : Disjoint T Y) (hts : Disjoint T S) (hte : Disjoint T E)
    (hys : Disjoint Y S) (hye : Disjoint Y E) (hse : Disjoint S E)
    (h : DSep (bar G T) Y E (S ∪ T) ∨ DSep (under G T) E T S) :
    lastAvg M T Y (S ∪ E) = lastAvg M T Y S := by
  rw [lastAvg, lastAvg, splitAv M hse hte.symm, union_comm S T, union_comm S E]
  rw [union_comm S T] at h
  rcases h with h | h
  · rw [given M dc hG h hye hys hse.symm hty hte hts,
      kill M (dj hte.symm hse.symm) (dj (dj hte.symm hye.symm) hse.symm)]
  · rw [exchangeO M dc hG h hte.symm hse.symm hts, tot M hte.symm hye.symm hse.symm]

end

section Stages

variable {ι : Type} {T Y A L S : Finset ι}

structure Layout (T Y A L : Finset ι) : Prop where
  ty : Disjoint T Y
  ta : Disjoint T A
  tl : Disjoint T L
  ya : Disjoint Y A
  yl : Disjoint Y L
  al : Disjoint A L

lemma Layout.left (p : Layout T Y A L) (h : S ⊆ A) : Layout T Y S L :=
  ⟨p.ty, disjoint_of_subset_right h p.ta, p.tl, disjoint_of_subset_right h p.ya, p.yl,
    disjoint_of_subset_left h p.al⟩

lemma Layout.right (p : Layout T Y A L) (h : S ⊆ L) : Layout T Y A S :=
  ⟨p.ty, p.ta, disjoint_of_subset_right h p.tl, p.ya, disjoint_of_subset_right h p.yl,
    disjoint_of_subset_right h p.al⟩

lemma Layout.parts {B K : Finset ι} (p : Layout T Y A L)
    (hb : B ⊆ L) (hk : K ⊆ L) (hbk : Disjoint B K) : Layout T Y B K :=
  ⟨p.ty, disjoint_of_subset_right hb p.tl, disjoint_of_subset_right hk p.tl,
    disjoint_of_subset_right hb p.yl, disjoint_of_subset_right hk p.yl, hbk⟩

variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
  {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

set_option maxHeartbeats 1000000 in
lemma lastProof {R : Fin 4 → Finset (Fin n)}
    (p : Layout (R 0) (R 1) (R 2) (R 3))
    (h : (C_2_1.pruned D_2_1) n G R) :
    lastAvg M (R 0) (R 1) (R 2 ∪ R 3) = pr M (R 0) (R 1) ∅ := by
  change Crit.Pruned C_2_1 D_2_1 G R at h
  induction h with
  | base R h =>
    simp only [C_2_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_nil,
      biUnion_empty, bar_empty, under_empty] at h
    rw [empty_of_noAnc h.1, empty_of_noAnc h.2, union_empty, lastAvg, noAverage]
  | step R i v hv hd _ ih =>
    have same : ∀ j : Fin 2, D_2_1 j = D_2_1 0 := Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
    rw [same i] at hd
    simp [D_2_1, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
    have d : DSep (bar G (R 0)) (R 1) {v} ((remove R i v 2 ∪ remove R i v 3) ∪ R 0) ∨
        DSep (under G (R 0)) {v} (R 0) (remove R i v 2 ∪ remove R i v 3) := by
      rw [union_assoc]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> exact hd
    have r : Layout (R 0) (R 1) (remove R i v 2) (remove R i v 3) := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact p.left sdiff_subset
      · exact p.right sdiff_subset
    have sub : {v} ⊆ R 2 ∪ R 3 := by
      apply singleton_subset_iff.mpr
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact mem_union_left _ hv
      · exact mem_union_right _ hv
    have e : (remove R i v 2 ∪ remove R i v 3) ∪ {v} = R 2 ∪ R 3 := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · change (R 2 \ {v}) ∪ R 3 ∪ {v} = _
        rw [union_right_comm, sdiff_union_of_subset (singleton_subset_iff.mpr (show v ∈ R 2 from hv))]
      · change R 2 ∪ (R 3 \ {v}) ∪ {v} = _
        rw [union_assoc, sdiff_union_of_subset (singleton_subset_iff.mpr (show v ∈ R 3 from hv))]
    have dis : Disjoint (remove R i v 2 ∪ remove R i v 3) {v} := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact jd sdiff_disjoint (disjoint_of_subset_right (singleton_subset_iff.mpr hv) p.al.symm)
      · exact jd (disjoint_of_subset_right (singleton_subset_iff.mpr hv) p.al) sdiff_disjoint
    rw [← e, lastErase M dc hG p.ty (dj r.ta r.tl)
      (disjoint_of_subset_right sub (dj p.ta p.tl)) (dj r.ya r.yl)
      (disjoint_of_subset_right sub (dj p.ya p.yl)) dis d]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> exact ih r

set_option maxHeartbeats 1200000 in
lemma medBase {R : Fin 6 → Finset (Fin n)}
    (p : Layout (R 0) (R 1) (R 2) (R 5))
    (hb : R 3 ⊆ R 5) (hk : R 4 ⊆ R 5) (hbk : Disjoint (R 3) (R 4))
    (hw : W_2_1.HoldsSets G R)
    (hf : (C_2_1.pruned D_2_1) n G (regroup ![[0], [1], [3], [4]] R)) :
    stage M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) = pr M (R 0) (R 1) ∅ := by
  simp only [W_2_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hw
  obtain ⟨ha, hn, h2, h3⟩ := hw
  have q := p.parts hb hk hbk
  rw [union_comm (R 4) (R 0)] at h2
  have e := mediate M dc hG h2 h3
    (disjoint_left.mpr fun i hi m => hn ⟨i,hi,m⟩) q.ty q.ta q.tl q.ya q.yl hbk
  rw [empty_of_noAnc ha, emptyStage M hb hk p.tl p.yl, ← e]
  have hq : Layout (regroup ![[0], [1], [3], [4]] R 0)
      (regroup ![[0], [1], [3], [4]] R 1)
      (regroup ![[0], [1], [3], [4]] R 2)
      (regroup ![[0], [1], [3], [4]] R 3) := by
    simpa [regroup, roleUnion] using q
  have f := lastProof M dc hG hq hf
  simp [regroup, roleUnion] at f
  exact f

set_option maxHeartbeats 2000000 in
lemma medProof {R : Fin 6 → Finset (Fin n)}
    (p : Layout (R 0) (R 1) (R 2) (R 5))
    (hb : R 3 ⊆ R 5) (hk : R 4 ⊆ R 5) (hbk : Disjoint (R 3) (R 4))
    (h : H_2 n G R) :
    stage M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) = pr M (R 0) (R 1) ∅ := by
  unfold H_2 at h
  induction h with
  | base R h =>
    rcases h with h | ⟨hw,hf⟩
    · exact False.elim (show False from h)
    · exact medBase M dc hG p hb hk hbk hw hf
  | step R i v hv hd _ ih =>
    have q := p.parts hb hk hbk
    have cases4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases cases4 i with rfl|rfl|rfl|rfl
    · have he : {v} ⊆ R 2 := singleton_subset_iff.mpr hv
      have r := p.left (show R 2 \ {v} ⊆ R 2 from sdiff_subset)
      have el := disjoint_of_subset_left he p.al
      have ea : Disjoint (R 2 \ {v}) {v} := sdiff_disjoint
      simp [D_2, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      refine Eq.trans ?_ (ih r hb hk hbk)
      have a : DSep (bar G (R 3)) (R 1) {v} (R 3 ∪ ((R 2 \ {v}) ∪ R 4)) ∨
          pr M ∅ {v} ((R 2 \ {v}) ∪ R 5) = pr M (R 3) {v} ((R 2 \ {v}) ∪ R 4) := by
        rcases hd with h | ⟨h1,h2⟩
        · left
          rw [union_left_comm]
          exact h
        · right
          have h1' : DSep G {v} (R 5) ((R 2 \ {v}) ∪ (R 3 ∪ R 4)) := h1
          rw [thin M dc hG h1' (union_subset hb hk) el ea.symm, union_left_comm,
            exchangeO M dc hG (S := {v}) (W := R 3) (K := (R 2 \ {v}) ∪ R 4)
              h2 (disjoint_of_subset_right hb el) (dj ea.symm (disjoint_of_subset_right hk el))
              (dj (disjoint_of_subset_right hb r.al).symm hbk)]
      have e := stageA M dc hG (T := R 0) hbk hb hk p.yl r.ya
        (disjoint_of_subset_right he p.ya) r.al el ea a
      rw [sdiff_union_of_subset he] at e
      exact e
    · have he : {v} ⊆ R 3 := singleton_subset_iff.mpr hv
      have hsub : R 3 \ {v} ⊆ R 3 := sdiff_subset
      have hbk' := disjoint_of_subset_left hsub hbk
      simp [D_2, Crit.HoldsSets, Mut.graphSets, roleUnion, -not_exists] at hd
      refine Eq.trans ?_ (ih p (Subset.trans hsub hb) hk hbk')
      have e := removeAction M dc hG (disjoint_of_subset_left hsub q.ya.symm)
        (show Disjoint (R 3 \ {v}) {v} from sdiff_disjoint)
        (disjoint_of_subset_left (Subset.trans hsub hb) p.al.symm) hbk'
        (disjoint_of_subset_right he q.ya) p.ya q.yl
        (disjoint_of_subset_left (Subset.trans he hb) p.al.symm)
        (disjoint_of_subset_left he hbk) hd
      rw [sdiff_union_of_subset he] at e
      change stage M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) =
        stage M (R 0) (R 1) (R 2) (R 3 \ {v}) (R 4) (R 5)
      rw [stage, stage, e]
    · have he : {v} ⊆ R 4 := singleton_subset_iff.mpr hv
      have hsub : R 4 \ {v} ⊆ R 4 := sdiff_subset
      have hbk' := disjoint_of_subset_right hsub hbk
      simp [D_2, Crit.HoldsSets, Mut.graphSets, roleUnion, -not_exists] at hd
      refine Eq.trans ?_ (ih p hb (Subset.trans hsub hk) hbk')
      have e := stageK M dc hG hb (Subset.trans hsub hk) (Subset.trans he hk)
        p.tl p.yl p.al p.ya hbk' (disjoint_of_subset_right he hbk) sdiff_disjoint hd
      rw [sdiff_union_of_subset he] at e
      exact e
    · exact False.elim (show False from hd)

omit dc in
set_option maxHeartbeats 1200000 in
lemma obsProof (allDC : DoCalculusAll) {R : Fin 5 → Finset (Fin n)}
    (ht : R 0 = {t}) (hy : R 1 = {y}) (p : Layout (R 0) (R 1) (R 2) (R 4))
    (hk : R 3 ⊆ R 4) (h : H_3 n G R) (card : Fin n → ℕ)
    (N : Model G fun i => Fin (card i)) (x : ∀ i, Fin (card i)) :
    stage N (R 0) (R 1) (R 2) ∅ (R 3) (R 4) x = N.effect t y x := by
  have rules := allDC n card
  unfold H_3 at h
  induction h with
  | base R h =>
    rcases h with h | ⟨hw,hf⟩
    · exact False.elim (show False from h)
    simp [W_3_1, Crit.HoldsSets, Mut.graphSets, roleUnion] at hw
    rw [stageFinish N rules hG hk p.tl p.yl p.ta.symm p.al p.ya hw]
    let Q := regroup ![[0], [1], [2, 3]] R
    have tq : Q 0 = R 0 := by simp [Q, regroup, roleUnion]
    have yq : Q 1 = R 1 := by simp [Q, regroup, roleUnion]
    have sq : Q 2 = R 2 ∪ R 3 := by simp [Q, regroup, roleUnion]
    have b : Binding Q t y := by
      apply bindThree (tq.trans ht) (yq.trans hy)
      · rw [tq, yq]
        exact p.ty
      · rw [tq, sq]
        exact dj p.ta (disjoint_of_subset_right hk p.tl)
      · rw [yq, sq]
        exact dj p.ya (disjoint_of_subset_right hk p.yl)
    have e := Adjust.sufficient allDC n G hG Q t y b hf card N x
    simp only [Adjust.F, Formula.bindSets, singleton_biUnion, tq, yq, sq] at e
    exact e
  | step R i v hv hd _ ih =>
    have cases3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases cases3 i with rfl|rfl|rfl
    · have he : {v} ⊆ R 2 := singleton_subset_iff.mpr hv
      have r := p.left (show R 2 \ {v} ⊆ R 2 from sdiff_subset)
      have el := disjoint_of_subset_left he p.al
      have ea : Disjoint (R 2 \ {v}) {v} := sdiff_disjoint
      simp [D_3, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      have a : DSep (bar G ∅) (R 1) {v} (∅ ∪ ((R 2 \ {v}) ∪ R 3)) ∨
          pr N ∅ {v} ((R 2 \ {v}) ∪ R 4) = pr N ∅ {v} ((R 2 \ {v}) ∪ R 3) := by
        rw [bar_empty, empty_union]
        rcases hd with h|h
        · exact .inl h
        · exact .inr (thin N rules hG h hk el ea.symm)
      have e := stageA N rules hG (T := R 0) (disjoint_empty_left _) (empty_subset _) hk
        p.yl r.ya (disjoint_of_subset_right he p.ya) r.al el ea a
      rw [sdiff_union_of_subset he] at e
      rw [e]
      exact ih ht hy r hk
    · have he : {v} ⊆ R 3 := singleton_subset_iff.mpr hv
      have hsub : R 3 \ {v} ⊆ R 3 := sdiff_subset
      simp [D_3, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      have e := stageObsK N rules hG (Subset.trans hsub hk) (Subset.trans he hk)
        p.tl p.yl p.al p.ya sdiff_disjoint hd
      rw [sdiff_union_of_subset he] at e
      rw [e]
      exact ih ht hy p (Subset.trans hsub hk)
    · exact False.elim (show False from hd)

set_option maxHeartbeats 1400000 in
lemma viaMed {R : Fin 6 → Finset (Fin n)} (hr : Binding R t y)
    (hw : W_2.HoldsSets G R)
    (hf : H_2 n G (regroup ![[0], [1], [2], [3], [5], [3, 4, 5]] R))
    (x : ∀ i, V i) :
    expr M (R 0) (R 1) (R 2) ((R 3 ∪ R 5) ∪ R 4) x = M.effect t y x := by
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hw
  obtain ⟨hc,hb,hs,ht⟩ := hw
  rw [show R 2 ∪ (R 3 ∪ (R 5 ∪ R 0)) = R 0 ∪ (R 2 ∪ (R 3 ∪ R 5)) by ac_rfl] at hc
  rw [show R 2 ∪ (R 5 ∪ R 0) = R 0 ∪ (R 5 ∪ R 2) by ac_rfl] at hb
  rw [union_comm (R 2) (R 0)] at hs
  have d := hr.disjoint
  have e := splitInner M dc hG
    (d 0 1 (by decide)) (d 0 2 (by decide)) (d 0 3 (by decide))
    (d 0 4 (by decide)) (d 0 5 (by decide)) (d 1 2 (by decide))
    (d 1 3 (by decide)) (d 1 4 (by decide)) (d 1 5 (by decide))
    (d 2 3 (by decide)) (d 2 4 (by decide)) (d 2 5 (by decide))
    (d 3 4 (by decide)) (d 3 5 (by decide)) (d 4 5 (by decide)) hc hb hs ht
  let Q := regroup ![[0], [1], [2], [3], [5], [3, 4, 5]] R
  have p : Layout (Q 0) (Q 1) (Q 2) (Q 5) := by
    simp [Q, regroup, roleUnion]
    exact ⟨d 0 1 (by decide), d 0 2 (by decide),
      dj (d 0 3 (by decide)) (dj (d 0 4 (by decide)) (d 0 5 (by decide))),
      d 1 2 (by decide), dj (d 1 3 (by decide)) (dj (d 1 4 (by decide)) (d 1 5 (by decide))),
      dj (d 2 3 (by decide)) (dj (d 2 4 (by decide)) (d 2 5 (by decide)))⟩
  have sub : Q 3 ⊆ Q 5 := by
    simp only [Q, regroup, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
      biUnion_empty, union_empty, Matrix.cons_val]
    exact subset_union_left
  have sub' : Q 4 ⊆ Q 5 := by
    simp [Q, regroup, roleUnion]
    exact Subset.trans subset_union_right subset_union_right
  have hbk : Disjoint (Q 3) (Q 4) := by
    simpa [Q, regroup, roleUnion] using d 3 5 (by decide)
  have f := medProof M dc hG p sub sub' hbk hf
  simp [Q, regroup, roleUnion] at f
  rw [show R 3 ∪ (R 4 ∪ R 5) = (R 3 ∪ R 5) ∪ R 4 by ac_rfl, stage] at f
  rw [expr, e, f, hr.treatment, hr.outcome, M.effect_eq_cond hG]
  rfl

omit dc in
set_option maxHeartbeats 1100000 in
lemma viaObs (allDC : DoCalculusAll) {R : Fin 5 → Finset (Fin n)}
    (hr : Binding R t y) (hw : W_3.HoldsSets G R)
    (hf : H_3 n G (regroup ![[0], [1], [2], [3], [3, 4]] R))
    (card : Fin n → ℕ) (N : Model G fun i => Fin (card i)) (x : ∀ i, Fin (card i)) :
    expr N (R 0) (R 1) (R 2) (R 3 ∪ R 4) x = N.effect t y x := by
  simp only [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hw
  have d := hr.disjoint
  rw [stageStart N (allDC n card) hG
    (d 0 1 (by decide)) (d 0 2 (by decide)) (d 0 3 (by decide)) (d 0 4 (by decide))
    (d 1 2 (by decide)) (d 1 3 (by decide)) (d 1 4 (by decide))
    (d 2 3 (by decide)) (d 2 4 (by decide)) (d 3 4 (by decide)) hw.1 hw.2]
  let Q := regroup ![[0], [1], [2], [3], [3, 4]] R
  have p : Layout (Q 0) (Q 1) (Q 2) (Q 4) := by
    simp [Q, regroup, roleUnion]
    exact ⟨d 0 1 (by decide), d 0 2 (by decide), dj (d 0 3 (by decide)) (d 0 4 (by decide)),
      d 1 2 (by decide), dj (d 1 3 (by decide)) (d 1 4 (by decide)),
      dj (d 2 3 (by decide)) (d 2 4 (by decide))⟩
  have sub : Q 3 ⊆ Q 4 := by simp [Q, regroup, roleUnion]
  have qt : Q 0 = {t} := by simp [Q, regroup, roleUnion, hr.treatment]
  have qy : Q 1 = {y} := by simp [Q, regroup, roleUnion, hr.outcome]
  have e := obsProof hG allDC qt qy p sub hf card N x
  simpa [Q, regroup, roleUnion] using e

end Stages

set_option maxHeartbeats 1800000 in
theorem sufficient : Formula.SetSufficient F H := by
  intro allDC n G hG R t y hr hp card M x
  have dc := allDC n card
  unfold H at hp
  induction hp with
  | step R i v hv hd _ ih =>
    exact (removeEq M dc hG hr i v hv hd x).trans (ih (Front.binding_remove hr i v))
  | base R h =>
    have hty := hr.disjoint 0 1 (by decide)
    have hta := hr.disjoint 0 2 (by decide)
    have htb := hr.disjoint 0 3 (by decide)
    have hya := hr.disjoint 1 2 (by decide)
    have hyb := hr.disjoint 1 3 (by decide)
    have hab := hr.disjoint 2 3 (by decide)
    rcases h with hc | ⟨hw,hf⟩ | ⟨U,hu,K,hk,hw,hf⟩ | ⟨U,hu,hw,hf⟩
    · rw [eval_expr M hab hta.symm]
      exact direct M dc hG hr.treatment hr.outcome hty hta htb hya hyb hab hc x
    · rw [regroup4] at hf
      rw [viaFront M dc hG hta htb hab hw]
      exact Front.sufficient allDC n G hG R t y hr hf card M x
    · have hq := bindSplit hr 1 hu
      have hz := bindSplit hq 1 hk
      have e := viaMed M dc hG hz hw hf x
      change expr M (R 0) (R 1) (R 2) ((((R 3 \ U) \ K) ∪ K) ∪ U) x = _ at e
      rw [sdiff_union_of_subset (show K ⊆ R 3 \ U from hk),
        sdiff_union_of_subset (show U ⊆ R 3 from hu)] at e
      rw [eval_expr M hab hta.symm]
      exact e
    · have e := viaObs hG allDC (bindSplit hr 1 hu) hw hf card M x
      change expr M (R 0) (R 1) (R 2) ((R 3 \ U) ∪ U) x = _ at e
      rw [sdiff_union_of_subset (show U ⊆ R 3 from hu)] at e
      rw [eval_expr M hab hta.symm]
      exact e



end Aux44

noncomputable section
open Aux44
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) {T Y A B E K S X L : Finset ι}

def value42 (T Y A B : Finset ι) :=
  av B (pr M ∅ B ∅) (av A (pr M ∅ A (T ∪ B))
    (av T (pr M ∅ T A) (pr M ∅ Y (T ∪ (A ∪ B)))))

lemma eval42 {R : Fin 4 → Finset ι} (hab : Disjoint (R 2) (R 3))
    (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = value42 M (R 0) (R 1) (R 2) (R 3) x := by
  rw [value42, flatten M (by simpa only [empty_union, union_empty] using hab),
    union_comm (R 3) (R 2)]
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, av, obs, off]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

-- Locality survives summation over a disjoint block.
lemma avg_local {f g : (∀ i, V i) → ℝ} (het : Disjoint E T)
    (hf : ∀ x z, z ∈ off E x → f z = f x)
    (hg : ∀ x z, z ∈ off E x → g z = g x)
    {x z : ∀ i, V i} (hz : z ∈ off E x) : av T g f z = av T g f x := by
  unfold av
  rw [Aux20.block, Aux20.block]
  apply sum_congr rfl
  intro u _
  have h : Aux20.put z T u ∈ off E (Aux20.put x T u) := by
    refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    by_cases ht : i ∈ T
    · simp [Aux20.put, ht]
    · simp only [Aux20.put, ht, dite_false]
      exact (mem_filter.mp hz).2 i hi
  rw [hf _ _ h, hg _ _ h]

lemma kill_avg (hek : Disjoint E K) (het : Disjoint E T)
    (hea : Disjoint E A) (hey : Disjoint E Y) (heb : Disjoint E B) :
    av E (pr M ∅ E K) (av T (pr M ∅ T A) (pr M ∅ Y B)) =
      av T (pr M ∅ T A) (pr M ∅ Y B) := by
  funext x
  rw [av]
  have h (z) (hz : z ∈ off E x) :
      av T (pr M ∅ T A) (pr M ∅ Y B) z = av T (pr M ∅ T A) (pr M ∅ Y B) x :=
    avg_local het (fun _ _ h => pr_const M (by simp) hey heb h)
      (fun _ _ h => pr_const M (by simp) het hea h) hz
  calc
    _ = (∑ z ∈ off E x, pr M ∅ E K z) * av T (pr M ∅ T A) (pr M ∅ Y B) x := by
      rw [sum_mul]
      exact sum_congr rfl fun z hz => congrArg _ (h z hz)
    _ = _ := by rw [pr_norm M (by simp) hek, one_mul]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

lemma pass42 (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hte : Disjoint T E) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hye : Disjoint Y E) (hae : Disjoint A E) (hbe : Disjoint B E)
    (d : DSep G T E (A ∪ B) ∨ DSep G Y E (T ∪ (A ∪ B))) :
    av E (pr M ∅ E (T ∪ (A ∪ B)))
      (av T (pr M ∅ T A) (pr M ∅ Y (E ∪ (T ∪ (A ∪ B))))) =
    av T (pr M ∅ T A) (pr M ∅ Y (T ∪ (A ∪ B))) := by
  have he := dj hae.symm hbe.symm
  have ht := dj hta htb
  rcases d with d | d
  · rw [dropO M dc hG d.symm hte.symm he ht,
      swapAv M hte.symm hae.symm ht,
      clean M dc hG hye (dj hty.symm (dj hya hyb)) (dj hte.symm he) he]
    exact .inl (dropO M dc hG d.symm hte.symm he ht).symm
  · rw [dropO M dc hG d hye (dj hty.symm (dj hya hyb)) (dj hte.symm he),
      kill_avg M (dj hte.symm he) hte.symm hae.symm hye.symm (dj hte.symm he)]

lemma remove42A (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hte : Disjoint T E) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hye : Disjoint Y E) (hab : Disjoint A B) (hae : Disjoint A E) (hbe : Disjoint B E)
    (hd : (DSep G B E (T ∪ A) ∧ DSep G (T ∪ B) E A) ∨
      (DSep G T E A ∧ DSep G T E (A ∪ B)) ∨
      (DSep G T E A ∧ DSep G Y E (T ∪ (A ∪ B))) ∨
      (DSep G T E (A ∪ B) ∧ DSep G (T ∪ (Y ∪ B)) E A) ∨
      (DSep G (T ∪ B) E A ∧ DSep G Y E (T ∪ (A ∪ B)))) :
    value42 M T Y (A ∪ E) B = value42 M T Y A B := by
  have alt : (DSep G B E (T ∪ A) ∧ DSep G (T ∪ B) E A) ∨
      DSep G T E A ∧ (DSep G T E (A ∪ B) ∨ DSep G Y E (T ∪ (A ∪ B))) := by
    rcases hd with h | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩
    · exact .inl h
    · exact .inr ⟨p,.inl q⟩
    · exact .inr ⟨p,.inr q⟩
    · exact .inr ⟨partLeft q,.inl p⟩
    · exact .inr ⟨partLeft p,.inr q⟩
  rw [value42, value42, splitAv M hae (dj hte.symm hbe.symm),
    show A ∪ (T ∪ B) = T ∪ (A ∪ B) by ac_rfl,
    show T ∪ ((A ∪ E) ∪ B) = E ∪ (T ∪ (A ∪ B)) by ac_rfl,
    union_comm A E]
  rcases alt with ⟨hb,htb'⟩ | ⟨ht,h⟩
  · have e := dropO M dc hG htb'.symm (dj hte.symm hbe.symm) hae.symm (jd hta hab.symm)
    rw [show (T ∪ B) ∪ A = T ∪ (A ∪ B) by ac_rfl] at e
    rw [e, reverseAv M hte.symm hae.symm hta]
    have c := dropO M dc hG hb.symm hbe.symm (dj hte.symm hae.symm) (dj htb.symm hab.symm)
    rw [show B ∪ (T ∪ A) = T ∪ (A ∪ B) by ac_rfl] at c
    rw [← c, tot M (by simp) hye.symm (dj hte.symm (dj hae.symm hbe.symm))]
  · rw [dropO M dc hG ht hte hta hae.symm,
      pass42 M dc hG hty hta htb hte hya hyb hye hae hbe h]

lemma remove42B (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hte : Disjoint T E) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hye : Disjoint Y E) (hab : Disjoint A B) (hae : Disjoint A E) (hbe : Disjoint B E)
    (hd : (DSep G A E (T ∪ B) ∧ DSep G (T ∪ A) E B) ∨
      (DSep G A E (T ∪ B) ∧ DSep G Y E (T ∪ (A ∪ B))) ∨
      (DSep G T E (A ∪ B) ∧ DSep G T E B) ∨
      (DSep G T E B ∧ DSep G Y E (T ∪ (A ∪ B))) ∨
      (DSep G T E B ∧ DSep G (T ∪ A) E B ∧ DSep G (T ∪ (Y ∪ A)) E B)) :
    value42 M T Y A (B ∪ E) = value42 M T Y A B := by
  have alt : (DSep G A E (T ∪ B) ∧
      (DSep G (T ∪ A) E B ∨ DSep G Y E (T ∪ (A ∪ B)))) ∨
      DSep G T E B ∧ (DSep G T E (A ∪ B) ∨ DSep G Y E (T ∪ (A ∪ B))) := by
    rcases hd with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q,_⟩
    · exact .inl ⟨p,.inl q⟩
    · exact .inl ⟨p,.inr q⟩
    · exact .inr ⟨q,.inl p⟩
    · exact .inr ⟨p,.inr q⟩
    · have w := weak (A := T) (B := A) q
      exact .inr ⟨p,.inl (by simpa [union_comm B A] using w)⟩
  rw [value42, value42, splitAv M hbe (by simp),
    show T ∪ (B ∪ E) = E ∪ (T ∪ B) by ac_rfl,
    show T ∪ (A ∪ (B ∪ E)) = E ∪ (T ∪ (A ∪ B)) by ac_rfl, union_empty]
  rcases alt with ⟨ha,h⟩ | ⟨ht,h⟩
  · rw [dropO M dc hG ha hae (dj hta.symm hab) (dj hte.symm hbe.symm),
      swapAv M hae.symm (dj hte.symm hbe.symm) hab,
      swapAv M hte.symm hae.symm htb,
      clean M dc hG hye (dj hty.symm (dj hya hyb))
        (dj hte.symm (dj hae.symm hbe.symm)) hbe.symm]
    exact h.imp_left fun d => by
      have e := dropO M dc hG d.symm (dj hte.symm hae.symm) hbe.symm (jd htb hab)
      simpa only [union_assoc] using e.symm
  · rw [← dropO M dc hG ht.symm hte.symm hbe.symm htb,
      reverseAv M hae.symm (dj hte.symm hbe.symm) (dj hta.symm hab),
      show A ∪ (T ∪ B) = T ∪ (A ∪ B) by ac_rfl,
      pass42 M dc hG hty hta htb hte hya hyb hye hae hbe h]
end

noncomputable section
open Aux44
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) {T Y A B : Finset ι}
  (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG
lemma step07 (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (d : DSep G Y T (A ∪ B) ∨ DSep G T B A) :
    value42 M T Y A B =
      av B (pr M ∅ B ∅) (av A (pr M ∅ A (T ∪ B)) (pr M ∅ Y (A ∪ B))) := by
  unfold value42
  rcases d with d | d
  · rw [dropO M dc hG d hty.symm (dj hya hyb) (dj hta htb),
      ignoreO M hta hty (dj hta htb)]
  · have e := dropO M dc hG d htb hta hab.symm
    rw [union_comm B A] at e
    rw [← e, tot M (by simp) hty (dj hta htb)]

lemma step06 (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (d : DSep G Y B (A ∪ T)) :
    value42 M T Y A B =
      av B (pr M ∅ B ∅) (av A (pr M ∅ A (T ∪ B)) (pr M ∅ Y A)) := by
  rw [value42, show T ∪ (A ∪ B) = B ∪ (A ∪ T) by ac_rfl,
    dropO M dc hG d hyb (dj hya hty.symm) (dj hab.symm htb.symm),
    union_comm A T, tot M (by simp) hty hta]

lemma direct42 (R : Fin 4 → Finset ι)
    (d : ∀ i j, i ≠ j → Disjoint (R i) (R j)) (hc : C.HoldsSets G R) :
    value42 M (R 0) (R 1) (R 2) (R 3) = pr M (R 0) (R 1) ∅ := by
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hc
  have hty := d 0 1 (by decide)
  have hta := d 0 2 (by decide)
  have htb := d 0 3 (by decide)
  have hya := d 1 2 (by decide)
  have hyb := d 1 3 (by decide)
  have hab := d 2 3 (by decide)
  generalize R 0 = T, R 1 = Y, R 2 = A, R 3 = B at *
  have marginal (W : Finset ι) (hyw : Disjoint Y W) :
      av W (pr M ∅ W ∅) (pr M ∅ Y W) = pr M ∅ Y ∅ := tot0 M (by simp) hyw.symm
  rcases hc with ⟨hyt,h⟩ | ⟨hbar,h⟩
  · have e := dropO M dc hG hyt.symm hty.symm (dj hya hyb) (dj hta htb)
    rw [step07 M dc hG hty hta htb hya hyb hab (.inl hyt.symm), ← e,
      union_left_comm T A B, tot M (by simp) hya.symm (dj hta.symm hab)]
    rcases h with ⟨hb,hy⟩ | ⟨hb,hy⟩
    · rw [exchangeO M dc hG hy.symm hty.symm hyb htb,
        ← dismiss M dc hG hb.symm htb.symm, tot0 M htb.symm hyb.symm]
    · rw [union_comm T B, dropO M dc hG hb hyb hty.symm htb.symm,
        ignoreO M (by simp) hyb.symm htb.symm,
        exch M dc hG hy.symm hty.symm]
  · rw [dismiss M dc hG hbar.symm hty.symm]
    rcases h with ⟨htb',h⟩ | ⟨hyb',h⟩
    · rw [step07 M dc hG hty hta htb hya hyb hab (.inr htb')]
      rcases h with h | h
      · rw [dropO M dc hG h.symm hta.symm hab htb,
          tot M (by simp) hya.symm hab, marginal B hyb]
      · rw [dropO M dc hG h hya hyb hab,
          ignoreO M (dj hta.symm hab) hya.symm hab, marginal B hyb]
    · rw [step06 M dc hG hty hta htb hya hyb hab hyb']
      rcases h with h | h
      · rw [dropO M dc hG h.symm hta.symm hab htb]
        have e := reverseAv (K := ∅) M hab.symm (by simp) (by simp) (pr M ∅ Y A)
        simp only [union_empty] at e
        rw [e, ignoreO M hab.symm hyb.symm hab.symm, marginal A hya]
      · rw [indep M dc hG h hya, ignoreO M (dj hta.symm hab) hya.symm (by simp),
          ignoreO M (by simp) hyb.symm (by simp)]
end

noncomputable section
open Aux44
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) {T Y A B E K S X L : Finset ι}

def stage42 (T Y A X K L : Finset ι) :=
  av L (pr M ∅ L ∅) (av A (pr M ∅ A (T ∪ L)) (pr M X Y (A ∪ K)))
def last42 (T Y S : Finset ι) := av S (pr M ∅ S ∅) (pr M T Y S)

lemma trim42 (hs : S ⊆ L) (hy : Disjoint Y L) (hx : X ⊆ S) (hk : K ⊆ S) :
    av L (pr M ∅ L ∅) (pr M X Y K) = av S (pr M ∅ S ∅) (pr M X Y K) := by
  have d : Disjoint (L \ S) S := sdiff_disjoint
  have dy := disjoint_of_subset_left (sdiff_subset (s := L) (t := S)) hy.symm
  have e := splitAv (K := ∅) M d.symm (by simp) (pr M X Y K)
  rw [union_empty, union_comm S (L \ S), sdiff_union_of_subset hs,
    kill M d (dj (dj (disjoint_of_subset_right hx d) dy)
      (disjoint_of_subset_right hk d))] at e
  exact e

lemma empty_stage42 (hx : X ⊆ L) (hk : K ⊆ L) (hy : Disjoint Y L) :
    stage42 M T Y ∅ X K L = av (X ∪ K) (pr M ∅ (X ∪ K) ∅) (pr M X Y K) := by
  rw [stage42, noAverage, empty_union]
  exact trim42 M (union_subset hx hk) hy subset_union_left subset_union_right

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

lemma last_erase42 (hty : Disjoint T Y) (hts : Disjoint T S) (hte : Disjoint T E)
    (hys : Disjoint Y S) (hye : Disjoint Y E) (hse : Disjoint S E)
    (h : DSep (bar G T) Y E (S ∪ T) ∨
      ((¬ ∃ i ∈ T, i ∈ ancestors G S) ∧ DSep (bar G T) E T S) ∨ DSep G E T S) :
    last42 M T Y (S ∪ E) = last42 M T Y S := by
  rw [last42, last42, splitAv M hse (by simp), union_empty, union_comm S E]
  rcases h with h | ⟨hn,h⟩ | h
  · rw [union_comm S T] at h
    rw [given M dc hG h hye hys hse.symm hty hte hts,
      kill M hse.symm (dj (dj hte.symm hye.symm) hse.symm)]
  · have e := dc.rule3 G hG M ∅ E T S
    have hn' : Disjoint T (ancestors G S) := disjoint_left.mpr fun i hi m => hn ⟨i,hi,m⟩
    have eq : pr M T E S = pr M ∅ E S := by
      funext z
      simpa only [pr, empty_union] using e z z (fun _ _ => rfl) (by simp) (by simp) (by simp)
        hte.symm hse.symm hts (by simpa [sdiff_eq_self_of_disjoint hn'] using h)
    rw [← eq, tot M hte.symm hye.symm hse.symm]
  · have eq := exchangeO M dc hG (Aux20.sepDelete h
      (show (under G T).Sub G from fun _ => sdiff_subset)) hte.symm hse.symm hts
    rw [dropO M dc hG h hte.symm hse.symm hts] at eq
    rw [eq, tot M hte.symm hye.symm hse.symm]

lemma stageA42 (hxk : Disjoint X K) (hx : X ⊆ L) (hk : K ⊆ L) (hy : Disjoint Y L)
    (hya : Disjoint Y A) (hye : Disjoint Y E) (hal : Disjoint A L)
    (hel : Disjoint E L) (hae : Disjoint A E) (het : Disjoint E T)
    (h : DSep (bar G X) Y E (X ∪ (A ∪ K)) ∨ pr M ∅ E (A ∪ (T ∪ L)) = pr M X E (A ∪ K)) :
    stage42 M T Y (A ∪ E) X K L = stage42 M T Y A X K L := by
  have he := dj hae.symm (disjoint_of_subset_right hk hel)
  have hex := disjoint_of_subset_right hx hel
  rw [stage42, stage42, splitAv M hae (dj het hel), show A ∪ E ∪ K = E ∪ (A ∪ K) by ac_rfl]
  rcases h with h | h
  · have hxa := (disjoint_of_subset_right hx hal).symm
    rw [given M dc hG h hye (dj hya (disjoint_of_subset_right hk hy)) he
      (disjoint_of_subset_right hx hy).symm hex.symm (dj hxa hxk),
      kill M (dj hae.symm (dj het hel)) (dj (dj hex hye.symm) he)]
  · rw [h, tot M hex hye.symm he]

lemma stageK42 (hb : B ⊆ L) (hk : K ⊆ L) (he : E ⊆ L)
    (hy : Disjoint Y L) (hal : Disjoint A L) (hya : Disjoint Y A)
    (hbk : Disjoint B K) (hbe : Disjoint B E) (hke : Disjoint K E)
    (hd : DSep (bar G B) Y E (A ∪ (B ∪ K)) ∨
      (¬ ∃ i ∈ A, i ∈ ancestors G A) ∧ DSep (under G B) E B K) :
    stage42 M T Y A B (K ∪ E) L = stage42 M T Y A B K L := by
  have hye := disjoint_of_subset_right he hy
  have hyk := disjoint_of_subset_right hk hy
  have hyb := disjoint_of_subset_right hb hy
  rcases hd with h | ⟨ha,h2⟩
  · rw [union_left_comm A B K] at h
    rw [stage42, stage42, show A ∪ (K ∪ E) = E ∪ (A ∪ K) by ac_rfl,
      given M dc hG h hye (dj hya hyk) (dj (disjoint_of_subset_right he hal).symm hke.symm)
        hyb.symm hbe (dj (disjoint_of_subset_right hb hal).symm hbk)]
  · rw [empty_of_noAnc ha, empty_stage42 M hb (union_subset hk he) hy,
      empty_stage42 M hb hk hy, ← union_assoc B K E,
      splitAv M (jd hbe hke) (by simp), union_empty,
      exchangeO M dc hG h2 hbe.symm hke.symm hbk, union_comm K E,
      tot M hbe.symm hye.symm hke.symm]

lemma mediate42
    (hty : Disjoint T Y) (htb : Disjoint T B) (htk : Disjoint T K)
    (hyb : Disjoint Y B) (hyk : Disjoint Y K) (hbk : Disjoint B K)
    (h2 : DSep (under (bar G T) B) Y B (T ∪ K))
    (h3 : ((¬ ∃ i ∈ T, i ∈ ancestors (bar G B) K) ∧
      DSep (bar G (B ∪ T)) Y T (K ∪ B)) ∨ DSep (bar G B) Y T (K ∪ B)) :
    pr M T Y (B ∪ K) = pr M B Y K := by
  funext z
  have e := dc.rule2 G hG M T Y B K z z (fun _ _ => rfl) hty htb htk hyb hyk hbk h2
  have cut : bar (bar G B) T = bar G (B ∪ T) := by
    funext i
    by_cases hi : i ∈ T <;> simp [bar, hi]
  have r := dc.rule3 G hG M B Y T K z z (fun _ _ => rfl)
    hyb.symm htb.symm hbk hty.symm hyk htk
  rw [union_comm B T] at r
  apply e.trans
  apply r
  rcases h3 with ⟨hn,h⟩ | h
  · have hn' : Disjoint T (ancestors (bar G B) K) :=
      disjoint_left.mpr fun i hi m => hn ⟨i,hi,m⟩
    simpa [sdiff_eq_self_of_disjoint hn', cut, union_comm K B] using h
  · exact Aux20.sepDelete (by simpa [union_comm K B] using h) (Aux44.bar_sub _ _)
end

noncomputable section
open Aux44 Aux20
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG
lemma step42 (R : Fin 4 → Finset ι) (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (i : Fin 2) (v : ι) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (x : ∀ i, V i) :
    value42 M (R 0) (R 1) (R 2) (R 3) x =
      value42 M (remove R i v 0) (remove R i v 1) (remove R i v 2) (remove R i v 3) x := by
  have hp := stillDisjoint R hr i v
  have hs := apart R hr i v hv
  have restore : remove R i v i.succ.succ ∪ {v} = R i.succ.succ := by
    rw [remove, Function.update_self, sdiff_union_of_subset (singleton_subset_iff.mpr hv)]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty] at hd
    change remove R (0 : Fin 2) v 2 ∪ {v} = R 2 at restore
    rw [← restore]
    exact congrFun (remove42A M dc hG (hp 0 1 (by decide)) (hp 0 2 (by decide)) (hp 0 3 (by decide))
      (hs 0).symm (hp 1 2 (by decide)) (hp 1 3 (by decide)) (hs 1).symm
      (hp 2 3 (by decide)) (hs 2).symm (hs 3).symm hd) x
  · simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
      roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    change remove R (1 : Fin 2) v 3 ∪ {v} = R 3 at restore
    rw [← restore]
    exact congrFun (remove42B M dc hG (hp 0 1 (by decide)) (hp 0 2 (by decide)) (hp 0 3 (by decide))
      (hs 0).symm (hp 1 2 (by decide)) (hp 1 3 (by decide)) (hs 1).symm
      (hp 2 3 (by decide)) (hs 2).symm (hs 3).symm hd) x


end

noncomputable section
open Aux44
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
  {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG
set_option maxHeartbeats 1000000 in
lemma lastProof42 {R : Fin 4 → Finset (Fin n)}
    (p : Layout (R 0) (R 1) (R 2) (R 3))
    (h : (C_4_1.pruned D_4_1) n G R) :
    last42 M (R 0) (R 1) (R 2 ∪ R 3) = pr M (R 0) (R 1) ∅ := by
  change Crit.Pruned C_4_1 D_4_1 G R at h
  induction h with
  | base R h =>
    simp only [C_4_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_nil,
      biUnion_empty, bar_empty, under_empty] at h
    rw [empty_of_noAnc h.1, empty_of_noAnc h.2, union_empty, last42, noAverage]
  | step R i v hv hd _ ih =>
    have same : ∀ j : Fin 2, D_4_1 j = D_4_1 0 := Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
    rw [same i] at hd
    simp [D_4_1, Crit.HoldsSets, Mut.graphSets, roleUnion, -not_exists] at hd
    have d : DSep (bar G (R 0)) (R 1) {v} ((remove R i v 2 ∪ remove R i v 3) ∪ R 0) ∨
        ((¬ ∃ u ∈ R 0, u ∈ ancestors G (remove R i v 2 ∪ remove R i v 3)) ∧
          DSep (bar G (R 0)) {v} (R 0) (remove R i v 2 ∪ remove R i v 3)) ∨
          DSep G {v} (R 0) (remove R i v 2 ∪ remove R i v 3) := by
      rw [union_assoc]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      all_goals
        rcases hd with h | ⟨⟨ha,hb⟩,h⟩ | h
        · exact .inl h
        · exact .inr (.inl ⟨fun ⟨u,hu,hm⟩ => Aux20.notAncUnion
            (fun m => ha ⟨u,hu,m⟩) (fun m => hb ⟨u,hu,m⟩) hm, h⟩)
        · exact .inr (.inr h)
    have r : Layout (R 0) (R 1) (remove R i v 2) (remove R i v 3) := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact p.left sdiff_subset
      · exact p.right sdiff_subset
    have sub : {v} ⊆ R 2 ∪ R 3 := by
      apply singleton_subset_iff.mpr
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact mem_union_left _ hv
      · exact mem_union_right _ hv
    have e : (remove R i v 2 ∪ remove R i v 3) ∪ {v} = R 2 ∪ R 3 := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · change (R 2 \ {v}) ∪ R 3 ∪ {v} = _
        rw [union_right_comm, sdiff_union_of_subset (singleton_subset_iff.mpr (show v ∈ R 2 from hv))]
      · change R 2 ∪ (R 3 \ {v}) ∪ {v} = _
        rw [union_assoc, sdiff_union_of_subset (singleton_subset_iff.mpr (show v ∈ R 3 from hv))]
    have dis : Disjoint (remove R i v 2 ∪ remove R i v 3) {v} := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact jd sdiff_disjoint (disjoint_of_subset_right (singleton_subset_iff.mpr hv) p.al.symm)
      · exact jd (disjoint_of_subset_right (singleton_subset_iff.mpr hv) p.al) sdiff_disjoint
    rw [← e, last_erase42 M dc hG p.ty (dj r.ta r.tl)
      (disjoint_of_subset_right sub (dj p.ta p.tl)) (dj r.ya r.yl)
      (disjoint_of_subset_right sub (dj p.ya p.yl)) dis d]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> exact ih r

lemma medBase42 {R : Fin 6 → Finset (Fin n)}
    (p : Layout (R 0) (R 1) (R 2) (R 5))
    (hb : R 3 ⊆ R 5) (hk : R 4 ⊆ R 5) (hbk : Disjoint (R 3) (R 4))
    (hw : W_4_1.HoldsSets G R)
    (hf : (C_4_1.pruned D_4_1) n G (regroup ![[0], [1], [3], [2, 4]] R)) :
    stage42 M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) = pr M (R 0) (R 1) ∅ := by
  simp only [W_4_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hw
  obtain ⟨ha, h3, h2⟩ := hw
  have wa : pr M ∅ (R 2) (R 0 ∪ R 5) = pr M ∅ (R 2) (R 5) := by
    rcases ha with ha | ha
    · funext z
      rw [empty_of_noAnc ha, pr_empty, pr_empty]
    · rw [union_eq_right.mpr hk, union_eq_right.mpr hb] at ha
      exact dropO M dc hG ha p.ta.symm p.al p.tl
  have q := p.parts hb hk hbk
  have h2' : DSep (under (bar G (R 0)) (R 3)) (R 1) (R 3) (R 0 ∪ (R 2 ∪ R 4)) := by
    simpa only [union_left_comm, union_comm, union_assoc] using h2
  have h3' : ((¬ ∃ i ∈ R 0, i ∈ ancestors (bar G (R 3)) (R 2 ∪ R 4)) ∧
      DSep (bar G (R 3 ∪ R 0)) (R 1) (R 0) ((R 2 ∪ R 4) ∪ R 3)) ∨
      DSep (bar G (R 3)) (R 1) (R 0) ((R 2 ∪ R 4) ∪ R 3) := by
    rcases h3 with ⟨⟨ha,hk⟩,h⟩ | h
    · exact .inl ⟨fun ⟨u,hu,hm⟩ => Aux20.notAncUnion
        (fun m => ha ⟨u,hu,m⟩) (fun m => hk ⟨u,hu,m⟩) hm, by convert h using 1 <;> ac_rfl⟩
    · exact .inr (by convert h using 1 <;> ac_rfl)
  have e := mediate42 M dc hG p.ty q.ta (dj p.ta q.tl) q.ya (dj p.ya q.yl)
    (dj (disjoint_of_subset_right hb p.al).symm hbk) h2' h3'
  have main : stage42 M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) =
      last42 M (R 0) (R 1) (R 3 ∪ (R 2 ∪ R 4)) := by
    have sp := splitAv (K := ∅) M p.al.symm (by simp) (pr M (R 3) (R 1) (R 2 ∪ R 4))
    simp only [union_empty] at sp
    rw [stage42, wa, ← sp,
      trim42 M (union_subset (Subset.trans hb subset_union_left)
        (union_subset subset_union_right (Subset.trans hk subset_union_left)))
        (dj p.yl p.ya) subset_union_left subset_union_right]
    rw [← e]
    rfl
  rw [main]
  have hq : Layout (R 0) (R 1) (R 3) (R 2 ∪ R 4) :=
    ⟨p.ty, q.ta, dj p.ta q.tl, q.ya, dj p.ya q.yl,
      dj (disjoint_of_subset_right hb p.al).symm hbk⟩
  have f := lastProof42 M dc hG (R := regroup ![[0], [1], [3], [2, 4]] R)
    (by simpa [regroup, roleUnion] using hq) hf
  simpa [regroup, roleUnion] using f

set_option maxHeartbeats 2000000 in
lemma medProof42 {R : Fin 6 → Finset (Fin n)}
    (p : Layout (R 0) (R 1) (R 2) (R 5))
    (hb : R 3 ⊆ R 5) (hk : R 4 ⊆ R 5) (hbk : Disjoint (R 3) (R 4))
    (h : H_4 n G R) :
    stage42 M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) = pr M (R 0) (R 1) ∅ := by
  unfold H_4 at h
  induction h with
  | base R h =>
    rcases h with h | ⟨hw,hf⟩
    · exact False.elim (show False from h)
    · exact medBase42 M dc hG p hb hk hbk hw hf
  | step R i v hv hd _ ih =>
    have q := p.parts hb hk hbk
    have cases4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases cases4 i with rfl|rfl|rfl|rfl
    · have he : {v} ⊆ R 2 := singleton_subset_iff.mpr hv
      have r := p.left (show R 2 \ {v} ⊆ R 2 from sdiff_subset)
      have el := disjoint_of_subset_left he p.al
      have ea : Disjoint (R 2 \ {v}) {v} := sdiff_disjoint
      simp [D_4, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      refine Eq.trans ?_ (ih r hb hk hbk)
      have a : DSep (bar G (R 3)) (R 1) {v} (R 3 ∪ ((R 2 \ {v}) ∪ R 4)) ∨
          pr M ∅ {v} ((R 2 \ {v}) ∪ (R 0 ∪ R 5)) = pr M (R 3) {v} ((R 2 \ {v}) ∪ R 4) := by
        rcases hd with h | ⟨h1,h2⟩
        · left
          rw [union_left_comm]
          exact h
        · right
          have h1' : DSep G {v} (R 5 ∪ R 0) ((R 2 \ {v}) ∪ (R 3 ∪ R 4)) := h1
          rw [show (R 2 \ {v}) ∪ (R 0 ∪ R 5) = (R 2 \ {v}) ∪ (R 5 ∪ R 0) by ac_rfl,
            thin M dc hG h1' (Subset.trans (union_subset hb hk) subset_union_left)
              (dj el (disjoint_of_subset_left he p.ta.symm)) ea.symm, union_left_comm,
            exchangeO M dc hG (S := {v}) (W := R 3) (K := (R 2 \ {v}) ∪ R 4)
              h2 (disjoint_of_subset_right hb el) (dj ea.symm (disjoint_of_subset_right hk el))
              (dj (disjoint_of_subset_right hb r.al).symm hbk)]
      have e := stageA42 M dc hG (T := R 0) hbk hb hk p.yl r.ya
        (disjoint_of_subset_right he p.ya) r.al el ea (disjoint_of_subset_left he p.ta.symm) a
      rw [sdiff_union_of_subset he] at e
      exact e
    · have he : {v} ⊆ R 3 := singleton_subset_iff.mpr hv
      have hsub : R 3 \ {v} ⊆ R 3 := sdiff_subset
      have hbk' := disjoint_of_subset_left hsub hbk
      simp [D_4, Crit.HoldsSets, Mut.graphSets, roleUnion, -not_exists] at hd
      refine Eq.trans ?_ (ih p (Subset.trans hsub hb) hk hbk')
      have e := removeAction M dc hG (disjoint_of_subset_left hsub q.ya.symm)
        (show Disjoint (R 3 \ {v}) {v} from sdiff_disjoint)
        (disjoint_of_subset_left (Subset.trans hsub hb) p.al.symm) hbk'
        (disjoint_of_subset_right he q.ya) p.ya q.yl
        (disjoint_of_subset_left (Subset.trans he hb) p.al.symm)
        (disjoint_of_subset_left he hbk) hd
      rw [sdiff_union_of_subset he] at e
      change stage42 M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) =
        stage42 M (R 0) (R 1) (R 2) (R 3 \ {v}) (R 4) (R 5)
      rw [stage42, stage42, e]
    · have he : {v} ⊆ R 4 := singleton_subset_iff.mpr hv
      have hsub : R 4 \ {v} ⊆ R 4 := sdiff_subset
      have hbk' := disjoint_of_subset_right hsub hbk
      simp [D_4, Crit.HoldsSets, Mut.graphSets, roleUnion, -not_exists] at hd
      refine Eq.trans ?_ (ih p hb (Subset.trans hsub hk) hbk')
      have e := stageK42 (T := R 0) M dc hG hb (Subset.trans hsub hk) (Subset.trans he hk)
        p.yl p.al p.ya hbk' (disjoint_of_subset_right he hbk) sdiff_disjoint hd
      rw [sdiff_union_of_subset he] at e
      exact e
    · exact False.elim (show False from hd)


end

noncomputable section
open Aux44
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
  {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)

lemma eval07av {R : Fin 4 → Finset (Fin n)} (hab : Disjoint (R 2) (R 3)) (x : ∀ i, V i) :
    (Aux07.F.bindSets R).eval M.joint x =
      av (R 3) (pr M ∅ (R 3) ∅) (av (R 2) (pr M ∅ (R 2) (R 0 ∪ R 3))
        (pr M ∅ (R 1) (R 2 ∪ R 3))) x := by
  rw [flatten M (by simpa using hab), union_comm (R 3) (R 2)]
  simp only [Aux07.F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, av, obs, off]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma eval06av {R : Fin 4 → Finset (Fin n)} (hab : Disjoint (R 2) (R 3)) (x : ∀ i, V i) :
    (Aux06.F.bindSets R).eval M.joint x =
      av (R 3) (pr M ∅ (R 3) ∅) (av (R 2) (pr M ∅ (R 2) (R 0 ∪ R 3))
        (pr M ∅ (R 1) (R 2))) x := by
  rw [flatten M (by simpa using hab), union_comm (R 3) (R 2)]
  simp only [Aux06.F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, av, obs, off]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma eval20av {R : Fin 4 → Finset (Fin n)} (hab : Disjoint (R 2) (R 3)) (x : ∀ i, V i) :
    (Aux20.F.bindSets R).eval M.joint x =
      av (R 3) (pr M ∅ (R 3) ∅) (av (R 2) (pr M ∅ (R 2) (R 0 ∪ R 3))
        (av (R 0) (pr M ∅ (R 0) ∅) (pr M ∅ (R 1) (R 0 ∪ (R 2 ∪ R 3))))) x := by
  rw [flatten M (by simpa using hab), union_comm (R 3) (R 2)]
  simp only [Aux20.F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, av, obs, off]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

include hG

lemma via07 {R : Fin 4 → Finset (Fin n)} (allDC : DoCalculusAll) (hr : Binding R t y)
    (hc : GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1) n G R)
    (card : Fin n → ℕ) (N : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval N.joint x = N.effect t y x := by
  obtain ⟨hw,hc⟩ := hc
  rw [regroup4] at hc
  have d := hr.disjoint
  have small := Aux07.sufficient allDC n G hG R t y hr hc card N x
  rw [eval42 N (d 2 3 (by decide)), eval07av N (d 2 3 (by decide))] at *
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  rw [step07 N (allDC n card) hG (d 0 1 (by decide)) (d 0 2 (by decide)) (d 0 3 (by decide))
    (d 1 2 (by decide)) (d 1 3 (by decide)) (d 2 3 (by decide)) hw]
  exact small

lemma via06 {R : Fin 4 → Finset (Fin n)} (allDC : DoCalculusAll) (hr : Binding R t y)
    (hc : GraphCond.viaWhole W_3 ![[0], [1], [2], [3]] (C_3.pruned D_3) n G R)
    (card : Fin n → ℕ) (N : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval N.joint x = N.effect t y x := by
  obtain ⟨hw,hc⟩ := hc
  rw [regroup4] at hc
  have d := hr.disjoint
  have small := Aux06.sufficient allDC n G hG R t y hr hc card N x
  rw [eval42 N (d 2 3 (by decide)), eval06av N (d 2 3 (by decide))] at *
  simp only [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  rw [step06 N (allDC n card) hG (d 0 1 (by decide)) (d 0 2 (by decide)) (d 0 3 (by decide))
    (d 1 2 (by decide)) (d 1 3 (by decide)) (d 2 3 (by decide)) hw]
  exact small

lemma via20 {R : Fin 4 → Finset (Fin n)} (allDC : DoCalculusAll) (hr : Binding R t y)
    (hc : GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] H_2 n G R)
    (card : Fin n → ℕ) (N : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval N.joint x = N.effect t y x := by
  obtain ⟨hw,hc⟩ := hc
  rw [regroup4] at hc
  have d := hr.disjoint
  have small := Aux20.sufficient allDC n G hG R t y hr hc card N x
  rw [eval42 N (d 2 3 (by decide)), eval20av N (d 2 3 (by decide))] at *
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  rw [value42, indep N (allDC n card) hG hw (d 0 2 (by decide))]
  exact small

include dc hG

lemma viaMed42 {R : Fin 6 → Finset (Fin n)} (hr : Binding R t y)
    (hw : W_4.HoldsSets G R)
    (hf : H_4 n G (regroup ![[0], [1], [2], [3], [5], [3, 4, 5]] R))
    (x : ∀ i, V i) :
    value42 M (R 0) (R 1) (R 2) ((R 3 ∪ R 5) ∪ R 4) x = M.effect t y x := by
  simp only [W_4, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hw
  obtain ⟨hc,hb,hs,ht⟩ := hw
  rw [show R 2 ∪ (R 3 ∪ (R 5 ∪ R 0)) = R 0 ∪ (R 2 ∪ (R 3 ∪ R 5)) by ac_rfl] at hc
  rw [show R 2 ∪ (R 5 ∪ R 0) = R 0 ∪ (R 5 ∪ R 2) by ac_rfl] at hb
  rw [union_comm (R 2) (R 0)] at hs
  have d := hr.disjoint
  have e := splitInner M dc hG
    (d 0 1 (by decide)) (d 0 2 (by decide)) (d 0 3 (by decide))
    (d 0 4 (by decide)) (d 0 5 (by decide)) (d 1 2 (by decide))
    (d 1 3 (by decide)) (d 1 4 (by decide)) (d 1 5 (by decide))
    (d 2 3 (by decide)) (d 2 4 (by decide)) (d 2 5 (by decide))
    (d 3 4 (by decide)) (d 3 5 (by decide)) (d 4 5 (by decide)) hc hb hs ht
  let Q := regroup ![[0], [1], [2], [3], [5], [3, 4, 5]] R
  have p : Layout (Q 0) (Q 1) (Q 2) (Q 5) := by
    simp [Q, regroup, roleUnion]
    exact ⟨d 0 1 (by decide), d 0 2 (by decide),
      dj (d 0 3 (by decide)) (dj (d 0 4 (by decide)) (d 0 5 (by decide))),
      d 1 2 (by decide), dj (d 1 3 (by decide)) (dj (d 1 4 (by decide)) (d 1 5 (by decide))),
      dj (d 2 3 (by decide)) (dj (d 2 4 (by decide)) (d 2 5 (by decide)))⟩
  have sub : Q 3 ⊆ Q 5 := by
    simp only [Q, regroup, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
      biUnion_empty, union_empty, Matrix.cons_val]
    exact subset_union_left
  have sub' : Q 4 ⊆ Q 5 := by
    simp [Q, regroup, roleUnion]
    exact Subset.trans subset_union_right subset_union_right
  have hbk : Disjoint (Q 3) (Q 4) := by
    simpa [Q, regroup, roleUnion] using d 3 5 (by decide)
  have f := medProof42 M dc hG p sub sub' hbk hf
  simp [Q, regroup, roleUnion] at f
  rw [show R 3 ∪ (R 4 ∪ R 5) = (R 3 ∪ R 5) ∪ R 4 by ac_rfl, stage42] at f
  rw [value42, e, f, hr.treatment, hr.outcome, M.effect_eq_cond hG]
  rfl


end

theorem sufficient : Formula.SetSufficient F H := by
  intro allDC n G hG R t y hr hp card M x
  have dc := allDC n card
  unfold H at hp
  induction hp with
  | step R i v hv hd _ ih =>
    have hrr := Aux07.removeBinding hr i v
    rw [eval42 M (hr.disjoint 2 3 (by decide)),
      step42 M dc hG R hr.disjoint i v hv hd x,
      ← eval42 M (hrr.disjoint 2 3 (by decide))]
    exact ih hrr
  | base R h =>
    rcases h with hc | h | h | h | ⟨U,hu,K,hk,hw,hf⟩
    · rw [eval42 M (hr.disjoint 2 3 (by decide)),
        direct42 M dc hG R hr.disjoint hc, hr.treatment, hr.outcome,
        M.effect_eq_cond hG]
      rfl
    · exact via07 hG allDC hr h card M x
    · exact via20 hG allDC hr h card M x
    · exact via06 hG allDC hr h card M x
    · have hq := Aux44.bindSplit hr 1 hu
      have hz := Aux44.bindSplit hq 1 hk
      have e := viaMed42 M dc hG hz hw hf x
      change value42 M (R 0) (R 1) (R 2) ((((R 3 \ U) \ K) ∪ K) ∪ U) x = _ at e
      rw [sdiff_union_of_subset (show K ⊆ R 3 \ U from hk),
        sdiff_union_of_subset (show U ⊆ R 3 from hu)] at e
      rw [eval42 M (hr.disjoint 2 3 (by decide))]
      exact e

end IdTheory.Discovered.Shape42

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape42.F IdTheory.Discovered.Shape42.H :=
  IdTheory.Discovered.Shape42.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape42.F IdTheory.Discovered.Shape42.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape42.sufficient

#print axioms IdTheory.Discovered.Shape42.sufficient
