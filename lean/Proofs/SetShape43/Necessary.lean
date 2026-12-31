import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape43

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) (sum_{t} P(t) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ (({A} ⊥ {T} | {} in G) ∨ ({Y} ⊥ {A} | {T} in G[under A])) ∧ (({Y} ⊥ {B} | {A, T} in G) ∨ (({A} ⊥ {B} | {T} in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {A, B} in G))))) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B, T} in G) ∧ (({Y} ⊥ {B} | {T} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({T} ⊥ {B} | {} in G)))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.or (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], [2]⟩ [1] [2] [0])) (.or (.dsep ⟨[], []⟩ [1] [3] [2, 0]) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [0] [2, 3]))))))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [1] [2] [3, 0]) (.or (.dsep ⟨[], []⟩ [1] [3] [0]) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [0] [3] []))))))

/-- When a variable `C` may be removed, from A: (({Y} ⊥ {C} | {T, A, B} in G) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T, B} ⊥ {C} | {A} in G))); from B: (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0, 3] [4] [2]))), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a, b} P(a | t) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {} in G) ∧ ({Y} ⊥ {B} | {A} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {} in G) ∧ ({A} ⊥ {B} | {} in G)) ∨ (({Y} ⊥ {B} | {A} in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T]) ∧ ({Y} ⊥ {T} | {A, B} in G) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (({A} ⊥ {T} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {T} in G[bar T; under A]) ∧ ({Y} ⊥ {T} | {A} in G[bar T,A]) ∧ ¬(A ∈ An(B) in G) ∧ ({Y} ⊥ {A} | {B} in G[under A]))). -/
def C_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [1] [3] [2]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.dsep ⟨[], [0]⟩ [1] [0] []))) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [1] [0] [3]) (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.dsep ⟨[0], [2]⟩ [1] [2] [0]) (.and (.dsep ⟨[0, 2], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.dsep ⟨[], [2]⟩ [1] [2] [3]))))))))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A} in G))); (({A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2]))), (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3]))]

/-- A step to the effect: (¬(T ∈ An(C) in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({Y} ⊥ {A} | {T, C} in G[bar T; under A]) ∧ ({Y} ⊥ {T} | {A, C} in G[bar A,T]) ∧ (({C} ⊥ {T} | {} in G) ∨ ({Y} ⊥ {C} | {} in G[bar T])) ∧ (((¬(A ∈ An(B) in G) ∧ ¬(A ∈ An(C) in G)) ∧ ({B} ⊥ {C} | {} in G) ∧ ({Y} ⊥ {A} | {B, C} in G[under A])) ∨ ((¬(A ∈ An(T) in G) ∧ ¬(A ∈ An(C) in G)) ∧ ({T} ⊥ {C} | {} in G) ∧ ({T} ⊥ {A, C} | {B} in G) ∧ ({Y} ⊥ {B} | {A, T, C} in G) ∧ ({Y} ⊥ {A} | {T, C} in G[under A])))). -/
def W_1_1 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 0 4)) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], [2]⟩ [1] [2] [0, 4]) (.and (.dsep ⟨[2, 0], []⟩ [1] [0] [2, 4]) (.and (.or (.dsep ⟨[], []⟩ [4] [0] []) (.dsep ⟨[0], []⟩ [1] [4] [])) (.or (.and (.and (.not (.anc ⟨[], []⟩ 2 3)) (.not (.anc ⟨[], []⟩ 2 4))) (.and (.dsep ⟨[], []⟩ [3] [4] []) (.dsep ⟨[], [2]⟩ [1] [2] [3, 4]))) (.and (.and (.not (.anc ⟨[], []⟩ 2 0)) (.not (.anc ⟨[], []⟩ 2 4))) (.and (.dsep ⟨[], []⟩ [0] [4] []) (.and (.dsep ⟨[], []⟩ [0] [2, 4] [3]) (.and (.dsep ⟨[], []⟩ [1] [3] [2, 0, 4]) (.dsep ⟨[], [2]⟩ [1] [2] [0, 4])))))))))))

/-- Its criterion: true. -/
def C_1_1 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_1_1 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to the effect: (¬(T ∈ An(C) in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({T} ⊥ {Y} | {A, C} in G[bar T]) ∧ (({C} ⊥ {T} | {} in G) ∨ ({Y} ⊥ {C} | {} in G[bar T])) ∧ ({T} ⊥ {C} | {} in G) ∧ ({T} ⊥ {A, C} | {B} in G) ∧ ({Y} ⊥ {B} | {A, T, C} in G)). -/
def W_1_2 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 0 4)) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], []⟩ [0] [1] [2, 4]) (.and (.or (.dsep ⟨[], []⟩ [4] [0] []) (.dsep ⟨[0], []⟩ [1] [4] [])) (.and (.dsep ⟨[], []⟩ [0] [4] []) (.and (.dsep ⟨[], []⟩ [0] [2, 4] [3]) (.dsep ⟨[], []⟩ [1] [3] [2, 0, 4])))))))

/-- Its criterion: true. -/
def C_1_2 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_1_2 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H_1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_1.sets
    (GraphCond.or (GraphCond.via 0 W_1_1 ![[0], [1], [2], [3]] (C_1_1.pruned D_1_1))
    (GraphCond.via 0 W_1_2 ![[0], [1], [2], [3]] (C_1_2.pruned D_1_2)))) D_1

/-- A step to Σ_{a, b} P(a | t) P(b) [Σ_{t'} P(t' | b) P(y | a, b, t')]: ({T} ⊥ {B} | {} in G). -/
def W_2 : Crit 4 := (.dsep ⟨[], []⟩ [0] [3] [])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {T, B} in G)) ∨ (¬(T ∈ An(Y) in G[bar A]) ∧ (({A} ⊥ {B} | {T} in G) ∨ ({Y} ⊥ {B} | {A, T} in G)) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]))))). -/
def C_2 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [0, 3])) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], []⟩ [1] [3] [2, 0])) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] [0]))))))

/-- Its removals: (({Y} ⊥ {C} | {T, A, B} in G) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T, B} ⊥ {C} | {A} in G))); (({A} ⊥ {C} | {T, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G)) ∨ (({T, A} ⊥ {C} | {B} in G) ∧ ({T, Y, A} ⊥ {C} | {B} in G))). -/
def D_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0, 3] [4] [2]))), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3])) (.and (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [0, 1, 2] [4] [3])))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t' | b) P(y | a, b, t')]: ({A} ⊥ {B} | {T} in G). -/
def W_2_1 : Crit 4 := (.dsep ⟨[], []⟩ [2] [3] [0])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {T} | {B} in G) ∨ ({A} ⊥ {Y} | {B, T} in G))) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ¬(T ∈ An(B) in G) ∧ ¬(A ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({A} ⊥ {Y} | {T, B} in G[under A])) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A} in G[bar T])) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_2_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.dsep ⟨[], []⟩ [2] [1] [3, 0]))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], [2]⟩ [2] [1] [0, 3]))))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[0], []⟩ [0] [1] [2]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({A} ⊥ {C} | {T, B} in G) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_2_1_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ ((T ∈ An(Y) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G) ∧ ({B} ⊥ {A, Y} | {T} in G))). -/
def C_2_1_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], []⟩ [3] [2, 1] [0]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G))). -/
def D_2_1_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t' | b) P(y | a, b, t')]: ({T} ⊥ {C} | {B} in G). -/
def W_2_1_2 : Crit 5 := (.dsep ⟨[], []⟩ [0] [4] [3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {T} | {B} in G) ∨ ({A} ⊥ {Y} | {B, T} in G))) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ¬(T ∈ An(B) in G) ∧ ¬(A ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({A} ⊥ {Y} | {T, B} in G[under A])) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A} in G[bar T])) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_2_1_2 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.dsep ⟨[], []⟩ [2] [1] [3, 0]))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], [2]⟩ [2] [1] [0, 3]))))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[0], []⟩ [0] [1] [2]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({A} ⊥ {C} | {T, B} in G) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_2_1_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_2_1_2_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ ((T ∈ An(Y) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G) ∧ ({B} ⊥ {A, Y} | {T} in G))). -/
def C_2_1_2_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], []⟩ [3] [2, 1] [0]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G))). -/
def D_2_1_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_2_1_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2_1_2.sets
    (GraphCond.viaWhole W_2_1_2_1 ![[0], [1], [2], [3]] (C_2_1_2_1.pruned D_2_1_2_1))) D_2_1_2

/-- After removals, the criterion or one of the steps holds. -/
def H_2_1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2_1.sets
    (GraphCond.or (GraphCond.viaWhole W_2_1_1 ![[0], [1], [2], [3]] (C_2_1_1.pruned D_2_1_1))
    (GraphCond.via 0 W_2_1_2 ![[0], [1], [2], [3, 4]] H_2_1_2))) D_2_1

/-- After removals, the criterion or one of the steps holds. -/
def H_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2.sets
    (GraphCond.viaWhole W_2_1 ![[0], [1], [2], [3]] H_2_1)) D_2

/-- A step to Σ_{a, b} P(a | t) P(b | t) [Σ_{t'} P(t') P(y | a, b, t')]: ({Y} ⊥ {B} | {A, T} in G). -/
def W_3 : Crit 4 := (.dsep ⟨[], []⟩ [1] [3] [2, 0])

/-- Its criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[bar T])) ∨ ((({Y} ⊥ {B} | {T, A} in G) ∨ ({B} ⊥ {T, A} | {} in G)) ∧ ({T} ⊥ {Y} | {} in G[bar T,A]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A])))) ∨ ((({Y} ⊥ {A} | {T, B} in G) ∨ ({A} ⊥ {T, B} | {} in G)) ∧ ({T} ⊥ {Y} | {} in G[bar T,B]) ∧ (({T} ⊥ {B} | {} in G) ∨ (({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[under B])))) ∨ (({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[bar T,A,B]) ∧ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({A, B} ⊥ {Y} | {T} in G[under A,B]))) ∨ (({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ ((({Y} ⊥ {B} | {T, A} in G) ∨ ({B} ⊥ {T, A} | {} in G)) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T])) ∨ ((({Y} ⊥ {A} | {T, B} in G) ∨ ({A} ⊥ {T, B} | {} in G)) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {B} in G[bar T]))). -/
def C_3 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[0], []⟩ [0] [1] [])) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.dsep ⟨[], []⟩ [3] [0, 2] [])) (.and (.dsep ⟨[0, 2], []⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] [0]))))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.dsep ⟨[], []⟩ [2] [0, 3] [])) (.and (.dsep ⟨[0, 3], []⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[], [3]⟩ [3] [1] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.and (.dsep ⟨[0, 2, 3], []⟩ [0] [1] []) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[], [2, 3]⟩ [2, 3] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.dsep ⟨[], []⟩ [3] [0, 2] [])) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))) (.and (.or (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.dsep ⟨[], []⟩ [2] [0, 3] [])) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[0], []⟩ [0] [1] [3])))))))))

/-- Its removals: (({Y} ⊥ {C} | {T, A, B} in G) ∨ ({T, B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {T, A, B} in G) ∨ ({T, A} ⊥ {C} | {B} in G)). -/
def D_3 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.dsep ⟨[], []⟩ [0, 3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3]))]

/-- A step to Σ_{a, b} P(a | t) P(b | t) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_3_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: (((({Y} ⊥ {B} | {A} in G) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {B} | {} in G))) ∧ ¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({Y} ⊥ {A} | {} in G))) ∨ ((({Y} ⊥ {B} | {A} in G) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {B} | {} in G))) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G)) ∨ ((({Y} ⊥ {A} | {B} in G) ∨ (({T} ⊥ {A} | {} in G) ∧ ({B} ⊥ {A} | {} in G))) ∧ ¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {} in G))) ∨ ((({Y} ⊥ {A} | {B} in G) ∨ (({T} ⊥ {A} | {} in G) ∧ ({B} ⊥ {A} | {} in G))) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {B} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A, B} in G))). -/
def C_3_1 : Crit 4 := (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [1] [2] [])))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] []))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [3] [])))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] []))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [3]))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A} in G))); (({Y} ⊥ {C} | {A, B} in G) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({T} ⊥ {C} | {B} in G))). -/
def D_3_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2]))), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3])))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: (({T} ⊥ {C} | {} in G) ∧ ({A} ⊥ {B, C} | {T} in G)). -/
def W_3_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [0] [4] []) (.dsep ⟨[], []⟩ [2] [3, 4] [0]))

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C_3_2 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_3_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: ({T} ⊥ {C} | {B} in G). -/
def W_3_2_1 : Crit 5 := (.dsep ⟨[], []⟩ [0] [4] [3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C_3_2_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_3_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_3_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_3_2.sets
    (GraphCond.via 0 W_3_2_1 ![[0], [1], [2], [3, 4]] (C_3_2_1.pruned D_3_2_1))) D_3_2

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: (({T} ⊥ {C} | {} in G) ∧ ({B} ⊥ {A, C} | {T} in G)). -/
def W_3_3 : Crit 5 := (.and (.dsep ⟨[], []⟩ [0] [4] []) (.dsep ⟨[], []⟩ [3] [2, 4] [0]))

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C_3_3 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_3_3 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: ({T} ⊥ {C} | {B} in G). -/
def W_3_3_1 : Crit 5 := (.dsep ⟨[], []⟩ [0] [4] [3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C_3_3_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_3_3_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_3_3 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_3_3.sets
    (GraphCond.via 0 W_3_3_1 ![[0], [1], [2], [3, 4]] (C_3_3_1.pruned D_3_3_1))) D_3_3

/-- After removals, the criterion or one of the steps holds. -/
def H_3 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_3.sets
    (GraphCond.or (GraphCond.viaWhole W_3_1 ![[0], [1], [2], [3]] (C_3_1.pruned D_3_1))
    (GraphCond.or (GraphCond.via 1 W_3_2 ![[0], [1], [2, 3], [4]] H_3_2)
    (GraphCond.via 0 W_3_3 ![[0], [1], [2, 3], [4]] H_3_3)))) D_3

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] H_1)
    (GraphCond.or (GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] H_2)
    (GraphCond.viaWhole W_3 ![[0], [1], [2], []] H_3)))) D
open IdTheory.SetTools

noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
  {R : Fin 4 → Finset (Fin n)} {t y v : Fin n} {A B : Finset (Fin n)}

theorem binding_apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  have hh (i j : Fin 4) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_,?_,?_,hh 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.treatment] using hh 0 3 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)
  · simpa [hr.outcome] using hh 1 3 (by decide)

theorem binding_remove (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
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

def value (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond P A {t} z * (cond P B ∅ z *
    ∑ w ∈ off {t} z, cond P {t} ∅ w * cond P {y} (insert t (A ∪ B)) w)

theorem eval_value (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = value P t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion,biUnion_empty,
    hr.treatment, hr.outcome, singleton_union, value,off]
  apply sum_congr _ (fun z _ => ?_)
  · ext; simp only [mem_filter]
  congr 1
  congr 1
  apply sum_congr _ (fun _ _ => rfl)
  ext; simp only [mem_filter]

theorem sum_off_one (f : (∀ i, Fin (card i)) → ℝ)
    (z : ∀ i, Fin (card i)) (i : Fin n) :
    ∑ w ∈ off {i} z, f w = ∑ u, f (Function.update z i u) := by
  rw [← insert_empty_eq, sum_off_insert (notMem_empty i),off_empty,sum_singleton]

/-- Deleting from A either drops the outcome's reading of v, or moves
its conditional through the treatment average by the two stated CIs. -/
theorem deleteA (hg : Acyclic G) (M : Model G (fun i => Fin (card i)))
    (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y) (ta : t ∉ A)
    (hd : DSep G {y} {v} (insert t (A ∪ B)) ∨
      (DSep G {t} {v} A ∧ DSep G (insert t B) {v} A))
    (x : ∀ i, Fin (card i)) :
    value M.joint t y (insert v A) B x = value M.joint t y A B x := by
  have vt : v ∉ ({t} : Finset (Fin n)) := by simp [ht]
  have vy : v ∉ ({y} : Finset (Fin n)) := by simp [hy]
  have vu : v ∉ A ∪ B := by simp [ha,hb]
  have vs : v ∉ insert t (A ∪ B) := by simp [ht,vu]
  unfold value
  rw [insert_union,sum_off_insert vu]
  refine sum_congr rfl fun z _ => ?_
  simp only [sum_off_one,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  let w := Function.update z t r
  have e (a : Fin (card v)) : Function.update (Function.update z v a) t r =
      Function.update w v a := Function.update_comm ht _ _ _
  simp only [e,condEq M.joint (by simp [hb] : v ∉ B ∪ ∅),
    condEq M.joint (by simp [ht] : v ∉ ({t} : Finset _) ∪ ∅),insert_comm t v]
  rcases hd with d|⟨dt,d⟩
  · have eq (q : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v (insert t (A ∪ B))) q =
        cond M.joint {y} (insert t (A ∪ B)) q := by
      simpa only [singleton_union] using markov hg M d q
    simp only [eq,condEq M.joint (by simp [hy,ht,ha,hb] : v ∉ ({y} : Finset _) ∪ insert t (A ∪ B)),
      ← sum_mul, sumCond M (by simp [ha,ht] : v ∉ A ∪ {t})]
    rfl
  · have forget (q : ∀ i, Fin (card i)) :
        cond M.joint {v} (insert t (A ∪ B)) q = cond M.joint {v} A q := by
      rw [union_comm A, ← insert_union]
      exact markov hg M d.symm q
    have first (q : ∀ i, Fin (card i)) :
        cond M.joint {v} (A ∪ {t}) q = cond M.joint {v} A q := by
      rw [union_comm]
      exact markov hg M dt.symm q
    have ec (a : Fin (card v)) :
        cond M.joint {v} (A ∪ {t}) (Function.update z v a) =
        cond M.joint {v} (insert t (A ∪ B)) (Function.update w v a) := by
      rw [first,forget,← e,condEq M.joint (by simp [ht.symm,ta] : t ∉ ({v} : Finset _) ∪ A)]
    have chain (q : ∀ i, Fin (card i)) :
        cond M.joint (insert v A) {t} q =
        cond M.joint A {t} q * cond M.joint {v} (A ∪ {t}) q := by
      simpa only [singleton_union] using condChain M A {v} {t} q
    simp only [chain,ec,condEq M.joint (by simp [ha,ht] : v ∉ A ∪ {t})]
    have p (q : ∀ i, Fin (card i)) :
        (∑ a, cond M.joint {v} (insert t (A ∪ B)) (Function.update q v a) *
          cond M.joint {y} (insert v (insert t (A ∪ B))) (Function.update q v a)) =
          cond M.joint {y} (insert t (A ∪ B)) q := by
      have ch (a : Fin (card v)) := condChain M {v} {y} (insert t (A ∪ B)) (Function.update q v a)
      simp only [singleton_union] at ch
      simp only [← ch, pair_comm y v, sumCond M (by simp [hy,ht,ha,hb] : v ∉ ({y} : Finset _) ∪ insert t (A ∪ B))]
    rw [← p w,mul_sum,mul_sum,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

/-- Deleting from B uses either the outcome CI or equality of the
conditional weight of v given B and given T,A,B. -/
theorem deleteB (hg : Acyclic G) (M : Model G (fun i => Fin (card i)))
    (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y) (tb : t ∉ B)
    (hd : DSep G (insert t A) {v} B ∨ DSep G {y} {v} (insert t (A ∪ B)))
    (x : ∀ i, Fin (card i)) :
    value M.joint t y A (insert v B) x = value M.joint t y A B x := by
  have vu : v ∉ A ∪ B := by simp [ha,hb]
  have vs : v ∉ insert t (A ∪ B) := by simp [ht,vu]
  unfold value
  rw [union_insert,sum_off_insert vu]
  refine sum_congr rfl fun z _ => ?_
  simp only [sum_off_one,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  let w := Function.update z t r
  have e (a : Fin (card v)) : Function.update (Function.update z v a) t r =
      Function.update w v a := Function.update_comm ht _ _ _
  simp only [e,condEq M.joint (by simp [ha,ht] : v ∉ A ∪ {t}),
    condEq M.joint (by simp [ht] : v ∉ ({t} : Finset _) ∪ ∅),insert_comm t v]
  have hh := eliminatePair M (A := B) (D := ∅) (Y := {y})
    (E := insert t (A ∪ B)) (c := v) (by simp [hb]) (by simp [hy,ht,ha,hb])
  have bh (a : Fin (card v)) : cond M.joint (insert v B) ∅ (Function.update z v a) =
      cond M.joint (insert v B) ∅ (Function.update w v a) := by
    rw [← e,condEq M.joint (by simp [ht.symm,tb] : t ∉ insert v B ∪ ∅)]
  simp only [bh]
  have rule : (∀ q, cond M.joint {y} (insert v (insert t (A ∪ B))) q =
        cond M.joint {y} (insert t (A ∪ B)) q) ∨
      (∀ q, cond M.joint {v} (B ∪ ∅) q = cond M.joint {v} (insert t (A ∪ B)) q) := by
    rcases hd with d|d
    · right
      intro q
      rw [union_empty]
      simpa only [insert_union] using (markov hg M d.symm q).symm
    · left
      intro q
      simpa only [singleton_union] using markov hg M d q
  have h := hh rule w
  have cb : cond M.joint B ∅ w = cond M.joint B ∅ z := by
    exact condEq M.joint (by simp [tb] : t ∉ B ∪ ∅) z r
  rw [cb] at h
  calc
    _ = cond M.joint A {t} z * (cond M.joint {t} ∅ w *
      ∑ a, cond M.joint (insert v B) ∅ (Function.update w v a) *
        cond M.joint {y} (insert v (insert t (A ∪ B))) (Function.update w v a)) := by
      simp only [mul_sum]; apply sum_congr rfl; intro a _; ring
    _ = _ := by rw [h]; ring

theorem dropA_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
    DSep G {y} {v} (insert t ((R 2 \ {v}) ∪ R 3)) ∨
      (DSep G {t} {v} (R 2 \ {v}) ∧ DSep G (insert t (R 3)) {v} (R 2 \ {v})) := by
  have h0 : isolateRole R 0 v 0 = {t} := by
    change remove R 0 v 0 = _
    exact (binding_remove hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (binding_remove hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = R 3 := by
    change Function.update R 2 (R 2 \ {v}) 3 = _
    rw [Function.update_of_ne (by decide)]
  have h4 : isolateRole R 0 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4,or_comm]

theorem dropB_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
    DSep G (insert t (R 2)) {v} (R 3 \ {v}) ∨ DSep G {y} {v} (insert t ((R 2) ∪ (R 3 \ {v}))) := by
  have h1 : isolateRole R 1 v 1 = {y} := (binding_remove hr 1 v).outcome
  have h0 : isolateRole R 1 v 0 = {t} := (binding_remove hr 1 v).treatment
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4,or_comm]


theorem removal_preserves (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_value hr, eval_value (binding_remove hr i v)]
  obtain ⟨_,hta,htb,hya,hyb,hab⟩ := binding_apart hr
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    change value _ _ _ _ _ _ =
      value _ _ _ (Function.update R 2 (R 2 \ {v}) 2) (Function.update R 2 (R 2 \ {v}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have hh := deleteA hG M (by simp : v ∉ R 2 \ {v}) (disjoint_left.mp hab hv)
      (ne_of_mem_of_not_mem hv hta) (ne_of_mem_of_not_mem hv hya) (by simp [hta])
      ((dropA_iff G hr v).mp hd) x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh
  · change v ∈ R 3 at hv
    change value _ _ _ _ _ _ =
      value _ _ _ (Function.update R 3 (R 3 \ {v}) 2) (Function.update R 3 (R 3 \ {v}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have hh := deleteB hG M (disjoint_right.mp hab hv) (by simp : v ∉ R 3 \ {v})
      (ne_of_mem_of_not_mem hv htb) (ne_of_mem_of_not_mem hv hyb) (by simp [htb])
      ((dropB_iff G hr v).mp hd) x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh

theorem removal_valid (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) :
    SetFormula.ValidAll G (F.bindSets R) t y ↔
      SetFormula.ValidAll G (F.bindSets (remove R i v)) t y := by
  constructor
  · intro valid card M x
    rw [← removal_preserves hG hr i v hv hd,valid card M x]
  · intro valid card M x
    rw [removal_preserves hG hr i v hv hd,valid card M x]

def Reduced (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) : Prop :=
  ∀ (i : Fin 2) (v : Fin n), v ∈ R i.succ.succ →
    ¬ (D i).HoldsSets G (isolateRole R i v)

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

/-- All removal and induction work is discharged by this lemma: only the
structural characterization of reduced valid bindings is required. -/
theorem reduce_valid (hG : Acyclic G) (P : (Fin 4 → Finset (Fin n)) → Prop)
    (base : ∀ R : Fin 4 → Finset (Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Reduced G R → P R)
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
      refine ih _ ((size_remove i v hin).trans_eq hm) (binding_remove hr i v) ?_ rfl
      exact (removal_valid hG hr i v hin hd).mp hv
    · exact base R hr hv (by simpa [Reduced] using rem)

end
end

-- Copied from the accepted SetShape40 necessity proof.
namespace Forty

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) (sum_{t} P(t | b) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {3}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {T, B} in G)) ∨ (¬(T ∈ An(Y) in G[bar A]) ∧ (({A} ⊥ {B} | {T} in G) ∨ ({Y} ⊥ {B} | {A, T} in G)) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]))))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [0, 3])) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], []⟩ [1] [3] [2, 0])) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] [0]))))))

/-- When a variable `C` may be removed, from A: (({Y} ⊥ {C} | {T, A, B} in G) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T, B} ⊥ {C} | {A} in G))); from B: (({A} ⊥ {C} | {T, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G)) ∨ (({T, A} ⊥ {C} | {B} in G) ∧ ({T, Y, A} ⊥ {C} | {B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0, 3] [4] [2]))), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3])) (.and (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [0, 1, 2] [4] [3])))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t' | b) P(y | a, b, t')]: ({A} ⊥ {B} | {T} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [2] [3] [0])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {T} | {B} in G) ∨ ({A} ⊥ {Y} | {B, T} in G))) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ¬(T ∈ An(B) in G) ∧ ¬(A ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({A} ⊥ {Y} | {T, B} in G[under A])) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A} in G[bar T])) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.dsep ⟨[], []⟩ [2] [1] [3, 0]))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], [2]⟩ [2] [1] [0, 3]))))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[0], []⟩ [0] [1] [2]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({A} ⊥ {C} | {T, B} in G) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_1_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ ((T ∈ An(Y) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G) ∧ ({B} ⊥ {A, Y} | {T} in G))). -/
def C_1_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], []⟩ [3] [2, 1] [0]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G))). -/
def D_1_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t' | b) P(y | a, b, t')]: ({T} ⊥ {C} | {B} in G). -/
def W_1_2 : Crit 5 := (.dsep ⟨[], []⟩ [0] [4] [3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {T} | {B} in G) ∨ ({A} ⊥ {Y} | {B, T} in G))) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ¬(T ∈ An(B) in G) ∧ ¬(A ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({A} ⊥ {Y} | {T, B} in G[under A])) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A} in G[bar T])) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_1_2 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.dsep ⟨[], []⟩ [2] [1] [3, 0]))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], [2]⟩ [2] [1] [0, 3]))))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[0], []⟩ [0] [1] [2]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({A} ⊥ {C} | {T, B} in G) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_1_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_1_2_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ ((T ∈ An(Y) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G) ∧ ({B} ⊥ {A, Y} | {T} in G))). -/
def C_1_2_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], []⟩ [3] [2, 1] [0]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G))). -/
def D_1_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_1_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_1_2.sets
    (GraphCond.viaWhole W_1_2_1 ![[0], [1], [2], [3]] (C_1_2_1.pruned D_1_2_1))) D_1_2

/-- After removals, the criterion or one of the steps holds. -/
def H_1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_1.sets
    (GraphCond.or (GraphCond.viaWhole W_1_1 ![[0], [1], [2], [3]] (C_1_1.pruned D_1_1))
    (GraphCond.via 0 W_1_2 ![[0], [1], [2], [3, 4]] H_1_2))) D_1

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] H_1)) D
/-!
## Necessity for Shape 40

We use only the binary instances of validity. In the formula, the inner
treatment and B have joint weight P(t',b). Multiplication by P(t) clears
the outer denominator. We use the resulting identity twice.

* Summing over the outer t leaves weights P(a) P(t',b). A zero of a
  conditional denominator then rules out any ancestral component that
  meets both blocks and connects to the outcome through a vertex outside
  the blocks. This adapts the boundary argument of SetShape10.
* Keeping t fixed and cutting its outgoing arrows gives independence
  of the two sides of the boundary, with t on the second side. In a
  reduced binding this extends to A and B ∪ {t}, forcing B to be empty.

The front-door test of SetShape17 then supplies the separation in the
graph with incoming arrows to t removed. Together these facts give the
fourth alternative of C_1, reached via W_1.
-/

-- Binary front-door test from SetShape17, specialized to the case with no B.
namespace FD
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {n : ℕ} {G : Graph (Fin n)} {t y k : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
abbrev X (n : ℕ) := Fin n → Fin 2

def score (P : Law (Fin n)) (t y : Fin n) (Z : Finset (Fin n)) (x : X n) :=
  ∑ z ∈ off Z x, cond P Z {t} z *
    ∑ u : Fin 2, cond P {t} ∅ (Function.update z t u) *
      cond P {y} (insert t Z) (Function.update z t u)

def Good (G : Graph (Fin n)) (t y : Fin n) (Z : Finset (Fin n)) :=
  ∀ (M : Net G) x, score M.joint t y Z x = M.effect t y x

theorem total (hg : Acyclic G) (M : Net G) (x : X n) : marg M.joint ∅ x = 1 := by
  rw [marg_empty, ← M.doJoint_empty x, M.sum_doJoint hg]

theorem margT (hg : Acyclic G) (M : Net G) (i : Fin n) (x : X n) :
    cond M.joint {i} ∅ x = marg M.joint {i} x := by
  rw [cond, union_empty, total hg, div_one]

theorem drop (hg : Acyclic G) (ht : t ∉ Z) (_hy : y ∉ Z)
    (hk : k ∉ Z) (kt : k ≠ t) (ky : k ≠ y)
    (hd : DSep G {t} {k} Z ∨ DSep G {y} {k} (insert t Z))
    (hv : Good G t y (insert k Z)) : Good G t y Z := by
  intro M x
  rw [← hv M x,score,score,sum_off_insert hk]
  refine sum_congr rfl fun z _ => ?_
  simp only [mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  let w := Function.update z t u
  have e (v : Fin 2) : Function.update (Function.update z k v) t u =
      Function.update w k v := Function.update_comm kt _ _ _
  have h₁ : k ∉ Z ∪ ({t} : Finset _) := by simp [hk,kt]
  have h₂ : k ∉ ({y} : Finset _) ∪ insert t Z := by simp [hk,kt,ky]
  have h₃ : k ∉ ({t} : Finset _) ∪ (∅ : Finset _) := by simp [kt]
  have chain (v : Fin 2) :
      cond M.joint (insert k Z) {t} (Function.update z k v) =
      cond M.joint Z {t} z * cond M.joint {k} (Z ∪ {t}) (Function.update z k v) := by
    rw [← singleton_union,condChain M,condEq _ h₁]
  simp only [e,condEq _ h₃, insert_comm t k, chain]
  rcases hd with d|d
  · have ec (v : Fin 2) : cond M.joint {k} (Z ∪ {t}) (Function.update z k v) =
        cond M.joint {k} (insert t Z) (Function.update w k v) := by
      rw [← e,union_comm,singleton_union,← singleton_union,markov hg M d.symm,markov hg M d.symm]
      exact (condEq _ (by simp [kt.symm,ht] : t ∉ ({k} : Finset _) ∪ Z) _ _).symm
    have combine (a : X n) :
        cond M.joint {k} (insert t Z) a * cond M.joint {y} (insert k (insert t Z)) a =
        cond M.joint (insert k {y}) (insert t Z) a := by
      simpa only [singleton_union, pair_comm k y] using (condChain M {k} {y} (insert t Z) a).symm
    simp only [ec, mul_assoc, mul_left_comm (cond M.joint {k} _ _) (cond M.joint {t} ∅ _),
      combine, ← mul_sum, sumCond M h₂]
    rfl
  · have ec (a : X n) : cond M.joint {y} (insert k (insert t Z)) a =
        cond M.joint {y} (insert t Z) a := by
      simpa only [singleton_union] using markov hg M d a
    simp only [ec,condEq _ h₂,← sum_mul,← chain,sumCond M h₁]
    rfl

def oneAt (t : Fin n) (x : X n) := Function.update x t 1

theorem pos (M : Net G) (S : Finset (Fin n)) (z : X n) : 0 < marg M.joint S z :=
  marg_pos (fun w => (prod_pos (fun i _ => M.pos i w (w i))).le) S (prod_pos (fun i _ => M.pos i z _))

theorem memOff {z w : X n} : z ∈ off Z w ↔ ∀ i ∉ Z, z i = w i := by simp [off]

theorem sumOne (ht : t ∉ Z) (f : X n → ℝ) :
    ∑ w ∈ off Z (oneAt t (nil _)), f w =
      ∑ z ∈ off Z (nil _), f (oneAt t z) := by
  symm
  apply sum_nbij' (oneAt t) (fun w => Function.update w t 0)
  · intro z hz
    refine memOff.mpr fun i hi => ?_
    by_cases h : i = t
    · simp [oneAt,h]
    simp only [oneAt,Function.update_of_ne h,(memOff.mp hz) _ hi]
  · intro w hw
    refine memOff.mpr fun i hi => ?_
    by_cases h : i = t
    · simp [nil,h]
    simp only [Function.update_of_ne h,(memOff.mp hw) _ hi,oneAt]
  · intro z hz
    have e : z t = 0 := (memOff.mp hz) t ht
    rw [oneAt, Function.update_idem,← e,Function.update_eq_self]
  · intro w hw
    have e : w t = 1 := ((memOff.mp hw) t ht).trans (Function.update_self _ _ _)
    rw [oneAt,Function.update_idem,← e,Function.update_eq_self]
  · exact fun _ _ => rfl

-- Clear the treatment marginal and the denominator of the diagonal term.
theorem equation (hg : Acyclic G) (ht : t ∉ Z)
    (hv : Good G t y Z) (M : Net G) :
    let x := nil (Fin n)
    let D := insert t Z
    ∑ z ∈ off Z x, (marg M.joint D (oneAt t z) * marg M.joint {t} x *
        marg M.joint (insert y D) z) / marg M.joint D z =
      marg M.joint {t} (oneAt t x) * M.effect t y (oneAt t x) -
        ∑ z ∈ off Z x, marg M.joint {t} (oneAt t x) *
          marg M.joint (insert y D) (oneAt t z) := by
  intro x D
  rw [eq_sub_iff_add_eq, ← hv,score,sumOne ht,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  have ez : z t = 0 := (memOff.mp hz) t ht
  have e₀ : Function.update (oneAt t z) t 0 = z := by
    rw [oneAt,Function.update_idem,← ez,Function.update_eq_self]
  have e₁ : Function.update (oneAt t z) t 1 = oneAt t z := Function.update_idem _ _ _
  have p₀ : marg M.joint {t} z = marg M.joint {t} x :=
    marg_congr _ _ (by simpa using ez)
  have p₁ : marg M.joint {t} (oneAt t z) = marg M.joint {t} (oneAt t x) :=
    marg_congr _ _ (by simp [oneAt])
  rw [Fin.sum_univ_two,e₀,e₁,margT hg,margT hg]
  unfold cond D
  rw [union_comm Z,singleton_union,singleton_union,p₀,p₁]
  have p := massPos M {t} (oneAt t x)
  have q := massPos M (insert t Z) (oneAt t z)
  rw [← mul_assoc,mul_div_cancel₀ _ p, mul_add, ← mul_assoc,← mul_div_assoc,
    mul_left_comm, mul_div_cancel₀ _ q]

-- Vary one conditional table along a line. Polynomial continuation lets us
-- test the equation at a zero of one of its denominators.
theorem pole (hg : Acyclic G) (ht : t ∉ Z) (hv : Good G t y Z)
    (M N : Net G) (u : ℝ)
    (hu : mass (line M N u) (insert t Z) = 0)
    (hn : ∀ z ∈ (off Z (nil (Fin n))).erase (nil _),
      marg (line M N u) (insert t Z) z ≠ 0) :
    marg (line M N u) (insert t Z) (oneAt t (nil _)) * mass (line M N u) {t} *
      mass (line M N u) (insert y (insert t Z)) = 0 := by
  let D := insert t Z
  let x := nil (Fin n)
  let w := oneAt t x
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
  let c (s : ℝ) := marg (line M N s) {t} w * E s -
    ∑ z ∈ off Z x, marg (line M N s) {t} w * marg (line M N s) (insert y D) (oneAt t z)
  have cp : Poly c :=
    ((margPoly M N {t} w).mul ep).sub (sumP _ (fun z s =>
      marg (line M N s) {t} w * marg (line M N s) (insert y D) (oneAt t z))
        (fun z _ => (margPoly M N _ _).mul (margPoly M N _ _)))
  have he (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1) : E s = (along M N s hs he).effect t y w := by
    unfold E Model.effect
    congr 1
    funext z
    simp only [Model.doJoint,along,mem_singleton,forall_eq]
  exact isolateRatio (show x ∈ off Z x by simp [off])
    (fun z s => marg (line M N s) D z)
    (fun z s => marg (line M N s) D (oneAt t z) * mass (line M N s) {t} *
      marg (line M N s) (insert y D) z)
    c u cp (fun _ => margPoly M N _ _)
    (fun _ => ((margPoly M N _ _).mul (massPoly M N _)).mul (margPoly M N _ _))
    (fun s hs he' => by unfold c; rw [he s hs he']; exact equation hg ht hv (along M N s hs he'))
    (fun s hs he' i _ => massPos (along M N s hs he') _ i) hu hn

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
theorem exclude (hg : Acyclic G) (ht : t ∉ Z) (hv : Good G t y Z)
    (ho : ∀ i, k ∉ G i) (ky : k ≠ y)
    (hb : k ∉ B) (he : insert t Z = insert k B)
    (M : Net G) (hc : cross M.joint B k y ≠ 0)
    (hd : ∀ z ∈ (off B (nil (Fin n))).erase (nil _), Different B k z M)
    (hm : k = t → cond M.joint {k} B (nil _) ≠ marg M.joint {k} (nil _)) : False := by
  let x := nil (Fin n)
  let r := cond M.joint {k} B x
  have er : r = marg M.joint (insert k B) x / marg M.joint B x := by
    simp only [r,cond,singleton_union]
  have hr : 0 < r := er ▸ div_pos (pos _ _ _) (pos _ _ _)
  obtain ⟨N,u,hs,hu⟩ := shift M ho r
  have zx : x k = 0 := rfl
  have h₀ : mass (line M N u) (insert t Z) = 0 := by
    change marg _ _ x = _
    rw [he,hs _ hb,ite_eq_left zx,er,div_mul_cancel₀ _ (massPos M _ _),sub_self]
  have h₁ (z : X n) (hz : z ∈ off (insert t Z) x) (hn : z ≠ x) :
      marg (line M N u) (insert t Z) z ≠ 0 := by
    rw [he] at hz ⊢
    rw [hs _ hb]
    by_cases e : z k = 0
    · rw [ite_eq_left e]
      have h : z ∈ (off B x).erase x := by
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
  have h₂ : marg (line M N u) (insert t Z) (oneAt t x) ≠ 0 := by
    apply h₁
    · refine memOff.mpr fun i hi => Function.update_of_ne ?_ _ _
      exact fun e => hi (e.symm ▸ mem_insert_self _ _)
    · intro e
      have := congrFun e t
      simp [oneAt,x,nil] at this
  have h₃ : mass (line M N u) {t} ≠ 0 := by
    change marg _ _ x ≠ _
    by_cases e : k = t
    · subst t
      rw [← insert_empty_eq,hs _ (notMem_empty _),ite_eq_left zx,total hg,mul_one,insert_empty_eq]
      exact sub_ne_zero.mpr (Ne.symm (hm rfl))
    · rw [hu _ (by simp [e])]
      exact massPos _ _ _
  have hz := pole hg ht hv M N u h₀ (by
    intro z hz
    exact h₁ z (memOff.mpr fun i hi =>
      memOff.mp (mem_of_mem_erase hz) i (fun h => hi (mem_insert_of_mem h))) (ne_of_mem_erase hz))
  have hy := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h₂ h₃)
  change marg _ _ x = 0 at hy
  rw [he,insert_comm y k,hs _ (by simp [ky,hb]),ite_eq_left zx,er,sub_eq_zero,div_mul_eq_mul_div,
      eq_div_iff (massPos M _ _)] at hy
  exact hc (sub_eq_zero.mpr hy)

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

theorem subGood {H : Graph (Fin n)} (hs : H.Sub G) (hv : Good G t y Z) :
    Good H t y Z := fun M x => hv (M.lift hs) x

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
theorem smaller (hg : Acyclic G) (rt : G t = ∅)
    (ht : t ∉ insert k Z) (hy : y ∉ insert k Z)
    (hk : k ∉ Z) (ho : ∀ i, k ∉ G i)
    (hv : Good G t y (insert k Z)) : Good G t y Z := by
  simp only [mem_insert,not_or] at ht hy
  let H := bar G {k}
  have hs : H.Sub G := barSub _ _
  have ha := acyclic_subgraph hg hs
  have hh : H t = ∅ := by simp [H,bar,ht.1,rt]
  have hd : Detached H k :=
    ⟨by simp [H,bar],fun j h => ho j (hs _ h)⟩
  have hv' := drop ha ht.2 hy.2 hk (Ne.symm ht.1) (Ne.symm hy.1)
    (.inl (sepDetached hd ht.1 ht.2 hk)) (subGood hs hv)
  intro M x
  let N : Net H := {
    cpt := (reset M k).cpt
    norm := (reset M k).norm
    pos := (reset M k).pos
    local_ := by
      intro i z w h
      by_cases e : i = k
      · simp [reset,toss,e]
      · exact (reset M k).local_ _ _ _ (by simpa [H,bar,e] using h) }
  have e (S : Finset (Fin n)) (hk : k ∉ S) (z : X n) :
      marg M.joint S z = marg N.joint S z :=
    (sameMarginSink hg ho M (reset M k) (fun i hi => by simp [reset,toss,hi]) S hk z).symm
  have c (U W : Finset (Fin n)) (hu : k ∉ U) (hw : k ∉ W) (z : X n) :
      cond M.joint U W z = cond N.joint U W z := by
    rw [cond,cond,e W hw,e _ (by simp [hu,hw])]
  rw [rootEffect hg rt, c {y} {t} (by simp [Ne.symm hy.1]) (by simp [Ne.symm ht.1]),
    ← rootEffect ha hh, ← hv' N]
  have kt : k ∉ ({t} : Finset _) := by simp [Ne.symm ht.1]
  simp only [score,c Z {t} hk kt,c {t} ∅ kt (notMem_empty _),
    c {y} (insert t Z) (by simp [Ne.symm hy.1]) (by simp [Ne.symm ht.1,hk])]

def Sinks (G : Graph (Fin n)) (S : Finset (Fin n)) :=
  ∀ i ∈ S, ∀ j, i ∉ G j

-- If a second sink cannot distinguish the chosen sink's conditional
-- probabilities, delete that second sink and apply induction.
theorem sinkDrop (hg : Acyclic G) (rt : G t = ∅) (kt : k ≠ t) (ky : k ≠ y)
    (ho : ∀ i, k ∉ G i) (ht : t ∉ Z) (hy : y ∉ Z) (hk : k ∉ Z)
    (hs : Sinks G Z) (hv : Good G t y (insert k Z)) :
    DSep G {t} {k} Z ∨ DSep G {y} {k} (insert t Z) := by
  induction Z using Finset.strongInduction with
  | H Z ih =>
    by_cases h : ∃ v ∈ Z, DSep G {k} {v} (insert t (Z.erase v))
    · obtain ⟨v,hvZ,hd⟩ := h
      have ne : v ≠ k := by rintro rfl; contradiction
      have e : insert v (insert k (Z.erase v)) = insert k Z := by rw [insert_comm,insert_erase hvZ]
      have g : Good G t y (insert k (Z.erase v)) :=
        smaller hg rt (by rw [e]; simp [Ne.symm kt,ht]) (by rw [e]; simp [Ne.symm ky,hy])
          (by simp [ne]) (hs v hvZ) (by rw [e]; exact hv)
      rcases ih _ (erase_ssubset hvZ) (fun h => ht (mem_of_mem_erase h))
        (fun h => hy (mem_of_mem_erase h)) (fun h => hk (mem_of_mem_erase h))
        (fun i hi => hs i (mem_of_mem_erase hi)) g with d|d
      · left
        simpa only [insert_erase hvZ] using (addCond hg d.symm (.inr hd)).symm
      · right
        simpa only [insert_comm v t,insert_erase hvZ] using (addCond hg d.symm (.inl hd)).symm
    by_cases h₁ : DSep G {t} {k} Z
    · exact .inl h₁
    right
    by_contra h₂
    have hb : k ∉ insert t Z := by simp [kt,hk]
    have full : ∀ v ∈ insert t Z, ¬ DSep G {k} {v} ((insert t Z).erase v) := by
      intro v he
      rcases mem_insert.mp he with rfl|he
      · rw [erase_insert ht]
        exact fun p => h₁ p.symm
      · have vt : v ≠ t := by rintro rfl; contradiction
        rw [erase_insert_of_ne vt.symm]
        exact fun p => h ⟨_,he,p⟩
    obtain ⟨M,hc,hd⟩ := separate (y := y) hg hb full (fun e => h₂ e.symm)
    exact exclude hg (by simp [Ne.symm kt,ht]) hv ho ky hb (insert_comm _ _ _) M hc hd
      (fun e => (kt e).elim)

theorem rootSep (hg : Acyclic G) (rt : G t = ∅) (ty : t ≠ y)
    (ht : t ∉ Z) (hy : y ∉ Z) (hs : Sinks G Z) (hv : Good G t y Z) :
    DSep G {t} {y} Z := by
  induction Z using Finset.induction_on with
  | empty =>
    apply DSep.symm
    apply byCond hg
    intro M
    rw [insert_empty_eq,← rootEffect hg rt,← hv M,score,off_empty,sum_singleton,
      show cond M.joint ∅ {t} (nil _) = 1 by rw [cond,empty_union,div_self (massPos M _ _)],one_mul]
    exact (cond_total _ (notMem_empty t) ty.symm _ (fun _ => pos M _ _)).symm
  | @insert k Z hk ih =>
    simp only [mem_insert,not_or] at ht hy
    have sk := hs k (mem_insert_self _ _)
    have s : Sinks G Z := fun i hi => hs i (mem_insert_of_mem hi)
    have d := sinkDrop hg rt (Ne.symm ht.1) (Ne.symm hy.1) sk ht.2 hy.2 hk s hv
    have a := ih ht.2 hy.2 s (drop hg ht.2 hy.2 hk (Ne.symm ht.1) (Ne.symm hy.1) d hv)
    rcases d with d|d
    · exact addCond hg a (.inl d)
    · exact (addCond hg a.symm (.inr d)).symm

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

end
end FD

open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

-- Ancestral moral graph and binding facts.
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

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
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

private theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := anc_iff_reaches.mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

private theorem moral_region (G : Graph (Fin n)) {X Y Z : Finset (Fin n)}
    (hd : DSep G X Y Z) :
    ∃ P : Fin n → Prop, (∀ i ∈ X, i ∉ Z → P i) ∧ (∀ i ∈ Y, i ∉ Z → ¬ P i) ∧
    (∀ c ∈ ancestors G (X ∪ Y ∪ Z),
     ∀ i ∈ insert c (G c), i ∉ Z → ∀ j ∈ insert c (G c), j ∉ Z → P i → P j) := by
  let S := ancestors G (X ∪ Y ∪ Z)
  let L := addNeighbours G S Z
  let R := L^[n] (X \ Z)
  have hr : L R = R := by
    simpa only [Fintype.card_fin] using iterate_finset_fixed L (fun _ => subset_union_left) (X \ Z)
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
    insert_subset hc (fun _ e => paClosed G _ hc e)
  refine Or.inr ⟨jz,i,hir,hu hi,hu hj,?_⟩
  rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
  · exact (he rfl).elim
  · exact Or.inl hj
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr ⟨c,hc,hi,hj⟩)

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

variable {S U X Z : Finset (Fin n)} {v a : Fin n}
abbrev State (n : ℕ) := Fin n → Fin 2
private noncomputable def event (E : Finset (Fin n)) (x : State n) (P : State n → ℝ)
    (w : State n) := if w ∈ agree E x then P w else 0

private theorem ev_marg (P : State n → ℝ) (E Z : Finset (Fin n)) (x z : State n)
    (h : ∀ i ∈ E, z i = x i) :
    marg (event E x P) Z z = marg P (E ∪ Z) z := by
  rw [marg_eq_agree,marg_eq_agree]
  unfold event
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext w
  simp only [mem_filter,mem_agree,mem_union,or_imp,forall_and]
  rw [and_comm]
  exact and_congr (forall₂_congr fun i hi => by rw [h i hi]) Iff.rfl

private theorem marg_free (F : State n → ℝ) (hv : v ∉ U) (z : State n) :
    marg F U z = ∑ w ∈ off (univ \ insert v U) z, ∑ b, F (Function.update w v b) := by
  rw [← sum_off_insert (by simp), show insert v (univ \ insert v U) = univ \ U by
    ext i; by_cases e : i = v <;> simp [e,hv]]
  unfold marg off
  simp

-- In the following expressions B includes the treatment. The copy in
-- the first marginal is held fixed while the other copy is summed out.
def wt (P : Law (Fin n)) (A : Finset (Fin n)) (t : Fin n) (x z : State n) :=
  marg P (insert t A) (Function.update z t (x t))

def score (P : Law (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) (x : State n) :=
  ∑ z ∈ off (A ∪ B) x, wt P A t x z * marg P B z * cond P {y} (A ∪ B) z

def ValidB (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  ∀ (M : Net G) x, score M.joint t y A B x = marg M.joint {t} x * M.effect t y x

theorem start (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    ValidB G t y (R 2) (insert t (R 3)) := by
  intro M x
  obtain ⟨_,ta,tb,_⟩ := apart hr
  rw [← hv (fun _ => 2) M x]
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    hr.treatment, hr.outcome, singleton_union, SetFormula.eval_sum,
    SetFormula.eval_mul, SetFormula.eval_prob]
  rw [score,union_insert,sum_off_insert (by simp [ta,tb]),mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have h : z t = x t := FD.memOff.mp hz t (by simp [ta,tb])
  have mt : marg M.joint {t} x = marg M.joint {t} z := marg_congr _ _ (by simp [h])
  have eq (f : State n → ℝ) :
      ∑ w ∈ off {t} z, f w = ∑ u, f (Function.update z t u) := by
    rw [← insert_empty_eq,sum_off_insert (notMem_empty t),off_empty,sum_singleton]
  unfold off at eq
  rw [eq (fun w => cond M.joint {t} (R 3) w * cond M.joint {y} (insert t (R 2 ∪ R 3)) w)]
  simp only [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have b : marg M.joint (R 3) (Function.update z t u) = marg M.joint (R 3) z :=
    marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi tb) _ _
  rw [wt,Function.update_idem,← h,Function.update_eq_self,mt]
  simp only [cond,union_comm (R 2) {t},singleton_union,union_empty,FD.total hg,div_one,b]
  rw [← mul_assoc (marg _ (R 3) _),mul_div_cancel₀ _ (massPos M _ _),
    ← mul_assoc (marg _ {t} _),mul_div_cancel₀ _ (massPos M _ _),mul_assoc]

theorem wt_const (P : Law (Fin n)) (x z : State n) (u : Fin 2)
    (va : v ∉ A) : wt P A t x (Function.update z v u) = wt P A t x z := by
  apply marg_congr
  intro i hi
  by_cases e : i = t
  · simp [e]
  rw [Function.update_of_ne e, Function.update_of_ne e,
    Function.update_of_ne (ne_of_mem_of_not_mem ((mem_insert.mp hi).resolve_left e) va)]

theorem sumWt (P : Law (Fin n)) (ta : t ∉ A) (x : State n) :
    ∑ z ∈ off A x, wt P A t x z = marg P {t} x := by
  rw [← sumMargSet P (show Disjoint A {t} by simp [ta]) x,union_comm,singleton_union]
  refine sum_congr rfl fun z hz => ?_
  rw [wt,← FD.memOff.mp hz t ta,Function.update_eq_self]

theorem sumProd (P Q : Law (Fin n)) (ta : t ∉ A) (ab : Disjoint A B) (x : State n) :
    ∑ z ∈ off (A ∪ B) x, wt P A t x z * marg Q B z =
      marg P {t} x * marg Q ∅ x := by
  rw [splitSum ab,← sumWt P ta x,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  have we (w) (hw : w ∈ off B z) : wt P A t x w = wt P A t x z := by
    apply marg_congr
    intro i hi
    by_cases e : i = t
    · simp [e]
    rw [Function.update_of_ne e,Function.update_of_ne e]
    exact FD.memOff.mp hw i (disjoint_left.mp ab ((mem_insert.mp hi).resolve_left e))
  have eq : marg Q ∅ x = marg Q ∅ z := by simp [marg_empty]
  rw [eq,← sumMargSet Q (disjoint_empty_right B) z,union_empty,mul_sum]
  exact sum_congr rfl fun w hw => by rw [we w hw]

def avg (M : Net G) (t : Fin n) (A B : Finset (Fin n))
    (x : State n) (g : State n → ℝ) :=
  ∑ z ∈ off (A ∪ B) x, wt M.joint A t x z * marg M.joint B z *
    (marg g (A ∪ B) z / marg M.joint (A ∪ B) z)

def Good (G : Graph (Fin n)) (t : Fin n) (A B X : Finset (Fin n)) :=
  ∀ (M : Net G) (x : State n) (E : Finset (Fin n)), E ⊆ X →
    avg M t A B x (event E x M.joint) =
      marg M.joint {t} x * marg (M.doJoint {t} x) E x

theorem singleAvg (M : Net G) (x : State n) (hy : y ∉ A ∪ B) :
    avg M t A B x (event {y} x M.joint) = score M.joint t y A B x := by
  apply sum_congr rfl
  intro z hz
  rw [ev_marg _ _ _ _ _ (by simpa using FD.memOff.mp hz y hy)]
  rfl

theorem good_start (hg : Acyclic G) (ta : t ∉ A) (ab : Disjoint A B)
    (hy : y ∉ A ∪ B) (hv : ValidB G t y A B) : Good G t A B {y} := by
  intro M x E he
  by_cases h : y ∈ E
  · rw [Subset.antisymm he (singleton_subset_iff.mpr h),singleAvg M x hy,hv]
    rfl
  have e : E = ∅ := eq_empty_of_forall_notMem fun i hi => h (mem_singleton.mp (he hi) ▸ hi)
  have ee : event E x M.joint = M.joint := by funext w; simp [event,e,mem_agree]
  rw [ee,e]
  simp only [avg,div_self (massPos M _ _),mul_one,sumProd _ _ ta ab,FD.total hg]
  rw [marg_empty _ x,M.sum_doJoint hg,mul_one]

/-- Replace one tested variable outside S by its parents. Set its table
to report the chosen parent event with probability 1/2 on the event and
1/4 off it. Subtract the identity for the other tested variables. -/
private theorem good_expand {X : Finset (Fin n)} (hg : Good G t A B X)
    (vt : v ∉ insert t (A ∪ B)) (vx : v ∈ X) (vg : v ∉ G v) :
    Good (under G {v}) t A B (X.erase v ∪ G v) := by
  classical
  intro M x E sub
  let C := E ∩ X.erase v
  let D := E ∩ G v
  have union : C ∪ D = E := by
    ext i
    have h (e : i ∈ E) := mem_union.mp (sub e)
    simp only [C,D,mem_union,mem_inter]; tauto
  have vc : v ∉ C := by simp [C]
  have vd : v ∉ D := by simp [D,vg]
  let val (w : State n) := if w ∈ agree D x then (1/2 : ℝ) else 1/4
  let N : Net G := {
    cpt := fun i w b => if i = v then
      (if b = x v then val w else (1-val w)) else M.cpt i w b
    local_ := by
      intro i w z e
      by_cases h : i = v
      · subst i
        have eq : w ∈ agree D x ↔ z ∈ agree D x := by
          simp only [mem_agree]
          exact forall₂_congr fun j hj => by rw [e _ (mem_inter.mp hj).2]
        simp only [val,eq,ite_true]
      simp only [ite_eq_right h,M.local_ i w z (fun _ hj => e _ (mem_sdiff.mp hj).1)]
    pos := by
      intro i w b
      unfold val
      split_ifs <;> norm_num
      exact M.pos _ _ _
    norm := by
      intro i w
      by_cases h : i = v
      · simp only [h,ite_true]
        have eq : ∀ a : Fin 2, ∑ b : Fin 2, (if b = a then val w else (1-val w)) = 1 := by
          intro a
          rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
            norm_num [Fin.sum_univ_succ]
        exact eq _
      simp [h,M.norm]
  }
  let f (w : State n) := ∏ j ∈ univ.erase v, M.cpt j w (w j)
  have fix (w : State n) (b : Fin 2) (i : Fin n) :
      M.cpt i (Function.update w v b) = M.cpt i w :=
    M.local_ _ _ _ fun j hj => Function.update_of_ne (by simpa using (mem_sdiff.mp hj).2) _ _
  have keep (w : State n) (b : Fin 2) (i : Fin n) :
      N.cpt i (Function.update w v b) = N.cpt i w :=
    by
      by_cases e : i = v
      · subst i
        exact N.local_ _ _ _ fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj vg) _ _
      simp only [N,ite_eq_right e,fix]
  have jm (w : State n) (b : Fin 2) : M.joint (Function.update w v b) = M.cpt v w b * f w := by
    rw [Model.joint,← mul_prod_erase _ _ (mem_univ v),fix,Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [fix,Function.update_of_ne (mem_erase.mp hj).1]
  have jn (w : State n) (b : Fin 2) : N.joint (Function.update w v b) = N.cpt v w b * f w := by
    rw [Model.joint,← mul_prod_erase _ _ (mem_univ v),keep,Function.update_self]
    congr 1
    apply prod_congr rfl
    intro j hj
    have e := (mem_erase.mp hj).1
    rw [keep,Function.update_of_ne e]
    simp [N,e]
  have same (Z : Finset (Fin n)) (hv : v ∉ Z) (z : State n) :
      marg N.joint Z z = marg M.joint Z z := by
    rw [marg_free _ hv,marg_free M.joint hv]
    simp only [jm,jn,← sum_mul,M.norm,N.norm]
  have ev (U : Finset (Fin n)) (hu : v ∉ U) (w : State n) (b : Fin 2) :
      Function.update w v b ∈ agree U x ↔ w ∈ agree U x := by
    simp only [mem_agree]
    exact forall₂_congr fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hu)]

  have trans (P Q : Law (Fin n)) (l : State n → ℝ)
      (pm : ∀ w b, P (Function.update w v b) = M.cpt v w b * l w)
      (qn : ∀ w b, Q (Function.update w v b) = N.cpt v w b * l w)
      (Z : Finset (Fin n)) (hv : v ∉ Z) (z : State n) :
      marg (event (insert v C) x Q) Z z =
        (marg (event E x P) Z z + marg (event C x P) Z z)/4 := by
    rw [marg_free _ hv,marg_free _ hv,marg_free _ hv,← sum_add_distrib,sum_div]
    apply sum_congr rfl
    intro w _
    have e (b : Fin 2) : Function.update w v b ∈ agree (insert v C) x ↔
        b = x v ∧ w ∈ agree C x := by
      rw [← ev C vc w b]; simp [mem_agree]
    have ec : w ∈ agree E x ↔ w ∈ agree C x ∧ w ∈ agree D x := by
      rw [← union]; simp [mem_agree,or_imp,forall_and]
    have ve : v ∉ E := by rw [← union]; simp [vc,vd]
    simp only [event,e,ev C vc,ev E ve,ec,pm,qn,ite_and]
    by_cases hc : w ∈ agree C x <;> by_cases hd : w ∈ agree D x <;>
      simp [hc,hd,← sum_mul,M.norm,N,val] <;> ring

  have ht : v ∉ ({t} : Finset (Fin n)) := fun e => vt (singleton_subset_iff.mpr (mem_insert_self t _) e)
  have one := hg N x (insert v C) (insert_subset vx (inter_subset_right.trans (erase_subset _ _)))
  have two := hg (M.lift (show (under G {v}).Sub G from fun _ _ e => (mem_sdiff.mp e).1))
      x C (inter_subset_right.trans (erase_subset _ _))

  change avg M t A B x (event C x M.joint) = marg M.joint {t} x * marg (M.doJoint {t} x) C x at two
  have vs : v ∉ A ∪ B := fun h => vt (mem_insert_of_mem h)
  have va : v ∉ insert t A := fun h => vt (insert_subset_insert _ subset_union_left h)
  have vb : v ∉ B := fun h => vs (mem_union_right _ h)
  have left : avg N t A B x (event (insert v C) x N.joint) =
      (avg M t A B x (event E x M.joint) + avg M t A B x (event C x M.joint))/4 := by
    unfold avg
    rw [← sum_add_distrib,sum_div]
    apply sum_congr rfl
    intro z _

    simp only [wt,same _ va,same _ vb,same _ vs,trans _ _ f jm jn _ vs]
    ring
  let l (w : State n) := if w t = x t then
    ∏ i ∈ (univ \ {t}).erase v, M.cpt i w (w i) else (0:ℝ)
  have mv : v ∈ (univ \ {t} : Finset (Fin n)) := mem_sdiff.mpr ⟨mem_univ _,ht⟩
  have tv : t ≠ v := (show v ≠ t by simpa using ht).symm
  have pm (w : State n) (b : Fin 2) :
      M.doJoint {t} x (Function.update w v b) = M.cpt v w b * l w := by
    simp only [Model.doJoint,mem_singleton,forall_eq,Function.update_of_ne tv,l]
    split
    · rw [← mul_prod_erase _ _ mv,fix,Function.update_self]
      congr 1
      exact prod_congr rfl fun i hi => by rw [fix,Function.update_of_ne (ne_of_mem_erase hi)]
    rw [mul_zero]
  have qn (w : State n) (b : Fin 2) :
      N.doJoint {t} x (Function.update w v b) = N.cpt v w b * l w := by
    simp only [Model.doJoint,mem_singleton,forall_eq,Function.update_of_ne tv,l]
    split
    · rw [← mul_prod_erase _ _ mv,keep,Function.update_self]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      rw [keep,Function.update_of_ne (ne_of_mem_erase hi)]
      simp [N,ne_of_mem_erase hi]
    rw [mul_zero]
  have right := trans _ _ l pm qn ∅ (notMem_empty _) x
  simp only [ev_marg _ _ _ _ _ (fun _ _ => rfl),union_empty] at right
  rw [left,right,same _ ht,two] at one
  linarith only [one]

private def Front (G : Graph (Fin n)) (U : Finset (Fin n)) (y : Fin n) :=
  U ∩ insert y ((ancestors G (insert y U) \ U).biUnion G)

/-- Repeatedly expand until all remaining tests lie in U. All the
tables in U retain their original parents. -/
private theorem good_front (hG : Acyclic G) (start : Good G t A B {y})
    (su : insert t (A ∪ B) ⊆ U) (cl : ∀ i ∈ U, G i ⊆ U) :
    ∃ H : Graph (Fin n), Good H t A B (Front G U y) ∧ H.Sub G ∧ ∀ i ∈ U, H i = G i := by
  classical
  obtain ⟨r,hr⟩ := hG
  let X (P : Finset (Fin n)) := insert y (P.biUnion G) \ P
  suffices work : ∀ P : Finset (Fin n), Disjoint P U → Good (under G P) t A B (X P) →
      ∃ H : Graph (Fin n), Good H t A B (Front G U y) ∧ H.Sub G ∧ ∀ i ∈ U, H i = G i from
    work ∅ (by simp) (by simpa [X] using start)
  intro P
  induction hm : n - P.card using Nat.strong_induction_on generalizing P with
  | ind k ih =>
    intro pu ok
    by_cases sub : X P ⊆ U
    · have anc : ancestors G (insert y U) ⊆ P ∪ U := by
        have aux (i) (h : i ∈ insert y (P.biUnion G)) : i ∈ P ∪ U :=
          mem_union.mpr (or_iff_not_imp_left.mpr fun n => sub (mem_sdiff.mpr ⟨h,n⟩))
        exact fun i hi => back_prop G _ (fun i => i ∈ P ∪ U)
          (fun j hj => (mem_insert.mp hj).elim (fun e => aux j (mem_insert.mpr (Or.inl e)))
            (mem_union_right _))
          (fun j hj k hk => (mem_union.mp hj).elim (fun m => aux k
            (mem_insert_of_mem (mem_biUnion.mpr ⟨j,m,hk⟩))) (fun m => mem_union_right _ (cl _ m hk))) i hi
      refine ⟨under G P,fun M x E he => ok M x E (he.trans ?_),
        fun _ _ e => (mem_sdiff.mp e).1,?_⟩
      · intro i hi
        obtain ⟨iu,h⟩ := mem_inter.mp hi
        refine mem_sdiff.mpr ⟨?_,disjoint_right.mp pu iu⟩
        rcases mem_insert.mp h with eq|h
        · exact mem_insert.mpr (Or.inl eq)
        obtain ⟨j,hj,e⟩ := mem_biUnion.mp h
        obtain ⟨ja,ju⟩ := mem_sdiff.mp hj
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,(mem_union.mp (anc ja)).resolve_right ju,e⟩)
      · intro i hi
        ext j
        exact mem_sdiff.trans (and_iff_left_of_imp (fun e => disjoint_right.mp pu (cl _ hi e)))
    obtain ⟨v,hv,nu⟩ := not_subset.mp sub
    have np := (mem_sdiff.mp hv).2
    have nv : v ∉ (under G P) v := fun e => lt_irrefl _ (hr v v (mem_sdiff.mp e).1)
    have hnxt := good_expand ok (fun h => nu (su h)) hv nv
    have smaller : n - (insert v P).card < k := by
      have h := card_le_univ (insert v P)
      rw [Fintype.card_fin,card_insert_of_notMem np] at h
      rw [card_insert_of_notMem np]; omega
    refine ih _ smaller (insert v P) rfl (disjoint_insert_left.mpr ⟨nu,pu⟩) ?_
    have g : under (under G P) {v} = under G (insert v P) := by
      funext j; ext k; simp [under]; tauto
    have e : (X P).erase v ∪ (under G P) v = X (insert v P) := by
      ext j
      have ne (h : j ∈ G v) : j ≠ v := by rintro rfl; exact lt_irrefl _ (hr _ _ h)
      simp only [X,under,mem_union,mem_erase,mem_sdiff,mem_insert,biUnion_insert]; tauto
    rwa [g,e] at hnxt

-- Averaging out the external treatment gives the independent product
-- of the two block marginals. The right side is polynomial in the tables.
def productScore (P : Law (Fin n)) (y : Fin n) (A B : Finset (Fin n)) (x : State n) :=
  ∑ z ∈ off (A ∪ B) x, marg P A z * marg P B z * cond P {y} (A ∪ B) z

def target (M : Net G) (t y : Fin n) (x : State n) :=
  ∑ u, marg M.joint {t} (Function.update x t u) * M.effect t y (Function.update x t u)

theorem average (ta : t ∉ A) (tb : t ∈ B) (hv : ValidB G t y A B)
    (M : Net G) (x : State n) : productScore M.joint y A B x = target M t y x := by
  have e (u : Fin 2) : off (A ∪ B) (Function.update x t u) = off (A ∪ B) x := by
    ext z
    simp only [FD.memOff]
    exact forall₂_congr fun i hi => by
      rw [Function.update_of_ne (show i ≠ t by rintro rfl; exact hi (mem_union_right _ tb))]
  simp only [target,← hv M,score,e,wt,Function.update_self]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_mul,← sum_mul,sum_marg_insert M.joint ta]

theorem targetPoly (M N : Net G) (t y : Fin n) (x : State n) :
    ∃ c, Poly c ∧ ∀ s (hs : 0 ≤ s) (he : s ≤ 1), c s = target (along M N s hs he) t y x := by
  let E (w : State n) (s : ℝ) := marg (fun a : State n =>
    if ∀ i ∈ ({t} : Finset _), a i = w i then
      ∏ i ∈ univ \ {t}, blend s (M.cpt i a (a i)) (N.cpt i a (a i)) else 0) {y} w
  have ep (w) : Poly (E w) := by
    unfold E marg
    apply sumP _ (fun a s => if ∀ i ∈ ({t} : Finset _), a i = w i then
      ∏ i ∈ univ \ {t}, blend s (M.cpt i a (a i)) (N.cpt i a (a i)) else 0)
    intro a _
    split
    · exact prodP _ (fun i s => blend s (M.cpt i a (a i)) (N.cpt i a (a i))) (fun _ _ => linear _ _)
    · exact const _
  refine ⟨_,sumP univ (fun u s => marg (line M N s) {t} (Function.update x t u) *
    E (Function.update x t u) s) (fun _ _ => (margPoly M N _ _).mul (ep _)),?_⟩
  intro s hs he
  refine sum_congr rfl fun u _ => ?_
  have d (w) : E w s = (along M N s hs he).effect t y w := by
    unfold E Model.effect
    congr 1
    funext z
    simp only [Model.doJoint,along,mem_singleton,forall_eq]
  rw [d]
  rfl

theorem productPole (hv : ∀ (M : Net G) x, productScore M.joint y A B x = target M t y x)
    (M N : Net G) (u : ℝ)
    (hu : mass (line M N u) (A ∪ B) = 0)
    (hn : ∀ z ∈ (off (A ∪ B) (nil (Fin n))).erase (nil _),
      marg (line M N u) (A ∪ B) z ≠ 0) :
    mass (line M N u) A * mass (line M N u) B *
      mass (line M N u) (insert y (A ∪ B)) = 0 := by
  let x := nil (Fin n)
  obtain ⟨c,cp,he⟩ := targetPoly M N t y x
  refine isolateRatio (show x ∈ off (A ∪ B) x by simp [off])
    (fun z s => marg (line M N s) (A ∪ B) z)
    (fun z s => marg (line M N s) A z * marg (line M N s) B z *
      marg (line M N s) (insert y (A ∪ B)) z)
    c u cp (fun _ => margPoly M N _ _)
    (fun _ => ((margPoly M N _ _).mul (margPoly M N _ _)).mul (margPoly M N _ _))
    ?_ (fun s hs he' i _ => massPos (along M N s hs he') _ i) hu hn
  intro s hs he'
  rw [he s hs he',← hv]
  refine sum_congr rfl fun z _ => ?_
  rw [cond,singleton_union,← mul_div_assoc]
  rfl

def toggle (v : Fin n) (z : State n) : State n :=
  fun i => if i = v then flipBit (z i) else z i

theorem toggleLaw (M : Net G) (v : Fin n) :
    ∃ N : Net G, ∀ S, mass N.joint S = marg M.joint S (toggle v (nil _)) := by
  let N : Net G := {
    cpt := fun i z u => M.cpt i (toggle v z) (if i = v then flipBit u else u)
    local_ := by
      intro i z w e
      have h : M.cpt i (toggle v z) = M.cpt i (toggle v w) :=
        M.local_ _ _ _ fun j hj => by simp [toggle,e j hj]
      rw [h]
    pos := fun _ _ _ => M.pos _ _ _
    norm := by
      intro i z
      have h := M.norm i (toggle v z)
      by_cases e : i = v
      · rw [Fin.sum_univ_two] at h ⊢
        simpa [e,flipBit,add_comm] using h
      simpa [e] using h }
  refine ⟨N,fun S => ?_⟩
  have iv : Function.Involutive (toggle v) := by
    intro z
    funext i
    by_cases e : i = v <;> simp [toggle,e,flipBit_flipBit]
  let E : State n ≃ State n := ⟨toggle v,toggle v,iv,iv⟩
  unfold mass marg
  rw [sum_filter,sum_filter]
  apply Fintype.sum_equiv E
  intro z
  have eq : E z = toggle v z := rfl
  rw [eq]
  have same (i) : toggle v z i = toggle v (nil _) i ↔ z i = 0 := by
    by_cases e : i = v
    · simp only [toggle,e,ite_true,nil]
      exact (show Function.Involutive flipBit from flipBit_flipBit).injective.eq_iff
    simp [toggle,e,nil]
  split_ifs with h h' h'
  · rfl
  · exact (h' (fun i hi => (same i).mpr (h i hi))).elim
  · exact (h (fun i hi => (same i).mp (h' i hi))).elim
  · rfl

theorem gapModel (hg : Acyclic G) (vs : v ∉ S) {i : Fin n} (hi : i ∈ S)
    (ni : i ∉ U) (bad : ¬ DSep G {v} {i} (S.erase i)) :
    ∃ M : Net G, cond M.joint {v} S (nil _) ≠ cond M.joint {v} U (nil _) := by
  by_contra! he
  apply bad
  apply distinguish hg vs hi (z := toggle i (nil _)) (by simp [toggle,nil,flipBit])
  intro M
  obtain ⟨N,hn⟩ := toggleLaw M i
  have e := he N
  unfold cond at e
  change mass N.joint _ / mass N.joint _ = mass N.joint _ / mass N.joint _ at e
  rw [hn,hn,hn,hn] at e
  rw [he M,cond,cond,e]
  have eq (W : Finset (Fin n)) (ni : i ∉ W) :
      marg M.joint W (nil _) = marg M.joint W (toggle i (nil _)) :=
    marg_congr _ _ fun j hj => by simp [toggle,ne_of_mem_of_not_mem hj ni]
  rw [eq U ni,eq _ (by simp [ni,ne_of_mem_of_not_mem hi vs])]

theorem genGap (G : Graph (Fin n)) (v : Fin n) (S U : Finset (Fin n)) :
    Generic G (fun M => cond M.joint {v} S (nil _) ≠ cond M.joint {v} U (nil _)) := by
  apply genLaw _ (fun P => mass P ({v} ∪ S) * mass P U - mass P ({v} ∪ U) * mass P S)
  · intro M
    rw [cond,cond,ne_eq,div_eq_div_iff (massPos M _ _) (massPos M _ _),ne_eq,sub_eq_zero]
    rfl
  · exact fun M N => ((massPoly M N _).mul (massPoly M N _)).sub
      ((massPoly M N _).mul (massPoly M N _))

-- Shift a sink table to make precisely one joint assignment have zero
-- mass. The two block marginals and the mass including y stay nonzero
-- there, contradicting the polynomial identity of productPole.
theorem sink_obstruction (hg : Acyclic G) (ha : A.Nonempty) (hb' : B.Nonempty)
    (ab : Disjoint A B) (hS : S = A ∪ B) (ys : y ∉ S)
    (hv : v ∈ S) (ho : ∀ i, v ∉ G i)
    (conn : ∀ i ∈ S, i ≠ v → ¬ DSep G {v} {i} ((S.erase v).erase i))
    (cy : ¬ DSep G {v} {y} (S.erase v))
    (obs : ∀ (M : Net G) x, productScore M.joint y A B x = target M t y x) :
    False := by
  let D := S.erase v
  let W := if v ∈ A then A else B
  have ky := ne_of_mem_of_not_mem hv ys
  have hb : v ∉ D := notMem_erase _ _
  have he : S = insert v D := (insert_erase hv).symm
  have full (i) (hi : i ∈ D) := conn _ (mem_of_mem_erase hi) (ne_of_mem_erase hi)
  have gap : ∃ M : Net G, cond M.joint {v} D (nil _) ≠ cond M.joint {v} (W.erase v) (nil _) := by
    have ex : ∃ i ∈ S, i ∉ W := by
      by_cases av : v ∈ A
      · obtain ⟨i,hi⟩ := hb'
        exact ⟨i,by rw [hS]; exact mem_union_right _ hi,by simpa [W,av] using disjoint_right.mp ab hi⟩
      obtain ⟨i,hi⟩ := ha
      exact ⟨i,by rw [hS]; exact mem_union_left _ hi,by simpa [W,av] using disjoint_left.mp ab hi⟩
    obtain ⟨i,hi,ni⟩ := ex
    have vw : v ∈ W := by
      unfold W
      split
      · assumption
      · next h => exact (mem_union.mp (hS ▸ hv : v ∈ A ∪ B)).resolve_left h
    have h : i ∈ D := mem_erase.mpr ⟨(ne_of_mem_of_not_mem vw ni).symm,hi⟩
    exact gapModel hg hb h (fun p => ni (mem_of_mem_erase p)) (full i h)
  obtain ⟨M₀,hc₀,hd₀⟩ := separate hg hb full cy
  have g : Generic G (fun M => cross M.joint D v y ≠ 0) :=
    genLaw _ (fun P => cross P D v y) (fun _ => Iff.rfl) (fun _ _ => crossPoly _ _ _ _ _)
  have e := genMany ((off D (nil (Fin n))).erase (nil _)) (Different (G := G) D v)
    (fun _ _ => genDiff _ _ _ _) (fun i hi => ⟨M₀,hd₀ i hi⟩)
  obtain ⟨M,⟨hc,hd⟩,hm⟩ := meet (genAnd g e.1) (genGap G v D (W.erase v)) ⟨M₀,hc₀,hd₀⟩ gap
  let x := nil (Fin n)
  let r := cond M.joint {v} D x
  have er : r = marg M.joint (insert v D) x / marg M.joint D x := by
    simp only [r,cond,singleton_union]
  have hr : 0 < r := er ▸ div_pos (FD.pos _ _ _) (FD.pos _ _ _)
  obtain ⟨N,u,hs,hu⟩ := FD.shift M ho r
  have zx : x v = 0 := rfl
  have h₀ : mass (line M N u) S = 0 := by
    change marg _ _ x = _
    rw [he,hs _ hb,ite_eq_left zx,er,div_mul_cancel₀ _ (massPos M _ _),sub_self]
  have h₁ (z : State n) (hz : z ∈ off S x) (hn : z ≠ x) :
      marg (line M N u) S z ≠ 0 := by
    rw [he] at hz ⊢
    rw [hs _ hb]
    by_cases e : z v = 0
    · rw [ite_eq_left e]
      have h : z ∈ (off D x).erase x := by
        refine mem_erase.mpr ⟨hn,FD.memOff.mpr fun i hi => ?_⟩
        by_cases p : i = v
        · subst i; exact e
        · exact FD.memOff.mp hz _ (by simp [hi,p])
      intro eq
      apply hd _ h
      change r = _
      rw [cond,singleton_union,eq_div_iff (massPos M _ _)]
      exact (sub_eq_zero.mp eq).symm
    · rw [ite_eq_right e,neg_mul,sub_neg_eq_add]
      exact (add_pos (FD.pos M _ _) (mul_pos hr (FD.pos M _ _))).ne'

  have nz (L : Finset (Fin n)) (hw : v ∈ L → L = W) : mass (line M N u) L ≠ 0 := by
    change marg _ _ x ≠ _
    by_cases h : v ∈ L
    · have q : marg (line M N u) L x = marg M.joint L x - r * marg M.joint (L.erase v) x := by
        simpa only [insert_erase h,ite_eq_left zx] using hs _ (notMem_erase v L) x
      rw [q,ne_eq,sub_eq_zero]
      intro eq
      apply hm
      change r = _
      rw [← hw h,cond,singleton_union,insert_erase h,eq_div_iff (massPos M _ _)]
      exact eq.symm
    rw [hu _ h]
    exact massPos _ _ _
  have h₂ := nz A (fun h => by simp [W,h])
  have h₃ := nz B (fun h => by simp [W,disjoint_right.mp ab h])
  have hz := productPole obs M N u (by rw [← hS]; exact h₀) (by
    rw [← hS]
    intro z hz
    exact h₁ z (mem_of_mem_erase hz) (ne_of_mem_erase hz))
  rw [← hS] at hz
  have hy := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h₂ h₃)
  change marg _ _ x = 0 at hy
  rw [he,insert_comm y v,hs _ (by simp [ky,hb]),ite_eq_left zx,er,sub_eq_zero,div_mul_eq_mul_div,
      eq_div_iff (massPos M _ _)] at hy
  exact hc (sub_eq_zero.mpr hy)

private theorem swap_prod (P : Law (Fin n)) (x : State n) :
    productScore P y A B x = productScore P y B A x := by
  unfold productScore
  rw [union_comm]
  exact sum_congr rfl fun z _ => by rw [mul_comm (marg P A _)]

private theorem iso_score (hG : Acyclic G) (ya : y ∉ A) (yb : y ∉ B)
    (ab : Disjoint A B) (W : Finset (Fin n))
    (iso : ∀ v ∈ A, v ∉ W → Detached G v)
    (M : Net G) (x : State n) :
    productScore M.joint y A B x = productScore M.joint y (A ∩ W) B x := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : A ⊆ W
    · rw [inter_eq_left.mpr h]
    obtain ⟨v,hv,nw⟩ := not_subset.mp h
    have eq : A.erase v ∩ W = A ∩ W := by
      ext i
      by_cases e : i = v <;> simp [e,nw]
    have vb := disjoint_left.mp ab hv
    have vy := ne_of_mem_of_not_mem hv ya
    rw [← eq,← ih _ (erase_ssubset hv) (fun h => ya (mem_of_mem_erase h))
        (ab.mono_left (erase_subset _ _)) (fun _ h => iso _ (mem_of_mem_erase h))]
    have sep := sepDetached (iso v hv nw) vy.symm
      (show y ∉ A.erase v ∪ B by simp [ya,yb]) (by simp [vb])
    have d (z) : cond M.joint {y} (A ∪ B) z = cond M.joint {y} (A.erase v ∪ B) z := by
      simpa only [singleton_union,← insert_union,insert_erase hv] using markov hG M sep z
    have b (w : State n) (u : Fin 2) :
        marg M.joint B (Function.update w v u) = marg M.joint B w :=
      marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi vb) _ _
    have p (z) : ∑ u : Fin 2, marg M.joint A (Function.update z v u) = marg M.joint (A.erase v) z :=
      by simpa only [insert_erase hv] using sum_marg_insert M.joint (notMem_erase v A) z
    have e : A ∪ B = insert v (A.erase v ∪ B) := by rw [← insert_union,insert_erase hv]
    unfold productScore
    rw [show off (A ∪ B) x = off (insert v (A.erase v ∪ B)) x by rw [← e],
      sum_off_insert (by simp [vb])]
    simp only [d,condEq _ (show v ∉ ({y} : Finset _) ∪ (A.erase v ∪ B) by simp [vy,vb]),
      b,← sum_mul,p]
/-- Connectivity of the families of the ancestral graph, joining a
parent's family to its child's when the parent is outside S. -/
private def Block (G : Graph (Fin n)) (S U : Finset (Fin n)) (x i : Fin n) :=
  ∀ P : Fin n → Prop, P x →
    (∀ c ∈ U, ∀ j ∈ G c, j ∉ S → (P j ↔ P c)) → P i

private def Touch (G : Graph (Fin n)) (S U : Finset (Fin n)) (x i : Fin n) :=
  ∃ c, Block G S U x c ∧ i ∈ insert c (G c)

variable {x c j : Fin n}

private theorem block_self : Block G S U x x := fun _ h _ => h

private theorem block_edge (hc : c ∈ U) (e : j ∈ G c) (nj : j ∉ S) :
    Block G S U x j ↔ Block G S U x c :=
  ⟨fun h P px cl => (cl _ hc _ e nj).mp (h P px cl),
    fun h P px cl => (cl _ hc _ e nj).mpr (h P px cl)⟩

private theorem block_in (xu : x ∈ U) (cl : ∀ i ∈ U, G i ⊆ U) (h : Block G S U x c) :
    c ∈ U := h (· ∈ U) xu (fun _ hc _ e _ => iff_of_true (cl _ hc e) hc)

private theorem block_same (h : Block G S U x c) : Block G S U c i ↔ Block G S U x i := by
  have sym : Block G S U c x := by
    intro P pc cl
    by_contra np
    exact h (fun i => ¬ P i) np (fun a ha b e nb => not_congr (cl _ ha _ e nb)) pc
  exact ⟨fun b P p l => b P (h P p l) l,fun b P p l => b P (sym P p l) l⟩

private theorem block_color {J : Graph (Fin n)} {Z : Finset (Fin n)}
    (zs : Z ⊆ S)
    (eq : ∀ i, Block G S U x i → J i = G i)
    (anc : ∀ i, Block G S U x i → i ∈ ancestors J ({v} ∪ {j} ∪ Z))
    (tv : Touch G S U x v) (tj : Touch G S U x j)
    (vz : v ∉ Z) (jz : j ∉ Z) : ¬ DSep J {v} {j} Z := by
  intro sep
  obtain ⟨P,pv,pj,step⟩ := moral_region J sep
  let Q (k) := ∀ u ∈ insert k (G k), u ∉ Z → P u
  have gen (k) (hk : Block G S U x k) (a) (e : a ∈ insert k (G k)) (na : a ∉ Z)
      (pa : P a) : Q k := by
    intro u hu nu
    rw [← eq _ hk] at e hu
    exact step k (anc _ hk) _ e na _ hu nu pa
  obtain ⟨b,hb,eb⟩ := tv
  obtain ⟨a,ha,ea⟩ := tj
  have qb := gen b hb _ eb vz (pv _ (mem_singleton_self _) vz)
  have qa : Q a := by
    refine ((block_same hb).mpr ha (fun k => Block G S U x k → Q k) (fun _ => qb) ?_) ha
    intro d hd u e ns
    have hl := block_edge (x := x) hd e ns
    have nz : u ∉ Z := fun h => ns (zs h)
    constructor
    · intro q l
      have lu := hl.mpr l
      exact gen _ l _ (mem_insert_of_mem e) nz (q lu _ (mem_insert_self _ _) nz)
    · intro q lu
      exact gen _ lu _ (mem_insert_self _ _) nz (q (hl.mp lu) _ (mem_insert_of_mem e) nz)
  exact pj _ (mem_singleton_self _) jz (qa _ ea jz)

/-- Keep only tables in the chosen component. Variables outside its
families become isolated and can be summed out. A last table in the
component then gives the sink required by the pole argument. -/
private theorem mono_block {H : Graph (Fin n)} {X : Finset (Fin n)}
    (hG : Acyclic G) (ta : t ∉ A) (tb : t ∈ B) (ab : Disjoint A B)
    (hs : S = A ∪ B) (hu : U = ancestors G S)
    (good : Good H t A B X) (eq : ∀ i ∈ U, H i = G i)
    (xx : x ∈ X) (xu : x ∈ U) (xs : x ∉ S)
    (ha : ∃ a ∈ A, Touch G S U x a) (hb : ∃ b ∈ B, Touch G S U x b) : False := by
  classical
  let L := Block G S U x
  let W := univ.filter (Touch G S U x)
  let J : Graph (Fin n) := fun c => if L c then G c else ∅
  let A' := A ∩ W
  let B' := B ∩ W
  let S' := A' ∪ B'
  have sub : S' ⊆ S := by
    rw [hs]
    exact union_subset_union inter_subset_left inter_subset_left
  have cl : ∀ i ∈ U, G i ⊆ U := by
    rw [hu]; exact fun _ hi _ hj => paClosed _ _ hi hj
  have lu (i) (h : L i) := block_in xu cl h
  have jl (i) (h : L i) : J i = G i := ite_eq_left h
  have js : J.Sub H := by
    intro i
    by_cases hi : L i
    · rw [jl i hi,eq i (lu i hi)]
    simp [J,hi]
  obtain ⟨r,hr⟩ := hG
  have ac : Acyclic J := ⟨r,fun i j e => hr _ _ (by
    by_cases hi : L i
    · rwa [jl i hi] at e
    simp [J,hi] at e)⟩
  have anc (i) (h : L i) : i ∈ ancestors J S' := by
    have ii := lu i h
    rw [hu] at ii
    obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp ii
    have first (d) (hd : L d) (ds : d ∈ S) : d ∈ ancestors J S' := by
      have dw : d ∈ W := mem_filter.mpr ⟨mem_univ _,d,hd,mem_insert_self _ _⟩
      apply ancSelf
      rw [hs] at ds
      simp only [S',A',B',mem_union,mem_inter] at ds ⊢
      tauto
    clear ii
    revert h
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun h => first _ h hk
    | @head i j e p ih =>
      intro h
      by_cases is : i ∈ S
      · exact first _ h is
      have ju : j ∈ U := by rw [hu]; exact anc_iff_reaches.mpr ⟨k,hk,p⟩
      have lj := (block_edge ju e is).mp h
      exact paClosed J _ (ih lj) (by rw [jl _ lj]; exact e)
  obtain ⟨v,hv,mx⟩ := (univ.filter L).exists_max_image r
    ⟨x,mem_filter.mpr ⟨mem_univ _,block_self⟩⟩
  have lv := (mem_filter.mp hv).2
  have sink (i) : v ∉ J i := by
    by_cases hi : L i
    · rw [jl i hi]
      exact fun e => (not_lt_of_ge (mx i (mem_filter.mpr ⟨mem_univ _,hi⟩))) (hr _ _ e)
    simp [J,hi]
  have vs : v ∈ S' := by
    obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp (anc _ lv)
    rcases p.cases_head with rfl | ⟨j,e,_⟩
    · exact hk
    exact (sink j e).elim
  have tv : Touch G S U x v := ⟨v,lv,mem_insert_self _ _⟩
  have nx : x ∉ S' := fun h => xs (sub h)
  have xa : x ∉ A := fun h => xs (by rw [hs]; simp [h])
  have xb : x ∉ B := fun h => xs (by rw [hs]; simp [h])
  have iso (i) (ni : i ∉ W) : J i = ∅ ∧ ∀ j, i ∉ J j := by
    have ne : ¬ Touch G S U x i := fun e => ni (mem_filter.mpr ⟨mem_univ _,e⟩)
    refine ⟨ite_eq_right (fun h => ne ⟨i,h,mem_insert_self _ _⟩),?_⟩
    intro j
    by_cases hj : L j
    · rw [jl j hj]
      exact fun e => ne ⟨j,hj,mem_insert_of_mem e⟩
    simp [J,hj]
  obtain ⟨a,ha,wa⟩ := ha
  obtain ⟨b,hb,wb⟩ := hb
  refine sink_obstruction (G := J) (A := A') (B := B') (t := t) (y := x) ac
    ⟨a,mem_inter.mpr ⟨ha,mem_filter.mpr ⟨mem_univ _,wa⟩⟩⟩
    ⟨b,mem_inter.mpr ⟨hb,mem_filter.mpr ⟨mem_univ _,wb⟩⟩⟩
    (ab.mono inter_subset_left inter_subset_left)

    rfl nx vs sink ?_ ?_ ?_
  · intro j hj jv
    have jw : j ∈ W := (mem_union.mp hj).elim (fun h => (mem_inter.mp h).2)
      (fun h => (mem_inter.mp h).2)
    have js' : j ∈ S' := hj
    refine block_color ((erase_subset _ _).trans ((erase_subset _ _).trans sub))
      jl ?_ tv (mem_filter.mp jw).2 (by simp) (by simp)
    intro i hi
    rw [union_assoc,singleton_union j,insert_erase (mem_erase.mpr ⟨jv,js'⟩),
      singleton_union,insert_erase vs]
    exact anc i hi
  · refine block_color ((erase_subset _ _).trans sub) jl ?_ tv
      ⟨x,block_self,mem_insert_self _ _⟩ (by simp) (fun h => nx (mem_of_mem_erase h))
    intro i hi
    obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp (anc _ hi)
    apply anc_iff_reaches.mpr
    exact ⟨k,by
      by_cases e : k = v
      · simp [e]
      exact mem_union_right _ (mem_erase.mpr ⟨e,hk⟩),p⟩

  · have ok : ValidB J t x A B := by
      intro M z
      have e := good (M.lift js) z {x} (singleton_subset_iff.mpr xx)
      rw [singleAvg _ _ (by simp [xa,xb])] at e
      exact e
    intro M z
    have e := average ta tb ok M z
    rw [iso_score ac xa xb ab W (fun i _ => iso i),swap_prod,
      iso_score ac xb (fun h => xa (mem_inter.mp h).1) (ab.symm.mono_right inter_subset_left) W
        (fun i _ => iso i),swap_prod] at e
    exact e
private noncomputable def Side (G : Graph (Fin n)) (S U F A : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact F.filter (fun x => x ∈ A ∨ (x ∉ S ∧ ∃ a ∈ A, Touch G S U x a))

private theorem side_mem {T : Finset (Fin n)} :
    x ∈ Side G S U T A ↔ x ∈ T ∧ (x ∈ A ∨ (x ∉ S ∧ ∃ a ∈ A, Touch G S U x a)) := by
  classical
  exact mem_filter

private theorem side_not (hs : S = insert t (A ∪ B)) (ta : t ∉ A)
    (ab : Disjoint A B) {T : Finset (Fin n)} :
    t ∉ Side G S U T A ∧ Disjoint (Side G S U T A) B := by
  constructor
  · intro h
    rcases (side_mem.mp h).2 with e|e
    · exact ta e
    exact e.1 (by simp [hs])
  refine disjoint_left.mpr fun i hi hb => ?_
  rcases (side_mem.mp hi).2 with e|e
  · exact disjoint_left.mp ab e hb
  exact e.1 (by simp [hs,hb])

private def Active (G : Graph (Fin n)) (S U X : Finset (Fin n)) (i : Fin n) :=
  ∃ x ∈ X, x ∉ S ∧ Block G S U x i

private theorem active_edge (hc : c ∈ U) (e : j ∈ G c) (nj : j ∉ S) :
    Active G S U X j ↔ Active G S U X c := by
  unfold Active
  exact exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => block_edge hc e nj

private theorem active_family (hc : c ∈ U) (e : j ∈ insert c (G c)) (nj : j ∉ S) :
    Active G S U X j ↔ Active G S U X c := by
  rcases mem_insert.mp e with rfl|e
  · rfl
  exact active_edge hc e nj

private theorem anc_subset (cl : ∀ i ∈ U, G i ⊆ U) (su : S ⊆ U) :
    ancestors G S ⊆ U := fun _ hi =>
  back_prop G S (· ∈ U) (fun _ h => su h) (fun i h _ e => cl i h e) _ hi

private theorem separates_full {H : Graph (Fin n)} {T : Finset (Fin n)}
    (hs : S = A ∪ B) (su : S ⊆ U) (cl : ∀ i ∈ U, G i ⊆ U)
    (eq : ∀ i ∈ U, H i = G i) (ab : Disjoint A B)
    (tu : T ⊆ U)
    (mono : ∀ x ∈ T, x ∉ S → (∃ a ∈ A, Touch G S U x a) →
      (∃ b ∈ B, Touch G S U x b) → False)
    (other : Z ⊆ Side G S U T B) :
    DSep H (Side G S U T A) (B ∪ Z) A := by
  classical
  let X := Side G S U T A
  let P (i) := i ∈ A ∨ (i ∉ S ∧ Active G S U X i)
  have bs (i) (hi : i ∈ B) : i ∈ S := by simp [hs,hi]
  have sa (i) (hi : i ∈ A) : i ∈ S := by simp [hs,hi]
  have bad (i) (hi : i ∈ B) : ¬ P i := fun h => h.elim
    (fun ha => disjoint_left.mp ab ha hi) (fun h => h.1 (bs i hi))
  apply sep_coloring P
  · intro i hi
    rcases (side_mem.mp hi).2 with h|h
    · exact Or.inl h
    exact Or.inr ⟨h.1,i,hi,h.1,block_self⟩
  · intro i hi
    rcases mem_union.mp hi with h|h
    · exact bad i h
    obtain ⟨it,hb|⟨ns,b,hb,e⟩⟩ := side_mem.mp (other h)
    · exact bad i hb
    intro hp
    obtain ⟨_,x,hx,nx,l⟩ := hp.resolve_left (fun ha => ns (sa i ha))
    obtain ⟨xt,q⟩ := side_mem.mp hx
    obtain ⟨d,ld,ed⟩ := e
    exact mono x xt nx ((q.resolve_left fun ha => nx (sa _ ha)).2)
      ⟨b,hb,d,(block_same l).mp ld,ed⟩
  have sub : ancestors H (X ∪ (B ∪ Z) ∪ A) ⊆ U := by
    apply anc_subset (fun i hi => by rw [eq _ hi]; exact cl _ hi)
    intro i hi
    simp only [mem_union] at hi
    rcases hi with (h|h|h)|h
    · exact tu (side_mem.mp h).1
    · exact su (bs _ h)
    · exact tu (side_mem.mp (other h)).1
    exact su (sa _ h)
  intro c hc
  have cu := sub hc
  rw [eq c cu]
  have one (j) (e : j ∈ insert c (G c)) (nj : j ∉ A) :
      P j ↔ Active G S U X c := by
    have na : j ∉ A := nj
    constructor
    · intro p
      obtain ⟨ns,q⟩ := p.resolve_left na
      exact (active_family cu e ns).mp q
    intro ac
    have ns : j ∉ S := by
      intro js
      rw [hs] at js
      have jb := (mem_union.mp js).resolve_left na
      obtain ⟨x,hx,nx,l⟩ := ac
      obtain ⟨xt,q⟩ := side_mem.mp hx
      exact mono x xt nx ((q.resolve_left fun ha => nx (sa _ ha)).2) ⟨j,jb,c,l,e⟩
    exact Or.inr ⟨ns,(active_family cu e ns).mpr ac⟩
  exact fun i hi ni j hj nj => (one i hi ni).trans (one j hj nj).symm

/-- If a variable is connected to y given the rest of S, it either
belongs to the boundary or occurs in a family joined to the boundary
through variables outside S. -/
private theorem covered (su : S ⊆ U) (cl : ∀ i ∈ U, G i ⊆ U)
    (ys : y ∉ S) (ha : a ∈ S) (conn : ¬ DSep G {y} {a} (S.erase a)) :
    a ∈ Front G U y ∨ ∃ x ∈ Front G U y, x ∉ S ∧ Touch G S U x a := by
  classical
  by_contra! hn
  let T := Front G U y
  let P (i) := i ∉ S ∧ (i ∉ U ∨ Active G S U T i)
  have front (i) (hi : i ∈ T) : P i ∨ i ∈ S := by
    by_cases h : i ∈ S
    · exact Or.inr h
    exact Or.inl ⟨h,Or.inr ⟨i,hi,h,block_self⟩⟩
  apply conn
  apply sep_coloring P
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    refine ⟨ys,or_iff_not_imp_left.mpr fun h => ?_⟩
    exact ⟨i,mem_inter.mpr ⟨not_not.mp h,mem_insert_self _ _⟩,ys,block_self⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact fun h => h.1 ha
  rw [union_assoc,singleton_union a,insert_erase ha,singleton_union]
  intro c hc
  by_cases cu : c ∈ U
  · have one (i) (e : i ∈ insert c (G c)) (ni : i ∉ S.erase a) :
        P i ↔ Active G S U T c := by
      have iu : i ∈ U := (insert_subset cu (cl c cu)) e
      constructor
      · intro p
        exact (active_family cu e p.1).mp (p.2.resolve_left (not_not.mpr iu))
      intro ac
      have ns : i ∉ S := by
        intro is
        have ia : i = a := by_contra fun h => ni (mem_erase.mpr ⟨h,is⟩)
        obtain ⟨x,hx,nx,l⟩ := ac
        exact hn.2 x hx nx ⟨c,l,ia ▸ e⟩
      exact ⟨ns,Or.inr ((active_family cu e ns).mpr ac)⟩
    exact fun i hi ni j hj nj => (one i hi ni).trans (one j hj nj).symm
  have cv : c ∈ ancestors G (insert y U) := by
    obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hc
    exact anc_iff_reaches.mpr ⟨j,insert_subset_insert _ su hj,p⟩
  have one (i) (e : i ∈ insert c (G c)) (ni : i ∉ S.erase a) : P i := by
    by_cases iu : i ∈ U
    case neg => exact ⟨fun h => iu (su h),Or.inl iu⟩
    have it : i ∈ T := mem_inter.mpr ⟨iu,mem_insert_of_mem (mem_biUnion.mpr
      ⟨c,mem_sdiff.mpr ⟨cv,cu⟩,(mem_insert.mp e).resolve_left (ne_of_mem_of_not_mem iu cu)⟩)⟩
    exact (front i it).resolve_right fun h => ni (mem_erase.mpr
      ⟨fun eq => hn.1 (eq ▸ it),h⟩)
  exact fun i hi ni j hj nj => iff_of_true (one i hi ni) (one j hj nj)

private def Covers (G : Graph (Fin n)) (S U X A : Finset (Fin n)) :=
  ∀ a ∈ A, a ∈ X ∨ ∃ x ∈ X, x ∉ S ∧ Touch G S U x a

private theorem cover_side (su : S ⊆ U) (cl : ∀ i ∈ U, G i ⊆ U)
    (ys : y ∉ S) (sa : A ⊆ S)
    (conn : ∀ a ∈ A, ¬ DSep G {y} {a} (S.erase a)) :
    Covers G S U (Side G S U (Front G U y) A) A := by
  intro a ha
  rcases covered su cl ys (sa ha) (conn a ha) with h|⟨i,hi,ni,e⟩
  · exact Or.inl (side_mem.mpr ⟨h,Or.inl ha⟩)
  exact Or.inr ⟨i,side_mem.mpr ⟨hi,Or.inr ⟨ni,a,ha,e⟩⟩,ni,e⟩

private theorem sink_side (hs : S = A ∪ B) (su : S ⊆ U)
    (cl : ∀ i ∈ U, G i ⊆ U) (ab : Disjoint A B)
    (cov : Covers G S U X A) (xu : X ⊆ U)
    (mono : ∀ x ∈ X, x ∉ S → ∀ b ∈ B, ¬ Touch G S U x b)
    (ha : a ∈ A) (sink : ∀ c ∈ U, a ∉ G c)
    (link : ¬ DSep G B {a} (A \ {a})) : a ∈ X := by
  rcases cov a ha with h|⟨x,hx,nx,c,l,e⟩
  · exact h
  exfalso
  apply link
  apply DSep.symm
  have cu := block_in (xu hx) cl l
  have ac := (mem_insert.mp e).resolve_right (sink c cu)
  subst c
  let P (i) := i ∉ B ∧ Active G S U X i
  apply sep_coloring P
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨disjoint_left.mp ab ha,x,hx,nx,l⟩
  · exact fun i hi h => h.1 hi
  have eq : {a} ∪ B ∪ (A \ {a}) = S := by
    rw [hs]
    ext i
    by_cases h : i = a <;> simp [h,ha]
    tauto
  rw [eq]
  intro d hd
  have du := anc_subset cl su hd
  have one (i) (e : i ∈ insert d (G d)) (ni : i ∉ (A \ {a})) :
      P i ↔ Active G S U X d := by
    have aux (nb : i ∉ B) : Active G S U X i ↔ Active G S U X d := by
      by_cases ns : i ∈ S
      · have ia : i = a := by
          by_contra ne
          simp only [hs,mem_union] at ns
          simp only [mem_sdiff,mem_singleton] at ni
          tauto
        have id := (mem_insert.mp e).resolve_right (by rw [ia]; exact sink d du)
        rw [id]
      exact active_family du e ns
    constructor
    · exact fun p => (aux p.1).mp p.2
    intro ad
    have nb : i ∉ B := by
      obtain ⟨j,hj,nj,lj⟩ := ad
      exact fun ib => mono j hj nj i ib ⟨d,lj,e⟩
    exact ⟨nb,(aux nb).mpr ad⟩
  exact fun i hi ni j hj nj => (one i hi ni).trans (one j hj nj).symm

private theorem transport_color {P : Fin n → Prop} (pt : t ∉ A) (xs : X ⊆ U)
    (cl : ∀ i ∈ U, G i ⊆ U) (cov : Covers G S U X A) (ts : t ∈ S)
    (step : ∀ c ∈ U, ∀ i ∈ insert c (G c), i ≠ t →
      ∀ j ∈ insert c (G c), j ≠ t → (P i ↔ P j))
    (onX : ∀ i ∈ X, P i) : ∀ i ∈ A, P i := by
  intro i hi
  rcases cov i hi with h|⟨x,hx,nx,c,l,e⟩
  · exact onX _ h
  let Q (c) := ∀ j ∈ insert c (G c), j ≠ t → P j
  have gen (c) (hc : c ∈ U) (i) (e : i ∈ insert c (G c)) (ne : i ≠ t)
      (pi : P i) : Q c := fun j hj nj => (step _ hc _ e ne _ hj nj).mp pi
  have qx : Q x := gen _ (xs hx) x (mem_insert_self _ _) (ne_of_mem_of_not_mem ts nx).symm (onX _ hx)
  have qc : Q c := by
    apply l Q qx
    intro d hd j ej nj
    have jt := (ne_of_mem_of_not_mem ts nj).symm
    exact ⟨fun q => gen _ hd _ (mem_insert_of_mem ej) jt (q _ (mem_insert_self _ _) jt),
      fun q => gen _ (cl _ hd ej) _ (mem_insert_self _ _) jt (q _ (mem_insert_of_mem ej) jt)⟩
  exact qc i e (ne_of_mem_of_not_mem hi pt)

private theorem smaller_sep {W : Finset (Fin n)} (h : DSep G X Z S)
    (ux : U ⊆ X) (wz : W ⊆ Z) (uw : Disjoint U W) :
    DSep G U W S := by
  obtain ⟨P,px,pz,e⟩ := moral_region _ h
  have ss : ancestors G (U ∪ W ∪ S) ⊆ ancestors G (X ∪ Z ∪ S) :=
    anc_subset (fun _ h => paClosed _ _ h)
      ((union_subset_union (union_subset_union ux wz) Subset.rfl).trans (ancSelf _ _))
  apply sep_coloring (fun i => if i ∈ S then i ∈ U else P i)
  · intro i hi
    split
    · exact hi
    · exact px _ (ux hi) (by assumption)
  · intro i hi
    split
    · exact disjoint_right.mp uw hi
    · exact pz _ (wz hi) (by assumption)
  intro c hc i hi ni j hj nj
  simp only [ni,nj,ite_false]
  exact ⟨e _ (ss hc) _ hi ni _ hj nj,e _ (ss hc) _ hj nj _ hi ni⟩

theorem action_sink (M : Net G) (sink : ∀ i, t ∉ G i) (nt : t ∉ A) (x : State n) :
    marg (M.doJoint {t} x) A x = marg M.joint A x := by
  rw [marg_free _ nt,marg_free M.joint nt]
  refine sum_congr rfl fun w _ => ?_
  let q := ∏ i ∈ univ.erase t, M.cpt i w (w i)
  have e (b : Fin 2) (i) : M.cpt i (Function.update w t b) = M.cpt i w :=
    M.local_ _ _ _ fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj (sink i)) _ _
  have p (b : Fin 2) : (∏ i ∈ univ.erase t, M.cpt i (Function.update w t b)
      (Function.update w t b i)) = q :=
    prod_congr rfl fun i hi => by rw [e,Function.update_of_ne (ne_of_mem_erase hi)]
  have z (b : Fin 2) : M.joint (Function.update w t b) = M.cpt t w b * q := by
    rw [decomp M t,e,p,Function.update_self]
  simp only [Model.doJoint,mem_singleton,forall_eq,Function.update_self,← erase_eq,p,z,
    ← sum_mul,M.norm,one_mul]
  simp

private theorem ev_zero (P : State n → ℝ) (x z : State n)
    (h : ¬ ∀ i ∈ X, i ∈ S → z i = x i) : marg (event X x P) S z = 0 := by
  rw [marg_eq_agree]
  apply sum_eq_zero
  intro w hw
  exact ite_eq_right fun h' => h fun i hi si =>
    (mem_agree.mp hw i si).symm.trans (mem_agree.mp h' i hi)

private theorem ev_product (hG : Acyclic G) (M : Net G) (x z : State n)
    (hS : S = A ∪ B) (ab : Disjoint X B) (ba : Disjoint Z A)
    (sx : DSep G X (B ∪ Z) (A)) (sz : DSep G Z A (B)) :
    marg (event (X ∪ Z) x M.joint) S z / marg M.joint S z =
      marg (event X x M.joint) (A) z / marg M.joint (A) z *
      (marg (event Z x M.joint) (B) z / marg M.joint (B) z) := by
  by_cases ha : ∀ i ∈ X, i ∈ A → z i = x i
  case neg =>
    rw [ev_zero M.joint x z ha,ev_zero (X := X ∪ Z) (S := S) M.joint x z
      (fun h => ha fun i hi m => h i (mem_union_left _ hi) (by
        rw [hS]; simp only [mem_union] at *; tauto)),zero_div,zero_div,zero_mul]
  by_cases hb : ∀ i ∈ Z, i ∈ B → z i = x i
  case neg =>
    rw [ev_zero M.joint x z hb,ev_zero (X := X ∪ Z) (S := S) M.joint x z
      (fun h => hb fun i hi m => h i (mem_union_right _ hi) (by
        rw [hS]; simp only [mem_union] at *; tauto)),zero_div,zero_div,mul_zero]
  let u (i : Fin n) := if i ∈ X ∪ Z then x i else z i
  have eu (i) (hi : i ∈ X ∪ Z) : u i = x i := ite_eq_left hi
  have us (i) (hi : i ∈ S) : u i = z i := by
    unfold u; split
    next h =>
      symm
      rw [hS] at hi
      rcases mem_union.mp h with h|h
      · apply ha _ h
        have := disjoint_left.mp ab h
        simp only [mem_union] at hi ⊢; tauto
      apply hb _ h
      have := disjoint_left.mp ba h
      simp only [mem_union] at hi ⊢; tauto
    rfl
  have ez (E D : Finset (Fin n)) (he : E ⊆ X ∪ Z) (hd : D ⊆ S) :
      marg (event E x M.joint) D z / marg M.joint D z = cond M.joint E D u := by
    have du (i) (hi : i ∈ D) := (us _ (hd hi)).symm
    rw [marg_congr _ _ du, marg_congr M.joint _ du, ev_marg _ _ _ _ _ (fun i hi => eu i (he hi))]
    rfl
  rw [ez _ _ Subset.rfl Subset.rfl,
    ez _ _ subset_union_left (by rw [hS]; exact subset_union_left),
    ez _ _ subset_union_right (by rw [hS]; exact subset_union_right)]
  rw [← markov hG M sx u,← markov hG M sz u,
    show B ∪ Z ∪ A = Z ∪ S by rw [hS]; ext; simp; tauto,
    show A ∪ B = S by rw [hS]]
  simp only [cond,union_assoc]
  rw [div_mul_div_cancel₀ (massPos M _ _)]

-- Since the first side is separated from t given A, the ratio of
-- event mass to marginal mass on this side can use the external t.
private theorem ev_first (hg : Acyclic G) (M : Net G) (x z : State n)
    (ta : t ∉ A) (tx : t ∉ X) (sx : DSep G X {t} A) :
    marg (event X x M.joint) A z / marg M.joint A z =
      wt (event X x M.joint) A t x z / wt M.joint A t x z := by
  let w := Function.update z t (x t)
  have wa (i) (hi : i ∈ A) : w i = z i := Function.update_of_ne (ne_of_mem_of_not_mem hi ta) _ _
  unfold wt
  by_cases h : ∀ i ∈ X, i ∈ A → z i = x i
  case neg =>
    rw [ev_zero _ _ _ h,ev_zero (X := X) (S := insert t A) M.joint x w
      (fun e => h fun i hi ha => (wa _ ha).symm.trans (e _ hi (mem_insert_of_mem ha))),
      zero_div,zero_div]
  let u (i : Fin n) := if i ∈ X then x i else w i
  have ux (i) (hi : i ∈ X) : u i = x i := ite_eq_left hi
  have uw (i) (hi : i ∈ insert t A) : w i = u i := by
    unfold u
    split
    · next e =>
      have ia := (mem_insert.mp hi).resolve_left (ne_of_mem_of_not_mem e tx)
      exact (wa _ ia).trans (h _ e ia)
    rfl
  have zu (i) (hi : i ∈ A) : z i = u i := (wa _ hi).symm.trans (uw _ (mem_insert_of_mem hi))
  rw [marg_congr _ _ zu,marg_congr M.joint _ zu,marg_congr _ _ uw,marg_congr M.joint _ uw,
    ev_marg _ _ _ _ _ ux,ev_marg _ _ _ _ _ ux]
  simpa only [cond,singleton_union] using (markov hg M sx u).symm

private theorem boundary_eq (hg : Acyclic G) (good : Good G t A B U)
    (ta : t ∉ A) (tb : t ∈ B) (ab : Disjoint A B)
    (xs : X ⊆ U) (zs : Z ⊆ U) (zt : t ∉ Z)
    (xb : Disjoint X B) (za : Disjoint Z A)
    (sx : DSep G X (B ∪ Z) A) (sz : DSep G Z A B)
    (M : Net (under G {t})) (x : State n) :
    marg M.joint (X ∪ {t}) x * marg M.joint Z x =
      marg M.joint {t} x * marg M.joint (X ∪ Z) x := by
  let N := M.lift (FD.underSub _ _)
  have tx := disjoint_right.mp xb tb
  have st : DSep G X {t} A := smaller_sep sx Subset.rfl
    (singleton_subset_iff.mpr (mem_union_left _ tb)) (by simp [tx])
  have h := good N x (X ∪ Z) (union_subset xs zs)
  have q : avg N t A B x (event (X ∪ Z) x N.joint) =
      marg N.joint (X ∪ {t}) x * marg N.joint Z x := by
    have prod := sumProd (event X x N.joint) (event Z x N.joint) ta ab x
    rw [ev_marg _ _ _ _ _ (fun _ _ => rfl),ev_marg _ _ _ _ _ (fun _ _ => rfl),union_empty] at prod
    rw [← prod]
    refine sum_congr rfl fun z _ => ?_
    rw [ev_product hg N x z rfl xb za sx sz,ev_first hg N x z ta tx st,mul_mul_mul_comm,
      mul_div_cancel₀ _ (show wt N.joint A t x z ≠ 0 from massPos N _ _),
      mul_div_cancel₀ _ (massPos N _ _)]
  rw [q] at h
  exact h.trans (congrArg (marg M.joint {t} x * ·)
    (action_sink M (by simp [under]) (by simp [tx,zt]) x))

-- Taking Z empty in boundary_eq first gives independence from t.
-- Keeping one variable on each side then gives the remaining pairs.
private theorem independent (hg : Acyclic G) (good : Good G t A B U)
    (ta : t ∉ A) (tb : t ∈ B) (ab : Disjoint A B)
    (xs : X ⊆ U) (zs : Z ⊆ U) (zt : t ∉ Z)
    (xb : Disjoint X B) (za : Disjoint Z A) (xz : Disjoint X Z)
    (sx : DSep G X (B ∪ Z) A) (sz : DSep G Z A B) :
    DSep (under G {t}) X (insert t Z) ∅ := by
  have ac := acyclic_subgraph hg (FD.underSub G {t})
  apply complete ac
  intro i hi j hj M
  let x := nil (Fin n)
  have iu := singleton_subset_iff.mpr hi
  have iz := xb.mono_left iu
  have q (W : Finset (Fin n)) (hw : W ⊆ Z) :
      marg M.joint ({i} ∪ {t}) x * marg M.joint W x =
        marg M.joint {t} x * marg M.joint ({i} ∪ W) x :=
    boundary_eq hg good ta tb ab (iu.trans xs) (hw.trans zs) (fun h => zt (hw h)) iz
      (za.mono_left hw)
      (smaller_sep sx iu (union_subset_union Subset.rfl hw)
        (disjoint_union_right.mpr ⟨iz,xz.mono iu hw⟩))
      (smaller_sep sz hw Subset.rfl (za.mono_left hw)) M x
  have it := q ∅ (empty_subset _)
  rw [FD.total ac,mul_one,union_empty] at it
  rw [cross,insert_empty_eq,insert_empty_eq,sub_eq_zero]
  change marg M.joint (insert i {j}) x * marg M.joint ∅ x =
    marg M.joint {i} x * marg M.joint {j} x
  rw [FD.total ac,mul_one,← singleton_union]
  rcases mem_insert.mp hj with rfl|hj
  · rw [it,mul_comm]
  have p := q {j} (singleton_subset_iff.mpr hj)
  rw [it,mul_assoc] at p
  exact (mul_left_cancel₀ (massPos M _ _) p).symm

-- Here B again denotes just the original role. Each remaining variable
-- fails both tests used in the removal induction.
def Reduced (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  (∀ a ∈ A, ¬ DSep G (insert t B) {a} (A \ {a}) ∧
    ¬ DSep G {y} {a} (insert t ((A \ {a}) ∪ B))) ∧
  (∀ b ∈ B, ¬ DSep G A {b} (insert t (B \ {b})) ∧
    ¬ DSep G {y} {b} (insert t (A ∪ (B \ {b}))))

/-- Color the boundary according to which summed set is touched.
Every ancestral sink other than t must be on its own side of the
boundary, since otherwise its separation from the other side would
permit removal. This lets the boundary separation color all families. -/
private theorem reduced_sep (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hs : S = insert t (A ∪ B)) (hu : U = ancestors G S) (ys : y ∉ S)
    (good : Good G t A (insert t B) {y}) (red : Reduced G t y A B) :
    DSep (under G {t}) A (insert t B) ∅ := by
  classical
  have su : S ⊆ U := by rw [hu]; exact ancSelf _ _
  have cl : ∀ i ∈ U, G i ⊆ U := by
    rw [hu]; exact fun _ hi _ hj => paClosed _ _ hi hj
  have ts : t ∈ S := by simp [hs]
  have sa : A ⊆ S := by rw [hs]; exact subset_union_left.trans (subset_insert _ _)
  have sb : B ⊆ S := by rw [hs]; exact subset_union_right.trans (subset_insert _ _)
  have hs' : S = insert t (B ∪ A) := by rw [hs,union_comm]
  let T := Front G U y
  let X := Side G S U T A
  let Z := Side G S U T B
  have tu : T ⊆ U := inter_subset_left
  have xu : X ⊆ U := fun _ h => tu (side_mem.mp h).1
  have zu : Z ⊆ U := fun _ h => tu (side_mem.mp h).1

  have hs0 : S = A ∪ insert t B := by rw [hs,union_insert]
  have ab0 : Disjoint A (insert t B) := disjoint_insert_right.mpr ⟨ta,ab⟩
  obtain ⟨H,hgood,sub,eh⟩ := good_front hG good (by rw [← hs0,insert_eq_of_mem ts]; exact su) cl
  have mono (x) (hx : x ∈ T) (nx : x ∉ S) :=
    mono_block hG ta (mem_insert_self t B) ab0 hs0 hu hgood eh hx (tu hx) nx
  have mx (x) (hx : x ∈ X) (nx : x ∉ S) (b) (hb : b ∈ insert t B) (h : Touch G S U x b) : False :=
    mono x (side_mem.mp hx).1 nx (((side_mem.mp hx).2.resolve_left fun e => nx (sa e)).2) ⟨b,hb,h⟩
  have mono' (x) (hx : x ∈ T) (nx : x ∉ S)
      (hb : ∃ b ∈ B, Touch G S U x b) (ha : ∃ a ∈ A, Touch G S U x a) : False := by
    obtain ⟨b,h,e⟩ := hb
    exact mono x hx nx ha ⟨b,mem_insert_of_mem h,e⟩
  have mz (x) (hx : x ∈ Z) (nx : x ∉ S) (a) (ha : a ∈ A) (h : Touch G S U x a) : False :=
    mono' x (side_mem.mp hx).1 nx (((side_mem.mp hx).2.resolve_left fun e => nx (sb e)).2) ⟨a,ha,h⟩
  obtain ⟨xt,xb⟩ := side_not (G := G) (U := U) (T := T) hs ta ab
  obtain ⟨zt,za⟩ := side_not (G := G) (U := U) (T := T) hs' tb ab.symm
  have xz : Disjoint X Z := by
    refine disjoint_left.mpr fun i hi hz => ?_
    rcases (side_mem.mp hz).2 with h|⟨ns,b,hb,e⟩
    · exact disjoint_left.mp xb hi h
    exact mx i hi ns b (mem_insert_of_mem hb) e

  have sz0 : Z ⊆ Side G S U T (insert t B) := by
    intro i hi
    obtain ⟨it,h|⟨ns,b,hb,e⟩⟩ := side_mem.mp hi
    · exact side_mem.mpr ⟨it,.inl (mem_insert_of_mem h)⟩
    exact side_mem.mpr ⟨it,.inr ⟨ns,b,mem_insert_of_mem hb,e⟩⟩
  have sx := separates_full hs0 su cl eh ab0 tu mono sz0
  have sz : DSep H Z A (insert t B) := by
    have e := separates_full (by rw [hs0,union_comm] : S = insert t B ∪ A)
      su cl eh ab0.symm tu (fun x h n b a => mono x h n a b) (empty_subset _)
    rw [union_empty] at e
    exact smaller_sep e sz0 Subset.rfl za
  obtain ⟨r,hr⟩ := hG
  let K := under H {t}
  have indep : DSep K X (insert t Z) ∅ := independent
    ⟨r,fun i j h => hr i j (sub _ h)⟩ hgood ta (mem_insert_self _ _) ab0
      (fun _ h => (side_mem.mp h).1) (fun _ h => (side_mem.mp h).1) zt
        (disjoint_insert_right.mpr ⟨xt,xb⟩) za xz sx sz
  have ca : Covers G S U X A := by
    apply cover_side su cl ys sa
    intro a ha
    have e : S.erase a = insert t ((A \ {a}) ∪ B) := by
      rw [hs]
      have at' := ne_of_mem_of_not_mem ha ta
      have nb := disjoint_left.mp ab ha
      ext i
      by_cases h : i = a <;> simp [h,at',nb]
    rw [e]; exact (red.1 _ ha).2
  have cb : Covers G S U Z B := by
    apply cover_side su cl ys sb
    intro b hb
    have e : S.erase b = insert t (A ∪ (B \ {b})) := by
      rw [hs]
      have bt := ne_of_mem_of_not_mem hb tb
      have na := disjoint_right.mp ab hb
      ext i
      by_cases h : i = b <;> simp [h,bt,na]
    rw [e]; exact (red.2 _ hb).2

  have cb0 : Covers G S U (insert t Z) (insert t B) := by
    intro b hb
    rcases mem_insert.mp hb with rfl|h
    · exact .inl (mem_insert_self _ _)
    rcases cb _ h with h|⟨i,hi,ni,e⟩
    · exact .inl (mem_insert_of_mem h)
    exact .inr ⟨i,mem_insert_of_mem hi,ni,e⟩
  let V := ancestors K (X ∪ insert t Z ∪ ∅)
  have tv : t ∈ V := ancSelf _ _ (by simp)
  have uv : U ⊆ V := by
    by_contra no
    obtain ⟨i,hi,ni⟩ := not_subset.mp no
    obtain ⟨a,ha,m⟩ := (U \ V).exists_max_image r ⟨i,mem_sdiff.mpr ⟨hi,ni⟩⟩
    obtain ⟨au,na⟩ := mem_sdiff.mp ha

    have at' : a ≠ t := ne_of_mem_of_not_mem tv na |>.symm
    have sink (c) (cu : c ∈ U) (e : a ∈ G c) : False := by
      have nv : c ∉ V := fun h => na (paClosed K _ h
        (mem_sdiff.mpr ⟨by rw [eh c cu];exact e,by simp [at']⟩))
      exact (not_lt_of_ge (m c (mem_sdiff.mpr ⟨cu,nv⟩))) (hr _ _ e)
    have as : a ∈ S := by
      rw [hu] at au
      obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp au
      rcases p.cases_head with rfl | ⟨k,e,q⟩
      · exact hj
      exact (sink k (by rw [hu]; exact anc_iff_reaches.mpr ⟨j,hj,q⟩) e).elim
    apply na
    apply ancSelf
    rw [hs] at as
    rcases mem_insert.mp as with h|h
    · simp [h]
    apply mem_union_left
    rcases mem_union.mp h with h|h

    · exact mem_union_left _ (sink_side hs0 su cl ab0 ca xu mx h sink (red.1 _ h).1)
    apply mem_union_right
    apply sink_side (by rw [hs0,union_comm] : S = insert t B ∪ A) su cl ab0.symm cb0
      (insert_subset (su ts) zu) _ (mem_insert_of_mem h) sink
    · rw [← erase_eq,erase_insert_of_ne at'.symm,erase_eq]
      exact (red.2 _ h).1
    intro x hx nx
    exact mz x ((mem_insert.mp hx).resolve_left (fun e => nx (e.symm ▸ ts))) nx
  obtain ⟨P,px,pz,step⟩ := moral_region K indep
  have color0 (c) (hc : c ∈ U) (i) (hi : i ∈ insert c (under G {t} c))
      (j) (hj : j ∈ insert c (under G {t} c)) : P i ↔ P j := by
    have e : under G {t} c = K c := by simp only [K,under,eh _ hc]
    rw [e] at hi hj
    exact ⟨step _ (uv hc) _ hi (notMem_empty _) _ hj (notMem_empty _),
      step _ (uv hc) _ hj (notMem_empty _) _ hi (notMem_empty _)⟩
  have color (c) (hc : c ∈ U) (i) (hi : i ∈ insert c (G c)) (it : i ≠ t)
      (j) (hj : j ∈ insert c (G c)) (jt : j ≠ t) : P i ↔ P j :=
    color0 c hc i (by simpa [under,it] using hi) j (by simpa [under,jt] using hj)
  apply sep_coloring P
  · exact transport_color ta xu cl ca ts color (fun i h => px i h (notMem_empty _))
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact pz _ (mem_insert_self _ _) (notMem_empty _)
    exact transport_color tb zu cl cb ts (fun c h i hi ni j hj nj =>
      not_congr (color c h i hi ni j hj nj)) (fun i h => pz i (mem_insert_of_mem h)
      (notMem_empty _)) i hi
  rw [union_empty,← hs0]
  have ss : ancestors (under G {t}) S ⊆ U :=
    anc_subset (fun i hi => (FD.underSub G {t} i).trans (cl _ hi)) su
  exact fun c h i hi _ j hj _ => color0 c (ss h) i hi j hj

-- Single-coordinate elimination under the two removal tests needed here.
theorem eliminate (hg : Acyclic G) (M : Net G) (vs : v ∉ S) (vy : v ≠ y)
    (z w : State n) (U : Finset (Fin n)) (vu : v ∉ U)
    (h : (∀ b : Fin 2, cond M.joint {v} U (Function.update w v b) =
          cond M.joint {v} S (Function.update z v b)) ∨ DSep G {y} {v} S) :
    (∑ b : Fin 2, cond M.joint {v} U (Function.update w v b) *
      cond M.joint {y} (insert v S) (Function.update z v b)) =
      cond M.joint {y} S z := by
  rcases h with h|h
  · simp only [h]
    exact (cond_total M.joint vs vy.symm z (fun _ => FD.pos M _ _)).symm
  have e (a) : cond M.joint {y} (insert v S) a = cond M.joint {y} S a := by
    simpa only [singleton_union] using markov hg M h a
  simp only [e,condEq _ (show v ∉ ({y} : Finset _) ∪ S by simp [vy,vs]),← sum_mul,
    sum_cond_one M.joint vu w (FD.pos M _ _),one_mul]

theorem jointAdd (M : Net G) (vs : v ∉ S) (z : State n) (b : Fin 2) :
    marg M.joint (insert v S) (Function.update z v b) =
      marg M.joint S z * cond M.joint {v} S (Function.update z v b) := by
  have e : marg M.joint S (Function.update z v b) = marg M.joint S z :=
    marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi vs) _ _
  rw [cond,singleton_union,e,mul_div_cancel₀ _ (massPos M _ _)]

theorem delA (hg : Acyclic G) (va : v ∉ A) (vb : v ∉ B) (vt : v ≠ t) (vy : v ≠ y)
    (ta : t ∉ A) (tb : t ∈ B)
    (h : DSep G B {v} A ∨ DSep G {y} {v} (A ∪ B))
    (hv : ValidB G t y (insert v A) B) : ValidB G t y A B := by
  intro M x
  have vs : v ∉ A ∪ B := by simp [va,vb]
  have vu : v ∉ insert t A := by simp [vt,va]
  rw [← hv M x,score,score,insert_union,sum_off_insert vs]
  refine sum_congr rfl fun z _ => ?_
  let w := Function.update z t (x t)
  have e (b : Fin 2) : wt M.joint (insert v A) t x (Function.update z v b) =
      wt M.joint A t x z * cond M.joint {v} (insert t A) (Function.update w v b) := by
    rw [wt,insert_comm t v,Function.update_comm vt,jointAdd M vu]; rfl
  have q (b : Fin 2) : marg M.joint B (Function.update z v b) = marg M.joint B z :=
    marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi vb) _ _
  have d := eliminate hg M vs vy z w _ vu
  have p : (∀ b : Fin 2, cond M.joint {v} (insert t A) (Function.update w v b) =
          cond M.joint {v} (A ∪ B) (Function.update z v b)) ∨ DSep G {y} {v} (A ∪ B) := by
    refine h.imp_left fun s b => ?_
    have st := smaller_sep s.symm Subset.rfl (singleton_subset_iff.mpr tb)
      (show Disjoint {v} {t} by simp [vt])
    rw [← singleton_union,markov hg M st,union_comm A,markov hg M s.symm]
    unfold w
    rw [Function.update_comm vt.symm,condEq _ (by simp [ta,vt.symm])]
  have f (a b c d : ℝ) : a*b*c*d = a*c*(b*d) := by ring
  simp only [e,q,f (wt M.joint A t x z) _ (marg M.joint B z),← mul_sum,d p]

theorem delB (hg : Acyclic G) (va : v ∉ A) (vb : v ∉ B) (vy : v ≠ y)
    (h : DSep G A {v} B ∨ DSep G {y} {v} (A ∪ B))
    (hv : ValidB G t y A (insert v B)) : ValidB G t y A B := by
  intro M x
  have vs : v ∉ A ∪ B := by simp [va,vb]
  rw [← hv M x,score,score,union_insert,sum_off_insert vs]
  refine sum_congr rfl fun z _ => ?_
  have d := eliminate hg M vs vy z z _ vb
    (h.imp_left fun s b => (markov hg M s.symm _).symm)
  simp only [wt_const _ _ _ _ va,jointAdd M vb,← mul_assoc (wt M.joint A t x z)
    (marg M.joint B z),mul_assoc (wt M.joint A t x z * marg M.joint B z),← mul_sum,d]

private theorem regroup_id (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  have hs : ∀ i : Fin 4, (![[0], [1], [2], [3]] : Fin 4 → List (Fin 4)) i = [i] :=
    by decide
  funext i
  simp only [regroup, hs, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty]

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

private theorem dropA_rule (hr : Binding R t y) (v : Fin n) (hv : v ∈ R 2)
    (hd : DSep G (insert t (R 3)) {v} (R 2 \ {v}) ∨ DSep G {y} {v} (insert t ((R 2 \ {v}) ∪ R 3))) :
    (D 0).HoldsSets G (isolateRole R 0 v) := by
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

  simp only [D, Matrix.cons_val_zero, Crit.HoldsSets]
  simp [Mut.graphSets,roleUnion,h0,h1,h2,h3,h4]
  rcases hd with h|h
  · right
    exact ⟨smaller_sep h (singleton_subset_iff.mpr (mem_insert_self t _)) Subset.rfl
      (by simp [(ne_of_mem_of_not_mem hv (apart hr).2.1).symm]),h⟩
  exact .inl h

private theorem dropB_rule (hr : Binding R t y) (v : Fin n)
    (hd : DSep G (R 2) {v} (insert t (R 3 \ {v})) ∨ DSep G {y} {v} (insert t (R 2 ∪ (R 3 \ {v})))) :
    (D 1).HoldsSets G (isolateRole R 1 v) := by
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

  simp [D,Crit.HoldsSets,Mut.graphSets,roleUnion,h0,h1,h2,h3,h4]
  exact hd.imp_right Or.inl

-- With no remaining B variables this is the usual front-door functional.
private theorem toFD (hg : Acyclic G) (ta : t ∉ A) (hv : ValidB G t y A {t}) :
    FD.Good G t y A := by
  intro M x
  apply mul_left_cancel₀ (massPos M {t} x)
  rw [← hv M x,score,union_comm A,singleton_union,sum_off_insert ta,FD.score,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have h : z t = x t := FD.memOff.mp hz t ta
  have mt : marg M.joint {t} x = marg M.joint {t} z := marg_congr _ _ (by simp [h])
  rw [mt,← mul_assoc,cond,union_comm A,singleton_union,
    mul_div_cancel₀ _ (massPos M _ _),mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [FD.margT hg,wt,Function.update_idem,← h,Function.update_eq_self,mul_assoc]

private theorem reduced_case (hg : Acyclic G) (hr : Binding R t y)
    (hv : ValidB G t y (R 2) (insert t (R 3))) (red : Reduced G t y (R 2) (R 3)) :
    H n G R := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ys : y ∉ insert t (R 2 ∪ R 3) := by simp [ty.symm,ya,yb]
  have g := good_start hg ta (disjoint_insert_right.mpr ⟨ta,ab⟩)
    (by rw [union_insert]; exact ys) hv
  have sep := reduced_sep hg ta tb ab rfl rfl ys g red
  have empty : R 3 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro b hb
    apply (red.2 _ hb).1
    apply uncutCond (mem_insert_self t _)
    have p := sepMove sep (mem_insert_of_mem hb)
    rw [union_empty,erase_insert_of_ne (ne_of_mem_of_not_mem hb tb).symm,erase_eq] at p
    exact p
  rw [empty,insert_empty_eq] at sep hv
  have hfd := toFD hg ta hv
  have barsep : DSep (bar G {t}) {t} {y} (R 2) := by
    let J := under (bar G {t}) (R 2)
    have hs : J.Sub G := fun i => (FD.underSub _ _ i).trans (FD.barSub _ _ i)
    have sink : FD.Sinks J (R 2) := fun _ hi _ e => (mem_sdiff.mp e).2 hi
    exact FD.restore (R 2) Subset.rfl (FD.rootSep (acyclic_subgraph hg hs) (by simp [under,bar])
      ty ta ya sink (FD.subGood hs hfd))
  have w : W_1.HoldsSets G R := by
    simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,empty] using
      sepEmpty G (R 2) {t}
  have c : C_1.HoldsSets G R := by
    simp only [C_1,Crit.HoldsSets]
    right; right; right; left
    simpa [Mut.graphSets,roleUnion,hr.treatment,hr.outcome,empty] using
      And.intro sep.symm (And.intro (sepEmpty G (R 2) {t}) barsep)
  apply GraphCond.Pruned.base
  right
  refine ⟨w,?_⟩
  rw [regroup_id]
  apply GraphCond.Pruned.base
  exact .inl c

theorem reduce_necessary (hg : Acyclic G) (hr : Binding R t y)
    (hv : ValidB G t y (R 2) (insert t (R 3))) : H n G R := by
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
    by_cases ha : ∃ v ∈ R 2, DSep G (insert t (R 3)) {v} (R 2 \ {v}) ∨
        DSep G {y} {v} (insert t ((R 2 \ {v}) ∪ R 3))
    · obtain ⟨v,hin,hd⟩ := ha
      apply GraphCond.Pruned.step R 0 v hin (dropA_rule hr v hin hd)
      refine ih _ ((size_remove 0 v hin).trans_eq hm) (removed hr 0 v) ?_ rfl
      change ValidB G t y (Function.update R 2 (R 2 \ {v}) 2)
        (insert t (Function.update R 2 (R 2 \ {v}) 3))
      rw [Function.update_self,Function.update_of_ne (by decide)]
      have vt := ne_of_mem_of_not_mem hin ta
      apply delA hg (by simp : v ∉ R 2 \ {v}) (by simp [vt,disjoint_left.mp ab hin])
        vt (ne_of_mem_of_not_mem hin ya) (by simp [ta]) (mem_insert_self _ _)
      · rwa [union_insert]
      rwa [← erase_eq,insert_erase hin]
    by_cases hb : ∃ v ∈ R 3, DSep G (R 2) {v} (insert t (R 3 \ {v})) ∨
        DSep G {y} {v} (insert t (R 2 ∪ (R 3 \ {v})))
    · obtain ⟨v,hin,hd⟩ := hb
      apply GraphCond.Pruned.step R 1 v hin (dropB_rule hr v hd)
      refine ih _ ((size_remove 1 v hin).trans_eq hm) (removed hr 1 v) ?_ rfl
      change ValidB G t y (Function.update R 3 (R 3 \ {v}) 2)
        (insert t (Function.update R 3 (R 3 \ {v}) 3))
      rw [Function.update_self,Function.update_of_ne (by decide)]
      have vt := ne_of_mem_of_not_mem hin tb
      apply delB hg (disjoint_right.mp ab hin) (by simp [vt] : v ∉ insert t (R 3 \ {v}))
        (ne_of_mem_of_not_mem hin yb)
      · rwa [union_insert]
      rwa [insert_comm,← erase_eq,insert_erase hin]
    exact reduced_case hg hr hv ⟨fun v h => not_or.mp (fun d => ha ⟨v,h,d⟩),
      fun v h => not_or.mp (fun d => hb ⟨v,h,d⟩)⟩

theorem necessary : Formula.SetNecessary F H := by
  intro n G hg R t y hr hv
  exact reduce_necessary hg hr (start hg hr hv)

end


end Forty



noncomputable section
section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
  {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- The second step uses exactly the CI in W_2. -/
theorem eval_step2 (hg : Acyclic G) (hW : W_2.HoldsSets G R)
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = (Forty.F.bindSets R).eval M.joint x := by
  have ds : DSep G (R 0) (R 3) ∅ := by
    simpa [W_2,Crit.HoldsSets,Mut.graphSets,roleUnion] using hW
  have eq (z : ∀ i, Fin (card i)) : cond M.joint (R 0) (R 3) z =
      cond M.joint (R 0) ∅ z := by
    simpa only [union_empty] using markov hg M ds z
  simp only [F,Forty.F,Formula.bindSets,SetFormula.eval_sum,
    SetFormula.eval_mul,SetFormula.eval_prob,biUnion_insert,
    singleton_biUnion,biUnion_empty,union_empty,eq]

 theorem regroup_identity (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  have hs : ∀ i : Fin 4, (![[0], [1], [2], [3]] : Fin 4 → List (Fin 4)) i = [i] :=
    by decide
  funext i
  simp only [regroup, hs, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty]

/-- Under W_2, the accepted SetShape40 proof supplies the exact second
branch of the present condition. -/
theorem necessary_step2 (hg : Acyclic G) (hr : Binding R t y)
    (valid : SetFormula.ValidAll G (F.bindSets R) t y)
    (hW : W_2.HoldsSets G R) : H n G R := by
  apply GraphCond.Pruned.base
  right; right; left
  refine ⟨hW,?_⟩
  rw [regroup_identity]
  have h : SetFormula.ValidAll G (Forty.F.bindSets R) t y := by
    intro card M x
    rw [← eval_step2 hg hW,valid card M x]
  exact Forty.necessary n G hg R t y hr h

/-- Treatment leaves the outcome factor under W_1. -/
def F_step1 : Formula (Fin 4) :=
  .sum {2,3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.prob 1 {2,3})))

theorem eval_step1 (hg : Acyclic G) (hr : Binding R t y)
    (hW : W_1.HoldsSets G R)
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = (F_step1.bindSets R).eval M.joint x := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := binding_apart hr
  have ds : DSep G {y} {t} (R 2 ∪ R 3) := by
    simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using hW
  have eq (w : ∀ i, Fin (card i)) :
      cond M.joint {y} (insert t (R 2 ∪ R 3)) w =
      cond M.joint {y} (R 2 ∪ R 3) w := by
    simpa only [singleton_union] using markov hg M ds w
  rw [eval_value hr]
  simp only [value,F_step1,Formula.bindSets,SetFormula.eval_sum,
    SetFormula.eval_mul,SetFormula.eval_prob,biUnion_insert,singleton_biUnion,
    biUnion_empty,union_empty,hr.treatment,hr.outcome]
  change (∑ z ∈ off (R 2 ∪ R 3) x, _) = ∑ z ∈ off (R 2 ∪ R 3) x, _
  refine sum_congr rfl fun z _ => ?_
  rw [sum_off_one]
  simp only [eq,condEq M.joint (by simp [ty,ta,tb] : t ∉ ({y} : Finset _) ∪ (R 2 ∪ R 3)),
    ← sum_mul,sum_cond_one M.joint (notMem_empty t) z (marg_pos
      (fun w => (prod_pos (fun i _ => M.pos i w (w i))).le) ∅
      (prod_pos (fun i _ => M.pos i z (z i)))),one_mul]

/-- Only this structural implication remains to complete necessity. -/
def ReducedConclusion : Prop :=
  ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
    ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Reduced G R → H n G R

theorem necessary_of_reduced (h : ReducedConclusion) : Formula.SetNecessary F H := by
  intro n G hg R t y hr hv
  apply reduce_valid hg (H n G) (fun Q hq valid red => h n G hg Q t y hq valid red)
    (fun Q _ i v hin hd ih => GraphCond.Pruned.step Q i v hin hd ih) hr hv

end
end

noncomputable section
section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
  {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- W_3 allows every variable of B to be removed by the original D. -/
theorem necessary_step3 (hg : Acyclic G) (hr : Binding R t y)
    (valid : SetFormula.ValidAll G (F.bindSets R) t y)
    (hW : W_3.HoldsSets G R) : H n G R := by
  classical
  induction hm : (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    have ds : DSep G {y} (R 3) (insert t (R 2)) := by
      simpa [W_3,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using hW
    rcases (R 3).eq_empty_or_nonempty with he | hn
    · apply necessary_step2 hg hr valid
      simpa [W_2,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,he] using
        sepEmpty G ({t} : Finset _) ∅
    · obtain ⟨v,hv⟩ := hn
      have drop : (D 1).HoldsSets G (isolateRole R 1 v) := by
        apply (dropB_iff G hr v).mpr
        right
        simpa [erase_eq,union_comm,union_left_comm,union_assoc] using sepMove ds hv
      apply GraphCond.Pruned.step R 1 v hv drop
      have lt : (remove R 1 v 3).card < m := by
        change (Function.update R 3 (R 3 \ {v}) 3).card < m
        rw [Function.update_self,← erase_eq]
        exact (card_erase_lt_of_mem hv).trans_eq hm
      refine ih _ lt (binding_remove hr 1 v) ((removal_valid hg hr 1 v hv drop).mp valid) ?_ rfl
      have apart := binding_apart hr
      have small : DSep G {y} (R 3 \ {v}) (insert t (R 2)) :=
        Forty.smaller_sep ds Subset.rfl sdiff_subset (by simp [apart.2.2.2.2.1])
      have r0 : remove R 1 v 0 = {t} := (binding_remove hr 1 v).treatment
      have r1 : remove R 1 v 1 = {y} := (binding_remove hr 1 v).outcome
      have r2 : remove R 1 v 2 = R 2 := by simp [remove]
      have r3 : remove R 1 v 3 = R 3 \ {v} := by simp [remove]
      simpa [W_3,Crit.HoldsSets,Mut.graphSets,roleUnion,r0,r1,r2,r3] using small

/-- Thus reduced bindings cannot satisfy W_3 unless B is already empty. -/
theorem reduced_step3_empty (hr : Binding R t y) (red : Reduced G R)
    (hW : W_3.HoldsSets G R) : R 3 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro v hv
  apply red 1 v hv
  apply (dropB_iff G hr v).mpr
  right
  have ds : DSep G {y} (R 3) (insert t (R 2)) := by
    simpa [W_3,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using hW
  simpa [erase_eq,union_comm,union_left_comm,union_assoc] using sepMove ds hv

end
end

section
variable {n : ℕ} {G : Graph (Fin n)}
  {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem valid_step1 (hg : Acyclic G) (hr : Binding R t y)
    (hW : W_1.HoldsSets G R) :
    SetFormula.ValidAll G (F.bindSets R) t y ↔
      SetFormula.ValidAll G (F_step1.bindSets R) t y := by
  constructor
  · intro hv card M x
    rw [← eval_step1 hg hr hW,hv card M x]
  · intro hv card M x
    rw [eval_step1 hg hr hW,hv card M x]

/-- The outstanding case excludes the two steps already proved above. -/
def ResidualConclusion : Prop :=
  ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
    ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Reduced G R →
        ¬ W_2.HoldsSets G R → ¬ W_3.HoldsSets G R → H n G R

theorem necessary_of_residual (residual : ResidualConclusion) :
    Formula.SetNecessary F H := by
  apply necessary_of_reduced
  intro n G hg R t y hr hv red
  classical
  by_cases w2 : W_2.HoldsSets G R
  · exact necessary_step2 hg hr hv w2
  by_cases w3 : W_3.HoldsSets G R
  · exact necessary_step3 hg hr hv w3
  exact residual n G hg R t y hr hv red w2 w3

end

/-! Necessary polynomial identities for the remaining structural case.
The three independently weighted blocks are A, B, and the copied treatment.
The polynomial lemmas and sink-table perturbation are reused from Forty. -/
namespace ThreeBlock

open IdTheory.SetTools.Binary IdTheory.SetTools.Lines

noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y v : Fin n}
  {A B S : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

abbrev State (n : ℕ) := Fin n → Fin 2

def score (P : Law (Fin n)) (t y : Fin n) (A B : Finset (Fin n))
    (x : State n) : ℝ :=
  ∑ z ∈ off (insert t (A ∪ B)) x,
    Forty.wt P A t x z * marg P B z * marg P {t} z *
      cond P {y} (insert t (A ∪ B)) z

def ValidB (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  ∀ (M : Net G) x, score M.joint t y A B x = marg M.joint {t} x * M.effect t y x

/-- Multiply validity by the marginal of the external treatment. -/
theorem start (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    ValidB G t y (R 2) (R 3) := by
  intro M x
  obtain ⟨_,ta,tb,_⟩ := binding_apart hr
  rw [← hv (fun _ => 2) M x,eval_value hr]
  unfold score value
  rw [sum_off_insert (by simp [ta,tb]),mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have h : z t = x t := Forty.FD.memOff.mp hz t (by simp [ta,tb])
  rw [sum_off_one,mul_sum]
  simp only [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have b : marg M.joint (R 3) (Function.update z t u) = marg M.joint (R 3) z :=
    marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi tb) _ _
  have mt : marg M.joint {t} x = marg M.joint {t} z :=
    marg_congr _ _ (by simp [h])
  rw [Forty.wt,Function.update_idem,← h,Function.update_eq_self,mt]
  simp only [cond,union_comm (R 2) {t},singleton_union,union_empty,Forty.FD.total hg,div_one,b]
  rw [← mul_assoc (marg M.joint {t} z),mul_div_cancel₀ _ (massPos M _ _)]
  ring

/-- The treatment average removes the remaining conditional weight. -/
def productScore (P : Law (Fin n)) (t y : Fin n) (A B : Finset (Fin n))
    (x : State n) : ℝ :=
  ∑ z ∈ off (insert t (A ∪ B)) x,
    marg P A z * marg P B z * marg P {t} z *
      cond P {y} (insert t (A ∪ B)) z

theorem average (ta : t ∉ A) (hv : ValidB G t y A B)
    (M : Net G) (x : State n) :
    productScore M.joint t y A B x = Forty.target M t y x := by
  have e (u : Fin 2) : off (insert t (A ∪ B)) (Function.update x t u) =
      off (insert t (A ∪ B)) x := by
    ext z
    simp only [Forty.FD.memOff]
    exact forall₂_congr fun i hi => by
      rw [Function.update_of_ne (show i ≠ t by rintro rfl; exact hi (mem_insert_self _ _))]
  simp only [Forty.target,← hv M,score,e,Forty.wt,Function.update_self]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_mul,← sum_mul,← sum_mul,sum_marg_insert M.joint ta]

/-- At an isolated zero of the full conditioning marginal, validity
forces one of the three block marginals or the outcome numerator to vanish. -/
theorem productPole
    (hv : ∀ (M : Net G) x, productScore M.joint t y A B x = Forty.target M t y x)
    (M N : Net G) (u : ℝ)
    (hu : mass (line M N u) (insert t (A ∪ B)) = 0)
    (hn : ∀ z ∈ (off (insert t (A ∪ B)) (nil (Fin n))).erase (nil _),
      marg (line M N u) (insert t (A ∪ B)) z ≠ 0) :
    mass (line M N u) A * mass (line M N u) B * mass (line M N u) {t} *
      mass (line M N u) (insert y (insert t (A ∪ B))) = 0 := by
  let x := nil (Fin n)
  obtain ⟨c,cp,he⟩ := Forty.targetPoly M N t y x
  refine isolateRatio (show x ∈ off (insert t (A ∪ B)) x by simp [off])
    (fun z s => marg (line M N s) (insert t (A ∪ B)) z)
    (fun z s => marg (line M N s) A z * marg (line M N s) B z *
      marg (line M N s) {t} z * marg (line M N s) (insert y (insert t (A ∪ B))) z)
    c u cp (fun _ => margPoly M N _ _)
    (fun _ => (((margPoly M N _ _).mul (margPoly M N _ _)).mul
      (margPoly M N _ _)).mul (margPoly M N _ _))
    ?_ (fun s hs he' i _ => massPos (along M N s hs he') _ i) hu hn
  intro s hs he'
  rw [he s hs he',← hv]
  refine sum_congr rfl fun z _ => ?_
  rw [cond,singleton_union,← mul_div_assoc]
  rfl

/-- A sink cannot be connected to every other conditioned variable
and to the outcome, if its own marginal block is a proper part of S. -/
theorem sink_obstruction (hg : Acyclic G)
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hS : S = insert t (A ∪ B)) (ys : y ∉ S)
    (hv : v ∈ S) (ho : ∀ i, v ∉ G i)
    (other : ∃ i ∈ S, i ∉ (if v ∈ A then A else if v ∈ B then B else {t}))
    (conn : ∀ i ∈ S, i ≠ v → ¬ DSep G {v} {i} ((S.erase v).erase i))
    (cy : ¬ DSep G {v} {y} (S.erase v))
    (obs : ∀ (M : Net G) x, productScore M.joint t y A B x = Forty.target M t y x) :
    False := by
  let D := S.erase v
  let W := if v ∈ A then A else if v ∈ B then B else {t}
  have ky := ne_of_mem_of_not_mem hv ys
  have hb : v ∉ D := notMem_erase _ _
  have he : S = insert v D := (insert_erase hv).symm
  have full (i) (hi : i ∈ D) := conn _ (mem_of_mem_erase hi) (ne_of_mem_erase hi)
  have gap : ∃ M : Net G, cond M.joint {v} D (nil _) ≠
      cond M.joint {v} (W.erase v) (nil _) := by
    obtain ⟨i,hi,ni⟩ := other
    have vw : v ∈ W := by
      unfold W
      split
      · assumption
      · next na =>
        split
        · assumption
        · next nb =>
          have vt : v = t := by
            rw [hS] at hv
            exact (mem_insert.mp hv).resolve_right (by simp [na,nb])
          simp [vt]
    have hi' : i ∈ D := mem_erase.mpr ⟨(ne_of_mem_of_not_mem vw ni).symm,hi⟩
    exact Forty.gapModel hg hb hi' (fun p => ni (mem_of_mem_erase p)) (full i hi')
  obtain ⟨M₀,hc₀,hd₀⟩ := separate hg hb full cy
  have g : Generic G (fun M => cross M.joint D v y ≠ 0) :=
    genLaw _ (fun P => cross P D v y) (fun _ => Iff.rfl) (fun _ _ => crossPoly _ _ _ _ _)
  have e := genMany ((off D (nil (Fin n))).erase (nil _)) (Different (G := G) D v)
    (fun _ _ => genDiff _ _ _ _) (fun i hi => ⟨M₀,hd₀ i hi⟩)
  obtain ⟨M,⟨hc,hd⟩,hm⟩ := meet (genAnd g e.1) (Forty.genGap G v D (W.erase v))
    ⟨M₀,hc₀,hd₀⟩ gap
  let x := nil (Fin n)
  let r := cond M.joint {v} D x
  have er : r = marg M.joint (insert v D) x / marg M.joint D x := by
    simp only [r,cond,singleton_union]
  have hr : 0 < r := er ▸ div_pos (Forty.FD.pos M _ _) (Forty.FD.pos M _ _)
  obtain ⟨N,u,hs,hu⟩ := Forty.FD.shift M ho r
  have zx : x v = 0 := rfl
  have h₀ : mass (line M N u) S = 0 := by
    change marg _ _ x = _
    rw [he,hs _ hb,ite_eq_left zx,er,div_mul_cancel₀ _ (massPos M _ _),sub_self]
  have h₁ (z : State n) (hz : z ∈ off S x) (hn : z ≠ x) :
      marg (line M N u) S z ≠ 0 := by
    rw [he] at hz ⊢
    rw [hs _ hb]
    by_cases e : z v = 0
    · rw [ite_eq_left e]
      have h : z ∈ (off D x).erase x := by
        refine mem_erase.mpr ⟨hn,Forty.FD.memOff.mpr fun i hi => ?_⟩
        by_cases p : i = v
        · subst i; exact e
        · exact Forty.FD.memOff.mp hz _ (by simp [hi,p])
      intro eq
      apply hd _ h
      change r = _
      rw [cond,singleton_union,eq_div_iff (massPos M _ _)]
      exact (sub_eq_zero.mp eq).symm
    · rw [ite_eq_right e,neg_mul,sub_neg_eq_add]
      exact (add_pos (Forty.FD.pos M _ _) (mul_pos hr (Forty.FD.pos M _ _))).ne'
  have nz (L : Finset (Fin n)) (hw : v ∈ L → L = W) : mass (line M N u) L ≠ 0 := by
    change marg _ _ x ≠ _
    by_cases h : v ∈ L
    · have q : marg (line M N u) L x =
          marg M.joint L x - r * marg M.joint (L.erase v) x := by
        simpa only [insert_erase h,ite_eq_left zx] using hs _ (notMem_erase v L) x
      rw [q,ne_eq,sub_eq_zero]
      intro eq
      apply hm
      change r = _
      rw [← hw h,cond,singleton_union,insert_erase h,eq_div_iff (massPos M _ _)]
      exact eq.symm
    rw [hu _ h]
    exact massPos _ _ _
  have h₂ := nz A (fun h => by simp [W,h])
  have h₃ := nz B (fun h => by simp [W,disjoint_right.mp ab h,h])
  have h₄ := nz {t} (fun h => by
    have vt := mem_singleton.mp h
    simp [W,vt,ta,tb])
  have hz := productPole obs M N u (by rw [← hS]; exact h₀) (by
    rw [← hS]
    intro z hz
    exact h₁ z (mem_of_mem_erase hz) (ne_of_mem_erase hz))
  rw [← hS] at hz
  have hy := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero h₂ h₃) h₄)
  change marg _ _ x = 0 at hy
  rw [he,insert_comm y v,hs _ (by simp [ky,hb]),ite_eq_left zx,er,sub_eq_zero,
      div_mul_eq_mul_div,eq_div_iff (massPos M _ _)] at hy
  exact hc (sub_eq_zero.mpr hy)

end
end ThreeBlock


-- Noisy copying witnesses from the accepted SetShape14 proof.
namespace PathWitness
noncomputable section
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
  different : ∀ i ∉ U, Reaches G s i → x 0 i ≠ x 1 i
  rootMass : ∀ b, (15 / 16 : ℝ) < model.doJoint {s} (x b) (x b)
  obsMass : ∀ b, (15 / 32 : ℝ) < model.joint (x b)

theorem copyWitness {n : ℕ} (G : Graph (Fin n)) (s : Fin n)
    (U : Finset (Fin n)) (hs : s ∉ U) (hU : ∀ i j, i ∈ U → i ∉ G j) :
    Nonempty (CopyWitness G s U) := by
  classical
  let R (i : Fin n) : Prop := i ∉ U ∧ Reaches G s i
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


end
end PathWitness

noncomputable section
section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

/-- A role whose variables have one-point spaces has conditional weight one. -/
theorem cond_trivial_A (hA : ∀ i ∈ A, card i = 1)
    (M : Model G (fun i => Fin (card i))) (D : Finset (Fin n))
    (x : ∀ i, Fin (card i)) : cond M.joint A D x = 1 := by
  have same (i : Fin n) (hi : i ∈ A) (u v : Fin (card i)) : u = v :=
    (show Subsingleton (Fin (card i)) by rw [hA i hi]; infer_instance).elim _ _
  have e : marg M.joint (A ∪ D) x = marg M.joint D x := by
    unfold marg
    apply sum_congr _ (fun _ _ => rfl)
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_union,or_imp,forall_and]
    exact and_iff_right fun i hi => same i hi _ _
  rw [cond,e,div_self (massPos M _ _)]

/-- With A trivial, the copied treatment is the only treatment in the formula. -/
theorem value_trivial_A (hA : ∀ i ∈ A, card i = 1) (ta : t ∉ A) (tb : t ∉ B)
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    value M.joint t y A B x =
      ∑ z ∈ off (insert t (A ∪ B)) x,
        cond M.joint B ∅ z * (cond M.joint {t} ∅ z *
          cond M.joint {y} (insert t (A ∪ B)) z) := by
  symm
  rw [sum_off_insert (by simp [ta,tb])]
  unfold value
  refine sum_congr rfl fun z _ => ?_
  rw [sum_off_one,cond_trivial_A hA M,one_mul,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [condEq M.joint (by simp [tb] : t ∉ B ∪ ∅)]

/-- One-point spaces on A make the formula independent of its external t. -/
theorem eval_trivial_A_update (hr : Binding R t y)
    (hA : ∀ i ∈ R 2, card i = 1)
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i))
    (u : Fin (card t)) :
    (F.bindSets R).eval M.joint (Function.update x t u) =
      (F.bindSets R).eval M.joint x := by
  obtain ⟨_,ta,tb,_⟩ := binding_apart hr
  rw [eval_value hr,eval_value hr,value_trivial_A hA ta tb,value_trivial_A hA ta tb]
  apply sum_congr _ (fun _ _ => rfl)
  ext z
  simp only [off,mem_filter,mem_univ,true_and]
  apply forall₂_congr
  intro i hi
  rw [Function.update_of_ne (show i ≠ t by rintro rfl; exact hi (mem_insert_self _ _))]

/-- Every directed treatment-to-outcome path must meet A. This uses
one-point spaces on A, so no do-calculus hypothesis is needed. -/
theorem no_directed_path_avoiding_A (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    t ∉ ancestors (under G (R 2)) {y} := by
  classical
  intro hpath
  obtain ⟨hty,hta,htb,hya,hyb,hab⟩ := binding_apart hr
  let H := under G (R 2)
  have hsub : H.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hH : Acyclic H := acyclic_subgraph hG hsub
  obtain ⟨W⟩ := PathWitness.copyWitness H t (R 2) hta
    (fun i j hi hj => (mem_sdiff.mp hj).2 hi)
  let M := W.model
  let x := W.x
  have hm (b : Fin 2) : (1 / 2 : ℝ) < M.doJoint {t} (x b) (x b) :=
    (by norm_num : (1 / 2 : ℝ) < 15 / 16).trans (W.rootMass b)
  let z := Function.update (x 1) t (x 0 t)
  have hzy : z y = x 1 y := Function.update_of_ne hty.symm _ _
  have hzt : z t = x 0 t := Function.update_self _ _ _
  have hdiff : x 0 y ≠ x 1 y := W.different y hya (by
    obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hpath
    exact mem_singleton.mp hj ▸ p)
  have hleft : (1 / 2 : ℝ) < M.effect t y (x 1) := by
    apply (hm 1).trans_le
    exact Finset.single_le_sum (f := M.doJoint {t} (x 1))
      (fun w _ => M.doJoint_nonneg _ _ w) (by simp)
  have hright : M.effect t y z < (1 / 2 : ℝ) := by
    unfold Model.effect
    rw [M.doJoint_congr {t} (x0' := x 0) (by simpa using hzt)]
    convert PathWitness.marginal_lt_of_outside (M.doJoint {t} (x 0))
      (M.doJoint_nonneg _ _) (M.sum_doJoint hH _ _) {y} z (x 0)
      (by simpa [hzy] using hdiff) (hm 0) using 1
    norm_num
  have hvalid0 := ((hv W.card).anti hsub) M z
  have hvalid1 := ((hv W.card).anti hsub) M (x 1)
  have eq := eval_trivial_A_update hr W.oneCard M (x 1) (x 0 t)
  change (F.bindSets R).eval M.joint z = _ at eq
  rw [hvalid0,hvalid1] at eq
  linarith

/-- A directed path starting outside a barred set also avoids its outgoing edges. -/
theorem reach_bar_to_under (ta : t ∉ A) (p : Reaches (bar G A) t y) :
    Reaches (under G A) t y := by
  have work : ∀ i, Reaches (bar G A) t i → i ∉ A ∧ Reaches (under G A) t i := by
    intro i p
    induction p with
    | refl => exact ⟨ta,.refl⟩
    | @tail i j p he ih =>
      have nj : j ∉ A := by intro hj; simpa [bar,hj] using he
      have eg : i ∈ G j := by simpa [bar,nj] using he
      exact ⟨nj,ih.2.tail (mem_sdiff.mpr ⟨eg,ih.1⟩)⟩
  exact (work y p).2

/-- The first ancestral requirement of the displayed criterion is necessary
on every binding, before any removals. -/
theorem necessary_barA (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    t ∉ ancestors (bar G (R 2)) {y} := by
  intro hp
  obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hp
  have q : Reaches (bar G (R 2)) t y := (mem_singleton.mp hj) ▸ p
  exact no_directed_path_avoiding_A hG hr hv
    (anc_iff_reaches.mpr ⟨y,mem_singleton_self _,
      reach_bar_to_under (binding_apart hr).2.1 q⟩)

/-- When A is empty, validity forces a null causal effect graphically. -/
theorem necessary_empty_A (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (ha : R 2 = ∅) :
    t ∉ ancestors G {y} := by
  simpa [ha] using necessary_barA hG hr hv

end
end

section
variable {n : ℕ} {G : Graph (Fin n)}
    {R : Fin 4 → Finset (Fin n)} {t y v : Fin n}

/-- In a reduced binding every summed variable remains connected to Y
conditional on the other summed variables and treatment. -/
theorem reduced_outcome (hr : Binding R t y) (red : Reduced G R)
    (hv : v ∈ R 2 ∪ R 3) :
    ¬ DSep G {y} {v} ((insert t (R 2 ∪ R 3)).erase v) := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := binding_apart hr
  rcases mem_union.mp hv with ha|hb
  · have vt := ne_of_mem_of_not_mem ha ta
    have vb := disjoint_left.mp ab ha
    have eq : (insert t (R 2 ∪ R 3)).erase v =
        insert t ((R 2 \ {v}) ∪ R 3) := by
      ext i
      by_cases e : i = v <;> simp [e,vt,vb]
    rw [eq]
    intro ds
    exact red 0 v ha ((dropA_iff G hr v).mpr (Or.inl ds))
  · have vt := ne_of_mem_of_not_mem hb tb
    have va := disjoint_right.mp ab hb
    have eq : (insert t (R 2 ∪ R 3)).erase v =
        insert t (R 2 ∪ (R 3 \ {v})) := by
      ext i
      by_cases e : i = v <;> simp [e,vt,va]
    rw [eq]
    intro ds
    exact red 1 v hb ((dropB_iff G hr v).mpr (Or.inr ds))

/-- Each sink in a reduced summed role has a conditional separation
from some other member of the conditioning boundary. -/
theorem reduced_sink_separation (hG : Acyclic G) (hr : Binding R t y)
    (valid : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G R)
    (hv : v ∈ R 2 ∪ R 3) (sink : ∀ i, v ∉ G i) :
    ∃ i ∈ insert t (R 2 ∪ R 3), i ≠ v ∧
      DSep G {v} {i} (((insert t (R 2 ∪ R 3)).erase v).erase i) := by
  classical
  by_contra! no
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := binding_apart hr
  apply ThreeBlock.sink_obstruction (y := y) hG ta tb ab rfl
    (by simp [ty.symm,ya,yb]) (mem_insert_of_mem hv) sink
  · refine ⟨t,mem_insert_self _ _,?_⟩
    rcases mem_union.mp hv with ha|hb
    · simpa only [ite_eq_left ha] using ta
    · simpa only [ite_eq_right (disjoint_right.mp ab hb),ite_eq_left hb] using tb
  · exact no
  · exact fun ds => reduced_outcome hr red hv ds.symm
  · exact ThreeBlock.average ta (ThreeBlock.start hG hr valid)

/-- Without W_2 the B block is nonempty. -/
theorem nonempty_B_of_not_step2 (hr : Binding R t y)
    (nw : ¬ W_2.HoldsSets G R) : (R 3).Nonempty := by
  classical
  by_contra empty
  have he : R 3 = ∅ := not_nonempty_iff_eq_empty.mp empty
  apply nw
  simpa [W_2,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,he] using
    sepEmpty G ({t} : Finset _) ∅

/-- If treatment is itself a sink, the residual case also forces a
conditional separation from another boundary variable. -/
theorem treatment_sink_separation (hG : Acyclic G) (hr : Binding R t y)
    (valid : SetFormula.ValidAll G (F.bindSets R) t y)
    (nw₁ : ¬ W_1.HoldsSets G R) (nw₂ : ¬ W_2.HoldsSets G R)
    (sink : ∀ i, t ∉ G i) :
    ∃ i ∈ R 2 ∪ R 3,
      DSep G {t} {i} ((R 2 ∪ R 3).erase i) := by
  classical
  by_contra! no
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := binding_apart hr
  have te : (insert t (R 2 ∪ R 3)).erase t = R 2 ∪ R 3 := by simp [ta,tb]
  apply ThreeBlock.sink_obstruction (y := y) hG ta tb ab rfl
    (by simp [ty.symm,ya,yb]) (mem_insert_self _ _) sink
  · obtain ⟨b,hb⟩ := nonempty_B_of_not_step2 hr nw₂
    refine ⟨b,mem_insert_of_mem (mem_union_right _ hb),?_⟩
    simpa [ta,tb] using (ne_of_mem_of_not_mem hb tb)
  · intro i hi ni
    rw [te]
    exact no i ((mem_insert.mp hi).resolve_left ni)
  · rw [te]
    intro ds
    apply nw₁
    simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using ds.symm
  · exact ThreeBlock.average ta (ThreeBlock.start hG hr valid)

end

noncomputable section
section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

/-- W_1 also makes the Shape40 formula equal to the same simpler formula. -/
theorem eval_forty_step1 (hg : Acyclic G) (hr : Binding R t y)
    (hW : W_1.HoldsSets G R)
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (Forty.F.bindSets R).eval M.joint x = (F_step1.bindSets R).eval M.joint x := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := binding_apart hr
  have ds : DSep G {y} {t} (R 2 ∪ R 3) := by
    simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using hW
  have eq (w : ∀ i, Fin (card i)) :
      cond M.joint {y} (insert t (R 2 ∪ R 3)) w =
      cond M.joint {y} (R 2 ∪ R 3) w := by
    simpa only [singleton_union] using markov hg M ds w
  simp only [Forty.F,F_step1,Formula.bindSets,SetFormula.eval_sum,
    SetFormula.eval_mul,SetFormula.eval_prob,biUnion_insert,singleton_biUnion,
    biUnion_empty,hr.treatment,hr.outcome,singleton_union]
  change (∑ z ∈ off (R 2 ∪ R 3) x, _) = ∑ z ∈ off (R 2 ∪ R 3) x, _
  refine sum_congr rfl fun z _ => ?_
  change cond M.joint (R 2) {t} z *
    (cond M.joint (R 3) ∅ z * ∑ w ∈ off {t} z,
      cond M.joint {t} (R 3) w * cond M.joint {y} (insert t (R 2 ∪ R 3)) w) = _
  rw [sum_off_one]
  simp only [eq,condEq M.joint (by simp [ty,ta,tb] : t ∉ ({y} : Finset _) ∪ (R 2 ∪ R 3)),
    ← sum_mul,sum_cond_one M.joint tb z (marg_pos
      (fun w => (prod_pos (fun i _ => M.pos i w (w i))).le) (R 3)
      (prod_pos (fun i _ => M.pos i z (z i)))),one_mul]

/-- W_1 transfers validity to Shape40, even when W_2 fails. -/
theorem valid_forty_of_step1 (hg : Acyclic G) (hr : Binding R t y)
    (hW : W_1.HoldsSets G R)
    (valid : SetFormula.ValidAll G (F.bindSets R) t y) :
    SetFormula.ValidAll G (Forty.F.bindSets R) t y := by
  intro card M x
  rw [eval_forty_step1 hg hr hW,← eval_step1 hg hr hW,valid card M x]

/-- In particular, W_1 implies the exact set condition H_2 of Shape40. -/
theorem necessary_H2_of_step1 (hg : Acyclic G) (hr : Binding R t y)
    (valid : SetFormula.ValidAll G (F.bindSets R) t y)
    (hW : W_1.HoldsSets G R) : H_2 n G R := by
  exact Forty.necessary n G hg R t y hr (valid_forty_of_step1 hg hr hW valid)

/-- If t cannot reach A, cutting A's outgoing edges preserves any path from t. -/
theorem reach_under_of_not_ancestor (ht : t ∉ ancestors G A) (p : Reaches G t y) :
    Reaches (under G A) t y := by
  induction p with
  | refl => exact .refl
  | @tail i j p he ih =>
    have ni : i ∉ A := fun hi => ht (anc_iff_reaches.mpr ⟨i,hi,p⟩)
    exact ih.tail (mem_sdiff.mpr ⟨he,ni⟩)

/-- A valid binding with no descendant of treatment in A has no directed effect. -/
theorem necessary_no_effect_of_upstream_A (hg : Acyclic G) (hr : Binding R t y)
    (valid : SetFormula.ValidAll G (F.bindSets R) t y)
    (ht : t ∉ ancestors G (R 2)) : t ∉ ancestors G {y} := by
  intro hy
  obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hy
  have q : Reaches G t y := (mem_singleton.mp hj) ▸ p
  exact no_directed_path_avoiding_A hg hr valid
    (anc_iff_reaches.mpr ⟨y,mem_singleton_self _,reach_under_of_not_ancestor ht q⟩)

/-- Necessity of the bar-A atom, in the criterion's own language. -/
theorem necessary_ancestral_atom (hg : Acyclic G) (hr : Binding R t y)
    (valid : SetFormula.ValidAll G (F.bindSets R) t y) :
    (Crit.not (.anc ⟨[2],[]⟩ 0 1)).HoldsSets G R := by
  simpa [Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using
    necessary_barA hg hr valid

end
end


namespace ThreeBlock
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines Forty
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y v : Fin n}
  {A B S U X : Finset (Fin n)}

/-- Event tests for the original three independently weighted blocks. -/
def avg (M : Net G) (t : Fin n) (A B : Finset (Fin n))
    (x : State n) (g : State n → ℝ) : ℝ :=
  ∑ z ∈ off (insert t (A ∪ B)) x,
    wt M.joint A t x z * marg M.joint B z * marg M.joint {t} z *
    (marg g (insert t (A ∪ B)) z / marg M.joint (insert t (A ∪ B)) z)

def Good (G : Graph (Fin n)) (t : Fin n) (A B X : Finset (Fin n)) : Prop :=
  ∀ (M : Net G) (x : State n) (E : Finset (Fin n)), E ⊆ X →
    avg M t A B x (event E x M.joint) =
      marg M.joint {t} x * marg (M.doJoint {t} x) E x

theorem sumProd (hg : Acyclic G) (M : Net G)
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (x : State n) :
    (∑ z ∈ off (insert t (A ∪ B)) x,
      wt M.joint A t x z * marg M.joint B z * marg M.joint {t} z) =
      marg M.joint {t} x := by
  rw [sum_off_insert (by simp [ta,tb])]
  have e (z : State n) (b : Fin 2) :
      marg M.joint B (Function.update z t b) = marg M.joint B z :=
    marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi tb) _ _
  simp only [wt,Function.update_idem,e,← mul_sum]
  have p (z : State n) : (∑ b : Fin 2, marg M.joint {t} (Function.update z t b)) = 1 := by
    simpa only [insert_empty_eq,FD.total hg] using sum_marg_insert M.joint (notMem_empty t) z
  simp only [p,mul_one]
  exact (Forty.sumProd M.joint M.joint ta ab x).trans (by rw [FD.total hg,mul_one])

theorem singleAvg (M : Net G) (x : State n)
    (hy : y ∉ insert t (A ∪ B)) :
    avg M t A B x (event {y} x M.joint) = score M.joint t y A B x := by
  apply sum_congr rfl
  intro z hz
  rw [ev_marg _ _ _ _ _ (by simpa using FD.memOff.mp hz y hy)]
  rfl

theorem good_start (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (hy : y ∉ insert t (A ∪ B))
    (hv : ValidB G t y A B) : Good G t A B {y} := by
  intro M x E he
  by_cases h : y ∈ E
  · rw [Subset.antisymm he (singleton_subset_iff.mpr h),singleAvg M x hy,hv]
    rfl
  have e : E = ∅ := eq_empty_of_forall_notMem fun i hi => h (mem_singleton.mp (he hi) ▸ hi)
  have ee : event E x M.joint = M.joint := by funext w; simp [event,e,mem_agree]
  rw [ee,e]
  simp only [avg,div_self (massPos M _ _),mul_one,sumProd hg M ta tb ab]
  rw [marg_empty _ x,M.sum_doJoint hg,mul_one]

theorem good_expand {X : Finset (Fin n)} (hg : Good G t A B X)
    (vt : v ∉ insert t (A ∪ B)) (vx : v ∈ X) (vg : v ∉ G v) :
    Good (under G {v}) t A B (X.erase v ∪ G v) := by
  classical
  intro M x E sub
  let C := E ∩ X.erase v
  let D := E ∩ G v
  have union : C ∪ D = E := by
    ext i
    have h (e : i ∈ E) := mem_union.mp (sub e)
    simp only [C,D,mem_union,mem_inter]; tauto
  have vc : v ∉ C := by simp [C]
  have vd : v ∉ D := by simp [D,vg]
  let val (w : State n) := if w ∈ agree D x then (1/2 : ℝ) else 1/4
  let N : Net G := {
    cpt := fun i w b => if i = v then
      (if b = x v then val w else (1-val w)) else M.cpt i w b
    local_ := by
      intro i w z e
      by_cases h : i = v
      · subst i
        have eq : w ∈ agree D x ↔ z ∈ agree D x := by
          simp only [mem_agree]
          exact forall₂_congr fun j hj => by rw [e _ (mem_inter.mp hj).2]
        simp only [val,eq,ite_true]
      simp only [ite_eq_right h,M.local_ i w z (fun _ hj => e _ (mem_sdiff.mp hj).1)]
    pos := by
      intro i w b
      unfold val
      split_ifs <;> norm_num
      exact M.pos _ _ _
    norm := by
      intro i w
      by_cases h : i = v
      · simp only [h,ite_true]
        have eq : ∀ a : Fin 2, ∑ b : Fin 2, (if b = a then val w else (1-val w)) = 1 := by
          intro a
          rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
            norm_num [Fin.sum_univ_succ]
        exact eq _
      simp [h,M.norm]
  }
  let f (w : State n) := ∏ j ∈ univ.erase v, M.cpt j w (w j)
  have fix (w : State n) (b : Fin 2) (i : Fin n) :
      M.cpt i (Function.update w v b) = M.cpt i w :=
    M.local_ _ _ _ fun j hj => Function.update_of_ne (by simpa using (mem_sdiff.mp hj).2) _ _
  have keep (w : State n) (b : Fin 2) (i : Fin n) :
      N.cpt i (Function.update w v b) = N.cpt i w :=
    by
      by_cases e : i = v
      · subst i
        exact N.local_ _ _ _ fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj vg) _ _
      simp only [N,ite_eq_right e,fix]
  have jm (w : State n) (b : Fin 2) : M.joint (Function.update w v b) = M.cpt v w b * f w := by
    rw [Model.joint,← mul_prod_erase _ _ (mem_univ v),fix,Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [fix,Function.update_of_ne (mem_erase.mp hj).1]
  have jn (w : State n) (b : Fin 2) : N.joint (Function.update w v b) = N.cpt v w b * f w := by
    rw [Model.joint,← mul_prod_erase _ _ (mem_univ v),keep,Function.update_self]
    congr 1
    apply prod_congr rfl
    intro j hj
    have e := (mem_erase.mp hj).1
    rw [keep,Function.update_of_ne e]
    simp [N,e]
  have same (Z : Finset (Fin n)) (hv : v ∉ Z) (z : State n) :
      marg N.joint Z z = marg M.joint Z z := by
    rw [marg_free _ hv,marg_free M.joint hv]
    simp only [jm,jn,← sum_mul,M.norm,N.norm]
  have ev (U : Finset (Fin n)) (hu : v ∉ U) (w : State n) (b : Fin 2) :
      Function.update w v b ∈ agree U x ↔ w ∈ agree U x := by
    simp only [mem_agree]
    exact forall₂_congr fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hu)]

  have trans (P Q : Law (Fin n)) (l : State n → ℝ)
      (pm : ∀ w b, P (Function.update w v b) = M.cpt v w b * l w)
      (qn : ∀ w b, Q (Function.update w v b) = N.cpt v w b * l w)
      (Z : Finset (Fin n)) (hv : v ∉ Z) (z : State n) :
      marg (event (insert v C) x Q) Z z =
        (marg (event E x P) Z z + marg (event C x P) Z z)/4 := by
    rw [marg_free _ hv,marg_free _ hv,marg_free _ hv,← sum_add_distrib,sum_div]
    apply sum_congr rfl
    intro w _
    have e (b : Fin 2) : Function.update w v b ∈ agree (insert v C) x ↔
        b = x v ∧ w ∈ agree C x := by
      rw [← ev C vc w b]; simp [mem_agree]
    have ec : w ∈ agree E x ↔ w ∈ agree C x ∧ w ∈ agree D x := by
      rw [← union]; simp [mem_agree,or_imp,forall_and]
    have ve : v ∉ E := by rw [← union]; simp [vc,vd]
    simp only [event,e,ev C vc,ev E ve,ec,pm,qn,ite_and]
    by_cases hc : w ∈ agree C x <;> by_cases hd : w ∈ agree D x <;>
      simp [hc,hd,← sum_mul,M.norm,N,val] <;> ring

  have ht : v ∉ ({t} : Finset (Fin n)) := fun e => vt (singleton_subset_iff.mpr (mem_insert_self t _) e)
  have one := hg N x (insert v C) (insert_subset vx (inter_subset_right.trans (erase_subset _ _)))
  have two := hg (M.lift (show (under G {v}).Sub G from fun _ _ e => (mem_sdiff.mp e).1))
      x C (inter_subset_right.trans (erase_subset _ _))

  change avg M t A B x (event C x M.joint) = marg M.joint {t} x * marg (M.doJoint {t} x) C x at two
  have vs : v ∉ insert t (A ∪ B) := vt
  have va : v ∉ insert t A := fun h => vt (insert_subset_insert _ subset_union_left h)
  have vb : v ∉ B := fun h => vt (mem_insert_of_mem (mem_union_right _ h))
  have left : avg N t A B x (event (insert v C) x N.joint) =
      (avg M t A B x (event E x M.joint) + avg M t A B x (event C x M.joint))/4 := by
    unfold avg
    rw [← sum_add_distrib,sum_div]
    apply sum_congr rfl
    intro z _

    simp only [wt,same _ va,same _ vb,same _ ht,same _ vs,trans _ _ f jm jn _ vs]
    ring
  let l (w : State n) := if w t = x t then
    ∏ i ∈ (univ \ {t}).erase v, M.cpt i w (w i) else (0:ℝ)
  have mv : v ∈ (univ \ {t} : Finset (Fin n)) := mem_sdiff.mpr ⟨mem_univ _,ht⟩
  have tv : t ≠ v := (show v ≠ t by simpa using ht).symm
  have pm (w : State n) (b : Fin 2) :
      M.doJoint {t} x (Function.update w v b) = M.cpt v w b * l w := by
    simp only [Model.doJoint,mem_singleton,forall_eq,Function.update_of_ne tv,l]
    split
    · rw [← mul_prod_erase _ _ mv,fix,Function.update_self]
      congr 1
      exact prod_congr rfl fun i hi => by rw [fix,Function.update_of_ne (ne_of_mem_erase hi)]
    rw [mul_zero]
  have qn (w : State n) (b : Fin 2) :
      N.doJoint {t} x (Function.update w v b) = N.cpt v w b * l w := by
    simp only [Model.doJoint,mem_singleton,forall_eq,Function.update_of_ne tv,l]
    split
    · rw [← mul_prod_erase _ _ mv,keep,Function.update_self]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      rw [keep,Function.update_of_ne (ne_of_mem_erase hi)]
      simp [N,ne_of_mem_erase hi]
    rw [mul_zero]
  have right := trans _ _ l pm qn ∅ (notMem_empty _) x
  simp only [ev_marg _ _ _ _ _ (fun _ _ => rfl),union_empty] at right
  rw [left,right,same _ ht,two] at one
  linarith only [one]

theorem good_front (hG : Acyclic G) (start : Good G t A B {y})
    (su : insert t (A ∪ B) ⊆ U) (cl : ∀ i ∈ U, G i ⊆ U) :
    ∃ H : Graph (Fin n), Good H t A B (Front G U y) ∧ H.Sub G ∧ ∀ i ∈ U, H i = G i := by
  classical
  obtain ⟨r,hr⟩ := hG
  let X (P : Finset (Fin n)) := insert y (P.biUnion G) \ P
  suffices work : ∀ P : Finset (Fin n), Disjoint P U → Good (under G P) t A B (X P) →
      ∃ H : Graph (Fin n), Good H t A B (Front G U y) ∧ H.Sub G ∧ ∀ i ∈ U, H i = G i from
    work ∅ (by simp) (by simpa [X] using start)
  intro P
  induction hm : n - P.card using Nat.strong_induction_on generalizing P with
  | ind k ih =>
    intro pu ok
    by_cases sub : X P ⊆ U
    · have anc : ancestors G (insert y U) ⊆ P ∪ U := by
        have aux (i) (h : i ∈ insert y (P.biUnion G)) : i ∈ P ∪ U :=
          mem_union.mpr (or_iff_not_imp_left.mpr fun n => sub (mem_sdiff.mpr ⟨h,n⟩))
        exact fun i hi => back_prop G _ (fun i => i ∈ P ∪ U)
          (fun j hj => (mem_insert.mp hj).elim (fun e => aux j (mem_insert.mpr (Or.inl e)))
            (mem_union_right _))
          (fun j hj k hk => (mem_union.mp hj).elim (fun m => aux k
            (mem_insert_of_mem (mem_biUnion.mpr ⟨j,m,hk⟩))) (fun m => mem_union_right _ (cl _ m hk))) i hi
      refine ⟨under G P,fun M x E he => ok M x E (he.trans ?_),
        fun _ _ e => (mem_sdiff.mp e).1,?_⟩
      · intro i hi
        obtain ⟨iu,h⟩ := mem_inter.mp hi
        refine mem_sdiff.mpr ⟨?_,disjoint_right.mp pu iu⟩
        rcases mem_insert.mp h with eq|h
        · exact mem_insert.mpr (Or.inl eq)
        obtain ⟨j,hj,e⟩ := mem_biUnion.mp h
        obtain ⟨ja,ju⟩ := mem_sdiff.mp hj
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,(mem_union.mp (anc ja)).resolve_right ju,e⟩)
      · intro i hi
        ext j
        exact mem_sdiff.trans (and_iff_left_of_imp (fun e => disjoint_right.mp pu (cl _ hi e)))
    obtain ⟨v,hv,nu⟩ := not_subset.mp sub
    have np := (mem_sdiff.mp hv).2
    have nv : v ∉ (under G P) v := fun e => lt_irrefl _ (hr v v (mem_sdiff.mp e).1)
    have hnxt := good_expand ok (fun h => nu (su h)) hv nv
    have smaller : n - (insert v P).card < k := by
      have h := card_le_univ (insert v P)
      rw [Fintype.card_fin,card_insert_of_notMem np] at h
      rw [card_insert_of_notMem np]; omega
    refine ih _ smaller (insert v P) rfl (disjoint_insert_left.mpr ⟨nu,pu⟩) ?_
    have g : under (under G P) {v} = under G (insert v P) := by
      funext j; ext k; simp [under]; tauto
    have e : (X P).erase v ∪ (under G P) v = X (insert v P) := by
      ext j
      have ne (h : j ∈ G v) : j ≠ v := by rintro rfl; exact lt_irrefl _ (hr _ _ h)
      simp only [X,under,mem_union,mem_erase,mem_sdiff,mem_insert,biUnion_insert]; tauto
    rwa [g,e] at hnxt


end
end ThreeBlock

namespace ThreeBlock
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines Forty
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y v : Fin n}
  {A B C S : Finset (Fin n)}

/-- The symmetric product version, allowing any of its three blocks to be empty. -/
def productScoreSets (P : Law (Fin n)) (y : Fin n) (A B C : Finset (Fin n))
    (x : State n) : ℝ :=
  ∑ z ∈ off (A ∪ B ∪ C) x,
    marg P A z * marg P B z * marg P C z * cond P {y} (A ∪ B ∪ C) z

theorem productPoleSets
    (hv : ∀ (M : Net G) x, productScoreSets M.joint y A B C x = Forty.target M t y x)
    (M N : Net G) (u : ℝ)
    (hu : mass (line M N u) (A ∪ B ∪ C) = 0)
    (hn : ∀ z ∈ (off (A ∪ B ∪ C) (nil (Fin n))).erase (nil _),
      marg (line M N u) (A ∪ B ∪ C) z ≠ 0) :
    mass (line M N u) A * mass (line M N u) B * mass (line M N u) C *
      mass (line M N u) (insert y (A ∪ B ∪ C)) = 0 := by
  let x := nil (Fin n)
  obtain ⟨c,cp,he⟩ := Forty.targetPoly M N t y x
  refine isolateRatio (show x ∈ off (A ∪ B ∪ C) x by simp [off])
    (fun z s => marg (line M N s) (A ∪ B ∪ C) z)
    (fun z s => marg (line M N s) A z * marg (line M N s) B z *
      marg (line M N s) C z * marg (line M N s) (insert y (A ∪ B ∪ C)) z)
    c u cp (fun _ => margPoly M N _ _)
    (fun _ => (((margPoly M N _ _).mul (margPoly M N _ _)).mul
      (margPoly M N _ _)).mul (margPoly M N _ _))
    ?_ (fun s hs he' i _ => massPos (along M N s hs he') _ i) hu hn
  intro s hs he'
  rw [he s hs he',← hv]
  refine sum_congr rfl fun z _ => ?_
  rw [cond,singleton_union,← mul_div_assoc]
  rfl

theorem sink_obstructionSets (hg : Acyclic G)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (hS : S = A ∪ B ∪ C) (ys : y ∉ S)
    (hv : v ∈ S) (ho : ∀ i, v ∉ G i)
    (other : ∃ i ∈ S, i ∉ (if v ∈ A then A else if v ∈ B then B else C))
    (conn : ∀ i ∈ S, i ≠ v → ¬ DSep G {v} {i} ((S.erase v).erase i))
    (cy : ¬ DSep G {v} {y} (S.erase v))
    (obs : ∀ (M : Net G) x, productScoreSets M.joint y A B C x = Forty.target M t y x) :
    False := by
  let D := S.erase v
  let W := if v ∈ A then A else if v ∈ B then B else C
  have ky := ne_of_mem_of_not_mem hv ys
  have hb : v ∉ D := notMem_erase _ _
  have he : S = insert v D := (insert_erase hv).symm
  have full (i) (hi : i ∈ D) := conn _ (mem_of_mem_erase hi) (ne_of_mem_erase hi)
  have gap : ∃ M : Net G, cond M.joint {v} D (nil _) ≠
      cond M.joint {v} (W.erase v) (nil _) := by
    obtain ⟨i,hi,ni⟩ := other
    have vw : v ∈ W := by
      unfold W
      split
      · assumption
      · next na =>
        split
        · assumption
        · next nb =>
          have vc : v ∈ C := by
            rw [hS] at hv
            exact (mem_union.mp hv).resolve_left (by simp [na,nb])
          exact vc
    have hi' : i ∈ D := mem_erase.mpr ⟨(ne_of_mem_of_not_mem vw ni).symm,hi⟩
    exact Forty.gapModel hg hb hi' (fun p => ni (mem_of_mem_erase p)) (full i hi')
  obtain ⟨M₀,hc₀,hd₀⟩ := separate hg hb full cy
  have g : Generic G (fun M => cross M.joint D v y ≠ 0) :=
    genLaw _ (fun P => cross P D v y) (fun _ => Iff.rfl) (fun _ _ => crossPoly _ _ _ _ _)
  have e := genMany ((off D (nil (Fin n))).erase (nil _)) (Different (G := G) D v)
    (fun _ _ => genDiff _ _ _ _) (fun i hi => ⟨M₀,hd₀ i hi⟩)
  obtain ⟨M,⟨hc,hd⟩,hm⟩ := meet (genAnd g e.1) (Forty.genGap G v D (W.erase v))
    ⟨M₀,hc₀,hd₀⟩ gap
  let x := nil (Fin n)
  let r := cond M.joint {v} D x
  have er : r = marg M.joint (insert v D) x / marg M.joint D x := by
    simp only [r,cond,singleton_union]
  have hr : 0 < r := er ▸ div_pos (Forty.FD.pos M _ _) (Forty.FD.pos M _ _)
  obtain ⟨N,u,hs,hu⟩ := Forty.FD.shift M ho r
  have zx : x v = 0 := rfl
  have h₀ : mass (line M N u) S = 0 := by
    change marg _ _ x = _
    rw [he,hs _ hb,ite_eq_left zx,er,div_mul_cancel₀ _ (massPos M _ _),sub_self]
  have h₁ (z : State n) (hz : z ∈ off S x) (hn : z ≠ x) :
      marg (line M N u) S z ≠ 0 := by
    rw [he] at hz ⊢
    rw [hs _ hb]
    by_cases e : z v = 0
    · rw [ite_eq_left e]
      have h : z ∈ (off D x).erase x := by
        refine mem_erase.mpr ⟨hn,Forty.FD.memOff.mpr fun i hi => ?_⟩
        by_cases p : i = v
        · subst i; exact e
        · exact Forty.FD.memOff.mp hz _ (by simp [hi,p])
      intro eq
      apply hd _ h
      change r = _
      rw [cond,singleton_union,eq_div_iff (massPos M _ _)]
      exact (sub_eq_zero.mp eq).symm
    · rw [ite_eq_right e,neg_mul,sub_neg_eq_add]
      exact (add_pos (Forty.FD.pos M _ _) (mul_pos hr (Forty.FD.pos M _ _))).ne'
  have nz (L : Finset (Fin n)) (hw : v ∈ L → L = W) : mass (line M N u) L ≠ 0 := by
    change marg _ _ x ≠ _
    by_cases h : v ∈ L
    · have q : marg (line M N u) L x =
          marg M.joint L x - r * marg M.joint (L.erase v) x := by
        simpa only [insert_erase h,ite_eq_left zx] using hs _ (notMem_erase v L) x
      rw [q,ne_eq,sub_eq_zero]
      intro eq
      apply hm
      change r = _
      rw [← hw h,cond,singleton_union,insert_erase h,eq_div_iff (massPos M _ _)]
      exact eq.symm
    rw [hu _ h]
    exact massPos _ _ _
  have h₂ := nz A (fun h => by simp [W,h])
  have h₃ := nz B (fun h => by simp [W,disjoint_right.mp ab h,h])
  have h₄ := nz C (fun h => by
    simp [W,disjoint_right.mp ac h,disjoint_right.mp bc h])
  have hz := productPoleSets obs M N u (by rw [← hS]; exact h₀) (by
    rw [← hS]
    intro z hz
    exact h₁ z (mem_of_mem_erase hz) (ne_of_mem_erase hz))
  rw [← hS] at hz
  have hy := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero h₂ h₃) h₄)
  change marg _ _ x = 0 at hy
  rw [he,insert_comm y v,hs _ (by simp [ky,hb]),ite_eq_left zx,er,sub_eq_zero,
      div_mul_eq_mul_div,eq_div_iff (massPos M _ _)] at hy
  exact hc (sub_eq_zero.mpr hy)
theorem iso_scoreSets (hG : Acyclic G) (ya : y ∉ A) (yb : y ∉ B) (yc : y ∉ C)
    (ab : Disjoint A B) (ac : Disjoint A C) (W : Finset (Fin n))
    (iso : ∀ v ∈ A, v ∉ W → Detached G v)
    (M : Net G) (x : State n) :
    productScoreSets M.joint y A B C x = productScoreSets M.joint y (A ∩ W) B C x := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : A ⊆ W
    · rw [inter_eq_left.mpr h]
    obtain ⟨v,hv,nw⟩ := not_subset.mp h
    have eq : A.erase v ∩ W = A ∩ W := by
      ext i
      by_cases e : i = v <;> simp [e,nw]
    have vb := disjoint_left.mp ab hv
    have vc := disjoint_left.mp ac hv
    have vy := ne_of_mem_of_not_mem hv ya
    rw [← eq,← ih _ (erase_ssubset hv) (fun h => ya (mem_of_mem_erase h))
        (ab.mono_left (erase_subset _ _)) (ac.mono_left (erase_subset _ _)) (fun _ h => iso _ (mem_of_mem_erase h))]
    have sep := sepDetached (iso v hv nw) vy.symm
      (show y ∉ A.erase v ∪ B ∪ C by simp [ya,yb,yc]) (by simp [vb,vc])
    have d (z) : cond M.joint {y} (A ∪ B ∪ C) z = cond M.joint {y} (A.erase v ∪ B ∪ C) z := by
      simpa only [singleton_union,← insert_union,insert_erase hv] using markov hG M sep z
    have b (w : State n) (u : Fin 2) :
        marg M.joint B (Function.update w v u) = marg M.joint B w :=
      marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi vb) _ _
    have c (w : State n) (u : Fin 2) :
        marg M.joint C (Function.update w v u) = marg M.joint C w :=
      marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi vc) _ _
    have p (z) : ∑ u : Fin 2, marg M.joint A (Function.update z v u) = marg M.joint (A.erase v) z :=
      by simpa only [insert_erase hv] using sum_marg_insert M.joint (notMem_erase v A) z
    have e : A ∪ B ∪ C = insert v (A.erase v ∪ B ∪ C) := by rw [← insert_union,← insert_union,insert_erase hv]
    unfold productScoreSets
    rw [show off (A ∪ B ∪ C) x = off (insert v (A.erase v ∪ B ∪ C)) x by rw [← e],
      sum_off_insert (by simp [vb,vc])]
    simp only [d,condEq _ (show v ∉ ({y} : Finset _) ∪ (A.erase v ∪ B ∪ C) by simp [vy,vb,vc]),
      b,c,← sum_mul,p]

end
end ThreeBlock

namespace ThreeBlock
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines Forty
noncomputable section
variable {n : ℕ} {G H : Graph (Fin n)} {t y x v : Fin n}
  {A B C S U : Finset (Fin n)}

theorem rotate_scoreSets (P : Law (Fin n)) (x : State n) :
    productScoreSets P y A B C x = productScoreSets P y B C A x := by
  unfold productScoreSets
  have e : A ∪ B ∪ C = B ∪ C ∪ A := by ext i; simp only [mem_union]; tauto
  rw [e]
  exact sum_congr rfl fun z _ => by ring

theorem restrict_scoreSets (hG : Acyclic G)
    (ya : y ∉ A) (yb : y ∉ B) (yc : y ∉ C)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (W : Finset (Fin n)) (iso : ∀ i, i ∉ W → Detached G i)
    (M : Net G) (x : State n) :
    productScoreSets M.joint y A B C x =
      productScoreSets M.joint y (A ∩ W) (B ∩ W) (C ∩ W) x := by
  calc
    _ = productScoreSets M.joint y (A ∩ W) B C x :=
      iso_scoreSets hG ya yb yc ab ac W (fun i _ => iso i) M x
    _ = productScoreSets M.joint y B C (A ∩ W) x := rotate_scoreSets _ _
    _ = productScoreSets M.joint y (B ∩ W) C (A ∩ W) x :=
      iso_scoreSets hG yb yc (fun h => ya (mem_inter.mp h).1)
        bc (ab.symm.mono_right inter_subset_left) W (fun i _ => iso i) M x
    _ = productScoreSets M.joint y C (A ∩ W) (B ∩ W) x := rotate_scoreSets _ _
    _ = productScoreSets M.joint y (C ∩ W) (A ∩ W) (B ∩ W) x :=
      iso_scoreSets hG yc (fun h => ya (mem_inter.mp h).1) (fun h => yb (mem_inter.mp h).1)
        (ac.symm.mono_right inter_subset_left) (bc.symm.mono_right inter_subset_left)
        W (fun i _ => iso i) M x
    _ = _ := rotate_scoreSets _ _

/-- No relevant connected component of ancestral families can touch
both the first and second independent resampling blocks. -/
theorem component_pure (hG : Acyclic G)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (hs : S = A ∪ B ∪ C) (hu : U = ancestors G S)
    (obs : ∀ (M : Net H) z,
      productScoreSets M.joint x A B C z = Forty.target M t x z)
    (eq : ∀ i ∈ U, H i = G i) (xu : x ∈ U) (xs : x ∉ S)
    (ha : ∃ a ∈ A, Touch G S U x a) (hb : ∃ b ∈ B, Touch G S U x b) : False := by
  classical
  let L := Block G S U x
  let W := univ.filter (Touch G S U x)
  let J : Graph (Fin n) := fun c => if L c then G c else ∅
  let A' := A ∩ W
  let B' := B ∩ W
  let C' := C ∩ W
  let S' := A' ∪ B' ∪ C'
  have sub : S' ⊆ S := by
    rw [hs]
    exact union_subset_union (union_subset_union inter_subset_left inter_subset_left) inter_subset_left
  have cl : ∀ i ∈ U, G i ⊆ U := by
    rw [hu]; exact fun _ hi _ hj => paClosed _ _ hi hj
  have lu (i) (h : L i) := block_in xu cl h
  have jl (i) (h : L i) : J i = G i := ite_eq_left h
  have js : J.Sub H := by
    intro i
    by_cases hi : L i
    · rw [jl i hi,eq i (lu i hi)]
    simp [J,hi]
  obtain ⟨r,hr⟩ := hG
  have aj : Acyclic J := ⟨r,fun i j e => hr _ _ (by
    by_cases hi : L i
    · rwa [jl i hi] at e
    simp [J,hi] at e)⟩
  have anc (i) (h : L i) : i ∈ ancestors J S' := by
    have ii := lu i h
    rw [hu] at ii
    obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp ii
    have first (d) (hd : L d) (ds : d ∈ S) : d ∈ ancestors J S' := by
      have dw : d ∈ W := mem_filter.mpr ⟨mem_univ _,d,hd,mem_insert_self _ _⟩
      apply ancSelf
      rw [hs] at ds
      simp only [S',A',B',C',mem_union,mem_inter] at ds ⊢
      tauto
    clear ii
    revert h
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun h => first _ h hk
    | @head i j e p ih =>
      intro h
      by_cases is : i ∈ S
      · exact first _ h is
      have ju : j ∈ U := by rw [hu]; exact anc_iff_reaches.mpr ⟨k,hk,p⟩
      have lj := (block_edge ju e is).mp h
      exact paClosed J _ (ih lj) (by rw [jl _ lj]; exact e)
  obtain ⟨v,hv,mx⟩ := (univ.filter L).exists_max_image r
    ⟨x,mem_filter.mpr ⟨mem_univ _,block_self⟩⟩
  have lv := (mem_filter.mp hv).2
  have sink (i) : v ∉ J i := by
    by_cases hi : L i
    · rw [jl i hi]
      exact fun e => (not_lt_of_ge (mx i (mem_filter.mpr ⟨mem_univ _,hi⟩))) (hr _ _ e)
    simp [J,hi]
  have vs : v ∈ S' := by
    obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp (anc _ lv)
    rcases p.cases_head with rfl | ⟨j,e,_⟩
    · exact hk
    exact (sink j e).elim
  have tv : Touch G S U x v := ⟨v,lv,mem_insert_self _ _⟩
  have nx : x ∉ S' := fun h => xs (sub h)
  have xa : x ∉ A := fun h => xs (by rw [hs]; simp [h])
  have xb : x ∉ B := fun h => xs (by rw [hs]; simp [h])
  have xc : x ∉ C := fun h => xs (by rw [hs]; simp [h])
  have iso (i) (ni : i ∉ W) : Detached J i := by
    have ne : ¬ Touch G S U x i := fun e => ni (mem_filter.mpr ⟨mem_univ _,e⟩)
    refine ⟨ite_eq_right (fun h => ne ⟨i,h,mem_insert_self _ _⟩),?_⟩
    intro j
    by_cases hj : L j
    · rw [jl j hj]
      exact fun e => ne ⟨j,hj,mem_insert_of_mem e⟩
    simp [J,hj]
  obtain ⟨a,ha,wa⟩ := ha
  obtain ⟨b,hb,wb⟩ := hb
  have ha' : a ∈ A' := mem_inter.mpr ⟨ha,mem_filter.mpr ⟨mem_univ _,wa⟩⟩
  have hb' : b ∈ B' := mem_inter.mpr ⟨hb,mem_filter.mpr ⟨mem_univ _,wb⟩⟩
  have ab' : Disjoint A' B' := ab.mono inter_subset_left inter_subset_left
  have ac' : Disjoint A' C' := ac.mono inter_subset_left inter_subset_left
  have bc' : Disjoint B' C' := bc.mono inter_subset_left inter_subset_left
  apply sink_obstructionSets (G := J) (A := A') (B := B') (C := C') (t := t) (y := x)
    aj ab' ac' bc' rfl nx vs sink
  · by_cases va : v ∈ A'
    · exact ⟨b,mem_union_left _ (mem_union_right _ hb'),by
        simpa only [ite_eq_left va] using disjoint_right.mp ab' hb'⟩
    · refine ⟨a,mem_union_left _ (mem_union_left _ ha'),?_⟩
      by_cases vb : v ∈ B'
      · simpa only [ite_eq_right va,ite_eq_left vb] using disjoint_left.mp ab' ha'
      · simpa only [ite_eq_right va,ite_eq_right vb] using disjoint_left.mp ac' ha'
  · intro j hj jv
    have jw : j ∈ W := by
      rcases mem_union.mp hj with h|h
      · rcases mem_union.mp h with h|h <;> exact (mem_inter.mp h).2
      · exact (mem_inter.mp h).2
    refine block_color ((erase_subset _ _).trans ((erase_subset _ _).trans sub))
      jl ?_ tv (mem_filter.mp jw).2 (by simp) (by simp)
    intro i hi
    rw [union_assoc,singleton_union j,insert_erase (mem_erase.mpr ⟨jv,hj⟩),
      singleton_union,insert_erase vs]
    exact anc i hi
  · refine block_color ((erase_subset _ _).trans sub) jl ?_ tv
      ⟨x,block_self,mem_insert_self _ _⟩ (by simp) (fun h => nx (mem_of_mem_erase h))
    intro i hi
    obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp (anc _ hi)
    apply anc_iff_reaches.mpr
    exact ⟨k,by
      by_cases e : k = v
      · simp [e]
      exact mem_union_right _ (mem_erase.mpr ⟨e,hk⟩),p⟩
  · intro M z
    have e := obs (M.lift js) z
    change productScoreSets M.joint x A B C z = Forty.target M t x z at e
    rw [restrict_scoreSets aj xa xb xc ab ac bc W iso] at e
    exact e

end
end ThreeBlock

namespace ThreeBlock
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines Forty
noncomputable section
variable {n : ℕ} {G H : Graph (Fin n)} {t y x : Fin n}
  {A B S U X : Finset (Fin n)}

theorem productScoreSets_original (P : Law (Fin n)) (z : State n) :
    productScoreSets P y A B {t} z = productScore P t y A B z := by
  unfold productScoreSets productScore
  rw [union_singleton]

/-- The first two blocks cannot both be touched by an outcome-relevant
component of ancestral families outside the conditioning set. -/
theorem good_pure_AB (hg : Acyclic G)
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hs : S = insert t (A ∪ B)) (hu : U = ancestors G S)
    (good : Good H t A B X) (eq : ∀ i ∈ U, H i = G i)
    (xx : x ∈ X) (xu : x ∈ U) (xs : x ∉ S)
    (ha : ∃ a ∈ A, Touch G S U x a) (hb : ∃ b ∈ B, Touch G S U x b) : False := by
  apply component_pure (H := H) (t := t) (x := x) (A := A) (B := B) (C := {t}) hg ab (by simp [ta]) (by simp [tb])
    (hs.trans (by rw [union_singleton])) hu ?_ eq xu xs ha hb
  intro M z
  rw [productScoreSets_original]
  apply average ta
  intro N w
  have e := good N w {x} (singleton_subset_iff.mpr xx)
  rw [singleAvg N w (by simpa only [← hs] using xs)] at e
  exact e

theorem good_pure_BT (hg : Acyclic G)
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hs : S = insert t (A ∪ B)) (hu : U = ancestors G S)
    (good : Good H t A B X) (eq : ∀ i ∈ U, H i = G i)
    (xx : x ∈ X) (xu : x ∈ U) (xs : x ∉ S)
    (hb : ∃ b ∈ B, Touch G S U x b) (ht : Touch G S U x t) : False := by
  have obs (M : Net H) (z : State n) :
      productScoreSets M.joint x A B {t} z = Forty.target M t x z := by
    rw [productScoreSets_original]
    apply average ta
    intro N w
    have e := good N w {x} (singleton_subset_iff.mpr xx)
    rw [singleAvg N w (by simpa only [← hs] using xs)] at e
    exact e
  apply component_pure (H := H) (t := t) (x := x) (A := B) (B := {t}) (C := A) hg (by simp [tb]) ab.symm (by simp [ta])
    (hs.trans (by ext i; simp only [mem_insert,mem_union,mem_singleton]; tauto)) hu ?_
      eq xu xs hb ⟨t,mem_singleton_self _,ht⟩
  intro M z
  rw [← rotate_scoreSets]
  exact obs M z

theorem good_pure_AT (hg : Acyclic G)
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hs : S = insert t (A ∪ B)) (hu : U = ancestors G S)
    (good : Good H t A B X) (eq : ∀ i ∈ U, H i = G i)
    (xx : x ∈ X) (xu : x ∈ U) (xs : x ∉ S)
    (ha : ∃ a ∈ A, Touch G S U x a) (ht : Touch G S U x t) : False := by
  have obs (M : Net H) (z : State n) :
      productScoreSets M.joint x A B {t} z = Forty.target M t x z := by
    rw [productScoreSets_original]
    apply average ta
    intro N w
    have e := good N w {x} (singleton_subset_iff.mpr xx)
    rw [singleAvg N w (by simpa only [← hs] using xs)] at e
    exact e
  apply component_pure (H := H) (t := t) (x := x) (A := {t}) (B := A) (C := B) hg (by simp [ta]) (by simp [tb]) ab
    (hs.trans (by ext i; simp only [mem_insert,mem_union,mem_singleton]; tauto)) hu ?_
      eq xu xs ⟨t,mem_singleton_self _,ht⟩ ha
  intro M z
  rw [rotate_scoreSets]
  exact obs M z

end
end ThreeBlock

namespace ThreeBlock
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines Forty
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B X : Finset (Fin n)}

/-- Testing the copied treatment returns its observational probability. -/
theorem avg_self (hg : Acyclic G) (M : Net G)
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (x : State n) :
    avg M t A B x (event {t} x M.joint) = marg M.joint {t} x * marg M.joint {t} x := by
  have ev (z : State n) :
      marg (event {t} x M.joint) (insert t (A ∪ B)) z =
        if z t = x t then marg M.joint (insert t (A ∪ B)) z else 0 := by
    by_cases e : z t = x t
    · rw [ite_eq_left e,ev_marg _ _ _ _ _ (by simpa using e)]
      simp
    · rw [ite_eq_right e]
      apply ev_zero
      simpa using e
  have w (z : State n) (u : Fin 2) :
      wt M.joint A t x (Function.update z t u) = wt M.joint A t x z := by
    simp [wt]
  have b (z : State n) (u : Fin 2) :
      marg M.joint B (Function.update z t u) = marg M.joint B z :=
    marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi tb) _ _
  have mt (z : State n) : marg M.joint {t} (Function.update z t (x t)) =
      marg M.joint {t} x := marg_congr _ _ (by simp)
  unfold avg
  rw [sum_off_insert (by simp [ta,tb])]
  simp only [ev,Function.update_self,ite_div,div_self (massPos M _ _),zero_div,w,b,
    mul_ite,mul_one,mul_zero]
  simp only [sum_ite_eq',mem_univ,ite_true,mt]
  rw [← sum_mul,Forty.sumProd M.joint M.joint ta ab x,FD.total hg,mul_one]

/-- A probability law supported on the intervened value assigns it mass one. -/
theorem do_self (hg : Acyclic G) (M : Net G) (x : State n) :
    marg (M.doJoint {t} x) {t} x = 1 := by
  rw [marg,sum_filter]
  have e : (∑ w : State n, if ∀ i ∈ ({t} : Finset _), w i = x i then
      M.doJoint {t} x w else 0) = ∑ w : State n, M.doJoint {t} x w := by
    apply sum_congr rfl
    intro w _
    by_cases h : w t = x t <;> simp [Model.doJoint,h]
  simpa only [mem_singleton,forall_eq] using e.trans (M.sum_doJoint hg {t} x)

/-- The copied treatment cannot itself be an outcome event test. -/
theorem not_test_t (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (good : Good G t A B X) : t ∉ X := by
  intro ht
  let M : Net G := {
    cpt := fun _ _ _ => 1/2
    local_ := by intros; rfl
    pos := by intros; norm_num
    norm := by intros; norm_num [Fin.sum_univ_succ]
  }
  let x : State n := nil _
  have e := good M x {t} (singleton_subset_iff.mpr ht)
  rw [avg_self hg M ta tb ab,do_self hg M,mul_one] at e
  have h0 := FD.pos M {t} x
  have h1 := FD.pos M {t} (Function.update x t 1)
  have p := sum_marg_insert M.joint (notMem_empty t) x
  norm_num [Fin.sum_univ_succ,FD.total hg] at p
  have z : Function.update x t 0 = x := by
    funext i
    by_cases hi : i = t <;> simp [hi,x]
  rw [z] at p
  nlinarith

end
end ThreeBlock

section
open ThreeBlock Forty
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- Validity supplies joint tests on the ancestral boundary and prevents
any outside boundary component from meeting two resampling blocks. -/
theorem necessary_front_structure (hg : Acyclic G) (hr : Binding R t y)
    (valid : SetFormula.ValidAll G (F.bindSets R) t y) :
    let S := insert t (R 2 ∪ R 3)
    let U := ancestors G S
    let X := Front G U y
    ∃ J : Graph (Fin n), ThreeBlock.Good J t (R 2) (R 3) X ∧ J.Sub G ∧
      (∀ i ∈ U, J i = G i) ∧ t ∉ X ∧
      (∀ x ∈ X, x ∉ S →
        (¬ ((∃ a ∈ R 2, Touch G S U x a) ∧ (∃ b ∈ R 3, Touch G S U x b))) ∧
        (¬ ((∃ a ∈ R 2, Touch G S U x a) ∧ Touch G S U x t)) ∧
        (¬ ((∃ b ∈ R 3, Touch G S U x b) ∧ Touch G S U x t))) := by
  dsimp only
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := binding_apart hr
  let S := insert t (R 2 ∪ R 3)
  let U := ancestors G S
  have ys : y ∉ S := by simp [S,ty.symm,ya,yb]
  have good := ThreeBlock.good_start hg ta tb ab ys (ThreeBlock.start hg hr valid)
  obtain ⟨J,ok,sub,eq⟩ := ThreeBlock.good_front hg good (ancSelf G S)
    (fun i hi j hj => paClosed G S hi hj)
  refine ⟨J,ok,sub,eq,ThreeBlock.not_test_t (acyclic_subgraph hg sub) ta tb ab ok,?_⟩
  intro x hx nx
  have xu : x ∈ U := (mem_inter.mp hx).1
  refine ⟨?_,?_,?_⟩
  · rintro ⟨ha,hb⟩
    exact ThreeBlock.good_pure_AB hg ta tb ab rfl rfl ok eq hx xu nx ha hb
  · rintro ⟨ha,ht⟩
    exact ThreeBlock.good_pure_AT hg ta tb ab rfl rfl ok eq hx xu nx ha ht
  · rintro ⟨hb,ht⟩
    exact ThreeBlock.good_pure_BT hg ta tb ab rfl rfl ok eq hx xu nx hb ht

/-- In the remaining case every conditioning variable is covered by
the outcome boundary. This includes the treatment when W_1 fails. -/
theorem reduced_front_coverage (hr : Binding R t y) (red : Reduced G R)
    (nw : ¬ W_1.HoldsSets G R) :
    let S := insert t (R 2 ∪ R 3)
    let U := ancestors G S
    ∀ v ∈ S, v ∈ Front G U y ∨
      ∃ x ∈ Front G U y, x ∉ S ∧ Touch G S U x v := by
  dsimp only
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := binding_apart hr
  let S := insert t (R 2 ∪ R 3)
  let U := ancestors G S
  intro v hv
  apply covered (ancSelf G S) (fun i hi j hj => paClosed G S hi hj)
    (by simp [S,ty.symm,ya,yb]) hv
  rcases mem_insert.mp hv with he|hv
  · subst v
    have e : S.erase t = R 2 ∪ R 3 := by simp [S,ta,tb]
    rw [e]
    intro ds
    apply nw
    simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using ds
  · exact reduced_outcome hr red hv

/-- When W_1 fails there is an outside boundary component touching only
the treatment among the three independently weighted blocks. -/
theorem necessary_treatment_component (hg : Acyclic G) (hr : Binding R t y)
    (valid : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G R)
    (nw : ¬ W_1.HoldsSets G R) :
    let S := insert t (R 2 ∪ R 3)
    let U := ancestors G S
    ∃ x ∈ Front G U y, x ∉ S ∧ Touch G S U x t ∧
      (∀ a ∈ R 2, ¬ Touch G S U x a) ∧ (∀ b ∈ R 3, ¬ Touch G S U x b) := by
  dsimp only
  obtain ⟨J,ok,sub,eq,nt,pure⟩ := necessary_front_structure hg hr valid
  rcases reduced_front_coverage hr red nw t (mem_insert_self _ _) with ht|⟨x,hx,nx,tx⟩
  · exact (nt ht).elim
  refine ⟨x,hx,nx,tx,?_,?_⟩
  · intro a ha h
    exact (pure x hx nx).2.1 ⟨⟨a,ha,h⟩,tx⟩
  · intro b hb h
    exact (pure x hx nx).2.2 ⟨⟨b,hb,h⟩,tx⟩

end

namespace ThreeBlock
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines Forty
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
  {A B E D X : Finset (Fin n)}

/-- An event already measured by a marginal acts as an indicator. -/
theorem event_subset (P : Law (Fin n)) (ed : E ⊆ D) (x z : State n) :
    marg (event E x P) D z =
      if ∀ i ∈ E, z i = x i then marg P D z else 0 := by
  by_cases e : ∀ i ∈ E, z i = x i
  · rw [ite_eq_left e,ev_marg _ _ _ _ _ e,union_eq_right.mpr ed]
  · rw [ite_eq_right e]
    apply ev_zero
    exact fun h => e fun i hi => h i hi (ed hi)

/-- Normalization with arbitrary laws in the first two blocks. -/
theorem sumProductLaw (hg : Acyclic G) (M : Net G)
    (P Q : Law (Fin n)) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (x : State n) :
    (∑ z ∈ off (insert t (A ∪ B)) x,
      wt P A t x z * marg Q B z * marg M.joint {t} z) =
      marg P {t} x * marg Q ∅ x := by
  rw [sum_off_insert (by simp [ta,tb])]
  have e (z : State n) (b : Fin 2) :
      marg Q B (Function.update z t b) = marg Q B z :=
    marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi tb) _ _
  simp only [wt,Function.update_idem,e,← mul_sum]
  have p (z : State n) : (∑ b : Fin 2, marg M.joint {t} (Function.update z t b)) = 1 := by
    simpa only [insert_empty_eq,FD.total hg] using sum_marg_insert M.joint (notMem_empty t) z
  simp only [p,mul_one]
  exact Forty.sumProd P Q ta ab x

/-- An event in B is read with its marginal resampling law. -/
theorem avg_B (hg : Acyclic G) (M : Net G)
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (eb : E ⊆ B) (x : State n) :
    avg M t A B x (event E x M.joint) = marg M.joint {t} x * marg M.joint E x := by
  have es : E ⊆ insert t (A ∪ B) := eb.trans (subset_union_right.trans (subset_insert _ _))
  calc
    _ = ∑ z ∈ off (insert t (A ∪ B)) x,
        wt M.joint A t x z * marg (event E x M.joint) B z * marg M.joint {t} z := by
      apply sum_congr rfl
      intro z _
      rw [event_subset _ es,event_subset _ eb]
      split_ifs <;> simp [massPos M _ _]
    _ = _ := by
      rw [sumProductLaw hg M M.joint (event E x M.joint) ta tb ab,
        ev_marg _ _ _ _ _ (fun _ _ => rfl),union_empty]

/-- An event in A is read with the external treatment's conditional law. -/
theorem avg_A (hg : Acyclic G) (M : Net G)
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (ea : E ⊆ A) (x : State n) :
    avg M t A B x (event E x M.joint) = marg M.joint (E ∪ {t}) x := by
  have es : E ⊆ insert t (A ∪ B) := ea.trans (subset_union_left.trans (subset_insert _ _))
  have ed : E ⊆ insert t A := ea.trans (subset_insert _ _)
  calc
    _ = ∑ z ∈ off (insert t (A ∪ B)) x,
        wt (event E x M.joint) A t x z * marg M.joint B z * marg M.joint {t} z := by
      apply sum_congr rfl
      intro z _
      have e : (∀ i ∈ E, Function.update z t (x t) i = x i) ↔ ∀ i ∈ E, z i = x i := by
        exact forall₂_congr fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem (ea hi) ta)]
      rw [event_subset _ es]
      simp only [wt,event_subset _ ed,e]
      split_ifs <;> simp [massPos M _ _]
    _ = _ := by
      rw [sumProductLaw hg M (event E x M.joint) M.joint ta tb ab,
        ev_marg _ _ _ _ _ (fun _ _ => rfl),FD.total hg,mul_one]

/-- Every tested variable in A has no back-door connection to treatment. -/
theorem good_A_backdoor (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (good : Good G t A B X)
    (hy : y ∈ A) (hx : y ∈ X) : DSep (under G {t}) {t} {y} ∅ := by
  apply noObsBias hg (ne_of_mem_of_not_mem hy ta)
  intro M x
  have e := good M x {y} (singleton_subset_iff.mpr hx)
  rw [avg_A hg M ta tb ab (singleton_subset_iff.mpr hy)] at e
  rw [cond,div_eq_iff (massPos M _ _)]
  exact e.trans (mul_comm _ _)

/-- A universal observational marginal equal to an effect excludes
all directed treatment-to-outcome paths. -/
theorem no_directed_marginal (hg : Acyclic G) (ty : t ≠ y)
    (obs : ∀ (M : Net G) (x : State n), marg M.joint {y} x = M.effect t y x) :
    t ∉ ancestors G {y} := by
  intro hy
  obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hy
  have p : Reaches G t y := mem_singleton.mp hj ▸ p
  let K := bar G {t}
  have sub : K.Sub G := FD.barSub _ _
  have hk : Acyclic K := acyclic_subgraph hg sub
  let M := signalModel K t
  let x : State n := nil _
  have e := obs (M.lift sub) x
  change marg M.joint {y} x = marg (doAt K t 0) {y} x at e
  rw [joint_marg_mix K t (by simp [K,bar]),do_single K t hk 0 y ty.symm,
    do_single K t hk 1 y ty.symm,firstMoment_zero K hk] at e
  have pos := firstMoment_pos K hk t y (bar_reaches_from hg p)
  norm_num [x,bitSign] at e
  linarith

/-- No tested variable in B can be a descendant of treatment. -/
theorem good_B_upstream (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (good : Good G t A B X)
    (hy : y ∈ B) (hx : y ∈ X) : t ∉ ancestors G {y} := by
  apply no_directed_marginal hg (ne_of_mem_of_not_mem hy tb).symm
  intro M x
  have e := good M x {y} (singleton_subset_iff.mpr hx)
  rw [avg_B hg M ta tb ab (singleton_subset_iff.mpr hy)] at e
  exact mul_left_cancel₀ (massPos M _ _) e

end
end ThreeBlock

section
open ThreeBlock Forty
variable {n : ℕ} {G J : Graph (Fin n)} {U : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- Changing tables outside a parent-closed set preserves its directed paths. -/
theorem reaches_kept (cl : ∀ i ∈ U, G i ⊆ U)
    (eq : ∀ i ∈ U, J i = G i) {a b : Fin n} (p : Reaches G a b) (hb : b ∈ U) :
    Reaches J a b := by
  induction p with
  | refl => exact .refl
  | @tail i j p e ih =>
    exact (ih (cl j hb e)).tail (by rw [eq j hb]; exact e)

/-- Separation inside a parent-closed set is unchanged when all of its
parent tables are kept. -/
theorem separation_kept (cl : ∀ i ∈ U, G i ⊆ U)
    (eq : ∀ i ∈ U, J i = G i) {X Y Z : Finset (Fin n)}
    (hsub : X ∪ Y ∪ Z ⊆ U) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (ds : DSep J X Y Z) : DSep G X Y Z := by
  have au : ancestors G (X ∪ Y ∪ Z) ⊆ U := Forty.anc_subset cl hsub
  have aj : ancestors G (X ∪ Y ∪ Z) ⊆ ancestors J (X ∪ Y ∪ Z) := by
    intro i hi
    obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hi
    exact anc_iff_reaches.mpr ⟨j,hj,reaches_kept cl eq p (hsub hj)⟩
  obtain ⟨P,px,py,step⟩ := moral_region J ds
  apply sep_coloring P
  · exact fun i hi => px i hi (disjoint_left.mp xz hi)
  · exact fun i hi => py i hi (disjoint_left.mp yz hi)
  intro c hc i hi ni j hj nj
  rw [← eq c (au hc)] at hi hj
  exact ⟨step c (aj hc) i hi ni j hj nj,step c (aj hc) j hj nj i hi ni⟩

end

section
open ThreeBlock Forty
variable {n : ℕ} {G : Graph (Fin n)}
  {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- The boundary atoms obtained from event tests also hold in the
original graph, whose complete ancestral parent tables were retained. -/
theorem necessary_front_atoms (hg : Acyclic G) (hr : Binding R t y)
    (valid : SetFormula.ValidAll G (F.bindSets R) t y) :
    let S := insert t (R 2 ∪ R 3)
    let U := ancestors G S
    let X := Front G U y
    (∀ a ∈ R 2, a ∈ X → DSep (under G {t}) {t} {a} ∅) ∧
    (∀ b ∈ R 3, b ∈ X → t ∉ ancestors G {b}) := by
  dsimp only
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := binding_apart hr
  let S := insert t (R 2 ∪ R 3)
  let U := ancestors G S
  have tu : t ∈ U := ancSelf G S (mem_insert_self _ _)
  have cl : ∀ i ∈ U, G i ⊆ U := fun _ hi _ hj => paClosed G S hi hj
  obtain ⟨J,good,sub,eq,nt,pure⟩ := necessary_front_structure hg hr valid
  have hj : Acyclic J := acyclic_subgraph hg sub
  constructor
  · intro a ha hx
    have au : a ∈ U := (mem_inter.mp hx).1
    have cj : DSep (under J {t}) {t} {a} ∅ :=
      ThreeBlock.good_A_backdoor hj ta tb ab good ha hx
    exact separation_kept (G := under G {t}) (J := under J {t})
      (fun i hi j hj => cl i hi (mem_sdiff.mp hj).1)
      (fun i hi => by simp only [under,eq i hi])
      (by simpa only [union_empty] using union_subset (singleton_subset_iff.mpr tu) (singleton_subset_iff.mpr au)) (by simp) (by simp) cj
  · intro b hb hx hy
    have bu : b ∈ U := (mem_inter.mp hx).1
    have no := ThreeBlock.good_B_upstream hj ta tb ab good hb hx
    apply no
    obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hy
    have q : Reaches G t b := mem_singleton.mp hj ▸ p
    exact anc_iff_reaches.mpr ⟨b,mem_singleton_self _,reaches_kept cl eq q bu⟩

end



/-! ## Classification of reduced valid bindings

The joint tests on the outcome boundary factor over the blocks A and B.
They give a separation of the A side from the B side and the treatment in
the graph without the arrows out of t. In a reduced binding every
ancestral sink other than t lies on the boundary, so the separation
extends to the whole sets A and B ∪ {t}. -/
namespace ThreeBlock
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines Forty
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
  {A B S U X Z : Finset (Fin n)}

/-- The treatment leaves the event ratio on the B side. -/
theorem ev_drop (hg : Acyclic G) (M : Net G) (x z : State n)
    (tb : t ∉ B) (tz : t ∉ Z) (s : DSep G Z {t} B) :
    marg (event Z x M.joint) (insert t B) z / marg M.joint (insert t B) z =
      marg (event Z x M.joint) B z / marg M.joint B z := by
  let x' : State n := Function.update x t (z t)
  have e : event Z x' M.joint = event Z x M.joint := by
    funext w
    have h : w ∈ agree Z x' ↔ w ∈ agree Z x := by
      simp only [mem_agree]
      exact forall₂_congr fun i hi => by
        rw [show x' i = x i from Function.update_of_ne (ne_of_mem_of_not_mem hi tz) _ _]
    simp only [event,h]
  have h := ev_first hg M x' z tb tz s
  rw [e] at h
  simpa only [wt,x',Function.update_self,Function.update_eq_self] using h.symm

/-- A joint test with one part on either side is the product of its parts. -/
theorem avg_product (hg : Acyclic G) (M : Net G)
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (tx : t ∉ X) (zt : t ∉ Z) (xb : Disjoint X B) (za : Disjoint Z A)
    (sx : DSep G X (insert t B ∪ Z) A) (sz : DSep G Z A (insert t B))
    (st : DSep G Z {t} B) (x : State n) :
    avg M t A B x (event (X ∪ Z) x M.joint) =
      marg M.joint (X ∪ {t}) x * marg M.joint Z x := by
  have sxt : DSep G X {t} A := smaller_sep sx Subset.rfl
    (singleton_subset_iff.mpr (mem_union_left _ (mem_insert_self _ _))) (by simp [tx])
  have prod := sumProductLaw hg M (event X x M.joint) (event Z x M.joint) ta tb ab x
  rw [ev_marg _ _ _ _ _ (fun _ _ => rfl),ev_marg _ _ _ _ _ (fun _ _ => rfl),union_empty] at prod
  rw [← prod]
  unfold avg
  refine sum_congr rfl fun z _ => ?_
  rw [ev_product (S := insert t (A ∪ B)) (A := A) (B := insert t B) hg M x z
      (union_insert _ _ _).symm (disjoint_insert_right.mpr ⟨tx,xb⟩) za sx sz,
    ev_first hg M x z ta tx sxt,ev_drop hg M x z tb zt st]
  have f (a b c d e : ℝ) (h₁ : a ≠ 0) (h₂ : b ≠ 0) :
      a * b * c * (d / a * (e / b)) = d * e * c := by
    calc
      _ = (a * (d / a)) * (b * (e / b)) * c := by ring
      _ = _ := by rw [mul_div_cancel₀ _ h₁,mul_div_cancel₀ _ h₂]
  exact f _ _ _ _ _ (massPos M _ _) (massPos M _ _)

theorem boundary_eq3 (hg : Acyclic G) (good : Good G t A B U)
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (xs : X ⊆ U) (zs : Z ⊆ U) (tx : t ∉ X) (zt : t ∉ Z)
    (xb : Disjoint X B) (za : Disjoint Z A)
    (sx : DSep G X (insert t B ∪ Z) A) (sz : DSep G Z A (insert t B))
    (st : DSep G Z {t} B)
    (M : Net (under G {t})) (x : State n) :
    marg M.joint (X ∪ {t}) x * marg M.joint Z x =
      marg M.joint {t} x * marg M.joint (X ∪ Z) x := by
  let N := M.lift (FD.underSub _ _)
  have h := good N x (X ∪ Z) (union_subset xs zs)
  rw [avg_product hg N ta tb ab tx zt xb za sx sz st x] at h
  exact h.trans (congrArg (marg M.joint {t} x * ·)
    (action_sink M (by simp [under]) (by simp [tx,zt]) x))

theorem independent3 (hg : Acyclic G) (good : Good G t A B U)
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (xs : X ⊆ U) (zs : Z ⊆ U) (tx : t ∉ X) (zt : t ∉ Z)
    (xb : Disjoint X B) (za : Disjoint Z A) (xz : Disjoint X Z)
    (sx : DSep G X (insert t B ∪ Z) A) (sz : DSep G Z A (insert t B))
    (st : DSep G Z {t} B) :
    DSep (under G {t}) X (insert t Z) ∅ := by
  have ac := acyclic_subgraph hg (FD.underSub G {t})
  apply complete ac
  intro i hi j hj M
  let x := nil (Fin n)
  have iu := singleton_subset_iff.mpr hi
  have iz := xb.mono_left iu
  have it' : t ∉ ({i} : Finset (Fin n)) := fun h => tx (iu h)
  have q (W : Finset (Fin n)) (hw : W ⊆ Z) :
      marg M.joint ({i} ∪ {t}) x * marg M.joint W x =
        marg M.joint {t} x * marg M.joint ({i} ∪ W) x :=
    boundary_eq3 hg good ta tb ab (iu.trans xs) (hw.trans zs) it' (fun h => zt (hw h)) iz
      (za.mono_left hw)
      (smaller_sep sx iu (union_subset_union Subset.rfl hw)
        (disjoint_union_right.mpr ⟨disjoint_insert_right.mpr ⟨it',iz⟩,xz.mono iu hw⟩))
      (smaller_sep sz hw Subset.rfl (za.mono_left hw))
      (smaller_sep st hw Subset.rfl (disjoint_singleton_right.mpr fun h => zt (hw h))) M x
  have it := q ∅ (empty_subset _)
  rw [FD.total ac,mul_one,union_empty] at it
  rw [cross,insert_empty_eq,insert_empty_eq,sub_eq_zero]
  change marg M.joint (insert i {j}) x * marg M.joint ∅ x =
    marg M.joint {i} x * marg M.joint {j} x
  rw [FD.total ac,mul_one,← singleton_union]
  rcases mem_insert.mp hj with rfl|hj
  · rw [it,mul_comm]
  have p := q {j} (singleton_subset_iff.mpr hj)
  rw [it,mul_assoc] at p
  exact (mul_left_cancel₀ (massPos M _ _) p).symm

/-- A boundary member on the B side is no descendant of the treatment. -/
theorem upstream3 (hg : Acyclic G) (good : Good G t A B U)
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (zs : Z ⊆ U) (zt : t ∉ Z) (za : Disjoint Z A)
    (sz : DSep G Z A (insert t B)) (st : DSep G Z {t} B) {z : Fin n} (hz : z ∈ Z) :
    t ∉ ancestors G {z} := by
  have iu := singleton_subset_iff.mpr hz
  have zt' : t ∉ ({z} : Finset (Fin n)) := fun h => zt (iu h)
  apply no_directed_marginal hg (ne_of_mem_of_not_mem hz zt).symm
  intro M x
  have e := good M x (∅ ∪ {z}) (by simpa using zs hz)
  rw [avg_product hg M ta tb ab (notMem_empty t) zt' (disjoint_empty_left _)
    (za.mono_left iu) (sepEmpty G _ _).symm
    (smaller_sep sz iu Subset.rfl (za.mono_left iu))
    (smaller_sep st iu Subset.rfl (disjoint_singleton_right.mpr zt')) x] at e
  simp only [empty_union] at e
  exact mul_left_cancel₀ (massPos M _ _) e

/-- The classification: in a reduced valid binding A is separated from
B and t without the arrows out of t, and t is no ancestor of B. -/
theorem reduced_sep3 (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hs : S = insert t (A ∪ B)) (hu : U = ancestors G S) (ys : y ∉ S)
    (good : Good G t A B {y})
    (ra : ∀ a ∈ A, ¬ DSep G (insert t B) {a} (A \ {a}))
    (rb : ∀ b ∈ B, ¬ DSep G (insert t A) {b} (B \ {b}))
    (conn : ∀ v ∈ A ∪ B, ¬ DSep G {y} {v} (S.erase v)) :
    DSep (under G {t}) A (insert t B) ∅ ∧ t ∉ ancestors G B := by
  classical
  have su : S ⊆ U := by rw [hu]; exact ancSelf _ _
  have cl : ∀ i ∈ U, G i ⊆ U := by
    rw [hu]; exact fun _ hi _ hj => paClosed _ _ hi hj
  have ts : t ∈ S := by simp [hs]
  have sa : A ⊆ S := by rw [hs]; exact subset_union_left.trans (subset_insert _ _)
  have sb : B ⊆ S := by rw [hs]; exact subset_union_right.trans (subset_insert _ _)
  have hs' : S = insert t (B ∪ A) := by rw [hs,union_comm]
  let T := Front G U y
  let X := Side G S U T A
  let Z := Side G S U T B
  have tu : T ⊆ U := inter_subset_left
  have xu : X ⊆ U := fun _ h => tu (side_mem.mp h).1
  have zu : Z ⊆ U := fun _ h => tu (side_mem.mp h).1
  have hs0 : S = A ∪ insert t B := by rw [hs,union_insert]
  have hs1 : S = B ∪ insert t A := by rw [hs',union_insert]
  have ab0 : Disjoint A (insert t B) := disjoint_insert_right.mpr ⟨ta,ab⟩
  have ab1 : Disjoint B (insert t A) := disjoint_insert_right.mpr ⟨tb,ab.symm⟩
  obtain ⟨H,hgood,sub,eh⟩ := ThreeBlock.good_front hG good (by rw [← hs]; exact su) cl
  have mono (x) (hx : x ∈ T) (nx : x ∉ S) (ha : ∃ a ∈ A, Touch G S U x a)
      (hb : ∃ b ∈ insert t B, Touch G S U x b) : False := by
    obtain ⟨b,hb,e⟩ := hb
    rcases mem_insert.mp hb with rfl|hb
    · exact good_pure_AT hG ta tb ab hs hu hgood eh hx (tu hx) nx ha e
    exact good_pure_AB hG ta tb ab hs hu hgood eh hx (tu hx) nx ha ⟨b,hb,e⟩
  have monoB (x) (hx : x ∈ T) (nx : x ∉ S) (hb : ∃ b ∈ B, Touch G S U x b)
      (ha : ∃ a ∈ insert t A, Touch G S U x a) : False := by
    obtain ⟨a,ha,e⟩ := ha
    rcases mem_insert.mp ha with rfl|ha
    · exact good_pure_BT hG ta tb ab hs hu hgood eh hx (tu hx) nx hb e
    exact good_pure_AB hG ta tb ab hs hu hgood eh hx (tu hx) nx ⟨a,ha,e⟩ hb
  have mx (x) (hx : x ∈ X) (nx : x ∉ S) (b) (hb : b ∈ insert t B) (h : Touch G S U x b) : False :=
    mono x (side_mem.mp hx).1 nx (((side_mem.mp hx).2.resolve_left fun e => nx (sa e)).2) ⟨b,hb,h⟩
  have mz (x) (hx : x ∈ Z) (nx : x ∉ S) (a) (ha : a ∈ insert t A) (h : Touch G S U x a) : False :=
    monoB x (side_mem.mp hx).1 nx (((side_mem.mp hx).2.resolve_left fun e => nx (sb e)).2) ⟨a,ha,h⟩
  obtain ⟨xt,xb⟩ := side_not (G := G) (U := U) (T := T) hs ta ab
  obtain ⟨zt,za⟩ := side_not (G := G) (U := U) (T := T) hs' tb ab.symm
  have xz : Disjoint X Z := by
    refine disjoint_left.mpr fun i hi hz => ?_
    rcases (side_mem.mp hz).2 with h|⟨ns,b,hb,e⟩
    · exact disjoint_left.mp xb hi h
    exact mx i hi ns b (mem_insert_of_mem hb) e
  have sz0 : Z ⊆ Side G S U T (insert t B) := by
    intro i hi
    obtain ⟨it,h|⟨ns,b,hb,e⟩⟩ := side_mem.mp hi
    · exact side_mem.mpr ⟨it,.inl (mem_insert_of_mem h)⟩
    exact side_mem.mpr ⟨it,.inr ⟨ns,b,mem_insert_of_mem hb,e⟩⟩
  have sx := separates_full hs0 su cl eh ab0 tu mono sz0
  have sz : DSep H Z A (insert t B) := by
    have e := separates_full (by rw [hs0,union_comm] : S = insert t B ∪ A)
      su cl eh ab0.symm tu (fun x h n b a => mono x h n a b) (empty_subset _)
    rw [union_empty] at e
    exact smaller_sep e sz0 Subset.rfl za
  have st : DSep H Z {t} B := by
    have e := separates_full hs1 su cl eh ab1 tu monoB (empty_subset _)
    rw [union_empty] at e
    exact smaller_sep e Subset.rfl (singleton_subset_iff.mpr (mem_insert_self _ _))
      (disjoint_singleton_right.mpr zt)
  have hH : Acyclic H := acyclic_subgraph hG sub
  have xT : X ⊆ T := fun _ h => (side_mem.mp h).1
  have zT : Z ⊆ T := fun _ h => (side_mem.mp h).1
  let K := under H {t}
  have indep : DSep K X (insert t Z) ∅ :=
    independent3 hH hgood ta tb ab xT zT xt zt xb za xz sx sz st
  have up (z) (hz : z ∈ Z) : t ∉ ancestors H {z} :=
    upstream3 hH hgood ta tb ab zT zt za sz st hz
  obtain ⟨r,hr⟩ := id hG
  have ca : Covers G S U X A :=
    cover_side su cl ys sa fun a ha => conn a (mem_union_left _ ha)
  have cb : Covers G S U Z B :=
    cover_side su cl ys sb fun b hb => conn b (mem_union_right _ hb)
  let V := ancestors K (X ∪ insert t Z ∪ ∅)
  have tv : t ∈ V := ancSelf _ _ (by simp)
  have uv : U ⊆ V := by
    by_contra no
    obtain ⟨i,hi,ni⟩ := not_subset.mp no
    obtain ⟨a,ha,m⟩ := (U \ V).exists_max_image r ⟨i,mem_sdiff.mpr ⟨hi,ni⟩⟩
    obtain ⟨au,na⟩ := mem_sdiff.mp ha
    have at' : a ≠ t := ne_of_mem_of_not_mem tv na |>.symm
    have sink (c) (cu : c ∈ U) (e : a ∈ G c) : False := by
      have nv : c ∉ V := fun h => na (paClosed K _ h
        (mem_sdiff.mpr ⟨by rw [eh c cu];exact e,by simp [at']⟩))
      exact (not_lt_of_ge (m c (mem_sdiff.mpr ⟨cu,nv⟩))) (hr _ _ e)
    have as : a ∈ S := by
      rw [hu] at au
      obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp au
      rcases p.cases_head with rfl | ⟨k,e,q⟩
      · exact hj
      exact (sink k (by rw [hu]; exact anc_iff_reaches.mpr ⟨j,hj,q⟩) e).elim
    apply na
    apply ancSelf
    rw [hs] at as
    rcases mem_insert.mp as with h|h
    · simp [h]
    apply mem_union_left
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ (sink_side hs0 su cl ab0 ca xu mx h sink (ra _ h))
    · exact mem_union_right _ (mem_insert_of_mem
        (sink_side hs1 su cl ab1 cb zu mz h sink (rb _ h)))
  obtain ⟨P,px,pz,step⟩ := moral_region K indep
  have color0 (c) (hc : c ∈ U) (i) (hi : i ∈ insert c (under G {t} c))
      (j) (hj : j ∈ insert c (under G {t} c)) : P i ↔ P j := by
    have e : under G {t} c = K c := by simp only [K,under,eh _ hc]
    rw [e] at hi hj
    exact ⟨step _ (uv hc) _ hi (notMem_empty _) _ hj (notMem_empty _),
      step _ (uv hc) _ hj (notMem_empty _) _ hi (notMem_empty _)⟩
  have color (c) (hc : c ∈ U) (i) (hi : i ∈ insert c (G c)) (it : i ≠ t)
      (j) (hj : j ∈ insert c (G c)) (jt : j ≠ t) : P i ↔ P j :=
    color0 c hc i (by simpa [under,it] using hi) j (by simpa [under,jt] using hj)
  have onA : ∀ i ∈ A, P i :=
    transport_color ta xu cl ca ts color (fun i h => px i h (notMem_empty _))
  have onB : ∀ i ∈ B, ¬ P i :=
    transport_color tb zu cl cb ts (fun c h i hi ni j hj nj =>
      not_congr (color c h i hi ni j hj nj)) (fun i h => pz i (mem_insert_of_mem h)
      (notMem_empty _))
  constructor
  · apply sep_coloring P
    · exact onA
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact pz _ (mem_insert_self _ _) (notMem_empty _)
      exact onB i hi
    rw [union_empty,← hs0]
    have ss : ancestors (under G {t}) S ⊆ U :=
      anc_subset (fun i hi => (FD.underSub G {t} i).trans (cl _ hi)) su
    exact fun c h i hi _ j hj _ => color0 c (ss h) i hi j hj
  · intro h
    obtain ⟨b,hb,p⟩ := anc_iff_reaches.mp h
    have kg : K.Sub G := fun i => (FD.underSub H {t} i).trans (sub i)
    have keep {c d : Fin n} (q : Reaches G c d) (hd : d ∈ U) : Reaches H c d := by
      induction q with
      | refl => exact .refl
      | @tail i j q e ih => exact (ih (cl j hd e)).tail (by rw [eh j hd]; exact e)
    have bv := uv (su (sb hb))
    obtain ⟨j,hj,q⟩ := anc_iff_reaches.mp bv
    rw [union_empty] at hj
    rcases mem_union.mp hj with hj|hj
    · have all : ∀ i ∈ ancestors K X, P i ∧ i ∈ V := by
        apply back_prop K X (fun i => P i ∧ i ∈ V)
        · exact fun i hi => ⟨px i hi (notMem_empty _),
            ancSelf _ _ (by simp [hi])⟩
        · intro i hi k hk
          exact ⟨step i hi.2 i (mem_insert_self _ _) (notMem_empty _) k
            (mem_insert_of_mem hk) (notMem_empty _) hi.1,paClosed K _ hi.2 hk⟩
      exact onB b hb (all b (anc_iff_reaches.mpr ⟨j,hj,q⟩)).1
    rcases mem_insert.mp hj with rfl|hj
    · exact reaches_asymm_of_ne hG p (ne_of_mem_of_not_mem hb tb) (reaches_sub kg q)
    · apply up j hj
      exact anc_iff_reaches.mpr ⟨j,mem_singleton_self _,
        (keep p (su (sb hb))).trans (reaches_sub (FD.underSub H {t}) q)⟩

/-- Every vertex of a block has a first descendant in S, touched by the block. -/
theorem block_exit (hu : U = ancestors G S) {x c : Fin n}
    (h : Block G S U x c) (hc : c ∈ U) :
    ∃ s ∈ S, Touch G S U x s ∧ Reaches G c s := by
  rw [hu] at hc
  obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp hc
  clear hc
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨k,hk,⟨k,h,mem_insert_self _ _⟩,.refl⟩
  | @head i j e p ih =>
    by_cases is : i ∈ S
    · exact ⟨i,is,⟨i,h,mem_insert_self _ _⟩,.refl⟩
    have ju : j ∈ U := by rw [hu]; exact anc_iff_reaches.mpr ⟨k,hk,p⟩
    obtain ⟨s,hs,ts,q⟩ := ih ((block_edge ju e is).mp h)
    exact ⟨s,hs,ts,q.head e⟩

/-- A block touching only the treatment separates it from B. -/
theorem treatment_sep (hG : Acyclic G) (tb : t ∉ B)
    (hs : S = insert t (A ∪ B)) (hu : U = ancestors G S)
    (nb : t ∉ ancestors G B) {x : Fin n} (xu : x ∈ U)
    (tx : Touch G S U x t) (na : ∀ a ∈ A, ¬ Touch G S U x a)
    (nt : ∀ b ∈ B, ¬ Touch G S U x b) : DSep G {t} B ∅ := by
  have su : S ⊆ U := by rw [hu]; exact ancSelf _ _
  have cl : ∀ i ∈ U, G i ⊆ U := by
    rw [hu]; exact fun _ hi _ hj => paClosed _ _ hi hj
  have ts : t ∈ S := by simp [hs]
  have only (s) (h : s ∈ S) (e : Touch G S U x s) : s = t := by
    rw [hs] at h
    rcases mem_insert.mp h with h|h
    · exact h
    rcases mem_union.mp h with h|h
    · exact (na s h e).elim
    · exact (nt s h e).elim
  have bt : Block G S U x t := by
    obtain ⟨c,hc,e⟩ := tx
    rcases mem_insert.mp e with rfl|e
    · exact hc
    obtain ⟨s,hs',ts',p⟩ := block_exit hu hc (block_in xu cl hc)
    rw [only s hs' ts'] at p
    exact (mem_parent_no_reverse hG e p).elim
  let P (i) := i = t ∨ (i ∉ S ∧ Block G S U x i)
  have ss : ancestors G ({t} ∪ B ∪ ∅) ⊆ U := by
    apply anc_subset cl
    intro i hi
    apply su
    rw [hs]
    simp only [mem_union,mem_singleton,notMem_empty,or_false] at hi
    simp only [mem_insert,mem_union]
    tauto
  have one (c) (hc : c ∈ ancestors G ({t} ∪ B ∪ ∅)) (i) (hi : i ∈ insert c (G c))
      (pi : P i) (j) (hj : j ∈ insert c (G c)) : P j := by
    have cu := ss hc
    have bc : Block G S U x c := by
      rcases pi with rfl|⟨ns,bi⟩
      · rcases mem_insert.mp hi with rfl|e
        · exact bt
        obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp hc
        rw [union_empty] at hk
        rcases mem_union.mp hk with hk|hk
        · obtain rfl := mem_singleton.mp hk
          exact (mem_parent_no_reverse hG e p).elim
        · exact (nb (anc_iff_reaches.mpr ⟨k,hk,p.head e⟩)).elim
      · rcases mem_insert.mp hi with rfl|e
        · exact bi
        exact (block_edge cu e ns).mp bi
    by_cases js : j ∈ S
    · exact .inl (only j js ⟨c,bc,hj⟩)
    refine .inr ⟨js,?_⟩
    rcases mem_insert.mp hj with rfl|e
    · exact bc
    exact (block_edge cu e js).mpr bc
  apply sep_coloring P
  · exact fun i hi => .inl (mem_singleton.mp hi)
  · intro i hi h
    rcases h with rfl|h
    · exact tb hi
    · exact h.1 (by simp [hs,hi])
  exact fun c hc i hi _ j hj _ => ⟨fun h => one c hc i hi h j hj,fun h => one c hc j hj h i hi⟩

/-- Under W_1 the back-door paths from t to y are blocked by B alone. -/
theorem backdoor_B (ty : t ≠ y) (tb : t ∉ B) (yb : y ∉ B)
    (w : DSep G {t} {y} (A ∪ B)) (ta : t ∉ A) (ya : y ∉ A)
    (sep : DSep (under G {t}) A (insert t B) ∅) :
    DSep (under G {t}) {t} {y} B := by
  classical
  obtain ⟨P,pt,py,p⟩ := moral_region G w
  obtain ⟨Q,qa,qb,q⟩ := moral_region (under G {t}) sep
  let K := under G {t}
  let V := ancestors K (A ∪ insert t B ∪ ∅)
  let W := ancestors G ({t} ∪ {y} ∪ (A ∪ B))
  have ks : K.Sub G := FD.underSub _ _
  have av (i) (hi : i ∈ A) : i ∈ V := ancSelf _ _ (by simp [hi])
  have bv (i) (hi : i ∈ B) : i ∈ V := ancSelf _ _ (by simp [hi])
  have tv : t ∈ V := ancSelf _ _ (by simp)
  have fam (c) : insert c (K c) ⊆ insert c (G c) := insert_subset_insert _ (ks c)
  have vw : ancestors K ({t} ∪ {y} ∪ B) ⊆ W := by
    intro i hi
    obtain ⟨k,hk,r⟩ := anc_iff_reaches.mp hi
    refine anc_iff_reaches.mpr ⟨k,?_,reaches_sub ks r⟩
    simp only [mem_union] at hk ⊢
    tauto
  have out (c) (r : Reaches K c y) (nc : c ∉ V) (pc : P c) : False := by
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl => exact py y (mem_singleton_self _) (by simp [ya,yb]) pc
    | @head c d e r ih =>
      have nd : d ∉ V := fun h => nc (paClosed K _ h e)
      refine ih nd ?_
      refine p d (vw (anc_iff_reaches.mpr ⟨y,by simp,r⟩)) c (fam d (mem_insert_of_mem e)) ?_
        d (mem_insert_self _ _) ?_ pc
      · exact fun h => (mem_union.mp h).elim (fun h => nc (av _ h)) (fun h => nc (bv _ h))
      · exact fun h => (mem_union.mp h).elim (fun h => nd (av _ h)) (fun h => nd (bv _ h))
  let L (i) := i ∈ V ∧ ¬ Q i ∧ P i
  have one (c) (hc : c ∈ ancestors K ({t} ∪ {y} ∪ B)) (i) (hi : i ∈ insert c (K c))
      (ib : i ∉ B) (li : L i) (j) (hj : j ∈ insert c (K c)) (jb : j ∉ B) : L j := by
    obtain ⟨iv,nq,pi⟩ := li
    have ni : i ∉ A ∪ B := fun h => (mem_union.mp h).elim
      (fun h => nq (qa i h (notMem_empty _))) ib
    by_cases cv : c ∈ V
    · have jv : j ∈ V := (insert_subset cv (paClosed K _ cv)) hj
      have qj : ¬ Q j := fun h => nq (q c cv j hj (notMem_empty _) i hi (notMem_empty _) h)
      have nj : j ∉ A ∪ B := fun h => (mem_union.mp h).elim
        (fun h => qj (qa j h (notMem_empty _))) jb
      exact ⟨jv,qj,p c (vw hc) i (fam c hi) ni j (fam c hj) nj pi⟩
    exfalso
    have nc : c ∉ A ∪ B := fun h => (mem_union.mp h).elim
      (fun h => cv (av _ h)) (fun h => cv (bv _ h))
    have pc := p c (vw hc) i (fam c hi) ni c (mem_insert_self _ _) nc pi
    obtain ⟨k,hk,r⟩ := anc_iff_reaches.mp hc
    have kv (h : k ∈ V) : False := by
      apply cv
      obtain ⟨m,hm,s⟩ := anc_iff_reaches.mp h
      exact anc_iff_reaches.mpr ⟨m,hm,r.trans s⟩
    rcases mem_union.mp hk with hk|hk
    · rcases mem_union.mp hk with hk|hk
      · exact kv (mem_singleton.mp hk ▸ tv)
      · obtain rfl := mem_singleton.mp hk
        exact out c r cv pc
    · exact kv (bv _ hk)
  apply sep_coloring L
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨tv,qb i (mem_insert_self _ _) (notMem_empty _),
      pt i (mem_singleton_self _) (by simp [ta,tb])⟩
  · intro i hi h
    exact py i hi (by rw [mem_singleton.mp hi]; simp [ya,yb]) h.2.2
  exact fun c hc i hi ni j hj nj => ⟨fun h => one c hc i hi ni h j hj nj,
    fun h => one c hc j hj nj h i hi ni⟩

end
end ThreeBlock

section
open ThreeBlock Forty
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- The classification for the bound roles. -/
theorem reduced_classification (hg : Acyclic G) (hr : Binding R t y)
    (valid : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G R) :
    DSep (under G {t}) (R 2) (insert t (R 3)) ∅ ∧ t ∉ ancestors G (R 3) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := binding_apart hr
  have ys : y ∉ insert t (R 2 ∪ R 3) := by simp [ty.symm,ya,yb]
  refine ThreeBlock.reduced_sep3 hg ta tb ab rfl rfl ys
    (ThreeBlock.good_start hg ta tb ab ys (ThreeBlock.start hg hr valid)) ?_ ?_ ?_
  · intro a ha ds
    refine red 0 a ha ((dropA_iff G hr a).mpr (Or.inr ⟨?_,ds⟩))
    exact smaller_sep ds (singleton_subset_iff.mpr (mem_insert_self _ _)) Subset.rfl
      (by simp [(ne_of_mem_of_not_mem ha ta).symm])
  · intro b hb ds
    exact red 1 b hb ((dropB_iff G hr b).mpr (Or.inl ds))
  · exact fun v hv => reduced_outcome hr red hv

/-- With W_1 the classification is the fifth alternative of C_1. -/
theorem residual_step1 (hg : Acyclic G) (hr : Binding R t y)
    (valid : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G R)
    (hW : W_1.HoldsSets G R) : H n G R := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := binding_apart hr
  obtain ⟨sep,nb⟩ := reduced_classification hg hr valid red
  have ds : DSep G {y} {t} (R 2 ∪ R 3) := by
    simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using hW
  have back := (ThreeBlock.backdoor_B ty tb yb ds.symm ta ya sep).symm
  have cond : DSep G (R 2) (R 3) {t} := by
    apply uncutCond (mem_singleton_self t)
    refine ⟨sepMoveDir sep.1 ?_ Subset.rfl (subset_insert _ _) (empty_subset _),
      sepMoveDir sep.2 ?_ (subset_insert _ _) Subset.rfl (empty_subset _)⟩ <;>
    · ext i
      simp only [mem_union,mem_insert,mem_singleton,notMem_empty]
      tauto
  have c : C_1.HoldsSets G R := by
    simp only [C_1,Crit.HoldsSets]
    right; right; right; right; left
    simpa [Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using
      And.intro nb (And.intro back (And.intro ds cond))
  apply GraphCond.Pruned.base
  right; left
  refine ⟨hW,?_⟩
  rw [regroup_identity]
  apply GraphCond.Pruned.base
  exact .inl c

/-- Without W_1 the treatment is marginally separated from B, which is W_2. -/
theorem residual_step2 (hg : Acyclic G) (hr : Binding R t y)
    (valid : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G R)
    (nw : ¬ W_1.HoldsSets G R) : W_2.HoldsSets G R := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := binding_apart hr
  obtain ⟨sep,nb⟩ := reduced_classification hg hr valid red
  obtain ⟨x,hx,nx,tx,na,nt⟩ := necessary_treatment_component hg hr valid red nw
  have ds : DSep G {t} (R 3) ∅ :=
    ThreeBlock.treatment_sep hg tb rfl rfl nb (mem_inter.mp hx).1 tx na nt
  simpa [W_2,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment] using ds

end

theorem residual : ResidualConclusion := by
  intro n G hg R t y hr hv red w2 _
  classical
  by_cases w1 : W_1.HoldsSets G R
  · exact residual_step1 hg hr hv red w1
  · exact (w2 (residual_step2 hg hr hv red w1)).elim

/-- **Necessity for sets.** -/
theorem necessary : Formula.SetNecessary F H := necessary_of_residual residual

end IdTheory.Discovered.Shape43

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape43.F IdTheory.Discovered.Shape43.H :=
  IdTheory.Discovered.Shape43.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape43.F IdTheory.Discovered.Shape43.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape43.necessary

#print axioms IdTheory.Discovered.Shape43.necessary
