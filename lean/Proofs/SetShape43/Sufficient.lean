import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia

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
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

namespace Aux11


open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) P(y | a, b)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.prob 1 {2, 3}))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {} in G) ∧ ({Y} ⊥ {B} | {A} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {} in G) ∧ ({A} ⊥ {B} | {} in G)) ∨ (({Y} ⊥ {B} | {A} in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T]) ∧ ({Y} ⊥ {T} | {A, B} in G) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (({A} ⊥ {T} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {T} in G[bar T; under A]) ∧ ({Y} ⊥ {T} | {A} in G[bar T,A]) ∧ ¬(A ∈ An(B) in G) ∧ ({Y} ⊥ {A} | {B} in G[under A]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [1] [3] [2]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.dsep ⟨[], [0]⟩ [1] [0] []))) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [1] [0] [3]) (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.dsep ⟨[0], [2]⟩ [1] [2] [0]) (.and (.dsep ⟨[0, 2], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.dsep ⟨[], [2]⟩ [1] [2] [3]))))))))))

/-- When a variable `C` may be removed, from A: (({Y} ⊥ {C} | {A, B} in G) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A} in G))); from B: (({A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2]))), (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3]))]

/-- A step to the effect: (¬(T ∈ An(C) in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({Y} ⊥ {A} | {T, C} in G[bar T; under A]) ∧ ({Y} ⊥ {T} | {A, C} in G[bar A,T]) ∧ (({C} ⊥ {T} | {} in G) ∨ ({Y} ⊥ {C} | {} in G[bar T])) ∧ (((¬(A ∈ An(B) in G) ∧ ¬(A ∈ An(C) in G)) ∧ ({B} ⊥ {C} | {} in G) ∧ ({Y} ⊥ {A} | {B, C} in G[under A])) ∨ ((¬(A ∈ An(T) in G) ∧ ¬(A ∈ An(C) in G)) ∧ ({T} ⊥ {C} | {} in G) ∧ ({T} ⊥ {A, C} | {B} in G) ∧ ({Y} ⊥ {B} | {A, T, C} in G) ∧ ({Y} ⊥ {A} | {T, C} in G[under A])))). -/
def W_1 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 0 4)) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], [2]⟩ [1] [2] [0, 4]) (.and (.dsep ⟨[2, 0], []⟩ [1] [0] [2, 4]) (.and (.or (.dsep ⟨[], []⟩ [4] [0] []) (.dsep ⟨[0], []⟩ [1] [4] [])) (.or (.and (.and (.not (.anc ⟨[], []⟩ 2 3)) (.not (.anc ⟨[], []⟩ 2 4))) (.and (.dsep ⟨[], []⟩ [3] [4] []) (.dsep ⟨[], [2]⟩ [1] [2] [3, 4]))) (.and (.and (.not (.anc ⟨[], []⟩ 2 0)) (.not (.anc ⟨[], []⟩ 2 4))) (.and (.dsep ⟨[], []⟩ [0] [4] []) (.and (.dsep ⟨[], []⟩ [0] [2, 4] [3]) (.and (.dsep ⟨[], []⟩ [1] [3] [2, 0, 4]) (.dsep ⟨[], [2]⟩ [1] [2] [0, 4])))))))))))

/-- Its criterion: true. -/
def C_1 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_1 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to the effect: (¬(T ∈ An(C) in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({T} ⊥ {Y} | {A, C} in G[bar T]) ∧ (({C} ⊥ {T} | {} in G) ∨ ({Y} ⊥ {C} | {} in G[bar T])) ∧ ({T} ⊥ {C} | {} in G) ∧ ({T} ⊥ {A, C} | {B} in G) ∧ ({Y} ⊥ {B} | {A, T, C} in G)). -/
def W_2 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 0 4)) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], []⟩ [0] [1] [2, 4]) (.and (.or (.dsep ⟨[], []⟩ [4] [0] []) (.dsep ⟨[0], []⟩ [1] [4] [])) (.and (.dsep ⟨[], []⟩ [0] [4] []) (.and (.dsep ⟨[], []⟩ [0] [2, 4] [3]) (.dsep ⟨[], []⟩ [1] [3] [2, 0, 4])))))))

/-- Its criterion: true. -/
def C_2 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_2 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.via 0 W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.via 0 W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2)))) D
/-- Iterating an extensive map for the number of vertices reaches a fixed point. -/
theorem closure_fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → Finset ι) (hsub : ∀ U, U ⊆ f U) (S : Finset ι) :
    f (f^[Fintype.card ι] S) = f^[Fintype.card ι] S := by
  let U : ℕ → Finset ι := fun i => f^[i] S
  have step (i : ℕ) : U (i + 1) = f (U i) :=
    Function.iterate_succ_apply' _ _ _
  let N := Fintype.card ι
  change f (U N) = U N
  by_contra h
  have strict (i : ℕ) (hi : i ≤ N) : U i ⊂ U (i + 1) := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨by rw [step]; exact hsub _, ?_⟩
    intro he
    have fixed : f (U i) = U i := (step i).symm.trans he.symm
    have e : U N = U i := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
      rw [hj, Nat.add_comm]
      exact (Function.iterate_add_apply _ _ _ _).trans (Function.iterate_fixed fixed j)
    exact h (e ▸ fixed)
  have lower (i : ℕ) (hi : i ≤ N + 1) : i ≤ (U i).card := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hlt := Finset.card_lt_card (strict i (by omega))
      have hle := ih (by omega)
      omega
  have hle := lower (N + 1) le_rfl
  have hu : (U (N + 1)).card ≤ N := Finset.card_le_univ _
  omega

theorem ancestors_closed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S : Finset ι) : addParents G (ancestors G S) = ancestors G S :=
  closure_fixed (addParents G) (fun _ => subset_union_left) S

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}

theorem paClosed (G : Graph ι) (S : Finset ι)
    {i : ι} (hi : i ∈ ancestors G S) : G i ⊆ ancestors G S := by
  intro j hj
  rw [← ancestors_closed G S]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

theorem ancSelf (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S := by
  suffices ∀ k : ℕ, S ⊆ (addParents G)^[k] S from this _
  intro k
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fun i hi => mem_union_left _ (ih hi)

theorem anc_le {U S : Finset ι} {K : Graph ι} (hs : S ⊆ U)
    (hp : ∀ i ∈ U, K i ⊆ U) : ancestors K S ⊆ U := by
  suffices ∀ n : ℕ, (addParents K)^[n] S ⊆ U from this _
  intro n
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    rcases mem_union.mp hi with h | h
    · exact ih h
    obtain ⟨j,hj,hij⟩ := (mem_filter.mp h).2
    exact hp j (ih hj) hij

/-- Cutting the incoming edges of a set of non-ancestors isolates all of them
in the moral graph on the relevant ancestors. -/
theorem separated_after_cut {X Y : Finset ι}
    (h : ¬ ∃ i ∈ X, i ∈ ancestors G Y) : DSep (bar G X) Y X ∅ := by
  let A := ancestors G Y
  let H := bar G X
  let B := ancestors H (Y ∪ X ∪ ∅)
  have subY : Y ⊆ A := ancSelf G Y
  have sub : B ⊆ A ∪ X := by
    apply anc_le (by rw [union_empty]; exact union_subset_union subY Subset.rfl)
    intro i hi
    by_cases hit : i ∈ X
    · simp [H,bar,hit]
    · have hiA := (mem_union.mp hi).resolve_right hit
      simpa [H,bar,hit] using (paClosed G Y hiA).trans (subset_union_left (s₂ := X))
  have noParent {i t : ι} (ht : t ∈ X) (hi : i ∈ B) : t ∉ H i := by
    by_cases hit : i ∈ X
    · simp [H, bar, hit]
    · have hiA := (mem_union.mp (sub hi)).resolve_right hit
      intro hti
      exact h ⟨t, ht, paClosed G Y hiA (by simpa [H, bar, hit] using hti)⟩
  have noEdge {i t : ι} (ht : t ∈ X) : ¬ moralAdj H B t i := by
    rintro ⟨_, hi, he | he | ⟨c, hc, ht', _⟩⟩
    · simp [H, bar, ht] at he
    · exact noParent ht hi he
    · exact noParent ht hc ht'
  have noEdge' {i t : ι} (ht : t ∈ X) : ¬ moralAdj H B i t := by
    rintro ⟨hi, _, he | he | ⟨c, hc, _, ht'⟩⟩
    · exact noParent ht hi he
    · simp [H, bar, ht] at he
    · exact noParent ht hc ht'
  have dis : Disjoint Y X := disjoint_left.mpr fun i hi ht => h ⟨i, ht, subY hi⟩
  have avoid (k : ℕ) : Disjoint ((addNeighbours H B ∅)^[k] Y) X := by
    induction k with
    | zero => exact dis
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      apply disjoint_left.mpr
      intro t ht hx
      rcases mem_union.mp ht with ht | ht
      · exact disjoint_left.mp ih ht hx
      obtain ⟨_, i, _, he⟩ := (mem_filter.mp ht).2
      exact noEdge' hx he
  have fixed : addNeighbours H B ∅ X = X := by
    apply Subset.antisymm _ subset_union_left
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact hj
    obtain ⟨_, i, hi, he⟩ := (mem_filter.mp hj).2
    exact (noEdge hi he).elim
  constructor
  · simpa only [DSepDir, sdiff_empty] using avoid (Fintype.card ι)
  · simp only [DSepDir, Finset.union_comm X Y, sdiff_empty]
    change Disjoint ((addNeighbours H B ∅)^[Fintype.card ι] X) Y
    rw [Function.iterate_fixed fixed]
    exact dis.symm

/-- In the graph with T cut, conditioning on T preserves a marginal
separation. The only new ancestors can be roots in T, so they cannot
create moral edges between vertices outside T. -/
theorem given_roots_dir {T Y Z : Finset ι}
    (hs : DSepDir (bar G T) Y Z ∅) : DSepDir (bar G T) Y Z T := by
  let K := bar G T
  let A := ancestors K (Y ∪ Z)
  let U := ancestors K (Y ∪ Z ∪ T)
  have sub : U ⊆ A ∪ T := by
    apply anc_le (union_subset_union (ancSelf K (Y ∪ Z)) Subset.rfl)
    intro i hi
    rcases mem_union.mp hi with h | h
    · exact (paClosed K _ h).trans subset_union_left
    · simp [K,bar,h]
  have old {i : ι} (hi : i ∈ U) (ht : i ∉ T) : i ∈ A :=
    (mem_union.mp (sub hi)).resolve_right ht
  have edge {i j : ι} (hi : i ∉ T) (hj : j ∉ T) (e : moralAdj K U i j) :
      moralAdj K A i j := by
    refine ⟨old e.1 hi, old e.2.1 hj, ?_⟩
    rcases e.2.2 with h | h | ⟨c, hc, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hct : c ∉ T := by
        intro h
        simp [K,bar,h] at h1
      exact Or.inr (Or.inr ⟨c, old hc hct, h1, h2⟩)
  have reach (k : ℕ) : (addNeighbours K U T)^[k] (Y \ T) ⊆
      ((addNeighbours K A ∅)^[k] Y) \ T := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with h | h
      · obtain ⟨hj',hjt⟩ := mem_sdiff.mp (ih h)
        exact mem_sdiff.mpr ⟨mem_union_left _ hj',hjt⟩
      obtain ⟨hjt,i,hi,e⟩ := (mem_filter.mp h).2
      obtain ⟨hi',hit⟩ := mem_sdiff.mp (ih hi)
      exact mem_sdiff.mpr ⟨mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _,notMem_empty _,i,hi',edge hit hjt e⟩),hjt⟩
  simp only [DSepDir, union_empty, sdiff_empty] at hs
  exact disjoint_of_subset_left ((reach _).trans sdiff_subset)
    (disjoint_of_subset_right sdiff_subset hs)

variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem off_union_sum {A B : Finset ι} (hab : Disjoint A B)
    (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off (A ∪ B) x, f z = ∑ z ∈ off A x, ∑ w ∈ off B z, f w := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i B hi ih =>
    obtain ⟨hia, hab⟩ := disjoint_insert_right.mp hab
    rw [union_insert, sum_off_insert (by simp [hia, hi]), ih hab]
    simp only [sum_off_insert hi]

theorem off_marg_sum (f : (∀ j, V j) → ℝ) {A B : Finset ι}
    (hab : Disjoint A B) (x : ∀ j, V j) :
    ∑ z ∈ off A x, marg f (A ∪ B) z = marg f B x := by
  induction A using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i A hi ih =>
    obtain ⟨hib, hab⟩ := disjoint_insert_left.mp hab
    have hn : i ∉ A ∪ B := by simp [hi, hib]
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert f hn]
    exact ih hab

/-- A conditional after intervention on X at the current values. -/
noncomputable def q (M : Model G V) (X U W : Finset ι) (x : ∀ j, V j) : ℝ :=
  cond (M.doJoint X x) U W x

/-- Average a function of assignments with a specified weight. -/
noncomputable def avg (A : Finset ι) (p f : (∀ j, V j) → ℝ)
    (x : ∀ j, V j) : ℝ := ∑ z ∈ off A x, p z * f z

variable (M : Model G V) {X Y Z W A B : Finset ι}

theorem q_chain (X A B W : Finset ι) (z : ∀ j, V j) :
    q M X A W z * q M X B (A ∪ W) z = q M X (A ∪ B) W z := by
  unfold q cond
  rw [Finset.union_left_comm B A W, Finset.union_assoc, div_mul_div_comm,
    mul_comm (marg _ W z), mul_div_mul_left _ _ (M.marg_doJoint_pos _ _ _).ne']

theorem off_agree {x z : ∀ j, V j} (hz : z ∈ off A x)
    (hd : Disjoint A B) : ∀ i ∈ B, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_left.mp hd.symm hi)

theorem q_off {x z : ∀ j, V j} (hz : z ∈ off A x)
    (hx : Disjoint A X) (hy : Disjoint A Y) (hw : Disjoint A W) :
    q M X Y W z = q M X Y W x := by
  unfold q
  rw [M.doJoint_congr X (off_agree hz hx)]
  exact cond_congr _ _ _ (off_agree hz (disjoint_union_right.mpr ⟨hy, hw⟩))

theorem sum_q (hx : Disjoint A X) (hy : Disjoint A Y)
    (hw : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, q M X (A ∪ Y) W z = q M X Y W x := by
  unfold q cond
  rw [Finset.union_assoc, ← off_marg_sum (M.doJoint X x)
    (disjoint_union_right.mpr ⟨hy, hw⟩) x, Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [M.doJoint_congr X (off_agree hz hx),
    marg_congr (M.doJoint X x) W (off_agree hz hw)]

theorem avg_total (hx : Disjoint A X) (hy : Disjoint A Y)
    (hw : Disjoint A W) :
    avg A (q M X A W) (q M X Y (A ∪ W)) = q M X Y W := by
  funext x
  unfold avg
  simp only [q_chain]
  exact sum_q M hx hy hw x

theorem avg_uncond (hx : Disjoint A X) (hy : Disjoint A Y) :
    avg A (q M X A ∅) (q M X Y A) = q M X Y ∅ := by
  simpa only [union_empty] using avg_total M hx hy (disjoint_empty_right _)

theorem avg_ignore (hx : Disjoint A X) (hw : Disjoint A W) (hy : Disjoint A Y)
    (hb : Disjoint A B) :
    avg A (q M ∅ A W) (q M X Y B) = q M X Y B := by
  funext x
  have one : ∑ z ∈ off A x, q M ∅ A W z = 1 := by
    have e := sum_q M (X := ∅) (Y := ∅) (disjoint_empty_right _) (disjoint_empty_right _) hw x
    rw [union_empty] at e
    rw [e]
    unfold q cond
    rw [empty_union, div_self (M.marg_doJoint_pos _ _ _).ne']
  calc
    _ = ∑ z ∈ off A x, q M ∅ A W z * q M X Y B x := by
        refine sum_congr rfl fun z hz => ?_
        rw [q_off M hz hx hy hb]
    _ = _ := by rw [← Finset.sum_mul, one, one_mul]

theorem avg_pair (hab : Disjoint A B) (hbw : Disjoint B W)
    (p f : (∀ j, V j) → ℝ) (x : ∀ j, V j) :
    avg A (q M ∅ A W) (avg B p f) x =
      ∑ z ∈ off (A ∪ B) x, q M ∅ A W z * (p z * f z) := by
  unfold avg
  rw [off_union_sum hab]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [q_off M hw (disjoint_empty_right _) hab.symm hbw]

theorem avg_split (hab : Disjoint A B) (hbw : Disjoint B W)
    (f : (∀ j, V j) → ℝ) :
    avg (A ∪ B) (q M ∅ (A ∪ B) W) f =
      avg A (q M ∅ A W) (avg B (q M ∅ B (A ∪ W)) f) := by
  funext x
  rw [avg_pair M hab hbw]
  simp only [← mul_assoc, q_chain, avg]

section
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem obs (hyz : Disjoint Y Z) (hyw : Disjoint Y W)
    (hzw : Disjoint Z W) (h : DSep G Y Z W) :
    q M ∅ Y (Z ∪ W) = q M ∅ Y W := by
  funext x
  exact dc.rule1 G hG M ∅ Y Z W x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hyz hyw hzw (by simpa using h)

theorem obs_empty (hyz : Disjoint Y Z) (h : DSep G Y Z ∅) :
    q M ∅ Y Z = q M ∅ Y ∅ := by
  simpa only [union_empty] using obs M dc hG hyz (disjoint_empty_right _) (disjoint_empty_right _) h

theorem exchange (hyz : Disjoint Y Z) (hyw : Disjoint Y W)
    (hzw : Disjoint Z W) (h : DSep (under G Z) Y Z W) :
    q M ∅ Y (Z ∪ W) = q M Z Y W := by
  funext x
  have e := dc.rule2 G hG M ∅ Y Z W x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hyz hyw hzw (by simpa using h)
  rw [empty_union] at e
  exact e

theorem exchange_empty (hyz : Disjoint Y Z) (h : DSep (under G Z) Y Z ∅) :
    q M ∅ Y Z = q M Z Y ∅ := by
  simpa only [union_empty] using
    exchange M dc hG hyz (disjoint_empty_right _) (disjoint_empty_right _) h

theorem no_effect (hyz : Disjoint Y Z)
    (h : ¬ ∃ i ∈ Z, i ∈ ancestors G Y) : q M Z Y ∅ = q M ∅ Y ∅ := by
  funext x
  have e := dc.rule3 G hG M ∅ Y Z ∅ x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hyz (by simp) (by simp)
    (by simpa using separated_after_cut h)
  rw [empty_union] at e
  exact e

theorem mediate (hxy : Disjoint X Y) (hxz : Disjoint X Z)
    (hyz : Disjoint Y Z) (h₂ : DSep (under (bar G X) Z) Y Z X)
    (h₃ : DSep (bar G (X ∪ Z)) Y X Z) : q M X Y Z = q M Z Y ∅ := by
  funext x
  have hbar : bar (bar G Z) X = bar G (X ∪ Z) := by
    funext i
    by_cases hi : i ∈ X <;> simp [bar, hi]
  have e₂ := dc.rule2 G hG M X Y Z ∅ x x (fun _ _ => rfl)
    hxy hxz (by simp) hyz (by simp) (by simp) (by simpa using h₂)
  have e₃ := dc.rule3 G hG M Z Y X ∅ x x (fun _ _ => rfl)
    hyz.symm hxz.symm (by simp) hxy.symm (by simp) (by simp) (by simpa [hbar] using h₃)
  rw [union_empty, Finset.union_comm X Z] at e₂
  exact e₂.trans e₃

end

variable {T : Finset ι}

/-- The two sums can be taken in either order, since each weight is
constant over the other summed role. -/
noncomputable def value (M : Model G V) (T Y A B : Finset ι) :=
  avg A (q M ∅ A T) (avg B (q M ∅ B ∅) (q M ∅ Y (A ∪ B)))

theorem value_rev (hab : Disjoint A B) (htb : Disjoint T B) :
    value M T Y A B =
      avg B (q M ∅ B ∅) (avg A (q M ∅ A T) (q M ∅ Y (A ∪ B))) := by
  funext x
  unfold value
  rw [avg_pair M hab htb.symm, avg_pair M hab.symm (disjoint_empty_right _),
    Finset.union_comm B A]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem eval_value (R : Fin 4 → Finset ι)
    (hab : Disjoint (R 2) (R 3)) (htb : Disjoint (R 0) (R 3)) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = value M (R 0) (R 1) (R 2) (R 3) x := by
  unfold value
  rw [avg_pair M hab htb.symm]
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_prob,
    SetFormula.eval_mul, biUnion_insert, singleton_biUnion, biUnion_empty, off,
    q, M.doJoint_empty]

theorem base_case (dc : DoCalculus ι V) (hG : Acyclic G)
    (R : Fin 4 → Finset ι) (hd : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hc : C.HoldsSets G R) :
    value M (R 0) (R 1) (R 2) (R 3) = q M (R 0) (R 1) ∅ := by
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hc
  set T := R 0
  set Y := R 1
  set A := R 2
  set B := R 3
  have hty : Disjoint T Y := hd 0 1 (by decide)
  have hta : Disjoint T A := hd 0 2 (by decide)
  have htb : Disjoint T B := hd 0 3 (by decide)
  have hya : Disjoint Y A := hd 1 2 (by decide)
  have hyb : Disjoint Y B := hd 1 3 (by decide)
  have hab : Disjoint A B := hd 2 3 (by decide)
  have ea : Disjoint A (∅ : Finset ι) := disjoint_empty_right _
  have eb : Disjoint B (∅ : Finset ι) := disjoint_empty_right _
  rcases hc with ⟨hnt, hyab⟩ | ⟨hnt, hat, hyba⟩ | ⟨hnt, hat, habs⟩ |
    ⟨hyba, hyta, hyt⟩ | ⟨hnt, hytb, hytab, habt⟩ | ⟨hat, hyat, hyta, hna, hyab⟩
  · rw [value_rev M hab htb, obs M dc hG hya hyb hab hyab,
      avg_ignore M (disjoint_empty_right _) hta.symm hya.symm hab, avg_uncond M eb hyb.symm,
      no_effect M dc hG hty.symm hnt]
  · unfold value
    rw [Finset.union_comm A B, obs M dc hG hyb hya hab.symm hyba,
      avg_ignore M (disjoint_empty_right _) eb hyb.symm hab.symm, obs_empty M dc hG hta.symm hat,
      avg_uncond M ea hya.symm, no_effect M dc hG hty.symm hnt]
  · rw [value_rev M hab htb, obs_empty M dc hG hta.symm hat,
      ← obs_empty M dc hG hab habs, avg_total M ea hya.symm hab,
      avg_uncond M eb hyb.symm, no_effect M dc hG hty.symm hnt]
  · unfold value
    rw [Finset.union_comm A B, obs M dc hG hyb hya hab.symm hyba,
      avg_ignore M (disjoint_empty_right _) eb hyb.symm hab.symm, ← obs M dc hG hty.symm hya hta hyta,
      Finset.union_comm T A, avg_total M ea hya.symm hta.symm,
      exchange_empty M dc hG hty.symm hyt]
  · have h1 := obs M dc hG hty.symm (disjoint_union_right.mpr ⟨hya, hyb⟩)
      (disjoint_union_right.mpr ⟨hta, htb⟩) hytab
    have h2 := obs M dc hG hab hta.symm htb.symm habt
    rw [value_rev M hab htb, ← h1, ← h2, Finset.union_left_comm T A B,
      Finset.union_comm T B, avg_total M ea hya.symm (disjoint_union_right.mpr ⟨hab, hta.symm⟩),
      Finset.union_comm B T, exchange M dc hG hty.symm hyb htb hytb,
      ← no_effect M dc hG htb.symm hnt, avg_uncond M htb.symm hyb.symm]
  · unfold value
    rw [exchange M dc hG hya hyb hab hyab, ← no_effect M dc hG hab.symm hna,
      avg_uncond M hab.symm hyb.symm, ← mediate M dc hG hty hta hya hyat hyta,
      exchange_empty M dc hG hta.symm hat, avg_uncond M hta.symm hya.symm]

/-- After splitting off Z, either the outcome conditional ignores Z or
the conditional weight of Z is precisely the one needed to marginalize it. -/
theorem avg_prune (dc : DoCalculus ι V) (hG : Acyclic G)
    {S : Finset ι} (haz : Disjoint A Z) (hzw : Disjoint Z W)
    (hyz : Disjoint Y Z) (hys : Disjoint Y S) (hzs : Disjoint Z S)
    (h : DSep G Y Z S ∨ q M ∅ Z (A ∪ W) = q M ∅ Z S) :
    avg (A ∪ Z) (q M ∅ (A ∪ Z) W) (q M ∅ Y (Z ∪ S)) =
      avg A (q M ∅ A W) (q M ∅ Y S) := by
  rw [avg_split M haz hzw]
  rcases h with h | h
  · rw [obs M dc hG hyz hys hzs h,
      avg_ignore M (disjoint_empty_right _) (disjoint_union_right.mpr ⟨haz.symm, hzw⟩) hyz.symm hzs]
  · rw [h, avg_total M (disjoint_empty_right _) hyz.symm hzs]

theorem prune_a (dc : DoCalculus ι V) (hG : Acyclic G)
    (hta : Disjoint T A) (htb : Disjoint T B) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A)
    (hzb : Disjoint Z B)
    (h : DSep G Y Z (A ∪ B) ∨ DSep G B Z A ∧ DSep G T Z A) :
    value M T Y (A ∪ Z) B = value M T Y A B := by
  have hs : DSep G Y Z (A ∪ B) ∨ q M ∅ Z (A ∪ T) = q M ∅ Z (A ∪ B) := by
    rcases h with h | ⟨hb, ht⟩
    · exact Or.inl h
    right
    rw [Finset.union_comm A T, Finset.union_comm A B,
      obs M dc hG hzt hza hta ht.symm, obs M dc hG hzb hza hab.symm hb.symm]
  rw [value_rev M (disjoint_union_left.mpr ⟨hab, hzb⟩) htb,
    value_rev M hab htb, Finset.union_assoc, Finset.union_left_comm A Z B,
    avg_prune M dc hG hza.symm hzt hzy.symm
      (disjoint_union_right.mpr ⟨hya, hyb⟩) (disjoint_union_right.mpr ⟨hza, hzb⟩) hs]

theorem prune_b (dc : DoCalculus ι V) (hG : Acyclic G)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (h : DSep G A Z B ∨ DSep G Y Z (A ∪ B)) :
    value M T Y A (B ∪ Z) = value M T Y A B := by
  have hs : DSep G Y Z (A ∪ B) ∨ q M ∅ Z (B ∪ ∅) = q M ∅ Z (A ∪ B) := by
    rcases h with h | h
    · right
      rw [union_empty, obs M dc hG hza hzb hab h.symm]
    · exact Or.inl h
  unfold value
  rw [Finset.union_comm B Z, Finset.union_left_comm A Z B,
    Finset.union_comm Z B,
    avg_prune M dc hG hzb.symm (disjoint_empty_right _) hzy.symm
      (disjoint_union_right.mpr ⟨hya, hyb⟩) (disjoint_union_right.mpr ⟨hza, hzb⟩) hs]

theorem removal (dc : DoCalculus ι V) (hG : Acyclic G)
    (R : Fin 4 → Finset ι) (hd : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (i : Fin 2) (v : ι) (hv : v ∈ R i.succ.succ)
    (hr : (D i).HoldsSets G (isolateRole R i v)) :
    value M (R 0) (R 1) (R 2) (R 3) =
      value M (R 0) (R 1) (remove R i v 2) (remove R i v 3) := by
  have hta := hd 0 2 (by decide)
  have htb := hd 0 3 (by decide)
  have hya := hd 1 2 (by decide)
  have hyb := hd 1 3 (by decide)
  have hab := hd 2 3 (by decide)
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · have hv' : {v} ⊆ R 2 := singleton_subset_iff.mpr hv
    have hs : R 2 \ {v} ⊆ R 2 := sdiff_subset
    simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty] at hr
    have e := prune_a M dc hG (disjoint_of_subset_right hs hta) htb
      (disjoint_of_subset_right hs hya) hyb (disjoint_of_subset_left hs hab)
      (disjoint_of_subset_left hv' hta.symm) (disjoint_of_subset_left hv' hya.symm)
      disjoint_sdiff (disjoint_of_subset_left hv' hab) hr
    rw [sdiff_union_of_subset hv'] at e
    exact e
  · have hv' : {v} ⊆ R 3 := singleton_subset_iff.mpr hv
    have hs : R 3 \ {v} ⊆ R 3 := sdiff_subset
    simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hr
    have e := prune_b M (T := R 0) dc hG hya (disjoint_of_subset_right hs hyb)
      (disjoint_of_subset_right hs hab) (disjoint_of_subset_left hv' hyb.symm)
      (disjoint_of_subset_left hv' hab.symm) disjoint_sdiff hr
    rw [sdiff_union_of_subset hv'] at e
    exact e

end

/-- The removal induction applies to any valid base condition. -/
theorem sufficient_pruned {P : GraphCond 4} (hp : Formula.SetSufficient F P) :
    Formula.SetSufficient F (GraphCond.Pruned P D) := by
  intro dc n G hG R t y hR hc card M x
  induction hc with
  | base R h => exact hp dc n G hG R t y hR h card M x
  | step R i v hv hr _ ih =>
    have sub (j : Fin 4) : remove R i v j ⊆ R j := by
      unfold remove
      by_cases hj : j = i.succ.succ
      · rw [hj, Function.update_self]
        exact sdiff_subset
      · rw [Function.update_of_ne hj]
    have h0 := (by decide : ∀ j : Fin 2, (0 : Fin 4) ≠ j.succ.succ) i
    have h1 := (by decide : ∀ j : Fin 2, (1 : Fin 4) ≠ j.succ.succ) i
    have rt : remove R i v 0 = R 0 := Function.update_of_ne h0 _ _
    have ry : remove R i v 1 = R 1 := Function.update_of_ne h1 _ _
    have hb : Binding (remove R i v) t y :=
      ⟨rt.trans hR.treatment, ry.trans hR.outcome, fun j k hjk =>
        disjoint_of_subset_left (sub j) (disjoint_of_subset_right (sub k) (hR.disjoint j k hjk))⟩
    have e := ih hb
    rw [eval_value M _ (hb.disjoint 2 3 (by decide)) (hb.disjoint 0 3 (by decide)),rt,ry] at e
    rw [eval_value M R (hR.disjoint 2 3 (by decide)) (hR.disjoint 0 3 (by decide)),
      removal M (dc n card) hG R hR.disjoint i v hv hr,e]

/-! The steps to the effect. Z denotes the part split off from role A. -/
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {T Y A B Z : Finset ι}

variable (M : Model G V) (dc : DoCalculus ι V) (hg : Acyclic G)

include dc hg

theorem cut_independent (hty : Disjoint T Y) (htz : Disjoint T Z)
    (hyz : Disjoint Y Z) (hs : DSep (bar G T) Y Z ∅) :
    q M T Y Z = q M T Y ∅ := by
  have h : DSep (bar G T) Y Z T := ⟨given_roots_dir hs.1, given_roots_dir hs.2⟩
  funext x
  simpa only [q, union_empty] using dc.rule1 G hg M T Y Z ∅ x x (fun _ _ => rfl)
    hty htz (by simp) hyz (by simp) (by simp) (by simpa only [union_empty] using h)

/-- Adjust for the split set Z and mediate through A. -/
theorem mediate_given (hty : Disjoint T Y) (hta : Disjoint T A)
    (htz : Disjoint T Z) (hya : Disjoint Y A) (hyz : Disjoint Y Z)
    (haz : Disjoint A Z) (hnt : ¬ ∃ i ∈ T, i ∈ ancestors G Z)
    (h2 : DSep (under (bar G T) A) Y A (T ∪ Z))
    (h3 : DSep (bar G (A ∪ T)) Y T (A ∪ Z)) :
    q M T Y (A ∪ Z) = q M A Y Z := by
  have sub : ancestors (bar G A) Z ⊆ ancestors G Z := by
    apply anc_le (ancSelf G Z)
    intro i hi
    by_cases h : i ∈ A
    · simp [bar,h]
    · simpa [bar,h] using paClosed G Z hi
  have hd : Disjoint T (ancestors (bar G A) Z) :=
    disjoint_left.mpr fun i hi h => hnt ⟨i,hi,sub h⟩
  have hb : bar (bar G A) T = bar G (A ∪ T) := by
    funext i
    by_cases h : i ∈ T <;> simp [bar,h]
  funext x
  have e2 := dc.rule2 G hg M T Y A Z x x (fun _ _ => rfl) hty hta htz hya hyz haz h2
  have e3 := dc.rule3 G hg M A Y T Z x x (fun _ _ => rfl)
    hya.symm hta.symm haz hty.symm hyz htz (by rw [sdiff_eq_self_of_disjoint hd,hb]; exact h3)
  rw [Finset.union_comm T A] at e2
  exact e2.trans e3

/-- If A affects neither B nor Z and B is independent of Z,
the B weight for adjustment given Z is just its marginal. -/
theorem weight_given (hab : Disjoint A B) (haz : Disjoint A Z)
    (hbz : Disjoint B Z) (hnb : ¬ ∃ i ∈ A, i ∈ ancestors G B)
    (hnz : ¬ ∃ i ∈ A, i ∈ ancestors G Z) (h : DSep G B Z ∅) :
    q M A B Z = q M ∅ B ∅ := by
  have sub : ancestors G (Z ∪ B) ⊆ ancestors G Z ∪ ancestors G B := by
    apply anc_le (union_subset_union (ancSelf _ _) (ancSelf _ _))
    intro i hi
    rcases mem_union.mp hi with e | e
    · exact (paClosed G Z e).trans subset_union_left
    · exact (paClosed G B e).trans subset_union_right
  have hn : ¬ ∃ i ∈ A, i ∈ ancestors G (Z ∪ B) := by
    rintro ⟨i,hi,e⟩
    exact (mem_union.mp (sub e)).elim (fun hz => hnz ⟨i,hi,hz⟩)
      (fun hb => hnb ⟨i,hi,hb⟩)
  rw [← obs_empty M dc hg hbz h]
  funext x
  have pos : 0 < q M A Z ∅ x :=
    div_pos (M.marg_doJoint_pos _ _ _) (M.marg_doJoint_pos _ _ _)
  apply mul_left_cancel₀ pos.ne'
  have e := q_chain M A Z B ∅ x
  have e' := q_chain M ∅ Z B ∅ x
  rw [union_empty] at e e'
  rw [e, no_effect M dc hg (disjoint_union_right.mpr ⟨haz,hab⟩).symm hn,
    no_effect M dc hg haz.symm hnz,e']

/-- Expand the outcome conditional over T. The joint separation from
A and Z given B makes its weight P(T | B). Summing over B then gives
the marginal P(T). -/
theorem average_treatment (hty : Disjoint T Y) (hta : Disjoint T A)
    (htb : Disjoint T B) (htz : Disjoint T Z) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (hyz : Disjoint Y Z) (hab : Disjoint A B)
    (hbz : Disjoint B Z)
    (htazb : DSep G T (A ∪ Z) B) (hyb' : DSep G Y B (A ∪ (T ∪ Z))) :
    avg B (q M ∅ B ∅) (q M ∅ Y (A ∪ (B ∪ Z))) =
      avg T (q M ∅ T ∅) (q M ∅ Y (A ∪ (T ∪ Z))) := by
  have ht : q M ∅ T (A ∪ (B ∪ Z)) = q M ∅ T B := by
    rw [Finset.union_comm B Z, ← Finset.union_assoc]
    exact obs M dc hg (disjoint_union_right.mpr ⟨hta,htz⟩) htb
      (disjoint_union_left.mpr ⟨hab,hbz.symm⟩) htazb
  have ey := obs M dc hg hyb
    (disjoint_union_right.mpr ⟨hya,disjoint_union_right.mpr ⟨hty.symm,hyz⟩⟩)
    (disjoint_union_right.mpr ⟨hab.symm,disjoint_union_right.mpr ⟨htb.symm,hbz⟩⟩) hyb'
  have hy : q M ∅ Y (T ∪ (A ∪ (B ∪ Z))) = q M ∅ Y (A ∪ (T ∪ Z)) := by
    rw [Finset.union_left_comm T A,Finset.union_left_comm T B,
      Finset.union_left_comm A B,ey]
  have e := avg_total M (disjoint_empty_right _) hty
    (disjoint_union_right.mpr ⟨hta,disjoint_union_right.mpr ⟨htb,htz⟩⟩)
  rw [ht,hy] at e
  let f := q M ∅ Y (A ∪ (T ∪ Z))
  have swap : avg B (q M ∅ B ∅) (avg T (q M ∅ T B) f) = avg T (q M ∅ T ∅) f := by
    have e1 := avg_split M htb.symm (disjoint_empty_right _) f
    have e2 := avg_split M htb (disjoint_empty_right _) f
    rw [union_empty] at e1 e2
    rw [← e1,Finset.union_comm B T,e2]
    unfold f
    rw [avg_ignore M (disjoint_empty_right _) htb.symm hyb.symm
      (disjoint_union_right.mpr ⟨hab.symm,disjoint_union_right.mpr ⟨htb.symm,hbz⟩⟩)]
  rw [← e,swap]

theorem second_adjust (hty : Disjoint T Y) (hta : Disjoint T A)
    (htb : Disjoint T B) (htz : Disjoint T Z) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (hyz : Disjoint Y Z) (hab : Disjoint A B)
    (haz : Disjoint A Z) (hbz : Disjoint B Z)
    (hnt : ¬ ∃ i ∈ A, i ∈ ancestors G T) (hnz : ¬ ∃ i ∈ A, i ∈ ancestors G Z)
    (htz0 : DSep G T Z ∅) (htazb : DSep G T (A ∪ Z) B)
    (hyb' : DSep G Y B (A ∪ (T ∪ Z))) (hya' : DSep (under G A) Y A (T ∪ Z)) :
    avg B (q M ∅ B ∅) (q M ∅ Y (A ∪ (B ∪ Z))) = q M A Y Z := by
  rw [average_treatment M dc hg hty hta htb htz hya hyb hyz hab hbz htazb hyb']
  rw [exchange M dc hg hya (disjoint_union_right.mpr ⟨hty.symm,hyz⟩)
      (disjoint_union_right.mpr ⟨hta.symm,haz⟩) hya',
    ← weight_given M dc hg hta.symm haz htz hnt hnz htz0, avg_total M hta hty htz]

set_option maxHeartbeats 800000 in
theorem via_case (R : Fin 5 → Finset ι)
    (hty : Disjoint (R 0) (R 1)) (hta : Disjoint (R 0) (R 2))
    (htb : Disjoint (R 0) (R 3)) (htz : Disjoint (R 0) (R 4))
    (hya : Disjoint (R 1) (R 2)) (hyb : Disjoint (R 1) (R 3))
    (hyz : Disjoint (R 1) (R 4)) (hab : Disjoint (R 2) (R 3))
    (haz : Disjoint (R 2) (R 4)) (hbz : Disjoint (R 3) (R 4))
    (hs : W_1.HoldsSets G R) :
    value M (R 0) (R 1) (R 2 ∪ R 4) (R 3) = q M (R 0) (R 1) ∅ := by
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion,
    List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty] at hs
  set T := R 0
  set Y := R 1
  set A := R 2
  set B := R 3
  set Z := R 4
  obtain ⟨hnt,hat,h2,h3,hout,halts⟩ := hs
  have inner : avg B (q M ∅ B ∅) (q M ∅ Y (A ∪ (B ∪ Z))) = q M A Y Z := by
    rcases halts with ⟨⟨hnb,hnz⟩,hbz0,hyab⟩ | ⟨⟨hna,hnz⟩,htz0,htazb,hyb',hya'⟩
    · rw [exchange M dc hg hya (disjoint_union_right.mpr ⟨hyb,hyz⟩)
        (disjoint_union_right.mpr ⟨hab,haz⟩) hyab,
        ← weight_given M dc hg hab haz hbz hnb hnz hbz0, avg_total M hab.symm hyb.symm hbz]
    · exact second_adjust M dc hg hty hta htb htz hya hyb hyz hab haz hbz
          hna hnz htz0 htazb hyb' hya'
  unfold value
  rw [Finset.union_assoc A Z B, Finset.union_comm Z B,inner,
    Finset.union_comm A Z, avg_split M haz.symm hta.symm, Finset.union_comm Z T,
    exchange M dc hg hta.symm haz htz hat,
    ← mediate_given M dc hg hty hta htz hya hyz haz hnt h2 h3,
    avg_total M hta.symm hya.symm haz]
  rcases hout with h | h
  · rw [obs_empty M dc hg htz.symm h, ← no_effect M dc hg htz.symm hnt,
      avg_uncond M htz.symm hyz.symm]
  · rw [cut_independent M dc hg hty htz hyz h,
      avg_ignore M htz.symm htz.symm hyz.symm (disjoint_empty_right _)]

end

/-! In the second step we need separation also from the parents of the
treatment. We use the region reachable from one side in the moral graph. -/
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {X Y Z P : Finset ι}

theorem region (hx : Disjoint X Z) (hy : Disjoint Y Z)
    (h : DSep G X Y Z) :
    ∃ R : Finset ι, X ⊆ R ∧ Disjoint R Y ∧ Disjoint R Z ∧
      R ⊆ ancestors G (X ∪ Y ∪ Z) ∧
      (∀ i ∈ R, ∀ j ∉ Z, moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j → j ∈ R) ∧
      (∀ W : Finset ι, Z ⊆ W → ancestors G (Y ∪ W) ⊆
        (ancestors G (X ∪ Y ∪ Z) \ R) ∪ ancestors G W) := by
  let K := ancestors G (X ∪ Y ∪ Z)
  let f := addNeighbours G K Z
  let R := f^[Fintype.card ι] X
  have hxK : X ⊆ K := (subset_union_left.trans subset_union_left).trans (ancSelf _ _)
  have hyK : Y ⊆ K := (subset_union_right.trans subset_union_left).trans (ancSelf _ _)
  have bounds (k : ℕ) : X ⊆ f^[k] X ∧ f^[k] X ⊆ K ∧ Disjoint (f^[k] X) Z := by
    induction k with
    | zero => exact ⟨Subset.rfl, hxK, hx⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨ih.1.trans subset_union_left, union_subset ih.2.1 ?_,
        disjoint_union_left.mpr ⟨ih.2.2, disjoint_left.mpr ?_⟩⟩
      · intro j hj
        obtain ⟨_, i, _, e⟩ := (mem_filter.mp hj).2
        exact e.2.1
      · exact fun _ hj => (mem_filter.mp hj).2.1
  have hyR : Disjoint R Y := by
    simpa only [DSepDir, sdiff_eq_self_of_disjoint hx, sdiff_eq_self_of_disjoint hy] using h.1
  obtain ⟨hxr,hrk,hrz⟩ := bounds (Fintype.card ι)
  have step (i : ι) (hi : i ∈ R) (j : ι) (hj : j ∉ Z)
      (e : moralAdj G K i j) : j ∈ R := by
    have hf : f R = R := closure_fixed f (fun _ => subset_union_left) X
    rw [← hf]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hj,i,hi,e⟩)
  refine ⟨R,hxr,hyR,hrz,hrk,step,?_⟩
  intro W hzw
  apply anc_le
  · apply union_subset _ ((ancSelf G W).trans subset_union_right)
    intro i hi
    exact mem_union_left _ (mem_sdiff.mpr ⟨hyK hi, disjoint_left.mp hyR.symm hi⟩)
  intro i hi j hj
  rcases mem_union.mp hi with h | h
  · obtain ⟨hik, hir⟩ := mem_sdiff.mp h
    by_cases hiz : i ∈ Z
    · exact mem_union_right _ (paClosed G W (ancSelf G W (hzw hiz)) hj)
    have hjk := paClosed G _ hik hj
    exact mem_union_left _ (mem_sdiff.mpr ⟨hjk,fun hjr =>
      hir (step j hjr i hiz ⟨hjk,hik,Or.inr (Or.inl hj)⟩)⟩)
  · exact mem_union_right _ (paClosed G W h hj)

/-- Separation with no ancestors shared with the conditioning set
implies disjointness from the ancestors of the whole other side. -/
theorem disjoint_anc (hx : Disjoint X Z) (hy : Disjoint Y Z)
    (h : DSep G X Y Z) (ha : Disjoint (ancestors G X) (ancestors G Z)) :
    Disjoint (ancestors G X) (ancestors G (Y ∪ Z)) := by
  obtain ⟨R,hxr,_,_,hrk,step,bound⟩ := region hx hy h
  have sub : ancestors G X ⊆ R := by
    suffices ancestors G X ⊆ R ∩ ancestors G X from this.trans inter_subset_left
    apply anc_le (subset_inter hxr (ancSelf _ _))
    intro i hi j hj
    obtain ⟨hir,hix⟩ := mem_inter.mp hi
    have hjx := paClosed G X hix hj
    exact mem_inter.mpr ⟨step i hir j (fun h => disjoint_left.mp ha hjx (ancSelf G Z h))
      ⟨hrk hir,paClosed G _ (hrk hir) hj,Or.inl hj⟩,hjx⟩
  apply disjoint_left.mpr
  intro i hi hj
  rcases mem_union.mp (bound Z Subset.rfl hj) with e | e
  · exact (mem_sdiff.mp e).2 (sub hi)
  · exact disjoint_left.mp ha hi e

theorem sep_by_region {R : Finset ι}
    (hx : X ⊆ R) (hy : Disjoint R Y)
    (step : ∀ i ∈ R, ∀ j ∉ Z, moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j → j ∈ R) :
    DSep G X Y Z := by
  let K := ancestors G (X ∪ Y ∪ Z)
  let f := addNeighbours G K Z
  have left (k : ℕ) : f^[k] (X \ Z) ⊆ R := by
    induction k with
    | zero => exact sdiff_subset.trans hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      apply union_subset ih
      intro j hj
      obtain ⟨hjz,i,hi,e⟩ := (mem_filter.mp hj).2
      exact step i (ih hi) j hjz e
  have right (k : ℕ) : Disjoint (f^[k] (Y \ Z)) (R ∪ Z) := by
    induction k with
    | zero =>
      exact disjoint_union_right.mpr ⟨disjoint_of_subset_left sdiff_subset hy.symm,sdiff_disjoint⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      apply disjoint_union_left.mpr
      refine ⟨ih,disjoint_left.mpr ?_⟩
      intro j hj h
      obtain ⟨hjz,i,hi,e⟩ := (mem_filter.mp hj).2
      have hi' := disjoint_left.mp ih hi
      have e' : moralAdj G K j i := by
        refine ⟨e.2.1,e.1,?_⟩
        rcases e.2.2 with h | h | ⟨c,hc,hi,hj⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨c,hc,hj,hi⟩)
      exact hi' (mem_union_left _ (step j ((mem_union.mp h).resolve_right hjz)
        i (fun h => hi' (mem_union_right _ h)) e'))
  constructor
  · exact disjoint_of_subset_left (left _) (disjoint_of_subset_right sdiff_subset hy)
  · simp only [DSepDir, Finset.union_comm Y X]
    exact disjoint_of_subset_right ((sdiff_subset.trans hx).trans subset_union_left) (right _)

/-- Enlarging the second side by nodes with no common ancestors with
the first side or the conditioning set preserves the separation. -/
theorem extend_sep (hx : Disjoint X Z) (hy : Disjoint Y Z)
    (h : DSep G X Y Z) (ha : Disjoint (ancestors G (X ∪ Z)) (ancestors G P)) :
    DSep G X (P ∪ Y) Z := by
  obtain ⟨R,hxr,hry,_,hrk,step,bound⟩ := region hx hy h
  let K := ancestors G (X ∪ Y ∪ Z)
  have hrp : Disjoint R (ancestors G P) := by
    apply disjoint_of_subset_left _ ha
    intro i hi
    have hi' := hrk hi
    rw [Finset.union_comm X Y, Finset.union_assoc] at hi'
    exact (mem_union.mp (bound (X ∪ Z) subset_union_right hi')).resolve_left
      (fun e => (mem_sdiff.mp e).2 hi)
  have sub : ancestors G (X ∪ (P ∪ Y) ∪ Z) ⊆ K ∪ ancestors G P := by
    apply anc_le
    · rw [Finset.union_left_comm X P,
        Finset.union_assoc P, Finset.union_comm P]
      exact union_subset_union (ancSelf _ _) (ancSelf _ _)
    intro i hi
    rcases mem_union.mp hi with e | e
    · exact (paClosed G _ e).trans subset_union_left
    · exact (paClosed G _ e).trans subset_union_right
  apply sep_by_region hxr (disjoint_union_right.mpr
    ⟨disjoint_of_subset_right (ancSelf G P) hrp,hry⟩)
  intro i hi j hj e
  apply step i hi j hj
  have old {k : ι} (hk : k ∈ ancestors G (X ∪ (P ∪ Y) ∪ Z)) (hik : i ∈ G k) : k ∈ K :=
    (mem_union.mp (sub hk)).resolve_right (fun hp =>
      disjoint_left.mp hrp hi (paClosed G P hp hik))
  rcases e.2.2 with h | h | ⟨c,hc,hic,hjc⟩
  · exact ⟨hrk hi,paClosed G _ (hrk hi) h,Or.inl h⟩
  · exact ⟨hrk hi,old e.2.1 h,Or.inr (Or.inl h)⟩
  · have hc' := old hc hic
    exact ⟨hrk hi,paClosed G _ hc' hjc,Or.inr (Or.inr ⟨c,hc',hic,hjc⟩)⟩

/-- In the graph with outgoing edges of t removed, t has no common
ancestor with A or Z. After cutting incoming edges instead, every
ancestor of the original parents lies strictly before t and is still
an ancestor of t in the former graph. Thus we can use `extend_sep`. -/
theorem parent_sep {t : ι} {A : Finset ι} (hg : Acyclic G)
    (hta : Disjoint {t} A) (htz : Disjoint {t} Z) (haz : Disjoint A Z)
    (hys : Disjoint Y (A ∪ Z)) (htz0 : DSep G {t} Z ∅)
    (hat : DSep (under G {t}) A {t} Z)
    (hty : DSep (bar G {t}) {t} Y (A ∪ Z)) (hp : P ⊆ G t) :
    DSep (bar G {t}) {t} (P ∪ Y) (A ∪ Z) := by
  let H := under G {t}
  let K := bar G {t}
  have sub (U : Finset ι) : ancestors H U ⊆ ancestors G U := by
    apply anc_le (ancSelf G U)
    exact fun i hi => sdiff_subset.trans (paClosed G U hi)
  have hd : Disjoint (ancestors G {t}) (ancestors G Z) := by
    simpa only [union_empty] using disjoint_anc (disjoint_empty_right _)
      (disjoint_empty_right _) htz0 (by simp)
  have hs : Disjoint (ancestors H {t}) (ancestors H (A ∪ Z)) :=
    disjoint_anc htz haz hat.symm
      (disjoint_of_subset_left (sub _) (disjoint_of_subset_right (sub _) hd))
  have sk : ancestors K ({t} ∪ (A ∪ Z)) ⊆ {t} ∪ ancestors H (A ∪ Z) := by
    apply anc_le (union_subset_union Subset.rfl (ancSelf H _))
    intro i hi j hj
    by_cases hit : i ∈ ({t} : Finset ι)
    · simp [K,bar,hit] at hj
    by_cases hjt : j ∈ ({t} : Finset ι)
    · exact mem_union_left _ hjt
    exact mem_union_right _ (paClosed H _ ((mem_union.mp hi).resolve_left hit)
      (mem_sdiff.mpr ⟨by simpa [K,bar,hit] using hj,hjt⟩))
  obtain ⟨r,hr⟩ := hg
  let U := (ancestors H {t}).filter fun i => r i < r t
  have sp : ancestors K P ⊆ U := by
    apply anc_le
    · intro i hi
      have hri := hr t i (hp hi)
      exact mem_filter.mpr ⟨paClosed H _ (ancSelf H _ (mem_singleton_self t))
        (mem_sdiff.mpr ⟨hp hi,fun h => (ne_of_lt hri) (congrArg r (mem_singleton.mp h))⟩),hri⟩
    intro i hi j hj
    obtain ⟨hi,hri⟩ := mem_filter.mp hi
    have hit : i ≠ t := fun he => (ne_of_lt hri) (congrArg r he)
    have hj' : j ∈ G i := by simpa [K,bar,hit] using hj
    have hrj := lt_trans (hr i j hj') hri
    exact mem_filter.mpr ⟨paClosed H _ hi (mem_sdiff.mpr
      ⟨hj',fun h => (ne_of_lt hrj) (congrArg r (mem_singleton.mp h))⟩),hrj⟩
  apply extend_sep (disjoint_union_right.mpr ⟨hta,htz⟩) hys hty
  apply disjoint_of_subset_left sk
  apply disjoint_of_subset_right sp
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨hanc,hri⟩ := mem_filter.mp hj
  rcases mem_union.mp hi with hi | hi
  · exact (ne_of_lt hri) (congrArg r (mem_singleton.mp hi))
  · exact disjoint_left.mp hs hanc hi
end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) {t : ι} {U S P T Y A Z : Finset ι}

/-- Randomize treatment using a fixed row of its original table. -/
noncomputable def randomized (t : ι) (x : ∀ i, V i) : Model (bar G {t}) V where
  cpt i w := if i = t then M.cpt i x else M.cpt i w
  local_ i w w' e := by
    by_cases h : i = t
    · simp [h]
    · simp only [ite_eq_right h]
      exact M.local_ i w w' (by simpa [bar,h] using e)
  pos i w v := by split <;> exact M.pos _ _ _
  norm i w := by split <;> exact M.norm _ _

theorem randomized_do (t : ι) (x z : ∀ i, V i) :
    (randomized M t x).doJoint {t} z = M.doJoint {t} z := by
  funext w
  unfold Model.doJoint
  split
  · apply prod_congr rfl
    intro i hi
    have hit : i ≠ t := by simpa using (mem_sdiff.mp hi).2
    simp [randomized,hit]
  · rfl

/-- In the randomized model Rule 3 removes the intervention even
when S contains descendants of t, since t is already a root. -/
theorem constant_do (dc : DoCalculus ι V) (hg : Acyclic G)
    (htu : Disjoint {t} U) (hts : Disjoint {t} S) (hus : Disjoint U S)
    (hs : DSep (bar G {t}) {t} U S) {x z : ∀ i, V i} (hz : z ∈ off {t} x) :
    q M {t} U S z = q M {t} U S x := by
  let K := bar G {t}
  let N := randomized M t x
  have hk : Acyclic K := by
    obtain ⟨r,hr⟩ := hg
    refine ⟨r,fun i j hj => hr i j ?_⟩
    by_cases hi : i = t <;> simp [K,bar,hi] at hj
    exact hj
  have cut : bar K ({t} \ ancestors K S) = K := by
    funext i
    by_cases hi : i = t <;> simp [K,bar,hi]
  have eq : q M {t} U S = q N ∅ U S := by
    funext w
    have e := dc.rule3 K hk N ∅ U {t} S w w (fun _ _ => rfl)
      (by simp) (by simp) (by simp) htu.symm hus hts (by
        rw [bar_empty,cut,empty_union]
        exact hs.symm)
    rw [empty_union,show N.doJoint {t} w = M.doJoint {t} w from randomized_do M t x w] at e
    exact e
  rw [eq]
  exact q_off N hz (disjoint_empty_right _) htu hts

/-- If the parents of t have specified values, its original table
can be factored out of the observational marginal. -/
theorem factor_table (hg : Acyclic G) (hp : G t ⊆ U) (x : ∀ i, V i) :
    q M ∅ ({t} ∪ U) ∅ x = M.cpt t x (x t) * q M {t} U ∅ x := by
  unfold q cond
  rw [union_empty,union_empty,M.doJoint_empty, ← mul_div_assoc]
  have total : marg M.joint ∅ x = marg (M.doJoint {t} x) ∅ x := by
    rw [← M.doJoint_empty x,marg_empty,marg_empty]
    exact (M.sum_doJoint hg ∅ x).trans (M.sum_doJoint hg {t} x).symm
  rw [total]
  congr 1
  unfold marg
  rw [sum_filter,sum_filter,mul_sum]
  apply sum_congr rfl
  intro w _
  by_cases hu : ∀ i ∈ U, w i = x i
  · by_cases ht : w t = x t
    · have e : ∀ i ∈ {t} ∪ U, w i = x i := by
        intro i hi
        rcases mem_union.mp hi with h | h
        · rwa [mem_singleton.mp h]
        · exact hu i h
      rw [ite_eq_left e,ite_eq_left hu,Model.doJoint,ite_eq_left (by simpa using ht)]
      have row := M.local_ t w x (fun i hi => hu i (hp hi))
      rw [← row,← ht,sdiff_singleton_eq_erase]
      exact (mul_prod_erase _ (fun i => M.cpt i w (w i)) (mem_univ t)).symm
    · have hn : ¬ ∀ i ∈ {t} ∪ U, w i = x i :=
        fun h => ht (h t (mem_union_left _ (mem_singleton_self t)))
      rw [ite_eq_right hn,ite_eq_left hu,Model.doJoint,ite_eq_right (by simpa using ht),mul_zero]
  · have hn : ¬ ∀ i ∈ {t} ∪ U, w i = x i :=
      fun h => hu (fun i hi => h i (mem_union_right _ hi))
    rw [ite_eq_right hn,ite_eq_right hu,mul_zero]

theorem chain0 (X U W : Finset ι) (x : ∀ i, V i) :
    q M X U ∅ x * q M X W U x = q M X (U ∪ W) ∅ x := by
  simpa only [union_empty] using q_chain M X U W ∅ x

theorem table_weight (hg : Acyclic G) (hp : G t ⊆ S ∪ U)
    (he : q M ∅ S {t} = q M {t} S ∅) (x : ∀ i, V i) :
    q M ∅ {t} ∅ x * q M ∅ U ({t} ∪ S) x = M.cpt t x (x t) * q M {t} U S x := by
  have pos : 0 < q M ∅ S {t} x :=
    div_pos (M.marg_doJoint_pos _ _ _) (M.marg_doJoint_pos _ _ _)
  apply mul_left_cancel₀ pos.ne'
  rw [mul_left_comm,Finset.union_comm {t} S,q_chain,chain0,
    factor_table M hg hp,mul_left_comm _ (M.cpt t x (x t)),he,chain0]

/-- Averaging the observational conditional over the treatment restores
the interventional conditional when U includes the remaining parents. -/
theorem recover_joint (dc : DoCalculus ι V) (hg : Acyclic G)
    (htu : Disjoint {t} U) (hts : Disjoint {t} S) (hus : Disjoint U S)
    (hs : DSep (bar G {t}) {t} U S) (hp : G t ⊆ S ∪ U)
    (he : q M ∅ S {t} = q M {t} S ∅) :
    avg {t} (q M ∅ {t} ∅) (q M ∅ U ({t} ∪ S)) = q M {t} U S := by
  have htp : Disjoint {t} (G t) :=
    disjoint_of_subset_right hp (disjoint_union_right.mpr ⟨hts,htu⟩)
  funext x
  calc
    _ = ∑ w ∈ off {t} x, M.cpt t x (w t) * q M {t} U S x := by
      apply sum_congr rfl
      intro w hw
      rw [table_weight M hg hp he,constant_do M dc hg htu hts hus hs hw,
        M.local_ t w x (off_agree hw htp)]
    _ = _ := by
      rw [← sum_mul]
      have one : ∑ w ∈ off {t} x, M.cpt t x (w t) = 1 := by
        simpa only [off_empty,sum_singleton,Function.update_self,M.norm,
          LawfulSingleton.insert_empty_eq] using
          sum_off_insert (notMem_empty t) x (fun w => M.cpt t x (w t))
      rw [one,one_mul]

theorem sum_parents (htp : Disjoint T P) (hpy : Disjoint P Y)
    (hps : Disjoint P S)
    (eq : avg T (q M ∅ T ∅) (q M ∅ (P ∪ Y) (T ∪ S)) = q M T (P ∪ Y) S) :
    avg T (q M ∅ T ∅) (q M ∅ Y (T ∪ S)) = q M T Y S := by
  funext x
  rw [← sum_q M htp.symm hpy hps x, ← eq]
  unfold avg
  rw [← off_union_sum htp.symm,Finset.union_comm P T,off_union_sum htp]
  apply sum_congr rfl
  intro w _
  rw [← sum_q M (disjoint_empty_right _) hpy
    (disjoint_union_right.mpr ⟨htp.symm,hps⟩) w,mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [q_off M hu (disjoint_empty_right _) htp.symm (disjoint_empty_right _)]

/-- Combine the two observational weights as the joint distribution of
the whole first role under intervention on T. -/
theorem joint_weight (dc : DoCalculus ι V) (hg : Acyclic G)
    (hta : Disjoint T A) (htz : Disjoint T Z) (haz : Disjoint A Z)
    (hnt : ¬ ∃ i ∈ T, i ∈ ancestors G Z) (hat : DSep (under G T) A T Z)
    (htz0 : DSep G T Z ∅) : q M ∅ (A ∪ Z) T = q M T (A ∪ Z) ∅ := by
  funext x
  rw [Finset.union_comm A Z, ← q_chain M ∅ Z A T, ← chain0 M T Z A,
    Finset.union_comm Z T, exchange M dc hg hta.symm haz htz hat,
    obs_empty M dc hg htz.symm htz0.symm, no_effect M dc hg htz.symm hnt]

/-- Include each parent of t missing from the outcome and conditioning
sets. This makes the treatment table available in each summand. After
averaging over t we can marginalize the extra parents again. -/
theorem recover_outcome (dc : DoCalculus ι V) (hg : Acyclic G)
    (hty : Disjoint {t} Y) (hta : Disjoint {t} A) (htz : Disjoint {t} Z)
    (hys : Disjoint Y (A ∪ Z)) (haz : Disjoint A Z)
    (hat : DSep (under G {t}) A {t} Z) (htz0 : DSep G {t} Z ∅)
    (hs : DSep (bar G {t}) {t} Y (A ∪ Z))
    (he : q M ∅ (A ∪ Z) {t} = q M {t} (A ∪ Z) ∅) :
    avg {t} (q M ∅ {t} ∅) (q M ∅ Y ({t} ∪ (A ∪ Z))) = q M {t} Y (A ∪ Z) := by
  let P := G t \ (Y ∪ (A ∪ Z))
  have hp : P ⊆ G t := sdiff_subset
  have htp : Disjoint {t} P := by
    obtain ⟨r,hr⟩ := hg
    exact disjoint_singleton_left.mpr (fun ht => lt_irrefl _ (hr t t (hp ht)))
  have dp : Disjoint P (Y ∪ (A ∪ Z)) := sdiff_disjoint
  obtain ⟨hpy,hps⟩ := disjoint_union_right.mp dp
  have cover : G t ⊆ (A ∪ Z) ∪ (P ∪ Y) := by
    intro i hi
    by_cases h : i ∈ Y ∪ (A ∪ Z)
    · rcases mem_union.mp h with h | h
      · exact mem_union_right _ (mem_union_right _ h)
      · exact mem_union_left _ h
    · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩))
  exact sum_parents M htp hpy hps (recover_joint M dc hg
    (disjoint_union_right.mpr ⟨htp,hty⟩) (disjoint_union_right.mpr ⟨hta,htz⟩)
    (disjoint_union_left.mpr ⟨hps,hys⟩) (parent_sep hg hta htz haz hys htz0 hat hs hp)
    cover he)

set_option maxHeartbeats 800000 in
theorem via_second (M : Model G V) (dc : DoCalculus ι V) (hg : Acyclic G)
    (R : Fin 5 → Finset ι)
    (hty : Disjoint (R 0) (R 1)) (hta : Disjoint (R 0) (R 2))
    (htb : Disjoint (R 0) (R 3)) (htz : Disjoint (R 0) (R 4))
    (hya : Disjoint (R 1) (R 2)) (hyb : Disjoint (R 1) (R 3))
    (hyz : Disjoint (R 1) (R 4)) (hab : Disjoint (R 2) (R 3))
    (haz : Disjoint (R 2) (R 4)) (hbz : Disjoint (R 3) (R 4))
    {t : ι} (ht : R 0 = {t}) (hs : W_2.HoldsSets G R) :
    value M (R 0) (R 1) (R 2 ∪ R 4) (R 3) = q M (R 0) (R 1) ∅ := by
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion,
    List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty] at hs
  set T := R 0
  set Y := R 1
  set A := R 2
  set B := R 3
  set Z := R 4

  obtain ⟨hnt,hat,hs,_,htz0,htazb,hyb'⟩ := hs
  have hys := disjoint_union_right.mpr ⟨hya,hyz⟩
  have he := joint_weight M dc hg hta htz haz hnt hat htz0
  have inner : avg T (q M ∅ T ∅) (q M ∅ Y (T ∪ (A ∪ Z))) = q M T Y (A ∪ Z) := by
    rw [ht] at hty hta htz hat htz0 hs he ⊢
    exact recover_outcome M dc hg hty hta htz hys haz hat htz0 hs he
  unfold value
  rw [Finset.union_assoc A Z B,Finset.union_comm Z B,
    average_treatment M dc hg hty hta htb htz hya hyb hyz hab hbz htazb hyb',
    Finset.union_left_comm A T Z,inner,he,
    avg_uncond M (disjoint_union_left.mpr ⟨hta.symm,htz.symm⟩) hys.symm]

end

theorem sufficient : Formula.SetSufficient F H := by
  apply sufficient_pruned
  intro hdo n G hG R t y hR h card M x
  let dc := hdo n card
  have hd := hR.disjoint
  rw [eval_value M R (hd 2 3 (by decide)) (hd 0 3 (by decide))]
  suffices value M (R 0) (R 1) (R 2) (R 3) = q M (R 0) (R 1) ∅ by
    rw [this,hR.treatment,hR.outcome,M.effect_eq_cond hG]
    rfl
  have via (S : Finset (Fin n)) (hS : S ⊆ R 2)
      (hs : W_1.HoldsSets G (isolateSet R 0 S) ∨ W_2.HoldsSets G (isolateSet R 0 S)) :
      value M (R 0) (R 1) (R 2) (R 3) = q M (R 0) (R 1) ∅ := by
    have sub : R 2 \ S ⊆ R 2 := sdiff_subset
    have ht := hd 0 2 (by decide)
    have hy := hd 1 2 (by decide)
    have hb := hd 3 2 (by decide)
    have e : value M (R 0) (R 1) (R 2 \ S ∪ S) (R 3) = q M (R 0) (R 1) ∅ := by
      rcases hs with hs | hs
      · exact via_case M dc hG (isolateSet R 0 S)
          (hd 0 1 (by decide)) (disjoint_of_subset_right sub ht)
          (hd 0 3 (by decide)) (disjoint_of_subset_right hS ht)
          (disjoint_of_subset_right sub hy) (hd 1 3 (by decide))
          (disjoint_of_subset_right hS hy) (disjoint_of_subset_left sub hb.symm)
          sdiff_disjoint (disjoint_of_subset_right hS hb) hs
      · exact via_second M dc hG (isolateSet R 0 S)
          (hd 0 1 (by decide)) (disjoint_of_subset_right sub ht)
          (hd 0 3 (by decide)) (disjoint_of_subset_right hS ht)
          (disjoint_of_subset_right sub hy) (hd 1 3 (by decide))
          (disjoint_of_subset_right hS hy) (disjoint_of_subset_left sub hb.symm)
          sdiff_disjoint (disjoint_of_subset_right hS hb) hR.treatment hs
    rwa [sdiff_union_of_subset hS] at e
  rcases h with h | ⟨S,hS,hs,_⟩ | ⟨S,hS,hs,_⟩
  · exact base_case M dc hG R hd h
  · exact via S hS (Or.inl hs)
  · exact via S hS (Or.inr hs)



end Aux11

namespace Aux40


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
-- The auxiliary shape and its proof for sets, adapted from SetShape18.
-- Its conditions here carry the prefix of the first step.
def F18 : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {3}) (.prob 1 {0, 2, 3}))))))
section GraphLemmas
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G H : Graph ι} {t y : ι} {X D : Finset ι}

-- Iteration of an expanding operation reaches a fixed point in at most
-- as many steps as there are vertices.
theorem iter_closed (f : Finset ι → Finset ι) (hf : ∀ S, S ⊆ f S)
    (S : Finset ι) : f (f^[Fintype.card ι] S) ⊆ f^[Fintype.card ι] S := by
  suffices h : ∀ n : ℕ, ∀ U : Finset ι, Fintype.card ι ≤ n + U.card →
      f (f^[n] U) ⊆ f^[n] U from h _ S (by omega)
  intro n
  induction n with
  | zero =>
    intro U h
    change f U ⊆ U
    by_contra he
    have := card_lt_card (show U ⊂ f U from ⟨hf U, he⟩)
    have := card_le_univ (f U)
    omega
  | succ n ih =>
    intro U h
    rw [Function.iterate_succ_apply]
    by_cases he : f U ⊆ U
    · have eq := Subset.antisymm he (hf U)
      rw [eq, Function.iterate_fixed eq]
      exact he
    · have := card_lt_card (show U ⊂ f U from ⟨hf U, he⟩)
      exact ih (f U) (by omega)

omit [Fintype ι] [DecidableEq ι] in
theorem iter_start (f : Finset ι → Finset ι) (hf : ∀ S, S ⊆ f S)
    (S : Finset ι) (n : ℕ) : S ⊆ f^[n] S := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Subset.trans ih (hf _)

theorem anc_start (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S :=
  iter_start (addParents G) (fun _ => subset_union_left) S _

theorem anc_par {i j : ι} (hi : i ∈ ancestors G X) (hj : j ∈ G i) :
    j ∈ ancestors G X :=
  iter_closed (addParents G) (fun _ => subset_union_left) X
    (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩))

theorem anc_ind {P : ι → Prop} (start : ∀ i ∈ X, P i)
    (step : ∀ i j, P i → j ∈ G i → P j) {k : ι} (hk : k ∈ ancestors G X) :
    P k := by
  unfold ancestors at hk
  generalize Fintype.card ι = n at hk
  induction n generalizing k with
  | zero => exact start k hk
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hk
    rcases mem_union.mp hk with h | h
    · exact ih h
    obtain ⟨i, hi, hp⟩ := (mem_filter.mp h).2
    exact step i k (ih hi) hp

theorem anc_sub (h : H.Sub G) (S : Finset ι) :
    ancestors H S ⊆ ancestors G S := by
  intro i hi
  exact anc_ind (P := fun j => j ∈ ancestors G S) (fun _ hj => anc_start G _ hj)
    (fun j _ hj hp => anc_par hj (h j hp)) hi

omit [Fintype ι] in
theorem bar_sub (G : Graph ι) (S : Finset ι) : (bar G S).Sub G := by
  intro i
  unfold bar
  split <;> simp

def reached (G : Graph ι) (A D S : Finset ι) :=
  (addNeighbours G A D)^[Fintype.card ι] (S \ D)

theorem reach_start {A S : Finset ι} {i : ι} (h : i ∈ S) (hd : i ∉ D) :
    i ∈ reached G A D S :=
  iter_start (addNeighbours G A D) (fun _ => subset_union_left) (S \ D)
    (Fintype.card ι) (mem_sdiff.mpr ⟨h, hd⟩)

theorem reach_step {A S : Finset ι} {i j : ι} (h : i ∈ reached G A D S)
    (hd : j ∉ D) (he : moralAdj G A i j) : j ∈ reached G A D S := by
  apply iter_closed (addNeighbours G A D) (fun _ => subset_union_left) (S \ D)
  unfold addNeighbours
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ j, hd, i, h, he⟩)

theorem reach_ind {A S : Finset ι} {P : ι → Prop}
    (start : ∀ i ∈ S, i ∉ D → P i)
    (step : ∀ i j, P i → j ∉ D → moralAdj G A i j → P j)
    {k : ι} (hk : k ∈ reached G A D S) : P k := by
  unfold reached at hk
  generalize Fintype.card ι = n at hk
  induction n generalizing k with
  | zero =>
    change k ∈ S \ D at hk
    exact start k (mem_sdiff.mp hk).1 (mem_sdiff.mp hk).2
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hk
    unfold addNeighbours at hk
    rcases mem_union.mp hk with h | h
    · exact ih h
    obtain ⟨hd, i, hi, he⟩ := (mem_filter.mp h).2
    exact step i k (ih hi) hd he

omit [Fintype ι] [DecidableEq ι] in
theorem iterate_subset {f g : Finset ι → Finset ι}
    (h : ∀ U V, U ⊆ V → f U ⊆ g V) {U V : Finset ι} (hUV : U ⊆ V) (k : ℕ) :
    (f^[k]) U ⊆ (g^[k]) V := by
  induction k with
  | zero => exact hUV
  | succ k ih =>
    simpa only [Function.iterate_succ_apply'] using h _ _ ih

theorem addParents_subset {G H : Graph ι} (hGH : G.Sub H)
    {U V : Finset ι} (hUV : U ⊆ V) : addParents G U ⊆ addParents H V := by
  intro i hi
  simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hi ⊢
  rcases hi with hi | ⟨j, hj, hij⟩
  · exact Or.inl (hUV hi)
  · exact Or.inr ⟨j, hUV hj, hGH j hij⟩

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

theorem dsep_bar_of_dsep {G : Graph ι} {X Y Z : Finset ι}
    (h : DSep G X Y Z) (S : Finset ι) : DSep (bar G S) X Y Z :=
  dsep_restrict (bar_sub G S) Subset.rfl Subset.rfl Subset.rfl Subset.rfl h


-- In the ancestral moral graph, cutting the incoming edges of Z
-- isolates each of its members if none is ancestral to U or K.
theorem isolated {Z U K : Finset ι}
    (hu : Disjoint Z (ancestors G U)) (hk : Disjoint Z (ancestors G K)) :
    DSep (bar G Z) U Z K := by
  let J := bar G Z
  let A := ancestors J (U ∪ Z ∪ K)
  have root {i} (hi : i ∈ Z) : J i = ∅ := by simp [J, bar, hi]
  have noc {c} (hc : c ∈ A) {i} (hi : i ∈ Z) : i ∉ J c := by
    have part : c ∈ Z ∨ c ∈ ancestors G U ∨ c ∈ ancestors G K := by
      refine anc_ind (G := J) (X := U ∪ Z ∪ K)
        (P := fun v => v ∈ Z ∨ v ∈ ancestors G U ∨ v ∈ ancestors G K) ?_ ?_ hc
      · intro v hv
        rcases mem_union.mp hv with h | h
        · rcases mem_union.mp h with h | h
          · exact .inr (.inl (anc_start G _ h))
          · exact .inl h
        · exact .inr (.inr (anc_start G _ h))
      · rintro v w (hv | hv | hv) hp
        · rw [root hv] at hp
          exact (notMem_empty w hp).elim
        · exact .inr (.inl (anc_par hv (bar_sub G Z v hp)))
        · exact .inr (.inr (anc_par hv (bar_sub G Z v hp)))
    intro he
    rcases part with h | h | h
    · rw [root h] at he
      exact notMem_empty _ he
    · exact disjoint_left.mp hu hi (anc_par h (bar_sub G Z c he))
    · exact disjoint_left.mp hk hi (anc_par h (bar_sub G Z c he))
  have left {i j} (h : moralAdj J A i j) : i ∉ Z := by
    rintro hi
    rcases h with ⟨_, hj, hp | hp | ⟨c, hc, hp, _⟩⟩
    · rw [root hi] at hp
      exact notMem_empty _ hp
    · exact noc hj hi hp
    · exact noc hc hi hp
  have right {i j} (h : moralAdj J A i j) : j ∉ Z := by
    rintro hj
    rcases h with ⟨hi, _, hp | hp | ⟨c, hc, _, hp⟩⟩
    · exact noc hi hj hp
    · rw [root hj] at hp
      exact notMem_empty _ hp
    · exact noc hc hj hp
  constructor
  · change Disjoint (reached J A K U) (Z \ K)
    apply disjoint_left.mpr
    intro k hr hm
    exact reach_ind (P := fun v => v ∉ Z)
      (fun _ hv _ hz => disjoint_left.mp hu hz (anc_start G _ hv))
      (fun _ _ _ _ he => right he) hr (mem_sdiff.mp hm).1
  · unfold DSepDir
    rw [union_comm Z U]
    change Disjoint (reached J A K Z) (U \ K)
    apply disjoint_left.mpr
    intro k hr hm
    have hz : k ∈ Z := reach_ind (P := fun v => v ∈ Z)
      (fun _ hv _ => hv) (fun _ _ hv _ he => (left he hv).elim) hr
    exact disjoint_left.mp hu hz (anc_start G _ (mem_sdiff.mp hm).1)

theorem dsep_bar_of_not_ancestor {U : Finset ι}
    (h : t ∉ ancestors G U) : DSep (bar G {t}) U {t} ∅ :=
  isolated (disjoint_singleton_left.mpr h) (by simp)

theorem through {A : Finset ι} (hta : t ∉ A)
    (h : t ∉ ancestors (under G A) {y}) :
    t ∉ ancestors (bar G A) {y} := by
  intro ht
  have aux : t ∈ A ∨ t ∈ ancestors (under G A) {y} := by
    refine anc_ind (P := fun i => i ∈ A ∨ i ∈ ancestors (under G A) {y}) ?_ ?_ ht
    · exact fun _ hi => Or.inr (anc_start _ _ hi)
    · intro i j hi hj
      by_cases e : j ∈ A
      · exact Or.inl e
      rcases hi with hi | hi
      · simp [bar, hi] at hj
      · exact Or.inr (anc_par hi (mem_sdiff.mpr ⟨bar_sub G A i hj, e⟩))
  exact aux.elim hta h

theorem bar_aux (hx : t ∉ X) (hd : t ∉ ancestors G D) :
    t ∉ ancestors (bar G X) (X ∪ D) := by
  intro ht
  have aux : t ∈ X ∨ t ∈ ancestors G D := by
    refine anc_ind (P := fun i => i ∈ X ∨ i ∈ ancestors G D) ?_ ?_ ht
    · intro i hi
      exact (mem_union.mp hi).imp_right (fun e => anc_start G D e)
    · intro i j hi hj
      rcases hi with hi | hi
      · simp [bar, hi] at hj
      · exact Or.inr (anc_par hi (bar_sub G X i hj))
  exact aux.elim hx hd

theorem drop_sep (hx : t ∉ X) (hy : t ∉ ancestors (bar G X) {y})
    (hd : t ∉ ancestors G D) :
    DSep (bar (bar G X) ({t} \ ancestors (bar G X) D)) {y} {t} (X ∪ D) := by
  have noD : t ∉ ancestors (bar G X) D := fun e => hd (anc_sub (bar_sub G X) D e)
  rw [sdiff_eq_self_of_disjoint (disjoint_singleton_left.mpr noD)]
  exact isolated (disjoint_singleton_left.mpr hy)
    (disjoint_singleton_left.mpr (bar_aux hx hd))

-- Follow parents of T. Each ancestor is either ancestral to the controls,
-- or reachable from T without crossing a control in the moral graph.
theorem no_reverse {S : Finset ι} (ht : t ∉ D) (hS : Disjoint S (ancestors G D))
    (hs : DSep (under G {t}) {t} S D) : Disjoint S (ancestors G {t}) := by
  let H := under G {t}
  let A := ancestors H ({t} ∪ S ∪ D)
  let R := reached H A D {t}
  have base : t ∈ A ∧ t ∈ R :=
    ⟨anc_start H _ (by simp), reach_start (mem_singleton_self t) ht⟩
  apply disjoint_left.mpr
  intro a has han
  have ha := disjoint_left.mp hS has
  have part : a ∈ ancestors G D ∨ (a ∈ A ∧ a ∈ R) := by
    refine anc_ind (P := fun i => i ∈ ancestors G D ∨ (i ∈ A ∧ i ∈ R)) ?_ ?_ han
    · intro i hi
      rw [mem_singleton.mp hi]
      exact Or.inr base
    · intro i j hi hj
      rcases hi with hi | ⟨hi, hr⟩
      · exact Or.inl (anc_par hi hj)
      by_cases jt : j = t
      · rw [jt]
        exact Or.inr base
      by_cases jd : j ∈ D
      · exact Or.inl (anc_start G _ jd)
      have hp : j ∈ H i := mem_sdiff.mpr ⟨hj, by simpa using jt⟩
      have hm : j ∈ A := anc_par hi hp
      exact Or.inr ⟨hm, reach_step hr jd ⟨hi, hm, Or.inl hp⟩⟩
  have dis : Disjoint R (S \ D) := hs.1
  exact disjoint_left.mp dis (part.resolve_left ha).2
    (mem_sdiff.mpr ⟨has, fun e => ha (anc_start G D e)⟩)

-- Transfer a separation by tracing paths in the two moral graphs. Only
-- edges with an unconditioned parent can contribute to such a path.
theorem transfer_sep {X X' Y K K' : Finset ι}
    (h : DSep G X Y K) (hk : K ⊆ K')
    (start : ∀ i ∈ X', i ∉ K' →
      i ∈ reached G (ancestors G (X ∪ Y ∪ K)) K X)
    (edge : ∀ c ∈ ancestors H (X' ∪ Y ∪ K'), ∀ i ∈ H c, i ∉ K' →
      c ∈ ancestors G (X ∪ Y ∪ K) ∧ i ∈ G c) :
    DSep H X' Y K' := by
  let L := ancestors G (X ∪ Y ∪ K)
  let N := ancestors H (X' ∪ Y ∪ K')
  let R := reached G L K X
  have close {i j} (hi : i ∈ R) (ni : i ∉ K') (nj : j ∉ K')
      (e : moralAdj H N i j) : j ∈ R := by
    refine reach_step hi (fun z => nj (hk z)) ?_
    rcases e with ⟨ai, aj, p | p | ⟨c, ac, pi, pj⟩⟩
    · obtain ⟨a, q⟩ := edge i ai j p nj
      exact ⟨a, anc_par a q, .inl q⟩
    · obtain ⟨a, q⟩ := edge j aj i p ni
      exact ⟨anc_par a q, a, .inr (.inl q)⟩
    · obtain ⟨a, qi⟩ := edge c ac i pi ni
      have qj := (edge c ac j pj nj).2
      exact ⟨anc_par a qi, anc_par a qj, .inr (.inr ⟨c, a, qi, qj⟩)⟩
  have avoid (i) (hi : i ∈ Y) (ni : i ∉ K') : i ∉ R :=
    fun hr => disjoint_left.mp h.1 hr (mem_sdiff.mpr ⟨hi, fun z => ni (hk z)⟩)
  constructor
  · change Disjoint (reached H N K' X') (Y \ K')
    apply disjoint_left.mpr
    intro i hi hm
    have p : i ∈ R ∧ i ∉ K' := reach_ind (P := fun j => j ∈ R ∧ j ∉ K')
      (fun j hj nj => ⟨start j hj nj, nj⟩)
      (fun _ _ h nj e => ⟨close h.1 h.2 nj e, nj⟩) hi
    exact avoid i (mem_sdiff.mp hm).1 p.2 p.1
  · unfold DSepDir
    rw [union_comm Y X']
    change Disjoint (reached H N K' Y) (X' \ K')
    apply disjoint_left.mpr
    intro i hi hm
    have p : i ∉ R ∧ i ∉ K' := by
      refine reach_ind (P := fun j => j ∉ R ∧ j ∉ K')
        (fun j hj nj => ⟨avoid j hj nj, nj⟩) ?_ hi
      rintro j k ⟨hj, nj⟩ nk ⟨aj, ak, e⟩
      refine ⟨fun hr => hj (close hr nk nj ⟨ak, aj, ?_⟩), nk⟩
      rcases e with e | e | ⟨c, a, p, q⟩
      · exact .inr (.inl e)
      · exact .inl e
      · exact .inr (.inr ⟨c, a, q, p⟩)
    exact p.1 (start i (mem_sdiff.mp hm).1 p.2)

-- Take the ancestors of t, stopping at the first control on each
-- backwards path. The new controls Z are all strictly earlier than t.
theorem extra_controls {B : Finset ι} (hG : Acyclic G)
    (hn : t ∉ ancestors G B) :
    ∃ Z : Finset ι, Z ⊆ ancestors (bar G B) {t} ∧ Disjoint Z ({t} ∪ B) ∧
      t ∉ ancestors G (Z ∪ B) ∧ (∀ i ∈ insert t Z, G i ⊆ Z ∪ B) := by
  let U := ancestors (bar G B) {t}
  let Z := U \ ({t} ∪ B)
  obtain ⟨r, hr⟩ := hG
  have ht : t ∉ B := fun h => hn (anc_start G B h)
  have rank (i) (hi : i ∈ U) : i = t ∨ r i < r t := by
    refine anc_ind (P := fun j => j = t ∨ r j < r t)
      (fun j hj => .inl (mem_singleton.mp hj)) ?_ hi
    intro j k hj hk
    have e := hr j k (bar_sub G B j hk)
    exact .inr (hj.elim (fun he => he ▸ e) (fun h => lt_trans e h))
  refine ⟨Z, sdiff_subset, disjoint_sdiff.symm, ?_, ?_⟩
  · intro ha
    have p : r t < r t ∨ t ∈ ancestors G B := by
      refine anc_ind (P := fun i => r i < r t ∨ i ∈ ancestors G B) ?_ ?_ ha
      · intro i hi
        rcases mem_union.mp hi with hi | hi
        · obtain ⟨hu, ne⟩ := mem_sdiff.mp hi
          exact .inl ((rank i hu).resolve_left fun e => ne (mem_union_left _ (mem_singleton.mpr e)))
        · exact .inr (anc_start G B hi)
      · intro i j hi hj
        exact hi.imp (lt_trans (hr i j hj)) (fun h => anc_par h hj)
    exact p.elim (lt_irrefl _) hn
  · intro i hi j hj
    have hu : i ∈ U ∧ i ∉ B := by
      rcases mem_insert.mp hi with rfl | h
      · exact ⟨anc_start _ _ (mem_singleton_self _), ht⟩
      · exact ⟨(mem_sdiff.mp h).1, fun e => (mem_sdiff.mp h).2 (mem_union_right _ e)⟩
    have hji := hr i j hj
    have hlt : r j < r t :=
      (rank i hu.1).elim (fun he => he ▸ hji) (fun h => lt_trans hji h)
    by_cases hb : j ∈ B
    · exact mem_union_right _ hb
    refine mem_union_left _ (mem_sdiff.mpr ⟨anc_par hu.1 (by simpa [bar, hu.2] using hj), ?_⟩)
    exact fun h => (mem_union.mp h).elim (fun e => (ne_of_lt hlt) (congrArg r (mem_singleton.mp e))) hb

-- Every added control is reachable from t in the graph with outgoing
-- edges of t removed, without passing through B. Conditioning on t in G
-- blocks every moral edge that would use one of those outgoing edges.
theorem back_controls {A B Z : Finset ι}
    (ht : t ∉ B) (hab : Disjoint A B)
    (hs : DSep (under G {t}) {t} A B)
    (hz : Z ⊆ ancestors (bar G B) {t}) (hzb : Disjoint Z B) :
    Disjoint Z A ∧ DSep G A Z ({t} ∪ B) ∧ DSep (under G {t}) {t} A (Z ∪ B) := by
  let J := under G {t}
  let L := ancestors J ({t} ∪ A ∪ B)
  let R := reached J L B {t}
  have base : t ∈ L ∧ t ∈ R :=
    ⟨anc_start J _ (by simp), reach_start (mem_singleton_self t) ht⟩
  have up {i j} (hi : i ∈ L) (hp : j ∈ G i) : j ∈ L := by
    by_cases e : j = t
    · exact e.symm ▸ base.1
    exact anc_par hi (mem_sdiff.mpr ⟨hp, mt mem_singleton.mp e⟩)
  have control (i) (hi : i ∈ Z) : i ∈ L ∧ i ∈ R := by
    have p : i ∈ L ∧ (i ∉ B → i ∈ R) := by
      refine anc_ind (P := fun k => k ∈ L ∧ (k ∉ B → k ∈ R)) ?_ ?_ (hz hi)
      · intro k hk
        rw [mem_singleton.mp hk]
        exact ⟨base.1, fun _ => base.2⟩
      · rintro k j ⟨hk, hr⟩ hp
        have nk : k ∉ B := by
          intro h
          simp [bar, h] at hp
        have h' := bar_sub G B k hp
        have hj := up hk h'
        refine ⟨hj, fun nj => ?_⟩
        by_cases e : j = t
        · exact e.symm ▸ base.2
        exact reach_step (hr nk) nj ⟨hk, hj, .inl (mem_sdiff.mpr ⟨h', mt mem_singleton.mp e⟩)⟩
    exact ⟨p.1, p.2 (disjoint_left.mp hzb hi)⟩
  have ha : A ⊆ L := fun _ h => anc_start J _ (mem_union_left _ (mem_union_right _ h))
  have hb : B ⊆ L := fun _ h => anc_start J _ (mem_union_right _ h)
  have htz : ({t} : Finset ι) ⊆ L := singleton_subset_iff.mpr base.1
  have hzl : Z ⊆ L := fun i hi => (control i hi).1
  refine ⟨disjoint_left.mpr ?_, DSep.symm ?_, ?_⟩
  · intro i hi ai
    exact disjoint_left.mp hs.1 (control i hi).2 (mem_sdiff.mpr ⟨ai, disjoint_left.mp hab ai⟩)
  · refine transfer_sep hs subset_union_right (fun i hi _ => (control i hi).2) ?_
    intro c hc i hi ni
    have sub : Z ∪ A ∪ ({t} ∪ B) ⊆ L :=
      union_subset (union_subset hzl ha) (union_subset htz hb)
    exact ⟨anc_ind (P := fun j => j ∈ L) (fun _ h => sub h) (fun _ _ => up) hc,
      mem_sdiff.mpr ⟨hi, fun e => ni (mem_union_left _ e)⟩⟩
  · refine transfer_sep hs subset_union_right
      (fun i hi _ => reach_start hi (by rw [mem_singleton.mp hi]; exact ht)) ?_
    intro c hc i hi _
    have sub : {t} ∪ A ∪ (Z ∪ B) ⊆ L :=
      union_subset (union_subset htz ha) (union_subset hzl hb)
    exact ⟨anc_ind (P := fun j => j ∈ L) (fun _ h => sub h)
      (fun _ _ h p => anc_par h p) hc, hi⟩

-- Restoring the incoming edges of t can add ancestors to the moral
-- graph. All new vertices, and all parents of t, are conditioned on.
theorem restore_incoming {A B Z Y : Finset ι}
    (hp : ∀ i ∈ insert t Z, G i ⊆ Z ∪ B)
    (hs : DSep (bar G {t}) {t} Y (A ∪ B)) :
    DSep G {t} Y (A ∪ (Z ∪ B)) := by
  let J := bar G {t}
  let L := ancestors J ({t} ∪ Y ∪ (A ∪ B))
  have hb : B ⊆ L := fun _ h => anc_start J _ (mem_union_right _ (mem_union_right _ h))
  have keep {c i} (nc : c ∉ insert t Z) (hi : i ∈ G c) : i ∈ J c := by
    have ne : c ≠ t := fun e => nc (mem_insert.mpr (.inl e))
    simpa [J, bar, ne] using hi
  have cover (c) (hc : c ∈ ancestors G ({t} ∪ Y ∪ (A ∪ (Z ∪ B)))) :
      c ∈ L ∨ c ∈ insert t Z := by
    refine anc_ind (P := fun i => i ∈ L ∨ i ∈ insert t Z) ?_ ?_ hc
    · intro i hi
      by_cases hz : i ∈ Z
      · exact .inr (mem_insert_of_mem hz)
      apply Or.inl
      apply anc_start
      simp only [mem_union] at hi ⊢
      tauto
    · intro i j hj he
      by_cases h : i ∈ insert t Z
      · exact (mem_union.mp (hp i h he)).elim (fun e => .inr (mem_insert_of_mem e))
          (fun e => .inl (hb e))
      exact .inl (anc_par (hj.resolve_right h) (keep h he))
  have sub : A ∪ B ⊆ A ∪ (Z ∪ B) := union_subset_union Subset.rfl subset_union_right
  refine transfer_sep hs sub (fun i hi ni => reach_start hi (fun h => ni (sub h))) ?_
  intro c hc i hi ni
  have nc : c ∉ insert t Z := fun e => ni (mem_union_right _ (hp c e hi))
  exact ⟨(cover c hc).resolve_right nc, keep nc hi⟩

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
  · exact disjoint_singleton_right.mpr fun ht => h (anc_start G U ht)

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
theorem combineSum {f : (∀ j, V j) → ℝ} {X T Y A B : Finset ι}
    (hx : Disjoint (A ∪ B) X) (hy : Disjoint (A ∪ B) Y)
    (hb : ∀ z, cond M.joint B ∅ z = cond (M.doJoint X z) B ∅ z)
    (ha : ∀ z, cond M.joint A (T ∪ B) z = cond (M.doJoint X z) A B z)
    (ho : ∀ z, f z = cond (M.doJoint X z) Y (A ∪ B) z)
    (x : ∀ j, V j) :
    ∑ z ∈ off (A ∪ B) x, weight M T A B z * f z = cond (M.doJoint X x) Y ∅ x := by
  have fixX (z) (hz : z ∈ off (A ∪ B) x) :
      M.doJoint X z = M.doJoint X x := M.doJoint_congr X (agree hz hx)
  have ht := total (M.doJoint X x) hy (disjoint_empty_right _) x
    (fun z hz => by rw [← fixX z hz]; exact M.marg_doJoint_pos _ _ _)
  rw [union_empty] at ht
  rw [← ht]
  refine sum_congr rfl fun z hz => ?_
  have hc := chain (M.doJoint X z) B A ∅ z (M.marg_doJoint_pos _ _ _)
  rw [union_empty] at hc
  unfold weight
  rw [hb, ha, ho, hc, fixX z hz]

theorem combine {X T Y A B : Finset ι}
    (hx : Disjoint (A ∪ B) X) (hy : Disjoint (A ∪ B) Y)
    (hb : ∀ z, cond M.joint B ∅ z = cond (M.doJoint X z) B ∅ z)
    (ha : ∀ z, cond M.joint A (T ∪ B) z = cond (M.doJoint X z) A B z)
    (ho : ∀ z, cond M.joint Y (A ∪ B) z = cond (M.doJoint X z) Y (A ∪ B) z)
    (x : ∀ j, V j) :
    value M T Y A B x = cond (M.doJoint X x) Y ∅ x := by
  exact combineSum M hx hy hb ha ho x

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
def F7 : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.prob 1 {2, 3}))))

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {t y : Fin n} {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem evalValue (M : Model G V) (R : Fin 4 → Finset (Fin n)) (x : ∀ j, V j) :
    (F7.bindSets R).eval M.joint x = value M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F7, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, value, off, weight]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_assoc, mul_comm (cond _ (R 2) _ _)]

theorem baseCase (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (hc : C_1_1.HoldsSets G R) (M : Model G V) (x : ∀ i, V i) :
    (F7.bindSets R).eval M.joint x = M.effect t y x := by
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
  simp only [C_1_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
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
    (hd : (D_1_1 i).HoldsSets G (isolateRole R i v)) (M : Model G V) (x : ∀ j, V j) :
    (F7.bindSets R).eval M.joint x = (F7.bindSets (remove R i v)).eval M.joint x := by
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
    · simp only [D_1_1, Matrix.cons_val_zero, Crit.HoldsSets,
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
    · simp only [D_1_1, Matrix.cons_val_zero, Matrix.cons_val_one, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] at hd
      exact hd

end Bindings

theorem sufficient7 : Formula.SetSufficient F7 (C_1_1.pruned D_1_1) := by
  intro dc n G hG R t y hr hc card M x
  change Crit.Pruned C_1_1 D_1_1 G R at hc
  induction hc with
  | base R h => exact baseCase (dc n card) hG hr h M x
  | step R i v hv hd _ ih =>
    exact (removeValue (dc n card) hG hr i v hv hd M x).trans (ih (removeBinding hr i v))

section Nested

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

-- U is the full set of variables summed in the outer sum.
noncomputable def meanY (T Y U B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off T x, cond M.joint T B z * cond M.joint Y (T ∪ U) z

noncomputable def nested (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, weight M T A B z * meanY M T Y (A ∪ B) B z

-- A sum over T depends only on the remaining arguments of the summand.
theorem sum_agree (T S : Finset ι) {x w : ∀ j, V j}
    (he : ∀ i ∈ S, x i = w i) (f : (∀ j, V j) → ℝ)
    (hf : ∀ z u, (∀ i ∈ T ∪ S, z i = u i) → f z = f u) :
    ∑ z ∈ off T x, f z = ∑ z ∈ off T w, f z := by
  induction T using Finset.induction_on generalizing f with
  | empty =>
    rw [off_empty, off_empty, sum_singleton, sum_singleton]
    exact hf x w (by simpa using he)
  | @insert i T hi ih =>
    rw [sum_off_insert hi, sum_off_insert hi]
    refine ih _ (fun z u h => sum_congr rfl fun v _ => hf _ _ ?_)
    intro j hj
    by_cases hji : j = i
    · subst j
      simp
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]
      exact h j (by simpa only [insert_union, mem_insert, hji, false_or] using hj)

-- Reorder the two sums. The weight for Z must be independent of the
-- copied treatment and must become P(Z | T,U) after refactorization.
theorem averageZ {T Y U B B' Z K : Finset ι}
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hzu : Disjoint Z U)
    (hzb : Disjoint Z B) (htk : Disjoint T K)
    (h : ∀ z, cond M.joint Z K z * cond M.joint T B' z =
      cond M.joint T B z * cond M.joint Z (T ∪ U) z) (x : ∀ j, V j) :
    ∑ w ∈ off Z x, cond M.joint Z K w * meanY M T Y (Z ∪ U) B' w =
      meanY M T Y U B x := by
  calc
    _ = ∑ z ∈ off (T ∪ Z) x, cond M.joint T B z *
          (cond M.joint Z (T ∪ U) z * cond M.joint Y (Z ∪ (T ∪ U)) z) := by
      rw [split_sum hzt.symm]
      refine sum_congr rfl fun w _ => ?_
      rw [meanY, mul_sum]
      refine sum_congr rfl fun z hz => ?_
      rw [← cond_congr M.joint Z K (agree hz (disjoint_union_right.mpr ⟨hzt.symm,htk⟩)),
        ← mul_assoc, h, mul_assoc, union_left_comm T Z U]
    _ = _ := by
      rw [union_comm T Z, split_sum hzt, meanY]
      refine sum_congr rfl fun w _ => ?_
      rw [← total M.joint hzy (disjoint_union_right.mpr ⟨hzt,hzu⟩) w
        (fun _ _ => positive M _ _), mul_sum]
      refine sum_congr rfl fun z hz => ?_
      rw [cond_congr M.joint T B (agree hz (disjoint_union_right.mpr ⟨hzt,hzb⟩))]

theorem reduceNested {T Y A B A' B' Z K : Finset ι}
    (hzt : Disjoint Z T) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hu : A' ∪ B' = Z ∪ (A ∪ B))
    (hw : ∀ z, weight M T A' B' z = weight M T A B z * cond M.joint Z K z)
    (hm : ∀ w, ∑ z ∈ off Z w, cond M.joint Z K z * meanY M T Y (Z ∪ (A ∪ B)) B' z =
      meanY M T Y (A ∪ B) B w)
    (x : ∀ j, V j) : nested M T Y A' B' x = nested M T Y A B x := by
  unfold nested
  rw [hu, split_sum (disjoint_union_right.mpr ⟨hza,hzb⟩)]
  refine sum_congr rfl fun w _ => ?_
  rw [← hm w, mul_sum]
  exact sum_congr rfl fun z hz => by rw [hw, weight_const M hz hzt hza hzb, mul_assoc]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem pruneA {T Y A B Z : Finset ι}
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (ht : Disjoint T (A ∪ B)) (hy : Disjoint Y (T ∪ (A ∪ B)))
    (hd : DSep G T Z (A ∪ B) ∨ DSep G Y Z (T ∪ (A ∪ B)))
    (x : ∀ j, V j) : nested M T Y (Z ∪ A) B x = nested M T Y A B x := by
  have hz := disjoint_union_right.mpr ⟨hza,hzb⟩
  have hzk := disjoint_union_right.mpr ⟨hzt,hz⟩
  rcases hd with hd | hd
  · have e := observe dc hG M hzt hz ht hd.symm
    have hw (z) : weight M T (Z ∪ A) B z =
        weight M T A B z * cond M.joint Z (A ∪ B) z := by
      rw [expandA, e]
    refine reduceNested M hzt hza hzb (union_assoc Z A B) hw
      (averageZ M hzt hzy hz hzb ht ?_) x
    intro z
    rw [e, mul_comm]
  · have e := observe dc hG M hzy.symm hy hzk hd
    refine reduceNested M hzt hza hzb (union_assoc Z A B) (expandA M T A B Z) ?_ x
    intro w
    have fixed (z) (hz' : z ∈ off Z w) :
        meanY M T Y (Z ∪ (A ∪ B)) B z = meanY M T Y (A ∪ B) B w := by
      unfold meanY
      simp only [union_left_comm T Z (A ∪ B), e]
      refine sum_agree T (Y ∪ (A ∪ B)) (agree hz' (disjoint_union_right.mpr ⟨hzy,hz⟩))
        _ ?_
      intro u v huv
      have subT : T ∪ B ⊆ T ∪ (Y ∪ (A ∪ B)) := by
        intro i hi
        simp only [mem_union] at hi ⊢
        tauto
      have subY : Y ∪ (T ∪ (A ∪ B)) ⊆ T ∪ (Y ∪ (A ∪ B)) := by
        rw [union_left_comm Y T]
      rw [cond_congr M.joint T B (fun i hi => huv i (subT hi)),
        cond_congr M.joint Y (T ∪ (A ∪ B)) (fun i hi => huv i (subY hi))]
    conv_rhs => rw [← one_mul (meanY M T Y (A ∪ B) B w),
      ← normal M.joint hzk w (positive M _ _), sum_mul]
    exact sum_congr rfl fun z hz' => by rw [fixed z hz']

-- If T ignores Z given B, Z can be moved from B into A, including
-- in the inner sum. The remaining tests are exactly those for A.
theorem shiftZ {T Y A B Z : Finset ι}
    (hzt : Disjoint Z T) (hzb : Disjoint Z B) (htb : Disjoint T B)
    (hs : DSep G T Z B) (x : ∀ j, V j) :
    nested M T Y A (Z ∪ B) x = nested M T Y (Z ∪ A) B x := by
  have hc := observe dc hG M hzt hzb htb hs.symm
  have ht := observe dc hG M hzt.symm htb hzb hs
  unfold nested
  rw [union_left_comm A Z B, union_assoc Z A B]
  refine sum_congr rfl fun z _ => ?_
  have e := obsChain M B Z ∅ z
  rw [union_empty] at e
  unfold weight meanY
  rw [union_left_comm T Z B, ← e, ← hc, mul_assoc (cond M.joint B ∅ z), obsChain, union_comm A Z]
  simp only [ht]

theorem pruneB {T Y A B Z : Finset ι}
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hy : Disjoint Y (T ∪ (A ∪ B)))
    (hd : DSep G A Z (T ∪ B) ∨
          (DSep G T Z (A ∪ B) ∧ DSep G T Z B) ∨
          (DSep G T Z B ∧ DSep G Y Z (T ∪ (A ∪ B))))
    (x : ∀ j, V j) : nested M T Y A (Z ∪ B) x = nested M T Y A B x := by
  rcases hd with ha | hs
  · have htb' := disjoint_union_right.mpr ⟨hzt,hzb⟩
    have hab' := disjoint_union_right.mpr ⟨hta.symm,hab⟩
    have ea := observe dc hG M hza.symm hab' htb' ha
    have ez := observe dc hG M hza htb' hab' ha.symm
    refine reduceNested M hzt hza hzb (union_left_comm A Z B)
      (expandB M T A B Z ea)
      (averageZ M hzt hzy (disjoint_union_right.mpr ⟨hza,hzb⟩) hzb htb ?_) x
    intro z
    rw [union_left_comm T A B, ez, obsChain, obsChain, union_comm T Z]
  · have ht : DSep G T Z B := hs.elim And.right And.left
    rw [shiftZ M dc hG hzt hzb htb ht]
    exact pruneA M dc hG hzt hzy hza hzb (disjoint_union_right.mpr ⟨hta,htb⟩) hy
      (hs.imp And.left And.right) x

end Nested

section FrontDoor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable (dc : DoCalculus ι V) (hG : Acyclic G)
variable {t y : ι} {A B : Finset ι}
include dc hG

-- Identify Y under intervention on A by averaging over observed T.
theorem inner_identifies
    (hty : Disjoint ({t} : Finset ι) {y}) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (had : Disjoint A (ancestors G B))
    (hs : DSep (under G {t}) {t} A B) (hs' : DSep (under G A) A {y} ({t} ∪ B))
    (x : ∀ j, V j) :
    meanY M {t} {y} (A ∪ B) B x = cond (M.doJoint A x) {y} B x := by
  have hno := no_reverse (disjoint_singleton_left.mp htb) had hs
  have ht := ignoreAction dc hG M hta htb hab
    (by rw [sdiff_eq_self_of_disjoint had]; exact isolated hno had)
  have he := exchange dc hG M hya (disjoint_union_right.mpr ⟨hty.symm,hyb⟩)
    (disjoint_union_right.mpr ⟨hta.symm,hab⟩) hs'.symm
  have fixA (z) (hz : z ∈ off {t} x) :
      M.doJoint A z = M.doJoint A x := M.doJoint_congr A (agree hz hta)
  rw [meanY, ← total (M.doJoint A x) hty htb x
    (fun z hz => by rw [← fixA z hz]; exact M.marg_doJoint_pos _ _ _)]
  refine sum_congr rfl fun z hz => ?_
  rw [union_left_comm ({t} : Finset ι) A B, he, ← fixA z hz, ht]

-- Exchange observations of all of A for actions, then remove do(t).
theorem mediated
    (hty : Disjoint ({t} : Finset ι) {y}) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (hpath : t ∉ ancestors (under G A) {y}) (htd : t ∉ ancestors G B)
    (hs : DSep (under G A) A {y} ({t} ∪ B)) (x : ∀ j, V j) :
    cond (M.doJoint {t} x) {y} (A ∪ B) x = cond (M.doJoint A x) {y} B x := by
  have sub : (under (bar G {t}) A).Sub (under G A) := by
    intro i j hj
    exact mem_sdiff.mpr ⟨bar_sub G _ i (mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2⟩
  have sep : DSep (under (bar G {t}) A) {y} A ({t} ∪ B) :=
    dsep_restrict sub Subset.rfl Subset.rfl Subset.rfl Subset.rfl hs.symm
  have hn := disjoint_singleton_left.mp hta
  rw [dc.rule2 G hG M {t} {y} A B x x (fun _ _ => rfl) hty hta htb hya hyb hab sep,
    union_comm ({t} : Finset ι) A]
  exact dc.rule3 G hG M A {y} {t} B x x (fun _ _ => rfl)
    hya.symm hta.symm hab hty.symm hyb htb (drop_sep hn (through hn hpath) htd)

theorem front
    (hty : Disjoint ({t} : Finset ι) {y}) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (hpath : t ∉ ancestors (under G A) {y}) (htd : t ∉ ancestors G B)
    (had : Disjoint A (ancestors G B))
    (hs : DSep (under G {t}) {t} A B) (hs' : DSep (under G A) A {y} ({t} ∪ B))
    (x : ∀ j, V j) : nested M {t} {y} A B x = M.effect t y x := by
  rw [M.effect_eq_cond hG]
  exact combineSum M (disjoint_union_right.mpr ⟨hta,htb⟩).symm
    (disjoint_union_right.mpr ⟨hya,hyb⟩).symm
    (fun z => (unaffected dc hG M htd z).symm) (exchange dc hG M hta.symm hab htb hs.symm)
    (fun z => (inner_identifies M dc hG hty hta htb hya hyb hab had hs hs' z).trans
      (mediated M dc hG hty hta htb hya hyb hab hpath htd hs' z).symm) x

-- With A empty, the treatment average is just P(Y | B).
theorem nestedNoEffect
    (hty : Disjoint ({t} : Finset ι) {y}) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (hn : t ∉ ancestors G {y}) (hs : DSep G A {t} B ∨ DSep G A {y} (B ∪ {t}))
    (x : ∀ j, V j) : nested M {t} {y} A B x = M.effect t y x := by
  have h := pruneA M dc hG hta.symm hya.symm (disjoint_empty_right _) hab
    (by simpa only [empty_union] using htb)
    (by simpa only [empty_union] using disjoint_union_right.mpr ⟨hty.symm,hyb⟩)
    (by
      rw [empty_union, union_comm ({t} : Finset ι) B]
      exact hs.imp DSep.symm DSep.symm) x
  rw [union_empty] at h
  rw [h]
  have e : nested M {t} {y} ∅ B x = value M {t} {y} ∅ B x := by
    simp only [nested, value, empty_union, meanY]
    exact sum_congr rfl fun z _ => congrArg (weight M {t} ∅ B z * ·)
      (total M.joint hty htb z fun _ _ => positive M _ _)
  rw [e]
  apply noEffect M dc hG (by simpa using hyb) hn
  intro z
  simp only [cond, empty_union, div_self (positive M _ z).ne']

-- When A and B are separated given T, remove the entire set B.
theorem discardControls
    (hty : Disjoint ({t} : Finset ι) {y}) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (hsb : DSep G A B {t}) (x : ∀ j, V j) :
    nested M {t} {y} A B x = nested M {t} {y} A ∅ x := by
  have h := pruneB M dc hG htb.symm hyb.symm hab.symm (disjoint_empty_right _)
    hta (by simp) (by simp)
    (by simpa only [union_empty] using disjoint_union_right.mpr ⟨hty.symm,hya⟩)
    (.inl (by simpa using hsb)) x
  rw [union_empty] at h
  exact h

-- When the outcome ignores T given A and B, the inner sum is constant
-- apart from the normalized weights P(T | B).
theorem collapseMean {T Y : Finset ι}
    (hty : Disjoint T Y) (ht : Disjoint T (A ∪ B)) (hy : Disjoint Y (A ∪ B))
    (hw : DSep G Y T (A ∪ B)) (x : ∀ j, V j) :
    nested M T Y A B x = value M T Y A B x := by
  have htb := (disjoint_union_right.mp ht).2
  have e := observe dc hG M hty.symm hy ht hw
  rw [nested, value]
  refine sum_congr rfl fun w _ => ?_
  congr 1
  rw [meanY]
  conv_rhs => rw [← one_mul (cond M.joint Y (A ∪ B) w),
    ← normal M.joint htb w (positive M _ _), sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [e, cond_congr M.joint Y (A ∪ B) (agree hz (disjoint_union_right.mpr ⟨hty,ht⟩))]

-- Enlarge B temporarily by Z. The separation of A and Z given T,B
-- preserves the nested sum. If y belongs to Z, the same separation
-- already gives the no-effect case.
theorem barredOutcome
    (hty : Disjoint ({t} : Finset ι) {y}) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (hn : t ∉ ancestors G B) (hs : DSep (under G {t}) {t} A B)
    (ho : DSep (bar G {t}) {t} {y} (A ∪ B)) (x : ∀ j, V j) :
    nested M {t} {y} A B x = M.effect t y x := by
  obtain ⟨Z, hz, hd, hn', hp⟩ := extra_controls hG hn
  obtain ⟨hzt, hzb⟩ := disjoint_union_right.mp hd
  obtain ⟨hza, haz, hs'⟩ := back_controls (disjoint_singleton_left.mp htb) hab hs hz hzb
  by_cases h : y ∈ Z
  · have sy : ({y} : Finset ι) ⊆ Z := singleton_subset_iff.mpr h
    have ny : t ∉ ancestors G {y} := fun ht =>
      hn' (iterate_subset (fun _ _ => addParents_subset (G := G) (H := G)
        (fun _ => Subset.rfl)) (sy.trans subset_union_left) _ ht)
    apply nestedNoEffect M dc hG hty hta htb hya hyb hab ny
    right
    rw [union_comm B {t}]
    exact dsep_restrict (fun _ => Subset.rfl) Subset.rfl sy Subset.rfl
      (union_subset_union (union_subset_union Subset.rfl sy) Subset.rfl) haz
  have hyz : Disjoint {y} Z := disjoint_singleton_left.mpr h
  have ht := disjoint_union_right.mpr ⟨hzt.symm,htb⟩
  have hy := disjoint_union_right.mpr ⟨hya,disjoint_union_right.mpr ⟨hyz,hyb⟩⟩
  have e := pruneB M dc hG hzt hyz.symm hza hzb hta htb hab
    (disjoint_union_right.mpr ⟨hty.symm,disjoint_union_right.mpr ⟨hya,hyb⟩⟩)
    (.inl haz) x
  have sep := restore_incoming hp ho
  rw [← e, collapseMean M dc hG hty (disjoint_union_right.mpr ⟨hta,ht⟩) hy sep.symm]
  exact adjust M dc hG hty hta ht (disjoint_union_right.mpr ⟨hza.symm,hab⟩)
    hy hn' hs' sep x

end FrontDoor

section FinalBindings

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {t y : Fin n} {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem evalNested (M : Model G V) (R : Fin 4 → Finset (Fin n)) (x : ∀ j, V j) :
    (F18.bindSets R).eval M.joint x = nested M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F18, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, nested, meanY, off, weight]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_assoc, mul_comm (cond _ (R 2) _ _)]

theorem directCase (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (hc : C_1.HoldsSets G R) (M : Model G V) (x : ∀ i, V i) :
    (F18.bindSets R).eval M.joint x = M.effect t y x := by
  have hty := hr.disjoint 0 1 (by decide)
  have hta := hr.disjoint 0 2 (by decide)
  have htb := hr.disjoint 0 3 (by decide)
  have hya := hr.disjoint 1 2 (by decide)
  have hyb := hr.disjoint 1 3 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  rw [hr.treatment, hr.outcome] at hty
  rw [hr.treatment] at hta htb
  rw [hr.outcome] at hya hyb
  rw [evalNested, hr.treatment, hr.outcome]
  simp only [C_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty, hr.treatment, hr.outcome, mem_singleton, exists_eq_left] at hc
  rcases hc with ⟨hn,hs⟩ | ⟨hp,hs,hs',hsb⟩ | ⟨hp,htd,had,hs,hs'⟩ |
    ⟨hs,hsb,ho⟩ | ⟨hn,hs,ho⟩
  · exact nestedNoEffect M dc hG hty hta htb hya hyb hab hn hs x
  · rw [discardControls M dc hG hty hta htb hya hyb hab hsb]
    exact front M dc hG hty hta (by simp) hya (by simp) (by simp)
      hp (by simp) (by simp) hs (by simpa using hs') x
  · have ha : Disjoint (R 2) (ancestors G (R 3)) :=
      disjoint_left.mpr fun i hi hi' => had ⟨i,hi,hi'⟩
    exact front M dc hG hty hta htb hya hyb hab hp htd ha hs hs' x
  · rw [discardControls M dc hG hty hta htb hya hyb hab hsb]
    exact barredOutcome M dc hG hty hta (by simp) hya (by simp) (by simp)
      (by simp) hs (by simpa using ho) x
  · exact barredOutcome M dc hG hty hta htb hya hyb hab hn hs ho x

-- W_1_1 makes the outcome constant throughout the inner treatment sum.
theorem viaValue (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (hw : W_1_1.HoldsSets G R) (M : Model G V) (x : ∀ j, V j) :
    (F18.bindSets R).eval M.joint x = (F7.bindSets R).eval M.joint x := by
  have hty := hr.disjoint 0 1 (by decide)
  have htb := hr.disjoint 0 3 (by decide)
  have ht := disjoint_union_right.mpr ⟨hr.disjoint 0 2 (by decide),htb⟩
  have hy := disjoint_union_right.mpr
    ⟨hr.disjoint 1 2 (by decide),hr.disjoint 1 3 (by decide)⟩
  simp only [W_1_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  rw [evalNested, evalValue]
  exact collapseMean M dc hG hty ht hy hw x

theorem sameRoles (R : Fin 4 → Finset (Fin n)) :
    regroup (k := 4) (l := 4) ![[0], [1], [2], [3]] R = R := by
  have e : ∀ i : Fin 4, (![[0], [1], [2], [3]] : Fin 4 → List (Fin 4)) i = [i] := by
    decide
  funext i
  rw [regroup, e i]
  simp [roleUnion]

set_option maxHeartbeats 1000000 in
theorem removeNested (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D_1 i).HoldsSets G (isolateRole R i v)) (M : Model G V) (x : ∀ j, V j) :
    (F18.bindSets R).eval M.joint x = (F18.bindSets (remove R i v)).eval M.joint x := by
  rw [evalNested, evalNested]
  have hyt := hr.disjoint 1 0 (by decide)
  have ht := hr.disjoint 0 2 (by decide)
  have ht' := hr.disjoint 0 3 (by decide)
  have hy := hr.disjoint 1 2 (by decide)
  have hy' := hr.disjoint 1 3 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
  · change v ∈ R 2 at hv
    have hv' := singleton_subset_iff.mpr hv
    change nested M (R 0) (R 1) (R 2) (R 3) x =
      nested M (R 0) (R 1) (R 2 \ {v}) (R 3) x
    have e := pruneA M dc hG (disjoint_of_subset_left hv' ht.symm)
      (disjoint_of_subset_left hv' hy.symm) (disjoint_sdiff (t := R 2))
      (disjoint_of_subset_left hv' hab)
      (disjoint_union_right.mpr ⟨disjoint_of_subset_right sdiff_subset ht,ht'⟩)
      (disjoint_union_right.mpr ⟨hyt, disjoint_union_right.mpr
        ⟨disjoint_of_subset_right sdiff_subset hy,hy'⟩⟩)
    refine Eq.trans ?_ (e ?_ x)
    · rw [union_sdiff_of_subset hv']
    · simp only [D_1, Matrix.cons_val_zero, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] at hd
      exact hd
  · change v ∈ R 3 at hv
    have hv' := singleton_subset_iff.mpr hv
    change nested M (R 0) (R 1) (R 2) (R 3) x =
      nested M (R 0) (R 1) (R 2) (R 3 \ {v}) x
    have e := pruneB M dc hG (disjoint_of_subset_left hv' ht'.symm)
      (disjoint_of_subset_left hv' hy'.symm) (disjoint_of_subset_left hv' hab.symm)
      (disjoint_sdiff (t := R 3)) ht (disjoint_of_subset_right sdiff_subset ht')
      (disjoint_of_subset_right sdiff_subset hab)
      (disjoint_union_right.mpr ⟨hyt, disjoint_union_right.mpr
        ⟨hy, disjoint_of_subset_right sdiff_subset hy'⟩⟩)
    refine Eq.trans ?_ (e ?_ x)
    · rw [union_sdiff_of_subset hv']
    · simp only [D_1, Matrix.cons_val_zero, Matrix.cons_val_one, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] at hd
      exact hd

end FinalBindings

theorem sufficient2 : Formula.SetSufficient F18 H_1_2 := by
  intro dc n G hG R t y hr hc card M x
  unfold H_1_2 at hc
  induction hc with
  | base R h =>
    rcases h with h | ⟨hw, h7⟩
    · exact directCase (dc n card) hG hr h M x
    · rw [sameRoles] at h7
      exact (viaValue (dc n card) hG hr hw M x).trans
        (sufficient7 dc n G hG R t y hr h7 card M x)
  | step R i v hv hd _ ih =>
    exact (removeNested (dc n card) hG hr i v hv hd M x).trans (ih (removeBinding hr i v))

section Regrouping

variable {n : ℕ} {R : Fin 4 → Finset (Fin n)} {t y : Fin n} {S : Finset (Fin n)}

-- Step 2 moves the entire chosen part of A into B.
def moved (R : Fin 4 → Finset (Fin n)) (S : Finset (Fin n)) :
    Fin 4 → Finset (Fin n) :=
  regroup (k := 5) (l := 4) ![[0], [1], [2], [3, 4]] (isolateSet R 0 S)

theorem movedRoles (R : Fin 4 → Finset (Fin n)) (S : Finset (Fin n)) :
    moved R S 0 = R 0 ∧ moved R S 1 = R 1 ∧
    moved R S 2 = R 2 \ S ∧ moved R S 3 = R 3 ∪ S := by
  let Q := isolateSet R 0 S
  change roleUnion Q [0] = R 0 ∧ roleUnion Q [1] = R 1 ∧
    roleUnion Q [2] = R 2 \ S ∧ roleUnion Q [3, 4] = R 3 ∪ S
  simp only [roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
    biUnion_empty, union_empty]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem movedBinding (hr : Binding R t y) (hs : S ⊆ R 2) :
    Binding (moved R S) t y := by
  obtain ⟨e0, e1, e2, e3⟩ := movedRoles R S
  have sub (i : Fin 4) (hi : i ≠ 3) : moved R S i ⊆ R i := by
    rcases (by decide : ∀ j : Fin 4, j ≠ 3 → j = 0 ∨ j = 1 ∨ j = 2) i hi with
      rfl | rfl | rfl
    · rw [e0]
    · rw [e1]
    · rw [e2]
      exact sdiff_subset
  have last (i : Fin 4) (hi : i ≠ 3) : Disjoint (moved R S i) (moved R S 3) := by
    rw [e3, disjoint_union_right]
    refine ⟨disjoint_of_subset_left (sub i hi) (hr.disjoint i 3 hi), ?_⟩
    by_cases h : i = 2
    · rw [h, e2]
      exact disjoint_sdiff.symm
    · exact (hr.disjoint i 2 h).mono (sub i hi) hs
  refine ⟨e0.trans hr.treatment, e1.trans hr.outcome, ?_⟩
  intro i j hij
  by_cases hi : i = 3
  · subst i
    exact (last j hij.symm).symm
  by_cases hj : j = 3
  · subst j
    exact last i hi
  exact (hr.disjoint i j hij).mono (sub i hi) (sub j hj)

theorem movedValue {G : Graph (Fin n)} {V : Fin n → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (dc : DoCalculus (Fin n) V) (hG : Acyclic G) (hr : Binding R t y)
    (hs : S ⊆ R 2) (hw : W_1_2.HoldsSets G (isolateSet R 0 S))
    (M : Model G V) (x : ∀ j, V j) :
    (F18.bindSets R).eval M.joint x = (F18.bindSets (moved R S)).eval M.joint x := by
  simp only [W_1_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  change DSep G (R 0) S (R 3) at hw
  obtain ⟨e0, e1, e2, e3⟩ := movedRoles R S
  rw [evalNested, evalNested, e0, e1, e2, e3, union_comm (R 3) S,
    shiftZ M dc hG (disjoint_of_subset_left hs (hr.disjoint 2 0 (by decide)))
      (disjoint_of_subset_left hs (hr.disjoint 2 3 (by decide)))
      (hr.disjoint 0 3 (by decide)) hw, union_sdiff_of_subset hs]

end Regrouping

theorem sufficient18 : Formula.SetSufficient F18 H_1 := by
  intro dc n G hG R t y hr hc card M x
  unfold H_1 at hc
  induction hc with
  | base R h =>
    rcases h with h | h | ⟨S, hs, hw, h2⟩
    · exact directCase (dc n card) hG hr h M x
    · exact sufficient2 dc n G hG R t y hr (GraphCond.Pruned.base R (.inr h)) card M x
    · change S ⊆ R 2 at hs
      exact (movedValue (dc n card) hG hr hs hw M x).trans
        (sufficient2 dc n G hG (moved R S) t y (movedBinding hr hs) h2 card M x)
  | step R i v hv hd _ ih =>
    exact (removeNested (dc n card) hG hr i v hv hd M x).trans (ih (removeBinding hr i v))

section Shape40Graph

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {A T Y B Z : Finset ι} {t y : ι}

-- Weak union makes the two longer alternatives for removing a
-- variable of B instances of the first alternative.
theorem weakUnion (h : DSep G (T ∪ A) Z B) : DSep G A Z (T ∪ B) := by
  refine dsep_restrict (fun _ => Subset.rfl) subset_union_right Subset.rfl
    subset_union_right ?_ h
  intro i hi
  simp only [mem_union] at hi ⊢
  tauto

-- Every ancestor of A is reachable from A if nothing is conditioned on.
theorem independent_not_ancestor (hs : DSep G {t} A ∅) :
    t ∉ ancestors G A := by
  let L := ancestors G (A ∪ {t} ∪ ∅)
  intro ht
  have hr : t ∈ L ∧ t ∈ reached G L ∅ A := by
    refine anc_ind (P := fun i => i ∈ L ∧ i ∈ reached G L ∅ A) ?_ ?_ ht
    · intro i hi
      exact ⟨anc_start _ _ (mem_union_left _ (mem_union_left _ hi)),
        reach_start hi (notMem_empty i)⟩
    · rintro i j ⟨hi, hr⟩ e
      have hj : j ∈ L := anc_par hi e
      exact ⟨hj, reach_step hr (notMem_empty _) ⟨hi, hj, .inl e⟩⟩
  exact disjoint_left.mp hs.2 hr.2 (by simp)

-- A path cut by barring A has an initial segment ending in A.
theorem no_anc_via (hn : t ∉ ancestors (bar G A) {y})
    (hs : DSep G {t} A ∅) : t ∉ ancestors G {y} := by
  intro ht
  have h : t ∈ ancestors (bar G A) {y} ∨ t ∈ ancestors G A := by
    refine anc_ind (P := fun i => i ∈ ancestors (bar G A) {y} ∨ i ∈ ancestors G A)
      (fun _ hi => .inl (anc_start _ _ hi)) ?_ ht
    rintro i j (hi | hi) e
    · by_cases ha : i ∈ A
      · exact .inr (anc_par (anc_start G _ ha) e)
      · exact .inl (anc_par hi (by simpa [bar, ha] using e))
    · exact .inr (anc_par hi e)
  exact h.elim hn (independent_not_ancestor hs)

-- Since y is outside A, a path to y surviving the cut of outgoing
-- edges at A also survives the cut of incoming edges there.
theorem under_of_bar (hya : Disjoint {y} A)
    (hn : t ∉ ancestors (bar G A) {y}) : t ∉ ancestors (under G A) {y} := by
  intro ht
  have h : t ∉ A ∧ t ∈ ancestors (bar G A) {y} := by
    refine anc_ind (P := fun i => i ∉ A ∧ i ∈ ancestors (bar G A) {y})
      (fun _ hi => ⟨disjoint_left.mp hya hi, anc_start _ _ hi⟩) ?_ ht
    rintro i j ⟨hi,ha⟩ e
    obtain ⟨hp,hj⟩ := mem_sdiff.mp e
    exact ⟨hj, anc_par ha (by simpa [bar, hi] using hp)⟩
  exact hn h.2

end Shape40Graph

section JointAverage

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B X Z : Finset ι}

-- X consists of the copied treatment and B. Only the outer
-- conditional of A reads the original treatment value.
noncomputable def jointAvg (T Y A X : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ w ∈ off A x, cond M.joint A T w * meanY M X Y A ∅ w

theorem expand40 (hab : Disjoint A B) (htb : Disjoint T B)
    (x : ∀ j, V j) :
    (∑ w ∈ off (A ∪ B) x, cond M.joint A T w *
      (cond M.joint B ∅ w * meanY M T Y (A ∪ B) B w)) =
      jointAvg M T Y A (T ∪ B) x := by
  rw [union_comm A B, split_sum hab.symm, jointAvg]
  refine sum_congr rfl fun w _ => ?_
  rw [meanY, split_sum htb, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [cond_congr M.joint A T (agree hz (disjoint_union_right.mpr ⟨hab.symm,htb.symm⟩))]
  congr 1
  rw [meanY, mul_sum]
  refine sum_congr rfl fun u hu => ?_
  have e := obsChain M B T ∅ u
  rw [union_empty] at e
  rw [← cond_congr M.joint B ∅ (agree hu (by simpa using htb)), ← mul_assoc, e,
    union_assoc T B A, union_comm B A]

-- When the average is over T alone it is precisely the auxiliary
-- formula with an empty control set.
theorem noControls (T Y A : Finset ι) (x : ∀ j, V j) :
    jointAvg M T Y A T x = nested M T Y A ∅ x := by
  simp only [jointAvg, nested, weight, union_empty]
  refine sum_congr rfl fun z _ => ?_
  have e : cond M.joint ∅ ∅ z = 1 := by
    rw [cond, union_empty, div_self (positive M _ _).ne']
  rw [e, one_mul]

theorem noMediator (T : Finset ι) (hxy : Disjoint X Y) (x : ∀ j, V j) :
    jointAvg M T Y ∅ X x = cond M.joint Y ∅ x := by
  have e : cond M.joint ∅ T x = 1 := by
    rw [cond, empty_union, div_self (positive M _ _).ne']
  rw [jointAvg, off_empty, sum_singleton, e, one_mul, meanY]
  exact total M.joint hxy (disjoint_empty_right _) x (fun _ _ => positive M _ _)


variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

-- Split the weight of A into two conditionals. If Y ignores Z, its
-- average is fixed across Z. Otherwise the weight of Z given A,T
-- can be evaluated as the weight given A and all of X.
theorem removeFromA
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A)
    (hzx : Disjoint Z X) (hta : Disjoint T A) (hxa : Disjoint X A)
    (hy : Disjoint Y (X ∪ A))
    (hd : DSep G Y Z (X ∪ A) ∨ (DSep G T Z A ∧ DSep G X Z A))
    (x : ∀ j, V j) :
    jointAvg M T Y (Z ∪ A) X x = jointAvg M T Y A X x := by
  have avg (w : ∀ j, V j) :
      ∑ z ∈ off Z w, cond M.joint Z (A ∪ T) z * meanY M X Y (Z ∪ A) ∅ z =
        meanY M X Y A ∅ w := by
    rcases hd with hd | ⟨ht,hx⟩
    · have e := observe dc hG M hzy.symm hy (disjoint_union_right.mpr ⟨hzx,hza⟩) hd
      have fixed (z) (hz : z ∈ off Z w) :
          meanY M X Y (Z ∪ A) ∅ z = meanY M X Y A ∅ w := by
        simp only [meanY, union_left_comm X Z A, e]
        refine sum_agree X (Y ∪ A) (agree hz (disjoint_union_right.mpr ⟨hzy,hza⟩)) _ ?_
        intro u v huv
        have sub : Y ∪ (X ∪ A) ⊆ X ∪ (Y ∪ A) := by rw [union_left_comm Y X]
        rw [cond_congr M.joint X ∅ (fun i hi => huv i (mem_union_left _ (by simpa using hi))),
          cond_congr M.joint Y (X ∪ A) (fun i hi => huv i (sub hi))]
      conv_rhs => rw [← one_mul (meanY M X Y A ∅ w),
        ← normal M.joint (disjoint_union_right.mpr ⟨hza,hzt⟩) w (positive M _ _), sum_mul]
      exact sum_congr rfl fun z hz => by rw [fixed z hz]
    · have et := observe dc hG M hzt hza hta ht.symm
      have ex := observe dc hG M hzx hza hxa hx.symm
      simp only [union_comm A T, et]
      refine averageZ M hzx hzy hza (disjoint_empty_right _) hxa ?_ w
      intro z
      rw [ex, mul_comm]
  unfold jointAvg
  rw [split_sum hza]
  refine sum_congr rfl fun w _ => ?_
  rw [← avg w, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [← obsChain M A Z T, cond_congr M.joint A T (agree hz
    (disjoint_union_right.mpr ⟨hza,hzt⟩)), mul_assoc]

-- In the joint treatment-control average, the conditional weight of
-- an extra control Z is P(Z | X). It can either be extended to
-- P(Z | X,A) to apply total probability, or summed out directly.
theorem removeFromB (T : Finset ι)
    (hzx : Disjoint Z X) (hzy : Disjoint Z Y) (hza : Disjoint Z A)
    (hax : Disjoint A X) (hy : Disjoint Y (X ∪ A))
    (hd : DSep G A Z X ∨ DSep G Y Z (X ∪ A))
    (x : ∀ j, V j) :
    jointAvg M T Y A (Z ∪ X) x = jointAvg M T Y A X x := by
  have hzk := disjoint_union_right.mpr ⟨hzx,hza⟩
  have avg (w : ∀ j, V j) :
      ∑ z ∈ off Z w, cond M.joint Z X z * cond M.joint Y (Z ∪ (X ∪ A)) z =
        cond M.joint Y (X ∪ A) w := by
    rcases hd with hd | hd
    · have e (z) : cond M.joint Z (X ∪ A) z = cond M.joint Z X z := by
        rw [union_comm X A]
        exact observe dc hG M hza hzx hax hd.symm z
      have h := total M.joint hzy hzk w (fun _ _ => positive M _ _)
      simpa only [e] using h
    · have e := observe dc hG M hzy.symm hy hzk hd
      conv_rhs => rw [← one_mul (cond M.joint Y (X ∪ A) w),
        ← normal M.joint hzx w (positive M _ _), sum_mul]
      refine sum_congr rfl fun z hz => ?_
      rw [e, cond_congr M.joint Y (X ∪ A)
        (agree hz (disjoint_union_right.mpr ⟨hzy,hzk⟩))]
  unfold jointAvg
  refine sum_congr rfl fun u _ => congrArg (cond M.joint A T u * ·) ?_
  unfold meanY
  rw [split_sum hzx, union_assoc Z X A]
  refine sum_congr rfl fun w _ => ?_
  rw [← avg w, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have e := obsChain M X Z ∅ z
  rw [union_empty] at e
  rw [← e, cond_congr M.joint X ∅ (agree hz (by simpa using hzx)), mul_assoc]

end JointAverage


section Shape40Removals

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
variable {T Y A B Z : Finset ι}
include dc hG

theorem prune40A
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hta : Disjoint T A) (hab : Disjoint A B) (hy : Disjoint Y (T ∪ (A ∪ B)))
    (hd : DSep G Y Z (T ∪ (A ∪ B)) ∨ (DSep G T Z A ∧ DSep G (T ∪ B) Z A))
    (x : ∀ j, V j) :
    jointAvg M T Y (Z ∪ A) (T ∪ B) x = jointAvg M T Y A (T ∪ B) x := by
  rw [union_comm A B, ← union_assoc T B A] at hy hd
  exact removeFromA M dc hG hzt hzy hza (disjoint_union_right.mpr ⟨hzt,hzb⟩)
    hta (disjoint_union_left.mpr ⟨hta,hab.symm⟩) hy hd x

theorem prune40B
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hta : Disjoint T A) (hab : Disjoint A B) (hy : Disjoint Y (T ∪ (A ∪ B)))
    (hd : DSep G A Z (T ∪ B) ∨ DSep G Y Z (T ∪ (A ∪ B)) ∨
      (DSep G T Z B ∧ DSep G (T ∪ A) Z B) ∨
      (DSep G (T ∪ A) Z B ∧ DSep G (T ∪ (Y ∪ A)) Z B))
    (x : ∀ j, V j) :
    jointAvg M T Y A (T ∪ (Z ∪ B)) x = jointAvg M T Y A (T ∪ B) x := by
  rw [union_left_comm T Z B]
  rw [union_comm A B, ← union_assoc T B A] at hy hd
  refine removeFromB M dc hG T (disjoint_union_right.mpr ⟨hzt,hzb⟩) hzy hza
    (disjoint_union_right.mpr ⟨hta.symm,hab⟩) hy ?_ x
  rcases hd with h | h | ⟨_,h⟩ | ⟨h,_⟩
  · exact .inl h
  · exact .inr h
  · exact .inl (weakUnion h)
  · exact .inl (weakUnion h)

end Shape40Removals

section Shape40Bindings

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {t y : Fin n} {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem eval40 (M : Model G V) (hr : Binding R t y) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x =
      jointAvg M (R 0) (R 1) (R 2) (R 0 ∪ R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob]
  exact expand40 M (hr.disjoint 2 3 (by decide)) (hr.disjoint 0 3 (by decide)) x

-- Under W_1 the two outer A weights agree at each assignment.
theorem via40 (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (hw : W_1.HoldsSets G R) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F18.bindSets R).eval M.joint x := by
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  have e := observe dc hG M (hr.disjoint 2 3 (by decide)) (hr.disjoint 2 0 (by decide))
    (hr.disjoint 3 0 (by decide)) hw
  simp only [F, F18, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, union_comm (R 0) (R 3), e]

theorem direct40 (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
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
  rw [eval40 M hr, hr.treatment, hr.outcome]
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty, hr.treatment, hr.outcome, mem_singleton, exists_eq_left] at hc
  rcases hc with ⟨hn,hs⟩ | ⟨hn,hb,hs⟩
  · -- Remove all of A and average over the joint law of T and B.
    have hy := disjoint_union_right.mpr ⟨hty.symm,hyb⟩
    have e := removeFromA M dc hG hta.symm hya.symm (disjoint_empty_right _)
      (disjoint_union_right.mpr ⟨hta.symm,hab⟩) (by simp) (by simp)
      (by simpa only [union_empty] using hy) (.inl (by simpa using hs.symm)) x
    rw [union_empty] at e
    rw [e, noMediator M _ hy.symm, M.effect_eq_cond hG, unaffected dc hG M hn]
  · -- Either separation lets us remove all of B.
    have e := removeFromB M dc hG {t} htb.symm hyb.symm hab.symm hta.symm
      (disjoint_union_right.mpr ⟨hty.symm,hya⟩)
      (hb.imp_right (fun h => by rw [union_comm]; exact h)) x
    rw [union_comm ({t} : Finset (Fin n)) (R 3), e, noControls]
    rcases hs with hi | ⟨hl,hr'⟩
    · exact nestedNoEffect M dc hG hty hta (by simp) hya (by simp) (by simp)
        (no_anc_via hn hi) (.inl hi.symm) x
    · exact front M dc hG hty hta (by simp) hya (by simp) (by simp)
        (under_of_bar hya hn) (by simp) (by simp) hl (by simpa using hr') x

set_option maxHeartbeats 1000000 in
theorem remove40 (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval40 M hr, eval40 M (removeBinding hr i v)]
  have hyt := hr.disjoint 1 0 (by decide)
  have ht := hr.disjoint 0 2 (by decide)
  have ht' := hr.disjoint 0 3 (by decide)
  have hy := hr.disjoint 1 2 (by decide)
  have hy' := hr.disjoint 1 3 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
  · change v ∈ R 2 at hv
    have hv' := singleton_subset_iff.mpr hv
    change jointAvg M (R 0) (R 1) (R 2) (R 0 ∪ R 3) x =
      jointAvg M (R 0) (R 1) (R 2 \ {v}) (R 0 ∪ R 3) x
    have e := prune40A M dc hG (disjoint_of_subset_left hv' ht.symm)
      (disjoint_of_subset_left hv' hy.symm) (disjoint_sdiff (t := R 2))
      (disjoint_of_subset_left hv' hab)
      (disjoint_of_subset_right sdiff_subset ht) (disjoint_of_subset_left sdiff_subset hab)
      (disjoint_union_right.mpr ⟨hyt, disjoint_union_right.mpr
        ⟨disjoint_of_subset_right sdiff_subset hy,hy'⟩⟩)
    refine Eq.trans ?_ (e ?_ x)
    · rw [union_sdiff_of_subset hv']
    · simp only [D, Matrix.cons_val_zero, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] at hd
      exact hd
  · change v ∈ R 3 at hv
    have hv' := singleton_subset_iff.mpr hv
    change jointAvg M (R 0) (R 1) (R 2) (R 0 ∪ R 3) x =
      jointAvg M (R 0) (R 1) (R 2) (R 0 ∪ (R 3 \ {v})) x
    have e := prune40B M dc hG (disjoint_of_subset_left hv' ht'.symm)
      (disjoint_of_subset_left hv' hy'.symm) (disjoint_of_subset_left hv' hab.symm)
      (disjoint_sdiff (t := R 3)) ht
      (disjoint_of_subset_right sdiff_subset hab)
      (disjoint_union_right.mpr ⟨hyt, disjoint_union_right.mpr
        ⟨hy, disjoint_of_subset_right sdiff_subset hy'⟩⟩)
    refine Eq.trans ?_ (e ?_ x)
    · rw [union_sdiff_of_subset hv']
    · simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] at hd
      exact hd

end Shape40Bindings

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hr hc card M x
  unfold H at hc
  induction hc with
  | base R h =>
    rcases h with h | ⟨hw,h18⟩
    · exact direct40 (dc n card) hG hr h M x
    · rw [sameRoles] at h18
      exact (via40 (dc n card) hG hr hw M x).trans
        (sufficient18 dc n G hG R t y hr h18 card M x)
  | step R i v hv hd _ ih =>
    exact (remove40 (dc n card) hG hr i v hv hd M x).trans
      (ih (removeBinding hr i v))



end Aux40

namespace Aux23


open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b | t) (sum_{t} P(t) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[bar T])) ∨ ((({Y} ⊥ {B} | {T, A} in G) ∨ ({B} ⊥ {T, A} | {} in G)) ∧ ({T} ⊥ {Y} | {} in G[bar T,A]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A])))) ∨ ((({Y} ⊥ {A} | {T, B} in G) ∨ ({A} ⊥ {T, B} | {} in G)) ∧ ({T} ⊥ {Y} | {} in G[bar T,B]) ∧ (({T} ⊥ {B} | {} in G) ∨ (({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[under B])))) ∨ (({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[bar T,A,B]) ∧ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({A, B} ⊥ {Y} | {T} in G[under A,B]))) ∨ (({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ ((({Y} ⊥ {B} | {T, A} in G) ∨ ({B} ⊥ {T, A} | {} in G)) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T])) ∨ ((({Y} ⊥ {A} | {T, B} in G) ∨ ({A} ⊥ {T, B} | {} in G)) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {B} in G[bar T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[0], []⟩ [0] [1] [])) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.dsep ⟨[], []⟩ [3] [0, 2] [])) (.and (.dsep ⟨[0, 2], []⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] [0]))))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.dsep ⟨[], []⟩ [2] [0, 3] [])) (.and (.dsep ⟨[0, 3], []⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[], [3]⟩ [3] [1] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.and (.dsep ⟨[0, 2, 3], []⟩ [0] [1] []) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[], [2, 3]⟩ [2, 3] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.dsep ⟨[], []⟩ [3] [0, 2] [])) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))) (.and (.or (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.dsep ⟨[], []⟩ [2] [0, 3] [])) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[0], []⟩ [0] [1] [3])))))))))

/-- When a variable `C` may be removed, from A: (({Y} ⊥ {C} | {T, A, B} in G) ∨ ({T, B} ⊥ {C} | {A} in G)); from B: (({Y} ⊥ {C} | {T, A, B} in G) ∨ ({T, A} ⊥ {C} | {B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.dsep ⟨[], []⟩ [0, 3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3]))]

/-- A step to Σ_{a, b} P(a | t) P(b | t) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: (((({Y} ⊥ {B} | {A} in G) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {B} | {} in G))) ∧ ¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({Y} ⊥ {A} | {} in G))) ∨ ((({Y} ⊥ {B} | {A} in G) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {B} | {} in G))) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G)) ∨ ((({Y} ⊥ {A} | {B} in G) ∨ (({T} ⊥ {A} | {} in G) ∧ ({B} ⊥ {A} | {} in G))) ∧ ¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {} in G))) ∨ ((({Y} ⊥ {A} | {B} in G) ∨ (({T} ⊥ {A} | {} in G) ∧ ({B} ⊥ {A} | {} in G))) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {B} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A, B} in G))). -/
def C_1 : Crit 4 := (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [1] [2] [])))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] []))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [3] [])))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] []))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [3]))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A} in G))); (({Y} ⊥ {C} | {A, B} in G) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({T} ⊥ {C} | {B} in G))). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2]))), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3])))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: (({T} ⊥ {C} | {} in G) ∧ ({A} ⊥ {B, C} | {T} in G)). -/
def W_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [0] [4] []) (.dsep ⟨[], []⟩ [2] [3, 4] [0]))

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

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: (({T} ⊥ {C} | {} in G) ∧ ({B} ⊥ {A, C} | {T} in G)). -/
def W_3 : Crit 5 := (.and (.dsep ⟨[], []⟩ [0] [4] []) (.dsep ⟨[], []⟩ [3] [2, 4] [0]))

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C_3 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_3 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: ({T} ⊥ {C} | {B} in G). -/
def W_3_1 : Crit 5 := (.dsep ⟨[], []⟩ [0] [4] [3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C_3_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_3_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_3 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_3.sets
    (GraphCond.via 0 W_3_1 ![[0], [1], [2], [3, 4]] (C_3_1.pruned D_3_1))) D_3

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.or (GraphCond.via 1 W_2 ![[0], [1], [2, 3], [4]] H_2)
    (GraphCond.via 0 W_3 ![[0], [1], [2, 3], [4]] H_3)))) D
set_option maxHeartbeats 800000

/- Set probability calculus and the pruned conditional front-door formula.
   Adapted from SetShape20. Both split steps use the same criterion. -/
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

/-- With a single mediator block the copied-treatment average
    gives the effect whenever T is separated from Y given that block
    after cutting the incoming edges of T. -/
lemma mixBarEmpty (sing : ∃ t, T = {t})
    (hty : Disjoint T Y) (hta : Disjoint T A) (hya : Disjoint Y A)
    (hat : DSep (under G T) A T ∅) (d : DSep (bar G T) T Y A)
    (x : ∀ i, V i) :
    mix M T Y A ∅ x = K M T Y ∅ x := by
  have empty : DSep G T ∅ ∅ := by
    apply sepPartition (fun _ => True) <;> simp
  exact mixBar (B := ∅) M dc hG sing hty hta (by simp) hya (by simp) (by simp)
    empty hat (by simpa using d) x

lemma baseValue (R : Fin 4 → Finset ι) (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (sing : ∃ t, R 0 = {t})
    (hc : C_2.HoldsSets G R) (x : ∀ i, V i) :
    flat M (R 0) (R 1) (R 2) (R 3) x = K M (R 0) (R 1) ∅ x := by
  simp only [C_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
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
    exact mixBarEmpty M dc hG sing hty hta hya hat d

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
    (hd : (D_2 i).HoldsSets G (isolateRole R i v)) (x : ∀ i, V i) :
    flat M (R 0) (R 1) (R 2) (R 3) x =
      flat M (remove R i v 0) (remove R i v 1) (remove R i v 2) (remove R i v 3) x := by
  have hp := stillDisjoint R hr i v
  have hs := apart R hr i v hv
  have restore : remove R i v i.succ.succ ∪ {v} = R i.succ.succ := by
    rw [remove, Function.update_self, sdiff_union_of_subset (singleton_subset_iff.mpr hv)]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp only [D_2, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty] at hd
    change remove R (0 : Fin 2) v 2 ∪ {v} = R 2 at restore
    rw [← restore]
    exact removeA M dc hG (hp 0 1 (by decide)) (hp 0 2 (by decide)) (hp 0 3 (by decide))
      (hp 1 2 (by decide)) (hp 1 3 (by decide))
      (hs 0).symm (hs 1).symm (hs 2) (hs 3) hd x
  · simp only [D_2, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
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
    (hc : Crit.Pruned C_2 D_2 G R) (x : ∀ i, V i) :
    flat M (R 0) (R 1) (R 2) (R 3) x = K M (R 0) (R 1) ∅ x := by
  induction hc with
  | base R hc => exact baseValue M dc hG R hr sing hc x
  | step R i v hv hd _ ih =>
    obtain ⟨ht, hy⟩ := removeTY R i v
    rw [stepValue M dc hG R hr i v hv hd x,
      ih (stillDisjoint R hr i v) (by rw [ht]; exact sing), ht, hy]

end Probabilities

/- The formula obtained by dropping the copied treatment from the
   outcome conditional. Adapted from SetShape09. -/
namespace Marginal

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem dsepBarOfNotAncestor (G : Graph ι) {t y : ι} (_hty : t ≠ y)
    (hna : t ∉ ancestors G {y}) : DSep (bar G {t}) {y} {t} ∅ :=
  isolate (disjoint_singleton_left.mpr hna) (by simp)
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

theorem obsPos (D : Finset ι) (z : ∀ i, V i) : 0 < marg M.joint D z := by
  simpa only [M.doJoint_empty] using M.marg_doJoint_pos ∅ D z

theorem effectNoConfounding (dc : DoCalculus ι V) (hG : Acyclic G)
    {t y : ι} (hty : t ≠ y) (h : DSep (under G {t}) {t} {y} ∅)
    (z : ∀ i, V i) : M.effect t y z = cond M.joint {y} {t} z := by
  rw [M.effect_eq_cond hG]
  symm
  simpa only [M.doJoint_empty, empty_union, union_empty] using
    dc.rule2 G hG M ∅ {y} {t} ∅ z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (by simp [hty.symm]) (by simp) (by simp)
      (by simpa using h.symm)

theorem effectNoAncestor (dc : DoCalculus ι V) (hG : Acyclic G)
    {t y : ι} (hty : t ≠ y) (h : t ∉ ancestors G {y}) (z : ∀ i, V i) :
    M.effect t y z = cond M.joint {y} ∅ z := by
  rw [M.effect_eq_cond hG]
  simpa only [M.doJoint_empty, empty_union] using
    dc.rule3 G hG M ∅ {y} {t} ∅ z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (by simp [hty.symm]) (by simp) (by simp)
      (by simpa using dsepBarOfNotAncestor G hty h)

/- Summation and the probability identities for whole sets of variables. -/

theorem sumOffUnion {A B : Finset ι} (hab : Disjoint A B)
    (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    (∑ w ∈ off (A ∪ B) x, f w) = ∑ z ∈ off A x, ∑ w ∈ off B z, f w := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert b B hb ih =>
    obtain ⟨hba, hab'⟩ := disjoint_insert_right.mp hab
    rw [union_insert, sum_off_insert (by simp [hba, hb]), ih hab']
    exact sum_congr rfl fun z _ => (sum_off_insert hb z f).symm

theorem sumMarg {S J : Finset ι} (hsj : Disjoint S J) (x : ∀ i, V i) :
    (∑ z ∈ off S x, marg M.joint (S ∪ J) z) = marg M.joint J x := by
  induction S using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hij, hsj'⟩ := disjoint_insert_left.mp hsj
    rw [insert_union, sum_off_insert hi]
    simp_rw [sum_marg_insert M.joint (show i ∉ S ∪ J by simp [hi, hij])]
    exact ih hsj'

theorem sumCond {S U J : Finset ι} (hsu : Disjoint S U)
    (hsj : Disjoint S J) (x : ∀ i, V i) :
    (∑ z ∈ off S x, cond M.joint (S ∪ U) J z) = cond M.joint U J x := by
  have hm (z : ∀ i, V i) (hz : z ∈ off S x) :
      marg M.joint J z = marg M.joint J x :=
    marg_congr _ _ fun i hi => (mem_filter.mp hz).2 i (disjoint_left.mp hsj.symm hi)
  unfold cond
  rw [union_assoc, ← sumMarg M (disjoint_union_right.mpr ⟨hsu, hsj⟩) x, sum_div]
  exact sum_congr rfl fun z hz => by rw [hm z hz]

theorem chain (S U J : Finset ι) (z : ∀ i, V i) :
    cond M.joint S J z * cond M.joint U (S ∪ J) z =
      cond M.joint (S ∪ U) J z := by
  unfold cond
  rw [union_left_comm U S J, union_assoc S U J, div_mul_div_comm,
    mul_comm (marg M.joint J z), mul_div_mul_left _ _ (obsPos M _ _).ne']

theorem obsTotal {S Y J : Finset ι} (hsy : Disjoint S Y)
    (hsj : Disjoint S J) (x : ∀ i, V i) :
    (∑ z ∈ off S x, cond M.joint S J z * cond M.joint Y (S ∪ J) z) =
      cond M.joint Y J x := by
  simp_rw [chain M]
  exact sumCond M hsy hsj x

theorem obsNorm {S J : Finset ι} (hsj : Disjoint S J) (x : ∀ i, V i) :
    (∑ z ∈ off S x, cond M.joint S J z) = 1 := by
  have h := sumCond M (U := ∅) (by simp) hsj x
  rw [union_empty, show cond M.joint ∅ J x = 1 by
    unfold cond
    rw [empty_union, div_self (obsPos M _ _).ne']] at h
  exact h

theorem fixedCond {S U J : Finset ι} (hus : Disjoint U S)
    (hjs : Disjoint J S) {x z : ∀ i, V i} (hz : z ∈ off S x) :
    cond M.joint U J z = cond M.joint U J x :=
  cond_congr _ _ _ fun i hi => (mem_filter.mp hz).2 i
    (disjoint_left.mp (disjoint_union_left.mpr ⟨hus, hjs⟩) hi)

theorem dropObs (dc : DoCalculus ι V) (hG : Acyclic G)
    {U W J : Finset ι} (huw : Disjoint U W) (huj : Disjoint U J)
    (hwj : Disjoint W J) (h : DSep G U W J) (z : ∀ i, V i) :
    cond M.joint U (W ∪ J) z = cond M.joint U J z := by
  simpa only [M.doJoint_empty] using
    dc.rule1 G hG M ∅ U W J z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) huw huj hwj (by simpa using h)

theorem dropUncond (dc : DoCalculus ι V) (hG : Acyclic G)
    {U W : Finset ι} (huw : Disjoint U W) (h : DSep G U W ∅) (z : ∀ i, V i) :
    cond M.joint U W z = cond M.joint U ∅ z := by
  simpa only [union_empty] using dropObs M dc hG huw (by simp) (by simp) h z

/-- Average over S. Either the outcome ignores S, or the weights coincide
with the conditional law of S given the remaining outcome predictors. -/
theorem average (dc : DoCalculus ι V) (hG : Acyclic G)
    {S Y P Q : Finset ι} (hsp : Disjoint S P) (hsq : Disjoint S Q)
    (hys : Disjoint Y S) (hyq : Disjoint Y Q)
    (h : DSep G Y S Q ∨ ∀ z, cond M.joint S P z = cond M.joint S Q z)
    (x : ∀ i, V i) :
    (∑ z ∈ off S x, cond M.joint S P z * cond M.joint Y (S ∪ Q) z) =
      cond M.joint Y Q x := by
  rcases h with h | h
  · calc
      _ = ∑ z ∈ off S x, cond M.joint S P z * cond M.joint Y Q x := by
        refine sum_congr rfl fun z hz => ?_
        rw [dropObs M dc hG hys hyq hsq h, fixedCond M hys hsq.symm hz]
      _ = _ := by rw [← sum_mul, obsNorm M hsp, one_mul]
  · simp_rw [h]
    exact obsTotal M hys.symm hsq x

noncomputable def pair (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A T z *
    (cond M.joint B T z * cond M.joint Y (A ∪ B) z)

theorem pair_comm (T Y A B : Finset ι) (x : ∀ i, V i) :
    pair M T Y A B x = pair M T Y B A x := by
  unfold pair
  rw [union_comm A B]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem collapseInner (dc : DoCalculus ι V) (hG : Acyclic G)
    {T Y A B : Finset ι} (htb : Disjoint T B) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (hab : Disjoint A B)
    (h : DSep G Y B A ∨ DSep G T B ∅ ∧ DSep G A B ∅) (x : ∀ i, V i) :
    pair M T Y A B x =
      ∑ z ∈ off A x, cond M.joint A T z * cond M.joint Y A z := by
  unfold pair
  rw [sumOffUnion hab]
  refine sum_congr rfl fun z _ => ?_
  have hweights : DSep G Y B A ∨ ∀ w, cond M.joint B T w = cond M.joint B A w := by
    rcases h with h | ⟨ht, ha⟩
    · exact Or.inl h
    · right
      intro w
      rw [dropUncond M dc hG htb.symm ht.symm, dropUncond M dc hG hab.symm ha.symm]
  rw [← average M dc hG htb.symm hab.symm hyb hya hweights z, mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [fixedCond M hab htb hw, union_comm A B]

theorem oneRole (dc : DoCalculus ι V) (hG : Acyclic G)
    {t y : ι} {A B : Finset ι} (hty : t ≠ y)
    (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (hcollapse : DSep G {y} B A ∨ DSep G {t} B ∅ ∧ DSep G A B ∅)
    (hmain : (t ∉ ancestors G {y} ∧ (DSep G {t} A ∅ ∨ DSep G {y} A ∅)) ∨
      (DSep (under G {t}) {t} {y} ∅ ∧ DSep G {t} {y} A))
    (x : ∀ i, V i) : pair M {t} {y} A B x = M.effect t y x := by
  rw [collapseInner M dc hG htb hya hyb hab hcollapse]
  rcases hmain with ⟨hna, h⟩ | ⟨hunder, h⟩
  · rw [effectNoAncestor M dc hG hty hna]
    have hweights : DSep G {y} A ∅ ∨ ∀ z, cond M.joint A {t} z = cond M.joint A ∅ z :=
      h.symm.imp_right fun ht => dropUncond M dc hG hta.symm ht.symm
    simpa only [union_empty] using
      average M dc hG hta.symm (by simp) hya (by simp) hweights x
  · rw [effectNoConfounding M dc hG hty hunder, ← obsTotal M hya.symm hta.symm x]
    refine sum_congr rfl fun z _ => ?_
    rw [union_comm A {t}, dropObs M dc hG (disjoint_singleton.mpr hty.symm) hya hta h.symm]

theorem bothRoles (dc : DoCalculus ι V) (hG : Acyclic G)
    {t y : ι} {A B : Finset ι} (hty : t ≠ y)
    (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (hunder : DSep (under G {t}) {t} {y} ∅) (habCI : DSep G A B {t})
    (hyCI : DSep G {t} {y} (A ∪ B)) (x : ∀ i, V i) :
    pair M {t} {y} A B x = M.effect t y x := by
  have ht := disjoint_union_right.mpr ⟨hta, htb⟩
  have hy := disjoint_union_right.mpr ⟨hya, hyb⟩
  unfold pair
  rw [effectNoConfounding M dc hG hty hunder, ← obsTotal M hy.symm ht.symm x]
  refine sum_congr rfl fun z _ => ?_
  rw [union_comm (A ∪ B) {t}, dropObs M dc hG (disjoint_singleton.mpr hty.symm) hy ht hyCI.symm,
    ← chain M A B {t}, dropObs M dc hG hab.symm htb.symm hta.symm habCI.symm, mul_assoc]

/- Separate a subset S of the first role and average it out. -/
theorem removePart (dc : DoCalculus ι V) (hG : Acyclic G)
    {T Y A B S : Finset ι}
    (hta : Disjoint T A) (hts : Disjoint T S)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hys : Disjoint Y S)
    (hab : Disjoint A B) (has : Disjoint A S) (hbs : Disjoint B S)
    (h : DSep G Y S (A ∪ B) ∨ DSep G B S A ∧ DSep G T S A)
    (x : ∀ i, V i) : pair M T Y (A ∪ S) B x = pair M T Y A B x := by
  have hsq := (disjoint_union_left.mpr ⟨has, hbs⟩).symm
  have hsp := (disjoint_union_left.mpr ⟨has, hts⟩).symm
  have hyq := disjoint_union_right.mpr ⟨hya, hyb⟩
  have hweights : DSep G Y S (A ∪ B) ∨
      ∀ w, cond M.joint S (A ∪ T) w = cond M.joint S (A ∪ B) w := by
    rcases h with h | ⟨hb, ht⟩
    · exact Or.inl h
    · right
      intro w
      rw [union_comm A T, union_comm A B,
        dropObs M dc hG hts.symm has.symm hta ht.symm,
        dropObs M dc hG hbs.symm has.symm hab.symm hb.symm]
  unfold pair
  rw [show A ∪ S ∪ B = A ∪ B ∪ S by rw [union_assoc, union_comm S B, ← union_assoc],
    sumOffUnion hsq.symm]
  refine sum_congr rfl fun z _ => ?_
  rw [← average M dc hG hsp hsq hys hyq hweights z, mul_sum, mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [← chain M A S T, fixedCond M has hts hw, fixedCond M hbs hts hw,
    union_comm (A ∪ B) S, mul_assoc, mul_left_comm (cond M.joint S (A ∪ T) w)]

theorem removeLeft (dc : DoCalculus ι V) (hG : Acyclic G)
    {T Y A B : Finset ι} {v : ι} (hv : v ∈ A)
    (hta : Disjoint T A) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hab : Disjoint A B)
    (h : DSep G Y {v} (A \ {v} ∪ B) ∨
      DSep G B {v} (A \ {v}) ∧ DSep G T {v} (A \ {v}))
    (x : ∀ i, V i) : pair M T Y A B x = pair M T Y (A \ {v}) B x := by
  have hs := singleton_subset_iff.mpr hv
  simpa only [sdiff_union_of_subset hs] using
    removePart M dc hG (disjoint_of_subset_right sdiff_subset hta)
      (disjoint_of_subset_right hs hta) (disjoint_of_subset_right sdiff_subset hya)
      hyb (disjoint_of_subset_right hs hya) (disjoint_of_subset_left sdiff_subset hab)
      sdiff_disjoint (disjoint_of_subset_right hs hab.symm) h x

end

section
variable {n : ℕ} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem bindingRemove (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have sub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases hj : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact sdiff_subset
    · rw [remove, Function.update_of_ne hj]
  refine ⟨?_, ?_, fun j k hjk => disjoint_of_subset_left (sub j)
    (disjoint_of_subset_right (sub k) (hr.disjoint j k hjk))⟩
  · have h0 : ∀ j : Fin 2, (0 : Fin 4) ≠ j.succ.succ := by decide
    rw [remove, Function.update_of_ne (h0 i), hr.treatment]
  · have h1 : ∀ j : Fin 2, (1 : Fin 4) ≠ j.succ.succ := by decide
    rw [remove, Function.update_of_ne (h1 i), hr.outcome]

variable {G : Graph (Fin n)} {V : Fin n → Type} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] (M : Model G V)

theorem baseValid (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (hc : C_1.HoldsSets G R) (x : ∀ i, V i) :
    pair M (R 0) (R 1) (R 2) (R 3) x = M.effect t y x := by
  have hty : t ≠ y := by
    simpa [hr.treatment, hr.outcome] using hr.disjoint 0 1 (by decide)
  have hta := hr.disjoint 0 2 (by decide)
  have htb := hr.disjoint 0 3 (by decide)
  have hya := hr.disjoint 1 2 (by decide)
  have hyb := hr.disjoint 1 3 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  rw [hr.treatment] at hta htb
  rw [hr.outcome] at hya hyb
  rw [hr.treatment, hr.outcome]
  simp [C_1, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment, hr.outcome] at hc
  rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', h''⟩
  · exact oneRole M dc hG hty hta htb hya hyb hab h (Or.inl h') x
  · exact oneRole M dc hG hty hta htb hya hyb hab h (Or.inr h') x
  · rw [pair_comm]
    exact oneRole M dc hG hty htb hta hyb hya hab.symm h (Or.inl h') x
  · rw [pair_comm]
    exact oneRole M dc hG hty htb hta hyb hya hab.symm h (Or.inr h') x
  · exact bothRoles M dc hG hty hta htb hya hyb hab h h' h'' x

theorem stepEqual (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D_1 i).HoldsSets G (isolateRole R i v)) (x : ∀ j, V j) :
    pair M (R 0) (R 1) (R 2) (R 3) x = pair M (remove R i v 0) (remove R i v 1) (remove R i v 2) (remove R i v 3) x := by
  have hya := hr.disjoint 1 2 (by decide)
  have hyb := hr.disjoint 1 3 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · simp [D_1, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
    exact removeLeft M dc hG (A := R 2) (v := v) hv
      (hr.disjoint 0 2 (by decide)) hya hyb hab hd x
  · simp [D_1, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
    rw [pair_comm, pair_comm M (remove R 1 v 0)]
    apply removeLeft M dc hG (A := R 3) (v := v) hv
      (hr.disjoint 0 3 (by decide)) hyb hya hab.symm _ x
    rw [union_comm (R 3 \ {v}) (R 2)]
    exact hd

end


theorem prunedPair {n : ℕ} {G : Graph (Fin n)} {V : Fin n → Type}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] (M : Model G V)
    (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    {R : Fin 4 → Finset (Fin n)} {t y : Fin n} (hr : Binding R t y)
    (hc : Crit.Pruned C_1 D_1 G R) (x : ∀ i, V i) :
    pair M (R 0) (R 1) (R 2) (R 3) x = M.effect t y x := by
  induction hc with
  | base R h => exact baseValid M dc hG hr h x
  | step R i v hv hd _ ih =>
    rw [stepEqual M dc hG hr i v hv hd x]
    exact ih (bindingRemove hr i v)

end Marginal

/- When the paths from T to Y have been cut at A, restoring incoming
   edges at A cannot create a path from T if T has no path to A. -/
section PathFacts
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {T A Y : Finset ι}

lemma restoreParents (d : DSep (bar G (T ∪ A)) T Y ∅)
    (ha : Disjoint T (ancestors G A)) : Disjoint T (ancestors G Y) := by
  have hn := sepNoAnc d (by simp) (by simp)
  have cover : ∀ i ∈ ancestors G Y,
      i ∈ ancestors (bar G (T ∪ A)) Y ∨ i ∈ ancestors G A := by
    apply ancInd
    · exact fun _ hi => Or.inl (seed _ _ hi)
    intro i j hi hj
    rcases hi with hi | hi
    · by_cases h : i ∈ A
      · exact Or.inr (parentAnc (seed _ _ h) hj)
      · have ht := disjoint_left.mp hn.symm hi
        exact Or.inl (parentAnc hi (by simpa [bar, ht, h] using hj))
    · exact Or.inr (parentAnc hi hj)
  exact disjoint_left.mpr fun i hi hy =>
    (cover i hy).elim (disjoint_left.mp hn hi) (disjoint_left.mp ha hi)

lemma mediated (hta : Disjoint T A) (d : DSep (bar G (T ∪ A)) T Y ∅) :
    Disjoint T (ancestors (bar G A) Y) := by
  have e : bar (bar G A) (T ∪ A) = bar G (T ∪ A) := by
    funext i
    by_cases hi : i ∈ A <;> simp [bar, hi]
  apply restoreParents (A := A)
  · rwa [e]
  · exact disjoint_left.mpr fun _ hi => barredAnc (disjoint_left.mp hta hi)

end PathFacts

section Shape
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B S : Finset ι}

noncomputable def pairAvg (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, K M ∅ A T z * (K M ∅ B T z * innerK M T Y (A ∪ B) z)

lemma evalShape (R : Fin 4 → Finset ι) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = pairAvg M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob]
  have inner (T Y E : Finset ι) (z : ∀ i, V i) :
      innerK M T Y E z = ∑ w ∈ off T z,
        K M ∅ T ∅ w * K M ∅ Y (T ∪ E) w := (block T z
          (fun w => K M ∅ T ∅ w * K M ∅ Y (T ∪ E) w)).symm
  simp only [pairAvg, inner, obs, off]

lemma pairSwap (T Y A B : Finset ι) (x : ∀ i, V i) :
    pairAvg M T Y A B x = pairAvg M T Y B A x := by
  unfold pairAvg
  rw [union_comm A B]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

/- Average the additional set S using its original treatment weight.
   In the second case both versions of the weight reduce to P(S | A). -/
lemma sumExtra (hty : Disjoint T Y) (hta : Disjoint T A)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hts : Disjoint T S) (hys : Disjoint Y S) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (d : DSep G Y S (T ∪ (A ∪ B)) ∨ DSep G (T ∪ B) S A)
    (x : ∀ i, V i) :
    ∑ s : ∀ i : ↥S, V i.val, K M ∅ S (T ∪ A) (put x S s) *
      innerK M T Y (S ∪ (A ∪ B)) (put x S s) = innerK M T Y (A ∪ B) x := by
  have hs := disjoint_union_right.mpr ⟨hts.symm, disjoint_union_right.mpr ⟨hsa, hsb⟩⟩
  rw [swapInner M hts.symm]
  unfold innerK
  refine sum_congr rfl fun t _ => ?_
  apply congrArg (fun q : ℝ => K M ∅ T ∅ (put x T t) * q)
  rcases d with d | d
  · exact eraseGiven M dc hG hys
      (disjoint_union_right.mpr ⟨hty.symm, disjoint_union_right.mpr ⟨hya, hyb⟩⟩)
      hs (disjoint_union_right.mpr ⟨hts.symm, hsa⟩) d x (put x T t)
  · have dt : DSep G T S A :=
      sepShrink d (fun _ => Subset.rfl) subset_union_left Subset.rfl Subset.rfl
        subset_union_right
    have c₁ := independent M dc hG hts.symm hsa hta dt.symm
    have c₂ := independent M dc hG (disjoint_union_right.mpr ⟨hts.symm, hsb⟩)
      hsa (disjoint_union_left.mpr ⟨hta, hab.symm⟩) d.symm
    rw [total M (disjoint_empty_right _) hys.symm hs (put x T t)]
    refine sum_congr rfl fun s _ => ?_
    have e : T ∪ (A ∪ B) = (T ∪ B) ∪ A := by rw [union_comm A B, union_assoc]
    rw [c₁, e, c₂, put_comm hts, unchanged M (disjoint_empty_right _) hts hta]

/- Removing S from the first summed role leaves the value unchanged. -/
lemma removePart (hty : Disjoint T Y) (hta : Disjoint T A)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hts : Disjoint T S) (hys : Disjoint Y S) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (d : DSep G Y S (T ∪ (A ∪ B)) ∨ DSep G (T ∪ B) S A)
    (x : ∀ i, V i) : pairAvg M T Y (A ∪ S) B x = pairAvg M T Y A B x := by
  have hs := disjoint_union_right.mpr ⟨hsa, hsb⟩
  unfold pairAvg
  rw [show A ∪ S ∪ B = S ∪ (A ∪ B) by rw [union_comm A S, union_assoc],
    off_union hs]
  refine sum_congr rfl fun z _ => ?_
  rw [block, ← sumExtra M dc hG hty hta hya hyb hab hts hys hsa hsb d z,
    mul_sum, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [chain M A S, union_comm A T,
    unchanged M (disjoint_empty_right _) hsa hts.symm,
    unchanged M (disjoint_empty_right _) hsb hts.symm]
  ring

/- Integrating out an entire role gives the ordinary front-door sum. -/
lemma toSingle (hty : Disjoint T Y) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (d : DSep G Y B (T ∪ A) ∨ DSep G B (T ∪ A) ∅) (x : ∀ i, V i) :
    pairAvg M T Y A B x = mix M T Y A ∅ x := by
  have cancel := sumExtra (A := ∅) M dc hG hty (by simp) (by simp) hya
    (by simp) htb hyb (by simp) hab.symm (by simpa using d.imp_right DSep.symm)
  simp only [empty_union, union_empty] at cancel
  unfold pairAvg mix
  rw [union_comm A B, off_union hab.symm, block]
  simp only [union_empty]
  refine sum_congr rfl fun a _ => ?_
  rw [block, ← cancel (put x A a), mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [unchanged M (disjoint_empty_right _) hab.symm htb.symm]

/- Conditionally independent roles give exactly the joint mediator weight. -/
lemma toJoint (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (d : DSep G A B T) (Y : Finset ι) (x : ∀ i, V i) :
    pairAvg M T Y A B x = mix M T Y (A ∪ B) ∅ x := by
  unfold pairAvg mix
  rw [block]
  simp only [union_empty]
  refine sum_congr rfl fun a _ => ?_
  rw [chain M A B, independent M dc hG hab.symm htb.symm hta.symm d.symm, mul_assoc]

lemma noMediator (hty : Disjoint T Y) (hta : Disjoint T A) (hya : Disjoint Y A)
    (d : DSep G T A ∅ ∨ DSep G Y A T)
    (hn : Disjoint T (ancestors G Y)) (x : ∀ i, V i) :
    mix M T Y A ∅ x = K M T Y ∅ x := by
  rw [cancelA M dc hG hta (by simp) hya (by simp) (by simp) hty (by simpa using d),
    noEffect M dc hG hty.symm hn, total M (disjoint_empty_right _) hty
      (disjoint_empty_right _) x]
  simp only [innerK, union_empty]

lemma frontDoor (hty : Disjoint T Y) (hta : Disjoint T A) (hya : Disjoint Y A)
    (dm : DSep (bar G (T ∪ A)) T Y ∅) (dt : DSep (under G T) T A ∅)
    (dy : DSep (under G A) A Y T) (x : ∀ i, V i) :
    mix M T Y A ∅ x = K M T Y ∅ x :=
  front M dc hG hty hta hya (by simp) (by simp) (by simp)
    dt.symm (mediated hta dm) (by simpa using dy.symm) (by simp) (by simp)
    (fun _ => rfl) x

lemma caseNull (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (d : DSep G Y (A ∪ B) T) (dm : DSep (bar G T) T Y ∅) (x : ∀ i, V i) :
    pairAvg M T Y A B x = K M T Y ∅ x := by
  have da : DSep G Y A T :=
    sepShrink d (fun _ => Subset.rfl) Subset.rfl subset_union_left Subset.rfl
      subset_union_right
  have db : DSep G Y B (T ∪ A) :=
    sepShrink d (fun _ => Subset.rfl) Subset.rfl subset_union_right subset_union_left
      (union_subset subset_union_right (fun _ h =>
        mem_union_left _ (mem_union_right _ (mem_union_left _ h))))
  rw [toSingle M dc hG hty htb hya hyb hab (Or.inl db)]
  exact noMediator M dc hG hty hta hya (Or.inr da)
    (restoreParents (A := ∅) (by simpa using dm) (by simp)) x

lemma caseSingle (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (dw : DSep G Y B (T ∪ A) ∨ DSep G B (T ∪ A) ∅)
    (dm : DSep (bar G (T ∪ A)) T Y ∅)
    (d : DSep G T A ∅ ∨ DSep (under G T) T A ∅ ∧ DSep (under G A) A Y T)
    (x : ∀ i, V i) : pairAvg M T Y A B x = K M T Y ∅ x := by
  rw [toSingle M dc hG hty htb hya hyb hab dw]
  rcases d with d | ⟨dt, dy⟩
  · exact noMediator M dc hG hty hta hya (Or.inl d)
      (restoreParents dm (sepNoAnc d (by simp) (by simp))) x
  · exact frontDoor M dc hG hty hta hya dm dt dy x

lemma directValue (R : Fin 4 → Finset ι) (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (sing : ∃ t, R 0 = {t})
    (hc : C.HoldsSets G R) (x : ∀ i, V i) :
    pairAvg M (R 0) (R 1) (R 2) (R 3) x = K M (R 0) (R 1) ∅ x := by
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty] at hc
  have hty := hr 0 1 (by decide)
  have hta := hr 0 2 (by decide)
  have htb := hr 0 3 (by decide)
  have hya := hr 1 2 (by decide)
  have hyb := hr 1 3 (by decide)
  have hab := hr 2 3 (by decide)
  rcases hc with ⟨d, dm⟩ | ⟨dw, dm, d⟩ | ⟨dw, dm, d⟩ | ⟨d, dm, dt, dy⟩ |
    ⟨d, dt, dy⟩ | ⟨dw, dt, dy⟩ | ⟨dw, dt, dy⟩
  · exact caseNull M dc hG hty hta htb hya hyb hab d dm x
  · exact caseSingle M dc hG hty hta htb hya hyb hab dw dm d x
  · rw [pairSwap]
    exact caseSingle M dc hG hty htb hta hyb hya hab.symm dw dm d x
  · rw [toJoint M dc hG hta htb hab d]
    exact frontDoor M dc hG hty (disjoint_union_right.mpr ⟨hta, htb⟩)
      (disjoint_union_right.mpr ⟨hya, hyb⟩) dm dt dy x
  · rw [toJoint M dc hG hta htb hab d]
    exact mixBarEmpty M dc hG sing hty (disjoint_union_right.mpr ⟨hta, htb⟩)
      (disjoint_union_right.mpr ⟨hya, hyb⟩) dt.symm dy x
  · rw [toSingle M dc hG hty htb hya hyb hab dw]
    exact mixBarEmpty M dc hG sing hty hta hya dt.symm dy x
  · rw [pairSwap, toSingle M dc hG hty hta hyb hya hab.symm dw]
    exact mixBarEmpty M dc hG sing hty htb hyb dt.symm dy x

lemma pruneEqual (R : Fin 4 → Finset ι) (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (i : Fin 2) (v : ι) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (x : ∀ i, V i) :
    pairAvg M (R 0) (R 1) (R 2) (R 3) x =
      pairAvg M (remove R i v 0) (remove R i v 1) (remove R i v 2) (remove R i v 3) x := by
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
    exact removePart M dc hG (hp 0 1 (by decide)) (hp 0 2 (by decide))
      (hp 1 2 (by decide)) (hp 1 3 (by decide)) (hp 2 3 (by decide))
      (hs 0).symm (hs 1).symm (hs 2) (hs 3) hd x
  · simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
      roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    change remove R (1 : Fin 2) v 3 ∪ {v} = R 3 at restore
    rw [← restore, pairSwap, pairSwap M (remove R 1 v 0)]
    apply removePart M dc hG (hp 0 1 (by decide)) (hp 0 3 (by decide))
      (hp 1 3 (by decide)) (hp 1 2 (by decide)) (hp 3 2 (by decide))
      (hs 0).symm (hs 1).symm (hs 3) (hs 2) _ x
    rw [union_comm (remove R 1 v 3) (remove R 1 v 2)]
    exact hd

end Shape

section Steps
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B S : Finset ι}

lemma casesFour (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

omit [Fintype ι] in
lemma regroupSame (R : Fin 4 → Finset ι) :
    regroup ![[0], [1], [2], [3]] R = R := by
  funext i
  rcases casesFour i with rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]

omit [Fintype ι] in
lemma regroupParts (R : Fin 5 → Finset ι) :
    regroup ![[0], [1], [2, 3], [4]] R = ![R 0, R 1, R 2 ∪ R 3, R 4] := by
  funext i
  rcases casesFour i with rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]

omit [Fintype ι] in
lemma regroupTransfer (R : Fin 5 → Finset ι) :
    regroup ![[0], [1], [2], [3, 4]] R = ![R 0, R 1, R 2, R 3 ∪ R 4] := by
  funext i
  rcases casesFour i with rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]

omit [Fintype ι] [DecidableEq ι] in
lemma fourDisjoint (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B) :
    ∀ i j : Fin 4, i ≠ j → Disjoint (![T, Y, A, B] i) (![T, Y, A, B] j) := by
  intro i j hij
  rcases casesFour i with rfl | rfl | rfl | rfl <;>
    rcases casesFour j with rfl | rfl | rfl | rfl <;>
    first | exact (hij rfl).elim | exact hty | exact hta | exact htb | exact hya |
      exact hyb | exact hab | exact hty.symm | exact hta.symm | exact htb.symm |
      exact hya.symm | exact hyb.symm | exact hab.symm

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

/- Step 1. After Rule 1 removes T from the outcome factor, its
   average over the copied treatment is its unchanged value. -/
lemma marginalizeCopy (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (d : DSep G Y T (A ∪ B)) (x : ∀ i, V i) :
    pairAvg M T Y A B x = Marginal.pair M T Y A B x := by
  have e (z : ∀ i, V i) : innerK M T Y (A ∪ B) z = K M ∅ Y (A ∪ B) z :=
    eraseGiven M dc hG hty.symm (disjoint_union_right.mpr ⟨hya, hyb⟩)
      (disjoint_union_right.mpr ⟨hta, htb⟩) (disjoint_empty_right _) d z z
  simp only [pairAvg, Marginal.pair, e, obs]

/- Steps 2 and 3. Split the joint law in the order S, A.
   Independence from T makes the first factor unconditional. -/
lemma splitFlat (hts : Disjoint T S) (d : DSep G T S ∅)
    (Y A : Finset ι) (x : ∀ i, V i) :
    mix M T Y (A ∪ S) ∅ x = flat M T Y A S x := by
  have ci : ∀ z, K M ∅ S T z = K M ∅ S ∅ z := by
    simpa only [union_empty] using
      independent M dc hG hts.symm (by simp) (by simp) d.symm
  unfold mix flat
  rw [block]
  simp only [union_empty]
  refine sum_congr rfl fun a _ => ?_
  have factor (z : ∀ i, V i) : K M ∅ (A ∪ S) T z =
      K M ∅ S ∅ z * K M ∅ A (T ∪ S) z := by
    rw [union_comm A S, chain M S A, ci, union_comm S T]
  rw [factor, mul_assoc, mul_left_comm]

end Steps

section SplitSteps
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

/- In both split steps the conditional front-door formula can itself
   be pruned and then regrouped. Rule 1 gives P(S | T,B) = P(S | B),
   so the chain rule moves S from the first role into the second. -/
lemma viaValue (R : Fin 4 → Finset (Fin n))
    (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (sing : ∃ t, R 0 = {t})
    (hc : GraphCond.via 0 W_2_1 ![[0], [1], [2], [3, 4]] (C_2_1.pruned D_2_1) n G R)
    (x : ∀ i, V i) :
    flat M (R 0) (R 1) (R 2) (R 3) x = K M (R 0) (R 1) ∅ x := by
  obtain ⟨S, hs, hw, hp⟩ := hc
  change S ⊆ R 2 at hs
  simp only [W_2_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  change DSep G (R 0) S (R 3) at hw
  rw [regroupTransfer] at hp
  change Crit.Pruned C_2 D_2 G ![R 0, R 1, R 2 \ S, R 3 ∪ S] at hp
  have hta := hr 0 2 (by decide)
  have htb := hr 0 3 (by decide)
  have hya := hr 1 2 (by decide)
  have hab := hr 2 3 (by decide)
  have hts := Finset.disjoint_of_subset_right hs hta
  have hsb := Finset.disjoint_of_subset_left hs hab
  have sub : R 2 \ S ⊆ R 2 := sdiff_subset
  have hq := fourDisjoint (hr 0 1 (by decide))
    (Finset.disjoint_of_subset_right sub hta)
    (disjoint_union_right.mpr ⟨htb, hts⟩)
    (Finset.disjoint_of_subset_right sub hya)
    (disjoint_union_right.mpr ⟨hr 1 3 (by decide), Finset.disjoint_of_subset_right hs hya⟩)
    (disjoint_union_right.mpr ⟨Finset.disjoint_of_subset_left sub hab, sdiff_disjoint⟩)
  have result := prunedValue M dc hG _ hq sing hp x
  change flat M (R 0) (R 1) (R 2 \ S) (R 3 ∪ S) x = K M (R 0) (R 1) ∅ x at result
  rw [transfer M dc hG htb hts hsb hw, sdiff_union_of_subset hs] at result
  exact result

lemma fullValue (R : Fin 4 → Finset (Fin n))
    (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (sing : ∃ t, R 0 = {t})
    (hc : H_2 n G R) (x : ∀ i, V i) :
    flat M (R 0) (R 1) (R 2) (R 3) x = K M (R 0) (R 1) ∅ x := by
  unfold H_2 at hc
  induction hc with
  | base R hc =>
    rcases hc with h | h
    · exact baseValue M dc hG R hr sing h x
    · exact viaValue M dc hG R hr sing h x
  | step R i v hv hd _ ih =>
    obtain ⟨ht, hy⟩ := removeTY R i v
    rw [stepValue M dc hG R hr i v hv hd x,
      ih (stillDisjoint R hr i v) (by rw [ht]; exact sing), ht, hy]

variable {T Y A B S : Finset (Fin n)}

lemma splitValue (sing : ∃ t, T = {t}) (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hs : S ⊆ B) (ds : DSep G T S ∅) (d : DSep G A B T)
    (hc : H_2 n G ![T, Y, A ∪ (B \ S), S])
    (x : ∀ i, V i) : pairAvg M T Y A B x = K M T Y ∅ x := by
  have hts := Finset.disjoint_of_subset_right hs htb
  have hys := Finset.disjoint_of_subset_right hs hyb
  have ht := disjoint_union_right.mpr ⟨hta, Finset.disjoint_of_subset_right
    (show B \ S ⊆ B from sdiff_subset) htb⟩
  have hy := disjoint_union_right.mpr ⟨hya, Finset.disjoint_of_subset_right
    (show B \ S ⊆ B from sdiff_subset) hyb⟩
  have hdis : Disjoint (A ∪ (B \ S)) S :=
    disjoint_union_left.mpr ⟨Finset.disjoint_of_subset_right hs hab, sdiff_disjoint⟩
  have hr := fourDisjoint hty ht hts hy hys hdis
  have e : A ∪ B = A ∪ (B \ S) ∪ S := by rw [union_assoc, sdiff_union_of_subset hs]
  rw [toJoint M dc hG hta htb hab d, e, splitFlat M dc hG hts ds]
  exact fullValue M dc hG _ hr sing hc x

end SplitSteps

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hr hc card M x
  have rules := dc n card
  rw [evalShape]
  unfold H at hc
  induction hc with
  | step R i v hv hd _ ih =>
    rw [pruneEqual M rules hG R hr.disjoint i v hv hd x]
    exact ih (Marginal.bindingRemove hr i v)
  | base R h =>
    have hty := hr.disjoint 0 1 (by decide)
    have hta := hr.disjoint 0 2 (by decide)
    have htb := hr.disjoint 0 3 (by decide)
    have hya := hr.disjoint 1 2 (by decide)
    have hyb := hr.disjoint 1 3 (by decide)
    have hab := hr.disjoint 2 3 (by decide)
    have sing : ∃ t, R 0 = {t} := ⟨t, hr.treatment⟩
    have effect : K M (R 0) (R 1) ∅ x = M.effect t y x := by
      rw [hr.treatment, hr.outcome, M.effect_eq_cond hG]
      rfl
    simp only [GraphCond.or, Crit.sets, Crit.pruned, GraphCond.viaWhole,
      GraphCond.via] at h
    rcases h with h | ⟨dw, hc⟩ | ⟨S, hs, dw, hc⟩ | ⟨S, hs, dw, hc⟩
    · exact (directValue M rules hG R hr.disjoint sing h x).trans effect
    · rw [regroupSame] at hc
      simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
        bar_empty, under_empty] at dw
      rw [marginalizeCopy M rules hG hty hta htb hya hyb dw]
      exact Marginal.prunedPair M rules hG hr hc x
    · rw [regroupParts] at hc
      change S ⊆ R 3 at hs
      change H_2 n G ![R 0, R 1, R 2 ∪ (R 3 \ S), S] at hc
      simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
        bar_empty, under_empty] at dw
      change DSep G (R 0) S ∅ ∧ DSep G (R 2) ((R 3 \ S) ∪ S) (R 0) at dw
      rw [sdiff_union_of_subset hs] at dw
      exact (splitValue M rules hG sing hty hta htb hya hyb hab hs dw.1 dw.2 hc x).trans effect
    · rw [regroupParts] at hc
      change S ⊆ R 2 at hs
      change H_2 n G ![R 0, R 1, (R 2 \ S) ∪ R 3, S] at hc
      rw [union_comm (R 2 \ S) (R 3)] at hc
      simp only [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
        bar_empty, under_empty] at dw
      change DSep G (R 0) S ∅ ∧ DSep G (R 3) ((R 2 \ S) ∪ S) (R 0) at dw
      rw [sdiff_union_of_subset hs] at dw
      rw [pairSwap]
      exact (splitValue M rules hG sing hty htb hta hyb hya hab.symm hs dw.1 dw.2 hc x).trans effect



end Aux23

open Aux11 (q avg q_off q_chain avg_total avg_uncond avg_ignore avg_pair avg_split obs obs_empty)

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B D Z : Finset ι}

private theorem avgSwap (hab : Disjoint A B) (f : (∀ i, V i) → ℝ) :
    avg A (q M ∅ A ∅) (avg B (q M ∅ B ∅) f) =
      avg B (q M ∅ B ∅) (avg A (q M ∅ A ∅) f) := by
  funext x
  rw [avg_pair M hab (by simp), avg_pair M hab.symm (by simp), union_comm A B]
  exact sum_congr rfl fun z _ => mul_left_comm _ _ _

private theorem avgChainSwap (hab : Disjoint A B) (f : (∀ i, V i) → ℝ) :
    avg A (q M ∅ A ∅) (avg B (q M ∅ B A) f) =
      avg B (q M ∅ B ∅) (avg A (q M ∅ A B) f) := by
  have h := avg_split M (W := ∅) hab (disjoint_empty_right B) f
  have h' := avg_split M (W := ∅) hab.symm (disjoint_empty_right A) f
  simp only [union_empty] at h h'
  rw [← h, ← h', union_comm]

private noncomputable def value43 (T Y A B : Finset ι) : (∀ i, V i) → ℝ :=
  avg A (q M ∅ A T) (avg B (q M ∅ B ∅)
    (avg T (q M ∅ T ∅) (q M ∅ Y (B ∪ (T ∪ A)))))

variable (dc : DoCalculus ι V) (hg : Acyclic G)
include dc hg

private theorem averageB (hyt : Disjoint Y T) (hyb : Disjoint Y B)
    (htb : Disjoint T B) (hyD : Disjoint Y D) (htD : Disjoint T D)
    (hbD : Disjoint B D)
    (h : DSep G Y B (T ∪ D) ∨
      (q M ∅ B (T ∪ D) = q M ∅ B T ∧
        (DSep G T B ∅ ∨ DSep G Y T (B ∪ D)))) :
    avg B (q M ∅ B ∅) (avg T (q M ∅ T ∅) (q M ∅ Y (B ∪ (T ∪ D)))) =
      avg T (q M ∅ T ∅) (q M ∅ Y (T ∪ D)) := by
  have hb := disjoint_union_right.mpr ⟨htb.symm,hbD⟩
  have ht := disjoint_union_right.mpr ⟨htb,htD⟩
  rcases h with h | ⟨e,h⟩
  · rw [obs M dc hg hyb (disjoint_union_right.mpr ⟨hyt,hyD⟩) hb h,
      avgSwap M htb.symm,
      avg_ignore M (by simp) (by simp) hyb.symm hb]
  · rw [← avg_total M (X := ∅) (by simp) hyb.symm hb, e]
    rcases h with h | h
    · rw [obs_empty M dc hg htb.symm h.symm, avgSwap M htb]
    · rw [avgChainSwap M htb, union_left_comm B T D,
        obs M dc hg hyt (disjoint_union_right.mpr ⟨hyb,hyD⟩) ht h,
        avg_ignore M (by simp) (by simp) hyt.symm ht,
        avg_ignore M (by simp) htb hyt.symm ht]

private theorem mediator (hyt : Disjoint Y {t}) (hya : Disjoint Y A)
    (hat : Disjoint A {t}) (hy : Y = {y})
    (hn : t ∉ ancestors (bar G A) {y})
    (ha : DSep (under G {t}) A {t} ∅)
    (hor : DSep G A {t} ∅ ∨ DSep (under G A) Y A {t}) (x : ∀ i, V i) :
    avg A (q M ∅ A {t}) (avg {t} (q M ∅ {t} ∅) (q M ∅ Y ({t} ∪ A))) x =
      M.effect t y x := by
  subst Y
  have eqv : avg A (q M ∅ A {t})
      (avg {t} (q M ∅ {t} ∅) (q M ∅ {y} ({t} ∪ A))) x =
      Aux40.nested M {t} {y} A ∅ x := by
    rw [← Aux40.noControls]
    simp only [avg, q, M.doJoint_empty, Aux40.jointAvg, Aux40.meanY, union_empty]
  rw [eqv]
  rcases hor with h | h
  · exact Aux40.nestedNoEffect M dc hg hyt.symm hat.symm (by simp) hya (by simp)
      (by simp) (Aux40.no_anc_via hn h.symm) (.inl (by simpa using h)) x
  · exact Aux40.front M dc hg hyt.symm hat.symm (by simp) hya (by simp) (by simp)
      (Aux40.under_of_bar hya hn) (by simp) (by simp) ha.symm (by simpa using h.symm) x

end

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B D Z K L : Finset ι}

private theorem swapAvg (hab : Disjoint A B) (hbk : Disjoint B K)
    (hal : Disjoint A L) (f : (∀ i, V i) → ℝ) :
    avg A (q M ∅ A K) (avg B (q M ∅ B L) f) =
      avg B (q M ∅ B L) (avg A (q M ∅ A K) f) := by
  funext x
  rw [avg_pair M hab hbk, avg_pair M hab.symm hal, union_comm A B]
  exact sum_congr rfl fun z _ => mul_left_comm _ _ _

private theorem splitAvg (hab : Disjoint A B) (hbK : Disjoint B K)
    (f : (∀ i, V i) → ℝ) :
    avg (A ∪ B) (q M ∅ (A ∪ B) K) f =
      avg A (q M ∅ A K) (avg B (q M ∅ B (A ∪ K)) f) :=
  avg_split M hab hbK f

private theorem eval43 (R : Fin 4 → Finset ι)
    (hab : Disjoint (R 2) (R 3)) (htb : Disjoint (R 0) (R 3)) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = value43 M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob]
  rw [value43, avg_pair M hab (htb.symm)]
  simp only [avg, q, M.doJoint_empty, off]
  have e : R 0 ∪ (R 2 ∪ R 3) = R 3 ∪ (R 0 ∪ R 2) := by
    ext i; simp only [mem_union]; tauto
  rw [e]

variable (dc : DoCalculus ι V) (hg : Acyclic G)
include dc hg

private theorem base43 (R : Fin 4 → Finset ι) {t y : ι}
    (ht : R 0 = {t}) (hy : R 1 = {y})
    (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hc : C.HoldsSets G R) (x : ∀ i, V i) :
    value43 M (R 0) (R 1) (R 2) (R 3) x = M.effect t y x := by
  have hyt := hr 1 0 (by decide)
  have hya := hr 1 2 (by decide)
  have hyb := hr 1 3 (by decide)
  have hat := hr 2 0 (by decide)
  have htb := hr 0 3 (by decide)
  have hab := hr 2 3 (by decide)
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty, ht, hy, mem_singleton, exists_eq_left] at hc
  rw [ht] at hyt hat htb
  rw [hy] at hyt hya hyb
  rw [value43, ht, hy]
  rcases hc with ⟨hn,ha,hor,hb⟩ | ⟨hn,ha,hb⟩
  · have e := averageB M dc hg hyt hyb htb hya hat.symm hab.symm
    have h : avg (R 3) (q M ∅ (R 3) ∅)
        (avg {t} (q M ∅ {t} ∅) (q M ∅ {y} (R 3 ∪ ({t} ∪ R 2)))) =
        avg {t} (q M ∅ {t} ∅) (q M ∅ {y} ({t} ∪ R 2)) := by
      apply e
      rcases hb with h | ⟨h,h'⟩
      · exact .inl (by simpa only [union_comm] using h)
      · exact .inr ⟨(by simpa only [union_comm] using obs M dc hg hab.symm htb.symm hat h.symm),
          h'.imp_right (fun h => by simpa only [union_comm] using h)⟩
    rw [h]
    exact mediator M dc hg hyt hya hat rfl hn ha hor x
  · have e : q M ∅ {y} (R 3 ∪ ({t} ∪ R 2)) = q M ∅ {y} (R 3 ∪ {t}) := by
      have es : R 3 ∪ ({t} ∪ R 2) = R 2 ∪ (R 3 ∪ {t}) := by
        ext i; simp only [mem_union]; tauto
      rw [es]
      exact obs M dc hg hya (disjoint_union_right.mpr ⟨hyb,hyt⟩)
        (disjoint_union_right.mpr ⟨hab,hat⟩) ha
    have h := averageB M dc hg (D := ∅) hyt hyb htb (by simp) (by simp) (by simp)
    simp only [union_empty] at h
    have e' := h (by
      rcases hb with h | h | h
      · exact .inl h
      · exact .inr ⟨trivial,.inr h⟩
      · exact .inr ⟨trivial,.inl h⟩)
    rw [e, e', avg_uncond M (by simp) hyt.symm,
      avg_ignore M (by simp) hat hya.symm (by simp), M.effect_eq_cond hg,
      Aux40.unaffected dc hg M hn]
    simp only [q, M.doJoint_empty]

private theorem pruneMean (hzt : Disjoint Z T) (hzy : Disjoint Z Y)
    (hzE : Disjoint Z D) (hzK : Disjoint Z K) (htK : Disjoint T K)
    (hyt : Disjoint Y T) (hyE : Disjoint Y D) (htE : Disjoint T D)
    (hd : (q M ∅ Z K = q M ∅ Z (T ∪ D)) ∨ DSep G Y Z (T ∪ D)) :
    avg Z (q M ∅ Z K) (avg T (q M ∅ T ∅) (q M ∅ Y (Z ∪ (T ∪ D)))) =
      avg T (q M ∅ T ∅) (q M ∅ Y (T ∪ D)) := by
  rw [swapAvg M hzt htK (by simp)]
  have hz := disjoint_union_right.mpr ⟨hzt,hzE⟩
  rcases hd with h | h
  · rw [h, avg_total M (by simp) hzy hz]
  · rw [obs M dc hg hzy.symm (disjoint_union_right.mpr ⟨hyt,hyE⟩) hz h,
      avg_ignore M (by simp) hzK hzy hz]

omit dc hg in
private theorem avg_agree {S : Finset ι} {p f : (∀ i, V i) → ℝ}
    (hp : ∀ u v, (∀ i ∈ S, u i = v i) → p u = p v)
    (hf : ∀ u v, (∀ i ∈ S, u i = v i) → f u = f v)
    {x w : ∀ i, V i} (he : ∀ i ∈ S, x i = w i) :
    avg A p f x = avg A p f w := by
  apply Aux40.sum_agree A S he
  intro u v huv
  rw [hp u v (fun i hi => huv i (mem_union_right _ hi)),
    hf u v (fun i hi => huv i (mem_union_right _ hi))]

omit dc hg in
private theorem q_agree {S U W : Finset ι} {u v : ∀ i, V i}
    (hs : U ∪ W ⊆ S) (he : ∀ i ∈ S, u i = v i) :
    q M ∅ U W u = q M ∅ U W v := by
  simp only [q, M.doJoint_empty]
  exact cond_congr _ _ _ fun i hi => he i (hs hi)

omit dc hg in
private theorem avg_const (hzK : Disjoint Z K) (f : (∀ i, V i) → ℝ)
    (hf : ∀ x z, z ∈ off Z x → f z = f x) : avg Z (q M ∅ Z K) f = f := by
  funext x
  have hn := Aux11.sum_q M (X := ∅) (Y := ∅) (A := Z) (W := K)
    (by simp) (by simp) hzK x
  have one : q M ∅ ∅ K x = 1 := by
    simp only [q, cond, empty_union, div_self (M.marg_doJoint_pos _ _ _).ne']
  simp only [union_empty, one] at hn
  change (∑ z ∈ off Z x, q M ∅ Z K z * f z) = f x
  calc
    _ = ∑ z ∈ off Z x, q M ∅ Z K z * f x := by
      exact sum_congr rfl fun z hz => by rw [hf x z hz]
    _ = _ := by rw [← sum_mul, hn, one_mul]

omit dc hg in
private theorem mean_const (hzt : Disjoint Z T) (hzb : Disjoint Z B)
    (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzK : Disjoint Z K) :
    avg Z (q M ∅ Z K)
      (avg B (q M ∅ B ∅) (avg T (q M ∅ T ∅) (q M ∅ Y (T ∪ (B ∪ A))))) =
      avg B (q M ∅ B ∅) (avg T (q M ∅ T ∅) (q M ∅ Y (T ∪ (B ∪ A)))) := by
  apply avg_const M hzK
  intro x z hz
  let S := Y ∪ (T ∪ (B ∪ A))
  have he : ∀ i ∈ S, z i = x i := Aux11.off_agree hz
    (disjoint_union_right.mpr ⟨hzy,disjoint_union_right.mpr
      ⟨hzt,disjoint_union_right.mpr ⟨hzb,hza⟩⟩⟩)
  apply avg_agree (S := S) _ _ he
  · intro u v huv
    apply q_agree M _ huv
    intro i hi
    simp only [mem_union, notMem_empty, or_false] at hi
    exact mem_union_right _ (mem_union_right _ (mem_union_left _ hi))
  · intro u v huv
    apply avg_agree (S := S) _ _ huv
    · intro a b hab
      apply q_agree M _ hab
      intro i hi
      simp only [mem_union, notMem_empty, or_false] at hi
      exact mem_union_right _ (mem_union_left _ hi)
    · intro a b hab
      exact q_agree M Subset.rfl hab

private theorem pruneA43
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A)
    (hzb : Disjoint Z B) (hta : Disjoint T A) (htb : Disjoint T B)
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hab : Disjoint A B)
    (hd : DSep G Y Z (T ∪ (A ∪ B)) ∨
      (DSep G T Z A ∧ DSep G (T ∪ B) Z A)) :
    value43 M T Y (A ∪ Z) B = value43 M T Y A B := by
  have eqset : B ∪ (T ∪ (A ∪ Z)) = Z ∪ (T ∪ (B ∪ A)) := by
    ext i; simp only [mem_union]; tauto
  unfold value43
  rw [splitAvg M hza.symm hzt, eqset]
  rcases hd with hd | ⟨ht,hx⟩
  · have hyz := obs M dc hg hzy.symm
      (disjoint_union_right.mpr ⟨hyt,disjoint_union_right.mpr ⟨hyb,hya⟩⟩)
      (disjoint_union_right.mpr ⟨hzt,disjoint_union_right.mpr ⟨hzb,hza⟩⟩)
      (by simpa only [union_comm A B] using hd)
    rw [hyz, mean_const M hzt hzb hzy hza (disjoint_union_right.mpr ⟨hza,hzt⟩),
      union_left_comm B T A]
  · have et := obs M dc hg hzt hza hta ht.symm
    have ex := obs M dc hg (disjoint_union_right.mpr ⟨hzt,hzb⟩) hza
      (disjoint_union_left.mpr ⟨hta,hab.symm⟩) hx.symm
    rw [union_comm A T, et,
      swapAvg M hzb hab.symm (by simp),
      swapAvg M hzt hta (by simp)]
    have ev : q M ∅ Z A = q M ∅ Z (T ∪ (B ∪ A)) := by
      rw [← union_assoc, ex]
    rw [ev, avg_total M (by simp) hzy
      (disjoint_union_right.mpr ⟨hzt,disjoint_union_right.mpr ⟨hzb,hza⟩⟩)]
    rw [union_left_comm B T A]

private theorem pruneB43
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A)
    (hzb : Disjoint Z B) (hta : Disjoint T A) (htb : Disjoint T B)
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hab : Disjoint A B)
    (hd : DSep G (T ∪ A) Z B ∨ DSep G Y Z (T ∪ (A ∪ B))) :
    value43 M T Y A (B ∪ Z) = value43 M T Y A B := by
  have eqset : (B ∪ Z) ∪ (T ∪ A) = Z ∪ (T ∪ (B ∪ A)) := by
    ext i; simp only [mem_union]; tauto
  unfold value43
  rw [splitAvg M hzb.symm (by simp), union_empty, eqset]
  have hp : avg Z (q M ∅ Z B)
      (avg T (q M ∅ T ∅) (q M ∅ Y (Z ∪ (T ∪ (B ∪ A))))) =
      avg T (q M ∅ T ∅) (q M ∅ Y (T ∪ (B ∪ A))) := by
    apply pruneMean M dc hg hzt hzy (disjoint_union_right.mpr ⟨hzb,hza⟩)
      hzb htb hyt (disjoint_union_right.mpr ⟨hyb,hya⟩)
      (disjoint_union_right.mpr ⟨htb,hta⟩)
    rcases hd with h | h
    · left
      have e := obs M dc hg (disjoint_union_right.mpr ⟨hzt,hza⟩) hzb
        (disjoint_union_left.mpr ⟨htb,hab⟩) h.symm
      have es : T ∪ (B ∪ A) = (T ∪ A) ∪ B := by
        ext i; simp only [mem_union]; tauto
      rw [es, e]
    · exact .inr (by simpa only [union_comm A B] using h)
  rw [hp, union_left_comm B T A]
end

section BindingProofs
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {t y : Fin n} {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem remove43 (dc : DoCalculus (Fin n) V) (hg : Acyclic G)
    (hr : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  have hr' := Aux40.removeBinding hr i v
  rw [eval43 M R (hr.disjoint 2 3 (by decide)) (hr.disjoint 0 3 (by decide)),
      eval43 M _ (hr'.disjoint 2 3 (by decide)) (hr'.disjoint 0 3 (by decide))]
  have hyt := hr.disjoint 1 0 (by decide)
  have ht := hr.disjoint 0 2 (by decide)
  have ht' := hr.disjoint 0 3 (by decide)
  have hy := hr.disjoint 1 2 (by decide)
  have hy' := hr.disjoint 1 3 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
  · change v ∈ R 2 at hv
    have hv' := singleton_subset_iff.mpr hv
    change value43 M (R 0) (R 1) (R 2) (R 3) x =
      value43 M (R 0) (R 1) (R 2 \ {v}) (R 3) x
    have e := pruneA43 M dc hg (disjoint_of_subset_left hv' ht.symm)
      (disjoint_of_subset_left hv' hy.symm) (disjoint_sdiff (t := R 2))
      (disjoint_of_subset_left hv' hab) (disjoint_of_subset_right sdiff_subset ht) ht'
      hyt (disjoint_of_subset_right sdiff_subset hy) hy'
      (disjoint_of_subset_left sdiff_subset hab)
    simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    have eqv := e hd
    rw [sdiff_union_of_subset hv'] at eqv
    exact congrFun eqv x
  · change v ∈ R 3 at hv
    have hv' := singleton_subset_iff.mpr hv
    change value43 M (R 0) (R 1) (R 2) (R 3) x =
      value43 M (R 0) (R 1) (R 2) (R 3 \ {v}) x
    have e := pruneB43 M dc hg (disjoint_of_subset_left hv' ht'.symm)
      (disjoint_of_subset_left hv' hy'.symm) (disjoint_of_subset_left hv' hab.symm)
      (disjoint_sdiff (t := R 3)) ht (disjoint_of_subset_right sdiff_subset ht')
      hyt hy (disjoint_of_subset_right sdiff_subset hy')
      (disjoint_of_subset_right sdiff_subset hab)
    simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
    have eqv := e hd
    rw [sdiff_union_of_subset hv'] at eqv
    exact congrFun eqv x

private theorem via1 (dc : DoCalculus (Fin n) V) (hg : Acyclic G)
    (hr : Binding R t y) (hw : W_1.HoldsSets G R) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (Aux11.F.bindSets R).eval M.joint x := by
  have hab := hr.disjoint 2 3 (by decide)
  have htb := hr.disjoint 0 3 (by decide)
  rw [eval43 M R hab htb, Aux11.eval_value M R hab htb]
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  unfold value43 Aux11.value
  have e := obs M dc hg (hr.disjoint 1 0 (by decide))
    (disjoint_union_right.mpr ⟨hr.disjoint 1 2 (by decide),hr.disjoint 1 3 (by decide)⟩)
    (disjoint_union_right.mpr ⟨hr.disjoint 0 2 (by decide),htb⟩) hw
  rw [union_left_comm (R 3) (R 0) (R 2), union_comm (R 3) (R 2), e,
    avg_ignore M (by simp) (by simp) (hr.disjoint 0 1 (by decide))
      (disjoint_union_right.mpr ⟨hr.disjoint 0 2 (by decide),htb⟩)]

private theorem via2 (dc : DoCalculus (Fin n) V) (hg : Acyclic G)
    (hr : Binding R t y) (hw : W_2.HoldsSets G R) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (Aux40.F.bindSets R).eval M.joint x := by
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  have e := Aux40.observe dc hg M (hr.disjoint 0 3 (by decide))
    (disjoint_empty_right _) (disjoint_empty_right _) hw
  simp only [union_empty] at e
  simp only [F, Aux40.F, Formula.bindSets, biUnion_insert, singleton_biUnion,
    biUnion_empty, SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, e]

private theorem emptyRoles (R : Fin 4 → Finset (Fin n)) :
    regroup (k := 4) (l := 4) ![[0], [1], [2], []] R = ![R 0,R 1,R 2,∅] := by
  funext i
  rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i with
    rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]

private theorem emptyBinding (hr : Binding R t y) : Binding ![R 0,R 1,R 2,∅] t y := by
  refine ⟨hr.treatment,hr.outcome,?_⟩
  exact Aux23.fourDisjoint (hr.disjoint 0 1 (by decide)) (hr.disjoint 0 2 (by decide))
    (by simp) (hr.disjoint 1 2 (by decide)) (by simp) (by simp)

private theorem via3 (dc : DoCalculus (Fin n) V) (hg : Acyclic G)
    (hr : Binding R t y) (hw : W_3.HoldsSets G R) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x =
      (Aux23.F.bindSets ![R 0,R 1,R 2,∅]).eval M.joint x := by
  simp only [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  have e := pruneB43 M dc hg (hr.disjoint 3 0 (by decide))
    (hr.disjoint 3 1 (by decide)) (hr.disjoint 3 2 (by decide)) (disjoint_empty_right _)
    (hr.disjoint 0 2 (by decide)) (disjoint_empty_right _)
    (hr.disjoint 1 0 (by decide)) (hr.disjoint 1 2 (by decide))
    (disjoint_empty_right _) (disjoint_empty_right _)
    (.inr (by simpa only [union_empty, empty_union, union_comm] using hw))
  rw [empty_union] at e
  rw [eval43 M R (hr.disjoint 2 3 (by decide)) (hr.disjoint 0 3 (by decide)),congrFun e x]
  have hr' := emptyBinding hr
  have ev := eval43 M _ (hr'.disjoint 2 3 (by decide)) (hr'.disjoint 0 3 (by decide)) x
  change (F.bindSets ![R 0,R 1,R 2,∅]).eval M.joint x =
    value43 M (R 0) (R 1) (R 2) ∅ x at ev
  rw [← ev]
  have one (K : Finset (Fin n)) (z : ∀ j, V j) : cond M.joint ∅ K z = 1 := by
    rw [cond, empty_union, div_self (Aux40.positive M _ _).ne']
  simp only [F, Aux23.F, Formula.bindSets, biUnion_insert, singleton_biUnion,
    biUnion_empty]
  let inner : SetFormula (Fin n) := .sum (R 0)
    (.mul (.prob (R 0) ∅) (.prob (R 1) (R 0 ∪ (R 2 ∪ ∅))))
  change (SetFormula.sum (R 2 ∪ ∅)
    (.mul (.prob (R 2) (R 0)) (.mul (.prob ∅ ∅) inner))).eval M.joint x =
    (SetFormula.sum (R 2 ∪ ∅)
    (.mul (.prob (R 2) (R 0)) (.mul (.prob ∅ (R 0)) inner))).eval M.joint x
  simp only [SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, one]
end BindingProofs

 theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hg R t y hr hc card M x
  unfold H at hc
  induction hc with
  | step R i v hv hd _ ih =>
    exact (remove43 (dc n card) hg hr i v hv hd M x).trans
      (ih (Aux40.removeBinding hr i v))
  | base R h =>
    rcases h with h | ⟨hw,hc⟩ | ⟨hw,hc⟩ | ⟨hw,hc⟩
    · rw [eval43 M R (hr.disjoint 2 3 (by decide)) (hr.disjoint 0 3 (by decide))]
      exact base43 M (dc n card) hg R hr.treatment hr.outcome hr.disjoint h x
    · rw [Aux40.sameRoles] at hc
      exact (via1 (dc n card) hg hr hw M x).trans
        (Aux11.sufficient dc n G hg R t y hr hc card M x)
    · rw [Aux40.sameRoles] at hc
      exact (via2 (dc n card) hg hr hw M x).trans
        (Aux40.sufficient dc n G hg R t y hr hc card M x)
    · rw [emptyRoles] at hc
      exact (via3 (dc n card) hg hr hw M x).trans
        (Aux23.sufficient dc n G hg _ t y (emptyBinding hr) hc card M x)

end IdTheory.Discovered.Shape43

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape43.F IdTheory.Discovered.Shape43.H :=
  IdTheory.Discovered.Shape43.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape43.F IdTheory.Discovered.Shape43.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape43.sufficient

#print axioms IdTheory.Discovered.Shape43.sufficient
