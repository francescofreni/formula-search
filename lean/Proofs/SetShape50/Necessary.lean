import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetPart
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape50

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) (sum_{t} P(t | a) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((({Y} ⊥ {B} | {A, T} in G) ∧ ¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({Y} ⊥ {A} | {} in G))) ∨ (({Y} ⊥ {B} | {A, T} in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ ((({Y} ⊥ {T} | {A, B} in G) ∨ ({T} ⊥ {B} | {A} in G)) ∧ ¬(T ∈ An(Y) in G) ∧ (({Y} ⊥ {A} | {B} in G) ∨ (({A} ⊥ {B} | {} in G) ∧ ({T} ⊥ {A} | {} in G)))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ({A} ⊥ {B} | {T} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [3] [2, 0]) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [1] [2] [])))) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [2, 0]) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.dsep ⟨[], [0]⟩ [1] [0] []))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.dsep ⟨[], []⟩ [0] [3] [2])) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [0] [2] []))))) (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [3])))))))

/-- When a variable `C` may be removed, from A: ((({B} ⊥ {C} | {T, A} in G) ∧ ({T} ⊥ {C} | {A} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T, B} ⊥ {C} | {A} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))); from B: (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [0] [4] [2])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0, 3] [4] [2])) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])))), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a, b} P(a | t) P(b) P(y | a, b): (({Y} ⊥ {T} | {A, B} in G) ∨ ({T} ⊥ {B} | {A} in G)). -/
def W_1 : Crit 4 := (.or (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.dsep ⟨[], []⟩ [0] [3] [2]))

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

/-- A step to Σ_{a, b} P(a | t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: ({T} ⊥ {A} | {} in G). -/
def W_2 : Crit 4 := (.dsep ⟨[], []⟩ [0] [2] [])

/-- Its criterion: ((¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ (({A} ⊥ {T} | {} in G) ∨ ({Y} ⊥ {A} | {T} in G[under A])) ∧ (({Y} ⊥ {B} | {A, T} in G) ∨ (({A} ⊥ {B} | {T} in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {A, B} in G))))) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B, T} in G) ∧ (({Y} ⊥ {B} | {T} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({T} ⊥ {B} | {} in G)))). -/
def C_2 : Crit 4 := (.or (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.or (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], [2]⟩ [1] [2] [0])) (.or (.dsep ⟨[], []⟩ [1] [3] [2, 0]) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [0] [2, 3]))))))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [1] [2] [3, 0]) (.or (.dsep ⟨[], []⟩ [1] [3] [0]) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [0] [3] []))))))

/-- Its removals: (({Y} ⊥ {C} | {T, A, B} in G) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T, B} ⊥ {C} | {A} in G))); (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0, 3] [4] [2]))), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a, b} P(a | t) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_2_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {} in G) ∧ ({Y} ⊥ {B} | {A} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {} in G) ∧ ({A} ⊥ {B} | {} in G)) ∨ (({Y} ⊥ {B} | {A} in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T]) ∧ ({Y} ⊥ {T} | {A, B} in G) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (({A} ⊥ {T} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {T} in G[bar T; under A]) ∧ ({Y} ⊥ {T} | {A} in G[bar T,A]) ∧ ¬(A ∈ An(B) in G) ∧ ({Y} ⊥ {A} | {B} in G[under A]))). -/
def C_2_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [1] [3] [2]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.dsep ⟨[], [0]⟩ [1] [0] []))) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [1] [0] [3]) (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.dsep ⟨[0], [2]⟩ [1] [2] [0]) (.and (.dsep ⟨[0, 2], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.dsep ⟨[], [2]⟩ [1] [2] [3]))))))))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A} in G))); (({A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)). -/
def D_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2]))), (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3]))]

/-- A step to the effect: (¬(T ∈ An(C) in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({Y} ⊥ {A} | {T, C} in G[bar T; under A]) ∧ ({Y} ⊥ {T} | {A, C} in G[bar A,T]) ∧ (({C} ⊥ {T} | {} in G) ∨ ({Y} ⊥ {C} | {} in G[bar T])) ∧ (((¬(A ∈ An(B) in G) ∧ ¬(A ∈ An(C) in G)) ∧ ({B} ⊥ {C} | {} in G) ∧ ({Y} ⊥ {A} | {B, C} in G[under A])) ∨ ((¬(A ∈ An(T) in G) ∧ ¬(A ∈ An(C) in G)) ∧ ({T} ⊥ {C} | {} in G) ∧ ({T} ⊥ {A, C} | {B} in G) ∧ ({Y} ⊥ {B} | {A, T, C} in G) ∧ ({Y} ⊥ {A} | {T, C} in G[under A])))). -/
def W_2_1_1 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 0 4)) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], [2]⟩ [1] [2] [0, 4]) (.and (.dsep ⟨[2, 0], []⟩ [1] [0] [2, 4]) (.and (.or (.dsep ⟨[], []⟩ [4] [0] []) (.dsep ⟨[0], []⟩ [1] [4] [])) (.or (.and (.and (.not (.anc ⟨[], []⟩ 2 3)) (.not (.anc ⟨[], []⟩ 2 4))) (.and (.dsep ⟨[], []⟩ [3] [4] []) (.dsep ⟨[], [2]⟩ [1] [2] [3, 4]))) (.and (.and (.not (.anc ⟨[], []⟩ 2 0)) (.not (.anc ⟨[], []⟩ 2 4))) (.and (.dsep ⟨[], []⟩ [0] [4] []) (.and (.dsep ⟨[], []⟩ [0] [2, 4] [3]) (.and (.dsep ⟨[], []⟩ [1] [3] [2, 0, 4]) (.dsep ⟨[], [2]⟩ [1] [2] [0, 4])))))))))))

/-- Its criterion: true. -/
def C_2_1_1 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_2_1_1 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to the effect: (¬(T ∈ An(C) in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({T} ⊥ {Y} | {A, C} in G[bar T]) ∧ (({C} ⊥ {T} | {} in G) ∨ ({Y} ⊥ {C} | {} in G[bar T])) ∧ ({T} ⊥ {C} | {} in G) ∧ ({T} ⊥ {A, C} | {B} in G) ∧ ({Y} ⊥ {B} | {A, T, C} in G)). -/
def W_2_1_2 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 0 4)) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], []⟩ [0] [1] [2, 4]) (.and (.or (.dsep ⟨[], []⟩ [4] [0] []) (.dsep ⟨[0], []⟩ [1] [4] [])) (.and (.dsep ⟨[], []⟩ [0] [4] []) (.and (.dsep ⟨[], []⟩ [0] [2, 4] [3]) (.dsep ⟨[], []⟩ [1] [3] [2, 0, 4])))))))

/-- Its criterion: true. -/
def C_2_1_2 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_2_1_2 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H_2_1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2_1.sets
    (GraphCond.or (GraphCond.via 0 W_2_1_1 ![[0], [1], [2], [3]] (C_2_1_1.pruned D_2_1_1))
    (GraphCond.via 0 W_2_1_2 ![[0], [1], [2], [3]] (C_2_1_2.pruned D_2_1_2)))) D_2_1

/-- A step to Σ_{a, b} P(a | t) P(b) [Σ_{t'} P(t' | b) P(y | a, b, t')]: ({T} ⊥ {B} | {} in G). -/
def W_2_2 : Crit 4 := (.dsep ⟨[], []⟩ [0] [3] [])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {T, B} in G)) ∨ (¬(T ∈ An(Y) in G[bar A]) ∧ (({A} ⊥ {B} | {T} in G) ∨ ({Y} ⊥ {B} | {A, T} in G)) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]))))). -/
def C_2_2 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [0, 3])) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], []⟩ [1] [3] [2, 0])) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] [0]))))))

/-- Its removals: (({Y} ⊥ {C} | {T, A, B} in G) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T, B} ⊥ {C} | {A} in G))); (({A} ⊥ {C} | {T, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G)) ∨ (({T, A} ⊥ {C} | {B} in G) ∧ ({T, Y, A} ⊥ {C} | {B} in G))). -/
def D_2_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0, 3] [4] [2]))), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3])) (.and (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [0, 1, 2] [4] [3])))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t' | b) P(y | a, b, t')]: ({A} ⊥ {B} | {T} in G). -/
def W_2_2_1 : Crit 4 := (.dsep ⟨[], []⟩ [2] [3] [0])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {T} | {B} in G) ∨ ({A} ⊥ {Y} | {B, T} in G))) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ¬(T ∈ An(B) in G) ∧ ¬(A ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({A} ⊥ {Y} | {T, B} in G[under A])) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A} in G[bar T])) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_2_2_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.dsep ⟨[], []⟩ [2] [1] [3, 0]))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], [2]⟩ [2] [1] [0, 3]))))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[0], []⟩ [0] [1] [2]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({A} ⊥ {C} | {T, B} in G) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_2_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_2_2_1_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ ((T ∈ An(Y) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G) ∧ ({B} ⊥ {A, Y} | {T} in G))). -/
def C_2_2_1_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], []⟩ [3] [2, 1] [0]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G))). -/
def D_2_2_1_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t' | b) P(y | a, b, t')]: ({T} ⊥ {C} | {B} in G). -/
def W_2_2_1_2 : Crit 5 := (.dsep ⟨[], []⟩ [0] [4] [3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {T} | {B} in G) ∨ ({A} ⊥ {Y} | {B, T} in G))) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ¬(T ∈ An(B) in G) ∧ ¬(A ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({A} ⊥ {Y} | {T, B} in G[under A])) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A} in G[bar T])) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_2_2_1_2 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.dsep ⟨[], []⟩ [2] [1] [3, 0]))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], [2]⟩ [2] [1] [0, 3]))))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[0], []⟩ [0] [1] [2]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({A} ⊥ {C} | {T, B} in G) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_2_2_1_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_2_2_1_2_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ ((T ∈ An(Y) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G) ∧ ({B} ⊥ {A, Y} | {T} in G))). -/
def C_2_2_1_2_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], []⟩ [3] [2, 1] [0]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G))). -/
def D_2_2_1_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_2_2_1_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2_2_1_2.sets
    (GraphCond.viaWhole W_2_2_1_2_1 ![[0], [1], [2], [3]] (C_2_2_1_2_1.pruned D_2_2_1_2_1))) D_2_2_1_2

/-- After removals, the criterion or one of the steps holds. -/
def H_2_2_1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2_2_1.sets
    (GraphCond.or (GraphCond.viaWhole W_2_2_1_1 ![[0], [1], [2], [3]] (C_2_2_1_1.pruned D_2_2_1_1))
    (GraphCond.via 0 W_2_2_1_2 ![[0], [1], [2], [3, 4]] H_2_2_1_2))) D_2_2_1

/-- After removals, the criterion or one of the steps holds. -/
def H_2_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2_2.sets
    (GraphCond.viaWhole W_2_2_1 ![[0], [1], [2], [3]] H_2_2_1)) D_2_2

/-- A step to Σ_{a, b} P(a | t) P(b | t) [Σ_{t'} P(t') P(y | a, b, t')]: ({Y} ⊥ {B} | {A, T} in G). -/
def W_2_3 : Crit 4 := (.dsep ⟨[], []⟩ [1] [3] [2, 0])

/-- Its criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[bar T])) ∨ ((({Y} ⊥ {B} | {T, A} in G) ∨ ({B} ⊥ {T, A} | {} in G)) ∧ ({T} ⊥ {Y} | {} in G[bar T,A]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A])))) ∨ ((({Y} ⊥ {A} | {T, B} in G) ∨ ({A} ⊥ {T, B} | {} in G)) ∧ ({T} ⊥ {Y} | {} in G[bar T,B]) ∧ (({T} ⊥ {B} | {} in G) ∨ (({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[under B])))) ∨ (({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[bar T,A,B]) ∧ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({A, B} ⊥ {Y} | {T} in G[under A,B]))) ∨ (({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ ((({Y} ⊥ {B} | {T, A} in G) ∨ ({B} ⊥ {T, A} | {} in G)) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T])) ∨ ((({Y} ⊥ {A} | {T, B} in G) ∨ ({A} ⊥ {T, B} | {} in G)) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {B} in G[bar T]))). -/
def C_2_3 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[0], []⟩ [0] [1] [])) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.dsep ⟨[], []⟩ [3] [0, 2] [])) (.and (.dsep ⟨[0, 2], []⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] [0]))))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.dsep ⟨[], []⟩ [2] [0, 3] [])) (.and (.dsep ⟨[0, 3], []⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[], [3]⟩ [3] [1] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.and (.dsep ⟨[0, 2, 3], []⟩ [0] [1] []) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[], [2, 3]⟩ [2, 3] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.dsep ⟨[], []⟩ [3] [0, 2] [])) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))) (.and (.or (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.dsep ⟨[], []⟩ [2] [0, 3] [])) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[0], []⟩ [0] [1] [3])))))))))

/-- Its removals: (({Y} ⊥ {C} | {T, A, B} in G) ∨ ({T, B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {T, A, B} in G) ∨ ({T, A} ⊥ {C} | {B} in G)). -/
def D_2_3 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.dsep ⟨[], []⟩ [0, 3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3]))]

/-- A step to Σ_{a, b} P(a | t) P(b | t) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_2_3_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: (((({Y} ⊥ {B} | {A} in G) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {B} | {} in G))) ∧ ¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({Y} ⊥ {A} | {} in G))) ∨ ((({Y} ⊥ {B} | {A} in G) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {B} | {} in G))) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G)) ∨ ((({Y} ⊥ {A} | {B} in G) ∨ (({T} ⊥ {A} | {} in G) ∧ ({B} ⊥ {A} | {} in G))) ∧ ¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {} in G))) ∨ ((({Y} ⊥ {A} | {B} in G) ∨ (({T} ⊥ {A} | {} in G) ∧ ({B} ⊥ {A} | {} in G))) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {B} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A, B} in G))). -/
def C_2_3_1 : Crit 4 := (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [1] [2] [])))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] []))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [3] [])))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] []))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [3]))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A} in G))); (({Y} ⊥ {C} | {A, B} in G) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({T} ⊥ {C} | {B} in G))). -/
def D_2_3_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2]))), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3])))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: (({T} ⊥ {C} | {} in G) ∧ ({A} ⊥ {B, C} | {T} in G)). -/
def W_2_3_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [0] [4] []) (.dsep ⟨[], []⟩ [2] [3, 4] [0]))

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C_2_3_2 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_2_3_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: ({T} ⊥ {C} | {B} in G). -/
def W_2_3_2_1 : Crit 5 := (.dsep ⟨[], []⟩ [0] [4] [3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C_2_3_2_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_2_3_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_2_3_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2_3_2.sets
    (GraphCond.via 0 W_2_3_2_1 ![[0], [1], [2], [3, 4]] (C_2_3_2_1.pruned D_2_3_2_1))) D_2_3_2

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: (({T} ⊥ {C} | {} in G) ∧ ({B} ⊥ {A, C} | {T} in G)). -/
def W_2_3_3 : Crit 5 := (.and (.dsep ⟨[], []⟩ [0] [4] []) (.dsep ⟨[], []⟩ [3] [2, 4] [0]))

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C_2_3_3 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_2_3_3 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: ({T} ⊥ {C} | {B} in G). -/
def W_2_3_3_1 : Crit 5 := (.dsep ⟨[], []⟩ [0] [4] [3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C_2_3_3_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_2_3_3_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_2_3_3 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2_3_3.sets
    (GraphCond.via 0 W_2_3_3_1 ![[0], [1], [2], [3, 4]] (C_2_3_3_1.pruned D_2_3_3_1))) D_2_3_3

/-- After removals, the criterion or one of the steps holds. -/
def H_2_3 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2_3.sets
    (GraphCond.or (GraphCond.viaWhole W_2_3_1 ![[0], [1], [2], [3]] (C_2_3_1.pruned D_2_3_1))
    (GraphCond.or (GraphCond.via 1 W_2_3_2 ![[0], [1], [2, 3], [4]] H_2_3_2)
    (GraphCond.via 0 W_2_3_3 ![[0], [1], [2, 3], [4]] H_2_3_3)))) D_2_3

/-- After removals, the criterion or one of the steps holds. -/
def H_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2.sets
    (GraphCond.or (GraphCond.viaWhole W_2_1 ![[0], [1], [2], [3]] H_2_1)
    (GraphCond.or (GraphCond.viaWhole W_2_2 ![[0], [1], [2], [3]] H_2_2)
    (GraphCond.viaWhole W_2_3 ![[0], [1], [2], []] H_2_3)))) D_2

/-- A step to Σ_{a} P(a | t) P(y | a): ({Y} ⊥ {B} | {A, T} in G). -/
def W_3 : Crit 4 := (.dsep ⟨[], []⟩ [1] [3] [2, 0])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C_3 : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- Its removals: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D_3 : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]

/-- A step to P(y | a, d, do(b)) averaged with the weights of the formula: (({Y} ⊥ {C} | {A, B, D, T} in G) ∧ ({Y} ⊥ {B} | {A, D, T} in G[under B]) ∧ ({B} ⊥ {A, T} | {} in G[bar B]) ∧ ({T} ⊥ {B, D} | {A} in G[bar B])). -/
def W_4 : Crit 6 := (.and (.dsep ⟨[], []⟩ [1] [4] [2, 3, 5, 0]) (.and (.dsep ⟨[], [3]⟩ [1] [3] [2, 5, 0]) (.and (.dsep ⟨[3], []⟩ [3] [2, 0] []) (.dsep ⟨[3], []⟩ [0] [3, 5] [2]))))

/-- Its criterion: false. -/
def C_4 : Crit 6 := .ff

/-- Its removals: (({Y} ⊥ {E} | {A, B, C} in G[bar B]) ∨ (for some part F of B: (({E} ⊥ {T} | {A} in G) ∧ ¬(F ∈ An(A) in G) ∧ ({E} ⊥ {B, F} | {A} in G[bar F]) ∧ ({E} ⊥ {C} | {A, B, F} in G[bar B,F])))); (({Y} ⊥ {E} | {A, B, C} in G[bar B]) ∨ ((¬(E ∈ An(A) in G) ∧ ¬(E ∈ An(C) in G)) ∧ ({Y} ⊥ {E} | {A, B, C} in G[bar B,E]))); (({Y} ⊥ {E} | {A, B, C} in G[bar B]) ∨ (({E} ⊥ {B} | {C} in G[under B]) ∧ (¬(A ∈ An(A) in G) ∨ ({E} ⊥ {A} | {B, C} in G[bar B])))); false. -/
def D_4 : Fin 4 → GraphCond 7 := ![(GraphCond.or (Crit.sets ((.dsep ⟨[3], []⟩ [1] [6] [2, 3, 4]) : Crit 7))
    (GraphCond.somePart 1 (.and (.dsep ⟨[], []⟩ [6] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 7 2)) (.and (.dsep ⟨[7], []⟩ [6] [3, 7] [2]) (.dsep ⟨[3, 7], []⟩ [6] [4] [2, 3, 7])))))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[3], []⟩ [1] [6] [2, 3, 4]) : Crit 7))
    (Crit.sets ((.and (.and (.not (.anc ⟨[], []⟩ 6 2)) (.not (.anc ⟨[], []⟩ 6 4))) (.dsep ⟨[3, 6], []⟩ [1] [6] [2, 3, 4])) : Crit 7))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[3], []⟩ [1] [6] [2, 3, 4]) : Crit 7))
    (Crit.sets ((.and (.dsep ⟨[], [3]⟩ [6] [3] [4]) (.or (.not (.anc ⟨[], []⟩ 2 2)) (.dsep ⟨[3], []⟩ [6] [2] [3, 4]))) : Crit 7))),
  (Crit.sets (.ff : Crit 7))]

/-- A step to the effect: P(y | a, b, do(t)) averaged: ((((¬(T ∈ An(A) in G[bar B]) ∧ ¬(T ∈ An(C) in G[bar B])) ∧ ({Y} ⊥ {T} | {A, C, B} in G[bar B,T])) ∨ ({Y} ⊥ {T} | {A, C, B} in G[bar B])) ∧ ({Y} ⊥ {B} | {A, C, T} in G[bar T; under B])). -/
def W_4_1 : Crit 6 := (.and (.or (.and (.and (.not (.anc ⟨[3], []⟩ 0 2)) (.not (.anc ⟨[3], []⟩ 0 4))) (.dsep ⟨[3, 0], []⟩ [1] [0] [2, 4, 3])) (.dsep ⟨[3], []⟩ [1] [0] [2, 4, 3])) (.dsep ⟨[0], [3]⟩ [1] [3] [2, 4, 0]))

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_4_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: (({Y} ⊥ {C} | {A, B, T} in G[bar T]) ∨ (({C} ⊥ {T} | {A} in G[under T]) ∧ ({C} ⊥ {B} | {A, T} in G[bar T]))); (({Y} ⊥ {C} | {A, B, T} in G[bar T]) ∨ ((((¬(T ∈ An(B) in G)) ∧ ({C} ⊥ {T} | {B} in G[bar T])) ∨ ({C} ⊥ {T} | {B} in G)) ∧ ({C} ⊥ {A} | {B, T} in G[bar T]))). -/
def D_4_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[0], []⟩ [1] [4] [2, 3, 0]) (.and (.dsep ⟨[], [0]⟩ [4] [0] [2]) (.dsep ⟨[0], []⟩ [4] [3] [2, 0]))), (.or (.dsep ⟨[0], []⟩ [1] [4] [2, 3, 0]) (.and (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[0], []⟩ [4] [0] [3])) (.dsep ⟨[], []⟩ [4] [0] [3])) (.dsep ⟨[0], []⟩ [4] [2] [3, 0])))]

/-- After removals, the criterion or one of the steps holds. -/
def H_4 : GraphCond 6 := GraphCond.PrunedBy
  (GraphCond.or C_4.sets
    (GraphCond.viaWhole W_4_1 ![[0], [1], [2], [3, 4]] (C_4_1.pruned D_4_1))) D_4

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] H_1)
    (GraphCond.or (GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] H_2)
    (GraphCond.or (GraphCond.viaWhole W_3 ![[0], [1], [2]] (C_3.pruned D_3))
    (GraphCond.viaTwo 1 1 W_4 ![[0], [1], [2], [3], [5], [3, 4, 5]] H_4))))) D
/-
Necessity for Shape 50 with set-valued roles.

SetProof handles the initial removals and the identities for the simpler formulas.
Boundary.must_step forces W_1 on every reduced valid binding. Boundary.guard_start
transfers its graphical content to the simpler formula. The second induction
preserves Guard while pruning the two sets. On a remaining binding, classify
uses the boundary of the ancestors of the two sets to establish separation
after cutting the outgoing treatment edges. This gives case three or five
of C_1, according to whether the treatment is an ancestor of either set.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

namespace SetProof

open IdTheory.SetTools

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

theorem margin_pos (M : Model G V) (U : Finset ι) (z : ∀ i, V i) :
    0 < marg M.joint U z :=
  marg_pos (fun w => (prod_pos (fun i _ => M.pos i w (w i))).le) U
    (prod_pos (fun i _ => M.pos i z (z i)))

def inner (P : (∀ i, V i) → ℝ) (t y : ι) (A B : Finset ι)
    (z : ∀ i, V i) : ℝ :=
  ∑ u : V t, cond P {t} A (Function.update z t u) *
    cond P {y} (insert t (A ∪ B)) (Function.update z t u)

def score (P : (∀ i, V i) → ℝ) (t y : ι) (A B : Finset ι)
    (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond P A {t} z * (cond P B ∅ z * inner P t y A B z)

def simple (P : (∀ i, V i) → ℝ) (t y : ι) (A B : Finset ι)
    (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond P A {t} z * (cond P B ∅ z * cond P {y} (A ∪ B) z)

def front (P : (∀ i, V i) → ℝ) (t y : ι) (A B : Finset ι)
    (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond P A {t} z * (cond P B ∅ z *
    ∑ u : V t, cond P {t} ∅ (Function.update z t u) *
      cond P {y} (insert t (A ∪ B)) (Function.update z t u))

def mediator (P : (∀ i, V i) → ℝ) (t y : ι) (A : Finset ι)
    (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off A x, cond P A {t} z * cond P {y} A z

theorem sum_single (t : ι) (z : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ w ∈ off {t} z, f w = ∑ u : V t, f (Function.update z t u) := by
  rw [← insert_empty_eq, sum_off_insert (notMem_empty t), off_empty, sum_singleton]

theorem cond_off (P : (∀ i, V i) → ℝ) {U D S : Finset ι}
    (h : Disjoint S (U ∪ D)) {z x : ∀ i, V i} (hz : z ∈ off S x) :
    cond P U D z = cond P U D x := by
  apply cond_congr
  intro i hi
  exact (mem_filter.mp hz).2 i (fun hs => disjoint_left.mp h hs hi)

theorem sum_cond_set (M : Model G V) {U D : Finset ι} (h : Disjoint U D)
    (x : ∀ i, V i) : ∑ z ∈ off U x, cond M.joint U D z = 1 := by
  have hd (z : ∀ i, V i) (hz : z ∈ off U x) : marg M.joint D z = marg M.joint D x :=
    marg_congr _ _ fun i hi => (mem_filter.mp hz).2 i
      (fun hu => disjoint_left.mp h hu hi)
  simp only [cond]
  trans (∑ z ∈ off U x, marg M.joint (U ∪ D) z) / marg M.joint D x
  · rw [sum_div]
    exact sum_congr rfl fun z hz => by rw [hd z hz]
  rw [sumMargSet M.joint h, div_self (massPos M D x)]

theorem inner_drop_t (hG : Acyclic G) (M : Model G V)
    {t y : ι} {A B : Finset ι} (ht : t ∉ A) (htB : t ∉ B) (hy : y ≠ t)
    (h : DSep G {y} {t} (A ∪ B) ∨ DSep G {t} B A)
    (z : ∀ i, V i) : inner M.joint t y A B z = cond M.joint {y} (A ∪ B) z := by
  unfold inner
  rcases h with h | h
  · have eq (w : ∀ i, V i) :
        cond M.joint {y} (insert t (A ∪ B)) w = cond M.joint {y} (A ∪ B) w := by
      simpa only [singleton_union] using markov hG M h w
    simp only [eq, condEq M.joint (show t ∉ ({y} : Finset ι) ∪ (A ∪ B) by
      simp [ht,htB,hy.symm]), ← sum_mul,
      sum_cond_one M.joint ht z (margin_pos M A z), one_mul]
  · have eq (w : ∀ i, V i) :
        cond M.joint {t} A w = cond M.joint {t} (A ∪ B) w := by
      rw [union_comm A B]
      exact (markov hG M h w).symm
    simp only [eq]
    exact (cond_total M.joint (by simp [ht,htB]) hy z
      (fun _ => (margin_pos M _ _))).symm

theorem step_one (hG : Acyclic G) (M : Model G V)
    {t y : ι} {A B : Finset ι} (ht : t ∉ A) (htB : t ∉ B) (hy : y ≠ t)
    (h : DSep G {y} {t} (A ∪ B) ∨ DSep G {t} B A) (x : ∀ i, V i) :
    score M.joint t y A B x = simple M.joint t y A B x := by
  simp only [score, simple, inner_drop_t hG M ht htB hy h]

theorem step_two (hG : Acyclic G) (M : Model G V)
    {t y : ι} {A B : Finset ι} (h : DSep G {t} A ∅) (x : ∀ i, V i) :
    score M.joint t y A B x = front M.joint t y A B x := by
  have eq (z : ∀ i, V i) : cond M.joint {t} A z = cond M.joint {t} ∅ z := by
    simpa only [union_empty] using markov hG M h z
  simp only [score, front, inner, eq]

theorem inner_drop_b (hG : Acyclic G) (M : Model G V)
    {t y : ι} {A B : Finset ι} (ht : t ∉ A) (hy : y ≠ t)
    (h : DSep G {y} B (insert t A)) (z : ∀ i, V i) :
    inner M.joint t y A B z = cond M.joint {y} A z := by
  have eq (w : ∀ i, V i) :
      cond M.joint {y} (insert t (A ∪ B)) w = cond M.joint {y} (insert t A) w := by
    rw [show insert t (A ∪ B) = B ∪ insert t A by ext; simp; tauto]
    exact markov hG M h w
  simp only [inner, eq]
  exact (cond_total M.joint ht hy z (fun _ => (margin_pos M _ _))).symm

theorem step_three (hG : Acyclic G) (M : Model G V)
    {t y : ι} {A B : Finset ι} (ht : t ∉ A) (hy : y ≠ t)
    (hAB : Disjoint A B) (htB : t ∉ B) (hyB : y ∉ B)
    (h : DSep G {y} B (insert t A)) (x : ∀ i, V i) :
    score M.joint t y A B x = mediator M.joint t y A x := by
  simp only [score, inner_drop_b hG M ht hy h]
  rw [splitSum hAB]
  unfold mediator
  refine sum_congr rfl fun z _ => ?_
  have hb₁ : Disjoint B (A ∪ {t}) := by
    simp only [disjoint_union_right, disjoint_singleton_right]
    exact ⟨hAB.symm, htB⟩
  have hb₂ : Disjoint B (({y} : Finset ι) ∪ A) := by
    simp only [disjoint_union_right, disjoint_singleton_right]
    exact ⟨hyB,hAB.symm⟩
  calc
    _ = ∑ w ∈ off B z, cond M.joint A {t} z *
        (cond M.joint B ∅ w * cond M.joint {y} A z) := by
      refine sum_congr rfl fun w hw => ?_
      rw [cond_off M.joint hb₁ hw, cond_off M.joint hb₂ hw]
    _ = _ := by
      rw [← mul_sum, ← sum_mul, sum_cond_set M (disjoint_empty_right B), one_mul]

theorem average_delete (hG : Acyclic G) (M : Model G V)
    {c y : ι} {S U : Finset ι} (hc : c ∉ S) (hcy : c ≠ y) (hu : c ∉ U)
    (z w : ∀ i, V i)
    (h : (∀ v : V c, cond M.joint {c} U (Function.update w c v) =
        cond M.joint {c} S (Function.update z c v)) ∨ DSep G {y} {c} S) :
    (∑ v : V c, cond M.joint {c} U (Function.update w c v) *
      cond M.joint {y} (insert c S) (Function.update z c v)) =
        cond M.joint {y} S z := by
  rcases h with h | h
  · simp only [h]
    exact (cond_total M.joint hc hcy.symm z (fun _ => (margin_pos M _ _))).symm
  · have eq (a : ∀ i, V i) :
        cond M.joint {y} (insert c S) a = cond M.joint {y} S a := by
      simpa only [singleton_union] using markov hG M h a
    simp only [eq, condEq M.joint (show c ∉ ({y} : Finset ι) ∪ S by simp [hcy,hc]),
      ← sum_mul, sum_cond_one M.joint hu w (margin_pos M U w), one_mul]

theorem remove_a (hG : Acyclic G) (M : Model G V)
    {c t y : ι} {A B : Finset ι}
    (ha : c ∉ A) (hb : c ∉ B) (ht : c ≠ t) (hy : c ≠ y) (ta : t ∉ A)
    (hct : DSep G {t} {c} A)
    (h : (∀ w, cond M.joint {c} (insert t (A ∪ B)) w = cond M.joint {c} A w) ∨
      DSep G {y} {c} (insert t (A ∪ B))) (x : ∀ i, V i) :
    score M.joint t y (insert c A) B x = score M.joint t y A B x := by
  have chain (z : ∀ i, V i) (v : V c) :
      cond M.joint (insert c A) {t} (Function.update z c v) =
        cond M.joint A {t} z * cond M.joint {c} A (Function.update z c v) := by
    rw [← singleton_union, condChain M A {c}, union_comm A {t},
      markov hG M hct.symm, condEq _ (by simp [ha,ht])]
  have ct (z : ∀ i, V i) : cond M.joint {t} (insert c A) z = cond M.joint {t} A z := by
    simpa only [singleton_union] using markov hG M hct z
  simp only [score, insert_union]
  rw [sum_off_insert (show c ∉ A ∪ B by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  have e (v : V c) (u : V t) :
      Function.update (Function.update z c v) t u =
        Function.update (Function.update z t u) c v := Function.update_comm ht _ _ _
  simp only [chain, condEq M.joint (show c ∉ B ∪ (∅ : Finset ι) by simp [hb]),
    inner, insert_union, insert_comm t c, ct, e,
    condEq M.joint (show c ∉ ({t} : Finset ι) ∪ A by simp [ht,ha]), mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have avg := average_delete hG M (show c ∉ insert t (A ∪ B) by simp [ht,ha,hb])
    hy ha (Function.update z t u) z (h.imp_left fun he v => by
      rw [he, Function.update_comm ht.symm,
        condEq M.joint (show t ∉ ({c} : Finset ι) ∪ A by simp [ht.symm,ta])])
  calc
    _ = cond M.joint A {t} z * (cond M.joint B ∅ z *
        (cond M.joint {t} A (Function.update z t u) *
          ∑ v : V c, cond M.joint {c} A (Function.update z c v) *
            cond M.joint {y} (insert c (insert t (A ∪ B)))
              (Function.update (Function.update z t u) c v))) := by
      simp only [mul_sum]
      exact sum_congr rfl fun v _ => by ring
    _ = _ := by rw [avg]

theorem remove_b (hG : Acyclic G) (M : Model G V)
    {c t y : ι} {A B : Finset ι}
    (ha : c ∉ A) (hb : c ∉ B) (ht : c ≠ t) (hy : c ≠ y) (tb : t ∉ B)
    (h : DSep G ({t} ∪ A) {c} B ∨ DSep G {y} {c} (insert t (A ∪ B)))
    (x : ∀ i, V i) :
    score M.joint t y A (insert c B) x = score M.joint t y A B x := by
  have chain (z : ∀ i, V i) (v : V c) :
      cond M.joint (insert c B) ∅ (Function.update z c v) =
        cond M.joint B ∅ z * cond M.joint {c} B (Function.update z c v) := by
    rw [← singleton_union, condChain M B {c}, union_empty,
      condEq _ (by simp [hb])]
  simp only [score, union_insert]
  rw [sum_off_insert (show c ∉ A ∪ B by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  have e (v : V c) (u : V t) :
      Function.update (Function.update z c v) t u =
        Function.update (Function.update z t u) c v := Function.update_comm ht _ _ _
  simp only [chain, condEq M.joint (show c ∉ A ∪ ({t} : Finset ι) by simp [ht,ha]),
    inner, union_insert, insert_comm t c, e,
    condEq M.joint (show c ∉ ({t} : Finset ι) ∪ A by simp [ht,ha]), mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have avg := average_delete hG M (show c ∉ insert t (A ∪ B) by simp [ht,ha,hb])
    hy hb (Function.update z t u) z (h.imp_left fun hd v => by
      have eq (w : ∀ i, V i) :
          cond M.joint {c} (insert t (A ∪ B)) w = cond M.joint {c} B w := by
        simpa only [union_assoc, singleton_union, insert_union] using markov hG M hd.symm w
      rw [eq, Function.update_comm ht.symm,
        condEq M.joint (show t ∉ ({c} : Finset ι) ∪ B by simp [ht.symm,tb])])
  calc
    _ = cond M.joint A {t} z * (cond M.joint B ∅ z *
          (cond M.joint {t} A (Function.update z t u) *
            ∑ v : V c, cond M.joint {c} B (Function.update z c v) *
              cond M.joint {y} (insert c (insert t (A ∪ B)))
                (Function.update (Function.update z t u) c v))) := by
        simp only [mul_sum]
        exact sum_congr rfl fun v _ => by ring
      _ = _ := by rw [avg]

end

section Bindings

variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
variable {R : Fin 4 → Finset (Fin n)}

theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  refine ⟨?_,?_,?_,?_,?_,hr.disjoint 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hr.disjoint 0 1 (by decide)
  · simpa [hr.treatment] using hr.disjoint 0 2 (by decide)
  · simpa [hr.treatment] using hr.disjoint 0 3 (by decide)
  · simpa [hr.outcome] using hr.disjoint 1 2 (by decide)
  · simpa [hr.outcome] using hr.disjoint 1 3 (by decide)

theorem removed {k : ℕ} {Q : Fin (k + 2) → Finset (Fin n)}
    (hr : Binding Q t y) (i : Fin k) (v : Fin n) : Binding (remove Q i v) t y := by
  have hs (j : Fin (k + 2)) : remove Q i v j ⊆ Q j := by
    by_cases h : j = i.succ.succ
    · subst j
      simpa only [remove, Function.update_self] using
        (sdiff_subset : Q i.succ.succ \ {v} ⊆ Q i.succ.succ)
    · simp [remove, Function.update_of_ne h]
  refine ⟨?_,?_,fun j l hjl => (hr.disjoint j l hjl).mono (hs j) (hs l)⟩
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.treatment]
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.outcome]

theorem eval_score {card : Fin n → ℕ} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = score P t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    hr.treatment, hr.outcome, singleton_union,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob]
  change (∑ z ∈ off (R 2 ∪ R 3) x, cond P (R 2) {t} z *
    (cond P (R 3) ∅ z * ∑ w ∈ off {t} z,
      cond P {t} (R 2) w * cond P {y} (insert t (R 2 ∪ R 3)) w)) = _
  simp only [sum_single, score, inner]

def F_one : Formula (Fin 4) :=
  .sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.prob 1 {2, 3})))

def F_two : Formula (Fin 4) :=
  .sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅)
    (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2, 3})))))

theorem eval_simple {card : Fin n → ℕ} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F_one.bindSets R).eval P x = simple P t y (R 2) (R 3) x := by
  simp only [F_one, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    hr.treatment, hr.outcome, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, simple]
  rfl

theorem eval_front {card : Fin n → ℕ} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F_two.bindSets R).eval P x = front P t y (R 2) (R 3) x := by
  simp only [F_two, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    hr.treatment, hr.outcome, singleton_union,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob]
  change (∑ z ∈ off (R 2 ∪ R 3) x, cond P (R 2) {t} z *
    (cond P (R 3) ∅ z * ∑ w ∈ off {t} z,
      cond P {t} ∅ w * cond P {y} (insert t (R 2 ∪ R 3)) w)) = _
  simp only [sum_single, front]

theorem step_one_valid_iff (hG : Acyclic G) (hr : Binding R t y)
    (hw : W_1.HoldsSets G R) :
    SetFormula.ValidAll G (F.bindSets R) t y ↔
      SetFormula.ValidAll G (F_one.bindSets R) t y := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have hsep : DSep G {y} {t} (R 2 ∪ R 3) ∨ DSep G {t} (R 3) (R 2) := by
    simpa [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment,hr.outcome] using hw
  have eq (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
      (F.bindSets R).eval M.joint x = (F_one.bindSets R).eval M.joint x := by
    rw [eval_score hr, eval_simple hr]
    exact step_one hG M ta tb ty.symm hsep x
  constructor <;> intro hv card M x
  · rw [← eq card M x]; exact hv card M x
  · rw [eq card M x]; exact hv card M x

theorem step_two_valid_iff (hG : Acyclic G) (hr : Binding R t y)
    (hw : W_2.HoldsSets G R) :
    SetFormula.ValidAll G (F.bindSets R) t y ↔
      SetFormula.ValidAll G (F_two.bindSets R) t y := by
  have hsep : DSep G {t} (R 2) ∅ := by
    simpa [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment] using hw
  have eq (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
      (F.bindSets R).eval M.joint x = (F_two.bindSets R).eval M.joint x := by
    rw [eval_score hr, eval_front hr]
    exact step_two hG M hsep x
  constructor <;> intro hv card M x
  · rw [← eq card M x]; exact hv card M x
  · rw [eq card M x]; exact hv card M x

theorem drop_a_iff (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
    (DSep G (R 3) {v} (insert t (R 2 \ {v})) ∧ DSep G {t} {v} (R 2 \ {v})) ∨
    (DSep G {t} {v} (R 2 \ {v}) ∧ DSep G (insert t (R 3)) {v} (R 2 \ {v})) ∨
    (DSep G {t} {v} (R 2 \ {v}) ∧
      DSep G {y} {v} (insert t ((R 2 \ {v}) ∪ R 3))) := by
  have h0 : isolateRole R 0 v 0 = {t} := (removed hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (removed hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = R 3 := by
    change Function.update R 2 (R 2 \ {v}) 3 = _
    rw [Function.update_of_ne (by decide)]
  have h4 : isolateRole R 0 v 4 = {v} := Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4,
    union_comm, union_left_comm]

theorem drop_b_iff (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
    DSep G (insert t (R 2)) {v} (R 3 \ {v}) ∨
    DSep G {y} {v} (insert t (R 2 ∪ (R 3 \ {v}))) := by
  have h0 : isolateRole R 1 v 0 = {t} := (removed hr 1 v).treatment
  have h1 : isolateRole R 1 v 1 = {y} := (removed hr 1 v).outcome
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4,
    union_comm, union_left_comm]

theorem removal_preserves {card : Fin n → ℕ} (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  rw [eval_score hr, eval_score (removed hr i v)]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    have vt := ne_of_mem_of_not_mem hv ta
    have vy := ne_of_mem_of_not_mem hv ya
    have vb : v ∉ R 3 := disjoint_left.mp ab hv
    have htA : t ∉ R 2 \ {v} := fun h => ta (mem_sdiff.mp h).1
    obtain ⟨hc,h⟩ : DSep G {t} {v} (R 2 \ {v}) ∧
        ((∀ w, cond M.joint {v} (insert t ((R 2 \ {v}) ∪ R 3)) w =
          cond M.joint {v} (R 2 \ {v}) w) ∨
          DSep G {y} {v} (insert t ((R 2 \ {v}) ∪ R 3))) := by
      rcases (drop_a_iff hr v).mp hd with ⟨hb,ht⟩ | ⟨ht,hb⟩ | ⟨ht,hy⟩
      · refine ⟨ht,Or.inl fun w => ?_⟩
        rw [show insert t ((R 2 \ {v}) ∪ R 3) = R 3 ∪ insert t (R 2 \ {v}) by
          ext; simp; tauto]
        rw [markov hG M hb.symm]
        exact markov hG M ht.symm w
      · refine ⟨ht,Or.inl fun w => ?_⟩
        simpa only [insert_union, union_comm] using markov hG M hb.symm w
      · exact ⟨ht,Or.inr hy⟩
    have e := remove_a hG M (by simp : v ∉ R 2 \ {v}) vb vt vy htA hc h x
    rw [← erase_eq, insert_erase hv] at e
    simpa only [remove, show (0 : Fin 2).succ.succ = (2 : Fin 4) from rfl,
      Function.update_self, Function.update_of_ne (show (3 : Fin 4) ≠ 2 by decide),
      erase_eq] using e
  · change v ∈ R 3 at hv
    have va : v ∉ R 2 := disjoint_right.mp ab hv
    have htB : t ∉ R 3 \ {v} := fun h => tb (mem_sdiff.mp h).1
    have e := remove_b hG M va (by simp : v ∉ R 3 \ {v})
      (ne_of_mem_of_not_mem hv tb) (ne_of_mem_of_not_mem hv yb) htB
      (by simpa only [singleton_union] using (drop_b_iff hr v).mp hd) x
    rw [← erase_eq, insert_erase hv] at e
    simpa only [remove, show (1 : Fin 2).succ.succ = (3 : Fin 4) from rfl,
      Function.update_self, Function.update_of_ne (show (2 : Fin 4) ≠ 3 by decide),
      erase_eq] using e

theorem removal_valid_iff (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) :
    SetFormula.ValidAll G (F.bindSets R) t y ↔
      SetFormula.ValidAll G (F.bindSets (remove R i v)) t y := by
  constructor <;> intro h card M x
  · rw [← removal_preserves hG hr i v hv hd M x]
    exact h card M x
  · rw [removal_preserves hG hr i v hv hd M x]
    exact h card M x

end Bindings
end SetProof

-- Accepted one-set necessity proof, copied into a local namespace.
namespace Short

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

namespace SetProof
open IdTheory.SetTools

section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {R : Fin 4 → Finset (Fin n)}

theorem regroup_three (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2]] R = (fun i : Fin 3 => R i.castSucc) := by
  have hu (i : Fin 3) : (![[0], [1], [2]] : Fin 3 → List (Fin 4)) i = [i.castSucc] := by decide +revert
  funext i
  simp only [regroup, hu, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty]

theorem binding_three (hr : Binding R t y) :
    Binding (fun i : Fin 3 => R i.castSucc) t y := by
  refine ⟨hr.treatment,hr.outcome,fun i j hij => ?_⟩
  exact hr.disjoint _ _ (fun e => hij (Fin.castSucc_injective _ e))

theorem eval_mediator {card : Fin n → ℕ} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (Short.F.bindSets (fun i : Fin 3 => R i.castSucc)).eval P x =
      mediator P t y (R 2) x := by
  simp only [Short.F, Formula.bindSets, singleton_biUnion,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob]
  change (∑ z ∈ off (R 2) x, cond P (R 2) (R 0) z * cond P (R 1) (R 2) z) = _
  rw [hr.treatment, hr.outcome]
  rfl

theorem necessary_when_step_three (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hw : W_3.HoldsSets G R) :
    H n G R := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have hsep : DSep G {y} (R 3) (insert t (R 2)) := by
    simpa [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment,hr.outcome,
      union_comm] using hw
  have hs : SetFormula.ValidAll G
      (Short.F.bindSets (fun i : Fin 3 => R i.castSucc)) t y := by
    intro card M x
    rw [eval_mediator hr, ← step_three hG M ta ty.symm ab tb yb hsep x,
      ← eval_score hr]
    exact hv card M x
  have hc := Short.necessary n G hG _ t y (binding_three hr) hs
  apply GraphCond.Pruned.base
  right; right; right; left
  refine ⟨hw,?_⟩
  rw [regroup_three]
  exact hc

theorem necessary_when_empty_b (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hb : R 3 = ∅) : H n G R := by
  apply necessary_when_step_three hG hr hv
  simp only [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion,
    List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
    union_empty, hb]
  exact sepEmpty _ _ _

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

theorem prune_to_reduced (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    ∃ Q : Fin 4 → Finset (Fin n), Binding Q t y ∧
      SetFormula.ValidAll G (F.bindSets Q) t y ∧ Reduced G Q ∧
      (H n G Q → H n G R) := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases hd : ∃ (i : Fin 2) (v : Fin n),
        v ∈ R i.succ.succ ∧ (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := hd
      have lt : (remove R i v 2).card + (remove R i v 3).card < m :=
        (size_remove i v hin).trans_eq hm
      obtain ⟨Q,hQ,hvalid,hred,hrestore⟩ := ih _ lt (removed hr i v)
        ((removal_valid_iff hG hr i v hin hd).mp hv) rfl
      exact ⟨Q,hQ,hvalid,hred,fun h => GraphCond.Pruned.step R i v hin hd (hrestore h)⟩
    · exact ⟨R,hr,hv,by simpa [Reduced, not_exists, not_and] using hd,fun h => h⟩

end

/-- The remaining obligation is a classification of reduced bindings
for which the third simplification does not apply. -/
theorem necessary_of_reduced
    (core : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
        SetFormula.ValidAll G (F.bindSets R) t y → Reduced G R →
          ¬ C.HoldsSets G R → ¬ W_3.HoldsSets G R → H n G R) :
    Formula.SetNecessary F H := by
  intro n G hG R t y hr hv
  obtain ⟨Q,hQ,hvalid,hred,hrestore⟩ := prune_to_reduced hG hr hv
  apply hrestore
  by_cases hc : C.HoldsSets G Q
  · exact GraphCond.Pruned.base Q (Or.inl hc)
  by_cases h : W_3.HoldsSets G Q
  · exact necessary_when_step_three hG hQ hvalid h
  · exact core n G hG Q t y hQ hvalid hred hc h

end SetProof

-- The accepted necessity proof for the conditional-inner-weight formula.
namespace ConditionalInner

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


end ConditionalInner

namespace SetProof
open IdTheory.SetTools

section ConditionalStep
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {R : Fin 4 → Finset (Fin n)}

/-- The role-preserving regrouping is the original binding. -/
theorem regroup_id (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  have e (i : Fin 4) : (![[0], [1], [2], [3]] : Fin 4 → List (Fin 4)) i = [i] := by
    decide +revert
  funext i
  simp only [regroup, e, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty]

/-- Step 2 followed by step 2.2 has the condition of the accepted
conditional-inner-weight formula. -/
theorem conditional_condition : ConditionalInner.H = H_2_2 := rfl

/-- Replacing the inner treatment weights uses only the global Markov property. -/
theorem eval_conditional_inner {card : Fin n → ℕ} (hG : Acyclic G)
    (hr : Binding R t y) (M : Model G (fun i => Fin (card i)))
    (ha : DSep G {t} (R 2) ∅) (hb : DSep G {t} (R 3) ∅)
    (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x =
      (ConditionalInner.F.bindSets R).eval M.joint x := by
  have ea (w : ∀ i, Fin (card i)) :
      cond M.joint {t} (R 2) w = cond M.joint {t} ∅ w := by
    simpa only [union_empty] using markov hG M ha w
  have eb (w : ∀ i, Fin (card i)) :
      cond M.joint {t} (R 3) w = cond M.joint {t} ∅ w := by
    simpa only [union_empty] using markov hG M hb w
  simp only [F, ConditionalInner.F, Formula.bindSets,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob,
    hr.treatment, biUnion_insert, biUnion_empty, singleton_biUnion,
    union_empty, ea, eb]

/-- The necessity branch in which T is marginally separated from both
summed roles, with either role allowed to be empty. -/
theorem necessary_when_independent_weights (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ha : W_2.HoldsSets G R) (hb : W_2_2.HoldsSets G R) : H n G R := by
  have sa : DSep G {t} (R 2) ∅ := by
    simpa [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment] using ha
  have sb : DSep G {t} (R 3) ∅ := by
    simpa [W_2_2, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment] using hb
  have hc : SetFormula.ValidAll G (ConditionalInner.F.bindSets R) t y := by
    intro card M x
    rw [← eval_conditional_inner hG hr M sa sb]
    exact hv card M x
  have hh := ConditionalInner.necessary n G hG R t y hr hc
  rw [conditional_condition] at hh
  apply GraphCond.Pruned.base
  right; right; left
  refine ⟨ha, ?_⟩
  rw [regroup_id]
  apply GraphCond.Pruned.base
  right; right; left
  exact ⟨hb, by rwa [regroup_id]⟩

end ConditionalStep
end SetProof

namespace SetProof
open IdTheory.SetTools
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

/-- Reindex a sum when a free coordinate is changed. -/
theorem sum_off_update {S : Finset ι} {t : ι} (ht : t ∉ S)
    (x : ∀ i, V i) (v : V t) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off S (Function.update x t v), f z =
      ∑ z ∈ off S x, f (Function.update z t v) := by
  symm
  apply sum_nbij' (fun z => Function.update z t v)
    (fun z => Function.update z t (x t))
  · intro z hz
    refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
    by_cases h : i = t
    · subst i; simp
    · simp only [Function.update_of_ne h, (mem_filter.mp hz).2 i hi]
  · intro z hz
    refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
    by_cases h : i = t
    · subst i; simp
    · simpa only [Function.update_of_ne h] using (mem_filter.mp hz).2 i hi
  · intro z hz
    rw [Function.update_idem, ← (mem_filter.mp hz).2 t ht, Function.update_eq_self]
  · intro z hz
    have e : z t = v := ((mem_filter.mp hz).2 t ht).trans (Function.update_self _ _ _)
    rw [Function.update_idem, ← e, Function.update_eq_self]
  · exact fun _ _ => rfl

/-- A conditional of a set of one-element spaces equals one. -/
theorem cond_trivial_set (M : Model G V) {A : Finset ι}
    (hA : ∀ i ∈ A, Subsingleton (V i)) (D : Finset ι) (x : ∀ i, V i) :
    cond M.joint A D x = 1 := by
  have e : marg M.joint (A ∪ D) x = marg M.joint D x := by
    unfold marg
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_union, or_imp, forall_and]
    exact and_iff_right (fun i hi => (hA i hi).elim _ _)
  rw [cond, e, div_self (margin_pos M D x).ne']

/-- If A has one possible value, the shape has no free dependence on t. -/
theorem score_trivial_a_update (M : Model G V) {t y : ι} {A B : Finset ι}
    (ha : t ∉ A) (hb : t ∉ B) (hA : ∀ i ∈ A, Subsingleton (V i))
    (x : ∀ i, V i) (v : V t) :
    score M.joint t y A B (Function.update x t v) = score M.joint t y A B x := by
  unfold score
  rw [sum_off_update (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [cond_trivial_set M hA, one_mul, inner, Function.update_idem,
    condEq M.joint (show t ∉ B ∪ (∅ : Finset ι) by simpa using hb)]

end

section PathObstruction
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {R : Fin 4 → Finset (Fin n)}

/-- Every directed treatment-outcome path in a valid binding must
meet A. The proof uses one-element spaces for A, without restricting B. -/
theorem no_directed_path_avoiding_a (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    t ∉ ancestors (under G (R 2)) {y} := by
  classical
  intro hpath
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let J := under G (R 2)
  have sub : J.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hJ : Acyclic J := acyclic_subgraph hG sub
  obtain ⟨W⟩ := Short.copyWitness J t (R 2) ta
    (fun i j hi hj => (mem_sdiff.mp hj).2 hi)
  let M := W.model
  let x := W.x
  let z := Function.update (x 1) t (x 0 t)
  have zt : z t = x 0 t := Function.update_self _ _ _
  have zy : z y = x 1 y := Function.update_of_ne ty.symm _ _
  have different : x 0 y ≠ x 1 y :=
    W.different y ya ((Short.mem_ancestors_singleton_iff _ _ _).mp hpath)
  have big (b : Fin 2) : (1 / 2 : ℝ) < M.doJoint {t} (x b) (x b) :=
    (by norm_num : (1 / 2 : ℝ) < 15 / 16).trans (W.rootMass b)
  have lo : (1 / 2 : ℝ) < M.effect t y (x 1) := by
    apply (big 1).trans_le
    exact single_le_sum (fun w _ => M.doJoint_nonneg _ _ w) (by simp)
  have hi : M.effect t y z < (1 / 2 : ℝ) := by
    unfold Model.effect
    rw [M.doJoint_congr {t} (x0' := x 0) (by simpa using zt)]
    convert Short.marginal_lt_of_outside (M.doJoint {t} (x 0))
      (M.doJoint_nonneg _ _) (M.sum_doJoint hJ _ _) {y} z (x 0)
      (by simpa [zy] using different) (big 0) using 1 <;> norm_num
  have valid0 := ((hv W.card).anti sub) M z
  have valid1 := ((hv W.card).anti sub) M (x 1)
  rw [eval_score hr] at valid0 valid1
  have e : score M.joint t y (R 2) (R 3) z =
      score M.joint t y (R 2) (R 3) (x 1) :=
    score_trivial_a_update M ta tb (fun i hi => by
      change Subsingleton (Fin (W.card i))
      rw [W.oneCard i hi]
      infer_instance) (x 1) (x 0 t)
  change _ = M.effect t y z at valid0
  change _ = M.effect t y (x 1) at valid1
  linarith

/-- In particular an empty A rules out every causal path from t to y. -/
theorem no_directed_path_when_empty_a (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (ha : R 2 = ∅) :
    t ∉ ancestors G {y} := by
  simpa [ha] using no_directed_path_avoiding_a hG hr hv

end PathObstruction
end SetProof

namespace SetProof
open IdTheory.SetTools
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

theorem marg_trivial_union (P : (∀ i, V i) → ℝ) {B : Finset ι}
    (hB : ∀ i ∈ B, Subsingleton (V i)) (S : Finset ι) (x : ∀ i, V i) :
    marg P (B ∪ S) x = marg P S x := by
  unfold marg
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and, mem_union, or_imp, forall_and]
  exact and_iff_right (fun i hi => (hB i hi).elim _ _)

theorem cond_trivial_right (P : (∀ i, V i) → ℝ) {B : Finset ι}
    (hB : ∀ i ∈ B, Subsingleton (V i)) (U S : Finset ι) (x : ∀ i, V i) :
    cond P U (B ∪ S) x = cond P U S x := by
  rw [cond,cond,show U ∪ (B ∪ S) = B ∪ (U ∪ S) by ext; simp; tauto,
    marg_trivial_union P hB, marg_trivial_union P hB]

/-- Variables with one possible value may be dropped from B even
without a graphical removal rule. -/
theorem score_trivial_b (M : Model G V) {t y : ι} {A B : Finset ι}
    (ta : t ∉ A) (yt : y ≠ t) (hB : ∀ i ∈ B, Subsingleton (V i))
    (x : ∀ i, V i) : score M.joint t y A B x = mediator M.joint t y A x := by
  have eo : off (A ∪ B) x = off A x := by
    ext z
    simp only [off,mem_filter,mem_univ,true_and,mem_union,not_or]
    constructor
    · intro h i hi
      by_cases hb : i ∈ B
      · exact (hB i hb).elim _ _
      · exact h i ⟨hi,hb⟩
    · exact fun h i hi => h i hi.1
  have ec (z : ∀ i, V i) :
      cond M.joint {y} (insert t (A ∪ B)) z = cond M.joint {y} (insert t A) z := by
    rw [show insert t (A ∪ B) = B ∪ insert t A by ext; simp; tauto]
    exact cond_trivial_right M.joint hB _ _ z
  unfold score mediator inner
  simp only [eo, cond_trivial_set M hB, one_mul, ec]
  refine sum_congr rfl fun z _ => ?_
  rw [← cond_total M.joint ta yt z (fun _ => margin_pos M _ _)]

end
end SetProof

namespace SetProof
open IdTheory.SetTools
section CommonSource
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {R : Fin 4 → Finset (Fin n)}

theorem no_common_source_avoiding_b (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (s : Fin n) (sb : s ∉ R 3) :
    let H := under G (insert t (R 3))
    ¬ (s ∈ ancestors H {t} ∧ s ∈ ancestors H (R 2) ∧ s ∈ ancestors H {y}) := by
  classical
  dsimp only
  rintro ⟨ht, ha, hy⟩
  obtain ⟨hty,ta,tb,ya,yb,ab⟩ := apart hr
  let A := R 2
  let H := under G (insert t (R 3))
  obtain ⟨a, haA, hpa⟩ := (Short.mem_ancestors_iff_reaches _ _ _).mp ha
  have hsub : H.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hH : Acyclic H := by
    obtain ⟨rank, hrank⟩ := hG
    exact ⟨rank, fun i j hj => hrank i j (hsub i hj)⟩
  have htH (j : Fin n) : t ∉ H j := fun h => (mem_sdiff.mp h).2 (by simp)
  obtain ⟨W⟩ := Short.copyWitness H s (R 3) sb
    (fun i j hi hj => (mem_sdiff.mp hj).2 (mem_insert_of_mem hi))
  let card := W.card
  let M := W.model
  let x := W.x
  have hdt : x 0 t ≠ x 1 t :=
    W.different t tb ((Short.mem_ancestors_singleton_iff _ _ _).mp ht)
  have hda : x 0 a ≠ x 1 a :=
    W.different a (disjoint_left.mp ab haA) hpa
  have hdy : x 0 y ≠ x 1 y :=
    W.different y yb ((Short.mem_ancestors_singleton_iff _ _ _).mp hy)
  have hf (w : ∀ i, Fin (card i)) : 0 ≤ M.joint w :=
    Finset.prod_nonneg fun i _ => (M.pos i w (w i)).le
  have hn : ∑ w, M.joint w = 1 := by
    rw [← M.doJoint_empty (x 0), M.sum_doJoint hH]
  have hA : (3 / 4 : ℝ) < cond M.joint A {t} (x 1) :=
    Short.cond_large_of_two_points M.joint hf hn _ _ _ _
      (W.obsMass 1) (W.obsMass 0) (fun h => hdt (h t (by simp)))
  have hY : (3 / 4 : ℝ) < cond M.joint {y} A (x 1) :=
    Short.cond_large_of_two_points M.joint hf hn _ _ _ _
      (W.obsMass 1) (W.obsMass 0) (fun h => hda (h a haA))
  have hformula : (9 / 16 : ℝ) < (F.bindSets R).eval M.joint (x 1) := by
    rw [eval_score hr, score_trivial_b M ta hty.symm (fun i hi => by
      change Subsingleton (Fin (W.card i))
      rw [W.oneCard i hi]
      infer_instance), mediator]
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
    exact Short.marginal_lt_of_outside (M.doJoint {t} (x 1)) (M.doJoint_nonneg _ _)
      (M.sum_doJoint hH _ _) {y} (x 1) z
      (fun h => hdy ((Function.update_of_ne hty.symm _ _).symm.trans (h y (by simp)))) hmass
  have hvalid := ((hv card).anti hsub) M (x 1)
  change _ = M.effect t y (x 1) at hvalid
  linarith


end CommonSource
end SetProof

namespace SetProof
open IdTheory.SetTools
section CoreReduction
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {R : Fin 4 → Finset (Fin n)}

/-- No vertex can feed t, y and A along paths whose internal vertices
avoid B, after the outgoing treatment edges are cut. -/
theorem no_common_source (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (s : Fin n) :
    let J := under G (insert t (R 3))
    ¬ (s ∈ ancestors J {t} ∧ s ∈ ancestors J (R 2) ∧ s ∈ ancestors J {y}) := by
  dsimp only
  intro h
  have tb := (apart hr).2.2.1
  have sb : s ∉ R 3 := by
    apply Short.back_prop (under G (insert t (R 3))) {t} (fun i => i ∉ R 3) _ _ s h.1
    · simpa using tb
    · intro c hc j hj hb
      exact (mem_sdiff.mp hj).2 (mem_insert_of_mem hb)
  exact no_common_source_avoiding_b hG hr hv s sb h

/-- A smaller remaining classification problem. Its extra premises are
consequences of validity, rather than assumptions of necessity. -/
theorem necessary_of_reduced_core
    (core : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
        SetFormula.ValidAll G (F.bindSets R) t y → Reduced G R →
          ¬ C.HoldsSets G R → ¬ W_3.HoldsSets G R →
          (¬ W_2.HoldsSets G R ∨ ¬ W_2_2.HoldsSets G R) →
          (R 3).Nonempty →
          t ∉ ancestors (under G (R 2)) {y} →
          (∀ s, let J := under G (insert t (R 3));
            ¬ (s ∈ ancestors J {t} ∧ s ∈ ancestors J (R 2) ∧
              s ∈ ancestors J {y})) → H n G R) :
    Formula.SetNecessary F H := by
  apply necessary_of_reduced
  intro n G hG R t y hr hv red hc hw
  by_cases weights : W_2.HoldsSets G R ∧ W_2_2.HoldsSets G R
  · exact necessary_when_independent_weights hG hr hv weights.1 weights.2
  have nonempty : (R 3).Nonempty := by
    by_contra hn
    have empty : R 3 = ∅ := not_nonempty_iff_eq_empty.mp hn
    apply hw
    simp only [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, empty]
    exact sepEmpty _ _ _
  exact core n G hG R t y hr hv red hc hw (not_and_or.mp weights) nonempty
    (no_directed_path_avoiding_a hG hr hv) (no_common_source hG hr hv)

end CoreReduction
end SetProof

namespace SetProof
open IdTheory.SetTools
section EmptyA
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {R : Fin 4 → Finset (Fin n)}

/-- With A empty, validity and the first simplification already imply
one of the original criterion's alternatives. -/
theorem necessary_when_empty_a_step_one (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ha : R 2 = ∅) (hw : W_1.HoldsSets G R) : H n G R := by
  have no_path := no_directed_path_when_empty_a hG hr hv ha
  have noanc : ¬ (Crit.anc ⟨[], []⟩ 0 1 : Crit 4).HoldsSets G R := by
    simpa [Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment, hr.outcome] using no_path
  have sy : (Crit.dsep ⟨[], []⟩ [1] [2] [3] : Crit 4).HoldsSets G R := by
    simpa [Crit.HoldsSets, Mut.graphSets, roleUnion, ha] using sepEmpty G (R 1) (R 3)
  apply GraphCond.Pruned.base
  left
  exact Or.inr (Or.inr (Or.inl ⟨hw,noanc,Or.inl sy⟩))

end EmptyA
end SetProof

namespace SetProof
open IdTheory.SetTools

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

/-- Tables at a set of sinks do not affect margins outside that set. -/
theorem same_margin_sinks (hG : Acyclic G) (S : Finset ι)
    (sink : ∀ b ∈ S, ∀ i, b ∉ G i) (M N : Model G V)
    (hn : ∀ i ∉ S, M.cpt i = N.cpt i) {U : Finset ι}
    (hu : Disjoint U S) (x : ∀ i, V i) :
    marg N.joint U x = marg M.joint U x := by
  have closed (i) (_ : i ∈ univ \ S) : G i ⊆ univ \ S := by
    intro j hj
    exact mem_sdiff.mpr ⟨mem_univ _, fun hs => sink j hs i hj⟩
  have sub : U ⊆ univ \ S := fun i hi =>
    mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp hu hi⟩
  rw [marginalAnc hG N closed sub, marginalAnc hG M closed sub]
  exact sum_congr rfl fun z _ => prod_congr rfl fun i hi => by
    rw [hn i (mem_sdiff.mp hi).2]

/-- A function that ignores a set of sinks can have their tables summed
out of a truncated product. This applies to outcome-event indicators. -/
theorem weighted_drop_sinks (M : Model G V) (S : Finset ι)
    (sink : ∀ b ∈ S, ∀ i, b ∉ G i) (x : ∀ i, V i)
    (f : (∀ i, V i) → ℝ)
    (hf : ∀ b ∈ S, ∀ z v, f (Function.update z b v) = f z)
    (U : Finset ι) (hs : S ⊆ U) :
    weighted M x U f = weighted M x (U \ S) f := by
  induction S using Finset.induction_on generalizing U with
  | empty => simp
  | @insert b S hb ih =>
    have hbu : b ∈ U := hs (mem_insert_self _ _)
    rw [weighted_eliminate M x hbu (fun i _ => sink b (mem_insert_self _ _) i)]
    have he : (fun z => ∑ v : V b, f (Function.update z b v) * M.cpt b z v) = f := by
      funext z
      simp only [hf b (mem_insert_self _ _), ← mul_sum, M.norm, mul_one]
    rw [he, ih (fun c hc => sink c (mem_insert_of_mem hc))
      (fun c hc => hf c (mem_insert_of_mem hc)) (U.erase b)
      (fun c hc => mem_erase.mpr ⟨ne_of_mem_of_not_mem hc hb,
        hs (mem_insert_of_mem hc)⟩)]
    congr 1
    ext i
    simp only [mem_sdiff, mem_erase, mem_insert]
    tauto

/-- Changes confined to sinks outside the treatment and outcome do not
change the causal effect. No do-calculus hypothesis is used. -/
theorem same_effect_sinks (S : Finset ι)
    (sink : ∀ b ∈ S, ∀ i, b ∉ G i) (M N : Model G V)
    (hn : ∀ i ∉ S, M.cpt i = N.cpt i) {t y : ι}
    (ht : t ∉ S) (hy : y ∉ S) (x : ∀ i, V i) :
    N.effect t y x = M.effect t y x := by
  let f : (∀ i, V i) → ℝ := fun z => if z y = x y then 1 else 0
  have he (L : Model G V) :
      L.effect t y x = weighted L x (univ \ {t}) f := by
    rw [weighted_do]
    simp only [Model.effect, marg, sum_filter, mem_singleton, forall_eq,
      f, ite_mul, one_mul, zero_mul]
  have hf (b) (hb : b ∈ S) (z : ∀ i, V i) (v : V b) :
      f (Function.update z b v) = f z := by
    simp only [f, Function.update_of_ne (ne_of_mem_of_not_mem hb hy).symm]
  have sub : S ⊆ univ \ {t} := by
    intro b hb
    exact mem_sdiff.mpr ⟨mem_univ _, by simpa using ne_of_mem_of_not_mem hb ht⟩
  rw [he N, he M, weighted_drop_sinks N S sink x f hf _ sub,
    weighted_drop_sinks M S sink x f hf _ sub]
  unfold weighted
  exact sum_congr rfl fun z _ => congrArg (f z * ·)
    (prod_congr rfl fun i hi => by rw [hn i (mem_sdiff.mp hi).2])

/-- Freeze the inputs to sink tables; all other tables are preserved. -/
def freeze_sinks (M : Model G V) (S : Finset ι) (x : ∀ i, V i) :
    Model (bar G S) V where
  cpt i z v := if i ∈ S then M.cpt i x v else M.cpt i z v
  local_ i z w h := by
    by_cases hi : i ∈ S
    · funext v; simp only [ite_eq_left hi]
    · funext v
      simp only [ite_eq_right hi]
      exact congrFun (M.local_ i z w (by simpa only [bar, ite_eq_right hi] using h)) v
  pos i z v := by split <;> apply M.pos
  norm i z := by
    by_cases hi : i ∈ S
    · simp only [ite_eq_left hi, M.norm]
    · simp only [ite_eq_right hi, M.norm]

end

section CutB
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {R : Fin 4 → Finset (Fin n)}

/-- A set whose vertices have no incident edges is separated from every
disjoint set, even after conditioning on further variables. -/
theorem detached_set_sep {K : Graph (Fin n)} {X S Z : Finset (Fin n)}
    (incoming : ∀ b ∈ S, K b = ∅)
    (outgoing : ∀ b ∈ S, ∀ i, b ∉ K i) (hx : Disjoint X S) :
    DSep K X S Z := by
  apply Short.sep_coloring (fun i => i ∉ S)
  · exact fun i hi => disjoint_left.mp hx hi
  · exact fun i hi h => h hi
  intro c _ i hi _ j hj _
  by_cases hc : c ∈ S
  · rw [incoming c hc, insert_empty_eq] at hi hj
    rw [mem_singleton.mp hi, mem_singleton.mp hj]
  · have no (k) (hk : k ∈ insert c (K c)) : k ∉ S := by
      rcases mem_insert.mp hk with rfl | hk
      · exact hc
      · exact fun hs => outgoing k hs c hk
    exact iff_of_true (no i hi) (no j hj)

/-- Cutting the outgoing edges of B turns any valid Shape50 binding
into a valid one-set Shape14 binding. B may still have arbitrary incoming
edges; their tables disappear when computing margins outside B. -/
theorem short_valid_after_cut_b (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    SetFormula.ValidAll (under G (R 3))
      (Short.F.bindSets (fun i : Fin 3 => R i.castSucc)) t y := by
  intro card M x
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let J := under G (R 3)
  let K := bar J (R 3)
  have subJ : J.Sub G := fun _ _ hi => (mem_sdiff.mp hi).1
  have subKJ : K.Sub J := by
    intro i j hj
    by_cases hi : i ∈ R 3
    · simp [K,bar,hi] at hj
    · simpa only [K,bar,ite_eq_right hi] using hj
  have acJ : Acyclic J := acyclic_subgraph hG subJ
  have acK : Acyclic K := acyclic_subgraph acJ subKJ
  have sink : ∀ b ∈ R 3, ∀ i, b ∉ J i :=
    fun b hb i hi => (mem_sdiff.mp hi).2 hb
  let N : Model K (fun i => Fin (card i)) := freeze_sinks M (R 3) x
  let N' : Model J (fun i => Fin (card i)) := N.lift subKJ
  have tables (i) (hi : i ∉ R 3) : M.cpt i = N'.cpt i := by
    funext z v
    exact (ite_eq_right hi).symm
  have cm (U D : Finset (Fin n)) (hd : Disjoint (U ∪ D) (R 3))
      (z : ∀ i, Fin (card i)) :
      cond N.joint U D z = cond M.joint U D z := by
    change cond N'.joint U D z = _
    rw [cond, cond, same_margin_sinks acJ (R 3) sink M N' tables hd,
      same_margin_sinks acJ (R 3) sink M N' tables (hd.mono_left subset_union_right)]
  have em : mediator N.joint t y (R 2) x = mediator M.joint t y (R 2) x := by
    unfold mediator
    apply sum_congr rfl
    intro z _
    rw [cm (R 2) {t} (by simp only [disjoint_union_left,
      disjoint_singleton_left]; exact ⟨ab,tb⟩),
      cm {y} (R 2) (by simp only [disjoint_union_left,
        disjoint_singleton_left]; exact ⟨yb,ab⟩)]
  have sep : DSep K {y} (R 3) (insert t (R 2)) :=
    detached_set_sep (fun b hb => by simp [K,bar,hb])
      (fun b hb i hi => sink b hb i (subKJ i hi)) (by simpa using yb)
  have val := ((hv card).anti (fun i => (subKJ i).trans (subJ i))) N x
  rw [eval_score hr, step_three acK N ta ty.symm ab tb yb sep x] at val
  rw [eval_mediator hr, ← em, val]
  exact same_effect_sinks (R 3) sink M N' tables tb yb x

/-- A complete one-set necessary condition in the graph with the
outgoing B edges removed, valid for every size of A and B. -/
theorem short_necessary_after_cut_b (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    Crit.Pruned C_3 D_3 (under G (R 3)) (fun i : Fin 3 => R i.castSucc) := by
  have hJ : Acyclic (under G (R 3)) :=
    acyclic_subgraph hG (fun _ _ hi => (mem_sdiff.mp hi).1)
  exact Short.necessary n _ hJ _ t y (binding_three hr)
    (short_valid_after_cut_b hG hr hv)

end CutB
end SetProof

namespace SetProof
open IdTheory.SetTools

section MoralObstruction
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {R : Fin 4 → Finset (Fin n)}

/-- A coloring is constant on every unconditioned part of an ancestral
family. This includes the links between parents of a conditioned collider. -/
def ClosedFamilies (G : Graph (Fin n)) (A : Finset (Fin n))
    (P : Fin n → Prop) : Prop :=
  ∀ c ∈ ancestors G A, ∀ i ∈ insert c (G c), i ∉ A →
    ∀ j ∈ insert c (G c), j ∉ A → (P i ↔ P j)

/-- A moral connection inside the ancestors of A cannot join the two
directed branches displayed here. Unlike a common-source obstruction,
this also rules out paths opened by several members of A together. -/
theorem no_moral_bridge_after_cut_b (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    {p u : Fin n}
    (hp : p ∈ ancestors (under (under G (R 3)) (R 2)) {t})
    (ha : p ∈ ancestors (under G (R 3)) (R 2))
    (uy : Reaches (under (under G (R 3)) (R 2)) u y)
    (bridge : ∀ P, P p → ClosedFamilies (under G (R 3)) (R 2) P → P u) : False := by
  exact Short.no_color_bridge (binding_three hr) (short_valid_after_cut_b hG hr hv)
    hp ha uy bridge

end MoralObstruction
end SetProof

namespace SetProof
open IdTheory.SetTools

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

/-- Every formula reading only variables outside a sink set is insensitive
to changes of tables on that set. -/
theorem bound_eval_same_sink_tables (hG : Acyclic G) (S : Finset ι)
    (sink : ∀ b ∈ S, ∀ i, b ∉ G i) (M N : Model G V)
    (hn : ∀ i ∉ S, M.cpt i = N.cpt i)
    {k : ℕ} (R : Fin k → Finset ι) (hr : ∀ i, Disjoint (R i) S)
    (f : Formula (Fin k)) (x : ∀ i, V i) :
    (f.bindSets R).eval N.joint x = (f.bindSets R).eval M.joint x := by
  induction f generalizing x with
  | prob v C =>
    have hd : Disjoint (C.biUnion R) S :=
      (disjoint_biUnion_left C R S).mpr (fun i _ => hr i)
    simp only [Formula.bindSets,SetFormula.eval_prob,cond]
    rw [same_margin_sinks hG S sink M N hn (disjoint_union_left.mpr ⟨hr v,hd⟩),
      same_margin_sinks hG S sink M N hn hd]
  | mul f g ihf ihg =>
    simp only [Formula.bindSets,SetFormula.eval_mul,ihf,ihg]
  | sum U f ih =>
    simp only [Formula.bindSets,SetFormula.eval_sum]
    exact sum_congr rfl fun z _ => ih z
  | div f g ihf ihg =>
    simp only [Formula.bindSets,SetFormula.eval_div,ihf,ihg]

end

section Heredity
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {R : Fin 4 → Finset (Fin n)}

/-- Delete a set of vertices from all role sets. -/
def erase_roles (R : Fin 4 → Finset (Fin n)) (S : Finset (Fin n)) :
    Fin 4 → Finset (Fin n) := fun i => R i \ S

theorem binding_erase_roles (hr : Binding R t y) (S : Finset (Fin n))
    (ht : t ∉ S) (hy : y ∉ S) : Binding (erase_roles R S) t y := by
  refine ⟨?_,?_,fun i j hij => (hr.disjoint i j hij).mono sdiff_subset sdiff_subset⟩
  · simp [erase_roles,hr.treatment,ht]
  · simp [erase_roles,hr.outcome,hy]

theorem erase_roles_remove (S : Finset (Fin n)) (i : Fin 2) (v : Fin n)
    (hv : v ∈ S) : erase_roles (remove R i v) S = erase_roles R S := by
  funext j
  by_cases hj : j = i.succ.succ
  · subst j
    change (Function.update R i.succ.succ (R i.succ.succ \ {v}) i.succ.succ) \ S =
      R i.succ.succ \ S
    rw [Function.update_self]
    ext w
    simp only [mem_sdiff,mem_singleton]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · intro h
      exact ⟨⟨h.1,by rintro rfl; exact h.2 hv⟩,h.2⟩
  · simp only [erase_roles,remove,Function.update_of_ne hj]

/-- An isolated vertex of either summed role satisfies its removal rule. -/
theorem detached_drop (hr : Binding R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (hin : G v = ∅) (hout : ∀ j, v ∉ G j) :
    (D i).HoldsSets G (isolateRole R i v) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have sep (X Z : Finset (Fin n)) (h : v ∉ X) : DSep G X {v} Z :=
    detached_set_sep (by simpa using hin) (by simpa using hout) (by simpa using h)
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    apply (drop_a_iff hr v).mpr
    exact Or.inl ⟨sep _ _ (disjoint_left.mp ab hv),
      sep _ _ (by simpa using ne_of_mem_of_not_mem hv ta)⟩
  · change v ∈ R 3 at hv
    apply (drop_b_iff hr v).mpr
    exact Or.inl (sep _ _ (by
      simp only [mem_insert,not_or]
      exact ⟨ne_of_mem_of_not_mem hv tb,disjoint_right.mp ab hv⟩))

/-- All isolated vertices in a chosen set can be removed, without a
cardinality restriction on either summed role. -/
theorem erase_detached_preserves {card : Fin n → ℕ}
    (hG : Acyclic G) (hr : Binding R t y) (S : Finset (Fin n))
    (ht : t ∉ S) (hy : y ∉ S)
    (incoming : ∀ v ∈ S, G v = ∅) (outgoing : ∀ v ∈ S, ∀ j, v ∉ G j)
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = (F.bindSets (erase_roles R S)).eval M.joint x := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases hit : ∃ (i : Fin 2) (v : Fin n), v ∈ R i.succ.succ ∧ v ∈ S
    · obtain ⟨i,v,hv,hs⟩ := hit
      have hd := detached_drop hr i v hv (incoming v hs) (outgoing v hs)
      rw [removal_preserves hG hr i v hv hd M x,
        ih _ ((size_remove i v hv).trans_eq hm) (removed hr i v) rfl,
        erase_roles_remove S i v hs]
    · have outside (j : Fin 4) : Disjoint (R j) S := by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
        · simpa [hr.treatment] using ht
        · simpa [hr.outcome] using hy
        · exact disjoint_left.mpr fun v hv hs => hit ⟨0,v,hv,hs⟩
        · exact disjoint_left.mpr fun v hv hs => hit ⟨1,v,hv,hs⟩
      have he : erase_roles R S = R :=
        funext fun j => sdiff_eq_self_of_disjoint (outside j)
      rw [he]

/-- Heredity under vertex deletion. Cutting the outgoing edges of any
set away from t and y, and deleting that set from the summed roles,
preserves universal validity. Singleton value spaces are not needed. -/
theorem valid_after_cut_sets (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (S : Finset (Fin n)) (ht : t ∉ S) (hy : y ∉ S) :
    SetFormula.ValidAll (under G S) (F.bindSets (erase_roles R S)) t y := by
  intro card M x
  let J := under G S
  let K := bar J S
  have subJ : J.Sub G := fun _ _ hi => (mem_sdiff.mp hi).1
  have subK : K.Sub J := by
    intro i j hi
    by_cases h : i ∈ S
    · simp [K,bar,h] at hi
    · simpa only [K,bar,ite_eq_right h] using hi
  have acJ : Acyclic J := acyclic_subgraph hG subJ
  have acK : Acyclic K := acyclic_subgraph acJ subK
  have sink : ∀ b ∈ S, ∀ i, b ∉ J i :=
    fun b hb i hi => (mem_sdiff.mp hi).2 hb
  let N : Model K (fun i => Fin (card i)) := freeze_sinks M S x
  let N' : Model J (fun i => Fin (card i)) := N.lift subK
  have tables (i) (hi : i ∉ S) : M.cpt i = N'.cpt i := by
    funext z v
    exact (ite_eq_right hi).symm
  have ep := erase_detached_preserves acK hr S ht hy
    (fun v hv => by simp [K,bar,hv])
    (fun v hv j hj => sink v hv j (subK j hj)) N x
  have ee := bound_eval_same_sink_tables acJ S sink M N' tables
    (erase_roles R S) (fun i => disjoint_left.mpr fun v hv hs => (mem_sdiff.mp hv).2 hs)
    F x
  change (F.bindSets (erase_roles R S)).eval N.joint x = _ at ee
  rw [← ee, ← ep]
  exact (((hv card).anti (fun i => (subK i).trans (subJ i))) N x).trans
    (same_effect_sinks S sink M N' tables ht hy x)

/-- Delete B and any further chosen variables. Every resulting one-set
formula remains universally valid. -/
theorem short_valid_after_cut_sets (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (S : Finset (Fin n)) (ht : t ∉ S) (hy : y ∉ S) (hb : R 3 ⊆ S) :
    SetFormula.ValidAll (under G S)
      (Short.F.bindSets (fun i : Fin 3 => R i.castSucc \ S)) t y := by
  have ac : Acyclic (under G S) :=
    acyclic_subgraph hG (fun _ _ hi => (mem_sdiff.mp hi).1)
  have he : R 3 \ S = ∅ := sdiff_eq_empty_iff_subset.mpr hb
  have h := short_valid_after_cut_b ac (binding_erase_roles hr S ht hy)
    (valid_after_cut_sets hG hr hv S ht hy)
  simpa only [erase_roles,he,under_empty] using h

/-- The full one-set necessary condition holds for every such deletion,
not merely for singleton choices of the remaining A role. -/
theorem short_necessary_after_cut_sets (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (S : Finset (Fin n)) (ht : t ∉ S) (hy : y ∉ S) (hb : R 3 ⊆ S) :
    Crit.Pruned C_3 D_3 (under G S) (fun i : Fin 3 => R i.castSucc \ S) := by
  have ac : Acyclic (under G S) :=
    acyclic_subgraph hG (fun _ _ hi => (mem_sdiff.mp hi).1)
  exact Short.necessary n _ ac _ t y (binding_three (binding_erase_roles hr S ht hy))
    (short_valid_after_cut_sets hG hr hv S ht hy hb)

/-- Moral obstructions persist after deleting B together with any
chosen portion of A (and any other vertices away from t and y). -/
theorem no_moral_bridge_after_cut_sets (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (S : Finset (Fin n)) (ht : t ∉ S) (hy : y ∉ S) (hb : R 3 ⊆ S)
    {p u : Fin n}
    (hp : p ∈ ancestors (under (under G S) (R 2 \ S)) {t})
    (ha : p ∈ ancestors (under G S) (R 2 \ S))
    (uy : Reaches (under (under G S) (R 2 \ S)) u y)
    (bridge : ∀ P, P p → ClosedFamilies (under G S) (R 2 \ S) P → P u) : False := by
  exact Short.no_color_bridge (binding_three (binding_erase_roles hr S ht hy))
    (short_valid_after_cut_sets hG hr hv S ht hy hb) hp ha uy bridge

end Heredity
end SetProof
namespace Independent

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




noncomputable section
section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
  {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- The second step uses exactly the CI in W_2. -/
theorem eval_step2 (hg : Acyclic G) (hW : W_2.HoldsSets G R)
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = (ConditionalInner.F.bindSets R).eval M.joint x := by
  have ds : DSep G (R 0) (R 3) ∅ := by
    simpa [W_2,Crit.HoldsSets,Mut.graphSets,roleUnion] using hW
  have eq (z : ∀ i, Fin (card i)) : cond M.joint (R 0) (R 3) z =
      cond M.joint (R 0) ∅ z := by
    simpa only [union_empty] using markov hg M ds z
  simp only [F,ConditionalInner.F,Formula.bindSets,SetFormula.eval_sum,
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
  have h : SetFormula.ValidAll G (ConditionalInner.F.bindSets R) t y := by
    intro card M x
    rw [← eval_step2 hg hW,valid card M x]
  exact ConditionalInner.necessary n G hg R t y hr h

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
        ConditionalInner.smaller_sep ds Subset.rfl sdiff_subset (by simp [apart.2.2.2.2.1])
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
The polynomial lemmas and sink-table perturbation are reused from ConditionalInner. -/
namespace ThreeBlock

open IdTheory.SetTools.Binary IdTheory.SetTools.Lines

noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y v : Fin n}
  {A B S : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

abbrev State (n : ℕ) := Fin n → Fin 2

def score (P : Law (Fin n)) (t y : Fin n) (A B : Finset (Fin n))
    (x : State n) : ℝ :=
  ∑ z ∈ off (insert t (A ∪ B)) x,
    ConditionalInner.wt P A t x z * marg P B z * marg P {t} z *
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
  have h : z t = x t := ConditionalInner.FD.memOff.mp hz t (by simp [ta,tb])
  rw [sum_off_one,mul_sum]
  simp only [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have b : marg M.joint (R 3) (Function.update z t u) = marg M.joint (R 3) z :=
    marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi tb) _ _
  have mt : marg M.joint {t} x = marg M.joint {t} z :=
    marg_congr _ _ (by simp [h])
  rw [ConditionalInner.wt,Function.update_idem,← h,Function.update_eq_self,mt]
  simp only [cond,union_comm (R 2) {t},singleton_union,union_empty,ConditionalInner.FD.total hg,div_one,b]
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
    productScore M.joint t y A B x = ConditionalInner.target M t y x := by
  have e (u : Fin 2) : off (insert t (A ∪ B)) (Function.update x t u) =
      off (insert t (A ∪ B)) x := by
    ext z
    simp only [ConditionalInner.FD.memOff]
    exact forall₂_congr fun i hi => by
      rw [Function.update_of_ne (show i ≠ t by rintro rfl; exact hi (mem_insert_self _ _))]
  simp only [ConditionalInner.target,← hv M,score,e,ConditionalInner.wt,Function.update_self]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_mul,← sum_mul,← sum_mul,sum_marg_insert M.joint ta]

/-- At an isolated zero of the full conditioning marginal, validity
forces one of the three block marginals or the outcome numerator to vanish. -/
theorem productPole
    (hv : ∀ (M : Net G) x, productScore M.joint t y A B x = ConditionalInner.target M t y x)
    (M N : Net G) (u : ℝ)
    (hu : mass (line M N u) (insert t (A ∪ B)) = 0)
    (hn : ∀ z ∈ (off (insert t (A ∪ B)) (nil (Fin n))).erase (nil _),
      marg (line M N u) (insert t (A ∪ B)) z ≠ 0) :
    mass (line M N u) A * mass (line M N u) B * mass (line M N u) {t} *
      mass (line M N u) (insert y (insert t (A ∪ B))) = 0 := by
  let x := nil (Fin n)
  obtain ⟨c,cp,he⟩ := ConditionalInner.targetPoly M N t y x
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
    (obs : ∀ (M : Net G) x, productScore M.joint t y A B x = ConditionalInner.target M t y x) :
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
    exact ConditionalInner.gapModel hg hb hi' (fun p => ni (mem_of_mem_erase p)) (full i hi')
  obtain ⟨M₀,hc₀,hd₀⟩ := separate hg hb full cy
  have g : Generic G (fun M => cross M.joint D v y ≠ 0) :=
    genLaw _ (fun P => cross P D v y) (fun _ => Iff.rfl) (fun _ _ => crossPoly _ _ _ _ _)
  have e := genMany ((off D (nil (Fin n))).erase (nil _)) (Different (G := G) D v)
    (fun _ _ => genDiff _ _ _ _) (fun i hi => ⟨M₀,hd₀ i hi⟩)
  obtain ⟨M,⟨hc,hd⟩,hm⟩ := meet (genAnd g e.1) (ConditionalInner.genGap G v D (W.erase v))
    ⟨M₀,hc₀,hd₀⟩ gap
  let x := nil (Fin n)
  let r := cond M.joint {v} D x
  have er : r = marg M.joint (insert v D) x / marg M.joint D x := by
    simp only [r,cond,singleton_union]
  have hr : 0 < r := er ▸ div_pos (ConditionalInner.FD.pos M _ _) (ConditionalInner.FD.pos M _ _)
  obtain ⟨N,u,hs,hu⟩ := ConditionalInner.FD.shift M ho r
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
        refine mem_erase.mpr ⟨hn,ConditionalInner.FD.memOff.mpr fun i hi => ?_⟩
        by_cases p : i = v
        · subst i; exact e
        · exact ConditionalInner.FD.memOff.mp hz _ (by simp [hi,p])
      intro eq
      apply hd _ h
      change r = _
      rw [cond,singleton_union,eq_div_iff (massPos M _ _)]
      exact (sub_eq_zero.mp eq).symm
    · rw [ite_eq_right e,neg_mul,sub_neg_eq_add]
      exact (add_pos (ConditionalInner.FD.pos M _ _) (mul_pos hr (ConditionalInner.FD.pos M _ _))).ne'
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
    (ConditionalInner.F.bindSets R).eval M.joint x = (F_step1.bindSets R).eval M.joint x := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := binding_apart hr
  have ds : DSep G {y} {t} (R 2 ∪ R 3) := by
    simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using hW
  have eq (w : ∀ i, Fin (card i)) :
      cond M.joint {y} (insert t (R 2 ∪ R 3)) w =
      cond M.joint {y} (R 2 ∪ R 3) w := by
    simpa only [singleton_union] using markov hg M ds w
  simp only [ConditionalInner.F,F_step1,Formula.bindSets,SetFormula.eval_sum,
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
    SetFormula.ValidAll G (ConditionalInner.F.bindSets R) t y := by
  intro card M x
  rw [eval_forty_step1 hg hr hW,← eval_step1 hg hr hW,valid card M x]

/-- In particular, W_1 implies the exact set condition H_2 of Shape40. -/
theorem necessary_H2_of_step1 (hg : Acyclic G) (hr : Binding R t y)
    (valid : SetFormula.ValidAll G (F.bindSets R) t y)
    (hW : W_1.HoldsSets G R) : H_2 n G R := by
  exact ConditionalInner.necessary n G hg R t y hr (valid_forty_of_step1 hg hr hW valid)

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
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines ConditionalInner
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
  exact (ConditionalInner.sumProd M.joint M.joint ta ab x).trans (by rw [FD.total hg,mul_one])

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
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines ConditionalInner
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y v : Fin n}
  {A B C S : Finset (Fin n)}

/-- The symmetric product version, allowing any of its three blocks to be empty. -/
def productScoreSets (P : Law (Fin n)) (y : Fin n) (A B C : Finset (Fin n))
    (x : State n) : ℝ :=
  ∑ z ∈ off (A ∪ B ∪ C) x,
    marg P A z * marg P B z * marg P C z * cond P {y} (A ∪ B ∪ C) z

theorem productPoleSets
    (hv : ∀ (M : Net G) x, productScoreSets M.joint y A B C x = ConditionalInner.target M t y x)
    (M N : Net G) (u : ℝ)
    (hu : mass (line M N u) (A ∪ B ∪ C) = 0)
    (hn : ∀ z ∈ (off (A ∪ B ∪ C) (nil (Fin n))).erase (nil _),
      marg (line M N u) (A ∪ B ∪ C) z ≠ 0) :
    mass (line M N u) A * mass (line M N u) B * mass (line M N u) C *
      mass (line M N u) (insert y (A ∪ B ∪ C)) = 0 := by
  let x := nil (Fin n)
  obtain ⟨c,cp,he⟩ := ConditionalInner.targetPoly M N t y x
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
    (obs : ∀ (M : Net G) x, productScoreSets M.joint y A B C x = ConditionalInner.target M t y x) :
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
    exact ConditionalInner.gapModel hg hb hi' (fun p => ni (mem_of_mem_erase p)) (full i hi')
  obtain ⟨M₀,hc₀,hd₀⟩ := separate hg hb full cy
  have g : Generic G (fun M => cross M.joint D v y ≠ 0) :=
    genLaw _ (fun P => cross P D v y) (fun _ => Iff.rfl) (fun _ _ => crossPoly _ _ _ _ _)
  have e := genMany ((off D (nil (Fin n))).erase (nil _)) (Different (G := G) D v)
    (fun _ _ => genDiff _ _ _ _) (fun i hi => ⟨M₀,hd₀ i hi⟩)
  obtain ⟨M,⟨hc,hd⟩,hm⟩ := meet (genAnd g e.1) (ConditionalInner.genGap G v D (W.erase v))
    ⟨M₀,hc₀,hd₀⟩ gap
  let x := nil (Fin n)
  let r := cond M.joint {v} D x
  have er : r = marg M.joint (insert v D) x / marg M.joint D x := by
    simp only [r,cond,singleton_union]
  have hr : 0 < r := er ▸ div_pos (ConditionalInner.FD.pos M _ _) (ConditionalInner.FD.pos M _ _)
  obtain ⟨N,u,hs,hu⟩ := ConditionalInner.FD.shift M ho r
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
        refine mem_erase.mpr ⟨hn,ConditionalInner.FD.memOff.mpr fun i hi => ?_⟩
        by_cases p : i = v
        · subst i; exact e
        · exact ConditionalInner.FD.memOff.mp hz _ (by simp [hi,p])
      intro eq
      apply hd _ h
      change r = _
      rw [cond,singleton_union,eq_div_iff (massPos M _ _)]
      exact (sub_eq_zero.mp eq).symm
    · rw [ite_eq_right e,neg_mul,sub_neg_eq_add]
      exact (add_pos (ConditionalInner.FD.pos M _ _) (mul_pos hr (ConditionalInner.FD.pos M _ _))).ne'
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
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines ConditionalInner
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
      productScoreSets M.joint x A B C z = ConditionalInner.target M t x z)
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
    change productScoreSets M.joint x A B C z = ConditionalInner.target M t x z at e
    rw [restrict_scoreSets aj xa xb xc ab ac bc W iso] at e
    exact e

end
end ThreeBlock

namespace ThreeBlock
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines ConditionalInner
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
      productScoreSets M.joint x A B {t} z = ConditionalInner.target M t x z := by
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
      productScoreSets M.joint x A B {t} z = ConditionalInner.target M t x z := by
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
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines ConditionalInner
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
  rw [← sum_mul,ConditionalInner.sumProd M.joint M.joint ta ab x,FD.total hg,mul_one]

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
open ThreeBlock ConditionalInner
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
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines ConditionalInner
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
  exact ConditionalInner.sumProd P Q ta ab x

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
open ThreeBlock ConditionalInner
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
  have au : ancestors G (X ∪ Y ∪ Z) ⊆ U := ConditionalInner.anc_subset cl hsub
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
open ThreeBlock ConditionalInner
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
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines ConditionalInner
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
open ThreeBlock ConditionalInner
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

end Independent

namespace SetProof

theorem necessary_when_step_two {n : ℕ} {G : Graph (Fin n)}
    {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hw : W_2.HoldsSets G R) : H n G R := by
  have h := Independent.necessary n G hg R t y hr ((step_two_valid_iff hg hr hw).mp hv)
  apply GraphCond.Pruned.base
  right; right; left
  refine ⟨hw, ?_⟩
  rw [regroup_id]
  exact h

end SetProof


namespace Boundary
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines ConditionalInner
noncomputable section
variable {n k : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {A B J X U S Z : Finset (Fin n)} {v t y : Fin n}
abbrev Cell (n k : ℕ) := Fin n → Fin k
abbrev NetK (G : Graph (Fin n)) (k : ℕ) := Model G (fun _ => Fin k)

noncomputable def event (E : Finset (Fin n)) (x : Cell n k) (P : Cell n k → ℝ)
    (w : Cell n k) := if w ∈ agree E x then P w else 0

theorem ev_marg (P : Cell n k → ℝ) (E Z : Finset (Fin n)) (x z : Cell n k)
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

theorem marg_free (F : Cell n k → ℝ) (hv : v ∉ U) (z : Cell n k) :
    marg F U z = ∑ w ∈ off (univ \ insert v U) z, ∑ b, F (Function.update w v b) := by
  rw [← sum_off_insert (by simp), show insert v (univ \ insert v U) = univ \ U by
    ext i; by_cases e : i = v <;> simp [e,hv]]
  unfold marg off
  simp


def weightJ (P : Cell n k → ℝ) (t : Fin n) (A J : Finset (Fin n)) (x z : Cell n k) :=
  marg P (insert t A) (Function.update z t (x t)) / marg P A z * marg P J z

def avg (M : NetK G k) (t : Fin n) (A J B : Finset (Fin n))
    (x : Cell n k) (g : Cell n k → ℝ) :=
  ∑ z ∈ off (J ∪ B) x, weightJ M.joint t A J x z * marg M.joint B z *
    (marg g (J ∪ B) z / marg M.joint (J ∪ B) z)

def Good (G : Graph (Fin n)) (t : Fin n) (A J B X : Finset (Fin n)) :=
  ∀ k : ℕ, (k = 2 ∨ k = 3) → ∀ (M : NetK G k) (x : Cell n k)
    (E : Finset (Fin n)), E ⊆ X →
    avg M t A J B x (event E x M.joint) =
      marg M.joint {t} x * marg (M.doJoint {t} x) E x

theorem good_expand {X : Finset (Fin n)} (aj : A ⊆ J) (hg : Good G t A J B X)
    (vt : v ∉ insert t (J ∪ B)) (vx : v ∈ X) (vg : v ∉ G v) :
    Good (under G {v}) t A J B (X.erase v ∪ G v) := by
  classical
  intro k hk M x E sub
  let C := E ∩ X.erase v
  let D := E ∩ G v
  have union : C ∪ D = E := by
    ext i
    have h (e : i ∈ E) := mem_union.mp (sub e)
    simp only [C,D,mem_union,mem_inter]; tauto
  have vc : v ∉ C := by simp [C]
  have vd : v ∉ D := by simp [D,vg]
  let val (w : Cell n k) := if w ∈ agree D x then (1/2 : ℝ) else 1/4
  let N : NetK G k := {
    cpt := fun i w b => if i = v then
      (if b = x v then val w else (1-val w)/((k:ℝ)-1)) else M.cpt i w b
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
      split_ifs <;> rcases hk with rfl|rfl <;> norm_num <;> exact M.pos _ _ _
    norm := by
      intro i w
      by_cases h : i = v
      · simp only [h,ite_true]
        have eq : ∀ a : Fin k, ∑ b : Fin k, (if b = a then val w else (1-val w)/((k:ℝ)-1)) = 1 := by
          intro a
          rcases hk with rfl|rfl
          · rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> norm_num [Fin.sum_univ_succ]
          · rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
              norm_num [Fin.sum_univ_succ] <;> ring
        exact eq _
      simp [h,M.norm]
  }
  let f (w : Cell n k) := ∏ j ∈ univ.erase v, M.cpt j w (w j)
  have fix (w : Cell n k) (b : Fin k) (i : Fin n) :
      M.cpt i (Function.update w v b) = M.cpt i w :=
    M.local_ _ _ _ fun j hj => Function.update_of_ne (by simpa using (mem_sdiff.mp hj).2) _ _
  have keep (w : Cell n k) (b : Fin k) (i : Fin n) :
      N.cpt i (Function.update w v b) = N.cpt i w :=
    by
      by_cases e : i = v
      · subst i
        exact N.local_ _ _ _ fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj vg) _ _
      simp only [N,ite_eq_right e,fix]
  have jm (w : Cell n k) (b : Fin k) : M.joint (Function.update w v b) = M.cpt v w b * f w := by
    rw [Model.joint,← mul_prod_erase _ _ (mem_univ v),fix,Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [fix,Function.update_of_ne (mem_erase.mp hj).1]
  have jn (w : Cell n k) (b : Fin k) : N.joint (Function.update w v b) = N.cpt v w b * f w := by
    rw [Model.joint,← mul_prod_erase _ _ (mem_univ v),keep,Function.update_self]
    congr 1
    apply prod_congr rfl
    intro j hj
    have e := (mem_erase.mp hj).1
    rw [keep,Function.update_of_ne e]
    simp [N,e]
  have same (Z : Finset (Fin n)) (hv : v ∉ Z) (z : Cell n k) :
      marg N.joint Z z = marg M.joint Z z := by
    rw [marg_free _ hv,marg_free M.joint hv]
    simp only [jm,jn,← sum_mul,M.norm,N.norm]
  have ev (U : Finset (Fin n)) (hu : v ∉ U) (w : Cell n k) (b : Fin k) :
      Function.update w v b ∈ agree U x ↔ w ∈ agree U x := by
    simp only [mem_agree]
    exact forall₂_congr fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hu)]

  have trans (P Q : (Cell n k → ℝ)) (l : Cell n k → ℝ)
      (pm : ∀ w b, P (Function.update w v b) = M.cpt v w b * l w)
      (qn : ∀ w b, Q (Function.update w v b) = N.cpt v w b * l w)
      (Z : Finset (Fin n)) (hv : v ∉ Z) (z : Cell n k) :
      marg (event (insert v C) x Q) Z z =
        (marg (event E x P) Z z + marg (event C x P) Z z)/4 := by
    rw [marg_free _ hv,marg_free _ hv,marg_free _ hv,← sum_add_distrib,sum_div]
    apply sum_congr rfl
    intro w _
    have e (b : Fin k) : Function.update w v b ∈ agree (insert v C) x ↔
        b = x v ∧ w ∈ agree C x := by
      rw [← ev C vc w b]; simp [mem_agree]
    have ec : w ∈ agree E x ↔ w ∈ agree C x ∧ w ∈ agree D x := by
      rw [← union]; simp [mem_agree,or_imp,forall_and]
    have ve : v ∉ E := by rw [← union]; simp [vc,vd]
    simp only [event,e,ev C vc,ev E ve,ec,pm,qn,ite_and]
    by_cases hc : w ∈ agree C x <;> by_cases hd : w ∈ agree D x <;>
      simp [hc,hd,← sum_mul,M.norm,N,val] <;> ring

  have ht : v ∉ ({t} : Finset (Fin n)) := fun e => vt (singleton_subset_iff.mpr (mem_insert_self t _) e)
  have one := hg k hk N x (insert v C) (insert_subset vx (inter_subset_right.trans (erase_subset _ _)))
  have two := hg k hk (M.lift (show (under G {v}).Sub G from fun _ _ e => (mem_sdiff.mp e).1))
      x C (inter_subset_right.trans (erase_subset _ _))

  change avg M t A J B x (event C x M.joint) = marg M.joint {t} x * marg (M.doJoint {t} x) C x at two
  have vs : v ∉ J ∪ B := fun h => vt (mem_insert_of_mem h)
  have va : v ∉ insert t A := fun h => vt (insert_subset_insert _ (aj.trans subset_union_left) h)
  have vb : v ∉ B := fun h => vs (mem_union_right _ h)
  have left : avg N t A J B x (event (insert v C) x N.joint) =
      (avg M t A J B x (event E x M.joint) + avg M t A J B x (event C x M.joint))/4 := by
    unfold avg
    rw [← sum_add_distrib,sum_div]
    apply sum_congr rfl
    intro z _

    simp only [weightJ,same _ va,same A (fun h => va (mem_insert_of_mem h)),same J (fun h => vs (mem_union_left _ h)),same _ vb,same _ vs,trans _ _ f jm jn _ vs]
    ring
  let l (w : Cell n k) := if w t = x t then
    ∏ i ∈ (univ \ {t}).erase v, M.cpt i w (w i) else (0:ℝ)
  have mv : v ∈ (univ \ {t} : Finset (Fin n)) := mem_sdiff.mpr ⟨mem_univ _,ht⟩
  have tv : t ≠ v := (show v ≠ t by simpa using ht).symm
  have pm (w : Cell n k) (b : Fin k) :
      M.doJoint {t} x (Function.update w v b) = M.cpt v w b * l w := by
    simp only [Model.doJoint,mem_singleton,forall_eq,Function.update_of_ne tv,l]
    split
    · rw [← mul_prod_erase _ _ mv,fix,Function.update_self]
      congr 1
      exact prod_congr rfl fun i hi => by rw [fix,Function.update_of_ne (ne_of_mem_erase hi)]
    rw [mul_zero]
  have qn (w : Cell n k) (b : Fin k) :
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


theorem good_front (hG : Acyclic G) (aj : A ⊆ J) (nt : ¬ Reaches (under G (J ∪ B)) t y) (start : Good G t A J B {y})
    (su : J ∪ B ⊆ U) (cl : ∀ i ∈ U, G i ⊆ U) :
    ∃ P : Finset (Fin n), Disjoint P U ∧ (∀ i ∈ P, Reaches G i y) ∧ Good (under G P) t A J B (Front G U y) := by
  classical
  obtain ⟨r,hr⟩ := hG
  let X (P : Finset (Fin n)) := insert y (P.biUnion G) \ P
  suffices work : ∀ P : Finset (Fin n), Disjoint P U → (∀ i ∈ P, Reaches (under G (J ∪ B)) i y) → Good (under G P) t A J B (X P) →
      ∃ P : Finset (Fin n), Disjoint P U ∧ (∀ i ∈ P, Reaches G i y) ∧ Good (under G P) t A J B (Front G U y) from
    work ∅ (by simp) (by simp) (by simpa [X] using start)
  intro P
  induction hm : n - P.card using Nat.strong_induction_on generalizing P with
  | ind k ih =>
    intro pu path ok
    by_cases sub : X P ⊆ U
    · have anc : ancestors G (insert y U) ⊆ P ∪ U := by
        have aux (i) (h : i ∈ insert y (P.biUnion G)) : i ∈ P ∪ U :=
          mem_union.mpr (or_iff_not_imp_left.mpr fun n => sub (mem_sdiff.mpr ⟨h,n⟩))
        exact fun i hi => back_prop G _ (fun i => i ∈ P ∪ U)
          (fun j hj => (mem_insert.mp hj).elim (fun e => aux j (mem_insert.mpr (Or.inl e)))
            (mem_union_right _))
          (fun j hj k hk => (mem_union.mp hj).elim (fun m => aux k
            (mem_insert_of_mem (mem_biUnion.mpr ⟨j,m,hk⟩))) (fun m => mem_union_right _ (cl _ m hk))) i hi
      refine ⟨P,pu,fun i hi => reaches_sub (FD.underSub _ _) (path i hi),fun k hk M x E he => ok k hk M x E (he.trans ?_)⟩
      · intro i hi
        obtain ⟨iu,h⟩ := mem_inter.mp hi
        refine mem_sdiff.mpr ⟨?_,disjoint_right.mp pu iu⟩
        rcases mem_insert.mp h with eq|h
        · exact mem_insert.mpr (Or.inl eq)
        obtain ⟨j,hj,e⟩ := mem_biUnion.mp h
        obtain ⟨ja,ju⟩ := mem_sdiff.mp hj
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,(mem_union.mp (anc ja)).resolve_right ju,e⟩)
    obtain ⟨v,hv,nu⟩ := not_subset.mp sub
    have np := (mem_sdiff.mp hv).2
    have nv : v ∉ (under G P) v := fun e => lt_irrefl _ (hr v v (mem_sdiff.mp e).1)
    have vp : Reaches (under G (J ∪ B)) v y := by
      rcases mem_insert.mp (mem_sdiff.mp hv).1 with rfl|h
      · exact .refl
      obtain ⟨i,hi,e⟩ := mem_biUnion.mp h
      exact (path i hi).head (mem_sdiff.mpr ⟨e,fun m => nu (su m)⟩)
    have hnxt := good_expand aj ok (fun h => (mem_insert.mp h).elim
      (fun e => nt (e ▸ vp)) (fun m => nu (su m))) hv nv
    have smaller : n - (insert v P).card < k := by
      have h := card_le_univ (insert v P)
      rw [Fintype.card_fin,card_insert_of_notMem np] at h
      rw [card_insert_of_notMem np]; omega
    refine ih _ smaller (insert v P) rfl (disjoint_insert_left.mpr ⟨nu,pu⟩) (fun i hi => (mem_insert.mp hi).elim (fun e => e.symm ▸ vp) (path i)) ?_
    have g : under (under G P) {v} = under G (insert v P) := by
      funext j; ext k; simp [under]; tauto
    have e : (X P).erase v ∪ (under G P) v = X (insert v P) := by
      ext j
      have ne (h : j ∈ G v) : j ≠ v := by rintro rfl; exact lt_irrefl _ (hr _ _ h)
      simp only [X,under,mem_union,mem_erase,mem_sdiff,mem_insert,biUnion_insert]; tauto
    rwa [g,e] at hnxt



end
end Boundary


namespace Boundary
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines ConditionalInner
noncomputable section
variable {n k : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {A B J X U S Z : Finset (Fin n)} {v t y : Fin n}
theorem fixed {z x : Cell n k} (h : z ∈ off S x) : ∀ i ∉ S, z i = x i := by simpa [off] using h

variable {E : Finset (Fin n)}

theorem avg_eq (M : NetK G k) (x : Cell n k) (g : Cell n k → ℝ)
    (ta : t ∉ A) (tb : t ∉ B) (hj : J = A ∨ J = insert t A) :
    avg M t A J B x g =
    ∑ z ∈ off (A ∪ B) x, marg M.joint (insert t A) z * marg M.joint B z *
      (if t ∈ J then ∑ u : Fin k, cond M.joint {t} A (Function.update z t u) *
        (marg g (J ∪ B) (Function.update z t u) /
         marg M.joint (J ∪ B) (Function.update z t u))
       else marg g (J ∪ B) z / marg M.joint (J ∪ B) z) := by
  have ht : t ∉ A ∪ B := by simp [ta,tb]
  have mu (D : Finset (Fin n)) (nd : t ∉ D) (z : Cell n k) (u : Fin k) :
      marg M.joint D (Function.update z t u) = marg M.joint D z :=
    marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi nd) _ _
  rcases hj with rfl|rfl
  · apply sum_congr rfl
    intro z hz
    rw [weightJ,← fixed hz t ht, Function.update_eq_self,
      div_mul_cancel₀ _ (massPos _ _ _),ite_eq_right ta]
  unfold avg
  rw [insert_union,sum_off_insert ht]
  refine sum_congr rfl fun z hz => ?_
  rw [ite_eq_left (mem_insert_self _ _),mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [weightJ,Function.update_idem,← fixed hz t ht, Function.update_eq_self,
      mu B tb,cond,singleton_union,mu A ta]
  ring

theorem start (hg : Acyclic G) (hr : Binding R t y)
    (hj : J = R 2 ∨ J = insert t (R 2))
    (hv : SetFormula.ValidAll G
      ((if t ∈ J then F else SetProof.F_one).bindSets R) t y) :
    Good G t (R 2) J (R 3) {y} := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := SetProof.apart hr
  intro k hk M x E sub
  rw [avg_eq M x _ ta tb hj]
  have tot (w : Cell n k) : marg M.joint ∅ w = 1 := by
    rw [← M.doJoint_empty w,marg_empty,M.sum_doJoint hg]
  have mt (z : Cell n k) (hz : z ∈ off (R 2 ∪ R 3) x) :
      marg M.joint (insert t (R 2)) z =
        marg M.joint {t} x * cond M.joint (R 2) {t} z := by
    have h : marg M.joint {t} x = marg M.joint {t} z :=
      marg_congr _ _ (by simp [fixed hz t (by simp [ta,tb])])
    rw [h,cond,union_comm,singleton_union,mul_div_cancel₀ _ (massPos M _ _)]
  have mb (z : Cell n k) : marg M.joint (R 3) z = cond M.joint (R 3) ∅ z := by
    rw [cond,union_empty,tot,div_one]
  by_cases h : y ∈ E
  · rw [Subset.antisymm sub (singleton_subset_iff.mpr h)]
    change _ = _ * M.effect t y x
    rw [← hv (fun _ => k) M x]
    rcases hj with rfl|rfl
    · rw [ite_eq_right ta,SetProof.eval_simple hr,SetProof.simple,mul_sum]
      apply sum_congr rfl
      intro z hz
      rw [ite_eq_right ta,mt z hz,mb,ev_marg _ _ _ _ _ (by
        simpa using fixed hz y (by simp [ya,yb]))]
      simp only [cond,mul_assoc]
    rw [ite_eq_left (mem_insert_self _ _),SetProof.eval_score hr,SetProof.score,mul_sum]
    apply sum_congr rfl
    intro z hz
    have ez (u : Fin k) : ∀ i ∈ ({y} : Finset _), Function.update z t u i = x i := by
      simpa [ty.symm] using fixed hz y (by simp [ya,yb])
    simp only [ite_eq_left (mem_insert_self _ _),mt z hz,mb z,ev_marg _ _ _ _ _ (ez _),
      insert_union, SetProof.inner,cond,mul_assoc]
  have he : E = ∅ := eq_empty_of_forall_notMem fun i hi => h (mem_singleton.mp (sub hi) ▸ hi)
  have ev : event E x M.joint = M.joint := by funext w; simp [he,event,mem_agree]
  rw [ev]
  simp only [div_self (massPos M _ _),mul_one,
    he,marg_empty (M.doJoint _ _),M.sum_doJoint hg]
  rw [splitSum ab,← sumMargSet M.joint (show Disjoint (R 2) {t} by simp [ta]) x,
    union_comm (R 2) {t},singleton_union]
  refine sum_congr rfl fun z _ => ?_
  have c (w : Cell n k) (hw : w ∈ off (R 3) z) :
      marg M.joint (insert t (R 2)) w = marg M.joint (insert t (R 2)) z :=
    marg_congr _ _ (fun i hi => fixed hw i
      (disjoint_left.mp (disjoint_insert_left.mpr ⟨tb,ab⟩) hi))
  have m := sumMargSet M.joint (disjoint_empty_right (R 3)) z
  rw [union_empty,tot] at m
  conv => rhs; rw [← mul_one (marg _ _ z), ← m, mul_sum]
  exact sum_congr rfl fun w hw => by rw [c w hw,sum_cond_one M.joint ta w (SetProof.margin_pos M _ _),ite_self,mul_one]

theorem averaged (ta : t ∉ A) (tb : t ∉ B) (aj : A ⊆ J)
    (ok : Good G t A J B X) (he : E ⊆ X) (nt : t ∉ E)
    (M : Net G) (x : State n) :
    (∑ z ∈ off (J ∪ B) x, marg M.joint J z * marg M.joint B z *
      (marg (event E x M.joint) (J ∪ B) z / marg M.joint (J ∪ B) z)) =
    ∑ u : Fin 2, marg M.joint {t} (Function.update x t u) *
      marg (M.doJoint {t} (Function.update x t u)) E (Function.update x t u) := by
  let f (u : Fin 2) (z : State n) := weightJ M.joint t A J (Function.update x t u) z *
    marg M.joint B z * (marg (event E x M.joint) (J ∪ B) z / marg M.joint (J ∪ B) z)
  have q (u : Fin 2) : marg M.joint {t} (Function.update x t u) *
      marg (M.doJoint {t} (Function.update x t u)) E (Function.update x t u) =
      ∑ z ∈ off (J ∪ B) x, f u z := by
    have ev : event E (Function.update x t u) M.joint = event E x M.joint := by
      funext z
      have e : z ∈ agree E (Function.update x t u) ↔ z ∈ agree E x := by
        simp only [mem_agree]
        exact forall₂_congr fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi nt)]
      simp only [event,e]
    rw [← ok 2 (.inl rfl) M _ _ he,avg,ev]
    by_cases ht : t ∈ J ∪ B
    · have eq : off (J ∪ B) (Function.update x t u) = off (J ∪ B) x := by
        ext z
        simp only [FD.memOff]
        exact forall₂_congr fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem ht hi).symm]
      rw [eq]
    rw [SetProof.sum_off_update ht]
    have mu (P : Law (Fin n)) (D : Finset (Fin n)) (nd : t ∉ D) (z : State n) :
        marg P D (Function.update z t u) = marg P D z :=
      marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi nd) _ _
    simp only [f,weightJ,Function.update_idem,mu _ _ ta,mu _ _ tb,mu _ _ ht,
      mu _ J (fun h => ht (mem_union_left _ h))]
  simp only [q]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  simp only [f,weightJ,Function.update_self,← sum_mul,← sum_div]
  rw [sum_marg_insert M.joint ta,
    div_self (massPos M _ _),one_mul]

end
end Boundary


namespace Boundary
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines ConditionalInner
noncomputable section
variable {n k : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {A B J X U S Z : Finset (Fin n)} {v t y : Fin n}

variable {x c : Fin n} {K : Graph (Fin n)}

theorem pureBlock (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (aj : A ⊆ J)
    (ab : Disjoint J B) (hs : S = J ∪ B) (hu : U = ancestors G S)
    (good : Good K t A J B X) (eq : ∀ i ∈ U, K i = G i)
    (xx : x ∈ X) (xu : x ∈ U) (xs : x ∉ S) (xt : x ≠ t)
    (ha : ∃ a ∈ J, Touch G S U x a) (hb : ∃ b ∈ B, Touch G S U x b) : False := by
  classical
  let L := Block G S U x
  let W := univ.filter (Touch G S U x)
  let LG : Graph (Fin n) := fun c => if L c then G c else ∅
  let J' := J ∩ W
  let B' := B ∩ W
  let S' := J' ∪ B'
  have sub : S' ⊆ S := by
    rw [hs]
    exact union_subset_union inter_subset_left inter_subset_left
  have cl : ∀ i ∈ U, G i ⊆ U := by
    rw [hu]; exact fun _ hi _ hj => paClosed _ _ hi hj
  have lu (i) (h : L i) := block_in xu cl h
  have jl (i) (h : L i) : LG i = G i := ite_eq_left h
  have js : LG.Sub K := by
    intro i
    by_cases hi : L i
    · rw [jl i hi,eq i (lu i hi)]
    simp [LG,hi]
  obtain ⟨r,hr⟩ := hG
  have ac : Acyclic LG := ⟨r,fun i j e => hr _ _ (by
    by_cases hi : L i
    · rwa [jl i hi] at e
    simp [LG,hi] at e)⟩
  have anc (i) (h : L i) : i ∈ ancestors LG S' := by
    have ii := lu i h
    rw [hu] at ii
    obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp ii
    have first (d) (hd : L d) (ds : d ∈ S) : d ∈ ancestors LG S' := by
      have dw : d ∈ W := mem_filter.mpr ⟨mem_univ _,d,hd,mem_insert_self _ _⟩
      apply ancSelf
      rw [hs] at ds
      simp only [S',J',B',mem_union,mem_inter] at ds ⊢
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
      exact paClosed LG _ (ih lj) (by rw [jl _ lj]; exact e)
  obtain ⟨v,hv,mx⟩ := (univ.filter L).exists_max_image r
    ⟨x,mem_filter.mpr ⟨mem_univ _,block_self⟩⟩
  have lv := (mem_filter.mp hv).2
  have sink (i) : v ∉ LG i := by
    by_cases hi : L i
    · rw [jl i hi]
      exact fun e => (not_lt_of_ge (mx i (mem_filter.mpr ⟨mem_univ _,hi⟩))) (hr _ _ e)
    simp [LG,hi]
  have vs : v ∈ S' := by
    obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp (anc _ lv)
    rcases p.cases_head with rfl | ⟨j,e,_⟩
    · exact hk
    exact (sink j e).elim
  have tv : Touch G S U x v := ⟨v,lv,mem_insert_self _ _⟩
  have nx : x ∉ S' := fun h => xs (sub h)
  have xa : x ∉ J := fun h => xs (by rw [hs]; simp [h])
  have xb : x ∉ B := fun h => xs (by rw [hs]; simp [h])
  have iso (i) (ni : i ∉ W) : LG i = ∅ ∧ ∀ j, i ∉ LG j := by
    have ne : ¬ Touch G S U x i := fun e => ni (mem_filter.mpr ⟨mem_univ _,e⟩)
    refine ⟨ite_eq_right (fun h => ne ⟨i,h,mem_insert_self _ _⟩),?_⟩
    intro j
    by_cases hj : L j
    · rw [jl j hj]
      exact fun e => ne ⟨j,hj,mem_insert_of_mem e⟩
    simp [LG,hj]
  obtain ⟨a,ha,wa⟩ := ha
  obtain ⟨b,hb,wb⟩ := hb
  refine sink_obstruction (G := LG) (A := J') (B := B') (t := t) (y := x) ac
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
  · intro M z
    have e := averaged ta tb aj good (singleton_subset_iff.mpr xx)
      (by simpa using xt.symm) (M.lift js) z
    have p : productScore M.joint x J B z = target M t x z := by
      refine Eq.trans ?_ e
      apply sum_congr rfl
      intro w hw
      rw [ev_marg _ _ _ _ _ (by simpa using fixed hw x (by simp [xa,xb]))]
      rfl
    rw [iso_score ac xa xb ab W (fun i _ => iso i),swap_prod,
      iso_score ac xb (fun h => xa (mem_inter.mp h).1) (ab.symm.mono_right inter_subset_left) W
        (fun i _ => iso i),swap_prod] at p
    exact p

theorem toFirst (hs : S = J ∪ B) (hu : U = ancestors G S) (xu : x ∈ U)
    (eq : ∀ i ∈ U, K i = G i)
    (pureB : ∀ b ∈ B, ¬ Touch G S U x b)
    (h : Block G S U x c) : c ∈ ancestors K J := by
  have cu := block_in xu (by rw [hu]; exact fun _ hi _ hj => paClosed _ _ hi hj) h
  rw [hu] at cu
  obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp cu
  clear cu
  revert h
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro h
    exact ancSelf K J ((mem_union.mp (hs ▸ hk : k ∈ J ∪ B)).resolve_right
      (fun e => pureB k e ⟨_,h,mem_insert_self _ _⟩))
  | @head i j e p ih =>
    intro h
    by_cases is : i ∈ S
    · exact ancSelf K J ((mem_union.mp (hs ▸ is : i ∈ J ∪ B)).resolve_right
        (fun e => pureB i e ⟨_,h,mem_insert_self _ _⟩))
    have ju : j ∈ U := by rw [hu]; exact anc_iff_reaches.mpr ⟨k,hk,p⟩
    exact paClosed K _ (ih ((block_edge ju e is).mp h)) (by rw [eq _ ju]; exact e)

def Brief (G : Graph (Fin n)) (t y : Fin n) (A : Finset (Fin n)) :=
  ∀ k : ℕ, (k = 2 ∨ k = 3) → ∀ (M : NetK G k) (z : Cell n k),
    SetProof.mediator M.joint t y A z = M.effect t y z

theorem first_test (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hj : J = A ∨ J = insert t A) (ok : Good G t A J B X)
    (hx : x ∈ X) (xt : x ≠ t) (xs : x ∉ J ∪ B)
    (ds : DSep G {x} B J) : Brief G t x A := by
  intro k hk M w
  have q := ok k hk M w {x} (singleton_subset_iff.mpr hx)
  rw [avg_eq M w _ ta tb hj] at q
  apply mul_left_cancel₀ (massPos M {t} w)
  refine Eq.trans ?_ q
  rw [SetProof.mediator,mul_sum,splitSum ab]
  apply sum_congr rfl
  intro z hz
  rw [← mul_assoc,cond,union_comm A {t},singleton_union,
    show marg M.joint {t} z = marg M.joint {t} w from
      marg_congr _ _ (by simp [fixed hz t ta]),mul_div_cancel₀ _ (massPos M _ _)]
  have xb : x ∉ B := fun h => xs (mem_union_right _ h)
  have hsum := sumMargSet M.joint (disjoint_empty_right B) z
  rw [union_empty,← M.doJoint_empty z] at hsum
  have one : ∑ u ∈ off B z, marg M.joint B u = 1 := by
    rw [← M.doJoint_empty z,hsum,marg_empty,M.sum_doJoint hg]
  conv => lhs; rw [← mul_one (_ * _), ← one, mul_sum]
  apply sum_congr rfl
  intro u hu
  have ma : marg M.joint (insert t A) z = marg M.joint (insert t A) u :=
    (marg_congr _ _ (fun i hi => fixed hu i
      (disjoint_left.mp (disjoint_insert_left.mpr ⟨tb,ab⟩) hi))).symm
  rw [ma,← SetProof.cond_off M.joint (show Disjoint B ({x} ∪ A) from
    disjoint_union_right.mpr ⟨by simpa using xb,ab.symm⟩) hu]
  have e : u x = w x := (fixed hu x xb).trans (fixed hz x (fun h => xs
    (mem_union_left _ (show x ∈ J by rcases hj with rfl|rfl <;> simp [h]))))
  rw [mul_right_comm]
  congr 1
  rcases hj with rfl|rfl
  · rw [ite_eq_right ta,ev_marg _ _ _ _ _ (by simpa using e),union_comm J B]
    exact (markov hg M ds u).symm
  rw [ite_eq_left (mem_insert_self _ _)]
  refine (SetProof.inner_drop_b hg M ta xt ds u).symm.trans ?_
  unfold SetProof.inner
  rw [insert_union]
  apply sum_congr rfl
  intro a _
  rw [ev_marg _ _ _ _ _ (by simpa [xt] using e)]
  rfl

end
end Boundary

namespace Short
structure CopyWitnessK {n : ℕ} (G : Graph (Fin n)) (s : Fin n) (U : Finset (Fin n)) where
  card : Fin n → ℕ
  bin : ∀ i ∉ U, card i = 2
  model : Model G (fun i => Fin (card i))
  x : Fin 2 → ∀ i, Fin (card i)
  oneCard : ∀ i ∈ U, card i = 1
  different : ∀ i ∉ U, Reach G s i → x 0 i ≠ x 1 i
  rootMass : ∀ b, (15 / 16 : ℝ) < model.doJoint {s} (x b) (x b)
  obsMass : ∀ b, (15 / 32 : ℝ) < model.joint (x b)

theorem copyWitnessK {n : ℕ} (G : Graph (Fin n)) (s : Fin n)
    (U : Finset (Fin n)) (hs : s ∉ U) (hU : ∀ i j, i ∈ U → i ∉ G j) :
    Nonempty (CopyWitnessK G s U) := by
  classical
  let R (i : Fin n) : Prop := i ∉ U ∧ Reach G s i
  have hsR : R s := ⟨hs, .refl⟩
  have step (i : Fin n) (hi : R i) (his : i ≠ s) :
      ∃ p, R p ∧ p ∈ G i := by
    rcases hi.2.cases_tail with h | ⟨p, hp, he⟩
    · exact (his h).elim
    · exact ⟨p, ⟨fun hpU => hU p i hpU he, hp⟩, he⟩
  let card (i : Fin n) := if i ∉ U then 2 else 1
  have hc (i : Fin n) : 0 < card i := by
    dsimp [card]
    split_ifs <;> decide
  let x (b : Fin 2) (i : Fin n) : Fin (card i) :=
    if h : R i then ⟨b.val, by rw [show card i = 2 by simp [card, h.1]]; exact b.isLt⟩ else ⟨0, hc i⟩
  let prediction (i : Fin n) (z : ∀ j, Fin (card j)) : Fin (card i) :=
    if hi : R i ∧ i ≠ s then
      ⟨(z (step i hi.1 hi.2).choose).val, by
        have hp := (step i hi.1 hi.2).choose_spec.1
        simpa [card, hp.1, hi.1.1] using (z (step i hi.1 hi.2).choose).isLt⟩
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
    have hcard : card s = 2 := ite_eq_left hs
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
  refine ⟨⟨card, (fun i hi => ite_eq_left hi), M, x, ?_, ?_, hroot, hobs⟩⟩
  · intro i hi
    exact ite_eq_right (fun h => h hi)
  · intro i hi hp e
    have he := congrArg Fin.val e
    simp [x, show R i from ⟨hi, hp⟩] at he


variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A : Finset (Fin n)} {R : Fin 3 → Finset (Fin n)}
theorem no_common_sourceK (hG : Acyclic G) (hr : Binding R t y)
    (hv : ∀ k : ℕ, (k = 2 ∨ k = 3) → SetFormula.Valid G (fun _ => Fin k) (F.bindSets R) t y) (s : Fin n) :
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
  obtain ⟨W⟩ := copyWitnessK H s ∅ (notMem_empty _) (by simp)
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
  have ec : card = fun _ => 2 := funext fun i => W.bin i (notMem_empty _)
  have h2 : SetFormula.Valid G (fun i => Fin (card i)) (F.bindSets R) t y := by
    rw [ec]
    exact hv 2 (.inl rfl)
  have hvalid := (h2.anti hsub) M (x 1)
  change _ = M.effect t y (x 1) at hvalid
  linarith
theorem rare_obstructionK (hr : Binding R t y)
    (hv : ∀ k : ℕ, (k = 2 ∨ k = 3) → SetFormula.Valid G (fun _ => Fin k) (F.bindSets R) t y)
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
  have hval := hv 3 (.inr rfl) M z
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

theorem no_color_bridgeK (hr : Binding R t y)
    (hv : ∀ k : ℕ, (k = 2 ∨ k = 3) → SetFormula.Valid G (fun _ => Fin k) (F.bindSets R) t y)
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
  apply rare_obstructionK hr hv good _ (fun _ _ => Or.inl rfl) w₁ w₂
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
theorem under_sepK (hG : Acyclic G) (hr : Binding R t y)
    (hv : ∀ k : ℕ, (k = 2 ∨ k = 3) → SetFormula.Valid G (fun _ => Fin k) (F.bindSets R) t y)
    (ht : t ∈ ancestors G (R 2)) : DSep (under G {t}) {t} {y} ∅ := by
  apply marginal_sep
  intro i it' iy
  have no : i ∉ ancestors (under G {t}) (R 2) :=
    fun ia => no_common_sourceK hG hr hv i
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
  exact no_color_bridgeK hr hv ((mem_ancestors_singleton_iff _ _ _).mpr (avoid it')) ia
    (avoid ((mem_ancestors_singleton_iff _ _ _).mp iy)) (fun _ h _ => h)

end Short


namespace Boundary
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines ConditionalInner
noncomputable section
variable {n k : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {A B J X U S Z : Finset (Fin n)} {v t y : Fin n}
variable {x c : Fin n} {K : Graph (Fin n)}

theorem briefFacts (hg : Acyclic G) (ta : t ∉ A) (xt : x ≠ t) (xa : x ∉ A)
    (b : Brief G t x A) (ax : x ∈ ancestors G A) :
    DSep (under G {t}) {t} {x} ∅ ∧
    (t ∈ ancestors G A → DSep G {x} {t} A) ∧
    (∀ p, Reaches (under G A) p t → p ∈ ancestors G A →
       (∀ P, P p → Short.ClosedOn G A P → P x) → False) := by
  let R : Fin 3 → Finset (Fin n) := ![{t},{x},A]
  have hr : Binding R t x := by
    refine ⟨rfl,rfl,?_⟩
    intro i j h
    rcases ((by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i) with rfl|rfl|rfl <;>
      rcases ((by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j) with rfl|rfl|rfl <;>
      first | exact (h rfl).elim | simp [R,xt,xt.symm,ta,xa]
  have val (k : ℕ) (hk : k = 2 ∨ k = 3) :
      SetFormula.Valid G (fun _ => Fin k) (Short.F.bindSets R) t x := by
    intro M z
    rw [Short.eval_score hr]
    exact b k hk M z
  refine ⟨?_,?_,?_⟩
  · by_cases ht : t ∈ ancestors G A
    · exact Short.under_sepK hg hr val ht
    apply Short.marginal_sep
    intro p pt px
    obtain ⟨a,ha,pa⟩ := anc_iff_reaches.mp ax
    have pxa : Reaches (under G {t}) x a :=
      Short.reach_under_of_no_through _ pa (by
        rintro u hu ⟨_,h⟩
        obtain rfl := mem_singleton.mp hu
        exact ht (anc_iff_reaches.mpr ⟨a,ha,h⟩))
    exact Short.no_common_sourceK hg hr val p
      ⟨anc_iff_reaches.mpr ⟨_,mem_singleton_self _,pt⟩,
        anc_iff_reaches.mpr ⟨a,ha,((Short.mem_ancestors_singleton_iff _ _ _).mp px).trans pxa⟩,px⟩
  · intro ht
    by_contra ns
    obtain ⟨u,_,uy,hu⟩ := Short.out_bridge hr ht ns
    exact Short.no_color_bridgeK hr val (ancSelf _ _ (mem_singleton_self t)) ht uy hu
  intro p hp ap c
  exact Short.no_color_bridgeK hr val (anc_iff_reaches.mpr ⟨t,mem_singleton_self _,hp⟩) ap
    .refl c

end
end Boundary


namespace Boundary
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines ConditionalInner
noncomputable section
variable {n k : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {A B J X U S Z : Finset (Fin n)} {v t y : Fin n}
variable {x a : Fin n}

theorem front_path (cl : ∀ i ∈ U, G i ⊆ U) (hx : x ∈ Front G U y) :
    Reaches G x y ∧ (x ∉ U → False) ∧
    ∀ S ⊆ U, x ∉ S → Reaches (under G S) x y := by
  have xu := (mem_inter.mp hx).1
  rcases mem_insert.mp (mem_inter.mp hx).2 with rfl|h
  · exact ⟨.refl,fun h => h xu, fun _ _ _ => .refl⟩
  obtain ⟨j,hj,e⟩ := mem_biUnion.mp h
  obtain ⟨m,hm,p⟩ := anc_iff_reaches.mp (mem_sdiff.mp hj).1
  have nj := (mem_sdiff.mp hj).2
  have my : m = y := (mem_insert.mp hm).resolve_right fun h =>
    nj (anc_subset cl Subset.rfl (anc_iff_reaches.mpr ⟨m,h,p⟩))
  subst m
  refine ⟨p.head e,fun h => h xu,fun D sub nx => ?_⟩
  exact ((Short.reach_cut_last (Z := D) p).resolve_right
    (fun h => nj (anc_subset cl sub h))).head (mem_sdiff.mpr ⟨e,nx⟩)

theorem at_sink (hs : S = A ∪ B) (su : S ⊆ U)
    (cl : ∀ i ∈ U, G i ⊆ U) (ab : Disjoint A B)
    (cov : a ∈ X ∨ ∃ x ∈ X, x ∉ S ∧ Touch G S U x a) (xu : X ⊆ U)
    (mono : ∀ x ∈ X, x ∉ S → ∀ b ∈ B, ¬ Touch G S U x b)
    (ha : a ∈ A) (sink : ∀ c ∈ U, a ∉ G c)
    (link : ¬ DSep G B {a} (A \ {a})) : a ∈ X := by
  rcases cov with h|⟨x,hx,nx,c,l,e⟩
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


theorem must_step (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : SetProof.Reduced G R) : W_1.HoldsSets G R := by
  classical
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := SetProof.apart hr
  let A := R 2
  let B := R 3
  let J := insert t A
  let S := J ∪ B
  let U := ancestors G S
  let T := Front G U y
  have jb : Disjoint J B := disjoint_insert_left.mpr ⟨tb,ab⟩
  have aj : A ⊆ J := subset_insert _ _
  have ts : t ∈ S := mem_union_left _ (mem_insert_self _ _)
  have ys : y ∉ S := by simp [S,J,A,B,ty.symm,ya,yb]
  have su : S ⊆ U := ancSelf _ _
  have cl : ∀ i ∈ U, G i ⊆ U := fun _ h _ e => paClosed _ _ h e
  have tu : T ⊆ U := inter_subset_left
  have path : ¬ Reaches (under G A) t y :=
    fun p => SetProof.no_directed_path_avoiding_a hg hr hv (anc_iff_reaches.mpr ⟨_,by simp,p⟩)
  have nt : t ∉ T :=
    fun h => path ((front_path cl h).2.2 A (aj.trans (subset_union_left.trans su)) ta)
  have ok : Good G t A J B {y} :=
    start hg hr (.inr rfl) (by rw [ite_eq_left (mem_insert_self _ _)]; exact hv)
  obtain ⟨P,pu,_,good⟩ := good_front hg aj (fun p =>
    path (reaches_sub (show (under G S).Sub (under G A) from fun i =>
      sdiff_subset_sdiff Subset.rfl (aj.trans subset_union_left)) p)) ok su cl
  let K := under G P
  have eq : ∀ i ∈ U, K i = G i := fun i hi =>
    sdiff_eq_self_of_disjoint (pu.symm.mono_left (cl i hi))
  have mono (x) (hx : x ∈ T) (nx : x ∉ S) :=
    pureBlock hg ta tb aj jb rfl rfl good eq hx (tu hx) nx (ne_of_mem_of_not_mem hx nt)
  suffices DSep G {y} {t} (A ∪ B) ∨ DSep G {t} B A by
    simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome,A,B] using this
  by_cases h : DSep G {y} {t} (A ∪ B)
  · exact Or.inl h
  right
  have nsep : ¬ DSep G {y} {t} (S.erase t) := by simpa [S,J,ta,tb,A,B] using h
  obtain ⟨x,hx,nx,tx⟩ := (covered su cl ys ts nsep).resolve_left nt
  have xt : x ≠ t := ne_of_mem_of_not_mem hx nt
  have xa : x ∉ A := fun e => nx (mem_union_left _ (aj e))
  let L := Side G S U T J
  have xL : x ∈ L := side_mem.mpr ⟨hx,.inr ⟨nx,t,mem_insert_self _ _,tx⟩⟩
  have lu : L ⊆ U := fun _ hi => tu (side_mem.mp hi).1
  have lx (i) (hi : i ∈ L) (ni : i ∉ S) (b) (hb : b ∈ B) (q : Touch G S U i b) : False :=
    mono i (side_mem.mp hi).1 ni
      ((side_mem.mp hi).2.resolve_left (fun h => ni (mem_union_left _ h))).2 ⟨b,hb,q⟩
  have nta : t ∉ ancestors G A := by
    intro hta
    have ac := acyclic_subgraph hg (FD.underSub G P)
    have atK : t ∈ ancestors K A := by
      obtain ⟨i,hi,r⟩ := anc_iff_reaches.mp hta
      exact anc_iff_reaches.mpr ⟨i,hi,Independent.reaches_kept cl eq r (su (mem_union_left _ (aj hi)))⟩
    have all (i) (l : Block G S U x i) : i ∈ ancestors K A := by
      have p := toFirst (J := J) rfl (U := U) rfl (tu hx) eq (lx x xL nx) l
      exact anc_subset (fun _ h _ e => paClosed K A h e)
        (insert_subset atK (ancSelf K A)) p
    have sb := separates_full rfl su cl eq jb tu mono (empty_subset _)
    rw [union_empty] at sb
    have sep := smaller_sep sb (singleton_subset_iff.mpr xL) Subset.rfl
      (by simpa using (show x ∉ B from fun h => nx (mem_union_right _ h)))
    have b := first_test ac ta tb ab (.inr rfl) good hx xt nx sep
    have d := (briefFacts ac ta xt xa b (all _ block_self)).2.1 atK
    apply block_color (x := x) (aj.trans (subset_union_left : J ⊆ S))
      (fun i li => eq i (block_in (tu hx) cl li)) _
      ⟨x,block_self,mem_insert_self _ _⟩ tx xa ta d
    exact fun i li => anc_subset (fun _ h _ e => paClosed K _ h e)
      (subset_union_right.trans (ancSelf _ _)) (all i li)
  have ny : ¬ Reaches G t y := fun p => path ((Short.reach_cut_last p).resolve_right nta)
  have sink : ∀ c ∈ U, t ∉ G c := by
    intro c hc ec
    obtain ⟨r,le⟩ := hg
    let D := U.filter fun i => Reaches G t i
    obtain ⟨b,hd,m⟩ := D.exists_max_image r ⟨c,mem_filter.mpr ⟨hc,.single ec⟩⟩
    obtain ⟨bu,p⟩ := mem_filter.mp hd
    have bt : b ≠ t := by
      have q := (le c t ec).trans_le (m c (mem_filter.mpr ⟨hc,.single ec⟩))
      exact fun e => (ne_of_lt q) (congrArg r e.symm)
    have sk (i) (hi : i ∈ U) (e : b ∈ G i) : False :=
      (not_lt_of_ge (m i (mem_filter.mpr ⟨hi,p.tail e⟩))) (le i b e)
    have bs : b ∈ S := by
      obtain ⟨i,hi,q⟩ := anc_iff_reaches.mp bu
      rcases q.cases_head with rfl|⟨j,e,q⟩
      · exact hi
      exact (sk j (anc_iff_reaches.mpr ⟨i,hi,q⟩) e).elim
    have hb : b ∈ B := (mem_union.mp bs).resolve_left fun h =>
      nta (anc_iff_reaches.mpr ⟨b,(mem_insert.mp h).resolve_left bt,p⟩)
    have nr := red 1 b hb
    have both := not_or.mp (fun e => nr ((SetProof.drop_b_iff hr b).mpr e))
    have conn : ¬ DSep G {y} {b} (S.erase b) := by
      have e : S.erase b = insert t (R 2 ∪ (R 3 \ {b})) := by
        have na := disjoint_right.mp ab hb
        ext i
        by_cases h : i = b <;> simp [h,S,J,A,B,bt,na]
      rw [e]; exact both.2
    have cov := covered su cl ys bs conn
    rcases cov with f|⟨u,hu,nu,l⟩
    · exact ny (p.trans (front_path cl f).1)
    have f := at_sink (A := B) (B := J) (X := {u}) (by rw [union_comm])
      su cl jb.symm (.inr ⟨u,mem_singleton_self _,nu,l⟩)
      (singleton_subset_iff.mpr (tu hu)) (by
        intro i hi ni j hj tj
        obtain rfl := mem_singleton.mp hi
        exact mono _ hu nu ⟨j,hj,tj⟩ ⟨b,hb,l⟩) hb sk both.1
    exact nu (mem_singleton.mp f ▸ bs)
  by_contra hn
  have hlink : ¬ DSep G B {t} (J \ {t}) := by
    simpa [J,A,ta,← erase_eq] using (fun e : DSep G B {t} A => hn e.symm)
  have m := at_sink rfl su cl jb (.inr ⟨x,xL,nx,tx⟩) lu lx (mem_insert_self t A) sink hlink
  exact nt (side_mem.mp m).1

end
end Boundary


namespace Boundary
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines ConditionalInner
noncomputable section
variable {n k : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {A B J X U S Z : Finset (Fin n)} {v t y : Fin n}
theorem no_path (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (SetProof.F_one.bindSets R) t y) :
    t ∉ ancestors (under G (R 2)) {y} := by
  classical
  intro hpath
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := SetProof.apart hr
  let J := under G (R 2)
  have sub : J.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hJ : Acyclic J := acyclic_subgraph hG sub
  obtain ⟨W⟩ := Short.copyWitness J t (R 2) ta
    (fun i j hi hj => (mem_sdiff.mp hj).2 hi)
  let M := W.model
  let x := W.x
  let z := Function.update (x 1) t (x 0 t)
  have zt : z t = x 0 t := Function.update_self _ _ _
  have zy : z y = x 1 y := Function.update_of_ne ty.symm _ _
  have different : x 0 y ≠ x 1 y :=
    W.different y ya ((Short.mem_ancestors_singleton_iff _ _ _).mp hpath)
  have big (b : Fin 2) : (1 / 2 : ℝ) < M.doJoint {t} (x b) (x b) :=
    (by norm_num : (1 / 2 : ℝ) < 15 / 16).trans (W.rootMass b)
  have lo : (1 / 2 : ℝ) < M.effect t y (x 1) := by
    apply (big 1).trans_le
    exact single_le_sum (fun w _ => M.doJoint_nonneg _ _ w) (by simp)
  have hi : M.effect t y z < (1 / 2 : ℝ) := by
    unfold Model.effect
    rw [M.doJoint_congr {t} (x0' := x 0) (by simpa using zt)]
    convert Short.marginal_lt_of_outside (M.doJoint {t} (x 0))
      (M.doJoint_nonneg _ _) (M.sum_doJoint hJ _ _) {y} z (x 0)
      (by simpa [zy] using different) (big 0) using 1 <;> norm_num
  have valid0 := ((hv W.card).anti sub) M z
  have valid1 := ((hv W.card).anti sub) M (x 1)
  rw [SetProof.eval_simple hr] at valid0 valid1
  have e : SetProof.simple M.joint t y (R 2) (R 3) z =
      SetProof.simple M.joint t y (R 2) (R 3) (x 1) :=
    by
      have hA : ∀ i ∈ R 2, Subsingleton (Fin (W.card i)) := by
        intro i hi; rw [W.oneCard i hi]; infer_instance
      unfold SetProof.simple z
      rw [SetProof.sum_off_update (by simp [ta,tb])]
      simp only [SetProof.cond_trivial_set M hA,condEq M.joint
        (show t ∉ R 3 ∪ (∅ : Finset _) by simp [tb]),condEq M.joint
        (show t ∉ ({y} : Finset _) ∪ (R 2 ∪ R 3) by simp [ty,ta,tb])]
  change _ = M.effect t y z at valid0
  change _ = M.effect t y (x 1) at valid1
  linarith

theorem dropSimple (hg : Acyclic G) {V : Fin n → Type} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (M : Model G V) (tb : t ∉ B) (ab : Disjoint A B) (yb : y ∉ B)
    (ds : DSep G {y} B A) (x : ∀ i, V i) :
    SetProof.simple M.joint t y A B x = SetProof.mediator M.joint t y A x := by
  have h (z : ∀ i, V i) : cond M.joint {y} (A ∪ B) z = cond M.joint {y} A z := by
    rw [union_comm]; exact markov hg M ds z
  simp only [SetProof.simple, SetProof.mediator,h,splitSum ab]
  apply sum_congr rfl
  intro z _
  have e (w : ∀ i, V i) (hw : w ∈ off B z) :
      cond M.joint A {t} w * (cond M.joint B ∅ w * cond M.joint {y} A w) =
      cond M.joint A {t} z * (cond M.joint B ∅ w * cond M.joint {y} A z) := by
    rw [SetProof.cond_off M.joint (disjoint_union_right.mpr
      ⟨ab.symm,disjoint_singleton_right.mpr tb⟩) hw,
      SetProof.cond_off M.joint (disjoint_union_right.mpr
      ⟨disjoint_singleton_right.mpr yb,ab.symm⟩) hw]
  rw [sum_congr rfl e,← mul_sum,← sum_mul,SetProof.sum_cond_set M (disjoint_empty_right _),one_mul]
theorem shortCut (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (SetProof.F_one.bindSets R) t y) :
    SetFormula.ValidAll (under G (R 3))
      (Short.F.bindSets (fun i : Fin 3 => R i.castSucc)) t y := by
  intro card M x
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := SetProof.apart hr
  let J := under G (R 3)
  let K := bar J (R 3)
  have subJ : J.Sub G := fun _ _ hi => (mem_sdiff.mp hi).1
  have subKJ : K.Sub J := by
    intro i j hj
    by_cases hi : i ∈ R 3
    · simp [K,bar,hi] at hj
    · simpa only [K,bar,ite_eq_right hi] using hj
  have acJ : Acyclic J := acyclic_subgraph hG subJ
  have acK : Acyclic K := acyclic_subgraph acJ subKJ
  have sink : ∀ b ∈ R 3, ∀ i, b ∉ J i :=
    fun b hb i hi => (mem_sdiff.mp hi).2 hb
  let N : Model K (fun i => Fin (card i)) := SetProof.freeze_sinks M (R 3) x
  let N' : Model J (fun i => Fin (card i)) := N.lift subKJ
  have tables (i) (hi : i ∉ R 3) : M.cpt i = N'.cpt i := by
    funext z v
    exact (ite_eq_right hi).symm
  have cm (U D : Finset (Fin n)) (hd : Disjoint (U ∪ D) (R 3))
      (z : ∀ i, Fin (card i)) :
      cond N.joint U D z = cond M.joint U D z := by
    change cond N'.joint U D z = _
    rw [cond, cond, SetProof.same_margin_sinks acJ (R 3) sink M N' tables hd,
      SetProof.same_margin_sinks acJ (R 3) sink M N' tables (hd.mono_left subset_union_right)]
  have em : SetProof.mediator N.joint t y (R 2) x = SetProof.mediator M.joint t y (R 2) x := by
    unfold SetProof.mediator
    apply sum_congr rfl
    intro z _
    rw [cm (R 2) {t} (by simp only [disjoint_union_left,
      disjoint_singleton_left]; exact ⟨ab,tb⟩),
      cm {y} (R 2) (by simp only [disjoint_union_left,
        disjoint_singleton_left]; exact ⟨yb,ab⟩)]
  have sep : DSep K {y} (R 3) (R 2) :=
    SetProof.detached_set_sep (fun b hb => by simp [K,bar,hb])
      (fun b hb i hi => sink b hb i (subKJ i hi)) (by simpa using yb)
  have val := ((hv card).anti (fun i => (subKJ i).trans (subJ i))) N x
  rw [SetProof.eval_simple hr, dropSimple acK N tb ab yb sep x] at val
  rw [SetProof.eval_mediator hr, ← em, val]
  exact SetProof.same_effect_sinks (R 3) sink M N' tables tb yb x


end
end Boundary


namespace Boundary
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines ConditionalInner
noncomputable section
variable {n k : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {A B J X U S Z : Finset (Fin n)} {v t y : Fin n}

variable {a b : Fin n} {K : Graph (Fin n)}

theorem sumPair (P Q : Law (Fin n)) (ab : Disjoint A B) (x : State n) :
    (∑ z ∈ off (A ∪ B) x, marg P A z * marg Q B z) = marg P ∅ x * marg Q ∅ x := by
  rw [splitSum ab,← sumMargSet P (disjoint_empty_right A),union_empty,sum_mul]
  refine sum_congr rfl fun w _ => ?_
  rw [show marg Q ∅ x = marg Q ∅ w by simp [marg_empty],
    ← sumMargSet Q (disjoint_empty_right B),union_empty,mul_sum]
  exact sum_congr rfl fun z hz => by
    rw [marg_congr P A (fun i hi => FD.memOff.mp hz i (disjoint_left.mp ab hi))]

theorem sepXZ (hg : Acyclic G) (ok : Good G t A A B U)
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (xs : X ⊆ U) (zs : Z ⊆ U) (nt : t ∉ U)
    (xb : Disjoint X B) (za : Disjoint Z A) (xz : Disjoint X Z)
    (sx : DSep G X (B ∪ Z) A) (sz : DSep G Z A B) :
    DSep (under G {t}) X Z ∅ := by
  have ac := acyclic_subgraph hg (FD.underSub G {t})
  apply complete ac
  intro i hi j hj M
  let x := nil (Fin n)
  let N := M.lift (FD.underSub _ _)
  have iu := singleton_subset_iff.mpr hi
  have ju := singleton_subset_iff.mpr hj
  have su := union_subset (iu.trans xs) (ju.trans zs)
  have ns : t ∉ ({i} : Finset _) ∪ {j} := fun h => nt (su h)
  have p := averaged ta tb Subset.rfl ok su ns N x
  have prod := sumPair (ConditionalInner.event {i} x N.joint)
    (ConditionalInner.event {j} x N.joint) ab x
  rw [ConditionalInner.ev_marg _ _ _ _ _ (fun _ _ => rfl),
    ConditionalInner.ev_marg _ _ _ _ _ (fun _ _ => rfl),union_empty,union_empty] at prod
  have h : marg N.joint {i} x * marg N.joint {j} x = marg M.joint ({i} ∪ {j}) x := by
    rw [← prod]
    refine Eq.trans (Eq.trans ?_ p) ?_
    · apply sum_congr rfl
      intro z _
      have e := ev_product hg N x z rfl (xb.mono_left iu) (za.mono_left ju)
        (smaller_sep sx iu (union_subset_union Subset.rfl ju)
          (disjoint_union_right.mpr ⟨xb.mono_left iu,xz.mono iu ju⟩))
        (smaller_sep sz ju Subset.rfl (za.mono_left ju))
      change _ = _ * (marg (ConditionalInner.event ({i} ∪ {j}) x N.joint)
        (A ∪ B) z / marg N.joint (A ∪ B) z)
      rw [e,mul_mul_mul_comm (marg N.joint A z),mul_div_cancel₀ _ (massPos N _ _),
        mul_div_cancel₀ _ (massPos N _ _)]
    · have fix (u : Fin 2) : marg (N.doJoint {t} (Function.update x t u)) ({i} ∪ {j})
          (Function.update x t u) = marg M.joint ({i} ∪ {j}) x := by
        rw [show N.doJoint = M.doJoint from rfl,action_sink M (by simp [under]) ns]
        exact marg_congr _ _ fun l hl => Function.update_of_ne (ne_of_mem_of_not_mem hl ns) _ _
      simp only [fix,← sum_mul]
      have e := sum_marg_insert N.joint (notMem_empty t) x
      rw [insert_empty_eq,FD.total hg] at e
      rw [e,one_mul]
  rw [cross,insert_empty_eq,insert_empty_eq,sub_eq_zero]
  change marg M.joint (insert i {j}) x * marg M.joint ∅ x =
    marg M.joint {i} x * marg M.joint {j} x
  rw [FD.total ac,mul_one,← singleton_union]
  exact h.symm

theorem firstDirect (hg : Acyclic G) (ok : Good G t A A B U)
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (au : a ∈ U) (ha : a ∈ A) :
    DSep (under G {t}) {t} {a} ∅ := by
  apply noObsBias hg (ne_of_mem_of_not_mem ha ta)
  intro M x
  have h := ok 2 (.inl rfl) M x {a} (singleton_subset_iff.mpr au)
  have p := sumProd (ConditionalInner.event {a} x M.joint) M.joint ta ab x
  rw [ConditionalInner.ev_marg _ _ _ _ _ (fun _ _ => rfl),FD.total hg,mul_one] at p
  rw [cond,div_eq_iff (massPos M _ _),mul_comm (M.effect _ _ _),Model.effect,← h,← p]
  apply sum_congr rfl
  intro z hz
  have tz := FD.memOff.mp hz t (by simp [ta,tb])
  change _ = _ * (marg (ConditionalInner.event {a} x M.joint) (A ∪ B) z / _)
  rw [wt,weightJ,← tz, Function.update_eq_self,div_mul_cancel₀ _ (massPos M _ _),
    Independent.ThreeBlock.event_subset _ (singleton_subset_iff.mpr (mem_union_left B ha)),
    Independent.ThreeBlock.event_subset _ (singleton_subset_iff.mpr (mem_insert_of_mem ha))]
  split_ifs <;> simp [massPos M]

theorem secondDirect (hg : Acyclic G) (ok : Good G t A A B U)
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (bu : b ∈ U) (hb : b ∈ B) :
    t ∉ ancestors G {b} := by
  apply Independent.ThreeBlock.no_directed_marginal hg (ne_of_mem_of_not_mem hb tb).symm
  intro M x
  have h := ok 2 (.inl rfl) M x {b} (singleton_subset_iff.mpr bu)
  have p := sumProd M.joint (ConditionalInner.event {b} x M.joint) ta ab x
  rw [ConditionalInner.ev_marg _ _ _ _ _ (fun _ _ => rfl),union_empty] at p
  apply mul_left_cancel₀ (massPos M {t} x)
  rw [Model.effect,← h,← p]
  apply sum_congr rfl
  intro z _
  change _ = _ * (marg (ConditionalInner.event {b} x M.joint) (A ∪ B) z / _)
  rw [wt,weightJ,div_mul_cancel₀ _ (massPos M _ _),
    Independent.ThreeBlock.event_subset _ (singleton_subset_iff.mpr (mem_union_right A hb)),
    Independent.ThreeBlock.event_subset _ (singleton_subset_iff.mpr hb)]
  split_ifs <;> simp [massPos M]

end
end Boundary


namespace Boundary
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines ConditionalInner
noncomputable section
variable {n k : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {A B J X U S Z : Finset (Fin n)} {v t y : Fin n}
variable {x c : Fin n} {K : Graph (Fin n)}

theorem convey {P : Fin n → Prop} (x0 : x ∉ Z) (p : P x)
    (step : ∀ d, Block G S U x d → ∀ i ∈ insert d (G d), i ∉ Z →
      ∀ j ∈ insert d (G d), j ∉ Z → (P i ↔ P j))
    (ns : ∀ j, Block G S U x j → j ∉ S → j ∉ Z)
    (l : Touch G S U x c) (nc : c ∉ Z) : P c := by
  obtain ⟨a,ha,ea⟩ := l
  let Q (k) := ∀ u ∈ insert k (G k), u ∉ Z → P u
  have gen (k) (hk : Block G S U x k) (i) (e : i ∈ insert k (G k)) (ni : i ∉ Z)
      (pi : P i) : Q k := fun u hu nu => (step k hk i e ni u hu nu).mp pi
  have qa : Q a := by
    refine (ha (fun k => Block G S U x k → Q k)
      (fun h => gen x h _ (mem_insert_self _ _) x0 p) ?_) ha
    intro d hd j e nj
    have hl := block_edge (x := x) hd e nj
    constructor
    · intro q l
      have ne := ns _ (hl.mpr l) nj
      exact gen _ l _ (mem_insert_of_mem e) ne (q (hl.mpr l) _ (mem_insert_self _ _) ne)
    · intro q l
      have ne := ns _ l nj
      exact gen _ l _ (mem_insert_self _ _) ne (q (hl.mp l) _ (mem_insert_of_mem e) ne)
  exact qa _ ea nc

theorem prepare (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (SetProof.F_one.bindSets R) t y)
    (hs : S = R 2 ∪ R 3) (hu : U = ancestors G S) :
    t ∉ Front G U y ∧ ∃ P, Disjoint P U ∧ (∀ i ∈ P, Reaches G i y) ∧
      Good (under G P) t (R 2) (R 2) (R 3) (Front G U y) := by
  subst U S
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := SetProof.apart hr
  let A := R 2
  let B := R 3
  let S := A ∪ B
  let U := ancestors G S
  have su : S ⊆ U := ancSelf _ _
  have cl : ∀ i ∈ U, G i ⊆ U := fun _ h _ e => paClosed _ _ h e
  have path : ¬ Reaches (under G A) t y :=
    fun p => no_path hg hr hv (anc_iff_reaches.mpr ⟨_,by simp,p⟩)
  refine ⟨fun h => path ((front_path cl h).2.2 A (subset_union_left.trans su) ta),?_⟩
  have ok : Good G t A A B {y} :=
    start hg hr (.inl rfl) (by rw [ite_eq_right ta]; exact hv)
  exact good_front hg (show A ⊆ A from Subset.rfl) (fun p =>
    path (reaches_sub (show (under G S).Sub (under G A) from fun i =>
      sdiff_subset_sdiff Subset.rfl subset_union_left) p)) ok su cl

def Guard (G : Graph (Fin n)) (t y : Fin n) (S : Finset (Fin n)) :=
  t ∈ ancestors G S → DSep G {y} {t} S


end
end Boundary


namespace Boundary
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines ConditionalInner
noncomputable section
variable {n k : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {A B J X U S Z : Finset (Fin n)} {v t y : Fin n}
open SetProof

theorem contract (hg : Acyclic G) {a b c : Fin n} (ba : b ≠ a) (bc : b ≠ c) (bz : b ∉ Z)
    (h : DSep G {a} {b} Z) (e : DSep G {a} {c} (insert b Z)) :
    DSep G {a} {c} Z := by
  apply FD.byCond hg
  intro M
  have eq (x : State n) : cond M.joint {a} (insert b (insert c Z)) x =
      cond M.joint {a} Z x := by
    rw [insert_comm,← singleton_union,markov hg M e,← singleton_union,markov hg M h]
  have hb : b ∉ insert c Z := by simp [bc,bz]
  have u := cond_total M.joint (v := a) hb ba.symm (nil _) (fun _ => margin_pos M _ _)
  simp only [eq,condEq M.joint (show b ∉ ({a} : Finset _) ∪ Z by simp [ba,bz]),
    ← sum_mul,sum_cond_one M.joint hb _ (margin_pos M _ _),one_mul] at u
  exact u

theorem guard_remove (hg : Acyclic G) (vt : v ≠ t) (vy : v ≠ y) (vs : v ∉ S)
    (h : Guard G t y (insert v S))
    (d : DSep G {y} {v} S ∨ (t ∈ ancestors G S → DSep G {t} {v} S)) :
    Guard G t y S := by
  intro a
  have e := h (anc_subset (fun _ h => paClosed _ _ h)
    ((subset_insert _ _).trans (ancSelf _ _)) a)
  rcases d with d|d
  · exact contract hg vy vt vs d e
  exact (contract hg vt vy vs (d a) e.symm).symm

theorem move_t (h : DSep G (insert t B) {v} A) : DSep G {t} {v} (A ∪ B) := by
  refine ⟨sepMoveDir h.1 ?_ (singleton_subset_iff.mpr (mem_insert_self _ _)) Subset.rfl subset_union_left,
    sepMoveDir h.2 ?_ Subset.rfl (singleton_subset_iff.mpr (mem_insert_self _ _)) subset_union_left⟩ <;>
  · ext i
    simp only [mem_union,mem_insert,mem_singleton]
    tauto

variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem simpA (hg : Acyclic G) (M : Model G V)
    (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (h : DSep G {y} {v} (A ∪ B) ∨ DSep G B {v} A ∧ DSep G {t} {v} A)
    (x : ∀ i, V i) : simple M.joint t y (insert v A) B x = simple M.joint t y A B x := by
  have chain (z : ∀ i, V i) (u : V v) :
      cond M.joint (insert v A) {t} (Function.update z v u) =
        cond M.joint A {t} z * cond M.joint {v} (A ∪ {t}) (Function.update z v u) := by
    rw [← singleton_union, condChain M A {v}, condEq _ (by simp [ha,ht])]
  simp only [simple,insert_union]
  rw [sum_off_insert (show v ∉ A ∪ B by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  have avg := average_delete hg M (show v ∉ A ∪ B by simp [ha,hb]) hy
    (show v ∉ A ∪ ({t} : Finset _) by simp [ha,ht]) z z (h.symm.imp_left fun d u => by
      rw [union_comm A {t},markov hg M d.2.symm,union_comm A B,markov hg M d.1.symm])
  rw [← avg]
  simp only [chain, condEq M.joint (show v ∉ B ∪ (∅ : Finset _) by simp [hb]),mul_sum]
  exact sum_congr rfl fun u _ => by ring

theorem simpB (hg : Acyclic G) (M : Model G V)
    (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (h : DSep G A {v} B ∨ DSep G {y} {v} (A ∪ B))
    (x : ∀ i, V i) : simple M.joint t y A (insert v B) x = simple M.joint t y A B x := by
  have chain (z : ∀ i, V i) (u : V v) :
      cond M.joint (insert v B) ∅ (Function.update z v u) =
        cond M.joint B ∅ z * cond M.joint {v} B (Function.update z v u) := by
    rw [← singleton_union, condChain M B {v},union_empty,condEq _ (by simp [hb])]
  simp only [simple,union_insert]
  rw [sum_off_insert (show v ∉ A ∪ B by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  have avg := average_delete hg M (show v ∉ A ∪ B by simp [ha,hb]) hy hb z z
    (h.imp_left fun d u => (markov hg M d.symm _).symm)
  rw [← avg]
  simp only [chain, condEq M.joint (show v ∉ A ∪ ({t} : Finset _) by simp [ha,ht]),mul_sum]
  exact sum_congr rfl fun u _ => by ring

end
end Boundary


namespace Boundary
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines ConditionalInner
noncomputable section
variable {n k : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {A B J X U S Z : Finset (Fin n)} {v t y : Fin n}
theorem guard_start (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (SetProof.F_one.bindSets R) t y)
    (w : W_1.HoldsSets G R) : Guard G t y (R 2 ∪ R 3) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := SetProof.apart hr
  let A := R 2
  let B := R 3
  let S := A ∪ B
  let U := ancestors G S
  have ts : t ∉ S := by simp [S,A,B,ta,tb]
  have ys : y ∉ insert t S := by simp [S,A,B,ty.symm,ya,yb]
  have su : S ⊆ U := ancSelf _ _
  have cl : ∀ i ∈ U, G i ⊆ U := fun _ h _ e => paClosed _ _ h e
  obtain ⟨nt,P,pu,_,good⟩ := prepare hg hr hv (S:=S) (U:=U) rfl rfl
  let K := under G P
  have eq : ∀ i ∈ U, K i = G i := fun i hi =>
    sdiff_eq_self_of_disjoint (pu.symm.mono_left (cl i hi))
  have ac := acyclic_subgraph hg (FD.underSub G P)
  intro tu
  by_contra nf
  have d : DSep G {t} B A := (show DSep G {y} {t} S ∨ DSep G {t} B A by
    simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome,A,B,S]
      using w).resolve_left nf
  obtain ⟨x,hx,nx,c,l,e⟩ := (covered (insert_subset tu su) cl ys (mem_insert_self t S)
    (by rwa [erase_insert ts])).resolve_left nt
  have xs := (not_or.mp (mt mem_insert.mpr nx)).2
  have xu : x ∈ U := (mem_inter.mp hx).1
  have xa : x ∉ A := fun h => xs (mem_union_left _ h)
  have xt := ne_of_mem_of_not_mem hx nt
  have lc : Block G S U x c := fun Q q f => l Q q
    (fun i hi j hj nj => f i hi j hj (fun h => nj (mem_insert_of_mem h)))
  have lt' : Block G S U x t := by
    rcases mem_insert.mp e with rfl|e
    · exact lc
    exact (block_edge (block_in xu cl lc) e ts).mpr lc
  have tt' : Touch G S U x t := ⟨_,lt',mem_insert_self _ _⟩
  have nb (b) (hb : b ∈ B) (l : Touch G S U x b) : False := by
    have ba := disjoint_right.mp ab hb
    refine block_color (S:=S) (U:=U) (G:=G) (x:=x) (J:=G) (v:=t) (j:=b) (Z:=B.erase b ∪ A)
      (union_subset ((erase_subset b B).trans subset_union_right) subset_union_left)
      (fun _ _ => rfl) ?_ tt' l (by simp [A,B,tb,ta]) (by simp [A,ba]) (sepMove d hb)
    intro i h
    rw [union_assoc,← union_assoc ({b} : Finset _) (B.erase b),singleton_union b,insert_erase hb,
      union_comm B A]
    exact anc_subset (fun _ h => paClosed _ _ h) (subset_union_right.trans (ancSelf _ _))
      (block_in xu cl h)
  have all (i) (li : Block G S U x i) : i ∈ ancestors K A :=
    toFirst (J:=A) rfl (U:=U) rfl xu eq nb li
  have mono (i) (hi : i ∈ Front G U y) (ni : i ∉ S) :=
    pureBlock hg ta tb Subset.rfl ab rfl rfl good eq hi (mem_inter.mp hi).1 ni
      (ne_of_mem_of_not_mem hi nt)
  obtain ⟨a,ha,la,_⟩ := Independent.ThreeBlock.block_exit (G:=G) (S:=S) (U:=U) rfl (block_self (x:=x)) xu
  have xx : x ∈ Side G S U (Front G U y) A :=
    side_mem.mpr ⟨hx,.inr ⟨xs,a,(mem_union.mp ha).resolve_right (fun h => nb a h la),la⟩⟩
  have sb := separates_full rfl su cl eq ab (show Front G U y ⊆ U from inter_subset_left)
    mono (empty_subset _)
  rw [union_empty] at sb
  have sep := smaller_sep sb (singleton_subset_iff.mpr xx) Subset.rfl
    (disjoint_singleton_left.mpr (fun h => xs (mem_union_right _ h)))
  have brief := first_test ac ta tb ab (.inl rfl) good hx xt xs sep
  have ds := (briefFacts ac ta xt xa brief (all _ block_self)).2.1 (all _ lt')
  apply block_color (x:=x) (show A ⊆ S from subset_union_left)
    (fun i li => eq i (block_in xu cl li)) _
    ⟨x,block_self,mem_insert_self _ _⟩ tt' xa ta ds
  exact fun i li => anc_subset (fun _ h => paClosed _ _ h)
    (subset_union_right.trans (ancSelf _ _)) (all i li)

end
end Boundary


namespace Boundary
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines ConditionalInner
noncomputable section
variable {n k : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {A B J X U S Z : Finset (Fin n)} {v t y : Fin n}
open SetProof

def Ready (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  (∀ v ∈ A, ¬ DSep G (insert t B) {v} (A \ {v})) ∧
  (∀ v ∈ B, ¬ DSep G (insert t A) {v} (B \ {v})) ∧
  (t ∉ ancestors G (A ∪ B) → ∀ v ∈ B, ¬ DSep G A {v} (B \ {v})) ∧
  (∀ v ∈ A ∪ B, ¬ DSep G {y} {v} ((A ∪ B).erase v))

theorem induction_step (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F_one.bindSets R) t y) (g : Guard G t y (R 2 ∪ R 3))
    (base : ∀ Q : Fin 4 → Finset (Fin n), Binding Q t y →
      SetFormula.ValidAll G (F_one.bindSets Q) t y → Guard G t y (Q 2 ∪ Q 3) →
      Ready G t y (Q 2) (Q 3) → H_1 n G Q) : H_1 n G R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    obtain ⟨ty,ta,tb,ya,yb,ab⟩ := SetProof.apart hr
    let S := R 2 ∪ R 3
    have recu (i : Fin 2) (v) (hin : v ∈ R i.succ.succ)
        (hd : (D_1 i).HoldsSets G (isolateRole R i v))
        (ge : Guard G t y (S.erase v))
        (se : remove R i v 2 ∪ remove R i v 3 = S.erase v)
        (he : ∀ (card : Fin n → ℕ) (M : Model G (fun j => Fin (card j))) (x : ∀ j, Fin (card j)),
          simple M.joint t y (R 2) (R 3) x =
          simple M.joint t y (remove R i v 2) (remove R i v 3) x) : H_1 n G R := by
      refine GraphCond.Pruned.step R i v hin hd
        (ih _ ((SetProof.size_remove i v hin).trans_eq hm) (SetProof.removed hr i v) ?_ (se.symm ▸ ge) rfl)
      intro card M x
      rw [eval_simple (SetProof.removed hr i v),← he card M x,← eval_simple hr]
      exact hv card M x
    have da (v) (va : v ∈ R 2)
        (d : DSep G {y} {v} (S.erase v) ∨ DSep G (insert t (R 3)) {v} (R 2 \ {v})) :
        H_1 n G R := by
      have vt := ne_of_mem_of_not_mem va ta
      have vy := ne_of_mem_of_not_mem va ya
      have vb := disjoint_left.mp ab va
      have vs : v ∈ S := mem_union_left _ va
      have es : (R 2 \ {v}) ∪ R 3 = S.erase v := by
        ext i
        by_cases h : i = v <;> simp [S,h,vb]
      have ge := guard_remove hg vt vy (notMem_erase v S) (by rw [insert_erase vs];exact g)
        (d.imp_right fun h _ => by rw [← es]; exact move_t h)
      have dd : DSep G {y} {v} ((R 2 \ {v}) ∪ R 3) ∨
          DSep G (R 3) {v} (R 2 \ {v}) ∧ DSep G {t} {v} (R 2 \ {v}) := by
        rw [es]
        exact d.imp_right fun h =>
          ⟨smaller_sep h (subset_insert _ _) Subset.rfl (by simp [vb]),
           smaller_sep h (singleton_subset_iff.mpr (mem_insert_self _ _)) Subset.rfl
             (by simp [vt.symm])⟩
      have h0 : isolateRole R 0 v 0 = {t} := (SetProof.removed hr 0 v).treatment
      have h1 : isolateRole R 0 v 1 = {y} := (SetProof.removed hr 0 v).outcome
      have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
        change Function.update R 2 (R 2 \ {v}) 2 = _
        rw [Function.update_self]
      have h3 : isolateRole R 0 v 3 = R 3 := by
        change Function.update R 2 (R 2 \ {v}) 3 = _
        rw [Function.update_of_ne (by decide)]
      have e2 : remove R 0 v 2 = R 2 \ {v} := h2
      have h4 : isolateRole R 0 v 4 = {v} := Fin.snoc_last _ _
      have e3 : remove R 0 v 3 = R 3 := h3
      refine recu 0 v va ?_ ge (by rw [e2,e3,es]) ?_
      · simpa [D_1,Crit.HoldsSets,Mut.graphSets,roleUnion,h0,h1,h2,h3,h4] using dd
      intro card M x
      have e := simpA hg M (by simp : v ∉ R 2 \ {v}) vb vt vy dd x
      rw [← erase_eq,insert_erase va] at e
      rw [e2,e3,← erase_eq]
      exact e
    have db (v) (vb : v ∈ R 3)
        (d : DSep G {y} {v} (S.erase v) ∨ DSep G (insert t (R 2)) {v} (R 3 \ {v}) ∨
          (t ∉ ancestors G S ∧ DSep G (R 2) {v} (R 3 \ {v}))) :
        H_1 n G R := by
      have vt := ne_of_mem_of_not_mem vb tb
      have vy := ne_of_mem_of_not_mem vb yb
      have va := disjoint_right.mp ab vb
      have vs : v ∈ S := mem_union_right _ vb
      have es : R 2 ∪ (R 3 \ {v}) = S.erase v := by
        ext i
        by_cases h : i = v <;> simp [S,h,va]
      have ge := guard_remove hg vt vy (notMem_erase v S) (by rw [insert_erase vs];exact g)
        (d.imp_right fun h a => by
          rcases h with h|h
          · rw [← es,union_comm]; exact move_t h
          exact (h.1 (anc_subset (fun _ hi => paClosed _ _ hi)
            ((erase_subset v S).trans (ancSelf G S)) a)).elim)
      have dd : DSep G (R 2) {v} (R 3 \ {v}) ∨
          DSep G {y} {v} (R 2 ∪ (R 3 \ {v})) := by
        rw [es]
        exact d.symm.imp_left fun h => h.elim (fun e =>
          smaller_sep e (subset_insert _ _) Subset.rfl (by simp [va])) And.right
      have h0 : isolateRole R 1 v 0 = {t} := (SetProof.removed hr 1 v).treatment
      have h1 : isolateRole R 1 v 1 = {y} := (SetProof.removed hr 1 v).outcome
      have h2 : isolateRole R 1 v 2 = R 2 := by
        change Function.update R 3 (R 3 \ {v}) 2 = _
        rw [Function.update_of_ne (by decide)]
      have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
        change Function.update R 3 (R 3 \ {v}) 3 = _
        rw [Function.update_self]
      have h4 : isolateRole R 1 v 4 = {v} := Fin.snoc_last _ _
      have e2 : remove R 1 v 2 = R 2 := h2
      have e3 : remove R 1 v 3 = R 3 \ {v} := h3
      refine recu 1 v vb ?_ ge (by rw [e2,e3,es]) ?_
      · simpa [D_1,Crit.HoldsSets,Mut.graphSets,roleUnion,h0,h1,h2,h3,h4] using dd
      intro card M x
      have e := simpB hg M va (by simp : v ∉ R 3 \ {v}) vt vy dd x
      rw [← erase_eq,insert_erase vb] at e
      rw [e2,e3,← erase_eq]
      exact e
    by_contra no
    apply no
    refine base R hr hv g ⟨fun v va h => no (da v va (.inr h)),
      fun v vb h => no (db v vb (.inr (.inl h))),
      fun nt v vb h => no (db v vb (.inr (.inr ⟨nt,h⟩))),?_⟩
    intro v vs h
    rcases mem_union.mp vs with va|vb
    · exact no (da v va (.inl h))
    exact no (db v vb (.inl h))

end
end Boundary


namespace Boundary
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines ConditionalInner
noncomputable section
variable {n k : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {A B J X U S Z : Finset (Fin n)} {v t y : Fin n}
variable {x b : Fin n}

theorem upZ (hg : Acyclic G) (ok : Good G t A A B U)
    (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (bu : b ∈ U) (bt : b ≠ t)
    (ba : b ∉ A) (ds : DSep G {b} A B) : t ∉ ancestors G {b} := by
  by_cases hb : b ∈ B
  · exact secondDirect hg ok ta tb ab bu hb
  apply Independent.ThreeBlock.no_directed_marginal hg bt.symm
  intro M x
  have h := ok 2 (.inl rfl) M x {b} (singleton_subset_iff.mpr bu)
  have p := sumProd M.joint (ConditionalInner.event {b} x M.joint) ta ab x
  rw [ConditionalInner.ev_marg _ _ _ _ _ (fun _ _ => rfl),union_empty] at p
  apply mul_left_cancel₀ (massPos M {t} x)
  rw [Model.effect,← h,← p]
  apply sum_congr rfl
  intro z _
  have ee (D : Finset (Fin n)) (bd : b ∉ D) :
      marg (ConditionalInner.event {b} x M.joint) D z / marg M.joint D z =
        cond M.joint {b} D (Function.update z b (x b)) := by
    have eq (i) (hi : i ∈ D) : z i = Function.update z b (x b) i :=
      (Function.update_of_ne (ne_of_mem_of_not_mem hi bd) _ _).symm
    rw [marg_congr _ _ eq,marg_congr M.joint _ eq,ConditionalInner.ev_marg _ _ _ _ _
      (by intro i hi; rw [mem_singleton.mp hi,Function.update_self])]
    rfl
  change _ = _ * (marg (ConditionalInner.event {b} x M.joint) (A ∪ B) z / _)
  rw [ee _ (by simp [ba,hb]),markov hg M ds,← ee B hb,wt,weightJ,
    div_mul_cancel₀ _ (massPos M _ _),mul_assoc,mul_div_cancel₀ _ (massPos M _ _)]

theorem noActive (gu : Guard G t y S) (ts : t ∉ S) (ys : y ∉ S)
    (hu : U = ancestors G S) (hx : x ∈ Front G U y) (nx : x ∉ S)
    (ht : Block G S U x t) : False := by
  subst U
  let U := ancestors G S
  have cl : ∀ i ∈ U, G i ⊆ U := fun _ h => paClosed _ _ h
  have xu : x ∈ U := (mem_inter.mp hx).1
  obtain ⟨P,py,pt,h⟩ := moral_region G (gu (block_in xu cl ht))
  have px : P x := by
    have path (i) (p : Reaches (under G S) i y) : P i := by
      induction p using Relation.ReflTransGen.head_induction_on with
      | refl => exact py y (mem_singleton_self _) ys
      | @head i j e q ih =>
        have jn : j ∉ S := by
          rcases q.cases_head with rfl|⟨k,he,_⟩
          · exact ys
          exact (mem_sdiff.mp he).2
        exact h j (anc_iff_reaches.mpr ⟨y,by simp,reaches_sub (FD.underSub _ _) q⟩)
          j (mem_insert_self _ _) jn i (mem_insert_of_mem (mem_sdiff.mp e).1) (mem_sdiff.mp e).2 ih
    exact path x ((front_path cl hx).2.2 S (ancSelf _ _) nx)
  apply pt t (mem_singleton_self _) ts
  refine convey nx px ?_ (fun _ _ n => n) ⟨t,ht,mem_insert_self _ _⟩ ts
  intro c l i hi ni j hj nj
  have ca : c ∈ ancestors G ({y} ∪ {t} ∪ S) :=
    anc_subset (fun _ h => paClosed _ _ h) (subset_union_right.trans (ancSelf _ _)) (block_in xu cl l)
  exact ⟨h c ca i hi ni j hj nj,h c ca j hj nj i hi ni⟩

theorem blockAn (hs : S = A ∪ B) (hu : U = ancestors G S) (xu : x ∈ U)
    (pureB : ∀ b ∈ B, ¬ Touch G S U x b)
    (h : Block G S U x v) : v ∈ ancestors (under G B) A := by
  have f := toFirst hs hu xu (K:=G) (fun _ _ => rfl) pureB h
  obtain ⟨k,hk,q⟩ := anc_iff_reaches.mp f
  clear f
  revert h
  induction q using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ => ancSelf _ _ hk
  | @head i j e p ih =>
    intro l
    by_cases is : i ∈ A
    · exact ancSelf _ _ is
    have ib : i ∉ B := fun ib => pureB i ib ⟨_,l,mem_insert_self _ _⟩
    have ju : j ∈ U := by rw [hu]; exact anc_iff_reaches.mpr ⟨k,by simp [hs,hk],p⟩
    exact paClosed _ _ (ih ((block_edge ju e (by simp [hs,is,ib])).mp l)) (mem_sdiff.mpr ⟨e,ib⟩)

theorem noBridge (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (SetProof.F_one.bindSets R) t y)
    (hs : S = R 2 ∪ R 3) (hu : U = ancestors G S)
    (hx : x ∈ Front G U y) (nx : x ∉ S)
    (pureB : ∀ b ∈ R 3, ¬ Touch G S U x b)
    (l : Block G S U x v) (ns : v ∉ S)
    (p : Reaches (under G S) v t) : False := by
  have cl : ∀ i ∈ U, G i ⊆ U := by rw [hu]; exact fun _ hi => paClosed _ _ hi
  have xu : x ∈ U := (mem_inter.mp hx).1
  have sa : R 2 ⊆ S := by rw [hs]; exact subset_union_left
  have eq : under (under G (R 3)) (R 2) = under G S := by
    funext i
    simp [under,sdiff_sdiff_left,hs,union_comm]
  have path := (front_path cl hx).2.2 S (by rw [hu];exact ancSelf _ _) nx
  rw [← eq] at p path
  have all := fun i (li : Block G S U x i) => blockAn hs hu xu pureB li
  apply Short.no_color_bridge (SetProof.binding_three hr) (shortCut hg hr hv)
    (anc_iff_reaches.mpr ⟨t,mem_singleton_self t,p⟩) (all _ l) path
  intro P pv step
  by_contra px
  apply convey (P:=fun i => ¬ P i) (Z:=R 2) (fun h => nx (sa h)) px
    (G:=G) (U:=U) (S:=S) _ (fun _ _ ni h => ni (sa h))
    ⟨v,l,mem_insert_self _ _⟩ (fun h => ns (sa h)) pv
  intro c lc i hi ni j hj nj
  have e : under G (R 3) c = G c := sdiff_eq_self_of_disjoint
    (disjoint_left.mpr fun i e ib => pureB i ib ⟨_,lc,mem_insert_of_mem e⟩)
  rw [← e] at hi hj
  exact not_congr (step c (all _ lc) i hi ni j hj nj)

end
end Boundary


namespace Boundary
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines ConditionalInner
noncomputable section
variable {n k : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {A B J X U S Z : Finset (Fin n)} {v t y : Fin n}
variable {a x d : Fin n}

theorem sinkWithT (hs : S = A ∪ B) (hu : U = ancestors G S) (ts : t ∉ S)
    (ab : Disjoint A B)
    (cov : Covers G S U X A) (xu : X ⊆ U)
    (mono : ∀ x ∈ X, x ∉ S → ∀ b ∈ B, ¬ Touch G S U x b)
    (nt : ∀ x ∈ X, x ∉ S → ¬ Block G S U x t)
    (out : t ∉ U → ∀ i, Active G S U X i → i ∉ S → ¬ Reaches (under G S) i t)
    (ha : a ∈ A) (sink : ∀ c ∈ U, a ∉ G c) (at' : ¬ Reaches G a t)
    (link : ¬ DSep G (insert t B) {a} (A \ {a})) : a ∈ X := by
  have su : S ⊆ U := by rw [hu]; exact ancSelf _ _
  have cl : ∀ i ∈ U, G i ⊆ U := by rw [hu]; exact fun _ hi => paClosed _ _ hi
  have as : a ∈ S := by simp [hs,ha]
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
  · intro i hi h
    rcases mem_insert.mp hi with rfl|b
    · obtain ⟨j,hj,nj,lj⟩ := h.2
      exact nt _ hj nj lj
    exact h.1 b
  have eq : {a} ∪ insert t B ∪ (A \ {a}) = insert t S := by
    rw [hs]
    ext i
    by_cases h : i = a <;> simp [h,ha]
    tauto
  rw [eq]
  intro d hd
  have outside (i) (ni : i ∉ (A \ {a})) (nb : i ∉ B) (is : i ∈ S) : i = a :=
    by_contra fun ne => ni (mem_sdiff.mpr
      ⟨(mem_union.mp (hs ▸ is : i ∈ A ∪ B)).resolve_right nb,by simpa⟩)
  by_cases du : d ∈ U
  · have one (i) (e : i ∈ insert d (G d)) (ni : i ∉ (A \ {a})) :
        P i ↔ Active G S U X d := by
      have aux (nb : i ∉ B) : Active G S U X i ↔ Active G S U X d := by
        by_cases ns : i ∈ S
        · have ia := outside i ni nb ns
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
  obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hd
  have jt := (mem_insert.mp hj).resolve_right fun js =>
    du (by rw [hu];exact anc_iff_reaches.mpr ⟨j,js,p⟩)
  subst j
  have ntu : t ∉ U := fun h => du (anc_subset cl (singleton_subset_iff.mpr h)
    (anc_iff_reaches.mpr ⟨t,by simp,p⟩))
  have q := (Short.reach_cut_last (Z:=S) p).resolve_right (by rwa [← hu])
  have none (i) (e : i ∈ insert d (G d)) (ni : i ∉ (A \ {a})) (pi : P i) : False := by
    have u : i ∈ U := by
      obtain ⟨j,hj,_,lj⟩ := pi.2
      exact block_in (xu hj) cl lj
    have ed := (mem_insert.mp e).resolve_left (ne_of_mem_of_not_mem u du)
    have ns : i ∉ S := fun h => at' (outside i ni pi.1 h ▸ p.head ed)
    exact out ntu i pi.2 ns (q.head (mem_sdiff.mpr ⟨ed,ns⟩))
  exact fun i hi ni j hj nj => iff_of_false (none i hi ni) (none j hj nj)

theorem sepMarg (none : ∀ i ∈ X, ∀ j ∈ Z, ∀ p, Reaches G p i → Reaches G p j → False) :
    DSep G X Z ∅ := by
  have dis (i) (h : i ∈ ancestors G X) (e : i ∈ ancestors G Z) : False := by
    obtain ⟨a,ha,q⟩ := anc_iff_reaches.mp h
    obtain ⟨b,hb,p⟩ := anc_iff_reaches.mp e
    exact none _ ha _ hb i q p
  apply sep_coloring (· ∈ ancestors G X) (fun _ h => ancSelf _ _ h)
    (fun i h k => dis i k (ancSelf _ _ h))
  rw [union_empty]
  intro c hc i hi _ j hj _
  obtain ⟨a,ha,p⟩ := anc_iff_reaches.mp hc
  rcases mem_union.mp ha with hx|hz
  · have cx : c ∈ ancestors G X := anc_iff_reaches.mpr ⟨a,hx,p⟩
    have sub := insert_subset cx (paClosed G _ cx)
    exact iff_of_true (sub hi) (sub hj)
  have cz : c ∈ ancestors G Z := anc_iff_reaches.mpr ⟨a,hz,p⟩
  have sub := insert_subset cz (paClosed G _ cz)
  exact iff_of_false (fun h => dis i h (sub hi)) (fun h => dis j h (sub hj))

theorem common (s : DSep G X Z ∅) (hx : x ∈ X) (hd : d ∈ Z) {i : Fin n}
    (p : Reaches G i x) (q : Reaches G i d) : False := by
  obtain ⟨P,px,pz,step⟩ := moral_region G s
  have same (a b) (r : Reaches G a b) (bh : b ∈ ancestors G (X ∪ Z ∪ ∅)) : P a ↔ P b := by
    induction r with
    | refl => rfl
    | @tail u v r e ih =>
      rw [ih (paClosed G _ bh e)]
      exact ⟨step _ bh _ (mem_insert_of_mem e) (notMem_empty _) _ (mem_insert_self _ _) (notMem_empty _),
        step _ bh _ (mem_insert_self _ _) (notMem_empty _) _ (mem_insert_of_mem e) (notMem_empty _)⟩
  exact pz d hd (notMem_empty _) ((same _ _ q (ancSelf _ _ (by simp [hd]))).mp
    ((same _ _ p (ancSelf _ _ (by simp [hx]))).mpr (px x hx (notMem_empty _))))

theorem boundaryExit (cl : ∀ i ∈ U, G i ⊆ U) (xu : x ∈ U) (nd : d ∉ U)
    (p : Reaches (under G {t}) x d) (dy : Reaches G d y) (dt : Reaches G d t) :
    ∃ f ∈ Front G U y, Reaches (under G {t}) x f ∧
      ∀ B ⊆ U, f ∉ B → Reaches (under G B) f t := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact (nd xu).elim
  | @head i j e p ih =>
    by_cases ju : j ∈ U
    · obtain ⟨f,hf,q,h⟩ := ih ju
      exact ⟨_,hf,q.head e,h⟩
    have q := reaches_sub (FD.underSub _ _) p
    have ja : j ∈ ancestors G (insert y U) := anc_iff_reaches.mpr ⟨y,by simp,q.trans dy⟩
    refine ⟨i,mem_inter.mpr ⟨xu,mem_insert_of_mem (mem_biUnion.mpr
      ⟨j,mem_sdiff.mpr ⟨ja,ju⟩,(mem_sdiff.mp e).1⟩)⟩,.refl,?_⟩
    intro B bu ib
    exact ((Short.reach_cut_last (Z:=B) (q.trans dt)).resolve_right
      (fun h => ju (anc_subset cl bu h))).head (mem_sdiff.mpr ⟨(mem_sdiff.mp e).1,ib⟩)

end
end Boundary


namespace Boundary
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines ConditionalInner
noncomputable section
variable {n k : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {A B J X U S Z : Finset (Fin n)} {v t y : Fin n}
variable {P : Finset (Fin n)}

theorem full_sep (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (SetProof.F_one.bindSets R) t y)
    (hs : S = R 2 ∪ R 3) (hu : U = ancestors G S)
    (pu : Disjoint P U) (py : ∀ i ∈ P, Reaches G i y)
    (xu : X ⊆ U) (zu : Z ⊆ U)
    (xz : DSep (under (under G P) {t}) X Z ∅)
    (tx : ∀ x ∈ X, DSep (under (under G P) {t}) {t} {x} ∅)
    (each : ∀ f ∈ Front G U y, f ∈ R 2 ∨ f ∈ Z ∨ (f ∉ S ∧ ∀ b ∈ R 3, ¬ Touch G S U f b)) :
    DSep (under G {t}) X (insert t Z) ∅ := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := SetProof.apart hr
  let K := under (under G P) {t}
  let L := under G {t}
  have su : S ⊆ U := by rw [hu]; exact ancSelf _ _
  have cl : ∀ i ∈ U, G i ⊆ U := by rw [hu]; exact fun _ hi => paClosed _ _ hi
  have cl' : ∀ i ∈ U, L i ⊆ U := fun i h => (FD.underSub _ _ i).trans (cl _ h)
  have eq : ∀ i ∈ U, K i = L i := by
    intro i hi
    have e : under G P i = G i := sdiff_eq_self_of_disjoint (pu.symm.mono_left (cl i hi))
    change under G P i \ {t} = G i \ {t}
    rw [e]
  apply sepMarg
  intro x hx j hj i p q
  have pi := Independent.reaches_kept cl' eq p (xu hx)
  rcases mem_insert.mp hj with jt|jz
  case inr => exact common xz hx jz pi (Independent.reaches_kept cl' eq q (zu jz))
  subst j
  rcases Short.reach_under_or_through P q with keep|⟨d,dp,r,m⟩
  · have e : under L P = K := by
      funext i
      simp [L,K,under,sdiff_sdiff_left,union_comm]
    rw [show under (under G {t}) P = K from e] at keep
    exact common (tx x hx) (mem_singleton_self _) (mem_singleton_self _) keep pi
  have du := disjoint_left.mp pu dp
  have dt := reaches_sub (FD.underSub _ _) m
  have ntu : t ∉ U := fun h => du (anc_subset cl (singleton_subset_iff.mpr h)
    (anc_iff_reaches.mpr ⟨t,by simp,dt⟩))
  have iu : i ∈ U := anc_subset cl (singleton_subset_iff.mpr (xu hx))
    (anc_iff_reaches.mpr ⟨x,by simp,reaches_sub (FD.underSub _ _) p⟩)
  obtain ⟨f,hf,if',ft⟩ := boundaryExit cl iu du r (py d dp) dt
  rcases each f hf with fa|fz|⟨fs,mono⟩
  · let J := under G (R 3)
    have bu : R 3 ⊆ U := (show R 3 ⊆ S by rw [hs];exact subset_union_right).trans su
    have fb := disjoint_left.mp ab fa
    have fy := (front_path cl hf).2.2 _ bu fb
    have ny : ¬ Reaches G t y := by
      intro path
      apply no_path hg hr hv
      exact anc_iff_reaches.mpr ⟨y,by simp,(Short.reach_cut_last path).resolve_right
        (fun h => ntu (anc_subset cl ((show R 2 ⊆ S by rw [hs];exact subset_union_left).trans su) h))⟩
    apply Short.no_common_source (acyclic_subgraph hg (FD.underSub G (R 3)))
      (SetProof.binding_three hr) (shortCut hg hr hv) f
    refine ⟨ancCut (.inl (mem_singleton_self _)) (anc_iff_reaches.mpr ⟨t,by simp,ft _ bu fb⟩),
      ancSelf _ _ fa,ancCut (.inr ?_) (anc_iff_reaches.mpr ⟨y,by simp,fy⟩)⟩
    intro h
    obtain ⟨k,hk,u⟩ := anc_iff_reaches.mp h
    rw [mem_singleton.mp hk] at u
    exact ny (reaches_sub (FD.underSub _ _) u)
  · exact common xz hx fz pi (Independent.reaches_kept cl' eq if' (zu fz))
  exact noBridge hg hr hv hs hu hf fs mono block_self fs (ft _ su fs)

theorem carry {D : Fin n → Prop} (pt : t ∉ A) (cov : Covers G S U X A)
    (nt : ∀ x ∈ X, x ∉ S → ¬ Block G S U x t) (xu : X ⊆ U) (cl : ∀ i ∈ U, G i ⊆ U)
    (step : ∀ c ∈ U, ∀ i ∈ insert c (under G {t} c), ∀ j ∈ insert c (under G {t} c),
      D i ↔ D j)
    (onX : ∀ i ∈ X, D i) : ∀ i ∈ A, D i := by
  intro i hi
  rcases cov i hi with h|⟨x,hx,nx,e⟩
  · exact onX _ h
  have ns (j) (l : Block G S U x j) (_ : j ∉ S) : j ∉ ({t} : Finset _) :=
    fun h => nt x hx nx (mem_singleton.mp h ▸ l)
  refine convey (ns x block_self nx) (onX x hx) ?_ ns e
    (fun h => pt (mem_singleton.mp h ▸ hi))
  intro c l j ej nj k ek nk
  exact step _ (block_in (xu hx) cl l) j (by simpa [under,show j ≠ t by simpa using nj] using ej)
    k (by simpa [under,show k ≠ t by simpa using nk] using ek)

end
end Boundary


namespace Boundary
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines ConditionalInner
noncomputable section
variable {n k : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {A B J X U S Z : Finset (Fin n)} {v t y : Fin n}

theorem propagate (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (SetProof.F_one.bindSets R) t y)
    (hs : S = R 2 ∪ R 3) (hu : U = ancestors G S)
    (g : Guard G t y S) (red : Ready G t y (R 2) (R 3))
    (xt : X ⊆ Front G U y) (zt : Z ⊆ Front G U y)
    (mx : ∀ x ∈ X, x ∉ S → ∀ b ∈ R 3, ¬ Touch G S U x b)
    (mz : ∀ x ∈ Z, x ∉ S → ∀ a ∈ R 2, ¬ Touch G S U x a)
    (ca : Covers G S U X (R 2)) (cb : Covers G S U Z (R 3))
    (indep : DSep (under G {t}) X (insert t Z) ∅)
    (up : ∀ z ∈ Z, t ∉ ancestors G {z}) :
    DSep (under G {t}) (R 2) (insert t (R 3)) ∅ ∧ t ∉ ancestors G (R 3) := by
  classical
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := SetProof.apart hr
  let A := R 2
  let B := R 3
  have ts : t ∉ S := by simp [hs,ta,tb]
  have ys : y ∉ S := by simp [hs,ya,yb]
  have su : S ⊆ U := by rw [hu]; exact ancSelf _ _
  have cl : ∀ i ∈ U, G i ⊆ U := by rw [hu]; exact fun _ hi => paClosed _ _ hi
  have xu : X ⊆ U := xt.trans inter_subset_left
  have zu : Z ⊆ U := zt.trans inter_subset_left
  have nx (x) (hx : x ∈ X) (ns : x ∉ S) := noActive g ts ys hu (xt hx) ns
  have nz (x) (hx : x ∈ Z) (ns : x ∉ S) := noActive g ts ys hu (zt hx) ns
  let K := under G {t}
  let V := ancestors K (X ∪ insert t Z ∪ ∅)
  have tv : t ∈ V := ancSelf _ _ (by simp)
  obtain ⟨r,le⟩ := id hg
  have uv : U ⊆ V := by
    by_contra no
    obtain ⟨i,hi,ni⟩ := not_subset.mp no
    obtain ⟨a,ha,m⟩ := (U \ V).exists_max_image r ⟨i,mem_sdiff.mpr ⟨hi,ni⟩⟩
    obtain ⟨au,na⟩ := mem_sdiff.mp ha
    have at' : a ≠ t := (ne_of_mem_of_not_mem tv na).symm
    have noat (p : Reaches G a t) : False := na (anc_subset (fun _ h => paClosed K _ h)
      (singleton_subset_iff.mpr tv) (ancCut (.inl (mem_singleton_self _))
        (anc_iff_reaches.mpr ⟨_,mem_singleton_self _,p⟩)))
    have sink (c) (cu : c ∈ U) (e : a ∈ G c) : False := by
      have nv : c ∉ V := fun h => na (paClosed K _ h (mem_sdiff.mpr ⟨e,by simp [at']⟩))
      exact (not_lt_of_ge (m c (mem_sdiff.mpr ⟨cu,nv⟩))) (le _ _ e)
    have as : a ∈ S := by
      rw [hu] at au
      obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp au
      rcases p.cases_head with rfl | ⟨k,e,q⟩
      · exact hj
      exact (sink k (by rw [hu]; exact anc_iff_reaches.mpr ⟨j,hj,q⟩) e).elim
    apply na
    apply ancSelf
    rw [union_empty]
    rw [hs] at as
    rcases mem_union.mp as with h|h
    · apply mem_union_left
      refine sinkWithT hs hu ts ab ca xu mx nx ?_ h sink noat (red.1 a h)
      intro _ i act ns path
      obtain ⟨x,hx,xx,l⟩ := act
      exact noBridge hg hr hv hs hu (xt hx) xx (mx _ hx xx) l ns path
    apply mem_union_right
    apply mem_insert_of_mem
    have hs' : S = R 3 ∪ R 2 := hs.trans (union_comm _ _)
    by_cases tu : t ∈ U
    · exact sinkWithT hs' hu ts ab.symm cb zu mz nz (fun h => (h tu).elim)
        h sink noat (red.2.1 a h)
    exact sink_side hs' su cl ab.symm cb zu mz h sink
      (red.2.2.1 (by rw [← hs,← hu];exact tu) a h)
  obtain ⟨P,px,pz,step⟩ := moral_region K indep
  have color (c) (hc : c ∈ U) (i) (hi : i ∈ insert c (K c))
      (j) (hj : j ∈ insert c (K c)) : P i ↔ P j :=
    ⟨step _ (uv hc) _ hi (notMem_empty _) _ hj (notMem_empty _),
      step _ (uv hc) _ hj (notMem_empty _) _ hi (notMem_empty _)⟩
  have onA : ∀ i ∈ A, P i :=
    carry ta ca nx xu cl color (fun i h => px i h (notMem_empty _))
  have onB : ∀ i ∈ B, ¬ P i :=
    carry tb cb nz zu cl (fun c h i hi j hj => not_congr (color c h i hi j hj))
      (fun i h => pz i (mem_insert_of_mem h) (notMem_empty _))
  constructor
  · apply sep_coloring P
    · exact onA
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact pz _ (mem_insert_self _ _) (notMem_empty _)
      exact onB i hi
    have sub : ancestors K (R 2 ∪ insert t (R 3) ∪ ∅) ⊆ V := by
      rw [union_empty,union_insert,← hs]
      exact anc_subset (fun _ h => paClosed _ _ h) (insert_subset tv (su.trans uv))
    exact fun c hc i hi ni j hj nj =>
      ⟨step _ (sub hc) _ hi ni _ hj nj,step _ (sub hc) _ hj nj _ hi ni⟩
  · intro h
    obtain ⟨b,hb,p⟩ := anc_iff_reaches.mp h
    have bv := uv (su (by simp [hs,hb] : b ∈ S))
    obtain ⟨j,hj,q⟩ := anc_iff_reaches.mp bv
    rw [union_empty] at hj
    rcases mem_union.mp hj with hj|hj
    · have all : ∀ i ∈ ancestors K X, P i ∧ i ∈ V := by
        apply back_prop K X (fun i => P i ∧ i ∈ V)
        · exact fun i hi => ⟨px i hi (notMem_empty _),ancSelf _ _ (by simp [hi])⟩
        · intro i hi k hk
          exact ⟨step i hi.2 i (mem_insert_self _ _) (notMem_empty _) k
            (mem_insert_of_mem hk) (notMem_empty _) hi.1,paClosed K _ hi.2 hk⟩
      exact onB b hb (all b (anc_iff_reaches.mpr ⟨j,hj,q⟩)).1
    rcases mem_insert.mp hj with jt|hj
    · subst j
      exact reaches_asymm_of_ne hg p (ne_of_mem_of_not_mem hb tb) (reaches_sub (FD.underSub _ _) q)
    exact up j hj (anc_iff_reaches.mpr ⟨j,mem_singleton_self _,
      p.trans (reaches_sub (FD.underSub _ _) q)⟩)

end
end Boundary


namespace Boundary
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines ConditionalInner
noncomputable section
variable {n k : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {A B J X U S Z : Finset (Fin n)} {v t y : Fin n}

theorem classify (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (SetProof.F_one.bindSets R) t y)
    (g : Guard G t y (R 2 ∪ R 3)) (red : Ready G t y (R 2) (R 3)) :
    DSep (under G {t}) (R 2) (insert t (R 3)) ∅ ∧ t ∉ ancestors G (R 3) := by
  classical
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := SetProof.apart hr
  let A := R 2
  let B := R 3
  let S := A ∪ B
  let U := ancestors G S
  let T := Front G U y
  let X := Side G S U T A
  let Z := Side G S U T B
  have ys : y ∉ S := by simp [S,A,B,ya,yb]
  have su : S ⊆ U := ancSelf _ _
  have cl : ∀ i ∈ U, G i ⊆ U := fun _ h _ e => paClosed _ _ h e
  have tu : T ⊆ U := inter_subset_left
  have xt : X ⊆ T := fun _ h => (side_mem.mp h).1
  have zt : Z ⊆ T := fun _ h => (side_mem.mp h).1
  obtain ⟨nt,P,pu,py,good⟩ := prepare hg hr hv (S:=S) (U:=U) rfl rfl
  let K := under G P
  have eq : ∀ i ∈ U, K i = G i := fun i hi =>
    sdiff_eq_self_of_disjoint (pu.symm.mono_left (cl i hi))
  have ac := acyclic_subgraph hg (FD.underSub G P)
  have mono (i) (hi : i ∈ T) (ni : i ∉ S) :=
    pureBlock hg ta tb Subset.rfl ab rfl rfl good eq hi (tu hi) ni (ne_of_mem_of_not_mem hi nt)
  have mx (x) (hx : x ∈ X) (nx : x ∉ S) (b) (hb : b ∈ B) (l : Touch G S U x b) : False :=
    mono x (xt hx) nx ((side_mem.mp hx).2.resolve_left
      (fun h => nx (mem_union_left _ h))).2 ⟨b,hb,l⟩
  have mz (x) (hx : x ∈ Z) (nx : x ∉ S) (a) (ha : a ∈ A) (l : Touch G S U x a) : False :=
    mono x (zt hx) nx ⟨a,ha,l⟩ ((side_mem.mp hx).2.resolve_left
      (fun h => nx (mem_union_right _ h))).2
  have xb : Disjoint X B := by
    refine disjoint_left.mpr fun i hi hb => ?_
    rcases (side_mem.mp hi).2 with ha|h
    · exact disjoint_left.mp ab ha hb
    exact h.1 (mem_union_right _ hb)
  have za : Disjoint Z A := by
    refine disjoint_left.mpr fun i hi ha => ?_
    rcases (side_mem.mp hi).2 with hb|h
    · exact disjoint_left.mp ab ha hb
    exact h.1 (mem_union_left _ ha)
  have xz : Disjoint X Z := by
    refine disjoint_left.mpr fun i hi hz => ?_
    rcases (side_mem.mp hz).2 with h|⟨ns,b,hb,e⟩
    · exact disjoint_left.mp xb hi h
    exact mx i hi ns b hb e
  have sx : DSep K X (B ∪ Z) A := separates_full rfl su cl eq ab tu mono Subset.rfl
  have sz : DSep K Z A B := by
    have e := separates_full (show S = B ∪ A from union_comm _ _) su cl eq ab.symm tu
      (fun x h n b a => mono x h n a b) (empty_subset _)
    rw [union_empty] at e
    exact e
  have ca : Covers G S U X A :=
    cover_side su cl ys subset_union_left (fun a ha => red.2.2.2 a (mem_union_left _ ha))
  have cb : Covers G S U Z B :=
    cover_side su cl ys subset_union_right (fun b hb => red.2.2.2 b (mem_union_right _ hb))
  refine propagate hg hr hv rfl rfl g red xt zt mx mz ca cb ?_ ?_
  · refine full_sep hg hr hv rfl rfl pu py (xt.trans tu) (zt.trans tu)
      (sepXZ ac good ta tb ab xt zt nt xb za xz sx sz) ?_ ?_
    · intro x hx
      rcases (side_mem.mp hx).2 with ha|⟨nx,_⟩
      · exact firstDirect ac good ta tb ab (xt hx) ha
      have xa : x ∉ A := fun h => nx (mem_union_left _ h)
      have ne := ne_of_mem_of_not_mem (xt hx) nt
      have h := first_test ac ta tb ab (.inl rfl) good (xt hx) ne nx
        (smaller_sep sx (singleton_subset_iff.mpr hx) subset_union_left
          (xb.mono_left (singleton_subset_iff.mpr hx)))
      exact (briefFacts ac ta ne xa h
        (toFirst (J:=A) rfl (U:=U) rfl (tu (xt hx)) eq (mx x hx nx) block_self)).1
    intro f hf
    by_cases fs : f ∈ S
    · exact (mem_union.mp fs).imp_right (fun hb => Or.inl (side_mem.mpr ⟨hf,.inl hb⟩))
    right
    by_cases z : f ∈ Z
    · exact .inl z
    exact .inr ⟨fs,fun b hb l => z (side_mem.mpr ⟨hf,.inr ⟨fs,b,hb,l⟩⟩)⟩
  intro z hz h
  have sub := singleton_subset_iff.mpr hz
  have u := upZ ac good ta tb ab (zt hz) (ne_of_mem_of_not_mem (zt hz) nt)
    (disjoint_left.mp za hz) (smaller_sep sz sub Subset.rfl (za.mono_left sub))
  obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp h
  apply u
  exact anc_iff_reaches.mpr ⟨j,hj,Independent.reaches_kept cl eq p (tu (zt (sub hj)))⟩

end
end Boundary


namespace Boundary
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines ConditionalInner
noncomputable section
variable {n k : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {A B J X U S Z : Finset (Fin n)} {v t y : Fin n}

theorem simple_necessary (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (SetProof.F_one.bindSets R) t y)
    (w : W_1.HoldsSets G R) : H_1 n G R := by
  refine induction_step hg hr hv (guard_start hg hr hv w) ?_
  intro Q hq valid g ready
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := SetProof.apart hq
  obtain ⟨sep,nb⟩ := classify hg hq valid g ready
  apply GraphCond.Pruned.base
  left
  change C_1.HoldsSets G Q
  simp only [C_1,Crit.HoldsSets]
  by_cases tu : t ∈ ancestors G (Q 2 ∪ Q 3)
  · have ds := g tu
    have back := (Independent.ThreeBlock.backdoor_B ty tb yb ds.symm ta ya sep).symm
    have cond : DSep G (Q 2) (Q 3) {t} := by
      apply uncutCond (mem_singleton_self t)
      refine ⟨sepMoveDir sep.1 ?_ Subset.rfl (subset_insert _ _) (empty_subset _),
        sepMoveDir sep.2 ?_ (subset_insert _ _) Subset.rfl (empty_subset _)⟩ <;>
      · ext i
        simp only [mem_union,mem_insert,mem_singleton,notMem_empty]
        tauto
    right; right; right; right; left
    simpa [Mut.graphSets,roleUnion,hq.treatment,hq.outcome] using
      And.intro nb (And.intro back (And.intro ds cond))
  let U := ancestors G (Q 2 ∪ Q 3)
  have su : Q 2 ∪ Q 3 ⊆ U := ancSelf _ _
  have cl : ∀ i ∈ U, G i ⊆ U := fun _ hi => paClosed _ _ hi
  have na : t ∉ ancestors G (Q 2) := fun h => tu (anc_subset cl (subset_union_left.trans su) h)
  have ny : t ∉ ancestors G {y} := by
    intro h
    obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp h
    exact no_path hg hq valid (anc_iff_reaches.mpr ⟨j,hj,(Short.reach_cut_last p).resolve_right na⟩)
  have st : DSep G (Q 2) {t} ∅ := by
    apply DSep.symm
    exact uncutTreatment hg (by rwa [union_empty]) (smaller_sep sep.symm
      (singleton_subset_iff.mpr (mem_insert_self _ _)) Subset.rfl (disjoint_singleton_left.mpr ta))
  have sb : DSep G (Q 2) (Q 3) ∅ := by
    refine Independent.separation_kept cl (J:=under G {t}) ?_ (by rwa [union_empty])
      (disjoint_empty_right _) (disjoint_empty_right _)
      (smaller_sep sep Subset.rfl (subset_insert _ _) ab)
    intro i hi
    exact sdiff_eq_self_of_disjoint (disjoint_singleton_right.mpr (fun h => tu (cl i hi h)))
  right; right; left
  simpa [Mut.graphSets,roleUnion,hq.treatment,hq.outcome] using
    And.intro ny (And.intro st sb)

end
end Boundary

theorem necessary : Formula.SetNecessary F H := by
  apply SetProof.necessary_of_reduced
  intro n G hg R t y hr hv red _ _
  have hw := Boundary.must_step hg hr hv red
  have h1 := (SetProof.step_one_valid_iff hg hr hw).mp hv
  apply GraphCond.Pruned.base
  right; left
  refine ⟨hw,?_⟩
  rw [SetProof.regroup_id]
  exact Boundary.simple_necessary hg hr h1 hw

end IdTheory.Discovered.Shape50

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape50.F IdTheory.Discovered.Shape50.H :=
  IdTheory.Discovered.Shape50.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape50.F IdTheory.Discovered.Shape50.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape50.necessary

#print axioms IdTheory.Discovered.Shape50.necessary
