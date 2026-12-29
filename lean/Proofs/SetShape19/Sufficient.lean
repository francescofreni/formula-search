import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetJoint
import IdTheory.SetMove

namespace IdTheory.Discovered.Shape19

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (sum_{t} P(t | b) P(y | a, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {3}) (.prob 1 {0, 2}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({A} ⊥ {Y} | {T} in G))) ∨ ((({B} ⊥ {T} | {} in G) ∨ ({A} ⊥ {B} | {T} in G)) ∧ ({T} ⊥ {Y} | {} in G[bar A,T]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({Y} ⊥ {T} | {A} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T])) ∨ ((({B} ⊥ {T} | {} in G) ∨ ({A} ⊥ {B} | {T} in G)) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [2] [1] [0]))) (.or (.and (.or (.dsep ⟨[], []⟩ [3] [0] []) (.dsep ⟨[], []⟩ [2] [3] [0])) (.and (.dsep ⟨[2, 0], []⟩ [0] [1] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [2] [3]))) (.and (.or (.dsep ⟨[], []⟩ [3] [0] []) (.dsep ⟨[], []⟩ [2] [3] [0])) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))

/-- When a variable `C` may be removed, from A: (({Y} ⊥ {C} | {T, A} in G) ∨ ({T, B} ⊥ {C} | {A} in G)); from B: (({A} ⊥ {C} | {T, B} in G) ∨ ({T} ⊥ {C} | {B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [0, 2]) (.dsep ⟨[], []⟩ [0, 3] [4] [2])), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [0] [4] [3]))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a): ({Y} ⊥ {T} | {A} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[under T])) ∨ ((T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ (T ∈ An(B) in G) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]))). -/
def C_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [0] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [2] [0] [3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], [0]⟩ [2] [0] []))))))))

/-- Its removals: (({Y} ⊥ {C} | {A} in G) ∨ ({C} ⊥ {T, B} | {A} in G)); (({T} ⊥ {C} | {B} in G) ∨ ({A} ⊥ {C} | {B, T} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2]) (.dsep ⟨[], []⟩ [4] [0, 3] [2])), (.or (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [3, 0]))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t' | b) P(y | a, b, t')]: true. -/
def W_2 : Crit 4 := .tt

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {T} | {B} in G) ∨ ({A} ⊥ {Y} | {B, T} in G))) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ¬(T ∈ An(B) in G) ∧ ¬(A ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({A} ⊥ {Y} | {T, B} in G[under A])) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A} in G[bar T])) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_2 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.dsep ⟨[], []⟩ [2] [1] [3, 0]))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], [2]⟩ [2] [1] [0, 3]))))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[0], []⟩ [0] [1] [2]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({A} ⊥ {C} | {T, B} in G) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_2_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ ((T ∈ An(Y) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G) ∧ ({B} ⊥ {A, Y} | {T} in G))). -/
def C_2_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], []⟩ [3] [2, 1] [0]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G))). -/
def D_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t' | b) P(y | a, b, t')]: ({T} ⊥ {C} | {B} in G). -/
def W_2_2 : Crit 5 := (.dsep ⟨[], []⟩ [0] [4] [3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {T} | {B} in G) ∨ ({A} ⊥ {Y} | {B, T} in G))) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ¬(T ∈ An(B) in G) ∧ ¬(A ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({A} ⊥ {Y} | {T, B} in G[under A])) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A} in G[bar T])) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_2_2 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.dsep ⟨[], []⟩ [2] [1] [3, 0]))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], [2]⟩ [2] [1] [0, 3]))))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[0], []⟩ [0] [1] [2]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({A} ⊥ {C} | {T, B} in G) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_2_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_2_2_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ ((T ∈ An(Y) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G) ∧ ({B} ⊥ {A, Y} | {T} in G))). -/
def C_2_2_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], []⟩ [3] [2, 1] [0]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G))). -/
def D_2_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_2_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2_2.sets
    (GraphCond.viaWhole W_2_2_1 ![[0], [1], [2], [3]] (C_2_2_1.pruned D_2_2_1))) D_2_2

/-- After removals, the criterion or one of the steps holds. -/
def H_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2.sets
    (GraphCond.or (GraphCond.viaWhole W_2_1 ![[0], [1], [2], [3]] (C_2_1.pruned D_2_1))
    (GraphCond.via 0 W_2_2 ![[0], [1], [2], [3, 4]] H_2_2))) D_2

/-- When a variable may leave the role A: (({C} ⊥ {T} | {A, B} in G) ∨ ({C} ⊥ {B} | {A, T} in G)). -/
def O_2 : Crit 5 := (.or (.dsep ⟨[], []⟩ [4] [0] [2, 3]) (.dsep ⟨[], []⟩ [4] [3] [2, 0]))

/-- A step to Σ_{a, b, c, d} P(a | b, c, t) P(b, c) [Σ_{t'} P(t' | b, c) P(d | a, b, c, t') P(y | a, c, d, t')]: true. -/
def W_3 : Crit 4 := .tt

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {B, C} in G)) ∨ (({Y} ⊥ {T} | {A, C, D} in G) ∧ ({D} ⊥ {T} | {A, B, C} in G) ∧ (¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(C) in G)) ∧ ({T} ⊥ {A, D} | {B, C} in G[under T]))). -/
def C_3 : Crit 6 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2] [3, 4])) (.and (.dsep ⟨[], []⟩ [1] [0] [2, 4, 5]) (.and (.dsep ⟨[], []⟩ [5] [0] [2, 3, 4]) (.and (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 4))) (.dsep ⟨[], [0]⟩ [0] [2, 5] [3, 4])))))

/-- Its removals: (({D} ⊥ {E} | {A, B, C, T} in G) ∧ (({Y} ⊥ {E} | {A, C, D, T} in G) ∨ ({E} ⊥ {T, B, D} | {A, C} in G))); (({A} ⊥ {E} | {B, C, T} in G) ∨ (({T} ⊥ {E} | {B, C} in G) ∧ (({T} ⊥ {E} | {A, B, C} in G) ∨ ({D} ⊥ {E} | {A, B, C, T} in G)))); ((({Y} ⊥ {E} | {A, C, D, T} in G) ∧ (({A} ⊥ {E} | {B, C, T} in G) ∨ (({T} ⊥ {E} | {B, C} in G) ∧ (({T} ⊥ {E} | {A, B, C} in G) ∨ ({D} ⊥ {E} | {A, B, C, T} in G))))) ∨ (({E} ⊥ {A} | {B, C, T} in G) ∧ ({E} ⊥ {B} | {A, C, D, T} in G))); (({Y} ⊥ {E} | {A, C, D, T} in G) ∨ ({E} ⊥ {B} | {A, C, D, T} in G)). -/
def D_3 : Fin 4 → Crit 7 := ![(.and (.dsep ⟨[], []⟩ [5] [6] [2, 3, 4, 0]) (.or (.dsep ⟨[], []⟩ [1] [6] [2, 4, 5, 0]) (.dsep ⟨[], []⟩ [6] [0, 3, 5] [2, 4]))), (.or (.dsep ⟨[], []⟩ [2] [6] [3, 4, 0]) (.and (.dsep ⟨[], []⟩ [0] [6] [3, 4]) (.or (.dsep ⟨[], []⟩ [0] [6] [2, 3, 4]) (.dsep ⟨[], []⟩ [5] [6] [2, 3, 4, 0])))), (.or (.and (.dsep ⟨[], []⟩ [1] [6] [2, 4, 5, 0]) (.or (.dsep ⟨[], []⟩ [2] [6] [3, 4, 0]) (.and (.dsep ⟨[], []⟩ [0] [6] [3, 4]) (.or (.dsep ⟨[], []⟩ [0] [6] [2, 3, 4]) (.dsep ⟨[], []⟩ [5] [6] [2, 3, 4, 0]))))) (.and (.dsep ⟨[], []⟩ [6] [2] [3, 4, 0]) (.dsep ⟨[], []⟩ [6] [3] [2, 4, 5, 0]))), (.or (.dsep ⟨[], []⟩ [1] [6] [2, 4, 5, 0]) (.dsep ⟨[], []⟩ [6] [3] [2, 4, 5, 0]))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t' | b) P(y | a, b, t')]: ({Y} ⊥ {B} | {A, C, D, T} in G). -/
def W_3_1 : Crit 6 := (.dsep ⟨[], []⟩ [1] [3] [2, 4, 5, 0])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {T} | {B} in G) ∨ ({A} ⊥ {Y} | {B, T} in G))) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ¬(T ∈ An(B) in G) ∧ ¬(A ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({A} ⊥ {Y} | {T, B} in G[under A])) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A} in G[bar T])) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_3_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.dsep ⟨[], []⟩ [2] [1] [3, 0]))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], [2]⟩ [2] [1] [0, 3]))))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[0], []⟩ [0] [1] [2]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({A} ⊥ {C} | {T, B} in G) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_3_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_3_1_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ ((T ∈ An(Y) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G) ∧ ({B} ⊥ {A, Y} | {T} in G))). -/
def C_3_1_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], []⟩ [3] [2, 1] [0]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G))). -/
def D_3_1_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t' | b) P(y | a, b, t')]: ({T} ⊥ {C} | {B} in G). -/
def W_3_1_2 : Crit 5 := (.dsep ⟨[], []⟩ [0] [4] [3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {T} | {B} in G) ∨ ({A} ⊥ {Y} | {B, T} in G))) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ¬(T ∈ An(B) in G) ∧ ¬(A ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({A} ⊥ {Y} | {T, B} in G[under A])) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A} in G[bar T])) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_3_1_2 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.dsep ⟨[], []⟩ [2] [1] [3, 0]))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], [2]⟩ [2] [1] [0, 3]))))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[0], []⟩ [0] [1] [2]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({A} ⊥ {C} | {T, B} in G) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_3_1_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_3_1_2_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ ((T ∈ An(Y) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G) ∧ ({B} ⊥ {A, Y} | {T} in G))). -/
def C_3_1_2_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], []⟩ [3] [2, 1] [0]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G))). -/
def D_3_1_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_3_1_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_3_1_2.sets
    (GraphCond.viaWhole W_3_1_2_1 ![[0], [1], [2], [3]] (C_3_1_2_1.pruned D_3_1_2_1))) D_3_1_2

/-- After removals, the criterion or one of the steps holds. -/
def H_3_1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_3_1.sets
    (GraphCond.or (GraphCond.viaWhole W_3_1_1 ![[0], [1], [2], [3]] (C_3_1_1.pruned D_3_1_1))
    (GraphCond.via 0 W_3_1_2 ![[0], [1], [2], [3, 4]] H_3_1_2))) D_3_1

/-- When a variable of A may change its role: ({T} ⊥ {E} | {B, C} in G). -/
def WM_3_1 : Crit 7 := (.dsep ⟨[], []⟩ [0] [6] [3, 4])

/-- When a variable of A may change its role: ({T} ⊥ {E} | {A, B, C} in G). -/
def WM_3_2 : Crit 7 := (.dsep ⟨[], []⟩ [0] [6] [2, 3, 4])

/-- When a part of B may change its role: ({E} ⊥ {B} | {C, T} in G). -/
def WM_3_3 : Crit 7 := (.dsep ⟨[], []⟩ [6] [3] [4, 0])

/-- When a variable may leave the role A: (({F} ⊥ {E} | {A, B, C, T} in G) ∨ ({F} ⊥ {B, T} | {A, C, E} in G)). -/
def OM_3_3_1 : Crit 8 := (.or (.dsep ⟨[], []⟩ [7] [6] [2, 3, 4, 0]) (.dsep ⟨[], []⟩ [7] [3, 0] [2, 4, 6]))

/-- When a variable may leave the role D: (({F} ⊥ {E} | {A, B, C, D, T} in G) ∨ ({F} ⊥ {B} | {A, C, D, E, T} in G)). -/
def OM_3_3_2 : Crit 8 := (.or (.dsep ⟨[], []⟩ [7] [6] [2, 3, 4, 5, 0]) (.dsep ⟨[], []⟩ [7] [3] [2, 4, 5, 6, 0]))

/-- After removals, the criterion or one of the steps holds. -/
def H_3 : GraphCond 6 := GraphCond.PrunedMoves
  (GraphCond.or C_3.sets
    (GraphCond.viaWhole W_3_1 ![[0], [1], [2], [3, 4]] H_3_1)) D_3
  [GraphMove.one 0 WM_3_1 ![[0], [1], [2], [3], [4, 6], [5]],
   GraphMove.one 0 WM_3_2 ![[0], [1], [2], [3], [4], [5, 6]],
   GraphMove.part 1 WM_3_3 [(0, OM_3_3_1), (3, OM_3_3_2)] ![[0], [1], [2], [3], [4, 6], [5]]]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.or (GraphCond.viaEmptied 0 O_2 W_2 ![[0], [1], [2], [3]] H_2)
    (GraphCond.viaWhole W_3 ![[0], [1], [2], [3], [], []] H_3)))) D
/- The auxiliary proofs for the two reductions are adapted from the
set proofs of Shapes 18 and 06. They use the criteria in the statement
directly. The lemmas on graphs and marginalization are shared. -/

namespace Control

private def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {3}) (.prob 1 {0, 2, 3}))))))
section GraphLemmas
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G H : Graph ι} {t y : ι} {X D : Finset ι}

-- Iteration of an expanding operation reaches a fixed point in at most
-- as many steps as there are vertices.
private theorem iter_closed (f : Finset ι → Finset ι) (hf : ∀ S, S ⊆ f S)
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
private theorem iter_start (f : Finset ι → Finset ι) (hf : ∀ S, S ⊆ f S)
    (S : Finset ι) (n : ℕ) : S ⊆ f^[n] S := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Subset.trans ih (hf _)

private theorem anc_start (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S :=
  iter_start (addParents G) (fun _ => subset_union_left) S _

private theorem anc_par {i j : ι} (hi : i ∈ ancestors G X) (hj : j ∈ G i) :
    j ∈ ancestors G X :=
  iter_closed (addParents G) (fun _ => subset_union_left) X
    (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩))

private theorem anc_ind {P : ι → Prop} (start : ∀ i ∈ X, P i)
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

private theorem anc_sub (h : H.Sub G) (S : Finset ι) :
    ancestors H S ⊆ ancestors G S := by
  intro i hi
  exact anc_ind (P := fun j => j ∈ ancestors G S) (fun _ hj => anc_start G _ hj)
    (fun j _ hj hp => anc_par hj (h j hp)) hi

omit [Fintype ι] in
private theorem bar_sub (G : Graph ι) (S : Finset ι) : (bar G S).Sub G := by
  intro i
  unfold bar
  split <;> simp

private def reached (G : Graph ι) (A D S : Finset ι) :=
  (addNeighbours G A D)^[Fintype.card ι] (S \ D)

private theorem reach_start {A S : Finset ι} {i : ι} (h : i ∈ S) (hd : i ∉ D) :
    i ∈ reached G A D S :=
  iter_start (addNeighbours G A D) (fun _ => subset_union_left) (S \ D)
    (Fintype.card ι) (mem_sdiff.mpr ⟨h, hd⟩)

private theorem reach_step {A S : Finset ι} {i j : ι} (h : i ∈ reached G A D S)
    (hd : j ∉ D) (he : moralAdj G A i j) : j ∈ reached G A D S := by
  apply iter_closed (addNeighbours G A D) (fun _ => subset_union_left) (S \ D)
  unfold addNeighbours
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ j, hd, i, h, he⟩)

private theorem reach_ind {A S : Finset ι} {P : ι → Prop}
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
private theorem iterate_subset {f g : Finset ι → Finset ι}
    (h : ∀ U V, U ⊆ V → f U ⊆ g V) {U V : Finset ι} (hUV : U ⊆ V) (k : ℕ) :
    (f^[k]) U ⊆ (g^[k]) V := by
  induction k with
  | zero => exact hUV
  | succ k ih =>
    simpa only [Function.iterate_succ_apply'] using h _ _ ih

private theorem addParents_subset {G H : Graph ι} (hGH : G.Sub H)
    {U V : Finset ι} (hUV : U ⊆ V) : addParents G U ⊆ addParents H V := by
  intro i hi
  simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hi ⊢
  rcases hi with hi | ⟨j, hj, hij⟩
  · exact Or.inl (hUV hi)
  · exact Or.inr ⟨j, hUV hj, hGH j hij⟩

private theorem dsepDir_restrict {G H : Graph ι} (hGH : G.Sub H)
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

private theorem dsep_restrict {G H : Graph ι} (hGH : G.Sub H)
    {X Y Z X' Y' Z' : Finset ι} (hx : X' ⊆ X) (hy : Y' ⊆ Y) (hz : Z ⊆ Z')
    (ha : X' ∪ Y' ∪ Z' ⊆ X ∪ Y ∪ Z) (h : DSep H X Y Z) :
    DSep G X' Y' Z' :=
  ⟨dsepDir_restrict hGH hx hy hz ha h.1,
    dsepDir_restrict hGH hy hx hz (by simpa only [union_comm Y' X', union_comm Y X] using ha) h.2⟩

private theorem dsep_bar_of_dsep {G : Graph ι} {X Y Z : Finset ι}
    (h : DSep G X Y Z) (S : Finset ι) : DSep (bar G S) X Y Z :=
  dsep_restrict (bar_sub G S) Subset.rfl Subset.rfl Subset.rfl Subset.rfl h


-- In the ancestral moral graph, cutting the incoming edges of Z
-- isolates each of its members if none is ancestral to U or K.
private theorem isolated {Z U K : Finset ι}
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

private theorem dsep_bar_of_not_ancestor {U : Finset ι}
    (h : t ∉ ancestors G U) : DSep (bar G {t}) U {t} ∅ :=
  isolated (disjoint_singleton_left.mpr h) (by simp)

private theorem through {A : Finset ι} (hta : t ∉ A)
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

private theorem bar_aux (hx : t ∉ X) (hd : t ∉ ancestors G D) :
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

private theorem drop_sep (hx : t ∉ X) (hy : t ∉ ancestors (bar G X) {y})
    (hd : t ∉ ancestors G D) :
    DSep (bar (bar G X) ({t} \ ancestors (bar G X) D)) {y} {t} (X ∪ D) := by
  have noD : t ∉ ancestors (bar G X) D := fun e => hd (anc_sub (bar_sub G X) D e)
  rw [sdiff_eq_self_of_disjoint (disjoint_singleton_left.mpr noD)]
  exact isolated (disjoint_singleton_left.mpr hy)
    (disjoint_singleton_left.mpr (bar_aux hx hd))

-- Follow parents of T. Each ancestor is either ancestral to the controls,
-- or reachable from T without crossing a control in the moral graph.
private theorem no_reverse {S : Finset ι} (ht : t ∉ D) (hS : Disjoint S (ancestors G D))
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
private theorem transfer_sep {X X' Y K K' : Finset ι}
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
private theorem extra_controls {B : Finset ι} (hG : Acyclic G)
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
private theorem back_controls {A B Z : Finset ι}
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
private theorem restore_incoming {A B Z Y : Finset ι}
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
private theorem split_sum {S U : Finset ι} (h : Disjoint S U)
    (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off (S ∪ U) x, f z =
      ∑ w ∈ off U x, ∑ z ∈ off S w, f z := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    rw [disjoint_insert_left] at h
    rw [insert_union, sum_off_insert (by simp [hi, h.1] : i ∉ S ∪ U), ih h.2]
    exact sum_congr rfl fun w _ => (sum_off_insert hi w f).symm

private theorem sum_margin (P : (∀ j, V j) → ℝ) {S U : Finset ι}
    (h : Disjoint S U) (x : ∀ j, V j) :
    ∑ z ∈ off S x, marg P (S ∪ U) z = marg P U x := by
  induction S using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    rw [disjoint_insert_left] at h
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert P (show i ∉ S ∪ U by simp [hi, h.1])]
    exact ih h.2

private theorem agree {S U : Finset ι} {x z : ∀ j, V j}
    (hz : z ∈ off S x) (h : Disjoint S U) : ∀ i ∈ U, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i fun hs => disjoint_left.mp h hs hi

private theorem normal (P : (∀ j, V j) → ℝ) {S U : Finset ι}
    (h : Disjoint S U) (x : ∀ j, V j) (hp : 0 < marg P U x) :
    ∑ z ∈ off S x, cond P S U z = 1 := by
  calc
    _ = ∑ z ∈ off S x, marg P (S ∪ U) z / marg P U x := by
      refine sum_congr rfl fun z hz => ?_
      rw [cond, marg_congr P U (agree hz h)]
    _ = 1 := by rw [← sum_div, sum_margin P h, div_self hp.ne']

private theorem chain (P : (∀ j, V j) → ℝ) (S U K : Finset ι)
    (z : ∀ j, V j) (hp : 0 < marg P (S ∪ K) z) :
    cond P S K z * cond P U (S ∪ K) z = cond P (U ∪ S) K z := by
  unfold cond
  rw [union_assoc, div_mul_div_comm, mul_comm (marg P K z), mul_div_mul_left _ _ hp.ne']

private theorem total (P : (∀ j, V j) → ℝ) {S U K : Finset ι}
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

private theorem positive (K : Finset ι) (z : ∀ j, V j) :
    0 < marg M.joint K z := by
  rw [← M.doJoint_empty z]
  exact M.marg_doJoint_pos ∅ K z

private theorem obsChain (S U K : Finset ι) (z : ∀ j, V j) :
    cond M.joint S K z * cond M.joint U (S ∪ K) z = cond M.joint (U ∪ S) K z :=
  chain _ _ _ _ _ (positive M _ _)

include dc hG

private theorem observe {U S K : Finset ι} (hus : Disjoint U S)
    (huk : Disjoint U K) (hsk : Disjoint S K) (h : DSep G U S K)
    (z : ∀ i, V i) :
    cond M.joint U (S ∪ K) z = cond M.joint U K z := by
  have e := dc.rule1 G hG M ∅ U S K z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hus huk hsk (by simpa using h)
  simpa only [M.doJoint_empty] using e

private theorem exchange {U T K : Finset ι} (hut : Disjoint U T)
    (huk : Disjoint U K) (htk : Disjoint T K) (h : DSep (under G T) U T K)
    (z : ∀ i, V i) :
    cond M.joint U (T ∪ K) z = cond (M.doJoint T z) U K z := by
  have e := dc.rule2 G hG M ∅ U T K z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hut huk htk (by simpa using h)
  simpa only [M.doJoint_empty, empty_union] using e

private theorem ignoreAction {U T K : Finset ι} (hut : Disjoint U T)
    (huk : Disjoint U K) (htk : Disjoint T K)
    (h : DSep (bar G (T \ ancestors G K)) U T K)
    (z : ∀ i, V i) :
    cond (M.doJoint T z) U K z = cond M.joint U K z := by
  have e := dc.rule3 G hG M ∅ U T K z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hut huk htk (by simpa only [bar_empty, empty_union] using h)
  simpa only [M.doJoint_empty, empty_union] using e

private theorem unaffected {U : Finset ι} {t : ι} (h : t ∉ ancestors G U)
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

private noncomputable def weight (T A B : Finset ι) (z : ∀ j, V j) : ℝ :=
  cond M.joint B ∅ z * cond M.joint A (T ∪ B) z

private noncomputable def value (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, weight M T A B z * cond M.joint Y (A ∪ B) z

private theorem weight_const {T A B Z : Finset ι} {x z : ∀ j, V j}
    (hz : z ∈ off Z x) (hzt : Disjoint Z T) (hza : Disjoint Z A)
    (hzb : Disjoint Z B) : weight M T A B z = weight M T A B x := by
  unfold weight
  rw [cond_congr M.joint B ∅ (agree hz (by simpa using hzb)),
      cond_congr M.joint A (T ∪ B) (agree hz
        (disjoint_union_right.mpr ⟨hza, disjoint_union_right.mpr ⟨hzt, hzb⟩⟩))]

/-- If the extra weight is the conditional of Z given A and B, use
total probability. If the outcome ignores Z, use normalization instead. -/
private theorem contract {T Y A B A' B' Z K : Finset ι}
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

private theorem expandA (T A B Z : Finset ι) (z : ∀ j, V j) :
    weight M T (Z ∪ A) B z =
      weight M T A B z * cond M.joint Z (T ∪ (A ∪ B)) z := by
  unfold weight
  rw [mul_assoc, union_left_comm T A B, obsChain]

private theorem expandB (T A B Z : Finset ι)
    (ha : ∀ z, cond M.joint A (Z ∪ (T ∪ B)) z = cond M.joint A (T ∪ B) z)
    (z : ∀ j, V j) :
    weight M T A (Z ∪ B) z = weight M T A B z * cond M.joint Z B z := by
  have e := obsChain M B Z ∅ z
  rw [union_empty] at e
  unfold weight
  rw [union_left_comm T Z B, ha, ← e, mul_right_comm]

private theorem moveB (T A B Z : Finset ι)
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

private theorem dropA {T Y A B Z : Finset ι}
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (ht : Disjoint T (A ∪ B)) (hy : Disjoint Y (A ∪ B))
    (hd : DSep G T Z (A ∪ B) ∨ DSep G Y Z (A ∪ B))
    (x : ∀ j, V j) : value M T Y (Z ∪ A) B x = value M T Y A B x := by
  have hz := disjoint_union_right.mpr ⟨hza,hzb⟩
  refine contract M hzt hzy hza hzb (disjoint_union_right.mpr ⟨hzt,hz⟩)
    (union_assoc Z A B) (expandA M T A B Z) ?_ x
  exact hd.imp (fun h => observe dc hG M hzt hz ht h.symm)
    (fun h => observe dc hG M hzy.symm hy hz h)

private theorem dropB {T Y A B Z : Finset ι}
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
private theorem combineSum {f : (∀ j, V j) → ℝ} {X T Y A B : Finset ι}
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

private theorem combine {X T Y A B : Finset ι}
    (hx : Disjoint (A ∪ B) X) (hy : Disjoint (A ∪ B) Y)
    (hb : ∀ z, cond M.joint B ∅ z = cond (M.doJoint X z) B ∅ z)
    (ha : ∀ z, cond M.joint A (T ∪ B) z = cond (M.doJoint X z) A B z)
    (ho : ∀ z, cond M.joint Y (A ∪ B) z = cond (M.doJoint X z) Y (A ∪ B) z)
    (x : ∀ j, V j) :
    value M T Y A B x = cond (M.doJoint X x) Y ∅ x := by
  exact combineSum M hx hy hb ha ho x

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem noEffect {t y : ι} {A B : Finset ι}
    (hy : Disjoint {y} (A ∪ B)) (hn : t ∉ ancestors G {y})
    (ha : ∀ z, cond M.joint A ({t} ∪ B) z = cond M.joint A B z)
    (x : ∀ j, V j) :
    value M {t} {y} A B x = M.effect t y x := by
  rw [M.effect_eq_cond hG, unaffected dc hG M hn, ← M.doJoint_empty x]
  apply combine M (disjoint_empty_right _) hy.symm
  · intro z; rw [M.doJoint_empty]
  · intro z; rw [M.doJoint_empty, ha]
  · intro z; rw [M.doJoint_empty]

private theorem adjust {t y : ι} {A B : Finset ι}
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
private theorem outcome_eq {T Y A B : Finset ι}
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

private theorem adjustWithoutB {t y : ι} {A B : Finset ι}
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
private def F7 : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.prob 1 {2, 3}))))

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {t y : Fin n} {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem evalValue (M : Model G V) (R : Fin 4 → Finset (Fin n)) (x : ∀ j, V j) :
    (F7.bindSets R).eval M.joint x = value M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F7, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, value, off, weight]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_assoc, mul_comm (cond _ (R 2) _ _)]

private theorem baseCase (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (hc : C_2_1.HoldsSets G R) (M : Model G V) (x : ∀ i, V i) :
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
  simp only [C_2_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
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

private theorem removeBinding (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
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
private theorem removeValue (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D_2_1 i).HoldsSets G (isolateRole R i v)) (M : Model G V) (x : ∀ j, V j) :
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
    · simp only [D_2_1, Matrix.cons_val_zero, Crit.HoldsSets,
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
    · simp only [D_2_1, Matrix.cons_val_zero, Matrix.cons_val_one, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] at hd
      exact hd

end Bindings

private theorem sufficient7 : Formula.SetSufficient F7 (C_2_1.pruned D_2_1) := by
  intro dc n G hG R t y hr hc card M x
  change Crit.Pruned C_2_1 D_2_1 G R at hc
  induction hc with
  | base R h => exact baseCase (dc n card) hG hr h M x
  | step R i v hv hd _ ih =>
    exact (removeValue (dc n card) hG hr i v hv hd M x).trans (ih (removeBinding hr i v))

section Nested

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

-- U is the full set of variables summed in the outer sum.
private noncomputable def meanY (T Y U B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off T x, cond M.joint T B z * cond M.joint Y (T ∪ U) z

private noncomputable def nested (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, weight M T A B z * meanY M T Y (A ∪ B) B z

-- A sum over T depends only on the remaining arguments of the summand.
private theorem sum_agree (T S : Finset ι) {x w : ∀ j, V j}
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
private theorem averageZ {T Y U B B' Z K : Finset ι}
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

private theorem reduceNested {T Y A B A' B' Z K : Finset ι}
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

private theorem pruneA {T Y A B Z : Finset ι}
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
private theorem shiftZ {T Y A B Z : Finset ι}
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

private theorem pruneB {T Y A B Z : Finset ι}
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
private theorem inner_identifies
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
private theorem mediated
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

private theorem front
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
private theorem nestedNoEffect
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
private theorem discardControls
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
private theorem collapseMean {T Y : Finset ι}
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
private theorem barredOutcome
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

private theorem evalNested (M : Model G V) (R : Fin 4 → Finset (Fin n)) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = nested M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, nested, meanY, off, weight]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_assoc, mul_comm (cond _ (R 2) _ _)]

private theorem directCase (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (hc : C_2.HoldsSets G R) (M : Model G V) (x : ∀ i, V i) :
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
  rw [evalNested, hr.treatment, hr.outcome]
  simp only [C_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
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

-- W_2_1 makes the outcome constant throughout the inner treatment sum.
private theorem viaValue (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (hw : W_2_1.HoldsSets G R) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F7.bindSets R).eval M.joint x := by
  have hty := hr.disjoint 0 1 (by decide)
  have htb := hr.disjoint 0 3 (by decide)
  have ht := disjoint_union_right.mpr ⟨hr.disjoint 0 2 (by decide),htb⟩
  have hy := disjoint_union_right.mpr
    ⟨hr.disjoint 1 2 (by decide),hr.disjoint 1 3 (by decide)⟩
  simp only [W_2_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  rw [evalNested, evalValue]
  exact collapseMean M dc hG hty ht hy hw x

private theorem sameRoles (R : Fin 4 → Finset (Fin n)) :
    regroup (k := 4) (l := 4) ![[0], [1], [2], [3]] R = R := by
  have e : ∀ i : Fin 4, (![[0], [1], [2], [3]] : Fin 4 → List (Fin 4)) i = [i] := by
    decide
  funext i
  rw [regroup, e i]
  simp [roleUnion]

set_option maxHeartbeats 1000000 in
private theorem removeNested (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D_2 i).HoldsSets G (isolateRole R i v)) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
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
    · simp only [D_2, Matrix.cons_val_zero, Crit.HoldsSets,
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
    · simp only [D_2, Matrix.cons_val_zero, Matrix.cons_val_one, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] at hd
      exact hd

end FinalBindings

private theorem sufficient2 : Formula.SetSufficient F H_2_2 := by
  intro dc n G hG R t y hr hc card M x
  unfold H_2_2 at hc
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
private def moved (R : Fin 4 → Finset (Fin n)) (S : Finset (Fin n)) :
    Fin 4 → Finset (Fin n) :=
  regroup (k := 5) (l := 4) ![[0], [1], [2], [3, 4]] (isolateSet R 0 S)

private theorem movedRoles (R : Fin 4 → Finset (Fin n)) (S : Finset (Fin n)) :
    moved R S 0 = R 0 ∧ moved R S 1 = R 1 ∧
    moved R S 2 = R 2 \ S ∧ moved R S 3 = R 3 ∪ S := by
  let Q := isolateSet R 0 S
  change roleUnion Q [0] = R 0 ∧ roleUnion Q [1] = R 1 ∧
    roleUnion Q [2] = R 2 \ S ∧ roleUnion Q [3, 4] = R 3 ∪ S
  simp only [roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
    biUnion_empty, union_empty]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem movedBinding (hr : Binding R t y) (hs : S ⊆ R 2) :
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

private theorem movedValue {G : Graph (Fin n)} {V : Fin n → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (dc : DoCalculus (Fin n) V) (hG : Acyclic G) (hr : Binding R t y)
    (hs : S ⊆ R 2) (hw : W_2_2.HoldsSets G (isolateSet R 0 S))
    (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (moved R S)).eval M.joint x := by
  simp only [W_2_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  change DSep G (R 0) S (R 3) at hw
  obtain ⟨e0, e1, e2, e3⟩ := movedRoles R S
  rw [evalNested, evalNested, e0, e1, e2, e3, union_comm (R 3) S,
    shiftZ M dc hG (disjoint_of_subset_left hs (hr.disjoint 2 0 (by decide)))
      (disjoint_of_subset_left hs (hr.disjoint 2 3 (by decide)))
      (hr.disjoint 0 3 (by decide)) hw, union_sdiff_of_subset hs]

end Regrouping

private theorem sufficient : Formula.SetSufficient F H_2 := by
  intro dc n G hG R t y hr hc card M x
  unfold H_2 at hc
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

end Control

namespace Simple

private def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.prob 1 {2}))))

private theorem dsep_of_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G H : Graph ι} (hGH : G.Sub H)
    {X Y Z : Finset ι} (hsep : DSep H X Y Z) : DSep G X Y Z :=
  Control.dsep_restrict hGH Subset.rfl Subset.rfl Subset.rfl Subset.rfl hsep

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

/- Splitting a sum and marginalizing a block of variables. -/
private theorem sum_blocks {S L : Finset ι} (hd : Disjoint S L)
    (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off (S ∪ L) x, f z = ∑ z ∈ off S x, ∑ w ∈ off L z, f w := by
  rw [union_comm, Control.split_sum hd.symm]

variable (M : Model G V)

/-- Conditional of a block under an intervention at the current assignment. -/
private def p (X U W : Finset ι) (z : ∀ j, V j) : ℝ :=
  cond (M.doJoint X z) U W z

private theorem p_off {X U W S : Finset ι} {x z : ∀ j, V j}
    (hz : z ∈ off S x) (hX : Disjoint S X) (hU : Disjoint S U) (hW : Disjoint S W) :
    p M X U W z = p M X U W x := by
  unfold p
  rw [M.doJoint_congr X (Control.agree hz hX)]
  exact cond_congr _ _ _ (Control.agree hz (disjoint_union_right.mpr ⟨hU, hW⟩))

private theorem p_chain (X U S W : Finset ι) (z : ∀ j, V j) :
    p M X (U ∪ S) W z = p M X S W z * p M X U (S ∪ W) z := by
  unfold p cond
  rw [union_assoc, div_mul_div_comm, mul_comm (marg _ W z),
    mul_div_mul_left _ _ (M.marg_doJoint_pos X (S ∪ W) z).ne']

private theorem p_sum {S X U W : Finset ι} (hX : Disjoint S X)
    (hU : Disjoint S U) (hW : Disjoint S W) (x : ∀ j, V j) :
    ∑ z ∈ off S x, p M X (S ∪ U) W z = p M X U W x := by
  unfold p cond
  rw [union_assoc, ← Control.sum_margin (M.doJoint X x)
    (disjoint_union_right.mpr ⟨hU, hW⟩) x, Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [M.doJoint_congr X (Control.agree hz hX), marg_congr _ W (Control.agree hz hW)]

private theorem p_total {S X U W : Finset ι} (hX : Disjoint S X)
    (hU : Disjoint S U) (hW : Disjoint S W) (x : ∀ j, V j) :
    ∑ z ∈ off S x, p M X S W z * p M X U (S ∪ W) z = p M X U W x := by
  simp only [← p_chain, union_comm U S]
  exact p_sum M hX hU hW x

private theorem p_one {S W : Finset ι} (hW : Disjoint S W) (x : ∀ j, V j) :
    ∑ z ∈ off S x, p M ∅ S W z = 1 := by
  have h := p_sum M (X := ∅) (U := ∅) (by simp) (by simp) hW x
  rw [union_empty] at h
  rw [h]
  unfold p cond
  rw [empty_union, div_self (M.marg_doJoint_pos ∅ W x).ne']

variable (dc : DoCalculus ι V) (hG : Acyclic G)

section Rules
include dc hG

private theorem obs {U Z W : Finset ι} (hu : Disjoint U Z) (hw : Disjoint U W)
    (hz : Disjoint Z W) (hs : DSep G U Z W) (x : ∀ j, V j) :
    p M ∅ U (Z ∪ W) x = p M ∅ U W x :=
  dc.rule1 G hG M ∅ U Z W x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hu hw hz (by simpa using hs)

private theorem exch {U T W : Finset ι} (hu : Disjoint U T) (hw : Disjoint U W)
    (ht : Disjoint T W) (hs : DSep (under G T) U T W) (x : ∀ j, V j) :
    p M ∅ U (T ∪ W) x = p M T U W x := by
  have h := dc.rule2 G hG M ∅ U T W x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hu hw ht (by simpa using hs)
  rw [empty_union] at h
  exact h

private theorem drop_do {U : Finset ι} {t : ι} (hu : Disjoint U {t})
    (ht : t ∉ ancestors G U) (x : ∀ j, V j) :
    p M {t} U ∅ x = p M ∅ U ∅ x := by
  have h := dc.rule3 G hG M ∅ U {t} ∅ x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hu (by simp) (by simp)
    (by simpa using Control.dsep_bar_of_not_ancestor ht)
  rw [empty_union] at h
  exact h

end Rules

private theorem p_average {S X U : Finset ι} (hX : Disjoint S X)
    (hU : Disjoint S U) (x : ∀ j, V j) :
    ∑ z ∈ off S x, p M X S ∅ z * p M X U S z = p M X U ∅ x := by
  simpa only [union_empty] using p_total M hX hU (W := ∅) (by simp) x

private def mix (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, p M ∅ A (T ∪ B) z * (p M ∅ B ∅ z * p M ∅ Y A z)

/-- If the outcome factor is constant in A, sum out A first, then B. -/
private theorem mix_constant {T Y A B : Finset ι}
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
private theorem mix_reduce {T Y A B X : Finset ι}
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

private theorem base_cases {t y : ι} {A B : Finset ι}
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
private theorem pruneA {T Y A B L : Finset ι}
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
private theorem pruneB {T Y A B L : Finset ι}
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

private theorem eval_mix (R : Fin 4 → Finset ι) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = mix M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, mix, p,
    M.doJoint_empty, off]

end

section Bindings
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem base_valid (dc : DoCalculusAll) (hG : Acyclic G)
    (hR : Binding R t y) (hc : C_1.HoldsSets G R) :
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
  simpa only [C_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty, ht, hy, mem_singleton, exists_eq_left] using hc

private theorem fixed_roles : ∀ i : Fin 2, 0 ≠ i.succ.succ ∧ 1 ≠ i.succ.succ := by
  decide

private theorem remove_valid (dc : DoCalculusAll) (hG : Acyclic G)
    (hR : Binding R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (hd : (D_1 i).HoldsSets G (isolateRole R i v))
    (hr : SetFormula.ValidAll G (F.bindSets (remove R i v)) t y) :
    SetFormula.ValidAll G (F.bindSets R) t y := by
  intro card M x
  rw [← hr card M x, eval_mix, eval_mix]
  have hS := Control.removeBinding hR i v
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
    simpa [D_1, Crit.HoldsSets, Mut.graphSets, roleUnion, h0, h1, h2, h3, h4] using hd
  · change R 3 = {v} ∪ remove R 1 v 3 at restore
    rw [same 2 (by decide), restore]
    apply pruneB M (dc n card) hG (hl 0) (hl 1) (hl 2) (hl 3)
      (hS.disjoint 2 0 (by decide)) (hS.disjoint 3 0 (by decide))
      (hS.disjoint 2 3 (by decide)) _ x
    simpa [D_1, Crit.HoldsSets, Mut.graphSets, roleUnion, h0, h1, h2, h3, h4] using hd

end Bindings

private theorem sufficient : Formula.SetSufficient F (C_1.pruned D_1) := by
  intro dc n G hG R t y hR hc
  change Crit.Pruned C_1 D_1 G R at hc
  induction hc with
  | base R h => exact base_valid dc hG hR h
  | step R i v hv hd _ ih =>
    exact remove_valid dc hG hR i v hv hd (ih (Control.removeBinding hR i v))

end Simple

/- Shape 19. Put the copied treatment in the same sum as A and B.
Only the mediator factor uses the original value of T. -/

open Control

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B L U K S : Finset ι}

-- Write the outer assignment back onto T, leaving the summed variables alone.
private def fixT (T : Finset ι) (x z : ∀ j, V j) : ∀ j, V j :=
  fun i => if i ∈ T then x i else z i

private theorem resetOff (T : Finset ι) (x : ∀ j, V j) {z w : ∀ j, V j}
    (h : z ∈ off S w) : fixT T x z ∈ off S (fixT T x w) := by
  refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
  simp only [fixT, (mem_filter.mp h).2 i hi]

private theorem resetEq (T : Finset ι) (x : ∀ j, V j) {z w : ∀ j, V j}
    (h : z ∈ off T w) : fixT T x z = fixT T x w := by
  funext i
  by_cases hi : i ∈ T
  · simp [fixT,hi]
  · simp [fixT,hi,(mem_filter.mp h).2 i hi]

private theorem resetSelf {x z : ∀ j, V j} (h : z ∈ off S x)
    (hs : Disjoint S T) : fixT T x z = z := by
  funext i
  unfold fixT
  split
  · exact (agree h hs i ‹_›).symm
  · rfl

private theorem co {z w : ∀ j, V j} (h : z ∈ off S w) (hu : Disjoint S U)
    (hk : Disjoint S K) : cond M.joint U K z = cond M.joint U K w :=
  cond_congr _ _ _ (agree h (disjoint_union_right.mpr ⟨hu,hk⟩))

private theorem cr (x z : ∀ j, V j) (hu : Disjoint T U) (hk : Disjoint T K) :
    cond M.joint U K (fixT T x z) = cond M.joint U K z :=
  co M (mem_filter.mpr ⟨mem_univ _, fun _ hi => ite_eq_right hi⟩) hu hk

private theorem normC (h : Disjoint S K) (x : ∀ j, V j) :
    ∑ z ∈ off S x, cond M.joint S K z = 1 :=
  normal _ h x (positive M _ _)

private theorem totalC (hu : Disjoint S U) (hk : Disjoint S K) (x : ∀ j, V j) :
    ∑ z ∈ off S x, cond M.joint S K z * cond M.joint U (S ∪ K) z = cond M.joint U K x :=
  total _ hu hk x fun _ _ => positive M _ _

private theorem swapC (S U K : Finset ι) (z : ∀ j, V j) :
    cond M.joint S K z * cond M.joint U (S ∪ K) z =
    cond M.joint U K z * cond M.joint S (U ∪ K) z := by
  rw [obsChain, obsChain, union_comm]

private theorem emptyC (K : Finset ι) (z : ∀ j, V j) :
    cond M.joint ∅ K z = 1 := by
  rw [cond, empty_union, div_self (positive M _ _).ne']

private theorem nzC (U K : Finset ι) (z : ∀ j, V j) :
    cond M.joint U K z ≠ 0 :=
  div_ne_zero (positive M _ _).ne' (positive M _ _).ne'

private theorem sumFixed {f : (∀ i, V i) → ℝ} {x : ∀ i, V i}
    (hs : Disjoint S K) (a : ℝ) (h : ∀ z ∈ off S x, f z = cond M.joint S K z * a) :
    ∑ z ∈ off S x, f z = a := by
  rw [sum_congr rfl h, ← sum_mul, normC M hs, one_mul]

-- Marginalize a conditional evaluated with the original treatment.
private theorem sumReset (hs : Disjoint S K) (ht : Disjoint S T) (x w : ∀ j, V j) :
    ∑ z ∈ off S w, cond M.joint S K (fixT T x z) = 1 := by
  have e : ∑ z ∈ off S w, cond M.joint S K (fixT T x z) =
      ∑ z ∈ off S (fixT T x w), cond M.joint S K (fixT T x z) := by
    refine sum_agree S (K \ T) (fun i hi => (ite_eq_right (mem_sdiff.mp hi).2).symm) _ ?_
    intro z u h
    apply cond_congr
    intro i hi
    by_cases hit : i ∈ T
    · simp [fixT,hit]
    · simp only [fixT, ite_eq_right hit]
      exact h i ((mem_union.mp hi).elim (mem_union_left _) fun hk =>
        mem_union_right _ (mem_sdiff.mpr ⟨hk,hit⟩))
  rw [e, ← normC M hs (fixT T x w)]
  refine sum_congr rfl fun z hz => ?_
  have he := resetSelf hz ht
  have id : fixT T (fixT T x w) z = fixT T x z := by
    funext i
    by_cases hi : i ∈ T <;> simp [fixT,hi]
  rw [← id, he]

private theorem totalReset (hu : Disjoint S U) (hk : Disjoint S K)
    (ht : Disjoint S T) (x w : ∀ j, V j) :
    ∑ z ∈ off S w, cond M.joint S K (fixT T x z) *
        cond M.joint U (S ∪ K) (fixT T x z) = cond M.joint U K (fixT T x w) := by
  simp only [swapC M S U K]
  have e := sumReset M (disjoint_union_right.mpr ⟨hu,hk⟩) ht x w
  conv_rhs => rw [← mul_one (cond _ _ _ _), ← e, mul_sum]
  exact sum_congr rfl fun z hz => by rw [co M (resetOff T x hz) hu hk]

-- The copied treatment is part of the summation domain. U gives the
-- additional conditioning variables for the outcome.
private def term19 (T Y A B U : Finset ι) (x z : ∀ j, V j) : ℝ :=
  cond M.joint T ∅ z * (cond M.joint B T z *
    (cond M.joint A (T ∪ B) (fixT T x z) * cond M.joint Y (T ∪ U) z))

private def flat (T Y A B U : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (T ∪ (A ∪ B)) x, term19 M T Y A B U x z

private def mainVal (T Y A B : Finset ι) : (∀ j, V j) → ℝ := flat M T Y A B A

private theorem flatten (ht : Disjoint T (A ∪ B)) (Y U : Finset ι) (x : ∀ j, V j) :
    (∑ z ∈ off (A ∪ B) x, weight M T A B z * meanY M T Y U B z) =
      flat M T Y A B U x := by
  rw [flat, split_sum ht]
  refine sum_congr rfl fun w hw => ?_
  rw [meanY, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have e := swapC M B T ∅ z
  rw [union_empty, union_empty, co M hz (disjoint_union_right.mp ht).2 (by simp)] at e
  rw [weight, term19, resetEq T x hz, resetSelf hw ht.symm, ← mul_assoc (cond M.joint T ∅ z), ← e]
  ring

private theorem evalMain (R : Fin 4 → Finset ι) (ht : Disjoint (R 0) (R 2 ∪ R 3))
    (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = mainVal M (R 0) (R 1) (R 2) (R 3) x := by
  rw [mainVal, ← flatten M ht]
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, weight, meanY, off]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_assoc, mul_comm (cond _ (R 2) _ _)]
end

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B L U K S : Finset ι}

private theorem reduceFlat {A' B' : Finset ι}
    (hL : Disjoint L (T ∪ (A ∪ B))) (hu : A' ∪ B' = L ∪ (A ∪ B))
    (x : ∀ j, V j)
    (h : ∀ w, ∑ z ∈ off L w, term19 M T Y A' B' A' x z = term19 M T Y A B A x w) :
    mainVal M T Y A' B' x = mainVal M T Y A B x := by
  unfold mainVal flat
  rw [hu, union_left_comm T L, split_sum hL]
  exact sum_congr rfl fun w _ => h w

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem removeB19
    (hlt : Disjoint L T) (hly : Disjoint L Y) (hla : Disjoint L A) (hlb : Disjoint L B)
    (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hd : DSep G A L (T ∪ B) ∨ DSep G T L B) (x : ∀ j, V j) :
    mainVal M T Y A (L ∪ B) x = mainVal M T Y A B x := by
  have hl := disjoint_union_right.mpr ⟨hlt,hlb⟩
  refine reduceFlat M (disjoint_union_right.mpr ⟨hlt,disjoint_union_right.mpr ⟨hla,hlb⟩⟩)
    (union_left_comm A L B) x ?_
  intro w
  have e : ∑ z ∈ off L w, cond M.joint L (T ∪ B) z *
      cond M.joint A (L ∪ (T ∪ B)) (fixT T x z) =
      cond M.joint A (T ∪ B) (fixT T x w) := by
    rcases hd with ha|ht
    · refine sumFixed M hl _ fun z hz => ?_
      rw [observe dc hG M hla.symm (disjoint_union_right.mpr ⟨hta.symm,hab⟩) hl ha,
        co M (resetOff T x hz) hla hl]
    · have ei := observe dc hG M hlt hlb htb ht.symm
      rw [← totalReset M hla hl hlt x w]
      refine sum_congr rfl fun z _ => ?_
      rw [ei, ei, cr M x z hlt.symm htb]
  unfold term19
  rw [← e, sum_mul, mul_sum, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [← obsChain M B L T, union_comm B T, union_left_comm T L B,
    co M hz hlt (by simp), co M hz hlb hlt, co M hz hly (disjoint_union_right.mpr ⟨hlt,hla⟩)]
  ring

private theorem removeA19
    (hlt : Disjoint L T) (hly : Disjoint L Y) (hla : Disjoint L A) (hlb : Disjoint L B)
    (hta : Disjoint T A) (hya : Disjoint Y A) (hab : Disjoint A B) (hyt : Disjoint Y T)
    (hd : DSep G Y L (T ∪ A) ∨ DSep G (T ∪ B) L A) (x : ∀ j, V j) :
    mainVal M T Y (L ∪ A) B x = mainVal M T Y A B x := by
  have hl := disjoint_union_right.mpr ⟨hlt,hla⟩
  have hl' := disjoint_union_right.mpr ⟨hlt,hlb⟩
  refine reduceFlat M (disjoint_union_right.mpr ⟨hlt,disjoint_union_right.mpr ⟨hla,hlb⟩⟩)
    (union_assoc L A B) x ?_
  intro w
  have e : ∑ z ∈ off L w, cond M.joint L (A ∪ (T ∪ B)) (fixT T x z) *
      cond M.joint Y (L ∪ (T ∪ A)) z = cond M.joint Y (T ∪ A) w := by
    rcases hd with hy|hi
    · have hn := sumReset M (disjoint_union_right.mpr ⟨hla,hl'⟩) hlt x w
      conv_rhs => rw [← one_mul (cond _ _ _ _), ← hn, sum_mul]
      refine sum_congr rfl fun z hz => ?_
      rw [observe dc hG M hly.symm (disjoint_union_right.mpr ⟨hyt,hya⟩) hl hy, co M hz hly hl]
    · have hi' : DSep G L T A := dsep_restrict (fun _ => Subset.rfl)
        Subset.rfl subset_union_left Subset.rfl
        (union_subset_union (union_subset_union Subset.rfl subset_union_left) Subset.rfl) hi.symm
      rw [← totalC M hly hl w]
      refine sum_congr rfl fun z _ => ?_
      rw [union_comm A (T ∪ B), observe dc hG M hl' hla
        (disjoint_union_left.mpr ⟨hta,hab.symm⟩) hi.symm,
        cr M x z hlt.symm hta, observe dc hG M hlt hla hta hi']
  unfold term19
  rw [← e, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [← obsChain M A L (T ∪ B), union_left_comm T L A,
    co M hz hlt (by simp), co M hz hlb hlt,
    co M (resetOff T x hz) hla hl', mul_assoc]
end

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B L U K S : Finset ι}

private def Proportional (T A B : Finset ι) : Prop :=
  ∀ x w : ∀ j, V j, ∃ r : ℝ, ∀ z ∈ off B w,
    cond M.joint A (T ∪ B) (fixT T x z) = r * cond M.joint A (T ∪ B) z

private theorem propEmpty (T B : Finset ι) : Proportional M T ∅ B := by
  intro x w
  exact ⟨1, fun z _ => by rw [emptyC,emptyC,one_mul]⟩

private theorem propStep (dc : DoCalculus ι V) (hG : Acyclic G)
    (hlt : Disjoint L T) (hla : Disjoint L A) (hlb : Disjoint L B)
    (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hd : DSep G L T (A ∪ B) ∨ DSep G L B (A ∪ T))
    (ih : Proportional M T A B) : Proportional M T (L ∪ A) B := by
  intro x w
  obtain ⟨r,hr⟩ := ih x w
  have e : ∃ s : ℝ, ∀ z ∈ off B w,
      cond M.joint L (A ∪ (T ∪ B)) (fixT T x z) =
        s * cond M.joint L (A ∪ (T ∪ B)) z := by
    rcases hd with hd|hd
    · refine ⟨1, fun z _ => ?_⟩
      have ht := disjoint_union_right.mpr ⟨hta,htb⟩
      have h := observe dc hG M hlt (disjoint_union_right.mpr ⟨hla,hlb⟩) ht hd
      rw [union_left_comm A T B,h,h,cr M x z hlt.symm ht,one_mul]
    · have hb := disjoint_union_right.mpr ⟨hab.symm,htb.symm⟩
      have h := observe dc hG M hlb (disjoint_union_right.mpr ⟨hla,hlt⟩) hb hd
      refine ⟨cond M.joint L (A ∪ T) (fixT T x w) / cond M.joint L (A ∪ T) w,
        fun z hz => ?_⟩
      rw [show A ∪ (T ∪ B) = B ∪ (A ∪ T) by rw [← union_assoc, union_comm],
        h,h,co M (resetOff T x hz) hlb.symm hb, co M hz hlb.symm hb,div_mul_cancel₀ _ (nzC M _ _ _)]
  obtain ⟨s,hs⟩ := e
  refine ⟨r * s, fun z hz => ?_⟩
  rw [← obsChain M A L, ← obsChain M A L, hr z hz, hs z hz]
  ring

private theorem addControl (htb : Disjoint T B) (hab : Disjoint A B)
    (hyb : Disjoint Y B) (h : Proportional M T A B) (x : ∀ j, V j) :
    mainVal M T Y A B x = flat M T Y A B (A ∪ B) x := by
  have hb := disjoint_union_right.mpr ⟨htb.symm,hab.symm⟩
  unfold mainVal flat
  rw [show T ∪ (A ∪ B) = B ∪ (T ∪ A) by rw [← union_assoc, union_comm],
    split_sum hb, split_sum hb]
  refine sum_congr rfl fun w _ => ?_
  obtain ⟨r,hr⟩ := h x w
  have e := totalC M hyb.symm hb w
  have n := normC M hb w
  calc
    _ = cond M.joint T ∅ w * (r * cond M.joint A T w) * cond M.joint Y (T ∪ A) w := by
      conv_rhs => rw [← one_mul (cond _ _ _ _ * _ * _), ← n, sum_mul]
      refine sum_congr rfl fun z hz => ?_
      have s := swapC M B A T z
      rw [union_comm B T,union_comm A T] at s
      rw [term19,hr z hz,co M hz htb.symm (by simp),co M hz hyb.symm hb,← co M hz hab.symm htb.symm]
      rw [← mul_assoc (cond M.joint B T z), mul_left_comm (cond M.joint B T z) r, s]
      ring
    _ = _ := by
      rw [← e,mul_sum]
      refine sum_congr rfl fun z hz => ?_
      have s := swapC M B A T z
      rw [union_comm B T,union_comm A T] at s
      rw [term19,hr z hz,co M hz htb.symm (by simp),← co M hz hab.symm htb.symm,
        show T ∪ (A ∪ B) = B ∪ (T ∪ A) by rw [← union_assoc,union_comm]]
      rw [← mul_assoc (cond M.joint B T z), mul_left_comm (cond M.joint B T z) r, s]
      ring

end

section Steps
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {t y : Fin n} {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem emptyProp (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (he : Emptied O_2 0 n G R) (M : Model G V) :
    Proportional M (R 0) (R 2) (R 3) := by
  induction he with
  | done R h =>
    change R 2 = ∅ at h
    rw [h]
    exact propEmpty M _ _
  | step R v hv hd _ ih =>
    change v ∈ R 2 at hv
    have hs := singleton_subset_iff.mpr hv
    have ht := hr.disjoint 0 2 (by decide)
    have hab := hr.disjoint 2 3 (by decide)
    have e := propStep M dc hG (disjoint_of_subset_left hs ht.symm)
      (disjoint_sdiff (t := R 2)) (disjoint_of_subset_left hs hab)
      (disjoint_of_subset_right sdiff_subset ht) (hr.disjoint 0 3 (by decide))
      (disjoint_of_subset_left sdiff_subset hab)
    refine Eq.mp (congrArg (fun S => Proportional M (R 0) S (R 3)) (union_sdiff_of_subset hs))
      (e ?_ (ih (removeBinding hr 0 v)))
    simp only [O_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
    exact hd

private theorem viaControl (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (he : Emptied O_2 0 n G R) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (Control.F.bindSets R).eval M.joint x := by
  have hb := hr.disjoint 0 3 (by decide)
  have ht := disjoint_union_right.mpr ⟨hr.disjoint 0 2 (by decide),hb⟩
  rw [evalMain M R ht, evalNested, nested, flatten M ht]
  exact addControl M hb (hr.disjoint 2 3 (by decide)) (hr.disjoint 1 3 (by decide))
    (emptyProp dc hG hr he M) x

private theorem viaSimple (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (hw : W_1.HoldsSets G R) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (Simple.F.bindSets R).eval M.joint x := by
  have ht := hr.disjoint 0 2 (by decide)
  have hb := hr.disjoint 0 3 (by decide)
  have hty := hr.disjoint 0 1 (by decide)
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  simp only [F, Simple.F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, ← off.eq_def]
  refine sum_congr rfl fun w _ => ?_
  congr 1
  congr 1
  refine sumFixed M hb _ fun z hz => ?_
  rw [observe dc hG M hty.symm (hr.disjoint 1 2 (by decide)) ht hw,co M hz hty ht]
end Steps

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B L U K S : Finset ι}

private theorem blocked {t y : ι} (hya : Disjoint {y} A)
    (hs : DSep (bar G (A ∪ {t})) {t} {y} ∅) :
    t ∉ ancestors (under G A) {y} := by
  let J := bar G (A ∪ {t})
  let U := ancestors J ({y} ∪ {t} ∪ ∅)
  let R := reached J U ∅ {y}
  have ht : t ∉ R := fun h => disjoint_left.mp hs.2 h (by simp)
  intro h
  apply ht
  have e : t ∉ A ∧ t ∈ U ∧ t ∈ R := by
    refine anc_ind (P := fun i => i ∉ A ∧ i ∈ U ∧ i ∈ R) ?_ ?_ h
    · intro i hi
      exact ⟨disjoint_left.mp hya hi,anc_start J _ (by simp [mem_singleton.mp hi]),
        reach_start hi (notMem_empty _)⟩
    · rintro i j ⟨hia,hi,hr⟩ hj
      have hit : i ≠ t := fun e => ht (e ▸ hr)
      have hp : j ∈ J i := by
        simpa [J,bar,hia,hit] using (mem_sdiff.mp hj).1
      have hu := anc_par hi hp
      exact ⟨(mem_sdiff.mp hj).2,hu,reach_step hr (notMem_empty _) ⟨hi,hu,Or.inl hp⟩⟩
  exact e.2.2

private theorem sepEmpty (G : Graph ι) (T B : Finset ι) : DSep G ∅ T B := by
  constructor
  · apply disjoint_left.mpr
    intro i hi
    exact (reach_ind (P := fun _ => False) (fun _ h => (notMem_empty _ h).elim)
      (fun _ _ h _ _ => h) hi).elim
  · simp [DSepDir]

private theorem asNested (ht : Disjoint T (A ∪ B)) (hy : Disjoint Y B)
    (hab : Disjoint A B) (h : Proportional M T A B) (x : ∀ j, V j) :
    mainVal M T Y A B x = nested M T Y A B x := by
  rw [nested, flatten M ht,addControl M (disjoint_union_right.mp ht).2 hab hy h]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem nullCase {t y : ι}
    (hty : Disjoint ({t} : Finset ι) {y}) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (hn : t ∉ ancestors G {y}) (hd : DSep G {t} A B ∨ DSep G A {y} {t})
    (x : ∀ j, V j) : mainVal M {t} {y} A B x = M.effect t y x := by
  rcases hd with ha|hy
  · have h : Proportional M {t} A B := by
      intro u w
      refine ⟨1, fun z _ => ?_⟩
      have e := observe dc hG M hta.symm hab htb ha.symm
      rw [e,e,cr M u z hta htb,one_mul]
    rw [asNested M (disjoint_union_right.mpr ⟨hta,htb⟩) hyb hab h]
    exact nestedNoEffect M dc hG hty hta htb hya hyb hab hn (.inl ha.symm) x
  · have e := removeA19 M dc hG hta.symm hya.symm (disjoint_empty_right _) hab
      (by simp) (by simp) (by simp) hty.symm (.inl (by simpa using hy.symm)) x
    rw [union_empty] at e
    rw [e,asNested M (by simpa using htb) hyb (by simp) (propEmpty M _ _)]
    exact nestedNoEffect M dc hG hty (by simp) htb (by simp) hyb (by simp)
      hn (.inl (sepEmpty G _ _)) x

-- Both mediation criteria permit summing out B. With B empty the
-- outcome factor agrees with the one used by the nested formula.
private theorem withoutB {t y : ι}
    (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (hd : DSep G B {t} ∅ ∨ DSep G A B {t})
    (x : ∀ j, V j) : mainVal M {t} {y} A B x = nested M {t} {y} A ∅ x := by
  have e := removeB19 M dc hG htb.symm hyb.symm hab.symm (disjoint_empty_right _)
    hta (by simp) (by simp) (by rw [union_empty]; exact hd.elim (fun h => Or.inr h.symm) Or.inl) x
  rw [union_empty] at e
  rw [e, mainVal, ← flatten M (by simpa using hta : Disjoint {t} (A ∪ ∅))]
  simp only [nested, union_empty]

private theorem adjustCase {t y : ι}
    (hty : Disjoint ({t} : Finset ι) {y}) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (hs : DSep G {y} {t} A) (hn : t ∉ ancestors G B)
    (ha : DSep (under G {t}) {t} A B) (x : ∀ j, V j) :
    Simple.mix M {t} {y} A B x = M.effect t y x := by
  rw [M.effect_eq_cond hG]
  refine Simple.mix_reduce M hta.symm hya.symm hyb.symm hab ?_ ?_ x
  · intro z
    simp only [Simple.exch M dc hG hta.symm hab htb ha.symm,
      ← Simple.drop_do M dc hG htb.symm hn]
    exact Simple.p_average M htb.symm hab.symm z
  · intro z
    exact (Simple.obs M dc hG hty.symm hya hta hs z).symm.trans
      (Simple.exch M dc hG hty.symm hya hta
        (Simple.dsep_of_sub (fun _ => sdiff_subset) hs) z)
end
section FinalBindings

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {t y : Fin n} {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem criterion19 (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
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
  have ht := disjoint_union_right.mpr ⟨hr.disjoint 0 2 (by decide),hr.disjoint 0 3 (by decide)⟩
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty, hr.treatment, hr.outcome, mem_singleton, exists_eq_left] at hc
  rcases hc with ⟨hn,hs⟩ | ⟨hd,hp,hs,hs'⟩ | ⟨hw,hn,ha⟩ | ⟨hd,hs,ho⟩
  · rw [evalMain M R ht, hr.treatment, hr.outcome]
    exact nullCase M dc hG hty hta htb hya hyb hab hn hs x
  · rw [evalMain M R ht, hr.treatment, hr.outcome]
    rw [withoutB M dc hG hta htb hyb hab hd]
    exact front M dc hG hty hta (by simp) hya (by simp) (by simp)
      (blocked hya hp) (by simp) (by simp) hs (by simpa using hs') x
  · have w : W_1.HoldsSets G R := by
      simpa only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
        under_empty, hr.treatment, hr.outcome] using hw
    rw [viaSimple dc hG hr w, Simple.eval_mix, hr.treatment, hr.outcome]
    exact adjustCase M dc hG hty hta htb hya hyb hab hw hn ha x
  · rw [evalMain M R ht, hr.treatment, hr.outcome, withoutB M dc hG hta htb hyb hab hd]
    exact barredOutcome M dc hG hty hta (by simp) hya (by simp) (by simp)
      (by simp) hs (by simpa using ho) x

set_option maxHeartbeats 1000000 in
private theorem removeOne (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  have hr' := removeBinding hr i v
  rw [evalMain M R (disjoint_union_right.mpr ⟨hr.disjoint 0 2 (by decide),hr.disjoint 0 3 (by decide)⟩),
      evalMain M _ (disjoint_union_right.mpr ⟨hr'.disjoint 0 2 (by decide),hr'.disjoint 0 3 (by decide)⟩)]
  have hyt := hr.disjoint 1 0 (by decide)
  have ht := hr.disjoint 0 2 (by decide)
  have ht' := hr.disjoint 0 3 (by decide)
  have hy := hr.disjoint 1 2 (by decide)
  have hy' := hr.disjoint 1 3 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
  · change v ∈ R 2 at hv
    have hv' := singleton_subset_iff.mpr hv
    change mainVal M (R 0) (R 1) (R 2) (R 3) x =
      mainVal M (R 0) (R 1) (R 2 \ {v}) (R 3) x
    have e := removeA19 M dc hG (disjoint_of_subset_left hv' ht.symm)
      (disjoint_of_subset_left hv' hy.symm) (disjoint_sdiff (t := R 2))
      (disjoint_of_subset_left hv' hab)
      (disjoint_of_subset_right sdiff_subset ht) (disjoint_of_subset_right sdiff_subset hy)
      (disjoint_of_subset_left sdiff_subset hab) hyt
    refine Eq.trans ?_ (e ?_ x)
    · rw [union_sdiff_of_subset hv']
    · simp only [D, Matrix.cons_val_zero, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] at hd
      exact hd
  · change v ∈ R 3 at hv
    have hv' := singleton_subset_iff.mpr hv
    change mainVal M (R 0) (R 1) (R 2) (R 3) x =
      mainVal M (R 0) (R 1) (R 2) (R 3 \ {v}) x
    have e := removeB19 M dc hG (disjoint_of_subset_left hv' ht'.symm)
      (disjoint_of_subset_left hv' hy'.symm) (disjoint_of_subset_left hv' hab.symm)
      (disjoint_sdiff (t := R 3)) ht (disjoint_of_subset_right sdiff_subset ht')
      (disjoint_of_subset_right sdiff_subset hab)
    refine Eq.trans ?_ (e ?_ x)
    · rw [union_sdiff_of_subset hv']
    · simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] at hd
      exact hd

end FinalBindings
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B L U K S : Finset ι}
variable {E Z : Finset ι}

-- Conditional independence in the observational law.
private def Ignores (U S K : Finset ι) : Prop :=
  ∀ z, cond M.joint U (S ∪ K) z = cond M.joint U K z

private theorem flipCI (h : Ignores M U S K) : Ignores M S U K := by
  intro z
  apply mul_left_cancel₀ (nzC M U K z)
  rw [swapC, h, mul_comm]

-- If U ignores S and then E, conditioning on E preserves the first independence.
private theorem extendCI (hsu : Disjoint S U) (hse : Disjoint S E) (hsk : Disjoint S K)
    (h : Ignores M U S K) (he : Ignores M U E (S ∪ K)) :
    Ignores M U S (E ∪ K) ∧ Ignores M U E K := by
  have both (z : ∀ j, V j) : cond M.joint U (S ∪ (E ∪ K)) z = cond M.joint U K z := by
    rw [union_left_comm,he,h]
  have e : Ignores M U E K := by
    intro w
    have hs := disjoint_union_right.mpr ⟨hse,hsk⟩
    rw [← totalC M hsu hs w]
    refine sumFixed M hs _ fun z hz => ?_
    rw [both, co M hz hsu hsk]
  exact ⟨fun z => (both z).trans (e z).symm,e⟩

private theorem weakCI (dc : DoCalculus ι V) (hG : Acyclic G)
    (hus : Disjoint U S) (huk : Disjoint U K) (hsk : Disjoint S K)
    (hue : Disjoint U E) (hse : Disjoint S E) (hd : DSep G U (S ∪ E) K) :
    Ignores M U S (E ∪ K) := by
  apply observe dc hG M hus (disjoint_union_right.mpr ⟨hue,huk⟩)
    (disjoint_union_right.mpr ⟨hse,hsk⟩)
  exact dsep_restrict (fun _ => Subset.rfl) Subset.rfl subset_union_left subset_union_right
    (by simp only [union_assoc]; exact Subset.rfl) hd

private theorem firstCI (dc : DoCalculus ι V) (hG : Acyclic G)
    (hus : Disjoint U S) (huk : Disjoint U K) (hsk : Disjoint S K)
    (hd : DSep G U (S ∪ E) K) : Ignores M U S K := by
  apply observe dc hG M hus huk hsk
  exact dsep_restrict (fun _ => Subset.rfl) Subset.rfl subset_union_left Subset.rfl
    (union_subset_union (union_subset_union Subset.rfl subset_union_left) Subset.rfl) hd

-- In the following update, Z denotes the departing part of B.
-- K is all of T and the current mediator variables.
section JointBindings
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private def Apart {k : ℕ} (R : Fin k → Finset (Fin n)) : Prop :=
  ∀ i j, i ≠ j → Disjoint (R i) (R j)

private theorem apartShrink {k : ℕ} {R : Fin k → Finset (Fin n)} (h : Apart R)
    (i : Fin k) (S : Finset (Fin n)) : Apart (Function.update R i (R i \ S)) := by
  have sub (j : Fin k) : Function.update R i (R i \ S) j ⊆ R j := by
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact sdiff_subset
    · rw [Function.update_of_ne hj]
  exact fun j k hjk => (h j k hjk).mono (sub j) (sub k)

private theorem apartIso {k : ℕ} {R : Fin (k+2) → Finset (Fin n)} (h : Apart R)
    {i : Fin k} {S : Finset (Fin n)} (hs : S ⊆ R i.succ.succ) :
    Apart (isolateSet R i S) := by
  let U := Function.update R i.succ.succ (R i.succ.succ \ S)
  have el (j : Fin (k+2)) : isolateSet R i S j.castSucc = U j :=
    Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) S U j
  have es : isolateSet R i S (Fin.last (k+2)) = S :=
    Fin.snoc_last (α := fun _ => Finset (Fin n)) S U
  have he (j : Fin (k+2)) : Disjoint S (U j) := by
    unfold U
    by_cases e : j = i.succ.succ
    · rw [e, Function.update_self]
      exact disjoint_sdiff
    · rw [Function.update_of_ne e]
      exact disjoint_of_subset_left hs (h _ _ (Ne.symm e))
  intro j l hj
  cases j using Fin.lastCases <;> cases l using Fin.lastCases
  · exact (hj rfl).elim
  · rw [es, el]
    exact he _
  · rw [el, es]
    exact (he _).symm
  · rw [el, el]
    exact apartShrink h i.succ.succ S _ _ (fun e => hj (congrArg Fin.castSucc e))

end JointBindings
end

namespace Three

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B C D E : Finset ι}

private def term (T Y A B C D : Finset ι) (x z : ∀ j, V j) : ℝ :=
  cond M.joint T ∅ z * cond M.joint (B ∪ C) T z *
    cond M.joint A (T ∪ (B ∪ C)) (fixT T x z) *
    cond M.joint D (A ∪ (T ∪ (B ∪ C))) z *
    cond M.joint Y (T ∪ (A ∪ (C ∪ D))) z

private def value (T Y A B C D : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (D ∪ (T ∪ (A ∪ (B ∪ C)))) x, term M T Y A B C D x z

set_option maxHeartbeats 1000000 in
private theorem totalHidden (P : (∀ j, V j) → ℝ)
    (hp : ∀ z, 0 < marg P A z)
    (hbh : Disjoint B A) (hby : Disjoint B Y) (hay : Disjoint A Y) (x : ∀ j, V j) :
    (∑ z ∈ off (B ∪ A) x, cond P (B ∪ A) ∅ z * cond P Y A z) = cond P Y ∅ x := by
  rw [split_sum hbh]
  have inner (w) :
      (∑ z ∈ off B w, cond P (B ∪ A) ∅ z * cond P Y A z) =
        cond P A ∅ w * cond P Y A w := by
    have hc (z) := chain P A B ∅ z (by simpa only [union_empty] using hp _)
    rw [union_empty] at hc
    rw [sum_congr rfl (fun z hz => by
      rw [← hc z, cond_congr P A ∅ (agree hz (by simpa using hbh)),
        cond_congr P Y A (agree hz (disjoint_union_right.mpr ⟨hby,hbh⟩))]),
      ← sum_mul, ← mul_sum, normal P hbh w (by simpa only [union_empty] using hp _), mul_one]
  simp only [inner]
  simpa only [union_empty] using total (S := A) (U := Y) (K := ∅) P hay (by simp) x (fun z _ => by simpa only [union_empty] using hp z)

private theorem joinLaw (P : (∀ j, V j) → ℝ)
    (hp : ∀ K z, 0 < marg P K z) (T A B D : Finset ι) (z : ∀ j, V j) :
    cond P T ∅ z * cond P B T z * cond P A (T ∪ B) z *
      cond P D (A ∪ (T ∪ B)) z = cond P (D ∪ (T ∪ (A ∪ B))) ∅ z := by
  have h1 := chain P T B ∅ z (hp _ _)
  have h2 := chain P (B ∪ T) A ∅ z (hp _ _)
  have h3 := chain P (A ∪ (B ∪ T)) D ∅ z (hp _ _)
  simp only [union_empty] at h1 h2 h3
  rw [h1, union_comm T B, h2]
  rw [h3]
  congr 2
  ac_rfl

private theorem integrate (P : (∀ j, V j) → ℝ)
    (hp : ∀ K z, 0 < marg P K z)
    (hba : Disjoint B A) (hbc : Disjoint B C) (hbd : Disjoint B D)
    (hby : Disjoint B Y) (ht : Disjoint T (A ∪ (B ∪ (C ∪ D))))
    (hy : Disjoint Y (T ∪ (A ∪ (B ∪ (C ∪ D))))) (x : ∀ j, V j) :
    (∑ z ∈ off (D ∪ (T ∪ (A ∪ (B ∪ C)))) x,
      cond P T ∅ z * cond P (B ∪ C) T z * cond P A (T ∪ (B ∪ C)) z *
      cond P D (A ∪ (T ∪ (B ∪ C))) z * cond P Y (T ∪ (A ∪ (C ∪ D))) z) =
      cond P Y ∅ x := by
  simp only [joinLaw P hp]
  have eu : D ∪ (T ∪ (A ∪ (B ∪ C))) = B ∪ (T ∪ (A ∪ (C ∪ D))) := by ac_rfl
  rw [eu]
  simp only [disjoint_union_right] at ht hy
  exact totalHidden P (fun _ => hp _ _)
    (disjoint_union_right.mpr ⟨ht.2.1.symm,
      disjoint_union_right.mpr ⟨hba,disjoint_union_right.mpr ⟨hbc,hbd⟩⟩⟩) hby
    (disjoint_union_left.mpr ⟨hy.1.symm, disjoint_union_left.mpr
      ⟨hy.2.1.symm,disjoint_union_left.mpr ⟨hy.2.2.2.1.symm,hy.2.2.2.2.symm⟩⟩⟩) x


-- Removing the final factor's dependence on B makes D an ordinary
-- conditional marginalization inside the treatment average.
private theorem collapse (dc : DoCalculus ι V) (hG : Acyclic G)
    (hdt : Disjoint D T) (hda : Disjoint D A) (hdb : Disjoint D B)
    (hdc : Disjoint D C) (hdy : Disjoint D Y)
    (hyb : Disjoint Y B) (hytac : Disjoint Y (T ∪ (A ∪ C)))
    (hbtac : Disjoint B (T ∪ (A ∪ C)))
    (ht : Disjoint T (A ∪ (B ∪ C)))
    (hw : DSep G Y B (T ∪ (A ∪ (C ∪ D)))) (x : ∀ j, V j) :
    value M T Y A B C D x = nested M T Y A (B ∪ C) x := by
  rw [nested, flatten M ht, value,
    split_sum (disjoint_union_right.mpr ⟨hdt,disjoint_union_right.mpr
      ⟨hda,disjoint_union_right.mpr ⟨hdb,hdc⟩⟩⟩)]
  refine sum_congr rfl fun w _ => ?_
  have hdK := disjoint_union_right.mpr ⟨hda,disjoint_union_right.mpr
    ⟨hdt,disjoint_union_right.mpr ⟨hdb,hdc⟩⟩⟩
  have ey (z) : cond M.joint Y (T ∪ (A ∪ (C ∪ D))) z =
      cond M.joint Y (D ∪ (A ∪ (T ∪ (B ∪ C)))) z := by
    have h := observe dc hG M hyb
      (disjoint_union_right.mpr ⟨hytac, hdy.symm⟩)
      (disjoint_union_right.mpr ⟨hbtac,hdb.symm⟩)
      (by simpa only [union_assoc] using hw) z
    convert h.symm using 2 <;> ac_rfl
  have hsum := totalC M hdy hdK w
  rw [show A ∪ (T ∪ (B ∪ C)) = A ∪ (T ∪ (B ∪ C)) from rfl] at hsum
  have e (z) (hz : z ∈ off D w) : term M T Y A B C D x z =
      (cond M.joint T ∅ w * cond M.joint (B ∪ C) T w *
        cond M.joint A (T ∪ (B ∪ C)) (fixT T x w)) *
        (cond M.joint D (A ∪ (T ∪ (B ∪ C))) z *
          cond M.joint Y (D ∪ (A ∪ (T ∪ (B ∪ C)))) z) := by
    rw [term, co M hz hdt (by simp),
      co M hz (disjoint_union_right.mpr ⟨hdb,hdc⟩) hdt,
      co M (resetOff T x hz) hda
        (disjoint_union_right.mpr ⟨hdt,disjoint_union_right.mpr ⟨hdb,hdc⟩⟩), ey]
    ring
  rw [sum_congr rfl e, ← mul_sum, hsum, term19, union_left_comm A T]
  ring
private theorem uncopy (dc : DoCalculus ι V) (hG : Acyclic G)
    (ht : Disjoint T (A ∪ (B ∪ (C ∪ D))))
    (hy : Disjoint Y (T ∪ (A ∪ (B ∪ (C ∪ D)))))
    (hd : Disjoint D (A ∪ (B ∪ C)))
    (hD : DSep G D T (A ∪ (B ∪ C)))
    (hY : DSep G Y T (A ∪ (C ∪ D))) (x : ∀ j, V j) :
    value M T Y A B C D x =
      ∑ z ∈ off (D ∪ (A ∪ (B ∪ C))) x,
        weight M T (D ∪ A) (B ∪ C) z * cond M.joint Y (A ∪ (C ∪ D)) z := by
  have hts : Disjoint T (D ∪ (A ∪ (B ∪ C))) := by
    simpa only [disjoint_union_left,disjoint_union_right, and_assoc, and_comm, and_left_comm] using ht
  simp only [disjoint_union_right] at ht hy hd
  have eD := observe dc hG M ht.2.2.2.symm
    (disjoint_union_right.mpr ⟨hd.1,disjoint_union_right.mpr ⟨hd.2.1,hd.2.2⟩⟩)
    (disjoint_union_right.mpr ⟨ht.1,disjoint_union_right.mpr ⟨ht.2.1,ht.2.2.1⟩⟩) hD
  have eY := observe dc hG M hy.1
    (disjoint_union_right.mpr ⟨hy.2.1,disjoint_union_right.mpr ⟨hy.2.2.2.1,hy.2.2.2.2⟩⟩)
    (disjoint_union_right.mpr ⟨ht.1,disjoint_union_right.mpr ⟨ht.2.2.1,ht.2.2.2⟩⟩) hY
  rw [value, show D ∪ (T ∪ (A ∪ (B ∪ C))) = T ∪ (D ∪ (A ∪ (B ∪ C))) by ac_rfl,
    split_sum hts]
  refine sum_congr rfl fun w hw => ?_
  refine sumFixed M (disjoint_union_right.mpr ⟨ht.2.1,ht.2.2.1⟩) _ fun z hz => ?_
  have e := swapC M T (B ∪ C) ∅ z
  simp only [union_empty] at e
  have ef : fixT T x z = w := (resetEq T x hz).trans (resetSelf hw hts.symm)
  rw [term, e, ef, eY, show A ∪ (T ∪ (B ∪ C)) = T ∪ (A ∪ (B ∪ C)) by ac_rfl,
    eD]
  rw [co M hz (disjoint_union_right.mpr ⟨ht.2.1,ht.2.2.1⟩) (by simp),
    co M hz ht.2.2.2 (disjoint_union_right.mpr
      ⟨ht.1,disjoint_union_right.mpr ⟨ht.2.1,ht.2.2.1⟩⟩),
    co M hz hy.1.symm (disjoint_union_right.mpr
      ⟨ht.1,disjoint_union_right.mpr ⟨ht.2.2.1,ht.2.2.2⟩⟩), weight,
    ← obsChain M A D (T ∪ (B ∪ C)) w, show A ∪ (T ∪ (B ∪ C)) = T ∪ (A ∪ (B ∪ C)) by ac_rfl, eD]
  ring

private theorem positiveAction (X K : Finset ι) (h : Disjoint X K)
    (x z : ∀ j, V j) : 0 < marg (M.doJoint X x) K z := by
  let w := fixT X x z
  have law : M.doJoint X w = M.doJoint X x :=
    M.doJoint_congr X (fun i hi => by simp only [w,fixT,if_pos hi])
  have eq : marg (M.doJoint X x) K w = marg (M.doJoint X x) K z :=
    marg_congr _ _ (fun i hi => by simp only [w,fixT,if_neg (disjoint_right.mp h hi)])
  rw [← eq, ← law]
  exact M.marg_doJoint_pos _ _ _

set_option maxHeartbeats 1000000 in
private theorem identifyPartial (dc : DoCalculus ι V) (hG : Acyclic G)
    {U K H : Finset ι}
    (ht : Disjoint T (U ∪ K)) (hu : Disjoint U K)
    (hy : Disjoint Y (T ∪ (U ∪ K)))
    (he : U ∪ K = B ∪ H) (hbh : Disjoint B H)
    (hn : Disjoint T (ancestors G K))
    (hs : DSep (under G T) T U K) (ho : DSep G Y T H)
    (x : ∀ j, V j) :
    (∑ z ∈ off (U ∪ K) x, weight M T U K z * cond M.joint Y H z) =
      cond (M.doJoint T x) Y ∅ x := by
  have subH : H ⊆ U ∪ K := by rw [he]; exact subset_union_right
  have subB : B ⊆ U ∪ K := by rw [he]; exact subset_union_left
  have hty := (disjoint_union_right.mp hy).1
  have hyu := (disjoint_union_right.mp hy).2
  have htH := disjoint_of_subset_right subH ht
  have hyH := disjoint_of_subset_right subH hyu
  have hb := ignoreAction (U := K) (T := T) (K := ∅) dc hG M (disjoint_union_right.mp ht).2.symm (by simp) (by simp)
    (by rw [ancestors_empty,sdiff_empty]; exact isolated hn (by simp))
  have ha := exchange dc hG M (disjoint_union_right.mp ht).1.symm hu
    (disjoint_union_right.mp ht).2 hs.symm
  have hy' := ignoreAction dc hG M hty hyH htH (dsep_bar_of_dsep ho _) 
  have eq (z) (hz : z ∈ off (U ∪ K) x) :
      weight M T U K z * cond M.joint Y H z =
        cond (M.doJoint T x) (U ∪ K) ∅ z * cond (M.doJoint T x) Y H z := by
    have fix := M.doJoint_congr T (agree hz ht.symm)
    have ch := chain (M.doJoint T z) K U ∅ z (M.marg_doJoint_pos _ _ _)
    rw [union_empty] at ch
    rw [weight, ha, ← hb, ← hy', ch, fix]
  rw [sum_congr rfl eq,he]
  exact totalHidden (M.doJoint T x) (positiveAction M T H htH x)
    hbh (disjoint_of_subset_left subB hyu.symm) hyH.symm x

private theorem splitValue (dc : DoCalculus ι V) (hG : Acyclic G)
    (ht : Disjoint T (A ∪ (B ∪ (C ∪ D))))
    (hc : Disjoint C (A ∪ (B ∪ D))) (hd : Disjoint D (A ∪ B))
    (hwC : DSep G T C B) (hwD : DSep G T D (A ∪ (B ∪ C)))
    (x : ∀ j, V j) :
    mainVal M T Y (D ∪ (C ∪ A)) B x = value M T Y A B C D x := by
  simp only [disjoint_union_right] at ht hc hd
  have eC := observe dc hG M ht.2.2.1.symm hc.2.1 ht.2.1 hwC.symm
  have eD := observe dc hG M ht.2.2.2.symm
    (disjoint_union_right.mpr ⟨hd.1,disjoint_union_right.mpr ⟨hd.2,hc.2.2.symm⟩⟩)
    (disjoint_union_right.mpr ⟨ht.1,disjoint_union_right.mpr ⟨ht.2.1,ht.2.2.1⟩⟩) hwD.symm
  have ea (z) : cond M.joint (D ∪ (C ∪ A)) (T ∪ B) (fixT T x z) =
      cond M.joint C B z * cond M.joint A (T ∪ (B ∪ C)) (fixT T x z) *
        cond M.joint D (A ∪ (T ∪ (B ∪ C))) z := by
    have h1 := obsChain M C A (T ∪ B) (fixT T x z)
    have h2 := obsChain M (A ∪ C) D (T ∪ B) (fixT T x z)
    rw [show D ∪ (C ∪ A) = D ∪ (A ∪ C) by ac_rfl, ← h2, ← h1]
    rw [show C ∪ (T ∪ B) = T ∪ (B ∪ C) by ac_rfl,
      show (A ∪ C) ∪ (T ∪ B) = T ∪ (A ∪ (B ∪ C)) by ac_rfl,
      eC,cr M x z ht.2.2.1 ht.2.1,eD,
      cr M x z ht.2.2.2 (disjoint_union_right.mpr
        ⟨ht.1,disjoint_union_right.mpr ⟨ht.2.1,ht.2.2.1⟩⟩),
      show A ∪ (T ∪ (B ∪ C)) = T ∪ (A ∪ (B ∪ C)) by ac_rfl,eD]
  have eb (z) : cond M.joint B T z * cond M.joint C B z =
      cond M.joint (B ∪ C) T z := by
    have h := obsChain M B C T z
    rw [show B ∪ T = T ∪ B by ac_rfl,eC] at h
    simpa only [union_comm B C] using h
  rw [mainVal,flat,value, show T ∪ ((D ∪ (C ∪ A)) ∪ B) =
    D ∪ (T ∪ (A ∪ (B ∪ C))) by ac_rfl]
  refine sum_congr rfl fun z _ => ?_
  rw [term19,term,ea,show T ∪ (D ∪ (C ∪ A)) = T ∪ (A ∪ (C ∪ D)) by ac_rfl]
  calc
    _ = cond M.joint T ∅ z * (cond M.joint B T z * cond M.joint C B z) *
        cond M.joint A (T ∪ (B ∪ C)) (fixT T x z) *
        cond M.joint D (A ∪ (T ∪ (B ∪ C))) z * cond M.joint Y (T ∪ (A ∪ (C ∪ D))) z := by ring
    _ = _ := by rw [eb]

set_option maxHeartbeats 1000000 in
private theorem noEffect (dc : DoCalculus ι V) (hG : Acyclic G)
    (ht : Disjoint T (A ∪ (B ∪ (C ∪ D))))
    (hy : Disjoint Y (T ∪ (A ∪ (B ∪ (C ∪ D)))))
    (ha : Disjoint A (B ∪ C))
    (hba : Disjoint B A) (hbc : Disjoint B C) (hbd : Disjoint B D)
    (hn : Disjoint T (ancestors G Y))
    (hs : DSep G T A (B ∪ C)) (x : ∀ j, V j) :
    value M T Y A B C D x = cond (M.doJoint T x) Y ∅ x := by
  have htA := (disjoint_union_right.mp ht).1
  have htK := disjoint_union_right.mpr
    ⟨(disjoint_union_right.mp (disjoint_union_right.mp ht).2).1,
      (disjoint_union_right.mp (disjoint_union_right.mp (disjoint_union_right.mp ht).2).2).1⟩
  have ea := observe dc hG M htA.symm ha htK hs.symm
  have eq (z) : cond M.joint A (T ∪ (B ∪ C)) (fixT T x z) =
      cond M.joint A (T ∪ (B ∪ C)) z := by
    rw [ea,ea,cr M x z htA htK]
  have hd := ignoreAction (U := Y) (T := T) (K := ∅) dc hG M
    (disjoint_union_right.mp hy).1 (by simp) (by simp)
    (by rw [ancestors_empty,sdiff_empty]; exact isolated hn (by simp)) x
  rw [hd,value]
  simp only [term,eq]
  exact integrate (T := T) (Y := Y) (A := A) (B := B) (C := C) (D := D) M.joint (positive M) hba hbc hbd
    ((disjoint_union_right.mp (disjoint_union_right.mp (disjoint_union_right.mp hy).2).2).1).symm ht hy x

set_option maxHeartbeats 1000000 in
private theorem causalCase (dc : DoCalculus ι V) (hG : Acyclic G)
    (ht : Disjoint T (A ∪ (B ∪ (C ∪ D))))
    (hy : Disjoint Y (T ∪ (A ∪ (B ∪ (C ∪ D)))))
    (hda : Disjoint D A) (hdb : Disjoint D B) (hdc : Disjoint D C)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hn : Disjoint T (ancestors G (B ∪ C)))
    (hD : DSep G D T (A ∪ (B ∪ C)))
    (hY : DSep G Y T (A ∪ (C ∪ D)))
    (hs : DSep (under G T) T (A ∪ D) (B ∪ C)) (x : ∀ j, V j) :
    value M T Y A B C D x = cond (M.doJoint T x) Y ∅ x := by
  rw [uncopy M dc hG ht hy
    (disjoint_union_right.mpr ⟨hda,disjoint_union_right.mpr ⟨hdb,hdc⟩⟩) hD hY]
  rw [← union_assoc D A (B ∪ C)]
  refine identifyPartial (T := T) (Y := Y) (U := D ∪ A) (K := B ∪ C) (H := A ∪ (C ∪ D)) M dc hG (B := B) ?_ ?_ ?_ ?_ ?_ hn ?_ hY x
  · simpa only [disjoint_union_left,disjoint_union_right,and_assoc,and_comm,and_left_comm] using ht
  · exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hdb,hdc⟩,
      disjoint_union_right.mpr ⟨hab,hac⟩⟩
  · simpa only [disjoint_union_left,disjoint_union_right,and_assoc,and_comm,and_left_comm] using hy
  · ac_rfl
  · exact disjoint_union_right.mpr ⟨hab.symm,disjoint_union_right.mpr ⟨hbc,hdb.symm⟩⟩
  · simpa only [union_comm D A] using hs

private theorem ancUnion {K L : Finset ι} :
    ancestors G (K ∪ L) ⊆ ancestors G K ∪ ancestors G L := by
  intro i hi
  refine anc_ind (P := fun j => j ∈ ancestors G K ∪ ancestors G L) ?_ ?_ hi
  · intro j hj
    exact (mem_union.mp hj).elim (fun h => mem_union_left _ (anc_start G _ h))
      (fun h => mem_union_right _ (anc_start G _ h))
  · intro j k hj hk
    exact (mem_union.mp hj).elim (fun h => mem_union_left _ (anc_par h hk))
      (fun h => mem_union_right _ (anc_par h hk))
end

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B C D E : Finset ι}

-- All these identities are purely probabilistic. The graphical
-- hypotheses enter through their conditional-independence equalities.
private theorem averageY {K L : Finset ι}
    (he : Disjoint E (Y ∪ (K ∪ L)))
    (hi : Ignores M Y E L ∨ (∀ z, cond M.joint E K z = cond M.joint E L z))
    (w : ∀ j, V j) :
    (∑ z ∈ off E w, cond M.joint E K z * cond M.joint Y (E ∪ L) z) =
      cond M.joint Y L w := by
  obtain ⟨hey,hek,hel⟩ := by simpa only [disjoint_union_right] using he
  rcases hi with hi|hi
  · rw [sum_congr rfl (fun z hz => by rw [hi z,co M hz hey hel]),
      ← sum_mul,normC M hek,one_mul]
  · simp only [hi]
    exact totalC M hey hel w

private theorem averageAD {K : Finset ι}
    (he : Disjoint E (T ∪ (A ∪ (K ∪ D)))) (htk : Disjoint T K) (hta : Disjoint T A)
    (hi : Ignores M A E (T ∪ K) ∨
      (Ignores M E T K ∧ (Ignores M E T (A ∪ K) ∨ Ignores M D E (A ∪ (T ∪ K)))))
    (x w : ∀ j, V j) :
    (∑ z ∈ off E w, cond M.joint E (T ∪ K) z *
        cond M.joint A (E ∪ (T ∪ K)) (fixT T x z) *
        cond M.joint D (E ∪ (A ∪ (T ∪ K))) z) =
      cond M.joint A (T ∪ K) (fixT T x w) *
        cond M.joint D (A ∪ (T ∪ K)) w := by
  obtain ⟨het,hea,hek,hed⟩ := by simpa only [disjoint_union_right] using he
  have heK := disjoint_union_right.mpr ⟨het,hek⟩
  have heAK := disjoint_union_right.mpr ⟨hea,heK⟩
  rcases hi with ha|⟨ht,hd⟩
  · have hf := flipCI M ha
    have et (z) : cond M.joint E (T ∪ K) z = cond M.joint E (A ∪ (T ∪ K)) z :=
      (hf z).symm
    have eq (z) (hz : z ∈ off E w) :
        cond M.joint E (T ∪ K) z * cond M.joint A (E ∪ (T ∪ K)) (fixT T x z) *
          cond M.joint D (E ∪ (A ∪ (T ∪ K))) z =
        cond M.joint A (T ∪ K) (fixT T x w) *
          (cond M.joint E (A ∪ (T ∪ K)) z * cond M.joint D (E ∪ (A ∪ (T ∪ K))) z) := by
      rw [ha,co M (resetOff T x hz) hea heK,et]
      ring
    rw [sum_congr rfl eq, ← mul_sum,totalC M hed heAK]
  · have et (z) : cond M.joint E (T ∪ K) z = cond M.joint E (T ∪ K) (fixT T x z) := by
      rw [ht,ht,cr M x z het.symm htk]
    rcases hd with hTA|hd
    · have ea (z) : cond M.joint E (A ∪ (T ∪ K)) (fixT T x z) =
          cond M.joint E (A ∪ (T ∪ K)) z := by
        rw [union_left_comm A T,hTA,hTA,cr M x z het.symm (disjoint_union_right.mpr ⟨hta,htk⟩)]
      have eq (z) (hz : z ∈ off E w) :
          cond M.joint E (T ∪ K) z * cond M.joint A (E ∪ (T ∪ K)) (fixT T x z) *
            cond M.joint D (E ∪ (A ∪ (T ∪ K))) z =
          cond M.joint A (T ∪ K) (fixT T x w) *
            (cond M.joint E (A ∪ (T ∪ K)) z * cond M.joint D (E ∪ (A ∪ (T ∪ K))) z) := by
        rw [et,swapC M E A,ea,co M (resetOff T x hz) hea heK]
        ring
      rw [sum_congr rfl eq,←mul_sum,totalC M hed heAK]
    · rw [sum_congr rfl (fun z hz => by
        rw [hd,co M hz hed heAK,et]), ← sum_mul, totalReset M hea heK het]

private theorem averageADY
    (he : Disjoint E (T ∪ (Y ∪ (A ∪ (B ∪ (C ∪ D))))))
    (htk : Disjoint T (B ∪ C)) (hta : Disjoint T A)
    (hi : (Ignores M Y E (T ∪ (A ∪ (C ∪ D))) ∧
       (Ignores M A E (T ∪ (B ∪ C)) ∨
        (Ignores M E T (B ∪ C) ∧ (Ignores M E T (A ∪ (B ∪ C)) ∨ Ignores M D E (A ∪ (T ∪ (B ∪ C))))))) ∨
      (Ignores M A E (T ∪ (B ∪ C)) ∧ Ignores M E B (T ∪ (A ∪ (C ∪ D)))))
    (x w : ∀ j, V j) :
    (∑ z ∈ off E w, cond M.joint E (T ∪ (B ∪ C)) z *
      cond M.joint A (E ∪ (T ∪ (B ∪ C))) (fixT T x z) *
      cond M.joint D (E ∪ (A ∪ (T ∪ (B ∪ C)))) z *
      cond M.joint Y (E ∪ (T ∪ (A ∪ (C ∪ D)))) z) =
    cond M.joint A (T ∪ (B ∪ C)) (fixT T x w) *
      cond M.joint D (A ∪ (T ∪ (B ∪ C))) w *
      cond M.joint Y (T ∪ (A ∪ (C ∪ D))) w := by
  obtain ⟨het,hey,hea,heb,hec,hed⟩ := by simpa only [disjoint_union_right] using he
  have heK := disjoint_union_right.mpr ⟨het,disjoint_union_right.mpr ⟨heb,hec⟩⟩
  have heAK := disjoint_union_right.mpr ⟨hea,heK⟩
  have heL := disjoint_union_right.mpr ⟨het,disjoint_union_right.mpr
    ⟨hea,disjoint_union_right.mpr ⟨hec,hed⟩⟩⟩
  rcases hi with ⟨hy,hi⟩|⟨ha,hb⟩
  · rw [sum_congr rfl (fun z hz => by rw [hy,co M hz hey heL]), ← sum_mul,
      averageAD M (disjoint_union_right.mpr ⟨het,disjoint_union_right.mpr
        ⟨hea,disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨heb,hec⟩,hed⟩⟩⟩) htk hta hi]
  · have ha' := flipCI M ha
    have ey (z) : cond M.joint E (D ∪ (A ∪ (T ∪ (B ∪ C)))) z =
        cond M.joint E (T ∪ (A ∪ (C ∪ D))) z := by
      convert hb z using 2 <;> ac_rfl
    have e (z) (hz : z ∈ off E w) :
        cond M.joint E (T ∪ (B ∪ C)) z *
          cond M.joint A (E ∪ (T ∪ (B ∪ C))) (fixT T x z) *
          cond M.joint D (E ∪ (A ∪ (T ∪ (B ∪ C)))) z *
          cond M.joint Y (E ∪ (T ∪ (A ∪ (C ∪ D)))) z =
        (cond M.joint A (T ∪ (B ∪ C)) (fixT T x w) *
          cond M.joint D (A ∪ (T ∪ (B ∪ C))) w) *
        (cond M.joint E (T ∪ (A ∪ (C ∪ D))) z *
          cond M.joint Y (E ∪ (T ∪ (A ∪ (C ∪ D)))) z) := by
      rw [ha,co M (resetOff T x hz) hea heK, ← ha']
      have sw := swapC M E D (A ∪ (T ∪ (B ∪ C))) z
      calc
        _ = cond M.joint A (T ∪ (B ∪ C)) (fixT T x w) *
          (cond M.joint E (A ∪ (T ∪ (B ∪ C))) z *
            cond M.joint D (E ∪ (A ∪ (T ∪ (B ∪ C)))) z) *
          cond M.joint Y (E ∪ (T ∪ (A ∪ (C ∪ D)))) z := by ring
        _ = _ := by rw [sw,ey,co M hz hed heAK]; ring
    rw [sum_congr rfl e, ← mul_sum,totalC M hey heL]

variable {x : ∀ j, V j}

private theorem averageYReset {K L : Finset ι}
    (he : Disjoint E (T ∪ (Y ∪ (K ∪ L))))
    (hi : Ignores M Y E L ∨
      (∀ z, cond M.joint E K (fixT T x z) = cond M.joint E L z))
    (w : ∀ j, V j) :
    (∑ z ∈ off E w, cond M.joint E K (fixT T x z) * cond M.joint Y (E ∪ L) z) =
      cond M.joint Y L w := by
  obtain ⟨het,hey,hek,hel⟩ := by simpa only [disjoint_union_right] using he
  rcases hi with hi|hi
  · rw [sum_congr rfl (fun z hz => by rw [hi z,co M hz hey hel]),
      ← sum_mul,sumReset M hek het,one_mul]
  · simp only [hi]
    exact totalC M hey hel w

private theorem expandA (x z : ∀ j, V j) :
    term M T Y (E ∪ A) B C D x z =
      cond M.joint T ∅ z * cond M.joint (B ∪ C) T z *
      cond M.joint A (T ∪ (B ∪ C)) (fixT T x z) *
      cond M.joint E (A ∪ (T ∪ (B ∪ C))) (fixT T x z) *
      cond M.joint D (E ∪ (A ∪ (T ∪ (B ∪ C)))) z *
      cond M.joint Y (E ∪ (T ∪ (A ∪ (C ∪ D)))) z := by
  rw [term, ← obsChain M A E (T ∪ (B ∪ C))]
  simp only [union_assoc,union_left_comm,union_comm]
  ring

private theorem expandB (x z : ∀ j, V j) :
    term M T Y A (E ∪ B) C D x z =
      cond M.joint T ∅ z * cond M.joint (B ∪ C) T z *
      cond M.joint E (T ∪ (B ∪ C)) z *
      cond M.joint A (E ∪ (T ∪ (B ∪ C))) (fixT T x z) *
      cond M.joint D (E ∪ (A ∪ (T ∪ (B ∪ C)))) z *
      cond M.joint Y (T ∪ (A ∪ (C ∪ D))) z := by
  rw [term,show (E ∪ B) ∪ C = E ∪ (B ∪ C) by ac_rfl,
    ← obsChain M (B ∪ C) E T]
  simp only [union_assoc,union_left_comm,union_comm]
  ring

private theorem expandC (x z : ∀ j, V j) :
    term M T Y A B (E ∪ C) D x z =
      cond M.joint T ∅ z * cond M.joint (B ∪ C) T z *
      cond M.joint E (T ∪ (B ∪ C)) z *
      cond M.joint A (E ∪ (T ∪ (B ∪ C))) (fixT T x z) *
      cond M.joint D (E ∪ (A ∪ (T ∪ (B ∪ C)))) z *
      cond M.joint Y (E ∪ (T ∪ (A ∪ (C ∪ D)))) z := by
  rw [term,show B ∪ (E ∪ C) = E ∪ (B ∪ C) by ac_rfl,
    ← obsChain M (B ∪ C) E T]
  simp only [union_assoc,union_left_comm,union_comm]
  ring

private theorem expandD (x z : ∀ j, V j) :
    term M T Y A B C (E ∪ D) x z =
      cond M.joint T ∅ z * cond M.joint (B ∪ C) T z *
      cond M.joint A (T ∪ (B ∪ C)) (fixT T x z) *
      cond M.joint D (A ∪ (T ∪ (B ∪ C))) z *
      cond M.joint E (D ∪ (A ∪ (T ∪ (B ∪ C)))) z *
      cond M.joint Y (E ∪ (T ∪ (A ∪ (C ∪ D)))) z := by
  rw [term, ← obsChain M D E (A ∪ (T ∪ (B ∪ C)))]
  simp only [union_assoc,union_left_comm,union_comm]
  ring

private theorem localB
    (he : Disjoint E (T ∪ (Y ∪ (A ∪ (B ∪ (C ∪ D))))))
    (htk : Disjoint T (B ∪ C)) (hta : Disjoint T A)
    (hi : Ignores M A E (T ∪ (B ∪ C)) ∨
      (Ignores M E T (B ∪ C) ∧ (Ignores M E T (A ∪ (B ∪ C)) ∨ Ignores M D E (A ∪ (T ∪ (B ∪ C))))))
    (x w : ∀ j, V j) :
    (∑ z ∈ off E w, term M T Y A (E ∪ B) C D x z) = term M T Y A B C D x w := by
  obtain ⟨het,hey,hea,heb,hec,hed⟩ := by simpa only [disjoint_union_right] using he
  have e (z) (hz : z ∈ off E w) : term M T Y A (E ∪ B) C D x z =
      (cond M.joint T ∅ w * cond M.joint (B ∪ C) T w *
        cond M.joint Y (T ∪ (A ∪ (C ∪ D))) w) *
      (cond M.joint E (T ∪ (B ∪ C)) z *
        cond M.joint A (E ∪ (T ∪ (B ∪ C))) (fixT T x z) *
        cond M.joint D (E ∪ (A ∪ (T ∪ (B ∪ C)))) z) := by
    rw [expandB M,co M hz het (by simp),
      co M hz (disjoint_union_right.mpr ⟨heb,hec⟩) het,
      co M hz hey (disjoint_union_right.mpr ⟨het,disjoint_union_right.mpr
        ⟨hea,disjoint_union_right.mpr ⟨hec,hed⟩⟩⟩)]
    ring
  rw [sum_congr rfl e, ← mul_sum,averageAD M
    (disjoint_union_right.mpr ⟨het,disjoint_union_right.mpr
      ⟨hea,disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨heb,hec⟩,hed⟩⟩⟩) htk hta hi,term]
  ring

private theorem localC
    (he : Disjoint E (T ∪ (Y ∪ (A ∪ (B ∪ (C ∪ D))))))
    (htk : Disjoint T (B ∪ C)) (hta : Disjoint T A)
    (hi : (Ignores M Y E (T ∪ (A ∪ (C ∪ D))) ∧
       (Ignores M A E (T ∪ (B ∪ C)) ∨
        (Ignores M E T (B ∪ C) ∧ (Ignores M E T (A ∪ (B ∪ C)) ∨ Ignores M D E (A ∪ (T ∪ (B ∪ C))))))) ∨
      (Ignores M A E (T ∪ (B ∪ C)) ∧ Ignores M E B (T ∪ (A ∪ (C ∪ D)))))
    (x w : ∀ j, V j) :
    (∑ z ∈ off E w, term M T Y A B (E ∪ C) D x z) = term M T Y A B C D x w := by
  obtain ⟨het,hey,hea,heb,hec,hed⟩ := by simpa only [disjoint_union_right] using he
  have e (z) (hz : z ∈ off E w) : term M T Y A B (E ∪ C) D x z =
      (cond M.joint T ∅ w * cond M.joint (B ∪ C) T w) *
      (cond M.joint E (T ∪ (B ∪ C)) z *
        cond M.joint A (E ∪ (T ∪ (B ∪ C))) (fixT T x z) *
        cond M.joint D (E ∪ (A ∪ (T ∪ (B ∪ C)))) z *
        cond M.joint Y (E ∪ (T ∪ (A ∪ (C ∪ D)))) z) := by
    rw [expandC M,co M hz het (by simp),co M hz (disjoint_union_right.mpr ⟨heb,hec⟩) het]
    ring
  rw [sum_congr rfl e, ← mul_sum,averageADY M he htk hta hi,term]
  ring

private theorem localD
    (he : Disjoint E (T ∪ (Y ∪ (A ∪ (B ∪ (C ∪ D))))))
    (hi : Ignores M Y E (T ∪ (A ∪ (C ∪ D))) ∨
      Ignores M E B (T ∪ (A ∪ (C ∪ D))))
    (x w : ∀ j, V j) :
    (∑ z ∈ off E w, term M T Y A B C (E ∪ D) x z) = term M T Y A B C D x w := by
  obtain ⟨het,hey,hea,heb,hec,hed⟩ := by simpa only [disjoint_union_right] using he
  have heK := disjoint_union_right.mpr ⟨het,disjoint_union_right.mpr ⟨heb,hec⟩⟩
  have heAK := disjoint_union_right.mpr ⟨hea,heK⟩
  have heL := disjoint_union_right.mpr ⟨het,disjoint_union_right.mpr
    ⟨hea,disjoint_union_right.mpr ⟨hec,hed⟩⟩⟩
  have hi' : Ignores M Y E (T ∪ (A ∪ (C ∪ D))) ∨
      (∀ z, cond M.joint E (D ∪ (A ∪ (T ∪ (B ∪ C)))) z =
        cond M.joint E (T ∪ (A ∪ (C ∪ D))) z) := hi.imp id (fun h z => by
          convert h z using 2 <;> ac_rfl)
  have e (z) (hz : z ∈ off E w) : term M T Y A B C (E ∪ D) x z =
      (cond M.joint T ∅ w * cond M.joint (B ∪ C) T w *
        cond M.joint A (T ∪ (B ∪ C)) (fixT T x w) *
        cond M.joint D (A ∪ (T ∪ (B ∪ C))) w) *
      (cond M.joint E (D ∪ (A ∪ (T ∪ (B ∪ C)))) z *
        cond M.joint Y (E ∪ (T ∪ (A ∪ (C ∪ D)))) z) := by
    rw [expandD M,co M hz het (by simp),co M hz (disjoint_union_right.mpr ⟨heb,hec⟩) het,
      co M (resetOff T x hz) hea heK,co M hz hed heAK]
    ring
  rw [sum_congr rfl e, ← mul_sum,averageY M
    (disjoint_union_right.mpr ⟨hey,disjoint_union_right.mpr
      ⟨disjoint_union_right.mpr ⟨hed,heAK⟩,heL⟩⟩) hi',term]

private theorem localA
    (he : Disjoint E (T ∪ (Y ∪ (A ∪ (B ∪ (C ∪ D))))))
    (hD : Ignores M D E (A ∪ (T ∪ (B ∪ C))))
    (hi : Ignores M Y E (T ∪ (A ∪ (C ∪ D))) ∨
      (∀ z, cond M.joint E (A ∪ (T ∪ (B ∪ C))) (fixT T x z) =
        cond M.joint E (T ∪ (A ∪ (C ∪ D))) z))
    (w : ∀ j, V j) :
    (∑ z ∈ off E w, term M T Y (E ∪ A) B C D x z) = term M T Y A B C D x w := by
  obtain ⟨het,hey,hea,heb,hec,hed⟩ := by simpa only [disjoint_union_right] using he
  have heK := disjoint_union_right.mpr ⟨het,disjoint_union_right.mpr ⟨heb,hec⟩⟩
  have heAK := disjoint_union_right.mpr ⟨hea,heK⟩
  have heL := disjoint_union_right.mpr ⟨het,disjoint_union_right.mpr
    ⟨hea,disjoint_union_right.mpr ⟨hec,hed⟩⟩⟩
  have e (z) (hz : z ∈ off E w) : term M T Y (E ∪ A) B C D x z =
      (cond M.joint T ∅ w * cond M.joint (B ∪ C) T w *
        cond M.joint A (T ∪ (B ∪ C)) (fixT T x w) *
        cond M.joint D (A ∪ (T ∪ (B ∪ C))) w) *
      (cond M.joint E (A ∪ (T ∪ (B ∪ C))) (fixT T x z) *
        cond M.joint Y (E ∪ (T ∪ (A ∪ (C ∪ D)))) z) := by
    rw [expandA M,hD,co M hz het (by simp),co M hz (disjoint_union_right.mpr ⟨heb,hec⟩) het,
      co M (resetOff T x hz) hea heK,co M hz hed heAK]
    ring
  rw [sum_congr rfl e, ← mul_sum,averageYReset M
    (disjoint_union_right.mpr ⟨het,disjoint_union_right.mpr
      ⟨hey,disjoint_union_right.mpr ⟨heAK,heL⟩⟩⟩) hi,term]

end

section Bindings
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {R : Fin 6 → Finset (Fin n)} {t y : Fin n}

private theorem criterion (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (hc : C_3.HoldsSets G R) (M : Model G V) (x : ∀ j, V j) :
    value M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) x = M.effect t y x := by
  rw [M.effect_eq_cond hG, ← hr.treatment, ← hr.outcome]
  simp only [C_3,Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,List.toFinset_nil,
    biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty] at hc
  rcases hc with ⟨hn,hs⟩|⟨hY,hD,⟨hnB,hnC⟩,hs⟩
  · apply noEffect M dc hG
      (hn := disjoint_left.mpr fun i hi hj => hn ⟨i,hi,hj⟩) (hs := hs)
    all_goals try simp only [disjoint_union_right,disjoint_union_left]
    all_goals repeat' apply And.intro
    all_goals exact hr.disjoint _ _ (by decide)
  · have hn : Disjoint (R 0) (ancestors G (R 3 ∪ R 4)) := by
      apply disjoint_left.mpr
      intro i hi hj
      exact (mem_union.mp (ancUnion hj)).elim (fun h => hnB ⟨i,hi,h⟩) (fun h => hnC ⟨i,hi,h⟩)
    apply causalCase M dc hG (hn := hn) (hD := hD) (hY := hY) (hs := hs)
    all_goals try simp only [disjoint_union_right,disjoint_union_left]
    all_goals repeat' apply And.intro
    all_goals exact hr.disjoint _ _ (by decide)

private theorem unionMono {k : ℕ} {R : Fin k → Finset (Fin n)} {S U : Finset (Fin k)}
    (h : S ⊆ U) : S.biUnion R ⊆ U.biUnion R := by
  intro i hi
  obtain ⟨j,hj,hi⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨j,h hj,hi⟩

private theorem apartUnion {k : ℕ} {R : Fin k → Finset (Fin n)} (hr : Apart R)
    {S U : Finset (Fin k)} (h : Disjoint S U) : Disjoint (S.biUnion R) (U.biUnion R) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨a,ha,hi⟩ := mem_biUnion.mp hi
  obtain ⟨b,hb,hj⟩ := mem_biUnion.mp hj
  exact disjoint_left.mp (hr a b (fun e => disjoint_left.mp h ha (e.symm ▸ hb))) hi hj

private theorem ci7 {Q : Fin 7 → Finset (Fin n)} (hr : Apart Q)
    (dc : DoCalculus (Fin n) V) (hG : Acyclic G) (M : Model G V)
    (U S Z K : Finset (Fin 7)) (hSZ : S ⊆ Z)
    (hus : Disjoint U S) (huk : Disjoint U K) (hsk : Disjoint S K)
    (h : DSep G (U.biUnion Q) (Z.biUnion Q) (K.biUnion Q)) :
    Ignores M (U.biUnion Q) (S.biUnion Q) (K.biUnion Q) := by
  apply observe dc hG M (apartUnion hr hus) (apartUnion hr huk) (apartUnion hr hsk)
  exact dsep_restrict (fun _ => Subset.rfl) Subset.rfl (unionMono hSZ) Subset.rfl
    (union_subset_union (union_subset_union Subset.rfl (unionMono hSZ)) Subset.rfl) h

set_option maxHeartbeats 2000000 in
private theorem localRule {Q : Fin 7 → Finset (Fin n)} (hr : Apart Q)
    (dc : DoCalculus (Fin n) V) (hG : Acyclic G) (M : Model G V)
    (i : Fin 4) (hd : (D_3 i).HoldsSets G Q) (x w : ∀ j, V j) :
    (∑ z ∈ off (Q 6) w, term M (Q 0) (Q 1)
      (if i = 0 then Q 6 ∪ Q 2 else Q 2)
      (if i = 1 then Q 6 ∪ Q 3 else Q 3)
      (if i = 2 then Q 6 ∪ Q 4 else Q 4)
      (if i = 3 then Q 6 ∪ Q 5 else Q 5) x z) =
      term M (Q 0) (Q 1) (Q 2) (Q 3) (Q 4) (Q 5) x w := by
  have he : Disjoint (Q 6) (Q 0 ∪ (Q 1 ∪ (Q 2 ∪ (Q 3 ∪ (Q 4 ∪ Q 5))))) := by
    simp only [disjoint_union_right]
    repeat' apply And.intro
    all_goals exact hr _ _ (by decide)
  have ht : Disjoint (Q 0) (Q 3 ∪ Q 4) :=
    disjoint_union_right.mpr ⟨hr _ _ (by decide),hr _ _ (by decide)⟩
  rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i with rfl|rfl|rfl|rfl
  · change (∑ z ∈ off (Q 6) w, term M (Q 0) (Q 1) (Q 6 ∪ Q 2) (Q 3) (Q 4) (Q 5) x z) = _
    change Crit.HoldsSets G Q ((.and (.dsep ⟨[], []⟩ [5] [6] [2, 3, 4, 0]) (.or (.dsep ⟨[], []⟩ [1] [6] [2, 4, 5, 0]) (.dsep ⟨[], []⟩ [6] [0, 3, 5] [2, 4])))) at hd
    simp only [Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty] at hd
    obtain ⟨hD,hY⟩ := hd
    have eD := ci7 hr dc hG M {5} {6} {6} {2,0,3,4} (by decide) (by decide) (by decide) (by decide)
      (by simpa only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] using hD)
    simp only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] at eD
    apply localA M he (by simpa only [union_assoc,union_left_comm,union_comm] using eD) (w := w)
    rcases hY with hY|hE
    · apply Or.inl
      have eY := ci7 hr dc hG M {1} {6} {6} {0,2,4,5} (by decide) (by decide) (by decide) (by decide)
        (by simpa only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] using hY)
      simp only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] at eY
      simpa only [union_assoc,union_left_comm,union_comm] using eY
    · apply Or.inr
      have eTB := ci7 hr dc hG M {6} {0,3} {0,3,5} {2,4} (by decide) (by decide) (by decide) (by decide)
        (by simpa only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] using hE)
      simp only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] at eTB
      have eTD := ci7 hr dc hG M {6} {0,5} {0,3,5} {2,4} (by decide) (by decide) (by decide) (by decide)
        (by simpa only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] using hE)
      simp only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] at eTD
      have eq1 (z : ∀ j, V j) : cond M.joint (Q 6) (Q 2 ∪ (Q 0 ∪ (Q 3 ∪ Q 4))) z =
          cond M.joint (Q 6) (Q 2 ∪ Q 4) z := by
        simpa only [Ignores,union_assoc,union_left_comm,union_comm] using eTB z
      have eq2 (z : ∀ j, V j) : cond M.joint (Q 6) (Q 0 ∪ (Q 2 ∪ (Q 4 ∪ Q 5))) z =
          cond M.joint (Q 6) (Q 2 ∪ Q 4) z := by
        simpa only [Ignores,union_assoc,union_left_comm,union_comm] using eTD z
      intro z
      rw [eq1,eq2,cr M x z (hr _ _ (by decide))
        (disjoint_union_right.mpr ⟨hr _ _ (by decide),hr _ _ (by decide)⟩)]
  · change (∑ z ∈ off (Q 6) w, term M (Q 0) (Q 1) (Q 2) (Q 6 ∪ Q 3) (Q 4) (Q 5) x z) = _
    change Crit.HoldsSets G Q ((.or (.dsep ⟨[], []⟩ [2] [6] [3, 4, 0]) (.and (.dsep ⟨[], []⟩ [0] [6] [3, 4]) (.or (.dsep ⟨[], []⟩ [0] [6] [2, 3, 4]) (.dsep ⟨[], []⟩ [5] [6] [2, 3, 4, 0]))))) at hd
    simp only [Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty] at hd
    apply localB M he ht (hr _ _ (by decide)) (x := x) (w := w)
    rcases hd with hA|⟨hT,hD⟩
    · apply Or.inl
      have eA := ci7 hr dc hG M {2} {6} {6} {0,3,4} (by decide) (by decide) (by decide) (by decide)
        (by simpa only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] using hA)
      simp only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] at eA
      simpa only [union_assoc,union_left_comm,union_comm] using eA
    · apply Or.inr
      have eT := ci7 hr dc hG M {6} {0} {0} {3,4} (by decide) (by decide) (by decide) (by decide)
        (by simpa only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] using hT.symm)
      simp only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] at eT
      rcases hD with hTA|hD
      · have eTA := ci7 hr dc hG M {6} {0} {0} {2,3,4} (by decide) (by decide) (by decide) (by decide)
          (by simpa only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] using hTA.symm)
        simp only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty] at eTA
        exact ⟨(by simpa only [union_assoc,union_left_comm,union_comm] using eT),
          .inl (by simpa only [union_assoc,union_left_comm,union_comm] using eTA)⟩
      · have eD := ci7 hr dc hG M {5} {6} {6} {2,0,3,4} (by decide) (by decide) (by decide) (by decide)
          (by simpa only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] using hD)
        simp only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] at eD
        exact ⟨(by simpa only [union_assoc,union_left_comm,union_comm] using eT),
          .inr (by simpa only [union_assoc,union_left_comm,union_comm] using eD)⟩
  · change (∑ z ∈ off (Q 6) w, term M (Q 0) (Q 1) (Q 2) (Q 3) (Q 6 ∪ Q 4) (Q 5) x z) = _
    change Crit.HoldsSets G Q ((.or (.and (.dsep ⟨[], []⟩ [1] [6] [2, 4, 5, 0]) (.or (.dsep ⟨[], []⟩ [2] [6] [3, 4, 0]) (.and (.dsep ⟨[], []⟩ [0] [6] [3, 4]) (.or (.dsep ⟨[], []⟩ [0] [6] [2, 3, 4]) (.dsep ⟨[], []⟩ [5] [6] [2, 3, 4, 0]))))) (.and (.dsep ⟨[], []⟩ [6] [2] [3, 4, 0]) (.dsep ⟨[], []⟩ [6] [3] [2, 4, 5, 0])))) at hd
    simp only [Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty] at hd
    apply localC M he ht (hr _ _ (by decide)) (x := x) (w := w)
    rcases hd with ⟨hY,hAD⟩|⟨hA,hB⟩
    · apply Or.inl
      have eY := ci7 hr dc hG M {1} {6} {6} {0,2,4,5} (by decide) (by decide) (by decide) (by decide)
        (by simpa only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] using hY)
      simp only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] at eY
      refine ⟨(by simpa only [union_assoc,union_left_comm,union_comm] using eY),?_⟩
      rcases hAD with hA|⟨hT,hD⟩
      · apply Or.inl
        have eA := ci7 hr dc hG M {2} {6} {6} {0,3,4} (by decide) (by decide) (by decide) (by decide)
          (by simpa only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] using hA)
        simp only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] at eA
        simpa only [union_assoc,union_left_comm,union_comm] using eA
      · apply Or.inr
        have eT := ci7 hr dc hG M {6} {0} {0} {3,4} (by decide) (by decide) (by decide) (by decide)
          (by simpa only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] using hT.symm)
        simp only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] at eT
        rcases hD with hTA|hD
        · have eTA := ci7 hr dc hG M {6} {0} {0} {2,3,4} (by decide) (by decide) (by decide) (by decide)
            (by simpa only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] using hTA.symm)
          simp only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty] at eTA
          exact ⟨(by simpa only [union_assoc,union_left_comm,union_comm] using eT),
            .inl (by simpa only [union_assoc,union_left_comm,union_comm] using eTA)⟩
        · have eD := ci7 hr dc hG M {5} {6} {6} {2,0,3,4} (by decide) (by decide) (by decide) (by decide)
            (by simpa only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] using hD)
          simp only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] at eD
          exact ⟨(by simpa only [union_assoc,union_left_comm,union_comm] using eT),
            .inr (by simpa only [union_assoc,union_left_comm,union_comm] using eD)⟩
    · apply Or.inr
      have eA := ci7 hr dc hG M {2} {6} {6} {0,3,4} (by decide) (by decide) (by decide) (by decide)
        (by simpa only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] using hA.symm)
      simp only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] at eA
      have eB := ci7 hr dc hG M {6} {3} {3} {0,2,4,5} (by decide) (by decide) (by decide) (by decide)
        (by simpa only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] using hB)
      simp only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] at eB
      exact ⟨(by simpa only [union_assoc,union_left_comm,union_comm] using eA),(by simpa only [union_assoc,union_left_comm,union_comm] using eB)⟩
  · change (∑ z ∈ off (Q 6) w, term M (Q 0) (Q 1) (Q 2) (Q 3) (Q 4) (Q 6 ∪ Q 5) x z) = _
    change Crit.HoldsSets G Q ((.or (.dsep ⟨[], []⟩ [1] [6] [2, 4, 5, 0]) (.dsep ⟨[], []⟩ [6] [3] [2, 4, 5, 0]))) at hd
    simp only [Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty] at hd
    apply localD M he (x := x) (w := w)
    rcases hd with hY|hB
    · apply Or.inl
      have eY := ci7 hr dc hG M {1} {6} {6} {0,2,4,5} (by decide) (by decide) (by decide) (by decide)
        (by simpa only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] using hY)
      simp only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] at eY
      simpa only [union_assoc,union_left_comm,union_comm] using eY
    · apply Or.inr
      have eB := ci7 hr dc hG M {6} {3} {3} {0,2,4,5} (by decide) (by decide) (by decide) (by decide)
        (by simpa only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] using hB)
      simp only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] at eB
      simpa only [union_assoc,union_left_comm,union_comm] using eB


private theorem liftLocal {E : Finset (Fin n)}
    {T Y A B C D A' B' C' D' : Finset (Fin n)}
    (M : Model G V) (x : ∀ j, V j)
    (he : Disjoint E (D ∪ (T ∪ (A ∪ (B ∪ C)))))
    (hu : D' ∪ (T ∪ (A' ∪ (B' ∪ C'))) = E ∪ (D ∪ (T ∪ (A ∪ (B ∪ C)))))
    (h : ∀ w, (∑ z ∈ off E w, term M T Y A' B' C' D' x z) =
      term M T Y A B C D x w) :
    value M T Y A' B' C' D' x = value M T Y A B C D x := by
  rw [value,value,hu,split_sum he]
  exact sum_congr rfl fun w _ => h w

private theorem removeBinding (hr : Binding R t y) (i : Fin 4) (v : Fin n) :
    Binding (remove R i v) t y := by
  refine ⟨?_,?_,apartShrink hr.disjoint i.succ.succ {v}⟩
  · rw [remove,Function.update_of_ne
      ((by decide : ∀ j : Fin 4, (0 : Fin 6) ≠ j.succ.succ) i),hr.treatment]
  · rw [remove,Function.update_of_ne
      ((by decide : ∀ j : Fin 4, (1 : Fin 6) ≠ j.succ.succ) i),hr.outcome]

private theorem removeValue (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (i : Fin 4) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D_3 i).HoldsSets G (isolateRole R i v)) (M : Model G V) (x : ∀ j, V j) :
    value M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) x =
      value M (remove R i v 0) (remove R i v 1) (remove R i v 2)
        (remove R i v 3) (remove R i v 4) (remove R i v 5) x := by
  let Q := isolateRole R i v
  have hQ : Apart Q := apartIso (i := i) hr.disjoint (singleton_subset_iff.mpr hv)
  have loc := localRule hQ dc hG M i hd x
  have he : Disjoint {v} (remove R i v 5 ∪ (remove R i v 0 ∪
      (remove R i v 2 ∪ (remove R i v 3 ∪ remove R i v 4)))) := by
    change Disjoint (Q 6) (Q 5 ∪ (Q 0 ∪ (Q 2 ∪ (Q 3 ∪ Q 4))))
    simp only [disjoint_union_right]
    repeat' apply And.intro
    all_goals exact hQ _ _ (by decide)
  rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i with rfl|rfl|rfl|rfl
  · change value M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) x =
      value M (R 0) (R 1) (R 2 \ {v}) (R 3) (R 4) (R 5) x
    change v ∈ R 2 at hv
    change Disjoint {v} (R 5 ∪ (R 0 ∪ ((R 2 \ {v}) ∪ (R 3 ∪ R 4)))) at he
    conv_lhs => rw [← union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
    apply liftLocal M x he (by ac_rfl)
    exact loc
  · change value M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) x =
      value M (R 0) (R 1) (R 2) (R 3 \ {v}) (R 4) (R 5) x
    change v ∈ R 3 at hv
    change Disjoint {v} (R 5 ∪ (R 0 ∪ (R 2 ∪ ((R 3 \ {v}) ∪ R 4)))) at he
    conv_lhs => rw [← union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
    apply liftLocal M x he (by ac_rfl)
    exact loc
  · change value M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) x =
      value M (R 0) (R 1) (R 2) (R 3) (R 4 \ {v}) (R 5) x
    change v ∈ R 4 at hv
    change Disjoint {v} (R 5 ∪ (R 0 ∪ (R 2 ∪ (R 3 ∪ (R 4 \ {v}))))) at he
    conv_lhs => rw [← union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
    apply liftLocal M x he (by ac_rfl)
    exact loc
  · change value M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) x =
      value M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5 \ {v}) x
    change v ∈ R 5 at hv
    change Disjoint {v} ((R 5 \ {v}) ∪ (R 0 ∪ (R 2 ∪ (R 3 ∪ R 4)))) at he
    conv_lhs => rw [← union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
    apply liftLocal M x he (by ac_rfl)
    exact loc

private theorem regroupBinding {k l : ℕ} {Q : Fin (k+2) → Finset (Fin n)}
    {U : Fin (l+2) → List (Fin (k+2))} (hr : Binding Q t y)
    (h0 : U 0 = [0]) (h1 : U 1 = [1])
    (hu : ∀ i j, i ≠ j → Disjoint (U i).toFinset (U j).toFinset) :
    Binding (regroup U Q) t y := by
  refine ⟨?_,?_,?_⟩
  · simp only [regroup,h0,roleUnion,List.toFinset_cons,List.toFinset_nil,
      biUnion_insert,biUnion_empty,union_empty,hr.treatment]
  · simp only [regroup,h1,roleUnion,List.toFinset_cons,List.toFinset_nil,
      biUnion_insert,biUnion_empty,union_empty,hr.outcome]
  · intro i j hij
    apply disjoint_left.mpr
    intro v hv hj
    obtain ⟨a,ha,hv⟩ := mem_biUnion.mp hv
    obtain ⟨b,hb,hj⟩ := mem_biUnion.mp hj
    exact disjoint_left.mp (hr.disjoint a b
      (fun e => disjoint_left.mp (hu i j hij) ha (e.symm ▸ hb))) hv hj

private theorem collapsedBinding (hr : Binding R t y) :
    Binding (regroup ![[0],[1],[2],[3,4]] R) t y :=
  regroupBinding hr rfl rfl (by decide)

set_option maxHeartbeats 1000000 in
private theorem collapsedValue (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (hw : W_3_1.HoldsSets G R) (M : Model G V) (x : ∀ j, V j) :
    value M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) x =
      (Control.F.bindSets (regroup ![[0],[1],[2],[3,4]] R)).eval M.joint x := by
  let U : Fin 4 → List (Fin 6) := ![[0],[1],[2],[3,4]]
  have e0 : regroup U R 0 = R 0 := by
    change roleUnion R [0] = R 0
    simp [roleUnion]
  have e1 : regroup U R 1 = R 1 := by
    change roleUnion R [1] = R 1
    simp [roleUnion]
  have e2 : regroup U R 2 = R 2 := by
    change roleUnion R [2] = R 2
    simp [roleUnion]
  have e3 : regroup U R 3 = R 3 ∪ R 4 := by
    change roleUnion R [3,4] = R 3 ∪ R 4
    simp [roleUnion]
  change value M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) x =
    (Control.F.bindSets (regroup U R)).eval M.joint x
  rw [evalNested,e0,e1,e2,e3]
  simp only [W_3_1,Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,List.toFinset_nil,
    biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty] at hw
  apply collapse (T := R 0) (Y := R 1) (A := R 2) (B := R 3) (C := R 4) (D := R 5) M dc hG (hw := by simpa only [union_assoc,union_comm,union_left_comm] using hw)
  all_goals try simp only [disjoint_union_right,disjoint_union_left]
  all_goals repeat' apply And.intro
  all_goals exact hr.disjoint _ _ (by decide)

private theorem simpleSufficient : Formula.SetSufficient Control.F H_3_1 :=
  Control.sufficient


end Bindings
end Three

namespace Four

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B C D E K : Finset ι}

private def value (T Y A B C : Finset ι) (x : ∀ j, V j) : ℝ :=
  flat M T Y A (B ∪ C) (A ∪ C) x

private def PropK (T A D K : Finset ι) : Prop :=
  ∀ x w : ∀ j, V j, ∃ r : ℝ, ∀ z ∈ off D w,
    cond M.joint A (T ∪ (D ∪ K)) (fixT T x z) =
      r * cond M.joint A (T ∪ (D ∪ K)) z

private theorem propKEmpty (T D K : Finset ι) : PropK M T ∅ D K := by
  intro x w
  exact ⟨1, fun z _ => by rw [emptyC,emptyC,one_mul]⟩

private theorem propKGrow
    (het : Disjoint E T)
    (hd : Disjoint D (E ∪ (A ∪ (T ∪ K))))
    (ht : Disjoint T (A ∪ (D ∪ K)))
    (hi : Ignores M E T (A ∪ (D ∪ K)) ∨ Ignores M E D (A ∪ (T ∪ K)))
    (ih : PropK M T A D K) : PropK M T (E ∪ A) D K := by
  intro x w
  obtain ⟨r,hr⟩ := ih x w
  have ee : ∃ s : ℝ, ∀ z ∈ off D w,
      cond M.joint E (A ∪ (T ∪ (D ∪ K))) (fixT T x z) =
        s * cond M.joint E (A ∪ (T ∪ (D ∪ K))) z := by
    rcases hi with hi|hi
    · refine ⟨1, fun z _ => ?_⟩
      rw [union_left_comm A T,hi,hi,cr M x z het.symm
        ht,one_mul]
    · refine ⟨cond M.joint E (A ∪ (T ∪ K)) (fixT T x w) /
        cond M.joint E (A ∪ (T ∪ K)) w, fun z hz => ?_⟩
      have hdk := (disjoint_union_right.mp hd).2
      rw [show A ∪ (T ∪ (D ∪ K)) = D ∪ (A ∪ (T ∪ K)) by ac_rfl,
        hi,hi,co M (resetOff T x hz) (disjoint_union_right.mp hd).1 hdk,
        co M hz (disjoint_union_right.mp hd).1 hdk,div_mul_cancel₀ _ (nzC M _ _ _)]
  obtain ⟨s,hs⟩ := ee
  refine ⟨r*s, fun z hz => ?_⟩
  rw [←obsChain M A E,←obsChain M A E,hr z hz,hs z hz]
  ring


private theorem posteriorGrow
    (hbd : Disjoint B D) (hbe : Disjoint B E) (hbk : Disjoint B K)
    (hde : Disjoint D E) (hdk : Disjoint D K)
    (h : Ignores M D B K)
    (he : Ignores M E D (B ∪ K) ∨ Ignores M E B (D ∪ K)) :
    Ignores M D B (E ∪ K) := by
  rcases he with he|he
  · exact (extendCI M hbd hbe hbk h (flipCI M he)).1
  · exact flipCI M ((extendCI M hbd.symm hde hdk (flipCI M h) (flipCI M he)).1)

set_option maxHeartbeats 1000000 in
private theorem addD
    (hd : Disjoint D (T ∪ (Y ∪ (A ∪ (B ∪ C)))))
    (hp : PropK M T A D (B ∪ C))
    (hi : Ignores M D B (T ∪ (A ∪ C))) (x : ∀ j, V j) :
    value M T Y A (B ∪ D) C x =
      value M T Y A B (C ∪ D) x := by
  obtain ⟨hdt,hdy,hda,hdb,hdc⟩ := by simpa only [disjoint_union_right] using hd
  have hdk := disjoint_union_right.mpr ⟨hdt,disjoint_union_right.mpr
    ⟨hda,disjoint_union_right.mpr ⟨hdb,hdc⟩⟩⟩
  have hdY := disjoint_union_right.mpr ⟨hdt,disjoint_union_right.mpr ⟨hda,hdc⟩⟩
  have eu : T ∪ (A ∪ ((B ∪ D) ∪ C)) = D ∪ (T ∪ (A ∪ (B ∪ C))) := by ac_rfl
  have ev : T ∪ (A ∪ (B ∪ (C ∪ D))) = D ∪ (T ∪ (A ∪ (B ∪ C))) := by ac_rfl
  rw [value,value,flat,flat,eu,ev,split_sum hdk,split_sum hdk]
  refine sum_congr rfl fun w _ => ?_
  obtain ⟨r,hr⟩ := hp x w
  have eA (z) (hz : z ∈ off D w) :
      cond M.joint A (T ∪ ((B ∪ D) ∪ C)) (fixT T x z) =
        r * cond M.joint A (T ∪ ((B ∪ D) ∪ C)) z := by
    simpa only [union_assoc,union_comm,union_left_comm] using hr z hz
  have eA' (z) (hz : z ∈ off D w) :
      cond M.joint A (T ∪ (B ∪ (C ∪ D))) (fixT T x z) =
        r * cond M.joint A (T ∪ (B ∪ (C ∪ D))) z := by
    simpa only [union_assoc,union_comm,union_left_comm] using hr z hz
  have ew (z) : cond M.joint ((B ∪ D) ∪ C) T z *
      cond M.joint A (T ∪ ((B ∪ D) ∪ C)) z =
      cond M.joint (B ∪ C) T z * cond M.joint A (T ∪ (B ∪ C)) z *
        cond M.joint D (T ∪ (A ∪ C)) z := by
    rw [show (B ∪ D) ∪ C = D ∪ (B ∪ C) by ac_rfl,
      ←obsChain M (B ∪ C) D,union_comm (B ∪ C) T,
      show T ∪ (D ∪ (B ∪ C)) = D ∪ (T ∪ (B ∪ C)) by ac_rfl,
      mul_assoc, swapC M D A, ←mul_assoc]
    rw [show A ∪ (T ∪ (B ∪ C)) = B ∪ (T ∪ (A ∪ C)) by ac_rfl,hi]
  have ew' (z) : cond M.joint (B ∪ (C ∪ D)) T z *
      cond M.joint A (T ∪ (B ∪ (C ∪ D))) z =
      cond M.joint (B ∪ C) T z * cond M.joint A (T ∪ (B ∪ C)) z *
        cond M.joint D (T ∪ (A ∪ C)) z := by
    simpa only [union_assoc,union_comm,union_left_comm] using ew z
  have hconst (z) (hz : z ∈ off D w) :
      cond M.joint T ∅ z * r *
        (cond M.joint (B ∪ C) T z * cond M.joint A (T ∪ (B ∪ C)) z) =
      cond M.joint T ∅ w * r *
        (cond M.joint (B ∪ C) T w * cond M.joint A (T ∪ (B ∪ C)) w) := by
    rw [co M hz hdt (by simp),co M hz (disjoint_union_right.mpr ⟨hdb,hdc⟩) hdt,
      co M hz hda (disjoint_union_right.mpr ⟨hdt,disjoint_union_right.mpr ⟨hdb,hdc⟩⟩)]
  let q := cond M.joint T ∅ w * r *
    (cond M.joint (B ∪ C) T w * cond M.joint A (T ∪ (B ∪ C)) w)
  have e1 (z) (hz : z ∈ off D w) : term19 M T Y A ((B ∪ D) ∪ C) (A ∪ C) x z =
      q * (cond M.joint D (T ∪ (A ∪ C)) z * cond M.joint Y (T ∪ (A ∪ C)) w) := by
    rw [term19,eA z hz]
    calc
      _ = (cond M.joint T ∅ z * r *
        (cond M.joint ((B ∪ D) ∪ C) T z * cond M.joint A (T ∪ ((B ∪ D) ∪ C)) z)) *
          cond M.joint Y (T ∪ (A ∪ C)) z := by ring
      _ = _ := by rw [ew,←mul_assoc,hconst z hz,co M hz hdy hdY]; dsimp only [q]; ring
  have e2 (z) (hz : z ∈ off D w) : term19 M T Y A (B ∪ (C ∪ D)) (A ∪ (C ∪ D)) x z =
      q * (cond M.joint D (T ∪ (A ∪ C)) z *
        cond M.joint Y (D ∪ (T ∪ (A ∪ C))) z) := by
    rw [term19,eA' z hz]
    calc
      _ = (cond M.joint T ∅ z * r *
        (cond M.joint (B ∪ (C ∪ D)) T z * cond M.joint A (T ∪ (B ∪ (C ∪ D))) z)) *
          cond M.joint Y (T ∪ (A ∪ (C ∪ D))) z := by ring
      _ = _ := by
        rw [ew',←mul_assoc,hconst z hz]
        rw [show T ∪ (A ∪ (C ∪ D)) = D ∪ (T ∪ (A ∪ C)) by ac_rfl]
        dsimp only [q]
        ring
  rw [sum_congr rfl e1,sum_congr rfl e2,←mul_sum,←mul_sum,
    ←sum_mul,normC M hdY,one_mul,totalC M hdy hdY]


private theorem threeEmpty (T Y A B C : Finset ι) (x : ∀ j, V j) :
    value M T Y A B C x = Three.value M T Y A B C ∅ x := by
  unfold value flat Three.value
  rw [empty_union]
  refine sum_congr rfl fun z _ => ?_
  simp only [term19,Three.term,emptyC,union_empty,mul_one]
  ring

private theorem repartition
    (ht : Disjoint T (A ∪ (B ∪ (C ∪ (D ∪ (E ∪ K))))))
    (he : Ignores M E T (B ∪ C))
    (hf : Ignores M K T (A ∪ (B ∪ (C ∪ E)))) (x : ∀ j, V j) :
    Three.value M T Y (K ∪ (E ∪ A)) B C D x =
      Three.value M T Y A B (C ∪ E) (D ∪ K) x := by
  obtain ⟨hta,htb,htc,htd,hte,htf⟩ := by simpa only [disjoint_union_right] using ht
  have htbc : Disjoint T (B ∪ C) := disjoint_union_right.mpr ⟨htb,htc⟩
  have htae : Disjoint T (A ∪ (B ∪ (C ∪ E))) :=
    disjoint_union_right.mpr ⟨hta,disjoint_union_right.mpr ⟨htb,disjoint_union_right.mpr ⟨htc,hte⟩⟩⟩
  have ea (z) : cond M.joint (K ∪ (E ∪ A)) (T ∪ (B ∪ C)) (fixT T x z) =
      cond M.joint E (B ∪ C) z *
        cond M.joint A (T ∪ ((B ∪ C) ∪ E)) (fixT T x z) *
        cond M.joint K (A ∪ (T ∪ ((B ∪ C) ∪ E))) z := by
    have h1 := obsChain M E A (T ∪ (B ∪ C)) (fixT T x z)
    have h2 := obsChain M (A ∪ E) K (T ∪ (B ∪ C)) (fixT T x z)
    rw [show K ∪ (E ∪ A) = K ∪ (A ∪ E) by ac_rfl,←h2,←h1]
    rw [he,cr M x z hte htbc]
    rw [show E ∪ (T ∪ (B ∪ C)) = T ∪ ((B ∪ C) ∪ E) by ac_rfl,
      show (A ∪ E) ∪ (T ∪ (B ∪ C)) = T ∪ (A ∪ (B ∪ (C ∪ E))) by ac_rfl,
      hf,cr M x z htf htae]
    rw [show A ∪ (T ∪ ((B ∪ C) ∪ E)) = T ∪ (A ∪ (B ∪ (C ∪ E))) by ac_rfl,hf]
  have eb (z) : cond M.joint (B ∪ C) T z * cond M.joint E (B ∪ C) z =
      cond M.joint (B ∪ (C ∪ E)) T z := by
    have hh := obsChain M (B ∪ C) E T z
    rw [union_comm (B ∪ C) T,he] at hh
    simpa only [union_assoc,union_left_comm,union_comm] using hh
  unfold Three.value
  rw [show D ∪ (T ∪ ((K ∪ (E ∪ A)) ∪ (B ∪ C))) =
    (D ∪ K) ∪ (T ∪ (A ∪ (B ∪ (C ∪ E)))) by ac_rfl]
  refine sum_congr rfl fun z _ => ?_
  rw [Three.term,Three.term,ea]
  have ed (z) : cond M.joint K (A ∪ (T ∪ ((B ∪ C) ∪ E))) z *
      cond M.joint D ((K ∪ (E ∪ A)) ∪ (T ∪ (B ∪ C))) z =
      cond M.joint (D ∪ K) (A ∪ (T ∪ (B ∪ (C ∪ E)))) z := by
    convert obsChain M K D (A ∪ (T ∪ (B ∪ (C ∪ E)))) z using 2 <;> ac_rfl
  rw [show T ∪ ((K ∪ (E ∪ A)) ∪ (C ∪ D)) = T ∪ (A ∪ ((C ∪ E) ∪ (D ∪ K))) by ac_rfl]
  calc
    _ = cond M.joint T ∅ z *
      (cond M.joint (B ∪ C) T z * cond M.joint E (B ∪ C) z) *
      cond M.joint A (T ∪ ((B ∪ C) ∪ E)) (fixT T x z) *
      (cond M.joint K (A ∪ (T ∪ ((B ∪ C) ∪ E))) z *
        cond M.joint D ((K ∪ (E ∪ A)) ∪ (T ∪ (B ∪ C))) z) *
      cond M.joint Y (T ∪ (A ∪ ((C ∪ E) ∪ (D ∪ K)))) z := by ring
    _ = _ := by rw [eb,ed]; congr 3 <;> congr 2 <;> ac_rfl

end

end Four

namespace Four
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B C D E : Finset ι}

-- Moving a control into the final conditioning set. The mediator's
-- likelihood ratio is constant in E; its posterior ignores B.
set_option maxHeartbeats 1000000 in
private theorem moveControl
    (he : Disjoint E (T ∪ (Y ∪ (A ∪ (B ∪ (C ∪ D))))))
    (hp : PropK M T A E (B ∪ C))
    (hi : Ignores M E B (T ∪ (A ∪ (C ∪ D)))) (x : ∀ j, V j) :
    Three.value M T Y A (B ∪ E) C D x =
      Three.value M T Y A B (C ∪ E) D x := by
  obtain ⟨het,hey,hea,heb,hec,hed⟩ := by simpa only [disjoint_union_right] using he
  have heK := disjoint_union_right.mpr ⟨het,disjoint_union_right.mpr
    ⟨hea,disjoint_union_right.mpr ⟨heb,disjoint_union_right.mpr ⟨hec,hed⟩⟩⟩⟩
  have heL := disjoint_union_right.mpr ⟨het,disjoint_union_right.mpr
    ⟨hea,disjoint_union_right.mpr ⟨hec,hed⟩⟩⟩
  have eu : D ∪ (T ∪ (A ∪ ((B ∪ E) ∪ C))) = E ∪ (D ∪ (T ∪ (A ∪ (B ∪ C)))) := by ac_rfl
  have ev : D ∪ (T ∪ (A ∪ (B ∪ (C ∪ E)))) = E ∪ (D ∪ (T ∪ (A ∪ (B ∪ C)))) := by ac_rfl
  have heK' : Disjoint E (D ∪ (T ∪ (A ∪ (B ∪ C)))) := by
    simpa only [disjoint_union_right,and_assoc,and_comm,and_left_comm] using heK
  rw [Three.value,Three.value,eu,ev,split_sum heK',split_sum heK']
  refine sum_congr rfl fun w _ => ?_
  obtain ⟨r,hr⟩ := hp x w
  have ea (z) (hz : z ∈ off E w) :
      cond M.joint A (T ∪ ((B ∪ E) ∪ C)) (fixT T x z) =
        r * cond M.joint A (T ∪ ((B ∪ E) ∪ C)) z := by
    simpa only [union_assoc,union_comm,union_left_comm] using hr z hz
  have ea' (z) (hz : z ∈ off E w) :
      cond M.joint A (T ∪ (B ∪ (C ∪ E))) (fixT T x z) =
        r * cond M.joint A (T ∪ (B ∪ (C ∪ E))) z := by
    simpa only [union_assoc,union_comm,union_left_comm] using hr z hz
  have ew (z) : cond M.joint ((B ∪ E) ∪ C) T z *
      cond M.joint A (T ∪ ((B ∪ E) ∪ C)) z *
      cond M.joint D (A ∪ (T ∪ ((B ∪ E) ∪ C))) z =
      (cond M.joint (B ∪ C) T z * cond M.joint A (T ∪ (B ∪ C)) z *
        cond M.joint D (A ∪ (T ∪ (B ∪ C))) z) *
      cond M.joint E (T ∪ (A ∪ (C ∪ D))) z := by
    rw [show (B ∪ E) ∪ C = E ∪ (B ∪ C) by ac_rfl,
      ←obsChain M (B ∪ C) E,union_comm (B ∪ C) T,
      show T ∪ (E ∪ (B ∪ C)) = E ∪ (T ∪ (B ∪ C)) by ac_rfl,
      show A ∪ (E ∪ (T ∪ (B ∪ C))) = E ∪ (A ∪ (T ∪ (B ∪ C))) by ac_rfl]
    calc
      _ = cond M.joint (B ∪ C) T z *
          (cond M.joint E (T ∪ (B ∪ C)) z * cond M.joint A (E ∪ (T ∪ (B ∪ C))) z) *
          cond M.joint D (E ∪ (A ∪ (T ∪ (B ∪ C)))) z := by ring
      _ = cond M.joint (B ∪ C) T z * cond M.joint A (T ∪ (B ∪ C)) z *
          (cond M.joint E (A ∪ (T ∪ (B ∪ C))) z *
            cond M.joint D (E ∪ (A ∪ (T ∪ (B ∪ C)))) z) := by
        rw [swapC M E A]; ring
      _ = _ := by
        rw [swapC M E D,
          show D ∪ (A ∪ (T ∪ (B ∪ C))) = B ∪ (T ∪ (A ∪ (C ∪ D))) by ac_rfl,hi]
        ring
  have ew' (z) : cond M.joint (B ∪ (C ∪ E)) T z *
      cond M.joint A (T ∪ (B ∪ (C ∪ E))) z *
      cond M.joint D (A ∪ (T ∪ (B ∪ (C ∪ E)))) z =
      (cond M.joint (B ∪ C) T z * cond M.joint A (T ∪ (B ∪ C)) z *
        cond M.joint D (A ∪ (T ∪ (B ∪ C))) z) *
      cond M.joint E (T ∪ (A ∪ (C ∪ D))) z := by
    simpa only [union_assoc,union_comm,union_left_comm] using ew z
  let q := cond M.joint T ∅ w * r *
    (cond M.joint (B ∪ C) T w * cond M.joint A (T ∪ (B ∪ C)) w *
      cond M.joint D (A ∪ (T ∪ (B ∪ C))) w)
  have hc (z) (hz : z ∈ off E w) :
      cond M.joint T ∅ z * r *
        (cond M.joint (B ∪ C) T z * cond M.joint A (T ∪ (B ∪ C)) z *
          cond M.joint D (A ∪ (T ∪ (B ∪ C))) z) = q := by
    rw [co M hz het (by simp),co M hz (disjoint_union_right.mpr ⟨heb,hec⟩) het,
      co M hz hea (disjoint_union_right.mpr ⟨het,disjoint_union_right.mpr ⟨heb,hec⟩⟩),
      co M hz hed (disjoint_union_right.mpr ⟨hea,disjoint_union_right.mpr
        ⟨het,disjoint_union_right.mpr ⟨heb,hec⟩⟩⟩)]
  have e1 (z) (hz : z ∈ off E w) : Three.term M T Y A (B ∪ E) C D x z =
      q * (cond M.joint E (T ∪ (A ∪ (C ∪ D))) z *
        cond M.joint Y (T ∪ (A ∪ (C ∪ D))) w) := by
    rw [Three.term,ea z hz]
    calc
      _ = (cond M.joint T ∅ z * r *
        (cond M.joint ((B ∪ E) ∪ C) T z * cond M.joint A (T ∪ ((B ∪ E) ∪ C)) z *
          cond M.joint D (A ∪ (T ∪ ((B ∪ E) ∪ C))) z)) *
          cond M.joint Y (T ∪ (A ∪ (C ∪ D))) z := by ring
      _ = _ := by rw [ew,←mul_assoc,hc z hz,co M hz hey heL]; ring
  have e2 (z) (hz : z ∈ off E w) : Three.term M T Y A B (C ∪ E) D x z =
      q * (cond M.joint E (T ∪ (A ∪ (C ∪ D))) z *
        cond M.joint Y (E ∪ (T ∪ (A ∪ (C ∪ D)))) z) := by
    rw [Three.term,ea' z hz]
    calc
      _ = (cond M.joint T ∅ z * r *
        (cond M.joint (B ∪ (C ∪ E)) T z * cond M.joint A (T ∪ (B ∪ (C ∪ E))) z *
          cond M.joint D (A ∪ (T ∪ (B ∪ (C ∪ E)))) z)) *
          cond M.joint Y (T ∪ (A ∪ ((C ∪ E) ∪ D))) z := by ring
      _ = _ := by
        rw [ew',←mul_assoc,hc z hz,
          show T ∪ (A ∪ ((C ∪ E) ∪ D)) = E ∪ (T ∪ (A ∪ (C ∪ D))) by ac_rfl]
        ring
  rw [sum_congr rfl e1,sum_congr rfl e2,←mul_sum,←mul_sum,←sum_mul,
    normC M heL,one_mul,totalC M hey heL]
end

section Bindings
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 7 → Finset (Fin n)}
variable {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem ciRole {k : ℕ} {Q : Fin k → Finset (Fin n)} (hr : Apart Q)
    (dc : DoCalculus (Fin n) V) (hG : Acyclic G) (M : Model G V)
    (U Z K S K' : Finset (Fin k)) (hs : S ⊆ Z) (hk : K ⊆ K')
    (ha : U ∪ S ∪ K' ⊆ U ∪ Z ∪ K)
    (hus : Disjoint U S) (huk : Disjoint U K') (hsk : Disjoint S K')
    (h : DSep G (U.biUnion Q) (Z.biUnion Q) (K.biUnion Q)) :
    Ignores M (U.biUnion Q) (S.biUnion Q) (K'.biUnion Q) := by
  apply observe dc hG M (Three.apartUnion hr hus) (Three.apartUnion hr huk) (Three.apartUnion hr hsk)
  apply dsep_restrict (fun _ => Subset.rfl) Subset.rfl (Three.unionMono hs) (Three.unionMono hk) _ h
  simpa only [union_biUnion] using Three.unionMono (R := Q) ha

set_option maxHeartbeats 1000000 in
private theorem growA {Q : Fin 8 → Finset (Fin n)} (hq : Apart Q)
    (dc : DoCalculus (Fin n) V) (hG : Acyclic G) (M : Model G V)
    (hd : OM_3_3_1.HoldsSets G Q)
    (hi : PropK M (Q 0) (Q 2) (Q 6) (Q 3 ∪ Q 4) ∧
      Ignores M (Q 6) (Q 3) (Q 0 ∪ (Q 2 ∪ Q 4))) :
    PropK M (Q 0) (Q 7 ∪ Q 2) (Q 6) (Q 3 ∪ Q 4) ∧
      Ignores M (Q 6) (Q 3) (Q 0 ∪ ((Q 7 ∪ Q 2) ∪ Q 4)) := by
  simp only [OM_3_3_1,Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,
    List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty] at hd
  have hci : Ignores M (Q 7) (Q 6) (Q 2 ∪ (Q 0 ∪ (Q 3 ∪ Q 4))) ∨
    (Ignores M (Q 7) (Q 0) (Q 2 ∪ (Q 6 ∪ (Q 3 ∪ Q 4))) ∧
     Ignores M (Q 7) (Q 3) (Q 6 ∪ (Q 0 ∪ (Q 2 ∪ Q 4)))) := by
    rcases hd with hd|hd
    · left
      apply observe dc hG M (h := by simpa only [union_assoc,union_left_comm,union_comm] using hd)
      all_goals try simp only [disjoint_union_right,disjoint_union_left]
      all_goals repeat' apply And.intro
      all_goals exact hq _ _ (by decide)
    · right
      constructor
      · have ht := ciRole hq dc hG M {7} {3,0} {2,4,6} {0} {3,2,4,6}
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by simpa only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] using hd)
        simpa only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] using ht
      · have hb := ciRole hq dc hG M {7} {3,0} {2,4,6} {3} {0,2,4,6}
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by simpa only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] using hd)
        simpa only [biUnion_insert,singleton_biUnion,biUnion_empty,union_empty,union_assoc,union_left_comm,union_comm] using hb
  constructor
  · apply propKGrow (T := Q 0) (A := Q 2) (D := Q 6) (K := Q 3 ∪ Q 4) (E := Q 7) M (hi := hci.elim (fun h => .inr h) (fun h => .inl h.1)) (ih := hi.1)
    all_goals try simp only [disjoint_union_right,disjoint_union_left]
    all_goals repeat' apply And.intro
    all_goals exact hq _ _ (by decide)
  · rw [show Q 0 ∪ ((Q 7 ∪ Q 2) ∪ Q 4) = Q 7 ∪ (Q 0 ∪ (Q 2 ∪ Q 4)) by ac_rfl]
    apply posteriorGrow M (h := hi.2)
      (he := hci.elim (fun h => .inl (by simpa only [union_assoc,union_left_comm,union_comm] using h)) (fun h => .inr h.2))
    all_goals try simp only [disjoint_union_right,disjoint_union_left]
    all_goals repeat' apply And.intro
    all_goals exact hq _ _ (by decide)

private theorem emptiedA (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Apart R) (he : Emptied OM_3_3_1 0 n G R) (M : Model G V)
    (hw : Ignores M (R 6) (R 3) (R 0 ∪ R 4)) :
    PropK M (R 0) (R 2) (R 6) (R 3 ∪ R 4) ∧
      Ignores M (R 6) (R 3) (R 0 ∪ (R 2 ∪ R 4)) := by
  induction he with
  | done R h =>
    change R 2 = ∅ at h
    rw [h,empty_union]
    exact ⟨propKEmpty M _ _ _,hw⟩
  | step R v hv hd _ ih =>
    change v ∈ R 2 at hv
    let Q := isolateRole R 0 v
    have hq : Apart Q := apartIso (i := 0) hr (singleton_subset_iff.mpr hv)
    have hi := ih (apartShrink hr 2 {v}) hw
    change PropK M (R 0) (R 2 \ {v}) (R 6) (R 3 ∪ R 4) ∧
      Ignores M (R 6) (R 3) (R 0 ∪ ((R 2 \ {v}) ∪ R 4)) at hi
    have both := growA (Q := Q) hq dc hG M hd hi
    change PropK M (R 0) ({v} ∪ (R 2 \ {v})) (R 6) (R 3 ∪ R 4) ∧
      Ignores M (R 6) (R 3) (R 0 ∪ (({v} ∪ (R 2 \ {v})) ∪ R 4)) at both
    rw [union_sdiff_of_subset (singleton_subset_iff.mpr hv)] at both
    exact both

private theorem emptiedD (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Apart R) (he : Emptied OM_3_3_2 3 n G R) (M : Model G V)
    (hw : Ignores M (R 6) (R 3) (R 0 ∪ (R 2 ∪ R 4))) :
    Ignores M (R 6) (R 3) (R 0 ∪ (R 2 ∪ (R 4 ∪ R 5))) := by
  induction he with
  | done R h =>
    change R 5 = ∅ at h
    simpa only [h,union_empty] using hw
  | step R v hv hd _ ih =>
    change v ∈ R 5 at hv
    let Q := isolateRole R 3 v
    have hq : Apart Q := apartIso (i := 3) hr (singleton_subset_iff.mpr hv)
    have hh := ih (apartShrink hr 5 {v}) hw
    have hd' : Ignores M (Q 7) (Q 6) (Q 3 ∪ (Q 0 ∪ (Q 2 ∪ (Q 4 ∪ Q 5)))) ∨
        Ignores M (Q 7) (Q 3) (Q 6 ∪ (Q 0 ∪ (Q 2 ∪ (Q 4 ∪ Q 5)))) := by
      simp only [OM_3_3_2,Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,
        List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty] at hd
      rcases hd with hd|hd
      · left
        apply observe dc hG M (h := by simpa only [union_assoc,union_left_comm,union_comm] using hd)
        all_goals try simp only [disjoint_union_right,disjoint_union_left]
        all_goals repeat' apply And.intro
        all_goals exact hq _ _ (by decide)
      · right
        apply observe dc hG M (h := by simpa only [union_assoc,union_left_comm,union_comm] using hd)
        all_goals try simp only [disjoint_union_right,disjoint_union_left]
        all_goals repeat' apply And.intro
        all_goals exact hq _ _ (by decide)
    have hh' : Ignores M (Q 6) (Q 3) (Q 0 ∪ (Q 2 ∪ (Q 4 ∪ Q 5))) := hh
    have hp : Ignores M (Q 6) (Q 3) (Q 7 ∪ (Q 0 ∪ (Q 2 ∪ (Q 4 ∪ Q 5)))) := by
      apply posteriorGrow M (h := hh') (he := hd')
      all_goals try simp only [disjoint_union_right,disjoint_union_left]
      all_goals repeat' apply And.intro
      all_goals exact hq _ _ (by decide)
    change Ignores M (R 6) (R 3) ({v} ∪ (R 0 ∪ (R 2 ∪ (R 4 ∪ (R 5 \ {v}))))) at hp
    rw [show {v} ∪ (R 0 ∪ (R 2 ∪ (R 4 ∪ (R 5 \ {v})))) =
      R 0 ∪ (R 2 ∪ (R 4 ∪ ({v} ∪ (R 5 \ {v})))) by ac_rfl,
      union_sdiff_of_subset (singleton_subset_iff.mpr hv)] at hp
    exact hp
end Bindings
end Four

namespace Three
section Moves
variable {n : ℕ} {G : Graph (Fin n)} {R R' : Fin 6 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem regroupC (Q : Fin 7 → Finset (Fin n)) :
    regroup ![[0],[1],[2],[3],[4,6],[5]] Q = ![Q 0,Q 1,Q 2,Q 3,Q 4 ∪ Q 6,Q 5] := by
  funext i
  rcases (by decide : ∀ j : Fin 6, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5) i with
    rfl|rfl|rfl|rfl|rfl|rfl <;> simp [regroup,roleUnion]

private theorem regroupD (Q : Fin 7 → Finset (Fin n)) :
    regroup ![[0],[1],[2],[3],[4],[5,6]] Q = ![Q 0,Q 1,Q 2,Q 3,Q 4,Q 5 ∪ Q 6] := by
  funext i
  rcases (by decide : ∀ j : Fin 6, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5) i with
    rfl|rfl|rfl|rfl|rfl|rfl <;> simp [regroup,roleUnion]

set_option maxHeartbeats 2000000 in
private theorem moveValue (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (m : GraphMove 4)
    (hm : m ∈ [GraphMove.one 0 WM_3_1 ![[0],[1],[2],[3],[4,6],[5]],
      GraphMove.one 0 WM_3_2 ![[0],[1],[2],[3],[4],[5,6]],
      GraphMove.part 1 WM_3_3 [(0,OM_3_3_1),(3,OM_3_3_2)] ![[0],[1],[2],[3],[4,6],[5]]])
    (he : m n G R R') (M : Model G V) (x : ∀ j, V j) :
    Binding R' t y ∧
      value M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) x =
        value M (R' 0) (R' 1) (R' 2) (R' 3) (R' 4) (R' 5) x := by
  simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl
  · obtain ⟨v,hv,hw,rfl⟩ := he
    let Q := isolateRole R 0 v
    have hq : Binding Q t y := ⟨hr.treatment,hr.outcome,
      apartIso (i := 0) hr.disjoint (singleton_subset_iff.mpr hv)⟩
    refine ⟨regroupBinding hq rfl rfl (by decide),?_⟩
    rw [regroupC]
    change value M (Q 0) (Q 1) (R 2) (Q 3) (Q 4) (Q 5) x =
      value M (Q 0) (Q 1) (Q 2) (Q 3) (Q 4 ∪ Q 6) (Q 5) x
    have eu : Q 6 ∪ Q 2 = R 2 := union_sdiff_of_subset (singleton_subset_iff.mpr hv)
    rw [←eu]
    have hw' : Ignores M (Q 6) (Q 0) (Q 3 ∪ Q 4) := by
      apply observe dc hG M (h := by simpa only [WM_3_1,Crit.HoldsSets,Mut.graphSets,roleUnion,
        List.toFinset_cons,List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,
        bar_empty,under_empty] using hw.symm)
      all_goals try simp only [disjoint_union_right]
      all_goals repeat' apply And.intro
      all_goals exact hq.disjoint _ _ (by decide)
    have e := Four.repartition (T := Q 0) (Y := Q 1) (A := Q 2) (B := Q 3)
      (C := Q 4) (D := Q 5) (E := Q 6) (K := ∅) M
      (he := hw') (hf := fun z => by rw [emptyC,emptyC]) (x := x)
      (ht := by
        simp only [disjoint_union_right,disjoint_empty_right,and_true]
        repeat' apply And.intro
        all_goals exact hq.disjoint _ _ (by decide))
    simpa only [empty_union,union_empty] using e
  · obtain ⟨v,hv,hw,rfl⟩ := he
    let Q := isolateRole R 0 v
    have hq : Binding Q t y := ⟨hr.treatment,hr.outcome,
      apartIso (i := 0) hr.disjoint (singleton_subset_iff.mpr hv)⟩
    refine ⟨regroupBinding hq rfl rfl (by decide),?_⟩
    rw [regroupD]
    change value M (Q 0) (Q 1) (R 2) (Q 3) (Q 4) (Q 5) x =
      value M (Q 0) (Q 1) (Q 2) (Q 3) (Q 4) (Q 5 ∪ Q 6) x
    have eu : Q 6 ∪ Q 2 = R 2 := union_sdiff_of_subset (singleton_subset_iff.mpr hv)
    rw [←eu]
    have hw' : Ignores M (Q 6) (Q 0) (Q 2 ∪ (Q 3 ∪ Q 4)) := by
      apply observe dc hG M (h := by simpa only [WM_3_2,Crit.HoldsSets,Mut.graphSets,roleUnion,
        List.toFinset_cons,List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,
        bar_empty,under_empty] using hw.symm)
      all_goals try simp only [disjoint_union_right]
      all_goals repeat' apply And.intro
      all_goals exact hq.disjoint _ _ (by decide)
    have e := Four.repartition (T := Q 0) (Y := Q 1) (A := Q 2) (B := Q 3)
      (C := Q 4) (D := Q 5) (E := ∅) (K := Q 6) M
      (he := fun z => by rw [emptyC,emptyC])
      (hf := by simpa only [union_empty] using hw') (x := x)
      (ht := by
        simp only [disjoint_union_right,disjoint_empty_right,true_and]
        repeat' apply And.intro
        all_goals exact hq.disjoint _ _ (by decide))
    simpa only [empty_union,union_empty] using e
  · obtain ⟨S,hs,_,hw,he,rfl⟩ := he
    let Q := isolateSet R 1 S
    have hq : Binding Q t y := ⟨hr.treatment,hr.outcome,apartIso hr.disjoint hs⟩
    refine ⟨regroupBinding hq rfl rfl (by decide),?_⟩
    rw [regroupC]
    change value M (Q 0) (Q 1) (Q 2) (R 3) (Q 4) (Q 5) x =
      value M (Q 0) (Q 1) (Q 2) (Q 3) (Q 4 ∪ Q 6) (Q 5) x
    have eu : Q 3 ∪ Q 6 = R 3 := sdiff_union_of_subset hs
    rw [←eu]
    have hw' : Ignores M (Q 6) (Q 3) (Q 0 ∪ Q 4) := by
      apply observe dc hG M (h := by simpa only [WM_3_3,Crit.HoldsSets,Mut.graphSets,roleUnion,
        List.toFinset_cons,List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,
        bar_empty,under_empty,empty_union,union_comm] using hw)
      all_goals try simp only [disjoint_union_right]
      all_goals repeat' apply And.intro
      all_goals exact hq.disjoint _ _ (by decide)
    have heA : Emptied OM_3_3_1 0 n G Q := he (0,OM_3_3_1) (by simp)
    have heD : Emptied OM_3_3_2 3 n G Q := he (3,OM_3_3_2) (by simp)
    obtain ⟨hp,hi⟩ := Four.emptiedA dc hG hq.disjoint heA M hw'
    have hi' := Four.emptiedD dc hG hq.disjoint heD M hi
    apply Four.moveControl M (hp := hp) (hi := hi')
    simp only [disjoint_union_right]
    repeat' apply And.intro
    all_goals exact hq.disjoint _ _ (by decide)

private theorem valid (dc : DoCalculusAll) (hG : Acyclic G)
    (hr : Binding R t y) (hc : H_3 n G R) (card : Fin n → ℕ)
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    value M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) x = M.effect t y x := by
  unfold H_3 at hc
  induction hc with
  | base R hc =>
    rcases hc with hc|⟨hw,hs⟩
    · exact criterion (dc n card) hG hr hc M x
    · exact (collapsedValue (dc n card) hG hr hw M x).trans
        (simpleSufficient dc n G hG _ t y (collapsedBinding hr) hs card M x)
  | step R i v hv hd _ ih =>
    exact (removeValue (dc n card) hG hr i v hv hd M x).trans (ih (removeBinding hr i v))
  | move R R' m hm he _ ih =>
    obtain ⟨hr',eq⟩ := moveValue (dc n card) hG hr m hm he M x
    exact eq.trans (ih hr')
end Moves
end Three

section ThirdStep
variable {n : ℕ} {G : Graph (Fin n)}
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem thirdBinding (hr : Binding R t y) :
    Binding (regroup ![[0],[1],[2],[3],[],[]] R) t y :=
  Three.regroupBinding hr rfl rfl (by decide)

set_option maxHeartbeats 1000000 in
private theorem viaThird (dc : DoCalculusAll) (hG : Acyclic G)
    (hr : Binding R t y)
    (hc : H_3 n G (regroup ![[0],[1],[2],[3],[],[]] R))
    (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  have hh := Three.valid dc hG (thirdBinding hr) hc card M x
  have er : regroup ![[0],[1],[2],[3],[],[]] R = ![R 0,R 1,R 2,R 3,∅,∅] := by
    funext i
    rcases (by decide : ∀ j : Fin 6, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5) i with
      rfl|rfl|rfl|rfl|rfl|rfl <;> simp [regroup,roleUnion]
  rw [er] at hh
  change Three.value M (R 0) (R 1) (R 2) (R 3) ∅ ∅ x = _ at hh
  rw [evalMain M R (disjoint_union_right.mpr
    ⟨hr.disjoint 0 2 (by decide),hr.disjoint 0 3 (by decide)⟩)]
  have e := Four.threeEmpty M (R 0) (R 1) (R 2) (R 3) ∅ x
  simpa only [Four.value,mainVal,union_empty] using e.trans hh
end ThirdStep

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hr hc card M x
  unfold H at hc
  induction hc with
  | base R h =>
    rcases h with hc | ⟨hw,h1⟩ | ⟨_,he,h2⟩ | ⟨_,h3⟩
    · exact criterion19 (dc n card) hG hr hc M x
    · rw [sameRoles] at h1
      exact (viaSimple (dc n card) hG hr hw M x).trans
        (Simple.sufficient dc n G hG R t y hr h1 card M x)
    · rw [sameRoles] at h2
      exact (viaControl (dc n card) hG hr he M x).trans
        (Control.sufficient dc n G hG R t y hr h2 card M x)
    · exact viaThird dc hG hr h3 card M x
  | step R i v hv hd _ ih =>
    exact (removeOne (dc n card) hG hr i v hv hd M x).trans
      (ih (removeBinding hr i v))

end IdTheory.Discovered.Shape19

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape19.F IdTheory.Discovered.Shape19.H :=
  IdTheory.Discovered.Shape19.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape19.F IdTheory.Discovered.Shape19.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape19.sufficient

#print axioms IdTheory.Discovered.Shape19.sufficient
