import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia

namespace IdTheory.Discovered.Shape23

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

private theorem dsepBarOfNotAncestor (G : Graph ι) {t y : ι} (_hty : t ≠ y)
    (hna : t ∉ ancestors G {y}) : DSep (bar G {t}) {y} {t} ∅ :=
  isolate (disjoint_singleton_left.mpr hna) (by simp)
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

private theorem obsPos (D : Finset ι) (z : ∀ i, V i) : 0 < marg M.joint D z := by
  simpa only [M.doJoint_empty] using M.marg_doJoint_pos ∅ D z

private theorem effectNoConfounding (dc : DoCalculus ι V) (hG : Acyclic G)
    {t y : ι} (hty : t ≠ y) (h : DSep (under G {t}) {t} {y} ∅)
    (z : ∀ i, V i) : M.effect t y z = cond M.joint {y} {t} z := by
  rw [M.effect_eq_cond hG]
  symm
  simpa only [M.doJoint_empty, empty_union, union_empty] using
    dc.rule2 G hG M ∅ {y} {t} ∅ z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (by simp [hty.symm]) (by simp) (by simp)
      (by simpa using h.symm)

private theorem effectNoAncestor (dc : DoCalculus ι V) (hG : Acyclic G)
    {t y : ι} (hty : t ≠ y) (h : t ∉ ancestors G {y}) (z : ∀ i, V i) :
    M.effect t y z = cond M.joint {y} ∅ z := by
  rw [M.effect_eq_cond hG]
  simpa only [M.doJoint_empty, empty_union] using
    dc.rule3 G hG M ∅ {y} {t} ∅ z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (by simp [hty.symm]) (by simp) (by simp)
      (by simpa using dsepBarOfNotAncestor G hty h)

/- Summation and the probability identities for whole sets of variables. -/

private theorem sumOffUnion {A B : Finset ι} (hab : Disjoint A B)
    (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    (∑ w ∈ off (A ∪ B) x, f w) = ∑ z ∈ off A x, ∑ w ∈ off B z, f w := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert b B hb ih =>
    obtain ⟨hba, hab'⟩ := disjoint_insert_right.mp hab
    rw [union_insert, sum_off_insert (by simp [hba, hb]), ih hab']
    exact sum_congr rfl fun z _ => (sum_off_insert hb z f).symm

private theorem sumMarg {S J : Finset ι} (hsj : Disjoint S J) (x : ∀ i, V i) :
    (∑ z ∈ off S x, marg M.joint (S ∪ J) z) = marg M.joint J x := by
  induction S using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hij, hsj'⟩ := disjoint_insert_left.mp hsj
    rw [insert_union, sum_off_insert hi]
    simp_rw [sum_marg_insert M.joint (show i ∉ S ∪ J by simp [hi, hij])]
    exact ih hsj'

private theorem sumCond {S U J : Finset ι} (hsu : Disjoint S U)
    (hsj : Disjoint S J) (x : ∀ i, V i) :
    (∑ z ∈ off S x, cond M.joint (S ∪ U) J z) = cond M.joint U J x := by
  have hm (z : ∀ i, V i) (hz : z ∈ off S x) :
      marg M.joint J z = marg M.joint J x :=
    marg_congr _ _ fun i hi => (mem_filter.mp hz).2 i (disjoint_left.mp hsj.symm hi)
  unfold cond
  rw [union_assoc, ← sumMarg M (disjoint_union_right.mpr ⟨hsu, hsj⟩) x, sum_div]
  exact sum_congr rfl fun z hz => by rw [hm z hz]

private theorem chain (S U J : Finset ι) (z : ∀ i, V i) :
    cond M.joint S J z * cond M.joint U (S ∪ J) z =
      cond M.joint (S ∪ U) J z := by
  unfold cond
  rw [union_left_comm U S J, union_assoc S U J, div_mul_div_comm,
    mul_comm (marg M.joint J z), mul_div_mul_left _ _ (obsPos M _ _).ne']

private theorem obsTotal {S Y J : Finset ι} (hsy : Disjoint S Y)
    (hsj : Disjoint S J) (x : ∀ i, V i) :
    (∑ z ∈ off S x, cond M.joint S J z * cond M.joint Y (S ∪ J) z) =
      cond M.joint Y J x := by
  simp_rw [chain M]
  exact sumCond M hsy hsj x

private theorem obsNorm {S J : Finset ι} (hsj : Disjoint S J) (x : ∀ i, V i) :
    (∑ z ∈ off S x, cond M.joint S J z) = 1 := by
  have h := sumCond M (U := ∅) (by simp) hsj x
  rw [union_empty, show cond M.joint ∅ J x = 1 by
    unfold cond
    rw [empty_union, div_self (obsPos M _ _).ne']] at h
  exact h

private theorem fixedCond {S U J : Finset ι} (hus : Disjoint U S)
    (hjs : Disjoint J S) {x z : ∀ i, V i} (hz : z ∈ off S x) :
    cond M.joint U J z = cond M.joint U J x :=
  cond_congr _ _ _ fun i hi => (mem_filter.mp hz).2 i
    (disjoint_left.mp (disjoint_union_left.mpr ⟨hus, hjs⟩) hi)

private theorem dropObs (dc : DoCalculus ι V) (hG : Acyclic G)
    {U W J : Finset ι} (huw : Disjoint U W) (huj : Disjoint U J)
    (hwj : Disjoint W J) (h : DSep G U W J) (z : ∀ i, V i) :
    cond M.joint U (W ∪ J) z = cond M.joint U J z := by
  simpa only [M.doJoint_empty] using
    dc.rule1 G hG M ∅ U W J z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) huw huj hwj (by simpa using h)

private theorem dropUncond (dc : DoCalculus ι V) (hG : Acyclic G)
    {U W : Finset ι} (huw : Disjoint U W) (h : DSep G U W ∅) (z : ∀ i, V i) :
    cond M.joint U W z = cond M.joint U ∅ z := by
  simpa only [union_empty] using dropObs M dc hG huw (by simp) (by simp) h z

/-- Average over S. Either the outcome ignores S, or the weights coincide
with the conditional law of S given the remaining outcome predictors. -/
private theorem average (dc : DoCalculus ι V) (hG : Acyclic G)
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

private theorem pair_comm (T Y A B : Finset ι) (x : ∀ i, V i) :
    pair M T Y A B x = pair M T Y B A x := by
  unfold pair
  rw [union_comm A B]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem collapseInner (dc : DoCalculus ι V) (hG : Acyclic G)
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

private theorem oneRole (dc : DoCalculus ι V) (hG : Acyclic G)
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

private theorem bothRoles (dc : DoCalculus ι V) (hG : Acyclic G)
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
private theorem removePart (dc : DoCalculus ι V) (hG : Acyclic G)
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

private theorem removeLeft (dc : DoCalculus ι V) (hG : Acyclic G)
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

private theorem baseValid (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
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

private theorem stepEqual (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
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

end IdTheory.Discovered.Shape23

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape23.F IdTheory.Discovered.Shape23.H :=
  IdTheory.Discovered.Shape23.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape23.F IdTheory.Discovered.Shape23.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape23.sufficient

#print axioms IdTheory.Discovered.Shape23.sufficient
