import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape51

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) (sum_{t} P(b | a, t) P(t) P(y | b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.sum {0} (.mul (.prob 3 {0, 2}) (.mul (.prob 0 ∅) (.prob 1 {0, 3}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({A} ⊥ {B} | {T} in G) ∨ ({B} ⊥ {Y} | {T} in G))) ∨ (¬(T ∈ An(Y) in G[bar A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ({A} ⊥ {Y} | {B, T} in G))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.or (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], []⟩ [3] [1] [0])))) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.dsep ⟨[], []⟩ [2] [1] [3, 0])))))

/-- When a variable `C` may be removed, from A: (({B} ⊥ {C} | {T, A} in G) ∨ ({T} ⊥ {C} | {A} in G)); from B: (({A} ⊥ {C} | {T, B} in G) ∨ ({Y} ⊥ {C} | {T, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [0] [4] [2])), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 3]))]

/-- A step to Σ_{a, b} P(a | t) P(b | t) [Σ_{t'} P(t') P(y | a, b, t')]: ({Y} ⊥ {A} | {B, T} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [2] [3, 0])

/-- Its criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[bar T])) ∨ ((({Y} ⊥ {B} | {T, A} in G) ∨ ({B} ⊥ {T, A} | {} in G)) ∧ ({T} ⊥ {Y} | {} in G[bar T,A]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A])))) ∨ ((({Y} ⊥ {A} | {T, B} in G) ∨ ({A} ⊥ {T, B} | {} in G)) ∧ ({T} ⊥ {Y} | {} in G[bar T,B]) ∧ (({T} ⊥ {B} | {} in G) ∨ (({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[under B])))) ∨ (({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[bar T,A,B]) ∧ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({A, B} ⊥ {Y} | {T} in G[under A,B]))) ∨ (({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ ((({Y} ⊥ {B} | {T, A} in G) ∨ ({B} ⊥ {T, A} | {} in G)) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T])) ∨ ((({Y} ⊥ {A} | {T, B} in G) ∨ ({A} ⊥ {T, B} | {} in G)) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {B} in G[bar T]))). -/
def C_1 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[0], []⟩ [0] [1] [])) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.dsep ⟨[], []⟩ [3] [0, 2] [])) (.and (.dsep ⟨[0, 2], []⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] [0]))))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.dsep ⟨[], []⟩ [2] [0, 3] [])) (.and (.dsep ⟨[0, 3], []⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[], [3]⟩ [3] [1] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.and (.dsep ⟨[0, 2, 3], []⟩ [0] [1] []) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[], [2, 3]⟩ [2, 3] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.dsep ⟨[], []⟩ [3] [0, 2] [])) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))) (.and (.or (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.dsep ⟨[], []⟩ [2] [0, 3] [])) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[0], []⟩ [0] [1] [3])))))))))

/-- Its removals: (({Y} ⊥ {C} | {T, A, B} in G) ∨ ({T, B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {T, A, B} in G) ∨ ({T, A} ⊥ {C} | {B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.dsep ⟨[], []⟩ [0, 3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3]))]

/-- A step to Σ_{a, b} P(a | t) P(b | t) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_1_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: (((({Y} ⊥ {B} | {A} in G) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {B} | {} in G))) ∧ ¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({Y} ⊥ {A} | {} in G))) ∨ ((({Y} ⊥ {B} | {A} in G) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {B} | {} in G))) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G)) ∨ ((({Y} ⊥ {A} | {B} in G) ∨ (({T} ⊥ {A} | {} in G) ∧ ({B} ⊥ {A} | {} in G))) ∧ ¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {} in G))) ∨ ((({Y} ⊥ {A} | {B} in G) ∨ (({T} ⊥ {A} | {} in G) ∧ ({B} ⊥ {A} | {} in G))) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {B} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A, B} in G))). -/
def C_1_1 : Crit 4 := (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [1] [2] [])))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] []))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [3] [])))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] []))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [3]))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A} in G))); (({Y} ⊥ {C} | {A, B} in G) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({T} ⊥ {C} | {B} in G))). -/
def D_1_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2]))), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3])))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: (({T} ⊥ {C} | {} in G) ∧ ({A} ⊥ {B, C} | {T} in G)). -/
def W_1_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [0] [4] []) (.dsep ⟨[], []⟩ [2] [3, 4] [0]))

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C_1_2 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_1_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: ({T} ⊥ {C} | {B} in G). -/
def W_1_2_1 : Crit 5 := (.dsep ⟨[], []⟩ [0] [4] [3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C_1_2_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_1_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_1_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_1_2.sets
    (GraphCond.via 0 W_1_2_1 ![[0], [1], [2], [3, 4]] (C_1_2_1.pruned D_1_2_1))) D_1_2

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: (({T} ⊥ {C} | {} in G) ∧ ({B} ⊥ {A, C} | {T} in G)). -/
def W_1_3 : Crit 5 := (.and (.dsep ⟨[], []⟩ [0] [4] []) (.dsep ⟨[], []⟩ [3] [2, 4] [0]))

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C_1_3 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_1_3 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: ({T} ⊥ {C} | {B} in G). -/
def W_1_3_1 : Crit 5 := (.dsep ⟨[], []⟩ [0] [4] [3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C_1_3_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_1_3_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_1_3 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_1_3.sets
    (GraphCond.via 0 W_1_3_1 ![[0], [1], [2], [3, 4]] (C_1_3_1.pruned D_1_3_1))) D_1_3

/-- After removals, the criterion or one of the steps holds. -/
def H_1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_1.sets
    (GraphCond.or (GraphCond.viaWhole W_1_1 ![[0], [1], [2], [3]] (C_1_1.pruned D_1_1))
    (GraphCond.or (GraphCond.via 1 W_1_2 ![[0], [1], [2, 3], [4]] H_1_2)
    (GraphCond.via 0 W_1_3 ![[0], [1], [2, 3], [4]] H_1_3)))) D_1

/-- A step to Σ_{a, b} P(a | b) P(b | t) [Σ_{t'} P(t') P(y | a, b, t')]: (({B} ⊥ {T} | {A} in G) ∧ ({Y} ⊥ {A} | {B, T} in G)). -/
def W_2 : Crit 4 := (.and (.dsep ⟨[], []⟩ [3] [0] [2]) (.dsep ⟨[], []⟩ [1] [2] [3, 0]))

/-- Its criterion: (({T} ⊥ {Y} | {} in G[bar T,B]) ∧ (((({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ (({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[under B])))) ∨ (({T} ⊥ {Y} | {A, B} in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({B} ⊥ {Y} | {} in G))))). -/
def C_2 : Crit 4 := (.and (.dsep ⟨[0, 3], []⟩ [0] [1] []) (.or (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[], [3]⟩ [3] [1] [0])))) (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [3] [1] [])))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G) ∧ ({T, Y, A} ⊥ {C} | {B} in G))). -/
def D_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3]))) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.and (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [0, 1, 2] [4] [3])))))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b | t) [Σ_{t'} P(t') P(y | a, b, t')]: ({A} ⊥ {T} | {B} in G). -/
def W_2_1 : Crit 4 := (.dsep ⟨[], []⟩ [2] [0] [3])

/-- Its criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_2_1 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a} P(a | t) P(y | a): ({T} ⊥ {Y} | {A, B} in G). -/
def W_2_2 : Crit 4 := (.dsep ⟨[], []⟩ [0] [1] [2, 3])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C_2_2 : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- Its removals: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D_2_2 : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2.sets
    (GraphCond.or (GraphCond.viaWhole W_2_1 ![[0], [1], [2], [3]] (C_2_1.pruned D_2_1))
    (GraphCond.viaWhole W_2_2 ![[0], [1], [3]] (C_2_2.pruned D_2_2)))) D_2

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], []] H_1)
    (GraphCond.viaWhole W_2 ![[0], [1], [3], [2]] H_2))) D
/- Necessity of Shape51 for finite sets.

The removal induction reduces the problem to Y separated from A given B and T
at a binding with no permitted removal. StepOne contains the set proof for
Shape23, used with the second summed role empty. W_2 already implies W_1.

In Tags, the tests with auxiliary bits and the Flow lemmas adapt the argument
for SetShape45. The proof first shows that Projects implies the separation
(projectSep). It then derives Projects from validity by separating the two
treatment values (fixedRow), extracting a signed coefficient (transferT),
and testing local indicators (tensorT and projection). -/

set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

namespace StepOne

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
/- Shape23 for sets

The proof after namespace Nine starts with the removal identity and
induction on the combined cardinality of the summed roles. At the end
of this induction either W_1 holds or we can prove the fifth clause of C.

If W_1 holds, the inner average is P(y | A, B). Apply the Shape09
necessity theorem to the same binding.

Otherwise, put S = {t} ∪ A ∪ B. In the ancestors of S, link a parent
table to a child table when the parent lies outside S. The finite models
in obstruction show that the component of t cannot touch A or B, and
that W_1 must hold once the incoming arrows at t are deleted.

This component yields the separation of t from A ∪ B in G[under t].
The coloring argument in Alone.liftSep transfers the other separations
we need from G[bar t] to G. In particular, a reduced binding stays
reduced for Shape09 in G[bar t]. Its separation of A and B given t
therefore holds in G too.
-/

-- Adapted from the accepted SetShape09 proof.
namespace Nine
/-- The shape: (sum_{a, b} P(a | t) P(b | t) P(y | a, b)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 {0}) (.prob 1 {2, 3}))))
abbrev C := C_1
abbrev D := D_1
/- Let S = A ∪ B. First use the Markov property to remove one variable
at a time and reduce the problem to bindings where neither rule applies.

The copy models and the moral graph argument are adapted from the proofs
for SetShape14 and SetShape06. For the two separate factors P(A|t) and
P(B|t), we also use finite models with costs on local entries. These rule
out two ways in which information from the two roles can meet. One is a
component in the ancestors of S that touches both roles and can transmit
to Y outside S. The other is a common source of final inputs to Y.

For a reduced binding, color the ancestors of S according to whether
they reach T or feed a final input from A or B. The witness exclusions
make these alternatives disjoint. We show that every member of A and B
has its own role's color. This proves separation of A and B given T,
and marginal separation when T is upstream of no member of S. -/

set_option maxHeartbeats 1600000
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

theorem reach_mono {n : ℕ} {G H : Graph (Fin n)} (h : G.Sub H)
    {s v : Fin n} (p : Reach G s v) : Reach H s v :=
  Relation.ReflTransGen.mono (fun _ j hj => h j hj) s v p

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

section Sets

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)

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

theorem off_sub {S Z : Finset (Fin n)} {x z : ∀ j, Fin (card j)} :
    z ∈ off (S \ Z) x ↔ (∀ i ∉ S, z i = x i) ∧ (∀ i ∈ Z, z i = x i) := by
  simp only [off, mem_filter, mem_univ, true_and, mem_sdiff, not_and_or, not_not,
    or_imp, forall_and]

-- Sum away all factors outside the ancestral set. To cross-multiply the
-- conditional probabilities, interchange the X component between two
-- assignments that agree on Z. Each family of parents together with its
-- child is a clique, so the product of their two factors is preserved.
theorem globalMarkov (hG : Acyclic G)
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

noncomputable def score (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x,
    cond P A {t} z * (cond P B {t} z * cond P {y} (A ∪ B) z)

theorem eval_score {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = score P t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion,
    hr.treatment, hr.outcome, score]
  unfold off
  apply sum_congr _ (fun _ _ => rfl)
  ext
  simp only [mem_filter]

theorem sum_cond_added (P : (∀ i, Fin (card i)) → ℝ)
    (S H : Finset (Fin n)) {v : Fin n} (hv : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) :
    ∑ u, cond P (insert v S) H (Function.update x v u) = cond P S H x := by
  have he (u : Fin (card v)) : marg P H (Function.update x v u) = marg P H x :=
    marg_congr _ _ fun i hi => Function.update_of_ne (by rintro rfl; exact hh hi) _ _
  simp only [cond, insert_union, he, ← sum_div]
  rw [sum_marg_insert P (by simp [hv,hh])]

theorem chain (M : Model G (fun i => Fin (card i))) (S H : Finset (Fin n))
    (v : Fin n) (x : ∀ i, Fin (card i)) :
    cond M.joint (insert v S) H x =
      cond M.joint {v} (S ∪ H) x * cond M.joint S H x := by
  simp only [cond, ← insert_eq, insert_union]
  rw [div_mul_div_cancel₀ (positive_margin M _ x).ne']

theorem tot (M : Model G (fun i => Fin (card i))) (S H : Finset (Fin n))
    {v : Fin n} (hs : v ∉ S) (hh : v ∉ H) (x : ∀ i, Fin (card i)) :
    ∑ u, cond M.joint S (insert v H) (Function.update x v u) *
      cond M.joint {v} H (Function.update x v u) = cond M.joint S H x := by
  rw [← sum_cond_added M.joint S H hs hh x]
  apply sum_congr rfl
  intro u _
  simp only [cond, ← insert_eq, insert_union, union_insert]
  rw [div_mul_div_cancel₀ (positive_margin M _ _).ne']

theorem const_cond (P : (∀ i, Fin (card i)) → ℝ)
    {S H : Finset (Fin n)} {v : Fin n} (hs : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) (u : Fin (card v)) :
    cond P S H (Function.update x v u) = cond P S H x :=
  cond_congr _ _ _ fun i hi => Function.update_of_ne
    (fun e : i = v => (show v ∉ S ∪ H by simp [hs,hh]) (e ▸ hi)) _ _

theorem swap_score (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) :
    score P t y A B x = score P t y B A x := by
  unfold score
  rw [union_comm A B]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G {y} {v} (A ∪ B) ∨ DSep G B {v} A ∧ DSep G {t} {v} A)
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) B x = score M.joint t y A B x := by
  have vt : v ∉ ({t} : Finset (Fin n)) := by simp [ht]
  have vy : v ∉ ({y} : Finset (Fin n)) := by simp [hy]
  have vu : v ∉ A ∪ B := by simp [ha,hb]
  unfold score
  rw [insert_union,sum_off_insert vu]
  refine sum_congr rfl fun z _ => ?_
  simp only [const_cond M.joint hb vt]
  rcases hd with h|⟨u,w⟩
  · have he (x : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v (A ∪ B)) x = cond M.joint {y} (A ∪ B) x :=
      globalMarkov hG M h x
    simp only [he,const_cond M.joint vy vu,← sum_mul,sum_cond_added _ _ _ ha vt]
  · have he (x : ∀ i, Fin (card i)) :
        cond M.joint {v} (A ∪ {t}) x = cond M.joint {v} (A ∪ B) x := by
      rw [union_comm A,union_comm A]
      exact (globalMarkov hG M w.symm x).trans (globalMarkov hG M u.symm x).symm
    simp only [chain M A {t} v,he,const_cond M.joint ha vt]
    rw [← tot M {y} _ vy vu z,mul_sum,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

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

theorem removed (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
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

theorem dropA_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
    DSep G {y} {v} ((R 2 \ {v}) ∪ R 3) ∨ DSep G (R 3) {v} (R 2 \ {v}) ∧ DSep G {t} {v} (R 2 \ {v}) := by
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
  simp [D, D_1, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

theorem dropB_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
    DSep G {y} {v} ((R 3 \ {v}) ∪ R 2) ∨ DSep G (R 2) {v} (R 3 \ {v}) ∧ DSep G {t} {v} (R 3 \ {v}) := by
  have h0 : isolateRole R 1 v 0 = {t} := (removed hr 1 v).treatment
  have h1 : isolateRole R 1 v 1 = {y} := (removed hr 1 v).outcome
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, D_1, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4, union_comm]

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
    rw [swap_score,swap_score _ _ _ (R 2) (R 3 \ {v})]
    have hh := delA hG M (by simp : v ∉ R 3 \ {v}) (disjoint_left.mp hab.symm hv)
      (ne_of_mem_of_not_mem hv htb) (ne_of_mem_of_not_mem hv hyb) ((dropB_iff G hr v).mp hd) x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh

def Hard (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  ∀ v ∈ A, ¬ DSep G {y} {v} ((A \ {v}) ∪ B) ∧ ¬ (DSep G B {v} (A \ {v}) ∧ DSep G {t} {v} (A \ {v}))

def Reduced (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  Hard G t y A B ∧ Hard G t y B A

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

theorem reduce_necessary (hG : Acyclic G)
    (base : ∀ R : Fin 4 → Finset (Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y →
      Reduced G t y (R 2) (R 3) → C.HoldsSets G R)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    Crit.Pruned C D G R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply Crit.Pruned.step R i v hin hd
      refine ih _ ((size_remove i v hin).trans_eq hm) (removed hr i v) ?_ rfl
      intro card M x
      rw [← removal_preserves hG hr i v hin hd, hv card M x]
    · apply Crit.Pruned.base
      refine base R hr hv ⟨?_,?_⟩
      · intro v h
        exact not_or.mp (fun hh => rem ⟨0,v,h,(dropA_iff G hr v).mpr hh⟩)
      · intro v h
        exact not_or.mp (fun hh => rem ⟨1,v,h,(dropB_iff G hr v).mpr hh⟩)

end Sets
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
  different : ∀ i ∉ U, Reach G s i → x 0 i ≠ x 1 i
  rootMass : ∀ b, (15 / 16 : ℝ) < model.doJoint {s} (x b) (x b)
  obsMass : ∀ b, (15 / 32 : ℝ) < model.joint (x b)

theorem copyWitness {n : ℕ} (G : Graph (Fin n)) (s : Fin n)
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

theorem cond_large_of_two_points {n : ℕ} {card : Fin n → ℕ}
    (f : (∀ i, Fin (card i)) → ℝ) (hf : ∀ w, 0 ≤ f w) (hn : ∑ w, f w = 1)
    (S D : Finset (Fin n)) (z w : ∀ i, Fin (card i))
    (hz : (15 / 32 : ℝ) < f z) (hw : (15 / 32 : ℝ) < f w)
    (hout : ¬ ∀ i ∈ D, w i = z i) :
    (7 / 8 : ℝ) < cond f S D z := by
  classical
  have hD := marginal_lt_of_outside f hf hn D z w hout hw
  have hp := marg_pos hf D (show 0 < f z by linarith)
  have hSD : f z ≤ marg f (S ∪ D) z := by
    unfold marg
    exact Finset.single_le_sum (fun v _ => hf v) (by simp)
  rw [cond, lt_div_iff₀ hp]
  linarith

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

section Obstacles
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B S : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

def Works (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  ∀ (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)),
    score M.joint t y A B x = M.effect t y x

theorem Works.flip (h : Works G t y A B) : Works G t y B A :=
  fun c M x => (swap_score _ _ _ _ _ _).trans (h c M x)

theorem Works.sub (h : Works G t y A B) {J : Graph (Fin n)} (s : J.Sub G) :
    Works J t y A B := fun c M x => h c (M.lift s) x

theorem score_trivial_sets (hG : Acyclic G)
    (hA : ∀ i ∈ (A ∪ B), card i = 1)
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    score M.joint t y A B x = marg M.joint {y} x := by
  have same (i : Fin n) (hi : i ∈ (A ∪ B)) (u v : Fin (card i)) : u = v :=
    (show Subsingleton (Fin (card i)) by rw [hA i hi]; infer_instance).elim _ _
  have he (S : Finset (Fin n)) (w : ∀ i, Fin (card i)) :
      marg M.joint (S ∪ (A ∪ B)) w = marg M.joint S w := by
    unfold marg
    apply sum_congr _ (fun _ _ => rfl)
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_union, or_imp, forall_and]
    exact and_iff_left ⟨fun i hi => same i (mem_union_left _ hi) _ _, fun i hi => same i (mem_union_right _ hi) _ _⟩
  have hz (w : ∀ i, Fin (card i)) : marg M.joint (A ∪ B) w = 1 := by
    simpa [marg_empty, ← M.doJoint_empty w, M.sum_doJoint hG] using he ∅ w
  have off_eq : off (A ∪ B) x = {x} := by
    ext z
    simp only [off,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro h
      funext i
      by_cases hi : i ∈ (A ∪ B)
      · exact same i hi _ _
      exact h i hi
    · rintro rfl i _
      rfl

  have one (D : Finset (Fin n)) (hd : D ⊆ A ∪ B) : cond M.joint D {t} x = 1 := by
    have e : marg M.joint (D ∪ {t}) x = marg M.joint {t} x := by
      unfold marg
      apply sum_congr _ (fun _ _ => rfl)
      ext
      simp only [mem_filter,mem_univ,true_and,mem_union,or_imp,forall_and]
      exact and_iff_right fun i hi => same i (hd hi) _ _
    rw [cond,e,div_self (positive_margin M _ _).ne']
  rw [score,off_eq,sum_singleton,one A subset_union_left,one B subset_union_right,
    one_mul,one_mul,cond,he,hz,div_one]

theorem no_directed_path_avoiding_sets (hG : Acyclic G) (hty : t ≠ y) (hta : t ∉ A ∪ B) (hya : y ∉ A ∪ B)
    (hv : Works G t y A B) :
    t ∉ ancestors (under G (A ∪ B)) {y} := by
  classical
  intro hpath
  let S := (A ∪ B)
  let H := under G S
  have hsub : H.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hH : Acyclic H := by
    obtain ⟨rank, h⟩ := hG
    exact ⟨rank, fun i j hj => h i j (hsub i hj)⟩
  obtain ⟨W⟩ := copyWitness H t S hta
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
  have hvalid0 := (hv.sub hsub card) M z
  have hvalid1 := (hv.sub hsub card) M (x 1)
  rw [score_trivial_sets hH W.oneCard] at hvalid0 hvalid1
  have e : marg M.joint {y} z = marg M.joint {y} (x 1) :=
    marg_congr _ _ (by simpa using hzy)
  change _ = M.effect t y z at hvalid0
  change _ = M.effect t y (x 1) at hvalid1

  linarith

-- After cutting the arrows out of t, no single source may feed all
-- three of t, y and a member of A ∪ B.
theorem no_common_source (hG : Acyclic G) (hty : t ≠ y)
    (hv : Works G t y A B) (s : Fin n) :
    let H := under G {t}
    ¬ (s ∈ ancestors H {t} ∧ s ∈ ancestors H (A ∪ B) ∧ s ∈ ancestors H {y}) := by
  classical
  dsimp only
  rintro ⟨ht, ha, hy⟩
  let S := (A ∪ B)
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

  have hX (D : Finset (Fin n)) : (7 / 8 : ℝ) < cond M.joint D {t} (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (W.obsMass 1) (W.obsMass 0) (fun h => hdt (h t (by simp)))
  have hY : (7 / 8 : ℝ) < cond M.joint {y} S (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (W.obsMass 1) (W.obsMass 0) (fun h => hda (h a haA))
  have hformula : (9 / 16 : ℝ) < score M.joint t y A B (x 1) := by
    unfold score
    have nn (X D : Finset (Fin n)) (w : ∀ i, Fin (card i)) : 0 ≤ cond M.joint X D w :=
      div_nonneg (sum_nonneg fun v _ => hf v) (sum_nonneg fun v _ => hf v)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (a := x 1) (f := fun w =>
      cond M.joint A {t} w * (cond M.joint B {t} w * cond M.joint {y} S w))
      (fun w _ => mul_nonneg (nn _ _ w) (mul_nonneg (nn _ _ w) (nn _ _ w))) (by simp [off]))
    apply lt_of_lt_of_le (by norm_num : (9/16 : ℝ) < 7/8 * (7/8 * (7/8)))
    exact mul_le_mul (hX A).le (mul_le_mul (hX B).le hY.le (by norm_num) (nn _ _ _))
      (by norm_num) (nn _ _ _)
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
  have hvalid := (hv.sub hsub card) M (x 1)
  change _ = M.effect t y (x 1) at hvalid
  linarith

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

theorem reach_cut_last {Z : Finset (Fin n)} {u v : Fin n}
    (p : Reach G u v) : Reach (under G Z) u v ∨ u ∈ ancestors G Z := by
  rcases reach_under_or_through Z p with h | ⟨i,hi,hui,_⟩
  · exact Or.inl h
  · exact Or.inr ((mem_ancestors_iff_reaches _ _ _).mpr ⟨i,hi,hui⟩)

def ClosedOn (G : Graph (Fin n)) (A : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ c ∈ ancestors G A, ∀ i ∈ insert c (G c), i ∉ A →
    ∀ j ∈ insert c (G c), j ∉ A → (P i ↔ P j)
theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

-- Assign an integer cost to each local table entry. At small positive e
-- the probability of a configuration is comparable to e raised to its cost.
abbrev State (n : ℕ) := Fin n → Fin 6
abbrev Fee (n : ℕ) := Fin n → State n → Fin 6 → ℕ
def total (f : Fee n) (x : State n) := ∑ i, f i x (x i)

-- A minimizer for the conditioning event also realizes the specified
-- values of X. Thus the conditional has a positive lower bound independent
-- of e, even if the conditioning event has vanishing probability.
def Best (f : Fee n) (X Z : Finset (Fin n)) (z : State n) :=
  ∃ w : State n, (∀ i ∈ X ∪ Z, w i = z i) ∧ ∀ x, (∀ i ∈ Z, x i = z i) → total f w ≤ total f x

theorem cost_test (hv : Works G t y A B) (f : Fee n)
    (hloc : ∀ i x x', (∀ j ∈ G i, x j = x' j) → f i x = f i x')
    (hd : ∀ i x, f i x 0 = 0)
    (z : State n) (ha : Best f A {t} z) (hb : Best f B {t} z)
    (hy : Best f {y} (A ∪ B) z)
    (bad : ∀ x, x t = z t → x y = z y → (∀ i, i ≠ t → f i x (x i) = 0) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/6 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let b := L / N
  have bp : 0 < b := div_pos hl hn
  let e := min 1 ((b * (b * b)) / N / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos bp (mul_pos bp bp)) hn))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*e < b*(b*b) := by
    rw [mul_comm, ← lt_div_iff₀ hn]
    exact (min_le_right _ _).trans_lt (half_lt_self (div_pos (mul_pos bp (mul_pos bp bp)) hn))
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
  have lower (x) : e ^ total f x * L ≤ M.joint x := by
    rw [show L = ∏ _i : Fin n, (1/6 : ℝ) by simp [L],total,← prod_pow_eq_pow_sum,
      ← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => mul_nonneg (pow_nonneg ep.le _) (by norm_num)) ?_
    intro i _
    rw [← mul_div_assoc,mul_one]
    exact div_le_div₀ (pow_nonneg ep.le _) le_rfl (dp i x) (dhi i x)
  have up (P : State n → ℝ) (S : Finset (Fin n)) (c : ℝ) (cp : 0 ≤ c)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ c) : marg P S z ≤ N * c := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, c := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : State n, c := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => cp)
      _ = _ := by simp [N]
  have lo (X Z : Finset (Fin n)) (h : Best f X Z z) : b ≤ cond M.joint X Z z := by
    obtain ⟨w,hw,mn⟩ := h
    have hu : marg M.joint Z z ≤ N * e ^ total f w := by
      apply up _ _ _ (pow_nonneg ep.le _)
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
    apply up _ _ _ ep.le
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
  rw [← hv (fun _ => 6) M z,score] at u
  have nn (X Z) (w : State n) : 0 ≤ cond M.joint X Z w :=
    (div_pos (positive_margin M _ _) (positive_margin M _ _)).le
  have h := single_le_sum (s := off (A ∪ B) z) (f := fun w =>
      cond M.joint A {t} w * (cond M.joint B {t} w * cond M.joint {y} (A ∪ B) w))
    (fun w _ => mul_nonneg (nn _ _ w) (mul_nonneg (nn _ _ w) (nn _ _ w)))
    (show z ∈ _ by simp [off])
  exact (not_le_of_gt small) ((mul_le_mul (lo _ _ ha)
    (mul_le_mul (lo _ _ hb) (lo _ _ hy) bp.le (nn _ _ z))
    (mul_nonneg bp.le bp.le) (nn _ _ z)).trans (h.trans u))

-- For costs zero and one it suffices to give three configurations,
-- one for each factor. Each may have a single exceptional entry if
-- the corresponding conditioning event forces at least one exception.
theorem rare_obstruction (hty : t ≠ y) (hya : y ∉ A ∪ B)
    (hv : Works G t y A B)
    (good : Fin n → State n → Fin 6 → Prop)
    (hloc : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 0)
    (w₀ w₁ w₃ w₂ : State n)
    (h₀ : ∀ i ∈ A ∪ {t}, w₁ i = w₀ i)
    (hA : ∀ i ∈ A ∪ B, w₂ i = w₀ i)
    (hB : ∀ i ∈ B ∪ {t}, w₃ i = w₀ i)
    (p q : Fin n)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (h₃ : ∀ i, i ≠ p → good i w₃ (w₃ i))
    (h₂ : ∀ i, i ≠ q → good i w₂ (w₂ i))
    (c₁ : (good p w₁ (w₁ p) ∧ good p w₃ (w₃ p)) ∨
      ∀ x, (∀ i ∈ ({t} : Finset (Fin n)), x i = w₀ i) → (∀ i, good i x (x i)) → False)
    (c₂ : ∀ x, (∀ i ∈ A ∪ B, x i = w₀ i) → (∀ i, good i x (x i)) → False)
    (c₃ : ∀ x, x t = w₀ t → x y = w₂ y → (∀ i, i ≠ t → good i x (x i)) → False) :
    False := by
  classical
  let f : Fee n := fun i x v => if good i x v then 0 else 1
  have zr (i x) : f i x (x i) = 0 ↔ good i x (x i) := by simp [f]
  have pos (x) (h : (∀ i, good i x (x i)) → False) : 1 ≤ total f x := by
    obtain ⟨i,hi⟩ := not_forall.mp h
    have le := single_le_sum (f := fun j => f j x (x j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact le_trans (by simp [f,hi]) le
  have le (w) (j) (h : ∀ i, i ≠ j → good i w (w i)) :
      total f w = f j w (w j) := by
    unfold total
    exact sum_eq_single_of_mem j (mem_univ _) fun i _ ne => (zr _ _).mpr (h i ne)
  let z := Function.update w₀ y (w₂ y)
  have hz (i) (h : i ≠ y) : z i = w₀ i := Function.update_of_ne h _ _
  have ht : z t = w₀ t := hz _ hty
  have hy : z y = w₂ y := Function.update_self _ _ _
  have hs (i) (hi : i ∈ A ∪ B) := hz i (ne_of_mem_of_not_mem hi hya)
  have both (x) (hx : ∀ i ∈ ({t} : Finset (Fin n)), x i = z i) :
      total f w₁ ≤ total f x ∧ total f w₃ ≤ total f x := by
    rw [le _ p h₁,le _ p h₃]
    rcases c₁ with h | h
    · simp [f,h]
    · have u := pos x (h x (by simpa [ht] using hx))
      have aux (i w) : f i w (w i) ≤ 1 := by unfold f; split <;> decide
      exact ⟨(aux _ _).trans u,(aux _ _).trans u⟩
  refine cost_test hv f (fun i x x' h => by simp [f,hloc i x x' h])
    (fun i x => (ite_eq_left (hd i x))) z ⟨w₁,?_,fun x h => (both x h).1⟩
    ⟨w₃,?_,fun x h => (both x h).2⟩ ⟨w₂,?_,?_⟩ ?_
  · intro i hi
    rw [h₀ i hi]
    rcases mem_union.mp hi with e|e
    · exact (hs i (mem_union_left _ e)).symm
    · rw [mem_singleton.mp e,ht]
  · intro i hi
    rw [hB i hi]
    rcases mem_union.mp hi with e|e
    · exact (hs i (mem_union_right _ e)).symm
    · rw [mem_singleton.mp e,ht]
  · intro i hi
    rcases mem_union.mp hi with e|e
    · rw [mem_singleton.mp e,hy]
    · rw [hA i e,hs i e]
  · intro x h
    rw [le _ q h₂]
    apply le_trans _ (pos x (c₂ x fun i hi => (h i hi).trans (hs i hi)))
    unfold f; split <;> decide
  · intro x a b h
    exact c₃ x (a.trans ht) (b.trans hy) fun i hi => (zr _ _).mp (h i hi)
theorem no_color_bridge (hty : t ≠ y) (htA : t ∉ A ∪ B) (hyA : y ∉ A ∪ B)
    (hv : Works G t y A B)
    {p u : Fin n} (hp : p ∈ ancestors (under G (A ∪ B)) {t})
    (hs : p ∈ ancestors G (A ∪ B))
    (huy : Reach (under G (A ∪ B)) u y)
    (hu : ∀ P, P p → ClosedOn G (A ∪ B) P → P u) : False := by
  classical

  let S := (A ∪ B)
  let w₁ : State n := fun _ => 1
  let w₂ : State n := fun i => if i ∈ S then 1 else 2
  let fits (i : Fin n) (x w : State n) (v : Fin 6) :=
    v = w i ∧ ∀ j ∈ G i, x j = w j
  let good (i : Fin n) (x : State n) (v : Fin 6) :=
    v = 0 ∨ (i ≠ p ∧ fits i x w₁ v) ∨ (i ≠ u ∧ fits i x w₂ v)
  have h₂ (i) : w₂ i = (if i ∈ S then 1 else 2) := rfl
  have aux : ∀ i ∈ ancestors (under G S) {t}, i ∉ S := by
    apply back_prop
    · simpa [S] using htA
    exact fun _ _ _ hj => (mem_sdiff.mp hj).2
  have pa : p ∉ S := aux p hp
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
    · have e : (2 : Fin 6) = 1 := hh.symm.trans h.2.1
      contradiction
    · exact h
  apply rare_obstruction hty hyA hv good _ (fun _ _ => Or.inl rfl) w₁ w₁ w₁ w₂ (fun _ _ => rfl)
    (fun _ h => ite_eq_left h) (fun _ _ => rfl) p u
    (fun _ h => Or.inr (Or.inl ⟨h,rfl,fun _ _ => rfl⟩))
    (fun _ h => Or.inr (Or.inl ⟨h,rfl,fun _ _ => rfl⟩))
    (fun _ h => Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩))
  · right; intro x h hx

    apply noT x (hx p)
    have hs' : ∀ i ∈ ancestors (under G S) {t}, i ∉ S ∧ x i = 1 := by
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
    have nonzero : ∀ i ∈ ancestors G S, x i = 1 ∨ x i = 2 := by
      refine back_prop _ _ _ (fun i hi => Or.inl (h i hi)) ?_
      intro i hi j hj
      rcases hx i with hd | h1 | h2
      · rcases hi with hi|hi <;> rw [hd] at hi <;> contradiction
      · exact Or.inl (h1.2.2 j hj)
      · rw [h2.2.2 j hj,h₂]
        split <;> simp
    have xt : x p = 2 := (nonzero p hs).resolve_left (noT _ (hx p))
    have xp : ClosedOn G S (fun i => x i = 2) := by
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
    have step : ∀ i ∈ ancestors (under G S) {y}, i ∉ S ∧ x i = 2 := by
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

-- The families of ancestors of S are joined through shared nodes outside S.
def Shut (G : Graph (Fin n)) (S : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ c ∈ ancestors G S, ∀ j ∈ G c, j ∉ S → (P j ↔ P c)
def Link (G : Graph (Fin n)) (S : Finset (Fin n)) (u c : Fin n) :=
  ∀ P, Shut G S P → P u → P c
def Touch (G : Graph (Fin n)) (S : Finset (Fin n)) (u v : Fin n) :=
  ∃ c, Link G S u c ∧ v ∈ insert c (G c)

variable {u c v p : Fin n}

theorem Link.symm (h : Link G S u c) : Link G S c u := by
  intro P cl hc
  by_contra hn
  exact h (fun i => ¬ P i) (fun _ hl _ he ne => not_congr (cl _ hl _ he ne)) hn hc

theorem Link.edge (_hu : u ∈ ancestors G S) :
    Shut G S (Link G S u) := by
  intro i hi j hj nj
  exact ⟨fun h P cl pu => (cl _ hi _ hj nj).mp (h P cl pu),
    fun h P cl pu => (cl _ hi _ hj nj).mpr (h P cl pu)⟩

theorem Link.mem (h : Link G S u c) (hu : u ∈ ancestors G S) :
    c ∈ ancestors G S :=
  h (fun i => i ∈ ancestors G S)
    (fun _ hi _ hj _ => iff_of_true (ancestors_parent_closed _ _ hi hj) hi) hu

theorem Link.transfer (h : Link G S u p) (un : u ∉ S) (pn : p ∉ S)
    (hu : u ∈ ancestors G S) (P) (hp : P p) (cl : ClosedOn G S P) : P u := by
  let Q (c) := ∀ i ∈ insert c (G c), i ∉ S → P i
  have eq (c) (hc : c ∈ ancestors G S) (i) (hi : i ∈ insert c (G c)) (ni : i ∉ S) :
      Q c ↔ P i :=
    ⟨fun q => q i hi ni,fun e j hj nj => (cl c hc i hi ni j hj nj).mp e⟩
  have sh : Shut G S Q := fun c hc j hj nj =>
    (eq j (ancestors_parent_closed _ _ hc hj) j (mem_insert_self _ _) nj).trans
      (eq c hc j (mem_insert_of_mem hj) nj).symm
  exact h.symm Q sh ((eq p (h.mem hu) p (mem_insert_self _ _) pn).mpr hp) _ (mem_insert_self _ _) un

theorem outside {a b : Fin n} (hb : b ∉ S) (h : Reach (under G S) a b) : a ∉ S := by
  rcases h.cases_head with rfl|⟨_,e,_⟩
  · exact hb
  · exact (mem_sdiff.mp e).2

theorem no_linkT (hty : t ≠ y) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (hv : Works G t y A B) (hu : u ∈ ancestors G (A ∪ B))
    (uy : Reach (under G (A ∪ B)) u y) (l : Link G (A ∪ B) u p)
    (pt : Reach (under G (A ∪ B)) p t) : False :=
  no_color_bridge hty ht hy hv ((mem_ancestors_singleton_iff _ _ _).mpr pt) (l.mem hu)
    uy (l.transfer (outside hy uy) (outside ht pt) hu)

-- The first two configurations realize A and B separately. On the
-- joint conditioning event, every family linked to u must use the
-- same configuration. A and B require different choices.
theorem no_split (hty : t ≠ y) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (ab : Disjoint A B)
    (hv : Works G t y A B) (hu : u ∈ ancestors G (A ∪ B))
    (uy : Reach (under G (A ∪ B)) u y)
    {a b : Fin n} (ha : a ∈ A) (hb : b ∈ B)
    (la : Touch G (A ∪ B) u a) (lb : Touch G (A ∪ B) u b) : False := by
  classical
  let S := A ∪ B
  have nt : ¬ Link G S u t := fun h => no_linkT hty ht hy hv hu uy h .refl
  let w : State n := fun _ => 1
  let wa : State n := fun i => if i ∈ B then 4 else 1
  let wb : State n := fun i => if i = t ∨ i ∈ B then 1 else 2
  let wy : State n := fun i => if i ∈ S then 1 else 3
  let fits (i : Fin n) (x z : State n) (r : Fin 6) :=
    r = z i ∧ ∀ j ∈ G i, x j = z j
  let good (i : Fin n) (x : State n) (r : Fin 6) :=
    r = 0 ∨ fits i x wa r ∨ fits i x wb r ∨ (i ≠ u ∧ fits i x wy r)
  have at' (i) (hi : i ∈ A ∪ {t}) : wa i = w i := by
    apply ite_eq_right
    rcases mem_union.mp hi with h|h
    · exact disjoint_left.mp ab h
    · rw [mem_singleton.mp h]; exact fun e => ht (mem_union_right _ e)
  have bt (i) (hi : i ∈ B ∪ {t}) : wb i = w i := by
    apply ite_eq_left
    exact (mem_union.mp hi).symm.imp_left mem_singleton.mp
  apply rare_obstruction hty hy hv good _ (fun _ _ => Or.inl rfl) w wa wb wy at'
    (fun i hi => ite_eq_left hi) bt u u
    (fun _ _ => .inr (.inl ⟨rfl,fun _ _ => rfl⟩))
    (fun _ _ => .inr (.inr (.inl ⟨rfl,fun _ _ => rfl⟩)))
    (fun _ h => .inr (.inr (.inr ⟨h,rfl,fun _ _ => rfl⟩)))
    (.inl ⟨.inr (.inl ⟨rfl,fun _ _ => rfl⟩),.inr (.inr (.inl ⟨rfl,fun _ _ => rfl⟩))⟩)
  · intro x hx ok
    have nz : ∀ i ∈ ancestors G S, x i ≠ 0 := by
      refine back_prop _ _ _ (fun i hi => by rw [hx i hi]; decide) ?_
      intro i hi j hj
      rcases ok i with h|h|h|h
      · contradiction
      · rw [h.2 j hj]; unfold wa; split <;> decide
      · rw [h.2 j hj]; unfold wb; split <;> decide
      · rw [h.2.2 j hj]; unfold wy; split <;> decide
    let F (z : State n) (i : Fin n) := fits i x z (x i)
    have any (i) (hi : i ∈ ancestors G S) :
        F wa i ∨ F wb i ∨ i ≠ u ∧ F wy i := (ok i).resolve_left (nz i hi)
    have prop (i) (hi : i ∈ ancestors G S) (j) (hj : j ∈ insert i (G i))
        (nj : j ∉ S) (jt : j ≠ t) :
        (F wa i ↔ x j = 1) ∧ (F wb i ↔ x j = 2) := by
      have rd (z) (e : F z i) : x j = z j := by
        rcases mem_insert.mp hj with rfl|h
        · exact e.1
        exact e.2 j h
      have nb : j ∉ B := fun h => nj (mem_union_right _ h)
      have e1 (e : F wa i) : x j = 1 := (rd wa e).trans (ite_eq_right nb)
      have e2 (e : F wb i) : x j = 2 := (rd wb e).trans (ite_eq_right (not_or.mpr ⟨jt,nb⟩))
      have e3 (e : F wy i) : x j = 3 := (rd wy e).trans (ite_eq_right nj)
      refine ⟨⟨e1,fun h => ?_⟩,⟨e2,fun h => ?_⟩⟩
      · rcases any i hi with p|p|p
        · exact p
        · have := e2 p; omega
        · have := e3 p.2; omega
      · rcases any i hi with p|p|p
        · have := e1 p; omega
        · exact p
        · have := e3 p.2; omega
    have shut (z : State n) (r : Fin 6)
        (e : ∀ i ∈ ancestors G S, ∀ j ∈ insert i (G i), j ∉ S → j ≠ t → (F z i ↔ x j = r)) :
        Shut G S (fun i => Link G S u i ∧ F z i) := by
      intro c hc j hj nj
      have l := Link.edge (S := S) hu c hc j hj nj
      dsimp only
      rw [← l]
      apply and_congr_right
      intro h
      have jt : j ≠ t := fun he => nt (he ▸ h)
      exact (e _ (ancestors_parent_closed _ _ hc hj) _ (mem_insert_self _ _) nj jt).trans
        (e c hc j (mem_insert_of_mem hj) nj jt).symm
    have self : Link G S u u := fun _ _ h => h
    rcases any u hu with p|p|p
    · obtain ⟨c,l,e⟩ := lb
      have f := (l _ (shut wa 1 fun i hi j hj nj jt => (prop i hi j hj nj jt).1) ⟨self,p⟩).2
      have h : x b = wa b := (mem_insert.mp e).elim (fun eq => eq.symm ▸ f.1) (f.2 b)
      rw [hx _ (mem_union_right _ hb),show wa b = 4 from ite_eq_left hb] at h
      unfold w at h; contradiction
    · obtain ⟨c,l,e⟩ := la
      have f := (l _ (shut wb 2 fun i hi j hj nj jt => (prop i hi j hj nj jt).2) ⟨self,p⟩).2
      have h : x a = wb a := (mem_insert.mp e).elim (fun eq => eq.symm ▸ f.1) (f.2 a)
      have ne : a ≠ t := ne_of_mem_of_not_mem (mem_union_left B ha) ht
      rw [hx _ (mem_union_left _ ha),show wb a = 2 from
        ite_eq_right (not_or.mpr ⟨ne,disjoint_left.mp ab ha⟩)] at h
      unfold w at h; contradiction
    · exact p.1 rfl
  · intro x xt xy ok
    have col (i) (h : x i = 3) : i ≠ u ∧ fits i x wy (x i) := by
      have it : i ≠ t := by rintro rfl; rw [xt] at h; unfold w at h; contradiction
      rcases ok i it with e|e|e|e
      · rw [e] at h; contradiction
      · rw [e.1] at h; unfold wa at h; split at h <;> contradiction
      · rw [e.1] at h; unfold wb at h; split at h <;> contradiction
      exact e
    have all : ∀ i ∈ ancestors (under G S) {y}, x i = 3 := by
      apply back_prop
      · intro i hi; rw [mem_singleton.mp hi,xy]; exact ite_eq_right hy
      · intro i hi j hj
        exact ((col i hi).2.2 j (mem_sdiff.mp hj).1).trans (ite_eq_right (mem_sdiff.mp hj).2)
    exact (col u (all _ ((mem_ancestors_singleton_iff _ _ _).mpr uy))).1 rfl
  · intro i x x' h
    funext v
    have e (z : State n) : fits i x z v = fits i x' z v := by
      unfold fits
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h j hj])
    simp only [good,e]

-- A final input has a positive-length path to y with no internal node in S.
def Last (G : Graph (Fin n)) (S : Finset (Fin n)) (y a : Fin n) :=
  ∃ i, a ∈ G i ∧ Reach (under G S) i y

def code (r : Fin 3) (b : Prop) [Decidable b] : Fin 6 :=
  ⟨r.val + if b then 3 else 0, by split <;> omega⟩
def readC (v : Fin 6) : Fin 3 := ⟨v.val % 3,by omega⟩
def tag (v : Fin 6) : Prop := 3 ≤ v.val
theorem read_code (r : Fin 3) (b : Prop) [Decidable b] : readC (code r b) = r := by
  apply Fin.ext; simp only [readC,code]; split <;> omega
theorem tag_code (r : Fin 3) (b : Prop) [Decidable b] : tag (code r b) ↔ b := by
  unfold tag code; dsimp; split <;> simp_all

-- A common source cannot feed final inputs of opposite roles. The first
-- final input can also be an unobserved source that feeds A before reaching S.
-- The low coordinate transmits a nonzero color back to the source.
-- The tag at Y requires the two different colors. The surcharge n+1
-- protects the path to the first A when the source itself is tagged.
theorem no_fork (hty : t ≠ y) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (ab : Disjoint A B) (hv : Works G t y A B)
    {s a b : Fin n} (ha : a ∈ A) (hb : b ∈ B)
    (sa : Reach (under G {t}) s a) (sb : Reach (under G {t}) s b)
    (ay : Last G (A ∪ B) y a ∨
      (Reach (under G (A ∪ B)) s y ∧ Reach (under (under G {t}) (A ∪ B)) s a))
    (by' : Last G (A ∪ B) y b) : False := by
  classical
  let S := A ∪ B
  let J := under G {t}
  let R (i) := Reach J s i
  have at' : a ≠ t := ne_of_mem_of_not_mem (mem_union_left B ha) ht
  have bt : b ≠ t := ne_of_mem_of_not_mem (mem_union_right A hb) ht
  let L (i : Fin n) (q : Fin n → Fin 3) (r : Fin 3) : ℕ :=
    if i = t ∨ r = 0 then 0 else
    if (i = a ∨ i ∉ S) ∧ (∃ j ∈ J i, j ∉ S ∧ R j ∧ q j ≠ r) then n+1 else
    if (∃ j ∈ J i, R j ∧ q j ≠ r) then 1 else 0
  let cost (q : Fin n → Fin 3) := ∑ i, L i q (q i)
  let Check (i : Fin n) (x : State n) (v : Fin 6) :=
    tag v → (i = s → ¬ Last G S y a → readC v = 1) ∧
      ∀ j ∈ G i, (j ∉ S → tag (x j)) ∧ (j = b → readC (x j) = 2) ∧
        (j = a → Last G S y a → readC (x j) = 1)
  let f : Fee n := fun i x v =>
    L i (readC ∘ x) (readC v) + if Check i x v then 0 else 1
  have loc (i) (x x' : State n) (e : ∀ j ∈ G i, x j = x' j) : f i x = f i x' := by
    funext v
    have ej (j) (hj : j ∈ J i) := e j (mem_sdiff.mp hj).1
    have one : (∃ j ∈ J i, j ∉ S ∧ R j ∧ readC (x j) ≠ readC v) ↔
        ∃ j ∈ J i, j ∉ S ∧ R j ∧ readC (x' j) ≠ readC v :=
      exists_congr fun j => and_congr_right fun hj => by rw [ej j hj]
    have two : (∃ j ∈ J i, R j ∧ readC (x j) ≠ readC v) ↔
        ∃ j ∈ J i, R j ∧ readC (x' j) ≠ readC v :=
      exists_congr fun j => and_congr_right fun hj => by rw [ej j hj]
    have ee : Check i x v ↔ Check i x' v := by
      unfold Check
      apply imp_congr_right; intro _
      apply and_congr_right; intro _
      exact forall₂_congr fun j hj => by rw [e j hj]
    simp only [f,L,Function.comp_apply,one,two,ee]
  have deflt (i x) : f i x 0 = 0 := by
    have c : Check i x 0 := fun h => False.elim ((by unfold tag; decide : ¬ tag 0) h)
    simp [f,c,L,show readC 0 = 0 by rfl]
  let T := univ.filter fun q : Fin n → Fin 3 => (∀ i ∈ A, q i = 1) ∧ (∀ i ∈ B, q i = 2)
  let q₀ (i : Fin n) : Fin 3 := if i ∈ B then 2 else 1
  have qmem : q₀ ∈ T := mem_filter.mpr ⟨mem_univ _,
    fun i hi => ite_eq_right (disjoint_left.mp ab hi),fun i hi => ite_eq_left hi⟩
  obtain ⟨q,hq,mn⟩ := T.exists_min_image cost ⟨q₀,qmem⟩
  obtain ⟨qa,qb⟩ := (mem_filter.mp hq).2
  have low : cost q ≤ n := by
    apply (mn _ qmem).trans
    calc
      _ ≤ ∑ _i : Fin n, 1 := by
        apply sum_le_sum
        intro i _
        have ne : ¬ ((i = a ∨ i ∉ S) ∧ ∃ j ∈ J i, j ∉ S ∧ R j ∧ q₀ j ≠ q₀ i) := by
          rintro ⟨h,j,_,nj,_,e⟩
          have ni : i ∉ B := h.elim (fun eq => eq.symm ▸ disjoint_left.mp ab ha)
            (fun h e => h (mem_union_right _ e))
          exact e ((ite_eq_right (fun e => nj (mem_union_right A e)) : q₀ j = 1).trans
            (ite_eq_right ni).symm)
        unfold L
        rw [ite_eq_right ne]
        split_ifs <;> decide
      _ = n := by simp
  have input (h : ¬ Last G S y a) : q s = 1 := by
    have path := (ay.resolve_left h).2
    have aux {i} (p : Reach (under J S) s i) (hi : i ≠ t)
        (io : i = a ∨ i ∉ S) (qi : q i = 1) : q s = 1 := by
      induction p with
      | refl => exact qi
      | @tail j i p e ih =>
        obtain ⟨ej,nj⟩ := mem_sdiff.mp e
        refine ih (by simpa using (mem_sdiff.mp ej).2) (Or.inr nj) ?_
        by_contra hn
        have rj : R j := reach_mono (fun _ _ he => (mem_sdiff.mp he).1) p
        have big : L i q (q i) = n+1 := by
          unfold L
          rw [ite_eq_right (not_or.mpr ⟨hi,by rw [qi]; decide⟩),
            ite_eq_left ⟨io,j,ej,nj,rj,by rw [qi]; exact hn⟩]
        have le : L i q (q i) ≤ n :=
          (single_le_sum (f := fun j => L j q (q j)) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans low
        omega
    exact aux path at' (.inl rfl) (qa a ha)
  let z : State n := fun i => code (q i) (i ∉ S)
  let z' : State n := Function.update z t 0
  have zt : z' t = 0 := Function.update_self _ _ _
  have ze (i) (hi : i ≠ t) : z' i = z i := Function.update_of_ne hi _ _
  have rd (i) : readC (z i) = q i := read_code _ _
  have fit (i) : Check i z (z i) := by
    intro _
    refine ⟨?_,?_⟩
    · rintro rfl h; rw [rd]; exact input h
    · intro j _
      refine ⟨(tag_code _ _).mpr,?_,?_⟩
      · rintro rfl; rw [rd]; exact qb _ hb
      · rintro rfl _; rw [rd]; exact qa _ ha
  have opt : total f z = cost q := by
    have e : readC ∘ z = q := funext rd
    simp only [total,cost,f,e,rd,ite_eq_left (fit _),add_zero]
  have best (D : Finset (Fin n)) (sub : D ⊆ S) (r : Fin 3) (he : ∀ i ∈ D, q i = r) :
      Best f D {t} z' := by
    let x : State n := fun i => if i = t then 0 else code r False
    refine ⟨x,?_,?_⟩
    · intro i hi
      rcases mem_union.mp hi with h|h
      · have it := ne_of_mem_of_not_mem (sub h) ht
        rw [ze _ it]
        simp [x,it,z,he i h,sub h]
      · rw [mem_singleton.mp h,zt]; simp [x]
    · intro w _
      suffices total f x = 0 by rw [this]; exact Nat.zero_le _
      apply sum_eq_zero
      intro i _
      by_cases it : i = t
      · rw [show x i = 0 from ite_eq_left it,deflt]
      have ok : Check i x (x i) := by
        intro h
        rw [show x i = code r False from ite_eq_right it,tag_code] at h
        contradiction
      have ne : ¬ ∃ j ∈ J i, R j ∧ (readC ∘ x) j ≠ readC (x i) := by
        rintro ⟨j,hj,_,e⟩
        have jt : j ≠ t := by simpa using (mem_sdiff.mp hj).2
        simp [x,jt,it] at e
      have ne' : ¬ ∃ j ∈ J i, j ∉ S ∧ R j ∧ (readC ∘ x) j ≠ readC (x i) :=
        fun ⟨j,hj,_,p,h⟩ => ne ⟨j,hj,p,h⟩
      simp only [f,ite_eq_left ok,L,ite_eq_right ne,ite_eq_right (show ¬ ((i = a ∨ i ∉ S) ∧ ∃ j ∈ J i, j ∉ S ∧ R j ∧ (readC ∘ x) j ≠ readC (x i)) from fun h => ne' h.2),ite_self,add_zero]
  refine cost_test hv f loc deflt z' (best A subset_union_left 1 qa)
    (best B subset_union_right 2 qb) ⟨z,?_,?_⟩ ?_
  · intro i hi
    apply (ze i _).symm
    rcases mem_union.mp hi with h|h
    · rw [mem_singleton.mp h]; exact hty.symm
    · exact ne_of_mem_of_not_mem h ht
  · intro x hx
    have ex (i) (hi : i ∈ S) : readC (x i) = q i := by
      rw [hx i hi,ze _ (ne_of_mem_of_not_mem hi ht),rd]
    rw [opt]
    apply (mn (readC ∘ x) (mem_filter.mpr ⟨mem_univ _,fun i hi =>
      (ex i (mem_union_left _ hi)).trans (qa i hi),fun i hi =>
      (ex i (mem_union_right _ hi)).trans (qb i hi)⟩)).trans
    exact sum_le_sum fun i _ => Nat.le_add_right _ _
  · intro x xt xy ok
    have test (i) (h : tag (x i)) :
        (i = s → ¬ Last G S y a → readC (x i) = 1) ∧
        ∀ j ∈ G i, (j ∉ S → tag (x j)) ∧ (j = b → readC (x j) = 2) ∧
        (j = a → Last G S y a → readC (x j) = 1) := by
      have it : i ≠ t := by rintro rfl; rw [xt,zt] at h; exact (by unfold tag; decide : ¬ tag 0) h
      have e := ok i it
      unfold f at e
      by_cases chk : Check i x (x i)
      · exact chk h
      · simp [chk] at e
    have tagged {i} (p : Reach (under G S) i y) : tag (x i) := by
      refine Relation.ReflTransGen.head_induction_on p ?_ ?_
      · rw [xy,ze _ hty.symm]; exact (tag_code _ _).mpr hy
      · intro j k e _ ih
        exact ((test k ih).2 j (mem_sdiff.mp e).1).1 (mem_sdiff.mp e).2
    have pull {i} (p : Reach J s i) (it : i ≠ t) (r : Fin 3) (nr : r ≠ 0)
        (e : readC (x i) = r) : readC (x s) = r := by
      induction p with
      | refl => exact e
      | @tail j i p hj ih =>
        refine ih (by simpa using (mem_sdiff.mp hj).2) ?_
        by_contra hn
        have ex : ∃ j ∈ J i, R j ∧ (readC ∘ x) j ≠ readC (x i) :=
          ⟨j,hj,p,fun h => hn (h.trans e)⟩
        have z0 : L i (readC ∘ x) (readC (x i)) = 0 := (Nat.add_eq_zero_iff.mp (ok _ it)).1
        unfold L at z0
        rw [ite_eq_right (not_or.mpr ⟨it,by rw [e]; exact nr⟩),ite_eq_left ex] at z0
        split at z0 <;> omega
    have one : readC (x s) = 1 := by
      by_cases h : Last G S y a
      · obtain ⟨j,hj,p⟩ := h
        exact pull sa at' _ (by decide) (((test j (tagged p)).2 a hj).2.2 rfl ⟨j,hj,p⟩)
      · exact (test s (tagged (ay.resolve_left h).1)).1 rfl h
    obtain ⟨j,hj,p⟩ := by'
    have two := pull sb bt 2 (by decide) (((test j (tagged p)).2 b hj).2.1 rfl)
    omega

def Live (G : Graph (Fin n)) (S : Finset (Fin n)) (y u : Fin n) :=
  u ∈ ancestors G S ∧ Reach (under G S) u y

-- Failure of the first removal rule places v either on a final path
-- to Y or in a family linked to an ancestor of Y outside S.
theorem covered (hy : y ∉ S) (hv : v ∈ S)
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

theorem Hard.cover (r : Hard G t y A B) (ab : Disjoint A B)
    (hy : y ∉ A ∪ B) (hv : v ∈ A) :
    Last G (A ∪ B) y v ∨ ∃ u, Live G (A ∪ B) y u ∧ Touch G (A ∪ B) u v := by
  apply covered hy (mem_union_left _ hv)
  rw [show (A ∪ B) \ {v} = (A \ {v}) ∪ B by
    ext i; by_cases e : i = v
    · simp [e,disjoint_left.mp ab hv]
    · simp [e]]
  exact (r v hv).1

-- At a sink the linked families cannot touch the other role or T.
-- Coloring just these families gives both tests of the second rule.
theorem no_sink (hty : t ≠ y) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (ab : Disjoint A B) (hv : Works G t y A B) (r : Hard G t y A B) (ha : v ∈ A)
    (sink : ∀ c ∈ ancestors G (insert y (insert t (A ∪ B))), v ∉ G c) : False := by
  classical
  let S := A ∪ B
  let U := insert y (insert t S)
  have sub : S ⊆ U := (subset_insert _ _).trans (subset_insert _ _)
  have lift (c) (h : c ∈ ancestors G S) : c ∈ ancestors G U := by
    obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨i,sub hi,p⟩
  rcases r.cover ab hy ha with ⟨c,hc,p⟩|⟨u,⟨hu,uy⟩,tv⟩
  · exact sink c ((mem_ancestors_iff_reaches _ _ _).mpr ⟨y,mem_insert_self _ _,
      reach_mono (fun _ _ h => (mem_sdiff.mp h).1) p⟩) hc
  have lv : Link G S u v := by
    obtain ⟨c,l,e⟩ := tv
    rcases mem_insert.mp e with rfl|e
    · exact l
    exact (sink _ (lift _ (l.mem hu)) e).elim
  let P (i) := Link G S u i ∧ (i ∉ S ∨ i = v)
  have nt : ¬ P t := fun h => no_linkT hty ht hy hv hu uy h.1 .refl
  have nb (b) (hb : b ∈ B) : ¬ P b := fun h => h.2.elim
    (fun n => n (mem_union_right _ hb)) (fun e => disjoint_left.mp ab ha (e ▸ hb))
  have sep (X : Finset (Fin n)) (sx : X ⊆ insert t S) (nx : ∀ i ∈ X, ¬ P i) :
      DSep G X {v} (A \ {v}) := by
    apply DSep.symm
    refine sep_coloring P (by intro i hi; rw [mem_singleton.mp hi]; exact ⟨lv,.inr rfl⟩) nx ?_
    intro c hc i hi ni j hj nj
    have cu : c ∈ ancestors G (insert t S) := by
      obtain ⟨d,hd,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      refine (mem_ancestors_iff_reaches _ _ _).mpr ⟨d,?_,p⟩
      rcases mem_union.mp hd with e|e
      · rcases mem_union.mp e with e|e
        · rw [mem_singleton.mp e]; exact mem_insert_of_mem (mem_union_left _ ha)
        exact sx e
      exact mem_insert_of_mem (mem_union_left _ (mem_sdiff.mp e).1)
    by_cases hl : c ∈ ancestors G S
    · have iff (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A \ {v}) :
          P k ↔ Link G S u c := by
        have notb (l : Link G S u c) (h : k ∈ B) : False :=
          no_split hty ht hy ab hv hu uy ha h tv ⟨c,l,hk⟩
        rcases mem_insert.mp hk with rfl|e
        · refine ⟨And.left,fun l => ⟨l,?_⟩⟩
          by_cases a : k = v
          · exact .inr a
          exact .inl fun h => (mem_union.mp h).elim
            (fun x => nk (mem_sdiff.mpr ⟨x,by simp [a]⟩)) (notb l)
        · have ne : k ≠ v := fun g => sink _ (lift _ hl) (g ▸ e)
          refine ⟨fun h => (Link.edge hu c hl k e (h.2.resolve_right ne)).mp h.1,fun l => ?_⟩
          have ks : k ∉ S := fun h => (mem_union.mp h).elim
            (fun x => nk (mem_sdiff.mpr ⟨x,by simp [ne]⟩)) (notb l)
          exact ⟨(Link.edge hu c hl k e ks).mpr l,.inl ks⟩
      exact (iff i hi ni).trans (iff j hj nj).symm
    · have ct : Reach (under G S) c t := by
        obtain ⟨d,hd,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp cu
        rcases mem_insert.mp hd with rfl|h
        · exact (reach_cut_last p).resolve_right hl
        exact (hl ((mem_ancestors_iff_reaches _ _ _).mpr ⟨d,h,p⟩)).elim
      have neg (k) (hk : k ∈ insert c (G c)) : ¬ P k := by
        intro h
        apply no_linkT hty ht hy hv hu uy h.1
        rcases mem_insert.mp hk with rfl|e
        · exact ct
        have ne : k ≠ v := by
          intro a
          obtain ⟨d,hd,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp cu
          exact sink _ ((mem_ancestors_iff_reaches _ _ _).mpr ⟨d,mem_insert_of_mem hd,p⟩) (a ▸ e)
        exact ct.head (mem_sdiff.mpr ⟨e,h.2.resolve_right ne⟩)
      exact iff_of_false (neg i hi) (neg j hj)
  exact (r v ha).2 ⟨sep B (fun _ h => mem_insert_of_mem (mem_union_right _ h)) nb,
    sep {t} (singleton_subset_iff.mpr (mem_insert_self _ _)) (by simpa using nt)⟩

theorem ancestry (hg : Acyclic G) (hty : t ≠ y) (ht : t ∉ A ∪ B)
    (hy : y ∉ A ∪ B) (ab : Disjoint A B) (hv : Works G t y A B)
    (r : Reduced G t y A B) (h : v ∈ A ∪ B) : Reach G v t ∨ Reach G v y := by
  classical
  obtain ⟨rank,hr⟩ := hg
  let K := (A ∪ B).filter fun i => ¬ (Reach G i t ∨ Reach G i y)
  by_contra hn
  obtain ⟨a,hk,hm⟩ := K.exists_max_image rank ⟨v,mem_filter.mpr ⟨h,hn⟩⟩
  obtain ⟨ha,na⟩ := mem_filter.mp hk
  have sink (c) (hc : c ∈ ancestors G (insert y (insert t (A ∪ B)))) (e : a ∈ G c) : False := by
    obtain ⟨z,hz,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    have q : Reach G a z := p.head e
    rcases mem_insert.mp hz with rfl|hz
    · exact na (.inr q)
    rcases mem_insert.mp hz with rfl|hz
    · exact na (.inl q)
    exact (not_lt_of_ge (hm z (mem_filter.mpr ⟨hz,fun g => na (g.imp
      (fun l => q.trans l) (fun l => q.trans l))⟩))) ((hr c a e).trans_le (reach_rank hr p))
  rcases mem_union.mp ha with ha|ha
  · exact no_sink hty ht hy ab hv r.1 ha sink
  rw [union_comm A B] at ht hy sink
  exact no_sink hty ht hy ab.symm hv.flip r.2 ha sink

theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

structure Facts (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop where
  ac : Acyclic G
  ty : t ≠ y
  ht : t ∉ A ∪ B
  hy : y ∉ A ∪ B
  ab : Disjoint A B
  hv : Works G t y A B
  red : Reduced G t y A B

theorem Facts.flip (h : Facts G t y A B) : Facts G t y B A :=
  ⟨h.ac,h.ty,by rw [union_comm]; exact h.ht,by rw [union_comm]; exact h.hy,
    h.ab.symm,h.hv.flip,h.red.2,h.red.1⟩

theorem Facts.cut (h : Facts G t y A B) (p : Reach (under G (A ∪ B)) u y) :
    Reach (under G {t}) u y := by
  have e : ¬ Reach (under G (A ∪ B)) t y := fun q =>
    no_directed_path_avoiding_sets h.ac h.ty h.ht h.hy h.hv ((mem_ancestors_singleton_iff _ _ _).mpr q)
  have q := reach_under_of_no_through {t} p (fun i hi hp => e (mem_singleton.mp hi ▸ hp.2))
  exact reach_mono (fun _ _ he =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp he).1).1,(mem_sdiff.mp he).2⟩) q

def Feeds (G : Graph (Fin n)) (S : Finset (Fin n)) (t y : Fin n)
    (D : Finset (Fin n)) (i : Fin n) :=
  ∃ a ∈ D, Reach (under G {t}) i a ∧ Last G S y a

theorem Feeds.back {D : Finset (Fin n)} (h : Feeds G S t y D v)
    (p : Reach (under G {t}) u v) : Feeds G S t y D u := by
  obtain ⟨a,ha,q,l⟩ := h
  exact ⟨a,ha,p.trans q,l⟩

theorem Facts.toY (h : Facts G t y A B) {D : Finset (Fin n)} (hd : D ⊆ A ∪ B)
    (f : Feeds G (A ∪ B) t y D u) :
    u ∈ ancestors (under G {t}) (A ∪ B) ∧ Reach (under G {t}) u y := by
  obtain ⟨a,ha,p,j,e,q⟩ := f
  exact ⟨(mem_ancestors_iff_reaches _ _ _).mpr ⟨a,hd ha,p⟩,
    p.trans ((h.cut q).head (mem_sdiff.mpr ⟨e,fun g => h.ht (mem_singleton.mp g ▸ hd ha)⟩))⟩

theorem Facts.noT (h : Facts G t y A B) (hs : u ∈ ancestors (under G {t}) (A ∪ B))
    (hy : Reach (under G {t}) u y) (ht : Reach G u t) : False := by
  have jt : Reach (under G {t}) u t := by
    obtain ⟨r,hr⟩ := h.ac
    exact reach_under_of_rank hr _ ht (fun v hv => .inl (by rw [mem_singleton.mp hv]))
  exact no_common_source h.ac h.ty h.hv u
    ⟨(mem_ancestors_singleton_iff _ _ _).mpr jt,hs,(mem_ancestors_singleton_iff _ _ _).mpr hy⟩

theorem Facts.excl (h : Facts G t y A B) (f : Feeds G (A ∪ B) t y A u) :
    ¬ Reach G u t ∧ ¬ Feeds G (A ∪ B) t y B u := by
  obtain ⟨hs,hy⟩ := h.toY subset_union_left f
  refine ⟨h.noT hs hy,?_⟩
  obtain ⟨a,ha,p,l⟩ := f
  rintro ⟨b,hb,q,k⟩
  exact no_fork h.ty h.ht h.hy h.ab h.hv ha hb p q (.inl l) k

theorem Facts.classify (h : Facts G t y A B) (hc : c ∈ ancestors G (A ∪ B)) :
    Reach G c t ∨ Feeds G (A ∪ B) t y A c ∨ Feeds G (A ∪ B) t y B c := by
  classical
  by_cases ct : Reach G c t
  · exact .inl ct
  right
  let S := A ∪ B
  let J := under G {t}
  obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  have ay := (ancestry h.ac h.ty h.ht h.hy h.ab h.hv h.red ha).resolve_left
    (fun e => ct (p.trans e))
  have cut {v} (q : Reach G c v) : Reach J c v :=
    reach_under_of_no_through _ q (fun i hi e => ct (mem_singleton.mp hi ▸ e.1))
  let K := S.filter fun i => Reach G c i ∧ Reach G i y
  obtain ⟨rank,hr⟩ := h.ac
  obtain ⟨d,hd,mx⟩ := K.exists_max_image rank ⟨a,mem_filter.mpr ⟨ha,p,ay⟩⟩
  obtain ⟨ds,cd,dy⟩ := mem_filter.mp hd
  have last : Last G S y d := by
    rcases dy.cases_head with rfl|⟨i,e,q⟩
    · exact (h.hy ds).elim
    refine ⟨i,e,reach_under_of_no_through _ q ?_⟩
    rintro j hj ⟨ij,jy⟩
    exact (not_lt_of_ge (mx j (mem_filter.mpr ⟨hj,cd.trans (ij.head e),jy⟩)))
      ((hr i d e).trans_le (reach_rank hr ij))
  rcases mem_union.mp ds with da|db
  · exact .inl ⟨d,da,cut cd,last⟩
  · exact .inr ⟨d,db,cut cd,last⟩

theorem Facts.step (h : Facts G t y A B) (hc : c ∈ ancestors G (A ∪ B))
    (he : u ∈ G c) (ne : u ≠ t) :
    Feeds G (A ∪ B) t y A u ↔ Feeds G (A ∪ B) t y A c := by
  have e : Reach (under G {t}) u c := .single (mem_sdiff.mpr ⟨he,by simpa using ne⟩)
  refine ⟨fun f => ?_,fun f => f.back e⟩
  rcases h.classify hc with p|p|p
  · exact ((h.excl f).1 (p.head he)).elim
  · exact p
  · exact ((h.excl f).2 (p.back e)).elim

theorem Facts.first (h : Facts G t y A B) (l : Live G (A ∪ B) y u) :
    ∃ a ∈ A ∪ B, Link G (A ∪ B) u a ∧ Reach (under (under G {t}) (A ∪ B)) u a := by
  classical
  let S := A ∪ B
  let J := under (under G {t}) S
  let K := (ancestors G S).filter fun i => Link G S u i ∧ Reach J u i
  obtain ⟨rank,hr⟩ := h.ac
  obtain ⟨a,ha,mx⟩ := K.exists_max_image rank
    ⟨u,mem_filter.mpr ⟨l.1,fun _ _ e => e,.refl⟩⟩
  obtain ⟨hu,lk,p⟩ := mem_filter.mp ha
  refine ⟨a,?_,lk,p⟩
  by_contra na
  have at' : a ≠ t := by
    rintro rfl
    exact no_linkT h.ty h.ht h.hy h.hv l.1 l.2 lk .refl
  obtain ⟨d,hd,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp hu
  rcases q.cases_head with rfl|⟨i,e,r⟩
  · exact na hd
  have hi := (mem_ancestors_iff_reaches _ _ _).mpr ⟨d,hd,r⟩
  have ai : a ∈ J i := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨e,by simpa using at'⟩,na⟩
  exact (not_lt_of_ge (mx i (mem_filter.mpr ⟨hi,(Link.edge l.1 i hi a e na).mp lk,p.tail ai⟩)))
    (hr i a e)

-- Every remaining member of A feeds a final input of A. Linkage to a
-- family on the outcome side suffices, even when the member is a collider.
theorem Facts.own (h : Facts G t y A B) (ha : v ∈ A) :
    Feeds G (A ∪ B) t y A v := by
  rcases h.red.1.cover h.ab h.hy ha with e|⟨u,l,touch⟩
  · exact ⟨v,ha,.refl,e⟩
  obtain ⟨a,hs,la,ua⟩ := h.first l
  have aa : a ∈ A := (mem_union.mp hs).resolve_right (fun hb =>
    no_split h.ty h.ht h.hy h.ab h.hv l.1 l.2 ha hb touch ⟨a,la,mem_insert_self _ _⟩)
  have sa := reach_mono (sub_under _ _) ua
  have fu : Feeds G (A ∪ B) t y A u := by
    rcases h.classify l.1 with p|p|⟨b,hb,sb,k⟩
    · exact (h.noT ((mem_ancestors_iff_reaches _ _ _).mpr ⟨a,hs,sa⟩) (h.cut l.2) p).elim
    · exact p
    exact (no_fork h.ty h.ht h.hy h.ab h.hv aa hb sa sb (.inr ⟨l.2,ua⟩) k).elim
  let P := Feeds G (A ∪ B) t y A
  have cl : Shut G (A ∪ B) (fun i => Link G (A ∪ B) u i ∧ P i) := by
    intro i hi j hj nj
    dsimp only
    rw [← Link.edge l.1 i hi j hj nj]
    apply and_congr_right
    intro lj
    have jt : j ≠ t := by
      rintro rfl
      exact no_linkT h.ty h.ht h.hy h.hv l.1 l.2 lj .refl
    exact h.step hi hj jt
  obtain ⟨c,lc,e⟩ := touch
  have fc := (lc _ cl ⟨fun _ _ e => e,fu⟩).2
  rcases mem_insert.mp e with rfl|e
  · exact fc
  exact (h.step (lc.mem l.1) e (ne_of_mem_of_not_mem (mem_union_left _ ha) h.ht)).mpr fc

theorem Facts.other (h : Facts G t y A B) (hb : v ∈ B) :
    Feeds G (A ∪ B) t y B v := by
  rw [union_comm]
  exact h.flip.own hb

theorem Facts.separate (h : Facts G t y A B) (Z : Finset (Fin n))
    (hz : Z ⊆ {t}) (add : t ∈ ancestors G (A ∪ B) → t ∈ Z) :
    DSep G A B Z := by
  let P := Feeds G (A ∪ B) t y A
  refine sep_coloring P (fun _ hi => h.own hi) (fun _ hi f => (h.excl f).2 (h.other hi)) ?_
  intro c hc i hi ni j hj nj
  by_cases cs : c ∈ ancestors G (A ∪ B)
  · have eq (k) (hk : k ∈ insert c (G c)) (nk : k ∉ Z) : P k ↔ P c := by
      rcases mem_insert.mp hk with rfl|e
      · rfl
      exact h.step cs e (by rintro rfl; exact nk (add (ancestors_parent_closed _ _ cs e)))
    exact (eq i hi ni).trans (eq j hj nj).symm
  · have ct : Reach G c t := by
      obtain ⟨v,hm,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      rcases mem_union.mp hm with hs|hs
      · exact (cs ((mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hs,p⟩)).elim
      exact mem_singleton.mp (hz hs) ▸ p
    have neg (k) (hk : k ∈ insert c (G c)) : ¬ P k := by
      intro f
      apply (h.excl f).1
      rcases mem_insert.mp hk with rfl|e
      · exact ct
      · exact ct.head e
    exact iff_of_false (neg i hi) (neg j hj)

variable {Z : Finset (Fin n)}
theorem sep_by_ancestors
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
theorem marginal_sep (h : ∀ i, Reach G i t → i ∉ ancestors G A) :
    DSep G {t} A ∅ := by
  apply sep_by_ancestors
  · exact fun i hi p => h i p (seed_mem_ancestors _ _ hi)
  rw [union_empty]
  exact fun c hc _ i hi p => h i p (ancestors_parent_closed _ _ hc hi)

theorem out_bridge (ny : y ∉ A) (ht : t ∈ ancestors G A)
    (hf : ¬ DSep G {y} {t} A) :
    ∃ u, u ∉ A ∧ Reach (under G (A)) u y ∧
      ∀ P, P t → ClosedOn G (A) P → P u := by
  classical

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
    exact hy _ ny .refl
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

-- When t reaches A ∪ B, any common source of t and y in G[under t]
-- either also reaches A there, or reaches both endpoints avoiding A ∪ B.
-- In the latter case the source itself joins the two paths inside An(A ∪ B).
theorem under_sep (hG : Acyclic G) (hty : t ≠ y) (nt : t ∉ A ∪ B) (ny : y ∉ A ∪ B)
    (hv : Works G t y A B)
    (ht : t ∈ ancestors G (A ∪ B)) : DSep (under G {t}) {t} {y} ∅ := by
  apply marginal_sep
  intro i it' iy
  have no : i ∉ ancestors (under G {t}) (A ∪ B) :=
    fun ia => no_common_source hG hty hv i
      ⟨(mem_ancestors_singleton_iff _ _ _).mpr it',ia,iy⟩
  have ia : i ∈ ancestors G (A ∪ B) := by
    obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ht
    exact (mem_ancestors_iff_reaches _ _ _).mpr
      ⟨a,ha,(reach_mono (sub_under _ _) it').trans p⟩
  have avoid {v : Fin n} (p : Reach (under G {t}) i v) :
      Reach (under G (A ∪ B)) i v := by
    have path := (reach_cut_last (Z := (A ∪ B)) p).resolve_right no
    refine reach_mono ?_ path
    intro c j hj
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hj).1).1,(mem_sdiff.mp hj).2⟩
  exact no_color_bridge hty nt ny hv ((mem_ancestors_singleton_iff _ _ _).mpr (avoid it')) ia
    (avoid ((mem_ancestors_singleton_iff _ _ _).mp iy)) (fun _ h _ => h)

theorem Facts.upstream (h : Facts G t y A B) (ht : t ∉ ancestors G (A ∪ B)) :
    t ∉ ancestors G {y} ∧ DSep G {t} A ∅ := by
  constructor
  · intro ty
    exact no_directed_path_avoiding_sets h.ac h.ty h.ht h.hy h.hv
      ((mem_ancestors_singleton_iff _ _ _).mpr
        ((reach_cut_last ((mem_ancestors_singleton_iff _ _ _).mp ty)).resolve_right ht))
  · apply marginal_sep
    intro i it ia
    obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ia
    have q : Reach (under G {t}) i a := by
      apply reach_under_of_no_through _ p
      rintro j hj ⟨_,r⟩
      rw [mem_singleton.mp hj] at r
      exact ht ((mem_ancestors_iff_reaches _ _ _).mpr ⟨a,mem_union_left _ ha,r⟩)
    exact (h.excl ((h.own ha).back q)).1 it

theorem criterion_reduced (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (r : Reduced G t y (R 2) (R 3)) : C.HoldsSets G R := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have h : Facts G t y (R 2) (R 3) := by
    refine ⟨hG,ty,by simp [ta,tb],by simp [ya,yb],ab,?_,r⟩
    intro card M x
    rw [← eval_score hr,hv card M x]
  simp [C,C_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome]
  by_cases ht : t ∈ ancestors G (R 2 ∪ R 3)
  · have sep : DSep G {t} {y} (R 2 ∪ R 3) := by
      apply DSep.symm
      by_contra hn
      obtain ⟨u,_,p,q⟩ := out_bridge h.hy ht hn
      exact no_color_bridge ty h.ht h.hy h.hv (seed_mem_ancestors _ _ (mem_singleton_self t))
        ht p q
    exact .inr (.inr (.inr (.inr ⟨under_sep hG ty h.ht h.hy h.hv ht,
      h.separate _ Subset.rfl (fun _ => mem_singleton_self _),sep⟩)))
  · have ht' : t ∉ ancestors G (R 3 ∪ R 2) := by rw [union_comm]; exact ht
    obtain ⟨nt,st⟩ := h.upstream ht
    exact .inl ⟨.inr ⟨(h.flip.upstream ht').2,h.separate _ (empty_subset _) (fun e => (ht e).elim)⟩,
      nt,.inl st⟩

end Obstacles

theorem necessary : Formula.SetNecessary F (C.pruned D) := by
  intro n G hG R t y hr hv
  exact reduce_necessary hG (fun _ h v r => criterion_reduced hG h v r) hr hv

end Nine
open Nine hiding F C D necessary
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y v u c : Fin n} {A B S V : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

private noncomputable def value (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond P A {t} z * (cond P B {t} z *
    ∑ w ∈ off {t} z, cond P {t} ∅ w * cond P {y} (insert t (A ∪ B)) w)

private theorem eval_value (hr : Binding R t y)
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

private def ValidOn (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  ∀ (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)),
    value M.joint t y A B x = M.effect t y x

private theorem switch (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) :
    value P t y A B x = value P t y B A x := by
  unfold value
  rw [union_comm A B]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem oneSum (f : (∀ i, Fin (card i)) → ℝ)
    (z : ∀ i, Fin (card i)) (i : Fin n) :
    ∑ w ∈ off {i} z, f w = ∑ u, f (Function.update z i u) := by
  rw [← insert_empty_eq, sum_off_insert (notMem_empty i),off_empty,sum_singleton]

private theorem simpler (hg : Acyclic G) (ty : t ≠ y) (ht : t ∉ A ∪ B)
    (ds : DSep G {y} {t} (A ∪ B)) (hv : ValidOn G t y A B) :
    Works G t y A B := by
  intro card M x
  rw [← hv card M x,score,value]
  refine sum_congr rfl fun z _ => ?_
  rw [oneSum]
  have e (w : ∀ i, Fin (card i)) : cond M.joint {y} (insert t (A ∪ B)) w =
      cond M.joint {y} (A ∪ B) w := globalMarkov hg M ds w
  simp only [e,const_cond _ (show t ∉ ({y} : Finset _) by simp [ty]) ht,
    ← sum_mul, sum_cond_one M.joint (notMem_empty t) z (positive_margin M _ _),one_mul]

-- The reachable side of the moral graph, as in SetShape10.
private theorem region (G : Graph (Fin n)) {X Y Z : Finset (Fin n)}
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

-- Move the sum over the removed variable past the average over treatment.
private theorem deleteLeft (hg : Acyclic G) (M : Model G (fun i => Fin (card i)))
    (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y) (ta : t ∉ A)
    (hd : DSep G {y} {v} (insert t (A ∪ B)) ∨ DSep G (insert t B) {v} A)
    (x : ∀ i, Fin (card i)) :
    value M.joint t y (insert v A) B x = value M.joint t y A B x := by
  have vt : v ∉ ({t} : Finset (Fin n)) := by simp [ht]
  have vy : v ∉ ({y} : Finset (Fin n)) := by simp [hy]
  have vu : v ∉ A ∪ B := by simp [ha,hb]
  have vs : v ∉ insert t (A ∪ B) := by simp [ht,vu]
  unfold value
  rw [insert_union,sum_off_insert vu]
  refine sum_congr rfl fun z _ => ?_
  simp only [oneSum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  let w := Function.update z t r
  have e (a : Fin (card v)) : Function.update (Function.update z v a) t r =
      Function.update w v a := Function.update_comm ht _ _ _
  simp only [e,const_cond M.joint hb vt,const_cond M.joint vt (notMem_empty _),insert_comm t v]
  rcases hd with d|d
  · have eq (q : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v (insert t (A ∪ B))) q =
        cond M.joint {y} (insert t (A ∪ B)) q := globalMarkov hg M d q
    simp only [eq,const_cond M.joint vy vs,← sum_mul,sum_cond_added _ _ _ ha vt]
    rfl
  · have forget (q : ∀ i, Fin (card i)) :
        cond M.joint {v} (insert t (A ∪ B)) q = cond M.joint {v} A q := by
      rw [union_comm A, ← insert_union]
      exact globalMarkov hg M d.symm q
    have first (q : ∀ i, Fin (card i)) :
        cond M.joint {v} (A ∪ {t}) q = cond M.joint {v} A q := by
      have sep : DSep G {t} {v} A := by
        obtain ⟨P,hp,hn,step⟩ := region G d
        apply sep_coloring P
        · intro i hi
          rw [mem_singleton.mp hi]
          exact hp _ (mem_insert_self _ _) ta
        · exact fun i hi => hn _ hi (by rwa [mem_singleton.mp hi])
        intro c hc i hi ni j hj nj
        have hc' : c ∈ ancestors G (insert t B ∪ {v} ∪ A) := by
          obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
          exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨k,
            union_subset_union (union_subset_union (singleton_subset_iff.mpr
              (mem_insert_self _ _)) Subset.rfl) Subset.rfl hk,p⟩
        exact ⟨step _ hc' _ hi ni _ hj nj,step _ hc' _ hj nj _ hi ni⟩
      rw [union_comm]
      exact globalMarkov hg M sep.symm q
    have ec (a : Fin (card v)) :
        cond M.joint {v} (A ∪ {t}) (Function.update z v a) =
        cond M.joint {v} (insert t (A ∪ B)) (Function.update w v a) := by
      rw [first,forget,← e,const_cond _ (by simp [ht.symm]) ta]
    simp only [chain M A {t} v,ec,const_cond M.joint ha vt]
    have p := tot M {y} _ vy vs w
    change _ = _ * (_ * (_ * cond _ _ _ w))
    rw [← p,mul_sum,mul_sum,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

private theorem leftRule (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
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
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4,or_comm]

private theorem rightRule (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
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
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4,or_comm]

-- Both alternatives for each of the two roles give equality for every
-- model, even when the set left after deleting the variable is empty.
theorem preserve (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_value hr, eval_value (removed hr i v)]
  obtain ⟨_,hta,htb,hya,hyb,hab⟩ := apart hr
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    change value _ _ _ _ _ _ =
      value _ _ _ (Function.update R 2 (R 2 \ {v}) 2) (Function.update R 2 (R 2 \ {v}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have hh := deleteLeft hG M (by simp : v ∉ R 2 \ {v}) (disjoint_left.mp hab hv)
      (ne_of_mem_of_not_mem hv hta) (ne_of_mem_of_not_mem hv hya) (by simp [hta]) ((leftRule G hr v).mp hd).symm x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh
  · change v ∈ R 3 at hv
    change value _ _ _ _ _ _ =
      value _ _ _ (Function.update R 3 (R 3 \ {v}) 2) (Function.update R 3 (R 3 \ {v}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    rw [switch,switch _ _ _ (R 2) (R 3 \ {v})]
    have hh := deleteLeft hG M (by simp : v ∉ R 3 \ {v}) (disjoint_left.mp hab.symm hv)
      (ne_of_mem_of_not_mem hv htb) (ne_of_mem_of_not_mem hv hyb) (by simp [htb]) (by simpa only [union_comm (R 2)] using ((rightRule G hr v).mp hd).symm) x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh

def Reduced (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  (∀ v ∈ A, ¬ DSep G (insert t B) {v} (A \ {v}) ∧ ¬ DSep G {y} {v} (insert t ((A \ {v}) ∪ B))) ∧
  (∀ v ∈ B, ¬ DSep G (insert t A) {v} (B \ {v}) ∧ ¬ DSep G {y} {v} (insert t (A ∪ (B \ {v}))))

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
      rw [← preserve hG hr i v hin hd, hv card M x]
    · refine base R hr hv ⟨?_,?_⟩
      · intro v h
        exact not_or.mp (fun hh => rem ⟨0,v,h,(leftRule G hr v).mpr hh⟩)
      · intro v h
        exact not_or.mp (fun hh => rem ⟨1,v,h,(rightRule G hr v).mpr hh⟩)

-- Adapt the cost test to four factors and two different treatment values.
private theorem bound (hv : ValidOn G t y A B) (f : Fee n)
    (hloc : ∀ i x x', (∀ j ∈ G i, x j = x' j) → f i x = f i x')
    (hd : ∀ i x, f i x 0 = 0)
    (z : State n) (ha : Best f A {t} z) (hb : Best f B {t} z)
    (w : State n) (hw : w ∈ off {t} z)
    (ht : Best f {t} ∅ w) (hy : Best f {y} (insert t (A ∪ B)) w)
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
  have lower (x) : e ^ total f x * L ≤ M.joint x := by
    rw [show L = ∏ _i : Fin n, (1/6 : ℝ) by simp [L],total,← prod_pow_eq_pow_sum,
      ← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => mul_nonneg (pow_nonneg ep.le _) (by norm_num)) ?_
    intro i _
    rw [← mul_div_assoc,mul_one]
    exact div_le_div₀ (pow_nonneg ep.le _) le_rfl (dp i x) (dhi i x)
  have up {z : State n} (P : State n → ℝ) (S : Finset (Fin n)) (c : ℝ) (cp : 0 ≤ c)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ c) : marg P S z ≤ N * c := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, c := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : State n, c := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => cp)
      _ = _ := by simp [N]
  have lo {z : State n} (X Z : Finset (Fin n)) (h : Best f X Z z) : b ≤ cond M.joint X Z z := by
    obtain ⟨w,hw,mn⟩ := h
    have hu : marg M.joint Z z ≤ N * e ^ total f w := by
      apply up _ _ _ (pow_nonneg ep.le _)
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
    apply up _ _ _ ep.le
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
  rw [← hv (fun _ => 6) M z,value] at u
  have nn (X Z) (w : State n) : 0 ≤ cond M.joint X Z w :=
    (div_pos (positive_margin M _ _) (positive_margin M _ _)).le
  let g (a : State n) := cond M.joint {t} ∅ a * cond M.joint {y} (insert t (A ∪ B)) a
  have gn (a) : 0 ≤ g a := mul_nonneg (nn _ _ a) (nn _ _ a)
  have low : b * b ≤ ∑ a ∈ off {t} z, g a :=
    (mul_le_mul (lo _ _ ht) (lo _ _ hy) bp.le (nn _ _ w)).trans
      (single_le_sum (fun a _ => gn a) hw)
  have h := single_le_sum (s := off (A ∪ B) z) (f := fun q =>
      cond M.joint A {t} q * (cond M.joint B {t} q * ∑ a ∈ off {t} q, g a))
    (fun q _ => mul_nonneg (nn _ _ q) (mul_nonneg (nn _ _ q) (sum_nonneg (fun a _ => gn a))))
    (show z ∈ _ by simp [off])
  exact (not_le_of_gt small) ((mul_le_mul (lo _ _ ha)
    (mul_le_mul (lo _ _ hb) low (mul_nonneg bp.le bp.le) (nn _ _ z))
    (mul_nonneg bp.le (mul_nonneg bp.le bp.le)) (nn _ _ z)).trans (h.trans u))

-- Two zero-cost configurations support the two treatment values. A third
-- configuration sends a distinct value to the outcome. It must be optimal
-- when all the summed roles and the inner treatment are fixed.
private theorem obstruction (ty : t ≠ y) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (hv : ValidOn G t y A B) (hs : S = insert t (A ∪ B))
    (bad : Last G S y t ∨
      (Live G S y u ∧ Touch G S u t ∧ ∃ a ∈ A ∪ B, Touch G S u a)) : False := by
  classical
  have ts : t ∈ S := by simp [hs]
  have ys : y ∉ S := by simp [hs,ty.symm,hy]
  let wa : State n := fun i => if i = t then 4 else 1
  let wb : State n := fun i => if i = t then 1 else 2
  let wy : State n := fun i => if i ∈ S then 1 else 3
  let fits (i : Fin n) (x z : State n) (r : Fin 6) :=
    r = z i ∧ ∀ j ∈ G i, x j = z j
  let good (i : Fin n) (x : State n) (r : Fin 6) :=
    r = 0 ∨ fits i x wa r ∨ fits i x wb r ∨ ((i ≠ u ∨ Last G S y t) ∧ fits i x wy r)
  let f : Fee n := fun i x v => if good i x v then 0 else 1
  have loc (i) (x x' : State n) (h : ∀ j ∈ G i, x j = x' j) : f i x = f i x' := by
    funext v
    have e (z : State n) : fits i x z v = fits i x' z v := by
      unfold fits
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h j hj])
    simp only [f,good,e]
  have zr (i x) : f i x (x i) = 0 ↔ good i x (x i) := by simp [f]
  have zero (x : State n) (h : ∀ i, good i x (x i)) : total f x = 0 :=
    sum_eq_zero fun i _ => (zr i x).mpr (h i)
  have za : total f wa = 0 := zero wa (fun _ => .inr (.inl ⟨rfl,fun _ _ => rfl⟩))
  have zb : total f wb = 0 := zero wb (fun _ => .inr (.inr (.inl ⟨rfl,fun _ _ => rfl⟩)))
  let z := Function.update wy t 4
  have zt : z t = 4 := Function.update_self _ _ _
  have zy : z y = 3 := (Function.update_of_ne ty.symm _ _).trans (ite_eq_right ys)
  have best (D : Finset (Fin n)) (sub : D ⊆ A ∪ B) : Best f D {t} z := by
    refine ⟨wa,?_,fun x _ => za.le.trans (Nat.zero_le _)⟩
    intro i hi
    rcases mem_union.mp hi with h|h
    · have it := ne_of_mem_of_not_mem (sub h) ht
      have is : i ∈ S := by rw [hs]; exact mem_insert_of_mem (sub h)
      simp [z,wa,wy,it,is]
    rw [mem_singleton.mp h,zt]; simp [wa]
  refine bound hv f loc (fun i x => ite_eq_left (Or.inl rfl)) z
    (best A subset_union_left) (best B subset_union_right) wy
    (by simp [off,z]; intro i hi; rw [Function.update_of_ne hi])
    ⟨wb,?_,fun x _ => zb.le.trans (Nat.zero_le _)⟩
    ⟨wy,fun _ _ => rfl,?_⟩ ?_
  · simp [wb,wy,ts]
  · intro x hx
    rw [← hs] at hx
    have oky (i) (h : i ≠ u ∨ Last G S y t) : good i wy (wy i) :=
      .inr (.inr (.inr ⟨h,rfl,fun _ _ => rfl⟩))
    by_cases last : Last G S y t
    · rw [zero wy (fun i => oky i (.inr last))]
      exact Nat.zero_le _
    obtain ⟨⟨hu,uy⟩,lt',a,ha,la⟩ := bad.resolve_left last
    have le : total f wy ≤ 1 := by
      unfold total
      rw [sum_eq_single_of_mem u (mem_univ _) (fun i _ ne => (zr i wy).mpr (oky i (.inl ne)))]
      unfold f
      split <;> decide
    apply le.trans
    by_contra! small
    have ok (i) : good i x (x i) := by
      apply (zr _ _).mp
      have h := single_le_sum (f := fun j => f j x (x j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
      unfold total at small
      omega
    have x1 (i) (hi : i ∈ S) : x i = 1 := (hx i hi).trans (ite_eq_left hi)
    have nz : ∀ i ∈ ancestors G S, x i ≠ 0 := by
      refine back_prop _ _ _ (fun i hi => by rw [x1 i hi]; decide) ?_
      intro i hi j hj
      rcases ok i with h|h|h|h
      · contradiction
      · rw [h.2 j hj]; unfold wa; split <;> decide
      · rw [h.2 j hj]; unfold wb; split <;> decide
      · rw [h.2.2 j hj]; unfold wy; split <;> decide
    let F (z : State n) (i : Fin n) := fits i x z (x i)
    have any (i) (hi : i ∈ ancestors G S) :
        F wa i ∨ F wb i ∨ (i ≠ u ∨ Last G S y t) ∧ F wy i := (ok i).resolve_left (nz i hi)
    have prop (i) (hi : i ∈ ancestors G S) (j) (hj : j ∈ insert i (G i))
        (nj : j ∉ S) (jt : j ≠ t) :
        (F wa i ↔ x j = 1) ∧ (F wb i ↔ x j = 2) := by
      have rd (z) (e : F z i) : x j = z j := by
        rcases mem_insert.mp hj with rfl|h
        · exact e.1
        exact e.2 j h
      have e1 (e : F wa i) : x j = 1 := (rd wa e).trans (ite_eq_right jt)
      have e2 (e : F wb i) : x j = 2 := (rd wb e).trans (ite_eq_right jt)
      have e3 (e : F wy i) : x j = 3 := (rd wy e).trans (ite_eq_right nj)
      refine ⟨⟨e1,fun h => ?_⟩,⟨e2,fun h => ?_⟩⟩
      · rcases any i hi with p|p|p
        · exact p
        · have := e2 p; omega
        · have := e3 p.2; omega
      · rcases any i hi with p|p|p
        · have := e1 p; omega
        · exact p
        · have := e3 p.2; omega
    have shut (z : State n) (r : Fin 6)
        (e : ∀ i ∈ ancestors G S, ∀ j ∈ insert i (G i), j ∉ S → j ≠ t → (F z i ↔ x j = r)) :
        Shut G S (fun i => Link G S u i ∧ F z i) := by
      intro c hc j hj nj
      have l := Link.edge (S := S) hu c hc j hj nj
      dsimp only
      rw [← l]
      apply and_congr_right
      intro h
      have jt : j ≠ t := fun he => nj (he.symm ▸ ts)
      exact (e _ (ancestors_parent_closed _ _ hc hj) _ (mem_insert_self _ _) nj jt).trans
        (e c hc j (mem_insert_of_mem hj) nj jt).symm
    have self : Link G S u u := fun _ _ h => h
    rcases any u hu with p|p|p
    · obtain ⟨c,l,e⟩ := lt'
      have f := (l _ (shut wa 1 fun i hi j hj nj jt => (prop i hi j hj nj jt).1) ⟨self,p⟩).2
      have h : x t = wa t := (mem_insert.mp e).elim (fun eq => eq.symm ▸ f.1) (f.2 t)
      rw [x1 t ts,show wa t = 4 from ite_eq_left rfl] at h
      contradiction
    · obtain ⟨c,l,e⟩ := la
      have f := (l _ (shut wb 2 fun i hi j hj nj jt => (prop i hi j hj nj jt).2) ⟨self,p⟩).2
      have h : x a = wb a := (mem_insert.mp e).elim (fun eq => eq.symm ▸ f.1) (f.2 a)
      have as' : a ∈ S := by rw [hs]; exact mem_insert_of_mem ha
      rw [x1 a as',show wb a = 2 from ite_eq_right (ne_of_mem_of_not_mem ha ht)] at h
      contradiction
    · exact p.1.resolve_right last rfl
  · intro x xt xy ok
    have col (i) (h : x i = 3) : (i ≠ u ∨ Last G S y t) ∧ fits i x wy (x i) := by
      have it : i ≠ t := by rintro rfl; rw [xt,zt] at h; contradiction
      rcases (zr _ _).mp (ok i it) with e|e|e|e
      · rw [e] at h; contradiction
      · rw [e.1] at h; unfold wa at h; split at h <;> contradiction
      · rw [e.1] at h; unfold wb at h; split at h <;> contradiction
      exact e
    have all : ∀ i ∈ ancestors (under G S) {y}, x i = 3 := by
      apply back_prop
      · intro i hi; rw [mem_singleton.mp hi,xy]; exact zy
      · intro i hi j hj
        exact ((col i hi).2.2 j (mem_sdiff.mp hj).1).trans (ite_eq_right (mem_sdiff.mp hj).2)
    have last : Last G S y t := by
      rcases bad with h|⟨l,_⟩
      · exact h
      exact (col u (all _ ((mem_ancestors_singleton_iff _ _ _).mpr l.2))).1.resolve_left
        (fun h => h rfl)
    obtain ⟨j,hj,p⟩ := last
    have h := (col j (all _ ((mem_ancestors_singleton_iff _ _ _).mpr p))).2.2 t hj
    rw [xt,zt,show wy t = 1 from ite_eq_left ts] at h
    contradiction

-- If the treatment cannot leave the outcome factor, some family
-- meeting the outcome region must be linked to the treatment table.
private def Alone (G : Graph (Fin n)) (t : Fin n) (V : Finset (Fin n)) :=
  ∀ i ∈ V, ¬ Touch G (insert t V) t i

private theorem component (ty : t ≠ y) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (hv : ValidOn G t y A B) (hn : ¬ DSep G {y} {t} (A ∪ B)) :
    Alone G t (A ∪ B) ∧ G t ≠ ∅ := by
  classical
  let S := insert t (A ∪ B)
  have ts : t ∈ S := mem_insert_self _ _
  have ys : y ∉ S := by simp [S,ty.symm,hy]
  have d : ¬ DSep G {y} {t} (S \ {t}) := by
    rwa [← erase_eq,erase_insert ht]
  rcases covered ys ts d with last|⟨u,l,touch⟩
  · exact (obstruction (u := t) ty ht hy hv rfl (.inl last)).elim
  have no (i) (hi : i ∈ A ∪ B) (p : Touch G S u i) : False :=
    obstruction ty ht hy hv rfl (.inr ⟨l,touch,i,hi,p⟩)
  have first : ∀ i ∈ ancestors G S, ∃ a ∈ S, Link G S i a := by
    apply back_prop
    · exact fun i hi => ⟨i,hi,fun _ _ h => h⟩
    · rintro i ⟨a,ha,ia⟩ j hj
      by_cases h : j ∈ S
      · exact ⟨j,h,fun _ _ k => k⟩
      have ai := ia.symm.mem (seed_mem_ancestors _ _ ha)
      exact ⟨a,ha,fun P cl p => ia P cl ((cl _ ai _ hj h).mp p)⟩
  obtain ⟨a,ha,p⟩ := first u l.1
  have at' : a = t := (mem_insert.mp ha).resolve_right
    (fun h => no a h ⟨a,p,mem_insert_self _ _⟩)
  subst a
  constructor
  · rintro i hi ⟨c,q,e⟩
    exact no i hi ⟨c,fun P cl h => q P cl (p P cl h),e⟩
  · intro root
    have cl : Shut G S (· = t) := by
      intro c _ j hj nj
      exact iff_of_false (fun e => nj (e.symm ▸ ts)) (by rintro rfl; simp [root] at hj)
    exact outside ys l.2 ((p.symm _ cl rfl).symm ▸ ts)

private theorem rootCase (ty : t ≠ y) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (hv : ValidOn G t y A B) :
    DSep (bar G {t}) {y} {t} (A ∪ B) := by
  have sub : (bar G {t}).Sub G := by
    intro i
    unfold bar
    split
    · exact empty_subset _
    · exact Subset.rfl
  by_contra hn
  exact (component ty ht hy (fun card M x => hv card (M.lift sub) x) hn).2 (by simp [bar])

private theorem Alone.step (h : Alone G t V) (hc : c ∈ ancestors G (insert t V))
    (hi : u ∈ insert c (G c)) (ne : u ≠ t) :
    Link G (insert t V) t u ↔ Link G (insert t V) t c := by
  rcases mem_insert.mp hi with rfl | hi
  · rfl
  by_cases uv : u ∈ V
  · exact iff_of_false (fun l => h _ uv ⟨u,l,mem_insert_self _ _⟩)
      (fun l => h _ uv ⟨c,l,mem_insert_of_mem hi⟩)
  exact Link.edge (seed_mem_ancestors _ _ (mem_insert_self t V)) c hc u hi (by simp [ne,uv])

private theorem Alone.under_sep (h : Alone G t V) : DSep (under G {t}) {t} V ∅ := by
  apply sep_coloring (Link G (insert t V) t)
  · intro i hi
    rw [mem_singleton.mp hi]; exact fun _ _ e => e
  · exact fun i hi l => h _ hi ⟨i,l,mem_insert_self _ _⟩
  rw [union_empty,singleton_union]
  intro c hc i hi _ j hj _
  obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  have cg := (mem_ancestors_iff_reaches G (insert t V) c).mpr ⟨a,ha,reach_mono (sub_under _ _) p⟩
  have e (k) (hk : k ∈ insert c (under G {t} c)) :
      Link G (insert t V) t k ↔ Link G (insert t V) t c := by
    rcases mem_insert.mp hk with rfl | he
    · rfl
    exact h.step cg (mem_insert_of_mem (mem_sdiff.mp he).1) (by simpa using (mem_sdiff.mp he).2)
  exact (e i hi).trans (e j hj).symm

private theorem Alone.anc (h : Alone G t V) (hc : c ∈ ancestors G (insert t V))
    (nl : ¬ Link G (insert t V) t c) : c ∈ ancestors (bar G {t}) (insert t V) := by
  obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  clear hc
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact seed_mem_ancestors _ _ ha
  | @head i j e p ih =>
    have it : i ≠ t := by rintro rfl; exact nl (fun _ _ k => k)
    have ja := (mem_ancestors_iff_reaches G _ _).mpr ⟨a,ha,p⟩
    have n := mt (h.step ja (mem_insert_of_mem e) it).mpr nl
    have jt : j ≠ t := by rintro rfl; exact n (fun _ _ k => k)
    exact ancestors_parent_closed _ _ (ih n) (by simpa [bar,jt] using e)

variable {X Y Z U : Finset (Fin n)}

private theorem anc_mono (G : Graph (Fin n)) (h : S ⊆ V) :
    ancestors G S ⊆ ancestors G V := by
  intro i hi
  obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨a,h ha,p⟩

private def Color (J : Graph (Fin n)) (X Y Z : Finset (Fin n)) (P : Fin n → Prop) :=
  (∀ i ∈ X, i ∉ Z → P i) ∧ (∀ i ∈ Y, i ∉ Z → ¬ P i) ∧
    ∀ c ∈ ancestors J (X ∪ Y ∪ Z),
      ∀ i ∈ insert c (J c), i ∉ Z → ∀ j ∈ insert c (J c), j ∉ Z → P i → P j

-- A family outside the ancestors of S can only lead to the Y side.
-- The two graphs need agree only at nodes outside S.
private theorem outsideColor {J : Graph (Fin n)} {P : Fin n → Prop}
    (hp : Color J X Y Z P) (sx : X ⊆ S) (sz : Z ⊆ S)
    (eq : ∀ i ∉ S, G i = J i)
    (hc : c ∈ ancestors G (X ∪ Y ∪ Z)) (hn : c ∉ ancestors G S)
    (hu : u ∈ insert c (G c)) (nu : u ∉ Z) : ¬ P u := by
  have aux : ∀ i ∈ ancestors G (X ∪ Y ∪ Z), i ∉ ancestors G S →
      i ∈ ancestors J (X ∪ Y ∪ Z) ∧ ¬ P i := by
    apply back_prop
    · intro i hi ni
      have ns : i ∉ S := fun h => ni (seed_mem_ancestors _ _ h)
      refine ⟨seed_mem_ancestors _ _ hi,hp.2.1 i ?_ (fun h => ns (sz h))⟩
      exact (mem_union.mp ((mem_union.mp hi).resolve_right (fun h =>
        ns (sz h)))).resolve_left (fun h => ns (sx h))
    · intro i ih j hj nj
      have ni : i ∉ ancestors G S := fun h => nj (ancestors_parent_closed _ _ h hj)
      have ns : i ∉ S := fun h => ni (seed_mem_ancestors _ _ h)
      have jz : j ∉ Z := fun h => nj (seed_mem_ancestors _ _ (sz h))
      rw [eq i ns] at hj
      obtain ⟨ia,np⟩ := ih ni
      exact ⟨ancestors_parent_closed _ _ ia hj,fun p =>
        np (hp.2.2 i ia j (mem_insert_of_mem hj) jz i (mem_insert_self _ _)
          (fun h => ns (sz h)) p)⟩
  have ns : c ∉ S := fun h => hn (seed_mem_ancestors _ _ h)
  rw [eq c ns] at hu
  obtain ⟨ca,np⟩ := aux c hc hn
  exact fun p => np (hp.2.2 c ca u hu nu c (mem_insert_self _ _) (fun h => ns (sz h)) p)

private theorem composeSep (dx : Disjoint X Z) (dy : Disjoint Y Z) (du : Disjoint U Z)
    (a : DSep G X Y Z) (b : DSep G X U Z) : DSep G X (Y ∪ U) Z := by
  obtain ⟨P,p⟩ : ∃ P, Color G X Y Z P := region _ a
  obtain ⟨Q,q⟩ : ∃ Q, Color G X U Z Q := region _ b
  apply sep_coloring (fun i => P i ∧ Q i)
  · exact fun i hi => ⟨p.1 _ hi (disjoint_left.mp dx hi),q.1 _ hi (disjoint_left.mp dx hi)⟩
  · intro i hi e
    rcases mem_union.mp hi with h|h
    · exact p.2.1 _ h (disjoint_left.mp dy h) e.1
    · exact q.2.1 _ h (disjoint_left.mp du h) e.2
  intro c hc i hi ni j hj nj
  have both : c ∈ ancestors G (X ∪ Y ∪ Z) ∨ c ∈ ancestors G (X ∪ U ∪ Z) := by
    obtain ⟨k,hk,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    have s : k ∈ X ∪ Y ∪ Z ∨ k ∈ X ∪ U ∪ Z := by
      simp only [mem_union] at hk ⊢
      tauto
    exact s.imp (fun h => (mem_ancestors_iff_reaches _ _ _).mpr ⟨_,h,r⟩)
      (fun h => (mem_ancestors_iff_reaches _ _ _).mpr ⟨_,h,r⟩)
  have step (u) (hu : u ∈ insert c (G c)) (nu : u ∉ Z)
      (v) (hv : v ∈ insert c (G c)) (nv : v ∉ Z) (e : P u ∧ Q u) : P v ∧ Q v := by
    have cp : c ∈ ancestors G (X ∪ Y ∪ Z) := by
      by_contra g
      exact outsideColor q (S := X ∪ Y ∪ Z) (subset_union_left.trans subset_union_left)
        subset_union_right (fun _ _ => rfl) (both.resolve_left g) g hu nu e.2
    have cq : c ∈ ancestors G (X ∪ U ∪ Z) := by
      by_contra g
      exact outsideColor p (S := X ∪ U ∪ Z) (subset_union_left.trans subset_union_left)
        subset_union_right (fun _ _ => rfl) cp g hu nu e.1
    exact ⟨p.2.2 _ cp _ hu nu _ hv nv e.1,q.2.2 _ cq _ hu nu _ hv nv e.2⟩
  exact ⟨step _ hi ni _ hj nj,step _ hj nj _ hi ni⟩

-- Transfer separations back across the deleted incoming treatment edges.
-- Give the families linked to t the color of the opposite side.
private theorem Alone.liftSep (h : Alone G t V) (hx : X ⊆ V)
    (hz : Z ⊆ insert t V) (hs : insert t V ⊆ X ∪ Y ∪ Z)
    (dx : Disjoint X Z) (dy : Disjoint Y Z)
    (d : DSep (bar G {t}) X Y Z) : DSep G X Y Z := by
  obtain ⟨P,p⟩ : ∃ P, Color (bar G {t}) X Y Z P := region _ d
  let L := Link G (insert t V) t
  have lt' : L t := fun _ _ k => k
  apply sep_coloring (fun i => P i ∧ ¬ L i)
  · exact fun i hi => ⟨p.1 _ hi (disjoint_left.mp dx hi),fun l =>
      h _ (hx hi) ⟨i,l,mem_insert_self _ _⟩⟩
  · exact fun i hi e => p.2.1 _ hi (disjoint_left.mp dy hi) e.1
  intro c hc i hi ni j hj nj
  have step (u) (hu : u ∈ insert c (G c)) (nu : u ∉ Z)
      (v) (hv : v ∈ insert c (G c)) (nv : v ∉ Z) (e : P u ∧ ¬ L u) : P v ∧ ¬ L v := by
    by_cases cg : c ∈ ancestors G (insert t V)
    · have ut : u ≠ t := by rintro rfl; exact e.2 lt'
      have nc : ¬ L c := mt (h.step cg hu ut).mpr e.2
      have ct : c ≠ t := by rintro rfl; exact nc lt'
      have cb := anc_mono _ hs (h.anc cg nc)
      have eq : G c = bar G {t} c := by simp [bar,ct]
      have pv := p.2.2 c cb u (by rw [← eq];exact hu) nu v (by rw [← eq];exact hv) nv e.1
      refine ⟨pv,fun l => ?_⟩
      by_cases vt : v = t
      · subst v
        have tx := (mem_union.mp (hs (mem_insert_self _ _))).resolve_right nv
        rcases mem_union.mp tx with tx|ty
        · exact h _ (hx tx) ⟨t,lt',mem_insert_self _ _⟩
        exact p.2.1 _ ty nv pv
      exact nc ((h.step cg hv vt).mp l)
    · have eq (a) (na : a ∉ insert t V) : G a = bar G {t} a := by
        simp [bar,show a ≠ t from fun e => na (mem_insert.mpr (.inl e))]
      exact (outsideColor p (hx.trans (subset_insert _ _)) hz eq hc cg hu nu e.1).elim
  exact ⟨step _ hi ni _ hj nj,step _ hj nj _ hi ni⟩

private theorem addRoot (root : G t = ∅) (dx : Disjoint X (insert t Z))
    (dy : Disjoint Y (insert t Z)) (d : DSep G X Y Z) :
    DSep G X Y (insert t Z) := by
  obtain ⟨P,px,py,step⟩ := region _ d
  refine sep_coloring P
    (fun i hi => px _ hi (fun e => disjoint_left.mp dx hi (mem_insert_of_mem e)))
    (fun i hi => py _ hi (fun e => disjoint_left.mp dy hi (mem_insert_of_mem e))) ?_
  rw [union_insert]
  intro c hc i hi ni j hj nj
  have ct : c ≠ t := by
    rintro rfl
    simp [root] at hi
    exact ni (mem_insert.mpr (.inl hi))
  have ca : c ∈ ancestors G (X ∪ Y ∪ Z) := by
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    rcases mem_insert.mp hv with h|h
    · subst v
      rcases p.cases_tail with rfl | ⟨_,_,e⟩
      · exact (ct rfl).elim
      · simp [root] at e
    exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,h,p⟩
  have iz : i ∉ Z := fun e => ni (mem_insert_of_mem e)
  have jz : j ∉ Z := fun e => nj (mem_insert_of_mem e)
  exact ⟨step c ca i hi iz j hj jz,step c ca j hj jz i hi iz⟩

-- No Shape09 removal becomes available after making t a root.
private theorem hardLeft (ty : t ≠ y) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (ab : Disjoint A B) (h : Alone G t (A ∪ B))
    (red : ∀ v ∈ A, ¬ DSep G (insert t B) {v} (A \ {v}) ∧
      ¬ DSep G {y} {v} (insert t ((A \ {v}) ∪ B))) :
    Hard (bar G {t}) t y A B := by
  intro v hv
  have vs : v ∈ A ∪ B := mem_union_left _ hv
  have vt := ne_of_mem_of_not_mem vs ht
  have vb := disjoint_left.mp ab hv
  have ta : t ∉ A := fun e => ht (mem_union_left _ e)
  have ya : y ∉ A := fun e => hy (mem_union_left _ e)
  have yb : y ∉ B := fun e => hy (mem_union_right _ e)
  have dx : Disjoint ({v} : Finset _) (A \ {v}) := by simp
  have dt : Disjoint ({t} : Finset _) (A \ {v}) := by simp [ta]
  have db : Disjoint B (A \ {v}) := ab.symm.mono_right sdiff_subset
  have sv : ({v} : Finset _) ⊆ A ∪ B := singleton_subset_iff.mpr vs
  constructor
  · intro d
    apply (red v hv).2
    apply DSep.symm
    have dv : Disjoint ({v} : Finset _) (insert t ((A \ {v}) ∪ B)) := by simp [vt,vb]
    have dy : Disjoint ({y} : Finset _) (insert t ((A \ {v}) ∪ B)) := by simp [ty.symm,ya,yb]
    refine h.liftSep sv (insert_subset_insert t (union_subset_union sdiff_subset Subset.rfl))
      ?_ dv dy (addRoot (by simp [bar]) dv dy d.symm)
    intro i hi
    simp only [mem_insert,mem_union,mem_singleton,mem_sdiff] at hi ⊢
    by_cases e : i = v <;> tauto
  · rintro ⟨b,a⟩
    apply (red v hv).1
    apply DSep.symm
    have d := composeSep dx dt db a.symm b.symm
    rw [singleton_union] at d
    refine h.liftSep sv (sdiff_subset.trans (subset_union_left.trans (subset_insert _ _)))
      ?_ (by simp) (by rw [← singleton_union]; exact disjoint_union_left.mpr ⟨dt,db⟩) d
    intro i hi
    simp only [mem_insert,mem_union,mem_singleton,mem_sdiff] at hi ⊢
    by_cases e : i = v <;> tauto

private theorem reducedCase (hg : Acyclic G) (ty : t ≠ y) (ht : t ∉ A ∪ B)
    (hy : y ∉ A ∪ B) (ab : Disjoint A B)
    (hv : ValidOn G t y A B) (red : Reduced G t y A B)
    (hn : ¬ DSep G {y} {t} (A ∪ B)) :
    DSep G A B {t} ∧ DSep (under G {t}) {t} (A ∪ B) ∅ ∧
      DSep (bar G {t}) {t} {y} (A ∪ B) := by
  have h := (component ty ht hy hv hn).1
  let J := bar G {t}
  have sub : J.Sub G := by
    intro i
    unfold J bar
    split
    · exact empty_subset _
    · exact Subset.rfl
  have hj : Acyclic J := by
    obtain ⟨rank,r⟩ := hg
    exact ⟨rank,fun i j e => r i j (sub i e)⟩
  have sep := rootCase ty ht hy hv
  have works := simpler hj ty ht sep (fun card M x => hv card (M.lift sub) x)
  have facts : Facts J t y A B := by
    refine ⟨hj,ty,ht,hy,ab,works,hardLeft ty ht hy ab h red.1,?_⟩
    apply hardLeft ty (by rw [union_comm];exact ht) (by rw [union_comm];exact hy)
      ab.symm (by rw [union_comm];exact h)
    intro v h
    rw [union_comm (B \ {v}) A]
    exact red.2 v h
  refine ⟨?_,h.under_sep,sep.symm⟩
  have ta : t ∉ A := fun e => ht (mem_union_left _ e)
  have tb : t ∉ B := fun e => ht (mem_union_right _ e)
  exact h.liftSep subset_union_left (singleton_subset_iff.mpr (mem_insert_self _ _))
    (by rw [union_comm _ {t},singleton_union])
    (by simp [ta]) (by simp [tb]) (facts.separate _ Subset.rfl (fun _ => mem_singleton_self _))

private theorem regroup_id (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  have hs : ∀ i : Fin 4, (![[0], [1], [2], [3]] : Fin 4 → List (Fin 4)) i = [i] :=
    by decide
  funext i
  simp only [regroup, hs, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty]

theorem necessary : Formula.SetNecessary F H := by
  intro n G hg R t y hr hv
  refine reduce_valid hg (H n G) ?_ ?_ hr hv
  · intro Q hq valid red
    obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hq
    have ht : t ∉ Q 2 ∪ Q 3 := by simp [ta,tb]
    have hy : y ∉ Q 2 ∪ Q 3 := by simp [ya,yb]
    have good : ValidOn G t y (Q 2) (Q 3) := by
      intro card M x
      rw [← eval_value hq,valid card M x]
    apply GraphCond.Pruned.base
    by_cases ds : DSep G {y} {t} (Q 2 ∪ Q 3)
    · refine Or.inr (Or.inl ⟨?_,?_⟩)
      · simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hq.treatment,hq.outcome] using ds
      rw [regroup_id]
      apply Nine.necessary n G hg Q t y hq
      intro card M x
      rw [Nine.eval_score hq]
      exact simpler hg ty ht ds good card M x
    · left
      simp [Crit.sets,C,Crit.HoldsSets,Mut.graphSets,roleUnion,hq.treatment,hq.outcome]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (reducedCase hg ty ht hy ab good red ds)))))
  · intro Q _ i v hin hd ih
    exact GraphCond.Pruned.step Q i v hin hd ih

end

end StepOne

set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

noncomputable section
open IdTheory.SetTools

section Sets
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {t y c : ι} {A B : Finset ι}

def value (P : (∀ i, V i) → ℝ) (t y : ι) (A B : Finset ι)
    (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond P A {t} z *
    ∑ u : V t, cond P B (A ∪ {t}) (Function.update z t u) *
      (cond P {t} ∅ (Function.update z t u) *
       cond P {y} (B ∪ {t}) (Function.update z t u))

theorem singletonSum (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) (t : ι) :
    ∑ z ∈ off {t} x, f z = ∑ u : V t, f (Function.update x t u) := by
  rw [← insert_empty_eq, sum_off_insert (notMem_empty t), off_empty, sum_singleton]

/-- Removing a variable from A preserves the formula under either alternative of D 0. -/
theorem deleteA (hg : Acyclic G) (M : Model G V)
    (ha : c ∉ A) (hb : c ∉ B) (ct : c ≠ t) (cy : c ≠ y) (ta : t ∉ A)
    (d : DSep G B {c} (A ∪ {t}) ∨ DSep G {t} {c} A)
    (x : ∀ i, V i) :
    value M.joint t y (insert c A) B x = value M.joint t y A B x := by
  have hca : c ∉ A ∪ {t} := by simp [ha,ct]
  have hcb : c ∉ B ∪ {t} := by simp [hb,ct]
  have hcy : c ∉ ({y} : Finset ι) ∪ (B ∪ {t}) := by simp [hb,ct,cy]
  have hct : c ∉ ({t} : Finset ι) ∪ (∅ : Finset ι) := by simp [ct]
  unfold value
  rw [insert_union, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  let w := Function.update z t u
  have eq (v : V c) : Function.update (Function.update z c v) t u =
      Function.update w c v := Function.update_comm ct _ _ _
  simp only [eq, insert_union, condEq _ hcy, condEq _ hct]
  rcases d with d|d
  · have e (v : V c) : cond M.joint B (insert c (A ∪ {t}))
        (Function.update w c v) = cond M.joint B (A ∪ {t}) w := by
      rw [← singleton_union, markov hg M d, condEq _ (by simp [ha,hb,ct])]
    simp only [e, ← sum_mul, sumCond M hca]
    rfl
  · have ec (v : V c) : cond M.joint {c} (A ∪ {t}) (Function.update z c v) =
        cond M.joint {c} (A ∪ {t}) (Function.update w c v) := by
      have forget (q : ∀ i, V i) : cond M.joint {c} (A ∪ {t}) q =
          cond M.joint {c} A q := by
        rw [union_comm A]
        exact markov hg M d.symm q
      rw [forget,forget,← eq]
      exact (condEq M.joint (U := {c}) (W := A) (c := t) (by simp [ct.symm,ta]) _ _).symm
    have chain (v : V c) : cond M.joint (insert c A) {t} (Function.update z c v) =
        cond M.joint A {t} z * cond M.joint {c} (A ∪ {t}) (Function.update w c v) := by
      rw [← singleton_union,condChain M, condEq _ hca,ec]
    have total : (∑ v : V c, cond M.joint {c} (A ∪ {t}) (Function.update w c v) *
        cond M.joint B (insert c (A ∪ {t})) (Function.update w c v)) =
        cond M.joint B (A ∪ {t}) w := by
      have ch (q : ∀ i, V i) := condChain M {c} B (A ∪ {t}) q
      rw [union_comm B, singleton_union, singleton_union] at ch
      simp only [← ch]
      exact sumCond M (by simp [ha,hb,ct]) w
    simp only [chain]
    have e (a b c d : ℝ) : (a*b)*(c*d) = a*(b*c)*d := by ring
    simp only [e,← mul_sum,← sum_mul,total]
    dsimp only [w]
    ring

/-- Removing a variable from B preserves the formula under either alternative of D 1. -/
theorem deleteB (hg : Acyclic G) (M : Model G V)
    (ha : c ∉ A) (hb : c ∉ B) (ct : c ≠ t) (cy : c ≠ y)
    (d : DSep G A {c} (B ∪ {t}) ∨ DSep G {y} {c} (B ∪ {t}))
    (x : ∀ i, V i) :
    value M.joint t y A (insert c B) x = value M.joint t y A B x := by
  have hca : c ∉ A ∪ {t} := by simp [ha,ct]
  have hct : c ∉ ({t} : Finset ι) ∪ (∅ : Finset ι) := by simp [ct]
  unfold value
  rw [union_insert, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [condEq _ hca, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  let w := Function.update z t u
  have eq (v : V c) : Function.update (Function.update z c v) t u =
      Function.update w c v := Function.update_comm ct _ _ _
  simp only [eq,insert_union,condEq _ hct]
  have h := eliminatePair M (A := B) (D := A ∪ {t}) (Y := {y}) (E := B ∪ {t})
    (c := c) (by simp [ha,hb,ct]) (by simp [hb,ct,cy])
  have alt : (∀ q, cond M.joint {y} (insert c (B ∪ {t})) q =
        cond M.joint {y} (B ∪ {t}) q) ∨
      (∀ q, cond M.joint {c} (B ∪ (A ∪ {t})) q =
        cond M.joint {c} (B ∪ {t}) q) := by
    rcases d with d|d
    · right
      intro q
      rw [← union_assoc,union_comm B A,union_assoc]
      exact markov hg M d.symm q
    · left
      intro q
      simpa only [singleton_union] using markov hg M d q
  have e (p q r s : ℝ) : p * (q * (r * s)) = (p * r) * (q * s) := by ring
  simp only [e,← mul_sum,h alt]
  ring
end Sets

section Bindings
variable {n : ℕ} {G : Graph (Fin n)} {t y c : Fin n}
    {R : Fin 4 → Finset (Fin n)}

theorem apart (hr : Binding R t y) : t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧
    y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  have h01 := hr.disjoint 0 1 (by decide)
  have h02 := hr.disjoint 0 2 (by decide)
  have h03 := hr.disjoint 0 3 (by decide)
  have h12 := hr.disjoint 1 2 (by decide)
  have h13 := hr.disjoint 1 3 (by decide)
  simp only [hr.treatment,hr.outcome,disjoint_singleton_left,disjoint_singleton_right,
    mem_singleton] at h01 h02 h03 h12 h13
  exact ⟨Ne.symm h01,h02,h03,h12,h13,hr.disjoint 2 3 (by decide)⟩

theorem removed (hr : Binding R t y) (i : Fin 2) (c : Fin n) :
    Binding (remove R i c) t y := by
  have hsub (j) : remove R i c j ⊆ R j := by
    unfold remove
    by_cases h : j = i.succ.succ
    · subst j; simp only [Function.update_self]; exact sdiff_subset
    · rw [Function.update_of_ne h]
  refine ⟨?_,?_,fun a b ne => (hr.disjoint a b ne).mono (hsub a) (hsub b)⟩
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simpa [remove] using hr.treatment
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simpa [remove] using hr.outcome

theorem size_remove (i : Fin 2) (hc : c ∈ R i.succ.succ) :
    ((remove R i c) 2).card + ((remove R i c) 3).card < (R 2).card + (R 3).card := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change (Function.update R 2 (R 2 \ {c}) 2).card +
        (Function.update R 2 (R 2 \ {c}) 3).card < _
    rw [Function.update_self,Function.update_of_ne (by decide),← erase_eq]
    exact Nat.add_lt_add_right (card_erase_lt_of_mem hc) _
  · change (Function.update R 3 (R 3 \ {c}) 2).card +
        (Function.update R 3 (R 3 \ {c}) 3).card < _
    rw [Function.update_self,Function.update_of_ne (by decide),← erase_eq]
    exact Nat.add_lt_add_left (card_erase_lt_of_mem hc) _

theorem readF {card : Fin n → ℕ} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = value P t y (R 2) (R 3) x := by
  simp only [F,Formula.bindSets,SetFormula.eval_sum,SetFormula.eval_mul,
    SetFormula.eval_prob,biUnion_insert,singleton_biUnion,biUnion_empty,
    hr.treatment,hr.outcome]
  change (∑ z ∈ off (R 2 ∪ R 3) x, _ * ∑ w ∈ off {t} z, _) = _
  simp only [singletonSum,value,union_comm {t}]

-- Rewrite the rule criteria as separations of the remaining sets.
theorem dropA_iff (hr : Binding R t y) :
    (D 0).HoldsSets G (isolateRole R 0 c) ↔
    DSep G (R 3) {c} ((R 2 \ {c}) ∪ {t}) ∨ DSep G {t} {c} (R 2 \ {c}) := by
  have h0 : isolateRole R 0 c 0 = {t} := (removed hr 0 c).treatment
  have h2 : isolateRole R 0 c 2 = R 2 \ {c} := by
    change Function.update R 2 (R 2 \ {c}) 2 = _
    exact Function.update_self _ _ _
  have h3 : isolateRole R 0 c 3 = R 3 := by
    change Function.update R 2 (R 2 \ {c}) 3 = _
    rw [Function.update_of_ne (by decide)]
  have h4 : isolateRole R 0 c 4 = {c} := Fin.snoc_last _ _
  simp [D,Crit.HoldsSets,Mut.graphSets,roleUnion,h0,h2,h3,h4,union_comm]

theorem dropB_iff (hr : Binding R t y) :
    (D 1).HoldsSets G (isolateRole R 1 c) ↔
    DSep G (R 2) {c} ((R 3 \ {c}) ∪ {t}) ∨
    DSep G {y} {c} ((R 3 \ {c}) ∪ {t}) := by
  have h0 : isolateRole R 1 c 0 = {t} := (removed hr 1 c).treatment
  have h1 : isolateRole R 1 c 1 = {y} := (removed hr 1 c).outcome
  have h2 : isolateRole R 1 c 2 = R 2 := by
    change Function.update R 3 (R 3 \ {c}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 c 3 = R 3 \ {c} := by
    change Function.update R 3 (R 3 \ {c}) 3 = _
    exact Function.update_self _ _ _
  have h4 : isolateRole R 1 c 4 = {c} := Fin.snoc_last _ _
  simp [D,Crit.HoldsSets,Mut.graphSets,roleUnion,h0,h1,h2,h3,h4,union_comm]

theorem preserve {card : Fin n → ℕ} (hg : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (hc : c ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i c))
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i c)).eval M.joint x := by
  rw [readF hr,readF (removed hr i c)]
  obtain ⟨_,ta,tb,ya,yb,ab⟩ := apart hr
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change c ∈ R 2 at hc
    change value _ _ _ _ _ _ = value _ _ _
      (Function.update R 2 (R 2 \ {c}) 2) (Function.update R 2 (R 2 \ {c}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have h := deleteA hg M (by simp : c ∉ R 2 \ {c}) (disjoint_left.mp ab hc)
      (ne_of_mem_of_not_mem hc ta) (ne_of_mem_of_not_mem hc ya) (fun h => ta (sdiff_subset h)) ((dropA_iff hr).mp hd) x
    rwa [← erase_eq,insert_erase hc,erase_eq] at h
  · change c ∈ R 3 at hc
    change value _ _ _ _ _ _ = value _ _ _
      (Function.update R 3 (R 3 \ {c}) 2) (Function.update R 3 (R 3 \ {c}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have h := deleteB hg M (disjoint_right.mp ab hc) (by simp : c ∉ R 3 \ {c})
      (ne_of_mem_of_not_mem hc tb) (ne_of_mem_of_not_mem hc yb) ((dropB_iff hr).mp hd) x
    rwa [← erase_eq,insert_erase hc,erase_eq] at h

theorem removeValid (hg : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (hc : c ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i c))
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    SetFormula.ValidAll G (F.bindSets (remove R i c)) t y := by
  intro card M x
  rw [← preserve hg hr i hc hd, hv card M x]
end Bindings
section Averaging
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {t y : ι} {A B : Finset ι}

/-- A conditional is constant across assignments to disjoint variables. -/
theorem condOff (P : (∀ i, V i) → ℝ) {U D B : Finset ι}
    (hd : Disjoint B (U ∪ D)) {w z : ∀ i, V i} (hw : w ∈ off B z) :
    cond P U D w = cond P U D z := by
  apply cond_congr
  have h : ∀ i ∉ B, w i = z i := by simpa only [off,mem_filter,mem_univ,true_and] using hw
  exact fun i hi => h i (disjoint_right.mp hd hi)

/-- Updating a variable outside the summation set changes just its fixed value. -/
theorem sumOff_update {B : Finset ι} {t : ι} (ht : t ∉ B)
    (z : ∀ i, V i) (u : V t) (f : (∀ i, V i) → ℝ) :
    (∑ w ∈ off B z, f (Function.update w t u)) =
      ∑ w ∈ off B (Function.update z t u), f w := by
  have mem {w z : ∀ i, V i} : w ∈ off B z ↔ ∀ i ∉ B, w i = z i := by
    simp only [off,mem_filter,mem_univ,true_and]
  apply sum_nbij' (fun w => Function.update w t u) (fun w => Function.update w t (z t))
  · intro w hw
    rw [mem] at hw ⊢
    intro i hi
    by_cases e : i = t
    · subst i; simp
    · simp only [Function.update_of_ne e]; exact hw i hi
  · intro w hw
    rw [mem] at hw ⊢
    intro i hi
    by_cases e : i = t
    · subst i; simp
    · simpa only [Function.update_of_ne e] using hw i hi
  · intro w hw
    rw [Function.update_idem,← (mem.mp hw) t ht, Function.update_eq_self]
  · intro w hw
    rw [Function.update_idem]
    have e : w t = u := by simpa only [Function.update_self] using (mem.mp hw) t ht
    rw [← e,Function.update_eq_self]
  · intro w _
    rfl

theorem totalSet (M : Model G V) {B U D : Finset ι}
    (hb : Disjoint B (U ∪ D)) (z : ∀ i, V i) :
    (∑ w ∈ off B z, cond M.joint B D w * cond M.joint U (B ∪ D) w) =
      cond M.joint U D z := by
  have d : Disjoint B D := hb.mono_right subset_union_right
  have m : Disjoint B (U ∪ D) := hb
  have ch (w : ∀ i, V i) := condChain M B U D w
  simp_rw [← ch]
  simp only [cond,union_assoc,union_comm U B]
  have eq (w : ∀ i, V i) (hw : w ∈ off B z) : marg M.joint D w = marg M.joint D z := by
    apply marg_congr
    have h : ∀ i ∉ B, w i = z i := by simpa [off] using hw
    exact fun i hi => h i (disjoint_right.mp d hi)
  rw [show (∑ w ∈ off B z, marg M.joint (B ∪ (U ∪ D)) w / marg M.joint D w) =
      (∑ w ∈ off B z, marg M.joint (B ∪ (U ∪ D)) w) / marg M.joint D z by
        rw [sum_div]; exact sum_congr rfl fun w hw => by rw [eq w hw]]
  rw [sumMargSet M.joint hb]

noncomputable def frontValue (P : (∀ i, V i) → ℝ) (t y : ι) (A : Finset ι)
    (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off A x, cond P A {t} z * ∑ u : V t,
    cond P {t} ∅ (Function.update z t u) *
      cond P {y} (A ∪ {t}) (Function.update z t u)

/-- W_1 reduces Shape51 to front-door averaging over A. -/
theorem viaFirstValue (hg : Acyclic G) (M : Model G V)
    (ab : Disjoint A B) (tb : t ∉ B) (yb : y ∉ B)
    (d : DSep G {y} A (B ∪ {t})) (x : ∀ i, V i) :
    value M.joint t y A B x = frontValue M.joint t y A x := by
  have integrate (z : ∀ i, V i) (u : V t) :
      (∑ w ∈ off B z, cond M.joint B (A ∪ {t}) (Function.update w t u) *
        (cond M.joint {t} ∅ (Function.update w t u) *
          cond M.joint {y} (B ∪ {t}) (Function.update w t u))) =
      cond M.joint {t} ∅ (Function.update z t u) *
        cond M.joint {y} (A ∪ {t}) (Function.update z t u) := by
    rw [sumOff_update tb z u (fun w => cond M.joint B (A ∪ {t}) w *
      (cond M.joint {t} ∅ w * cond M.joint {y} (B ∪ {t}) w))]
    have ec (w : ∀ i, V i) (hw : w ∈ off B (Function.update z t u)) :
        cond M.joint {t} ∅ w = cond M.joint {t} ∅ (Function.update z t u) :=
      condOff _ (by simpa using tb) hw
    have ey (w : ∀ i, V i) : cond M.joint {y} (B ∪ (A ∪ {t})) w =
        cond M.joint {y} (B ∪ {t}) w := by
      rw [← union_assoc,union_comm B A,union_assoc]
      exact markov hg M d w
    calc
      _ = cond M.joint {t} ∅ (Function.update z t u) *
          ∑ w ∈ off B (Function.update z t u), cond M.joint B (A ∪ {t}) w *
            cond M.joint {y} (B ∪ (A ∪ {t})) w := by
        rw [mul_sum]
        exact sum_congr rfl fun w hw => by rw [ec w hw,ey]; ring
      _ = _ := by rw [totalSet M (by simp [ab.symm,tb,yb])]
  rw [value,frontValue,splitSum ab]
  refine sum_congr rfl fun z _ => ?_
  calc
    _ = cond M.joint A {t} z * ∑ w ∈ off B z,
        ∑ u : V t, cond M.joint B (A ∪ {t}) (Function.update w t u) *
          (cond M.joint {t} ∅ (Function.update w t u) *
            cond M.joint {y} (B ∪ {t}) (Function.update w t u)) := by
      rw [mul_sum]
      exact sum_congr rfl fun w hw => by rw [condOff _ (by simp [ab.symm,tb]) hw]
    _ = _ := by rw [sum_comm]; simp only [integrate]
end Averaging

section Steps
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {R : Fin 4 → Finset (Fin n)}

def firstRoles (R : Fin 4 → Finset (Fin n)) := regroup ![[0], [1], [2], []] R
def secondRoles (R : Fin 4 → Finset (Fin n)) := regroup ![[0], [1], [3], [2]] R

theorem bindFirst (hr : Binding R t y) : Binding (firstRoles R) t y := by
  have h0 : firstRoles R 0 = R 0 := by simp [firstRoles,regroup,roleUnion]
  have h1 : firstRoles R 1 = R 1 := by simp [firstRoles,regroup,roleUnion]
  have h2 : firstRoles R 2 = R 2 := by simp [firstRoles,regroup,roleUnion]
  have h3 : firstRoles R 3 = ∅ := by simp [firstRoles,regroup,roleUnion]
  refine ⟨h0.trans hr.treatment,h1.trans hr.outcome,?_⟩
  intro i j hij
  rcases ((show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i) with rfl|rfl|rfl|rfl <;>
    rcases ((show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) j) with rfl|rfl|rfl|rfl <;>
    simp only [h0,h1,h2,h3] <;> first | exact hr.disjoint _ _ hij | simp_all

theorem bindSecond (hr : Binding R t y) : Binding (secondRoles R) t y := by
  have h (i : Fin 4) : secondRoles R i = R (![0,1,3,2] i) := by
    rcases ((show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i) with rfl|rfl|rfl|rfl <;>
      simp [secondRoles,regroup,roleUnion]
  refine ⟨by simpa [h] using hr.treatment,by simpa [h] using hr.outcome,?_⟩
  intro i j hij
  rw [h,h]
  exact hr.disjoint _ _ ((show Function.Injective (![0,1,3,2] : Fin 4 → Fin 4) by decide).ne hij)

theorem first_eval {card : Fin n → ℕ} (hr : Binding R t y)
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (StepOne.F.bindSets (firstRoles R)).eval M.joint x = frontValue M.joint t y (R 2) x := by
  have h0 := (bindFirst hr).treatment
  have h1 := (bindFirst hr).outcome
  have h2 : firstRoles R 2 = R 2 := by simp [firstRoles,regroup,roleUnion]
  have h3 : firstRoles R 3 = ∅ := by simp [firstRoles,regroup,roleUnion]
  have ce (w : ∀ i, Fin (card i)) : cond M.joint ∅ {t} w = 1 := by
    unfold cond
    rw [empty_union]
    exact div_self (SetTools.massPos M _ _)
  simp only [StepOne.F,Formula.bindSets,SetFormula.eval_sum,SetFormula.eval_mul,
    SetFormula.eval_prob,biUnion_insert,singleton_biUnion,biUnion_empty,
    h0,h1,h2,h3,union_empty,ce,one_mul]
  unfold frontValue
  apply sum_congr rfl
  intro z _
  congr 1
  change (∑ w ∈ off {t} z, _) = _
  rw [singletonSum]
  simp only [union_comm {t}]
end Steps
section Reduction
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {R : Fin 4 → Finset (Fin n)}

/-- Neither rule D can remove a variable. -/
def Reduced (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) : Prop :=
  ∀ (i : Fin 2) (c : Fin n), c ∈ R i.succ.succ →
    ¬ (D i).HoldsSets G (isolateRole R i c)

/-- The necessity conclusion is established whenever W_1 holds. -/
theorem necessary_of_first_step (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hw : W_1.HoldsSets G R) : H n G R := by
  apply GraphCond.Pruned.base
  right
  left
  refine ⟨hw,?_⟩
  change StepOne.H n G (firstRoles R)
  apply StepOne.necessary n G hg (firstRoles R) t y (bindFirst hr)
  intro card M x
  rw [first_eval hr]
  obtain ⟨_,_,tb,_,yb,ab⟩ := apart hr
  have d : DSep G {y} (R 2) (R 3 ∪ {t}) := by
    simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using hw
  rw [← viaFirstValue hg M ab tb yb d, ← readF hr]
  exact hv card M x

/-- W_2 contains W_1, so the preceding reduction also covers W_2. -/
theorem necessary_of_second_step (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hw : W_2.HoldsSets G R) : H n G R :=
  necessary_of_first_step hg hr hv hw.2

/-- The base criterion of Shape51 forces W_1 after all D removals are exhausted. -/
theorem reduced_criterion (hr : Binding R t y) (red : Reduced G R)
    (hc : C.HoldsSets G R) : W_1.HoldsSets G R := by
  have decode :
      ((¬ t ∈ ancestors G {y}) ∧
        (DSep G {t} (R 2) ∅ ∨ DSep G (R 2) (R 3) {t} ∨ DSep G (R 3) {y} {t})) ∨
      ((¬ t ∈ ancestors (bar G (R 2)) {y}) ∧
        DSep (under G {t}) {t} (R 2) ∅ ∧
        DSep (under G (R 2)) (R 2) {y} {t} ∧
        DSep G (R 2) {y} (R 3 ∪ {t})) := by
    simpa [C,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using hc
  have goal_iff : W_1.HoldsSets G R ↔ DSep G {y} (R 2) (R 3 ∪ {t}) := by
    simp [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome]
  rw [goal_iff]
  rcases decode with ⟨_,d|d|d⟩ | ⟨_,_,_,d⟩
  · have ae : R 2 = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨c,hc⟩
      apply red 0 c hc
      apply (dropA_iff hr).mpr
      right
      simpa only [union_empty,erase_eq] using sepMove d hc
    rw [ae]
    exact sepEmpty G {y} (R 3 ∪ {t})
  · have be : R 3 = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨c,hc⟩
      apply red 1 c hc
      apply (dropB_iff hr).mpr
      left
      simpa only [erase_eq] using sepMove d hc
    -- Once B is empty, every member of A obeys the first removal rule.
    have ae : R 2 = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨c,hc⟩
      apply red 0 c hc
      apply (dropA_iff hr).mpr
      left
      rw [be]
      exact (sepEmpty G {c} ((R 2 \ {c}) ∪ {t})).symm
    rw [ae]
    exact sepEmpty G {y} (R 3 ∪ {t})
  · have be : R 3 = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨c,hc⟩
      apply red 1 c hc
      apply (dropB_iff hr).mpr
      right
      simpa only [erase_eq] using sepMove d.symm hc
    have ae : R 2 = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨c,hc⟩
      apply red 0 c hc
      apply (dropA_iff hr).mpr
      left
      rw [be]
      exact (sepEmpty G {c} ((R 2 \ {c}) ∪ {t})).symm
    rw [ae]
    exact sepEmpty G {y} (R 3 ∪ {t})
  · exact d.symm

/-- The case A = ∅ is fully covered by the first step. -/
theorem necessary_emptyA (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (ha : R 2 = ∅) : H n G R := by
  apply necessary_of_first_step hg hr hv
  simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome,ha] using
    sepEmpty G {y} (R 3 ∪ {t})

/-- When B = ∅, every remaining member of A can be removed. -/
theorem necessary_emptyB (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hb : R 3 = ∅) : H n G R := by
  induction hm : (R 2).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases ha : R 2 = ∅
    · exact necessary_emptyA hg hr hv ha
    obtain ⟨c,hc⟩ := ne_empty_iff_nonempty.mp ha
    have hd : (D 0).HoldsSets G (isolateRole R 0 c) := by
      apply (dropA_iff hr).mpr
      left
      rw [hb]
      exact (sepEmpty G {c} ((R 2 \ {c}) ∪ {t})).symm
    apply GraphCond.Pruned.step R 0 c hc hd
    have lt : (remove R 0 c 2).card < m := by
      change (Function.update R 2 (R 2 \ {c}) 2).card < _
      rw [Function.update_self,← erase_eq]
      exact (card_erase_lt_of_mem hc).trans_eq hm
    exact ih _ lt (removed hr 0 c) (removeValid hg hr 0 hc hd hv)
      (by simpa [remove] using hb) rfl

/-- The four failed tests for removal at a reduced binding. -/
theorem reduced_iff (hr : Binding R t y) : Reduced G R ↔
    (∀ c ∈ R 2, ¬ DSep G (R 3) {c} ((R 2 \ {c}) ∪ {t}) ∧
      ¬ DSep G {t} {c} (R 2 \ {c})) ∧
    (∀ c ∈ R 3, ¬ DSep G (R 2) {c} ((R 3 \ {c}) ∪ {t}) ∧
      ¬ DSep G {y} {c} ((R 3 \ {c}) ∪ {t})) := by
  constructor
  · intro red
    exact ⟨fun c hc => not_or.mp (fun d => red 0 c hc ((dropA_iff hr).mpr d)),
      fun c hc => not_or.mp (fun d => red 1 c hc ((dropB_iff hr).mpr d))⟩
  · rintro ⟨a,b⟩ i c hc hd
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact not_or.mpr (a c hc) ((dropA_iff hr).mp hd)
    · exact not_or.mpr (b c hc) ((dropB_iff hr).mp hd)

/-- Induct on the sum of the set sizes until no variable can be removed. -/
theorem reduced_suffices
    (base : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Reduced G R →
        C.HoldsSets G R ∨ W_1.HoldsSets G R ∨ W_2.HoldsSets G R) :
    Formula.SetNecessary F H := by
  intro n G hg R t y hr hv
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ (i : Fin 2) (c : Fin n), c ∈ R i.succ.succ ∧
        (D i).HoldsSets G (isolateRole R i c)
    · obtain ⟨i,c,hc,hd⟩ := rem
      apply GraphCond.Pruned.step R i c hc hd
      exact ih _ ((size_remove i hc).trans_eq hm) (remove R i c) (removed hr i c)
        (removeValid hg hr i hc hd hv) rfl
    · have red : Reduced G R := by
        intro i c hc hd
        exact rem ⟨i,c,hc,hd⟩
      rcases base n G hg R t y hr hv red with hc|hw|hw
      · exact necessary_of_first_step hg hr hv (reduced_criterion hr red hc)
      · exact necessary_of_first_step hg hr hv hw
      · exact necessary_of_second_step hg hr hv hw

/-- It suffices to establish the first step on reduced bindings. -/
theorem reduced_first_step_suffices
    (base : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Reduced G R → W_1.HoldsSets G R) :
    Formula.SetNecessary F H := by
  apply reduced_suffices
  intro n G hg R t y hr hv red
  exact Or.inr (Or.inl (base n G hg R t y hr hv red))

/-- Restate the first step as a separation of sets. -/
theorem reduced_separation_suffices
    (base : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Reduced G R →
        DSep G {y} (R 2) (R 3 ∪ {t})) : Formula.SetNecessary F H := by
  apply reduced_first_step_suffices
  intro n G hg R t y hr hv red
  simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using
    base n G hg R t y hr hv red

end Reduction

end

noncomputable section
open IdTheory.SetTools
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace Tags
section Probabilities

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {t : ι} {U W Y Z : Finset ι}

theorem off_eq {z x : ∀ j, V j} (hz : z ∈ off U x) :
    ∀ i ∉ U, z i = x i := (mem_filter.mp hz).2

end Probabilities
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

theorem sum_cond_set {A Y W : Finset ι}
    (hAY : Disjoint A Y) (hAW : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint (A ∪ Y) W z = cond M.joint Y W x := by
  unfold cond
  rw [union_assoc, ← sum_marg_set M.joint (disjoint_union_right.mpr ⟨hAY, hAW⟩) x,
    Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [marg_congr M.joint W (fixed_off hAW hz)]

theorem weights_one {A W : Finset ι} (hAW : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A W z = 1 := by
  simpa [cond, div_self (marg_ne M W x)] using
    sum_cond_set M (disjoint_empty_right A) hAW x

end Probability
section Sets

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)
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

section Obstacles

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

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

variable {a : Fin n} {H : Finset (Fin n)}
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

structure Group3 (G : Graph (Fin n)) (A : Finset (Fin n)) (t y : Fin n) where
  H : Finset (Fin n)
  E : Finset (Fin n × Fin n)
  start : y ∈ H
  edge : ∀ e ∈ E, e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  exit : ∀ i ∈ H, i ∉ A → i ≠ y → ∃ j, (i,j) ∈ E
  connected : ∀ S ⊆ H, y ∈ S → (∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S) → S = H

noncomputable def flag3 (N : Group3 G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (i : Fin n) (w : Scene n m) : ℝ :=
  if i ∈ N.H then K i (core ∘ w) *
    ((if i = y then tint (w y) y else 1) * signs N.E (tint ∘ w) i) else 0

theorem flag3_prod (N : Group3 G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (S : Finset (Fin n)) (hs : S ⊆ N.H)
    (w : Scene n m) :
    (∏ i ∈ S, flag3 N K i w) = (∏ i ∈ S, K i (core ∘ w)) *
    ((if y ∈ S then tint (w y) y else 1) * ∏ i ∈ S, signs N.E (tint ∘ w) i) := by
  unfold flag3
  rw [prod_congr rfl (fun i hi => ite_eq_left (hs hi))]
  simp only [prod_mul_distrib,prod_ite_eq']

theorem flag3_all (N : Group3 G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (w : Scene n m) :
    tint (w y) y * (∏ i ∈ N.H, flag3 N K i w) = ∏ i ∈ N.H, K i (core ∘ w) := by
  have sq (a b : Fin n) : tint (w a) b * tint (w a) b = 1 := by
    unfold tint; split <;> norm_num
  rw [flag3_prod N K _ Subset.rfl,ite_eq_left N.start, signs_prod]
  have eq : (∏ e ∈ N.E,
    ((if e.1 ∈ N.H then tint (w e.1) e.2 else 1) *
    (if e.2 ∈ N.H then tint (w e.1) e.2 else 1))) = 1 := by
    apply prod_eq_one
    intro e he
    rw [ite_eq_left (N.edge e he).1,ite_eq_left (N.edge e he).2.1,sq]
  simp only [Function.comp_apply,eq,mul_one]
  rw [mul_left_comm, sq, mul_one]

theorem no_loop8 (hG : Acyclic G) (N : Group3 G A t y) (i : Fin n) :
    (i,i) ∉ N.E := by
  obtain ⟨r,hr⟩ := hG
  exact fun h => lt_irrefl _ (hr i i (N.edge _ h).2.2.2)

theorem flag3_zero (hG : Acyclic G) (hy : y ∉ A)
    (N : Group3 G A t y) (K : Fin n → (Fin n → Fin m) → ℝ)
    (S : Finset (Fin n)) (ne : S ≠ N.H)
    (D : Finset (Scene n m)) (P : Scene n m → ℝ)
    (hD : ∀ i ∉ A, i ∈ N.H → ∀ j w, w ∈ D → reverseBit w i j ∈ D)
    (hP : ∀ i ∉ A, i ∈ N.H → ∀ j w, P (reverseBit w i j) = P w) :
    ∑ w ∈ D, tint (w y) y * P w * ∏ i ∈ S, flag3 N K i w = 0 := by
  classical
  by_cases sub : S ⊆ N.H
  case neg =>
    obtain ⟨i,hi,ni⟩ := not_subset.mp sub
    exact sum_eq_zero fun w _ => by rw [prod_eq_zero hi (by simp [flag3,ni]),mul_zero]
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
    have yy : (y,y) ≠ (i,j) := fun h => no_loop8 hG N y (h.symm ▸ e)
    rw [flag3_prod _ _ _ sub,flag3_prod N K S sub w, hP i ia it, r.2.1, r.2.2.2 _ _ yy,
      sign_cut (bit' := tint ∘ reverseBit w i j) (bit := tint ∘ w) S e cut r.2.2.1 r.2.2.2]
    ring
  · have yt := nt y N.start
    apply vanish D _ (fun w => reverseBit w y y) (fun w => (reverse_prop w y y).1) (hD y hy yt y)
    intro w
    have r := reverse_prop w y y
    rw [flag3_prod _ _ _ sub,flag3_prod N K S sub w, hP y hy yt, r.2.1, r.2.2.1,ite_eq_right ys]
    have eq (i : Fin n) : signs N.E (tint ∘ reverseBit w y y) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      have h : (e.1,e.2) ≠ (y,y) := fun h => no_loop8 hG N y (h ▸ he)
      simp only [Function.comp_apply,r.2.2.2 _ _ h]
    simp only [eq,ys,ite_false]
    ring

theorem flag3_local (N : Group3 G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (i : Fin n) (w w' : Scene n m) (h : ∀ j ∈ insert i (G i), w j = w' j) :
    flag3 N K i w = flag3 N K i w' := by
  have s : signs N.E (tint ∘ w) i = signs N.E (tint ∘ w') i := by
    apply prod_congr rfl
    intro e he
    by_cases ei : i = e.1
    · rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert.mpr (Or.inl ei.symm))]
    by_cases ej : i = e.2
    · subst i
      rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert_of_mem (N.edge _ he).2.2.2)]
    simp [ei,ej]
  unfold flag3
  rw [s,loc i (core ∘ w) (core ∘ w') (fun j hj => congrArg core (h j hj))]
  by_cases e : i = y
  · subst i; rw [h y (mem_insert_self _ _)]
  simp [e]

theorem flag3_bound (N : Group3 G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
    (bound : ∀ i w, |K i w| ≤ 1) (i : Fin n) (w : Scene n m) :
    -1 ≤ flag3 N K i w := by
  have abs (a b : Fin n) : |tint (w a) b| = 1 := by
    unfold tint; split <;> norm_num
  apply (abs_le.mp (show |flag3 N K i w| ≤ 1 from ?_)).1
  unfold flag3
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

theorem flag3_norm (hG : Acyclic G) (N : Group3 G A t y)
    (M : Model G (fun _ => Fin m)) (K : Fin n → (Fin n → Fin m) → ℝ)
    (norm : ∀ i ∈ N.H, i ∈ A → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0)
    (i : Fin n) (w : Scene n m) :
    ∑ v, (wide M).cpt i w v * flag3 N K i (Function.update w i v) = 0 := by
  classical
  by_cases hi : i ∈ N.H
  case neg => simp [flag3,hi]
  by_cases ha : i ∈ A ∧ i ≠ y
  · have sig (v) : signs N.E (tint ∘ Function.update w i v) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      have ni : e.1 ≠ i := ne_of_mem_of_not_mem ha.1 (N.edge e he).2.2.1 |>.symm
      simp only [Function.comp_apply,Function.update_of_ne ni]
    simp only [flag3,ite_eq_left hi,ite_eq_right ha.2,sig,wide,one_mul,core_update]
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
  change _ = -(_ * flag3 N K i z)
  simp only [flag3,ite_eq_left hi,h.2.1]
  rcases hj with ⟨rfl,rfl⟩|⟨e,iy⟩
  · have sig : signs N.E (tint ∘ reverseBit z j j) j = signs N.E (tint ∘ z) j := by
      apply prod_congr rfl
      intro a he
      have ne : (a.1,a.2) ≠ (j,j) := fun h => no_loop8 hG N j (h ▸ he)
      simp only [Function.comp_apply,h.2.2.2 _ _ ne]
    rw [sig]; simp [h.2.2.1]
  · have ji : j ≠ i := fun e' => no_loop8 hG N i (e' ▸ e)
    have sig := sign_cut (bit' := tint ∘ reverseBit z i j) (bit := tint ∘ z) {i} e
      (by simp [ji]) h.2.2.1 h.2.2.2
    rw [prod_singleton,prod_singleton] at sig
    simp [iy,sig]

end Obstacles

section
variable {n m : ℕ} {G : Graph (Fin n)}
    {t y a : Fin n} {A B H Z : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

abbrev Net (G : Graph (Fin n)) (m : ℕ) := Model G (fun _ => Fin m)
noncomputable def pinned (M : Net G m) (Z : Finset (Fin n)) (a : Fin n) (x w : Vec n m) :=
  if ∀ i ∈ Z, w i = x i then M.joint w / M.cpt a w (w a) else 0

end
section
variable {n m : ℕ} {G : Graph (Fin n)}
    {t a : Fin n} {A B Z : Finset (Fin n)}
theorem offUpdate {i : Fin n} (hi : i ∉ A) (x : Vec n m) (u : Fin m)
    (f : Vec n m → ℝ) :
    ∑ z ∈ off A (Function.update x i u), f z =
      ∑ z ∈ off A x, f (Function.update z i u) := by
  symm
  apply sum_nbij' (fun z => Function.update z i u) (fun z => Function.update z i (x i))
  · intro z hz
    simp only [off,mem_filter,mem_univ,true_and]
    intro j hj
    by_cases h : j = i
    · simp [h]
    simp only [Function.update_of_ne h,off_eq hz j hj]
  · intro z hz
    simp only [off,mem_filter,mem_univ,true_and]
    intro j hj
    by_cases h : j = i
    · simp [h]
    simp only [Function.update_of_ne h,off_eq hz j hj]
  · intro z hz
    rw [Function.update_idem,← off_eq hz i hi,Function.update_eq_self]
  · intro z hz
    have e : z i = u := (off_eq hz i hi).trans (Function.update_self _ _ _)
    rw [Function.update_idem,← e,Function.update_eq_self]
  · exact fun _ _ => rfl

end
namespace Flow
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y i a : Fin n} {A B S J Z H : Finset (Fin n)}

structure Plan (A B S J Z : Finset (Fin n)) : Prop where
  ab : Disjoint A B
  src : Disjoint A S
  prev : Disjoint B J
  pf : Disjoint A J
  az : A ⊆ Z
  bz : Disjoint B Z

noncomputable def mass (M : Net G m) (A B S J : Finset (Fin n)) (x : Vec n m) :=
    ∑ z ∈ off B x, cond M.joint A S z * cond M.joint B J z

theorem norm (p : Plan A B S J Z) (M : Net G m) (x : Vec n m) :
    ∑ z ∈ off (A ∪ B) x, cond M.joint A S z * cond M.joint B J z = 1 := by
  rw [union_comm,splitSum p.ab.symm,← weights_one M p.prev x]
  refine sum_congr rfl fun z hz => ?_
  conv_rhs => rw [← one_mul (cond _ _ _ z),← weights_one M p.src z,sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [cond_congr M.joint B J (fixed_off (disjoint_union_right.mpr ⟨p.ab,p.pf⟩) hw)]

theorem flatten (p : Plan A B S J Z) (M : Net G m) (x : Vec n m) (f : Vec n m → ℝ)
    (hf : ∀ w z, (∀ i ∈ Z, w i = z i) → f w = f z) :
    (∑ z ∈ off (A ∪ B) x, (cond M.joint A S z * cond M.joint B J z) * f z) =
    ∑ w ∈ off A x, mass M A B S J w * f w := by
  rw [splitSum p.ab]
  refine sum_congr rfl fun w _ => ?_
  rw [mass,sum_mul]
  exact sum_congr rfl fun z hz => by rw [hf z w (fixed_off p.bz hz)]

def Same (G : Graph (Fin n)) (y a : Fin n) (A B S J Z : Finset (Fin n)) :=
  ∀ m (M : Net G m) (x u : Vec n m), (∀ i, i ≠ a → u i = x i) → ∀ v,
    (∑ z ∈ off A x, mass M A B S J z * cond M.joint {y} Z (Function.update z y v)) =
    ∑ z ∈ off A u, mass M A B S J z * cond M.joint {y} Z (Function.update z y v)

theorem expect (p : Plan A B S J Z) (hy : y ∉ Z) (hv : Same G y a A B S J Z)
    (M : Net G m) (x u : Vec n m) (hx : ∀ i, i ≠ a → u i = x i) (g : Fin m → ℝ) :
    (∑ z ∈ off (A ∪ B) x, (cond M.joint A S z * cond M.joint B J z) *
      (marg (fun w => g (w y) * M.joint w) Z z / marg M.joint Z z)) =
    ∑ z ∈ off (A ∪ B) u, (cond M.joint A S z * cond M.joint B J z) *
      (marg (fun w => g (w y) * M.joint w) Z z / marg M.joint Z z) := by
  have e (r : Vec n m) :
      (∑ z ∈ off (A ∪ B) r, (cond M.joint A S z * cond M.joint B J z) *
        (marg (fun w => g (w y) * M.joint w) Z z / marg M.joint Z z)) =
      ∑ v, g v * ∑ z ∈ off A r, mass M A B S J z * cond M.joint {y} Z (Function.update z y v) := by
    rw [flatten p M _ _ (by intros w z h; rw [marg_congr _ Z h,marg_congr _ Z h])]
    simp only [mul_sum]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun z _ => ?_
    rw [← test_marginal _ _ _ hy _,sum_div,mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [cond,singleton_union,marg_congr M.joint Z (z := Function.update z y v)
      (z' := z) (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi hy) _ _)]
    ring
  rw [e,e]
  simp only [hv m M x u hx]

theorem transfer (p : Plan A B S J Z) (hy : y ∉ Z) (an : a ∉ A ∪ B)
    (hv : Same G y a A B S J Z)
    (M : Model G (fun _ => Fin m)) (g : Fin m → ℝ)
    (x : Vec n m) (v : Fin m) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ _j, Fin m) → Fin m → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) Z z = 0) :
    (∑ z ∈ off (A ∪ B) x, (cond M.joint A S z * cond M.joint B J z) *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) Z z /
        marg M.joint Z z)) =
    ∑ z ∈ off (A ∪ B) (Function.update x a v), (cond M.joint A S z * cond M.joint B J z) *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) Z z /
        marg M.joint Z z) := by
  classical
  let f (w : ∀ i, Fin m) (i : Fin n) := L i w (w i)
  let K (s : ℝ) (w : ∀ i, Fin m) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin m) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin m) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) Z z
  have expn (s : ℝ) (w : ∀ i, Fin m) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin m) :
      marg (fun w => g (w y) * P s w) Z z = (1-s)^H.card * q z := by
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

  let u (z : Vec n m) := Function.update z a v
  let r (z : Vec n m) (s : ℝ) := marg (P s) (A ∪ S) z * marg (P s) (B ∪ J) z * q z
  let d (z : Vec n m) (s : ℝ) := marg (P s) S z * marg (P s) J z * marg (P s) Z z
  let num (z : Vec n m) (s : ℝ) := r z s * d (u z) s - r (u z) s * d z s
  let den (z : Vec n m) (s : ℝ) := d z s * d (u z) s
  have dp (z s) (hs : 0 < s) (he : s ≤ 1) : 0 < d z s := by
    obtain ⟨W,e⟩ := ex s hs he
    unfold d
    rw [← e]
    exact mul_pos (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)) (positive_margin _ _ _)
  have frac (z s) (hs : 0 < s) (he : s ≤ 1) : num z s / den z s =
      (cond (P s) A S z * cond (P s) B J z) * (q z / marg (P s) Z z) -
      (cond (P s) A S (u z) * cond (P s) B J (u z)) * (q (u z) / marg (P s) Z (u z)) := by
    simp only [cond,div_mul_div_comm]
    change _ = r z s / d z s - r (u z) s / d (u z) s
    rw [div_sub_div _ _ (dp _ _ hs he).ne' (dp _ _ hs he).ne',mul_comm (d z s) (r (u z) s)]
  have pr (z) : Pol (r z) := pol_mul (pol_mul (pol _ _) (pol _ _)) ⟨0,deg_const 0 _⟩
  have pd (z) : Pol (d z) := pol_mul (pol_mul (pol _ _) (pol _ _)) (pol _ _)
  have pn (z) : Pol (num z) := by
    have hn := pol_mul (show Pol (fun _ => (-1:ℝ)) from ⟨0,deg_const 0 _⟩) (pol_mul (pr (u z)) (pd z))
    simpa only [num,sub_eq_add_neg,neg_one_mul] using pol_add (pol_mul (pr z) (pd (u z))) hn
  have h : ∑ z ∈ off (A ∪ B) x, num z 1 / den z 1 = 0 := by
    apply interpolate_sum _ num den (fun _ => 0) pn
      (fun z => pol_mul (pd z) (pd (u z)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs he
      obtain ⟨N,e⟩ := ex s hs he.le
      have eq := expect p hy hv N x (u x) (fun i hi => Function.update_of_ne hi _ _) g
      unfold u at eq
      rw [e,offUpdate an] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr he) H.card).ne'
      rw [mul_zero,← sub_eq_zero.mpr eq,← sum_sub_distrib,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [frac z s hs he.le,signed,signed]
      unfold u
      ring
    exact fun z s hs he => mul_pos (dp z s hs he) (dp (u z) s hs he)
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [fun z => frac z 1 zero_lt_one le_rfl,ep,sum_sub_distrib,sub_eq_zero] at h
  rw [offUpdate an]
  exact h
end
end Flow
namespace Flow
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y i a : Fin n} {A B S J Z H : Finset (Fin n)}
theorem projected_adjust (M : Model G (fun _ => Fin m))
    (x : Scene n m) (p : Plan A B S J Z) (f : Vec n m → ℝ) :
    (∑ z ∈ off (A ∪ B) x, (cond (wide M).joint A S z * cond (wide M).joint B J z) * f (core ∘ z)) =
    ∑ z ∈ off (A ∪ B) (core ∘ x), (cond M.joint A S z * cond M.joint B J z) * f z := by
  let r (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n
  let c := ((r (A ∪ S) / r S) * (r (B ∪ J) / r J)) *
    (tagSet (A ∪ B)ᶜ).card
  have wc (z : Scene n m) (U V : Finset (Fin n)) :
      cond (wide M).joint U V z = r (U ∪ V) / r V * cond M.joint U V (core ∘ z) := by
    have e (S : Finset (Fin n)) : marg (wide M).joint S z = r S * marg M.joint S (core ∘ z) := by
      simpa only [mul_one] using wide_marg M S z (fun _ => 1)
    rw [cond,cond,e,e,div_mul_div_comm]
  have expand (g : Vec n m → ℝ) :
      (∑ z ∈ off (A ∪ B) x, (cond (wide M).joint A S z * cond (wide M).joint B J z) * g (core ∘ z)) =
      c * ∑ z ∈ off (A ∪ B) (core ∘ x), (cond M.joint A S z * cond M.joint B J z) * g z := by
    unfold c
    rw [mul_assoc _ ((tagSet (A ∪ B)ᶜ).card : ℝ),← expand_off, mul_sum]
    apply sum_congr rfl
    intro z _
    simp only [wc]
    ring
  have one := expand (fun _ => 1)
  simp only [mul_one,norm p] at one
  rw [expand,← one,one_mul]

noncomputable def left3 (H Z A B S J : Finset (Fin n)) (P : Test G) (x : Vec n P.k) :=
  ∑ z ∈ off (A ∪ B) x, (cond P.M.joint A S z * cond P.M.joint B J z) *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) Z z / marg P.M.joint Z z)

theorem pair3 (P Q : Test G) (H : Finset (Fin n)) (x : Vec n P.k) (u : Vec n Q.k) :
    left3 H Z A B S J (pairTest P Q) (zipV x u) = left3 H Z A B S J P x * left3 H Z A B S J Q u := by
  let f (U : Test G) (z : Vec n U.k) :=

    (cond U.M.joint A S z * cond U.M.joint B J z) *
      (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) Z z / marg U.M.joint Z z)
  have e (U : Test G) (z : Vec n U.k) : left3 H Z A B S J U z = marg (f U) (A ∪ B)ᶜ z := by
    unfold left3 marg off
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
      marg (fun z => (pairTest P Q).M.joint z * ∏ i ∈ H, (pairTest P Q).K i z) Z w =
      marg (fun z => P.M.joint z * ∏ i ∈ H, P.K i z) Z (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) Z (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g Z w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib]
    ring

  have eq : f (pairTest P Q) = fun z => f P (fstV z) * f Q (sndV z) := by
    funext z
    simp only [f,cond,mv,mk,← div_mul_div_comm]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

def Muted (G : Graph (Fin n)) (H Z A B S J : Finset (Fin n)) (i : Fin n) :=
  ∀ P : Test G, Center P i → left3 H Z A B S J P P.x = 0

theorem identity (hG : Acyclic G) (p : Plan A B S J Z) (hy : y ∉ Z)
    (an : a ∉ A ∪ B) (hv : Same G y a A B S J Z)
    (N : Group3 G Z t y) (P : Test G) (v : Fin P.k)
    (cen : ∀ i ∈ N.H ∩ Z, Center P i) :
    left3 N.H Z A B S J P P.x = left3 N.H Z A B S J P (Function.update P.x a v) := by
  classical
  let m := P.k
  let M := P.M
  let x := P.x
  let K := P.K
  have loc := P.loc
  have bound := P.bd
  have nn := fun i hi ha => cen i (mem_inter.mpr ⟨hi,ha⟩)
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := flag3 N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply flag3_local N loc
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
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) Z v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG hy N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)
  let u := paint n m (v,fun _ => false)
  have e := transfer p hy an hv (wide M) g z u N.H L ll (flag3_norm hG N M K nn)
    (fun i w v => flag3_bound N bound i _) zero
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,flag3_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) Z u / marg (wide M).joint Z u =
        marg (fun w => M.joint w * k w) Z (core ∘ u) / marg M.joint Z (core ∘ u) := by
    have h := wide_marg M Z u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h

  have ez : core ∘ Function.update z a u = Function.update x a v := by
    rw [core_update,zx];simp [u,core]
  simp only [e',ratio] at e
  let f (v : Vec n m) := marg (fun w => M.joint w * k w) Z v / marg M.joint Z v
  rw [projected_adjust M z p f,projected_adjust M _ p f,zx,ez] at e
  exact e

theorem lift (hg : Acyclic G) (p : Plan A B S J Z) (hy : y ∉ Z)
    (an : a ∉ A ∪ B) (hv : Same G y a A B S J Z)
    (N : Group3 G Z t y)
    (hn : ∀ i ∈ N.H ∩ Z, ¬ Muted G N.H Z A B S J i)
    (P : Test G) (u : Vec n P.k) (hx : ∀ i, i ≠ a → u i = P.x i) :
    left3 N.H Z A B S J P P.x = left3 N.H Z A B S J P u := by
  let L (Q : Test G) := left3 N.H Z A B S J Q Q.x
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ Z) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let P : Test G := ⟨2,Binary.fair G,fun _ => 0,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨P,?_,by simp⟩
      have h (x : Vec n 2) : marg P.M.joint Z x / marg P.M.joint Z x = 1 :=
        div_self (positive_margin _ _ _).ne'
      simp only [L,left3,show ∀ i w, P.K i w = 1 from fun _ _ => rfl,prod_const_one,mul_one,h,
        norm p P.M]
      exact one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [show (pairTest U Q).x = zipV U.x Q.x from rfl]; rw [pair3]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl

  have e := identity hg p hy an hv N (pairTest P Q) (zipV u Q.x a)
    (fun i hi => pair_center P Q i (Or.inr (cq i hi)))
  have eq : Function.update (pairTest P Q).x a (zipV u Q.x a) = zipV u Q.x := by
    funext j
    by_cases h : j = a
    · simp [h]
    rw [Function.update_of_ne h]
    simp [pairTest,zipV,hx j h]
  rw [eq,show (pairTest P Q).x = zipV P.x Q.x from rfl,pair3,pair3] at e
  exact mul_right_cancel₀ nq e
end
end Flow
namespace Flow
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y i a : Fin n} {A B S J Z H : Finset (Fin n)}

theorem collapse (p : Plan A B S J Z) (P : Test G) (x : Vec n P.k) :
    left3 H Z A B S J P x =
      ∑ z ∈ off A x, mass P.M A B S J z *
        (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) Z z / marg P.M.joint Z z) :=
  flatten p P.M x _ (by intro w z e; rw [marg_congr _ _ e,marg_congr _ _ e])

theorem muted_mem (p : Plan A B S J Z) (_ah : a ∈ H) (ha : a ∈ Z)
    (mu : Muted G H Z A B S J a) : a ∈ A := by
  by_contra h
  let M := Binary.fair G
  let K (j : Fin n) (w : Vec n 2) : ℝ :=
    if j = a then if w a = 0 then 1 else -1 else 1
  have loc (j z w) (hj : ∀ k ∈ insert j (G j), z k = w k) : K j z = K j w := by
    by_cases e : j = a
    · subst j; simp [K,hj _ (mem_insert_self _ _)]
    simp [K,e]
  let P : Test G := ⟨2,M,fun _ => 0,K,loc,by intros; unfold K; split_ifs <;> norm_num⟩
  have cen : Center P a := by
    intro z
    change (∑ v : Fin 2, (1/2 : ℝ) * K a (Function.update z a v)) = 0
    norm_num [Fin.sum_univ_two,K]
  apply one_ne_zero (α := ℝ)
  refine Eq.trans ?_ (mu P cen)
  rw [← norm p P.M P.x]
  refine sum_congr rfl fun z hz => ?_
  have e : marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) Z z = marg P.M.joint Z z := by
    rw [marg_eq_agree,marg_eq_agree]
    refine sum_congr rfl fun w hw => ?_
    have eq : w a = 0 := (mem_agree.mp hw a ha).trans (off_eq hz a
      (by simp [h,disjoint_right.mp p.bz ha]))
    simp [P,K,eq]
  rw [e,div_self (massPos _ _ _),mul_one]

theorem eval (p : Plan A B S J Z) (ha : a ∈ A) (M : Net G m)
    (x u : Vec n m) (hx : ∀ i ∉ A, u i = x i) :
    (∑ z ∈ off A x, mass M A B S J z *
        (marg (pinned M A a u) Z z / marg M.joint Z z)) =
    mass M A B S J u * (marg (M.doJoint {a} u) Z u / marg M.joint Z u) := by
  rw [sum_eq_single_of_mem u (by simpa [off] using hx)]
  · have e : marg (pinned M A a u) Z u = marg (M.doJoint {a} u) Z u := by
      rw [marg_eq_agree,marg_eq_agree]
      refine sum_congr rfl fun w hw => ?_
      have g : ∀ i ∈ A, w i = u i := fun i hi => mem_agree.mp hw _ (p.az hi)
      rw [pinned,ite_eq_left g,Model.doJoint,ite_eq_left (by simpa using g _ ha),
        ← erase_eq, Model.joint,← mul_prod_erase univ _ (mem_univ a),
        mul_div_cancel_left₀ _ (M.pos _ _ _).ne']
    rw [e]
  intro z hz ne
  have e : marg (pinned M A a u) Z z = 0 := by
    rw [marg_eq_agree]
    refine sum_eq_zero fun w hw => ite_eq_right fun g => ne ?_
    funext i
    by_cases hi : i ∈ A
    · exact (mem_agree.mp hw _ (p.az hi)).symm.trans (g i hi)
    exact (off_eq hz i hi).trans (hx i hi).symm
  rw [e,zero_div,mul_zero]

def Still (G : Graph (Fin n)) (A B S J Z : Finset (Fin n)) (a : Fin n) :=
  ∀ (m : ℕ) (M : Net G m) (x u : Vec n m), (∀ i, i ≠ a → u i = x i) →
    mass M A B S J x * (marg (M.doJoint {a} x) Z x / marg M.joint Z x) =
    mass M A B S J u * (marg (M.doJoint {a} u) Z u / marg M.joint Z u)

theorem invariant (hG : Acyclic G) (p : Plan A B S J Z)
    (cover : ∀ i ∈ A, ∃ c ∈ H, i ∈ insert c (G c))
    (ah : a ∈ H) (ha : a ∈ A)
    (mu : Muted G H Z A B S J a) : Still G A B S J Z a := by
  classical
  intro m M x u hx
  let δ (z w : Vec n m) : ℝ := if w a = z a then 1 else 0
  let r (w : Vec n m) := (δ x w - δ u w) / M.cpt a w (w a)
  let C := 1 + ∑ w, |r w|
  have cp : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => abs_nonneg _)
  let L (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → w j = x j then 1 else 0
  let K (i : Fin n) (w : Vec n m) := L i w * (if i = a then r w / C else 1)
  have loc (i z w) (h : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have e : L i z = L i w := by
      have hh : (∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → z j = x j) ↔
          (∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → w j = x j) := by
        exact ⟨fun g j hj n e => (h j e).symm.trans (g _ hj n e),
          fun g j hj n e => (h j e).trans (g _ hj n e)⟩
      simp only [L,hh]
    by_cases ei : i = a
    · subst i
      simp only [K,e,r,δ,h a (mem_insert_self _ _),M.local_ a z w
        (fun j hj => h j (mem_insert_of_mem hj))]
    simp only [K,e,ite_eq_right ei]
  have bd (i w) : |K i w| ≤ 1 := by
    have h : |r w / C| ≤ 1 := by
      rw [abs_div,abs_of_pos cp,div_le_one cp]
      exact le_add_of_nonneg_of_le zero_le_one
        (single_le_sum (f := fun z => |r z|) (fun _ _ => abs_nonneg _) (mem_univ w))
    unfold K L
    split_ifs <;> simp [h]
  let P : Test G := ⟨m,M,x,K,loc,bd⟩
  have cen : Center P a := by
    intro z
    change (∑ v, M.cpt a z v * K a (Function.update z a v)) = 0
    have eq (v) : M.cpt a z v * K a (Function.update z a v) =
        (L a z / C) * ((if v = x a then 1 else 0) - (if v = u a then 1 else 0)) := by
      have el : L a (Function.update z a v) = L a z := by
        unfold L
        congr 1
        apply propext
        apply forall_congr'; intro j
        apply forall_congr'; intro _
        apply forall_congr'; intro ne
        rw [Function.update_of_ne ne]
      have em : M.cpt a (Function.update z a v) = M.cpt a z := by
        apply M.local_
        obtain ⟨rank,hh⟩ := hG
        exact fun j hj => Function.update_of_ne (ne_of_apply_ne rank (ne_of_lt (hh _ _ hj))) _ _
      simp only [K,el,r,δ,ite_true,Function.update_self,em]
      rw [mul_left_comm,← mul_div_assoc,mul_div_cancel₀ _ (M.pos _ _ _).ne']
      ring
    simp only [eq,← mul_sum,sum_sub_distrib]
    simp
  let f (z w : Vec n m) := if ∀ j ∈ A, w j = z j then M.joint w / M.cpt a w (w a) else 0
  have eq (w) : C * (M.joint w * ∏ i ∈ H, K i w) = f x w - f u w := by
    have e : (∏ i ∈ H, K i w) = (∏ i ∈ H, L i w) * (r w / C) := by
      simp only [K,prod_mul_distrib,prod_ite_eq',ite_eq_left ah]
    rw [e]
    by_cases h : ∀ j ∈ A, j ≠ a → w j = x j
    · have px : (∏ i ∈ H, L i w) = 1 :=
        prod_eq_one fun i _ => ite_eq_left fun j hj ne _ => h j hj ne
      have p (z : Vec n m) (hz : ∀ i, i ≠ a → z i = x i) :
          (∀ j ∈ A, w j = z j) ↔ w a = z a := by
        refine ⟨fun hh => hh _ ha,fun he j hj => ?_⟩
        by_cases ne : j = a
        · exact ne.symm ▸ he
        exact (h j hj ne).trans (hz j ne).symm
      rw [px,one_mul,mul_left_comm,mul_div_cancel₀ _ cp.ne']
      simp only [f,p x (fun _ _ => rfl),p u hx,r,δ]
      split_ifs <;> ring
    obtain ⟨j,hj⟩ := not_forall.mp h
    obtain ⟨hj,hj'⟩ := not_imp.mp hj
    obtain ⟨ne,no⟩ := not_imp.mp hj'
    obtain ⟨c,hc,e⟩ := cover j hj
    have l : L c w = 0 := ite_eq_right fun h => no (h j hj ne e)
    have fx : f x w = 0 := ite_eq_right fun h => no (h j hj)
    have fu : f u w = 0 := ite_eq_right fun h => no ((h j hj).trans (hx j ne))
    rw [prod_eq_zero hc l,fx,fu]; ring
  have mm (z) : C * marg (fun w => M.joint w * ∏ i ∈ H, K i w) Z z =
      marg (f x) Z z - marg (f u) Z z := by
    simp only [marg,mul_sum,eq,sum_sub_distrib]

  apply sub_eq_zero.mp
  rw [← eval p ha M x x (fun _ _ => rfl), ← eval p ha M x u (fun i hi =>
    hx i (ne_of_mem_of_not_mem ha hi).symm), ← sum_sub_distrib]
  refine Eq.trans ?_ ((congrArg (C * ·) (mu P cen)).trans (mul_zero _))
  rw [collapse p,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  dsimp only [P]
  rw [mul_left_comm C,← mul_div_assoc C,mm]
  unfold f pinned
  ring

theorem group (t : Fin n) (hy : y ∉ A) :
    ∃ N : Group3 G A t y, (∀ a ∈ A, ¬ DSep G {y} {a} (A \ {a}) → ∃ c ∈ N.H, a ∈ insert c (G c)) ∧
      (∀ c ∈ N.H, ∀ j ∈ G c, j ∉ A → j ∈ N.H) := by
  classical
  let U := ancestors G (insert y A)
  let L (v : Fin n) := ∀ P : Fin n → Prop, P y →
    (∀ c ∈ U, ∀ j ∈ G c, j ∉ A → (P j ↔ P c)) → P v
  let H := univ.filter L
  have mem (v) : v ∈ H ↔ L v := by simp [H]
  have ym : y ∈ H := (mem _).mpr fun _ h _ => h
  have sub : H ⊆ U := by
    intro i hi
    refine (mem _).mp hi (fun i => i ∈ U) (ancSelf _ _ (mem_insert_self _ _)) ?_
    exact fun _ hc _ e _ => iff_of_true (paClosed _ _ hc e) hc
  have edge {c j} (hu : c ∈ U) (e : j ∈ G c) (nj : j ∉ A) : j ∈ H ↔ c ∈ H := by
    rw [mem,mem]
    exact ⟨fun l P hy h => (h c hu j e nj).mp (l P hy h),
      fun l P hy h => (h c hu j e nj).mpr (l P hy h)⟩
  let E := (univ : Finset (Fin n × Fin n)).filter fun e =>
    e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  have em (i j) : (i,j) ∈ E ↔ j ∈ H ∧ i ∉ A ∧ i ∈ G j := by simp [E]

  have yA := hy
  have out (i) (hi : i ∈ H) (ni : i ∉ A) (ny : i ≠ y) : ∃ j, (i,j) ∈ E := by
    obtain ⟨d,hd,q⟩ := anc_iff_reaches.mp (sub hi)
    rcases q.cases_head with rfl | ⟨j,e,r⟩
    · exact ((mem_insert.mp hd).elim ny ni).elim
    have uj := anc_iff_reaches.mpr ⟨d,hd,r⟩
    exact ⟨j,(em i j).mpr ⟨(edge uj e ni).mp hi,ni,e⟩⟩
  have conn (S : Finset (Fin n)) (ss : S ⊆ H) (sy : y ∈ S)
      (he : ∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S) : S = H := by
    refine Subset.antisymm ss ?_
    intro v hv
    apply (mem _).mp hv (fun i => i ∈ S) sy
    intro c hc j e nj
    by_cases h : c ∈ H
    · exact he (j,c) ((em _ _).mpr ⟨h,nj,e⟩)
    exact iff_of_false (fun h' => h ((edge hc e nj).mp (ss h'))) fun h' => h (ss h')
  let N : Group3 G A t y := {
    H := H, E := E, start := ym, exit := out, connected := conn
    edge := by
      rintro ⟨i,j⟩ he
      obtain ⟨hj,ni,e⟩ := (em _ _).mp he
      exact ⟨(edge (sub hj) e ni).mpr hj,hj,ni,e⟩
  }

  have cover (a) (ha : a ∈ A) (bad : ¬ DSep G {y} {a} (A \ {a})) :
      ∃ c ∈ N.H, a ∈ insert c (G c) := by
    by_contra hn
    apply bad
    have hu : {y} ∪ {a} ∪ (A \ {a}) = insert y A := by
      rw [union_assoc, ← insert_eq, ← insert_eq, ← erase_eq, insert_erase ha]
    apply sep_coloring (fun i => i ∈ H ∧ i ∉ A)
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact ⟨ym,yA⟩
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact fun h => h.2 ha
    rw [hu]
    intro c hc i hi ni j hj nj
    have prop (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A \ {a}) :
        (k ∈ H ∧ k ∉ A) ↔ c ∈ H := by
      have ne (h : c ∈ H) : k ∉ A := by
        intro m
        have e : k = a := by_contra fun h => nk (mem_sdiff.mpr ⟨m,by simp [h]⟩)
        exact hn ⟨c,h,e ▸ hk⟩
      rcases mem_insert.mp hk with rfl|e
      · exact ⟨And.left,fun h => ⟨h,ne h⟩⟩
      exact ⟨fun h => (edge hc e h.2).mp h.1,fun h => ⟨(edge hc e (ne h)).mpr h,ne h⟩⟩
    exact (prop i hi ni).trans (prop j hj nj).symm

  exact ⟨N,cover,
    fun c hc j hj nj => (edge (sub hc) hj nj).mpr hc⟩
end
end Flow
namespace Flow
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B S J Z H : Finset (Fin n)}

theorem marker (p : Plan A B S J Z) (M : Net G m) (x : Vec n m)
    (sub : A ⊆ H) (hz : H ⊆ Z) {D : Finset (Fin n)}
    (cov : ∀ i ∈ H, ∃ c ∈ D, i ∈ insert c (G c)) :
    ∃ P : Test G, ∃ e : P.k = m, P.x = (fun i => Fin.cast e.symm (x i)) ∧
      ∀ u : Vec n m, (∀ i, i ≠ a → u i = x i) → a ∉ A →
        left3 D Z A B S J P (fun i => Fin.cast e.symm (u i)) =
          if ∀ i ∈ H, u i = x i then mass M A B S J u else 0 := by
  classical
  let K (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ H, j ∈ insert i (G i) → w j = x j then 1 else 0
  have loc (i z w) (h : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have hh : (∀ j ∈ H, j ∈ insert i (G i) → z j = x j) ↔
        (∀ j ∈ H, j ∈ insert i (G i) → w j = x j) :=
      ⟨fun g j hj e => (h j e).symm.trans (g _ hj e),
        fun g j hj e => (h j e).trans (g _ hj e)⟩
    simp only [K,hh]
  let P : Test G := ⟨m,M,x,K,loc,by intros; unfold K; split <;> simp⟩
  refine ⟨P,rfl,rfl,?_⟩
  intro u hu an
  have val (z : Vec n m) :
      marg (fun w => M.joint w * ∏ i ∈ D, K i w) Z z / marg M.joint Z z =
        if ∀ i ∈ H, z i = x i then 1 else 0 := by
    by_cases h : ∀ i ∈ H, z i = x i
    · rw [ite_eq_left h,div_eq_iff (massPos M _ _),one_mul,marg_eq_agree,marg_eq_agree]
      refine sum_congr rfl fun w hw => ?_
      have g : ∏ i ∈ D, K i w = 1 := prod_eq_one fun i _ => ite_eq_left fun j hj _ =>
        (mem_agree.mp hw _ (hz hj)).trans (h j hj)
      rw [g,mul_one]
    rw [ite_eq_right h,div_eq_iff (massPos M _ _),zero_mul,marg_eq_agree]
    push Not at h
    obtain ⟨j,hj,ne⟩ := h
    obtain ⟨i,hi,he⟩ := cov j hj
    refine sum_eq_zero fun w hw => ?_
    have g : K i w = 0 := ite_eq_right fun hh => ne
      ((mem_agree.mp hw _ (hz hj)).symm.trans (hh j hj he))
    rw [prod_eq_zero hi g,mul_zero]
  rw [collapse p]
  simp only [P,Fin.cast_refl,val]
  rw [sum_eq_single_of_mem u (by simp [off])]
  · split <;> simp
  intro z hz' ne
  have no : ¬ ∀ i ∈ H, z i = x i := by
    intro eq
    apply ne
    funext i
    by_cases hi : i ∈ A
    · exact (eq i (sub hi)).trans (hu i (ne_of_mem_of_not_mem hi an)).symm
    exact off_eq hz' i hi
  rw [ite_eq_right no,mul_zero]

def Constant (G : Graph (Fin n)) (A B S J : Finset (Fin n)) (a : Fin n) :=
  ∀ (m : ℕ) (M : Net G m) (x u : Vec n m), (∀ i, i ≠ a → u i = x i) →
    mass M A B S J x = mass M A B S J u

theorem detect (hg : Acyclic G) (p : Plan A B S J Z) (hy : y ∉ Z)
    (an : a ∉ A ∪ B) (hv : Same G y a A B S J Z)
    (red : ∀ i ∈ A, ¬ DSep G {y} {i} (Z \ {i})) :
    (∃ i ∈ A, Still G A B S J Z i) ∨
    (Constant G A B S J a ∧ (a ∈ Z → DSep G {y} {a} (Z \ {a}))) := by
  obtain ⟨N,cov,_⟩ := group y hy (G := G)
  have c : ∀ i ∈ A, ∃ j ∈ N.H, i ∈ insert j (G j) :=
    fun i hi => cov _ (p.az hi) (red _ hi)
  by_cases h : ∃ i ∈ N.H ∩ Z, Muted G N.H Z A B S J i
  · obtain ⟨i,hi,mu⟩ := h
    obtain ⟨ih,iz⟩ := mem_inter.mp hi
    have ia := muted_mem p ih iz mu
    exact .inl ⟨i,ia,invariant hg p c ih ia mu⟩
  push Not at h
  have test {m : ℕ} (M : Net G m) (x u : Vec n m) (hx : ∀ i, i ≠ a → u i = x i)
      (D : Finset (Fin n)) (sub : A ⊆ D) (dz : D ⊆ Z)
      (dc : ∀ i ∈ D, ∃ j ∈ N.H, i ∈ insert j (G j)) :
      mass M A B S J x = if ∀ i ∈ D, u i = x i then mass M A B S J u else 0 := by
    have na : a ∉ A := fun e => an (mem_union_left _ e)
    obtain ⟨P,e,ex,v⟩ := marker (a := a) p M x sub dz dc
    have eq := lift hg p hy an hv N h P (fun i => Fin.cast e.symm (u i)) (by
      intro i hi; rw [ex]; simp only [hx i hi])
    rw [ex,v x (fun _ _ => rfl) na,v u hx na,ite_eq_left (fun _ _ => rfl)] at eq
    exact eq
  right
  constructor
  · intro m M x u hx
    rw [test M x u hx A Subset.rfl p.az c,ite_eq_left]
    exact fun i hi => hx i (ne_of_mem_of_not_mem (mem_union_left _ hi) an)
  intro az
  by_contra ns
  let x : Vec n 2 := fun _ => 0
  let M := Binary.fair G
  have e := test M x (Function.update x a 1) (fun _ hi => Function.update_of_ne hi _ _)
    (insert a A) (subset_insert _ _) (insert_subset_iff.mpr ⟨az,p.az⟩) (by
      intro i hi
      rcases mem_insert.mp hi with rfl|h'
      · exact cov _ az ns
      exact c i h')
  rw [ite_eq_right (by intro h'; have q := h' a (mem_insert_self _ _); simp [x] at q)] at e
  have pos (U V z) : 0 < cond M.joint U V z :=
    div_pos (positive_margin _ _ _) (positive_margin _ _ _)
  exact (sum_pos (s := off B x) (fun z _ => mul_pos (pos A S z) (pos B J z))
    ⟨x,by simp [off]⟩).ne' e
end
end Flow
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B S J Z : Finset (Fin n)}
theorem sepOne (hg : Acyclic G) {X Y Z : Finset (Fin n)}
    (h : ∀ i ∈ X, ∀ j ∈ Y, DSep G {i} {j} Z) : DSep G X Y Z := by
  apply Binary.complete hg
  intro i hi j hj M
  have e := markov hg M (h _ hi _ hj) (Binary.nil _)
  rw [cond,cond,div_eq_div_iff (massPos M _ _) (massPos M _ _),singleton_union,singleton_union,
    singleton_union] at e
  exact sub_eq_zero.mpr e
theorem vary_sep (hg : Acyclic G) (ab : Disjoint A B) (ha : a ∈ A)
    (e : ∀ (M : Net G 2) (x u : Vec n 2), (∀ i, i ≠ a → u i = x i) →
      cond M.joint B A x = cond M.joint B A u) :
    DSep G B {a} (A \ {a}) := by
  apply sepOne hg
  intro i hi j hj
  obtain rfl := mem_singleton.mp hj
  rw [← erase_eq]
  let x := Binary.nil (Fin n)
  refine Binary.distinguish hg (disjoint_right.mp ab hi) ha
    (z := Function.update x j 1) (by simp) ?_
  intro M
  have d := ab.symm.mono_left (erase_subset i B)
  rw [← sum_cond_set M (disjoint_singleton_right.mpr (notMem_erase i B)) d x,
      ← sum_cond_set M (disjoint_singleton_right.mpr (notMem_erase i B)) d (Function.update x j 1),
      union_comm,singleton_union,insert_erase hi,offUpdate (disjoint_right.mp d ha)]
  exact sum_congr rfl fun z _ => e M _ _ (fun i h => Function.update_of_ne h _ _)

theorem strip (M : Net G m) (ab : Disjoint A B) (ha : a ∈ A)
    (e : ∀ (x u : Vec n m), (∀ i, i ≠ a → u i = x i) →
      cond M.joint B A x * marg (M.doJoint {a} x) A x =
      cond M.joint B A u * marg (M.doJoint {a} u) A u)
    (x u : Vec n m) (hx : ∀ i, i ≠ a → u i = x i) :
    marg (M.doJoint {a} x) A x = marg (M.doJoint {a} u) A u ∧
    cond M.joint B A x = cond M.joint B A u := by
  let D (z) := marg (M.doJoint {a} z) A z
  have keep (z w) (hw : w ∈ off B z) : D w = D z := by
    have h := fixed_off ab.symm hw
    unfold D
    rw [M.doJoint_congr {a} (x0 := w) (x0' := z) (by simpa using h a ha)]
    exact marg_congr _ _ h
  have sum (z) : ∑ w ∈ off B z, cond M.joint B A w * D w = D z := by
    conv_rhs => rw [← one_mul (D z),← weights_one M ab.symm z,sum_mul]
    exact sum_congr rfl fun w hw => by rw [keep z w hw]
  have h : D x = D u := by
    have eq : u = Function.update x a (u a) := by
      funext i; by_cases hi : i = a
      · simp [hi]
      rw [Function.update_of_ne hi,hx _ hi]
    rw [← sum,← sum]
    conv_rhs => rw [eq,offUpdate (disjoint_left.mp ab ha)]
    exact sum_congr rfl fun w hw => e w _ fun i hi => Function.update_of_ne hi _ _
  refine ⟨h,mul_right_cancel₀ (M.marg_doJoint_pos {a} A u).ne' ?_⟩
  rw [← e x u hx,show marg (M.doJoint {a} x) A x = _ from h]

theorem emptyMass (M : Net G m) (x : Vec n m) (U V : Finset (Fin n)) :
    Flow.mass M U ∅ V ∅ x = cond M.joint U V x := by
  simp [Flow.mass,off_empty,cond,div_self (massPos M ∅ x)]

end

end Tags

namespace Tags
open Flow
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y i a : Fin n} {A B S Z H : Finset (Fin n)}

/- For a fixed treatment value and assignment to A, predict Y from B and T,
then average over B given A and T. The aim is to identify this quantity
pointwise with the conditional probability of Y given A and T. -/
def inner (P : Vec n m → ℝ) (A B : Finset (Fin n)) (t y : Fin n) (x : Vec n m) :=
  ∑ z ∈ off B x, cond P B (A ∪ {t}) z * cond P {y} (B ∪ {t}) z

structure Active (G : Graph (Fin n)) (A B : Finset (Fin n)) (t y : Fin n) : Prop where
  ty : t ≠ y
  ta : t ∉ A
  tb : t ∉ B
  ya : y ∉ A
  yb : y ∉ B
  ab : Disjoint A B
  ra : ∀ a ∈ A, ¬ DSep G B {a} ((A \ {a}) ∪ {t}) ∧ ¬ DSep G {t} {a} (A \ {a})
  rb : ∀ b ∈ B, ¬ DSep G A {b} ((B \ {b}) ∪ {t}) ∧ ¬ DSep G {y} {b} ((B \ {b}) ∪ {t})

theorem Active.plan (h : Active G A B t y) :
    Plan B ∅ (A ∪ {t}) ∅ (B ∪ {t}) :=
  ⟨by simp,by simp [h.ab.symm,h.tb],by simp,by simp,subset_union_left,by simp⟩

theorem Active.cover (h : Active G A B t y) (b) (hb : b ∈ B) :
    ¬ DSep G {y} {b} ((B ∪ {t}) \ {b}) := by
  have nd := ne_of_mem_of_not_mem hb h.tb
  rw [← erase_eq,union_comm,singleton_union,erase_insert_of_ne nd.symm,erase_eq,← singleton_union,union_comm]
  exact (h.rb b hb).2

theorem Active.notStill (h : Active G A B t y) (hg : Acyclic G) (hi : i ∈ B)
    (st : Still G B ∅ (A ∪ {t}) ∅ (B ∪ {t}) i) : False := by
  apply (h.rb i hi).1
  have nd := ne_of_mem_of_not_mem hi h.tb
  have d : Disjoint (B ∪ {t}) A := by simp [h.ab.symm,h.ta]
  have hi' : i ∈ B ∪ ({t} : Finset _) := mem_union_left _ hi
  rw [show (B \ {i}) ∪ {t} = (B ∪ {t}) \ {i} by
    rw [← erase_eq,← erase_eq,union_comm B,singleton_union,erase_insert_of_ne nd.symm,
      ← singleton_union,union_comm]]
  apply vary_sep hg d hi'
  intro M x u hx
  refine (strip M d hi' ?_ x u hx).2
  intro w z hz
  have eq (w : Vec n 2) :
      Flow.mass M B ∅ (A ∪ {t}) ∅ w *
        (marg (M.doJoint {i} w) (B ∪ {t}) w / marg M.joint (B ∪ {t}) w) *
          marg M.joint (A ∪ {t}) w =
      cond M.joint A (B ∪ {t}) w * marg (M.doJoint {i} w) (B ∪ {t}) w := by
    rw [emptyMass,cond,mul_right_comm,div_mul_cancel₀ _ (massPos _ _ _),cond,
      union_left_comm B A,← mul_div_assoc,div_mul_eq_mul_div]
  rw [← eq,← eq,st 2 M w z hz,marg_congr M.joint (A ∪ {t}) (z := z) (z' := w)
    (fun j hj => hz j (ne_of_mem_of_not_mem hj (disjoint_left.mp h.plan.src hi)))]

/- If this prediction ignored a member of A in every model, the detection
lemma for the B average would give an available removal from A or B. -/
theorem inner_varies (hg : Acyclic G) (h : Active G A B t y) (ha : a ∈ A)
    (same : ∀ m (M : Net G m) (x u : Vec n m), (∀ i, i ≠ a → u i = x i) →
        inner M.joint A B t y x = inner M.joint A B t y u) : False := by
  have nb := disjoint_left.mp h.ab ha
  have nt := ne_of_mem_of_not_mem ha h.ta
  have hy : y ∉ B ∪ ({t} : Finset _) := by simp [h.yb,h.ty.symm]
  have hv : Same G y a B ∅ (A ∪ {t}) ∅ (B ∪ {t}) := by
    intro m M x u hx j
    have e := same m M (Function.update x y j) (Function.update u y j) (by
      intro i hi; by_cases iy : i = y
      · simp [iy]
      rw [Function.update_of_ne iy,Function.update_of_ne iy,hx _ hi])
    simpa only [inner,offUpdate h.yb,condEq M.joint (show y ∉ B ∪ (A ∪ {t}) by
      simp [h.ya,h.yb,h.ty.symm]),emptyMass] using e
  rcases detect hg h.plan hy (by simp [nb]) hv h.cover with ⟨i,hi,st⟩|⟨co,_⟩
  · exact h.notStill hg hi st
  apply (h.ra a ha).1
  rw [show (A \ {a}) ∪ {t} = (A ∪ {t}) \ {a} by
    rw [← erase_eq,← erase_eq,union_comm A,singleton_union,erase_insert_of_ne nt.symm,
      ← singleton_union,union_comm]]
  apply vary_sep hg h.plan.src.symm (mem_union_left _ ha)
  intro M x u hx
  simpa only [emptyMass] using co 2 M x u hx

def Projects (G : Graph (Fin n)) (A B : Finset (Fin n)) (t y : Fin n) :=
  ∀ m (M : Net G m) (x : Vec n m),
    inner M.joint A B t y x = cond M.joint {y} (A ∪ {t}) x

theorem testProject (h : Active G A B t y) (p : Projects G A B t y)
    (M : Net G m) (g : Fin m → ℝ) (x : Vec n m) :
    (∑ z ∈ off B x, marg M.joint (B ∪ (A ∪ {t})) z *
      (marg (fun w => g (w y) * M.joint w) (B ∪ {t}) z /
        marg M.joint (B ∪ {t}) z)) =
      marg (fun w => g (w y) * M.joint w) (A ∪ {t}) x := by
  have ya : y ∉ A ∪ ({t} : Finset _) := by simp [h.ya,h.ty.symm]
  have yb : y ∉ B ∪ ({t} : Finset _) := by simp [h.yb,h.ty.symm]
  have e (v) := p m M (Function.update x y v)
  simp only [inner,offUpdate h.yb,condEq M.joint (show y ∉ B ∪ (A ∪ {t}) by
      simp [h.ya,h.yb,h.ty.symm])] at e
  rw [← test_marginal _ _ _ ya x]
  have aux (S) (hy : y ∉ S) (z : Vec n m) (v : Fin m) :
      marg M.joint (insert y S) (Function.update z y v) =
        marg M.joint S z * cond M.joint {y} S (Function.update z y v) := by
    rw [cond,singleton_union,marg_congr M.joint S (z := Function.update z y v)
      (z' := z) (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi hy) _ _),
      mul_div_cancel₀ _ (massPos _ _ _)]
  simp only [aux _ ya,← e,mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun z hz => ?_
  rw [← test_marginal _ _ _ yb z, sum_div,mul_sum]
  have eq := marg_congr M.joint _ (fixed_off h.plan.src hz)
  refine sum_congr rfl fun v _ => ?_
  rw [aux _ yb,← eq,mul_div_assoc,mul_div_cancel_left₀ _ (massPos _ _ _)]
  rw [← mul_assoc (marg M.joint (A ∪ {t}) z)]
  simp only [cond]
  rw [mul_div_cancel₀ _ (massPos _ _ _)]
  ring

def av (P : Vec n m → ℝ) (Z : Finset (Fin n)) (f : Vec n m → ℝ) (w : Vec n m) :=
  marg (fun z => P z * f z) Z w / marg P Z w

theorem sumPinned (P : Vec n m → ℝ) (f : Vec n m → ℝ) (d : Disjoint B S)
    (localf : ∀ x z, (∀ i ∈ B ∪ S, x i = z i) → f x = f z) (x : Vec n m) :
    (∑ z ∈ off B x, marg P (B ∪ S) z * f z) =
      marg (fun w => P w * f w) S x := by
  rw [← sumMargSet _ d]
  refine sum_congr rfl fun z hz => ?_
  rw [marg_eq_agree,marg_eq_agree,sum_mul]
  exact sum_congr rfl fun w hw => by rw [localf w z (mem_agree.mp hw)]

theorem testEvent (h : Active G A B t y) (p : Projects G A B t y)
    (M : Net G m) (g : Fin m → ℝ) (D : Finset (Vec n m))
    (hd : ∀ w ∈ D, ∀ z, (∀ i ∈ A ∪ {t}, z i = w i) → z ∈ D) :
    (∑ w ∈ D, M.joint w * (marg (fun w => g (w y) * M.joint w) (B ∪ {t}) w /
        marg M.joint (B ∪ {t}) w)) = ∑ w ∈ D, g (w y) * M.joint w := by
  classical
  let S := A ∪ ({t} : Finset _)
  let r (w : Vec n m) (i : ↥S) := w i
  rw [← sum_fiberwise D r,← sum_fiberwise D r (f := fun w => g (w y) * M.joint w)]
  refine sum_congr rfl fun v _ => ?_
  by_cases he : (D.filter fun w => r w = v).Nonempty
  · obtain ⟨x,hx⟩ := he
    obtain ⟨xd,xv⟩ := mem_filter.mp hx
    have eq : (D.filter fun w => r w = v) = agree S x := by
      ext w
      rw [mem_filter,mem_agree,← xv]
      have iff : r w = r x ↔ ∀ i ∈ S, w i = x i :=
        ⟨fun e i hi => congrFun e ⟨i,hi⟩,fun e => funext fun i => e i i.property⟩
      rw [iff]
      exact ⟨And.right,fun e => ⟨hd x xd w e,e⟩⟩
    have e := testProject h p M g x
    rw [sumPinned _ (fun w => marg (fun w => g (w y) * M.joint w) (B ∪ {t}) w /
        marg M.joint (B ∪ {t}) w) h.plan.src, marg_eq_agree,marg_eq_agree
        (fun w => g (w y) * M.joint w) (A ∪ {t})] at e
    · rw [eq]; exact e
    intro w z hz
    have hz' : ∀ i ∈ B ∪ ({t} : Finset _), w i = z i :=
      fun i hi => hz i ((union_subset_union (Subset.refl B) subset_union_right) hi)
    rw [marg_congr _ _ hz',marg_congr _ _ hz']
  simp only [not_nonempty_iff_eq_empty.mp he,sum_empty]

theorem transferY (h : Active G A B t y) (p : Projects G A B t y)
    (M : Net G m) (g : Fin m → ℝ)
    (D : Finset (Vec n m))
    (hd : ∀ w ∈ D, ∀ z, (∀ i ∈ A ∪ {t}, z i = w i) → z ∈ D)
    (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ _j, Fin m) → Fin m → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (B ∪ {t}) z = 0)
    (target : ∀ S : Finset (Fin n), S ≠ H →
      ∑ w ∈ D, g (w y) * M.joint w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ w ∈ D, M.joint w *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (B ∪ {t}) w /
        marg M.joint (B ∪ {t}) w)) =
    ∑ w ∈ D, g (w y) * M.joint w * ∏ i ∈ H, L i w (w i) := by
  let Z := B ∪ ({t} : Finset _)
  classical
  let f (w : ∀ i, Fin m) (i : Fin n) := L i w (w i)
  let K (s : ℝ) (w : ∀ i, Fin m) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin m) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin m) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) Z z
  have expn (s : ℝ) (w : ∀ i, Fin m) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin m) :
      marg (fun w => g (w y) * P s w) Z z = (1-s)^H.card * q z := by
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

  let J := ∑ w ∈ D, g (w y) * M.joint w * ∏ i ∈ H, f w i
  have result (s) : ∑ w ∈ D, g (w y) * P s w = (1-s)^H.card * J := by
    simp only [P,expn,mul_sum]
    rw [sum_comm,sum_eq_single_of_mem H (mem_powerset.mpr (subset_univ _))]
    · simp only [J,mul_sum]
      exact sum_congr rfl fun w _ => by ring
    intro I _ ne
    rw [← mul_zero ((1-s)^I.card),← target I ne,mul_sum]
    exact sum_congr rfl fun w _ => by unfold f; ring
  have ret : (∑ w ∈ D, P 1 w * q w / marg (P 1) Z w) = J := by
    apply interpolate_sum D (fun w s => P s w * q w) (fun w s => marg (P s) Z w) (fun _ => J)
      _ (pol Z) ⟨0,deg_const _ _⟩ _ zero_lt_one le_rfl
    · intro s hs he
      obtain ⟨U,e⟩ := ex s hs he.le
      have eq := testEvent h p U g D hd
      rw [e,result] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr he) H.card).ne'
      rw [← eq,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [signed]
      unfold Z
      ring
    · intro w
      refine pol_mul (pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_))
        ⟨0,deg_const _ _⟩
      intro i
      refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
      intro s
      unfold K
      ring
    · intro w s hs he
      obtain ⟨U,e⟩ := ex s hs he
      rw [← e]; exact positive_margin _ _ _
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [ep,mul_div_assoc] at ret
  exact ret

def L (H A B : Finset (Fin n)) (t : Fin n) (P : Test G) :=
  left3 H (B ∪ {t}) B ∅ (A ∪ {t}) ∅ P P.x

def J (H A : Finset (Fin n)) (t : Fin n) (P : Test G) :=
  av P.M.joint (A ∪ {t}) (fun w => ∏ i ∈ H, P.K i w) P.x

/- Use extra independent bits on each variable. Perturbations of the local
tables multiply their signs along the edges of a connected family. Summing
against the sign at Y cancels all proper subsets by a bit flip. Interpolation
then restores the original denominators. -/
theorem identityY (hG : Acyclic G) (h : Active G A B t y) (p : Projects G A B t y)
    (N : Group3 G (B ∪ {t}) t y) (P : Test G)
    (cen : ∀ i ∈ N.H ∩ (B ∪ {t}), Center P i) :
    L N.H A B t P = J N.H A t P := by
  let Z := B ∪ ({t} : Finset _)
  have hy : y ∉ Z := by simp [Z,h.yb,h.ty.symm]
  classical
  let m := P.k
  let M := P.M
  let x := P.x
  let K := P.K
  have loc := P.loc
  have bound := P.bd
  have nn := fun i hi ha => cen i (mem_inter.mpr ⟨hi,ha⟩)
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := flag3 N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply flag3_local N loc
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
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) Z v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG hy N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)

  let S := A ∪ ({t} : Finset _)
  let D := univ.filter (fun w : Scene n m => ∀ i ∈ S, core (w i) = x i)
  have hd : ∀ w ∈ D, ∀ u, (∀ i ∈ S, u i = w i) → u ∈ D := by
    intro w hw u e
    exact mem_filter.mpr ⟨mem_univ _,fun i hi => by rw [e _ hi]; exact (mem_filter.mp hw).2 _ hi⟩
  have target (I : Finset (Fin n)) (ne : I ≠ N.H) :
      ∑ w ∈ D, g (w y) * (wide M).joint w * ∏ i ∈ I, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG hy N K I ne
    · intro i _ _ j w hw
      exact mem_filter.mpr ⟨mem_univ _,fun a ha =>
        (congrFun (reverse_prop w i j).2.1 a).trans ((mem_filter.mp hw).2 _ ha)⟩
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)
  have e := transferY h p (wide M) g D hd N.H L ll (flag3_norm hG N M K nn)
    (fun i w v => flag3_bound N bound i _) zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,flag3_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) Z u / marg (wide M).joint Z u =
        marg (fun w => M.joint w * k w) Z (core ∘ u) / marg M.joint Z (core ∘ u) := by
    have h := wide_marg M Z u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h

  let r (u : Vec n m) := marg (fun w => M.joint w * k w) Z u / marg M.joint Z u
  have proj (f : Vec n m → ℝ) :
      ∑ w ∈ D, (wide M).joint w * f (core ∘ w) =
      marg (fun w => M.joint w * f w) S x := by
    let l (w : Vec n m) := if ∀ i ∈ S, w i = x i then f w else 0
    have eq := projected_do hG M z ∅ l
    rw [(wide M).doJoint_empty,M.doJoint_empty] at eq
    simpa only [D,l,sum_filter,marg,mul_ite,mul_zero,Function.comp_apply] using eq
  unfold Z at ratio
  simp only [e',ratio] at e
  rw [proj r,proj k] at e
  change left3 N.H Z B ∅ S ∅ P x = marg (fun w => M.joint w * k w) S x / marg M.joint S x
  rw [collapse h.plan,← e,← sumPinned M.joint r h.plan.src _ x,sum_div]
  · refine sum_congr rfl fun w hw => ?_
    dsimp only [M,x,S] at hw ⊢
    rw [emptyMass,cond,marg_congr M.joint _ (fixed_off h.plan.src hw),div_mul_eq_mul_div]
  intro w u hw
  have eq : ∀ i ∈ Z, w i = u i := fun i hi =>
    hw _ (union_subset_union (Subset.refl B) subset_union_right hi)
  unfold r
  rw [marg_congr _ _ eq,marg_congr _ _ eq]

end
end Tags

namespace Tags
open Flow
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y i a : Fin n} {A B S Z H : Finset (Fin n)}

theorem pairJ (P Q : Test G) :
    J H A t (pairTest P Q) = J H A t P * J H A t Q := by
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

  simp only [J,av,mk,mv,fz,sz,div_mul_div_comm]

theorem tensorY (hg : Acyclic G) (h : Active G A B t y) (p : Projects G A B t y)
    (N : Group3 G (B ∪ {t}) t y)
    (cov : ∀ i ∈ B, ∃ c ∈ N.H, i ∈ insert c (G c)) (P : Test G) :
    L N.H A B t P = J N.H A t P := by
  let Z := B ∪ ({t} : Finset _)
  have hn : ∀ i ∈ N.H ∩ Z, ¬ Muted G N.H Z B ∅ (A ∪ {t}) ∅ i := by
    intro i hi mu
    obtain ⟨ih,iz⟩ := mem_inter.mp hi
    have ib := muted_mem h.plan ih iz mu
    exact h.notStill hg ib (invariant hg h.plan cov ih ib mu)
  let p' := h.plan
  let L (Q : Test G) := left3 N.H Z B ∅ (A ∪ {t}) ∅ Q Q.x
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ Z) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let P : Test G := ⟨2,Binary.fair G,fun _ => 0,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨P,?_,by simp⟩
      have h (x : Vec n 2) : marg P.M.joint Z x / marg P.M.joint Z x = 1 :=
        div_self (positive_margin _ _ _).ne'
      simp only [L,left3,show ∀ i w, P.K i w = 1 from fun _ _ => rfl,prod_const_one,mul_one,h,
        norm p' P.M]
      exact one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [show (pairTest U Q).x = zipV U.x Q.x from rfl]; rw [pair3]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl

  have eq : Tags.L N.H A B t Q = J N.H A t Q := identityY hg h p N Q cq
  have e := identityY hg h p N (pairTest P Q) (fun i hi => pair_center P Q i (Or.inr (cq i hi)))
  rw [pairJ,← eq] at e
  unfold Tags.L at *
  rw [show (pairTest P Q).x = zipV P.x Q.x from rfl,pair3] at e
  exact mul_right_cancel₀ nq e

theorem markTest (cov : ∀ i ∈ S, ∃ c ∈ H, i ∈ insert c (G c)) (_M : Net G m) (x : Vec n m) :
    ∃ K : Fin n → Vec n m → ℝ, (∀ i z w, (∀ j ∈ insert i (G i), z j = w j) → K i z = K i w) ∧
      (∀ i z, |K i z| ≤ 1) ∧
      ∀ w, (∏ i ∈ H, K i w) = if ∀ i ∈ S, w i = x i then 1 else 0 := by
  classical
  let K (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ S, j ∈ insert i (G i) → w j = x j then 1 else 0
  refine ⟨K,?_,by intros; unfold K; split <;> simp,?_⟩
  · intro i z w h
    have hh : (∀ j ∈ S, j ∈ insert i (G i) → z j = x j) ↔
        (∀ j ∈ S, j ∈ insert i (G i) → w j = x j) :=
      ⟨fun g j hj e => (h j e).symm.trans (g _ hj e),
        fun g j hj e => (h j e).trans (g _ hj e)⟩
    simp only [K,hh]
  intro w
  split
  next h => exact prod_eq_one fun i _ => ite_eq_left fun j hj _ => h j hj
  next h =>
    push Not at h
    obtain ⟨i,hi,e⟩ := h
    obtain ⟨c,hc,hic⟩ := cov _ hi
    exact prod_eq_zero hc (ite_eq_right fun h => e (h _ hi hic))

theorem markedMarg (P : Vec n m → ℝ) (f : Vec n m → ℝ) (x : Vec n m)
    (hf : ∀ w, f w = if ∀ i ∈ S, w i = x i then 1 else 0) :
    marg (fun w => P w * f w) Z x = marg P (S ∪ Z) x := by
  simp only [marg,hf,mul_ite,mul_one,mul_zero,← sum_filter,filter_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext w; simp only [mem_filter,mem_univ,true_and,forall_mem_union,and_comm]

/- Test the prediction identity with indicators of the entire assignment to
B and Y. This recovers the pointwise equality needed for binary completeness. -/
theorem projectCond (hg : Acyclic G) (h : Active G A B t y) (p : Projects G A B t y)
    (M : Net G m) (x : Vec n m) :
    cond M.joint {y} (A ∪ (B ∪ {t})) x = cond M.joint {y} (B ∪ {t}) x := by
  obtain ⟨N,cover,_⟩ := group t (G := G)
    (show y ∉ B ∪ ({t} : Finset _) by simp [h.yb,h.ty.symm])
  have cov (i) (hi : i ∈ B) := cover i (mem_union_left _ hi) (h.cover i hi)
  have cv (i) (hi : i ∈ insert y B) : ∃ c ∈ N.H, i ∈ insert c (G c) := by
    rcases mem_insert.mp hi with rfl|hi
    · exact ⟨_,N.start,mem_insert_self _ _⟩
    exact cov _ hi
  obtain ⟨K,lo,bd,eq⟩ := markTest cv M x
  let P : Test G := ⟨m,M,x,K,lo,bd⟩
  have e := tensorY hg h p N cov P
  unfold L J av at e
  rw [collapse h.plan] at e
  simp only [P,emptyMass] at e
  rw [sum_eq_single_of_mem x (by simp [off]),markedMarg _ _ _ eq,markedMarg _ _ _ eq] at e
  · rw [insert_union,insert_union,union_left_idem,union_left_comm B A,← singleton_union,← singleton_union] at e
    apply mul_left_cancel₀ (show cond M.joint B (A ∪ {t}) x ≠ 0 from
      div_ne_zero (massPos _ _ _) (massPos _ _ _))
    refine Eq.trans ?_ e.symm
    unfold cond
    rw [union_left_comm A B,mul_comm (_ / _) (_ / _),div_mul_div_cancel₀ (massPos _ _ _)]
  intro z hz ne
  have ze : marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (B ∪ {t}) z = 0 := by
    rw [marg_eq_agree]
    refine sum_eq_zero fun w hw => ?_
    have neg : ¬ ∀ i ∈ insert y B, w i = x i := by
      intro q
      apply ne
      funext i
      by_cases hi : i ∈ B
      · exact (mem_agree.mp hw i (mem_union_left _ hi)).symm.trans (q _ (mem_insert_of_mem hi))
      exact off_eq hz _ hi
    rw [eq,ite_eq_right neg,mul_zero]
  rw [ze,zero_div,mul_zero]

theorem projectSep (hg : Acyclic G) (h : Active G A B t y) (p : Projects G A B t y) :
    DSep G {y} A (B ∪ {t}) := by
  apply Binary.complete hg
  intro i hi a ha M
  have ii := mem_singleton.mp hi; subst i
  let x := Binary.nil (Fin n)
  let Z := B ∪ ({t} : Finset _)
  have az : Disjoint A Z := by simp [Z,h.ab,h.ta]
  have d : Disjoint (A.erase a) ({y} ∪ insert a Z) := by
    simp [h.ya,az.mono_left (erase_subset a A)]
  have e := totalSet M d x
  rw [show A.erase a ∪ insert a Z = A ∪ Z by rw [union_insert,← insert_union,insert_erase ha]] at e
  have e' (w) (hw : w ∈ off (A.erase a) x) :
      cond M.joint {y} (A ∪ Z) w = cond M.joint {y} Z x :=
    (projectCond hg h p M w).trans (condOff _ (disjoint_union_right.mpr
      ⟨by simp [h.ya],az.mono_left (erase_subset a A)⟩) hw)
  rw [sum_congr rfl (fun w hw => congrArg (cond M.joint (A.erase a) (insert a Z) w * ·)
    (e' w hw)),← sum_mul,weights_one M (d.mono_right subset_union_right),one_mul] at e
  apply sub_eq_zero.mpr
  rw [cond,cond,singleton_union,singleton_union,div_eq_div_iff (massPos _ _ _) (massPos _ _ _)] at e
  exact e.symm

theorem projects_suffice
    (step : ∀ n (G : Graph (Fin n)), Acyclic G → ∀ (R : Fin 4 → Finset (Fin n)) t y,
      Binding R t y → SetFormula.ValidAll G (F.bindSets R) t y →
      Active G (R 2) (R 3) t y → Projects G (R 2) (R 3) t y) :
    Formula.SetNecessary F IdTheory.Discovered.Shape51.H := by
  apply reduced_separation_suffices
  intro n G hg R t y hr hv red
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  obtain ⟨ra,rb⟩ := (reduced_iff hr).mp red
  have h : Active G (R 2) (R 3) t y := ⟨ty,ta,tb,ya,yb,ab,ra,rb⟩
  exact projectSep hg h (step n G hg R t y hr hv h)

end
end Tags

namespace Tags
section
variable {n m k : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B S : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)}

def fiber (P : Vec n m → ℝ) (t : Fin n) (x : Vec n m) (i : Fin m) (S : Finset (Fin n)) :=
  marg P (S ∪ {t}) (Function.update x t i)

/- Index the outer and inner occurrences of T separately. Multiplying by
the probability of the outer value makes the first factor a joint mass. -/
def row (P : Vec n m → ℝ) (A B : Finset (Fin n)) (t y : Fin n)
    (x : Vec n m) (i j : Fin m) :=
  ∑ z ∈ off A x, fiber P t z i A * (fiber P t z j ∅ *
    inner P A B t y (Function.update z t j))

theorem fiberEq {P Q : Vec n m → ℝ} {i : Fin m}
    (e : ∀ w, w t = i → P w = Q w) (x : Vec n m) (S) :
    fiber P t x i S = fiber Q t x i S := by
  simp only [fiber,marg_eq_agree]
  refine sum_congr rfl fun w hw => e w ?_
  exact (mem_agree.mp hw t (mem_union_right _ (mem_singleton_self _))).trans
    (Function.update_self _ _ _)

theorem innerEq {P Q : Vec n m → ℝ} {i : Fin m} (tb : t ∉ B)
    (e : ∀ w, w t = i → P w = Q w) (A y) (x : Vec n m) :
    inner P A B t y (Function.update x t i) = inner Q A B t y (Function.update x t i) := by
  simp only [inner,offUpdate tb,cond,← union_assoc]
  have h := fiberEq e
  unfold fiber at h
  simp only [h]

theorem rowEq {P Q : Vec n m → ℝ} {i j : Fin m} (tb : t ∉ B)
    (ei : ∀ w, w t = i → P w = Q w) (ej : ∀ w, w t = j → P w = Q w) (A y) (x : Vec n m) :
    row P A B t y x i j = row Q A B t y x i j := by
  simp only [row,fiberEq ei,fiberEq ej,innerEq tb ej]

theorem row_sum (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (M : Net G m)
    (x : Vec n m) (i : Fin m) :
    ∑ j, row M.joint (R 2) (R 3) t y x i j =
      fiber M.joint t x i ∅ * M.effect t y (Function.update x t i) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have val := hv (fun _ => m) M (Function.update x t i)
  rw [readF hr,value,splitSum ab,offUpdate ta] at val
  have one (z) : marg M.joint ∅ z = 1 := by
    rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint hg]
  rw [← val,mul_sum]
  unfold row
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  rw [offUpdate tb]
  simp only [Function.update_idem,inner,offUpdate tb,mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun w hw => ?_
  refine sum_congr rfl fun j _ => ?_
  have keep (v : Fin m) : marg M.joint {t} (Function.update w t v) =
      marg M.joint {t} (Function.update z t v) := by
    apply marg_congr; simp
  have keep' : cond M.joint (R 2) {t} (Function.update w t i) =
      cond M.joint (R 2) {t} (Function.update z t i) := by
    apply cond_congr
    intro l hl
    by_cases lt : l = t
    · simp [lt]
    rw [Function.update_of_ne lt,Function.update_of_ne lt]
    exact off_eq hw _ (disjoint_left.mp ab ((mem_union.mp hl).resolve_right (by simpa using lt)))
  have kt : marg M.joint {t} (Function.update x t i) =
      marg M.joint {t} (Function.update z t i) := by apply marg_congr; simp
  rw [keep']
  simp only [fiber,empty_union,cond,union_empty,one,div_one,kt,keep]
  rw [← mul_assoc (marg M.joint {t} (Function.update z t i)) (_ / _) _,mul_div_cancel₀ _ (massPos _ _ _)]
  ring

theorem fiber_nil (P : Vec n m → ℝ) (x z : Vec n m) (t) (v : Fin m) :
    fiber P t z v ∅ = fiber P t x v ∅ := by
  unfold fiber
  rw [empty_union]
  apply marg_congr; simp

theorem diagonal (M : Net G m) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (ya : y ∉ A) (yb : y ∉ B) (x : Vec n m) (v : Fin m) :
    row M.joint A B t y x v v = fiber M.joint t x v ∅ * fiber M.joint t x v {y} := by
  let u := Function.update x t v
  have d : Disjoint B ({y} ∪ ({t} : Finset _)) := by simp [yb,tb]
  have e := totalSet M d u
  have claim :
      (∑ w ∈ off (A ∪ B) u, marg M.joint (B ∪ (A ∪ {t})) w *
          cond M.joint {y} (B ∪ {t}) w) = marg M.joint ({y} ∪ {t}) u := by
    have scale : marg M.joint {t} u * cond M.joint {y} {t} u =
        marg M.joint ({y} ∪ {t}) u := by rw [cond,mul_div_cancel₀ _ (massPos _ _ _)]
    rw [union_comm A, splitSum ab.symm,← scale,← e,mul_sum]
    refine sum_congr rfl fun z hz => ?_
    have loc (w) (hw : w ∈ off A z) :
        cond M.joint {y} (B ∪ {t}) w = cond M.joint {y} (B ∪ {t}) z :=
      condOff _ (by simp [ab,ya,ta]) hw
    rw [sum_congr rfl (fun w hw => congrArg (marg M.joint (B ∪ (A ∪ {t})) w * ·) (loc w hw)),
      ← sum_mul,union_left_comm B A,sumMargSet _ (by simp [ab,ta]),← mul_assoc,
      ← marg_congr M.joint _ (fixed_off (disjoint_singleton_right.mpr tb) hz)]
    congr 1
    rw [cond,
      mul_div_cancel₀ _ (massPos _ _ _)]
  rw [splitSum ab,offUpdate ta] at claim
  change _ = _ * marg M.joint ({y} ∪ {t}) u
  rw [← claim,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [fiber_nil _ x,inner,mul_left_comm]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have eq := marg_congr M.joint (A ∪ {t}) (fixed_off (by simp [ab.symm,tb]) hw)
  rw [← mul_assoc (fiber M.joint t z v A),fiber,← eq,cond,mul_div_cancel₀ _ (massPos _ _ _)]
  
def swapRow (M : Net G m) (t : Fin n) (f : Fin m → Fin m) : Net G m where
  cpt i w := M.cpt i (Function.update w t (f (w t)))
  local_ i w z e := M.local_ _ _ _ fun j hj => by
    by_cases h : j = t
    · subst j; simp [e _ hj]
    rw [Function.update_of_ne h,Function.update_of_ne h,e j hj]
  pos _ _ _ := M.pos _ _ _
  norm _ _ := M.norm _ _

theorem swapEq (M : Net G m) (t : Fin n) (f : Fin m → Fin m) (w : Vec n m)
    (e : f (w t) = w t) :
    (swapRow M t f).joint w = M.joint w := by
  simp only [Model.joint,swapRow,e,Function.update_eq_self]

theorem effectAgree (M N : Net G m) (x : Vec n m)
    (h : ∀ w, w t = x t → ∀ b, b ≠ t → M.cpt b w (w b) = N.cpt b w (w b)) :
    M.effect t y x = N.effect t y x := by
  unfold Model.effect
  apply congrArg (fun f => marg f {y} x)
  funext w
  simp only [Model.doJoint,mem_singleton,forall_eq]
  split
  next e => exact prod_congr rfl fun i hi => h w e i (by simpa using (mem_sdiff.mp hi).2)
  rfl

theorem freezeRow (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (M : Net G m)
    (x : Vec n m) (i j : Fin m) :
    row M.joint (R 2) (R 3) t y x i j =
      row (swapRow M t (fun _ => i)).joint (R 2) (R 3) t y x i j := by
  let N := swapRow M t (fun _ => i)
  by_cases ij : i = j
  · subst j
    exact rowEq (apart hr).2.2.1 (fun w hw => (swapEq M t _ w hw.symm).symm)
      (fun w hw => (swapEq M t _ w hw.symm).symm) _ _ _
  let f := fun v => if v = j then j else i
  let Q := swapRow M t f
  have keep (w : Vec n m) (hw : w t ≠ j) : Q.joint w = N.joint w := by
    simp only [Q,N,swapRow,Model.joint,f,ite_eq_right hw]
  have e := row_sum hg hr hv Q x i
  have eq : M.effect t y (Function.update x t i) = Q.effect t y (Function.update x t i) := by
    apply effectAgree
    intro w hw b _
    have e : w t = i := hw.trans (Function.update_self _ _ _)
    have a : f (w t) = w t := by rw [e]; simp [f,ij]
    simp only [Q,swapRow,a,Function.update_eq_self]
  have eq' : Q.effect t y (Function.update x t i) = N.effect t y (Function.update x t i) := by
    apply effectAgree
    intro w hw b _
    have a : w t = i := hw.trans (Function.update_self _ _ _)
    simp [Q,N,swapRow,f,a,ij]
  have kn (w : Vec n m) (hw : w t = i) := keep w (hw ▸ ij : w t ≠ j)
  rw [eq',fiberEq kn,← row_sum hg hr hv N,← add_sum_erase _ _ (mem_univ j),
    ← add_sum_erase _ (row N.joint _ _ _ _ x i) (mem_univ j)] at e
  have he := sum_congr (s₁ := univ.erase j) (s₂ := univ.erase j) rfl
    (fun k hk => rowEq (apart hr).2.2.1 kn
      (fun w hw => keep w (hw.trans_ne (ne_of_mem_erase hk))) (R 2) y x)
  have r := add_right_cancel (e.trans (congrArg (_ + ·) he).symm)
  refine Eq.trans ?_ r
  apply rowEq (apart hr).2.2.1
  · intro w hw
    exact (swapEq M t f w (by simp [f,hw,ij])).symm
  · intro w hw
    exact (swapEq M t f w (by simp [f,hw])).symm

theorem zipOff (A : Finset (Fin n)) (x : Vec n m) (u : Vec n k)
    (f : Vec n m → ℝ) (g : Vec n k → ℝ) :
    (∑ z ∈ off A (zipV x u), f (fstV z) * g (sndV z)) =
      (∑ z ∈ off A x, f z) * ∑ z ∈ off A u, g z := by
  simpa [marg,off,fz,sz] using zipSum (zipV x u) Aᶜ f g

theorem zipUp (x : Fin n → Zip m k) (t : Fin n) (i : Fin m) (j : Fin k) :
    fstV (Function.update x t (zipVal _ _ (i,j))) = Function.update (fstV x) t i ∧
    sndV (Function.update x t (zipVal _ _ (i,j))) = Function.update (sndV x) t j := by
  constructor <;> funext a <;> by_cases h : a = t <;>
    simp [h,fstV,sndV,Function.update_of_ne]

theorem pairMarg (P Q : Test G) (S) (w : Fin n → Zip P.k Q.k) :
    marg (pairTest P Q).M.joint S w =
      marg P.M.joint S (fstV w) * marg Q.M.joint S (sndV w) := by
  rw [← zipSum]
  refine congrArg (fun f => marg f S w) (funext fun z => ?_)
  simp only [Model.joint,prod_mul_distrib,fstV,sndV]

theorem pairF (P Q : Test G) (S) (w : Fin n → Zip P.k Q.k) (t)
    (i : Fin P.k) (j : Fin Q.k) :
    fiber (pairTest P Q).M.joint t w (zipVal _ _ (i,j)) S =
      fiber P.M.joint t (fstV w) i S * fiber Q.M.joint t (sndV w) j S := by
  unfold fiber
  rw [pairMarg,(zipUp w t i j).1,(zipUp w t i j).2]

theorem pairInner (P Q : Test G) (x : Fin n → Zip P.k Q.k) (A B t y) :
    inner (pairTest P Q).M.joint A B t y x =
      inner P.M.joint A B t y (fstV x) * inner Q.M.joint A B t y (sndV x) := by
  have e : zipV (fstV x) (sndV x) = x := by funext i; simp [zipV,fstV,sndV]
  unfold inner
  rw [← zipOff,e]
  refine sum_congr rfl fun z hz => ?_
  unfold cond
  rw [pairMarg,pairMarg,pairMarg,pairMarg,← div_mul_div_comm,← div_mul_div_comm]
  ring

theorem pairRow (P Q : Test G) (A B t y) (i j : Fin P.k) (u v : Fin Q.k) :
    row (pairTest P Q).M.joint A B t y (zipV P.x Q.x) (zipVal _ _ (i,u)) (zipVal _ _ (j,v)) =
      row P.M.joint A B t y P.x i j * row Q.M.joint A B t y Q.x u v := by
  unfold row
  rw [← zipOff]
  refine sum_congr rfl fun z hz => ?_
  rw [pairF,pairF,pairInner,(zipUp z t j v).1,(zipUp z t j v).2]
  ring

end
end Tags

namespace Tags
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n} {R : Fin 4 → Finset (Fin n)}

def sliceSet (t : Fin n) (x : Vec n m) (S : Finset (Fin n)) := agree (S ∪ {t}) x
def rest (M : Net G m) (t : Fin n) (w : Vec n m) :=
  ∏ k ∈ univ \ {t}, M.cpt k w (w k)

theorem sliceEq (ht : ∀ j, t ∉ G j) (M : Net G m) (i : Fin m) (x : Vec n m) (S) :
    fiber M.joint t x i S =
      ∑ w ∈ sliceSet t x S, M.cpt t w i * rest M t w := by
  rw [fiber,marg_eq_agree]
  symm
  apply sum_nbij' (fun w => Function.update w t i) (fun w => Function.update w t (x t))
  · intro w hw
    apply mem_agree.mpr
    intro j hj; by_cases e : j = t
    · simp [e]
    rw [Function.update_of_ne e,Function.update_of_ne e,mem_agree.mp hw j hj]
  · intro w hw
    apply mem_agree.mpr
    intro j hj; by_cases e : j = t
    · simp [e]
    rw [Function.update_of_ne e,mem_agree.mp hw j hj,Function.update_of_ne e]
  · intro w hw
    rw [Function.update_idem,← mem_agree.mp hw t (mem_union_right _ (mem_singleton_self _)),
      Function.update_eq_self]
  · intro w hw
    have e : w t = i := (mem_agree.mp hw t (mem_union_right _ (mem_singleton_self _))).trans
      (Function.update_self _ _ _)
    rw [Function.update_idem,← e,Function.update_eq_self]
  intro w hw
  have e (j) : M.cpt j (Function.update w t i) = M.cpt j w :=
    M.local_ _ _ _ fun k hk => Function.update_of_ne (ne_of_mem_of_not_mem hk (ht j)) _ _
  rw [Model.joint,← mul_prod_erase _ _ (mem_univ t),e,Function.update_self,rest,← erase_eq]
  congr 1
  exact prod_congr rfl fun j hj => by rw [e,Function.update_of_ne (ne_of_mem_erase hj)]

theorem effectSink (ht : ∀ j, t ∉ G j) (ty : t ≠ y) (M : Net G m)
    (x : Vec n m) (i : Fin m) :
    M.effect t y (Function.update x t i) = ∑ j, fiber M.joint t x j {y} := by
  have eq : marg M.joint {y} (Function.update x t i) = ∑ j, fiber M.joint t x j {y} := by
    rw [marg_congr M.joint {y} (z := Function.update x t i) (z' := x) (by
      simp [Function.update_of_ne ty.symm]),← sum_marg_insert M.joint (by simp [ty] : t ∉ ({y} : Finset _)) x]
    simp only [fiber,union_comm {y},singleton_union]
  rw [← eq,← sum_marg_insert M.joint (by simp [ty] : t ∉ ({y} : Finset _)) (Function.update x t i)]
  let u := Function.update x t i
  have e (v : Fin m) :
      marg M.joint (insert t {y}) (Function.update u t v) = fiber M.joint t u v {y} := by
    rw [fiber,union_comm,singleton_union]
  change M.effect t y u = ∑ v, marg M.joint (insert t {y}) (Function.update u t v)
  simp only [e,sliceEq ht]
  rw [sum_comm]
  simp only [← sum_mul,M.norm,one_mul]
  simp [Model.effect,marg,sum_filter,Model.doJoint,sliceSet,agree,rest,ite_and]

theorem sinkSum (ht : ∀ j, t ∉ G j) (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (M : Net G m)
    (x : Vec n m) (i : Fin m) :
    ∑ j, row M.joint (R 2) (R 3) t y x i j =
      ∑ j, fiber M.joint t x i ∅ * fiber M.joint t x j {y} := by
  rw [row_sum hg hr hv, effectSink ht (apart hr).1, mul_sum]

/- At a sink, mixing two treatment values leaves all other slices alone.
The sum over the two exchanged entries is determined by validity. -/
theorem skew (ht : ∀ j, t ∉ G j) (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (M : Net G m)
    (x : Vec n m) (i j : Fin m) :
    row M.joint (R 2) (R 3) t y x i j + row M.joint (R 2) (R 3) t y x j i =
      fiber M.joint t x i ∅ * fiber M.joint t x j {y} +
      fiber M.joint t x j ∅ * fiber M.joint t x i {y} := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have diag (W : Net G m) := diagonal W ta tb ab ya yb x
  by_cases ij : i = j
  · subst j; rw [diag]
  let s := Equiv.swap i j
  let N : Net G m := {
    cpt := fun a w v => if a = t then M.cpt a w (s v) else M.cpt a w v
    local_ := by intro a w z e; simp only [M.local_ _ _ _ e]
    pos := by intros; split <;> exact M.pos _ _ _
    norm := by
      intro a w
      by_cases h : a = t
      · simp only [ite_eq_left h]; exact (Equiv.sum_comp s (M.cpt a w)).trans (M.norm _ _)
      simp [h,M.norm] }
  let W := mixedTable M N t (1/2) (by norm_num) (by norm_num)
  have base (w) : rest W t w = rest M t w := by
    apply prod_congr rfl
    intro b hb
    simp [W,mixedTable,show b ≠ t by simpa using (mem_sdiff.mp hb).2]
  have add (z : Vec n m) (S) (v) :
      2 * fiber W.joint t z v S = fiber M.joint t z v S + fiber M.joint t z (s v) S := by
    rw [sliceEq ht,sliceEq ht,sliceEq ht,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun w hw => ?_
    rw [base]
    simp only [W,mixedTable,ite_true,N,blend]; ring
  have si : s i = j := Equiv.swap_apply_left _ _
  have sj : s j = i := Equiv.swap_apply_right _ _
  have eq (z) (S) : fiber W.joint t z i S = fiber W.joint t z j S := by
    have a := add z S i; have b := add z S j
    rw [si] at a; rw [sj] at b; linarith
  have eqr : row W.joint (R 2) (R 3) t y x i j =
      row W.joint (R 2) (R 3) t y x j j := by simp only [row,eq]
  let d (K : Net G m) (v w) := row K.joint (R 2) (R 3) t y x v w -
    fiber K.joint t x v ∅ * fiber K.joint t x w {y}
  have total (K : Net G m) (v) : ∑ w, d K v w = 0 := by
    simp only [d,sum_sub_distrib,sinkSum ht hg hr hv,sub_self]
  have dif (v) (iv : v ≠ i) (jv : v ≠ j) : 2 * d W i v = d M i v + d M j v := by
    have ev (w : Vec n m) (h : w t = v) : W.joint w = M.joint w := by
      have hh : s v = v := Equiv.swap_apply_of_ne_of_ne iv jv
      rw [show W.joint = _ from mixedLaw M N t (1/2) (by norm_num) (by norm_num)
        (by intro b hb; simp [N,hb])]
      have nn : N.joint w = M.joint w := by
        unfold Model.joint
        refine prod_congr rfl fun b hb => ?_
        by_cases bt : b = t
        · subst b; simp [N,h,hh]
        simp [N,bt]
      simp [nn,blend]; ring
    have plus (z S) : 2 * fiber W.joint t z i S = fiber M.joint t z i S + fiber M.joint t z j S := by
      rw [add,si]
    simp only [d,row,fiberEq ev,innerEq tb ev,mul_sub,mul_sum,← mul_assoc,plus,add_mul,
      sum_add_distrib]
    ring
  have all : ∑ v, (2 * d W i v - (d M i v + d M j v)) = 0 := by
    rw [sum_sub_distrib,← mul_sum,sum_add_distrib,total,total,total]; ring
  have sub : ({i,j} : Finset _) ⊆ univ := subset_univ _
  rw [← sum_subset sub (by intro v _ hv; simp only [mem_insert,mem_singleton,not_or] at hv;
                            exact sub_eq_zero.mpr (dif v hv.1 hv.2)),sum_pair ij] at all
  simp only [d,eqr,diag,eq] at all
  linarith only [all]

end
end Tags

namespace Tags
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n} {R : Fin 4 → Finset (Fin n)}

/- Apply the exchange identity to a product of two independent copies.
It determines every entry even when the first exchange identity alone
would leave an antisymmetric error. -/
theorem isolateMatrix (q : Fin m → Fin m → ℝ) (p f : Fin m → ℝ)
    (one : ∑ i, p i = 1)
    (r : ∀ i, ∑ j, q i j = ∑ j, p i * f j)
    (s : ∀ i j, q i j + q j i = p i * f j + p j * f i)
    (sq : ∀ i j k l, q i j * q k l + q j i * q l k =
      p i * p k * (f j * f l) + p j * p l * (f i * f k)) (i j : Fin m) :
    q i j = p i * f j := by
  have col (k) : ∑ l, q l k = f k := by
    have e := sum_congr (s₁ := univ) rfl (fun l _ => s k l)
    rw [sum_add_distrib,sum_add_distrib,r,← sum_mul,one,one_mul] at e
    exact add_left_cancel e
  by_contra ne
  have flat (k) : f k = p k * ∑ l, f l := by
    have e := sum_congr (s₁ := univ) rfl (fun l _ => sq i j k l)
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,col,r,← mul_sum,
      ← mul_sum,← mul_sum,← sum_mul,← mul_sum,one] at e
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linarith only [e,congrArg (· * f k) (s i j)]
  have eq : p i * f j = p j * f i := by rw [flat j,flat i]; ring
  have b := s i j
  rw [← eq] at b
  have e := sq i j i j
  have d : p j * p j * (f i * f i) = p i * p i * (f j * f j) := by
    linarith only [congrArg (fun a => a^2) eq]
  rw [d] at e
  have zz : (q i j - p i * f j)^2 = 0 := by
    rw [show q j i = p i * f j + p i * f j - q i j by linarith only [b]] at e
    linarith only [e]
  exact ne (sub_eq_zero.mp (sq_eq_zero_iff.mp zz))

theorem sinkFixed (ht : ∀ j, t ∉ G j) (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (M : Net G m)
    (x : Vec n m) (i j : Fin m) :
    row M.joint (R 2) (R 3) t y x i j =
      fiber M.joint t x i ∅ * fiber M.joint t x j {y} := by
  apply isolateMatrix (row M.joint (R 2) (R 3) t y x) (fun i => fiber M.joint t x i ∅)
    (fun j => fiber M.joint t x j {y}) _ (sinkSum ht hg hr hv M x) (skew ht hg hr hv M x)
  · intro a b c d
    let P : Test G := ⟨m,M,x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
    have e := skew ht hg hr hv (pairTest P P).M (zipV P.x P.x)
      (zipVal _ _ (a,c)) (zipVal _ _ (b,d))
    rw [pairRow,pairRow,pairF,pairF,pairF,pairF,fz,sz] at e
    exact e
  · unfold fiber
    rw [union_comm,singleton_union,sum_marg_insert M.joint (notMem_empty t) x,marg_empty,
      ← M.doJoint_empty x,M.sum_doJoint hg]

/- Freeze the treatment argument of the child tables at the outer value.
This gives a sink model, so the identity holds for each inner value separately. -/
theorem fixedRow (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (M : Net G m)
    (x : Vec n m) (i j : Fin m) :
    row M.joint (R 2) (R 3) t y x i j =
      fiber M.joint t x i ∅ * fiber (swapRow M t (fun _ => i)).joint t x j {y} := by
  have sub : (under G {t}).Sub G := fun _ _ h => (mem_sdiff.mp h).1
  let N : Net (under G {t}) m := {
    cpt := (swapRow M t (fun _ => i)).cpt
    local_ := by
      intro b w z e
      apply M.local_
      intro k hk
      by_cases kt : k = t
      · simp [kt]
      rw [Function.update_of_ne kt,Function.update_of_ne kt]
      exact e k (mem_sdiff.mpr ⟨hk,by simp [kt]⟩)
    pos := (swapRow M t (fun _ => i)).pos
    norm := (swapRow M t (fun _ => i)).norm }
  have r := sinkFixed (by simp [under]) (acyclic_subgraph hg sub) hr
    (fun card => (hv card).anti sub) N x i j
  rw [freezeRow hg hr hv,fiberEq (P := M.joint) (Q := N.joint) (i := i) (t := t)
    (fun w hw => (swapEq M t (fun _ => i) w hw.symm).symm)]
  exact r

end
end Tags

namespace Tags
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A S U : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)}

def Closed (N : Group3 G A t t) (S : Finset (Fin n)) :=
  S ⊆ N.H ∧ ∀ e ∈ N.E, e.1 ≠ t → (e.1 ∈ S ↔ e.2 ∈ S)

/- The treatment perturbation appears in two factors. Bit flips away from
T require membership to agree across every edge there. At T the signed
sum instead puts T in the first factor and each outgoing neighbor in the second. -/
structure Split (N : Group3 G A t t) (S U : Finset (Fin n)) : Prop where
  left : Closed N S
  right : Closed N U
  src : t ∈ S
  omitT : t ∉ U
  kids : ∀ j, (t,j) ∈ N.E → j ∈ U
  early : ∀ j, (t,j) ∈ N.E → j ∉ S

theorem Split.cover {N : Group3 G A t t} (h : Split N S U) : S ∪ U = N.H := by
  apply N.connected _ (union_subset h.left.1 h.right.1) (mem_union_left _ h.src)
  rintro ⟨i,j⟩ e
  by_cases it : i = t
  · subst i
    exact iff_of_true (mem_union_left _ h.src) (mem_union_right _ (h.kids _ e))
  exact (mem_union.trans (or_congr (h.left.2 _ e it) (h.right.2 _ e it))).trans mem_union.symm

theorem Split.uniqueL {N : Group3 G A t t} {V W : Finset (Fin n)}
    (h : Split N S U) (g : Split N V W) : S = V ∧ Disjoint S W := by
  classical
  let C := N.H.filter fun i => (i ∈ S ↔ i ∈ V) ∧ ¬ (i ∈ S ∧ i ∈ W)
  have eq : C = N.H := by
    refine N.connected C (filter_subset _ _) (mem_filter.mpr ⟨N.start,
      iff_of_true h.src g.src,fun e => g.omitT e.2⟩) ?_
    rintro ⟨i,j⟩ e
    obtain ⟨hi,hj,_⟩ := N.edge _ e
    simp only [C,mem_filter,hi,hj,true_and]
    by_cases it : i = t
    · subst i
      simp [h.src,g.src,g.omitT,h.early _ e,g.early _ e]
    exact and_congr (iff_congr (h.left.2 _ e it) (g.left.2 _ e it))
      (not_congr (and_congr (h.left.2 _ e it) (g.right.2 _ e it)))
  have prop (j) (hj : j ∈ N.H) := (mem_filter.mp (show j ∈ C by rw [eq]; exact hj)).2
  exact ⟨Subset.antisymm (fun _ hi => (prop _ (h.left.1 hi)).1.mp hi)
    (fun _ hi => (prop _ (g.left.1 hi)).1.mpr hi),
    disjoint_left.mpr (fun _ hi hw => (prop _ (h.left.1 hi)).2 ⟨hi,hw⟩)⟩

theorem Split.unique {N : Group3 G A t t} {V W : Finset (Fin n)}
    (h : Split N S U) (g : Split N V W) : S = V ∧ U = W := by
  obtain ⟨rfl,d⟩ := h.uniqueL g
  have eq : ∀ X, Split N S X → N.H \ S = X := by
    intro X hx
    rw [← hx.cover,union_sdiff_left,sdiff_eq_self_of_disjoint (hx.uniqueL hx).2.symm]
  exact ⟨rfl,(eq U h).symm.trans (eq W g)⟩

def wave (N : Group3 G A t t) (S : Finset (Fin n)) (v : Colors n m) :=
  (if t ∈ S then tint v t else 1) *
    ∏ e ∈ N.E, (if e.1 = t then
      ((if e.1 ∈ S then tint v e.2 else 1) * (if e.2 ∈ S then tint v e.2 else 1)) else 1)

theorem flagClosed {N : Group3 G A t t} (c : Closed N S)
    (K : Fin n → Vec n m → ℝ) (w : Scene n m) :
    (∏ i ∈ S, flag3 N K i w) = (∏ i ∈ S, K i (core ∘ w)) * wave N S (w t) := by
  rw [flag3_prod _ _ _ c.1,signs_prod,wave]
  congr 2
  refine prod_congr rfl fun e he => ?_
  by_cases et : e.1 = t
  · simp [et]
  simp only [ite_eq_right et, c.2 _ he et]
  by_cases h : e.2 ∈ S <;> simp [h]
  unfold tint
  split <;> norm_num

theorem wave_eq {N : Group3 G A t t} (c : Closed N S) (v : Colors n m) :
    wave N S v = (if t ∈ S then tint v t else 1) *
      ∏ i ∈ S, signs N.E (fun _ => tint v) i := by
  rw [signs_prod,wave]
  congr 1
  refine prod_congr rfl fun e he => ?_
  split
  · rfl
  next ne =>
    simp only [c.2 _ he ne]
    by_cases h : e.2 ∈ S <;> simp [h]
    unfold tint; split <;> norm_num

theorem waveFlip (hg : Acyclic G) (N : Group3 G A t t)
    (v : Colors n m) :
    wave N S (toggle v t) = (if t ∈ S then -1 else 1) * wave N S v := by
  have eq : (∏ e ∈ N.E, if e.1 = t then
      ((if e.1 ∈ S then tint (toggle v t) e.2 else 1) * (if e.2 ∈ S then tint (toggle v t) e.2 else 1)) else (1:ℝ)) =
      ∏ e ∈ N.E, if e.1 = t then
      ((if e.1 ∈ S then tint v e.2 else 1) * (if e.2 ∈ S then tint v e.2 else 1)) else (1:ℝ) := by
    refine prod_congr rfl fun e he => ?_
    by_cases a : e.1 = t
    · have b : e.2 ≠ t := fun b => no_loop8 hg N t (by rwa [← show e = (t,t) from Prod.ext a b])
      rw [(toggled _ _).2.2.2 _ b]
    simp [a]
  rw [wave,eq,wave,(toggled _ _).2.2.1]
  split <;> ring

theorem waveKid {j : Fin n} {N : Group3 G A t t} (hg : Acyclic G)
    (e : (t,j) ∈ N.E) (v : Colors n m) :
    wave N S (toggle v j) = (if t ∈ S ↔ j ∈ S then 1 else -1) * wave N S v := by
  have nt : t ≠ j := by rintro rfl; exact no_loop8 hg N t e
  let f (w : Colors n m) (b : Fin n × Fin n) :=
    if b.1 = t then (if b.1 ∈ S then tint w b.2 else 1) *
      (if b.2 ∈ S then tint w b.2 else 1) else 1
  have eq : ∏ b ∈ N.E.erase (t,j), f (toggle v j) b = ∏ b ∈ N.E.erase (t,j), f v b := by
    refine prod_congr rfl fun b hb => ?_
    by_cases a : b.1 = t
    · have c : b.2 ≠ j := fun c => ne_of_mem_erase hb (Prod.ext a c)
      unfold f; rw [(toggled _ _).2.2.2 _ c]
    simp [f,a]
  have ee : f (toggle v j) (t,j) = (if t ∈ S ↔ j ∈ S then 1 else -1) * f v (t,j) := by
    simp only [f,ite_true,(toggled _ _).2.2.1]
    split_ifs <;> first | ring1 | tauto
  change _ * (∏ b ∈ N.E, f (toggle v j) b) = _ * (_ * (∏ b ∈ N.E, f v b))
  rw [← mul_prod_erase _ _ e,← mul_prod_erase N.E (f v) e,eq,ee,(toggled _ _).2.2.2 _ nt]
  ring

theorem Split.wave {N : Group3 G A t t} (g : Split N S U) (v : Colors n m) :
    tint v t * Tags.wave N S v * Tags.wave N U v = 1 := by
  rw [wave_eq g.left,wave_eq g.right,ite_eq_left g.src,ite_eq_right g.omitT,
    ← mul_assoc (tint v t) (tint v t),show tint v t * tint v t = 1 by unfold tint; split <;> norm_num,one_mul,one_mul,
    ← prod_union (g.uniqueL g).2,g.cover,signs_prod]
  refine prod_eq_one fun e he => ?_
  rw [ite_eq_left (N.edge e he).1,ite_eq_left (N.edge e he).2.1]
  unfold tint; split <;> norm_num

def shades (n : ℕ) (d : Fin m) := univ.filter fun v : Colors n m => core v = d

theorem waveSum (hg : Acyclic G) (N : Group3 G A t t) (d : Fin m)
    (c : Closed N S) (r : Closed N U) (ht : t ∉ U)
    (he : ∀ j, (t,j) ∈ N.E → j ∉ S)
    (bad : ¬ Split N S U) :
    ∑ v ∈ shades n d, tint v t * wave N S v * wave N U v = 0 := by
  have keep (i : Fin n) (v : Colors n m) (hv : v ∈ shades n d) : toggle v i ∈ shades n d :=
    mem_filter.mpr ⟨mem_univ _,(toggled v i).2.1.trans (mem_filter.mp hv).2⟩
  by_cases ts : t ∈ S
  · have hd : ¬ ∀ j, (t,j) ∈ N.E → j ∈ U := fun e => bad ⟨c,r,ts,ht,e,he⟩
    push Not at hd
    obtain ⟨j,e,nj⟩ := hd
    have nt : t ≠ j := by rintro rfl; exact no_loop8 hg N t e
    apply vanish _ _ (fun v => toggle v j) (fun v => (toggled v j).1) (keep _)
    intro v
    rw [(toggled _ _).2.2.2 _ nt,waveKid hg e,waveKid hg e]
    simp [ts,ht,nj,he j e]
  apply vanish _ _ (fun v => toggle v t) (fun v => (toggled v t).1) (keep _)
  intro v
  rw [(toggled _ _).2.2.1,waveFlip hg,waveFlip hg]
  simp [ts,ht]

theorem shades_nonempty (n : ℕ) (i : Fin m) : (shades n i).Nonempty :=
  ⟨paint n m (i,fun _ => false), by apply mem_filter.mpr; exact ⟨mem_univ _, by simp [core]⟩⟩

end
end Tags

namespace Tags
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B H S U : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)}

/- Weighted outcomes let us sum over the auxiliary bits at Y while
retaining any desired function of its original value. -/
def guess (P : Vec n m → ℝ) (A B : Finset (Fin n)) (t y : Fin n) (g : Fin m → ℝ)
    (x : Vec n m) := ∑ z ∈ off B x, cond P B (A ∪ {t}) z *
      (marg (fun w => P w * g (w y)) (B ∪ {t}) z / marg P (B ∪ {t}) z)

theorem guess_eq (h : Active G A B t y) (P : Vec n m → ℝ) (g : Fin m → ℝ) (x : Vec n m) :
    ∑ v, g v * inner P A B t y (Function.update x y v) = guess P A B t y g x := by
  have hy : y ∉ B ∪ ({t} : Finset _) := by simp [h.yb,h.ty.symm]
  simp only [inner,offUpdate h.yb,condEq P (show y ∉ B ∪ (A ∪ {t}) by
    simp [h.ya,h.yb,h.ty.symm]),mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [show (fun w => P w * g (w y)) = (fun w => g (w y) * P w) by funext; ring,
    ← test_marginal P y g hy z,sum_div,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [cond]
  rw [singleton_union,marg_congr P _ (z := Function.update z y v)
    (z' := z) (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi hy) _ _)]
  ring

theorem gFixed (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (h : Active G (R 2) (R 3) t y) (M : Net G m) (x : Vec n m) (i j : Fin m)
    (g : Fin m → ℝ) :
    (∑ z ∈ off (R 2) x, fiber M.joint t z i (R 2) *
      (fiber M.joint t z j ∅ * guess M.joint (R 2) (R 3) t y g (Function.update z t j))) =
      fiber M.joint t x i ∅ * fiber (fun w => (swapRow M t (fun _ => i)).joint w * g (w y)) t x j ∅ := by
  have eq (S : Finset (Fin n)) (ny : y ∉ S) (z : Vec n m) (v b : Fin m) :
      fiber M.joint t (Function.update z y v) b S = fiber M.joint t z b S := by
    unfold fiber
    rw [Function.update_comm h.ty.symm]
    apply marg_congr
    exact fun k hk => Function.update_of_ne (ne_of_mem_of_not_mem hk
      (show y ∉ S ∪ ({t} : Finset _) by simp [ny,h.ty.symm])) _ _
  let Q := (swapRow M t (fun _ => i)).joint
  have e := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun v _ =>
    congrArg (g v * ·) (fixedRow hg hr hv M (Function.update x y v) i j))
  simp only [row,offUpdate h.ya,eq _ h.ya,eq _ (notMem_empty y),Function.update_comm h.ty.symm,
    mul_sum] at e
  rw [sum_comm] at e
  refine Eq.trans ?_ (e.trans ?_)
  · refine sum_congr rfl fun z _ => ?_
    rw [← guess_eq h,mul_sum,mul_sum]
    exact sum_congr rfl fun v _ => by ring
  rw [show fiber (fun w => Q w * g (w y)) t x j ∅ =
    marg (fun w => g (w y) * Q w) {t} (Function.update x t j) by
      simp only [fiber,empty_union]; congr 2; funext; ring,
    ← test_marginal Q y g (A := {t}) (by simp [h.ty.symm]) (Function.update x t j),mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [fiber]
  rw [Function.update_comm h.ty.symm,singleton_union]
  ring

theorem guessOne (h : Active G A B t y) (M : Net G m) (x : Vec n m) :
    guess M.joint A B t y (fun _ => 1) x = 1 := by
  simp only [guess,mul_one,div_self (massPos M _ _),weights_one M h.plan.src]

theorem wideGuess (h : Active G A B t y) (M : Net G m) (g : Fin m → ℝ) (x : Scene n m) :
    guess (wide M).joint A B t y (g ∘ core) x = guess M.joint A B t y g (core ∘ x) := by
  let f (z : Vec n m) := marg (fun w => M.joint w * g (w y)) (B ∪ {t}) z / marg M.joint (B ∪ {t}) z
  have e := Flow.projected_adjust M x h.plan f
  have ce {k} (N : Net G k) (z : Vec n k) : cond N.joint ∅ ∅ z = 1 := by
    simp [cond,div_self (massPos N ∅ z)]
  simp only [ce,mul_one,union_empty] at e
  refine Eq.trans ?_ e
  refine sum_congr rfl fun z _ => ?_
  congr 1
  have r := wide_marg M (B ∪ {t}) z (fun _ => 1)
  simp only [mul_one] at r
  erw [wide_marg M (B ∪ {t}) z (fun w => g (w y)),r]
  apply mul_div_mul_left
  intro hz
  rw [hz,zero_mul] at r
  exact (positive_margin _ _ _).ne' r

def wt (P : Vec n m → ℝ) (K : Fin n → Vec n m → ℝ) (S : Finset (Fin n)) :=
  fun w => P w * ∏ i ∈ S, K i w

def TL (A B H : Finset (Fin n)) (t y : Fin n) (P : Test G) (g : Fin P.k → ℝ) (d j : Fin P.k) :=
  ∑ z ∈ off A P.x, fiber (wt P.M.joint P.K H) t z d A *
    (fiber P.M.joint t z j ∅ * guess P.M.joint A B t y g (Function.update z t j))

def TR (S U : Finset (Fin n)) (t y : Fin n) (P : Test G) (g : Fin P.k → ℝ) (d j : Fin P.k) :=
  fiber (wt P.M.joint P.K S) t P.x d ∅ *
    fiber (fun w => (swapRow P.M t (fun _ => d)).joint w *
      (g (w y) * ∏ i ∈ U, P.K i (Function.update w t d))) t P.x j ∅

def ratio (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n

theorem wideF (M : Net G m) (x : Scene n m) (v : Colors n m) (t S) (f : Vec n m → ℝ) :
    fiber (fun z => (wide M).joint z * f (core ∘ z)) t x v S =
      ratio (S ∪ {t}) * fiber (fun z => M.joint z * f z) t (core ∘ x) (core v) S := by
  rw [fiber,wide_marg,core_update]; rfl

theorem wideF' (M : Net G m) (x : Scene n m) (v : Colors n m) (t S) :
    fiber (wide M).joint t x v S =
      ratio (S ∪ {t}) * fiber M.joint t (core ∘ x) (core v) S := by
  simpa only [mul_one] using wideF M x v t S (fun _ => 1)

theorem wideL (h : Active G A B t y) (H) (P : Test G) (g : Fin P.k → ℝ)
    (x : Scene n P.k) (hx : core ∘ x = P.x) (v b : Colors n P.k) :
    (∑ z ∈ off A x, fiber (fun w => (wide P.M).joint w * ∏ i ∈ H, P.K i (core ∘ w)) t z v A *
      (fiber (wide P.M).joint t z b ∅ *
       guess (wide P.M).joint A B t y (g ∘ core) (Function.update z t b))) =
      ratio {t} ^ 2 * TL A B H t y P g (core v) (core b) := by
  have red (M : Net G P.k) (f : Vec n P.k → ℝ) :
      (∑ z ∈ off A x, fiber (wide M).joint t z v A * f (core ∘ z)) =
      ratio (A ∪ {t}) * ((tagSet Aᶜ).card * ∑ z ∈ off A P.x, fiber M.joint t z (core v) A * f z) := by
    simp only [wideF',mul_assoc,← mul_sum]
    rw [← hx,← expand_off A x (fun z => fiber M.joint t z (core v) A * f z)]
  have norm {k} (M : Net G k) (z : Vec n k) (i : Fin k) :
      (∑ w ∈ off A z, fiber M.joint t w i A) = fiber M.joint t z i ∅ := by
    simp only [fiber,empty_union]
    rw [← offUpdate h.ta z i (marg M.joint (A ∪ {t})),sumMargSet _ (by simpa using h.ta)]
  have e := red P.M (fun _ => 1)
  simp only [mul_one,norm] at e
  rw [wideF',empty_union,hx,← mul_assoc] at e
  have er := mul_right_cancel₀ (show fiber P.M.joint t P.x (core v) ∅ ≠ 0 from massPos _ _ _) e
  let f (z : Vec n P.k) := fiber (wt P.M.joint P.K H) t z (core v) A *
    (fiber P.M.joint t z (core b) ∅ * guess P.M.joint A B t y g (Function.update z t (core b)))
  change _ = _ * ∑ z ∈ off A P.x, f z
  rw [sq,mul_assoc]
  conv_rhs => lhs; rw [er]
  rw [mul_assoc,mul_left_comm _ (ratio {t}),
    ← hx,← expand_off A x f,mul_sum,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [wideF P.M z v t A (fun w => ∏ i ∈ H, P.K i w),wideF',empty_union,wideGuess h,core_update]
  unfold f wt
  ring

end
end Tags

namespace Tags
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B H S U : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)}

theorem continueRow (x : Vec n m) (t y) (A B : Finset (Fin n)) (b : Fin m)
    (g : Fin m → ℝ) (f : Vec n m → ℝ) (P : ℝ → Vec n m → ℝ) (q : ℝ)
    (pol : ∀ S z (r : Vec n m → ℝ), Pol (fun s => marg (fun w => P s w * r w) S z))
    (pos : ∀ s, 0 < s → s ≤ 1 → ∀ S z, 0 < marg (P s) S z)
    (eq : ∀ s, 0 < s → s < 1 →
      (∑ z ∈ off A x, f z * (fiber (P s) t z b ∅ *
        guess (P s) A B t y g (Function.update z t b))) = q) :
    (∑ z ∈ off A x, f z * (fiber (P 1) t z b ∅ *
        guess (P 1) A B t y g (Function.update z t b))) = q := by
  let D := (off A x).sigma fun z => off B (Function.update z t b)
  let F (i : Σ _ : Vec n m, Vec n m) (s : ℝ) := f i.1 * fiber (P s) t i.1 b ∅ *
    (marg (P s) (B ∪ (A ∪ {t})) i.2 * marg (fun w => P s w * g (w y)) (B ∪ {t}) i.2)
  let V (i : Σ _ : Vec n m, Vec n m) (s : ℝ) :=
    marg (P s) (A ∪ {t}) i.2 * marg (P s) (B ∪ {t}) i.2
  have pol' S z : Pol (fun s => marg (P s) S z) := by
    simpa only [mul_one] using pol S z (fun _ => 1)
  have e (s) : (∑ i ∈ D, F i s / V i s) =
      ∑ z ∈ off A x, f z * (fiber (P s) t z b ∅ *
        guess (P s) A B t y g (Function.update z t b)) := by
    rw [sum_sigma]
    simp only [F,V,guess,cond,mul_sum,div_mul_div_comm,mul_div_assoc,mul_assoc]
  rw [← e]
  apply interpolate_sum D F V (fun _ => q)
    (fun i => pol_mul (pol_mul ⟨0,deg_const _ _⟩ (pol' _ _))
      (pol_mul (pol' _ _) (pol _ _ (fun w => g (w y)))))
    (fun i => pol_mul (pol' _ _) (pol' _ _)) ⟨0,deg_const _ _⟩
    (fun i s l u => mul_pos (pos s l u _ _) (pos s l u _ _)) zero_lt_one le_rfl
  intro s hs he
  rw [e,eq s hs he]

def mix (N : Group3 G A t t) (P : Test G) (s : ℝ) (w : Scene n P.k) :=
  (wide P.M).joint w * ∏ i, ((1-s) * flag3 N P.K i w + 1)

theorem mixPol (N : Group3 G A t t) (P : Test G) (S) (z : Scene n P.k) (r : Scene n P.k → ℝ) :
    Pol (fun s => marg (fun w => mix N P s w * r w) S z) := by
  apply pol_sum _ (fun w s => mix N P s w * r w)
  intro w
  refine pol_mul (pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _
    (fun i s => (1-s) * flag3 N P.K i w + 1) ?_)) ⟨0,deg_const _ _⟩
  intro i
  refine ⟨1,fun u => ⟨_,deg_const 0 (-flag3 N P.K i w),?_⟩⟩
  intro s; ring

theorem mixNet (hg : Acyclic G) (N : Group3 G A t t) (P : Test G)
    (cen : ∀ i ∈ N.H ∩ A, Center P i) (s : ℝ) (hs : 0 < s) (he : s ≤ 1) :
    ∃ M : Net G (Fintype.card (Fin P.k × Shade n)), M.joint = mix N P s ∧
      ∀ i w v, M.cpt i w v =
      (wide P.M).cpt i w v * ((1-s)*flag3 N P.K i (Function.update w i v) + 1) := by
  have nn := fun i hi ha => cen i (mem_inter.mpr ⟨hi,ha⟩)
  let M := wide P.M
  let L (i : Fin n) (w : Scene n P.k) (v : Colors n P.k) := flag3 N P.K i (Function.update w i v)
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply flag3_local N P.loc
    intro j hj
    by_cases e : j = i
    · subst j; simp
    rw [Function.update_of_ne e,Function.update_of_ne e,h j ((mem_insert.mp hj).resolve_left e)]
  let Q : Net G (Fintype.card (Fin P.k × Shade n)) := {
    cpt := fun i w v => M.cpt i w v * ((1-s) * L i w v + 1)
    local_ := by intro i w w' h; rw [M.local_ _ _ _ h,ll _ _ _ h]
    pos := by
      intro i w v
      apply mul_pos (M.pos _ _ _)
      have small : -1 ≤ L i w v := flag3_bound N P.bd i _
      linarith [mul_le_mul_of_nonneg_left small (sub_nonneg.mpr he)]
    norm := by
      intro i w
      have e : ∑ v, M.cpt i w v * L i w v = 0 := flag3_norm hg N P.M P.K nn i w
      simp only [mul_add,mul_one,mul_left_comm (M.cpt i w _) (1-s),sum_add_distrib,
        ← mul_sum,e,M.norm,mul_zero,zero_add] }
  exact ⟨Q,by funext w; simp only [Q,mix,L,M,Model.joint,prod_mul_distrib,Function.update_eq_self],
    fun _ _ _ => rfl⟩

theorem wideReverse (M : Net G m) (w : Scene n m) (i j) :
    (wide M).joint (reverseBit w i j) = (wide M).joint w := by
  refine prod_congr rfl fun a _ => ?_
  have e := (reverse_prop w i j).2.1
  have h : core (reverseBit w i j a) = core (w a) := congrFun e a
  simp only [wide,e,h]

/- In the outer treatment marginal only the full product of perturbations
survives the signed sum over bits at T. -/
theorem signedF (hg : Acyclic G) (ta : t ∉ A) (N : Group3 G A t t) (P : Test G)
    (s : ℝ) (d : Fin P.k) (z : Scene n P.k) :
    (∑ v ∈ shades n d, tint v t * fiber (mix N P s) t z v A) =
      (1-s)^N.H.card * ∑ v ∈ shades n d,
      fiber (fun w => (wide P.M).joint w * ∏ i ∈ N.H, P.K i (core ∘ w)) t z v A := by
  let V (v : Colors n P.k) : ℝ := if core v = d then 1 else 0
  let D := agree A z
  let M (w : Scene n P.k) := V (w t) * (wide P.M).joint w
  have e (Q : Scene n P.k → ℝ) (g : Colors n P.k → ℝ) :
      (∑ v ∈ shades n d, g v * fiber Q t z v A) =
        ∑ w ∈ D, g (w t) * V (w t) * Q w := by
    rw [← marg_eq_agree,← test_marginal Q t (fun v => g v * V v) ta z]
    simp only [shades,sum_filter,V,fiber,union_comm A,singleton_union,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
  let W := fun w : Scene n P.k => (wide P.M).joint w * ∏ i ∈ N.H, P.K i (core ∘ w)
  have ew := e W (fun _ => 1)
  simp only [one_mul] at ew
  rw [e _ (fun v => tint v t),ew]
  have exp (w : Scene n P.k) : mix N P s w = (wide P.M).joint w *
      ∑ J ∈ (univ : Finset (Fin n)).powerset, (1-s)^J.card * ∏ i ∈ J, flag3 N P.K i w := by
    simp only [mix,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  simp only [exp,mul_sum]
  rw [sum_comm,sum_eq_single_of_mem N.H (mem_powerset.mpr (subset_univ _))]
  · refine sum_congr rfl fun w _ => ?_
    unfold W
    rw [← flag3_all N P.K w]; ring
  intro J _ ne
  have r := flag3_zero hg ta N P.K J ne D M (by
    intro i hi _ j w hw
    exact mem_agree.mpr fun k hk => by
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk])
    (by
      intro i _ _ j w
      have a : core (reverseBit w i j t) = core (w t) := congrFun (reverse_prop w i j).2.1 t
      simp only [M,V,a,wideReverse])
  rw [← mul_zero ((1-s)^J.card),← r,mul_sum]
  exact sum_congr rfl fun w _ => by unfold M; ring

end
end Tags

namespace Tags
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B H S U : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)}

def packet (N : Group3 G A t t) (P : Test G) (M : Net G P.k) (f : Vec n P.k → ℝ)
    (S : Finset (Fin n)) (v b : Colors n P.k) :=
  ∑ w ∈ agree {t} (Function.update (fun _ => b) t b),
    (wide M).joint w * f (core ∘ w) * ∏ i ∈ S, flag3 N P.K i (Function.update w t v)

theorem packetClosed (hg : Acyclic G) (N : Group3 G A t t) (P : Test G)
    (M : Net G P.k) (f : Vec n P.k → ℝ) (v b : Colors n P.k)
    (ne : packet N P M f S v b ≠ 0) : Closed N S := by
  by_cases sub : S ⊆ N.H
  case neg =>
    obtain ⟨i,hi,ni⟩ := not_subset.mp sub
    exact (ne (sum_eq_zero fun w _ => by rw [prod_eq_zero hi (by simp [flag3,ni]),mul_zero])).elim
  refine ⟨sub,?_⟩
  rintro ⟨i,j⟩ e it
  by_contra cut
  apply ne
  unfold packet
  apply vanish _ _ (fun w => reverseBit w i j) (fun w => (reverse_prop w i j).1)
  · intro w hw
    refine mem_agree.mpr fun k hk => ?_
    rw [reverseBit,Function.update_of_ne (show k ≠ i by simpa [mem_singleton.mp hk] using it.symm),
      mem_agree.mp hw k hk]
  intro w
  have r := reverse_prop (Function.update w t v) i j
  have eq : Function.update (reverseBit w i j) t v = reverseBit (Function.update w t v) i j := by
    simp only [reverseBit,Function.update_of_ne it,Function.update_comm it]
  have yy : (t,t) ≠ (i,j) := fun h => no_loop8 hg N t (h.symm ▸ e)
  rw [wideReverse,(reverse_prop w i j).2.1,eq,flag3_prod _ _ _ sub,flag3_prod N P.K S sub (Function.update w t v),
    r.2.1,r.2.2.2 _ _ yy,sign_cut (bit' := tint ∘ reverseBit (Function.update w t v) i j)
    (bit := tint ∘ Function.update w t v) S e cut r.2.2.1 r.2.2.2]
  ring

theorem oneAgree (x z : Vec n m) (t) (b : Fin m) :
    agree {t} (Function.update x t b) = agree {t} (Function.update z t b) := by
  ext w; simp [mem_agree]

theorem packetEq (N : Group3 G A t t) (P : Test G)
    (M : Net G P.k) (f : Vec n P.k → ℝ) (v b : Colors n P.k)
    (c : Closed N S) :
    packet N P M f S v b = wave N S v * (ratio {t} *
      fiber (fun w => M.joint w * (f w * ∏ i ∈ S, P.K i (Function.update w t (core v)))) t P.x (core b) ∅) := by
  let F (w : Vec n P.k) := f w * ∏ i ∈ S, P.K i (Function.update w t (core v))
  let z : Scene n P.k := fun _ => b
  have e := wideF M z b t ∅ F
  rw [empty_union,fiber_nil _ P.x (core ∘ z)] at e
  rw [← e,fiber,empty_union,marg_eq_agree,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [flagClosed c,Function.update_self,core_update]
  unfold F; ring

def coeff (N : Group3 G A t t) (P : Test G) (g : Fin P.k → ℝ) (y : Fin n)
    (d : Fin P.k) (b : Colors n P.k) (S U : Finset (Fin n)) :=
  ∑ v ∈ shades n d, tint v t * (packet N P P.M (fun _ => 1) S v v *
    packet N P (swapRow P.M t (fun _ => d)) (fun w => g (w y)) U v b)

def scale (t : Fin n) (d : Fin m) := ((shades n d).card : ℝ) * ratio {t} ^ 2

theorem coeffEq (N : Group3 G A t t) (P : Test G)
    (g : Fin P.k → ℝ) (y : Fin n) (d : Fin P.k) (b : Colors n P.k)
    (c : Closed N S) (r : Closed N U) :
    coeff N P g y d b S U =
      (∑ v ∈ shades n d, tint v t * wave N S v * wave N U v) *
      (ratio {t} ^ 2 * TR S U t y P g d (core b)) := by
  rw [sum_mul]
  refine sum_congr rfl fun v hv => ?_
  have e : core v = d := (mem_filter.mp hv).2
  have ef : fiber (fun w => P.M.joint w * ((fun _ => (1:ℝ)) w *
      ∏ i ∈ S, P.K i (Function.update w t d))) t P.x d ∅ =
      fiber (wt P.M.joint P.K S) t P.x d ∅ := by
    apply fiberEq
    intro w hw
    simp [wt,← hw]
  rw [packetEq _ _ _ _ _ _ c,packetEq _ _ _ _ _ _ r,e,ef]
  unfold TR; ring

theorem coeffZero (hg : Acyclic G) (N : Group3 G A t t) (P : Test G)
    (g : Fin P.k → ℝ) (y : Fin n) (d : Fin P.k) (b : Colors n P.k)
    (ht : t ∉ U) (he : ∀ j, (t,j) ∈ N.E → j ∉ S)
    (bad : ¬ Split N S U) : coeff N P g y d b S U = 0 := by
  by_cases c : Closed N S
  · by_cases r : Closed N U
    · rw [coeffEq N P g y d b c r,waveSum hg N d c r ht he bad,zero_mul]
    exact sum_eq_zero fun v _ => by
      rw [not_ne_iff.mp (mt (packetClosed (S := U) hg N P (swapRow P.M t (fun _ => d))
        (fun w => g (w y)) v b) r),mul_zero,mul_zero]
  exact sum_eq_zero fun v _ => by
    rw [not_ne_iff.mp (mt (packetClosed (S := S) hg N P P.M (fun _ => 1) v v) c),zero_mul,mul_zero]

theorem coeffGood (N : Group3 G A t t) (P : Test G)
    (g : Fin P.k → ℝ) (y : Fin n) (d : Fin P.k) (b : Colors n P.k)
    (h : Split N S U) : coeff N P g y d b S U = scale t d * TR S U t y P g d (core b) := by
  rw [coeffEq N P g y d b h.left h.right]
  simp only [h.wave,sum_const,nsmul_eq_mul,mul_one,scale,mul_assoc]

end
end Tags

namespace Tags
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B H S U : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)}

def series (N : Group3 G A t t) (P : Test G) (M : Net G P.k) (f : Vec n P.k → ℝ)
    (D : Finset (Fin n)) (v b : Colors n P.k) (s : ℝ) :=
  ∑ S ∈ D.powerset, (1-s)^S.card * packet N P M f S v b

theorem seriesEq (N : Group3 G A t t) (P : Test G) (M : Net G P.k) (f : Vec n P.k → ℝ)
    (D : Finset (Fin n)) (v b : Colors n P.k) (s : ℝ) (z : Scene n P.k) :
    series N P M f D v b s =
    ∑ w ∈ agree {t} (Function.update z t b), (wide M).joint w * f (core ∘ w) *
      ∏ i ∈ D, ((1-s) * flag3 N P.K i (Function.update w t v) + 1) := by
  rw [oneAgree z (fun _ => b)]
  simp only [series,packet,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => sum_congr rfl fun i _ => by ring

theorem firstSeries (hg : Acyclic G) (N : Group3 G A t t) (P : Test G) (s : ℝ)
    (M : Net G (Fintype.card (Fin P.k × Shade n)))
    (mc : ∀ i w v, M.cpt i w v =
      (wide P.M).cpt i w v * ((1-s)*flag3 N P.K i (Function.update w i v) + 1))
    (v : Colors n P.k) (z : Scene n P.k) :
    fiber M.joint t z v ∅ = series N P P.M (fun _ => 1) (ancestors G {t}) v v s := by
  let D := ancestors G {t}
  let M' : Net G (Fintype.card (Fin P.k × Shade n)) := {
    cpt := fun i => if i ∈ D then M.cpt i else (wide P.M).cpt i
    local_ := by intro i; split; exact M.local_ i; exact (wide P.M).local_ i
    norm := by intro i; split; exact M.norm i; exact (wide P.M).norm i
    pos := by intro i; split; exact M.pos i; exact (wide P.M).pos i }
  have ee : fiber M.joint t z v ∅ = fiber M'.joint t z v ∅ := by
    simp only [fiber,empty_union,marginalAnc hg M (fun _ h => paClosed G {t} h) (ancSelf G {t}),
      marginalAnc hg M' (fun _ h => paClosed G {t} h) (ancSelf G {t})]
    exact sum_congr rfl fun w _ => prod_congr rfl fun i hi => by simp only [M',ite_eq_left hi,D]
  rw [ee,seriesEq _ _ _ _ _ _ _ _ z,fiber,empty_union,marg_eq_agree]
  refine sum_congr rfl fun w hw => ?_
  have e : w t = v := by simpa using mem_agree.mp hw t (mem_singleton_self t)
  have ec (i : Fin n) : M'.cpt i w (w i) = (wide P.M).cpt i w (w i) *
      (if i ∈ D then ((1-s)*flag3 N P.K i w + 1) else 1) := by
    by_cases h : i ∈ D <;> simp [M',h,mc]
  rw [show Function.update w t v = w by rw [← e,Function.update_eq_self]]
  simp only [Model.joint,ec,prod_mul_distrib,mul_one,← prod_filter,filter_mem_eq_inter,univ_inter,D]

theorem secondSeries (N : Group3 G A t t) (P : Test G) (s : ℝ)
    (M : Net G (Fintype.card (Fin P.k × Shade n)))
    (mc : ∀ i w v, M.cpt i w v =
      (wide P.M).cpt i w v * ((1-s)*flag3 N P.K i (Function.update w i v) + 1))
    (g : Fin P.k → ℝ) (y : Fin n) (v b : Colors n P.k) (z : Scene n P.k)
    (kill : ∀ w, w t = core b → P.K t w = 0) :
    fiber (fun w => (swapRow M t (fun _ => v)).joint w * (g ∘ core) (w y)) t z b ∅ =
      series N P (swapRow P.M t (fun _ => core v)) (fun w => g (w y)) (univ.erase t) v b s := by
  rw [seriesEq _ _ _ _ _ _ _ _ z,fiber,empty_union,marg_eq_agree]
  refine sum_congr rfl fun w hw => ?_
  have e : w t = b := by simpa using mem_agree.mp hw t (mem_singleton_self t)
  let u := Function.update w t v
  have ec (i : Fin n) : (swapRow M t (fun _ => v)).cpt i w (w i) =
      (wide (swapRow P.M t (fun _ => core v))).cpt i w (w i) *
       (if i = t then 1 else ((1-s)*flag3 N P.K i u + 1)) := by
    simp only [swapRow,mc,wide,core_update]
    by_cases it : i = t
    · subst i
      simp only [Function.update_idem,Function.update_eq_self,ite_true]
      simp [flag3,kill (core ∘ w) (by simp [e])]
    have up : Function.update u i (w i) = u := by
      rw [show w i = u i from (Function.update_of_ne it v w).symm,Function.update_eq_self]
    rw [up,ite_eq_right it]
  simp only [Model.joint,ec,prod_mul_distrib]
  rw [← mul_prod_erase _ (fun i => if i = t then (1 : ℝ) else ((1-s)*flag3 N P.K i u + 1))
    (mem_univ t),ite_eq_left (rfl : t = t),one_mul,mul_right_comm]
  congr 1
  exact prod_congr rfl fun i hi => ite_eq_right (ne_of_mem_erase hi)

end
end Tags

namespace Tags
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B H S U : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)}

def Good (N : Group3 G A t t) (S U : Finset (Fin n)) := Split N S U ∧ S ⊆ ancestors G {t}

/- Expand the two factors on the right of the row identity. A surviving
pair must partition the family, so its degree is the size of the family.
Connectedness ensures that there is at most one such pair. -/
theorem seriesSum (hg : Acyclic G) (N : Group3 G A t t) (P : Test G)
    (g : Fin P.k → ℝ) (y : Fin n) (d : Fin P.k) (b : Colors n P.k) (s q : ℝ)
    (yes : ∀ S U, Good N S U → TR S U t y P g d (core b) = q)
    (no : (¬ ∃ S U, Good N S U) → q = 0) :
    (∑ v ∈ shades n d, tint v t * (series N P P.M (fun _ => 1) (ancestors G {t}) v v s *
      series N P (swapRow P.M t (fun _ => d)) (fun w => g (w y)) (univ.erase t) v b s)) =
      (1-s)^N.H.card * (scale t d * q) := by
  let D := (ancestors G {t}).powerset
  let E := ((univ : Finset (Fin n)).erase t).powerset
  let F (S U : Finset (Fin n)) := (1-s)^S.card * (1-s)^U.card * coeff N P g y d b S U
  have z (S) (hs : S ∈ D) (U) (hu : U ∈ E) (bad : ¬ Good N S U) : F S U = 0 := by
    have sub : S ⊆ ancestors G {t} := mem_powerset.mp hs
    have early : ∀ j, (t,j) ∈ N.E → j ∉ S := by
      intro j e hj
      obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp (sub hj)
      exact mem_parent_no_reverse hg (N.edge _ e).2.2.2 (mem_singleton.mp hw ▸ p)
    have ht : t ∉ U := fun a => (notMem_erase _ _) (mem_powerset.mp hu a)
    unfold F
    rw [coeffZero hg N P g y d b ht early (fun h => bad ⟨h,sub⟩),mul_zero]
  refine Eq.trans (b := ∑ S ∈ D, ∑ U ∈ E, F S U) ?_ ?_
  · simp only [series,F,coeff,sum_mul]
    simp only [mul_sum]
    rw [sum_comm (s := shades n d)]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun U _ => sum_congr rfl fun v _ => by ring
  by_cases ex : ∃ S U, Good N S U
  · obtain ⟨S,U,gu⟩ := ex
    have hs : S ∈ D := mem_powerset.mpr gu.2
    have hu : U ∈ E := mem_powerset.mpr (fun i hi =>
      mem_erase.mpr ⟨ne_of_mem_of_not_mem hi gu.1.omitT,mem_univ _⟩)
    rw [sum_eq_single_of_mem S hs,sum_eq_single_of_mem U hu]
    · unfold F
      rw [← pow_add,← card_union_of_disjoint (gu.1.uniqueL gu.1).2,gu.1.cover,
        coeffGood N P g y d b gu.1,yes _ _ gu]
    · exact fun V hv ne => z S hs V hv (fun e => ne (e.1.unique gu.1).2)
    exact fun V hv ne => sum_eq_zero fun W hw => z V hv W hw (fun e => ne (e.1.unique gu.1).1)
  rw [no ex,mul_zero,mul_zero]
  exact sum_eq_zero fun S hs => sum_eq_zero fun U hu => z S hs U hu (fun e => ex ⟨S,U,e⟩)

theorem scaleNe (t : Fin n) (d : Fin m) : scale t d ≠ 0 := by
  have e : (tagSet ({t} : Finset _)).Nonempty :=
    ⟨fun _ _ => false,mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩⟩
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr (shades_nonempty n d)).ne')
    (pow_ne_zero _ (div_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr e).ne')
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))))

/- Cancel the common power of the perturbation parameter. Clear the
positive denominators by interpolation, then project away the extra bits. -/
theorem transferT (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (h : Active G (R 2) (R 3) t y) (N : Group3 G (R 2) t t) (P : Test G)
    (g : Fin P.k → ℝ) (d j : Fin P.k) (cen : ∀ i ∈ N.H ∩ R 2, Center P i)
    (kill : ∀ w, w t = j → P.K t w = 0) (q : ℝ)
    (yes : ∀ S U, Good N S U → TR S U t y P g d j = q)
    (no : (¬ ∃ S U, Good N S U) → q = 0) :
    TL (R 2) (R 3) N.H t y P g d j = q := by
  let x : Scene n P.k := fun i => paint n P.k (P.x i,fun _ => false)
  let b := paint n P.k (j,fun _ => false)
  have hx : core ∘ x = P.x := by funext i; simp [x,core]
  have hb : core b = j := by simp [b,core]
  let F (z : Scene n P.k) := ∑ v ∈ shades n d,
      fiber (fun w => (wide P.M).joint w * ∏ i ∈ N.H, P.K i (core ∘ w)) t z v (R 2)
  have pos (s) (l : 0 < s) (u : s ≤ 1) (S z) : 0 < marg (mix N P s) S z := by
    obtain ⟨M,e,_⟩ := mixNet hg N P cen s l u
    rw [← e]; exact positive_margin _ _ _
  have e := continueRow x t y (R 2) (R 3) b (g ∘ core) F (mix N P) (scale t d * q) (mixPol N P) pos
  have eq (s : ℝ) (l : 0 < s) (u : s < 1) :
      (∑ z ∈ off (R 2) x, F z * (fiber (mix N P s) t z b ∅ *
        guess (mix N P s) (R 2) (R 3) t y (g ∘ core) (Function.update z t b))) =
        scale t d * q := by
    obtain ⟨M,em,mc⟩ := mixNet hg N P cen s l u.le
    apply mul_left_cancel₀ (pow_pos (sub_pos.mpr u) N.H.card).ne'
    rw [← seriesSum hg N P g y d b s q (by rw [hb]; exact yes) no,mul_sum]
    simp only [← mul_assoc ((1-s)^N.H.card),F,← signedF hg h.ta N P s d]
    simp only [sum_mul]
    rw [sum_comm,← em]
    refine sum_congr rfl fun v hv' => ?_
    have ev : core v = d := (mem_filter.mp hv').2
    have eq := gFixed hg hr hv h M x v b (g ∘ core)
    rw [firstSeries hg N P s M mc v x,secondSeries N P s M mc g y v b x
      (by rw [hb]; exact kill),ev] at eq
    rw [← eq,mul_sum]
    exact sum_congr rfl fun z _ => by ring
  have r := e eq
  have w : mix N P 1 = (wide P.M).joint := by funext z; simp [mix]
  simp only [w,F,sum_mul] at r
  rw [sum_comm] at r
  apply mul_left_cancel₀ (scaleNe t d)
  rw [← r]
  unfold scale
  rw [mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun v hv' => ?_
  rw [wideL h _ P g x hx,hb,show core v = d from (mem_filter.mp hv').2]

end
end Tags

namespace Tags
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B H S U : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)}

def zipG {k : ℕ} (g : Fin m → ℝ) (f : Fin k → ℝ) (u : Zip m k) :=
  g ((zipVal m k).symm u).1 * f ((zipVal m k).symm u).2

theorem pairWt (P Q : Test G) (w : Fin n → Zip P.k Q.k) (i : Fin P.k) (j : Fin Q.k)
    (t S H) :
    fiber (wt (pairTest P Q).M.joint (pairTest P Q).K H) t w (zipVal _ _ (i,j)) S =
      fiber (wt P.M.joint P.K H) t (fstV w) i S * fiber (wt Q.M.joint Q.K H) t (sndV w) j S := by
  unfold fiber
  rw [← (zipUp w t i j).1,← (zipUp w t i j).2,← zipSum]
  refine congrArg (fun f => marg f _ (Function.update w t (zipVal _ _ (i,j)))) (funext fun z => ?_)
  simp only [wt,Model.joint,prod_mul_distrib,fstV,sndV]
  ring

theorem pairGuess (P Q : Test G) (g : Fin P.k → ℝ) (f : Fin Q.k → ℝ)
    (x : Fin n → Zip P.k Q.k) (A B t y) :
    guess (pairTest P Q).M.joint A B t y (zipG g f) x =
      guess P.M.joint A B t y g (fstV x) * guess Q.M.joint A B t y f (sndV x) := by
  have e : zipV (fstV x) (sndV x) = x := by funext i; simp [zipV,fstV,sndV]
  have w (z : Fin n → Zip P.k Q.k) : marg (fun w => (pairTest P Q).M.joint w *
      zipG g f (w y)) (B ∪ {t}) z =
      marg (fun w => P.M.joint w * g (w y)) (B ∪ {t}) (fstV z) *
      marg (fun w => Q.M.joint w * f (w y)) (B ∪ {t}) (sndV z) := by
    rw [← zipSum]
    refine congrArg (fun r => marg r (B ∪ {t}) z) (funext fun u => ?_)
    simp only [Model.joint,prod_mul_distrib,fstV,sndV,zipG]
    ring
  unfold guess
  rw [← zipOff,e]
  refine sum_congr rfl fun z hz => ?_
  unfold cond
  rw [w,pairMarg,pairMarg,pairMarg,← div_mul_div_comm,← div_mul_div_comm]
  ring

theorem pairTL (P Q : Test G) (g : Fin P.k → ℝ) (f : Fin Q.k → ℝ)
    (d j : Fin P.k) (u v : Fin Q.k) :
    TL A B H t y (pairTest P Q) (zipG g f) (zipVal _ _ (d,u)) (zipVal _ _ (j,v)) =
      TL A B H t y P g d j * TL A B H t y Q f u v := by
  unfold TL
  rw [← zipOff,show (pairTest P Q).x = zipV P.x Q.x from rfl]
  refine sum_congr rfl fun z hz => ?_
  rw [pairWt,pairF,pairGuess,(zipUp z t j v).1,(zipUp z t j v).2]
  ring

theorem pairTR (P Q : Test G) (g : Fin P.k → ℝ) (f : Fin Q.k → ℝ)
    (d j : Fin P.k) (u v : Fin Q.k) :
    TR S U t y (pairTest P Q) (zipG g f) (zipVal _ _ (d,u)) (zipVal _ _ (j,v)) =
      TR S U t y P g d j * TR S U t y Q f u v := by
  unfold TR
  rw [show (pairTest P Q).x = zipV P.x Q.x from rfl,pairWt,fz,sz,mul_mul_mul_comm
    (fiber (wt P.M.joint P.K S) t P.x d ∅) _ (fiber (wt Q.M.joint Q.K S) t Q.x u ∅)]
  congr 1
  let w := zipV P.x Q.x
  have a := zipUp w t j v
  simp only [w,fz,sz] at a
  simp only [fiber]
  rw [← a.1,← a.2,← zipSum]
  refine congrArg (fun r => marg r (∅ ∪ {t}) (Function.update w t (zipVal _ _ (j,v)))) (funext fun z => ?_)
  have eq :
      (swapRow (pairTest P Q).M t (fun _ => zipVal _ _ (d,u))).joint z =
      (swapRow P.M t (fun _ => d)).joint (fstV z) *
      (swapRow Q.M t (fun _ => u)).joint (sndV z) := by
    simp only [Model.joint,swapRow,prod_mul_distrib,(zipUp z t d u).1,(zipUp z t d u).2]
    rfl
  rw [eq]
  simp only [prod_mul_distrib,(zipUp z t d u).1,(zipUp z t d u).2,zipG]
  change _ * (g (fstV z y) * f (sndV z y) * _) = _
  ring

def Hit (A B H : Finset (Fin n)) (t y : Fin n) (G : Graph (Fin n)) (S : Finset (Fin n)) :=
  ∃ (P : Test G) (g : Fin P.k → ℝ) (d j : Fin P.k),
    TL A B H t y P g d j ≠ 0 ∧ (∀ w, w t = j → P.K t w = 0) ∧ ∀ i ∈ S, Center P i

theorem baseline (h : Active G A B t y) (H) : Hit A B H t y G ∅ := by
  let K (i : Fin n) (w : Vec n 2) : ℝ := if i = t ∧ w i = 1 then 0 else 1
  let P : Test G := ⟨2,Binary.fair G,fun _ => 0,K,by
    intro i z w e; simp only [K,e i (mem_insert_self _ _)],by
    intro i w; unfold K; split <;> simp⟩
  refine ⟨P,fun _ => 1,(0 : Fin 2),(1 : Fin 2),?_,?_,by simp⟩
  · apply ne_of_gt
    refine sum_pos ?_ ⟨P.x,by simp [off]⟩
    intro z _
    have a : fiber (wt P.M.joint P.K H) t z 0 A = fiber P.M.joint t z 0 A := by
      apply fiberEq
      intro w hw
      have e (i : Fin n) : P.K i w = 1 := by
        change K i w = 1
        by_cases it : i = t
        · subst i; simp only [K,hw]; norm_num
        simp [K,it]
      simp [wt,e]
    rw [a,guessOne h,mul_one]
    exact mul_pos (positive_margin _ _ _) (positive_margin _ _ _)
  intro w hw
  change K t w = 0
  exact ite_eq_left ⟨rfl,hw⟩

end
end Tags

namespace Tags
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B H S U : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)}

def clamp (W : Vec n m → ℝ) (A : Finset (Fin n)) (u : Vec n m) (w : Vec n m) :=
  if ∀ i ∈ A, w i = u i then W w else 0

theorem clampEval (W : Vec n m → ℝ) (P : Vec n m → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (ta : t ∉ A) (x u : Vec n m) (hx : ∀ i ∉ A, u i = x i) (xt : x t = u t)
    (g : Fin m → ℝ) :
    (∑ z ∈ off A x, fiber (clamp W A u) t z (x t) A *
      (fiber P t z (x t) ∅ * guess P A B t y g (Function.update z t (x t)))) =
      marg W (A ∪ {t}) u * (marg P {t} x * guess P A B t y g u) := by
  rw [sum_eq_single_of_mem u (by simpa [off] using hx)]
  · rw [fiber_nil _ x u,show fiber P t x (x t) ∅ = marg P {t} x by simp [fiber],
      xt,Function.update_eq_self,fiber,Function.update_eq_self]
    congr 1
    rw [marg_eq_agree,marg_eq_agree]
    exact sum_congr rfl fun w hw => ite_eq_left (fun i hi => mem_agree.mp hw _ (mem_union_left _ hi))
  intro z hz ne
  have ze : fiber (clamp W A u) t z (x t) A = 0 := by
    rw [fiber,marg_eq_agree]
    refine sum_eq_zero fun w hw => ite_eq_right fun e => ne ?_
    funext i
    by_cases hi : i ∈ A
    · have a := (mem_agree.mp hw i (mem_union_left _ hi)).symm.trans (e _ hi)
      rwa [Function.update_of_ne (ne_of_mem_of_not_mem hi ta)] at a
    exact (off_eq hz i hi).trans (hx i hi).symm
  rw [ze,zero_mul]

theorem guessPoint (h : Active G A B t y) (P : Vec n m → ℝ) (x : Vec n m) (v : Fin m) :
    guess P A B t y (fun w => if w = v then 1 else 0) x =
      inner P A B t y (Function.update x y v) := by
  rw [← guess_eq h]
  simp

/- A centered test with nonzero response exists for each required node.
Otherwise a difference of two indicators divided by the local table would
force the prediction to ignore that node in every model. -/
theorem singleHit (hG : Acyclic G) (h : Active G A B t y)
    (cover : ∀ i ∈ A, ∃ c ∈ H, i ∈ insert c (G c)) {a} (ah : a ∈ H) (ha : a ∈ A) :
    ∃ (P : Test G) (g : Fin P.k → ℝ) (d j : Fin P.k), TL A B H t y P g d j ≠ 0 ∧ Center P a := by
  by_contra nope
  have mu (P : Test G) (cen : Center P a) (g : Fin P.k → ℝ) (d j : Fin P.k) :
      TL A B H t y P g d j = 0 := by
    by_contra ne
    exact nope ⟨P,g,d,j,ne,cen⟩
  apply inner_varies hG h ha
  classical
  intro m M x u hx
  let δ (z w : Vec n m) : ℝ := if w a = z a then 1 else 0
  let r (w : Vec n m) := (δ x w - δ u w) / M.cpt a w (w a)
  let C := 1 + ∑ w, |r w|
  have cp : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => abs_nonneg _)
  let L (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → w j = x j then 1 else 0
  let K (i : Fin n) (w : Vec n m) := L i w * (if i = a then r w / C else 1)
  have loc (i z w) (h : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have e : L i z = L i w := by
      have hh : (∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → z j = x j) ↔
          (∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → w j = x j) := by
        exact ⟨fun g j hj n e => (h j e).symm.trans (g _ hj n e),
          fun g j hj n e => (h j e).trans (g _ hj n e)⟩
      simp only [L,hh]
    by_cases ei : i = a
    · subst i
      simp only [K,e,r,δ,h a (mem_insert_self _ _),M.local_ a z w
        (fun j hj => h j (mem_insert_of_mem hj))]
    simp only [K,e,ite_eq_right ei]
  have bd (i w) : |K i w| ≤ 1 := by
    have h : |r w / C| ≤ 1 := by
      rw [abs_div,abs_of_pos cp,div_le_one cp]
      exact le_add_of_nonneg_of_le zero_le_one
        (single_le_sum (f := fun z => |r z|) (fun _ _ => abs_nonneg _) (mem_univ w))
    unfold K L
    split_ifs <;> simp [h]
  let P : Test G := ⟨m,M,x,K,loc,bd⟩
  have cen : Center P a := by
    intro z
    change (∑ v, M.cpt a z v * K a (Function.update z a v)) = 0
    have eq (v) : M.cpt a z v * K a (Function.update z a v) =
        (L a z / C) * ((if v = x a then 1 else 0) - (if v = u a then 1 else 0)) := by
      have el : L a (Function.update z a v) = L a z := by
        unfold L
        congr 1
        apply propext
        apply forall_congr'; intro j
        apply forall_congr'; intro _
        apply forall_congr'; intro ne
        rw [Function.update_of_ne ne]
      have em : M.cpt a (Function.update z a v) = M.cpt a z := by
        apply M.local_
        obtain ⟨rank,hh⟩ := hG
        exact fun j hj => Function.update_of_ne (ne_of_apply_ne rank (ne_of_lt (hh _ _ hj))) _ _
      simp only [K,el,r,δ,ite_true,Function.update_self,em]
      rw [mul_left_comm,← mul_div_assoc,mul_div_cancel₀ _ (M.pos _ _ _).ne']
      ring
    simp only [eq,← mul_sum,sum_sub_distrib]
    simp
  let f (z w : Vec n m) := if ∀ j ∈ A, w j = z j then M.joint w / M.cpt a w (w a) else 0
  have eq (w) : C * (M.joint w * ∏ i ∈ H, K i w) = f x w - f u w := by
    have e : (∏ i ∈ H, K i w) = (∏ i ∈ H, L i w) * (r w / C) := by
      simp only [K,prod_mul_distrib,prod_ite_eq',ite_eq_left ah]
    rw [e]
    by_cases h : ∀ j ∈ A, j ≠ a → w j = x j
    · have px : (∏ i ∈ H, L i w) = 1 :=
        prod_eq_one fun i _ => ite_eq_left fun j hj ne _ => h j hj ne
      have p (z : Vec n m) (hz : ∀ i, i ≠ a → z i = x i) :
          (∀ j ∈ A, w j = z j) ↔ w a = z a := by
        refine ⟨fun hh => hh _ ha,fun he j hj => ?_⟩
        by_cases ne : j = a
        · exact ne.symm ▸ he
        exact (h j hj ne).trans (hz j ne).symm
      rw [px,one_mul,mul_left_comm,mul_div_cancel₀ _ cp.ne']
      simp only [f,p x (fun _ _ => rfl),p u hx,r,δ]
      split_ifs <;> ring
    obtain ⟨j,hj⟩ := not_forall.mp h
    obtain ⟨hj,hj'⟩ := not_imp.mp hj
    obtain ⟨ne,no⟩ := not_imp.mp hj'
    obtain ⟨c,hc,e⟩ := cover j hj
    have l : L c w = 0 := ite_eq_right fun h => no (h j hj ne e)
    have fx : f x w = 0 := ite_eq_right fun h => no (h j hj)
    have fu : f u w = 0 := ite_eq_right fun h => no ((h j hj).trans (hx j ne))
    rw [prod_eq_zero hc l,fx,fu]; ring
  let W (w : Vec n m) := M.joint w / M.cpt a w (w a)
  have mm (z) : C * fiber (wt M.joint K H) t z (x t) A =
      fiber (clamp W A x) t z (x t) A - fiber (clamp W A u) t z (x t) A := by
    simp only [fiber,marg,mul_sum,wt,eq,sum_sub_distrib]
    rfl
  have e (g : Fin m → ℝ) :
      marg W (A ∪ {t}) x * (marg M.joint {t} x * guess M.joint A B t y g x) =
      marg W (A ∪ {t}) u * (marg M.joint {t} x * guess M.joint A B t y g u) := by
    have r := congrArg (C * ·) (mu P cen g (x t) (x t))
    simp only [TL,P,mul_sum,← mul_assoc C,mm,sub_mul,sum_sub_distrib,mul_zero] at r
    rw [clampEval W M.joint t y A B h.ta x x (fun _ _ => rfl) rfl g,
      clampEval W M.joint t y A B h.ta x u (fun i hi => hx i (ne_of_mem_of_not_mem ha hi).symm)
        (hx t (ne_of_mem_of_not_mem ha h.ta).symm).symm g] at r
    exact sub_eq_zero.mp r
  have n := e (fun _ => 1)
  rw [guessOne h,guessOne h,mul_one] at n
  have r := e (fun v => if v = x y then 1 else 0)
  rw [guessPoint h,guessPoint h,Function.update_eq_self,← hx y (ne_of_mem_of_not_mem ha h.ya).symm,
    Function.update_eq_self,← mul_assoc,← mul_assoc,n] at r
  have pos : 0 < marg W (A ∪ {t}) u := by
    rw [marg_eq_agree]
    exact sum_pos (fun w _ => div_pos (joint_pos M w) (M.pos _ _ _))
      ⟨u,mem_agree.mpr fun _ _ => rfl⟩
  exact mul_left_cancel₀ (mul_ne_zero pos.ne' (massPos _ _ _)) r

theorem hitAll (hg : Acyclic G) (h : Active G A B t y)
    (cov : ∀ i ∈ A, ∃ c ∈ H, i ∈ insert c (G c))
    (S) (hs : S ⊆ H ∩ A) : Hit A B H t y G S := by
  induction S using Finset.induction_on with
  | empty => exact baseline h H
  | @insert a S _ ih =>
    obtain ⟨ha,hs⟩ := insert_subset_iff.mp hs
    obtain ⟨P,g,d,j,np,kp,cp⟩ := ih hs
    obtain ⟨Q,f,u,v,nq,cq⟩ := singleHit hg h cov (mem_inter.mp ha).1 (mem_inter.mp ha).2
    refine ⟨pairTest P Q,zipG g f,zipVal _ _ (d,u),zipVal _ _ (j,v),?_,?_,?_⟩
    · rw [pairTL]; exact mul_ne_zero np nq
    · intro w hw
      change P.K t (fstV w) * Q.K t (sndV w) = 0
      rw [kp _ (by simp [fstV,hw]),zero_mul]
    intro i hi
    apply pair_center
    rcases mem_insert.mp hi with rfl|hi
    · exact Or.inr cq
    exact Or.inl (cp _ hi)

end
end Tags

namespace Tags
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B H S U : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)}

def Universal (G : Graph (Fin n)) (A B H S U : Finset (Fin n)) (t y : Fin n) :=
  ∀ (P : Test G) (g : Fin P.k → ℝ) (d j : Fin P.k), TL A B H t y P g d j = TR S U t y P g d j

/- Combine the centered tests by independent products. Pairing this
nonzero witness with any test removes the centering restrictions by cancellation. -/
theorem tensorT (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (h : Active G (R 2) (R 3) t y) (N : Group3 G (R 2) t t)
    (cov : ∀ a ∈ R 2, ∃ c ∈ N.H, a ∈ insert c (G c)) :
    ∃ S U, Good N S U ∧ Universal G (R 2) (R 3) N.H S U t y := by
  obtain ⟨Q,f,u,v,nq,kq,cq⟩ := hitAll hg h cov _ Subset.rfl
  have ex : ∃ S U, Good N S U := by
    by_contra no
    exact nq (transferT hg hr hv h N Q f u v cq kq 0
      (fun S U e => (no ⟨S,U,e⟩).elim) (fun _ => rfl))
  obtain ⟨S,U,e⟩ := ex
  have eq (P : Test G) (g : Fin P.k → ℝ) (d j : Fin P.k) (c : ∀ i ∈ N.H ∩ R 2, Center P i)
      (k : ∀ w, w t = j → P.K t w = 0) :
      TL (R 2) (R 3) N.H t y P g d j = TR S U t y P g d j := by
    apply transferT hg hr hv h N P g d j c k
    · intro V W h'
      rw [(h'.1.unique e.1).1,(h'.1.unique e.1).2]
    exact fun no => (no ⟨S,U,e⟩).elim
  refine ⟨S,U,e,?_⟩
  intro P g d j
  have a := eq (pairTest P Q) (zipG g f) (zipVal _ _ (d,u)) (zipVal _ _ (j,v))
    (fun i hi => pair_center P Q i (Or.inr (cq i hi))) (by
      intro w hw
      change P.K t (fstV w) * Q.K t (sndV w) = 0
      rw [kq _ (by simp [sndV,hw]),mul_zero])
  rw [pairTL,pairTR,← eq Q f u v cq kq] at a
  exact mul_right_cancel₀ nq a

def visible (G : Graph (Fin n)) (A S : Finset (Fin n)) :=
  A.filter fun a => ∃ i ∈ S, a ∈ insert i (G i)

theorem tagTest (G : Graph (Fin n)) (A : Finset (Fin n)) (x : Vec n m) :
    ∃ K : Fin n → Vec n m → ℝ, (∀ i z w, (∀ j ∈ insert i (G i), z j = w j) → K i z = K i w) ∧
      (∀ i z, |K i z| ≤ 1) ∧
      ∀ S w, (∏ i ∈ S, K i w) = if ∀ j ∈ visible G A S, w j = x j then 1 else 0 := by
  let K (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ A, j ∈ insert i (G i) → w j = x j then 1 else 0
  refine ⟨K,?_,by intros; unfold K; split <;> simp,?_⟩
  · intro i z w h
    have hh : (∀ j ∈ A, j ∈ insert i (G i) → z j = x j) ↔
        (∀ j ∈ A, j ∈ insert i (G i) → w j = x j) :=
      ⟨fun g j hj e => (h j e).symm.trans (g _ hj e),
        fun g j hj e => (h j e).trans (g _ hj e)⟩
    simp only [K,hh]
  intro S w
  split
  next h => exact prod_eq_one fun i hi => ite_eq_left fun j hj e => h j (mem_filter.mpr ⟨hj,i,hi,e⟩)
  next h =>
    push Not at h
    obtain ⟨i,hi,e⟩ := h
    obtain ⟨ia,c,hc,hic⟩ := mem_filter.mp hi
    exact prod_eq_zero hc (ite_eq_right fun h => e (h _ ia hic))

theorem tagged (h : Active G A B t y) (cov : ∀ a ∈ A, ∃ c ∈ H, a ∈ insert c (G c))
    (all : Universal G A B H S U t y) (M : Net G m) (x : Vec n m) (g : Fin m → ℝ) :
    marg M.joint (A ∪ {t}) x * (marg M.joint {t} x * guess M.joint A B t y g x) =
    marg M.joint (visible G A S ∪ {t}) x *
      marg (fun w => M.joint w * g (w y)) (visible G A U ∪ {t}) x := by
  have eq : visible G A H = A := filter_true_of_mem cov
  obtain ⟨K,l,b,r⟩ := tagTest G A x
  let P : Test G := ⟨m,M,x,K,l,b⟩
  have e := all P g (x t) (x t)
  simp only [TL,TR,P] at e
  have wtH : wt M.joint K H = clamp M.joint A x := by
    funext w
    simp [wt,r H,eq,clamp,mul_ite]
  have replace :
      fiber (fun w => (swapRow M t (fun _ => x t)).joint w *
        (g (w y) * ∏ i ∈ U, K i (Function.update w t (x t)))) t x (x t) ∅ =
      fiber (fun w => M.joint w * g (w y) * ∏ i ∈ U, K i w) t x (x t) ∅ := by
    apply fiberEq
    intro w hw
    rw [swapEq M _ _ _ hw.symm,← hw,Function.update_eq_self,mul_assoc]
  rw [wtH,clampEval M.joint M.joint t y A B h.ta x x (fun _ _ => rfl) rfl g,replace] at e
  simp only [fiber,empty_union,Function.update_eq_self] at e
  unfold wt at e
  rw [markedMarg _ _ _ (r S),markedMarg (fun w => M.joint w * g (w y)) _ _ (r U)] at e
  exact e

theorem taggedCond (h : Active G A B t y) (cov : ∀ a ∈ A, ∃ c ∈ H, a ∈ insert c (G c))
    (all : Universal G A B H S U t y) (M : Net G m) (x : Vec n m) :
    inner M.joint A B t y x = cond M.joint {y} (visible G A U ∪ {t}) x := by
  have one := tagged h cov all M x (fun _ => 1)
  simp only [guessOne h,mul_one] at one
  have e := tagged h cov all M x (fun v => if v = x y then 1 else 0)
  rw [guessPoint h,Function.update_eq_self,← mul_assoc,one,mul_assoc] at e
  have r := mul_left_cancel₀ (massPos _ _ _) e
  have em (w : Vec n m) : (if w y = x y then (1:ℝ) else 0) =
      if ∀ i ∈ ({y} : Finset _), w i = x i then 1 else 0 := by simp
  rw [markedMarg M.joint (fun w => if w y = x y then 1 else 0) x em] at r
  rw [cond,← r,mul_div_cancel_left₀ _ (massPos _ _ _)]

/- Local indicators pin each member of A wherever its value is read.
The second factor must see every member of A, since otherwise the prediction
would ignore a member. Thus the conditional recovered by taggedCond uses all of A. -/
theorem projection (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (h : Active G (R 2) (R 3) t y) : Projects G (R 2) (R 3) t y := by
  obtain ⟨N,cover,_⟩ := Flow.group t (G := G) h.ta
  have cov (i) (hi : i ∈ R 2) := cover i hi (h.ra i hi).2
  obtain ⟨S,U,_,all⟩ := tensorT hg hr hv h N cov
  have vis : visible G (R 2) U = R 2 := by
    apply Subset.antisymm (filter_subset _ _)
    intro a ha
    by_contra miss
    change a ∉ visible G (R 2) U at miss
    apply inner_varies hg h ha
    intro m M x u hx
    rw [taggedCond h cov all M x,taggedCond h cov all M u]
    apply cond_congr
    intro i hi
    exact (hx i (ne_of_mem_of_not_mem hi (by simp [miss,ne_of_mem_of_not_mem ha h.ya,
      ne_of_mem_of_not_mem ha h.ta]))).symm
  intro m M x
  rw [taggedCond h cov all M x,vis]

end
end Tags

end

theorem necessary : Formula.SetNecessary F H := by
  apply Tags.projects_suffice
  intro n G hg R t y hr hv h
  exact Tags.projection hg hr hv h

end IdTheory.Discovered.Shape51

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape51.F IdTheory.Discovered.Shape51.H :=
  IdTheory.Discovered.Shape51.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape51.F IdTheory.Discovered.Shape51.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape51.necessary

#print axioms IdTheory.Discovered.Shape51.necessary
