import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia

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
namespace S23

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

end S23

namespace S41

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) (sum_{t} P(t) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2, 3}))))))

/-- The criterion: (({T} ⊥ {Y} | {} in G[bar T,B]) ∧ (((({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ (({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[under B])))) ∨ (({T} ⊥ {Y} | {A, B} in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({B} ⊥ {Y} | {} in G))))). -/
def C : Crit 4 := (.and (.dsep ⟨[0, 3], []⟩ [0] [1] []) (.or (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[], [3]⟩ [3] [1] [0])))) (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [3] [1] [])))))

/-- When a variable `C` may be removed, from A: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); from B: ((({A} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G) ∧ ({T, Y, A} ⊥ {C} | {B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3]))) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.and (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [0, 1, 2] [4] [3])))))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b | t) [Σ_{t'} P(t') P(y | a, b, t')]: ({A} ⊥ {T} | {B} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [2] [0] [3])

/-- Its criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_1 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a} P(a | t) P(y | a): ({T} ⊥ {Y} | {A, B} in G). -/
def W_2 : Crit 4 := (.dsep ⟨[], []⟩ [0] [1] [2, 3])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C_2 : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- Its removals: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D_2 : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.viaWhole W_2 ![[0], [1], [3]] (C_2.pruned D_2)))) D
-- Set version of the reduction target for step 1.
private def F17 : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2, 3}))))))

section GraphFacts

variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- The two closures in DSep use this finite bound on inflationary iteration.
omit [DecidableEq ι] in
private theorem iter_closed (f : Finset ι → Finset ι) (hf : ∀ s, s ⊆ f s)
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
private theorem iter_seed (f : Finset ι → Finset ι) (hf : ∀ s, s ⊆ f s)
    (s : Finset ι) (k : ℕ) : s ⊆ f^[k] s := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Subset.trans ih (hf _)

variable {G : Graph ι} {S A Z X Y : Finset ι} {i j : ι}

private theorem anc_seed (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S :=
  iter_seed (addParents G) (fun _ => subset_union_left) S _

private theorem anc_parent (hi : i ∈ ancestors G S) (hj : j ∈ G i) :
    j ∈ ancestors G S := by
  have h : addParents G (ancestors G S) = ancestors G S :=
    iter_closed _ (fun _ => subset_union_left) _
  rw [← h]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

private theorem anc_ind (P : ι → Prop) (hs : ∀ i ∈ S, P i)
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

private def reach (G : Graph ι) (A Z X : Finset ι) : Finset ι :=
  (addNeighbours G A Z)^[Fintype.card ι] (X \ Z)

private theorem reach_seed (G : Graph ι) (A Z X : Finset ι) :
    X \ Z ⊆ reach G A Z X :=
  iter_seed (addNeighbours G A Z) (fun _ => subset_union_left) _ _

private theorem reach_step (hi : i ∈ reach G A Z X) (hj : j ∉ Z)
    (h : moralAdj G A i j) : j ∈ reach G A Z X := by
  have he : addNeighbours G A Z (reach G A Z X) = reach G A Z X :=
    iter_closed _ (fun _ => subset_union_left) _
  rw [← he]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hj, i, hi, h⟩)

private theorem reach_ind (P : ι → Prop) (hs : ∀ i ∈ X \ Z, P i)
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
private theorem adj_symm (h : moralAdj G A i j) : moralAdj G A j i := by
  refine ⟨h.2.1, h.1, ?_⟩
  rcases h.2.2 with h | h | ⟨c, hc, hi, hj⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨c, hc, hj, hi⟩)

-- A partition with no crossing moral edge away from Z proves both directions.
private theorem cut_sep (P : ι → Prop) (hx : ∀ i ∈ X, P i) (hy : ∀ i ∈ Y, ¬ P i)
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
private theorem extend_sep {t : ι} {L U : Finset ι}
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
private theorem parents_sep {t : ι} (hG : Acyclic G) (ht : t ∉ Z)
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

private theorem off_eq {z x : ∀ j, V j} (hz : z ∈ off U x) :
    ∀ i ∉ U, z i = x i := (mem_filter.mp hz).2

private theorem sum_off_one (t : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {t} x, f z = ∑ s : V t, f (Function.update x t s) := by
  simpa only [off_empty, sum_singleton, LawfulSingleton.insert_empty_eq] using
    sum_off_insert (notMem_empty t) x f

private theorem sum_off_marg (f : (∀ j, V j) → ℝ) (h : Disjoint U Z) (x : ∀ j, V j) :
    ∑ z ∈ off U x, marg f (U ∪ Z) z = marg f Z x := by
  induction U using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    rw [disjoint_insert_left] at h
    rw [sum_off_insert hi, insert_union]
    have hi' : i ∉ S ∪ Z := by simp [hi, h.1]
    simp only [sum_marg_insert f hi']
    exact ih h.2

private theorem sum_off_cond (f : (∀ j, V j) → ℝ) (h : Disjoint U (Y ∪ Z))
    (x : ∀ j, V j) :
    ∑ z ∈ off U x, cond f (U ∪ Y) Z z = cond f Y Z x := by
  unfold cond
  rw [← sum_off_marg f h x, sum_div]
  refine sum_congr rfl fun z hz => ?_
  have e : marg f Z z = marg f Z x :=
    marg_congr _ _ fun i hi => off_eq hz i
      (fun hi' => disjoint_left.mp h hi' (mem_union_right _ hi))
  rw [e, union_assoc]

private theorem total_off (f : (∀ j, V j) → ℝ) (h : Disjoint U (Y ∪ Z))
    (x : ∀ j, V j) (hp : ∀ z ∈ off U x, 0 < marg f (U ∪ Z) z) :
    ∑ z ∈ off U x, cond f U Z z * cond f Y (U ∪ Z) z = cond f Y Z x := by
  rw [← sum_off_cond f h x]
  refine sum_congr rfl fun z hz => ?_
  unfold cond
  rw [div_mul_div_comm, mul_comm (marg f Z z), mul_div_mul_left _ _ (hp z hz).ne',
    ← union_assoc, union_comm Y U]

private theorem pos_joint (M : Model G V) (S : Finset ι) (x : ∀ j, V j) :
    0 < marg M.joint S x := by
  simpa only [M.doJoint_empty] using M.marg_doJoint_pos ∅ S x

private theorem cond_empty_eq (M : Model G V) (hG : Acyclic G) (S : Finset ι)
    (x : ∀ j, V j) : cond M.joint S ∅ x = marg M.joint S x := by
  have hs := M.sum_doJoint hG ∅ x
  rw [M.doJoint_empty] at hs
  rw [cond, union_empty, marg_empty, hs, div_one]

private theorem obs_indep (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (hty : t ∉ Y) (htz : t ∉ Z) (hyz : Disjoint Y Z)
    (h : DSep G {t} Y Z) (x : ∀ j, V j) :
    cond M.joint Y (insert t Z) x = cond M.joint Y Z x := by
  simpa only [M.doJoint_empty, singleton_union] using
    dc.rule1 G hG M ∅ Y {t} Z x x (by simp) (by simp) (by simp) (by simp)
      (by simpa) hyz (by simpa) (by simpa using h.symm)

private theorem exchange (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (htz : t ∉ Z) (h : DSep (under G {t}) {t} Z ∅) (x : ∀ j, V j) :
    cond M.joint Z {t} x = cond (M.doJoint {t} x) Z ∅ x := by
  simpa only [M.doJoint_empty, union_empty, empty_union] using
    dc.rule2 G hG M ∅ Z {t} ∅ x x (by simp) (by simp) (by simp) (by simp)
      (by simpa) (by simp) (by simp) (by simpa using h.symm)

-- Once the parents are fixed, the treatment table factors out of the margin.
private theorem factor_marg (M : Model G V) (h : G t ⊆ W) (x : ∀ j, V j) :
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
private def randomize (M : Model G V) (t : ι) (base : ∀ j, V j) :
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

private theorem randomize_do (M : Model G V) (t : ι) (base x : ∀ j, V j) :
    (randomize M t base).doJoint {t} x = M.doJoint {t} x := by
  funext w
  unfold Model.doJoint
  split_ifs
  · refine prod_congr rfl fun i hi => ?_
    have hi' : i ≠ t := by simpa using (mem_sdiff.mp hi).2
    simp [randomize, hi']
  · rfl

private theorem randomize_cond (M : Model G V) (t : ι) (base x : ∀ j, V j)
    (W Z : Finset ι) :
    cond (randomize M t base).joint W (insert t Z) x =
      cond (M.doJoint {t} x) W Z x := by
  let N := randomize M t base
  have ht : bar G {t} t = ∅ := by simp [bar]
  rw [cond, union_insert, factor_marg N (by rw [ht]; exact empty_subset (W ∪ Z)),
    factor_marg N (by rw [ht]; exact empty_subset Z),
    mul_div_mul_left _ _ (N.pos t x (x t)).ne', randomize_do, cond]

private theorem stable_cond (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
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
private theorem weighted_cond (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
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

private theorem update_off (ht : t ∉ U) (x : ∀ j, V j) (s : V t)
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

private noncomputable def avg (P : (∀ j, V j) → ℝ) (t : ι) (Y Z : Finset ι)
    (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off {t} x, cond P {t} ∅ z * cond P Y (insert t Z) z

private theorem avg_marg (P : (∀ j, V j) → ℝ) (ht : t ∉ U)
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
private theorem avg_obs (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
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
private theorem avg_full (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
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
private theorem avg_do (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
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

private theorem identify_sum (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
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
private theorem chain_sets (M : Model G V) (A B W : Finset ι) (x : ∀ j, V j) :
    cond M.joint A (B ∪ W) x * cond M.joint B W x =
      cond M.joint (A ∪ B) W x := by
  unfold cond
  rw [union_assoc, div_mul_div_cancel₀ (pos_joint M (B ∪ W) x).ne']

private theorem chain_insert (M : Model G V) (v : ι) (A W : Finset ι)
    (x : ∀ j, V j) :
    cond M.joint {v} W x * cond M.joint A (insert v W) x =
      cond M.joint (insert v A) W x := by
  rw [mul_comm]
  simpa only [singleton_union, union_singleton] using chain_sets M A {v} W x

-- If v is independent of treatment given Z, its conditional weight is
-- the same for the outer treatment and each copy in the inner average.
private theorem avg_chain (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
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
private theorem avg_ignore (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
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

private noncomputable def value (M : Model G V) (t : ι) (Y Z : Finset ι)
    (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off Z x, cond M.joint Z {t} z * avg M.joint t Y Z z

private theorem value_insert (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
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

private theorem eval_binding {V : Fin n → Type} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (M : Model G V) (hR : Binding R t y) (x : ∀ j, V j) :
    (F17.bindSets R).eval M.joint x = value M t {y} (R 2 ∪ R 3) x := by
  have pair : ∀ z : ∀ j, V j, cond M.joint (R 2) (insert t (R 3)) z *
      cond M.joint (R 3) {t} z = cond M.joint (R 2 ∪ R 3) {t} z := by
    intro z
    simpa only [union_singleton] using chain_sets M (R 2) (R 3) {t} z
  simp only [F17, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    hR.treatment, hR.outcome, singleton_union, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, ← mul_assoc, pair]
  rfl

private theorem binding_disjoint (hR : Binding R t y) :
    t ∉ ({y} : Finset (Fin n)) ∧ t ∉ R 2 ∪ R 3 ∧
      Disjoint ({y} : Finset (Fin n)) (R 2 ∪ R 3) := by
  rw [← disjoint_singleton_left, ← disjoint_singleton_left, ← hR.treatment,
    ← hR.outcome, disjoint_union_right, disjoint_union_right]
  exact ⟨hR.disjoint 0 1 (by decide), ⟨hR.disjoint 0 2 (by decide),
    hR.disjoint 0 3 (by decide)⟩, hR.disjoint 1 2 (by decide), hR.disjoint 1 3 (by decide)⟩

private theorem binding_remove (hR : Binding R t y) (i : Fin 2) (v : Fin n) :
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
private theorem union_remove (hR : Binding R t y) (i : Fin 2) (v : Fin n)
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

private theorem drop_sep (i : Fin 2) (v : Fin n)
    (hr : Binding (remove R i v) t y) (hd : (D_1 i).HoldsSets G (isolateRole R i v)) :
    DSep G {t} {v} (remove R i v 2 ∪ remove R i v 3) ∨
    DSep G {y} {v} (insert t (remove R i v 2 ∪ remove R i v 3)) := by
  have same : ∀ j : Fin 2, D_1 j = D_1 0 := Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  rw [same i] at hd
  change (Crit.or (.dsep ⟨[], []⟩ [0] [4] [2, 3])
    (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])).HoldsSets G (isolateRole R i v) at hd
  simp only [Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hd
  rw [← singleton_union, ← hr.treatment, ← hr.outcome]
  exact hd

end Bindings

private theorem sufficient17 : Formula.SetSufficient F17 (C_1.pruned D_1) := by
  intro dc n G hG R t y hR hp
  change Crit.Pruned C_1 D_1 G R at hp
  induction hp with
  | base R hc =>
    intro card M x
    obtain ⟨hty, htz, hyz⟩ := binding_disjoint hR
    simp only [C_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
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

-- Set version of the reduction target for step 2.
private def F14 : Formula (Fin 3) := (.sum {2} (.mul (.prob 2 {0}) (.prob 1 {2})))

section Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

/-- Sum out the coordinates of A one at a time, keeping the values on S. -/
private theorem sum_marg_set (f : (∀ j, V j) → ℝ) {A S : Finset ι}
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

private theorem fixed_off {A S : Finset ι} (h : Disjoint A S)
    {z x : ∀ j, V j} (hz : z ∈ off A x) :
    ∀ i ∈ S, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_left.mp h.symm hi)

private theorem marg_ne (S : Finset ι) (x : ∀ j, V j) :
    marg M.joint S x ≠ 0 := by
  rw [← M.doJoint_empty x]
  exact (M.marg_doJoint_pos ∅ S x).ne'

private theorem chain (A Y W : Finset ι) (z : ∀ j, V j) :
    cond M.joint A W z * cond M.joint Y (A ∪ W) z =
      cond M.joint (A ∪ Y) W z := by
  unfold cond
  rw [union_assoc, union_left_comm Y A W, div_mul_div_comm,
    mul_comm (marg M.joint W z), mul_div_mul_left _ _ (marg_ne M _ _)]

private theorem sum_cond_set {A Y W : Finset ι}
    (hAY : Disjoint A Y) (hAW : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint (A ∪ Y) W z = cond M.joint Y W x := by
  unfold cond
  rw [union_assoc, ← sum_marg_set M.joint (disjoint_union_right.mpr ⟨hAY, hAW⟩) x,
    Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [marg_congr M.joint W (fixed_off hAW hz)]

private theorem total {A Y W : Finset ι}
    (hAY : Disjoint A Y) (hAW : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A W z * cond M.joint Y (A ∪ W) z =
      cond M.joint Y W x := by
  simp only [chain]
  exact sum_cond_set M hAY hAW x

private theorem weights_one {A W : Finset ι} (hAW : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A W z = 1 := by
  simpa [cond, div_self (marg_ne M W x)] using
    sum_cond_set M (disjoint_empty_right A) hAW x

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem obs_rule1 {Y Z W : Finset ι} (hYZ : Disjoint Y Z)
    (hYW : Disjoint Y W) (hZW : Disjoint Z W) (hs : DSep G Y Z W)
    (x : ∀ j, V j) :
    cond M.joint Y (Z ∪ W) x = cond M.joint Y W x := by
  have h := dc.rule1 G hG M ∅ Y Z W x x (fun _ _ => rfl)
    (disjoint_empty_left _) (disjoint_empty_left _) (disjoint_empty_left _)
    hYZ hYW hZW (by simpa using hs)
  simpa only [Model.doJoint_empty] using h

/-- Either independence allows averaging over A given T and W, even
though the outcome factor conditions only on A and W. -/
private theorem average {T Y A W : Finset ι}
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

private noncomputable def adjust (T Y A : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off A x, cond M.joint A T z * cond M.joint Y A z

omit dc hG in
private theorem split_off {A : Finset ι} {v : ι} (hv : v ∉ A) (x : ∀ j, V j)
    (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off ({v} ∪ A) x, f z = ∑ z ∈ off A x, ∑ w ∈ off {v} z, f w := by
  have one (z : ∀ j, V j) :
      ∑ w ∈ off {v} z, f w = ∑ u : V v, f (Function.update z v u) := by
    simpa [off_empty] using sum_off_insert (notMem_empty v) z f
  rw [singleton_union, sum_off_insert hv]
  simp only [one]

/-- Factor out P(A | T) and average the two remaining factors over v. -/
private theorem adjust_remove {T Y A : Finset ι} {v : ι}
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

private theorem adjust_base {t y : ι} {A : Finset ι} (hty : Disjoint ({t} : Finset ι) {y})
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

private theorem sufficient14 : Formula.SetSufficient F14 (C_2.pruned D_2) := by
  intro dc n G hG R t y hb hp card M x
  simp only [F14, Formula.bindSets, singleton_biUnion]
  change adjust M (R 0) (R 1) (R 2) x = M.effect t y x
  change Crit.Pruned C_2 D_2 G R at hp
  induction hp with
  | base R hc =>
    have hty := hb.disjoint 0 1 (by decide)
    have hta := hb.disjoint 0 2 (by decide)
    have hya := hb.disjoint 1 2 (by decide)
    simp [C_2, Crit.HoldsSets, Mut.graphSets, roleUnion] at hc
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
      simp [D_2, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      exact hd
    have eu : {v} ∪ S 2 = R 2 := by
      rw [e2, sdiff_singleton_eq_erase, singleton_union, insert_erase hv]
    have hv' : v ∉ S 2 := by simp [e2]
    have ht : Disjoint (R 0) ({v} ∪ S 2) := eu.symm ▸ hb.disjoint 0 2 (by decide)
    have hy : Disjoint (R 1) ({v} ∪ S 2) := eu.symm ▸ hb.disjoint 1 2 (by decide)
    rw [← eu, adjust_remove M (dc n card) hG hv' ht hy hs x]
    exact ih hb'

section SetSeparation

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G K : Graph ι} {X Y Z U V W B : Finset ι} {t y : ι}

private theorem anc_sub (hg : G.Sub K) (h : X ⊆ Y) :
    ancestors G X ⊆ ancestors K Y := by
  exact anc_ind (fun i => i ∈ ancestors K Y)
    (fun i hi => anc_seed _ _ (h hi)) (fun i hi j hj => anc_parent hi (hg i hj))

-- The same reachability argument covers both edge deletion and weak union.
private theorem restrict_dir (hg : G.Sub K) (d : DSepDir K X Y Z)
    (hu : U ⊆ X) (hv : V ⊆ Y) (hw : Z ⊆ W)
    (hs : U ∪ V ∪ W ⊆ X ∪ Y ∪ Z) : DSepDir G U V W := by
  let L := ancestors K (X ∪ Y ∪ Z)
  have ha := anc_sub hg hs
  have hm : ∀ i j, moralAdj G (ancestors G (U ∪ V ∪ W)) i j → moralAdj K L i j := by
    rintro i j ⟨hi, hj, he⟩
    refine ⟨ha hi, ha hj, ?_⟩
    rcases he with he | he | ⟨c, hc, h1, h2⟩
    · exact Or.inl (hg i he)
    · exact Or.inr (Or.inl (hg j he))
    · exact Or.inr (Or.inr ⟨c, ha hc, hg c h1, hg c h2⟩)
  have hr : reach G (ancestors G (U ∪ V ∪ W)) W U ⊆ reach K L Z X := by
    apply reach_ind (fun i => i ∈ reach K L Z X)
    · intro i hi
      obtain ⟨hi, hwi⟩ := mem_sdiff.mp hi
      exact reach_seed _ _ _ _ (mem_sdiff.mpr ⟨hu hi, fun hz => hwi (hw hz)⟩)
    · exact fun i hi j hj he => reach_step hi (fun hz => hj (hw hz)) (hm i j he)
  exact Disjoint.mono hr (fun _ hj => mem_sdiff.mpr
    ⟨hv (mem_sdiff.mp hj).1, fun h => (mem_sdiff.mp hj).2 (hw h)⟩) d

private theorem sep_sub (hg : G.Sub K) (d : DSep K X Y Z) : DSep G X Y Z :=
  ⟨restrict_dir hg d.1 Subset.rfl Subset.rfl Subset.rfl Subset.rfl,
   restrict_dir hg d.2 Subset.rfl Subset.rfl Subset.rfl Subset.rfl⟩

private theorem weak_union (d : DSep G (X ∪ U) Y Z) : DSep G X Y (U ∪ Z) := by
  have eq : X ∪ Y ∪ (U ∪ Z) = X ∪ U ∪ Y ∪ Z := by
    rw [← union_assoc, union_assoc X Y U, union_comm Y U, ← union_assoc X U Y]
  have eq' : Y ∪ X ∪ (U ∪ Z) = Y ∪ (X ∪ U) ∪ Z := by
    rw [union_comm Y X, eq, union_comm _ Y]
  have hg : G.Sub G := fun _ => Subset.rfl
  exact ⟨restrict_dir hg d.1 subset_union_left Subset.rfl subset_union_right eq.subset,
    restrict_dir hg d.2 Subset.rfl subset_union_left subset_union_right eq'.subset⟩

-- An unconditioned separation excludes every directed path between the sets.
private theorem no_anc (d : DSep G X Y ∅) : Disjoint X (ancestors G Y) := by
  let L := ancestors G (Y ∪ X ∪ ∅)
  have ha : ∀ i ∈ ancestors G Y, i ∈ L ∧ i ∈ reach G L ∅ Y := by
    apply anc_ind
    · intro i hi
      exact ⟨anc_seed _ _ (mem_union_left _ (mem_union_left _ hi)),
        reach_seed _ _ _ _ (mem_sdiff.mpr ⟨hi, notMem_empty _⟩)⟩
    · rintro i ⟨hi, hr⟩ j hj
      have hj' := anc_parent hi hj
      exact ⟨hj', reach_step hr (notMem_empty _) ⟨hi, hj', Or.inl hj⟩⟩
  exact disjoint_left.mpr fun i hi hj =>
    disjoint_left.mp d.2 (ha i hj).2 (mem_sdiff.mpr ⟨hi, notMem_empty _⟩)

-- Roots outside the ancestors of Y stay separated when other roots are fixed.
private theorem root_sep (hx : ∀ i ∈ X, G i = ∅) (hz : ∀ i ∈ Z, G i = ∅)
    (hn : Disjoint X (ancestors G Y)) : DSep G X Y Z := by
  have ha : ∀ i ∈ ancestors G (X ∪ Y ∪ Z), G i = ∅ ∨ i ∈ ancestors G Y := by
    apply anc_ind
    · intro i hi
      rcases mem_union.mp hi with hi | hi
      · rcases mem_union.mp hi with hi | hi
        · exact Or.inl (hx i hi)
        · exact Or.inr (anc_seed _ _ hi)
      · exact Or.inl (hz i hi)
    · rintro i (hi|hi) j hj
      · simp [hi] at hj
      · exact Or.inr (anc_parent hi hj)
  have he : ∀ i ∈ ancestors G (X ∪ Y ∪ Z), ∀ j ∈ X, j ∉ G i := by
    intro i hi j hj hji
    rcases ha i hi with e | h
    · simp [e] at hji
    · exact disjoint_left.mp hn hj (anc_parent h hji)
  apply cut_sep (fun i => i ∈ X) (fun _ hi => hi)
    (fun i hi => disjoint_left.mp hn.symm (anc_seed _ _ hi))
  rintro i hi j _ ⟨_, hj, h⟩
  rcases h with h | h | ⟨c, hc, h, _⟩
  · simp [hx i hi] at h
  · exact (he j hj i hi h).elim
  · exact (he c hc i hi h).elim

omit [Fintype ι] in
private theorem bar_sub (G : Graph ι) (X : Finset ι) : (bar G X).Sub G := by
  intro i
  by_cases hi : i ∈ X <;> simp [bar, hi]

private theorem bar_sep (hn : Disjoint X (ancestors G Y)) :
    DSep (bar G X) X Y ∅ :=
  root_sep (fun i hi => by simp [bar, hi]) (by simp)
    (disjoint_of_subset_right (anc_sub (bar_sub G X) Subset.rfl) hn)

private theorem back_sep (q : DSep (under G {t}) {t} B ∅) :
    DSep (bar G B) B {t} ∅ := by
  apply bar_sep
  have hs : ancestors G {t} ⊆ ancestors (under G {t}) {t} := by
    apply anc_ind (fun i => i ∈ ancestors (under G {t}) {t})
    · exact fun _ hi => anc_seed _ _ hi
    · intro i hi j hj
      by_cases e : j ∈ ({t} : Finset ι)
      · exact anc_seed _ _ e
      · exact anc_parent hi (mem_sdiff.mpr ⟨hj, e⟩)
  exact disjoint_of_subset_right hs (no_anc q.symm)

private theorem mediation_sep (d : DSep (bar G (insert t B)) {t} {y} ∅)
    (h : DSep G {t} B ∅ ∨ DSep G B {y} ∅) : DSep (bar G {t}) {t} {y} ∅ := by
  apply bar_sep
  let L := ancestors (bar G (insert t B)) {y}
  have ht : t ∉ L := disjoint_singleton_left.mp (no_anc d)
  have inv : ∀ i ∈ ancestors G {y}, i ∈ L ∨
      (¬ Disjoint B (ancestors G {y}) ∧ i ∈ ancestors G B) := by
    apply anc_ind
    · exact fun _ hi => Or.inl (anc_seed _ _ hi)
    · rintro i (hi|⟨hb, hi⟩) j hj
      · by_cases e : i ∈ B
        · have hi' : i ∈ ancestors G {y} := anc_sub (bar_sub G _) Subset.rfl hi
          exact Or.inr ⟨fun hd => disjoint_left.mp hd e hi',
            anc_parent (anc_seed _ _ e) hj⟩
        · have ne : i ≠ t := fun eq => ht (eq ▸ hi)
          exact Or.inl (anc_parent hi (by simp [bar, ne, e, hj]))
      · exact Or.inr ⟨hb, anc_parent hi hj⟩
  apply disjoint_singleton_left.mpr
  intro ha
  obtain ⟨hb, htb⟩ := (inv _ ha).resolve_left ht
  rcases h with s | s
  · exact disjoint_singleton_left.mp (no_anc s) htb
  · exact hb (no_anc s)

end SetSeparation

section Averages

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {t : ι} {Y A B U Z E : Finset ι}

private theorem sum_off_union (h : Disjoint A B) (x : ∀ i, V i)
    (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off (A ∪ B) x, f z = ∑ z ∈ off B x, ∑ w ∈ off A z, f w := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert v A hv ih =>
    obtain ⟨hvB, hd⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_off_insert (by simp [hv, hvB] : v ∉ A ∪ B)]
    simp only [sum_off_insert hv]
    exact ih hd (fun z => ∑ u : V v, f (Function.update z v u))

private noncomputable def mix (t : ι) (Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A B z *
    (cond M.joint B {t} z * avg M.joint t Y (A ∪ B) z)

private theorem mix_nested (hta : t ∉ A) (hab : Disjoint A B) (Y : Finset ι)
    (x : ∀ i, V i) :
    mix M t Y A B x = ∑ z ∈ off B x, cond M.joint B {t} z *
      ∑ w ∈ off A z, cond M.joint A B w * avg M.joint t Y (A ∪ B) w := by
  unfold mix
  rw [sum_off_union hab]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have e := cond_congr M.joint B {t} (fixed_off
    (disjoint_union_right.mpr ⟨hab, disjoint_singleton_right.mpr hta⟩) hw)
  rw [e, mul_left_comm]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

-- Either pass the weight through the treatment sum using independence,
-- or use an outcome independent of U and sum the weights to one.
private theorem avg_elim (htu : t ∉ U) (htz : t ∉ Z)
    (hyu : Disjoint Y U) (hyz : Disjoint Y Z) (hty : t ∉ Y)
    (huz : Disjoint U Z) (hue : Disjoint U E)
    (h : (E = Z ∧ DSep G {t} U Z) ∨ DSep G Y U (insert t Z))
    (x : ∀ i, V i) :
    ∑ z ∈ off U x, cond M.joint U E z * avg M.joint t Y (U ∪ Z) z =
      avg M.joint t Y Z x := by
  have hd : Disjoint U (Y ∪ Z) := disjoint_union_right.mpr ⟨hyu.symm, huz⟩
  rcases h with ⟨rfl, h⟩ | h
  · rw [← avg_marg M.joint htu hd x]
    refine sum_congr rfl fun z _ => ?_
    unfold avg
    rw [mul_sum]
    refine sum_congr rfl fun w hw => ?_
    have eq := cond_congr M.joint U E (fixed_off
      (disjoint_singleton_left.mpr (by simp [htu, htz]) :
        Disjoint {t} (U ∪ E)) hw)
    have hind := obs_indep dc M hG htu htz huz h w
    rw [← eq, ← hind, ← union_insert, mul_left_comm, chain]
  · have hi := obs_rule1 M dc hG hyu (disjoint_insert_right.mpr ⟨hty, hyz⟩)
      (disjoint_insert_right.mpr ⟨htu, huz⟩) h
    have he : ∀ z ∈ off U x, avg M.joint t Y (U ∪ Z) z = avg M.joint t Y Z x := by
      intro z hz
      rw [union_insert] at hi
      simp only [avg, sum_off_one, hi]
      refine sum_congr rfl fun s _ => ?_
      have same : ∀ i ∈ insert t (Y ∪ Z),
          Function.update z t s i = Function.update x t s i := by
        intro i hi'
        by_cases e : i = t
        · subst i
          simp
        · rw [Function.update_of_ne e, Function.update_of_ne e]
          exact fixed_off hd hz i ((mem_insert.mp hi').resolve_left e)
      congr 1
      · apply cond_congr
        intro i hi'
        simp only [union_empty, mem_singleton] at hi'
        exact same i (mem_insert.mpr (Or.inl hi'))
      · apply cond_congr
        rw [union_insert]
        exact same
    calc
      _ = ∑ z ∈ off U x, cond M.joint U E z * avg M.joint t Y Z x := by
        exact sum_congr rfl fun z hz => by rw [he z hz]
      _ = _ := by rw [← sum_mul, weights_one M hue, one_mul]

private theorem reduce_a (hta : t ∉ A) (htb : t ∉ B) (hty : t ∉ Y)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (h : DSep G {t} A B ∨ DSep G Y A (B ∪ {t})) (x : ∀ i, V i) :
    mix M t Y A B x = value M t Y B x := by
  rw [mix_nested M hta hab]
  unfold value
  refine sum_congr rfl fun z _ => congrArg (cond M.joint B {t} z * ·) ?_
  rw [union_singleton] at h
  exact avg_elim M dc hG hta htb hya hyb hty hab hab
    (h.imp_left (fun he => ⟨rfl, he⟩)) z

private theorem reduce_t (hta : t ∉ A) (htb : t ∉ B) (hty : t ∉ Y)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (h : DSep G {t} Y (A ∪ B)) (x : ∀ i, V i) :
    mix M t Y A B x = adjust M {t} Y B x := by
  have ht : t ∉ A ∪ B := by simp [hta, htb]
  have hy := disjoint_union_right.mpr ⟨hya, hyb⟩
  rw [mix_nested M hta hab]
  simp only [adjust, avg_obs dc M hG hty ht hy h, obs_indep dc M hG hty ht hy h,
    total M hya.symm hab]

end Averages

section Direct

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) {t y : ι} {X Y B A : Finset ι}

-- Total probability under do(X), with the intervention read at each assignment.
private theorem post_total (hxb : Disjoint X B) (hyb : Disjoint Y B)
    (x : ∀ i, V i) :
    cond (M.doJoint X x) Y ∅ x =
      ∑ z ∈ off B x, cond (M.doJoint X z) B ∅ z * cond (M.doJoint X z) Y B z := by
  have he : ∀ z ∈ off B x, M.doJoint X z = M.doJoint X x :=
    fun z hz => M.doJoint_congr _ (fixed_off hxb.symm hz)
  have hd : Disjoint B (Y ∪ ∅) := by simpa using hyb.symm
  have hp : ∀ z ∈ off B x, 0 < marg (M.doJoint X x) (B ∪ ∅) z := by
    intro z hz
    rw [← he z hz]
    exact M.marg_doJoint_pos _ _ _
  rw [← total_off _ hd x hp]
  refine sum_congr rfl fun z hz => ?_
  rw [he z hz, union_empty]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem front_door (hty : t ∉ ({y} : Finset ι)) (htb : t ∉ B)
    (hyb : Disjoint {y} B) (d : DSep (bar G (insert t B)) {t} {y} ∅)
    (q : DSep (under G {t}) {t} B ∅) (r : DSep (under G B) B {y} {t})
    (x : ∀ i, V i) : value M t {y} B x = M.effect t y x := by
  have dtb : Disjoint {t} B := disjoint_singleton_left.mpr htb
  have dty : Disjoint ({t} : Finset ι) {y} := disjoint_singleton_left.mpr hty
  have r' : DSep (under (bar G {t}) B) B {y} {t} := by
    apply sep_sub _ r
    intro i j hj
    exact mem_sdiff.mpr ⟨bar_sub G {t} i (mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2⟩
  have cut : bar (bar G B) {t} = bar G (insert t B) := by
    funext i
    by_cases h : i = t <;> simp [bar, h]
  have hd : DSep (bar (bar G B) {t}) {t} {y} B := by
    rw [cut]
    exact root_sep (by simp [bar]) (fun i hi => by simp [bar, hi]) (no_anc d)
  have step : ∀ z, cond (M.doJoint {t} z) {y} B z = cond (M.doJoint B z) {y} ∅ z := by
    intro z
    have h2 := dc.rule2 G hG M {t} {y} B ∅ z z (fun _ _ => rfl)
      dty dtb (by simp) hyb (by simp) (by simp) (by simpa using r'.symm)
    have h3 := dc.rule3 G hG M B {y} {t} ∅ z z (fun _ _ => rfl)
      hyb.symm dtb.symm (by simp) dty.symm (by simp) (by simp) (by simpa using hd.symm)
    rw [union_empty, union_comm, h3] at h2
    exact h2
  have pt : ∀ z, cond (M.doJoint B z) {t} ∅ z = cond M.joint {t} ∅ z := by
    intro z
    simpa only [empty_union, Model.doJoint_empty] using
      dc.rule3 G hG M ∅ {t} B ∅ z z (fun _ _ => rfl)
        (by simp) (by simp) (by simp) dtb (by simp) (by simp)
        (by simpa using (back_sep q).symm)
  have py : ∀ z, cond (M.doJoint B z) {y} {t} z = cond M.joint {y} (insert t B) z := by
    intro z
    simpa only [empty_union, Model.doJoint_empty, union_singleton] using
      (dc.rule2 G hG M ∅ {y} B {t} z z (fun _ _ => rfl)
        (by simp) (by simp) (by simp) hyb dty.symm dtb.symm (by simpa using r.symm)).symm
  rw [M.effect_eq_cond hG, post_total M dtb hyb]
  unfold value
  refine sum_congr rfl fun z _ => ?_
  rw [exchange dc M hG htb q z, step, post_total M dtb.symm dty.symm]
  simp only [avg, pt, py]

private theorem null_effect (hty : t ∉ ({y} : Finset ι)) (htb : t ∉ B)
    (hyb : Disjoint {y} B) (d : DSep (bar G (insert t B)) {t} {y} ∅)
    (h : DSep G {t} B ∅ ∨ DSep G B {y} ∅) (x : ∀ i, V i) :
    adjust M {t} {y} B x = M.effect t y x := by
  have hb := mediation_sep d h
  apply adjust_base M dc hG (disjoint_singleton_left.mpr hty)
    (disjoint_singleton_left.mpr htb) hyb _ x
  exact h.elim (fun e => .inl ⟨hb, e⟩) (fun e => .inr (.inl ⟨hb, e⟩))

private theorem direct (hty : t ∉ ({y} : Finset ι)) (hta : t ∉ A) (htb : t ∉ B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (d : DSep (bar G (insert t B)) {t} {y} ∅)
    (hc : ((DSep G {t} A B ∨ DSep G {y} A (B ∪ {t})) ∧
        (DSep G {t} B ∅ ∨
          (DSep (under G {t}) {t} B ∅ ∧ DSep (under G B) B {y} {t}))) ∨
      (DSep G {t} {y} (A ∪ B) ∧ (DSep G {t} B ∅ ∨ DSep G B {y} ∅)))
    (x : ∀ i, V i) : mix M t {y} A B x = M.effect t y x := by
  rcases hc with ⟨kl, hs⟩ | ⟨hm, hn⟩
  · rw [reduce_a M dc hG hta htb hty hya hyb hab kl]
    rcases hs with s | ⟨q, r⟩
    · rw [← null_effect M dc hG hty htb hyb d (Or.inl s) x]
      unfold value adjust
      refine sum_congr rfl fun z _ => congrArg (cond M.joint B {t} z * ·) ?_
      have he : ∀ w, cond M.joint {t} (B ∪ ∅) w = cond M.joint {t} ∅ w :=
        obs_rule1 M dc hG (disjoint_singleton_left.mpr htb) (by simp) (by simp) s
      rw [← total M (disjoint_singleton_left.mpr hty) (disjoint_singleton_left.mpr htb) z]
      simp only [avg, singleton_union, union_empty] at he ⊢
      simp only [he]
    · exact front_door M dc hG hty htb hyb d q r x
  · rw [reduce_t M dc hG hta htb hty hya hyb hab hm]
    exact null_effect M dc hG hty htb hyb d hn x

end Direct

section Removal

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
variable {t v : ι} {Y A B : Finset ι}

include dc hG

-- Pull the weight for the remaining A,B out of the sum over v.
private theorem remove_factor {A' B' E : Finset ι}
    (hty : t ∉ Y) (htv : t ≠ v) (htz : t ∉ A ∪ B) (hvy : v ∉ Y)
    (hvz : v ∉ A ∪ B) (hyz : Disjoint Y (A ∪ B))
    (he : A' ∪ B' = {v} ∪ (A ∪ B)) (hve : v ∉ E)
    (factor : ∀ z, cond M.joint A' B' z * cond M.joint B' {t} z =
      cond M.joint A B z * cond M.joint B {t} z * cond M.joint {v} E z)
    (h : (E = A ∪ B ∧ DSep G {t} {v} (A ∪ B)) ∨ DSep G Y {v} (insert t (A ∪ B)))
    (x : ∀ i, V i) : mix M t Y A' B' x = mix M t Y A B x := by
  have hd : Disjoint {v} (A ∪ B) := disjoint_singleton_left.mpr hvz
  have hvb := (disjoint_union_right.mp hd).2
  have hvt : Disjoint ({v} : Finset ι) {t} := by simp [htv.symm]
  unfold mix
  rw [he, sum_off_union hd]
  refine sum_congr rfl fun z _ => ?_
  have ha := avg_elim M dc hG (by simpa using htv : t ∉ ({v} : Finset ι)) htz
    (disjoint_singleton_right.mpr hvy) hyz hty hd (disjoint_singleton_left.mpr hve) h z
  rw [← mul_assoc, ← ha, mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have e1 := cond_congr M.joint A B (fixed_off hd hw)
  have e2 := cond_congr M.joint B {t} (fixed_off (disjoint_union_right.mpr ⟨hvb, hvt⟩) hw)
  rw [← mul_assoc, factor, e1, e2, mul_assoc _ (cond M.joint {v} E w)]

private theorem remove_a (hty : t ∉ Y) (htv : t ≠ v) (htz : t ∉ A ∪ B)
    (hvy : v ∉ Y) (hvz : v ∉ A ∪ B) (hyz : Disjoint Y (A ∪ B))
    (h : DSep G {t} {v} (A ∪ B) ∨ DSep G Y {v} (insert t (A ∪ B)))
    (x : ∀ i, V i) : mix M t Y (insert v A) B x = mix M t Y A B x := by
  apply remove_factor M dc hG hty htv htz hvy hvz hyz (by rw [insert_union, singleton_union])
    hvz _ (h.imp_left fun e => ⟨rfl, e⟩)
  intro z
  rw [mul_right_comm, chain, union_singleton]

-- For B the weight of v initially conditions on t,B. If it can ignore t,
-- combine it with P(A | v,B) and factor in the opposite order.
private theorem remove_b (hty : t ∉ Y) (htv : t ≠ v) (htz : t ∉ A ∪ B)
    (hvy : v ∉ Y) (hvz : v ∉ A ∪ B) (hyz : Disjoint Y (A ∪ B))
    (hab : Disjoint A B)
    (h : (DSep G A {v} B ∧ DSep G Y {v} (insert t (A ∪ B))) ∨
      (DSep G {t} {v} B ∧ (DSep G {t} {v} (A ∪ B) ∨ DSep G Y {v} (insert t (A ∪ B)))))
    (x : ∀ i, V i) : mix M t Y A (insert v B) x = mix M t Y A B x := by
  obtain ⟨hva, hvb⟩ := not_or.mp (mt mem_union.mpr hvz)
  have htb : t ∉ B := fun e => htz (mem_union_right _ e)
  have he : A ∪ insert v B = {v} ∪ (A ∪ B) := by rw [union_insert, singleton_union]
  have w : ∀ z, cond M.joint (insert v B) {t} z =
      cond M.joint {v} (insert t B) z * cond M.joint B {t} z := by
    intro z
    simpa only [union_singleton, singleton_union] using (chain_sets M {v} B {t} z).symm
  rcases h with ⟨ha, hy⟩ | ⟨ht, hu⟩
  · have hv : v ∉ insert t B := by simp [htv.symm, hvb]
    apply remove_factor M dc hG hty htv htz hvy hvz hyz he hv _ (Or.inr hy)
    intro z
    rw [w, obs_indep dc M hG hva hvb hab ha.symm z]
    ring
  · apply remove_factor M dc hG hty htv htz hvy hvz hyz he hvz _
      (hu.imp_left fun e => ⟨rfl, e⟩)
    intro z
    have hind := obs_indep dc M hG (by simpa using htv : t ∉ ({v} : Finset ι))
      htb (disjoint_singleton_left.mpr hvb) ht z
    have re : cond M.joint A (insert v B) z * cond M.joint {v} B z =
        cond M.joint {v} (A ∪ B) z * cond M.joint A B z := by
      rw [chain_sets M {v} A B, union_comm {v} A]
      simpa only [singleton_union] using chain_sets M A {v} B z
    rw [w, hind, ← mul_assoc, re]
    ring

end Removal

section Bound

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem eval_mix (M : Model G V) (hr : Binding R t y) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = mix M t {y} (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    hr.treatment, hr.outcome, singleton_union, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob]
  rfl

-- The final two clauses both give T independent of v given A,B by weak union.
private theorem drop_b_sep (v : Fin n) (hr : Binding (remove R 1 v) t y)
    (hd : (D 1).HoldsSets G (isolateRole R 1 v)) :
    let A := remove R 1 v 2
    let B := remove R 1 v 3
    (DSep G A {v} B ∧ DSep G {y} {v} (insert t (A ∪ B))) ∨
      (DSep G {t} {v} B ∧
        (DSep G {t} {v} (A ∪ B) ∨ DSep G {y} {v} (insert t (A ∪ B)))) := by
  dsimp only
  simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
    roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
    union_empty, bar_empty, under_empty] at hd
  rw [← singleton_union, ← hr.treatment, ← hr.outcome]
  rcases hd with h | ⟨h, e⟩ | ⟨e, h⟩ | ⟨_, e, h⟩ | ⟨e, h, _⟩
  · exact .inl h
  · exact .inr ⟨e, .inl h⟩
  · exact .inr ⟨e, .inr h⟩
  · exact .inr ⟨e, .inl (weak_union h)⟩
  · exact .inr ⟨e, .inl (weak_union h)⟩

private theorem prune_step (dc : DoCalculus (Fin n) V) (M : Model G V) (hG : Acyclic G)
    (hR : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  have hr := binding_remove hR i v
  obtain ⟨hty, htz, hyz⟩ := binding_disjoint hR
  obtain ⟨he, hvz⟩ := union_remove hR i v hv
  rw [he, mem_insert, not_or] at htz
  rw [he, disjoint_insert_right] at hyz
  rw [eval_mix M hR, eval_mix M hr]
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl | rfl
  · change v ∈ R 2 at hv
    have e : R 2 = insert v (remove R 0 v 2) := by
      change R 2 = insert v (R 2 \ {v})
      rw [sdiff_singleton_eq_erase, insert_erase hv]
    rw [e]
    exact remove_a M dc hG hty htz.1 htz.2 hyz.1 hvz hyz.2 (drop_sep 0 v hr hd) x
  · change v ∈ R 3 at hv
    have e : R 3 = insert v (remove R 1 v 3) := by
      change R 3 = insert v (R 3 \ {v})
      rw [sdiff_singleton_eq_erase, insert_erase hv]
    rw [e]
    exact remove_b M dc hG hty htz.1 htz.2 hyz.1 hvz hyz.2 (hr.disjoint 2 3 (by decide))
      (drop_b_sep v hr hd) x

private theorem main_case (dc : DoCalculus (Fin n) V) (M : Model G V) (hG : Acyclic G)
    (hR : Binding R t y) (hc : C.HoldsSets G R) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  obtain ⟨hty, htz, hyz⟩ := binding_disjoint hR
  rw [mem_union, not_or] at htz
  rw [disjoint_union_right] at hyz
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty, hR.treatment, hR.outcome, singleton_union] at hc
  rw [eval_mix M hR]
  exact direct M dc hG hty htz.1 htz.2 hyz.1 hyz.2 (hR.disjoint 2 3 (by decide))
    hc.1 hc.2 x

end Bound

section Reductions

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem via_one (dc : DoCalculusAll) (hG : Acyclic G) (hR : Binding R t y)
    (hw : W_1.HoldsSets G R)
    (hc : (C_1.pruned D_1) n G (regroup ![[0], [1], [2], [3]] R)) :
    SetFormula.ValidAll G (F.bindSets R) t y := by
  have e : regroup ![[0], [1], [2], [3]] R = R := by
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
    rcases hi with rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]
  rw [e] at hc
  intro card M x
  rw [← sufficient17 dc n G hG R t y hR hc card M x]
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hw
  have hind := obs_rule1 M (dc n card) hG (hR.disjoint 2 0 (by decide))
    (hR.disjoint 2 3 (by decide)) (hR.disjoint 0 3 (by decide)) hw
  simp only [F, F17, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, hind]

private theorem via_two (dc : DoCalculusAll) (hG : Acyclic G) (hR : Binding R t y)
    (hw : W_2.HoldsSets G R)
    (hc : (C_2.pruned D_2) n G (regroup ![[0], [1], [3]] R)) :
    SetFormula.ValidAll G (F.bindSets R) t y := by
  let f : Fin 3 → Fin 4 := ![0, 1, 3]
  have hi : ∀ i j, i ≠ j → f i ≠ f j := by unfold f; decide
  have hb : Binding (fun i => R (f i)) t y :=
    ⟨hR.treatment, hR.outcome, fun i j hij => hR.disjoint _ _ (hi i j hij)⟩
  have e : regroup ![[0], [1], [3]] R = fun i => R (f i) := by
    funext i
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases hi' with rfl | rfl | rfl <;> simp [regroup, roleUnion, f]
  rw [e] at hc
  intro card M x
  obtain ⟨hty, htz, hyz⟩ := binding_disjoint hR
  rw [mem_union, not_or] at htz
  rw [disjoint_union_right] at hyz
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty, hR.treatment, hR.outcome] at hw
  rw [eval_mix M hR, reduce_t M (dc n card) hG htz.1 htz.2 hty hyz.1 hyz.2
    (hR.disjoint 2 3 (by decide)) hw]
  have v := sufficient14 dc n G hG _ t y hb hc card M x
  simp only [F14, Formula.bindSets, singleton_biUnion] at v
  change adjust M (R 0) (R 1) (R 3) x = _ at v
  rwa [hR.treatment, hR.outcome] at v

end Reductions

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hR hp
  unfold H at hp
  induction hp with
  | base R hc =>
    rcases hc with hc | ⟨hw, hc⟩ | ⟨hw, hc⟩
    · exact fun card M x => main_case (dc n card) M hG hR hc x
    · exact via_one dc hG hR hw hc
    · exact via_two dc hG hR hw hc
  | step R i v hv hd _ ih =>
    intro card M x
    rw [prune_step (dc n card) M hG hR i v hv hd]
    exact ih (binding_remove hR i v) card M x

end S41

open S23
set_option maxHeartbeats 1600000

noncomputable section
section Averaging
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {A B T Y S E X U W : Finset ι}

def av (A : Finset ι) (p f : (∀ i, V i) → ℝ) (x : ∀ i, V i) : ℝ :=
  ∑ u : ∀ i : ↥A, V i.val, p (put x A u) * f (put x A u)

def Ig (A : Finset ι) (f : (∀ i, V i) → ℝ) : Prop :=
  ∀ x u, f (put x A u) = f x

lemma igK (hx : Disjoint W X) (hu : Disjoint W U) (he : Disjoint W E) :
    Ig W (K M X U E) := unchanged M hx hu he

lemma igAv {p f : (∀ i, V i) → ℝ} (h : Disjoint S A)
    (hp : Ig S p) (hf : Ig S f) : Ig S (av A p f) := by
  intro x u
  simp only [av]
  exact sum_congr rfl fun a _ => by rw [put_comm h, hp, hf]

lemma avSwap {p q : (∀ i, V i) → ℝ} (h : Disjoint A B)
    (hp : Ig B p) (hq : Ig A q) (f : (∀ i, V i) → ℝ) :
    av A p (av B q f) = av B q (av A p f) := by
  funext x
  simp only [av, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [put_comm h, hq, put_comm h.symm, hp, put_comm h, mul_left_comm]

lemma avContract {p f : (∀ i, V i) → ℝ} (h : Disjoint A B)
    (hp : Ig B p) (hf : Ig A f) (q : (∀ i, V i) → ℝ) :
    av A p (av B q f) = av B (av A p q) f := by
  funext x
  simp only [av, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [put_comm h, hf, put_comm h.symm, hp, mul_assoc]

lemma avTotal (hx : Disjoint W X) (hu : Disjoint W U) (he : Disjoint W E) :
    av W (K M X W E) (K M X U (W ∪ E)) = K M X U E := by
  funext x
  exact (total M hx hu he x).symm

lemma avCancel {f : (∀ i, V i) → ℝ} (he : Disjoint W E) (hf : Ig W f) :
    av W (K M ∅ W E) f = f := by
  funext x
  exact average M he x _ _ (hf x)

lemma avChain (h : Disjoint A S) (hst : Disjoint S T) (f : (∀ i, V i) → ℝ) :
    av (A ∪ S) (K M ∅ (A ∪ S) T) f =
      av A (K M ∅ A T) (av S (K M ∅ S (A ∪ T)) f) := by
  funext x
  change (∑ u : ∀ i : ↥(A ∪ S), V i.val,
    (fun z => K M ∅ (A ∪ S) T z * f z) (put x (A ∪ S) u)) = _
  rw [← block (A ∪ S) x (fun z => K M ∅ (A ∪ S) T z * f z),
    show off (A ∪ S) x = off (S ∪ A) x by rw [union_comm A S],
    off_union h.symm, block]
  simp only [av, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [block]
  refine sum_congr rfl fun s _ => ?_
  rw [chain M A S, unchanged M (by simp) h.symm hst]
  exact mul_assoc _ _ _

end Averaging
end

noncomputable section
section Shape51Sets
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B S : Finset ι}

def nv (T Y A B : Finset ι) :=
  av A (K M ∅ A T) (av T (K M ∅ T ∅)
    (av B (K M ∅ B (A ∪ T)) (K M ∅ Y (B ∪ T))))

lemma evalNv (R : Fin 4 → Finset ι)
    (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j)) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = nv M (R 0) (R 1) (R 2) (R 3) x := by
  have hab := hr 2 3 (by decide)
  have hbt := hr 3 0 (by decide)
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, ← obs M]
  change (∑ z ∈ off (R 2 ∪ R 3) x, K M ∅ (R 2) (R 0) z *
    ∑ u ∈ off (R 0) z, K M ∅ (R 3) (R 0 ∪ R 2) u *
      (K M ∅ (R 0) ∅ u * K M ∅ (R 1) (R 0 ∪ R 3) u)) = _
  rw [union_comm (R 2) (R 3), off_union hab.symm, block]
  simp only [nv, av, block, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun tt _ => sum_congr rfl fun b _ => ?_
  rw [unchanged M (by simp) hab.symm hbt,
    put_comm hbt, unchanged M (by simp) hbt (by simp),
    union_comm (R 0) (R 2), union_comm (R 0) (R 3)]
  ring

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

lemma toMix (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (d : DSep G Y A (B ∪ T)) :
    nv M T Y A B = S23.mix M T Y A ∅ := by
  have out : K M ∅ Y (B ∪ (A ∪ T)) = K M ∅ Y (B ∪ T) := by
    funext z
    rw [union_left_comm B A]
    exact independent M dc hG hya (disjoint_union_right.mpr ⟨hyb, hty.symm⟩)
      (disjoint_union_right.mpr ⟨hab, hta.symm⟩) d z
  unfold nv
  rw [← out, avTotal (X := ∅) M (by simp) hyb.symm (disjoint_union_right.mpr ⟨hab.symm, htb.symm⟩)]
  funext x
  simp only [av, S23.mix, innerK, union_empty, union_comm A T]

lemma obsCase (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hn : Disjoint T (ancestors G Y))
    (d : DSep G T A ∅ ∨ DSep G A B T ∨ DSep G B Y T) :
    nv M T Y A B = K M T Y ∅ := by
  have sT : av T (K M ∅ T ∅) (K M ∅ Y T) = K M ∅ Y ∅ := by
    simpa only [union_empty] using avTotal (X := ∅) (W := T) (E := ∅) M (by simp) hty (by simp)
  have sB := avTotal (X := ∅) (W := B) (E := T) M (by simp) hyb.symm htb.symm
  have sA := avCancel (W := A) (E := T) M hta.symm
    (igK (X := ∅) (E := ∅) M (by simp) hya.symm (by simp))
  have no := funext (noEffect M dc hG hty.symm hn)
  rw [no]
  unfold nv
  rcases d with d | d | d
  · have ha : K M ∅ A T = K M ∅ A ∅ := by
      funext z
      simpa using independent M dc hG hta.symm (by simp) (by simp) d.symm z
    have sab := avTotal (X := ∅) (W := A) (E := T) M (by simp) hab hta.symm
    rw [ha, avSwap hta.symm (igK M (by simp) hta (by simp))
      (igK M (by simp) hta.symm (by simp)), ← ha,
      avContract hab (igK M (by simp) hab.symm htb.symm)
        (igK M (by simp) hya.symm (disjoint_union_right.mpr ⟨hab, hta.symm⟩)),
      sab, sB, sT]
  · have hb : K M ∅ B (A ∪ T) = K M ∅ B T :=
      funext (independent M dc hG hab.symm htb.symm hta.symm d.symm)
    rw [hb, sB, sT, sA]
  · have hy : K M ∅ Y (B ∪ T) = K M ∅ Y T :=
      funext (independent M dc hG hyb hty.symm htb.symm d.symm)
    rw [hy, avCancel M (disjoint_union_right.mpr ⟨hab.symm, htb.symm⟩)
      (igK M (by simp) hyb.symm htb.symm), sT, sA]

lemma mediatedCase (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hn : Disjoint T (ancestors (bar G A) Y))
    (dt : DSep (under G T) T A ∅) (dy : DSep (under G A) A Y T)
    (d : DSep G A Y (B ∪ T)) : nv M T Y A B = K M T Y ∅ := by
  rw [toMix M dc hG hty hta htb hya hyb hab d.symm]
  funext x
  exact front M dc hG hty hta hya (by simp) (by simp) (by simp)
    dt.symm hn (by simpa using dy.symm) (by simp) (by simp) (fun _ => rfl) x

lemma dropA (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hst : Disjoint S T) (hsy : Disjoint S Y) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (d : DSep G B S (T ∪ A) ∨ DSep G T S A) :
    nv M T Y (A ∪ S) B = nv M T Y A B := by
  unfold nv
  rw [avChain M hsa.symm hst]
  have e : (A ∪ S) ∪ T = S ∪ (A ∪ T) := by rw [union_comm A S, union_assoc]
  rw [e]
  rcases d with d | d
  · have hb : K M ∅ B (S ∪ (A ∪ T)) = K M ∅ B (A ∪ T) := by
      funext z
      exact independent M dc hG hsb.symm (disjoint_union_right.mpr ⟨hab.symm, htb.symm⟩)
        (disjoint_union_right.mpr ⟨hsa, hst⟩) (by simpa only [union_comm T A] using d) z
    rw [hb, avCancel M (disjoint_union_right.mpr ⟨hsa, hst⟩)
      (igAv hst (igK M (by simp) hst (by simp))
        (igAv hsb (igK M (by simp) hsb (disjoint_union_right.mpr ⟨hsa, hst⟩))
          (igK M (by simp) hsy (disjoint_union_right.mpr ⟨hsb, hst⟩))))]
  · have hs : K M ∅ S (A ∪ T) = K M ∅ S A := by
      funext z
      rw [union_comm A T]
      exact independent M dc hG hst hsa hta d.symm z
    have sb := avTotal (X := ∅) (W := S) (E := A ∪ T) M (by simp) hsb
      (disjoint_union_right.mpr ⟨hsa, hst⟩)
    rw [hs, avSwap hst (igK M (by simp) hst.symm hta)
      (igK M (by simp) hst (by simp)),
      avContract hsb (igK M (by simp) hsb.symm hab.symm)
        (igK M (by simp) hsy (disjoint_union_right.mpr ⟨hsb, hst⟩)), ← hs, sb]

lemma dropB (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hst : Disjoint S T) (hsy : Disjoint S Y) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (d : DSep G A S (T ∪ B) ∨ DSep G Y S (T ∪ B)) :
    nv M T Y A (B ∪ S) = nv M T Y A B := by
  unfold nv
  rw [avChain M hsb.symm (disjoint_union_right.mpr ⟨hsa, hst⟩)]
  have e : (B ∪ S) ∪ T = S ∪ (B ∪ T) := by rw [union_comm B S, union_assoc]
  rw [e]
  rcases d with d | d
  · have hs : K M ∅ S (B ∪ (A ∪ T)) = K M ∅ S (B ∪ T) := by
      funext z
      rw [union_left_comm B A]
      exact independent M dc hG hsa (disjoint_union_right.mpr ⟨hsb, hst⟩)
        (disjoint_union_right.mpr ⟨hab, hta.symm⟩) (by simpa only [union_comm T B] using d.symm) z
    rw [hs, avTotal (X := ∅) M (by simp) hsy (disjoint_union_right.mpr ⟨hsb, hst⟩)]
  · have hy : K M ∅ Y (S ∪ (B ∪ T)) = K M ∅ Y (B ∪ T) := by
      funext z
      exact independent M dc hG hsy.symm (disjoint_union_right.mpr ⟨hyb, hty.symm⟩)
        (disjoint_union_right.mpr ⟨hsb, hst⟩) (by simpa only [union_comm T B] using d) z
    rw [hy, avCancel M (disjoint_union_right.mpr ⟨hsb, disjoint_union_right.mpr ⟨hsa, hst⟩⟩)
      (igK M (by simp) hsy (disjoint_union_right.mpr ⟨hsb, hst⟩))]

end Shape51Sets
end


noncomputable section
section Reducing
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B : Finset ι}

def v41 (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, K M ∅ A B z * (K M ∅ B T z * innerK M T Y (A ∪ B) z)

lemma evalV41 (R : Fin 4 → Finset ι) (x : ∀ i, V i) :
    (S41.F.bindSets R).eval M.joint x = v41 M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [S41.F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob]
  have inn (T Y E : Finset ι) (z : ∀ i, V i) :
      innerK M T Y E z = ∑ w ∈ off T z,
        K M ∅ T ∅ w * K M ∅ Y (T ∪ E) w := (block T z
          (fun w => K M ∅ T ∅ w * K M ∅ Y (T ∪ E) w)).symm
  simp only [v41, inn, obs, off]

lemma v41Nested (hta : Disjoint T A) (hab : Disjoint A B) :
    v41 M T Y A B = av B (K M ∅ B T) (av A (K M ∅ A B) (innerK M T Y (A ∪ B))) := by
  funext x
  unfold v41
  rw [off_union hab, block]
  simp only [av, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [block]
  refine sum_congr rfl fun a _ => ?_
  rw [unchanged M (by simp) hab hta.symm]
  ring

lemma pairEmpty : pairAvg M T Y A ∅ = S23.mix M T Y A ∅ := by
  have unit (z : ∀ i, V i) : K M ∅ ∅ T z = 1 := by
    rw [obs, cond, empty_union]
    exact div_self (by rw [← M.doJoint_empty z]; exact (M.marg_doJoint_pos _ _ _).ne')
  funext x
  simp only [pairAvg, union_empty, unit, one_mul]
  rw [block]
  simp only [S23.mix, union_empty]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

lemma to41 (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (db : DSep G B T A) (dy : DSep G Y A (B ∪ T)) :
    nv M T Y A B = v41 M T Y B A := by
  have hb : K M ∅ B (A ∪ T) = K M ∅ B A := by
    funext z
    rw [union_comm A T]
    exact independent M dc hG htb.symm hab.symm hta db z
  have hy : K M ∅ Y (B ∪ T) = K M ∅ Y (T ∪ (B ∪ A)) := by
    funext z
    rw [union_comm T (B ∪ A), union_assoc B A T, union_left_comm B A]
    exact (independent M dc hG hya (disjoint_union_right.mpr ⟨hyb, hty.symm⟩)
      (disjoint_union_right.mpr ⟨hab, hta.symm⟩) dy z).symm
  unfold nv
  rw [hb, hy, avSwap htb (igK M (by simp) htb.symm (by simp))
    (igK M (by simp) htb hta), v41Nested M htb hab.symm]
  rfl

end Reducing
end

section Main
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

lemma base51 (dc : DoCalculus (Fin n) V) (hG : Acyclic G) (M : Model G V)
    (hr : Binding R t y) (hc : C.HoldsSets G R) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  have hty := hr.disjoint 0 1 (by decide)
  have hta := hr.disjoint 0 2 (by decide)
  have htb := hr.disjoint 0 3 (by decide)
  have hya := hr.disjoint 1 2 (by decide)
  have hyb := hr.disjoint 1 3 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty, noMeet] at hc
  have ee : nv M (R 0) (R 1) (R 2) (R 3) = K M (R 0) (R 1) ∅ := by
    rcases hc with ⟨hn, hd⟩ | ⟨hn, dt, dy, d⟩
    · exact obsCase M dc hG hty hta htb hya hyb hab hn hd
    · exact mediatedCase M dc hG hty hta htb hya hyb hab hn dt dy d
  rw [evalNv M R hr.disjoint, ee, hr.treatment, hr.outcome, M.effect_eq_cond hG]
  rfl

lemma prune51 (dc : DoCalculus (Fin n) V) (hG : Acyclic G) (M : Model G V)
    (hr : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  have hp := stillDisjoint R hr.disjoint i v
  have hs := apart R hr.disjoint i v hv
  rw [evalNv M R hr.disjoint, evalNv M (remove R i v) hp]
  have restore : remove R i v i.succ.succ ∪ {v} = R i.succ.succ := by
    rw [remove, Function.update_self, sdiff_union_of_subset (singleton_subset_iff.mpr hv)]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    change remove R (0 : Fin 2) v 2 ∪ {v} = R 2 at restore
    rw [← restore]
    exact congrFun (dropA M dc hG (hp 0 1 (by decide)) (hp 0 2 (by decide))
      (hp 0 3 (by decide)) (hp 1 2 (by decide)) (hp 1 3 (by decide)) (hp 2 3 (by decide))
      (hs 0) (hs 1) (hs 2) (hs 3) hd) x
  · simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
      roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    change remove R (1 : Fin 2) v 3 ∪ {v} = R 3 at restore
    rw [← restore]
    exact congrFun (dropB M dc hG (hp 0 1 (by decide)) (hp 0 2 (by decide))
      (hp 0 3 (by decide)) (hp 1 2 (by decide)) (hp 1 3 (by decide)) (hp 2 3 (by decide))
      (hs 0) (hs 1) (hs 2) (hs 3) hd) x

lemma via51one (dc : DoCalculusAll) (hG : Acyclic G) (hr : Binding R t y)
    (hw : W_1.HoldsSets G R)
    (hc : H_1 n G (regroup ![[0], [1], [2], []] R)) :
    SetFormula.ValidAll G (F.bindSets R) t y := by
  have e : regroup ![[0], [1], [2], []] R = ![R 0, R 1, R 2, ∅] := by
    funext i
    rcases S23.casesFour i with rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]
  rw [e] at hc
  have hb : Binding ![R 0, R 1, R 2, ∅] t y :=
    ⟨hr.treatment, hr.outcome, fourDisjoint (hr.disjoint 0 1 (by decide))
      (hr.disjoint 0 2 (by decide)) (by simp) (hr.disjoint 1 2 (by decide))
      (by simp) (by simp)⟩
  have hv := S23.sufficient dc n G hG _ t y hb hc
  intro card M x
  have vv := hv card M x
  rw [S23.evalShape] at vv
  change pairAvg M (R 0) (R 1) (R 2) ∅ x = _ at vv
  rw [pairEmpty] at vv
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty] at hw
  rw [evalNv M R hr.disjoint, toMix M (dc n card) hG (hr.disjoint 0 1 (by decide))
    (hr.disjoint 0 2 (by decide)) (hr.disjoint 0 3 (by decide))
    (hr.disjoint 1 2 (by decide)) (hr.disjoint 1 3 (by decide))
    (hr.disjoint 2 3 (by decide)) hw]
  exact vv

lemma via51two (dc : DoCalculusAll) (hG : Acyclic G) (hr : Binding R t y)
    (hw : W_2.HoldsSets G R)
    (hc : H_2 n G (regroup ![[0], [1], [3], [2]] R)) :
    SetFormula.ValidAll G (F.bindSets R) t y := by
  have e : regroup ![[0], [1], [3], [2]] R = ![R 0, R 1, R 3, R 2] := by
    funext i
    rcases S23.casesFour i with rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]
  rw [e] at hc
  have hb : Binding ![R 0, R 1, R 3, R 2] t y :=
    ⟨hr.treatment, hr.outcome, fourDisjoint (hr.disjoint 0 1 (by decide))
      (hr.disjoint 0 3 (by decide)) (hr.disjoint 0 2 (by decide))
      (hr.disjoint 1 3 (by decide)) (hr.disjoint 1 2 (by decide))
      (hr.disjoint 3 2 (by decide))⟩
  have hv := S41.sufficient dc n G hG _ t y hb hc
  intro card M x
  have vv := hv card M x
  rw [evalV41] at vv
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty] at hw
  rw [evalNv M R hr.disjoint, to41 M (dc n card) hG (hr.disjoint 0 1 (by decide))
    (hr.disjoint 0 2 (by decide)) (hr.disjoint 0 3 (by decide))
    (hr.disjoint 1 2 (by decide)) (hr.disjoint 1 3 (by decide))
    (hr.disjoint 2 3 (by decide)) hw.1 hw.2]
  exact vv

end Main

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hr hc
  unfold H at hc
  induction hc with
  | base R hc =>
    rcases hc with hc | ⟨hw, hc⟩ | ⟨hw, hc⟩
    · exact fun card M x => base51 (dc n card) hG M hr hc x
    · exact via51one dc hG hr hw hc
    · exact via51two dc hG hr hw hc
  | step R i v hv hd _ ih =>
    intro card M x
    rw [prune51 (dc n card) hG M hr i v hv hd]
    exact ih (S23.Marginal.bindingRemove hr i v) card M x

end IdTheory.Discovered.Shape51

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape51.F IdTheory.Discovered.Shape51.H :=
  IdTheory.Discovered.Shape51.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape51.F IdTheory.Discovered.Shape51.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape51.sufficient

#print axioms IdTheory.Discovered.Shape51.sufficient
