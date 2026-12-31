import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetPart
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape22

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b | t) (sum_{t} P(t | a) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((({Y} ⊥ {T} | {} in G[under T]) ∧ ({Y} ⊥ {T} | {A, B} in G) ∧ (({Y} ⊥ {A} | {B, T} in G) ∨ ({Y} ⊥ {B} | {A, T} in G) ∨ ({A} ⊥ {B} | {T} in G))) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({Y} ⊥ {B} | {A, T} in G) ∧ (({A} ⊥ {T} | {} in G) ∨ ({Y} ⊥ {A} | {} in G))) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {B} | {A} in G) ∧ ({B} ⊥ {T} | {} in G) ∧ (({Y} ⊥ {A} | {B} in G) ∨ (({A} ⊥ {T} | {} in G) ∧ ({A} ⊥ {B} | {} in G)))) ∨ (({T} ⊥ {Y} | {} in G[bar T,B]) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {} in G[bar T; under B]) ∧ ({B} ⊥ {Y} | {T, A} in G[under B]) ∧ ({B} ⊥ {A, T} | {} in G[bar B]) ∧ (({A} ⊥ {T} | {} in G) ∨ ({A} ⊥ {Y} | {} in G[bar B])))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] []) (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.or (.dsep ⟨[], []⟩ [1] [2] [3, 0]) (.or (.dsep ⟨[], []⟩ [1] [3] [2, 0]) (.dsep ⟨[], []⟩ [2] [3] [0]))))) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.and (.dsep ⟨[], []⟩ [1] [3] [2, 0]) (.or (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [1] [2] [])))) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.and (.dsep ⟨[], []⟩ [0] [3] [2]) (.and (.dsep ⟨[], []⟩ [3] [0] []) (.or (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] [])))))) (.and (.dsep ⟨[0, 3], []⟩ [0] [1] []) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.and (.dsep ⟨[0], [3]⟩ [3] [1] []) (.and (.dsep ⟨[], [3]⟩ [3] [1] [0, 2]) (.and (.dsep ⟨[3], []⟩ [3] [2, 0] []) (.or (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[3], []⟩ [2] [1] []))))))))))

/-- When a variable `C` may be removed, from A: ((({B} ⊥ {C} | {T, A} in G) ∧ ({T} ⊥ {C} | {A} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T, B} ⊥ {C} | {A} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))); from B: (({Y} ⊥ {C} | {T, A, B} in G) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [0] [4] [2])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0, 3] [4] [2])) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])))), (.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3])))]

/-- A step to Σ_{a, b} P(a | t) P(b | t) P(y | a, b): (({Y} ⊥ {T} | {A, B} in G) ∨ ({T} ⊥ {B} | {A} in G)). -/
def W_1 : Crit 4 := (.or (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.dsep ⟨[], []⟩ [0] [3] [2]))

/-- Its criterion: (((({Y} ⊥ {B} | {A} in G) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {B} | {} in G))) ∧ ¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({Y} ⊥ {A} | {} in G))) ∨ ((({Y} ⊥ {B} | {A} in G) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {B} | {} in G))) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G)) ∨ ((({Y} ⊥ {A} | {B} in G) ∨ (({T} ⊥ {A} | {} in G) ∧ ({B} ⊥ {A} | {} in G))) ∧ ¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {} in G))) ∨ ((({Y} ⊥ {A} | {B} in G) ∨ (({T} ⊥ {A} | {} in G) ∧ ({B} ⊥ {A} | {} in G))) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {B} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A, B} in G))). -/
def C_1 : Crit 4 := (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [1] [2] [])))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] []))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [3] [])))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] []))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [3]))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A} in G))); (({Y} ⊥ {C} | {A, B} in G) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({T} ⊥ {C} | {B} in G))). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2]))), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3])))]

/-- A step to Σ_{a, b} P(a | t) P(b | t) [Σ_{t'} P(t') P(y | a, b, t')]: ({T} ⊥ {A} | {} in G). -/
def W_2 : Crit 4 := (.dsep ⟨[], []⟩ [0] [2] [])

/-- Its criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[bar T])) ∨ ((({Y} ⊥ {B} | {T, A} in G) ∨ ({B} ⊥ {T, A} | {} in G)) ∧ ({T} ⊥ {Y} | {} in G[bar T,A]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A])))) ∨ ((({Y} ⊥ {A} | {T, B} in G) ∨ ({A} ⊥ {T, B} | {} in G)) ∧ ({T} ⊥ {Y} | {} in G[bar T,B]) ∧ (({T} ⊥ {B} | {} in G) ∨ (({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[under B])))) ∨ (({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[bar T,A,B]) ∧ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({A, B} ⊥ {Y} | {T} in G[under A,B]))) ∨ (({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ ((({Y} ⊥ {B} | {T, A} in G) ∨ ({B} ⊥ {T, A} | {} in G)) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T])) ∨ ((({Y} ⊥ {A} | {T, B} in G) ∨ ({A} ⊥ {T, B} | {} in G)) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {B} in G[bar T]))). -/
def C_2 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[0], []⟩ [0] [1] [])) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.dsep ⟨[], []⟩ [3] [0, 2] [])) (.and (.dsep ⟨[0, 2], []⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] [0]))))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.dsep ⟨[], []⟩ [2] [0, 3] [])) (.and (.dsep ⟨[0, 3], []⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[], [3]⟩ [3] [1] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.and (.dsep ⟨[0, 2, 3], []⟩ [0] [1] []) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[], [2, 3]⟩ [2, 3] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.dsep ⟨[], []⟩ [3] [0, 2] [])) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))) (.and (.or (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.dsep ⟨[], []⟩ [2] [0, 3] [])) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[0], []⟩ [0] [1] [3])))))))))

/-- Its removals: (({Y} ⊥ {C} | {T, A, B} in G) ∨ ({T, B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {T, A, B} in G) ∨ ({T, A} ⊥ {C} | {B} in G)). -/
def D_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.dsep ⟨[], []⟩ [0, 3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3]))]

/-- A step to Σ_{a, b} P(a | t) P(b | t) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_2_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: (((({Y} ⊥ {B} | {A} in G) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {B} | {} in G))) ∧ ¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({Y} ⊥ {A} | {} in G))) ∨ ((({Y} ⊥ {B} | {A} in G) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {B} | {} in G))) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G)) ∨ ((({Y} ⊥ {A} | {B} in G) ∨ (({T} ⊥ {A} | {} in G) ∧ ({B} ⊥ {A} | {} in G))) ∧ ¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {} in G))) ∨ ((({Y} ⊥ {A} | {B} in G) ∨ (({T} ⊥ {A} | {} in G) ∧ ({B} ⊥ {A} | {} in G))) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {B} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A, B} in G))). -/
def C_2_1 : Crit 4 := (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [1] [2] [])))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] []))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [3] [])))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] []))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [3]))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A} in G))); (({Y} ⊥ {C} | {A, B} in G) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({T} ⊥ {C} | {B} in G))). -/
def D_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2]))), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3])))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: (({T} ⊥ {C} | {} in G) ∧ ({A} ⊥ {B, C} | {T} in G)). -/
def W_2_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [0] [4] []) (.dsep ⟨[], []⟩ [2] [3, 4] [0]))

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C_2_2 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_2_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: ({T} ⊥ {C} | {B} in G). -/
def W_2_2_1 : Crit 5 := (.dsep ⟨[], []⟩ [0] [4] [3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C_2_2_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_2_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_2_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2_2.sets
    (GraphCond.via 0 W_2_2_1 ![[0], [1], [2], [3, 4]] (C_2_2_1.pruned D_2_2_1))) D_2_2

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: (({T} ⊥ {C} | {} in G) ∧ ({B} ⊥ {A, C} | {T} in G)). -/
def W_2_3 : Crit 5 := (.and (.dsep ⟨[], []⟩ [0] [4] []) (.dsep ⟨[], []⟩ [3] [2, 4] [0]))

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C_2_3 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_2_3 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: ({T} ⊥ {C} | {B} in G). -/
def W_2_3_1 : Crit 5 := (.dsep ⟨[], []⟩ [0] [4] [3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C_2_3_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_2_3_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_2_3 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2_3.sets
    (GraphCond.via 0 W_2_3_1 ![[0], [1], [2], [3, 4]] (C_2_3_1.pruned D_2_3_1))) D_2_3

/-- After removals, the criterion or one of the steps holds. -/
def H_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2.sets
    (GraphCond.or (GraphCond.viaWhole W_2_1 ![[0], [1], [2], [3]] (C_2_1.pruned D_2_1))
    (GraphCond.or (GraphCond.via 1 W_2_2 ![[0], [1], [2, 3], [4]] H_2_2)
    (GraphCond.via 0 W_2_3 ![[0], [1], [2, 3], [4]] H_2_3)))) D_2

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

/-- Its removals: (({Y} ⊥ {E} | {A, B, C} in G[bar B]) ∨ (for some part F of B: (({E} ⊥ {T} | {A} in G) ∧ ¬(F ∈ An(A) in G) ∧ ({E} ⊥ {B, F} | {A} in G[bar F]) ∧ ({E} ⊥ {C} | {A, B, F} in G[bar B,F])))); (({Y} ⊥ {E} | {A, B, C} in G[bar B]) ∨ ((¬(E ∈ An(A) in G) ∧ ¬(E ∈ An(C) in G)) ∧ ({Y} ⊥ {E} | {A, B, C} in G[bar B,E]))); (({Y} ⊥ {E} | {A, B, C} in G[bar B]) ∨ (({E} ⊥ {T} | {B, C} in G) ∧ ({E} ⊥ {B} | {C} in G[under B]) ∧ (¬(A ∈ An(A) in G) ∨ ({E} ⊥ {A} | {B, C} in G[bar B])))); false. -/
def D_4 : Fin 4 → GraphCond 7 := ![(GraphCond.or (Crit.sets ((.dsep ⟨[3], []⟩ [1] [6] [2, 3, 4]) : Crit 7))
    (GraphCond.somePart 1 (.and (.dsep ⟨[], []⟩ [6] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 7 2)) (.and (.dsep ⟨[7], []⟩ [6] [3, 7] [2]) (.dsep ⟨[3, 7], []⟩ [6] [4] [2, 3, 7])))))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[3], []⟩ [1] [6] [2, 3, 4]) : Crit 7))
    (Crit.sets ((.and (.and (.not (.anc ⟨[], []⟩ 6 2)) (.not (.anc ⟨[], []⟩ 6 4))) (.dsep ⟨[3, 6], []⟩ [1] [6] [2, 3, 4])) : Crit 7))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[3], []⟩ [1] [6] [2, 3, 4]) : Crit 7))
    (Crit.sets ((.and (.dsep ⟨[], []⟩ [6] [0] [3, 4]) (.and (.dsep ⟨[], [3]⟩ [6] [3] [4]) (.or (.not (.anc ⟨[], []⟩ 2 2)) (.dsep ⟨[3], []⟩ [6] [2] [3, 4])))) : Crit 7))),
  (Crit.sets (.ff : Crit 7))]

/-- A step to the effect: P(y | a, b, do(t)) averaged: ((((¬(T ∈ An(A) in G[bar B]) ∧ ¬(T ∈ An(C) in G[bar B])) ∧ ({Y} ⊥ {T} | {A, C, B} in G[bar B,T])) ∨ ({Y} ⊥ {T} | {A, C, B} in G[bar B])) ∧ ({Y} ⊥ {B} | {A, C, T} in G[bar T; under B])). -/
def W_4_1 : Crit 6 := (.and (.or (.and (.and (.not (.anc ⟨[3], []⟩ 0 2)) (.not (.anc ⟨[3], []⟩ 0 4))) (.dsep ⟨[3, 0], []⟩ [1] [0] [2, 4, 3])) (.dsep ⟨[3], []⟩ [1] [0] [2, 4, 3])) (.dsep ⟨[0], [3]⟩ [1] [3] [2, 4, 0]))

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_4_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: (({Y} ⊥ {C} | {A, B, T} in G[bar T]) ∨ (({C} ⊥ {T} | {A} in G[under T]) ∧ ({C} ⊥ {B} | {A, T} in G[bar T]))); (({Y} ⊥ {C} | {A, B, T} in G[bar T]) ∨ (({C} ⊥ {T} | {B} in G[under T]) ∧ ({C} ⊥ {A} | {B, T} in G[bar T]))). -/
def D_4_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[0], []⟩ [1] [4] [2, 3, 0]) (.and (.dsep ⟨[], [0]⟩ [4] [0] [2]) (.dsep ⟨[0], []⟩ [4] [3] [2, 0]))), (.or (.dsep ⟨[0], []⟩ [1] [4] [2, 3, 0]) (.and (.dsep ⟨[], [0]⟩ [4] [0] [3]) (.dsep ⟨[0], []⟩ [4] [2] [3, 0])))]

/-- After removals, the criterion or one of the steps holds. -/
def H_4 : GraphCond 6 := GraphCond.PrunedBy
  (GraphCond.or C_4.sets
    (GraphCond.viaWhole W_4_1 ![[0], [1], [2], [3, 4]] (C_4_1.pruned D_4_1))) D_4

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.or (GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] H_2)
    (GraphCond.or (GraphCond.viaWhole W_3 ![[0], [1], [2]] (C_3.pruned D_3))
    (GraphCond.viaTwo 1 1 W_4 ![[0], [1], [2], [3], [5], [3, 4, 5]] H_4))))) D
/- Necessity for Shape22 with disjoint, possibly empty summed sets.

   S23 (including Nine) and S14 supply the simpler set results. The
   reduction lemmas transfer validity along the first three steps and
   along single-variable removals. Cost witnesses and ancestral bridges
   constrain the outcome component when the first step fails.

   Final22 proves the fourth step. It cuts the outgoing arrows of T,
   uses binary models to obtain separation of T and B given A there,
   and takes M to be the first vertices of B reachable from T. The
   remaining vertices of B form the other part of the binding. Finally,
   Shape09 on the cut graph provides the removals required by D_4_1. -/

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

namespace S23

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

noncomputable def value (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond P A {t} z * (cond P B {t} z *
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

def ValidOn (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  ∀ (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)),
    value M.joint t y A B x = M.effect t y x

theorem switch (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) :
    value P t y A B x = value P t y B A x := by
  unfold value
  rw [union_comm A B]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem oneSum (f : (∀ i, Fin (card i)) → ℝ)
    (z : ∀ i, Fin (card i)) (i : Fin n) :
    ∑ w ∈ off {i} z, f w = ∑ u, f (Function.update z i u) := by
  rw [← insert_empty_eq, sum_off_insert (notMem_empty i),off_empty,sum_singleton]

theorem simpler (hg : Acyclic G) (ty : t ≠ y) (ht : t ∉ A ∪ B)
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
theorem region (G : Graph (Fin n)) {X Y Z : Finset (Fin n)}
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
theorem deleteLeft (hg : Acyclic G) (M : Model G (fun i => Fin (card i)))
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

theorem leftRule (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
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

theorem rightRule (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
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

theorem reduce_valid (hG : Acyclic G) (P : (Fin 4 → Finset (Fin n)) → Prop)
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
theorem bound (hv : ValidOn G t y A B) (f : Fee n)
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
theorem obstruction (ty : t ≠ y) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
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
def Alone (G : Graph (Fin n)) (t : Fin n) (V : Finset (Fin n)) :=
  ∀ i ∈ V, ¬ Touch G (insert t V) t i

theorem component (ty : t ≠ y) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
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

theorem rootCase (ty : t ≠ y) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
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

theorem Alone.step (h : Alone G t V) (hc : c ∈ ancestors G (insert t V))
    (hi : u ∈ insert c (G c)) (ne : u ≠ t) :
    Link G (insert t V) t u ↔ Link G (insert t V) t c := by
  rcases mem_insert.mp hi with rfl | hi
  · rfl
  by_cases uv : u ∈ V
  · exact iff_of_false (fun l => h _ uv ⟨u,l,mem_insert_self _ _⟩)
      (fun l => h _ uv ⟨c,l,mem_insert_of_mem hi⟩)
  exact Link.edge (seed_mem_ancestors _ _ (mem_insert_self t V)) c hc u hi (by simp [ne,uv])

theorem Alone.under_sep (h : Alone G t V) : DSep (under G {t}) {t} V ∅ := by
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

theorem Alone.anc (h : Alone G t V) (hc : c ∈ ancestors G (insert t V))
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

theorem anc_mono (G : Graph (Fin n)) (h : S ⊆ V) :
    ancestors G S ⊆ ancestors G V := by
  intro i hi
  obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨a,h ha,p⟩

def Color (J : Graph (Fin n)) (X Y Z : Finset (Fin n)) (P : Fin n → Prop) :=
  (∀ i ∈ X, i ∉ Z → P i) ∧ (∀ i ∈ Y, i ∉ Z → ¬ P i) ∧
    ∀ c ∈ ancestors J (X ∪ Y ∪ Z),
      ∀ i ∈ insert c (J c), i ∉ Z → ∀ j ∈ insert c (J c), j ∉ Z → P i → P j

-- A family outside the ancestors of S can only lead to the Y side.
-- The two graphs need agree only at nodes outside S.
theorem outsideColor {J : Graph (Fin n)} {P : Fin n → Prop}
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

theorem composeSep (dx : Disjoint X Z) (dy : Disjoint Y Z) (du : Disjoint U Z)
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
theorem Alone.liftSep (h : Alone G t V) (hx : X ⊆ V)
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

theorem addRoot (root : G t = ∅) (dx : Disjoint X (insert t Z))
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
theorem hardLeft (ty : t ≠ y) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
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

theorem reducedCase (hg : Acyclic G) (ty : t ≠ y) (ht : t ∉ A ∪ B)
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

theorem regroup_id (R : Fin 4 → Finset (Fin n)) :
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

end S23

namespace S14

/-- The shape: (sum_{a} P(a | t) P(y | a)). -/
def F : Formula (Fin 3) := (.sum {2} (.mul (.prob 2 {0}) (.prob 1 {2})))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- When a variable `B` may be removed, from A: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]
-- The reachability, Markov and witness arguments below are adapted from
-- SetShape06. Here every sum and removal acts on a single set A.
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
    {t y : Fin n} {A : Finset (Fin n)}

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
    (A : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off A x, cond P A {t} z * cond P {y} A z

theorem eval_score {R : Fin 3 → Finset (Fin n)} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = score P t y (R 2) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, singleton_biUnion,
    hr.treatment, hr.outcome, score]
  rfl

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

-- Sum out v either by dropping it from the conditioning of Y or
-- by factoring out its conditional given the rest of A.
theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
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

theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ y ∉ R 2 := by
  have hh (i j : Fin 3) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)

theorem removed (hr : Binding R t y) (i : Fin 1) (v : Fin n) :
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

theorem dropA_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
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

theorem removal_preserves (hG : Acyclic G) (hr : Binding R t y)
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

def Reduced (G : Graph (Fin n)) (t y : Fin n) (A : Finset (Fin n)) : Prop :=
  ∀ v ∈ A, ¬ DSep G {t} {v} (A \ {v}) ∧ ¬ DSep G {y} {v} (A \ {v})

end Sets

-- Noisy binary copying in a subgraph, with one-point spaces on U.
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
    (3 / 4 : ℝ) < cond f S D z := by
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
    {t y : Fin n} {A : Finset (Fin n)} {R : Fin 3 → Finset (Fin n)}

theorem score_trivial_A (hG : Acyclic G) (hr : Binding R t y)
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

theorem no_directed_path_avoiding_A (hG : Acyclic G) (hr : Binding R t y)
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
theorem no_common_source (hG : Acyclic G) (hr : Binding R t y)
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
abbrev State (n : ℕ) := Fin n → Fin 3

theorem rare_obstruction (hr : Binding R t y)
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

theorem out_bridge (hr : Binding R t y) (ht : t ∈ ancestors G (R 2))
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

theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

-- Conditioning on A forces a choice of 2 versus a different value to
-- agree across each ancestral family outside A. ClosedOn records this
-- propagation, including propagation between parents of a collider in A.
theorem no_color_bridge (hr : Binding R t y)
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
theorem sink_contact {a v : Fin n} (ha : a ∈ A) (hv : v ∉ A)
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
theorem reduced_ancestry (hG : Acyclic G) (hr : Binding R t y)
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

theorem no_directed_bar_sep (h : ¬ Reach G t y) :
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

theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

-- When t reaches A, any common source of t and y in G[under t]
-- either also reaches A there, or reaches both endpoints avoiding A.
-- In the latter case the source itself joins the two paths inside An(A).
theorem under_sep (hG : Acyclic G) (hr : Binding R t y)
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

-- If t reaches no member of A, it cannot reach y either. In this
-- case the common-source obstruction applies in the original graph.
theorem upstream_sep (hG : Acyclic G) (hr : Binding R t y)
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

theorem criterion_reduced (hG : Acyclic G) (hr : Binding R t y)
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

end S14

open IdTheory.SetTools

section SetReduction
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y v : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

noncomputable def value22 (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond P A {t} z * (cond P B {t} z *
    ∑ r, cond P {t} A (Function.update z t r) *
      cond P {y} (insert t (A ∪ B)) (Function.update z t r))

theorem eval_value22 (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = value22 P t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion,
    hr.treatment, hr.outcome, singleton_union, value22]
  apply sum_congr _ (fun z _ => ?_)
  · ext; simp only [off,mem_filter]
  congr 1
  congr 1
  rw [← S23.oneSum (fun q => cond P {t} (R 2) q *
    cond P {y} (insert t (R 2 ∪ R 3)) q) z t]
  apply sum_congr _ (fun _ _ => rfl)
  ext; simp only [off,mem_filter]

-- This is the algebraic content of the two alternatives in W_1.
theorem step1_value (hg : Acyclic G) (M : Model G (fun i => Fin (card i)))
    (ty : t ≠ y) (ht : t ∉ A ∪ B)
    (ds : DSep G {y} {t} (A ∪ B) ∨ DSep G {t} B A)
    (x : ∀ i, Fin (card i)) :
    value22 M.joint t y A B x = S23.Nine.score M.joint t y A B x := by
  unfold value22 S23.Nine.score
  refine sum_congr rfl fun z _ => ?_
  apply congrArg (fun q => cond M.joint A {t} z * (cond M.joint B {t} z * q))
  rcases ds with ds | ds
  · have h (w : ∀ i, Fin (card i)) := markov hg M ds w
    simp only [singleton_union] at h
    simp only [h, S23.Nine.const_cond M.joint (show t ∉ ({y} : Finset (Fin n)) by simpa using ty) ht,
      ← sum_mul, sum_cond_one M.joint (fun e => ht (mem_union_left _ e)) z
        (S23.Nine.positive_margin M _ _), one_mul]
  · have h (w : ∀ i, Fin (card i)) :
        cond M.joint {t} A w = cond M.joint {t} (A ∪ B) w := by
      rw [union_comm A B]
      exact (markov hg M ds w).symm
    simp only [h]
    have e := S23.Nine.tot M {y} (A ∪ B) (v := t) (by simp [ty]) ht z
    exact (sum_congr rfl fun _ _ => mul_comm _ _).trans e

theorem step2_value (hg : Acyclic G) (M : Model G (fun i => Fin (card i)))
    (ds : DSep G {t} A ∅) (x : ∀ i, Fin (card i)) :
    value22 M.joint t y A B x = S23.value M.joint t y A B x := by
  unfold value22 S23.value
  refine sum_congr rfl fun z _ => ?_
  have h (w : ∀ i, Fin (card i)) : cond M.joint {t} A w =
      cond M.joint {t} ∅ w := by
    simpa only [union_empty] using markov hg M ds w
  simp only [h, S23.oneSum]

theorem step3_value (hg : Acyclic G) (M : Model G (fun i => Fin (card i)))
    (ty : t ≠ y) (ta : t ∉ A) (tb : t ∉ B) (ya : y ∉ A) (yb : y ∉ B)
    (ab : Disjoint A B) (ds : DSep G {y} B (insert t A))
    (x : ∀ i, Fin (card i)) :
    value22 M.joint t y A B x =
      (S14.F.bindSets ![{t}, {y}, A]).eval M.joint x := by
  have h (w : ∀ i, Fin (card i)) :
      cond M.joint {y} (insert t (A ∪ B)) w =
        cond M.joint {y} (insert t A) w := by
    have eq : B ∪ insert t A = insert t (A ∪ B) := by ext; simp; tauto
    rw [← eq]
    exact markov hg M ds w
  have inner (z : ∀ i, Fin (card i)) :
      (∑ r, cond M.joint {t} A (Function.update z t r) *
        cond M.joint {y} (insert t (A ∪ B)) (Function.update z t r)) =
          cond M.joint {y} A z := by
    simp only [h]
    exact (sum_congr rfl fun _ _ => mul_comm _ _).trans
      (S23.Nine.tot M {y} A (v := t) (by simp [ty]) ta z)
  simp only [value22, inner]
  rw [splitSum ab]
  have constA (z : ∀ i, Fin (card i)) (w) (hw : w ∈ off B z) :
      cond M.joint A {t} w = cond M.joint A {t} z := by
    have hw' : ∀ i ∉ B, w i = z i := by simpa only [off,mem_filter,mem_univ,true_and] using hw
    apply cond_congr
    intro i hi
    exact hw' i (by
      rcases mem_union.mp hi with hi | hi
      · exact disjoint_left.mp ab hi
      · simpa only [mem_singleton.mp hi] using tb)
  have constY (z : ∀ i, Fin (card i)) (w) (hw : w ∈ off B z) :
      cond M.joint {y} A w = cond M.joint {y} A z := by
    have hw' : ∀ i ∉ B, w i = z i := by simpa only [off,mem_filter,mem_univ,true_and] using hw
    apply cond_congr
    intro i hi
    exact hw' i (by
      rcases mem_union.mp hi with hi | hi
      · simpa only [mem_singleton.mp hi] using yb
      · exact disjoint_left.mp ab hi)
  have normB (z : ∀ i, Fin (card i)) :
      ∑ w ∈ off B z, cond M.joint B {t} w = 1 := by
    have s := sumMargSet (P := M.joint) (B := B) (A := {t}) (by simpa using tb) z
    have eq (w) (hw : w ∈ off B z) : marg M.joint {t} w = marg M.joint {t} z := by
      have hw' : ∀ i ∉ B, w i = z i := by simpa only [off,mem_filter,mem_univ,true_and] using hw
      apply marg_congr
      intro i hi
      exact hw' i (by simpa only [mem_singleton.mp hi] using tb)
    simp only [cond]
    rw [sum_congr rfl (fun w hw => by rw [eq w hw]), ← sum_div,
      s, div_self (massPos M _ _)]
  calc
    _ = ∑ z ∈ off A x, cond M.joint A {t} z * cond M.joint {y} A z := by
      refine sum_congr rfl fun z _ => ?_
      rw [sum_congr rfl (fun w hw => by rw [constA z w hw, constY z w hw])]
      simp only [← mul_assoc, ← sum_mul, ← mul_sum, normB, mul_one]
    _ = _ := by
      have hq : Binding (![{t}, {y}, A] : Fin 3 → Finset (Fin n)) t y := by
        refine ⟨rfl,rfl,?_⟩
        intro i j ij
        have yt : y ≠ t := ty.symm
        rcases (show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) i with rfl | rfl | rfl <;>
          rcases (show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) j with rfl | rfl | rfl <;>
          simp_all
      have e := S14.eval_score hq M.joint x
      have eqA : (![{t}, {y}, A] : Fin 3 → Finset (Fin n)) 2 = A := rfl
      rw [eqA] at e
      exact e.symm

-- Removing a variable from B can change only its weight and the outcome factor.
theorem deleteB22 (hg : Acyclic G) (M : Model G (fun i => Fin (card i)))
    (ha : v ∉ A) (hb : v ∉ B) (vt : v ≠ t) (vy : v ≠ y) (tb : t ∉ B)
    (hd : DSep G {y} {v} (insert t (A ∪ B)) ∨
      DSep G {t} {v} B ∧ DSep G (insert t A) {v} B)
    (x : ∀ i, Fin (card i)) :
    value22 M.joint t y A (insert v B) x = value22 M.joint t y A B x := by
  have vt' : v ∉ ({t} : Finset (Fin n)) := by simpa using vt
  have vy' : v ∉ ({y} : Finset (Fin n)) := by simpa using vy
  have vs : v ∉ insert t (A ∪ B) := by simp [vt,ha,hb]
  unfold value22
  rw [union_insert,sum_off_insert (by simp [ha,hb] : v ∉ A ∪ B)]
  refine sum_congr rfl fun z _ => ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  let w := Function.update z t r
  have e (a : Fin (card v)) : Function.update (Function.update z v a) t r =
      Function.update w v a := Function.update_comm vt _ _ _
  simp only [e, S23.Nine.const_cond M.joint ha vt',
    S23.Nine.const_cond M.joint vt' ha,insert_comm t v]
  rcases hd with d | ⟨d,e'⟩
  · have eq (q : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v (insert t (A ∪ B))) q =
          cond M.joint {y} (insert t (A ∪ B)) q := by
      exact markov hg M d q
    simp only [eq, S23.Nine.const_cond M.joint vy' vs]
    have rearrange (a b c d : ℝ) : a * (b * (c * d)) = a * (b * (c * d)) := rfl
    simp only [← mul_sum, ← sum_mul, S23.Nine.sum_cond_added M.joint B {t} hb vt']
    rfl
  · have first (q : ∀ i, Fin (card i)) :
        cond M.joint {v} (B ∪ {t}) q = cond M.joint {v} B q := by
      rw [union_comm]
      exact markov hg M d.symm q
    have last (q : ∀ i, Fin (card i)) :
        cond M.joint {v} (insert t (A ∪ B)) q = cond M.joint {v} B q := by
      have eq : insert t A ∪ B = insert t (A ∪ B) := insert_union t A B
      rw [← eq]
      exact markov hg M e'.symm q
    have ec (a : Fin (card v)) :
        cond M.joint {v} (B ∪ {t}) (Function.update z v a) =
          cond M.joint {v} (insert t (A ∪ B)) (Function.update w v a) := by
      rw [first,last,← e,S23.Nine.const_cond M.joint (show t ∉ ({v} : Finset (Fin n)) by simpa using vt.symm) tb]
    simp only [S23.Nine.chain M B {t} v, ec,
      S23.Nine.const_cond M.joint hb vt']
    have p := S23.Nine.tot M {y} (insert t (A ∪ B)) (v := v) vy' vs w
    rw [← p,mul_sum,mul_sum,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

-- Every A-removal rule first removes v from P(t' | A,v).
theorem deleteA22 (hg : Acyclic G) (M : Model G (fun i => Fin (card i)))
    (ha : v ∉ A) (hb : v ∉ B) (vt : v ≠ t) (vy : v ≠ y) (ta : t ∉ A)
    (dt : DSep G {t} {v} A)
    (hd : DSep G B {v} (insert t A) ∨
      DSep G (insert t B) {v} A ∨ DSep G {y} {v} (insert t (A ∪ B)))
    (x : ∀ i, Fin (card i)) :
    value22 M.joint t y (insert v A) B x = value22 M.joint t y A B x := by
  have vt' : v ∉ ({t} : Finset (Fin n)) := by simpa using vt
  have vy' : v ∉ ({y} : Finset (Fin n)) := by simpa using vy
  have vs : v ∉ insert t (A ∪ B) := by simp [vt,ha,hb]
  have prior (q : ∀ i, Fin (card i)) :
      cond M.joint {t} (insert v A) q = cond M.joint {t} A q :=
    markov hg M dt q
  unfold value22
  rw [insert_union,sum_off_insert (by simp [ha,hb] : v ∉ A ∪ B)]
  refine sum_congr rfl fun z _ => ?_
  simp only [prior,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  let w := Function.update z t r
  have e (a : Fin (card v)) : Function.update (Function.update z v a) t r =
      Function.update w v a := Function.update_comm vt _ _ _
  simp only [e, S23.Nine.const_cond M.joint hb vt',
    S23.Nine.const_cond M.joint vt' ha,insert_comm t v]
  by_cases dy : DSep G {y} {v} (insert t (A ∪ B))
  · have eq (q : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v (insert t (A ∪ B))) q =
          cond M.joint {y} (insert t (A ∪ B)) q := markov hg M dy q
    simp only [eq,S23.Nine.const_cond M.joint vy' vs,
      ← sum_mul,S23.Nine.sum_cond_added M.joint A {t} ha vt']
    rfl
  · have first (q : ∀ i, Fin (card i)) :
        cond M.joint {v} (A ∪ {t}) q = cond M.joint {v} A q := by
      rw [union_comm]
      exact markov hg M dt.symm q
    have last (q : ∀ i, Fin (card i)) :
        cond M.joint {v} (insert t (A ∪ B)) q = cond M.joint {v} A q := by
      rcases hd with d | d | d
      · have eq : B ∪ insert t A = insert t (A ∪ B) := by ext; simp; tauto
        rw [← eq,markov hg M d.symm q,← singleton_union,← union_comm A {t},first]
      · have eq : insert t B ∪ A = insert t (A ∪ B) := by ext; simp; tauto
        rw [← eq]
        exact markov hg M d.symm q
      · exact (dy d).elim
    have ec (a : Fin (card v)) :
        cond M.joint {v} (A ∪ {t}) (Function.update z v a) =
          cond M.joint {v} (insert t (A ∪ B)) (Function.update w v a) := by
      rw [first,last,← e,S23.Nine.const_cond M.joint (show t ∉ ({v} : Finset (Fin n)) by simpa using vt.symm) ta]
    simp only [S23.Nine.chain M A {t} v, ec,
      S23.Nine.const_cond M.joint ha vt']
    have p := S23.Nine.tot M {y} (insert t (A ∪ B)) (v := v) vy' vs w
    rw [← p,mul_sum,mul_sum,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

end SetReduction

section NecessityBranches
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {R : Fin 4 → Finset (Fin n)}

theorem regroup_identity22 (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := S23.regroup_id R

theorem necessary_when_W1 (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hw : W_1.HoldsSets G R) : H n G R := by
  have facts := S23.Nine.apart hr
  have ds : DSep G {y} {t} (R 2 ∪ R 3) ∨ DSep G {t} (R 3) (R 2) := by
    simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using hw
  apply GraphCond.Pruned.base
  refine Or.inr (Or.inl ⟨hw,?_⟩)
  rw [regroup_identity22]
  apply S23.Nine.necessary n G hg R t y hr
  intro card M x
  rw [S23.Nine.eval_score hr, ← step1_value hg M facts.1
    (by simp [facts.2.1,facts.2.2.1]) ds x, ← eval_value22 hr, hv card M x]

theorem necessary_when_W2 (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hw : W_2.HoldsSets G R) : H n G R := by
  have ds : DSep G {t} (R 2) ∅ := by
    simpa [W_2,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using hw
  apply GraphCond.Pruned.base
  refine Or.inr (Or.inr (Or.inl ⟨hw,?_⟩))
  rw [regroup_identity22]
  apply S23.necessary n G hg R t y hr
  intro card M x
  rw [S23.eval_value hr, ← step2_value hg M ds x, ← eval_value22 hr, hv card M x]

theorem necessary_when_W3 (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hw : W_3.HoldsSets G R) : H n G R := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := S23.Nine.apart hr
  have ds : DSep G {y} (R 3) (insert t (R 2)) := by
    simpa [W_3,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome,
      union_comm _ {t},singleton_union] using hw
  let Q : Fin 3 → Finset (Fin n) := ![{t}, {y}, R 2]
  have eqQ : regroup ![[0], [1], [2]] R = Q := by
    funext i
    rcases (show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) i with rfl | rfl | rfl <;>
      simp [regroup,roleUnion,Q,hr.treatment,hr.outcome]
  have hq : Binding Q t y := by
    refine ⟨rfl,rfl,?_⟩
    intro i j ij
    have yt : y ≠ t := ty.symm
    rcases (show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) i with rfl | rfl | rfl <;>
      rcases (show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) j with rfl | rfl | rfl <;>
      simp_all [Q]
  apply GraphCond.Pruned.base
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hw,?_⟩)))
  rw [eqQ]
  apply S14.necessary n G hg Q t y hq
  intro card M x
  rw [← step3_value hg M ty ta tb ya yb ab ds x, ← eval_value22 hr, hv card M x]

end NecessityBranches

section RemovalInduction
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {R : Fin 4 → Finset (Fin n)}

theorem leftRule22 (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
    (DSep G (R 3) {v} (insert t (R 2 \ {v})) ∧ DSep G {t} {v} (R 2 \ {v})) ∨
    (DSep G {t} {v} (R 2 \ {v}) ∧ DSep G (insert t (R 3)) {v} (R 2 \ {v})) ∨
    (DSep G {t} {v} (R 2 \ {v}) ∧
      DSep G {y} {v} (insert t ((R 2 \ {v}) ∪ R 3))) := by
  have h0 : isolateRole R 0 v 0 = {t} := (S23.Nine.removed hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (S23.Nine.removed hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = R 3 := by
    change Function.update R 2 (R 2 \ {v}) 3 = _
    rw [Function.update_of_ne (by decide)]
  have h4 : isolateRole R 0 v 4 = {v} := Fin.snoc_last _ _
  simp [D,Crit.HoldsSets,Mut.graphSets,roleUnion,h0,h1,h2,h3,h4]

theorem rightRule22 (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
    DSep G {y} {v} (insert t (R 2 ∪ (R 3 \ {v}))) ∨
    (DSep G {t} {v} (R 3 \ {v}) ∧ DSep G (insert t (R 2)) {v} (R 3 \ {v})) := by
  have h0 : isolateRole R 1 v 0 = {t} := (S23.Nine.removed hr 1 v).treatment
  have h1 : isolateRole R 1 v 1 = {y} := (S23.Nine.removed hr 1 v).outcome
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := Fin.snoc_last _ _
  simp [D,Crit.HoldsSets,Mut.graphSets,roleUnion,h0,h1,h2,h3,h4]

theorem removal_preserves22 (hg : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hin : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_value22 hr, eval_value22 (S23.Nine.removed hr i v)]
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := S23.Nine.apart hr
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hin
    change value22 _ _ _ _ _ _ =
      value22 _ _ _ (Function.update R 2 (R 2 \ {v}) 2)
        (Function.update R 2 (R 2 \ {v}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have rule := (leftRule22 G hr v).mp hd
    have dt : DSep G {t} {v} (R 2 \ {v}) := by tauto
    have ds : DSep G (R 3) {v} (insert t (R 2 \ {v})) ∨
        DSep G (insert t (R 3)) {v} (R 2 \ {v}) ∨
        DSep G {y} {v} (insert t ((R 2 \ {v}) ∪ R 3)) := by tauto
    have eq := deleteA22 hg M (by simp : v ∉ R 2 \ {v})
      (disjoint_left.mp ab hin) (ne_of_mem_of_not_mem hin ta)
      (ne_of_mem_of_not_mem hin ya) (by simp [ta]) dt ds x
    rwa [← erase_eq,insert_erase hin,erase_eq] at eq
  · change v ∈ R 3 at hin
    change value22 _ _ _ _ _ _ =
      value22 _ _ _ (Function.update R 3 (R 3 \ {v}) 2)
        (Function.update R 3 (R 3 \ {v}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have eq := deleteB22 hg M (disjoint_left.mp ab.symm hin)
      (by simp : v ∉ R 3 \ {v}) (ne_of_mem_of_not_mem hin tb)
      (ne_of_mem_of_not_mem hin yb) (by simp [tb]) ((rightRule22 G hr v).mp hd) x
    rwa [← erase_eq,insert_erase hin,erase_eq] at eq

theorem removal_valid22 (hg : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hin : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) :
    SetFormula.ValidAll G (F.bindSets R) t y ↔
      SetFormula.ValidAll G (F.bindSets (remove R i v)) t y := by
  constructor <;> intro hv card M x
  · rw [← removal_preserves22 hg hr i v hin hd, hv card M x]
  · rw [removal_preserves22 hg hr i v hin hd, hv card M x]

def Reduced22 (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) : Prop :=
  ∀ (i : Fin 2) (v : Fin n), v ∈ R i.succ.succ →
    ¬ (D i).HoldsSets G (isolateRole R i v)

-- Induction reduces necessity to a binding for which no D-removal applies.
theorem reduce_valid22 (hg : Acyclic G) (P : (Fin 4 → Finset (Fin n)) → Prop)
    (base : ∀ Q : Fin 4 → Finset (Fin n), Binding Q t y →
      SetFormula.ValidAll G (F.bindSets Q) t y → Reduced22 G Q → P Q)
    (step : ∀ Q : Fin 4 → Finset (Fin n), Binding Q t y →
      ∀ (i : Fin 2) (v : Fin n), v ∈ Q i.succ.succ →
        (D i).HoldsSets G (isolateRole Q i v) → P (remove Q i v) → P Q)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) : P R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply step R hr i v hin hd
      exact ih _ ((S23.Nine.size_remove i v hin).trans_eq hm)
        (S23.Nine.removed hr i v) ((removal_valid22 hg hr i v hin hd).mp hv) rfl
    · apply base R hr hv
      intro i v hin hd
      exact rem ⟨i,v,hin,hd⟩

end RemovalInduction

-- The remaining graph-theoretic implication is explicitly isolated here.
theorem necessary_of_reduced22
    (core : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Reduced22 G R →
      ¬ W_1.HoldsSets G R → ¬ W_2.HoldsSets G R → ¬ W_3.HoldsSets G R → H n G R) :
    Formula.SetNecessary F H := by
  intro n G hg R t y hr hv
  refine reduce_valid22 hg (H n G) ?_ ?_ hr hv
  · intro Q hq valid red
    by_cases w1 : W_1.HoldsSets G Q
    · exact necessary_when_W1 hg hq valid w1
    by_cases w2 : W_2.HoldsSets G Q
    · exact necessary_when_W2 hg hq valid w2
    by_cases w3 : W_3.HoldsSets G Q
    · exact necessary_when_W3 hg hq valid w3
    exact core n G hg Q t y hq valid red w1 w2 w3
  · intro Q hq i v hin hd ih
    exact GraphCond.Pruned.step Q i v hin hd ih

/-- In the reduced case with no removal and no first three steps,
validity must force the direct criterion or the two-part intervention step. -/
def RemainingGraph22 : Prop :=
  ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
    ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Reduced22 G R →
      ¬ W_1.HoldsSets G R → ¬ W_2.HoldsSets G R → ¬ W_3.HoldsSets G R →
      C.HoldsSets G R ∨
        GraphCond.viaTwo 1 1 W_4 ![[0], [1], [2], [3], [5], [3, 4, 5]] H_4 n G R

theorem necessary_of_remainingGraph22 (remaining : RemainingGraph22) :
    Formula.SetNecessary F H := by
  apply necessary_of_reduced22
  intro n G hg R t y hr hv red w1 w2 w3
  apply GraphCond.Pruned.base
  rcases remaining n G hg R t y hr hv red w1 w2 w3 with c | step
  · exact Or.inl c
  · exact Or.inr (Or.inr (Or.inr (Or.inr step)))

section CostWitness22
open S23.Nine
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}

noncomputable def valueOff22 {card : Fin n → ℕ}
    (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond P A {t} z * (cond P B {t} z *
    ∑ w ∈ off {t} z, cond P {t} A w * cond P {y} (insert t (A ∪ B)) w)

theorem valueOff22_eq {card : Fin n → ℕ} (P : (∀ i, Fin (card i)) → ℝ)
    (x : ∀ i, Fin (card i)) :
    valueOff22 P t y A B x = value22 P t y A B x := by
  simp only [valueOff22,value22,S23.oneSum]

def ValidOn22 (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  ∀ (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)),
    valueOff22 M.joint t y A B x = M.effect t y x

theorem validOn22_of_binding {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (IdTheory.Discovered.Shape22.F.bindSets R) t y) :
    ValidOn22 G t y (R 2) (R 3) := by
  intro card M x
  rw [valueOff22_eq,← eval_value22 hr,hv card M x]

theorem cost_bound22 (hv : ValidOn22 G t y A B) (f : Fee n)
    (hloc : ∀ i x x', (∀ j ∈ G i, x j = x' j) → f i x = f i x')
    (hd : ∀ i x, f i x 0 = 0)
    (z : State n) (ha : Best f A {t} z) (hb : Best f B {t} z)
    (w : State n) (hw : w ∈ off {t} z)
    (ht : Best f {t} A w) (hy : Best f {y} (insert t (A ∪ B)) w)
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
  rw [← hv (fun _ => 6) M z,valueOff22] at u
  have nn (X Z) (w : State n) : 0 ≤ cond M.joint X Z w :=
    (div_pos (positive_margin M _ _) (positive_margin M _ _)).le
  let g (a : State n) := cond M.joint {t} A a * cond M.joint {y} (insert t (A ∪ B)) a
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

theorem ValidOn22.sub (h : ValidOn22 G t y A B) {J : Graph (Fin n)} (sub : J.Sub G) :
    ValidOn22 J t y A B := fun card M x => h card (M.lift sub) x

theorem value22_trivial_sets {card : Fin n → ℕ} (hg : Acyclic G)
    (hA : ∀ i ∈ A ∪ B, card i = 1)
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i))
    (ty : t ≠ y) :
    valueOff22 M.joint t y A B x = marg M.joint {y} x := by
  have same (i : Fin n) (hi : i ∈ A ∪ B) (u v : Fin (card i)) : u = v :=
    (show Subsingleton (Fin (card i)) by rw [hA i hi]; infer_instance).elim _ _
  have he (S D : Finset (Fin n)) (hd : D ⊆ A ∪ B) (w : ∀ i, Fin (card i)) :
      marg M.joint (S ∪ D) w = marg M.joint S w := by
    unfold marg
    apply sum_congr _ (fun _ _ => rfl)
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_union,or_imp,forall_and]
    exact and_iff_left (fun i hi => same i (hd hi) _ _)
  have norm (w : ∀ i, Fin (card i)) : marg M.joint ∅ w = 1 := by
    rw [marg_empty,← M.doJoint_empty w,M.sum_doJoint hg]
  have prior (w : ∀ i, Fin (card i)) :
      cond M.joint {t} A w = cond M.joint {t} ∅ w := by
    simp only [cond,he {t} A subset_union_left w,union_empty]
    have e := he ∅ A subset_union_left w
    simp only [empty_union] at e
    rw [e]
  have outcome (w : ∀ i, Fin (card i)) :
      cond M.joint {y} (insert t (A ∪ B)) w = cond M.joint {y} {t} w := by
    have e : {y} ∪ insert t (A ∪ B) = ({y} ∪ {t}) ∪ (A ∪ B) := by
      ext; simp; tauto
    rw [cond,e,he _ _ Subset.rfl,← singleton_union,he _ _ Subset.rfl]
    rfl
  have off_eq : off (A ∪ B) x = {x} := by
    ext z
    simp only [off,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro h
      funext i
      by_cases hi : i ∈ A ∪ B
      · exact same i hi _ _
      exact h i hi
    · rintro rfl i _
      rfl
  have one (D : Finset (Fin n)) (hd : D ⊆ A ∪ B) : cond M.joint D {t} x = 1 := by
    rw [cond,union_comm D {t},he {t} D hd,div_self (massPos M _ _)]
  rw [valueOff22,off_eq,sum_singleton,one A subset_union_left,one B subset_union_right,
    one_mul,one_mul]
  simp only [prior,outcome,S23.oneSum]
  have e := (sum_congr rfl fun _ _ => mul_comm _ _).trans
    (tot M {y} ∅ (v := t) (by simp [ty]) (notMem_empty _) x)
  simp only [insert_empty_eq] at e
  rw [e,cond,union_empty,norm,div_one]

theorem no_directed_path_avoiding_sets22 (hG : Acyclic G) (hty : t ≠ y) (hta : t ∉ A ∪ B) (hya : y ∉ A ∪ B)
    (hv : ValidOn22 G t y A B) :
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
  rw [value22_trivial_sets hH W.oneCard M _ hty] at hvalid0 hvalid1
  have e : marg M.joint {y} z = marg M.joint {y} (x 1) :=
    marg_congr _ _ (by simpa using hzy)
  change _ = M.effect t y z at hvalid0
  change _ = M.effect t y (x 1) at hvalid1

  linarith

end CostWitness22

section FurtherObstructions22
open S23.Nine
variable {n : ℕ} {G : Graph (Fin n)} {t y u : Fin n}
    {A B S : Finset (Fin n)}

/- The inner treatment is conditioned on A. A zero-cost configuration
   for it must therefore agree with the chosen values on the whole of A.
   Unlike the Shape23 witness, this excludes only B at the other end. -/
theorem obstruction22 (ty : t ≠ y) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (ab : Disjoint A B) (hv : ValidOn22 G t y A B) (hs : S = insert t (A ∪ B))
    (bad : Last G S y t ∨
      (Live G S y u ∧ Touch G S u t ∧ ∃ a ∈ B, Touch G S u a)) : False := by
  classical
  have ts : t ∈ S := by simp [hs]
  have ys : y ∉ S := by simp [hs,ty.symm,hy]
  let wa : State n := fun i => if i = t then 4 else 1
  let wb : State n := fun i => if i ∈ insert t A then 1 else 2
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
  refine cost_bound22 hv f loc (fun i x => ite_eq_left (Or.inl rfl)) z
    (best A subset_union_left) (best B subset_union_right) wy
    (by simp [off,z]; intro i hi; rw [Function.update_of_ne hi])
    ⟨wb,?_,fun x _ => zb.le.trans (Nat.zero_le _)⟩
    ⟨wy,fun _ _ => rfl,?_⟩ ?_
  · intro i hi
    have his : i ∈ S := by
      rcases mem_union.mp hi with h | h
      · exact (mem_singleton.mp h).symm ▸ ts
      · rw [hs]; exact mem_insert_of_mem (mem_union_left _ h)
    have hit : i ∈ insert t A := by simpa only [singleton_union] using hi
    simp only [wb,wy,ite_eq_left hit,ite_eq_left his]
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
    let Fits (z : State n) (i : Fin n) := fits i x z (x i)
    have any (i) (hi : i ∈ ancestors G S) :
        Fits wa i ∨ Fits wb i ∨ (i ≠ u ∨ Last G S y t) ∧ Fits wy i := (ok i).resolve_left (nz i hi)
    have prop (i) (hi : i ∈ ancestors G S) (j) (hj : j ∈ insert i (G i))
        (nj : j ∉ S) (jt : j ≠ t) :
        (Fits wa i ↔ x j = 1) ∧ (Fits wb i ↔ x j = 2) := by
      have rd (z) (e : Fits z i) : x j = z j := by
        rcases mem_insert.mp hj with rfl|h
        · exact e.1
        exact e.2 j h
      have e1 (e : Fits wa i) : x j = 1 := (rd wa e).trans (ite_eq_right jt)
      have e2 (e : Fits wb i) : x j = 2 := by
        apply (rd wb e).trans
        apply ite_eq_right
        intro h
        apply nj
        rcases mem_insert.mp h with he | he
        · exact he.symm ▸ ts
        · rw [hs]; exact mem_insert_of_mem (mem_union_left _ he)
      have e3 (e : Fits wy i) : x j = 3 := (rd wy e).trans (ite_eq_right nj)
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
        (e : ∀ i ∈ ancestors G S, ∀ j ∈ insert i (G i), j ∉ S → j ≠ t → (Fits z i ↔ x j = r)) :
        Shut G S (fun i => Link G S u i ∧ Fits z i) := by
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
      have as' : a ∈ S := by rw [hs]; exact mem_insert_of_mem (mem_union_right _ ha)
      rw [x1 a as',show wb a = 2 from ite_eq_right (by
        simp only [mem_insert,not_or]
        exact ⟨ne_of_mem_of_not_mem (mem_union_right _ ha) ht,
          disjoint_left.mp ab.symm ha⟩)] at h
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

theorem no_common_source22 (hG : Acyclic G) (hty : t ≠ y)
    (hv : ValidOn22 G t y A B) (s : Fin n) :
    let H := under G {t}
    ¬ (s ∈ ancestors H {t} ∧ s ∈ ancestors H A ∧ s ∈ ancestors H {y}) := by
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
  have hT : (7 / 8 : ℝ) < cond M.joint {t} A (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (W.obsMass 1) (W.obsMass 0) (fun h => hda (h a haA))
  have hY : (7 / 8 : ℝ) < cond M.joint {y} (insert t (A ∪ B)) (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (W.obsMass 1) (W.obsMass 0) (fun h => hdt (h t (by simp)))
  have nn (X D : Finset (Fin n)) (w : ∀ i, Fin (card i)) : 0 ≤ cond M.joint X D w :=
    div_nonneg (sum_nonneg fun v _ => hf v) (sum_nonneg fun v _ => hf v)
  have hinner : (7/8 : ℝ) * (7/8) ≤
      ∑ w ∈ off {t} (x 1), cond M.joint {t} A w *
        cond M.joint {y} (insert t (A ∪ B)) w :=
    (mul_le_mul hT.le hY.le (by norm_num) (nn _ _ _)).trans
      (single_le_sum (fun w _ => mul_nonneg (nn _ _ w) (nn _ _ w)) (by simp [off]))
  have hformula : (9 / 16 : ℝ) < valueOff22 M.joint t y A B (x 1) := by
    unfold valueOff22
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (a := x 1) (f := fun w =>
      cond M.joint A {t} w * (cond M.joint B {t} w *
        ∑ z ∈ off {t} w, cond M.joint {t} A z * cond M.joint {y} (insert t (A ∪ B)) z))
      (fun w _ => mul_nonneg (nn _ _ w) (mul_nonneg (nn _ _ w)
        (sum_nonneg fun z _ => mul_nonneg (nn _ _ z) (nn _ _ z)))) (by simp [off]))
    apply lt_of_lt_of_le (by norm_num : (9/16 : ℝ) < 7/8 * (7/8 * ((7/8) * (7/8))))
    exact mul_le_mul (hX A).le (mul_le_mul (hX B).le hinner (by norm_num) (nn _ _ _))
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

/- If the common source is not an ancestor of A, the four conditionals
   can instead be forced to stay large while the effect tends to zero. -/
theorem no_common_source_B22 (ty : t ≠ y) (ht : t ∉ A ∪ B)
    (hv : ValidOn22 G t y A B) (s : Fin n)
    (hts : s ∈ ancestors (under G {t}) {t})
    (hbs : s ∈ ancestors (under G {t}) B)
    (hys : s ∈ ancestors (under G {t}) {y})
    (nsa : s ∉ ancestors (under G {t}) A) : False := by
  classical
  let J := under G {t}
  change s ∉ ancestors J A at nsa
  have sub : J.Sub G := sub_under G {t}
  have na (i : Fin n) (p : Reach J s i) : i ∉ ancestors J A := by
    intro hi
    obtain ⟨a,ha,q⟩ := (mem_ancestors_iff_reaches J A i).mp hi
    exact nsa ((mem_ancestors_iff_reaches J A s).mpr
      ⟨a,ha,p.trans q⟩)
  have nta := na t ((mem_ancestors_singleton_iff J s t).mp hts)
  obtain ⟨b,hb,pb⟩ := (mem_ancestors_iff_reaches J B s).mp hbs
  let wa : State n := fun _ => 1
  let wb : State n := fun i => if i ∈ ancestors J A then 1 else 2
  let wy : State n := fun i => if i = t then 2 else 1
  let fits (i : Fin n) (x z : State n) (r : Fin 6) :=
    r = z i ∧ ∀ j ∈ G i, x j = z j
  let good (i : Fin n) (x : State n) (r : Fin 6) :=
    r = 0 ∨ (i ≠ s ∧ fits i x wa r) ∨ fits i x wb r ∨ (i ≠ s ∧ fits i x wy r)
  let f : Fee n := fun i x r => if good i x r then 0 else 1
  have zr (i x) : f i x (x i) = 0 ↔ good i x (x i) := by simp [f]
  have loc (i) (x x' : State n) (h : ∀ j ∈ G i, x j = x' j) : f i x = f i x' := by
    funext r
    have e (z : State n) : fits i x z r = fits i x' z r := by
      unfold fits
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h j hj])
    simp only [f,good,e]
  have noS (x : State n) (h : good s x (x s)) (xs : x s = 1) : False := by
    rcases h with h | h | h | h
    · rw [xs] at h; contradiction
    · exact h.1 rfl
    · have e := xs.symm.trans h.1
      simp only [wb,ite_eq_right nsa] at e
      contradiction
    · exact h.1 rfl
  have back (x : State n) (i) (h : good i x (x i)) (xi : x i = 1)
      (j) (hj : j ∈ J i) : x j = 1 := by
    have jg := (mem_sdiff.mp hj).1
    have jt : j ≠ t := by simpa using (mem_sdiff.mp hj).2
    rcases h with h | h | h | h
    · rw [xi] at h; contradiction
    · exact h.2.2 j jg
    · have ia : i ∈ ancestors J A := by
        by_contra ni
        have e := xi.symm.trans h.1
        simp only [wb,ite_eq_right ni] at e
        contradiction
      rw [h.2 j jg]
      exact ite_eq_left (ancestors_parent_closed J A ia hj)
    · exact (h.2.2 j jg).trans (ite_eq_right jt)
  have forced (v : Fin n) (hv : s ∈ ancestors J {v}) (x : State n)
      (xv : x v = 1) (ok : ∀ i, good i x (x i)) : False := by
    have all : ∀ i ∈ ancestors J {v}, x i = 1 :=
      back_prop J {v} (fun i => x i = 1)
        (fun i hi => (mem_singleton.mp hi).symm ▸ xv)
        (fun i hi j hj => back x i (ok i) hi j hj)
    exact noS x (ok s) (all s hv)
  have min_one (x : State n) (h : (∀ i, good i x (x i)) → False) :
      1 ≤ total f x := by
    obtain ⟨i,hi⟩ := not_forall.mp h
    have le := single_le_sum (s := univ) (f := fun j => f j x (x j))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact le_trans (by simp [f,hi]) le
  have max_one (x : State n) (h : ∀ i, i ≠ s → good i x (x i)) :
      total f x ≤ 1 := by
    unfold total
    rw [sum_eq_single_of_mem s (mem_univ s) (fun i _ hi => (zr i x).mpr (h i hi))]
    unfold f
    split <;> decide
  have wa_one : total f wa ≤ 1 :=
    max_one wa (fun i hi => .inr (.inl ⟨hi,rfl,fun _ _ => rfl⟩))
  have wy_one : total f wy ≤ 1 :=
    max_one wy (fun i hi => .inr (.inr (.inr ⟨hi,rfl,fun _ _ => rfl⟩)))
  have wb_zero : total f wb = 0 :=
    sum_eq_zero fun i _ => (zr i wb).mpr (.inr (.inr (.inl ⟨rfl,fun _ _ => rfl⟩)))
  have best (D : Finset (Fin n)) : Best f D {t} wa := by
    refine ⟨wa,fun _ _ => rfl,?_⟩
    intro x hx
    exact wa_one.trans (min_one x (forced t hts x (hx t (by simp))))
  refine cost_bound22 hv f loc (fun i x => ite_eq_left (.inl rfl)) wa
    (best A) (best B) wy ?_ ?_ ?_ ?_
  · simp only [off,mem_filter,mem_univ,true_and]
    intro i hi
    exact ite_eq_right (by simpa using hi)
  · refine ⟨wb,?_,?_⟩
    · intro i hi
      rcases mem_union.mp hi with h | h
      · obtain rfl := mem_singleton.mp h
        simp only [wb,wy,ite_eq_right nta,ite_true]
      · have ia := seed_mem_ancestors J A h
        have it := ne_of_mem_of_not_mem (mem_union_left B h) ht
        simp only [wb,wy,ite_eq_left ia,ite_eq_right it]
    · intro x _
      rw [wb_zero]
      exact Nat.zero_le _
  · refine ⟨wy,fun _ _ => rfl,?_⟩
    intro x hx
    have bt : b ≠ t := ne_of_mem_of_not_mem (mem_union_right A hb) ht
    have xb : x b = 1 := (hx b (mem_insert_of_mem (mem_union_right A hb))).trans (ite_eq_right bt)
    exact wy_one.trans (min_one x (forced b ((mem_ancestors_singleton_iff J s b).mpr pb) x xb))
  · intro x xt xy ok
    have all : ∀ i ∈ ancestors J {y}, i ≠ t ∧ x i = 1 := by
      apply back_prop
      · intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨ty.symm,xy⟩
      · intro i hi j hj
        refine ⟨by simpa using (mem_sdiff.mp hj).2,?_⟩
        exact back x i ((zr i x).mp (ok i hi.1)) hi.2 j hj
    have xs := all s hys
    exact noS x ((zr s x).mp (ok s xs.1)) xs.2

/-- A common source in G[under t] cannot feed t, y, and either summed role. -/
theorem no_common_source_sets22 (hG : Acyclic G) (ty : t ≠ y)
    (ht : t ∉ A ∪ B) (hv : ValidOn22 G t y A B) (s : Fin n) :
    ¬ (s ∈ ancestors (under G {t}) {t} ∧
      s ∈ ancestors (under G {t}) (A ∪ B) ∧
      s ∈ ancestors (under G {t}) {y}) := by
  classical
  rintro ⟨st,sab,sy⟩
  by_cases sa : s ∈ ancestors (under G {t}) A
  · exact no_common_source22 hG ty hv s ⟨st,sa,sy⟩
  · obtain ⟨b,hb,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp sab
    rcases mem_union.mp hb with ha | hb
    · exact sa ((mem_ancestors_iff_reaches _ _ _).mpr ⟨b,ha,p⟩)
    · exact no_common_source_B22 ty ht hv s st
        ((mem_ancestors_iff_reaches _ _ _).mpr ⟨b,hb,p⟩) sy sa

/-- A family witnessing residual dependence on t can only meet the A side
    of the boundary; meeting the B side would give the forbidden witness. -/
theorem component22 (ty : t ≠ y) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (ab : Disjoint A B) (hv : ValidOn22 G t y A B)
    (hn : ¬ DSep G {y} {t} (A ∪ B)) :
    let S := insert t (A ∪ B)
    ∃ u, Live G S y u ∧ Touch G S u t ∧
      (∃ a ∈ insert t A, Link G S u a) ∧
      ∀ b ∈ B, ¬ Touch G S u b := by
  classical
  dsimp only
  let S := insert t (A ∪ B)
  have ts : t ∈ S := mem_insert_self _ _
  have ys : y ∉ S := by simp [S,ty.symm,hy]
  have d : ¬ DSep G {y} {t} (S \ {t}) := by
    rwa [← erase_eq,erase_insert ht]
  rcases covered ys ts d with last | ⟨u,l,touch⟩
  · exact (obstruction22 (u := t) ty ht hy ab hv rfl (.inl last)).elim
  have no (b) (hb : b ∈ B) (p : Touch G S u b) : False :=
    obstruction22 ty ht hy ab hv rfl (.inr ⟨l,touch,b,hb,p⟩)
  have first : ∀ i ∈ ancestors G S, ∃ a ∈ S, Link G S i a := by
    apply back_prop
    · exact fun i hi => ⟨i,hi,fun _ _ h => h⟩
    · rintro i ⟨a,ha,ia⟩ j hj
      by_cases h : j ∈ S
      · exact ⟨j,h,fun _ _ k => k⟩
      have ai := ia.symm.mem (seed_mem_ancestors _ _ ha)
      exact ⟨a,ha,fun P cl p => ia P cl ((cl _ ai _ hj h).mp p)⟩
  obtain ⟨a,ha,p⟩ := first u l.1
  have atA : a ∈ insert t A := by
    rcases mem_insert.mp ha with h | h
    · exact mem_insert.mpr (.inl h)
    · rcases mem_union.mp h with h | h
      · exact mem_insert_of_mem h
      · exact (no a h ⟨a,p,mem_insert_self _ _⟩).elim
  exact ⟨u,l,touch,⟨a,atA,p⟩,no⟩

/-- When t is a root, the residual outcome family must be linked to A. -/
theorem root_component22 (ty : t ≠ y) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (ab : Disjoint A B) (hv : ValidOn22 G t y A B) (root : G t = ∅)
    (hn : ¬ DSep G {y} {t} (A ∪ B)) :
    let S := insert t (A ∪ B)
    ∃ u, Live G S y u ∧ Touch G S u t ∧
      (∃ a ∈ A, Link G S u a) ∧ ∀ b ∈ B, ¬ Touch G S u b := by
  classical
  dsimp only
  let S := insert t (A ∪ B)
  obtain ⟨u,l,touch,⟨a,ha,p⟩,no⟩ := component22 ty ht hy ab hv hn
  have ne : a ≠ t := by
    intro he
    subst a
    have cl : Shut G S (· = t) := by
      intro c _ j hj nj
      exact iff_of_false (fun e => nj (e.symm ▸ mem_insert_self t (A ∪ B)))
        (by rintro rfl; simp [root] at hj)
    have ut : u = t := p.symm _ cl rfl
    exact outside (by simp [S,ty.symm,hy] : y ∉ S) l.2 (ut.symm ▸ mem_insert_self t (A ∪ B))
  exact ⟨u,l,touch,⟨a,(mem_insert.mp ha).resolve_left ne,p⟩,no⟩

/-- In a reduced binding each B-variable has an outcome witness. Its
    outcome family cannot also touch the treatment. -/
theorem coverB22 {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced22 G R) (b : Fin n) (hb : b ∈ R 3) :
    let S := insert t (R 2 ∪ R 3)
    Last G S y b ∨ ∃ u, Live G S y u ∧ Touch G S u b ∧ ¬ Touch G S u t := by
  classical
  dsimp only
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ht : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
  have hy : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  have bt := ne_of_mem_of_not_mem hb tb
  have ba := disjoint_left.mp ab.symm hb
  have nh : ¬ DSep G {y} {b} (insert t (R 2 ∪ (R 3 \ {b}))) := by
    intro d
    exact red 1 b hb ((rightRule22 G hr b).mpr (.inl d))
  let S := insert t (R 2 ∪ R 3)
  have eq : S \ {b} = insert t (R 2 ∪ (R 3 \ {b})) := by
    ext i
    by_cases e : i = b
    · simp [e,S,bt,ba]
    · simp [S,e]
  have ys : y ∉ S := by simp [S,ty.symm,hy]
  have bs : b ∈ S := mem_insert_of_mem (mem_union_right _ hb)
  have nc : ¬ DSep G {y} {b} (S \ {b}) := by rwa [eq]
  rcases covered ys bs nc with h | ⟨u,l,touch⟩
  · exact .inl h
  · refine .inr ⟨u,l,touch,?_⟩
    intro tt
    exact obstruction22 ty ht hy ab (validOn22_of_binding hr hv) rfl
      (.inr ⟨l,tt,b,hb,touch⟩)

/-- The analogous witness for A is needed only when the treatment is
    independent of the particular A-variable given the remainder. -/
theorem coverA22 {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (red : Reduced22 G R) (a : Fin n) (ha : a ∈ R 2)
    (dt : DSep G {t} {a} (R 2 \ {a})) :
    let S := insert t (R 2 ∪ R 3)
    Last G S y a ∨ ∃ u, Live G S y u ∧ Touch G S u a := by
  classical
  dsimp only
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have at' := ne_of_mem_of_not_mem ha ta
  have ab' := disjoint_left.mp ab ha
  have nh : ¬ DSep G {y} {a} (insert t ((R 2 \ {a}) ∪ R 3)) := by
    intro d
    exact red 0 a ha ((leftRule22 G hr a).mpr (.inr (.inr ⟨dt,d⟩)))
  let S := insert t (R 2 ∪ R 3)
  have eq : S \ {a} = insert t ((R 2 \ {a}) ∪ R 3) := by
    ext i
    by_cases e : i = a
    · simp [e,S,at',ab']
    · simp [S,e]
  have ys : y ∉ S := by simp [S,ty.symm,ya,yb]
  have as' : a ∈ S := mem_insert_of_mem (mem_union_left _ ha)
  apply covered ys as'
  rwa [eq]

/-- A common source of t and y in G[under t] can reach the summed sets
    in G only along a path that passes through t. -/
theorem common_source_boundary22 (hG : Acyclic G) (ty : t ≠ y)
    (ht : t ∉ A ∪ B) (hv : ValidOn22 G t y A B) (s v : Fin n)
    (st : s ∈ ancestors (under G {t}) {t})
    (sy : s ∈ ancestors (under G {t}) {y})
    (hv' : v ∈ A ∪ B) (p : Reach G s v) : Reach G t v := by
  rcases reach_under_or_through {t} p with q | ⟨j,hj,_,q⟩
  · exact (no_common_source_sets22 hG ty ht hv s
      ⟨st,(mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv',q⟩,sy⟩).elim
  · rwa [mem_singleton.mp hj] at q

/- A second copy witness allows the treatment to cause part of A. The
   block D receives its only external inputs at t, and sends no arrows
   back outside. Switching that entire block after intervention keeps a
   large mass on the opposite outcome value. -/
theorem copy_partition_obstruction22 (hG : Acyclic G) (_ty : t ≠ y)
    (hv : ValidOn22 G t y A B) (D : Finset (Fin n)) (s a : Fin n)
    (td : t ∈ D) (sd : s ∉ D) (yd : y ∉ D) (ha : a ∈ A)
    (st : Reach G s t) (sa : Reach G s a) (sy : Reach G s y)
    (inside : ∀ i ∈ D, i ≠ t → G i ⊆ D)
    (outside : ∀ i ∉ D, Disjoint (G i) D) : False := by
  classical
  obtain ⟨W⟩ := copyWitness G s ∅ (notMem_empty _) (by simp)
  let card := W.card
  let M := W.model
  let x := W.x
  have hdt : x 0 t ≠ x 1 t := W.different t (notMem_empty _) st
  have hda : x 0 a ≠ x 1 a := W.different a (notMem_empty _) sa
  have hdy : x 0 y ≠ x 1 y := W.different y (notMem_empty _) sy
  have hf (w : ∀ i, Fin (card i)) : 0 ≤ M.joint w :=
    Finset.prod_nonneg fun i _ => (M.pos i w (w i)).le
  have hn : ∑ w, M.joint w = 1 := by
    rw [← M.doJoint_empty (x 0), M.sum_doJoint hG]
  have hX (U : Finset (Fin n)) : (7 / 8 : ℝ) < cond M.joint U {t} (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (W.obsMass 1) (W.obsMass 0) (fun h => hdt (h t (by simp)))
  have hT : (7 / 8 : ℝ) < cond M.joint {t} A (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (W.obsMass 1) (W.obsMass 0) (fun h => hda (h a ha))
  have hY : (7 / 8 : ℝ) < cond M.joint {y} (insert t (A ∪ B)) (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (W.obsMass 1) (W.obsMass 0) (fun h => hdt (h t (by simp)))
  have nn (X U : Finset (Fin n)) (w : ∀ i, Fin (card i)) : 0 ≤ cond M.joint X U w :=
    div_nonneg (sum_nonneg fun v _ => hf v) (sum_nonneg fun v _ => hf v)
  have hinner : (7/8 : ℝ) * (7/8) ≤
      ∑ w ∈ off {t} (x 1), cond M.joint {t} A w *
        cond M.joint {y} (insert t (A ∪ B)) w :=
    (mul_le_mul hT.le hY.le (by norm_num) (nn _ _ _)).trans
      (single_le_sum (fun w _ => mul_nonneg (nn _ _ w) (nn _ _ w)) (by simp [off]))
  have hformula : (9 / 16 : ℝ) < valueOff22 M.joint t y A B (x 1) := by
    unfold valueOff22
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (a := x 1) (f := fun w =>
      cond M.joint A {t} w * (cond M.joint B {t} w *
        ∑ z ∈ off {t} w, cond M.joint {t} A z * cond M.joint {y} (insert t (A ∪ B)) z))
      (fun w _ => mul_nonneg (nn _ _ w) (mul_nonneg (nn _ _ w)
        (sum_nonneg fun z _ => mul_nonneg (nn _ _ z) (nn _ _ z)))) (by simp [off]))
    apply lt_of_lt_of_le (by norm_num : (9/16 : ℝ) < 7/8 * (7/8 * ((7/8) * (7/8))))
    exact mul_le_mul (hX A).le (mul_le_mul (hX B).le hinner (by norm_num) (nn _ _ _))
      (by norm_num) (nn _ _ _)
  let z : ∀ i, Fin (card i) := fun i => if i ∈ D then x 1 i else x 0 i
  have zt : z t = x 1 t := ite_eq_left td
  have zy : z y = x 0 y := ite_eq_right yd
  have unit (i) (w : ∀ j, Fin (card j)) : M.cpt i w (w i) ≤ 1 := by
    rw [← M.norm i w]
    exact single_le_sum (fun v _ => (M.pos i w v).le) (mem_univ _)
  have heq (i) (it : i ≠ t) : M.cpt i z (z i) = if i ∈ D then M.cpt i (x 1) (x 1 i)
      else M.cpt i (x 0) (x 0 i) := by
    by_cases di : i ∈ D
    · have loc : M.cpt i z = M.cpt i (x 1) :=
        M.local_ i z (x 1) (fun j hj => ite_eq_left (inside i di it hj))
      rw [ite_eq_left di,loc,show z i = x 1 i from ite_eq_left di]
    · have loc : M.cpt i z = M.cpt i (x 0) :=
        M.local_ i z (x 0) (fun j hj => ite_eq_right (disjoint_left.mp (outside i di) hj))
      rw [ite_eq_right di,loc,show z i = x 0 i from ite_eq_right di]
  have mass : M.joint (x 0) * M.doJoint {s} (x 1) (x 1) ≤
      M.doJoint {t} (x 1) z := by
    have do_prod (v : Fin n) (w q : ∀ i, Fin (card i))
        (eq : q v = w v) : M.doJoint {v} w q =
        ∏ i, if i = v then 1 else M.cpt i q (q i) := by
      unfold Model.doJoint
      rw [ite_eq_left (by simpa using eq)]
      rw [show univ \ {v} = univ.filter (fun i => i ≠ v) by ext; simp,prod_filter]
      apply prod_congr rfl
      intro i _
      by_cases h : i = v <;> simp [h]
    rw [do_prod s (x 1) (x 1) rfl,do_prod t (x 1) z zt,Model.joint,← prod_mul_distrib]
    apply prod_le_prod₀
    · intro i _
      exact mul_nonneg (M.pos _ _ _).le (by
        split
        · norm_num
        · exact (M.pos _ _ _).le)
    intro i _
    by_cases it : i = t
    · subst i
      have ts : t ≠ s := fun e => sd (e ▸ td)
      simp only [ite_true,ite_eq_right ts]
      exact (mul_le_mul (unit _ _) (unit _ _) (M.pos _ _ _).le (by norm_num)).trans (by norm_num)
    · rw [ite_eq_right it,heq i it]
      by_cases di : i ∈ D
      · have ns : i ≠ s := fun e => sd (e ▸ di)
        rw [ite_eq_left di,ite_eq_right ns]
        exact mul_le_of_le_one_left (M.pos _ _ _).le (unit _ _)
      · rw [ite_eq_right di]
        by_cases si : i = s
        · simp only [si,ite_true,mul_one]
          exact le_rfl
        · rw [ite_eq_right si]
          exact mul_le_of_le_one_right (M.pos _ _ _).le (unit _ _)
  have high : (225 / 512 : ℝ) < M.doJoint {t} (x 1) z := by
    apply lt_of_lt_of_le ?_ mass
    have h0 := W.obsMass 0
    have h1 := W.rootMass 1
    nlinarith
  have eff : M.effect t y (x 1) < 1 - (225 / 512 : ℝ) :=
    marginal_lt_of_outside (M.doJoint {t} (x 1)) (M.doJoint_nonneg _ _)
      (M.sum_doJoint hG _ _) {y} (x 1) z
      (fun h => hdy (zy.symm.trans (h y (by simp)))) high
  have valid := hv card M (x 1)
  linarith

/-- A directed path from t to A is incompatible with a common source of
    t and y that survives deleting the outgoing arrows of t. -/
theorem no_confounding_with_descendant_A22 (hG : Acyclic G) (ty : t ≠ y)
    (ht : t ∉ A ∪ B) (hv : ValidOn22 G t y A B)
    (ta : t ∈ ancestors G A) (s : Fin n)
    (st : s ∈ ancestors (under G {t}) {t})
    (sy : s ∈ ancestors (under G {t}) {y}) : False := by
  classical
  let J := under G {t}
  have jsub : J.Sub G := sub_under G {t}
  have pst : Reach J s t := (mem_ancestors_singleton_iff _ _ _).mp st
  have psy : Reach J s y := (mem_ancestors_singleton_iff _ _ _).mp sy
  have nsA : s ∉ ancestors J A := by
    intro sa
    obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp sa
    exact no_common_source_sets22 hG ty ht hv s
      ⟨st,(mem_ancestors_iff_reaches _ _ _).mpr ⟨a,mem_union_left _ ha,p⟩,sy⟩
  obtain ⟨a,ha,pta⟩ := (mem_ancestors_iff_reaches _ _ _).mp ta
  let D := univ.filter (fun i => Reach G t i ∧ Reach G i a)
  have dmem (i) : i ∈ D ↔ Reach G t i ∧ Reach G i a := by simp [D]
  have td : t ∈ D := (dmem t).mpr ⟨.refl,pta⟩
  have avoid (i) (hi : i ∈ D) (it : i ≠ t) : Reach J i a := by
    apply reach_under_of_no_through {t} (dmem i |>.mp hi).2
    intro j hj h
    have e := mem_singleton.mp hj
    rw [e] at h
    exact reaches_asymm_of_ne hG (dmem i |>.mp hi).1 it h.1
  have source_no_D (i) (p : Reach J s i) (it : i ≠ t) : i ∉ D := by
    intro di
    exact nsA ((mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,p.trans (avoid i di it)⟩)
  have sd : s ∉ D := source_no_D s .refl (by
    have ns := S23.Nine.outside (by simp [ty.symm] : y ∉ ({t} : Finset _)) psy
    simpa using ns)
  have yd : y ∉ D := source_no_D y psy ty.symm
  let K : Graph (Fin n) := fun i => if i = t then G i \ D
    else if i ∈ D then G i ∩ D else G i \ D
  have sub : K.Sub G := by
    intro i j hj
    by_cases it : i = t
    · simpa only [K,ite_eq_left it] using (show j ∈ G i from (mem_sdiff.mp (by simpa [K,it] using hj)).1)
    · by_cases di : i ∈ D
      · exact (mem_inter.mp (by simpa [K,it,di] using hj)).1
      · exact (mem_sdiff.mp (by simpa [K,it,di] using hj)).1
  have hK : Acyclic K := acyclic_subgraph hG sub
  have inside : ∀ i ∈ D, i ≠ t → K i ⊆ D := by
    intro i di it j hj
    exact (mem_inter.mp (by simpa [K,it,di] using hj)).2
  have outside : ∀ i ∉ D, Disjoint (K i) D := by
    intro i di
    have it : i ≠ t := fun e => di (e.symm ▸ td)
    simp only [K,ite_eq_right it,ite_eq_right di]
    exact disjoint_left.mpr (fun j hj hd => (mem_sdiff.mp hj).2 hd)
  have keep (i : Fin n) (p : Reach J s i) : Reach K s i := by
    induction p with
    | refl => exact .refl
    | @tail i j p e ih =>
      have it : i ≠ t := by simpa using (mem_sdiff.mp e).2
      have ni : i ∉ D := source_no_D i p it
      apply ih.tail
      by_cases jt : j = t
      · simpa only [K,ite_eq_left jt] using mem_sdiff.mpr ⟨(mem_sdiff.mp e).1,ni⟩
      · have nj : j ∉ D := source_no_D j (p.tail e) jt
        simpa only [K,ite_eq_right jt,ite_eq_right nj] using
          mem_sdiff.mpr ⟨(mem_sdiff.mp e).1,ni⟩
  have keepT : ∀ i, Reach G t i → Reach G i a → Reach K t i := by
    intro i p
    induction p with
    | refl => intro _; exact .refl
    | @tail i j p e ih =>
      intro q
      have di : i ∈ D := (dmem i).mpr ⟨p,q.head e⟩
      have dj : j ∈ D := (dmem j).mpr ⟨p.tail e,q⟩
      have jt : j ≠ t := by
        intro he
        apply mem_parent_no_reverse hG e
        simpa only [he] using p
      apply (ih (q.head e)).tail
      simpa only [K,ite_eq_right jt,ite_eq_left dj] using mem_inter.mpr ⟨e,di⟩
  exact copy_partition_obstruction22 hK ty (hv.sub sub) D s a td sd yd ha
    (keep t pst) ((keep t pst).trans (keepT a pta .refl)) (keep y psy) inside outside

/-- If t causes any member of A, validity forces the usual back-door
    separation between t and y after deleting the outgoing t arrows. -/
theorem under_sep_if_ancestor_A22 (hG : Acyclic G) (ty : t ≠ y)
    (ht : t ∉ A ∪ B) (hv : ValidOn22 G t y A B)
    (ta : t ∈ ancestors G A) : DSep (under G {t}) {t} {y} ∅ := by
  apply marginal_sep
  intro s st sy
  exact no_confounding_with_descendant_A22 hG ty ht hv ta s
    ((mem_ancestors_singleton_iff _ _ _).mpr st) sy

/-- In the confounded case no common source can reach A even through t. -/
theorem confounding_source_avoids_A22 (hG : Acyclic G) (ty : t ≠ y)
    (ht : t ∉ A ∪ B) (hv : ValidOn22 G t y A B)
    (ns : ¬ DSep (under G {t}) {t} {y} ∅) (s : Fin n)
    (st : s ∈ ancestors (under G {t}) {t})
    (sy : s ∈ ancestors (under G {t}) {y}) : s ∉ ancestors G A := by
  intro sa
  obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp sa
  have ta := common_source_boundary22 hG ty ht hv s a st sy (mem_union_left _ ha) p
  exact ns (under_sep_if_ancestor_A22 hG ty ht hv
    ((mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,ta⟩))

/-- An immediate necessary graphical disjunction, without any do-calculus
    hypothesis, valid for all finite disjoint role sets. -/
theorem necessary_under_or_no_descendant_A22
    {R : Fin 4 → Finset (Fin n)} (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    DSep (under G {t}) {t} {y} ∅ ∨ t ∉ ancestors G (R 2) := by
  classical
  by_cases ta : t ∈ ancestors G (R 2)
  · obtain ⟨ty,ntA,ntB,_,_,_⟩ := apart hr
    exact .inl (under_sep_if_ancestor_A22 hG ty (by simp [ntA,ntB])
      (validOn22_of_binding hr hv) ta)
  · exact .inr ta

end FurtherObstructions22

open IdTheory Finset IdTheory.SetTools S23.Nine

section AncestralBridge22
variable {n : ℕ} {G : Graph (Fin n)} {t y p u : Fin n}
    {A B : Finset (Fin n)}

/-- Closure through ancestral families, with a possibly larger boundary. -/
def AncestralClosed22 (G : Graph (Fin n)) (A S : Finset (Fin n))
    (P : Fin n → Prop) : Prop :=
  ∀ c ∈ ancestors G A, ∀ i ∈ insert c (G c), i ∉ S →
    ∀ j ∈ insert c (G c), j ∉ S → (P i ↔ P j)

/-- A moral bridge in the ancestors of A cannot connect a treatment
    input to a final outcome input, avoiding both summed sets. -/
theorem no_ancestral_bridge22 (ty : t ≠ y) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (hv : ValidOn22 G t y A B)
    (hp : p ∈ ancestors (under G (A ∪ B)) {t})
    (hs : p ∈ ancestors G A)
    (huy : Reach (under G (A ∪ B)) u y)
    (hu : ∀ P, P p → AncestralClosed22 G A (A ∪ B) P → P u) : False := by
  classical
  let S := A ∪ B
  let w₁ : State n := fun _ => 1
  let w₂ : State n := fun i => if i ∈ S then 1 else 2
  let fits (i : Fin n) (x w : State n) (v : Fin 6) :=
    v = w i ∧ ∀ j ∈ G i, x j = w j
  let good (i : Fin n) (x : State n) (v : Fin 6) :=
    v = 0 ∨ (i ≠ p ∧ fits i x w₁ v) ∨ (i ≠ u ∧ fits i x w₂ v)
  let f : Fee n := fun i x v => if good i x v then 0 else 1
  have zr (i x) : f i x (x i) = 0 ↔ good i x (x i) := by simp [f]
  have loc (i) (x x' : State n) (h : ∀ j ∈ G i, x j = x' j) : f i x = f i x' := by
    funext v
    have e (w : State n) : fits i x w v = fits i x' w v := by
      unfold fits
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h j hj])
    simp only [f,good,e]
  have pa : p ∉ S := outside ht ((mem_ancestors_singleton_iff _ _ _).mp hp)
  have noT (x : State n) (h : good p x (x p)) : x p ≠ 1 := by
    rcases h with h | h | h
    · rw [h]; decide
    · exact (h.1 rfl).elim
    · rw [h.2.1,show w₂ p = 2 from ite_eq_right pa]; decide
  have noU (x : State n) (i : Fin n) (h : good i x (x i)) (hh : x i = 2) :
      i ≠ u ∧ fits i x w₂ (x i) := by
    rcases h with h | h | h
    · rw [hh] at h; contradiction
    · have e : (2 : Fin 6) = 1 := hh.symm.trans h.2.1
      contradiction
    · exact h
  have small₁ : total f w₁ ≤ 1 := by
    unfold total
    apply (sum_le_sum (g := fun i => if i = p then 1 else 0) ?_).trans
      (by simp)
    intro i _
    by_cases ip : i = p
    · simp only [ite_eq_left ip]
      unfold f
      split <;> omega
    · rw [ite_eq_right ip]
      exact le_of_eq ((zr i w₁).mpr (.inr (.inl ⟨ip,rfl,fun _ _ => rfl⟩)))
  have small₂ : total f w₂ ≤ 1 := by
    unfold total
    apply (sum_le_sum (g := fun i => if i = u then 1 else 0) ?_).trans
      (by simp)
    intro i _
    by_cases iu : i = u
    · simp only [ite_eq_left iu]
      unfold f
      split <;> omega
    · rw [ite_eq_right iu]
      exact le_of_eq ((zr i w₂).mpr (.inr (.inr ⟨iu,rfl,fun _ _ => rfl⟩)))
  have positiveT (x : State n) (xt : x t = 1) : 1 ≤ total f x := by
    by_contra hn
    have all (i) : good i x (x i) := by
      apply (zr i x).mp
      have h := single_le_sum (s := univ) (f := fun i => f i x (x i))
        (fun _ _ => Nat.zero_le _) (mem_univ i)
      change f i x (x i) ≤ total f x at h
      omega
    have pull : ∀ i ∈ ancestors (under G S) {t}, i ∉ S ∧ x i = 1 := by
      apply back_prop
      · intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨ht,xt⟩
      intro i hi j hj
      obtain ⟨hj,nj⟩ := mem_sdiff.mp hj
      refine ⟨nj,?_⟩
      rcases all i with hd | h1 | h2
      · rw [hi.2] at hd; contradiction
      · exact h1.2.2 j hj
      · have e := hi.2.symm.trans h2.2.1
        simp [w₂,hi.1] at e
    exact noT x (all p) (pull p hp).2
  have positiveA (x : State n) (xa : ∀ i ∈ A, x i = 1) : 1 ≤ total f x := by
    by_contra hn
    have all (i) : good i x (x i) := by
      apply (zr i x).mp
      have h := single_le_sum (s := univ) (f := fun i => f i x (x i))
        (fun _ _ => Nat.zero_le _) (mem_univ i)
      change f i x (x i) ≤ total f x at h
      omega
    have nonzero : ∀ i ∈ ancestors G A, x i = 1 ∨ x i = 2 := by
      refine back_prop _ _ _ (fun i hi => .inl (xa i hi)) ?_
      intro i hi j hj
      rcases all i with hd | h1 | h2
      · rcases hi with hi | hi <;> rw [hd] at hi <;> contradiction
      · exact .inl (h1.2.2 j hj)
      · rw [h2.2.2 j hj]
        simp only [w₂]
        split <;> simp
    have xp : x p = 2 := (nonzero p hs).resolve_left (noT x (all p))
    have cl : AncestralClosed22 G A S (fun i => x i = 2) := by
      intro c hc i hi ni j hj nj
      change x i = 2 ↔ x j = 2
      have get (w : State n) (h : fits c x w (x c)) :
          ∀ k ∈ insert c (G c), x k = w k := by
        intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · exact h.1
        · exact h.2 k hk
      rcases all c with hd | h1 | h2
      · rcases nonzero c hc with e | e <;> rw [hd] at e <;> contradiction
      · rw [get _ h1.2 _ hi,get _ h1.2 _ hj]
      · rw [get _ h2.2 _ hi,get _ h2.2 _ hj,
          show w₂ i = 2 from ite_eq_right ni,show w₂ j = 2 from ite_eq_right nj]
    exact (noU x u (all u) (hu _ xp cl)).1 rfl
  let z := Function.update w₂ t 1
  have zt : z t = 1 := Function.update_self _ _ _
  have zs (i) (hi : i ∈ S) : z i = 1 := by
    change Function.update w₂ t 1 i = 1
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ht)]
    exact ite_eq_left hi
  have outer (D : Finset (Fin n)) (hD : D ⊆ S) : Best f D {t} z := by
    refine ⟨w₁,?_,fun x hx => small₁.trans (positiveT x (by simpa [zt] using hx t (by simp)))⟩
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact (zs i (hD hi)).symm
    · rw [mem_singleton.mp hi,zt]
  apply cost_bound22 hv f loc (fun i x => ite_eq_left (.inl rfl)) z
    (outer A subset_union_left) (outer B subset_union_right) w₂ ?_ ?_ ?_ ?_
  · simp only [off,mem_filter,mem_univ,true_and,mem_singleton]
    intro i hi
    exact (Function.update_of_ne hi _ _).symm
  · refine ⟨w₂,fun _ _ => rfl,fun x hx => small₂.trans (positiveA x ?_)⟩
    intro i hi
    exact (hx i hi).trans (ite_eq_left (mem_union_left _ hi))
  · refine ⟨w₂,fun _ _ => rfl,fun x hx => small₂.trans (positiveA x ?_)⟩
    intro i hi
    exact (hx i (mem_insert_of_mem (mem_union_left _ hi))).trans
      (ite_eq_left (mem_union_left _ hi))
  · intro x xt xy hx
    have pull : ∀ i ∈ ancestors (under G S) {y}, i ∉ S ∧ x i = 2 := by
      apply back_prop
      · intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨hy,xy.trans ((Function.update_of_ne ty.symm _ _).trans (ite_eq_right hy))⟩
      intro i hi j hj
      have it : i ≠ t := by
        intro he
        rw [he,xt,zt] at hi
        have : (1 : Fin 6) = 2 := hi.2
        contradiction
      have h := (noU x i ((zr i x).mp (hx i it)) hi.2).2.2 j (mem_sdiff.mp hj).1
      exact ⟨(mem_sdiff.mp hj).2,h.trans (ite_eq_right (mem_sdiff.mp hj).2)⟩
    have xu := (pull u ((mem_ancestors_singleton_iff _ _ _).mpr huy)).2
    have ut : u ≠ t := by
      intro he
      rw [he,xt,zt] at xu
      contradiction
    exact (noU x u ((zr u x).mp (hx u ut)) xu).1 rfl

/-- When B consists of ancestors of A, every relevant ancestral family
    is already controlled by conditioning on A. -/
theorem no_color_bridge22 (ty : t ≠ y) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (hv : ValidOn22 G t y A B)
    (hanc : ancestors G (A ∪ B) ⊆ ancestors G A)
    (hp : p ∈ ancestors (under G (A ∪ B)) {t})
    (hs : p ∈ ancestors G A)
    (huy : Reach (under G (A ∪ B)) u y)
    (hu : ∀ P, P p → ClosedOn G (A ∪ B) P → P u) : False := by
  apply no_ancestral_bridge22 ty ht hy hv hp hs huy
  intro P pp cl
  exact hu P pp (fun c hc => cl c (hanc hc))

/-- A common source which reaches A, possibly through the treatment,
    cannot reach t and y on paths avoiding A and B. -/
theorem no_common_source_around_A22 (ty : t ≠ y)
    (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B) (hv : ValidOn22 G t y A B)
    (s : Fin n) (st : Reach (under G (A ∪ B)) s t)
    (sa : s ∈ ancestors G A) (sy : Reach (under G (A ∪ B)) s y) : False :=
  no_ancestral_bridge22 ty ht hy hv
    ((mem_ancestors_singleton_iff _ _ _).mpr st) sa sy (fun _ h _ => h)

theorem ancestors_union_subset22 (ba : B ⊆ ancestors G A) :
    ancestors G (A ∪ B) ⊆ ancestors G A := by
  intro i hi
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  have va : v ∈ ancestors G A := (mem_union.mp hv).elim
    (fun h => seed_mem_ancestors G A h) (fun h => ba h)
  obtain ⟨a,ha,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp va
  exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,p.trans q⟩

/-- If t reaches A and every B-variable is an ancestor of A, validity
    forces the treatment to leave the outcome factor. -/
theorem outcome_sep_if_B_ancestors_A22 (ty : t ≠ y)
    (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B) (hv : ValidOn22 G t y A B)
    (ta : t ∈ ancestors G A) (ba : B ⊆ ancestors G A) :
    DSep G {y} {t} (A ∪ B) := by
  by_contra hn
  have tab : t ∈ ancestors G (A ∪ B) := S23.anc_mono G subset_union_left ta
  obtain ⟨u,_,uy,bridge⟩ := out_bridge hy tab hn
  exact no_color_bridge22 ty ht hy hv (ancestors_union_subset22 ba)
    (seed_mem_ancestors _ _ (mem_singleton_self t)) ta uy bridge

theorem necessary_when_B_ancestors_A22 {R : Fin 4 → Finset (Fin n)}
    (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ta : t ∈ ancestors G (R 2)) (ba : R 3 ⊆ ancestors G (R 2)) : H n G R := by
  obtain ⟨ty,ntA,ntB,nyA,nyB,_⟩ := apart hr
  apply necessary_when_W1 hg hr hv
  have d := outcome_sep_if_B_ancestors_A22 ty (by simp [ntA,ntB])
    (by simp [nyA,nyB]) (validOn22_of_binding hr hv) ta ba
  simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome]
    using (Or.inl d : DSep G {y} {t} (R 2 ∪ R 3) ∨ DSep G {t} (R 3) (R 2))

theorem ancestors_subgraph22 {J : Graph (Fin n)} (sub : J.Sub G)
    (S : Finset (Fin n)) : ancestors J S ⊆ ancestors G S := by
  intro i hi
  obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,reach_mono sub p⟩

/-- With B's outgoing arrows deleted, a directed effect on A forces
    separation of the treatment from the outcome given A. -/
theorem outcome_sep_under_B22 (ty : t ≠ y)
    (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B) (ab : Disjoint A B)
    (hv : ValidOn22 G t y A B)
    (ta : t ∈ ancestors (under G B) A) :
    DSep (under G B) {y} {t} A := by
  by_contra hn
  let J := under G B
  have sub : J.Sub G := sub_under G B
  obtain ⟨u,_,uy,bridge⟩ := out_bridge
    (fun h => hy (mem_union_left _ h)) ta hn
  have eq : under J A = under G (A ∪ B) := by
    funext c
    ext i
    simp only [J,under,mem_sdiff,mem_union]
    tauto
  have uy' : Reach (under G (A ∪ B)) u y := by rwa [eq] at uy
  apply no_ancestral_bridge22 ty ht hy hv
    (seed_mem_ancestors _ _ (mem_singleton_self t))
    (ancestors_subgraph22 sub A ta) uy'
  intro P pt pcl
  apply bridge P pt
  intro c hc i hi ni j hj nj
  have family (k) (hk : k ∈ insert c (J c)) :
      k ∈ insert c (G c) ∧ k ∉ B := by
    rcases mem_insert.mp hk with rfl | hk
    · refine ⟨mem_insert_self _ _,?_⟩
      obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      exact outside (disjoint_left.mp ab ha) p
    · exact ⟨mem_insert_of_mem (mem_sdiff.mp hk).1,(mem_sdiff.mp hk).2⟩
  obtain ⟨hi',ib⟩ := family i hi
  obtain ⟨hj',jb⟩ := family j hj
  exact pcl c (ancestors_subgraph22 sub A hc) i hi'
    (by simp [ni,ib]) j hj' (by simp [nj,jb])

/-- In a root treatment's outcome family, avoiding B forces every
    linked ancestral family to belong to the ancestors of A. -/
theorem root_family_in_A22 (ty : t ≠ y) (ht : t ∉ A ∪ B)
    (hy : y ∉ A ∪ B) (root : G t = ∅)
    (live : Live G (insert t (A ∪ B)) y u)
    (noB : ∀ b ∈ B, ¬ Touch G (insert t (A ∪ B)) u b) :
    ∀ c, Link G (insert t (A ∪ B)) u c → c ∈ ancestors G A := by
  classical
  let S := insert t (A ∪ B)
  have us : u ∉ S := outside (by simp [S,ty.symm,hy]) live.2
  have nt : ¬ Link G S u t := by
    intro l
    have cl : Shut G S (· = t) := by
      intro c _ j hj nj
      exact iff_of_false (fun e => nj (e.symm ▸ mem_insert_self t (A ∪ B)))
        (by rintro rfl; simp [root] at hj)
    have e : u = t := l.symm _ cl rfl
    exact us (e ▸ mem_insert_self _ _)
  have initial (c) (hc : c ∈ S) : Link G S u c → c ∈ ancestors G A ∨ c = t := by
    intro lc
    rcases mem_insert.mp hc with ct | hc
    · exact .inr ct
    rcases mem_union.mp hc with ha | hb
    · exact .inl (seed_mem_ancestors _ _ ha)
    · exact (noB c hb ⟨c,lc,mem_insert_self _ _⟩).elim
  have classify : ∀ c ∈ ancestors G S, c ∈ ancestors G S ∧
      (Link G S u c → c ∈ ancestors G A ∨ c = t) := by
    refine back_prop G S
      (fun c => c ∈ ancestors G S ∧ (Link G S u c → c ∈ ancestors G A ∨ c = t))
      (fun c hc => ⟨seed_mem_ancestors _ _ hc,initial c hc⟩) ?_
    intro c ih j hj
    refine ⟨ancestors_parent_closed G S ih.1 hj,?_⟩
    intro lj
    by_cases js : j ∈ S
    · exact initial j js lj
    have lc := (Link.edge live.1 c ih.1 j hj js).mp lj
    rcases ih.2 lc with ca | ct
    · exact .inl (ancestors_parent_closed G A ca hj)
    · rw [ct,root] at hj
      simp at hj
  intro c lc
  exact ((classify c (lc.mem live.1)).2 lc).resolve_right (fun e => nt (e ▸ lc))

/-- With a root treatment the original formula must permit removal of
    the treatment from its outcome factor. -/
theorem root_outcome_sep22 (ty : t ≠ y) (ht : t ∉ A ∪ B)
    (hy : y ∉ A ∪ B) (ab : Disjoint A B)
    (hv : ValidOn22 G t y A B) (root : G t = ∅) :
    DSep G {y} {t} (A ∪ B) := by
  classical
  by_contra hn
  obtain ⟨u,live,touch,_,noB⟩ := component22 ty ht hy ab hv hn
  let S := insert t (A ∪ B)
  have us : u ∉ S := outside (by simp [S,ty.symm,hy]) live.2
  have all := root_family_in_A22 ty ht hy root live noB
  obtain ⟨c,lc,tc⟩ := touch
  have ta : t ∈ ancestors G A :=
    (insert_subset (all c lc) (fun j hj => ancestors_parent_closed G A (all c lc) hj)) tc
  have uy : Reach (under G (A ∪ B)) u y := by
    apply reach_mono (H := under G (A ∪ B)) ?_ live.2
    intro i j hj
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,
      fun h => (mem_sdiff.mp hj).2 (mem_insert_of_mem h)⟩
  apply no_ancestral_bridge22 ty ht hy hv
    (seed_mem_ancestors _ _ (mem_singleton_self t)) ta uy
  intro P pt pcl
  have smaller (i) (hi : i ∉ S) : i ∉ A ∪ B := fun h => hi (mem_insert_of_mem h)
  let Q (c) := ∀ i ∈ insert c (G c), i ∉ S → P i
  let K (c) := Link G S u c → Q c
  have eq (c) (l : Link G S u c) (i) (hi : i ∈ insert c (G c)) (ni : i ∉ S) :
      Q c ↔ P i := by
    refine ⟨fun h => h i hi ni,?_⟩
    intro pi j hj nj
    exact (pcl c (all c l) i hi (smaller i ni) j hj (smaller j nj)).mp pi
  have sh : Shut G S K := by
    intro c hc j hj nj
    have edge := Link.edge live.1 c hc j hj nj
    constructor
    · intro kj l
      have lj := edge.mpr l
      have pj : P j := (eq j lj j (mem_insert_self _ _) nj).mp (kj lj)
      exact (eq c l j (mem_insert_of_mem hj) nj).mpr pj
    · intro kc l
      have lc := edge.mp l
      have pj : P j := (eq c lc j (mem_insert_of_mem hj) nj).mp (kc lc)
      exact (eq j l j (mem_insert_self _ _) nj).mpr pj
  have kc : K c := by
    intro l i hi ni
    exact (pcl c (all c l) t tc ht i hi (smaller i ni)).mp pt
  have ku : K u := lc.symm K sh kc
  exact ku (fun _ _ h => h) u (mem_insert_self _ _) us

/-- Necessity on the original graph always supplies the treatment-free
    outcome factor after removing the arrows into the treatment. -/
theorem outcome_sep_bar_t22 (ty : t ≠ y) (ht : t ∉ A ∪ B)
    (hy : y ∉ A ∪ B) (ab : Disjoint A B) (hv : ValidOn22 G t y A B) :
    DSep (bar G {t}) {y} {t} (A ∪ B) := by
  have sub : (bar G {t}).Sub G := by
    intro i j hj
    by_cases it : i = t
    · simp [bar,it] at hj
    · simpa [bar,it] using hj
  exact root_outcome_sep22 ty ht hy ab (hv.sub sub) (by simp [bar])

end AncestralBridge22

section ReducedCore22
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {R : Fin 4 → Finset (Fin n)} {A B : Finset (Fin n)}

theorem necessary_when_root22 (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (root : G t = ∅) : H n G R := by
  obtain ⟨ty,ntA,ntB,nyA,nyB,ab⟩ := apart hr
  have d := root_outcome_sep22 ty (by simp [ntA,ntB]) (by simp [nyA,nyB])
    ab (validOn22_of_binding hr hv) root
  apply necessary_when_W1 hg hr hv
  simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome]
    using (Or.inl d : DSep G {y} {t} (R 2 ∪ R 3) ∨ DSep G {t} (R 3) (R 2))

/-- Deleting the arrows into t turns every valid instance of Shape22
    into a valid instance of Shape09, with the same set binding. -/
theorem valid_09_on_bar_t22 (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    SetFormula.ValidAll (bar G {t}) (S23.Nine.F.bindSets R) t y := by
  obtain ⟨ty,ntA,ntB,nyA,nyB,ab⟩ := apart hr
  have ht : t ∉ R 2 ∪ R 3 := by simp [ntA,ntB]
  have hy : y ∉ R 2 ∪ R 3 := by simp [nyA,nyB]
  have sub : (bar G {t}).Sub G := by
    intro i j hj
    by_cases it : i = t
    · simp [bar,it] at hj
    · simpa [bar,it] using hj
  have hj : Acyclic (bar G {t}) := acyclic_subgraph hg sub
  have ds := outcome_sep_bar_t22 ty ht hy ab (validOn22_of_binding hr hv)
  intro card M x
  rw [S23.Nine.eval_score hr,← step1_value hj M ty ht (.inl ds) x,
    ← eval_value22 hr]
  exact hv card (M.lift sub) x

theorem necessary_on_bar_t22 (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    (C_1.pruned D_1) n (bar G {t}) R := by
  have sub : (bar G {t}).Sub G := by
    intro i j hj
    by_cases it : i = t
    · simp [bar,it] at hj
    · simpa [bar,it] using hj
  exact S23.Nine.necessary n (bar G {t}) (acyclic_subgraph hg sub) R t y hr
    (valid_09_on_bar_t22 hg hr hv)

/-- If the treatment reaches A, even the graph with both summed sets'
    outgoing arrows removed separates the treatment and outcome. -/
theorem outcome_sep_after_summed_cuts22 (ty : t ≠ y)
    (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B) (hv : ValidOn22 G t y A B)
    (ta : t ∈ ancestors G A) : DSep (under G (A ∪ B)) {t} {y} ∅ := by
  apply marginal_sep
  intro s st sy
  have sa : s ∈ ancestors G A := by
    obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ta
    exact (mem_ancestors_iff_reaches _ _ _).mpr
      ⟨a,ha,(reach_mono (sub_under G (A ∪ B)) st).trans p⟩
  exact no_common_source_around_A22 ty ht hy hv s st sa
    ((mem_ancestors_singleton_iff _ _ _).mp sy)

/-- Outside the first reduction, a descendant of T in A requires a
    B-variable outside the ancestors of A. -/
theorem outside_ancestor_B22 (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (nw : ¬ W_1.HoldsSets G R) (ta : t ∈ ancestors G (R 2)) :
    ∃ b ∈ R 3, b ∉ ancestors G (R 2) := by
  classical
  by_contra hn
  have ba : R 3 ⊆ ancestors G (R 2) := by
    intro b hb
    by_contra nb
    exact hn ⟨b,hb,nb⟩
  obtain ⟨ty,ntA,ntB,nyA,nyB,_⟩ := apart hr
  have d := outcome_sep_if_B_ancestors_A22 ty (by simp [ntA,ntB])
    (by simp [nyA,nyB]) (validOn22_of_binding hr hv) ta ba
  apply nw
  simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome]
    using (Or.inl d : DSep G {y} {t} (R 2 ∪ R 3) ∨ DSep G {t} (R 3) (R 2))

/-- The remaining implication can now be restricted to bindings with
    a non-root treatment and the already proved graphical consequences. -/
def RemainingCore22 : Prop :=
  ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
    ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Reduced22 G R →
      ¬ W_1.HoldsSets G R → ¬ W_2.HoldsSets G R → ¬ W_3.HoldsSets G R →
      G t ≠ ∅ → (C_1.pruned D_1) n (bar G {t}) R →
      (t ∈ ancestors G (R 2) → ∃ b ∈ R 3, b ∉ ancestors G (R 2)) →
      (t ∈ ancestors G (R 2) → DSep (under G {t}) {t} {y} ∅ ∧
        DSep (under G (R 2 ∪ R 3)) {t} {y} ∅) →
      (t ∈ ancestors (under G (R 3)) (R 2) →
        DSep (under G (R 3)) {y} {t} (R 2)) →
      C.HoldsSets G R ∨
        GraphCond.viaTwo 1 1 W_4 ![[0], [1], [2], [3], [5], [3, 4, 5]] H_4 n G R

theorem remainingGraph_of_core22 (core : RemainingCore22) : RemainingGraph22 := by
  intro n G hg R t y hr hv red w1 w2 w3
  obtain ⟨ty,ntA,ntB,nyA,nyB,ab⟩ := apart hr
  have ht : t ∉ R 2 ∪ R 3 := by simp [ntA,ntB]
  have hy : y ∉ R 2 ∪ R 3 := by simp [nyA,nyB]
  have valid := validOn22_of_binding hr hv
  apply core n G hg R t y hr hv red w1 w2 w3
  · intro root
    apply w1
    have d := root_outcome_sep22 ty ht hy ab valid root
    simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome]
      using (Or.inl d : DSep G {y} {t} (R 2 ∪ R 3) ∨ DSep G {t} (R 3) (R 2))
  · exact necessary_on_bar_t22 hg hr hv
  · exact outside_ancestor_B22 hr hv w1
  · intro ta
    exact ⟨under_sep_if_ancestor_A22 hg ty ht valid ta,
      outcome_sep_after_summed_cuts22 ty ht hy valid ta⟩
  · exact outcome_sep_under_B22 ty ht hy ab valid

theorem necessary_of_remainingCore22 (core : RemainingCore22) :
    Formula.SetNecessary F H :=
  necessary_of_remainingGraph22 (remainingGraph_of_core22 core)

end ReducedCore22

namespace Final22
open IdTheory Finset IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
open S23.Nine hiding Reach

section GraphHelpers
variable {n : ℕ} {G H : Graph (Fin n)} {t y a b c : Fin n}
  {X Y Z S U W A B : Finset (Fin n)}

theorem barSub (G : Graph (Fin n)) (S : Finset (Fin n)) : (bar G S).Sub G := by
  intro i
  unfold bar
  split <;> simp

theorem underSub (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ h => (mem_sdiff.mp h).1

theorem ancMono {S T : Finset (Fin n)} (h : S ⊆ T) :
    ancestors G S ⊆ ancestors G T := by
  intro i hi
  obtain ⟨j, hj, p⟩ := anc_iff_reaches.mp hi
  exact anc_iff_reaches.mpr ⟨j, h hj, p⟩

theorem ancSub (sub : H.Sub G) (S : Finset (Fin n)) :
    ancestors H S ⊆ ancestors G S := by
  intro i hi
  obtain ⟨j, hj, p⟩ := anc_iff_reaches.mp hi
  exact anc_iff_reaches.mpr ⟨j, hj, reaches_sub sub p⟩

theorem iterate_mono_subset {α : Type*} {f g : Finset α → Finset α}
    (hstep : ∀ S T, S ⊆ T → f S ⊆ g T) {R R' : Finset α} (hR : R ⊆ R') (k : ℕ) :
    f^[k] R ⊆ g^[k] R' := by
  induction k with
  | zero => exact hR
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hstep _ _ ih

theorem mem_addNeighbours_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {L Z S : Finset ι} {j : ι} :
    j ∈ addNeighbours G L Z S ↔ j ∈ S ∨ (j ∉ Z ∧ ∃ i ∈ S, moralAdj G L i j) := by
  simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and]

theorem mem_off_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {S : Finset ι} {x z : ∀ j, V j} :
    z ∈ off S x ↔ ∀ i ∉ S, z i = x i := by
  simp only [off, mem_filter, mem_univ, true_and]

theorem restrictDir {X Y Z X' Y' Z' : Finset (Fin n)}
    (h : DSepDir G X Y Z) (hx : X' ⊆ X) (hy : Y' ⊆ Y) (hz : Z ⊆ Z')
    (ha : X' ∪ Y' ∪ Z' ⊆ X ∪ Y ∪ Z) : DSepDir G X' Y' Z' := by
  have ha' : ancestors G (X' ∪ Y' ∪ Z') ⊆ ancestors G (X ∪ Y ∪ Z) := ancMono ha
  have hstep : ∀ R R', R ⊆ R' →
      addNeighbours G (ancestors G (X' ∪ Y' ∪ Z')) Z' R ⊆
      addNeighbours G (ancestors G (X ∪ Y ∪ Z)) Z R' := by
    intro R R' hR j hj
    rw [mem_addNeighbours_iff] at hj ⊢
    rcases hj with hj | ⟨hjz, i, hi, hiA, hjA, he⟩
    · exact .inl (hR hj)
    · refine .inr ⟨fun h' => hjz (hz h'), i, hR hi, ha' hiA, ha' hjA, ?_⟩
      rcases he with e | e | ⟨c, hc, e⟩
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr ⟨c, ha' hc, e⟩)
  exact Finset.disjoint_of_subset_right (sdiff_subset_sdiff hy hz)
    (Finset.disjoint_of_subset_left
      (iterate_mono_subset hstep (sdiff_subset_sdiff hx hz) (Fintype.card (Fin n))) h)

theorem restrictSep {X Y Z Y' Z' : Finset (Fin n)} (h : DSep G X Y Z)
    (hy : Y' ⊆ Y) (hz : Z ⊆ Z') (hs : Z' ⊆ Y ∪ Z) : DSep G X Y' Z' := by
  have sub : X ∪ Y' ∪ Z' ⊆ X ∪ Y ∪ Z := by
    rw [union_assoc, union_assoc]
    exact union_subset_union Subset.rfl (union_subset (hy.trans subset_union_left) hs)
  refine ⟨restrictDir h.1 Subset.rfl hy hz sub, restrictDir h.2 hy Subset.rfl hz ?_⟩
  rwa [union_comm Y' X, union_comm Y X]

theorem sepSubDir (sub : H.Sub G) {X Y Z : Finset (Fin n)} (h : DSepDir G X Y Z) :
    DSepDir H X Y Z := by
  have ha' : ancestors H (X ∪ Y ∪ Z) ⊆ ancestors G (X ∪ Y ∪ Z) := ancSub sub _
  have hstep : ∀ R R', R ⊆ R' →
      addNeighbours H (ancestors H (X ∪ Y ∪ Z)) Z R ⊆
      addNeighbours G (ancestors G (X ∪ Y ∪ Z)) Z R' := by
    intro R R' hR j hj
    rw [mem_addNeighbours_iff] at hj ⊢
    rcases hj with hj | ⟨hjz, i, hi, hiA, hjA, he⟩
    · exact .inl (hR hj)
    · refine .inr ⟨hjz, i, hR hi, ha' hiA, ha' hjA, ?_⟩
      rcases he with e | e | ⟨c, hc, e1, e2⟩
      · exact Or.inl (sub _ e)
      · exact Or.inr (Or.inl (sub _ e))
      · exact Or.inr (Or.inr ⟨c, ha' hc, sub _ e1, sub _ e2⟩)
  exact Finset.disjoint_of_subset_left
    (iterate_mono_subset hstep Subset.rfl (Fintype.card (Fin n))) h

theorem sepSub (sub : H.Sub G) {X Y Z : Finset (Fin n)} (h : DSep G X Y Z) :
    DSep H X Y Z :=
  ⟨sepSubDir sub h.1, sepSubDir sub h.2⟩

theorem sepOne (hg : Acyclic G) {X Y Z : Finset (Fin n)}
    (h : ∀ i ∈ X, ∀ j ∈ Y, DSep G {i} {j} Z) : DSep G X Y Z := by
  apply Binary.complete hg
  intro i hi j hj M
  have e := markov hg M (h _ hi _ hj) (Binary.nil _)
  rw [IdTheory.cond, IdTheory.cond, div_eq_div_iff (massPos M _ _) (massPos M _ _),
    singleton_union, singleton_union, singleton_union] at e
  exact sub_eq_zero.mpr e

theorem byCond (hg : Acyclic G)
    (h : ∀ M : Net G, IdTheory.cond M.joint {a} (insert b Z) (nil _) =
      IdTheory.cond M.joint {a} Z (nil _)) : DSep G {a} {b} Z := by
  apply Binary.complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  obtain rfl := mem_singleton.mp hj
  have q := h M
  simp only [IdTheory.cond, singleton_union] at q
  rw [div_eq_div_iff (massPos M _ _) (massPos M _ _)] at q
  exact sub_eq_zero.mpr q

theorem unite (hg : Acyclic G) (h : DSep G {a} {b} Z) (e : DSep G {a} {c} Z) :
    DSep G {a} {b, c} Z := by
  apply sepOne hg
  intro i hi j hj
  obtain rfl := mem_singleton.mp hi
  rcases mem_insert.mp hj with rfl | p
  · exact h
  · rwa [mem_singleton.mp p]

theorem netPos (M : Net G) (S : Finset (Fin n)) (x : Fin n → Fin 2) :
    0 < marg M.joint S x :=
  marg_pos (fun w => (prod_pos fun i _ => M.pos i w (w i)).le) S
    (prod_pos fun i _ => M.pos i x (x i))

theorem addCond (hg : Acyclic G) (h : DSep G {a} {b} Z)
    (e : DSep G {a} {c} Z ∨ DSep G {a} {c} (insert b Z)) :
    DSep G {a} {b} (insert c Z) := by
  rcases e with e | e
  · have s := unite hg h e
    apply byCond hg
    intro M
    have p := markov hg M s (nil _)
    have q := markov hg M e (nil _)
    simp only [insert_union, singleton_union] at p q
    exact p.trans q.symm
  · have d : DSep G {a} {c} Z := by
      apply byCond hg
      intro M
      have eq (x : Fin n → Fin 2) :
          cond M.joint {a} (insert b (insert c Z)) x = cond M.joint {a} Z x := by
        rw [insert_comm, ← singleton_union, markov hg M e, ← singleton_union, markov hg M h]
      by_cases hb : b ∈ insert c Z
      · simpa only [insert_eq_of_mem hb] using eq (nil _)
      by_cases ba : b = a
      · subst b
        by_cases ha : a ∈ Z
        · simp [IdTheory.cond, ha, massPos M, div_self]
        exact (noSelf ha M (by
          have hh := markov hg M h (nil _)
          simp only [IdTheory.cond, singleton_union] at hh
          exact sub_eq_zero.mpr ((div_eq_div_iff (massPos M _ _) (massPos M _ _)).mp hh))).elim
      have u := cond_total M.joint (v := a) hb (Ne.symm ba) (nil _) (fun _ => netPos M _ _)
      have hb' := (not_or.mp (mt mem_insert.mpr hb)).2
      simp only [eq, condEq M.joint (show b ∉ ({a} : Finset _) ∪ Z by simp [ba, hb']),
        ← sum_mul, sum_cond_one M.joint hb _ (netPos M _ _), one_mul] at u
      exact u
    apply byCond hg
    intro M
    rw [insert_comm, ← singleton_union, markov hg M e, ← singleton_union, markov hg M h]
    exact (by simpa only [singleton_union] using (markov hg M d (nil _)).symm)

theorem addCondSet (hg : Acyclic G) (h : DSep G {a} {b} Z)
    (e : DSep G {a} S Z) : DSep G {a} {b} (S ∪ Z) := by
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert k S hk ih =>
    rw [insert_union]
    have ek : DSep G {a} {k} (S ∪ Z) := by
      have m := sepMove e (mem_insert_self k S)
      rwa [erase_insert hk] at m
    have eS : DSep G {a} S Z :=
      restrictSep e (subset_insert k S) Subset.rfl subset_union_right
    exact addCond hg (ih eS) (.inl ek)

theorem restore (S : Finset (Fin n)) (hs : S ⊆ Z)
    (h : DSep (under G S) {t} {y} Z) : DSep G {t} {y} Z := by
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert k S hk ih =>
    have eq : under G (insert k S) = under (under G S) {k} := by
      funext i; ext j; simp [under]; tauto
    rw [eq] at h
    exact ih (fun i hi => hs (mem_insert_of_mem hi)) (uncutCond (hs (mem_insert_self _ _)) h)

theorem restoreSet (S : Finset (Fin n)) (hs : S ⊆ Z) (hg : Acyclic G)
    (h : DSep (under G S) X Y Z) : DSep G X Y Z := by
  apply sepOne hg
  intro i hi j hj
  exact restore S hs (restrictSep (restrictSep h (singleton_subset_iff.mpr hj) Subset.rfl
    subset_union_right).symm (singleton_subset_iff.mpr hi) Subset.rfl subset_union_right).symm

def freeze (M : Net G) (t : Fin n) (x : Fin n → Fin 2) : Net (under G {t}) where
  cpt i z := M.cpt i (Function.update z t (x t))
  local_ i z w e := M.local_ _ _ _ fun j hj => by
    by_cases h : j = t
    · simp [h]
    · rw [Function.update_of_ne h, Function.update_of_ne h]
      exact e j (mem_sdiff.mpr ⟨hj, by simp [h]⟩)
  pos := fun _ _ _ => M.pos _ _ _
  norm := fun _ _ => M.norm _ _

theorem frozen (hg : Acyclic G) (h : DSep (under G {t}) {t} {y} Z)
    (M : Net G) (x : Fin n → Fin 2) :
    cond M.joint {y} (insert t Z) x = cond (freeze M t x).joint {y} Z x := by
  have e (S : Finset (Fin n)) (ht : t ∈ S) :
      marg M.joint S x = marg (freeze M t x).joint S x := by
    unfold marg
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun z _ => ?_
    split
    · next p =>
      have eq : Function.update z t (x t) = z := by rw [← p t ht, Function.update_eq_self]
      simp only [Model.joint, freeze, eq]
    · rfl
  have d := markov (acyclic_subgraph hg (underSub _ _)) (freeze M t x) h.symm x
  rw [singleton_union] at d
  rw [← d, IdTheory.cond, IdTheory.cond, e _ (by simp), e _ (by simp)]

theorem combine (hg : Acyclic G) (ty : t ≠ y) (ht : t ∉ Z)
    (h : DSep (under G {t}) {t} {y} Z) (p : DSep (bar G {t}) {t} {y} Z) :
    DSep G {t} {y} Z := by
  apply DSep.symm
  apply byCond hg
  intro M
  let N : Net (bar G {t}) := {
    cpt := (reset M t).cpt
    pos := (reset M t).pos
    norm := (reset M t).norm
    local_ := by
      intro i z w e
      by_cases k : i = t
      · simp [reset, toss, k]
      · exact (reset M t).local_ _ _ _ (by simpa [bar, k] using e) }
  have ac := acyclic_subgraph hg (underSub G {t})
  have s (x : Fin n → Fin 2) : cond M.joint {y} (insert t Z) x = cond N.joint {y} Z x := by
    have q := markov (acyclic_subgraph hg (barSub _ _)) N p.symm x
    rw [singleton_union] at q
    rw [← q]
    change _ = cond (reset M t).joint {y} (insert t Z) x
    rw [frozen hg h, frozen hg h]
    have same := sameMarginSink ac (t := t) (by simp [under]) (freeze (reset M t) t x)
      (freeze M t x) (fun i hi => by simp [freeze, reset, toss, hi])
    rw [IdTheory.cond, IdTheory.cond, same _ (by simp [ty, ht]), same _ ht]
  rw [s, cond_total M.joint ht ty.symm _ (fun _ => netPos M _ _)]
  simp only [s, condEq N.joint (show t ∉ ({y} : Finset _) ∪ Z by simp [ht, ty]), ← sum_mul,
    sum_cond_one M.joint ht _ (netPos M _ _), one_mul]

theorem totalSet (M : Net G) {A B : Finset (Fin n)} {t : Fin n}
    (ta : t ∉ A) (ab : Disjoint A B) (x : Fin n → Fin 2) :
    ∑ z ∈ off A x, IdTheory.cond M.joint A B z * IdTheory.cond M.joint {t} (A ∪ B) z =
      IdTheory.cond M.joint {t} B x := by
  have hc (z) (hz : z ∈ off A x) :
      IdTheory.cond M.joint A B z * IdTheory.cond M.joint {t} (A ∪ B) z =
        marg M.joint (insert t (A ∪ B)) z / marg M.joint B x := by
    have eb : marg M.joint B z = marg M.joint B x :=
      marg_congr _ _ fun i hi => mem_off_iff.mp hz i (disjoint_right.mp ab hi)
    rw [IdTheory.cond, IdTheory.cond, singleton_union, eb, div_mul_div_comm, mul_comm (marg M.joint B x),
      mul_div_mul_left _ _ (massPos M _ _)]
  rw [sum_congr rfl hc, ← sum_div]
  have e := sumMargSet M.joint (B := A) (A := insert t B) (by simp [ta, ab]) x
  rw [union_insert] at e
  rw [e, IdTheory.cond, singleton_union]

theorem weightsOne (M : Net G) {A B : Finset (Fin n)} (ab : Disjoint A B)
    (x : Fin n → Fin 2) :
    ∑ z ∈ off A x, IdTheory.cond M.joint A B z = 1 := by
  have hc (z) (hz : z ∈ off A x) :
      IdTheory.cond M.joint A B z = marg M.joint (A ∪ B) z / marg M.joint B x := by
    rw [IdTheory.cond, marg_congr _ _ fun i hi => mem_off_iff.mp hz i (disjoint_right.mp ab hi)]
  rw [sum_congr rfl hc, ← sum_div, sumMargSet M.joint ab x]
  exact div_self (massPos M _ _)

theorem moveAll (f : (Fin n → Fin 2) → ℝ)
    (h : ∀ v ∈ A, ∀ w u : Fin n → Fin 2, (∀ i, i ≠ v → u i = w i) → f w = f u)
    (w u : Fin n → Fin 2) (e : ∀ i ∉ A, u i = w i) : f w = f u := by
  classical
  induction A using Finset.induction_on generalizing w with
  | empty =>
    have eq : u = w := funext fun i => e i (notMem_empty i)
    rw [eq]
  | @insert v S hv ih =>
    let w' := Function.update w v (u v)
    have step : f w = f w' :=
      h v (mem_insert_self _ _) w w' fun i hi => Function.update_of_ne hi _ _
    rw [step]
    apply ih (fun a ha => h a (mem_insert_of_mem ha))
    intro i hi
    by_cases iv : i = v
    · simp [w', iv]
    · dsimp only [w']; rw [Function.update_of_ne iv]
      exact e i (by simp [iv, hi])

theorem nestedCond {W : Finset (Fin n)} (M : Net G) (ht : t ∉ Z)
    (s : A ⊆ W) (w : W ⊆ Z)
    (e : ∀ x, IdTheory.cond M.joint {t} Z x = IdTheory.cond M.joint {t} A x) (x : Fin n → Fin 2) :
    IdTheory.cond M.joint {t} W x = IdTheory.cond M.joint {t} A x := by
  have h : Disjoint (Z \ W) W := sdiff_disjoint
  have d : t ∉ Z \ W := fun q => ht (sdiff_subset q)
  rw [← totalSet M d h, sdiff_union_of_subset w]
  conv_rhs => rw [← one_mul (IdTheory.cond _ _ _ _), ← weightsOne M h x, sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [e]
  congr 1
  apply cond_congr
  intro i hi
  exact mem_off_iff.mp hz i (by
    rcases mem_union.mp hi with hi | hi
    · rw [mem_singleton.mp hi]; exact d
    · exact disjoint_right.mp h (s hi))

theorem allSep (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (h : ∀ v ∈ A, DSep G {t} {v} (A.erase v ∪ B)) : DSep G {t} A B := by
  apply sepOne hg
  intro i hi j hj
  obtain rfl := mem_singleton.mp hi
  apply byCond hg
  intro M
  have e (x : Fin n → Fin 2) : IdTheory.cond M.joint {i} (A ∪ B) x = IdTheory.cond M.joint {i} B x := by
    conv_rhs => rw [← totalSet M ta ab]
    conv_lhs => rw [← one_mul (IdTheory.cond _ _ _ _), ← weightsOne M ab x, sum_mul]
    refine sum_congr rfl fun z hz => congrArg (IdTheory.cond M.joint A B z * ·) ?_
    refine moveAll (A := A) (IdTheory.cond M.joint {i} (A ∪ B)) ?_ _ _ (mem_off_iff.mp hz)
    intro v hv w u hu
    have hd := markov hg M (h v hv)
    rw [singleton_union, ← insert_union, insert_erase hv] at hd
    rw [hd, hd]
    apply cond_congr
    intro k hk
    exact (hu k (ne_of_mem_of_not_mem hk
      (by simp [ne_of_mem_of_not_mem hv ta, disjoint_left.mp ab hv]))).symm
  exact nestedCond M (by simp [ta, tb]) (subset_insert _ _)
    (insert_subset (mem_union_left _ hj) subset_union_right) e _

theorem contraction (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (tz : t ∉ Z)
    (h1 : DSep G {t} A Z) (h2 : DSep G {t} B (A ∪ Z)) :
    DSep G {t} (A ∪ B) Z := by
  apply sepOne hg
  intro i hi j hj
  obtain rfl := mem_singleton.mp hi
  rcases mem_union.mp hj with ha | hb
  · exact restrictSep h1 (singleton_subset_iff.mpr ha) Subset.rfl subset_union_right
  · apply byCond hg
    intro M
    have eq (x : Fin n → Fin 2) :
        IdTheory.cond M.joint {i} (A ∪ B ∪ Z) x = IdTheory.cond M.joint {i} Z x := by
      have p := markov hg M h2 x
      have eqU : B ∪ (A ∪ Z) = A ∪ B ∪ Z := by ext k; simp; tauto
      rw [eqU] at p
      rw [p, markov hg M h1 x]
    exact nestedCond M (by simp [ta, tb, tz]) (subset_insert j Z)
      (insert_subset (mem_union_left _ (mem_union_right _ hb)) subset_union_right) eq (nil _)

theorem removeSinkCond (hS : ∀ a ∈ S, ∀ i, a ∉ G i)
    (hx : Disjoint X S) (hy : Disjoint Y S) (hz : Disjoint Z S)
    (h : DSep G X Y (S ∪ Z)) : DSep G X Y Z := by
  have dir {U V : Finset (Fin n)} (hu : Disjoint U S) (hv : Disjoint V S)
      (hd : DSepDir G U V (S ∪ Z)) : DSepDir G U V Z := by
    have noS : ∀ i ∈ ancestors G (U ∪ V ∪ Z), i ∉ S := by
      intro i hi is'
      obtain ⟨w, hw, p⟩ := anc_iff_reaches.mp hi
      rcases p.cases_head with rfl | ⟨j, hij, _⟩
      · rcases mem_union.mp hw with hw | hw
        · rcases mem_union.mp hw with hw | hw
          · exact disjoint_left.mp hu hw is'
          · exact disjoint_left.mp hv hw is'
        · exact disjoint_left.mp hz hw is'
      · exact hS i is' j hij
    have ha : ancestors G (U ∪ V ∪ Z) ⊆ ancestors G (U ∪ V ∪ (S ∪ Z)) :=
      ancMono (union_subset_union Subset.rfl subset_union_right)
    have hinit : U \ Z ⊆ U \ (S ∪ Z) := by
      intro i hi
      obtain ⟨hiU, hiZ⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨hiU, by simp [disjoint_left.mp hu hiU, hiZ]⟩
    have hstep : ∀ R R', R ⊆ R' →
        addNeighbours G (ancestors G (U ∪ V ∪ Z)) Z R ⊆
        addNeighbours G (ancestors G (U ∪ V ∪ (S ∪ Z))) (S ∪ Z) R' := by
      intro R R' hR j hj
      rw [mem_addNeighbours_iff] at hj ⊢
      rcases hj with hj | ⟨hjz, i, hi, hiA, hjA, he⟩
      · exact .inl (hR hj)
      · refine .inr ⟨by simp [noS j hjA, hjz], i, hR hi, ha hiA, ha hjA, ?_⟩
        rcases he with e | e | ⟨c, hc, e⟩
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr ⟨c, ha hc, e⟩)
    apply disjoint_left.mpr
    intro i hi hiv
    obtain ⟨hivU, hivZ⟩ := mem_sdiff.mp hiv
    exact disjoint_left.mp hd (iterate_mono_subset hstep hinit (Fintype.card (Fin n)) hi)
      (mem_sdiff.mpr ⟨hivU, by simp [disjoint_left.mp hv hivU, hivZ]⟩)
  exact ⟨dir hx hy h.1, dir hy hx h.2⟩

theorem bar_under_iff (htx : t ∉ X) (hty : t ∉ Y) (htz : t ∉ Z) :
    DSep (bar G {t}) X Y (insert t Z) ↔ DSep (under G {t}) X Y Z := by
  have dir {U V : Finset (Fin n)} (hu : t ∉ U) (hv : t ∉ V) :
      DSepDir (bar G {t}) U V (insert t Z) ↔ DSepDir (under G {t}) U V Z := by
    let L1 := ancestors (bar G {t}) (U ∪ V ∪ insert t Z)
    let L2 := ancestors (under G {t}) (U ∪ V ∪ Z)
    have ht2 : t ∉ L2 := by
      intro h
      obtain ⟨w, hw, p⟩ := anc_iff_reaches.mp h
      rcases p.cases_head with rfl | ⟨j, hij, _⟩
      · simp [hu, hv, htz] at hw
      · exact (mem_sdiff.mp hij).2 (mem_singleton_self t)
    have hL : L1 = insert t L2 := by
      ext i
      simp only [mem_insert]
      constructor
      · intro hi
        by_cases it : i = t
        · exact .inl it
        · right
          obtain ⟨w, hw, p⟩ := anc_iff_reaches.mp hi
          have lift : ∀ j, Reaches (bar G {t}) i j → j ≠ t ∧ Reaches (under G {t}) i j := by
            intro j q
            induction q with
            | refl => exact ⟨it, .refl⟩
            | @tail a b _ e ih =>
              have bt : b ≠ t := by intro he; subst b; simp [bar] at e
              exact ⟨bt, ih.2.tail (mem_sdiff.mpr ⟨by simpa [bar, bt] using e, by simpa using ih.1⟩)⟩
          obtain ⟨wt, q⟩ := lift w p
          have hw' : w ∈ U ∪ V ∪ Z := by
            simp only [mem_union, mem_insert] at hw ⊢
            tauto
          exact anc_iff_reaches.mpr ⟨w, hw', q⟩
      · rintro (it | hi)
        · rw [it]; exact anc_iff_reaches.mpr ⟨t, mem_union_right _ (mem_insert_self _ _), .refl⟩
        · obtain ⟨w, hw, p⟩ := anc_iff_reaches.mp hi
          have lift : ∀ j, Reaches (under G {t}) i j → j ≠ t → Reaches (bar G {t}) i j := by
            intro j q
            induction q with
            | refl => intro _; exact .refl
            | @tail a b _ e ih =>
              intro bt
              have at' : a ≠ t := by simpa using (mem_sdiff.mp e).2
              exact (ih at').tail (by simpa [bar, bt] using (mem_sdiff.mp e).1)
          have wt : w ≠ t := by intro he; subst w; simp [hu, hv, htz] at hw
          exact anc_iff_reaches.mpr ⟨w,
            (union_subset_union Subset.rfl (subset_insert t Z)) hw, lift w p wt⟩
    have hadj (i j : Fin n) (it : i ≠ t) (jt : j ≠ t) :
        moralAdj (bar G {t}) L1 i j ↔ moralAdj (under G {t}) L2 i j := by
      simp only [moralAdj, hL, mem_insert, it, jt, false_or]
      refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
      have edge (a b : Fin n) (at' : a ≠ t) (bt : b ≠ t) :
          a ∈ bar G {t} b ↔ a ∈ under G {t} b := by
        simp [bar, under, at', bt]
      refine or_congr (edge j i jt it) (or_congr (edge i j it jt) ?_)
      constructor
      · rintro ⟨c, hc | hc, hi, hj⟩
        · subst c; simp [bar] at hi
        · have ct : c ≠ t := fun e => ht2 (e ▸ hc)
          exact ⟨c, hc, (edge i c it ct).mp hi, (edge j c jt ct).mp hj⟩
      · rintro ⟨c, hc, hi, hj⟩
        have ct : c ≠ t := fun e => ht2 (e ▸ hc)
        exact ⟨c, .inr hc, (edge i c it ct).mpr hi, (edge j c jt ct).mpr hj⟩
    have hU : U \ insert t Z = U \ Z := by
      ext i; by_cases it : i = t <;> simp [it, hu]
    have hV : V \ insert t Z = V \ Z := by
      ext i; by_cases it : i = t <;> simp [it, hv]
    have hstep (k : ℕ) :
        (addNeighbours (bar G {t}) L1 (insert t Z))^[k] (U \ insert t Z) =
        (addNeighbours (under G {t}) L2 Z)^[k] (U \ Z) ∧
        t ∉ (addNeighbours (under G {t}) L2 Z)^[k] (U \ Z) := by
      induction k with
      | zero => exact ⟨hU, by simp [hu]⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
        have nott : t ∉ addNeighbours (under G {t}) L2 Z
            ((addNeighbours (under G {t}) L2 Z)^[k] (U \ Z)) := by
          intro h
          rw [mem_addNeighbours_iff] at h
          rcases h with h | ⟨_, i, _, _, htA, _⟩
          · exact ih.2 h
          · exact ht2 htA
        refine ⟨?_, nott⟩
        ext j
        simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and, mem_insert, not_or]
        refine or_congr Iff.rfl ?_
        constructor
        · rintro ⟨⟨jt, jz⟩, i, hi, had⟩
          have it : i ≠ t := fun e => ih.2 (e ▸ hi)
          exact ⟨jz, i, hi, (hadj i j it jt).mp had⟩
        · rintro ⟨jz, i, hi, had⟩
          have it : i ≠ t := fun e => ih.2 (e ▸ hi)
          have jt : j ≠ t := fun e => ht2 (e ▸ had.2.1)
          exact ⟨⟨jt, jz⟩, i, hi, (hadj i j it jt).mpr had⟩
    change Disjoint ((addNeighbours (bar G {t}) L1 (insert t Z))^[Fintype.card (Fin n)] (U \ insert t Z))
        (V \ insert t Z) ↔
      Disjoint ((addNeighbours (under G {t}) L2 Z)^[Fintype.card (Fin n)] (U \ Z)) (V \ Z)
    rw [(hstep _).1, hV]
  exact and_congr (dir htx hty) (dir hty htx)

end GraphHelpers

section BinaryTools22
variable {n : ℕ} {G : Graph (Fin n)} {t y k v : Fin n} {A B S U Z : Finset (Fin n)}

def ValidBin22 (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  ∀ (M : Net G) (x : Fin n → Fin 2), valueOff22 M.joint t y A B x = M.effect t y x

theorem validBin22_of_validOn22 (hv : ValidOn22 G t y A B) : ValidBin22 G t y A B :=
  fun M x => hv (fun _ => 2) M x

theorem ValidBin22.sub {H : Graph (Fin n)} (hv : ValidBin22 G t y A B) (sub : H.Sub G) :
    ValidBin22 H t y A B :=
  fun M x => hv (M.lift sub) x

theorem marg_sum_bij {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (P Q : (∀ j, V j) → ℝ) (S T : Finset ι) (x y : ∀ j, V j)
    (f g : (∀ j, V j) → (∀ j, V j))
    (hf : ∀ w, (∀ i ∈ S, w i = x i) → ∀ i ∈ T, f w i = y i)
    (hg : ∀ w, (∀ i ∈ T, w i = y i) → ∀ i ∈ S, g w i = x i)
    (hfg : ∀ w, (∀ i ∈ S, w i = x i) → g (f w) = w)
    (hgf : ∀ w, (∀ i ∈ T, w i = y i) → f (g w) = w)
    (he : ∀ w, (∀ i ∈ S, w i = x i) → P w = Q (f w)) :
    marg P S x = marg Q T y := by
  unfold marg
  refine sum_nbij' f g ?_ ?_ ?_ ?_ ?_
  · intro w hw; exact mem_filter.mpr ⟨mem_univ _, hf w (mem_filter.mp hw).2⟩
  · intro w hw; exact mem_filter.mpr ⟨mem_univ _, hg w (mem_filter.mp hw).2⟩
  · intro w hw; exact hfg w (mem_filter.mp hw).2
  · intro w hw; exact hgf w (mem_filter.mp hw).2
  · intro w hw; exact he w (mem_filter.mp hw).2

theorem off_sum_bij {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (P Q : (∀ j, V j) → ℝ) (S T : Finset ι) (x y : ∀ j, V j)
    (f g : (∀ j, V j) → (∀ j, V j))
    (hf : ∀ w, (∀ i ∉ S, w i = x i) → ∀ i ∉ T, f w i = y i)
    (hg : ∀ w, (∀ i ∉ T, w i = y i) → ∀ i ∉ S, g w i = x i)
    (hfg : ∀ w, (∀ i ∉ S, w i = x i) → g (f w) = w)
    (hgf : ∀ w, (∀ i ∉ T, w i = y i) → f (g w) = w)
    (he : ∀ w, (∀ i ∉ S, w i = x i) → P w = Q (f w)) :
    ∑ w ∈ off S x, P w = ∑ w ∈ off T y, Q w := by
  refine sum_nbij' f g ?_ ?_ ?_ ?_ ?_
  · intro w hw; exact mem_off_iff.mpr (hf w (mem_off_iff.mp hw))
  · intro w hw; exact mem_off_iff.mpr (hg w (mem_off_iff.mp hw))
  · intro w hw; exact hfg w (mem_off_iff.mp hw)
  · intro w hw; exact hgf w (mem_off_iff.mp hw)
  · intro w hw; exact he w (mem_off_iff.mp hw)

theorem marg_reset_insert (hg : Acyclic G) (ho : ∀ i, v ∉ G i) (M : Net G)
    (hv : v ∉ S) (z : Fin n → Fin 2) :
    marg (reset M v).joint (insert v S) z = (1 / 2 : ℝ) * marg M.joint S z := by
  have step (w : Fin n → Fin 2) (b : Fin 2) :
      (reset M v).joint (Function.update w v b) = (reset M v).joint w := by
    rw [decomp (reset M v) v, decomp (reset M v) v]
    have h1 : (reset M v).cpt v (Function.update w v b) (Function.update w v b v) = 1 / 2 := by
      simp [reset, toss]; intro _; norm_num
    have h2 : (reset M v).cpt v w (w v) = 1 / 2 := by
      simp [reset, toss]; intro _; norm_num
    rw [h1, h2]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    have ne := ne_of_mem_erase hi
    rw [Function.update_of_ne ne]
    exact congrFun ((reset M v).local_ i _ _ fun j hj =>
      Function.update_of_ne (show j ≠ v by rintro rfl; exact ho _ hj) _ _) (w i)
  have eq (b : Fin 2) :
      marg (reset M v).joint (insert v S) (Function.update z v b) =
        marg (reset M v).joint (insert v S) z := by
    refine marg_sum_bij _ _ _ _ _ _ (fun w => Function.update w v (z v))
      (fun w => Function.update w v b) ?_ ?_ ?_ ?_ ?_
    · intro w hw i hi
      rcases mem_insert.mp hi with rfl | hi
      · simp
      · have ne : i ≠ v := by rintro rfl; contradiction
        rw [Function.update_of_ne ne, hw i (mem_insert_of_mem hi), Function.update_of_ne ne]
    · intro w hw i hi
      rcases mem_insert.mp hi with rfl | hi
      · simp
      · have ne : i ≠ v := by rintro rfl; contradiction
        rw [Function.update_of_ne ne, Function.update_of_ne ne, hw i (mem_insert_of_mem hi)]
    · intro w hw
      have e := hw v (mem_insert_self _ _)
      rw [Function.update_self] at e
      rw [Function.update_idem, ← e, Function.update_eq_self]
    · intro w hw
      have e := hw v (mem_insert_self _ _)
      rw [Function.update_idem, ← e, Function.update_eq_self]
    · intro w _
      exact (step w (z v)).symm
  have sm := sum_marg_insert (reset M v).joint hv z
  rw [Fin.sum_univ_two, eq 0, eq 1] at sm
  have same := (sameMarginSink hg ho (reset M v) M (fun i hi => by simp [reset, toss, hi]) S hv z).symm
  linarith

theorem effect_reset_sink (ho : ∀ i, v ∉ G i) (vt : v ≠ t) (vy : v ≠ y)
    (M : Net G) (x : Fin n → Fin 2) :
    (reset M v).effect t y x = M.effect t y x := by
  let N := reset M v
  have hv : v ∉ ({y} : Finset (Fin n)) := by simp [vy]
  have e (w : Fin n → Fin 2) :
      N.doJoint {t} x (Function.update w v 0) + N.doJoint {t} x (Function.update w v 1) =
      M.doJoint {t} x (Function.update w v 0) + M.doJoint {t} x (Function.update w v 1) := by
    unfold Model.doJoint
    have ht (b : Fin 2) : Function.update w v b t = x t ↔ w t = x t := by
      rw [Function.update_of_ne vt.symm]
    simp only [mem_singleton, forall_eq, ht]
    split_ifs with h
    · have memv : v ∈ (univ \ {t} : Finset (Fin n)) := by simp [vt]
      have fact (K : Net G) (b : Fin 2) :
          (∏ i ∈ univ \ {t}, K.cpt i (Function.update w v b) (Function.update w v b i)) =
          K.cpt v w b * ∏ i ∈ (univ \ {t}).erase v, K.cpt i w (w i) := by
        rw [← mul_prod_erase _ _ memv, Function.update_self]
        congr 1
        · exact congrFun (K.local_ v _ _ fun j hj =>
            Function.update_of_ne (show j ≠ v by rintro rfl; exact ho _ hj) _ _) b
        · refine prod_congr rfl fun i hi => ?_
          have ne := ne_of_mem_erase hi
          rw [Function.update_of_ne ne]
          exact congrFun (K.local_ i _ _ fun j hj =>
            Function.update_of_ne (show j ≠ v by rintro rfl; exact ho _ hj) _ _) (w i)
      rw [fact N 0, fact N 1, fact M 0, fact M 1, ← add_mul, ← add_mul]
      have n1 : N.cpt v w 0 + N.cpt v w 1 = 1 := by simpa [Fin.sum_univ_two] using N.norm v w
      have m1 : M.cpt v w 0 + M.cpt v w 1 = 1 := by simpa [Fin.sum_univ_two] using M.norm v w
      rw [n1, m1, one_mul, one_mul]
      refine prod_congr rfl fun i hi => ?_
      simp [N, reset, toss, ne_of_mem_erase hi]
    · simp
  unfold Model.effect
  rw [← sum_marg_insert (N.doJoint {t} x) hv x, ← sum_marg_insert (M.doJoint {t} x) hv x,
    Fin.sum_univ_two, Fin.sum_univ_two]
  have aux (K : Net G) (b : Fin 2) :
      marg (K.doJoint {t} x) (insert v {y}) (Function.update x v b) =
      ∑ w ∈ univ.filter (fun w : Fin n → Fin 2 => w y = x y ∧ w v = 0),
        K.doJoint {t} x (Function.update w v b) := by
    have h0 : marg (K.doJoint {t} x) (insert v {y}) (Function.update x v b) =
        marg (fun w => K.doJoint {t} x (Function.update w v b)) (insert v {y}) (Function.update x v 0) := by
      refine marg_sum_bij _ _ _ _ _ _ (fun w => Function.update w v 0)
        (fun w => Function.update w v b) ?_ ?_ ?_ ?_ ?_
      · intro w hw i hi
        rcases mem_insert.mp hi with rfl | hi
        · simp
        · obtain rfl := mem_singleton.mp hi
          rw [Function.update_of_ne vy.symm, Function.update_of_ne vy.symm]
          have := hw i (by simp); rwa [Function.update_of_ne vy.symm] at this
      · intro w hw i hi
        rcases mem_insert.mp hi with rfl | hi
        · simp
        · obtain rfl := mem_singleton.mp hi
          rw [Function.update_of_ne vy.symm, Function.update_of_ne vy.symm]
          have := hw i (by simp); rwa [Function.update_of_ne vy.symm] at this
      · intro w hw
        have h := hw v (mem_insert_self _ _)
        rw [Function.update_self] at h
        rw [Function.update_idem, ← h, Function.update_eq_self]
      · intro w hw
        have h := hw v (mem_insert_self _ _)
        rw [Function.update_self] at h
        rw [Function.update_idem, ← h, Function.update_eq_self]
      · intro w hw
        have h := hw v (mem_insert_self _ _)
        rw [Function.update_self] at h
        rw [Function.update_idem, ← h, Function.update_eq_self]
    rw [h0]
    unfold marg
    refine sum_congr ?_ (fun _ _ => rfl)
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, forall_eq_or_imp,
      forall_eq, Function.update_self, Function.update_of_ne vy.symm, and_comm]
  rw [aux N 0, aux N 1, aux M 0, aux M 1, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun w _ => e w

theorem ValidBin22.dropSinkA (hg : Acyclic G) (ho : ∀ i, v ∉ G i)
    (va : v ∉ A) (vb : v ∉ B) (vt : v ≠ t) (vy : v ≠ y)
    (hv : ValidBin22 G t y (insert v A) B) : ValidBin22 G t y A B := by
  intro M x
  let N := reset M v
  have same (S : Finset (Fin n)) (hs : v ∉ S) (z : Fin n → Fin 2) :
      marg N.joint S z = marg M.joint S z :=
    (sameMarginSink hg ho N M (fun i hi => by simp [N, reset, toss, hi]) S hs z).symm
  have cSame (U W : Finset (Fin n)) (hu : v ∉ U) (hw : v ∉ W) (z : Fin n → Fin 2) :
      IdTheory.cond N.joint U W z = IdTheory.cond M.joint U W z := by
    rw [IdTheory.cond, IdTheory.cond, same (U ∪ W) (by simp [hu, hw]), same W hw]
  have cDrop (U W : Finset (Fin n)) (hu : v ∉ U) (hw : v ∉ W) (z : Fin n → Fin 2) :
      IdTheory.cond N.joint U (insert v W) z = IdTheory.cond M.joint U W z := by
    rw [IdTheory.cond, IdTheory.cond, union_insert, marg_reset_insert hg ho M (by simp [hu, hw]),
      marg_reset_insert hg ho M hw, mul_div_mul_left _ _ (by norm_num)]
  have cHalf (U W : Finset (Fin n)) (hu : v ∉ U) (hw : v ∉ W) (z : Fin n → Fin 2) :
      IdTheory.cond N.joint (insert v U) W z = (1 / 2 : ℝ) * IdTheory.cond M.joint U W z := by
    rw [IdTheory.cond, IdTheory.cond, insert_union, marg_reset_insert hg ho M (by simp [hu, hw]), same W hw,
      mul_div_assoc]
  have h := hv N x
  rw [effect_reset_sink ho vt vy M x] at h
  rw [← h, valueOff22, valueOff22, insert_union, sum_off_insert (by simp [va, vb])]
  refine sum_congr rfl fun z _ => ?_
  have term (b : Fin 2) :
      IdTheory.cond N.joint (insert v A) {t} (Function.update z v b) *
        (IdTheory.cond N.joint B {t} (Function.update z v b) *
          ∑ w ∈ off {t} (Function.update z v b),
            IdTheory.cond N.joint {t} (insert v A) w *
              IdTheory.cond N.joint {y} (insert t (insert v (A ∪ B))) w) =
      (1 / 2 : ℝ) * (IdTheory.cond M.joint A {t} z * (IdTheory.cond M.joint B {t} z *
        ∑ w ∈ off {t} z, IdTheory.cond M.joint {t} A w * IdTheory.cond M.joint {y} (insert t (A ∪ B)) w)) := by
    rw [cHalf A {t} va (by simp [vt]), cSame B {t} vb (by simp [vt]),
      cond_congr M.joint A {t} fun i hi => Function.update_of_ne
        (show i ≠ v by rintro rfl; simp [va, vt] at hi) _ _,
      cond_congr M.joint B {t} fun i hi => Function.update_of_ne
        (show i ≠ v by rintro rfl; simp [vb, vt] at hi) _ _]
    have inner :
        (∑ w ∈ off {t} (Function.update z v b),
          IdTheory.cond N.joint {t} (insert v A) w * IdTheory.cond N.joint {y} (insert t (insert v (A ∪ B))) w) =
        ∑ w ∈ off {t} z, IdTheory.cond M.joint {t} A w * IdTheory.cond M.joint {y} (insert t (A ∪ B)) w := by
      rw [insert_comm t v]
      refine off_sum_bij _ _ _ _ _ _ (fun w => Function.update w v (z v))
        (fun w => Function.update w v b) ?_ ?_ ?_ ?_ ?_
      · intro w hw i hi
        by_cases iv : i = v
        · simp [iv]
        · rw [Function.update_of_ne iv, hw i hi, Function.update_of_ne iv]
      · intro w hw i hi
        by_cases iv : i = v
        · simp [iv]
        · rw [Function.update_of_ne iv, Function.update_of_ne iv, hw i hi]
      · intro w hw
        have e := hw v (by simp [vt])
        rw [Function.update_self] at e
        rw [Function.update_idem, ← e, Function.update_eq_self]
      · intro w hw
        have e := hw v (by simp [vt])
        rw [Function.update_idem, ← e, Function.update_eq_self]
      · intro w _
        rw [cDrop {t} A (by simp [vt]) va, cDrop {y} (insert t (A ∪ B)) (by simp [vy])
          (by simp [vt, va, vb])]
        congr 1
        · exact cond_congr M.joint {t} A fun i hi =>
            (Function.update_of_ne (show i ≠ v by rintro rfl; simp [vt, va] at hi) _ _).symm
        · exact cond_congr M.joint {y} (insert t (A ∪ B)) fun i hi =>
            (Function.update_of_ne (show i ≠ v by rintro rfl; simp [vy, vt, va, vb] at hi) _ _).symm
    rw [inner]; ring
  rw [Fin.sum_univ_two, term 0, term 1]
  ring

theorem ValidBin22.dropSinkB (hg : Acyclic G) (ho : ∀ i, v ∉ G i)
    (va : v ∉ A) (vb : v ∉ B) (vt : v ≠ t) (vy : v ≠ y)
    (hv : ValidBin22 G t y A (insert v B)) : ValidBin22 G t y A B := by
  intro M x
  let N := reset M v
  have same (S : Finset (Fin n)) (hs : v ∉ S) (z : Fin n → Fin 2) :
      marg N.joint S z = marg M.joint S z :=
    (sameMarginSink hg ho N M (fun i hi => by simp [N, reset, toss, hi]) S hs z).symm
  have cSame (U W : Finset (Fin n)) (hu : v ∉ U) (hw : v ∉ W) (z : Fin n → Fin 2) :
      IdTheory.cond N.joint U W z = IdTheory.cond M.joint U W z := by
    rw [IdTheory.cond, IdTheory.cond, same (U ∪ W) (by simp [hu, hw]), same W hw]
  have cDrop (U W : Finset (Fin n)) (hu : v ∉ U) (hw : v ∉ W) (z : Fin n → Fin 2) :
      IdTheory.cond N.joint U (insert v W) z = IdTheory.cond M.joint U W z := by
    rw [IdTheory.cond, IdTheory.cond, union_insert, marg_reset_insert hg ho M (by simp [hu, hw]),
      marg_reset_insert hg ho M hw, mul_div_mul_left _ _ (by norm_num)]
  have cHalf (U W : Finset (Fin n)) (hu : v ∉ U) (hw : v ∉ W) (z : Fin n → Fin 2) :
      IdTheory.cond N.joint (insert v U) W z = (1 / 2 : ℝ) * IdTheory.cond M.joint U W z := by
    rw [IdTheory.cond, IdTheory.cond, insert_union, marg_reset_insert hg ho M (by simp [hu, hw]), same W hw,
      mul_div_assoc]
  have h := hv N x
  rw [effect_reset_sink ho vt vy M x] at h
  rw [← h, valueOff22, valueOff22, union_insert, sum_off_insert (by simp [va, vb])]
  refine sum_congr rfl fun z _ => ?_
  have term (b : Fin 2) :
      IdTheory.cond N.joint A {t} (Function.update z v b) *
        (IdTheory.cond N.joint (insert v B) {t} (Function.update z v b) *
          ∑ w ∈ off {t} (Function.update z v b),
            IdTheory.cond N.joint {t} A w *
              IdTheory.cond N.joint {y} (insert t (insert v (A ∪ B))) w) =
      (1 / 2 : ℝ) * (IdTheory.cond M.joint A {t} z * (IdTheory.cond M.joint B {t} z *
        ∑ w ∈ off {t} z, IdTheory.cond M.joint {t} A w * IdTheory.cond M.joint {y} (insert t (A ∪ B)) w)) := by
    rw [cSame A {t} va (by simp [vt]), cHalf B {t} vb (by simp [vt]),
      cond_congr M.joint A {t} fun i hi => Function.update_of_ne
        (show i ≠ v by rintro rfl; simp [va, vt] at hi) _ _,
      cond_congr M.joint B {t} fun i hi => Function.update_of_ne
        (show i ≠ v by rintro rfl; simp [vb, vt] at hi) _ _]
    have inner :
        (∑ w ∈ off {t} (Function.update z v b),
          IdTheory.cond N.joint {t} A w * IdTheory.cond N.joint {y} (insert t (insert v (A ∪ B))) w) =
        ∑ w ∈ off {t} z, IdTheory.cond M.joint {t} A w * IdTheory.cond M.joint {y} (insert t (A ∪ B)) w := by
      rw [insert_comm t v]
      refine off_sum_bij _ _ _ _ _ _ (fun w => Function.update w v (z v))
        (fun w => Function.update w v b) ?_ ?_ ?_ ?_ ?_
      · intro w hw i hi
        by_cases iv : i = v
        · simp [iv]
        · rw [Function.update_of_ne iv, hw i hi, Function.update_of_ne iv]
      · intro w hw i hi
        by_cases iv : i = v
        · simp [iv]
        · rw [Function.update_of_ne iv, Function.update_of_ne iv, hw i hi]
      · intro w hw
        have e := hw v (by simp [vt])
        rw [Function.update_self] at e
        rw [Function.update_idem, ← e, Function.update_eq_self]
      · intro w hw
        have e := hw v (by simp [vt])
        rw [Function.update_idem, ← e, Function.update_eq_self]
      · intro w _
        rw [cSame {t} A (by simp [vt]) va, cDrop {y} (insert t (A ∪ B)) (by simp [vy])
          (by simp [vt, va, vb])]
        congr 1
        · exact cond_congr M.joint {t} A fun i hi =>
            (Function.update_of_ne (show i ≠ v by rintro rfl; simp [vt, va] at hi) _ _).symm
        · exact cond_congr M.joint {y} (insert t (A ∪ B)) fun i hi =>
            (Function.update_of_ne (show i ≠ v by rintro rfl; simp [vy, vt, va, vb] at hi) _ _).symm
    rw [inner]; ring
  rw [Fin.sum_univ_two, term 0, term 1]
  ring

theorem ValidBin22.dropSinksA (hg : Acyclic G) (hU : U ⊆ A)
    (ho : ∀ u ∈ U, ∀ i, u ∉ G i) (ta : t ∉ A) (ya : y ∉ A) (ab : Disjoint A B)
    (hv : ValidBin22 G t y A B) : ValidBin22 G t y (A \ U) B := by
  induction U using Finset.induction_on generalizing A with
  | empty => simpa using hv
  | @insert v S hvS ih =>
    have hvA : v ∈ A := hU (mem_insert_self _ _)
    have hS : S ⊆ A \ {v} := fun u hu => mem_sdiff.mpr
      ⟨hU (mem_insert_of_mem hu), by simp [ne_of_mem_of_not_mem hu hvS]⟩
    have hv' : ValidBin22 G t y (A \ {v}) B := by
      apply ValidBin22.dropSinkA hg (ho v (mem_insert_self _ _))
        (by simp) (disjoint_left.mp ab hvA) (ne_of_mem_of_not_mem hvA ta)
        (ne_of_mem_of_not_mem hvA ya)
      rwa [← erase_eq, insert_erase hvA]
    have eq : A \ insert v S = (A \ {v}) \ S := by
      ext i; simp; tauto
    rw [eq]
    exact ih hS (fun u hu => ho u (mem_insert_of_mem hu))
      (fun h => ta (sdiff_subset h)) (fun h => ya (sdiff_subset h))
      (ab.mono_left sdiff_subset) hv'

noncomputable def resetSet (M : Net G) (U : Finset (Fin n)) : Net G where
  cpt i z v := if i ∈ U then 1 / 2 else M.cpt i z v
  local_ i z w h := by
    by_cases hi : i ∈ U
    · simp [hi]
    · simp only [hi, ite_false, M.local_ i z w h]
  pos i z v := by
    by_cases hi : i ∈ U
    · simp [hi]
    · simp only [hi, ite_false]; exact M.pos i z v
  norm i z := by
    by_cases hi : i ∈ U
    · simp [hi]
    · simp only [hi, ite_false]; exact M.norm i z

theorem Net.ext {M N : Net G} (h : M.cpt = N.cpt) : M = N := by
  cases M; cases N; simpa using h

theorem resetSet_empty (M : Net G) : resetSet M ∅ = M :=
  Net.ext (by funext i z b; simp [resetSet])

theorem resetSet_insert (M : Net G) (v : Fin n) (U : Finset (Fin n)) :
    resetSet M (insert v U) = reset (resetSet M U) v := by
  apply Net.ext
  funext i z b
  by_cases iv : i = v
  · simp [resetSet, reset, toss, iv]; intro _; norm_num
  · simp [resetSet, reset, toss, iv]

theorem marg_resetSet_disj (hg : Acyclic G) (ho : ∀ u ∈ U, ∀ i, u ∉ G i)
    (M : Net G) (dis : Disjoint U S) (z : Fin n → Fin 2) :
    marg (resetSet M U).joint S z = marg M.joint S z := by
  induction U using Finset.induction_on with
  | empty => rw [resetSet_empty]
  | @insert v U hv ih =>
    rw [resetSet_insert]
    have h1 := (sameMarginSink hg (ho v (mem_insert_self _ _))
      (reset (resetSet M U) v) (resetSet M U) (fun i hi => by simp [reset, toss, hi])
      S (disjoint_left.mp dis (mem_insert_self _ _)) z).symm
    exact h1.trans (ih (fun u hu => ho u (mem_insert_of_mem hu))
      (dis.mono_left (subset_insert _ _)))

theorem marg_resetSet (hg : Acyclic G) (ho : ∀ u ∈ U, ∀ i, u ∉ G i)
    (M : Net G) (hU : U' ⊆ U) (dis : Disjoint U S) (z : Fin n → Fin 2) :
    marg (resetSet M U).joint (U' ∪ S) z = (1 / 2 : ℝ) ^ U'.card * marg M.joint S z := by
  induction U' using Finset.induction_on with
  | empty =>
    simp [marg_resetSet_disj hg ho M dis z]
  | @insert v U' hv ih =>
    have hvU : v ∈ U := hU (mem_insert_self _ _)
    have hvS : v ∉ S := disjoint_left.mp dis hvU
    have eqR : resetSet M U = reset (resetSet M U) v := by
      have h := resetSet_insert M v U
      rwa [insert_eq_of_mem hvU] at h
    rw [insert_union, eqR, marg_reset_insert hg (ho v hvU) (resetSet M U) (by simp [hv, hvS]),
      ih (fun u hu => hU (mem_insert_of_mem hu)), card_insert_of_notMem hv, pow_succ']
    ring

theorem margFix22 (M : Net G) (hk : k ∉ B) (z : Fin n → Fin 2) (u : Fin 2) :
    marg M.joint (insert k B) (Function.update z k u) =
    ∑ a ∈ univ.filter (fun a : Fin n → Fin 2 => ∀ i ∈ insert k B, a i = z i),
      M.joint (Function.update a k u) := by
  unfold marg
  simp only [sum_filter, mem_insert, forall_eq_or_imp, Function.update_self]
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun a => Function.update a k (z k)) (fun a => Function.update a k u)
    ?_ ?_ ?_ ?_ ?_
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _, Function.update_self _ _ _, fun i hi => ?_⟩
    have ne : i ≠ k := by rintro rfl; contradiction
    rw [Function.update_of_ne ne, (mem_filter.mp ha).2.2 i hi, Function.update_of_ne ne]
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _, Function.update_self _ _ _, fun i hi => ?_⟩
    have ne : i ≠ k := by rintro rfl; contradiction
    rw [Function.update_of_ne ne, Function.update_of_ne ne, (mem_filter.mp ha).2.2 i hi]
  · intro a ha
    rw [Function.update_idem, ← (mem_filter.mp ha).2.1, Function.update_eq_self]
  · intro a ha
    rw [Function.update_idem, ← (mem_filter.mp ha).2.1, Function.update_eq_self]
  · intro a ha
    rw [Function.update_idem, ← (mem_filter.mp ha).2.1, Function.update_eq_self]

theorem shiftAll (M : Net G) (ho : ∀ i, k ∉ G i) :
    ∃ (N : Net G) (d : ℝ), 0 < d ∧
      (∀ z, 2 * d ≤ M.cpt k z 0) ∧
      (∀ s : ℝ, ∀ S : Finset (Fin n), k ∉ S → ∀ z : Fin n → Fin 2,
        marg (line M N s) (insert k S) z = marg M.joint (insert k S) z -
          (if z k = 0 then s * d else -(s * d)) * marg M.joint S z) ∧
      (∀ s : ℝ, ∀ S : Finset (Fin n), k ∉ S → ∀ z : Fin n → Fin 2,
        marg (line M N s) S z = marg M.joint S z) := by
  obtain ⟨a, _, ha⟩ := univ.exists_min_image (fun z => M.cpt k z 0) ⟨nil _, mem_univ _⟩
  let d := M.cpt k a 0 / 2
  have hd : 0 < d := half_pos (M.pos k a 0)
  have hmin (z) : 2 * d ≤ M.cpt k z 0 := by
    have := ha z (mem_univ _)
    unfold d; linarith
  have h (z) : 0 < M.cpt k z 0 - d ∧ M.cpt k z 0 - d < 1 := by
    have e := M.norm k z
    rw [Fin.sum_univ_two] at e
    unfold d
    constructor <;> linarith only [M.pos k a 0, ha z (mem_univ _), M.pos k z 1, e]
  let N := toss M k (fun z => M.cpt k z 0 - d)
    (fun z w e => by rw [M.local_ _ _ _ e]) h
  have en (s : ℝ) (z : Fin n → Fin 2) :
      blend s (M.cpt k z (z k)) (N.cpt k z (z k)) =
      M.cpt k z (z k) - (if z k = 0 then s * d else -(s * d)) := by
    have e := M.norm k z
    rw [Fin.sum_univ_two] at e
    simp only [N, toss, ite_true, blend]
    rcases (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide) (z k) with h' | h'
    · rw [h', ite_eq_left rfl, ite_eq_left rfl]; linarith
    · rw [h', ite_eq_right (by decide), ite_eq_right (by decide)]
      linarith only [congrArg (fun q => s * q) e]
  have ep (s : ℝ) (z : Fin n → Fin 2) :
      line M N s z = M.joint z -
      (if z k = 0 then s * d else -(s * d)) *
        (M.joint (Function.update z k 0) + M.joint (Function.update z k 1)) := by
    let q := ∏ i ∈ univ.erase k, M.cpt i z (z i)
    have f (b : Fin 2) : M.joint (Function.update z k b) = M.cpt k z b * q := by
      have e (i) : M.cpt i (Function.update z k b) = M.cpt i z :=
        M.local_ _ _ _ fun j hj => Function.update_of_ne
          (show j ≠ k by rintro rfl; exact ho _ hj) _ _
      rw [decomp M k, e, Function.update_self]
      congr 1
      exact prod_congr rfl fun i hi => by rw [e, Function.update_of_ne (ne_of_mem_erase hi)]
    have eq : (∏ i ∈ univ.erase k, blend s (M.cpt i z (z i)) (N.cpt i z (z i))) = q := by
      apply prod_congr rfl
      intro i hi
      simp [N, toss, ne_of_mem_erase hi, blend]
      ring
    have e := M.norm k z
    rw [Fin.sum_univ_two] at e
    rw [line, ← mul_prod_erase _ _ (mem_univ k), eq, en, f, f, ← add_mul, e, one_mul,
      decomp M k, sub_mul]
  have main (s : ℝ) (S : Finset (Fin n)) (hs : k ∉ S) (z : Fin n → Fin 2) :
      marg (line M N s) (insert k S) z = marg M.joint (insert k S) z -
        (if z k = 0 then s * d else -(s * d)) * marg M.joint S z := by
    rw [← sum_marg_insert M.joint hs z, Fin.sum_univ_two, margFix22 M hs, margFix22 M hs]
    unfold marg
    simp only [sum_filter, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : ∀ i ∈ insert k S, w i = z i
    · simp only [ite_eq_left hw, ep, hw k (mem_insert_self _ _)]
    · simp only [ite_eq_right hw, add_zero, mul_zero, sub_zero]
  refine ⟨N, d, hd, hmin, main, ?_⟩
  intro s S hs z
  rw [← sum_marg_insert (line M N s) hs, Fin.sum_univ_two, main s _ hs, main s _ hs]
  have e := sum_marg_insert M.joint hs z
  rw [Fin.sum_univ_two] at e
  simp only [Function.update_self, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false,
    show ∀ b : Fin 2, marg M.joint S (Function.update z k b) = marg M.joint S z from
      fun b => marg_congr _ _ fun i hi => Function.update_of_ne
        (show i ≠ k by rintro rfl; contradiction) _ _]
  linarith only [e]

theorem cond_ge_min_sink (M : Net G) (ho : ∀ i, k ∉ G i) (d : ℝ)
    (hmin : ∀ z, 2 * d ≤ M.cpt k z 0) (hk : k ∉ S) (z : Fin n → Fin 2) (hz : z k = 0) :
    2 * d ≤ IdTheory.cond M.joint {k} S z := by
  rw [IdTheory.cond, singleton_union, le_div_iff₀ (netPos M S z)]
  rw [← sum_marg_insert M.joint hk z, Fin.sum_univ_two, margFix22 M hk, margFix22 M hk]
  have eq0 : marg M.joint (insert k S) z =
      ∑ a ∈ univ.filter (fun a : Fin n → Fin 2 => ∀ i ∈ insert k S, a i = z i),
        M.joint (Function.update a k 0) := by
    have h := margFix22 M hk z 0
    rwa [← hz, Function.update_eq_self, hz] at h
  rw [eq0, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun w _ => ?_
  let q := ∏ i ∈ univ.erase k, M.cpt i w (w i)
  have hq : 0 ≤ q := prod_nonneg fun i _ => (M.pos i w (w i)).le
  have f (b : Fin 2) : M.joint (Function.update w k b) = M.cpt k w b * q := by
    have e (i) : M.cpt i (Function.update w k b) = M.cpt i w :=
      M.local_ _ _ _ fun j hj => Function.update_of_ne
        (show j ≠ k by rintro rfl; exact ho _ hj) _ _
    rw [decomp M k, e, Function.update_self]
    congr 1
    exact prod_congr rfl fun i hi => by rw [e, Function.update_of_ne (ne_of_mem_erase hi)]
  rw [f 0, f 1, ← add_mul]
  have e := M.norm k w
  rw [Fin.sum_univ_two] at e
  rw [e, one_mul]
  exact mul_le_mul_of_nonneg_right (hmin w) hq

def toggle (k : Fin n) (z : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i => if i = k then flipBit (z i) else z i

def toggleE (k : Fin n) : (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun := toggle k
  invFun := toggle k
  left_inv x := by funext i; by_cases h : i = k <;> simp [toggle, h, flipBit_flipBit]
  right_inv x := by funext i; by_cases h : i = k <;> simp [toggle, h, flipBit_flipBit]

theorem flipLaw (M : Net G) (k : Fin n) :
    ∃ N : Net G, ∀ S z, marg N.joint S z = marg M.joint S (toggle k z) := by
  let N : Net G := {
    cpt := fun i z u => M.cpt i (toggle k z) (if i = k then flipBit u else u)
    local_ := by
      intro i z w e
      have h : M.cpt i (toggle k z) = M.cpt i (toggle k w) :=
        M.local_ _ _ _ fun j hj => by simp [toggle, e j hj]
      rw [h]
    pos := fun _ _ _ => M.pos _ _ _
    norm := by
      intro i z
      have h := M.norm i (toggle k z)
      by_cases e : i = k
      · rw [Fin.sum_univ_two] at h ⊢; simpa [e, flipBit, add_comm] using h
      simpa [e] using h }
  refine ⟨N, fun S z => ?_⟩
  unfold marg
  rw [sum_filter, sum_filter]
  apply Fintype.sum_equiv (toggleE k)
  intro w
  have eq : toggleE k w = toggle k w := rfl
  rw [eq]
  have same (i) : toggle k w i = toggle k z i ↔ w i = z i := by
    by_cases e : i = k
    · simp only [toggle, e, ite_true]
      exact (show Function.Involutive flipBit from flipBit_flipBit).injective.eq_iff
    simp [toggle, e]
  split_ifs with h h' h'
  · rfl
  · exact (h' (fun i hi => (same i).mpr (h i hi))).elim
  · exact (h (fun i hi => (same i).mp (h' i hi))).elim
  · rfl

theorem genCondNe (G : Graph (Fin n)) (k : Fin n) (U V : Finset (Fin n))
    (x y : Fin n → Fin 2) :
    Generic G (fun M => IdTheory.cond M.joint {k} U x ≠ IdTheory.cond M.joint {k} V y) := by
  apply genLaw _ (fun P => marg P ({k} ∪ U) x * marg P V y - marg P ({k} ∪ V) y * marg P U x)
  · intro M
    rw [IdTheory.cond, IdTheory.cond, ne_eq, div_eq_div_iff (massPos M _ _) (massPos M _ _), ne_eq, sub_eq_zero]
  · exact fun M N => ((margPoly M N _ _).mul (margPoly M N _ _)).sub
      ((margPoly M N _ _).mul (margPoly M N _ _))

theorem differs (hg : Acyclic G) (ht : t ∉ Z) (hk : k ∈ Z) (ka : k ∉ A)
    (h : ¬ DSep G {t} {k} (Z.erase k)) :
    ∃ M : Net G, IdTheory.cond M.joint {t} Z (nil _) ≠ IdTheory.cond M.joint {t} A (nil _) := by
  by_contra! he
  have kt := ne_of_mem_of_not_mem hk ht
  apply h
  apply Binary.distinguish hg ht hk (z := toggle k (nil _)) (by simp [toggle, nil, flipBit])
  intro M
  obtain ⟨N, hn⟩ := flipLaw M k
  have e := he N
  unfold IdTheory.cond at e
  rw [hn, hn, hn, hn] at e
  rw [he M]
  conv_rhs => unfold IdTheory.cond; rw [e]
  apply cond_congr
  intro i hi
  exact (ite_eq_right (ne_of_mem_of_not_mem hi
    (by simp [kt, ka] : k ∉ ({t} : Finset _) ∪ A))).symm

theorem field_quad {a b c d e f t : ℝ} (ht : t ≠ 0) :
    a * b * c * d / (e * f) = t ^ 2 * (a / t * (b / t * (c / f * (d / e)))) := by
  have h : t ^ 2 * (t⁻¹ * t⁻¹) = 1 := by
    rw [sq, ← mul_assoc, mul_assoc t t, mul_inv_cancel₀ ht, mul_one, mul_inv_cancel₀ ht]
  simp only [div_eq_mul_inv, mul_inv]
  calc a * b * c * d * (e⁻¹ * f⁻¹)
      = (t ^ 2 * (t⁻¹ * t⁻¹)) * (a * b * c * d * (e⁻¹ * f⁻¹)) := by rw [h, one_mul]
    _ = t ^ 2 * (a * t⁻¹ * (b * t⁻¹ * (c * f⁻¹ * (d * e⁻¹)))) := by ring

theorem isolateResidue {κ : Type} [DecidableEq κ] (P Q : Finset κ)
    (L : ℝ → ℝ) (N : κ → ℝ → ℝ) (c : κ → ℝ) (N' D : κ → ℝ → ℝ) (g : ℝ → ℝ) (u : ℝ)
    (hL : Poly L) (hg : Poly g) (hN : ∀ i, Poly (N i))
    (hN' : ∀ j, Poly (N' j)) (hD : ∀ j, Poly (D j))
    (he : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      (∑ i ∈ P, N i s / (L s * c i)) + (∑ j ∈ Q, N' j s / D j s) = g s)
    (hpL : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → L s ≠ 0)
    (_hpc : ∀ i ∈ P, c i ≠ 0)
    (hpD : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ j ∈ Q, D j s ≠ 0)
    (hLu : L u = 0) (hDu : ∀ j ∈ Q, D j u ≠ 0) :
    ∑ i ∈ P, N i u / c i = 0 := by
  let prodD (s : ℝ) := ∏ j ∈ Q, D j s
  have hpprod : Poly prodD := prodP Q D (fun j _ => hD j)
  let f (s : ℝ) :=
    (∑ i ∈ P, N i s * (c i)⁻¹) * prodD s +
    L s * (∑ j ∈ Q, N' j s * ∏ k ∈ Q.erase j, D k s) -
    L s * g s * prodD s
  have pf : Poly f :=
    (((sumP P (fun i s => N i s * (c i)⁻¹) fun i _ => (hN i).mul (const _)).mul hpprod).add
      (hL.mul (sumP Q (fun j s => N' j s * ∏ k ∈ Q.erase j, D k s)
        fun j _ => (hN' j).mul (prodP _ D fun k _ => hD k)))).sub
      ((hL.mul hg).mul hpprod)
  have hf : ∀ s ∈ {s : ℝ | 0 ≤ s ∧ s ≤ 1}, f s = 0 := by
    intro s hs
    have h1 := he s hs.1 hs.2
    have hl := hpL s hs.1 hs.2
    have hq (j) (hj : j ∈ Q) := hpD s hs.1 hs.2 j hj
    have e1 : L s * (∑ i ∈ P, N i s / (L s * c i)) = ∑ i ∈ P, N i s * (c i)⁻¹ := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [div_eq_mul_inv, mul_inv, mul_left_comm, mul_inv_cancel_left₀ hl]
    have e2 : prodD s * (∑ j ∈ Q, N' j s / D j s) =
        ∑ j ∈ Q, N' j s * ∏ k ∈ Q.erase j, D k s := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      unfold prodD
      rw [← mul_prod_erase Q (fun k => D k s) hj, mul_comm (D j s), mul_assoc,
        mul_div_cancel₀ _ (hq j hj), mul_comm]
    have h2 := congrArg (fun q => L s * prodD s * q) h1
    rw [mul_add] at h2
    have lhs1 : L s * prodD s * (∑ i ∈ P, N i s / (L s * c i)) =
        (∑ i ∈ P, N i s * (c i)⁻¹) * prodD s := by
      rw [mul_comm (L s) (prodD s), mul_assoc, e1, mul_comm]
    have lhs2 : L s * prodD s * (∑ j ∈ Q, N' j s / D j s) =
        L s * (∑ j ∈ Q, N' j s * ∏ k ∈ Q.erase j, D k s) := by
      rw [mul_assoc, e2]
    rw [lhs1, lhs2] at h2
    unfold f
    linarith
  have ef := pf.zero infiniteLine hf u
  unfold f at ef
  rw [hLu, zero_mul, add_zero, zero_mul, zero_mul, sub_zero] at ef
  have hpu : prodD u ≠ 0 := prod_ne_zero_iff.mpr hDu
  have hz := (mul_eq_zero.mp ef).resolve_right hpu
  simpa only [← div_eq_mul_inv] using hz

theorem effect_eq_marg_of_no_reach (hg : Acyclic G) (M : Net G)
    (nt : t ∉ ancestors G {y}) (x : Fin n → Fin 2) :
    M.effect t y x = marg M.joint {y} x := by
  let S := ancestors G {y}
  have hS : ∀ i ∈ S, G i ⊆ S := fun i hi j hj =>
    anc_iff_reaches.mpr (by
      obtain ⟨w, hw, p⟩ := anc_iff_reaches.mp hi
      exact ⟨w, hw, p.head hj⟩)
  have hyS : ({y} : Finset (Fin n)) ⊆ S := by
    intro i hi; exact anc_iff_reaches.mpr ⟨i, hi, .refl⟩
  have drop (K : (i : Fin n) → (Fin n → Fin 2) → Fin 2 → ℝ)
      (hK : ∀ i w w', (∀ j ∈ G i, w j = w' j) → K i w = K i w')
      (hn : ∀ i w, ∑ b, K i w b = 1)
      (W : Finset (Fin n)) (hW : Disjoint S W) :
      (∑ z ∈ off ((S \ {y}) ∪ W) x, ∏ i ∈ S ∪ W, K i z (z i)) =
      ∑ z ∈ off (S \ {y}) x, ∏ i ∈ S, K i z (z i) :=
    S23.Nine.sum_drop_nonancestors hg K hK hn S (S \ {y}) hS sdiff_subset x W hW
  have eq1 : marg M.joint {y} x = ∑ z ∈ off (S \ {y}) x, ∏ i ∈ S, M.cpt i z (z i) := by
    have h := drop M.cpt M.local_ M.norm (univ \ S)
      (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi)
    have hu : S \ {y} ∪ (univ \ S) = univ \ {y} := by
      ext i; simp only [mem_union, mem_sdiff, mem_univ, true_and]
      have : i ∈ ({y} : Finset (Fin n)) → i ∈ S := fun q => hyS q
      tauto
    rw [hu, show S ∪ (univ \ S) = univ by ext; simp] at h
    rw [← h]; unfold marg off Model.joint
    apply sum_congr _ (fun _ _ => rfl); ext z; simp
  have eq2 : M.effect t y x = ∑ z ∈ off (S \ {y}) x, ∏ i ∈ S, M.cpt i z (z i) := by
    let K : (i : Fin n) → (Fin n → Fin 2) → Fin 2 → ℝ :=
      fun i w b => if i = t then (if b = x t then 1 else 0) else M.cpt i w b
    have hK : ∀ i w w', (∀ j ∈ G i, w j = w' j) → K i w = K i w' := by
      intro i w w' h
      by_cases it : i = t
      · simp [K, it]
      · simp only [K, it, ite_false]; exact M.local_ i w w' h
    have hn : ∀ i w, ∑ b, K i w b = 1 := by
      intro i w
      by_cases it : i = t
      · simp [K, it]
      · simp only [K, it, ite_false]; exact M.norm i w
    have h := drop K hK hn (univ \ S)
      (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi)
    have hu : S \ {y} ∪ (univ \ S) = univ \ {y} := by
      ext i; simp only [mem_union, mem_sdiff, mem_univ, true_and]
      have : i ∈ ({y} : Finset (Fin n)) → i ∈ S := fun q => hyS q
      tauto
    rw [hu, show S ∪ (univ \ S) = univ by ext; simp] at h
    have hS_eq : (∑ z ∈ off (S \ {y}) x, ∏ i ∈ S, K i z (z i)) =
        ∑ z ∈ off (S \ {y}) x, ∏ i ∈ S, M.cpt i z (z i) := by
      refine sum_congr rfl fun z _ => prod_congr rfl fun i hi => ?_
      have it : i ≠ t := fun e => nt (e ▸ hi)
      simp [K, it]
    rw [← hS_eq, ← h]
    unfold Model.effect marg off Model.doJoint
    refine sum_congr (by ext z; simp) fun z _ => ?_
    rw [← mul_prod_erase univ (fun i => K i z (z i)) (mem_univ t)]
    simp only [K, ite_true, mem_singleton, forall_eq, erase_eq]
    split_ifs with hzt
    · rw [one_mul]
      refine prod_congr rfl fun i hi => ?_
      simp [show i ≠ t from fun e => (mem_sdiff.mp hi).2 (mem_singleton.mpr e)]
    · rw [zero_mul]
  rw [eq2, eq1]

end BinaryTools22

section Step1_NoDescA22
variable {n : ℕ} {G : Graph (Fin n)} {t y u : Fin n}
  {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

/-- If t is an ancestor of A, any outcome family avoiding B stays inside An(A). -/
theorem anc_A_family_in_A22 (ty : t ≠ y) (ht : t ∉ A ∪ B)
    (_hy : y ∉ A ∪ B) (ta : t ∈ ancestors G A)
    (live : Live G (insert t (A ∪ B)) y u)
    (noB : ∀ b ∈ B, ¬ Touch G (insert t (A ∪ B)) u b) :
    ∀ c, Link G (insert t (A ∪ B)) u c → c ∈ ancestors G A := by
  classical
  let S := insert t (A ∪ B)
  have initial (c) (hc : c ∈ S) : Link G S u c → c ∈ ancestors G A := by
    intro lc
    rcases mem_insert.mp hc with rfl | hc
    · exact ta
    rcases mem_union.mp hc with ha | hb
    · exact seed_mem_ancestors _ _ ha
    · exact (noB c hb ⟨c, lc, mem_insert_self _ _⟩).elim
  have classify : ∀ c ∈ ancestors G S, c ∈ ancestors G S ∧
      (Link G S u c → c ∈ ancestors G A) := by
    refine back_prop G S
      (fun c => c ∈ ancestors G S ∧ (Link G S u c → c ∈ ancestors G A))
      (fun c hc => ⟨seed_mem_ancestors _ _ hc, initial c hc⟩) ?_
    intro c ih j hj
    refine ⟨ancestors_parent_closed G S ih.1 hj, ?_⟩
    intro lj
    by_cases js : j ∈ S
    · exact initial j js lj
    have lc := (Link.edge live.1 c ih.1 j hj js).mp lj
    exact ancestors_parent_closed G A (ih.2 lc) hj
  intro c lc
  exact (classify c (lc.mem live.1)).2 lc

/-- If t reaches A, validity forces Y ⊥ T | A, B unconditionally. -/
theorem outcome_sep_if_ancestor_A22 (ty : t ≠ y) (ht : t ∉ A ∪ B)
    (hy : y ∉ A ∪ B) (ab : Disjoint A B)
    (hv : ValidOn22 G t y A B) (ta : t ∈ ancestors G A) :
    DSep G {y} {t} (A ∪ B) := by
  classical
  by_contra hn
  obtain ⟨u, live, touch, _, noB⟩ := component22 ty ht hy ab hv hn
  let S := insert t (A ∪ B)
  have us : u ∉ S := outside (by simp [S, ty.symm, hy]) live.2
  have all := anc_A_family_in_A22 ty ht hy ta live noB
  obtain ⟨c, lc, tc⟩ := touch
  have uy : S23.Nine.Reach (under G (A ∪ B)) u y := by
    apply reach_mono (H := under G (A ∪ B)) ?_ live.2
    intro i j hj
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,
      fun h => (mem_sdiff.mp hj).2 (mem_insert_of_mem h)⟩
  apply no_ancestral_bridge22 ty ht hy hv
    (seed_mem_ancestors _ _ (mem_singleton_self t)) ta uy
  intro P pt pcl
  have smaller (i) (hi : i ∉ S) : i ∉ A ∪ B := fun h => hi (mem_insert_of_mem h)
  let Q (c) := ∀ i ∈ insert c (G c), i ∉ S → P i
  let K (c) := Link G S u c → Q c
  have eq (c) (l : Link G S u c) (i) (hi : i ∈ insert c (G c)) (ni : i ∉ S) :
      Q c ↔ P i := by
    refine ⟨fun h => h i hi ni, ?_⟩
    intro pi j hj nj
    exact (pcl c (all c l) i hi (smaller i ni) j hj (smaller j nj)).mp pi
  have sh : Shut G S K := by
    intro c hc j hj nj
    have edge := Link.edge live.1 c hc j hj nj
    constructor
    · intro kj l
      have lj := edge.mpr l
      have pj : P j := (eq j lj j (mem_insert_self _ _) nj).mp (kj lj)
      exact (eq c l j (mem_insert_of_mem hj) nj).mpr pj
    · intro kc l
      have lc := edge.mp l
      have pj : P j := (eq c lc j (mem_insert_of_mem hj) nj).mp (kc lc)
      exact (eq j l j (mem_insert_self _ _) nj).mpr pj
  have kc : K c := by
    intro l i hi ni
    exact (pcl c (all c l) t tc ht i hi (smaller i ni)).mp pt
  have ku : K u := lc.symm K sh kc
  exact ku (fun _ _ h => h) u (mem_insert_self _ _) us

theorem no_ancestor_A22 (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (nw1 : ¬ W_1.HoldsSets G R) : t ∉ ancestors G (R 2) := by
  intro ta
  obtain ⟨ty, ntA, ntB, nyA, nyB, ab⟩ := apart hr
  have d := outcome_sep_if_ancestor_A22 ty (by simp [ntA, ntB]) (by simp [nyA, nyB])
    ab (validOn22_of_binding hr hv) ta
  apply nw1
  simpa [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment, hr.outcome]
    using (Or.inl d : DSep G {y} {t} (R 2 ∪ R 3) ∨ DSep G {t} (R 3) (R 2))

end Step1_NoDescA22

section Step2_UnderSep22
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
  {A B Z : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

/-- On K = under (under G {t}) A, the residual outcome family in component22
    rules out DSep K {t} {y} B. -/
theorem not_under_sep_B22 (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (nw1 : ¬ W_1.HoldsSets G R) :
    ¬ DSep (under (under G {t}) (R 2)) {t} {y} (R 3) := by
  classical
  obtain ⟨ty, ta, tb, ya, yb, ab⟩ := apart hr
  let A := R 2
  let B := R 3
  let U := under G {t}
  let K := under U A
  have ht : t ∉ A ∪ B := by simp [A, B, ta, tb]
  have hy : y ∉ A ∪ B := by simp [A, B, ya, yb]
  have hsub : K.Sub G := fun i => (underSub U A i).trans (underSub G {t} i)
  have hvalid : ValidOn22 K t y A B := (validOn22_of_binding hr hv).sub hsub
  have nty_G : ¬ DSep G {y} {t} (A ∪ B) := by
    intro d
    apply nw1
    simpa [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment, hr.outcome, A, B]
      using (Or.inl d : DSep G {y} {t} (A ∪ B) ∨ DSep G {t} B A)
  have hbar : DSep (bar G {t}) {y} {t} (A ∪ B) :=
    outcome_sep_bar_t22 ty ht hy ab (validOn22_of_binding hr hv)
  have nty_U : ¬ DSep U {y} {t} (A ∪ B) := fun d =>
    nty_G (combine hg ty ht d.symm hbar.symm).symm
  have nty_K : ¬ DSep K {y} {t} (A ∪ B) := fun d =>
    nty_U (restoreSet A subset_union_left (acyclic_subgraph hg (underSub G {t})) d)
  intro hKB
  obtain ⟨u, live, touch, _, noB⟩ := component22 ty ht hy ab hvalid nty_K
  let S := insert t (A ∪ B)
  have us : u ∉ S := outside (by simp [S, ty.symm, hy]) live.2
  have sA : ∀ a ∈ A, ∀ i, a ∉ K i := fun a ha i h => (mem_sdiff.mp h).2 ha
  have notA_ancT (i : Fin n) (hi : i ∈ ancestors K {t}) : i ∉ A := by
    intro ia
    obtain ⟨w, hw, p⟩ := anc_iff_reaches.mp hi
    obtain rfl := mem_singleton.mp hw
    rcases p.cases_head with rfl | ⟨j, hij, _⟩
    · exact ta ia
    · exact sA i ia j hij
  have classify : ∀ c ∈ ancestors K S, c ∈ ancestors K S ∧
      (Link K S u c → c ∈ ancestors K A ∨ c ∈ ancestors K {t}) := by
    refine back_prop K S
      (fun c => c ∈ ancestors K S ∧ (Link K S u c → c ∈ ancestors K A ∨ c ∈ ancestors K {t}))
      (fun c hc => ⟨seed_mem_ancestors _ _ hc, fun lc => by
        rcases mem_insert.mp hc with rfl | hc
        · exact .inr (seed_mem_ancestors _ _ (mem_singleton_self _))
        rcases mem_union.mp hc with ha | hb
        · exact .inl (seed_mem_ancestors _ _ ha)
        · exact (noB c hb ⟨c, lc, mem_insert_self _ _⟩).elim⟩) ?_
    intro c ih j hj
    refine ⟨ancestors_parent_closed K S ih.1 hj, ?_⟩
    intro lj
    by_cases js : j ∈ S
    · rcases mem_insert.mp js with rfl | js
      · exact .inr (seed_mem_ancestors _ _ (mem_singleton_self _))
      rcases mem_union.mp js with ha | hb
      · exact .inl (seed_mem_ancestors _ _ ha)
      · exact (noB j hb ⟨j, lj, mem_insert_self _ _⟩).elim
    have lc := (Link.edge live.1 c ih.1 j hj js).mp lj
    rcases ih.2 lc with ca | ct
    · exact .inl (ancestors_parent_closed K A ca hj)
    · exact .inr (ancestors_parent_closed K {t} ct hj)
  have reach_avoid (c : Fin n) (lc : Link K S u c) (ct : c ∈ ancestors K {t}) :
      c ∈ ancestors (under K (A ∪ B)) {t} := by
    obtain ⟨w, hw, p⟩ := anc_iff_reaches.mp ct
    rw [mem_singleton.mp hw] at p
    suffices h : ∀ a, Reaches K a t → Link K S u a → Reaches (under K (A ∪ B)) a t by
      exact anc_iff_reaches.mpr ⟨t, mem_singleton_self t, h c p lc⟩
    intro a q
    induction q using Relation.ReflTransGen.head_induction_on with
    | refl => intro _; exact .refl
    | @head a b e q' ih =>
      intro la
      have haB : a ∉ B := fun hb => noB a hb ⟨a, la, mem_insert_self _ _⟩
      have haA : a ∉ A := notA_ancT a (anc_iff_reaches.mpr ⟨t, mem_singleton_self t, q'.head e⟩)
      have hbA : b ∉ A := notA_ancT b (anc_iff_reaches.mpr ⟨t, mem_singleton_self t, q'⟩)
      have lb : Link K S u b := by
        by_cases haS : a ∈ S
        · have hat : a = t := by
            simp only [S, mem_insert, mem_union] at haS
            exact haS.resolve_right (fun h => h.elim haA haB)
          subst a
          exact ((mem_sdiff.mp (underSub U A b e)).2 (mem_singleton_self t)).elim
        · exact (Link.edge live.1 b (anc_iff_reaches.mpr
            ⟨t, mem_insert_self _ _, q'⟩) a e haS).mp la
      exact (ih lb).head (mem_sdiff.mpr ⟨e, by simp [haA, haB]⟩)
  let Bridge (p x : Fin n) : Prop :=
    ∀ P : Fin n → Prop, P p → AncestralClosed22 K A (A ∪ B) P → P x
  let Good (i : Fin n) : Prop :=
    i ∈ ancestors (under K (A ∪ B)) {t} ∨
    ∃ p ∈ ancestors (under K (A ∪ B)) {t}, p ∈ ancestors K A ∧ Bridge p i
  have good_step (c : Fin n) (lc : Link K S u c) (i j : Fin n)
      (hi : i ∈ insert c (K c)) (hj : j ∈ insert c (K c))
      (ni : i ∉ S) (nj : j ∉ S) : Good i ↔ Good j := by
    have sm (x : Fin n) (nx : x ∉ S) : x ∉ A ∪ B := fun h => nx (mem_insert_of_mem h)
    have aux : ∀ x y', x ∈ insert c (K c) → y' ∈ insert c (K c) → x ∉ S → y' ∉ S →
        Good x → Good y' := by
      intro x y' hx hy' nx ny' gx
      rcases (classify c (lc.mem live.1)).2 lc with ca | ct
      · rcases gx with xt | ⟨p, pt, pa, br⟩
        · have xa : x ∈ ancestors K A :=
            (mem_insert.mp hx).elim (fun e => e.symm ▸ ca) (fun e => ancestors_parent_closed K A ca e)
          exact .inr ⟨x, xt, xa, fun P px pcl =>
            (pcl c ca x hx (sm x nx) y' hy' (sm y' ny')).mp px⟩
        · exact .inr ⟨p, pt, pa, fun P pp pcl =>
            (pcl c ca x hx (sm x nx) y' hy' (sm y' ny')).mp (br P pp pcl)⟩
      · have ct' := reach_avoid c lc ct
        left
        rcases mem_insert.mp hy' with rfl | hy'
        · exact ct'
        · exact ancestors_parent_closed (under K (A ∪ B)) {t} ct'
            (mem_sdiff.mpr ⟨hy', sm y' ny'⟩)
    exact ⟨aux i j hi hj ni nj, aux j i hj hi nj ni⟩
  let Q (c : Fin n) := ∀ i ∈ insert c (K c), i ∉ S → Good i
  let P0 (c : Fin n) := Link K S u c → Q c
  have eqQ (c : Fin n) (l : Link K S u c) (i : Fin n) (hi : i ∈ insert c (K c)) (ni : i ∉ S) :
      Q c ↔ Good i :=
    ⟨fun h => h i hi ni, fun gi j hj nj => (good_step c l i j hi hj ni nj).mp gi⟩
  have sh : Shut K S P0 := by
    intro c hc j hj nj
    have edge := Link.edge live.1 c hc j hj nj
    constructor
    · intro kj l
      have lj := edge.mpr l
      have gj := (eqQ j lj j (mem_insert_self _ _) nj).mp (kj lj)
      exact (eqQ c l j (mem_insert_of_mem hj) nj).mpr gj
    · intro kc l
      have lc := edge.mp l
      have gj := (eqQ c lc j (mem_insert_of_mem hj) nj).mp (kc lc)
      exact (eqQ j l j (mem_insert_self _ _) nj).mpr gj
  obtain ⟨c, lc, tc⟩ := touch
  have kc : P0 c := by
    intro l i hi ni
    rcases (classify c (l.mem live.1)).2 l with ca | ct
    · have ta_K : t ∈ ancestors K A :=
        (mem_insert.mp tc).elim (fun e => e.symm ▸ ca) (fun e => ancestors_parent_closed K A ca e)
      exact .inr ⟨t, seed_mem_ancestors _ _ (mem_singleton_self t), ta_K, fun P pt pcl =>
        (pcl c ca t tc ht i hi (fun h => ni (mem_insert_of_mem h))).mp pt⟩
    · have ct' := reach_avoid c l ct
      left
      rcases mem_insert.mp hi with rfl | hi
      · exact ct'
      · exact ancestors_parent_closed (under K (A ∪ B)) {t} ct'
          (mem_sdiff.mpr ⟨hi, fun h => ni (mem_insert_of_mem h)⟩)
  have gu : Good u := (lc.symm P0 sh kc) (fun _ _ h => h) u (mem_insert_self _ _) us
  have uy : S23.Nine.Reach (under K (A ∪ B)) u y := by
    apply reach_mono (H := under K (A ∪ B)) ?_ live.2
    intro i j hj
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,
      fun h => (mem_sdiff.mp hj).2 (mem_insert_of_mem h)⟩
  rcases gu with ut | ⟨p, pt, pa, br⟩
  · have subB : (under K (A ∪ B)).Sub (under K B) :=
      fun i j hj => mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1, fun hb => (mem_sdiff.mp hj).2 (mem_union_right _ hb)⟩
    have put : Reaches (under K B) u t :=
      reaches_sub subB ((mem_ancestors_singleton_iff _ _ _).mp ut)
    have puy : Reaches (under K B) u y := reaches_sub subB uy
    exact not_sep_of_common_source K (under K B) (underSub K B) t y B tb yb
      (fun i j hj => (mem_sdiff.mp hj).2) u put puy hKB
  · exact no_ancestral_bridge22 ty ht hy hvalid pt pa uy br

/-- Residue identity at a binary sink treatment with screening set Z ⊆ A ∪ B. -/
theorem residue_sink_t (hg : Acyclic G) (ho : ∀ i, t ∉ G i)
    (ty : t ≠ y) (ta : t ∉ A) (tb : t ∉ B) (ya : y ∉ A) (yb : y ∉ B)
    (hv : ValidBin22 G t y A B)
    (hZ : Z ⊆ A ∪ B) (hAZ : A ⊆ Z)
    (hscr : DSep G {t} ((A ∪ B) \ Z) Z)
    (Q : Net G)
    (hdiffZ : ∀ z ∈ (off Z (nil (Fin n))).erase (nil _), Different Z t z Q)
    (hdiffA : cond Q.joint {t} Z (nil _) ≠ cond Q.joint {t} A (nil _)) :
    let r := cond Q.joint {t} Z (nil _)
    let Poles := (off (A ∪ B) (nil (Fin n))).filter (fun w => ∀ i ∈ Z, w i = 0)
    ∑ w ∈ Poles,
      ((marg Q.joint (insert t B) (Function.update w t 1) + r * marg Q.joint B w) /
        marg Q.joint (A ∪ B) w) *
      (marg Q.joint (insert y (insert t (A ∪ B))) w - r * marg Q.joint (insert y (A ∪ B)) w) = 0 := by
  classical
  dsimp only
  let x := Function.update (nil (Fin n)) t 1
  let r := cond Q.joint {t} Z (nil _)
  let Poles := (off (A ∪ B) (nil (Fin n))).filter (fun w => ∀ i ∈ Z, w i = 0)
  have ht : t ∉ A ∪ B := by simp [ta, tb]
  have hy : y ∉ A ∪ B := by simp [ya, yb]
  have htZ : t ∉ Z := fun h => ht (hZ h)
  obtain ⟨N, d, hd, hmin, hsh, hsame⟩ := shiftAll Q ho
  let u := r / d
  have h2d : 2 * d ≤ r := cond_ge_min_sink Q ho d hmin htZ (nil _) rfl
  let L (s : ℝ) := r - s * d
  have hL : Poly L := by
    have eq : L = fun s => r + (-d) * s := by funext s; simp [L]; ring
    rw [eq]
    exact (const r).add ((const (-d)).mul (by
      have e : (fun s : ℝ => s) = fun s => blend s 0 1 := by funext s; simp [blend]
      rw [e]; exact linear 0 1))
  have hLu : L u = 0 := by simp [L, u, div_mul_cancel₀ _ hd.ne']
  have hpL (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1) : L s ≠ 0 := by
    unfold L; nlinarith
  have hABZ : A ∪ B = ((A ∪ B) \ Z) ∪ Z := (sdiff_union_of_subset hZ).symm
  have hcond_eq (w : Fin n → Fin 2) :
      cond Q.joint {t} (A ∪ B) w = cond Q.joint {t} Z w := by
    rw [hABZ]
    exact markov hg Q hscr w
  -- Index set for the double sum in valueOff22 at x: off (insert t (A ∪ B)) (nil _)
  let All := off (insert t (A ∪ B)) (nil (Fin n))
  let Pset := All.filter (fun w => w t = 0 ∧ ∀ i ∈ Z, w i = 0)
  let Qset := All.filter (fun w => ¬ (w t = 0 ∧ ∀ i ∈ Z, w i = 0))
  have hPoles : Pset = Poles := by
    ext w
    simp only [Pset, Poles, All, off, mem_filter, mem_univ, true_and, mem_insert, not_or]
    constructor
    · rintro ⟨hw, ht0, hz⟩
      refine ⟨fun i hi => ?_, hz⟩
      by_cases it : i = t
      · subst i; exact ht0
      · exact hw i ⟨it, hi⟩
    · rintro ⟨hw, hz⟩
      exact ⟨fun i hi => hw i hi.2, hw t ht, hz⟩
  have hPQ : Pset ∪ Qset = All := by
    ext w
    simp only [Pset, Qset, mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun h => (Classical.em _).imp (And.intro h) (And.intro h)⟩
  have hdisPQ : Disjoint Pset Qset :=
    disjoint_left.mpr fun _ hw hw' => (mem_filter.mp hw').2 (mem_filter.mp hw).2
  let Num (w : Fin n → Fin 2) (s : ℝ) : ℝ :=
    marg (line Q N s) (insert t A) (Function.update w t 1) *
    marg (line Q N s) (insert t B) (Function.update w t 1) *
    marg (line Q N s) (insert t A) w *
    marg (line Q N s) (insert y (insert t (A ∪ B))) w
  let Den (w : Fin n → Fin 2) (s : ℝ) : ℝ :=
    marg (line Q N s) (insert t (A ∪ B)) w * marg Q.joint A w
  let g (s : ℝ) : ℝ :=
    (marg (line Q N s) {t} x) ^ 2 * marg Q.joint {y} (nil _)
  have hNpoly (w) : Poly (Num w) :=
    (((margPoly Q N _ _).mul (margPoly Q N _ _)).mul (margPoly Q N _ _)).mul (margPoly Q N _ _)
  have hDpoly (w) : Poly (Den w) := (margPoly Q N _ _).mul (const _)
  have hgpoly : Poly g := by simp only [g, sq]; exact ((margPoly Q N _ _).mul (margPoly Q N _ _)).mul (const _)
  have hPoleDen (w) (hw : w ∈ Pset) (s : ℝ) :
      Den w s = L s * (marg Q.joint (A ∪ B) w * marg Q.joint A w) := by
    have ⟨_, hwt, hwZ⟩ := mem_filter.mp hw
    have hrw : cond Q.joint {t} (A ∪ B) w = r := by
      rw [hcond_eq w]
      exact cond_congr Q.joint {t} Z fun i hi => by
        rcases mem_union.mp hi with hi | hi
        · rw [mem_singleton.mp hi, hwt]
        · exact hwZ i hi
    have hmul : marg Q.joint (insert t (A ∪ B)) w = r * marg Q.joint (A ∪ B) w := by
      rw [← hrw, IdTheory.cond, singleton_union, div_mul_cancel₀ _ (massPos Q _ _)]
    unfold Den
    rw [hsh s (A ∪ B) ht w, ite_eq_left hwt, hmul]
    unfold L; ring
  have hDu (w) (hw : w ∈ Qset) : Den w u ≠ 0 := by
    have ⟨hwAll, hnot⟩ := mem_filter.mp hw
    unfold Den
    refine mul_ne_zero ?_ (massPos Q _ _)
    rw [hsh u (A ∪ B) ht w]
    have hud : u * d = r := div_mul_cancel₀ _ hd.ne'
    rw [hud]
    by_cases hwt : w t = 0
    · rw [ite_eq_left hwt]
      have hnotZ : ¬ ∀ i ∈ Z, w i = 0 := fun h => hnot ⟨hwt, h⟩
      let wZ : Fin n → Fin 2 := fun i => if i ∈ Z then w i else 0
      have hwZ_mem : wZ ∈ (off Z (nil (Fin n))).erase (nil _) := by
        refine mem_erase.mpr ⟨?_, mem_off_iff.mpr (fun i hi => by simp [wZ, hi])⟩
        intro he
        apply hnotZ
        intro i hi
        have := congrFun he i
        simpa [wZ, hi, nil] using this
      have hdiff := hdiffZ wZ hwZ_mem
      have hcw : IdTheory.cond Q.joint {t} (A ∪ B) w = IdTheory.cond Q.joint {t} Z wZ := by
        rw [hcond_eq w]
        apply cond_congr
        intro i hi
        rcases mem_union.mp hi with hi | hi
        · rw [mem_singleton.mp hi, hwt]; simp [wZ, htZ]
        · simp [wZ, hi]
      intro eq0
      apply hdiff
      change r = IdTheory.cond Q.joint {t} Z wZ
      rw [← hcw, IdTheory.cond, singleton_union, eq_div_iff (massPos Q _ _)]
      linarith
    · rw [ite_eq_right hwt]
      have hpos : 0 < marg Q.joint (insert t (A ∪ B)) w + r * marg Q.joint (A ∪ B) w :=
        add_pos (netPos Q _ _) (mul_pos (by linarith) (netPos Q _ _))
      linarith
  have heq (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1) :
      (∑ w ∈ Pset, Num w s / (L s * (marg Q.joint (A ∪ B) w * marg Q.joint A w))) +
      (∑ w ∈ Qset, Num w s / Den w s) = g s := by
    let Ms := along Q N s hs he
    have hms : line Q N s = Ms.joint := rfl
    have hval := hv Ms x
    have heff : Ms.effect t y x = marg Q.joint {y} (nil _) := by
      have nt : t ∉ ancestors G {y} := by
        intro h
        obtain ⟨j, hj, p⟩ := anc_iff_reaches.mp h
        obtain rfl := mem_singleton.mp hj
        rcases p.cases_head with rfl | ⟨k, hk, _⟩
        · exact ty rfl
        · exact ho k hk
      rw [effect_eq_marg_of_no_reach hg Ms nt x, ← hms, hsame s {y} (by simp [ty]) x]
      exact marg_congr Q.joint {y} (by simp [x, ty.symm])
    rw [heff] at hval
    have htpos : marg (line Q N s) {t} x ≠ 0 := by rw [hms]; exact massPos Ms _ _
    have hmul := congrArg (fun q => (marg (line Q N s) {t} x) ^ 2 * q) hval
    -- Recombine the two index sets before expanding the nested sums.
    unfold g; rw [← hmul]
    rw [sum_congr (s₁ := Pset) (s₂ := Pset)
      (f := fun w => Num w s / (L s * (marg Q.joint (A ∪ B) w * marg Q.joint A w)))
      (g := fun w => Num w s / Den w s) rfl (fun w hw => by rw [hPoleDen w hw s]),
      ← sum_union hdisPQ, hPQ]
    rw [valueOff22, mul_sum]
    have bij :
        (∑ w ∈ All, Num w s / Den w s) =
        ∑ z ∈ off (A ∪ B) x, ∑ w ∈ off {t} z, Num w s / Den w s := by
      have hAll : All = off (insert t (A ∪ B)) x := by
        ext w; simp only [All, off, mem_filter, mem_univ, true_and]
        refine forall_congr' fun i => forall_congr' fun hi => ?_
        have it : i ≠ t := fun e => hi (e ▸ mem_insert_self _ _)
        simp [x, Function.update_of_ne it]
      rw [hAll, ← singleton_union, union_comm {t},
        splitSum (show Disjoint (A ∪ B) ({t} : Finset (Fin n)) by simp [ta, tb])]
    rw [bij]
    refine sum_congr rfl fun z hz => ?_
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun w hw => ?_
    have ez : z t = 1 := by
      have := mem_off_iff.mp hz t ht
      simpa [x] using this
    have ewu : Function.update w t 1 = z := by
      funext i
      by_cases it : i = t
      · rw [it, Function.update_self, ez]
      · rw [Function.update_of_ne it, mem_off_iff.mp hw i (by simp [it])]
    have ht_eq : marg (line Q N s) {t} z = marg (line Q N s) {t} x :=
      marg_congr _ _ (by simp [ez, x])
    have ha_eq : marg (line Q N s) A w = marg Q.joint A w := hsame s A ta w
    have h1 : IdTheory.cond Ms.joint A {t} z =
        marg (line Q N s) (insert t A) (Function.update w t 1) / marg (line Q N s) {t} x := by
      rw [IdTheory.cond, union_comm A {t}, singleton_union, ← hms, ewu, ht_eq]
    have h2 : IdTheory.cond Ms.joint B {t} z =
        marg (line Q N s) (insert t B) (Function.update w t 1) / marg (line Q N s) {t} x := by
      rw [IdTheory.cond, union_comm B {t}, singleton_union, ← hms, ewu, ht_eq]
    have h3 : IdTheory.cond Ms.joint {t} A w =
        marg (line Q N s) (insert t A) w / marg Q.joint A w := by
      rw [IdTheory.cond, singleton_union, ← hms, ha_eq]
    have h4 : IdTheory.cond Ms.joint {y} (insert t (A ∪ B)) w =
        marg (line Q N s) (insert y (insert t (A ∪ B))) w /
          marg (line Q N s) (insert t (A ∪ B)) w := by
      rw [IdTheory.cond, singleton_union, ← hms]
    rw [h1, h2, h3, h4]
    unfold Num Den
    exact field_quad htpos
  have hres := isolateResidue Pset Qset L Num (fun w => marg Q.joint (A ∪ B) w * marg Q.joint A w)
    Num Den g u hL hgpoly hNpoly hNpoly hDpoly heq hpL
    (fun w _ => mul_ne_zero (massPos Q _ _) (massPos Q _ _))
    (fun s hs he' w _ => mul_ne_zero (by exact massPos (along Q N s hs he') _ _) (massPos Q _ _))
    hLu hDu
  rw [hPoles] at hres
  have hud : u * d = r := div_mul_cancel₀ _ hd.ne'
  have hA0 : ∀ w ∈ Poles, ∀ i ∈ A, w i = 0 := fun w hw i hi => (mem_filter.mp hw).2 i (hAZ hi)
  have hwt0 : ∀ w ∈ Poles, w t = 0 := fun w hw => mem_off_iff.mp (mem_filter.mp hw).1 t ht
  have hfactA1 (w) (hw : w ∈ Poles) :
      marg (line Q N u) (insert t A) (Function.update w t 1) =
      marg Q.joint (insert t A) x + r * marg Q.joint A (nil _) := by
    rw [hsh u A ta, Function.update_self, ite_eq_right (by decide), hud, neg_mul, sub_neg_eq_add]
    congr 1
    · exact marg_congr Q.joint (insert t A) fun i hi => by
        rcases mem_insert.mp hi with rfl | hi
        · simp [x]
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ta), hA0 w hw i hi]
          simp [x, ne_of_mem_of_not_mem hi ta, nil]
    · congr 1
      exact marg_congr Q.joint A fun i hi => by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ta), hA0 w hw i hi]
  have hfactA0 (w) (hw : w ∈ Poles) :
      marg (line Q N u) (insert t A) w =
      marg Q.joint (insert t A) (nil _) - r * marg Q.joint A (nil _) := by
    rw [hsh u A ta, ite_eq_left (hwt0 w hw), hud]
    congr 1
    · exact marg_congr Q.joint (insert t A) fun i hi => by
        rcases mem_insert.mp hi with rfl | hi
        · exact hwt0 w hw
        · exact hA0 w hw i hi
    · congr 1
      exact marg_congr Q.joint A fun i hi => hA0 w hw i hi
  have hfactA (w) (hw : w ∈ Poles) : marg Q.joint A w = marg Q.joint A (nil _) :=
    marg_congr Q.joint A fun i hi => hA0 w hw i hi
  let cA1 := marg Q.joint (insert t A) x + r * marg Q.joint A (nil _)
  let cA0 := marg Q.joint (insert t A) (nil _) - r * marg Q.joint A (nil _)
  let cA := marg Q.joint A (nil _)
  have hcA1 : cA1 ≠ 0 := (add_pos (netPos Q _ _) (mul_pos (by linarith) (netPos Q _ _))).ne'
  have hcA0 : cA0 ≠ 0 := by
    intro eq0
    apply hdiffA
    change r = IdTheory.cond Q.joint {t} A (nil _)
    rw [IdTheory.cond, singleton_union, eq_div_iff (massPos Q _ _)]
    linarith [eq0]
  have hcA : cA ≠ 0 := massPos Q _ _
  have hrew :
      (∑ w ∈ Poles, Num w u / (marg Q.joint (A ∪ B) w * marg Q.joint A w)) =
      (cA1 * cA0 / cA) *
      ∑ w ∈ Poles,
        ((marg Q.joint (insert t B) (Function.update w t 1) + r * marg Q.joint B w) /
          marg Q.joint (A ∪ B) w) *
        (marg Q.joint (insert y (insert t (A ∪ B))) w - r * marg Q.joint (insert y (A ∪ B)) w) := by
    rw [mul_sum]
    refine sum_congr rfl fun w hw => ?_
    unfold Num
    rw [hfactA1 w hw, hfactA0 w hw, hfactA w hw,
      hsh u B tb (Function.update w t 1), Function.update_self, ite_eq_right (by decide), hud,
      neg_mul, sub_neg_eq_add,
      marg_congr Q.joint B (z := Function.update w t 1) (z' := w)
        fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi tb) _ _,
      insert_comm y t, hsh u (insert y (A ∪ B)) (by simp [ty, ht]) w,
      ite_eq_left (hwt0 w hw), hud, insert_comm t y]
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hrew] at hres
  have hcne : cA1 * cA0 / cA ≠ 0 := div_ne_zero (mul_ne_zero hcA1 hcA0) hcA
  exact (mul_eq_zero.mp hres).resolve_left hcne

theorem under_sep_BA_on_K22 (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (nw1 : ¬ W_1.HoldsSets G R) :
    DSep (under (under G {t}) (R 2)) {t} (R 3) (R 2) := by
  classical
  obtain ⟨ty, ta, tb, ya, yb, ab⟩ := apart hr
  let A := R 2
  let B := R 3
  let K := under (under G {t}) A
  have hsub : K.Sub G := fun i => (underSub _ A i).trans (underSub G {t} i)
  have hK : Acyclic K := acyclic_subgraph hg hsub
  have hoT : ∀ i, t ∉ K i := fun i h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 (mem_singleton_self t)
  have hoA : ∀ a ∈ A, ∀ i, a ∉ K i := fun a ha i h => (mem_sdiff.mp h).2 ha
  have hny : ¬ DSep K {t} {y} B := not_under_sep_B22 hg hr hv nw1
  have hbin : ValidBin22 K t y A B := (validBin22_of_validOn22 (validOn22_of_binding hr hv)).sub hsub
  -- Pick minimal Z ⊆ A ∪ B such that DSep K {t} ((A ∪ B) \ Z) Z
  let Cands := (A ∪ B).powerset.filter (fun Z => DSep K {t} ((A ∪ B) \ Z) Z)
  have hne : Cands.Nonempty := ⟨A ∪ B, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, by
    rw [sdiff_self]; exact sepEmpty K _ _⟩⟩
  obtain ⟨Z, hZmem, hZmin⟩ := Cands.exists_min_image Finset.card hne
  obtain ⟨hZpow, hZsep⟩ := mem_filter.mp hZmem
  have hZsub : Z ⊆ A ∪ B := mem_powerset.mp hZpow
  have hfull : ∀ v ∈ Z, ¬ DSep K {t} {v} (Z.erase v) := by
    intro v hvZ hdv
    have hZ' : Z.erase v ∈ Cands := by
      refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset v Z).trans hZsub), ?_⟩
      have eq1 : (A ∪ B) \ Z.erase v = insert v ((A ∪ B) \ Z) := by
        ext i; by_cases iv : i = v
        · simp [iv, hZsub hvZ]
        · simp [iv]
      rw [eq1, ← singleton_union]
      have hstep : DSep K {t} ((A ∪ B) \ Z) ({v} ∪ Z.erase v) := by
        rwa [singleton_union, insert_erase hvZ]
      exact contraction hK (by
        simp [(ne_of_mem_of_not_mem (hZsub hvZ) (by
        simp [A, B, ta, tb] : t ∉ A ∪ B)).symm])
        (fun h => (by simp [A, B, ta, tb] : t ∉ A ∪ B) (sdiff_subset h))
        (fun h => (by simp [A, B, ta, tb] : t ∉ A ∪ B) (hZsub (mem_of_mem_erase h)))
        hdv hstep
    exact (Nat.not_lt_of_ge (hZmin _ hZ')) (card_erase_lt_of_mem hvZ)
  by_cases hZA : Z ⊆ A
  · have hsub1 : B ⊆ (A ∪ B) \ Z := fun b hb =>
      mem_sdiff.mpr ⟨mem_union_right _ hb, fun hz => disjoint_right.mp ab hb (hZA hz)⟩
    have hsub2 : A ⊆ ((A ∪ B) \ Z) ∪ Z := by
      rw [sdiff_union_of_subset hZsub]; exact subset_union_left
    exact restrictSep hZsep hsub1 hZA hsub2
  · exfalso
    let A' := A ∩ Z
    let W := B ∩ Z
    let S := B \ Z
    have hA'A : A' ⊆ A := inter_subset_left
    have hA'Z : A' ⊆ Z := inter_subset_right
    have hWB : W ⊆ B := inter_subset_left
    have hWZ : W ⊆ Z := inter_subset_right
    have hZeq : Z = A' ∪ W := by
      ext i; simp only [A', W, mem_union, mem_inter]
      constructor
      · intro hi; rcases mem_union.mp (hZsub hi) with ha | hb
        · exact .inl ⟨ha, hi⟩
        · exact .inr ⟨hb, hi⟩
      · rintro (⟨_, hi⟩ | ⟨_, hi⟩) <;> exact hi
    have hBeq : B = W ∪ S := by
      ext i; simp only [W, S, mem_union, mem_inter, mem_sdiff]
      by_cases iz : i ∈ Z <;> simp [iz]
    have hA'B_sdiff : (A' ∪ B) \ Z = S := by
      ext i; simp only [A', S, mem_sdiff, mem_union, mem_inter]
      by_cases iz : i ∈ Z <;> simp [iz]
    have hSsub : S ⊆ (A ∪ B) \ Z := fun i hi =>
      mem_sdiff.mpr ⟨mem_union_right _ (sdiff_subset hi), (mem_sdiff.mp hi).2⟩
    have hscr : DSep K {t} ((A' ∪ B) \ Z) Z := by
      rw [hA'B_sdiff]
      exact restrictSep hZsep hSsub Subset.rfl subset_union_right
    have hbin' : ValidBin22 K t y A' B := by
      have eqA' : A' = A \ (A \ Z) := by ext i; simp [A']
      rw [eqA']
      exact hbin.dropSinksA hK sdiff_subset (fun u hu => hoA u (sdiff_subset hu)) ta ya ab
    have hWne : W.Nonempty := by
      obtain ⟨w, hwZ, hwA⟩ := not_subset.mp hZA
      exact ⟨w, mem_inter.mpr ⟨(mem_union.mp (hZsub hwZ)).resolve_left hwA, hwZ⟩⟩
    obtain ⟨w0, hw0W⟩ := hWne
    have hscrW : DSep K {t} S W := by
      have h1 : DSep K {t} S (A' ∪ W) := by rwa [← hZeq, ← hA'B_sdiff]
      exact removeSinkCond (fun a ha => hoA a (hA'A ha))
        (by simp [show t ∉ A' from fun h => ta (hA'A h)])
        (ab.symm.mono sdiff_subset hA'A)
        (ab.symm.mono hWB hA'A) h1
    have hnyW : ¬ DSep K {t} {y} W := by
      intro hyW
      apply hny
      rw [hBeq, union_comm W S]
      exact addCondSet hK hyW hscrW
    have hgen1 : Generic K (fun M => cross M.joint W t y ≠ 0) :=
      genLaw _ (fun P => cross P W t y) (fun _ => Iff.rfl) (fun M N => crossPoly M N _ _ _)
    have hex1 : ∃ M : Net K, cross M.joint W t y ≠ 0 := by
      by_contra! h0
      apply hnyW
      apply Binary.complete hK
      intro i hi j hj M
      obtain rfl := mem_singleton.mp hi
      obtain rfl := mem_singleton.mp hj
      exact h0 M
    have htZ : t ∉ Z := fun h => (by simp [A, B, ta, tb] : t ∉ A ∪ B) (hZsub h)
    obtain ⟨hgen2, hex2⟩ := genMany ((off Z (nil (Fin n))).erase (nil _))
      (Different (G := K) Z t) (fun z _ => genDiff K Z t z) (by
        intro z hz
        by_contra hno
        apply ne_of_mem_erase hz
        funext v
        by_cases e : v ∈ Z
        · by_contra he
          apply hfull _ e
          exact Binary.distinguish hK htZ e he (fun M => Classical.byContradiction fun hn => hno ⟨M, hn⟩)
        · exact mem_off_iff.mp (mem_of_mem_erase hz) _ e)
    have hgen3 := genCondNe K t Z A' (nil _) (nil _)
    have hex3 : ∃ M : Net K, cond M.joint {t} Z (nil _) ≠ cond M.joint {t} A' (nil _) :=
      differs hK htZ (hWZ hw0W) (fun h => disjoint_left.mp ab (hA'A h) (hWB hw0W)) (hfull w0 (hWZ hw0W))
    obtain ⟨M, ⟨hM1, hM2⟩, hM3⟩ := meet (genAnd hgen1 hgen2) hgen3 (meet hgen1 hgen2 hex1 hex2) hex3
    -- Blend M0 := resetSet M A' with M along ε ∈ [0, 1]
    let M0 := resetSet M A'
    let Poles := (off (A' ∪ B) (nil (Fin n))).filter (fun w => ∀ i ∈ Z, w i = 0)
    -- Numerator of residue sum cleared of denominators marg (A' ∪ B) w and mass Z
    let Rterm (P : Law (Fin n)) (w : Fin n → Fin 2) : ℝ :=
      (marg P (insert t B) (Function.update w t 1) * mass P Z +
        mass P (insert t Z) * marg P B w) *
      (marg P (insert y (insert t (A' ∪ B))) w * mass P Z -
        mass P (insert t Z) * marg P (insert y (A' ∪ B)) w)
    let ResPoly (P : Law (Fin n)) : ℝ :=
      ∑ w ∈ Poles, Rterm P w * ∏ v ∈ Poles.erase w, marg P (A' ∪ B) v
    let DiffAPoly (P : Law (Fin n)) : ℝ :=
      mass P (insert t Z) * mass P A' - mass P (insert t A') * mass P Z
    let DiffZPoly (P : Law (Fin n)) : ℝ :=
      ∏ z ∈ (off Z (nil (Fin n))).erase (nil _),
        (mass P (insert t Z) * marg P Z z - marg P (insert t Z) z * mass P Z)
    have hResP : Poly (fun s => ResPoly (line M0 M s)) :=
      sumP Poles _ fun w _ =>
        (((((margPoly M0 M _ _).mul (massPoly M0 M _)).add
          ((massPoly M0 M _).mul (margPoly M0 M _ _))).mul
          (((margPoly M0 M _ _).mul (massPoly M0 M _)).sub
            ((massPoly M0 M _).mul (margPoly M0 M _ _)))).mul
          (prodP _ _ fun _ _ => margPoly M0 M _ _))
    have hDAP : Poly (fun s => DiffAPoly (line M0 M s)) :=
      ((massPoly M0 M _).mul (massPoly M0 M _)).sub ((massPoly M0 M _).mul (massPoly M0 M _))
    have hDZP : Poly (fun s => DiffZPoly (line M0 M s)) :=
      prodP _ _ fun z _ =>
        ((massPoly M0 M _).mul (margPoly M0 M _ _)).sub ((margPoly M0 M _ _).mul (massPoly M0 M _))
    have hzero : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        ResPoly (line M0 M s) = 0 ∨
        (DiffAPoly (line M0 M s) * DiffZPoly (line M0 M s)) = 0 := by
      intro s hs he
      by_cases hdz : DiffAPoly (line M0 M s) * DiffZPoly (line M0 M s) = 0
      · exact .inr hdz
      left
      obtain ⟨hda, hdz'⟩ := mul_ne_zero_iff.mp hdz
      let Q := along M0 M s hs he
      have hq : line M0 M s = Q.joint := rfl
      rw [hq] at hda hdz' ⊢
      have hdA : IdTheory.cond Q.joint {t} Z (nil _) ≠ IdTheory.cond Q.joint {t} A' (nil _) := by
        rw [IdTheory.cond, IdTheory.cond, ne_eq, div_eq_div_iff (massPos Q _ _) (massPos Q _ _), singleton_union,
          singleton_union]
        exact sub_ne_zero.mp hda
      have hdZ : ∀ z ∈ (off Z (nil (Fin n))).erase (nil _), Different Z t z Q := by
        intro z hz
        have hnz := (prod_ne_zero_iff.mp hdz') z hz
        rw [Different, IdTheory.cond, IdTheory.cond, ne_eq, div_eq_div_iff (massPos Q _ _) (massPos Q _ _),
          singleton_union]
        exact sub_ne_zero.mp hnz
      have hres := residue_sink_t hK hoT ty (fun h => ta (hA'A h)) tb (fun h => ya (hA'A h)) yb
        hbin' (by rw [hZeq]; exact union_subset_union Subset.rfl hWB) hA'Z
        hscr Q hdZ hdA
      have hmassZ : marg Q.joint Z (nil _) ≠ 0 := massPos Q _ _
      have hprodAB : (∏ v ∈ Poles, marg Q.joint (A' ∪ B) v) ≠ 0 :=
        prod_ne_zero_iff.mpr fun v _ => massPos Q _ _
      have eqR : ResPoly Q.joint =
          (mass Q.joint Z) ^ 2 * (∏ v ∈ Poles, marg Q.joint (A' ∪ B) v) *
          ∑ w ∈ Poles,
            ((marg Q.joint (insert t B) (Function.update w t 1) +
              IdTheory.cond Q.joint {t} Z (nil _) * marg Q.joint B w) / marg Q.joint (A' ∪ B) w) *
            (marg Q.joint (insert y (insert t (A' ∪ B))) w -
              IdTheory.cond Q.joint {t} Z (nil _) * marg Q.joint (insert y (A' ∪ B)) w) := by
        rw [mul_sum]
        refine sum_congr rfl fun w hw => ?_
        rw [← mul_prod_erase Poles (fun v => marg Q.joint (A' ∪ B) v) hw]
        unfold Rterm IdTheory.cond mass
        rw [singleton_union]
        have hmw : marg Q.joint (A' ∪ B) w ≠ 0 := massPos Q _ _
        have hz1 : marg Q.joint Z (nil _) *
            (marg Q.joint (insert t B) (Function.update w t 1) +
              marg Q.joint (insert t Z) (nil _) / marg Q.joint Z (nil _) * marg Q.joint B w) =
            marg Q.joint (insert t B) (Function.update w t 1) * marg Q.joint Z (nil _) +
              marg Q.joint (insert t Z) (nil _) * marg Q.joint B w := by
          rw [mul_add, mul_comm (marg Q.joint Z _), ← mul_assoc, mul_div_cancel₀ _ hmassZ]
        have hz2 : marg Q.joint Z (nil _) *
            (marg Q.joint (insert y (insert t (A' ∪ B))) w -
              marg Q.joint (insert t Z) (nil _) / marg Q.joint Z (nil _) *
                marg Q.joint (insert y (A' ∪ B)) w) =
            marg Q.joint (insert y (insert t (A' ∪ B))) w * marg Q.joint Z (nil _) -
              marg Q.joint (insert t Z) (nil _) * marg Q.joint (insert y (A' ∪ B)) w := by
          rw [mul_sub, mul_comm (marg Q.joint Z _), ← mul_assoc, mul_div_cancel₀ _ hmassZ]
        rw [← hz1, ← hz2]
        conv_lhs => rw [← mul_div_cancel_left₀ (∏ x ∈ Poles.erase w, marg Q.joint (A' ∪ B) x) hmw]
        simp only [div_eq_mul_inv]; ring
      dsimp only at hres
      rw [eqR, hres, mul_zero]
    have hsplit := splitZero hResP (hDAP.mul hDZP) hzero
    have h1 : line M0 M 1 = M.joint := by funext w; simp [line, blend, Model.joint]
    have h0 : line M0 M 0 = M0.joint := by funext w; simp [line, blend, Model.joint]
    have hne1 : DiffAPoly (line M0 M 1) * DiffZPoly (line M0 M 1) ≠ 0 := by
      rw [h1]
      refine mul_ne_zero ?_ (prod_ne_zero_iff.mpr fun z hz => ?_)
      · unfold DiffAPoly; rw [sub_ne_zero]
        intro eq
        apply hM3
        rw [IdTheory.cond, IdTheory.cond, div_eq_div_iff (massPos M _ _) (massPos M _ _), singleton_union,
          singleton_union]
        exact eq
      · rw [sub_ne_zero]
        intro eq
        apply hM2 z hz
        rw [IdTheory.cond, IdTheory.cond, div_eq_div_iff (massPos M _ _) (massPos M _ _),
          singleton_union]
        exact eq
    have hRes0 : ResPoly M0.joint = 0 := by
      rw [← h0]
      exact hsplit.resolve_right hne1
    -- Evaluate ResPoly M0.joint = 0
    have hdisA' (U : Finset (Fin n)) (hu : Disjoint A' U) (w : Fin n → Fin 2) :
        marg M0.joint (A' ∪ U) w = (1 / 2 : ℝ) ^ A'.card * marg M.joint U w :=
      marg_resetSet hK (fun a ha => hoA a (hA'A ha)) M Subset.rfl hu w
    have hdisA'_only (U : Finset (Fin n)) (hu : Disjoint A' U) (w : Fin n → Fin 2) :
        marg M0.joint U w = marg M.joint U w :=
      marg_resetSet_disj hK (fun a ha => hoA a (hA'A ha)) M hu w
    have hdisA'B : Disjoint A' B := ab.mono_left hA'A
    have hdisA'W : Disjoint A' W := hdisA'B.mono_right hWB
    have hta' : t ∉ A' := fun h => ta (hA'A h)
    have hya' : y ∉ A' := fun h => ya (hA'A h)
    have hhalf : (1 / 2 : ℝ) ^ A'.card ≠ 0 := by positivity
    have hmassZ0 : mass M0.joint Z = (1 / 2 : ℝ) ^ A'.card * mass M.joint W := by
      unfold mass; rw [hZeq]; exact hdisA' W hdisA'W (nil _)
    have hmasstZ0 : mass M0.joint (insert t Z) = (1 / 2 : ℝ) ^ A'.card * mass M.joint (insert t W) := by
      have eq : insert t Z = A' ∪ insert t W := by rw [hZeq]; ext i; simp only [mem_insert, mem_union, or_left_comm]
      unfold mass; rw [eq]; exact hdisA' (insert t W) (by simp [hta', hdisA'W]) (nil _)
    have hcondB1 (w : Fin n → Fin 2) (hw : w ∈ Poles) :
        marg M.joint (insert t B) (Function.update w t 1) * mass M.joint W +
          mass M.joint (insert t W) * marg M.joint B w =
        mass M.joint W * marg M.joint B w := by
      have hwW : ∀ i ∈ W, w i = 0 := fun i hi => (mem_filter.mp hw).2 i (hWZ hi)
      have hmark := markov hK M hscrW (Function.update w t 1)
      rw [union_comm S W, ← hBeq] at hmark
      have h1' : cond M.joint {t} B (Function.update w t 1) =
          cond M.joint {t} W (Function.update (nil (Fin n)) t 1) := by
        rw [hmark]
        exact cond_congr M.joint {t} W fun i hi => by
          rcases mem_union.mp hi with hi | hi
          · rw [mem_singleton.mp hi]; simp
          · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi (fun h => tb (hWB h))),
                Function.update_of_ne (ne_of_mem_of_not_mem hi (fun h => tb (hWB h))), hwW i hi]
      have hsum : marg M.joint (insert t W) (Function.update (nil (Fin n)) t 1) +
          mass M.joint (insert t W) = mass M.joint W := by
        have sm := sum_marg_insert M.joint (show t ∉ W from fun h => tb (hWB h)) (nil (Fin n))
        rw [Fin.sum_univ_two, Function.update_eq_self] at sm
        unfold mass; linarith
      have hB1 : marg M.joint (insert t B) (Function.update w t 1) =
          IdTheory.cond M.joint {t} B (Function.update w t 1) * marg M.joint B w := by
        rw [IdTheory.cond, singleton_union, marg_congr M.joint B (z := Function.update w t 1) (z' := w)
          fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi tb) _ _,
          div_mul_cancel₀ _ (massPos M _ _)]
      have hW1 : IdTheory.cond M.joint {t} W (Function.update (nil (Fin n)) t 1) * mass M.joint W =
          marg M.joint (insert t W) (Function.update (nil (Fin n)) t 1) := by
        rw [IdTheory.cond, mass, singleton_union, marg_congr M.joint W (z := Function.update (nil _) t 1) (z' := nil _)
          fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi (fun h => tb (hWB h))) _ _,
          div_mul_cancel₀ _ (massPos M _ _)]
      rw [hB1, h1', mul_right_comm, hW1]
      linarith [congrArg (fun q => q * marg M.joint B w) hsum]
    -- Simplify ResPoly M0.joint
    have hprod_ne : (∏ v ∈ Poles, marg M0.joint (A' ∪ B) v) ≠ 0 :=
      prod_ne_zero_iff.mpr fun v _ => massPos M0 _ _
    have hdiv : ∑ w ∈ Poles, Rterm M0.joint w / marg M0.joint (A' ∪ B) w = 0 := by
      have eq : ResPoly M0.joint =
          (∏ v ∈ Poles, marg M0.joint (A' ∪ B) v) *
            ∑ w ∈ Poles, Rterm M0.joint w / marg M0.joint (A' ∪ B) w := by
        dsimp only [ResPoly]
        rw [mul_sum]
        refine sum_congr rfl fun w hw => ?_
        rw [← mul_prod_erase Poles (fun v => marg M0.joint (A' ∪ B) v) hw]
        have hmw : marg M0.joint (A' ∪ B) w ≠ 0 := massPos M0 _ _
        calc Rterm M0.joint w * ∏ v ∈ Poles.erase w, marg M0.joint (A' ∪ B) v
            = (∏ v ∈ Poles.erase w, marg M0.joint (A' ∪ B) v) *
                (marg M0.joint (A' ∪ B) w * (Rterm M0.joint w / marg M0.joint (A' ∪ B) w)) := by
              rw [mul_div_cancel₀ _ hmw, mul_comm]
          _ = marg M0.joint (A' ∪ B) w * (∏ v ∈ Poles.erase w, marg M0.joint (A' ∪ B) v) *
                (Rterm M0.joint w / marg M0.joint (A' ∪ B) w) := by ring
      rw [eq] at hRes0
      exact (mul_eq_zero.mp hRes0).resolve_left hprod_ne
    have hterm0 (w) (hw : w ∈ Poles) :
        Rterm M0.joint w / marg M0.joint (A' ∪ B) w =
        ((1 / 2 : ℝ) ^ A'.card) ^ 2 * mass M.joint W *
        (marg M.joint (insert y (insert t B)) w * mass M.joint W -
          mass M.joint (insert t W) * marg M.joint (insert y B) w) := by
      unfold Rterm
      rw [hdisA'_only (insert t B) (by simp [hta', hdisA'B]),
          hdisA'_only B hdisA'B, hmassZ0, hmasstZ0,
          hdisA' B hdisA'B w]
      have eqy1 : insert y (insert t (A' ∪ B)) = A' ∪ insert y (insert t B) := by
        ext i; simp only [mem_insert, mem_union, or_left_comm]
      have eqy2 : insert y (A' ∪ B) = A' ∪ insert y B := by
        ext i; simp only [mem_insert, mem_union, or_left_comm]
      rw [eqy1, eqy2, hdisA' (insert y (insert t B)) (by simp [hya', hta', hdisA'B]) w,
          hdisA' (insert y B) (by simp [hya', hdisA'B]) w]
      have hBne : marg M.joint B w ≠ 0 := massPos M _ _
      have hcb := hcondB1 w hw
      have h1 : (marg M.joint (insert t B) (Function.update w t 1) *
          ((1 / 2 : ℝ) ^ A'.card * mass M.joint W) +
          (1 / 2 : ℝ) ^ A'.card * mass M.joint (insert t W) * marg M.joint B w) =
          (1 / 2 : ℝ) ^ A'.card * (mass M.joint W * marg M.joint B w) := by
        linarith [congrArg ((1 / 2 : ℝ) ^ A'.card * ·) hcb]
      rw [h1]
      have hnum : (1 / 2 : ℝ) ^ A'.card * (mass M.joint W * marg M.joint B w) *
          ((1 / 2 : ℝ) ^ A'.card * marg M.joint (insert y (insert t B)) w *
              ((1 / 2 : ℝ) ^ A'.card * mass M.joint W) -
            (1 / 2 : ℝ) ^ A'.card * mass M.joint (insert t W) *
              ((1 / 2 : ℝ) ^ A'.card * marg M.joint (insert y B) w)) =
          ((1 / 2 : ℝ) ^ A'.card * marg M.joint B w) *
            (((1 / 2 : ℝ) ^ A'.card) ^ 2 * mass M.joint W *
              (marg M.joint (insert y (insert t B)) w * mass M.joint W -
                mass M.joint (insert t W) * marg M.joint (insert y B) w)) := by ring
      rw [hnum, mul_div_cancel_left₀ _ (mul_ne_zero hhalf hBne)]
    rw [sum_congr rfl hterm0, ← mul_sum] at hdiv
    have hcoeff : ((1 / 2 : ℝ) ^ A'.card) ^ 2 * mass M.joint W ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hhalf) (massPos M _ _)
    have hsum0 := (mul_eq_zero.mp hdiv).resolve_left hcoeff
    -- Sum over Poles = off S (nil _) collapses B = S ∪ W to W!
    have hPoles_eq : Poles = off S (nil (Fin n)) := by
      ext w
      simp only [Poles, off, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hw, hwZ⟩ i hi
        by_cases iz : i ∈ Z
        · exact hwZ i iz
        · exact hw i (by simp only [S, mem_sdiff] at hi; simp [show i ∉ A' from fun h => iz (hA'Z h),
            show i ∉ B from fun h => hi ⟨h, iz⟩])
      · intro hw
        refine ⟨fun i hi => hw i (by simp only [S, mem_sdiff]; intro h; exact hi (mem_union_right _ h.1)),
          fun i hi => hw i (by simp [S, hi])⟩
    rw [hPoles_eq, sum_sub_distrib, ← sum_mul, ← mul_sum] at hsum0
    have hSW : Disjoint S W := disjoint_left.mpr fun i hi hw => (mem_sdiff.mp hi).2 (hWZ hw)
    have hs1 : ∑ w ∈ off S (nil (Fin n)), marg M.joint (insert y (insert t B)) w =
        mass M.joint (insert y (insert t W)) := by
      have eq : insert y (insert t B) = S ∪ insert y (insert t W) := by
        rw [hBeq]; ext i; simp only [mem_insert, mem_union, or_assoc, or_comm, or_left_comm]
      rw [eq]
      exact sumMargSet M.joint (B := S) (A := insert y (insert t W))
        (by simp [show t ∉ S from fun h => tb (sdiff_subset h),
          show y ∉ S from fun h => yb (sdiff_subset h), hSW] :
          Disjoint S (insert y (insert t W))) (nil _)
    have hs2 : ∑ w ∈ off S (nil (Fin n)), marg M.joint (insert y B) w =
        mass M.joint (insert y W) := by
      have eq : insert y B = S ∪ insert y W := by
        rw [hBeq]; ext i; simp only [mem_insert, mem_union, or_assoc, or_comm]
      rw [eq]
      exact sumMargSet M.joint (B := S) (A := insert y W)
        (by simp [show y ∉ S from fun h => yb (sdiff_subset h), hSW] :
          Disjoint S (insert y W)) (nil _)
    rw [hs1, hs2] at hsum0
    apply hM1
    unfold cross
    rw [insert_comm t y]
    linarith

theorem under_sep_BA22 (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (nw1 : ¬ W_1.HoldsSets G R) :
    DSep (under G {t}) {t} (R 3) (R 2) :=
  restoreSet (R 2) Subset.rfl (acyclic_subgraph hg (underSub G {t}))
    (under_sep_BA_on_K22 hg hr hv nw1)

end Step2_UnderSep22

section Step3_IndividualAndFirstBlock22
variable {n : ℕ} {G : Graph (Fin n)} {t y b : Fin n}
  {A B M : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

/-- On a graph where A, B are sinks and t does not reach y, each b ∈ B is
    separated from either t (given A ∪ B\{b}) or y (given t, A, B\{b}). -/
theorem individual_sink22 (hg : Acyclic G) (ty : t ≠ y)
    (ta : t ∉ A) (tb : t ∉ B) (ya : y ∉ A) (yb : y ∉ B) (ab : Disjoint A B)
    (hb : b ∈ B) (sA : ∀ a ∈ A, ∀ i, a ∉ G i) (sB : ∀ v ∈ B, ∀ i, v ∉ G i)
    (nt : t ∉ ancestors G {y}) (hv : ValidBin22 G t y A B) :
    DSep G {t} {b} (A ∪ B.erase b) ∨ DSep G {y} {b} (insert t (A ∪ B.erase b)) := by
  classical
  induction hm : (A ∪ B.erase b).card using Nat.strong_induction_on generalizing A B with
  | ind m ih =>
    let B' := B.erase b
    let U := A ∪ B'
    let Z := insert t U
    have bt : b ≠ t := ne_of_mem_of_not_mem hb tb
    have by' : b ≠ y := ne_of_mem_of_not_mem hb yb
    have bA : b ∉ A := disjoint_right.mp ab hb
    have bU : b ∉ U := by simp [U, B', bA]
    have bZ : b ∉ Z := by simp [Z, bt, bU]
    have tU : t ∉ U := by simp [U, B', ta, tb]
    have yU : y ∉ U := by simp [U, B', ya, yb]
    by_cases hdrop : ∃ v ∈ U, DSep G {b} {v} (Z.erase v)
    · obtain ⟨v, hvU, hdv⟩ := hdrop
      have vt : v ≠ t := ne_of_mem_of_not_mem hvU tU
      have vy : v ≠ y := ne_of_mem_of_not_mem hvU yU
      have vb : v ≠ b := ne_of_mem_of_not_mem hvU bU
      have hZerase : Z.erase v = insert t (U.erase v) := by
        unfold Z; rw [erase_insert_of_ne vt.symm]
      rw [hZerase] at hdv
      rcases mem_union.mp hvU with hvA | hvB'
      · have hvB : v ∉ B := disjoint_left.mp ab hvA
        have hv' : ValidBin22 G t y (A.erase v) B := by
          apply ValidBin22.dropSinkA hg (sA v hvA) (notMem_erase _ _) hvB vt vy
          rwa [insert_erase hvA]
        have hUeq : A.erase v ∪ B.erase b = U.erase v := by
          ext i; by_cases iv : i = v
          · simp [iv, U, B', show v ∉ B.erase b from fun h => hvB (mem_of_mem_erase h)]
          · simp [iv, U, B']
        have hlt : (A.erase v ∪ B.erase b).card < m := by
          rw [hUeq]; exact (card_erase_lt_of_mem hvU).trans_eq hm
        rcases ih _ hlt (fun h => ta (mem_of_mem_erase h)) tb (fun h => ya (mem_of_mem_erase h))
          yb (ab.mono_left (erase_subset _ _)) hb (fun a ha => sA a (mem_of_mem_erase ha)) sB hv' rfl
          with d | d
        · left
          rw [hUeq] at d
          simpa only [insert_erase hvU] using (addCond hg d.symm (.inr hdv)).symm
        · right
          rw [hUeq] at d
          simpa only [insert_comm v t, insert_erase hvU] using (addCond hg d.symm (.inl hdv)).symm
      · have hvB : v ∈ B := mem_of_mem_erase hvB'
        have hvA : v ∉ A := disjoint_right.mp ab hvB
        have hv' : ValidBin22 G t y A (B.erase v) := by
          apply ValidBin22.dropSinkB hg (sB v hvB) hvA (notMem_erase _ _) vt vy
          rwa [insert_erase hvB]
        have hUeq : A ∪ (B.erase v).erase b = U.erase v := by
          ext i; by_cases iv : i = v
          · simp [iv, U, B', hvA]
          · simp [iv, U, B']
        have hlt : (A ∪ (B.erase v).erase b).card < m := by
          rw [hUeq]; exact (card_erase_lt_of_mem hvU).trans_eq hm
        rcases ih _ hlt ta (fun h => tb (mem_of_mem_erase h)) ya (fun h => yb (mem_of_mem_erase h))
          (ab.mono_right (erase_subset _ _)) (mem_erase.mpr ⟨vb.symm, hb⟩) sA
          (fun w hw => sB w (mem_of_mem_erase hw)) hv' rfl with d | d
        · left
          rw [hUeq] at d
          simpa only [insert_erase hvU] using (addCond hg d.symm (.inr hdv)).symm
        · right
          rw [hUeq] at d
          simpa only [insert_comm v t, insert_erase hvU] using (addCond hg d.symm (.inl hdv)).symm
    by_cases h1 : DSep G {t} {b} U
    · exact .inl h1
    right
    by_contra h2
    have hfull : ∀ v ∈ Z, ¬ DSep G {b} {v} (Z.erase v) := by
      intro v hvZ
      rcases mem_insert.mp hvZ with rfl | hvU
      · rw [erase_insert tU]; exact fun d => h1 d.symm
      · exact fun d => hdrop ⟨v, hvU, d⟩
    obtain ⟨M0, hcross0, hdiff0⟩ := Binary.separate hg bZ hfull (fun d => h2 d.symm)
    let x := Function.update (nil (Fin n)) t 1
    have hgenC : Generic G (fun M => cross M.joint Z b y ≠ 0) :=
      genLaw _ (fun P => cross P Z b y) (fun _ => Iff.rfl) (fun M N => crossPoly M N _ _ _)
    have hgenD := (genMany ((off Z (nil (Fin n))).erase (nil _))
      (Different (G := G) Z b) (fun z _ => genDiff G Z b z)
      (fun z hz => ⟨M0, hdiff0 z hz⟩)).1
    have hgenB := genCondNe G b (insert t B') Z x (nil _)
    have hexB : ∃ M : Net G, cond M.joint {b} (insert t B') x ≠ cond M.joint {b} Z (nil _) := by
      by_contra! he
      by_cases hAne : A.Nonempty
      · obtain ⟨a, haA⟩ := hAne
        have haZ : a ∈ Z := mem_insert_of_mem (mem_union_left _ haA)
        apply hfull a haZ
        apply Binary.distinguish hg bZ haZ (z := toggle a (nil _))
          (by simp [toggle, nil, flipBit])
        intro M
        obtain ⟨N, hn⟩ := flipLaw M a
        have eN := he N
        have eM := he M
        have aout : a ∉ insert b (insert t B') := by
          simp [ne_of_mem_of_not_mem haA bA, ne_of_mem_of_not_mem haA ta,
            show a ∉ B' from fun h => disjoint_left.mp ab haA (mem_of_mem_erase h)]
        have eq1 : IdTheory.cond N.joint {b} (insert t B') x = IdTheory.cond M.joint {b} (insert t B') x := by
          unfold IdTheory.cond
          rw [hn, hn, singleton_union]
          congr 1
          · exact marg_congr M.joint _ fun i hi =>
              ite_eq_right (ne_of_mem_of_not_mem hi aout)
          · exact marg_congr M.joint _ fun i hi =>
              ite_eq_right (ne_of_mem_of_not_mem hi (fun h => aout (mem_insert_of_mem h)))
        have eq2 : IdTheory.cond N.joint {b} Z (nil _) = IdTheory.cond M.joint {b} Z (toggle a (nil _)) := by
          unfold IdTheory.cond; rw [hn, hn]
        rw [← eM, ← eq1, eN, eq2]
      · have hAe : A = ∅ := not_nonempty_iff_eq_empty.mp hAne
        have hZeq : Z = insert t B' := by simp [Z, U, hAe]
        apply hfull t (mem_insert_self _ _)
        apply Binary.distinguish hg bZ (mem_insert_self _ _) (z := x) (by simp [x])
        intro M
        have eM := he M
        rw [← hZeq] at eM
        exact eM.symm
    obtain ⟨M, ⟨hcross, hdiff⟩, hneB⟩ :=
      meet (genAnd hgenC hgenD) hgenB ⟨M0, hcross0, hdiff0⟩ hexB
    -- Shift sink b to vanish at nil (Fin n)
    obtain ⟨N, d, hd, _, hsh, hsame⟩ := shiftAll M (sB b hb)
    let r := cond M.joint {b} Z (nil _)
    let u := r / d
    have hud : u * d = r := div_mul_cancel₀ _ hd.ne'
    have hrpos : 0 < r := div_pos (netPos M _ _) (netPos M _ _)
    have hAB : A ∪ B = insert b U := by
      ext i; by_cases ib : i = b
      · simp [ib, hb]
      · simp [ib, U, B']
    have htAB : insert t (A ∪ B) = insert b Z := by
      rw [hAB, insert_comm]
    -- Apply isolateRatio on All := off (insert t (A ∪ B)) (nil _)
    let All := off (insert t (A ∪ B)) (nil (Fin n))
    let Num (w : Fin n → Fin 2) (s : ℝ) : ℝ :=
      marg M.joint (insert t A) (Function.update w t 1) *
      marg (line M N s) (insert t B) (Function.update w t 1) *
      marg M.joint (insert t A) w *
      marg (line M N s) (insert y (insert t (A ∪ B))) w
    let Den (w : Fin n → Fin 2) (s : ℝ) : ℝ :=
      marg (line M N s) (insert t (A ∪ B)) w * marg M.joint A w
    let c (s : ℝ) : ℝ := (marg M.joint {t} x) ^ 2 * marg M.joint {y} (nil _)
    have h0 : Den (nil (Fin n)) u = 0 := by
      unfold Den
      rw [htAB, hsh u Z bZ (nil _), ite_eq_left rfl, hud]
      have eq : marg M.joint (insert b Z) (nil _) = r * marg M.joint Z (nil _) := by
        unfold r IdTheory.cond; rw [singleton_union, div_mul_cancel₀ _ (massPos M _ _)]
      rw [eq, sub_self, zero_mul]
    have hother (w) (hw : w ∈ All.erase (nil (Fin n))) : Den w u ≠ 0 := by
      unfold Den
      refine mul_ne_zero ?_ (massPos M _ _)
      rw [htAB, hsh u Z bZ w, hud]
      by_cases hwb : w b = 0
      · rw [ite_eq_left hwb]
        have hwZ : w ∈ (off Z (nil (Fin n))).erase (nil _) := by
          refine mem_erase.mpr ⟨ne_of_mem_erase hw, mem_off_iff.mpr (fun i hi => ?_)⟩
          by_cases ib : i = b
          · subst i; exact hwb
          · exact mem_off_iff.mp (mem_of_mem_erase hw) i (by rw [htAB]; simp [ib, hi])
        intro eq0
        apply hdiff w hwZ
        change r = IdTheory.cond M.joint {b} Z w
        rw [IdTheory.cond, singleton_union, eq_div_iff (massPos M _ _)]
        linarith
      · rw [ite_eq_right hwb]
        have hp : 0 < marg M.joint (insert b Z) w + r * marg M.joint Z w :=
          add_pos (netPos M _ _) (mul_pos hrpos (netPos M _ _))
        linarith
    have heq (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1) :
        ∑ w ∈ All, Num w s / Den w s = c s := by
      let Ms := along M N s hs he
      have hms : line M N s = Ms.joint := rfl
      have hval := hv Ms x
      have heff : Ms.effect t y x = marg M.joint {y} (nil _) := by
        rw [effect_eq_marg_of_no_reach hg Ms nt x, ← hms, hsame s {y} (by simp [by']) x]
        exact marg_congr M.joint {y} (by simp [x, ty.symm])
      rw [heff] at hval
      have htpos : marg M.joint {t} x ≠ 0 := massPos M _ _
      have hmul := congrArg (fun q => (marg M.joint {t} x) ^ 2 * q) hval
      unfold c
      rw [← hmul]
      have hAll : All = off (insert t (A ∪ B)) x := by
        ext w; simp only [All, off, mem_filter, mem_univ, true_and]
        refine forall_congr' fun i => forall_congr' fun hi => ?_
        have it : i ≠ t := fun e => hi (e ▸ mem_insert_self _ _)
        simp [x, Function.update_of_ne it]
      rw [hAll, ← singleton_union, union_comm {t},
        splitSum (show Disjoint (A ∪ B) ({t} : Finset (Fin n)) by simp [ta, tb]),
        valueOff22, mul_sum]
      refine sum_congr rfl fun z hz => ?_
      rw [mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun w hw => ?_
      have ez : z t = 1 := by
        have := mem_off_iff.mp hz t (by simp [ta, tb])
        simpa [x] using this
      have ewu : Function.update w t 1 = z := by
        funext i
        by_cases it : i = t
        · rw [it, Function.update_self, ez]
        · rw [Function.update_of_ne it, mem_off_iff.mp hw i (by simp [it])]
      have ht_eq : marg Ms.joint {t} z = marg M.joint {t} x := by
        rw [← hms, hsame s {t} (by simp [bt]) z]
        exact marg_congr M.joint {t} (by simp [ez, x])
      have h1 : IdTheory.cond Ms.joint A {t} z =
          marg M.joint (insert t A) (Function.update w t 1) / marg M.joint {t} x := by
        rw [IdTheory.cond, union_comm A {t}, singleton_union, ht_eq, ← hms, ewu,
          hsame s (insert t A) (by simp [bt, bA])]
      have h2 : IdTheory.cond Ms.joint B {t} z =
          marg (line M N s) (insert t B) (Function.update w t 1) / marg M.joint {t} x := by
        rw [IdTheory.cond, union_comm B {t}, singleton_union, ht_eq, ← hms, ewu]
      have h3 : IdTheory.cond Ms.joint {t} A w =
          marg M.joint (insert t A) w / marg M.joint A w := by
        rw [IdTheory.cond, singleton_union, ← hms, hsame s (insert t A) (by simp [bt, bA]),
          hsame s A bA]
      have h4 : IdTheory.cond Ms.joint {y} (insert t (A ∪ B)) w =
          marg (line M N s) (insert y (insert t (A ∪ B))) w /
            marg (line M N s) (insert t (A ∪ B)) w := by
        rw [IdTheory.cond, singleton_union, ← hms]
      rw [h1, h2, h3, h4]
      unfold Num Den
      exact field_quad htpos
    have hnum0 := isolateRatio (show nil (Fin n) ∈ All by simp [All, off]) Den Num c u
      (const _) (fun w => (margPoly M N _ _).mul (const _))
      (fun w => (((const _).mul (margPoly M N _ _)).mul (const _)).mul (margPoly M N _ _))
      heq (fun s hs he' w _ => mul_ne_zero (massPos (along M N s hs he') _ _) (massPos M _ _))
      h0 hother
    unfold Num at hnum0
    have hf1 : marg M.joint (insert t A) (Function.update (nil (Fin n)) t 1) ≠ 0 := massPos M _ _
    have hf3 : marg M.joint (insert t A) (nil (Fin n)) ≠ 0 := massPos M _ _
    have hf2 : marg (line M N u) (insert t B) (Function.update (nil (Fin n)) t 1) ≠ 0 := by
      have eqB : insert t B = insert b (insert t B') := by
        rw [← insert_erase hb, insert_comm]
      rw [eqB, hsh u (insert t B') (by simp [bt, B']) x,
        ite_eq_left (by simp [x, bt]), hud]
      intro eq0
      apply hneB
      change IdTheory.cond M.joint {b} (insert t B') x = r
      rw [IdTheory.cond, singleton_union, div_eq_iff (massPos M _ _)]
      linarith
    have hf4 : marg (line M N u) (insert y (insert t (A ∪ B))) (nil (Fin n)) ≠ 0 := by
      rw [htAB, insert_comm y b, hsh u (insert y Z) (by simp [by', bZ]) (nil _),
        ite_eq_left rfl, hud]
      intro eq0
      apply hcross
      unfold cross mass
      have er : r * marg M.joint Z (nil _) = marg M.joint (insert b Z) (nil _) := by
        unfold r IdTheory.cond; rw [singleton_union, div_mul_cancel₀ _ (massPos M _ _)]
      have hmul := congrArg (fun q => q * marg M.joint Z (nil _)) eq0
      rw [sub_mul, mul_right_comm r, er, zero_mul] at hmul
      exact hmul
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hf1 hf2) hf3) hf4 hnum0

theorem individual22 (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hb : b ∈ R 3) :
    DSep (under G {b}) {t} {b} (R 2 ∪ (R 3).erase b) ∨
    DSep (under G {b}) {y} {b} (insert t (R 2 ∪ (R 3).erase b)) := by
  obtain ⟨ty, ta, tb, ya, yb, ab⟩ := apart hr
  let A := R 2
  let B := R 3
  let J := under G (A ∪ B)
  have hsub : J.Sub G := underSub G (A ∪ B)
  have hJ : Acyclic J := acyclic_subgraph hg hsub
  have nt : t ∉ ancestors J {y} :=
    no_directed_path_avoiding_sets22 hg ty (by simp [A, B, ta, tb]) (by simp [A, B, ya, yb])
      (validOn22_of_binding hr hv)
  have hbin : ValidBin22 J t y A B :=
    (validBin22_of_validOn22 (validOn22_of_binding hr hv)).sub hsub
  have sA : ∀ a ∈ A, ∀ i, a ∉ J i := fun a ha i h => (mem_sdiff.mp h).2 (mem_union_left _ ha)
  have sB : ∀ v ∈ B, ∀ i, v ∉ J i := fun v hv i h => (mem_sdiff.mp h).2 (mem_union_right _ hv)
  have hJu : J = under (under G {b}) (A ∪ B.erase b) := by
    funext i; ext j
    simp only [J, under, mem_sdiff, mem_union, mem_singleton, mem_erase]
    constructor
    · rintro ⟨hj, hno⟩; push Not at hno
      exact ⟨⟨hj, fun e => hno.2 (e ▸ hb)⟩, fun h => h.elim hno.1 (fun h2 => hno.2 h2.2)⟩
    · rintro ⟨⟨hj, hnb⟩, hno⟩
      exact ⟨hj, fun h => h.elim (fun h1 => hno (.inl h1))
        (fun h2 => by by_cases jb : j = b; exact hnb jb; exact hno (.inr ⟨jb, h2⟩))⟩
  rcases individual_sink22 hJ ty ta tb ya yb ab hb sA sB nt hbin with d | d
  · left
    rw [hJu] at d
    exact restore (A ∪ B.erase b) Subset.rfl d
  · right
    rw [hJu] at d
    exact restore (A ∪ B.erase b) (subset_insert t _) d

/-- The first block of B reached from t before passing through any vertex of B. -/
def FirstBlock22 (G : Graph (Fin n)) (t : Fin n) (B M : Finset (Fin n)) : Prop :=
  ∀ i, i ∈ M ↔ i ∈ B ∧ Reaches (under G B) t i

theorem firstBlock_exists (G : Graph (Fin n)) (t : Fin n) (B : Finset (Fin n)) :
    ∃ M, FirstBlock22 G t B M := by
  classical
  exact ⟨B.filter (fun i => Reaches (under G B) t i), fun _ => mem_filter⟩

namespace FirstBlock22
variable (p : FirstBlock22 G t B M)
include p

theorem sub : M ⊆ B := fun i hi => ((p i).mp hi).1

theorem reaches_under (hi : i ∈ M) : Reaches (under G M) t i :=
  reaches_sub (fun _ => sdiff_subset_sdiff Subset.rfl p.sub) ((p i).mp hi).2

theorem lift {i} (r : Reaches (under G M) t i) : Reaches (under G B) t i := by
  induction r with
  | refl => exact .refl
  | @tail j k r e ih =>
    exact ih.tail (mem_sdiff.mpr ⟨(mem_sdiff.mp e).1, fun jb =>
      (mem_sdiff.mp e).2 ((p _).mpr ⟨jb, ih⟩)⟩)

theorem stops (na : t ∉ ancestors G A) :
    t ∉ ancestors (under G M) ((B \ M) ∪ A) := by
  intro h
  obtain ⟨i, hi, r⟩ := anc_iff_reaches.mp h
  rcases mem_union.mp hi with ib | ia
  · exact (mem_sdiff.mp ib).2 ((p _).mpr ⟨sdiff_subset ib, p.lift r⟩)
  exact na (anc_iff_reaches.mpr ⟨i, ia, reaches_sub (underSub _ _) r⟩)

theorem stops_bar (na : t ∉ ancestors G A) (tb : t ∉ B) :
    t ∉ ancestors (bar G M) ((B \ M) ∪ A) := by
  intro h
  obtain ⟨i, hi, r⟩ := anc_iff_reaches.mp h
  have tr : i ∉ M ∧ Reaches (under G M) t i := by
    clear hi
    induction r with
    | refl => exact ⟨fun h => tb (p.sub h), .refl⟩
    | @tail j k _ e ih => exact ⟨fun h => by simp [bar, h] at e,
        ih.2.tail (mem_sdiff.mpr ⟨barSub _ _ _ e, ih.1⟩)⟩
  exact p.stops na (anc_iff_reaches.mpr ⟨i, hi, tr.2⟩)

theorem barSep (hg : Acyclic G) (na : t ∉ ancestors G A) (tb : t ∉ B) :
    DSep (bar G M) M (insert t A) ∅ := by
  apply sepOne (acyclic_subgraph hg (barSub G M))
  intro b hb i hi
  refine ⟨sep_dir_empty_of_no_common_source (bar G M) b i ?_,
    sep_dir_empty_of_no_common_source (bar G M) i b ?_⟩
  · intro q pq pi
    obtain rfl := root_source (by simp [bar, hb]) pq
    have r := reaches_sub (underSub G B) ((p q).mp hb).2
    have w := reaches_sub (barSub G M) pi
    rcases mem_insert.mp hi with rfl | hi
    · exact reaches_asymm_of_ne hg r (ne_of_mem_of_not_mem (p.sub hb) tb) w
    · exact na (anc_iff_reaches.mpr ⟨_, hi, r.trans w⟩)
  · intro q pi pq
    obtain rfl := root_source (by simp [bar, hb]) pq
    have r := reaches_sub (underSub G B) ((p q).mp hb).2
    have w := reaches_sub (barSub G M) pi
    rcases mem_insert.mp hi with rfl | hi
    · exact reaches_asymm_of_ne hg r (ne_of_mem_of_not_mem (p.sub hb) tb) w
    · exact na (anc_iff_reaches.mpr ⟨_, hi, r.trans w⟩)

theorem block (hg : Acyclic G) (na : t ∉ ancestors G A) (tb : t ∉ B)
    (d : DSep (under G {t}) {t} B A) :
    DSep (bar G M) {t} (M ∪ (B \ M)) A := by
  have q := restrictSep d (sdiff_subset (t := M)) Subset.rfl subset_union_right
  have ac := acyclic_subgraph hg (barSub G M)
  have e := uncutTreatment ac (p.stops_bar na tb)
    (sepSub (fun i => sdiff_subset_sdiff (barSub G M i) Subset.rfl) q)
  have b := p.barSep hg na tb
  have z : DSep (bar G M) {t} M A :=
    (restrictSep b (by simp) (empty_subset _) (by simp)).symm
  apply sepOne ac
  intro i hi j hj
  obtain rfl := mem_singleton.mp hi
  rcases mem_union.mp hj with h | h
  · exact restrictSep z (singleton_subset_iff.mpr h) Subset.rfl subset_union_right
  · exact restrictSep e (singleton_subset_iff.mpr h) Subset.rfl subset_union_right

omit p in
theorem firstY (p : FirstBlock22 G t (R 3) M) (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (na : t ∉ ancestors G (R 2)) :
    DSep (under G M) {y} M (insert t (R 2 ∪ (R 3 \ M))) := by
  obtain ⟨ty, ta, tb, ya, yb, ab⟩ := apart hr
  have tm : t ∉ M := fun h => tb (p.sub h)
  have am := ab.mono_right p.sub
  have ym : y ∉ M := fun h => yb (p.sub h)
  have cut := p.stops na
  rw [union_comm] at cut
  apply allSep (acyclic_subgraph hg (underSub G M)) ym
    (by simp [ya, yb, ty.symm]) (by simp [tm, am.symm, disjoint_sdiff])
  intro i hi
  have s : (under G M).Sub (under G {i}) :=
    fun _ => sdiff_subset_sdiff Subset.rfl (singleton_subset_iff.mpr hi)
  have q : M.erase i ∪ (R 2 ∪ (R 3 \ M)) = R 2 ∪ (R 3).erase i := by
    rw [union_left_comm]
    congr 1
    ext j
    by_cases ji : j = i
    · simp [ji, hi]
    by_cases jm : j ∈ M
    · simp [ji, jm, p.sub jm]
    simp [ji, jm]
  rcases individual22 hg hr hv (p.sub hi) with h | h
  · have reach := p.reaches_under hi
    have u := not_sep_of_common_source (under G M)
      (under (under G M) (R 2 ∪ (R 3 \ M))) (underSub _ _) t i
      (M.erase i ∪ (R 2 ∪ (R 3 \ M))) (by simp [tm, ta, tb])
      (by simp [disjoint_right.mp am hi, hi])
      (fun j k e m => (mem_union.mp m).elim
        (fun jh => (mem_sdiff.mp (mem_sdiff.mp e).1).2 (mem_of_mem_erase jh))
        (mem_sdiff.mp e).2) t .refl
    rw [q] at u
    apply (u _ (sepSub s h)).elim
    clear h hi q s u
    induction reach with
    | refl => exact .refl
    | @tail j k v e ih =>
      exact ih.tail (mem_sdiff.mpr ⟨e, fun a => cut (anc_iff_reaches.mpr ⟨j, a, v⟩)⟩)
  · rw [union_insert, q]
    exact sepSub s h

end FirstBlock22

end Step3_IndividualAndFirstBlock22

section Step4_PruneD41
variable {n : ℕ} {G K : Graph (Fin n)} {t y : Fin n}
  {A B Z S : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

theorem moralAdj_symm {L : Finset (Fin n)} {i j : Fin n}
    (h : moralAdj G L i j) : moralAdj G L j i := by
  refine ⟨h.2.1, h.1, ?_⟩
  rcases h.2.2 with e | e | ⟨c, hc, e1, e2⟩
  · exact Or.inr (Or.inl e)
  · exact Or.inl e
  · exact Or.inr (Or.inr ⟨c, hc, e2, e1⟩)

theorem mem_addNeighbours_symm {L S : Finset (Fin n)} {a b : Fin n}
    (ha : a ∉ S) (_hb : b ∉ S)
    (h : b ∈ (addNeighbours G L S)^[Fintype.card (Fin n)] {a}) :
    a ∈ (addNeighbours G L S)^[Fintype.card (Fin n)] {b} := by
  let R := (addNeighbours G L S)^[Fintype.card (Fin n)] {b}
  have hfix : addNeighbours G L S R = R :=
    iterate_finset_fixed (addNeighbours G L S) (fun _ => subset_union_left) {b}
  have hbR : b ∈ R := subset_iterate_finset (addNeighbours G L S)
    (fun _ => subset_union_left) {b} _ (mem_singleton_self b)
  have hclosed : ∀ i j, j ∈ R → i ∉ S → moralAdj G L i j → i ∈ R := by
    intro i j hj hi had
    rw [← hfix, mem_addNeighbours_iff]
    exact .inr ⟨hi, j, hj, moralAdj_symm had⟩
  -- Show by induction on k that for any u ∈ iterate^[k] {a}, if u ∈ R then a ∈ R!
  suffices H : ∀ k, ∀ u ∈ (addNeighbours G L S)^[k] {a}, u ∈ R → a ∈ R by
    exact H _ b h hbR
  intro k
  induction k with
  | zero =>
    intro u hu huR
    rwa [mem_singleton.mp hu] at huR
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro u hu huR
    rw [mem_addNeighbours_iff] at hu
    rcases hu with hprev | ⟨_, j, hj, had⟩
    · exact ih u hprev huR
    · have hjS : j ∉ S := by
        have hnotS : ∀ m, ∀ x ∈ (addNeighbours G L S)^[m] {a}, x ∉ S := by
          intro m
          induction m with
          | zero => intro x hx; rwa [mem_singleton.mp hx]
          | succ m ihm =>
            rw [Function.iterate_succ_apply']
            intro x hx
            rw [mem_addNeighbours_iff] at hx
            rcases hx with hp | ⟨hxS, _⟩
            · exact ihm x hp
            · exact hxS
        exact hnotS k j hj
      exact ih j hj (hclosed j u huR hjS had)

theorem sep_both_find_drop (hK : Acyclic K) (_ty : t ≠ y)
    (ht : t ∉ Z) (hy : y ∉ Z) (hZ : Z.Nonempty)
    (h0 : DSep K {t} {y} ∅) (hz : DSep K {t} {y} Z) :
    ∃ v ∈ Z, DSep K {t} {y} (Z.erase v) ∧
      (DSep K {t} {v} (Z.erase v) ∨ DSep K {y} {v} (Z.erase v)) := by
  classical
  have hdis_ty : ∀ i, i ∈ ancestors K {t} → i ∈ ancestors K {y} → False := by
    intro i it iy
    exact not_sep_of_common_source K K (fun _ _ e => e) t y ∅
      (notMem_empty _) (notMem_empty _) (fun _ _ _ => notMem_empty _) i
      ((mem_ancestors_singleton_iff _ _ _).mp it)
      ((mem_ancestors_singleton_iff _ _ _).mp iy) h0
  by_cases hex : ∃ w ∈ Z, w ∉ ancestors K {t} ∧ w ∉ ancestors K {y}
  · obtain ⟨rank, hrank⟩ := hK
    let U := Z.filter (fun w => w ∉ ancestors K {t} ∧ w ∉ ancestors K {y})
    have hUne : U.Nonempty := by
      obtain ⟨w, hwZ, hwt, hwy⟩ := hex
      exact ⟨w, mem_filter.mpr ⟨hwZ, hwt, hwy⟩⟩
    obtain ⟨v, hvU, hvmax⟩ := U.exists_max_image rank hUne
    obtain ⟨hvZ, hvt, hvy⟩ := mem_filter.mp hvU
    have vt : v ≠ t := ne_of_mem_of_not_mem hvZ ht
    have vy : v ≠ y := ne_of_mem_of_not_mem hvZ hy
    let S := Z.erase v
    have hno_anc : v ∉ ancestors K ({t} ∪ {y} ∪ S) := by
      intro h
      obtain ⟨w, hw, p⟩ := anc_iff_reaches.mp h
      rcases mem_union.mp hw with hw | hw
      · rcases mem_union.mp hw with hw | hw
        · rw [mem_singleton.mp hw] at p
          exact hvt ((mem_ancestors_singleton_iff _ _ _).mpr p)
        · rw [mem_singleton.mp hw] at p
          exact hvy ((mem_ancestors_singleton_iff _ _ _).mpr p)
      · have hwZ : w ∈ Z := mem_of_mem_erase hw
        have hwv : w ≠ v := ne_of_mem_erase hw
        by_cases hwt : w ∈ ancestors K {t}
        · obtain ⟨_, h1, q⟩ := anc_iff_reaches.mp hwt
          rw [mem_singleton.mp h1] at q
          exact hvt ((mem_ancestors_singleton_iff _ _ _).mpr (p.trans q))
        by_cases hwy : w ∈ ancestors K {y}
        · obtain ⟨_, h1, q⟩ := anc_iff_reaches.mp hwy
          rw [mem_singleton.mp h1] at q
          exact hvy ((mem_ancestors_singleton_iff _ _ _).mpr (p.trans q))
        have hwU : w ∈ U := mem_filter.mpr ⟨hwZ, hwt, hwy⟩
        obtain ⟨u, hvu, huw⟩ := parent_on_path p hwv
        have hlt : rank v < rank w :=
          (rank_le_reaches hrank hvu).trans_lt (hrank w u huw)
        exact (not_lt_of_ge (hvmax w hwU)) hlt
    have hz' : DSep K {t} {y} S := by
      have dir {a b : Fin n} (ha : a ∉ Z) (hb : b ∉ Z)
          (hd : DSepDir K {a} {b} Z) (hab : ({a} : Finset (Fin n)) ∪ {b} = {t} ∪ {y}) :
          DSepDir K {a} {b} S := by
        let L' := ancestors K ({a} ∪ {b} ∪ S)
        let L := ancestors K ({a} ∪ {b} ∪ Z)
        have hL'sub : L' ⊆ L := ancMono (union_subset_union Subset.rfl (erase_subset v Z))
        have hvL' : v ∉ L' := by simpa only [L', hab] using hno_anc
        have hstep : ∀ R R', R ⊆ R' → addNeighbours K L' S R ⊆ addNeighbours K L Z R' := by
          intro R R' hR j hj
          rw [mem_addNeighbours_iff] at hj ⊢
          rcases hj with hj | ⟨hjS, i, hi, hiL', hjL', he⟩
          · exact .inl (hR hj)
          · have hjv : j ≠ v := fun e => hvL' (e ▸ hjL')
            have hjZ : j ∉ Z := fun h => hjS (mem_erase.mpr ⟨hjv, h⟩)
            refine .inr ⟨hjZ, i, hR hi, hL'sub hiL', hL'sub hjL', ?_⟩
            rcases he with e | e | ⟨c, hc, e⟩
            · exact Or.inl e
            · exact Or.inr (Or.inl e)
            · exact Or.inr (Or.inr ⟨c, hL'sub hc, e⟩)
        have hinit : ({a} : Finset (Fin n)) \ S ⊆ ({a} : Finset (Fin n)) \ Z := by
          intro i hi
          obtain rfl := mem_singleton.mp (mem_sdiff.mp hi).1
          exact mem_sdiff.mpr ⟨mem_singleton_self _, ha⟩
        apply disjoint_left.mpr
        intro i hi hib
        have ib : i = b := mem_singleton.mp (mem_sdiff.mp hib).1
        exact disjoint_left.mp hd
          (iterate_mono_subset hstep hinit (Fintype.card (Fin n)) hi)
          (mem_sdiff.mpr ⟨mem_singleton.mpr ib, ib ▸ hb⟩)
      exact ⟨dir ht hy hz.1 rfl, dir hy ht hz.2 (union_comm _ _)⟩
    refine ⟨v, hvZ, hz', ?_⟩
    by_contra hboth
    push Not at hboth
    obtain ⟨hnt, hny⟩ := hboth
    let L := ancestors K ({t} ∪ {y} ∪ Z)
    have hvL : v ∈ L := anc_iff_reaches.mpr ⟨v, mem_union_right _ hvZ, .refl⟩
    have hno_child : ∀ c ∈ L, v ∉ K c := by
      intro c hc hvc
      obtain ⟨w, hw, p⟩ := anc_iff_reaches.mp hc
      by_cases wv : w = v
      · subst w
        exact mem_parent_no_reverse ⟨rank, hrank⟩ hvc p
      · have hw' : w ∈ {t} ∪ {y} ∪ S := by
          rcases mem_union.mp hw with hw | hw
          · exact mem_union_left _ hw
          · exact mem_union_right _ (mem_erase.mpr ⟨wv, hw⟩)
        exact hno_anc (anc_iff_reaches.mpr ⟨w, hw', p.head hvc⟩)
    have hparent_of_adj {j : Fin n} (had : moralAdj K L j v) : j ∈ K v := by
      rcases had.2.2 with e | e | ⟨c, hc, _, hvc⟩
      · exact (hno_child j had.1 e).elim
      · exact e
      · exact (hno_child c hc hvc).elim
    let Rt := (addNeighbours K L Z)^[Fintype.card (Fin n)] ({t} \ Z)
    have hRt_fix : addNeighbours K L Z Rt = Rt :=
      iterate_finset_fixed (addNeighbours K L Z) (fun _ => subset_union_left) _
    have ht_Rt : t ∈ Rt :=
      subset_iterate_finset (addNeighbours K L Z) (fun _ => subset_union_left) _ _
        (mem_sdiff.mpr ⟨mem_singleton_self t, ht⟩)
    have hRt_notZ : ∀ i ∈ Rt, i ∉ Z := by
      suffices H : ∀ k, ∀ i ∈ (addNeighbours K L Z)^[k] ({t} \ Z), i ∉ Z from H _
      intro k
      induction k with
      | zero => intro i hi; exact (mem_sdiff.mp hi).2
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        intro i hi
        rw [mem_addNeighbours_iff] at hi
        rcases hi with hp | ⟨hiZ, _⟩
        · exact ih i hp
        · exact hiZ
    have hRt_step (i j : Fin n) (hi : i ∈ Rt) (hj : j ∉ Z) (had : moralAdj K L i j) : j ∈ Rt := by
      rw [← hRt_fix, mem_addNeighbours_iff]
      exact .inr ⟨hj, i, hi, had⟩
    have hinv1 (k : ℕ) : ∀ i ∈ (addNeighbours K L S)^[k] {t},
        i ∈ Rt ∨ (i = v ∧ ∃ p ∈ K v, p ∈ Rt) := by
      induction k with
      | zero =>
        intro i hi
        rw [mem_singleton.mp hi]
        exact .inl ht_Rt
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        intro i hi
        rw [mem_addNeighbours_iff] at hi
        rcases hi with hp | ⟨hiS, j, hj, had⟩
        · exact ih i hp
        · rcases ih j hj with hjRt | ⟨hjv, p, hpv, hpRt⟩
          · by_cases iv : i = v
            · subst i
              exact .inr ⟨rfl, j, hparent_of_adj had, hjRt⟩
            · exact .inl (hRt_step j i hjRt (fun h => hiS (mem_erase.mpr ⟨iv, h⟩)) had)
          · rw [hjv] at had
            by_cases iv : i = v
            · exact .inr ⟨iv, p, hpv, hpRt⟩
            · have hiv : i ∈ K v := hparent_of_adj (moralAdj_symm had)
              have hpi : moralAdj K L p i :=
                ⟨ancestors_parent_closed K _ hvL hpv, ancestors_parent_closed K _ hvL hiv,
                  Or.inr (Or.inr ⟨v, hvL, hpv, hiv⟩)⟩
              exact .inl (hRt_step p i hpRt (fun h => hiS (mem_erase.mpr ⟨iv, h⟩)) hpi)
    -- Extract v ∈ (addNeighbours K L S)^[card] {t} from hnt
    have hv_from_t : v ∈ (addNeighbours K L S)^[Fintype.card (Fin n)] {t} := by
      have hsubL : ancestors K ({t} ∪ {v} ∪ S) ⊆ L := by
        apply ancMono
        intro i hi
        rcases mem_union.mp hi with hi | hi
        · rcases mem_union.mp hi with hi | hi
          · exact mem_union_left _ (mem_union_left _ hi)
          · rw [mem_singleton.mp hi]; exact mem_union_right _ hvZ
        · exact mem_union_right _ (mem_of_mem_erase hi)
      have hdir : ¬ DSepDir K {t} {v} S := by
        intro hd
        apply hnt
        refine ⟨hd, ?_⟩
        apply disjoint_left.mpr
        intro i hi hit
        have hit' : i = t := mem_singleton.mp (mem_sdiff.mp hit).1
        rw [hit'] at hi
        have ev : ({v} : Finset (Fin n)) \ S = {v} := by
          ext j; simp only [mem_sdiff]; exact ⟨And.left, fun h => ⟨h, mem_singleton.mp h ▸ notMem_erase v Z⟩⟩
        have et : ({t} : Finset (Fin n)) \ S = {t} := by
          ext j; simp only [mem_sdiff]; exact ⟨And.left, fun h => ⟨h, mem_singleton.mp h ▸ fun q => ht (mem_of_mem_erase q)⟩⟩
        rw [ev] at hi
        have hsym := mem_addNeighbours_symm (notMem_erase v Z) (fun q => ht (mem_of_mem_erase q)) hi
        rw [union_comm {v} {t}] at hsym
        exact disjoint_left.mp hd (by rwa [et]) (by rw [ev]; exact mem_singleton_self v)
      have hstep : ∀ R R', R ⊆ R' →
          addNeighbours K (ancestors K ({t} ∪ {v} ∪ S)) S R ⊆ addNeighbours K L S R' := by
        intro R R' hR j hj
        rw [mem_addNeighbours_iff] at hj ⊢
        rcases hj with hj | ⟨hjS, i, hi, hiA, hjA, he⟩
        · exact .inl (hR hj)
        · refine .inr ⟨hjS, i, hR hi, hsubL hiA, hsubL hjA, ?_⟩
          rcases he with e | e | ⟨c, hc, e⟩
          · exact Or.inl e
          · exact Or.inr (Or.inl e)
          · exact Or.inr (Or.inr ⟨c, hsubL hc, e⟩)
      unfold DSepDir at hdir
      rw [Finset.not_disjoint_iff] at hdir
      obtain ⟨j, hj1, hj2⟩ := hdir
      have hjv : j = v := mem_singleton.mp (mem_sdiff.mp hj2).1
      rw [hjv] at hj1
      exact iterate_mono_subset hstep sdiff_subset (Fintype.card (Fin n)) hj1
    obtain ⟨p, hpv, hpRt⟩ := ((hinv1 _ v hv_from_t).resolve_left (fun h => hRt_notZ v h hvZ)).2
    -- Extract y ∈ (addNeighbours K L S)^[card] {v} from hny
    have hy_from_v : y ∈ (addNeighbours K L S)^[Fintype.card (Fin n)] {v} := by
      have hsubL : ancestors K ({v} ∪ {y} ∪ S) ⊆ L := by
        apply ancMono
        intro i hi
        rcases mem_union.mp hi with hi | hi
        · rcases mem_union.mp hi with hi | hi
          · rw [mem_singleton.mp hi]; exact mem_union_right _ hvZ
          · exact mem_union_left _ (mem_union_right _ hi)
        · exact mem_union_right _ (mem_of_mem_erase hi)
      have hdir : ¬ DSepDir K {v} {y} S := by
        intro hd
        apply hny
        refine ⟨?_, hd⟩
        apply disjoint_left.mpr
        intro i hi hiv
        have hiv' : i = v := mem_singleton.mp (mem_sdiff.mp hiv).1
        rw [hiv'] at hi
        have ev : ({v} : Finset (Fin n)) \ S = {v} := by
          ext j; simp only [mem_sdiff]; exact ⟨And.left, fun h => ⟨h, mem_singleton.mp h ▸ notMem_erase v Z⟩⟩
        have ey : ({y} : Finset (Fin n)) \ S = {y} := by
          ext j; simp only [mem_sdiff]; exact ⟨And.left, fun h => ⟨h, mem_singleton.mp h ▸ fun q => hy (mem_of_mem_erase q)⟩⟩
        rw [ey] at hi
        have hsym := mem_addNeighbours_symm (fun q => hy (mem_of_mem_erase q)) (notMem_erase v Z) hi
        rw [union_comm {y} {v}] at hsym
        exact disjoint_left.mp hd (by rwa [ev]) (by rw [ey]; exact mem_singleton_self y)
      have hstep : ∀ R R', R ⊆ R' →
          addNeighbours K (ancestors K ({v} ∪ {y} ∪ S)) S R ⊆ addNeighbours K L S R' := by
        intro R R' hR j hj
        rw [mem_addNeighbours_iff] at hj ⊢
        rcases hj with hj | ⟨hjS, i, hi, hiA, hjA, he⟩
        · exact .inl (hR hj)
        · refine .inr ⟨hjS, i, hR hi, hsubL hiA, hsubL hjA, ?_⟩
          rcases he with e | e | ⟨c, hc, e⟩
          · exact Or.inl e
          · exact Or.inr (Or.inl e)
          · exact Or.inr (Or.inr ⟨c, hsubL hc, e⟩)
      unfold DSepDir at hdir
      rw [Finset.not_disjoint_iff] at hdir
      obtain ⟨j, hj1, hj2⟩ := hdir
      have hjy : j = y := mem_singleton.mp (mem_sdiff.mp hj2).1
      rw [hjy] at hj1
      exact iterate_mono_subset hstep sdiff_subset (Fintype.card (Fin n)) hj1
    have hinv2 (k : ℕ) : ∀ i ∈ (addNeighbours K L S)^[k] {v}, i ∈ Rt ∨ i = v := by
      induction k with
      | zero => intro i hi; exact .inr (mem_singleton.mp hi)
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        intro i hi
        rw [mem_addNeighbours_iff] at hi
        rcases hi with hp | ⟨hiS, j, hj, had⟩
        · exact ih i hp
        · rcases ih j hj with hjRt | hjv
          · by_cases iv : i = v
            · exact .inr iv
            · exact .inl (hRt_step j i hjRt (fun h => hiS (mem_erase.mpr ⟨iv, h⟩)) had)
          · rw [hjv] at had
            by_cases iv : i = v
            · exact .inr iv
            · have hiv : i ∈ K v := hparent_of_adj (moralAdj_symm had)
              have hpi : moralAdj K L p i :=
                ⟨ancestors_parent_closed K _ hvL hpv, ancestors_parent_closed K _ hvL hiv,
                  Or.inr (Or.inr ⟨v, hvL, hpv, hiv⟩)⟩
              exact .inl (hRt_step p i hpRt (fun h => hiS (mem_erase.mpr ⟨iv, h⟩)) hpi)
    have hyRt : y ∈ Rt := (hinv2 _ y hy_from_v).resolve_right vy.symm
    exact disjoint_left.mp hz.1 hyRt (mem_sdiff.mpr ⟨mem_singleton_self y, hy⟩)
  · push Not at hex
    have hall : ∀ w ∈ Z, w ∈ ancestors K {t} ∨ w ∈ ancestors K {y} := fun w hw =>
      by_cases (fun h => .inl h) (fun h => .inr (hex w hw h))
    obtain ⟨v, hvZ⟩ := hZ
    have sep_pair {a b : Fin n} (ha : a ∈ ancestors K {t}) (hb : b ∈ ancestors K {y})
        (hab : {a} ∪ {b} ∪ Z.erase v ⊆ {t} ∪ {y} ∪ Z) : DSep K {a} {b} (Z.erase v) := by
      have hLsub : ∀ c ∈ ancestors K ({a} ∪ {b} ∪ Z.erase v),
          c ∈ ancestors K {t} ∨ c ∈ ancestors K {y} := by
        intro c hc
        obtain ⟨w, hw, p⟩ := anc_iff_reaches.mp hc
        have hw' := hab hw
        have base : w ∈ ancestors K {t} ∨ w ∈ ancestors K {y} := by
          rcases mem_union.mp hw' with hw' | hw'
          · rcases mem_union.mp hw' with hw' | hw'
            · rw [mem_singleton.mp hw']; exact .inl (seed_mem_ancestors _ _ (mem_singleton_self t))
            · rw [mem_singleton.mp hw']; exact .inr (seed_mem_ancestors _ _ (mem_singleton_self y))
          · exact hall w hw'
        rcases base with bt | by'
        · obtain ⟨_, h1, q⟩ := anc_iff_reaches.mp bt
          rw [mem_singleton.mp h1] at q
          exact .inl ((mem_ancestors_singleton_iff _ _ _).mpr (p.trans q))
        · obtain ⟨_, h1, q⟩ := anc_iff_reaches.mp by'
          rw [mem_singleton.mp h1] at q
          exact .inr ((mem_ancestors_singleton_iff _ _ _).mpr (p.trans q))
      have hstep {L : Finset (Fin n)} (hL : ∀ c ∈ L, c ∈ ancestors K {t} ∨ c ∈ ancestors K {y})
          {i j : Fin n} (had : moralAdj K L i j) :
          (i ∈ ancestors K {t} ↔ j ∈ ancestors K {t}) := by
        have one {x z : Fin n} (hx : x ∈ ancestors K {t}) (h : moralAdj K L x z) :
            z ∈ ancestors K {t} := by
          rcases h.2.2 with e | e | ⟨c, hc, hxc, hzc⟩
          · exact ancestors_parent_closed K {t} hx e
          · exact (hL z h.2.1).resolve_right fun hz =>
              hdis_ty x hx (ancestors_parent_closed K {y} hz e)
          · have hct : c ∈ ancestors K {t} := (hL c hc).resolve_right fun hcy =>
              hdis_ty x hx (ancestors_parent_closed K {y} hcy hxc)
            exact ancestors_parent_closed K {t} hct hzc
        exact ⟨fun hx => one hx had, fun hx => one hx (moralAdj_symm had)⟩
      have hdir1 : DSepDir K {a} {b} (Z.erase v) := by
        have hiter (k : ℕ) : ∀ i ∈ (addNeighbours K (ancestors K ({a} ∪ {b} ∪ Z.erase v))
            (Z.erase v))^[k] ({a} \ Z.erase v), i ∈ ancestors K {t} := by
          induction k with
          | zero => intro i hi; rw [mem_singleton.mp (mem_sdiff.mp hi).1]; exact ha
          | succ k ih =>
            rw [Function.iterate_succ_apply']
            intro i hi
            rw [mem_addNeighbours_iff] at hi
            rcases hi with hp | ⟨_, j, hj, had⟩
            · exact ih i hp
            · exact (hstep hLsub had).mp (ih j hj)
        apply disjoint_left.mpr
        intro i hi hib
        rw [mem_singleton.mp (mem_sdiff.mp hib).1] at hi
        exact hdis_ty b (hiter _ b hi) hb
      have hdir2 : DSepDir K {b} {a} (Z.erase v) := by
        have hLsub' : ∀ c ∈ ancestors K ({b} ∪ {a} ∪ Z.erase v),
            c ∈ ancestors K {t} ∨ c ∈ ancestors K {y} := by
          rw [union_comm {b} {a}]; exact hLsub
        have hiter (k : ℕ) : ∀ i ∈ (addNeighbours K (ancestors K ({b} ∪ {a} ∪ Z.erase v))
            (Z.erase v))^[k] ({b} \ Z.erase v), i ∉ ancestors K {t} := by
          induction k with
          | zero => intro i hi; rw [mem_singleton.mp (mem_sdiff.mp hi).1]; exact fun h => hdis_ty b h hb
          | succ k ih =>
            rw [Function.iterate_succ_apply']
            intro i hi
            rw [mem_addNeighbours_iff] at hi
            rcases hi with hp | ⟨_, j, hj, had⟩
            · exact ih i hp
            · exact fun h => ih j hj ((hstep hLsub' had).mpr h)
        apply disjoint_left.mpr
        intro i hi hia
        rw [mem_singleton.mp (mem_sdiff.mp hia).1] at hi
        exact hiter _ a hi ha
      exact ⟨hdir1, hdir2⟩
    refine ⟨v, hvZ, sep_pair (seed_mem_ancestors _ _ (mem_singleton_self t))
      (seed_mem_ancestors _ _ (mem_singleton_self y))
      (union_subset_union Subset.rfl (erase_subset v Z)), ?_⟩
    rcases hall v hvZ with hvt | hvy
    · right
      exact (sep_pair hvt (seed_mem_ancestors _ _ (mem_singleton_self y)) (by
        intro i hi
        rcases mem_union.mp hi with hi | hi
        · rcases mem_union.mp hi with hi | hi
          · rw [mem_singleton.mp hi]; exact mem_union_right _ hvZ
          · exact mem_union_left _ (mem_union_right _ hi)
        · exact mem_union_right _ (mem_of_mem_erase hi))).symm
    · left
      exact sep_pair (seed_mem_ancestors _ _ (mem_singleton_self t)) hvy (by
        intro i hi
        rcases mem_union.mp hi with hi | hi
        · rcases mem_union.mp hi with hi | hi
          · exact mem_union_left _ (mem_union_left _ hi)
          · rw [mem_singleton.mp hi]; exact mem_union_right _ hvZ
        · exact mem_union_right _ (mem_of_mem_erase hi))

theorem d1_under_to_d41 (hr : Binding R t y) {i : Fin 2} {v : Fin n}
    (hv : v ∈ R i.succ.succ)
    (hd : (D_1 i).HoldsSets (under G {t}) (isolateRole R i v)) :
    (D_4_1 i).HoldsSets G (isolateRole R i v) := by
  obtain ⟨ty, ta, tb, ya, yb, ab⟩ := apart hr
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    have vt : t ≠ v := (ne_of_mem_of_not_mem hv ta).symm
    have h0 : isolateRole R 0 v 0 = {t} := (S23.Nine.removed hr 0 v).treatment
    have h1 : isolateRole R 0 v 1 = {y} := (S23.Nine.removed hr 0 v).outcome
    have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
      change Function.update R 2 (R 2 \ {v}) 2 = _; rw [Function.update_self]
    have h3 : isolateRole R 0 v 3 = R 3 := by
      change Function.update R 2 (R 2 \ {v}) 3 = _; rw [Function.update_of_ne (by decide)]
    have h4 : isolateRole R 0 v 4 = {v} := Fin.snoc_last _ _
    simp only [D_1, D_4_1, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty, h0, h1, h2, h3, h4] at hd ⊢
    rcases hd with h | ⟨hB, ht⟩
    · left
      have eq1 : R 2 \ {v} ∪ (R 3 ∪ {t}) = insert t ((R 2 \ {v}) ∪ R 3) := by ext; simp
      rw [eq1]
      exact (bar_under_iff (by simp [ty]) (by simp [vt])
        (by simp [show t ∉ R 2 \ {v} from fun h => ta (sdiff_subset h), tb])).mpr h
    · right
      refine ⟨ht.symm, ?_⟩
      have eq2 : R 2 \ {v} ∪ {t} = insert t (R 2 \ {v}) := by ext; simp
      rw [eq2]
      exact (bar_under_iff (by simp [vt]) tb
        (show t ∉ R 2 \ {v} from fun h => ta (sdiff_subset h))).mpr hB.symm
  · change v ∈ R 3 at hv
    have vt : t ≠ v := (ne_of_mem_of_not_mem hv tb).symm
    have h0 : isolateRole R 1 v 0 = {t} := (S23.Nine.removed hr 1 v).treatment
    have h1 : isolateRole R 1 v 1 = {y} := (S23.Nine.removed hr 1 v).outcome
    have h2 : isolateRole R 1 v 2 = R 2 := by
      change Function.update R 3 (R 3 \ {v}) 2 = _; rw [Function.update_of_ne (by decide)]
    have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
      change Function.update R 3 (R 3 \ {v}) 3 = _; rw [Function.update_self]
    have h4 : isolateRole R 1 v 4 = {v} := Fin.snoc_last _ _
    simp only [D_1, D_4_1, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
      roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty, h0, h1, h2, h3, h4] at hd ⊢
    rcases hd with h | ⟨hA, ht⟩
    · left
      have eq1 : R 2 ∪ (R 3 \ {v} ∪ {t}) = insert t (R 2 ∪ (R 3 \ {v})) := by ext; simp
      rw [eq1]
      exact (bar_under_iff (by simp [ty]) (by simp [vt])
        (by simp [ta, show t ∉ R 3 \ {v} from fun h => tb (sdiff_subset h)])).mpr h
    · right
      refine ⟨ht.symm, ?_⟩
      have eq2 : R 3 \ {v} ∪ {t} = insert t (R 3 \ {v}) := by ext; simp
      rw [eq2]
      exact (bar_under_iff (by simp [vt]) ta
        (show t ∉ R 3 \ {v} from fun h => tb (sdiff_subset h))).mpr hA.symm

theorem pruned_empty_D41 (h2 : R 2 = ∅) (h3 : R 3 = ∅) :
    (C_4_1.pruned D_4_1) n G R := by
  apply Crit.Pruned.base
  simp [C_4_1, Crit.HoldsSets, h2, h3]

theorem prune_B_D41 (hr : Binding R t y)
    (hB : DSep (under G {t}) {y} (R 3) (R 2) ∨
      (DSep (under G {t}) {t} (R 3) ∅ ∧ DSep (under G {t}) (R 2) (R 3) ∅))
    (hdone : (C_4_1.pruned D_4_1) n G (Function.update R 3 ∅)) :
    (C_4_1.pruned D_4_1) n G R := by
  induction hm : (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases hne : (R 3).Nonempty
    · obtain ⟨v, hv⟩ := hne
      have hd1 : (D_1 1).HoldsSets (under G {t}) (isolateRole R 1 v) := by
        have h0 : isolateRole R 1 v 0 = {t} := (S23.Nine.removed hr 1 v).treatment
        have h1 : isolateRole R 1 v 1 = {y} := (S23.Nine.removed hr 1 v).outcome
        have h2 : isolateRole R 1 v 2 = R 2 := by
          change Function.update R 3 (R 3 \ {v}) 2 = _; rw [Function.update_of_ne (by decide)]
        have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
          change Function.update R 3 (R 3 \ {v}) 3 = _; rw [Function.update_self]
        have h4 : isolateRole R 1 v 4 = {v} := Fin.snoc_last _ _
        simp only [D_1, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
          roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
          union_empty, bar_empty, under_empty, h0, h1, h2, h3, h4]
        rcases hB with h | ⟨ht, hA⟩
        · left
          have m := sepMove h hv
          rwa [erase_eq, union_comm] at m
        · right
          have m1 := sepMove hA hv
          have m2 := sepMove ht hv
          rw [erase_eq, union_empty] at m1 m2
          exact ⟨m1, m2⟩
      apply Crit.Pruned.step R 1 v hv (d1_under_to_d41 hr hv hd1)
      have hlt : (remove R 1 v 3).card < m := by
        change (R 3 \ {v}).card < m
        rw [← erase_eq]
        exact (card_erase_lt_of_mem hv).trans_eq hm
      have hupd : Function.update (remove R 1 v) 3 ∅ = Function.update R 3 ∅ := by
        funext j; by_cases j3 : j = 3 <;> simp [remove, j3]
      refine ih _ hlt (S23.Nine.removed hr 1 v) ?_ (by rwa [hupd]) rfl
      have h2' : remove R 1 v 2 = R 2 := by
        change Function.update R 3 (R 3 \ {v}) 2 = _; rw [Function.update_of_ne (by decide)]
      have h3' : remove R 1 v 3 = R 3 \ {v} := by
        change Function.update R 3 (R 3 \ {v}) 3 = _; rw [Function.update_self]
      rw [h2', h3']
      exact hB.imp (fun h => restrictSep h sdiff_subset Subset.rfl subset_union_right)
        (fun h => ⟨restrictSep h.1 sdiff_subset Subset.rfl subset_union_right,
          restrictSep h.2 sdiff_subset Subset.rfl subset_union_right⟩)
    · have he : R 3 = ∅ := not_nonempty_iff_eq_empty.mp hne
      have eqR : Function.update R 3 ∅ = R := by
        funext j; by_cases j3 : j = 3
        · subst j; simp [he]
        · simp [j3]
      rwa [eqR] at hdone

theorem prune_A_D41 (hr : Binding R t y)
    (hA : DSep (under G {t}) {y} (R 2) (R 3) ∨
      (DSep (under G {t}) {t} (R 2) ∅ ∧ DSep (under G {t}) (R 3) (R 2) ∅))
    (hdone : (C_4_1.pruned D_4_1) n G (Function.update R 2 ∅)) :
    (C_4_1.pruned D_4_1) n G R := by
  induction hm : (R 2).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases hne : (R 2).Nonempty
    · obtain ⟨v, hv⟩ := hne
      have hd1 : (D_1 0).HoldsSets (under G {t}) (isolateRole R 0 v) := by
        have h0 : isolateRole R 0 v 0 = {t} := (S23.Nine.removed hr 0 v).treatment
        have h1 : isolateRole R 0 v 1 = {y} := (S23.Nine.removed hr 0 v).outcome
        have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
          change Function.update R 2 (R 2 \ {v}) 2 = _; rw [Function.update_self]
        have h3 : isolateRole R 0 v 3 = R 3 := by
          change Function.update R 2 (R 2 \ {v}) 3 = _; rw [Function.update_of_ne (by decide)]
        have h4 : isolateRole R 0 v 4 = {v} := Fin.snoc_last _ _
        simp only [D_1, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
          roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
          union_empty, bar_empty, under_empty, h0, h1, h2, h3, h4]
        rcases hA with h | ⟨ht, hB⟩
        · left
          have m := sepMove h hv
          rwa [erase_eq] at m
        · right
          have m1 := sepMove hB hv
          have m2 := sepMove ht hv
          rw [erase_eq, union_empty] at m1 m2
          exact ⟨m1, m2⟩
      apply Crit.Pruned.step R 0 v hv (d1_under_to_d41 hr hv hd1)
      have hlt : (remove R 0 v 2).card < m := by
        change (R 2 \ {v}).card < m
        rw [← erase_eq]
        exact (card_erase_lt_of_mem hv).trans_eq hm
      have hupd : Function.update (remove R 0 v) 2 ∅ = Function.update R 2 ∅ := by
        funext j; by_cases j2 : j = 2 <;> simp [remove, j2]
      refine ih _ hlt (S23.Nine.removed hr 0 v) ?_ (by rwa [hupd]) rfl
      have h2' : remove R 0 v 2 = R 2 \ {v} := by
        change Function.update R 2 (R 2 \ {v}) 2 = _; rw [Function.update_self]
      have h3' : remove R 0 v 3 = R 3 := by
        change Function.update R 2 (R 2 \ {v}) 3 = _; rw [Function.update_of_ne (by decide)]
      rw [h2', h3']
      exact hA.imp (fun h => restrictSep h sdiff_subset Subset.rfl subset_union_right)
        (fun h => ⟨restrictSep h.1 sdiff_subset Subset.rfl subset_union_right,
          restrictSep h.2 sdiff_subset Subset.rfl subset_union_right⟩)
    · have he : R 2 = ∅ := not_nonempty_iff_eq_empty.mp hne
      have eqR : Function.update R 2 ∅ = R := by
        funext j; by_cases j2 : j = 2
        · subst j; simp [he]
        · simp [j2]
      rwa [eqR] at hdone

theorem prune_of_sep_both_pair (hg : Acyclic G) (hr : Binding R t y)
    (h0 : DSep (under G {t}) {t} {y} ∅)
    (hab : DSep (under G {t}) (R 2) (R 3) ∅)
    (hz : DSep (under G {t}) {t} {y} (R 2 ∪ R 3)) :
    (C_4_1.pruned D_4_1) n G R := by
  let K := under G {t}
  have hK : Acyclic K := acyclic_subgraph hg (underSub G {t})
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    obtain ⟨ty, ta, tb, ya, yb, ab⟩ := apart hr
    by_cases hne : (R 2 ∪ R 3).Nonempty
    · obtain ⟨v, hvZ, hz', hd⟩ := sep_both_find_drop hK ty (by simp [ta, tb]) (by simp [ya, yb])
        hne h0 hz
      rcases mem_union.mp hvZ with hvA | hvB
      · have hvnotB : v ∉ R 3 := disjoint_left.mp ab hvA
        have hZeq : (R 2 ∪ R 3).erase v = (R 2 \ {v}) ∪ R 3 := by
          ext i; by_cases iv : i = v <;> simp [iv, hvnotB]
        rw [hZeq] at hz' hd
        have hd1 : (D_1 0).HoldsSets K (isolateRole R 0 v) := by
          have h0' : isolateRole R 0 v 0 = {t} := (S23.Nine.removed hr 0 v).treatment
          have h1' : isolateRole R 0 v 1 = {y} := (S23.Nine.removed hr 0 v).outcome
          have h2' : isolateRole R 0 v 2 = R 2 \ {v} := by
            change Function.update R 2 (R 2 \ {v}) 2 = _; rw [Function.update_self]
          have h3' : isolateRole R 0 v 3 = R 3 := by
            change Function.update R 2 (R 2 \ {v}) 3 = _; rw [Function.update_of_ne (by decide)]
          have h4' : isolateRole R 0 v 4 = {v} := Fin.snoc_last _ _
          simp only [D_1, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
            List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
            bar_empty, under_empty, h0', h1', h2', h3', h4']
          rcases hd with ht_v | hy_v
          · right
            have hBv : DSep K (R 3) {v} (R 2 \ {v}) := by
              have m := sepMove hab.symm hvA
              rwa [erase_eq, union_empty] at m
            have htv' : DSep K {v} {t} (R 2 \ {v}) := by
              have h1 := hBv.symm
              have h2 : DSep K {v} {t} (R 3 ∪ (R 2 \ {v})) := by
                rw [union_comm]; exact ht_v.symm
              have hcon := contraction hK hvnotB (by simp [ne_of_mem_of_not_mem hvA ta]) (by simp)
                h1 h2
              exact restrictSep hcon subset_union_right Subset.rfl subset_union_right
            exact ⟨hBv, htv'.symm⟩
          · exact .inl hy_v
        apply Crit.Pruned.step R 0 v hvA (d1_under_to_d41 hr hvA hd1)
        have hlt : (remove R 0 v 2).card + (remove R 0 v 3).card < m :=
          (S23.Nine.size_remove 0 v hvA).trans_eq hm
        have h2' : remove R 0 v 2 = R 2 \ {v} := by
          change Function.update R 2 (R 2 \ {v}) 2 = _; rw [Function.update_self]
        have h3' : remove R 0 v 3 = R 3 := by
          change Function.update R 2 (R 2 \ {v}) 3 = _; rw [Function.update_of_ne (by decide)]
        refine ih _ hlt (S23.Nine.removed hr 0 v) ?_ ?_ rfl
        · rw [h2', h3']
          exact (restrictSep hab.symm sdiff_subset Subset.rfl subset_union_right).symm
        · rw [h2', h3']; exact hz'
      · have hvnotA : v ∉ R 2 := disjoint_right.mp ab hvB
        have hZeq : (R 2 ∪ R 3).erase v = R 2 ∪ (R 3 \ {v}) := by
          ext i; by_cases iv : i = v <;> simp [iv, hvnotA]
        rw [hZeq] at hz' hd
        have hd1 : (D_1 1).HoldsSets K (isolateRole R 1 v) := by
          have h0' : isolateRole R 1 v 0 = {t} := (S23.Nine.removed hr 1 v).treatment
          have h1' : isolateRole R 1 v 1 = {y} := (S23.Nine.removed hr 1 v).outcome
          have h2' : isolateRole R 1 v 2 = R 2 := by
            change Function.update R 3 (R 3 \ {v}) 2 = _; rw [Function.update_of_ne (by decide)]
          have h3' : isolateRole R 1 v 3 = R 3 \ {v} := by
            change Function.update R 3 (R 3 \ {v}) 3 = _; rw [Function.update_self]
          have h4' : isolateRole R 1 v 4 = {v} := Fin.snoc_last _ _
          simp only [D_1, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
            roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
            union_empty, bar_empty, under_empty, h0', h1', h2', h3', h4']
          rcases hd with ht_v | hy_v
          · right
            have hAv : DSep K (R 2) {v} (R 3 \ {v}) := by
              have m := sepMove hab hvB
              rwa [erase_eq, union_empty] at m
            have htv' : DSep K {v} {t} (R 3 \ {v}) := by
              have h1 := hAv.symm
              have h2 : DSep K {v} {t} (R 2 ∪ (R 3 \ {v})) := ht_v.symm
              have hcon := contraction hK hvnotA (by simp [ne_of_mem_of_not_mem hvB tb]) (by simp)
                h1 h2
              exact restrictSep hcon subset_union_right Subset.rfl subset_union_right
            exact ⟨hAv, htv'.symm⟩
          · exact .inl hy_v
        apply Crit.Pruned.step R 1 v hvB (d1_under_to_d41 hr hvB hd1)
        have hlt : (remove R 1 v 2).card + (remove R 1 v 3).card < m :=
          (S23.Nine.size_remove 1 v hvB).trans_eq hm
        have h2' : remove R 1 v 2 = R 2 := by
          change Function.update R 3 (R 3 \ {v}) 2 = _; rw [Function.update_of_ne (by decide)]
        have h3' : remove R 1 v 3 = R 3 \ {v} := by
          change Function.update R 3 (R 3 \ {v}) 3 = _; rw [Function.update_self]
        refine ih _ hlt (S23.Nine.removed hr 1 v) ?_ ?_ rfl
        · rw [h2', h3']
          exact restrictSep hab sdiff_subset Subset.rfl subset_union_right
        · rw [h2', h3']; exact hz'
    · have he := not_nonempty_iff_eq_empty.mp hne
      rw [union_eq_empty] at he
      exact pruned_empty_D41 he.1 he.2

theorem pruned_D41_of_09 (hg : Acyclic G) (hr : Binding R t y)
    (hp : (C_1.pruned D_1) n (under G {t}) R) :
    (C_4_1.pruned D_4_1) n G R := by
  induction hp with
  | step Q i v hv hd _ ih =>
    exact Crit.Pruned.step Q i v hv (d1_under_to_d41 hr hv hd) (ih (S23.Nine.removed hr i v))
  | base Q hc =>
    obtain ⟨ty, ta, tb, ya, yb, ab⟩ := apart hr
    let K := under G {t}
    have hKu : under (under G {t}) {t} = under G {t} := by
      funext i; ext j; simp [under]
    simp only [C_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
      hr.treatment, hr.outcome, hKu] at hc
    have binding_upd3 : Binding (Function.update Q 3 ∅) t y := by
      refine ⟨by simp [hr.treatment], by simp [hr.outcome], fun i j ij => ?_⟩
      by_cases i3 : i = 3
      · subst i; simp
      by_cases j3 : j = 3
      · subst j; simp
      simpa [i3, j3] using hr.disjoint i j ij
    have binding_upd2 : Binding (Function.update Q 2 ∅) t y := by
      refine ⟨by simp [hr.treatment], by simp [hr.outcome], fun i j ij => ?_⟩
      by_cases i2 : i = 2
      · subst i; simp
      by_cases j2 : j = 2
      · subst j; simp
      simpa [i2, j2] using hr.disjoint i j ij
    rcases hc with ⟨hB, _, hA⟩ | ⟨hB, h0, htyA⟩ | ⟨hA, _, hB⟩ | ⟨hA, h0, htyB⟩ | ⟨h0, habT, htyAB⟩
    · apply prune_B_D41 hr hB
      apply prune_A_D41 binding_upd3
      · simp only [Function.update_self, Function.update_of_ne (show (2 : Fin 4) ≠ 3 by decide)]
        rcases hA with htA | hyA
        · exact .inr ⟨htA, (sepEmpty K (Q 2) ∅).symm⟩
        · exact .inl hyA
      · apply pruned_empty_D41 <;> simp
    · apply prune_B_D41 hr hB
      apply prune_of_sep_both_pair hg binding_upd3 h0
      · simp only [Function.update_self]; exact sepEmpty K _ _
      · simp only [Function.update_self, Function.update_of_ne (show (2 : Fin 4) ≠ 3 by decide),
          union_empty]
        exact htyA
    · apply prune_A_D41 hr hA
      apply prune_B_D41 binding_upd2
      · simp only [Function.update_self, Function.update_of_ne (show (3 : Fin 4) ≠ 2 by decide)]
        rcases hB with htB | hyB
        · exact .inr ⟨htB, (sepEmpty K (Q 3) ∅).symm⟩
        · exact .inl hyB
      · apply pruned_empty_D41 <;> simp
    · apply prune_A_D41 hr hA
      apply prune_of_sep_both_pair hg binding_upd2 h0
      · simp only [Function.update_self]; exact (sepEmpty K _ _).symm
      · simp only [Function.update_self, Function.update_of_ne (show (3 : Fin 4) ≠ 2 by decide),
          empty_union]
        exact htyB
    · have hab : DSep K (Q 2) (Q 3) ∅ := by
        have h1 : DSep K (Q 2) (Q 3) ({t} ∪ ∅) := by simpa using habT
        exact removeSinkCond (fun a ha i h => by
            rw [mem_singleton.mp ha] at h; exact (mem_sdiff.mp h).2 (mem_singleton_self t))
          (by simp [ta]) (by simp [tb]) (by simp) h1
      exact prune_of_sep_both_pair hg hr h0 hab htyAB

end Step4_PruneD41

section Step5_Finish22
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {R : Fin 4 → Finset (Fin n)}

theorem remainingCore22_proved : RemainingCore22 := by
  intro n G hg R t y hr hv red nw1 nw2 nw3 _ _ _ _ _
  obtain ⟨ty, ta, tb, ya, yb, ab⟩ := apart hr
  have na : t ∉ ancestors G (R 2) := no_ancestor_A22 hr hv nw1
  have hunder : DSep (under G {t}) {t} (R 3) (R 2) := under_sep_BA22 hg hr hv nw1
  obtain ⟨M, p⟩ := firstBlock_exists G t (R 3)
  let E := R 3 \ M
  have hME : M ∪ E = R 3 := union_sdiff_of_subset p.sub
  have hbar_ty : DSep (bar G {t}) {y} {t} (R 2 ∪ R 3) :=
    outcome_sep_bar_t22 ty (by simp [ta, tb]) (by simp [ya, yb]) ab (validOn22_of_binding hr hv)
  have hfirstY : DSep (under G M) {y} M (insert t (R 2 ∪ E)) :=
    p.firstY hg hr hv na
  have hbarSep : DSep (bar G M) M (insert t (R 2)) ∅ :=
    p.barSep hg na tb
  have hblock : DSep (bar G M) {t} (M ∪ E) (R 2) :=
    p.block hg na tb hunder
  -- Show viaTwo 1 1 W_4 ![[0], [1], [2], [3], [5], [3, 4, 5]] H_4 n G R
  right
  refine ⟨∅, empty_subset _, E, ?_, ?_, ?_⟩
  · change R 3 \ M ⊆ R 3 \ ∅
    simp
  · -- Prove W_4.HoldsSets G R'
    have eqR' : isolateSet (isolateSet R (1 : Fin 2) ∅) (1 : Fin 2).castSucc E =
        ![{t}, {y}, R 2, M, ∅, E] := by
      funext i
      rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by decide) i with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact hr.treatment
      · exact hr.outcome
      · rfl
      · change (R 3 \ ∅) \ (R 3 \ M) = M
        simp [Finset.sdiff_sdiff_eq_self p.sub]
      · rfl
      · rfl
    rw [eqR']
    simp only [W_4, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨sepEmpty G {y} _, ?_, ?_, hblock⟩
    · have eq1 : R 2 ∪ (E ∪ {t}) = insert t (R 2 ∪ E) := by ext; simp
      rw [eq1]; exact hfirstY
    · have eq2 : R 2 ∪ {t} = insert t (R 2) := by ext; simp
      rw [eq2]; exact hbarSep
  · -- Prove H_4 n G (regroup ![[0], [1], [2], [3], [5], [3, 4, 5]] R')
    have eqR' : isolateSet (isolateSet R (1 : Fin 2) ∅) (1 : Fin 2).castSucc E =
        ![{t}, {y}, R 2, M, ∅, E] := by
      funext i
      rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by decide) i with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact hr.treatment
      · exact hr.outcome
      · rfl
      · change (R 3 \ ∅) \ (R 3 \ M) = M
        simp [Finset.sdiff_sdiff_eq_self p.sub]
      · rfl
      · rfl
    have eqReg : regroup ![[0], [1], [2], [3], [5], [3, 4, 5]] ![{t}, {y}, R 2, M, ∅, E] =
        ![{t}, {y}, R 2, M, E, R 3] := by
      funext i
      rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by decide) i with
        rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [regroup, roleUnion, hME]
    rw [eqR', eqReg]
    apply GraphCond.PrunedBy.base
    right
    refine ⟨?_, ?_⟩
    · -- Prove W_4_1.HoldsSets G ![{t}, {y}, R 2, M, E, R 3]
      simp only [W_4_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, under_empty,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨Or.inl ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rintro ⟨i, hi, ha⟩
        rw [mem_singleton.mp hi] at ha
        exact na (ancSub (barSub G M) _ ha)
      · rintro ⟨i, hi, he⟩
        rw [mem_singleton.mp hi] at he
        exact p.stops_bar na tb (ancMono subset_union_left he)
      · have eq1 : R 2 ∪ (E ∪ M) = R 2 ∪ R 3 := by rw [union_comm E M, hME]
        rw [eq1]
        have hsub : (bar G (M ∪ {t})).Sub (bar G {t}) := by
          intro i j hj
          by_cases it : i = t
          · simp [bar, it] at hj
          · by_cases im : i ∈ M
            · simp [bar, im] at hj
            · simpa [bar, it, im] using hj
        exact sepSub hsub hbar_ty
      · have eq2 : R 2 ∪ (E ∪ {t}) = insert t (R 2 ∪ E) := by ext; simp
        rw [eq2]
        have hsub : (under (bar G {t}) M).Sub (under G M) :=
          fun i => sdiff_subset_sdiff (barSub G {t} i) Subset.rfl
        exact sepSub hsub hfirstY
    · -- Prove (C_4_1.pruned D_4_1) n G (regroup ![[0], [1], [2], [3, 4]] ![{t}, {y}, R 2, M, E, R 3])
      have eqReg2 : regroup ![[0], [1], [2], [3, 4]] ![{t}, {y}, R 2, M, E, R 3] = R := by
        funext i
        rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with
          rfl | rfl | rfl | rfl <;>
          simp [regroup, roleUnion, hME, hr.treatment, hr.outcome]
      rw [eqReg2]
      have hv09 : SetFormula.ValidAll (under G {t}) (S23.Nine.F.bindSets R) t y := by
        intro card N x
        have hj : Acyclic (under G {t}) := acyclic_subgraph hg (underSub G {t})
        rw [S23.Nine.eval_score hr, ← step1_value hj N ty (by simp [ta, tb]) (.inr hunder) x,
          ← eval_value22 hr]
        exact hv card (N.lift (underSub G {t})) x
      have hp09 : (C_1.pruned D_1) n (under G {t}) R :=
        S23.Nine.necessary n (under G {t}) (acyclic_subgraph hg (underSub G {t})) R t y hr hv09
      exact pruned_D41_of_09 hg hr hp09

end Step5_Finish22

end Final22

theorem necessary : Formula.SetNecessary F H :=
  necessary_of_remainingCore22 Final22.remainingCore22_proved

end IdTheory.Discovered.Shape22

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape22.F IdTheory.Discovered.Shape22.H :=
  IdTheory.Discovered.Shape22.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape22.F IdTheory.Discovered.Shape22.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape22.necessary

#print axioms IdTheory.Discovered.Shape22.necessary
