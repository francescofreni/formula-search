import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetPart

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
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

namespace Copied23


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


end Copied23

namespace Copied14


open IdTheory Finset

/-- The shape: (sum_{a} P(a | t) P(y | a)). -/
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


end Copied14


open Copied23

section SetAverages
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {X U W E T Y A B S : Finset ι}

noncomputable def av (W : Finset ι) (g f : (∀ i, V i) → ℝ) (x : ∀ i, V i) : ℝ :=
  ∑ w : ∀ i : ↥W, V i.val, g (put x W w) * f (put x W w)

lemma av_total (hx : Disjoint W X) (hu : Disjoint W U) (he : Disjoint W E) :
    av W (K M X W E) (K M X U (W ∪ E)) = K M X U E := by
  funext x
  exact (total M hx hu he x).symm

lemma av_skip (hx : Disjoint W X) (he : Disjoint W E)
    (f : (∀ i, V i) → ℝ)
    (hf : ∀ x w, f (put x W w) = f x) :
    av W (K M X W E) f = f := by
  funext x
  have one (z : ∀ i, V i) : K M X ∅ (W ∪ E) z = 1 := by
    simp [K, cond, (M.marg_doJoint_pos _ _ _).ne']
  have norm := total (U := ∅) M hx (by simp) he x
  simp only [one, mul_one] at norm
  have norm' : K M X ∅ E x = 1 := by
    simp [K, cond, (M.marg_doJoint_pos _ _ _).ne']
  simp only [av, hf, ← sum_mul, ← norm, norm', one_mul]

lemma av_skip_K (hx : Disjoint W X) (he : Disjoint W E)
    {Z Q D : Finset ι} (hz : Disjoint W Z) (hq : Disjoint W Q)
    (hd : Disjoint W D) :
    av W (K M X W E) (K M Z Q D) = K M Z Q D :=
  av_skip M hx he _ (unchanged M hz hq hd)

lemma av_swap (hab : Disjoint A B) (ha : Disjoint A E) (hb : Disjoint B E)
    (f : (∀ i, V i) → ℝ) :
    av B (K M ∅ B E) (av A (K M ∅ A E) f) =
      av A (K M ∅ A E) (av B (K M ∅ B E) f) := by
  funext x
  simp only [av, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have ea : K M ∅ A E (put (put x B b) A a) = K M ∅ A E (put x A a) := by
    rw [put_comm hab.symm, unchanged M (by simp) hab.symm hb]
  have eb : K M ∅ B E (put (put x A a) B b) = K M ∅ B E (put x B b) := by
    rw [put_comm hab, unchanged M (by simp) hab ha]
  rw [ea, eb, put_comm hab.symm]
  ring

noncomputable def value (T Y A B : Finset ι) : (∀ i, V i) → ℝ :=
  av B (K M ∅ B T) (av A (K M ∅ A T)
    (av T (K M ∅ T A) (K M ∅ Y (T ∪ (A ∪ B)))))

lemma eval_value (R : Fin 4 → Finset ι)
    (hab : Disjoint (R 2) (R 3)) (hta : Disjoint (R 0) (R 2)) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = value M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval, biUnion_insert, singleton_biUnion,
    biUnion_empty, union_empty]
  change (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (R 0) z *
    (cond M.joint (R 3) (R 0) z * ∑ w ∈ off (R 0) z,
      cond M.joint (R 0) (R 2) w * cond M.joint (R 1) (R 0 ∪ (R 2 ∪ R 3)) w)) = _
  rw [off_union hab, block]
  simp only [value, av]
  refine sum_congr rfl fun b _ => ?_
  rw [block, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [block]
  simp only [← obs M, unchanged M (disjoint_empty_right (R 2)) hab hta.symm]
  ring

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

lemma ci_set (huw : Disjoint U W) (hu : Disjoint U E) (hw : Disjoint W E)
    (d : DSep G U W E) : K M ∅ U (W ∪ E) = K M ∅ U E := by
  funext x
  exact independent M dc hG huw hu hw d x

lemma ci_zero (huw : Disjoint U W) (d : DSep G U W ∅) :
    K M ∅ U W = K M ∅ U ∅ := by
  simpa only [union_empty] using ci_set M dc hG huw (by simp) (by simp) d

lemma exchange_zero (huw : Disjoint U W) (d : DSep (under G W) U W ∅) :
    K M ∅ U W = K M W U ∅ := by
  funext x
  simpa only [empty_union, union_empty] using
    exchange (X := ∅) (E := ∅) M dc hG (by simp) (by simp) (by simp)
      huw (by simp) (by simp) (by simpa using d) x

lemma pair_value (hta : Disjoint T A) (hab : Disjoint A B) :
    av B (K M ∅ B T) (av A (K M ∅ A T) (K M ∅ Y (A ∪ B))) =
      fun x => Marginal.pair M T Y A B x := by
  funext x
  simp only [av, Marginal.pair]
  rw [off_union hab, block]
  refine sum_congr rfl fun b _ => ?_
  rw [block, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [← obs M, unchanged M (disjoint_empty_right A) hab hta.symm]
  ring

lemma step_one (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (d : DSep G Y T (A ∪ B) ∨ DSep G T B A) :
    value M T Y A B = fun x => Marginal.pair M T Y A B x := by
  have ht : Disjoint T (A ∪ B) := disjoint_union_right.mpr ⟨hta, htb⟩
  have hy : Disjoint Y (A ∪ B) := disjoint_union_right.mpr ⟨hya, hyb⟩
  have e : av T (K M ∅ T A) (K M ∅ Y (T ∪ (A ∪ B))) = K M ∅ Y (A ∪ B) := by
    rcases d with d | d
    · rw [ci_set M dc hG hty.symm hy ht d]
      exact av_skip_K M (by simp) hta (by simp) hty ht
    · have e : K M ∅ T (A ∪ B) = K M ∅ T A := by
        rw [union_comm A B]
        exact ci_set M dc hG htb hta hab.symm d
      rw [← e]
      exact av_total M (by simp) hty ht
  rw [value, e]
  exact pair_value M dc hG hta hab

lemma step_two (hta : Disjoint T A) (hab : Disjoint A B) (d : DSep G T A ∅) :
    value M T Y A B = fun x => pairAvg M T Y A B x := by
  rw [value, ci_zero M dc hG hta d]
  funext x
  simp only [av, pairAvg, innerK]
  rw [off_union hab, block]
  refine sum_congr rfl fun b _ => ?_
  rw [block, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [unchanged M (disjoint_empty_right A) hab hta.symm]
  ring

lemma step_three (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (d : DSep G Y B (A ∪ T)) :
    value M T Y A B = Copied14.adjust M T Y A := by
  have e : K M ∅ Y (T ∪ (A ∪ B)) = K M ∅ Y (T ∪ A) := by
    convert ci_set M dc hG hyb (disjoint_union_right.mpr ⟨hya, hty.symm⟩)
      (disjoint_union_right.mpr ⟨hab.symm, htb.symm⟩) d using 1 <;>
      simp only [union_assoc, union_left_comm, union_comm]
  rw [value, e, av_total M (by simp) hty hta]
  have hf : ∀ x w, av A (K M ∅ A T) (K M ∅ Y A) (put x B w) =
      av A (K M ∅ A T) (K M ∅ Y A) x := by
    intro x w
    simp only [av, put_comm hab.symm, unchanged M (disjoint_empty_right B) hab.symm htb.symm,
      unchanged M (disjoint_empty_right B) hyb.symm hab.symm]
  rw [av_skip M (by simp) htb.symm _ hf]
  funext x
  simp only [av, Copied14.adjust, block, obs]

end SetAverages

section RootSets
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}

lemma rootsAnc {K : Finset ι} (hk : ∀ k ∈ K, G k = ∅) (S : Finset ι) :
    ancestors G (S ∪ K) ⊆ ancestors G S ∪ K := by
  unfold ancestors
  generalize Fintype.card ι = n
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · rcases mem_union.mp (ih hj) with hj | hj
      · exact mem_union_left _ (mem_union_left _ hj)
      · exact mem_union_right _ hj
    · obtain ⟨i, hi, hji⟩ := (mem_filter.mp hj).2
      rcases mem_union.mp (ih hi) with hi | hi
      · exact mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨mem_univ _, i, hi, hji⟩))
      · rw [hk i hi] at hji
        exact (notMem_empty j hji).elim

lemma rootsDir {K X Y : Finset ι} (hk : ∀ k ∈ K, G k = ∅)
    (hs : DSepDir G X Y ∅) : DSepDir G X Y K := by
  unfold DSepDir at hs ⊢
  simp only [union_empty, sdiff_empty] at hs
  let A := ancestors G (X ∪ Y)
  let A' := ancestors G (X ∪ Y ∪ K)
  have ha : A' ⊆ A ∪ K := rootsAnc hk _
  have sub : ∀ n : ℕ, (addNeighbours G A' K)^[n] (X \ K) ⊆
      ((addNeighbours G A ∅)^[n] X) \ K := by
    intro n
    induction n with
    | zero => exact Subset.rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · obtain ⟨hj, hjk⟩ := mem_sdiff.mp (ih hj)
        exact mem_sdiff.mpr ⟨mem_union_left _ hj, hjk⟩
      · obtain ⟨hjk, i, hi, hiA, hjA, hadj⟩ := (mem_filter.mp hj).2
        obtain ⟨hi, hik⟩ := mem_sdiff.mp (ih hi)
        refine mem_sdiff.mpr ⟨mem_union_right _ (mem_filter.mpr
          ⟨mem_univ _, notMem_empty _, i, hi, (mem_union.mp (ha hiA)).resolve_right hik,
            (mem_union.mp (ha hjA)).resolve_right hjk, ?_⟩), hjk⟩
        rcases hadj with h | h | ⟨c, hc, hic, hjc⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · rcases mem_union.mp (ha hc) with hc | hc
          · exact Or.inr (Or.inr ⟨c, hc, hic, hjc⟩)
          · rw [hk c hc] at hic
            exact (notMem_empty i hic).elim
  apply Finset.disjoint_of_subset_right sdiff_subset
  refine Finset.disjoint_of_subset_left ?_ hs
  exact fun _ hi => (mem_sdiff.mp (sub (Fintype.card ι) hi)).1

lemma rootsSep {K X Y : Finset ι} (hk : ∀ k ∈ K, G k = ∅)
    (hs : DSep G X Y ∅) : DSep G X Y K :=
  ⟨rootsDir hk hs.1, rootsDir hk hs.2⟩

lemma bar_union_sets (X W : Finset ι) : bar (bar G X) W = bar G (X ∪ W) := by
  funext i
  by_cases hi : i ∈ X <;> by_cases hj : i ∈ W <;> simp [bar, hi, hj]

end RootSets

section DirectCases
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {X U W E T Y A B S : Finset ι}
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

lemma drop_zero (huw : Disjoint U W) (d : DSep (bar G W) U W ∅) :
    K M W U ∅ = K M ∅ U ∅ := by
  funext x
  simpa only [K, empty_union, union_empty] using
    dc.rule3 G hG M ∅ U W ∅ x x (fun _ _ => rfl)
      (by simp) (by simp) (by simp) huw (by simp) (by simp) (by simpa using d)

lemma caseOneSets (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (d1 : DSep (under G T) Y T ∅) (d2 : DSep G Y T (A ∪ B))
    (d3 : DSep G Y A (B ∪ T) ∨ DSep G Y B (A ∪ T) ∨ DSep G A B T) :
    value M T Y A B = K M T Y ∅ := by
  have e : av T (K M ∅ T A) (K M ∅ Y (T ∪ (A ∪ B))) =
      K M ∅ Y (T ∪ (A ∪ B)) := by
    rw [ci_set M dc hG hty.symm (disjoint_union_right.mpr ⟨hya, hyb⟩)
      (disjoint_union_right.mpr ⟨hta, htb⟩) d2]
    exact av_skip_K M (by simp) hta (by simp) hty
      (disjoint_union_right.mpr ⟨hta, htb⟩)
  rw [value, e, ← exchange_zero M dc hG hty.symm d1]
  rcases d3 with d | d | d
  · have e : K M ∅ Y (T ∪ (A ∪ B)) = K M ∅ Y (B ∪ T) := by
      convert ci_set M dc hG hya (disjoint_union_right.mpr ⟨hyb, hty.symm⟩)
        (disjoint_union_right.mpr ⟨hab, hta.symm⟩) d using 1 <;>
        simp only [union_assoc, union_left_comm, union_comm]
    rw [e, av_skip_K M (by simp) hta.symm (by simp) hya.symm
      (disjoint_union_right.mpr ⟨hab, hta.symm⟩)]
    exact av_total M (by simp) hyb.symm htb.symm
  · rw [av_swap M hab hta.symm htb.symm]
    have e : K M ∅ Y (T ∪ (A ∪ B)) = K M ∅ Y (A ∪ T) := by
      convert ci_set M dc hG hyb (disjoint_union_right.mpr ⟨hya, hty.symm⟩)
        (disjoint_union_right.mpr ⟨hab.symm, htb.symm⟩) d using 1 <;>
        simp only [union_assoc, union_left_comm, union_comm]
    rw [e, av_skip_K M (by simp) htb.symm (by simp) hyb.symm
      (disjoint_union_right.mpr ⟨hab.symm, htb.symm⟩)]
    exact av_total M (by simp) hya.symm hta.symm
  · have e := ci_set M dc hG hab hta.symm htb.symm d
    have q : K M ∅ Y (T ∪ (A ∪ B)) = K M ∅ Y (A ∪ (B ∪ T)) := by
      simp only [union_assoc, union_left_comm, union_comm]
    rw [← e, q, av_total M (by simp) hya.symm
      (disjoint_union_right.mpr ⟨hab, hta.symm⟩)]
    exact av_total M (by simp) hyb.symm htb.symm

lemma averageA (hya : Disjoint Y A) (hta : Disjoint T A) (haX : Disjoint A X)
    (d : K M ∅ A T = K M X A ∅ ∨ K M X Y A = K M X Y ∅) :
    av A (K M ∅ A T) (K M X Y A) = K M X Y ∅ := by
  rcases d with d | d
  · rw [d]
    simpa only [union_empty] using av_total M haX hya.symm (disjoint_empty_right _)
  · rw [d]
    exact av_skip_K M (by simp) hta.symm haX hya.symm (by simp)

lemma caseTwoSets (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (d1 : DSep (bar G T) T Y ∅) (d2 : DSep G Y B (A ∪ T))
    (d3 : DSep G A T ∅ ∨ DSep G Y A ∅) :
    value M T Y A B = K M T Y ∅ := by
  rw [step_three M dc hG hty hta htb hya hyb hab d2, drop_zero M dc hG hty.symm d1.symm]
  have e := averageA (X := ∅) M dc hG hya hta (by simp)
    (d3.imp (ci_zero M dc hG hta.symm) (ci_zero M dc hG hya))
  funext x
  simpa only [av, Copied14.adjust, block, obs] using congrFun e x

lemma caseThreeSets (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (d1 : DSep (bar G T) T Y ∅) (d2 : DSep G T B A)
    (d3 : DSep G B T ∅)
    (d4 : DSep G Y A B ∨ (DSep G A T ∅ ∧ DSep G A B ∅)) :
    value M T Y A B = K M T Y ∅ := by
  rw [step_one M dc hG hty hta htb hya hyb hab (.inr d2),
    ← pair_value M dc hG hta hab, ci_zero M dc hG htb.symm d3,
    drop_zero M dc hG hty.symm d1.symm]
  have e : av A (K M ∅ A T) (K M ∅ Y (A ∪ B)) = K M ∅ Y B := by
    rcases d4 with d | ⟨da, db⟩
    · rw [ci_set M dc hG hya hyb hab d]
      exact av_skip_K M (by simp) hta.symm (by simp) hya.symm hab
    · rw [ci_zero M dc hG hta.symm da, ← ci_zero M dc hG hab db]
      exact av_total M (by simp) hya.symm hab
  rw [e]
  simpa only [union_empty] using av_total M (by simp) hyb.symm (disjoint_empty_right _)

end DirectCases

section FourthBase
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B : Finset ι}
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

lemma stableSets (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (d : DSep (bar G B) B (A ∪ T) ∅) :
    K M B A ∅ = K M ∅ A ∅ ∧ K M B T A = K M ∅ T A := by
  have joint := drop_zero M dc hG (disjoint_union_left.mpr ⟨hab, htb⟩) d.symm
  have ma : K M B A ∅ = K M ∅ A ∅ := by
    funext x
    rw [sumJoint M htb hta (by simp) x,
      sumJoint (X := ∅) M (by simp) hta (by simp) x]
    refine sum_congr rfl fun t _ => ?_
    rw [union_comm T A, joint]
  refine ⟨ma, ?_⟩
  funext x
  have ja : marg (M.doJoint B x) (A ∪ T) x = marg M.joint (A ∪ T) x := by
    have e := congrFun joint x
    simp only [K, cond, union_empty, marg_empty, M.sum_doJoint hG,
      div_one] at e
    simpa only [Model.doJoint_empty] using e
  have aa : marg (M.doJoint B x) A x = marg M.joint A x := by
    have e := congrFun ma x
    simp only [K, cond, union_empty, marg_empty, M.sum_doJoint hG,
      div_one] at e
    simpa only [Model.doJoint_empty] using e
  simp only [K, cond, union_comm T A, ja, aa, Model.doJoint_empty]

lemma mediationSets (hty : Disjoint T Y) (htb : Disjoint T B) (hyb : Disjoint Y B)
    (d1 : DSep (bar G (T ∪ B)) T Y ∅)
    (d2 : DSep (under G T) T B ∅)
    (d3 : DSep (under (bar G T) B) B Y ∅) :
    av B (K M ∅ B T) (K M B Y ∅) = K M T Y ∅ := by
  have pb := exchange_zero M dc hG htb.symm d2.symm
  have py : K M T Y B = K M B Y ∅ := by
    funext x
    have ds := rootsSep (K := T) (by intro i hi; simp [under, bar, hi]) d3.symm
    have e := dc.rule2 G hG M T Y B ∅ x x (fun _ _ => rfl)
      hty htb (by simp) hyb (by simp) (by simp) (by simpa using ds)
    have ds' := rootsSep (K := B) (by intro i hi; simp [bar, hi,
      mem_union_right T hi]) d1.symm
    have d := dc.rule3 G hG M B Y T ∅ x x (fun _ _ => rfl)
      hyb.symm htb.symm (by simp) hty.symm (by simp) (by simp)
      (by simpa [bar_union_sets, union_comm B T] using ds')
    rw [union_comm B T] at d
    simpa only [K, union_empty] using e.trans d
  rw [pb, ← py]
  simpa only [union_empty] using av_total M htb.symm hyb.symm (disjoint_empty_right _)

lemma caseFourSets (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (d1 : DSep (bar G (T ∪ B)) T Y ∅)
    (d2 : DSep (under G T) T B ∅)
    (d3 : DSep (under (bar G T) B) B Y ∅)
    (d4 : DSep (under G B) B Y (T ∪ A))
    (d5 : DSep (bar G B) B (A ∪ T) ∅)
    (d6 : DSep G A T ∅ ∨ DSep (bar G B) A Y ∅) :
    value M T Y A B = K M T Y ∅ := by
  obtain ⟨ma, ta⟩ := stableSets M dc hG hta htb hab d5
  have ey : K M ∅ Y (T ∪ (A ∪ B)) = K M B Y (T ∪ A) := by
    funext x
    convert (actionObs M dc hG hyb
      (disjoint_union_right.mpr ⟨hty.symm, hya⟩)
      (disjoint_union_right.mpr ⟨htb.symm, hab.symm⟩) d4.symm x).symm using 1 <;>
      simp only [union_assoc, union_left_comm, union_comm]
  have ea : av A (K M ∅ A T) (K M B Y A) = K M B Y ∅ := by
    apply averageA M dc hG hya hta hab
    rcases d6 with d | d
    · exact Or.inl ((ci_zero M dc hG hta.symm d).trans ma.symm)
    · right
      funext x
      have ds := rootsSep (K := B) (by intro i hi; simp [bar, hi]) d.symm
      simpa only [K, union_empty] using
        dc.rule1 G hG M B Y A ∅ x x (fun _ _ => rfl)
          hyb.symm hab.symm (by simp) hya (by simp) (by simp) (by simpa using ds)
  rw [value, ey, ← ta, av_total M htb hty hta, ea]
  exact mediationSets M dc hG hty htb hyb d1 d2 d3

end FourthBase

theorem criterion_sufficient : Formula.SetSufficient F C.sets := by
  intro dc n G hG R t y hr hc card M x
  rw [eval_value M R (hr.disjoint 2 3 (by decide)) (hr.disjoint 0 2 (by decide))]
  have he : K M (R 0) (R 1) ∅ x = M.effect t y x := by
    rw [hr.treatment, hr.outcome, M.effect_eq_cond hG]
    rfl
  apply Eq.trans _ he
  apply congrFun
  have hty := hr.disjoint 0 1 (by decide)
  have hta := hr.disjoint 0 2 (by decide)
  have htb := hr.disjoint 0 3 (by decide)
  have hya := hr.disjoint 1 2 (by decide)
  have hyb := hr.disjoint 1 3 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  simp only [Crit.sets, C, Crit.HoldsSets, Mut.graphSets, roleUnion,
    List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
    union_empty, bar_empty, under_empty] at hc
  rcases hc with ⟨p,q,s⟩ | ⟨p,q,s⟩ | ⟨p,q,s,u⟩ | ⟨p,q,s,u,v,w⟩
  · exact caseOneSets M (dc n card) hG hty hta htb hya hyb hab p q s
  · exact caseTwoSets M (dc n card) hG hty hta htb hya hyb hab p q s
  · exact caseThreeSets M (dc n card) hG hty hta htb hya hyb hab p q s u
  · exact caseFourSets M (dc n card) hG hty hta htb hya hyb hab p q s u v w

section RemovalAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B S E : Finset ι}

lemma av_chain (has : Disjoint A S) (hse : Disjoint S E)
    (f : (∀ i, V i) → ℝ) :
    av (A ∪ S) (K M ∅ (A ∪ S) E) f =
      av A (K M ∅ A E) (av S (K M ∅ S (A ∪ E)) f) := by
  have split (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
      ∑ z ∈ off (A ∪ S) x, f z = ∑ a ∈ off A x, ∑ s ∈ off S a, f s := by
    rw [union_comm A S, off_union has.symm]
  have avo (W : Finset ι) (g f : (∀ i, V i) → ℝ) (x : ∀ i, V i) :
      av W g f x = ∑ z ∈ off W x, g z * f z := by
    exact (block W x (fun z => g z * f z)).symm
  funext x
  simp only [avo]
  rw [split]
  simp only [mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun s hs => ?_
  have hfix : ∀ i ∈ A ∪ E, s i = a i := by
    intro i hi
    exact (mem_filter.mp hs).2 i (disjoint_left.mp
      (disjoint_union_left.mpr ⟨has, hse.symm⟩) hi)
  have e : K M ∅ A E s = K M ∅ A E a := by
    simp only [obs]
    exact cond_congr _ _ _ hfix
  rw [chain M A S E s, e, mul_assoc]

lemma av_commute (has : Disjoint A S) (g f k : (∀ i, V i) → ℝ)
    (hg : ∀ x s, g (put x S s) = g x)
    (hk : ∀ x a, k (put x A a) = k x) :
    av A g (av S k f) = av S k (av A g f) := by
  funext x
  simp only [av, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun a _ => ?_
  have eg : g (put (put x S s) A a) = g (put x A a) := by
    rw [put_comm has.symm, hg]
  have ek : k (put (put x A a) S s) = k (put x S s) := by
    rw [put_comm has, hk]
  rw [eg, ek, put_comm has]
  ring

lemma av_unchanged {X : Finset ι} (hax : Disjoint A X)
    (g f : (∀ i, V i) → ℝ)
    (hg : ∀ x u, g (put x X u) = g x)
    (hf : ∀ x u, f (put x X u) = f x) (x : ∀ i, V i)
    (u : ∀ i : ↥X, V i.val) : av A g f (put x X u) = av A g f x := by
  simp only [av, put_comm hax.symm, hg, hf]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

lemma removeLeftSets (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hts : Disjoint T S) (hys : Disjoint Y S) (has : Disjoint A S)
    (hbs : Disjoint B S)
    (dt : DSep G T S A)
    (d : K M ∅ S (T ∪ (A ∪ B)) = K M ∅ S A ∨
      DSep G Y S (T ∪ (A ∪ B))) :
    value M T Y (A ∪ S) B = value M T Y A B := by
  have inner : av S (K M ∅ S A) (K M ∅ Y (T ∪ ((A ∪ S) ∪ B))) =
      K M ∅ Y (T ∪ (A ∪ B)) := by
    have e : T ∪ ((A ∪ S) ∪ B) = S ∪ (T ∪ (A ∪ B)) := by
      simp only [union_assoc, union_left_comm, union_comm]
    rw [e]
    rcases d with d | d
    · rw [← d]
      exact av_total M (by simp) hys.symm
        (disjoint_union_right.mpr ⟨hts.symm, disjoint_union_right.mpr ⟨has.symm, hbs.symm⟩⟩)
    · rw [ci_set M dc hG hys
        (disjoint_union_right.mpr ⟨hty.symm, disjoint_union_right.mpr ⟨hya, hyb⟩⟩)
        (disjoint_union_right.mpr ⟨hts.symm, disjoint_union_right.mpr ⟨has.symm, hbs.symm⟩⟩) d]
      exact av_skip_K M (by simp) has.symm (by simp) hys.symm
        (disjoint_union_right.mpr ⟨hts.symm, disjoint_union_right.mpr ⟨has.symm, hbs.symm⟩⟩)
  have et : K M ∅ T (A ∪ S) = K M ∅ T A := by
    rw [union_comm A S]
    exact ci_set M dc hG hts hta has.symm dt
  have es : K M ∅ S (A ∪ T) = K M ∅ S A := by
    rw [union_comm A T]
    exact ci_set M dc hG hts.symm has.symm hta dt.symm
  unfold value
  rw [av_chain M has hts.symm, es, et, av_swap M hts hta has.symm, inner]

end RemovalAlgebra

section RightRemoval
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B S : Finset ι}
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

lemma removeRightSets (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hts : Disjoint T S) (hys : Disjoint Y S) (has : Disjoint A S)
    (hbs : Disjoint B S)
    (d : DSep G Y S (T ∪ (A ∪ B)) ∨
      (DSep G T S B ∧ DSep G (T ∪ A) S B)) :
    value M T Y A (B ∪ S) = value M T Y A B := by
  have hse : Disjoint S (T ∪ (A ∪ B)) :=
    disjoint_union_right.mpr ⟨hts.symm, disjoint_union_right.mpr ⟨has.symm, hbs.symm⟩⟩
  have hye : Disjoint Y (T ∪ (A ∪ B)) :=
    disjoint_union_right.mpr ⟨hty.symm, disjoint_union_right.mpr ⟨hya, hyb⟩⟩
  have ec : T ∪ (A ∪ (B ∪ S)) = S ∪ (T ∪ (A ∪ B)) := by
    simp only [union_assoc, union_left_comm, union_comm]
  unfold value
  rw [av_chain M hbs hts.symm]
  rcases d with d | ⟨dt, dta⟩
  · rw [ec, ci_set M dc hG hys hye hse d]
    have hf : ∀ x s,
        av A (K M ∅ A T) (av T (K M ∅ T A) (K M ∅ Y (T ∪ (A ∪ B)))) (put x S s) =
        av A (K M ∅ A T) (av T (K M ∅ T A) (K M ∅ Y (T ∪ (A ∪ B)))) x := by
      intro x s
      apply av_unchanged has
      · exact unchanged M (by simp) has.symm hts.symm
      · intro z u
        apply av_unchanged hts
        · exact unchanged M (by simp) hts.symm has.symm
        · exact unchanged M (by simp) hys.symm hse
    rw [av_skip M (by simp) (disjoint_union_right.mpr ⟨hbs.symm, hts.symm⟩) _ hf]
  · have es : K M ∅ S (B ∪ T) = K M ∅ S B := by
      rw [union_comm B T]
      exact ci_set M dc hG hts.symm hbs.symm htb dt.symm
    have ey : av S (K M ∅ S B) (K M ∅ Y (S ∪ (T ∪ (A ∪ B)))) =
        K M ∅ Y (T ∪ (A ∪ B)) := by
      have ew : K M ∅ S (T ∪ (A ∪ B)) = K M ∅ S B := by
        convert ci_set M dc hG (disjoint_union_right.mpr ⟨hts.symm, has.symm⟩)
          hbs.symm (disjoint_union_left.mpr ⟨htb, hab⟩) dta.symm using 1 <;>
          simp only [union_assoc, union_left_comm, union_comm]
      rw [← ew]
      exact av_total M (by simp) hys.symm hse
    have swA (f : (∀ i, V i) → ℝ) :
        av S (K M ∅ S B) (av A (K M ∅ A T) f) =
          av A (K M ∅ A T) (av S (K M ∅ S B) f) :=
      av_commute has.symm _ _ _
        (unchanged M (disjoint_empty_right A) has hab)
        (unchanged M (by simp) has.symm hts.symm)
    have swT (f : (∀ i, V i) → ℝ) :
        av S (K M ∅ S B) (av T (K M ∅ T A) f) =
          av T (K M ∅ T A) (av S (K M ∅ S B) f) :=
      av_commute hts.symm _ _ _
        (unchanged M (by simp) hts htb)
        (unchanged M (by simp) hts.symm has.symm)
    rw [es, swA, swT, ec, ey]

end RightRemoval

section Pruning
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

lemma removal_value (R : Fin 4 → Finset ι)
    (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (i : Fin 2) (v : ι) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) :
    value M (R 0) (R 1) (R 2) (R 3) =
      value M (remove R i v 0) (remove R i v 1) (remove R i v 2) (remove R i v 3) := by
  have hp := stillDisjoint R hr i v
  have hs := apart R hr i v hv
  have restore : remove R i v i.succ.succ ∪ {v} = R i.succ.succ := by
    rw [remove, Function.update_self, sdiff_union_of_subset (singleton_subset_iff.mpr hv)]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · let Q := remove R (0 : Fin 2) v
    change Q 2 ∪ {v} = R 2 at restore
    have dt : DSep G (Q 0) {v} (Q 2) := by
      simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, bar_empty, under_empty] at hd
      rcases hd with ⟨_,h⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> exact h
    have ds : K M ∅ {v} (Q 0 ∪ (Q 2 ∪ Q 3)) = K M ∅ {v} (Q 2) ∨
        DSep G (Q 1) {v} (Q 0 ∪ (Q 2 ∪ Q 3)) := by
      simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, bar_empty, under_empty] at hd
      rcases hd with ⟨db,_⟩ | ⟨_,dtb⟩ | ⟨_,dy⟩
      · left
        have e1 := ci_set M dc hG (hs 3) (disjoint_union_right.mpr ⟨(hs 0), (hs 2)⟩)
          (disjoint_union_right.mpr ⟨hp 3 0 (by decide), hp 3 2 (by decide)⟩) db.symm
        have e2 := ci_set M dc hG (hs 0) (hs 2) (hp 0 2 (by decide)) dt.symm
        calc
          K M ∅ {v} (Q 0 ∪ (Q 2 ∪ Q 3)) = K M ∅ {v} (Q 3 ∪ (Q 0 ∪ Q 2)) := by
            simp only [union_assoc, union_left_comm, union_comm]
          _ = K M ∅ {v} (Q 0 ∪ Q 2) := e1
          _ = K M ∅ {v} (Q 2) := e2
      · left
        convert ci_set M dc hG (disjoint_union_right.mpr ⟨hs 0, hs 3⟩) (hs 2)
          (disjoint_union_left.mpr ⟨hp 0 2 (by decide), hp 3 2 (by decide)⟩) dtb.symm using 1 <;>
          simp only [union_assoc, union_left_comm, union_comm] <;> rfl
      · exact Or.inr dy
    change value M (Q 0) (Q 1) (R 2) (Q 3) = value M (Q 0) (Q 1) (Q 2) (Q 3)
    rw [← restore]
    exact removeLeftSets M dc hG (hp 0 1 (by decide)) (hp 0 2 (by decide))
      (hp 0 3 (by decide)) (hp 1 2 (by decide)) (hp 1 3 (by decide))
      (hp 2 3 (by decide)) (hs 0).symm (hs 1).symm (hs 2).symm (hs 3).symm dt ds
  · let Q := remove R (1 : Fin 2) v
    change Q 3 ∪ {v} = R 3 at restore
    simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
      roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    change value M (Q 0) (Q 1) (Q 2) (R 3) = value M (Q 0) (Q 1) (Q 2) (Q 3)
    rw [← restore]
    exact removeRightSets M dc hG (hp 0 1 (by decide)) (hp 0 2 (by decide))
      (hp 0 3 (by decide)) (hp 1 2 (by decide)) (hp 1 3 (by decide))
      (hp 2 3 (by decide)) (hs 0).symm (hs 1).symm (hs 2).symm (hs 3).symm hd

end Pruning


open Copied23

section InterventionTools
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {X U W E T Y A B S : Finset ι}
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

lemma ciDo (hxu : Disjoint X U) (hxw : Disjoint X W) (hxe : Disjoint X E)
    (huw : Disjoint U W) (hue : Disjoint U E) (hwe : Disjoint W E)
    (d : DSep (bar G X) U W (X ∪ E)) :
    K M X U (W ∪ E) = K M X U E := by
  funext x
  exact dc.rule1 G hG M X U W E x x (fun _ _ => rfl) hxu hxw hxe huw hue hwe d

lemma dropSep (hxu : Disjoint X U) (hxw : Disjoint X W) (hxe : Disjoint X E)
    (huw : Disjoint U W) (hue : Disjoint U E) (hwe : Disjoint W E)
    (d : DSep (bar G X) U W (X ∪ E)) :
    K M (X ∪ W) U E = K M X U E := by
  funext x
  apply dc.rule3 G hG M X U W E x x (fun _ _ => rfl) hxu hxw hxe huw hue hwe
  exact sepDelete d (cutSub _ _)

lemma dropCut (hxu : Disjoint X U) (hxw : Disjoint X W) (hxe : Disjoint X E)
    (huw : Disjoint U W) (hue : Disjoint U E) (hwe : Disjoint W E)
    (hn : Disjoint W (ancestors (bar G X) E))
    (d : DSep (bar G (X ∪ W)) U W (X ∪ E)) :
    K M (X ∪ W) U E = K M X U E := by
  funext x
  apply dc.rule3 G hG M X U W E x x (fun _ _ => rfl) hxu hxw hxe huw hue hwe
  rw [sdiff_eq_self_of_disjoint hn, bar_union_sets]
  exact d

lemma exchangeDo (hxu : Disjoint X U) (hxw : Disjoint X W) (hxe : Disjoint X E)
    (huw : Disjoint U W) (hue : Disjoint U E) (hwe : Disjoint W E)
    (d : DSep (under (bar G X) W) U W (X ∪ E)) :
    K M X U (W ∪ E) = K M (X ∪ W) U E := by
  funext x
  exact dc.rule2 G hG M X U W E x x (fun _ _ => rfl) hxu hxw hxe huw hue hwe d

end InterventionTools

section DoAverages
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B S : Finset ι}

noncomputable def pairDo (T Y A B : Finset ι) :=
  av B (K M ∅ B T) (av A (K M ∅ A T) (K M T Y (A ∪ B)))

lemma pairDo_swap (hab : Disjoint A B) (hta : Disjoint T A) (htb : Disjoint T B) :
    pairDo M T Y A B = pairDo M T Y B A := by
  unfold pairDo
  rw [av_swap M hab hta.symm htb.symm, union_comm A B]

lemma av_empty (g f : (∀ i, V i) → ℝ) : av ∅ g f = fun x => g x * f x := by
  funext x
  simpa only [av, off_empty, sum_singleton] using (block ∅ x (fun z => g z * f z)).symm

lemma pairDo_empty (T Y : Finset ι) : pairDo M T Y ∅ ∅ = K M T Y ∅ := by
  have e : K M ∅ ∅ T = fun _ => (1 : ℝ) := by
    funext x
    simp [K, cond, (M.marg_doJoint_pos _ _ _).ne']
  simp only [pairDo, av_empty, e, one_mul, union_empty]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

lemma pairDo_remove (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hts : Disjoint T S) (hys : Disjoint Y S) (has : Disjoint A S) (hbs : Disjoint B S)
    (d : DSep (bar G T) Y S (A ∪ (B ∪ T)) ∨
      (DSep (under G T) S T A ∧ DSep (bar G T) S B (A ∪ T))) :
    pairDo M T Y (A ∪ S) B = pairDo M T Y A B := by
  have ec : (A ∪ S) ∪ B = S ∪ (A ∪ B) := by
    simp only [union_assoc, union_left_comm, union_comm]
  unfold pairDo
  rw [av_chain M has hts.symm, ec]
  have e : av S (K M ∅ S (A ∪ T)) (K M T Y (S ∪ (A ∪ B))) =
      K M T Y (A ∪ B) := by
    rcases d with d | ⟨dt, db⟩
    · have ds : DSep (bar G T) Y S (T ∪ (A ∪ B)) := by
        convert d using 1 <;> simp only [union_assoc, union_left_comm, union_comm]
      rw [ciDo M dc hG hty hts (disjoint_union_right.mpr ⟨hta, htb⟩) hys
        (disjoint_union_right.mpr ⟨hya, hyb⟩)
        (disjoint_union_right.mpr ⟨has.symm, hbs.symm⟩) ds]
      exact av_skip_K M (by simp) (disjoint_union_right.mpr ⟨has.symm, hts.symm⟩)
        hts.symm hys.symm (disjoint_union_right.mpr ⟨has.symm, hbs.symm⟩)
    · have et : K M ∅ S (A ∪ T) = K M T S A := by
        funext x
        rw [union_comm A T]
        exact (actionObs M dc hG hts.symm has.symm hta dt x).symm
      have ds : DSep (bar G T) S B (T ∪ A) := by simpa only [union_comm T A] using db
      have eb := ciDo M dc hG hts htb hta hbs.symm has.symm hab.symm ds
      rw [et, union_comm A B, ← eb]
      exact av_total M hts.symm hys.symm (disjoint_union_right.mpr ⟨hbs.symm, has.symm⟩)
  rw [e]

end DoAverages

section DoPruning
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

lemma selfNotAncEmpty (A : Finset (Fin n))
    (h : ¬ ∃ i ∈ A, i ∈ ancestors G A) : A = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact h ⟨i, hi, seed G A hi⟩

lemma pairDo_prune (R : Fin 4 → Finset (Fin n))
    (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hp : Crit.Pruned C_4_1 D_4_1 G R) :
    pairDo M (R 0) (R 1) (R 2) (R 3) = K M (R 0) (R 1) ∅ := by
  induction hp with
  | base R hc =>
    simp only [C_4_1, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hc
    rw [selfNotAncEmpty (G := G) dc hG (R 2) hc.1,
      selfNotAncEmpty (G := G) dc hG (R 3) hc.2, pairDo_empty]
  | step R i v hv hd _ ih =>
    have hp := stillDisjoint R hr i v
    have hs := apart R hr i v hv
    have ht := (removeTY R i v).1
    have hy := (removeTY R i v).2
    have he : pairDo M (R 0) (R 1) (R 2) (R 3) =
        pairDo M (remove R i v 0) (remove R i v 1) (remove R i v 2) (remove R i v 3) := by
      have restore : remove R i v i.succ.succ ∪ {v} = R i.succ.succ := by
        rw [remove, Function.update_self, sdiff_union_of_subset (singleton_subset_iff.mpr hv)]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simp only [D_4_1, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
          List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
          union_empty, bar_empty, under_empty] at hd
        change remove R (0 : Fin 2) v 2 ∪ {v} = R 2 at restore
        rw [← restore]
        exact pairDo_remove M dc hG (hp 0 1 (by decide)) (hp 0 2 (by decide))
          (hp 0 3 (by decide)) (hp 1 2 (by decide)) (hp 1 3 (by decide))
          (hp 2 3 (by decide)) (hs 0).symm (hs 1).symm (hs 2).symm (hs 3).symm hd
      · simp only [D_4_1, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
          Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
          biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
        change remove R (1 : Fin 2) v 3 ∪ {v} = R 3 at restore
        rw [pairDo_swap M (hr 2 3 (by decide))
          (hr 0 2 (by decide)) (hr 0 3 (by decide)),
          pairDo_swap M (hp 2 3 (by decide)) (hp 0 2 (by decide)) (hp 0 3 (by decide)),
          ← restore]
        apply pairDo_remove M dc hG (hp 0 1 (by decide)) (hp 0 3 (by decide))
          (hp 0 2 (by decide)) (hp 1 3 (by decide)) (hp 1 2 (by decide))
          (hp 3 2 (by decide)) (hs 0).symm (hs 1).symm (hs 3).symm (hs 2).symm
        change DSep (bar G (remove R 1 v 0)) (remove R 1 v 1) {v}
          (remove R 1 v 2 ∪ (remove R 1 v 3 ∪ remove R 1 v 0)) ∨
          (DSep (under G (remove R 1 v 0)) {v} (remove R 1 v 0) (remove R 1 v 3) ∧
            DSep (bar G (remove R 1 v 0)) {v} (remove R 1 v 2)
              (remove R 1 v 3 ∪ remove R 1 v 0)) at hd
        simpa only [union_assoc, union_left_comm, union_comm] using hd
    rw [he, ih hp, ht, hy]

end DoPruning

section WeightedAverages
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B C E S : Finset ι}

lemma av_subset (hs : S ⊆ E) (het : Disjoint E T) (f : (∀ i, V i) → ℝ)
    (hf : ∀ x u, f (put x (E \ S) u) = f x) :
    av E (K M ∅ E T) f = av S (K M ∅ S T) f := by
  have eu : S ∪ (E \ S) = E := by rw [union_comm, sdiff_union_of_subset hs]
  have hst := disjoint_of_subset_left (show E \ S ⊆ E from sdiff_subset) het
  conv_lhs => rw [← eu]
  rw [av_chain M sdiff_disjoint.symm hst,
    av_skip M (by simp) (disjoint_union_right.mpr ⟨sdiff_disjoint, hst⟩) f hf]

noncomputable def weighted (T Y A B C E : Finset ι) :=
  av E (K M ∅ E T) (av A (K M ∅ A T) (K M B Y (A ∪ C)))

lemma weighted_reduce (hta : Disjoint T A) (hte : Disjoint T E)
    (hye : Disjoint Y E) (hae : Disjoint A E) (hb : B ⊆ E) (hc : C ⊆ E) :
    weighted M T Y A B C E = weighted M T Y A B C (B ∪ C) := by
  apply av_subset M (union_subset hb hc) hte.symm
  intro x u
  have hd : Disjoint (E \ (B ∪ C)) (B ∪ C) := sdiff_disjoint
  have hw : E \ (B ∪ C) ⊆ E := sdiff_subset
  apply av_unchanged (disjoint_of_subset_right hw hae)
  · exact unchanged M (by simp) (disjoint_of_subset_left hw hae.symm)
      (disjoint_of_subset_left hw hte.symm)
  · exact unchanged M (disjoint_union_right.mp hd).1
      (disjoint_of_subset_left hw hye.symm)
      (disjoint_union_right.mpr ⟨disjoint_of_subset_left hw hae.symm,
        (disjoint_union_right.mp hd).2⟩)

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

lemma weighted_removeA (hty : Disjoint T Y) (hta : Disjoint T A)
    (htb : Disjoint T B) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hba : Disjoint B A) (hbc : Disjoint B C) (hyc : Disjoint Y C)
    (hts : Disjoint T S) (hys : Disjoint Y S) (has : Disjoint A S)
    (hbs : Disjoint B S) (hcs : Disjoint C S)
    (d : DSep (bar G B) Y S (A ∪ (B ∪ C)) ∨
      K M ∅ S (A ∪ T) = K M B S (A ∪ C)) :
    weighted M T Y (A ∪ S) B C E = weighted M T Y A B C E := by
  have ec : (A ∪ S) ∪ C = S ∪ (A ∪ C) := by
    simp only [union_assoc, union_left_comm, union_comm]
  unfold weighted
  rw [av_chain M has hts.symm, ec]
  have e : av S (K M ∅ S (A ∪ T)) (K M B Y (S ∪ (A ∪ C))) = K M B Y (A ∪ C) := by
    rcases d with d | d
    · have ds : DSep (bar G B) Y S (B ∪ (A ∪ C)) := by
        convert d using 1 <;> simp only [union_assoc, union_left_comm, union_comm]
      rw [ciDo M dc hG hyb.symm hbs (disjoint_union_right.mpr ⟨hba, hbc⟩)
        hys (disjoint_union_right.mpr ⟨hya, hyc⟩)
        (disjoint_union_right.mpr ⟨has.symm, hcs.symm⟩) ds]
      exact av_skip_K M (by simp) (disjoint_union_right.mpr ⟨has.symm, hts.symm⟩)
        hbs.symm hys.symm (disjoint_union_right.mpr ⟨has.symm, hcs.symm⟩)
    · rw [d]
      exact av_total M hbs.symm hys.symm (disjoint_union_right.mpr ⟨has.symm, hcs.symm⟩)
  rw [e]

lemma weighted_removeC (hta : Disjoint T A) (hte : Disjoint T E)
    (hye : Disjoint Y E) (hae : Disjoint A E)
    (hb : B ⊆ E) (hc : C ⊆ E) (hs : S ⊆ E)
    (hbc : Disjoint B C) (hbs : Disjoint B S) (hcs : Disjoint C S)
    (d : K M ∅ S ((B ∪ C) ∪ T) = K M B S (A ∪ C)) :
    weighted M T Y A B (C ∪ S) E = weighted M T Y A B C E := by
  have hts := disjoint_of_subset_right hs hte
  have hys := disjoint_of_subset_right hs hye
  have has := disjoint_of_subset_right hs hae
  have hbst : Disjoint (B ∪ C) T :=
    (disjoint_of_subset_right (union_subset hb hc) hte).symm
  rw [weighted_reduce M hta hte hye hae hb (union_subset hc hs),
    weighted_reduce M hta hte hye hae hb hc]
  have eu : B ∪ (C ∪ S) = (B ∪ C) ∪ S := union_assoc _ _ _ |>.symm
  unfold weighted
  rw [eu, av_chain M (disjoint_union_left.mpr ⟨hbs, hcs⟩) hts.symm]
  have sw (f : (∀ i, V i) → ℝ) :
      av S (K M ∅ S ((B ∪ C) ∪ T)) (av A (K M ∅ A T) f) =
        av A (K M ∅ A T) (av S (K M ∅ S ((B ∪ C) ∪ T)) f) :=
    av_commute has.symm _ _ _
      (unchanged M (by simp) has
        (disjoint_union_right.mpr ⟨disjoint_of_subset_right (union_subset hb hc) hae, hta.symm⟩))
      (unchanged M (by simp) has.symm hts.symm)
  have ec : A ∪ (C ∪ S) = S ∪ (A ∪ C) := by
    simp only [union_assoc, union_left_comm, union_comm]
  rw [sw, d, ec, av_total M hbs.symm hys.symm
    (disjoint_union_right.mpr ⟨has.symm, hcs.symm⟩)]

end WeightedAverages

section WeightedGraphRules
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B C E S F' : Finset ι}
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

lemma somePartWeight (hta : Disjoint T A) (hts : Disjoint T S)
    (has : Disjoint A S) (hbs : Disjoint B S) (hcs : Disjoint C S)
    (hba : Disjoint B A) (hbc : Disjoint B C) (hac : Disjoint A C)
    (hf : F' ⊆ B) (hn : Disjoint F' (ancestors G A))
    (dt : DSep G S T A) (db : DSep (bar G F') S B A)
    (dc' : DSep (bar G B) S C (A ∪ B)) :
    K M ∅ S (A ∪ T) = K M B S (A ∪ C) := by
  have fs := disjoint_of_subset_left hf hbs
  have fa := disjoint_of_subset_right (seed G A) hn
  have hsa := has.symm
  have obs : K M ∅ S (A ∪ T) = K M ∅ S A := by
    rw [union_comm A T]
    exact ci_set M dc hG hts.symm hsa hta dt
  have da : DSep (bar G F') S F' A :=
    sepShrink db (fun _ => Subset.rfl) Subset.rfl hf Subset.rfl (fun _ h => mem_union_right _ h)
  have df : K M F' S A = K M ∅ S A := by
    funext x
    have e := dc.rule3 G hG M ∅ S F' A x x (fun _ _ => rfl)
      (by simp) (by simp) (by simp) fs.symm hsa fa
      (by simpa only [bar_empty, empty_union, sdiff_eq_self_of_disjoint hn] using da)
    simpa only [K, empty_union] using e
  have dx : DSep (bar G F') S (B \ F') (F' ∪ A) := by
    apply sepShrink db (fun _ => Subset.rfl) Subset.rfl sdiff_subset
      (fun _ h => mem_union_right _ h)
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact mem_union_left _ (mem_union_right _ (hf hi))
    · exact mem_union_right _ hi
  have rem : K M (F' ∪ (B \ F')) S A = K M F' S A :=
    dropSep M dc hG fs sdiff_disjoint.symm fa
      (disjoint_of_subset_left sdiff_subset hbs).symm hsa
      (disjoint_of_subset_left sdiff_subset hba) dx
  have eu : F' ∪ (B \ F') = B := by rw [union_comm, sdiff_union_of_subset hf]
  rw [eu] at rem
  have ds : DSep (bar G B) S C (B ∪ A) := by
    simpa only [union_comm A B] using dc'
  have de := ciDo M dc hG hbs hbc hba hcs.symm hsa hac.symm ds
  rw [union_comm A C, de, rem, df, obs]

lemma removeActionWeight (hby : Disjoint B Y) (hbs : Disjoint B S)
    (hba : Disjoint B A) (hbc : Disjoint B C)
    (hys : Disjoint Y S) (hya : Disjoint Y A) (hyc : Disjoint Y C)
    (has : Disjoint A S) (hcs : Disjoint C S)
    (d : DSep (bar G B) Y S (A ∪ (B ∪ C)) ∨
      (Disjoint S (ancestors G A) ∧ Disjoint S (ancestors G C) ∧
        DSep (bar G (B ∪ S)) Y S (A ∪ (B ∪ C)))) :
    K M (B ∪ S) Y (A ∪ C) = K M B Y (A ∪ C) := by
  have hbe := disjoint_union_right.mpr ⟨hba, hbc⟩
  have hye := disjoint_union_right.mpr ⟨hya, hyc⟩
  have hse := disjoint_union_right.mpr ⟨has.symm, hcs.symm⟩
  rcases d with d | ⟨ha,hc,d⟩
  · apply dropSep M dc hG hby hbs hbe hys hye hse
    convert d using 1 <;> simp only [union_assoc, union_left_comm, union_comm]
  · apply dropCut M dc hG hby hbs hbe hys hye hse
    · apply disjoint_of_subset_right (ancMono (cutSub G B) Subset.rfl)
      exact disjoint_left.mpr fun i hi =>
        notAncUnion (disjoint_left.mp ha hi) (disjoint_left.mp hc hi)
    · convert d using 1 <;> simp only [union_assoc, union_left_comm, union_comm]

lemma removeConditionWeight (hts : Disjoint T S) (hta : Disjoint T A)
    (htb : Disjoint T B) (htc : Disjoint T C)
    (has : Disjoint A S) (hbs : Disjoint B S) (hcs : Disjoint C S)
    (hba : Disjoint B A) (hbc : Disjoint B C) (hac : Disjoint A C)
    (dt : DSep G S T (B ∪ C)) (db : DSep (under G B) S B C)
    (da : A = ∅ ∨ DSep (bar G B) S A (B ∪ C)) :
    K M ∅ S ((B ∪ C) ∪ T) = K M B S (A ∪ C) := by
  have et : K M ∅ S ((B ∪ C) ∪ T) = K M ∅ S (B ∪ C) := by
    rw [union_comm (B ∪ C) T]
    exact ci_set M dc hG hts.symm (disjoint_union_right.mpr ⟨hbs.symm, hcs.symm⟩)
      (disjoint_union_right.mpr ⟨htb, htc⟩) dt
  have eb : K M B S C = K M ∅ S (B ∪ C) := by
    funext x
    exact actionObs M dc hG hbs.symm hcs.symm hbc db x
  rw [et, ← eb]
  rcases da with rfl | da
  · simp only [empty_union]
  · exact (ciDo M dc hG hbs hba hbc has.symm hcs.symm hac da).symm

end WeightedGraphRules

section WeightedBindings
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure WeightedBinding (R : Fin 6 → Finset ι) : Prop where
  ty : Disjoint (R 0) (R 1)
  ta : Disjoint (R 0) (R 2)
  te : Disjoint (R 0) (R 5)
  ya : Disjoint (R 1) (R 2)
  ye : Disjoint (R 1) (R 5)
  ae : Disjoint (R 2) (R 5)
  bsub : R 3 ⊆ R 5
  csub : R 4 ⊆ R 5
  bc : Disjoint (R 3) (R 4)

lemma smallRole {k : ℕ} (R : Fin (k+2) → Finset ι) (i : Fin k) (v : ι) (j : Fin (k+2)) :
    remove R i v j ⊆ R j := by
  by_cases e : j = i.succ.succ
  · subst j; simp [remove]
  · simp [remove, e]

lemma WeightedBinding.shrink {R : Fin 6 → Finset ι} (hr : WeightedBinding R)
    (i : Fin 4) (v : ι) (hi : i ≠ 3) : WeightedBinding (remove R i v) := by
  have h5 : remove R i v 5 = R 5 := by
    have hiv : i.val < 3 := by omega
    have ne : (5 : Fin 6) ≠ i.succ.succ := by
      intro e
      have ev := Fin.ext_iff.mp e
      change 5 = i.val + 1 + 1 at ev
      omega
    exact Function.update_of_ne ne _ _
  have sub := smallRole R i v
  have shrink {a b : Fin 6} (h : Disjoint (R a) (R b)) :
      Disjoint (remove R i v a) (remove R i v b) :=
    disjoint_of_subset_left (sub a) (disjoint_of_subset_right (sub b) h)
  refine ⟨shrink hr.ty, shrink hr.ta, shrink hr.te, shrink hr.ya, shrink hr.ye,
    shrink hr.ae, ?_, ?_, shrink hr.bc⟩
  · rw [h5]; exact fun _ h => hr.bsub (sub 3 h)
  · rw [h5]; exact fun _ h => hr.csub (sub 4 h)

lemma WeightedBinding.first {R : Fin 6 → Finset ι} (hr : WeightedBinding R)
    (i j : Fin 6) (hi : i.val < 5) (hj : j.val < 5) (hij : i ≠ j) :
    Disjoint (R i) (R j) := by
  have htB := disjoint_of_subset_right hr.bsub hr.te
  have htC := disjoint_of_subset_right hr.csub hr.te
  have hyB := disjoint_of_subset_right hr.bsub hr.ye
  have hyC := disjoint_of_subset_right hr.csub hr.ye
  have haB := disjoint_of_subset_right hr.bsub hr.ae
  have haC := disjoint_of_subset_right hr.csub hr.ae
  have ci : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  have cj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases ci with rfl | rfl | rfl | rfl | rfl <;>
    rcases cj with rfl | rfl | rfl | rfl | rfl <;>
    first | exact (hij rfl).elim | exact hr.ty | exact hr.ta | exact hr.ya | exact hr.bc |
      exact htB | exact htC | exact hyB | exact hyC | exact haB | exact haC |
      exact hr.ty.symm | exact hr.ta.symm | exact hr.ya.symm | exact hr.bc.symm |
      exact htB.symm | exact htC.symm | exact hyB.symm | exact hyC.symm |
      exact haB.symm | exact haC.symm

lemma WeightedBinding.apart {R : Fin 6 → Finset ι} (hr : WeightedBinding R)
    (i : Fin 4) (v : ι) (hi : i ≠ 3) (hv : v ∈ R i.succ.succ)
    (j : Fin 6) (hj : j.val < 5) : Disjoint {v} (remove R i v j) := by
  by_cases e : j = i.succ.succ
  · subst j; simp [remove]
  · apply disjoint_of_subset_right (smallRole R i v j)
    apply disjoint_singleton_left.mpr
    have hival : i.succ.succ.val < 5 := by
      simp only [Fin.val_succ]; omega
    exact disjoint_left.mp (hr.first _ j hival hj (Ne.symm e)) hv

end WeightedBindings

section WeightedPruning
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

lemma weightedStep (R : Fin 6 → Finset (Fin n)) (hr : WeightedBinding R)
    (i : Fin 4) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : D_4 i n G (isolateRole R i v)) :
    weighted M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) =
      weighted M (remove R i v 0) (remove R i v 1) (remove R i v 2)
        (remove R i v 3) (remove R i v 4) (remove R i v 5) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · let Q := remove R (0 : Fin 4) v
    have hq := hr.shrink (0 : Fin 4) v (by decide)
    have hs := hr.apart (0 : Fin 4) v (by decide) hv
    have restore : Q 2 ∪ {v} = R 2 := by
      change R 2 \ {v} ∪ {v} = R 2
      exact sdiff_union_of_subset (singleton_subset_iff.mpr hv)
    have hb := disjoint_of_subset_right hq.bsub hq.te
    have hyb := disjoint_of_subset_right hq.bsub hq.ye
    have hab := disjoint_of_subset_right hq.bsub hq.ae
    have hyc := disjoint_of_subset_right hq.csub hq.ye
    have hac := disjoint_of_subset_right hq.csub hq.ae
    have d : DSep (bar G (Q 3)) (Q 1) {v} (Q 2 ∪ (Q 3 ∪ Q 4)) ∨
        K M ∅ {v} (Q 2 ∪ Q 0) = K M (Q 3) {v} (Q 2 ∪ Q 4) := by
      simp only [D_4, Matrix.cons_val_zero, GraphCond.or, Crit.sets, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
        biUnion_insert, biUnion_empty, union_empty, under_empty] at hd
      rcases hd with hd | hd
      · exact Or.inl hd
      · right
        obtain ⟨F', hf, hp⟩ := hd
        change F' ⊆ Q 3 at hf
        simp only [Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
          List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
          bar_empty, under_empty] at hp
        change DSep G {v} (Q 0) (Q 2) ∧
          (¬ ∃ j ∈ F', j ∈ ancestors G (Q 2)) ∧
          DSep (bar G F') {v} ((Q 3 \ F') ∪ F') (Q 2) ∧
          DSep (bar G ((Q 3 \ F') ∪ F')) {v} (Q 4)
            (Q 2 ∪ ((Q 3 \ F') ∪ F')) at hp
        rw [sdiff_union_of_subset hf] at hp
        exact somePartWeight M dc hG hq.ta (hs 0 (by decide)).symm
          (hs 2 (by decide)).symm (hs 3 (by decide)).symm (hs 4 (by decide)).symm
          hab.symm hq.bc hac hf ((noMeet _ _).mp hp.2.1) hp.1 hp.2.2.1 hp.2.2.2
    change weighted M (Q 0) (Q 1) (R 2) (Q 3) (Q 4) (Q 5) =
      weighted M (Q 0) (Q 1) (Q 2) (Q 3) (Q 4) (Q 5)
    rw [← restore]
    exact weighted_removeA M dc hG hq.ty hq.ta hb hq.ya hyb hab.symm hq.bc hyc
      (hs 0 (by decide)).symm (hs 1 (by decide)).symm (hs 2 (by decide)).symm
      (hs 3 (by decide)).symm (hs 4 (by decide)).symm d
  · let Q := remove R (1 : Fin 4) v
    have hq := hr.shrink (1 : Fin 4) v (by decide)
    have hs := hr.apart (1 : Fin 4) v (by decide) hv
    have restore : Q 3 ∪ {v} = R 3 := by
      change R 3 \ {v} ∪ {v} = R 3
      exact sdiff_union_of_subset (singleton_subset_iff.mpr hv)
    simp only [D_4, Matrix.cons_val_one, Matrix.cons_val_zero, GraphCond.or,
      Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty] at hd
    have d : DSep (bar G (Q 3)) (Q 1) {v} (Q 2 ∪ (Q 3 ∪ Q 4)) ∨
        (Disjoint {v} (ancestors G (Q 2)) ∧ Disjoint {v} (ancestors G (Q 4)) ∧
          DSep (bar G (Q 3 ∪ {v})) (Q 1) {v} (Q 2 ∪ (Q 3 ∪ Q 4))) := by
      rcases hd with hd | ⟨⟨ha,hc⟩,hd⟩
      · exact Or.inl hd
      · exact Or.inr ⟨(noMeet _ _).mp ha, (noMeet _ _).mp hc, hd⟩
    have e := removeActionWeight M dc hG
      (disjoint_of_subset_right hq.bsub hq.ye).symm (hs 3 (by decide)).symm
      (disjoint_of_subset_right hq.bsub hq.ae).symm hq.bc
      (hs 1 (by decide)).symm hq.ya (disjoint_of_subset_right hq.csub hq.ye)
      (hs 2 (by decide)).symm (hs 4 (by decide)).symm d
    change weighted M (Q 0) (Q 1) (Q 2) (R 3) (Q 4) (Q 5) =
      weighted M (Q 0) (Q 1) (Q 2) (Q 3) (Q 4) (Q 5)
    rw [← restore, weighted, e, weighted]
  · let Q := remove R (2 : Fin 4) v
    have hq := hr.shrink (2 : Fin 4) v (by decide)
    have hs := hr.apart (2 : Fin 4) v (by decide) hv
    have restore : Q 4 ∪ {v} = R 4 := by
      change R 4 \ {v} ∪ {v} = R 4
      exact sdiff_union_of_subset (singleton_subset_iff.mpr hv)
    simp only [D_4, Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero,
      GraphCond.or, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    have hts := (hs 0 (by decide)).symm
    have hys := (hs 1 (by decide)).symm
    have has := (hs 2 (by decide)).symm
    have hbs := (hs 3 (by decide)).symm
    have hcs := (hs 4 (by decide)).symm
    have hb := disjoint_of_subset_right hq.bsub hq.te
    have hc := disjoint_of_subset_right hq.csub hq.te
    have hyb := disjoint_of_subset_right hq.bsub hq.ye
    have hyc := disjoint_of_subset_right hq.csub hq.ye
    have hab := disjoint_of_subset_right hq.bsub hq.ae
    have hac := disjoint_of_subset_right hq.csub hq.ae
    change weighted M (Q 0) (Q 1) (Q 2) (Q 3) (R 4) (Q 5) =
      weighted M (Q 0) (Q 1) (Q 2) (Q 3) (Q 4) (Q 5)
    rw [← restore]
    rcases hd with hd | ⟨dt,db,da⟩
    · have ds : DSep (bar G (Q 3)) (Q 1) {v} (Q 3 ∪ (Q 2 ∪ Q 4)) := by
        change DSep (bar G (Q 3)) (Q 1) {v} (Q 2 ∪ (Q 3 ∪ Q 4)) at hd
        simpa only [union_assoc, union_left_comm, union_comm] using hd
      have e := ciDo M dc hG hyb.symm hbs
        (disjoint_union_right.mpr ⟨hab.symm, hq.bc⟩) hys
        (disjoint_union_right.mpr ⟨hq.ya, hyc⟩)
        (disjoint_union_right.mpr ⟨has.symm, hcs.symm⟩) ds
      have ec : Q 2 ∪ (Q 4 ∪ {v}) = {v} ∪ (Q 2 ∪ Q 4) := by
        simp only [union_assoc, union_left_comm, union_comm]
      change K M (Q 3) (Q 1) ({v} ∪ (Q 2 ∪ Q 4)) = K M (Q 3) (Q 1) (Q 2 ∪ Q 4) at e
      simp only [weighted, ec, e]
    · have da' : Q 2 = ∅ ∨ DSep (bar G (Q 3)) {v} (Q 2) (Q 3 ∪ Q 4) := by
        rcases da with da | da
        · left
          exact selfNotAncEmpty dc hG (Q 2) da
        · exact Or.inr da
      have e := removeConditionWeight M dc hG hts hq.ta hb hc has hbs hcs
        hab.symm hq.bc hac dt db da'
      have hvE : {v} ⊆ Q 5 := by
        apply singleton_subset_iff.mpr
        exact hr.csub hv
      exact weighted_removeC M dc hG hq.ta hq.te hq.ye hq.ae hq.bsub hq.csub hvE
        hq.bc hbs hcs e
  · simp [D_4, Crit.sets, Crit.HoldsSets] at hd

end WeightedPruning


open Copied23

section WeightedConclusion
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B C E : Finset ι}
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

lemma weightedKernel (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (htc : Disjoint T C) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hyc : Disjoint Y C) (hba : Disjoint B A) (hbc : Disjoint B C)
    (d1 : ((Disjoint T (ancestors (bar G B) A) ∧ Disjoint T (ancestors (bar G B) C)) ∧
        DSep (bar G (B ∪ T)) Y T (A ∪ (C ∪ B))) ∨
      DSep (bar G B) Y T (A ∪ (C ∪ B)))
    (d2 : DSep (under (bar G T) B) Y B (A ∪ (C ∪ T))) :
    K M B Y (A ∪ C) = K M T Y (A ∪ (B ∪ C)) := by
  have hte := disjoint_union_right.mpr ⟨hta, htc⟩
  have hye := disjoint_union_right.mpr ⟨hya, hyc⟩
  have hbe := disjoint_union_right.mpr ⟨hba, hbc⟩
  have drop : K M (B ∪ T) Y (A ∪ C) = K M B Y (A ∪ C) := by
    rcases d1 with ⟨⟨ha,hc⟩,d⟩ | d
    · apply dropCut M dc hG hyb.symm htb.symm hbe hty.symm hye hte
      · exact disjoint_left.mpr fun i hi => notAncUnion
          (disjoint_left.mp ha hi) (disjoint_left.mp hc hi)
      · convert d using 1 <;> simp only [union_assoc, union_left_comm, union_comm]
    · apply dropSep M dc hG hyb.symm htb.symm hbe hty.symm hye hte
      convert d using 1 <;> simp only [union_assoc, union_left_comm, union_comm]
  have ds : DSep (under (bar G T) B) Y B (T ∪ (A ∪ C)) := by
    convert d2 using 1 <;> simp only [union_assoc, union_left_comm, union_comm]
  have ex := exchangeDo M dc hG hty htb hte hyb hye hbe ds
  rw [union_comm T B] at ex
  rw [← drop, ← ex]
  congr 1
  simp only [union_assoc, union_left_comm, union_comm]

end WeightedConclusion

section WeightedCondition
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

omit dc hG in
lemma regroupWeighted (R : Fin 6 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3,4]] R = ![R 0, R 1, R 2, R 3 ∪ R 4] := by
  funext i
  rcases casesFour i with rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]

lemma weightedBase (R : Fin 6 → Finset (Fin n)) (hr : WeightedBinding R)
    (hw : W_4_1.HoldsSets G R)
    (hp : Crit.Pruned C_4_1 D_4_1 G (regroup ![[0],[1],[2],[3,4]] R)) :
    weighted M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) = K M (R 0) (R 1) ∅ := by
  have htb := disjoint_of_subset_right hr.bsub hr.te
  have htc := disjoint_of_subset_right hr.csub hr.te
  have hyb := disjoint_of_subset_right hr.bsub hr.ye
  have hyc := disjoint_of_subset_right hr.csub hr.ye
  have hab := disjoint_of_subset_right hr.bsub hr.ae
  have hac := disjoint_of_subset_right hr.csub hr.ae
  simp only [W_4_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, under_empty] at hw
  have d1 : ((Disjoint (R 0) (ancestors (bar G (R 3)) (R 2)) ∧
        Disjoint (R 0) (ancestors (bar G (R 3)) (R 4))) ∧
        DSep (bar G (R 3 ∪ R 0)) (R 1) (R 0) (R 2 ∪ (R 4 ∪ R 3))) ∨
      DSep (bar G (R 3)) (R 1) (R 0) (R 2 ∪ (R 4 ∪ R 3)) := by
    rcases hw.1 with ⟨⟨ha,hc⟩,d⟩ | d
    · exact .inl ⟨⟨(noMeet _ _).mp ha, (noMeet _ _).mp hc⟩,d⟩
    · exact .inr d
  have ek := weightedKernel M dc hG hr.ty hr.ta htb htc hr.ya hyb hyc hab.symm hr.bc d1 hw.2
  rw [weighted_reduce M hr.ta hr.te hr.ye hr.ae hr.bsub hr.csub]
  unfold weighted
  rw [ek]
  change pairDo M (R 0) (R 1) (R 2) (R 3 ∪ R 4) = _
  rw [regroupWeighted] at hp
  exact pairDo_prune M dc hG _
    (fourDisjoint hr.ty hr.ta (disjoint_union_right.mpr ⟨htb,htc⟩) hr.ya
      (disjoint_union_right.mpr ⟨hyb,hyc⟩) (disjoint_union_right.mpr ⟨hab,hac⟩)) hp

lemma weightedValue (R : Fin 6 → Finset (Fin n)) (hr : WeightedBinding R)
    (hp : H_4 n G R) :
    weighted M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) = K M (R 0) (R 1) ∅ := by
  unfold H_4 at hp
  induction hp with
  | base R hc =>
    rcases hc with hc | ⟨hw,hc⟩
    · exact hc.elim
    · exact weightedBase M dc hG R hr hw hc
  | step R i v hv hd _ ih =>
    have hi : i ≠ 3 := by
      intro e
      subst i
      simp [D_4, Crit.sets, Crit.HoldsSets] at hd
    rw [weightedStep M dc hG R hr i v hv hd, ih (hr.shrink i v hi)]
    have e0 : remove R i v 0 = R 0 := by
      apply Function.update_of_ne
      intro h
      have hv := Fin.ext_iff.mp h
      change 0 = i.val + 1 + 1 at hv
      omega
    have e1 : remove R i v 1 = R 1 := by
      apply Function.update_of_ne
      intro h
      have hv := Fin.ext_iff.mp h
      change 1 = i.val + 1 + 1 at hv
      omega
    rw [e0,e1]

end WeightedCondition

section EnterWeighted
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

lemma enterWeighted (R : Fin 6 → Finset ι)
    (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hw : W_4.HoldsSets G R) :
    value M (R 0) (R 1) (R 2) (R 3 ∪ (R 4 ∪ R 5)) =
      weighted M (R 0) (R 1) (R 2) (R 3) (R 5) (R 3 ∪ (R 4 ∪ R 5)) := by
  simp only [W_4, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty] at hw
  have eY : K M ∅ (R 1) (R 0 ∪ (R 2 ∪ (R 3 ∪ (R 4 ∪ R 5)))) =
      K M (R 3) (R 1) (R 0 ∪ (R 2 ∪ R 5)) := by
    have ec := ci_set M dc hG (hr 1 4 (by decide))
      (disjoint_union_right.mpr ⟨hr 1 2 (by decide), disjoint_union_right.mpr
        ⟨hr 1 3 (by decide), disjoint_union_right.mpr ⟨hr 1 5 (by decide),hr 1 0 (by decide)⟩⟩⟩)
      (disjoint_union_right.mpr ⟨hr 4 2 (by decide), disjoint_union_right.mpr
        ⟨hr 4 3 (by decide), disjoint_union_right.mpr ⟨hr 4 5 (by decide),hr 4 0 (by decide)⟩⟩⟩) hw.1
    have ex : K M ∅ (R 1) (R 3 ∪ (R 2 ∪ (R 5 ∪ R 0))) =
        K M (R 3) (R 1) (R 2 ∪ (R 5 ∪ R 0)) := by
      funext x
      exact (actionObs M dc hG (hr 1 3 (by decide))
        (disjoint_union_right.mpr ⟨hr 1 2 (by decide),disjoint_union_right.mpr
          ⟨hr 1 5 (by decide),hr 1 0 (by decide)⟩⟩)
        (disjoint_union_right.mpr ⟨hr 3 2 (by decide),disjoint_union_right.mpr
          ⟨hr 3 5 (by decide),hr 3 0 (by decide)⟩⟩) hw.2.1 x).symm
    have ec' : K M ∅ (R 1) (R 0 ∪ (R 2 ∪ (R 3 ∪ (R 4 ∪ R 5)))) =
        K M ∅ (R 1) (R 3 ∪ (R 2 ∪ (R 5 ∪ R 0))) := by
      convert ec using 1 <;> simp only [union_assoc, union_left_comm, union_comm]
    convert ec'.trans ex using 1 <;> simp only [union_assoc, union_left_comm, union_comm]
  have st := (stableSets M dc hG (hr 0 2 (by decide)) (hr 0 3 (by decide))
    (hr 2 3 (by decide)) hw.2.2.1).2
  have ds : DSep (bar G (R 3)) (R 0) (R 5) (R 3 ∪ R 2) := by
    apply sepShrink hw.2.2.2 (fun _ => Subset.rfl) Subset.rfl subset_union_right
      (fun _ h => mem_union_right _ h)
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact mem_union_left _ (mem_union_right _ (mem_union_left _ hi))
    · exact mem_union_right _ hi
  have et := ciDo M dc hG (hr 3 0 (by decide)) (hr 3 5 (by decide)) (hr 3 2 (by decide))
    (hr 0 5 (by decide)) (hr 0 2 (by decide)) (hr 5 2 (by decide)) ds
  have et' : K M (R 3) (R 0) (R 2 ∪ R 5) = K M ∅ (R 0) (R 2) := by
    rw [union_comm (R 2) (R 5), et, st]
  unfold value weighted
  rw [eY, ← et', av_total M (hr 0 3 (by decide)) (hr 0 1 (by decide))
    (disjoint_union_right.mpr ⟨hr 0 2 (by decide),hr 0 5 (by decide)⟩)]

end EnterWeighted

section SplitBinding
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma casesSix (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega

lemma sixDisjoint (R : Fin 4 → Finset ι)
    (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (B C E : Finset ι) (hb : B ⊆ R 3) (hc : C ⊆ R 3) (he : E ⊆ R 3)
    (hbc : Disjoint B C) (hbe : Disjoint B E) (hce : Disjoint C E) :
    ∀ i j : Fin 6, i ≠ j → Disjoint (![R 0,R 1,R 2,B,C,E] i) (![R 0,R 1,R 2,B,C,E] j) := by
  have hty := hr 0 1 (by decide)
  have hta := hr 0 2 (by decide)
  have hya := hr 1 2 (by decide)
  have htb := disjoint_of_subset_right hb (hr 0 3 (by decide))
  have htc := disjoint_of_subset_right hc (hr 0 3 (by decide))
  have hte := disjoint_of_subset_right he (hr 0 3 (by decide))
  have hyb := disjoint_of_subset_right hb (hr 1 3 (by decide))
  have hyc := disjoint_of_subset_right hc (hr 1 3 (by decide))
  have hye := disjoint_of_subset_right he (hr 1 3 (by decide))
  have hab := disjoint_of_subset_right hb (hr 2 3 (by decide))
  have hac := disjoint_of_subset_right hc (hr 2 3 (by decide))
  have hae := disjoint_of_subset_right he (hr 2 3 (by decide))
  intro i j hij
  rcases casesSix i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases casesSix j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact (hij rfl).elim | assumption | exact Disjoint.symm (by assumption)

end SplitBinding

section TwoParts
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

omit dc hG in
lemma regroupEnter (Q : Fin 6 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3], [5], [3,4,5]] Q =
      ![Q 0, Q 1, Q 2, Q 3, Q 5, Q 3 ∪ (Q 4 ∪ Q 5)] := by
  funext i
  rcases casesSix i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [regroup,roleUnion]

lemma twoPartsValue (R : Fin 4 → Finset (Fin n))
    (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hc : GraphCond.viaTwo 1 1 W_4 ![[0],[1],[2],[3],[5],[3,4,5]] H_4 n G R) :
    value M (R 0) (R 1) (R 2) (R 3) = K M (R 0) (R 1) ∅ := by
  obtain ⟨S,hs,E,he,hw,hp⟩ := hc
  change S ⊆ R 3 at hs
  change E ⊆ R 3 \ S at he
  let B := (R 3 \ S) \ E
  let Q : Fin 6 → Finset (Fin n) := ![R 0,R 1,R 2,B,S,E]
  have hQ : isolateSet (isolateSet R (1 : Fin 2) S) ((1 : Fin 2).castSucc) E = Q := by
    funext i
    rcases casesSix i with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [hQ] at hw hp
  rw [regroupEnter] at hp
  change H_4 n G ![R 0,R 1,R 2,B,E,B ∪ (S ∪ E)] at hp
  have restore : B ∪ (S ∪ E) = R 3 := by
    calc
      B ∪ (S ∪ E) = (B ∪ E) ∪ S := by
        simp only [union_assoc, union_left_comm, union_comm]
      _ = (R 3 \ S) ∪ S := by rw [show B ∪ E = R 3 \ S from sdiff_union_of_subset he]
      _ = R 3 := sdiff_union_of_subset hs
  rw [restore] at hp
  have hb : B ⊆ R 3 := fun _ h => (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have heR : E ⊆ R 3 := fun _ h => (mem_sdiff.mp (he h)).1
  have hBS : Disjoint B S := disjoint_of_subset_left sdiff_subset sdiff_disjoint
  have hBE : Disjoint B E := sdiff_disjoint
  have hSE : Disjoint S E := disjoint_of_subset_right he sdiff_disjoint.symm
  have hdis := sixDisjoint R hr B S E hb hs heR hBS hBE hSE
  have ent := enterWeighted M dc hG Q hdis hw
  change value M (R 0) (R 1) (R 2) (B ∪ (S ∪ E)) =
    weighted M (R 0) (R 1) (R 2) B E (B ∪ (S ∪ E)) at ent
  rw [restore] at ent
  apply ent.trans
  exact weightedValue M dc hG _
    ⟨hr 0 1 (by decide), hr 0 2 (by decide), hr 0 3 (by decide),
      hr 1 2 (by decide), hr 1 3 (by decide), hr 2 3 (by decide), hb, heR, hBE⟩ hp

end TwoParts


open Copied23

lemma regroupThree {n : ℕ} (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0],[1],[2]] R = fun i : Fin 3 => R i.castSucc := by
  funext i
  have cases : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases cases i with rfl | rfl | rfl <;>
    simp [regroup, roleUnion]

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hr hc card M x
  have rules := dc n card
  rw [eval_value M R (hr.disjoint 2 3 (by decide)) (hr.disjoint 0 2 (by decide))]
  unfold H at hc
  induction hc with
  | step R i v hv hd _ ih =>
    rw [removal_value M rules hG R hr.disjoint i v hv hd]
    exact ih (Copied23.Marginal.bindingRemove hr i v)
  | base R h =>
    have hty := hr.disjoint 0 1 (by decide)
    have hta := hr.disjoint 0 2 (by decide)
    have htb := hr.disjoint 0 3 (by decide)
    have hya := hr.disjoint 1 2 (by decide)
    have hyb := hr.disjoint 1 3 (by decide)
    have hab := hr.disjoint 2 3 (by decide)
    have he : K M (R 0) (R 1) ∅ x = M.effect t y x := by
      rw [hr.treatment, hr.outcome, M.effect_eq_cond hG]
      rfl
    simp only [GraphCond.or, Crit.sets, GraphCond.viaWhole] at h
    rcases h with h | ⟨hw,hp⟩ | ⟨hw,hp⟩ | ⟨hw,hp⟩ | hp
    · have hv := criterion_sufficient dc n G hG R t y hr h card M x
      rw [eval_value M R hab hta] at hv
      exact hv
    · rw [regroupSame] at hp
      change Crit.Pruned Copied23.C_1 Copied23.D_1 G R at hp
      simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
        bar_empty, under_empty] at hw
      rw [step_one M rules hG hty hta htb hya hyb hab hw]
      exact Copied23.Marginal.prunedPair M rules hG hr hp x
    · rw [regroupSame] at hp
      change Copied23.H n G R at hp
      simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
        bar_empty, under_empty] at hw
      rw [step_two M rules hG hta hab hw]
      have hv := Copied23.sufficient dc n G hG R t y hr hp card M x
      rw [Copied23.evalShape] at hv
      exact hv
    · rw [regroupThree] at hp
      let Q : Fin 3 → Finset (Fin n) := fun i => R i.castSucc
      have hQ : Binding Q t y := by
        refine ⟨hr.treatment, hr.outcome, ?_⟩
        intro i j hij
        apply hr.disjoint
        intro e
        apply hij
        apply Fin.ext
        exact congrArg (fun z : Fin 4 => z.val) e
      change Crit.Pruned Copied14.C Copied14.D G Q at hp
      simp only [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
        bar_empty, under_empty] at hw
      rw [step_three M rules hG hty hta htb hya hyb hab hw]
      have hv := Copied14.sufficient dc n G hG Q t y hQ hp card M x
      simp only [Copied14.F, Formula.bindSets, singleton_biUnion] at hv
      exact hv
    · exact (congrFun (twoPartsValue M rules hG R hr.disjoint hp) x).trans he

end IdTheory.Discovered.Shape22

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape22.F IdTheory.Discovered.Shape22.H :=
  IdTheory.Discovered.Shape22.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape22.F IdTheory.Discovered.Shape22.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape22.sufficient

#print axioms IdTheory.Discovered.Shape22.sufficient
