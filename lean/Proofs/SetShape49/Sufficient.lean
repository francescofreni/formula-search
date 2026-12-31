import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetJoint

namespace IdTheory.Discovered.Shape49

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (sum_{t} P(t | a, b) P(y | a, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A, T} | {} in G) ∨ (({Y} ⊥ {A} | {} in G) ∧ ({T} ⊥ {B} | {A} in G)))) ∨ (({Y} ⊥ {T} | {A} in G) ∧ ((¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[under T])) ∨ (({A} ⊥ {B} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]))))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.or (.dsep ⟨[], []⟩ [1] [2, 0] []) (.and (.dsep ⟨[], []⟩ [1] [2] []) (.dsep ⟨[], []⟩ [0] [3] [2]))))) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [2] [0] [3])) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], [0]⟩ [2] [0] [])))))

/-- When a variable `C` may be removed, from A: ((({B} ⊥ {C} | {T, A} in G) ∧ ({T} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({Y} ⊥ {C} | {T, A} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A, B} in G) ∧ ({T, B} ⊥ {C} | {A} in G)) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A} in G) ∧ ({T, B} ⊥ {C} | {A} in G) ∧ ({T, Y} ⊥ {C} | {A} in G))); from B: ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {T, B} in G) ∧ ({T} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [0] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0, 3] [4] [2]))) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.and (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [0, 1] [4] [2]))))))), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [0] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3]))))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a): (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {T} | {A} in G)). -/
def W_1 : Crit 4 := (.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [0] [2]))

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[under T])) ∨ ((T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ (T ∈ An(B) in G) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]))). -/
def C_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [0] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [2] [0] [3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], [0]⟩ [2] [0] []))))))))

/-- Its removals: (({Y} ⊥ {C} | {A} in G) ∨ ({C} ⊥ {T, B} | {A} in G)); (({T} ⊥ {C} | {B} in G) ∨ ({A} ⊥ {C} | {B, T} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2]) (.dsep ⟨[], []⟩ [4] [0, 3] [2])), (.or (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [3, 0]))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a, b): ({Y} ⊥ {B} | {A, T} in G). -/
def W_2 : Crit 4 := (.dsep ⟨[], []⟩ [1] [3] [2, 0])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ ((T ∈ An(Y) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G) ∧ ({B} ⊥ {A, Y} | {T} in G))). -/
def C_2 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], []⟩ [3] [2, 1] [0]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G))). -/
def D_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t' | b) P(y | a, t')]: ({T} ⊥ {A} | {B} in G). -/
def W_3 : Crit 4 := (.dsep ⟨[], []⟩ [0] [2] [3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({A} ⊥ {Y} | {T} in G))) ∨ ((({B} ⊥ {T} | {} in G) ∨ ({A} ⊥ {B} | {T} in G)) ∧ ({T} ⊥ {Y} | {} in G[bar A,T]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({Y} ⊥ {T} | {A} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T])) ∨ ((({B} ⊥ {T} | {} in G) ∨ ({A} ⊥ {B} | {T} in G)) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C_3 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [2] [1] [0]))) (.or (.and (.or (.dsep ⟨[], []⟩ [3] [0] []) (.dsep ⟨[], []⟩ [2] [3] [0])) (.and (.dsep ⟨[2, 0], []⟩ [0] [1] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [2] [3]))) (.and (.or (.dsep ⟨[], []⟩ [3] [0] []) (.dsep ⟨[], []⟩ [2] [3] [0])) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))

/-- Its removals: (({Y} ⊥ {C} | {T, A} in G) ∨ ({T, B} ⊥ {C} | {A} in G)); (({A} ⊥ {C} | {T, B} in G) ∨ ({T} ⊥ {C} | {B} in G)). -/
def D_3 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [0, 2]) (.dsep ⟨[], []⟩ [0, 3] [4] [2])), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [0] [4] [3]))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a): ({Y} ⊥ {T} | {A} in G). -/
def W_3_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[under T])) ∨ ((T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ (T ∈ An(B) in G) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]))). -/
def C_3_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [0] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [2] [0] [3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], [0]⟩ [2] [0] []))))))))

/-- Its removals: (({Y} ⊥ {C} | {A} in G) ∨ ({C} ⊥ {T, B} | {A} in G)); (({T} ⊥ {C} | {B} in G) ∨ ({A} ⊥ {C} | {B, T} in G)). -/
def D_3_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2]) (.dsep ⟨[], []⟩ [4] [0, 3] [2])), (.or (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [3, 0]))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t' | b) P(y | a, b, t')]: true. -/
def W_3_2 : Crit 4 := .tt

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {T} | {B} in G) ∨ ({A} ⊥ {Y} | {B, T} in G))) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ¬(T ∈ An(B) in G) ∧ ¬(A ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({A} ⊥ {Y} | {T, B} in G[under A])) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A} in G[bar T])) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_3_2 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.dsep ⟨[], []⟩ [2] [1] [3, 0]))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], [2]⟩ [2] [1] [0, 3]))))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[0], []⟩ [0] [1] [2]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({A} ⊥ {C} | {T, B} in G) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_3_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_3_2_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ ((T ∈ An(Y) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G) ∧ ({B} ⊥ {A, Y} | {T} in G))). -/
def C_3_2_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], []⟩ [3] [2, 1] [0]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G))). -/
def D_3_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t' | b) P(y | a, b, t')]: ({T} ⊥ {C} | {B} in G). -/
def W_3_2_2 : Crit 5 := (.dsep ⟨[], []⟩ [0] [4] [3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {T} | {B} in G) ∨ ({A} ⊥ {Y} | {B, T} in G))) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ¬(T ∈ An(B) in G) ∧ ¬(A ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({A} ⊥ {Y} | {T, B} in G[under A])) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A} in G[bar T])) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_3_2_2 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.dsep ⟨[], []⟩ [2] [1] [3, 0]))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], [2]⟩ [2] [1] [0, 3]))))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[0], []⟩ [0] [1] [2]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({A} ⊥ {C} | {T, B} in G) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_3_2_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_3_2_2_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ ((T ∈ An(Y) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G) ∧ ({B} ⊥ {A, Y} | {T} in G))). -/
def C_3_2_2_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], []⟩ [3] [2, 1] [0]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G))). -/
def D_3_2_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_3_2_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_3_2_2.sets
    (GraphCond.viaWhole W_3_2_2_1 ![[0], [1], [2], [3]] (C_3_2_2_1.pruned D_3_2_2_1))) D_3_2_2

/-- After removals, the criterion or one of the steps holds. -/
def H_3_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_3_2.sets
    (GraphCond.or (GraphCond.viaWhole W_3_2_1 ![[0], [1], [2], [3]] (C_3_2_1.pruned D_3_2_1))
    (GraphCond.via 0 W_3_2_2 ![[0], [1], [2], [3, 4]] H_3_2_2))) D_3_2

/-- When a variable may leave the role A: (({C} ⊥ {T} | {A, B} in G) ∨ ({C} ⊥ {B} | {A, T} in G)). -/
def O_3_2 : Crit 5 := (.or (.dsep ⟨[], []⟩ [4] [0] [2, 3]) (.dsep ⟨[], []⟩ [4] [3] [2, 0]))

/-- When parts of two roles may leave together: ({D} ⊥ {A, B} | {T} in G). -/
def WJ_3 : Crit 6 := (.dsep ⟨[], []⟩ [5] [2, 3] [0])

/-- When a variable may leave the role C: (({E} ⊥ {B, T} | {A, D, C} in G) ∨ (({E} ⊥ {D} | {A, B, T, C} in G) ∧ ({E} ⊥ {Y} | {A, T, C} in G))). -/
def OJ_3 : Crit 7 := (.or (.dsep ⟨[], []⟩ [6] [3, 0] [2, 5, 4]) (.and (.dsep ⟨[], []⟩ [6] [5] [2, 3, 0, 4]) (.dsep ⟨[], []⟩ [6] [1] [2, 0, 4])))

/-- After removals, the criterion or one of the steps holds. -/
def H_3 : GraphCond 4 := GraphCond.PrunedJoint
  (GraphCond.or C_3.sets
    (GraphCond.or (GraphCond.viaWhole W_3_1 ![[0], [1], [2], [3]] (C_3_1.pruned D_3_1))
    (GraphCond.viaEmptied 0 O_3_2 W_3_2 ![[0], [1], [2], [3]] H_3_2))) D_3 0 1 WJ_3 2 OJ_3

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.or (GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2))
    (GraphCond.viaWhole W_3 ![[0], [1], [2], [3]] H_3)))) D
namespace Aux19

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

/-- When parts of two roles may leave together: ({D} ⊥ {A, B} | {T} in G). -/
def WJ : Crit 6 := (.dsep ⟨[], []⟩ [5] [2, 3] [0])

/-- When a variable may leave the role C: (({E} ⊥ {B, T} | {A, D, C} in G) ∨ (({E} ⊥ {D} | {A, B, T, C} in G) ∧ ({E} ⊥ {Y} | {A, T, C} in G))). -/
def OJ : Crit 7 := (.or (.dsep ⟨[], []⟩ [6] [3, 0] [2, 5, 4]) (.and (.dsep ⟨[], []⟩ [6] [5] [2, 3, 0, 4]) (.dsep ⟨[], []⟩ [6] [1] [2, 0, 4])))

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.PrunedJoint
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.viaEmptied 0 O_2 W_2 ![[0], [1], [2], [3]] H_2))) D 0 1 WJ 2 OJ
/- The auxiliary proofs for the two reductions are adapted from the
set proofs of Shapes 18 and 06. They use the criteria in the statement
directly. The lemmas on graphs and marginalization are shared. -/

namespace Control

def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {3}) (.prob 1 {0, 2, 3}))))))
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

theorem sufficient7 : Formula.SetSufficient F7 (C_2_1.pruned D_2_1) := by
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
    (F.bindSets R).eval M.joint x = nested M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, nested, meanY, off, weight]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_assoc, mul_comm (cond _ (R 2) _ _)]

theorem directCase (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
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
theorem viaValue (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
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

theorem sufficient2 : Formula.SetSufficient F H_2_2 := by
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

theorem sufficient : Formula.SetSufficient F H_2 := by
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

def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.prob 1 {2}))))

theorem dsep_of_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G H : Graph ι} (hGH : G.Sub H)
    {X Y Z : Finset ι} (hsep : DSep H X Y Z) : DSep G X Y Z :=
  Control.dsep_restrict hGH Subset.rfl Subset.rfl Subset.rfl Subset.rfl hsep

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

/- Splitting a sum and marginalizing a block of variables. -/
theorem sum_blocks {S L : Finset ι} (hd : Disjoint S L)
    (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off (S ∪ L) x, f z = ∑ z ∈ off S x, ∑ w ∈ off L z, f w := by
  rw [union_comm, Control.split_sum hd.symm]

variable (M : Model G V)

/-- Conditional of a block under an intervention at the current assignment. -/
def p (X U W : Finset ι) (z : ∀ j, V j) : ℝ :=
  cond (M.doJoint X z) U W z

theorem p_off {X U W S : Finset ι} {x z : ∀ j, V j}
    (hz : z ∈ off S x) (hX : Disjoint S X) (hU : Disjoint S U) (hW : Disjoint S W) :
    p M X U W z = p M X U W x := by
  unfold p
  rw [M.doJoint_congr X (Control.agree hz hX)]
  exact cond_congr _ _ _ (Control.agree hz (disjoint_union_right.mpr ⟨hU, hW⟩))

theorem p_chain (X U S W : Finset ι) (z : ∀ j, V j) :
    p M X (U ∪ S) W z = p M X S W z * p M X U (S ∪ W) z := by
  unfold p cond
  rw [union_assoc, div_mul_div_comm, mul_comm (marg _ W z),
    mul_div_mul_left _ _ (M.marg_doJoint_pos X (S ∪ W) z).ne']

theorem p_sum {S X U W : Finset ι} (hX : Disjoint S X)
    (hU : Disjoint S U) (hW : Disjoint S W) (x : ∀ j, V j) :
    ∑ z ∈ off S x, p M X (S ∪ U) W z = p M X U W x := by
  unfold p cond
  rw [union_assoc, ← Control.sum_margin (M.doJoint X x)
    (disjoint_union_right.mpr ⟨hU, hW⟩) x, Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [M.doJoint_congr X (Control.agree hz hX), marg_congr _ W (Control.agree hz hW)]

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
    (by simpa using Control.dsep_bar_of_not_ancestor ht)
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

theorem fixed_roles : ∀ i : Fin 2, 0 ≠ i.succ.succ ∧ 1 ≠ i.succ.succ := by
  decide

theorem remove_valid (dc : DoCalculusAll) (hG : Acyclic G)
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

theorem sufficient : Formula.SetSufficient F (C_1.pruned D_1) := by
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
def fixT (T : Finset ι) (x z : ∀ j, V j) : ∀ j, V j :=
  fun i => if i ∈ T then x i else z i

theorem resetOff (T : Finset ι) (x : ∀ j, V j) {z w : ∀ j, V j}
    (h : z ∈ off S w) : fixT T x z ∈ off S (fixT T x w) := by
  refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
  simp only [fixT, (mem_filter.mp h).2 i hi]

theorem resetEq (T : Finset ι) (x : ∀ j, V j) {z w : ∀ j, V j}
    (h : z ∈ off T w) : fixT T x z = fixT T x w := by
  funext i
  by_cases hi : i ∈ T
  · simp [fixT,hi]
  · simp [fixT,hi,(mem_filter.mp h).2 i hi]

theorem resetSelf {x z : ∀ j, V j} (h : z ∈ off S x)
    (hs : Disjoint S T) : fixT T x z = z := by
  funext i
  unfold fixT
  split
  · exact (agree h hs i ‹_›).symm
  · rfl

theorem co {z w : ∀ j, V j} (h : z ∈ off S w) (hu : Disjoint S U)
    (hk : Disjoint S K) : cond M.joint U K z = cond M.joint U K w :=
  cond_congr _ _ _ (agree h (disjoint_union_right.mpr ⟨hu,hk⟩))

theorem cr (x z : ∀ j, V j) (hu : Disjoint T U) (hk : Disjoint T K) :
    cond M.joint U K (fixT T x z) = cond M.joint U K z :=
  co M (mem_filter.mpr ⟨mem_univ _, fun _ hi => ite_eq_right hi⟩) hu hk

theorem normC (h : Disjoint S K) (x : ∀ j, V j) :
    ∑ z ∈ off S x, cond M.joint S K z = 1 :=
  normal _ h x (positive M _ _)

theorem totalC (hu : Disjoint S U) (hk : Disjoint S K) (x : ∀ j, V j) :
    ∑ z ∈ off S x, cond M.joint S K z * cond M.joint U (S ∪ K) z = cond M.joint U K x :=
  total _ hu hk x fun _ _ => positive M _ _

theorem swapC (S U K : Finset ι) (z : ∀ j, V j) :
    cond M.joint S K z * cond M.joint U (S ∪ K) z =
    cond M.joint U K z * cond M.joint S (U ∪ K) z := by
  rw [obsChain, obsChain, union_comm]

theorem emptyC (K : Finset ι) (z : ∀ j, V j) :
    cond M.joint ∅ K z = 1 := by
  rw [cond, empty_union, div_self (positive M _ _).ne']

theorem nzC (U K : Finset ι) (z : ∀ j, V j) :
    cond M.joint U K z ≠ 0 :=
  div_ne_zero (positive M _ _).ne' (positive M _ _).ne'

theorem sumFixed {f : (∀ i, V i) → ℝ} {x : ∀ i, V i}
    (hs : Disjoint S K) (a : ℝ) (h : ∀ z ∈ off S x, f z = cond M.joint S K z * a) :
    ∑ z ∈ off S x, f z = a := by
  rw [sum_congr rfl h, ← sum_mul, normC M hs, one_mul]

-- Marginalize a conditional evaluated with the original treatment.
theorem sumReset (hs : Disjoint S K) (ht : Disjoint S T) (x w : ∀ j, V j) :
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

theorem totalReset (hu : Disjoint S U) (hk : Disjoint S K)
    (ht : Disjoint S T) (x w : ∀ j, V j) :
    ∑ z ∈ off S w, cond M.joint S K (fixT T x z) *
        cond M.joint U (S ∪ K) (fixT T x z) = cond M.joint U K (fixT T x w) := by
  simp only [swapC M S U K]
  have e := sumReset M (disjoint_union_right.mpr ⟨hu,hk⟩) ht x w
  conv_rhs => rw [← mul_one (cond _ _ _ _), ← e, mul_sum]
  exact sum_congr rfl fun z hz => by rw [co M (resetOff T x hz) hu hk]

-- The copied treatment is part of the summation domain. U gives the
-- additional conditioning variables for the outcome.
def term19 (T Y A B U : Finset ι) (x z : ∀ j, V j) : ℝ :=
  cond M.joint T ∅ z * (cond M.joint B T z *
    (cond M.joint A (T ∪ B) (fixT T x z) * cond M.joint Y (T ∪ U) z))

def flat (T Y A B U : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (T ∪ (A ∪ B)) x, term19 M T Y A B U x z

def mainVal (T Y A B : Finset ι) : (∀ j, V j) → ℝ := flat M T Y A B A

theorem flatten (ht : Disjoint T (A ∪ B)) (Y U : Finset ι) (x : ∀ j, V j) :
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

theorem evalMain (R : Fin 4 → Finset ι) (ht : Disjoint (R 0) (R 2 ∪ R 3))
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

theorem reduceFlat {A' B' : Finset ι}
    (hL : Disjoint L (T ∪ (A ∪ B))) (hu : A' ∪ B' = L ∪ (A ∪ B))
    (x : ∀ j, V j)
    (h : ∀ w, ∑ z ∈ off L w, term19 M T Y A' B' A' x z = term19 M T Y A B A x w) :
    mainVal M T Y A' B' x = mainVal M T Y A B x := by
  unfold mainVal flat
  rw [hu, union_left_comm T L, split_sum hL]
  exact sum_congr rfl fun w _ => h w

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem removeB19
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

theorem removeA19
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

def Proportional (T A B : Finset ι) : Prop :=
  ∀ x w : ∀ j, V j, ∃ r : ℝ, ∀ z ∈ off B w,
    cond M.joint A (T ∪ B) (fixT T x z) = r * cond M.joint A (T ∪ B) z

theorem propEmpty (T B : Finset ι) : Proportional M T ∅ B := by
  intro x w
  exact ⟨1, fun z _ => by rw [emptyC,emptyC,one_mul]⟩

theorem propStep (dc : DoCalculus ι V) (hG : Acyclic G)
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

theorem addControl (htb : Disjoint T B) (hab : Disjoint A B)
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

theorem emptyProp (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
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

theorem viaControl (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (he : Emptied O_2 0 n G R) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (Control.F.bindSets R).eval M.joint x := by
  have hb := hr.disjoint 0 3 (by decide)
  have ht := disjoint_union_right.mpr ⟨hr.disjoint 0 2 (by decide),hb⟩
  rw [evalMain M R ht, evalNested, nested, flatten M ht]
  exact addControl M hb (hr.disjoint 2 3 (by decide)) (hr.disjoint 1 3 (by decide))
    (emptyProp dc hG hr he M) x

theorem viaSimple (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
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

theorem blocked {t y : ι} (hya : Disjoint {y} A)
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

theorem sepEmpty (G : Graph ι) (T B : Finset ι) : DSep G ∅ T B := by
  constructor
  · apply disjoint_left.mpr
    intro i hi
    exact (reach_ind (P := fun _ => False) (fun _ h => (notMem_empty _ h).elim)
      (fun _ _ h _ _ => h) hi).elim
  · simp [DSepDir]

theorem asNested (ht : Disjoint T (A ∪ B)) (hy : Disjoint Y B)
    (hab : Disjoint A B) (h : Proportional M T A B) (x : ∀ j, V j) :
    mainVal M T Y A B x = nested M T Y A B x := by
  rw [nested, flatten M ht,addControl M (disjoint_union_right.mp ht).2 hab hy h]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem nullCase {t y : ι}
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
theorem withoutB {t y : ι}
    (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (hd : DSep G B {t} ∅ ∨ DSep G A B {t})
    (x : ∀ j, V j) : mainVal M {t} {y} A B x = nested M {t} {y} A ∅ x := by
  have e := removeB19 M dc hG htb.symm hyb.symm hab.symm (disjoint_empty_right _)
    hta (by simp) (by simp) (by rw [union_empty]; exact hd.elim (fun h => Or.inr h.symm) Or.inl) x
  rw [union_empty] at e
  rw [e, mainVal, ← flatten M (by simpa using hta : Disjoint {t} (A ∪ ∅))]
  simp only [nested, union_empty]

theorem adjustCase {t y : ι}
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

theorem criterion19 (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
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
theorem removeOne (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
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

/- Joint removal. L and Z will be the pieces of A and B that leave
together. Starting with L empty, restore one variable E at a time.
The two alternatives in OJ determine which conditional of E to use
in the average over E. -/

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B L U K S : Finset ι}
variable {E Z : Finset ι}

-- Conditional independence in the observational law.
def Ignores (U S K : Finset ι) : Prop :=
  ∀ z, cond M.joint U (S ∪ K) z = cond M.joint U K z

theorem flipCI (h : Ignores M U S K) : Ignores M S U K := by
  intro z
  apply mul_left_cancel₀ (nzC M U K z)
  rw [swapC, h, mul_comm]

-- If U ignores S and then E, conditioning on E preserves the first independence.
theorem extendCI (hsu : Disjoint S U) (hse : Disjoint S E) (hsk : Disjoint S K)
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

theorem weakCI (dc : DoCalculus ι V) (hG : Acyclic G)
    (hus : Disjoint U S) (huk : Disjoint U K) (hsk : Disjoint S K)
    (hue : Disjoint U E) (hse : Disjoint S E) (hd : DSep G U (S ∪ E) K) :
    Ignores M U S (E ∪ K) := by
  apply observe dc hG M hus (disjoint_union_right.mpr ⟨hue,huk⟩)
    (disjoint_union_right.mpr ⟨hse,hsk⟩)
  exact dsep_restrict (fun _ => Subset.rfl) Subset.rfl subset_union_left subset_union_right
    (by simp only [union_assoc]; exact Subset.rfl) hd

theorem firstCI (dc : DoCalculus ι V) (hG : Acyclic G)
    (hus : Disjoint U S) (huk : Disjoint U K) (hsk : Disjoint S K)
    (hd : DSep G U (S ∪ E) K) : Ignores M U S K := by
  apply observe dc hG M hus huk hsk
  exact dsep_restrict (fun _ => Subset.rfl) Subset.rfl subset_union_left Subset.rfl
    (union_subset_union (union_subset_union Subset.rfl subset_union_left) Subset.rfl) hd

-- In the following update, Z denotes the departing part of B.
-- K is all of T and the current mediator variables.
def UpdateLaw (T Y B Z E K : Finset ι) (x : ∀ j, V j) : Prop :=
  Ignores M Z B (E ∪ K) ∧
  ∃ g : (∀ j, V j) → ℝ,
    (∀ (L : Finset ι), Disjoint L (B ∪ (E ∪ K)) →
      ∀ w, ∀ z ∈ off L w, g z = g w) ∧
    (∀ z, cond M.joint Z K z * cond M.joint E (Z ∪ (B ∪ K)) (fixT T x z) =
       g z * cond M.joint Z (E ∪ K) z) ∧
    (∀ w, ∑ z ∈ off E w, g z * cond M.joint Y (E ∪ K) z = cond M.joint Y K w)

theorem updateI
    (dc : DoCalculus ι V) (hG : Acyclic G)
    (het : Disjoint E T) (hey : Disjoint E Y) (heb : Disjoint E B)
    (hez : Disjoint E Z) (heu : Disjoint E U)
    (htz : Disjoint T Z) (hzu : Disjoint Z U) (htu : Disjoint T U) (hbz : Disjoint B Z)
    (hbt : Disjoint B T) (hbu : Disjoint B U)
    (h : Ignores M Z B (T ∪ U))
    (hd : DSep G E (B ∪ T) (Z ∪ U)) (x : ∀ j, V j) :
    UpdateLaw M T Y B Z E (T ∪ U) x := by
  have hezu := disjoint_union_right.mpr ⟨hez,heu⟩
  have htzu := disjoint_union_right.mpr ⟨htz,htu⟩
  have hbzu := disjoint_union_right.mpr ⟨hbz,hbu⟩
  have hi := weakCI M dc hG heb hezu hbzu het hbt hd
  rw [union_left_comm T Z U] at hi
  have hc := extendCI M hbz.symm hez.symm (disjoint_union_right.mpr ⟨htz.symm,hzu⟩) (flipCI M h) (flipCI M hi)
  refine ⟨flipCI M hc.1, cond M.joint E (T ∪ U), ?_, ?_,
    totalC M hey (disjoint_union_right.mpr ⟨het,heu⟩)⟩
  · intro L hl w z hz
    obtain ⟨he,hk⟩ := disjoint_union_right.mp (disjoint_union_right.mp hl).2
    exact co M hz he hk
  · intro z
    have hfull := observe dc hG M (disjoint_union_right.mpr ⟨heb,het⟩) hezu
      (disjoint_union_left.mpr ⟨hbzu,htzu⟩) hd
    have t := firstCI M dc hG het hezu htzu (E := B)
      (by rw [union_comm T B]; exact hd)
    rw [show Z ∪ (B ∪ (T ∪ U)) = (B ∪ T) ∪ (Z ∪ U) by
      rw [union_assoc B T,union_left_comm T Z,union_left_comm Z B],
      hfull,cr M x z het.symm htzu,swapC M E Z]
    rw [union_left_comm Z T U,t]

theorem updateII
    (dc : DoCalculus ι V) (hG : Acyclic G)
    (het : Disjoint E T) (hey : Disjoint E Y) (heb : Disjoint E B)
    (hez : Disjoint E Z) (hek : Disjoint E K) (hyk : Disjoint Y K)
    (hzb : Disjoint Z B) (hzk : Disjoint Z K) (hbk : Disjoint B K)
    (h : Ignores M Z B K)
    (hd : DSep G E Z (B ∪ K)) (hy : DSep G E Y K) (x : ∀ j, V j) :
    UpdateLaw M T Y B Z E K x := by
  have ebk := disjoint_union_right.mpr ⟨heb,hek⟩
  have zbk := disjoint_union_right.mpr ⟨hzb,hzk⟩
  have hc := extendCI M hzb.symm heb.symm hbk h (observe dc hG M hez.symm zbk ebk hd.symm)
  refine ⟨hc.1,fun z => cond M.joint E (B ∪ K) (fixT T x z),?_,?_,?_⟩
  · intro L hl w z hz
    obtain ⟨hb,he⟩ := disjoint_union_right.mp hl
    exact co M (resetOff T x hz) (disjoint_union_right.mp he).1
      (disjoint_union_right.mpr ⟨hb,(disjoint_union_right.mp he).2⟩)
  · intro z
    rw [observe dc hG M hez ebk zbk hd, hc.2, mul_comm]
  · intro w
    have hn := sumReset M ebk het x w
    conv_rhs => rw [← one_mul (cond _ _ _ _), ← hn, sum_mul]
    refine sum_congr rfl fun z hz => ?_
    rw [observe dc hG M hey.symm hyk hek hy.symm,co M hz hey hek]
end

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B L U K S : Finset ι}
variable {E Z : Finset ι}

-- The part already built back into the mediator is L.  The conditional
-- law of Z factors out of the joint weight.  The remaining weight f
-- averages the outcome down to the smaller formula.
def Combined (T Y A B L Z : Finset ι) (x : ∀ j, V j) : Prop :=
  Ignores M Z B (T ∪ (L ∪ A)) ∧
  ∃ f : (∀ j, V j) → ℝ,
    (∀ (S : Finset ι), Disjoint S (B ∪ (T ∪ (L ∪ A))) →
      ∀ w, ∀ z ∈ off S w, f z = f w) ∧
    (∀ z, cond M.joint (Z ∪ B) T z *
        cond M.joint (L ∪ A) (T ∪ (Z ∪ B)) (fixT T x z) =
        f z * cond M.joint Z (T ∪ (L ∪ A)) z) ∧
    (∀ w, ∑ z ∈ off L w, f z * cond M.joint Y (T ∪ (L ∪ A)) z =
        cond M.joint B T w *
          (cond M.joint A (T ∪ B) (fixT T x w) * cond M.joint Y (T ∪ A) w))

theorem startCombined (dc : DoCalculus ι V) (hG : Acyclic G)
    (hza : Disjoint Z A) (hzb : Disjoint Z B) (hzt : Disjoint Z T)
    (hat : Disjoint A T) (hbt : Disjoint B T) (hab : Disjoint A B)
    (hd : DSep G Z (A ∪ B) T) (Y : Finset ι) (x : ∀ j, V j) :
    Combined M T Y A B ∅ Z x := by
  have hd' : DSep G Z (B ∪ A) T := by rw [union_comm]; exact hd
  have ez := weakCI M dc hG hzb hzt hbt hza hab.symm hd'
  have ea := flipCI M (weakCI M dc hG hza hzt hat hzb hab hd)
  have ea' := firstCI M dc hG hza hzt hat hd
  have eb' := firstCI M dc hG hzb hzt hbt hd'
  unfold Combined
  simp only [empty_union,off_empty,sum_singleton]
  refine ⟨by rw [union_comm T A]; exact ez,
    fun z => cond M.joint B T z * cond M.joint A (T ∪ B) (fixT T x z), ?_, ?_, ?_⟩
  · intro S hs w z hz
    simp only [disjoint_union_right] at hs
    dsimp only
    rw [co M hz hs.1 hs.2.1,
      co M (resetOff T x hz) hs.2.2 (disjoint_union_right.mpr ⟨hs.2.1,hs.1⟩)]
  · intro z
    rw [← obsChain M B Z, eb', union_left_comm T Z B,
      union_comm T B, ea, union_comm T A, ea']
    ring
  · intro w
    rw [mul_assoc]

theorem stepCombined (x : ∀ j, V j)
    (he : Disjoint E (B ∪ (T ∪ (L ∪ A))))
    (h : Combined M T Y A B L Z x) (u : UpdateLaw M T Y B Z E (T ∪ (L ∪ A)) x) :
    Combined M T Y A B (E ∪ L) Z x := by
  obtain ⟨_,f,hf,hw,hs⟩ := h
  obtain ⟨hi,g,hg,hm,ha⟩ := u
  unfold Combined
  rw [union_assoc E L A,union_left_comm T E]
  refine ⟨hi,fun z => f z * g z,?_,?_,?_⟩
  · intro S hS w z hz
    have sub : B ∪ (T ∪ (L ∪ A)) ⊆ B ∪ (E ∪ (T ∪ (L ∪ A))) :=
      union_subset_union Subset.rfl subset_union_right
    dsimp only
    rw [hf S (disjoint_of_subset_right sub hS) w z hz, hg S hS w z hz]
  · intro z
    have perm : (L ∪ A) ∪ (T ∪ (Z ∪ B)) = Z ∪ (B ∪ (T ∪ (L ∪ A))) := by
      rw [union_comm (L ∪ A),union_assoc T,union_assoc Z,union_left_comm T Z,union_left_comm T B]
    rw [← obsChain M (L ∪ A) E,perm,← mul_assoc,hw,mul_assoc,hm,← mul_assoc]
  · intro w
    have hel : Disjoint E L :=
      (disjoint_union_right.mp (disjoint_union_right.mp (disjoint_union_right.mp he).2).2).1
    rw [split_sum hel,← hs w]
    refine sum_congr rfl fun v _ => ?_
    rw [← ha v,mul_sum]
    refine sum_congr rfl fun z hz => ?_
    dsimp only
    rw [hf E he v z hz,mul_assoc]

theorem reduceCombined (x : ∀ j, V j)
    (hl : Disjoint L (T ∪ (A ∪ B))) (hz : Disjoint Z (T ∪ (L ∪ A)))
    (hzb : Disjoint Z B) (hzy : Disjoint Z Y) (h : Combined M T Y A B L Z x) :
    mainVal M T Y (L ∪ A) (Z ∪ B) x = mainVal M T Y A B x := by
  obtain ⟨_,f,hf,hw,hs⟩ := h
  have hzt := (disjoint_union_right.mp hz).1
  obtain ⟨hzl,hza⟩ := disjoint_union_right.mp (disjoint_union_right.mp hz).2
  refine reduceFlat M (L := Z ∪ L) (disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨hzt,disjoint_union_right.mpr ⟨hza,hzb⟩⟩,hl⟩) ?_ x ?_
  · rw [union_left_comm (L ∪ A) Z B,union_assoc L A B,union_assoc Z L]
  intro w
  rw [split_sum hzl, term19, ← hs w,mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have ht := (disjoint_union_right.mp hl).1
  rw [← co M hv ht (by simp)]
  refine sumFixed M hz _ fun z hzv => ?_
  rw [term19, co M hzv hzt (by simp),co M hzv hzy hz, ← mul_assoc (cond M.joint (Z ∪ B) T z),
    hw,hf Z (disjoint_union_right.mpr ⟨hzb,hz⟩) v z hzv]
  ring
end

section JointBindings
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

def Apart {k : ℕ} (R : Fin k → Finset (Fin n)) : Prop :=
  ∀ i j, i ≠ j → Disjoint (R i) (R j)

theorem apartShrink {k : ℕ} {R : Fin k → Finset (Fin n)} (h : Apart R)
    (i : Fin k) (S : Finset (Fin n)) : Apart (Function.update R i (R i \ S)) := by
  have sub (j : Fin k) : Function.update R i (R i \ S) j ⊆ R j := by
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact sdiff_subset
    · rw [Function.update_of_ne hj]
  exact fun j k hjk => (h j k hjk).mono (sub j) (sub k)

theorem apartIso {k : ℕ} {R : Fin (k+2) → Finset (Fin n)} (h : Apart R)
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

theorem stepOJ {R : Fin 6 → Finset (Fin n)}
    (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (M : Model G V) (x : ∀ j, V j) (hr : Apart R)
    (v : Fin n) (hv : v ∈ R 4)
    (hd : OJ.HoldsSets G (isolateRole R 2 v))
    (ih : Combined M (R 0) (R 1) (R 2) (R 3) (R 4 \ {v}) (R 5) x) :
    Combined M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) x := by
  have sv := singleton_subset_iff.mpr hv
  let U := (R 4 \ {v}) ∪ R 2
  have hu (j : Fin 6) (h4 : j ≠ 4) (h2 : j ≠ 2) : Disjoint (R j) U :=
    disjoint_union_right.mpr ⟨disjoint_of_subset_right sdiff_subset (hr _ _ h4), hr _ _ h2⟩
  have heu : Disjoint {v} U := disjoint_union_right.mpr
    ⟨disjoint_sdiff,disjoint_of_subset_left sv (hr _ _ (by decide))⟩
  have he (j : Fin 6) (hj : 4 ≠ j) : Disjoint {v} (R j) :=
    disjoint_of_subset_left sv (hr _ _ hj)
  have het := he 0 (by decide)
  have hey := he 1 (by decide)
  have heb := he 3 (by decide)
  have hez := he 5 (by decide)
  have hek := disjoint_union_right.mpr ⟨het,heu⟩
  have hk (j : Fin 6) (h0 : j ≠ 0) (h4 : j ≠ 4) (h2 : j ≠ 2) :
      Disjoint (R j) (R 0 ∪ U) := disjoint_union_right.mpr ⟨hr _ _ h0,hu j h4 h2⟩
  refine Eq.mp (congrArg (fun S => Combined M (R 0) (R 1) (R 2) (R 3) S (R 5) x)
    (union_sdiff_of_subset sv)) (stepCombined M x (disjoint_union_right.mpr ⟨heb,hek⟩) ih ?_)
  simp only [OJ, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
  change DSep G {v} (R 3 ∪ R 0) (R 2 ∪ (R 5 ∪ (R 4 \ {v}))) ∨
    DSep G {v} (R 5) (R 2 ∪ (R 3 ∪ (R 0 ∪ (R 4 \ {v})))) ∧
    DSep G {v} (R 1) (R 2 ∪ (R 0 ∪ (R 4 \ {v}))) at hd
  rcases hd with h|⟨hd,hy⟩
  · rw [union_left_comm (R 2) (R 5),union_comm (R 2) (R 4 \ {v})] at h
    exact updateI M dc hG het hey heb hez heu (hr _ _ (by decide))
      (hu 5 (by decide) (by decide)) (hu 0 (by decide) (by decide))
      (hr _ _ (by decide)) (hr _ _ (by decide)) (hu 3 (by decide) (by decide)) ih.1 h x
  · rw [union_left_comm (R 2) (R 3)] at hd
    rw [union_left_comm (R 2) (R 0),union_comm (R 2) (R 4 \ {v})] at hd hy
    exact updateII M dc hG het hey heb hez hek (hk 1 (by decide) (by decide) (by decide))
      (hr _ _ (by decide)) (hk 5 (by decide) (by decide) (by decide))
      (hk 3 (by decide) (by decide) (by decide)) ih.1 hd hy x

theorem buildCombined {R : Fin 6 → Finset (Fin n)}
    (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (M : Model G V) (x : ∀ j, V j) (hr : Apart R)
    (hw : DSep G (R 5) (R 2 ∪ R 3) (R 0)) (he : Emptied OJ 2 n G R) :
    Combined M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) x := by
  induction he with
  | done R h =>
    change R 4 = ∅ at h
    rw [h]
    exact startCombined M dc hG (hr 5 2 (by decide)) (hr 5 3 (by decide)) (hr 5 0 (by decide))
      (hr 2 0 (by decide)) (hr 3 0 (by decide)) (hr 2 3 (by decide)) hw (R 1) x
  | step R v hv hd _ ih =>
    exact stepOJ dc hG M x hr v hv hd (ih (apartShrink hr 4 {v}) hw)
end JointBindings

section JointStep
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n} {S Z : Finset (Fin n)}

theorem jointValue {Q : Fin 6 → Finset (Fin n)}
    (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (M : Model G V) (x : ∀ j, V j) (hr : Apart Q)
    (hw : WJ.HoldsSets G Q) (he : Emptied OJ 2 n G Q) :
    mainVal M (Q 0) (Q 1) (Q 4 ∪ Q 2) (Q 5 ∪ Q 3) x =
      mainVal M (Q 0) (Q 1) (Q 2) (Q 3) x := by
  simp only [WJ, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  exact reduceCombined M x
    (disjoint_union_right.mpr ⟨hr 4 0 (by decide),
      disjoint_union_right.mpr ⟨hr 4 2 (by decide),hr 4 3 (by decide)⟩⟩)
    (disjoint_union_right.mpr ⟨hr 5 0 (by decide),
      disjoint_union_right.mpr ⟨hr 5 4 (by decide),hr 5 2 (by decide)⟩⟩)
    (hr 5 3 (by decide)) (hr 5 1 (by decide)) (buildCombined dc hG M x hr hw he)

def smaller (R : Fin 4 → Finset (Fin n)) (S Z : Finset (Fin n)) :
    Fin 4 → Finset (Fin n) :=
  fun l => isolateTwo R 0 1 S Z l.castSucc.castSucc

theorem jointApart (hr : Binding R t y) (hs : S ⊆ R 2) (hz : Z ⊆ R 3) :
    Apart (isolateTwo R 0 1 S Z) :=
  apartIso (i := (1 : Fin 2).castSucc) (apartIso (i := 0) (R := R) hr.disjoint hs) hz

theorem jointBinding (hr : Binding R t y) (hs : S ⊆ R 2) (hz : Z ⊆ R 3) :
    Binding (smaller R S Z) t y := by
  refine ⟨hr.treatment,hr.outcome,?_⟩
  intro i j hij
  exact jointApart hr hs hz i.castSucc.castSucc j.castSucc.castSucc
    (fun h => hij (Fin.ext (congrArg (fun k : Fin 6 => k.val) h)))

theorem removeJoint (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (hs : S ⊆ R 2) (hz : Z ⊆ R 3)
    (hw : WJ.HoldsSets G (isolateTwo R 0 1 S Z))
    (he : Emptied OJ 2 n G (isolateTwo R 0 1 S Z))
    (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (smaller R S Z)).eval M.joint x := by
  have hr' := jointBinding hr hs hz
  rw [evalMain M R (disjoint_union_right.mpr ⟨hr.disjoint 0 2 (by decide),hr.disjoint 0 3 (by decide)⟩),
    evalMain M _ (disjoint_union_right.mpr ⟨hr'.disjoint 0 2 (by decide),hr'.disjoint 0 3 (by decide)⟩)]
  have e := jointValue dc hG M x (jointApart hr hs hz) hw he
  change mainVal M (R 0) (R 1) (S ∪ (R 2 \ S)) (Z ∪ (R 3 \ Z)) x =
    mainVal M (R 0) (R 1) (R 2 \ S) (R 3 \ Z) x at e
  rw [union_sdiff_of_subset hs,union_sdiff_of_subset hz] at e
  exact e

end JointStep

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hr hc card M x
  unfold H at hc
  induction hc with
  | base R h =>
    rcases h with hc | ⟨hw,h1⟩ | ⟨_,he,h2⟩
    · exact criterion19 (dc n card) hG hr hc M x
    · rw [sameRoles] at h1
      exact (viaSimple (dc n card) hG hr hw M x).trans
        (Simple.sufficient dc n G hG R t y hr h1 card M x)
    · rw [sameRoles] at h2
      exact (viaControl (dc n card) hG hr he M x).trans
        (Control.sufficient dc n G hG R t y hr h2 card M x)
  | step R i v hv hd _ ih =>
    exact (removeOne (dc n card) hG hr i v hv hd M x).trans
      (ih (removeBinding hr i v))
  | joint R S Z hs hz hw he _ ih =>
    exact (removeJoint (dc n card) hG hr hs hz hw he M x).trans
      (ih (jointBinding hr hs hz))

end Aux19

set_option maxHeartbeats 2000000

open Aux19.Control

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B L K : Finset ι}

def term49 (T Y A B : Finset ι) (x z : ∀ j, V j) : ℝ :=
  cond M.joint A (T ∪ B) (Aux19.fixT T x z) *
    (cond M.joint B ∅ z * (cond M.joint T (A ∪ B) z * cond M.joint Y (T ∪ A) z))

def val49 (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (T ∪ (A ∪ B)) x, term49 M T Y A B x z

theorem eval49 (R : Fin 4 → Finset ι)
    (ht : Disjoint (R 0) (R 2 ∪ R 3)) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = val49 M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, ← off.eq_def]
  rw [val49, split_sum ht]
  refine sum_congr rfl fun w hw => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [term49, Aux19.resetEq (R 0) x hz, Aux19.resetSelf hw ht.symm,
    Aux19.co M hz (disjoint_union_right.mp ht).2 (by simp)]

theorem reduce49 {A' B' : Finset ι}
    (hL : Disjoint L (T ∪ (A ∪ B))) (hu : A' ∪ B' = L ∪ (A ∪ B))
    (x : ∀ j, V j)
    (h : ∀ w, ∑ z ∈ off L w, term49 M T Y A' B' x z = term49 M T Y A B x w) :
    val49 M T Y A' B' x = val49 M T Y A B x := by
  unfold val49
  rw [hu, union_left_comm T L, split_sum hL]
  exact sum_congr rfl fun w _ => h w

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem removeA49
    (hlt : Disjoint L T) (hly : Disjoint L Y) (hla : Disjoint L A) (hlb : Disjoint L B)
    (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hyt : Disjoint Y T) (hya : Disjoint Y A)
    (hd : (DSep G B L (T ∪ A) ∧ DSep G T L (A ∪ B)) ∨
      (DSep G T L (A ∪ B) ∧ DSep G Y L (T ∪ A))) (x : ∀ j, V j) :
    val49 M T Y (L ∪ A) B x = val49 M T Y A B x := by
  have hlab := disjoint_union_right.mpr ⟨hla,hlb⟩
  have hlta := disjoint_union_right.mpr ⟨hlt,hla⟩
  have hltab := disjoint_union_right.mpr ⟨hlt,hlab⟩
  have ht : DSep G T L (A ∪ B) := hd.elim And.right And.left
  have first (z : ∀ j, V j) :
      cond M.joint L (A ∪ (T ∪ B)) (Aux19.fixT T x z) = cond M.joint L (A ∪ B) z := by
    rw [union_left_comm A T B, observe dc hG M hlt hlab
      (disjoint_union_right.mpr ⟨hta,htb⟩) ht.symm,
      Aux19.cr M x z hlt.symm (disjoint_union_right.mpr ⟨hta,htb⟩)]
  have inner (w : ∀ j, V j) :
      ∑ z ∈ off L w, cond M.joint L (A ∪ (T ∪ B)) (Aux19.fixT T x z) *
        (cond M.joint T ((L ∪ A) ∪ B) z * cond M.joint Y (T ∪ (L ∪ A)) z) =
      cond M.joint T (A ∪ B) w * cond M.joint Y (T ∪ A) w := by
    simp only [first, union_assoc L A B, union_left_comm T L A]
    rcases hd with ⟨hb,_⟩ | ⟨_,hy⟩
    · have e (z : ∀ j, V j) :
          cond M.joint L (A ∪ B) z * (cond M.joint T (L ∪ (A ∪ B)) z *
            cond M.joint Y (L ∪ (T ∪ A)) z) =
          cond M.joint T (A ∪ B) z * (cond M.joint L (T ∪ A) z *
            cond M.joint Y (L ∪ (T ∪ A)) z) := by
        rw [← mul_assoc, Aux19.swapC M L T,
          show T ∪ (A ∪ B) = B ∪ (T ∪ A) by ac_rfl, observe dc hG M hlb hlta
            (disjoint_union_right.mpr ⟨htb.symm,hab.symm⟩) hb.symm, mul_assoc]
      simp only [e]
      calc
        _ = cond M.joint T (A ∪ B) w *
            ∑ z ∈ off L w, cond M.joint L (T ∪ A) z * cond M.joint Y (L ∪ (T ∪ A)) z := by
          rw [mul_sum]
          exact sum_congr rfl fun z hz => by rw [Aux19.co M hz hlt hlab]
        _ = _ := by rw [Aux19.totalC M hly hlta]
    · simp only [observe dc hG M hly.symm (disjoint_union_right.mpr ⟨hyt,hya⟩) hlta hy]
      calc
        _ = (∑ z ∈ off L w, cond M.joint L (A ∪ B) z *
            cond M.joint T (L ∪ (A ∪ B)) z) * cond M.joint Y (T ∪ A) w := by
          rw [sum_mul]
          exact sum_congr rfl fun z hz => by rw [Aux19.co M hz hly hlta]; ring
        _ = _ := by rw [Aux19.totalC M hlt hlab]
  refine reduce49 M hltab (union_assoc L A B) x ?_
  intro w
  unfold term49
  simp only [← obsChain M A L (T ∪ B)]
  calc
    _ = cond M.joint A (T ∪ B) (Aux19.fixT T x w) * (cond M.joint B ∅ w *
        ∑ z ∈ off L w, cond M.joint L (A ∪ (T ∪ B)) (Aux19.fixT T x z) *
          (cond M.joint T ((L ∪ A) ∪ B) z * cond M.joint Y (T ∪ (L ∪ A)) z)) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun z hz => ?_
      rw [Aux19.co M (Aux19.resetOff T x hz) hla
        (disjoint_union_right.mpr ⟨hlt,hlb⟩), Aux19.co M hz hlb (by simp)]
      ring
    _ = _ := by rw [inner]

theorem removeB49
    (hlt : Disjoint L T) (hly : Disjoint L Y) (hla : Disjoint L A) (hlb : Disjoint L B)
    (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hd : (DSep G A L B ∧ DSep G A L (T ∪ B)) ∨
      (DSep G A L (T ∪ B) ∧ DSep G T L (A ∪ B)) ∨
      (DSep G T L (A ∪ B) ∧ DSep G T L B)) (x : ∀ j, V j) :
    val49 M T Y A (L ∪ B) x = val49 M T Y A B x := by
  have hlab := disjoint_union_right.mpr ⟨hla,hlb⟩
  have hltb := disjoint_union_right.mpr ⟨hlt,hlb⟩
  have inner (w : ∀ j, V j) :
      ∑ z ∈ off L w, cond M.joint L B z *
        (cond M.joint A (L ∪ (T ∪ B)) (Aux19.fixT T x z) *
          cond M.joint T (L ∪ (A ∪ B)) z) =
      cond M.joint A (T ∪ B) (Aux19.fixT T x w) * cond M.joint T (A ∪ B) w := by
    rcases hd with ⟨ha,ha'⟩ | ⟨ha,ht⟩ | ⟨ht,ht'⟩
    · simp only [observe dc hG M hla.symm (disjoint_union_right.mpr ⟨hta.symm,hab⟩) hltb ha']
      calc
        _ = cond M.joint A (T ∪ B) (Aux19.fixT T x w) *
            ∑ z ∈ off L w, cond M.joint L (A ∪ B) z * cond M.joint T (L ∪ (A ∪ B)) z := by
          rw [mul_sum]
          refine sum_congr rfl fun z hz => ?_
          rw [Aux19.co M (Aux19.resetOff T x hz) hla hltb,
            observe dc hG M hla hlb hab ha.symm]
          ring
        _ = _ := by rw [Aux19.totalC M hlt hlab]
    · simp only [observe dc hG M hla.symm (disjoint_union_right.mpr ⟨hta.symm,hab⟩) hltb ha,
        observe dc hG M hlt.symm (disjoint_union_right.mpr ⟨hta,htb⟩) hlab ht]
      refine Aux19.sumFixed M hlb _ fun z hz => ?_
      rw [Aux19.co M (Aux19.resetOff T x hz) hla hltb, Aux19.co M hz hlt hlab]
    · simp only [observe dc hG M hlt.symm (disjoint_union_right.mpr ⟨hta,htb⟩) hlab ht]
      calc
        _ = (∑ z ∈ off L w, cond M.joint L (T ∪ B) (Aux19.fixT T x z) *
              cond M.joint A (L ∪ (T ∪ B)) (Aux19.fixT T x z)) * cond M.joint T (A ∪ B) w := by
          rw [sum_mul]
          refine sum_congr rfl fun z hz => ?_
          rw [Aux19.co M hz hlt hlab, observe dc hG M hlt hlb htb ht'.symm,
            Aux19.cr M x z hlt.symm htb]
          ring
        _ = _ := by rw [Aux19.totalReset M hla hltb hlt]
  refine reduce49 M (disjoint_union_right.mpr ⟨hlt,hlab⟩) (union_left_comm A L B) x ?_
  intro w
  unfold term49
  simp only [← obsChain M B L ∅, union_empty, union_left_comm T L B, union_left_comm A L B]
  calc
    _ = cond M.joint B ∅ w * ((∑ z ∈ off L w, cond M.joint L B z *
        (cond M.joint A (L ∪ (T ∪ B)) (Aux19.fixT T x z) *
          cond M.joint T (L ∪ (A ∪ B)) z)) * cond M.joint Y (T ∪ A) w) := by
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun z hz => ?_
      rw [Aux19.co M hz hlb (by simp), Aux19.co M hz hly
        (disjoint_union_right.mpr ⟨hlt,hla⟩)]
      ring
    _ = _ := by rw [inner]; ring
end

theorem sepWeak {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {X S E K : Finset ι} (h : DSep G X (S ∪ E) K) :
    DSep G X S (E ∪ K) := by
  exact dsep_restrict (fun _ => Subset.rfl) Subset.rfl subset_union_left subset_union_right
    (by simp only [union_assoc]; exact Subset.rfl) h

theorem sepPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {X S E K : Finset ι} (h : DSep G X (S ∪ E) K) :
    DSep G X S K := by
  exact dsep_restrict (fun _ => Subset.rfl) Subset.rfl subset_union_left Subset.rfl
    (union_subset_union (union_subset_union Subset.rfl subset_union_left) Subset.rfl) h

section Bind49
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem viaSimple49 (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (hw : W_1.HoldsSets G R) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (Aux19.Simple.F.bindSets R).eval M.joint x := by
  have ht := hr.disjoint 0 2 (by decide)
  have hb := hr.disjoint 0 3 (by decide)
  have hty := hr.disjoint 0 1 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  have hy := hr.disjoint 1 2 (by decide)
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  simp only [F, Aux19.Simple.F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, ← off.eq_def]
  refine sum_congr rfl fun w _ => ?_
  congr 1
  congr 1
  rcases hw with hw | hw
  · simp only [union_comm (R 2) (R 3), observe dc hG M hb ht hab.symm hw]
    simpa only [union_comm (R 0) (R 2)] using Aux19.totalC M hty ht w
  · refine Aux19.sumFixed M (disjoint_union_right.mpr ⟨ht,hb⟩) _ fun z hz => ?_
    rw [observe dc hG M hty.symm hy ht hw, Aux19.co M hz hty ht]

theorem viaControl49 (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (hw : W_2.HoldsSets G R) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (Aux19.Control.F7.bindSets R).eval M.joint x := by
  have ht := hr.disjoint 0 2 (by decide)
  have hb := hr.disjoint 0 3 (by decide)
  have hty := hr.disjoint 0 1 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  have hy := disjoint_union_right.mpr ⟨hr.disjoint 1 2 (by decide),hr.disjoint 1 3 (by decide)⟩
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  have e := observe dc hG M (hr.disjoint 1 3 (by decide))
    (disjoint_union_right.mpr ⟨hr.disjoint 1 2 (by decide),hty.symm⟩)
    (disjoint_union_right.mpr ⟨hab.symm,hb.symm⟩) hw
  simp only [F, Aux19.Control.F7, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, ← off.eq_def]
  refine sum_congr rfl fun w _ => ?_
  congr 1
  congr 1
  rw [← Aux19.totalC M hty (disjoint_union_right.mpr ⟨ht,hb⟩) w]
  refine sum_congr rfl fun z _ => ?_
  rw [show R 0 ∪ (R 2 ∪ R 3) = R 3 ∪ (R 2 ∪ R 0) by ac_rfl, e,
    union_comm (R 2) (R 0)]

theorem via19 (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (hw : W_3.HoldsSets G R) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (Aux19.F.bindSets R).eval M.joint x := by
  simp only [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  simp only [F, Aux19.F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob,
    observe dc hG M (hr.disjoint 0 2 (by decide)) (hr.disjoint 0 3 (by decide))
      (hr.disjoint 2 3 (by decide)) hw]

theorem base49 (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (hc : C.HoldsSets G R) (M : Model G V) (x : ∀ j, V j) :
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
  have simple (hw : DSep G {t} (R 3) (R 2) ∨ DSep G {y} {t} (R 2)) :
      (F.bindSets R).eval M.joint x = Aux19.Simple.mix M {t} {y} (R 2) (R 3) x := by
    rw [viaSimple49 dc hG hr (by
      simpa only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
        under_empty, hr.treatment, hr.outcome] using hw) M x,
      Aux19.Simple.eval_mix, hr.treatment, hr.outcome]
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty, hr.treatment, hr.outcome, mem_singleton, exists_eq_left] at hc
  rcases hc with ⟨hn,hs⟩ | ⟨hy,hs⟩
  · rcases hs with ht | hy | ⟨hy,ht⟩
    · have hw : W_3.HoldsSets G R := by
        simpa only [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
          List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
          under_empty, hr.treatment] using ht
      rw [via19 dc hG hr hw M x, Aux19.evalMain M R
        (disjoint_union_right.mpr ⟨hr.disjoint 0 2 (by decide),hr.disjoint 0 3 (by decide)⟩),
        hr.treatment,hr.outcome]
      exact Aux19.nullCase M dc hG hty hta htb hya hyb hab hn (.inl ht) x
    · have hy' : DSep G {y} {t} (R 2) := by
        simpa only [union_empty] using sepWeak (X := ({y} : Finset (Fin n)))
          (S := ({t} : Finset (Fin n))) (E := R 2) (K := ∅)
          (by simpa only [union_comm (R 2) {t}] using hy)
      rw [simple (.inr hy')]
      exact Aux19.Simple.base_cases M dc hG hty hta.symm htb.symm hya.symm hyb.symm hab
        (.inl ⟨hn,(sepPart hy).symm⟩) x
    · rw [simple (.inl ht)]
      exact Aux19.Simple.base_cases M dc hG hty hta.symm htb.symm hya.symm hyb.symm hab
        (.inl ⟨hn,hy.symm⟩) x
  · rw [simple (.inr hy)]
    rcases hs with ⟨hn,ha⟩ | ⟨hab',ha⟩
    · exact Aux19.adjustCase M dc hG hty hta htb hya hyb hab hy hn ha.symm x
    · rw [M.effect_eq_cond hG]
      refine Aux19.Simple.mix_reduce M hta.symm hya.symm hyb.symm hab ?_ ?_ x
      · intro z
        have e (w : ∀ j, V j) : Aux19.Simple.p M ∅ (R 2) ({t} ∪ R 3) w =
            Aux19.Simple.p M {t} (R 2) ∅ w := by
          rw [union_comm, Aux19.Simple.obs M dc hG hab hta.symm htb.symm hab']
          simpa only [union_empty] using Aux19.Simple.exch M dc hG hta.symm (by simp) (by simp) ha w
        simp only [e]
        calc
          _ = ∑ w ∈ off (R 3) z, Aux19.Simple.p M ∅ (R 3) ∅ w *
              Aux19.Simple.p M {t} (R 2) ∅ z := by
            refine sum_congr rfl fun w hw => ?_
            rw [Aux19.Simple.p_off M hw htb.symm hab.symm (by simp)]
          _ = _ := by rw [← sum_mul, Aux19.Simple.p_one M (by simp), one_mul]
      · intro z
        exact (Aux19.Simple.obs M dc hG hty.symm hya hta hy z).symm.trans
          (Aux19.Simple.exch M dc hG hty.symm hya hta
            (Aux19.Simple.dsep_of_sub (fun _ => sdiff_subset) hy) z)

end Bind49

theorem pairSep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {T B L A : Finset ι} (h : DSep G (T ∪ B) L A) :
    DSep G B L (T ∪ A) ∧ DSep G T L (A ∪ B) := by
  constructor
  · exact (sepWeak (X := L) (S := B) (E := T) (K := A)
      (by simpa only [union_comm T B] using h.symm)).symm
  · simpa only [union_comm B A] using (sepWeak h.symm).symm

section Remove49
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

set_option maxHeartbeats 1000000 in
theorem removeOne49 (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  have hr' := removeBinding hr i v
  rw [eval49 M R (disjoint_union_right.mpr ⟨hr.disjoint 0 2 (by decide),hr.disjoint 0 3 (by decide)⟩),
      eval49 M _ (disjoint_union_right.mpr ⟨hr'.disjoint 0 2 (by decide),hr'.disjoint 0 3 (by decide)⟩)]
  have hyt := hr.disjoint 1 0 (by decide)
  have ht := hr.disjoint 0 2 (by decide)
  have ht' := hr.disjoint 0 3 (by decide)
  have hy := hr.disjoint 1 2 (by decide)
  have hy' := hr.disjoint 1 3 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
  · change v ∈ R 2 at hv
    have hv' := singleton_subset_iff.mpr hv
    change val49 M (R 0) (R 1) (R 2) (R 3) x =
      val49 M (R 0) (R 1) (R 2 \ {v}) (R 3) x
    have e := removeA49 M dc hG (disjoint_of_subset_left hv' ht.symm)
      (disjoint_of_subset_left hv' hy.symm) (disjoint_sdiff (t := R 2))
      (disjoint_of_subset_left hv' hab)
      (disjoint_of_subset_right sdiff_subset ht) ht'
      (disjoint_of_subset_left sdiff_subset hab) hyt (disjoint_of_subset_right sdiff_subset hy)
    refine Eq.trans ?_ (e ?_ x)
    · rw [union_sdiff_of_subset hv']
    · simp only [D, Matrix.cons_val_zero, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] at hd
      rcases hd with h | h | ⟨_,_,h⟩ | ⟨_,_,h,_⟩
      · exact .inl h
      · exact .inr h
      · exact .inl (pairSep h)
      · exact .inl (pairSep h)
  · change v ∈ R 3 at hv
    have hv' := singleton_subset_iff.mpr hv
    change val49 M (R 0) (R 1) (R 2) (R 3) x =
      val49 M (R 0) (R 1) (R 2) (R 3 \ {v}) x
    have e := removeB49 M dc hG (disjoint_of_subset_left hv' ht'.symm)
      (disjoint_of_subset_left hv' hy'.symm) (disjoint_of_subset_left hv' hab.symm)
      (disjoint_sdiff (t := R 3)) ht (disjoint_of_subset_right sdiff_subset ht')
      (disjoint_of_subset_right sdiff_subset hab)
    refine Eq.trans ?_ (e ?_ x)
    · rw [union_sdiff_of_subset hv']
    · simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] at hd
      rcases hd with h | h | h | ⟨_,_,h⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      · refine .inr (.inl ⟨(pairSep h).1, ?_⟩)
        rw [union_comm (R 2) (R 3 \ {v})]
        exact (pairSep h).2
end Remove49

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hr hc card M x
  unfold H at hc
  induction hc with
  | base R h =>
    rcases h with hc | ⟨hw,h1⟩ | ⟨hw,h2⟩ | ⟨hw,h3⟩
    · exact base49 (dc n card) hG hr hc M x
    · rw [Aux19.Control.sameRoles] at h1
      exact (viaSimple49 (dc n card) hG hr hw M x).trans
        (Aux19.Simple.sufficient dc n G hG R t y hr h1 card M x)
    · rw [Aux19.Control.sameRoles] at h2
      exact (viaControl49 (dc n card) hG hr hw M x).trans
        (Aux19.Control.sufficient7 dc n G hG R t y hr h2 card M x)
    · rw [Aux19.Control.sameRoles] at h3
      exact (via19 (dc n card) hG hr hw M x).trans
        (Aux19.sufficient dc n G hG R t y hr h3 card M x)
  | step R i v hv hd _ ih =>
    exact (removeOne49 (dc n card) hG hr i v hv hd M x).trans
      (ih (removeBinding hr i v))

end IdTheory.Discovered.Shape49

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape49.F IdTheory.Discovered.Shape49.H :=
  IdTheory.Discovered.Shape49.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape49.F IdTheory.Discovered.Shape49.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape49.sufficient

#print axioms IdTheory.Discovered.Shape49.sufficient
