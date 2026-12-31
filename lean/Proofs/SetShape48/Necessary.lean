import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetPart
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape48

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(y | a, b) (sum_{t} P(b | a, t) P(t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 1 {2, 3}) (.sum {0} (.mul (.prob 3 {0, 2}) (.prob 0 ∅))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {T} | {} in G) ∨ (({A} ⊥ {Y} | {} in G) ∧ (({T} ⊥ {B} | {A} in G) ∨ ({B} ⊥ {Y} | {A} in G))))) ∨ (({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ¬(T ∈ An(Y) in G[bar A]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [0] []) (.and (.dsep ⟨[], []⟩ [2] [1] []) (.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [3] [1] [2]))))) (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.not (.anc ⟨[2], []⟩ 0 1))))))

/-- When a variable `C` may be removed, from A: ((({B} ⊥ {C} | {T, A} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({B} ⊥ {C} | {T, A} in G) ∧ ({T} ⊥ {C} | {A} in G)) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A} in G) ∧ ({Y, B} ⊥ {C} | {A} in G))); from B: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.and (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [0] [4] [2]))) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1, 3] [4] [2]))))))), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3]))]

/-- A step to Σ_{a} P(a | t) P(y | a): (({B} ⊥ {T} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def W_1 : Crit 4 := (.or (.dsep ⟨[], []⟩ [3] [0] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C_1 : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- Its removals: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D_1 : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]

/-- A step to Σ_{a, b} P(a | t) P(y | a, b, t) [Σ_{t'} P(b | a, t') P(t')]: ({Y} ⊥ {T} | {A, B} in G). -/
def W_2 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({B} ⊥ {T} | {A} in G) ∨ ({B} ⊥ {Y} | {T, A} in G))) ∨ (({T} ⊥ {Y} | {A, B} in G[under T]) ∧ ({T} ⊥ {B} | {} in G[bar A,T]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G[under A]))))). -/
def C_2 : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [3] [0] [2]) (.dsep ⟨[], []⟩ [3] [1] [0, 2]))) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2, 3]) (.and (.dsep ⟨[2, 0], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [3] [0]))))))

/-- Its removals: (({B} ⊥ {C} | {T, A} in G) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))); (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2, 3])) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])))), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ (¬(A ∈ An(C) in G) ∧ ¬(A ∈ An(T) in G)) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {A} | {T, C} in G[bar T; under A]) ∧ ({B} ⊥ {T} | {A, C} in G[bar A,T]) ∧ ({B} ⊥ {A} | {T, C} in G[under A]) ∧ ({Y} ⊥ {T} | {A, B, C} in G[under T])). -/
def W_2_1 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.and (.not (.anc ⟨[], []⟩ 2 4)) (.not (.anc ⟨[], []⟩ 2 0))) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], [2]⟩ [3] [2] [0, 4]) (.and (.dsep ⟨[2, 0], []⟩ [3] [0] [2, 4]) (.and (.dsep ⟨[], [2]⟩ [3] [2] [0, 4]) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3, 4])))))))

/-- Its criterion: true. -/
def C_2_1 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_2_1 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {T} | {A, C} in G[bar T]) ∧ ({Y} ⊥ {T} | {A, B, C} in G[under T])). -/
def W_2_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], []⟩ [3] [0] [2, 4]) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3, 4]))))

/-- Its criterion: true. -/
def C_2_2 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_2_2 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to Σ_{a, b} P(a | t) P(y | a, b, t) [Σ_{t'} P(b | a, t') P(t')]: ({C} ⊥ {T} | {A} in G). -/
def W_2_3 : Crit 5 := (.dsep ⟨[], []⟩ [4] [0] [2])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({B} ⊥ {T} | {A} in G) ∨ ({B} ⊥ {Y} | {T, A} in G))) ∨ (({T} ⊥ {Y} | {A, B} in G[under T]) ∧ ({T} ⊥ {B} | {} in G[bar A,T]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G[under A]))))). -/
def C_2_3 : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [3] [0] [2]) (.dsep ⟨[], []⟩ [3] [1] [0, 2]))) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2, 3]) (.and (.dsep ⟨[2, 0], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [3] [0]))))))

/-- Its removals: (({B} ⊥ {C} | {T, A} in G) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))); (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_2_3 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2, 3])) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])))), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ (¬(A ∈ An(C) in G) ∧ ¬(A ∈ An(T) in G)) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {A} | {T, C} in G[bar T; under A]) ∧ ({B} ⊥ {T} | {A, C} in G[bar A,T]) ∧ ({B} ⊥ {A} | {T, C} in G[under A]) ∧ ({Y} ⊥ {T} | {A, B, C} in G[under T])). -/
def W_2_3_1 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.and (.not (.anc ⟨[], []⟩ 2 4)) (.not (.anc ⟨[], []⟩ 2 0))) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], [2]⟩ [3] [2] [0, 4]) (.and (.dsep ⟨[2, 0], []⟩ [3] [0] [2, 4]) (.and (.dsep ⟨[], [2]⟩ [3] [2] [0, 4]) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3, 4])))))))

/-- Its criterion: true. -/
def C_2_3_1 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_2_3_1 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {T} | {A, C} in G[bar T]) ∧ ({Y} ⊥ {T} | {A, B, C} in G[under T])). -/
def W_2_3_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], []⟩ [3] [0] [2, 4]) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3, 4]))))

/-- Its criterion: true. -/
def C_2_3_2 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_2_3_2 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H_2_3 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2_3.sets
    (GraphCond.or (GraphCond.via 0 W_2_3_1 ![[0], [1], [2], [3]] (C_2_3_1.pruned D_2_3_1))
    (GraphCond.via 0 W_2_3_2 ![[0], [1], [2], [3]] (C_2_3_2.pruned D_2_3_2)))) D_2_3

/-- After removals, the criterion or one of the steps holds. -/
def H_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2.sets
    (GraphCond.or (GraphCond.via 0 W_2_1 ![[0], [1], [2], [3]] (C_2_1.pruned D_2_1))
    (GraphCond.or (GraphCond.via 0 W_2_2 ![[0], [1], [2], [3]] (C_2_2.pruned D_2_2))
    (GraphCond.via 0 W_2_3 ![[0], [1], [2], [3, 4]] H_2_3)))) D_2

/-- A step to Σ_{a, b} P(a | t) P(y | b, t) [Σ_{t'} P(b | a, t') P(t')]: ({Y} ⊥ {A, T} | {B} in G). -/
def W_3 : Crit 4 := (.dsep ⟨[], []⟩ [1] [2, 0] [3])

/-- Its criterion: (¬(B ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {} in G[under T])). -/
def C_3 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 3 3)) (.dsep ⟨[], [0]⟩ [0] [1] []))

/-- Its removals: (({B} ⊥ {C} | {T, A} in G) ∨ ({T} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {B, T} in G) ∨ (for some part D of A: (({C} ⊥ {A, T} | {B, D} in G) ∧ ({D} ⊥ {A} | {B, T} in G)) and B can be emptied one variable E at a time by (({E} ⊥ {T} | {A, B, D} in G) ∨ ({E} ⊥ {D} | {A, B, T} in G)))). -/
def D_3 : Fin 2 → GraphCond 5 := ![(GraphCond.or (Crit.sets ((.dsep ⟨[], []⟩ [3] [4] [0, 2]) : Crit 5))
    (Crit.sets ((.dsep ⟨[], []⟩ [0] [4] [2]) : Crit 5))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[], []⟩ [1] [4] [3, 0]) : Crit 5))
    (GraphCond.someEmptied 0 (.and (.dsep ⟨[], []⟩ [4] [2, 0] [3, 5]) (.dsep ⟨[], []⟩ [5] [2] [3, 0])) 1 (.or (.dsep ⟨[], []⟩ [6] [0] [2, 3, 5]) (.dsep ⟨[], []⟩ [6] [5] [2, 3, 0]))))]

/-- A step to P(y | b, do(t)) averaged with the weights of the formula: ({T} ⊥ {Y} | {B} in G[under T]). -/
def W_3_1 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [3])

/-- Its criterion: (¬(B ∈ An(B) in G) ∨ (({T} ⊥ {B} | {} in G[bar T]) ∧ (({A} ⊥ {T} | {} in G) ∨ ({A} ⊥ {B} | {T} in G)))). -/
def C_3_1 : Crit 4 := (.or (.not (.anc ⟨[], []⟩ 3 3)) (.and (.dsep ⟨[0], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] [0]))))

/-- Its removals: (({B} ⊥ {C} | {T, A} in G) ∨ ({T} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {B, T} in G[bar T]) ∨ (for some part D of A: (({C} ⊥ {A, T} | {B, D} in G) ∧ ({D} ⊥ {A} | {B, T} in G) ∧ ({C} ⊥ {T} | {B, D} in G[under T]) ∧ ({D} ⊥ {T} | {B} in G[under T])) and B can be emptied one variable E at a time by (({E} ⊥ {T} | {A, B, D} in G) ∨ ({E} ⊥ {D} | {A, B, T} in G)))). -/
def D_3_1 : Fin 2 → GraphCond 5 := ![(GraphCond.or (Crit.sets ((.dsep ⟨[], []⟩ [3] [4] [0, 2]) : Crit 5))
    (Crit.sets ((.dsep ⟨[], []⟩ [0] [4] [2]) : Crit 5))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[0], []⟩ [1] [4] [3, 0]) : Crit 5))
    (GraphCond.someEmptied 0 (.and (.dsep ⟨[], []⟩ [4] [2, 0] [3, 5]) (.and (.dsep ⟨[], []⟩ [5] [2] [3, 0]) (.and (.dsep ⟨[], [0]⟩ [4] [0] [3, 5]) (.dsep ⟨[], [0]⟩ [5] [0] [3])))) 1 (.or (.dsep ⟨[], []⟩ [6] [0] [2, 3, 5]) (.dsep ⟨[], []⟩ [6] [5] [2, 3, 0]))))]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ (¬(A ∈ An(C) in G) ∧ ¬(A ∈ An(T) in G)) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {A} | {T, C} in G[bar T; under A]) ∧ ({B} ⊥ {T} | {A, C} in G[bar A,T]) ∧ ({B} ⊥ {A} | {T, C} in G[under A])). -/
def W_3_1_1 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.and (.not (.anc ⟨[], []⟩ 2 4)) (.not (.anc ⟨[], []⟩ 2 0))) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], [2]⟩ [3] [2] [0, 4]) (.and (.dsep ⟨[2, 0], []⟩ [3] [0] [2, 4]) (.dsep ⟨[], [2]⟩ [3] [2] [0, 4]))))))

/-- Its criterion: true. -/
def C_3_1_1 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_3_1_1 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {T} | {A, C} in G[bar T])). -/
def W_3_1_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.dsep ⟨[0], []⟩ [3] [0] [2, 4])))

/-- Its criterion: true. -/
def C_3_1_2 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_3_1_2 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H_3_1 : GraphCond 4 := GraphCond.PrunedBy
  (GraphCond.or C_3_1.sets
    (GraphCond.or (GraphCond.via 0 W_3_1_1 ![[0], [1], [2], [3]] (C_3_1_1.pruned D_3_1_1))
    (GraphCond.via 0 W_3_1_2 ![[0], [1], [2], [3]] (C_3_1_2.pruned D_3_1_2)))) D_3_1

/-- After removals, the criterion or one of the steps holds. -/
def H_3 : GraphCond 4 := GraphCond.PrunedBy
  (GraphCond.or C_3.sets
    (GraphCond.viaWhole W_3_1 ![[0], [1], [2], [3]] H_3_1)) D_3

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2]] (C_1.pruned D_1))
    (GraphCond.or (GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] H_2)
    (GraphCond.viaWhole W_3 ![[0], [1], [2], [3]] H_3)))) D
/- Supporting proofs copied from the accepted set proofs, as permitted.
The outer removal and reduction identities are adapted from SetShape48/Sufficient.
Every observational independence is justified by SetTools.markov. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

namespace Earlier14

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
    (hv : SetFormula.Valid G (fun _ => Fin 3) (F.bindSets R) t y)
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
  have hval := hv M z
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
    (hv : SetFormula.Valid G (fun _ => Fin 3) (F.bindSets R) t y)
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
  apply no_color_bridge hr (hv (fun _ => 3)) ((mem_ancestors_singleton_iff _ _ _).mpr pt) ph uy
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
  exact no_color_bridge hr (hv (fun _ => 3)) ((mem_ancestors_singleton_iff _ _ _).mpr (avoid it')) ia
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
    exact no_color_bridge hr (hv (fun _ => 3)) (seed_mem_ancestors _ _ (mem_singleton_self t)) ht huy hu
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

end Earlier14

namespace Earlier24

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(y | a, b, t) (sum_{t} P(b | a, t) P(t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 1 {0, 2, 3}) (.sum {0} (.mul (.prob 3 {0, 2}) (.prob 0 ∅))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({B} ⊥ {T} | {A} in G) ∨ ({B} ⊥ {Y} | {T, A} in G))) ∨ (({T} ⊥ {Y} | {A, B} in G[under T]) ∧ ({T} ⊥ {B} | {} in G[bar A,T]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G[under A]))))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [3] [0] [2]) (.dsep ⟨[], []⟩ [3] [1] [0, 2]))) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2, 3]) (.and (.dsep ⟨[2, 0], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [3] [0]))))))

/-- When a variable `C` may be removed, from A: (({B} ⊥ {C} | {T, A} in G) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))); from B: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2, 3])) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])))), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ (¬(A ∈ An(C) in G) ∧ ¬(A ∈ An(T) in G)) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {A} | {T, C} in G[bar T; under A]) ∧ ({B} ⊥ {T} | {A, C} in G[bar A,T]) ∧ ({B} ⊥ {A} | {T, C} in G[under A]) ∧ ({Y} ⊥ {T} | {A, B, C} in G[under T])). -/
def W_1 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.and (.not (.anc ⟨[], []⟩ 2 4)) (.not (.anc ⟨[], []⟩ 2 0))) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], [2]⟩ [3] [2] [0, 4]) (.and (.dsep ⟨[2, 0], []⟩ [3] [0] [2, 4]) (.and (.dsep ⟨[], [2]⟩ [3] [2] [0, 4]) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3, 4])))))))

/-- Its criterion: true. -/
def C_1 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_1 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {T} | {A, C} in G[bar T]) ∧ ({Y} ⊥ {T} | {A, B, C} in G[under T])). -/
def W_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], []⟩ [3] [0] [2, 4]) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3, 4]))))

/-- Its criterion: true. -/
def C_2 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_2 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to Σ_{a, b} P(a | t) P(y | a, b, t) [Σ_{t'} P(b | a, t') P(t')]: ({C} ⊥ {T} | {A} in G). -/
def W_3 : Crit 5 := (.dsep ⟨[], []⟩ [4] [0] [2])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({B} ⊥ {T} | {A} in G) ∨ ({B} ⊥ {Y} | {T, A} in G))) ∨ (({T} ⊥ {Y} | {A, B} in G[under T]) ∧ ({T} ⊥ {B} | {} in G[bar A,T]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G[under A]))))). -/
def C_3 : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [3] [0] [2]) (.dsep ⟨[], []⟩ [3] [1] [0, 2]))) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2, 3]) (.and (.dsep ⟨[2, 0], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [3] [0]))))))

/-- Its removals: (({B} ⊥ {C} | {T, A} in G) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))); (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_3 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2, 3])) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])))), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ (¬(A ∈ An(C) in G) ∧ ¬(A ∈ An(T) in G)) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {A} | {T, C} in G[bar T; under A]) ∧ ({B} ⊥ {T} | {A, C} in G[bar A,T]) ∧ ({B} ⊥ {A} | {T, C} in G[under A]) ∧ ({Y} ⊥ {T} | {A, B, C} in G[under T])). -/
def W_3_1 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.and (.not (.anc ⟨[], []⟩ 2 4)) (.not (.anc ⟨[], []⟩ 2 0))) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], [2]⟩ [3] [2] [0, 4]) (.and (.dsep ⟨[2, 0], []⟩ [3] [0] [2, 4]) (.and (.dsep ⟨[], [2]⟩ [3] [2] [0, 4]) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3, 4])))))))

/-- Its criterion: true. -/
def C_3_1 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_3_1 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {T} | {A, C} in G[bar T]) ∧ ({Y} ⊥ {T} | {A, B, C} in G[under T])). -/
def W_3_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], []⟩ [3] [0] [2, 4]) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3, 4]))))

/-- Its criterion: true. -/
def C_3_2 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_3_2 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H_3 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_3.sets
    (GraphCond.or (GraphCond.via 0 W_3_1 ![[0], [1], [2], [3]] (C_3_1.pruned D_3_1))
    (GraphCond.via 0 W_3_2 ![[0], [1], [2], [3]] (C_3_2.pruned D_3_2)))) D_3

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.via 0 W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.or (GraphCond.via 0 W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2))
    (GraphCond.via 0 W_3 ![[0], [1], [2], [3, 4]] H_3)))) D
/-!
## Necessity for Shape 24

Write S = A ∪ B. Induct on the total size of the blocks, using the
Markov property to preserve validity at every removal. At a terminal
binding each b in B is connected to t given S minus b, and to y given
t and S minus b. If B is empty then A is empty too.

The four-state construction adapts the witnesses of SetShape35.
The extra condition on the assignment for P(A | t) is that its
treatment value must agree with the one for P(y | t,A,B). We allow
the event t itself to be rare. Each of the three conditional factors
then has a uniform lower bound in the selected summand, whereas the
effect can be made smaller than that summand.

The resulting path exclusions give colorings of ancestral moral graphs.
The outer coloring rules out terminal B vertices outside An(t,A,y).
The inner coloring then separates B from components that meet both
t and A. Applying these facts to the children and parents of t yields
the separations of W_2 with the empty split.
-/

open SetTools
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

-- The removal identities from the set sufficiency proof only need the
-- observational Markov property, which holds for every model used here.
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) {X S K W T Y A B : Finset ι}

-- Split an assignment sum into successive sums over two disjoint blocks.
private lemma sum_off_union (h : Disjoint A B) (x : ∀ j, V j)
    (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off (A ∪ B) x, f z = ∑ q ∈ off A x, ∑ z ∈ off B q, f z := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp only [union_empty, off_empty, Finset.sum_singleton]
  | @insert i B hi ih =>
    obtain ⟨hiA, hab⟩ := disjoint_insert_right.mp h
    rw [union_insert, sum_off_insert (by simp [hi, hiA] : i ∉ A ∪ B), ih hab]
    simp only [sum_off_insert hi]

private lemma off_agree {z x : ∀ j, V j} (hz : z ∈ off W x) (h : Disjoint W K) :
    ∀ i ∈ K, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_left.mp h.symm hi)

private lemma sum_marg_union (f : (∀ j, V j) → ℝ) (h : Disjoint W K)
    (x : ∀ j, V j) :
    ∑ z ∈ off W x, marg f (W ∪ K) z = marg f K x := by
  induction W using Finset.induction_on with
  | empty => simp only [empty_union, off_empty, Finset.sum_singleton]
  | @insert i W hi ih =>
    obtain ⟨hiK, hw⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert f (by simp [hi, hiK] : i ∉ W ∪ K)]
    exact ih hw

-- Intervene on X, observe K, and evaluate the event S.
private def pr (X S K : Finset ι) (z : ∀ j, V j) : ℝ :=
  cond (M.doJoint X z) S K z

private lemma pr_const (hx : Disjoint W X) (hs : Disjoint W S) (hk : Disjoint W K)
    {z x : ∀ j, V j} (hz : z ∈ off W x) :
    pr M X S K z = pr M X S K x := by
  unfold pr
  rw [M.doJoint_congr X (off_agree hz hx)]
  exact cond_congr _ _ _ (off_agree hz (disjoint_union_right.mpr ⟨hs, hk⟩))

private lemma pr_chain (X W S K : Finset ι) (z : ∀ j, V j) :
    pr M X W K z * pr M X S (W ∪ K) z = pr M X (W ∪ S) K z := by
  unfold pr cond
  rw [union_left_comm S W K, union_assoc W S K, div_mul_div_comm,
    mul_comm (marg _ K z), mul_div_mul_left _ _ (M.marg_doJoint_pos X (W ∪ K) z).ne']

private lemma pr_marg (hx : Disjoint W X) (hs : Disjoint W S) (hk : Disjoint W K)
    (x : ∀ j, V j) :
    ∑ z ∈ off W x, pr M X (W ∪ S) K z = pr M X S K x := by
  unfold pr cond
  rw [union_assoc W S K, ← sum_marg_union (M.doJoint X x)
    (disjoint_union_right.mpr ⟨hs, hk⟩) x, Finset.sum_div]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [M.doJoint_congr X (off_agree hz hx), marg_congr _ K (off_agree hz hk)]

private lemma pr_total (hx : Disjoint W X) (hs : Disjoint W S) (hk : Disjoint W K)
    (x : ∀ j, V j) :
    pr M X S K x = ∑ z ∈ off W x, pr M X W K z * pr M X S (W ∪ K) z := by
  simp only [pr_chain, pr_marg M hx hs hk]

private def avg (T A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off T x, pr M ∅ B (T ∪ A) z * pr M ∅ T ∅ z

private def expr (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, pr M ∅ A T z *
    (pr M ∅ Y (T ∪ (A ∪ B)) z * avg M T A B z)

-- Swap the block W and the copy of the treatment, then marginalize W.
private lemma avg_marg (hwt : Disjoint W T) (hwa : Disjoint W A)
    (hwb : Disjoint W B) (x : ∀ j, V j) :
    ∑ z ∈ off W x, avg M T A (W ∪ B) z = avg M T A B x := by
  unfold avg
  rw [← sum_off_union hwt, union_comm W T, sum_off_union hwt.symm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← pr_marg M (disjoint_empty_right W) hwb
    (disjoint_union_right.mpr ⟨hwt, hwa⟩) q, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [pr_const M (disjoint_empty_right W) hwt (disjoint_empty_right W) hz]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
variable (hG : Acyclic G)

include hG in
private lemma obs_drop (_hsw : Disjoint S W) (_hs : Disjoint S K) (_hw : Disjoint W K)
    (h : DSep G S W K) (z : ∀ j, V j) :
    pr M ∅ S (W ∪ K) z = pr M ∅ S K z := by
  simpa only [pr,Model.doJoint_empty] using markov hG M h z

-- Changing variables outside the blocks T,A,B leaves the average fixed.
private lemma avg_const (hwt : Disjoint W T) (hwa : Disjoint W A)
    (hwb : Disjoint W B) {z x : ∀ j, V j} (hz : z ∈ off W x) :
    avg M T A B z = avg M T A B x := by
  let put (q u : ∀ j, V j) := fun i => if i ∈ T then u i else q i
  have mem (q u : ∀ j, V j) : put q u ∈ off T q :=
    mem_filter.mpr ⟨mem_univ _, fun i hi => ite_eq_right hi⟩
  have inv (q r u : ∀ j, V j) (hu : u ∈ off T q) : put q (put r u) = u := by
    funext i
    by_cases hi : i ∈ T
    · simp [put, hi]
    simp [put, hi, (mem_filter.mp hu).2 i hi]
  unfold avg
  refine Finset.sum_nbij' (put x) (put z) (fun u _ => mem x u) (fun u _ => mem z u)
    (inv z x) (inv x z) ?_
  intro u hu
  have hu' : u ∈ off W (put x u) := by
    refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    by_cases hit : i ∈ T
    · simp [put, hit]
    rw [(mem_filter.mp hu).2 i hit, (mem_filter.mp hz).2 i hi]
    exact (ite_eq_right hit).symm
  rw [pr_const M (disjoint_empty_right W) hwb (disjoint_union_right.mpr ⟨hwt, hwa⟩) hu',
    pr_const M (disjoint_empty_right W) hwt (disjoint_empty_right W) hu']

include hG in
private lemma stable (hwt : Disjoint W T) (hwk : Disjoint W K) (htk : Disjoint T K)
    (h : DSep G T W K) {z x : ∀ j, V j} (hz : z ∈ off T x) :
    pr M ∅ W (T ∪ K) z = pr M ∅ W (T ∪ K) x := by
  rw [obs_drop M hG hwt hwk htk h.symm, obs_drop M hG hwt hwk htk h.symm]
  exact pr_const M (disjoint_empty_right _) hwt.symm htk hz

-- A common summation step for the two roles. If the added block W
-- contributes its conditional distribution given T,A,B, integrate it out.
private lemma integrate {A' B' : Finset ι}
    (hwt : Disjoint W T) (hwy : Disjoint W Y) (hwa : Disjoint W A) (hwb : Disjoint W B)
    (hu : A' ∪ B' = W ∪ (A ∪ B))
    (hw : ∀ z, pr M ∅ A' T z * avg M T A' B' z =
      pr M ∅ W (T ∪ (A ∪ B)) z * (pr M ∅ A T z * avg M T A B z))
    (x : ∀ j, V j) : expr M T Y A' B' x = expr M T Y A B x := by
  have hd := disjoint_union_right.mpr ⟨hwa, hwb⟩
  unfold expr
  rw [hu, union_comm W (A ∪ B), sum_off_union hd.symm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [pr_total M (disjoint_empty_right W) hwy (disjoint_union_right.mpr ⟨hwt, hd⟩) q,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [union_comm (A ∪ B) W, union_left_comm T W (A ∪ B),
    mul_left_comm (pr M ∅ A' T z), hw,
    pr_const M (disjoint_empty_right W) hwa hwt hz, avg_const M hwt hwa hwb hz]
  ring

-- If W is in B and Y ignores it, marginalize the inner mixture directly.
include hG in
private lemma drop_ignored (hwt : Disjoint W T) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B)
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (h : DSep G Y W (T ∪ (A ∪ B))) (x : ∀ j, V j) :
    expr M T Y A (W ∪ B) x = expr M T Y A B x := by
  have hd := disjoint_union_right.mpr ⟨hwa, hwb⟩
  have hk := disjoint_union_right.mpr ⟨hwt, hd⟩
  have hy := disjoint_union_right.mpr ⟨hyt, disjoint_union_right.mpr ⟨hya, hyb⟩⟩
  unfold expr
  rw [union_left_comm A W B, union_comm W (A ∪ B), sum_off_union hd.symm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← avg_marg M hwt hwa hwb q, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [union_comm (A ∪ B) W, union_left_comm T W (A ∪ B),
    obs_drop M hG hwy.symm hy hk h, pr_const M (disjoint_empty_right W) hwy hk hz,
    pr_const M (disjoint_empty_right W) hwa hwt hz]

include hG in
private lemma drop_B (hwt : Disjoint W T) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B)
    (hta : Disjoint T A) (htb : Disjoint T B)
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (h : DSep G T W (A ∪ B) ∨ DSep G Y W (T ∪ (A ∪ B))) (x : ∀ j, V j) :
    expr M T Y A (W ∪ B) x = expr M T Y A B x := by
  rcases h with h | h
  · refine integrate M hwt hwy hwa hwb (union_left_comm A W B) ?_ x
    intro z
    have e : avg M T A (W ∪ B) z =
        pr M ∅ W (T ∪ (A ∪ B)) z * avg M T A B z := by
      unfold avg
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [union_comm W B, ← pr_chain M ∅ B W (T ∪ A),
        union_left_comm B T A, union_comm B A,
        stable M hG hwt (disjoint_union_right.mpr ⟨hwa, hwb⟩)
          (disjoint_union_right.mpr ⟨hta, htb⟩) h hq]
      ring
    rw [e, mul_left_comm]
  · exact drop_ignored M hG hwt hwy hwa hwb hyt hya hyb h x

-- Under independence from T given A, W has the same conditional
-- distribution at the treatment and at its copy. Move it from A to B.
include hG in
private lemma move_to_B (hwt : Disjoint W T) (hwa : Disjoint W A) (hta : Disjoint T A)
    (h : DSep G T W A) (x : ∀ j, V j) :
    expr M T Y (W ∪ A) B x = expr M T Y A (W ∪ B) x := by
  unfold expr
  rw [union_assoc W A B, union_left_comm W A B]
  refine Finset.sum_congr rfl fun z _ => ?_
  have e : avg M T A (W ∪ B) z = pr M ∅ W (T ∪ A) z * avg M T (W ∪ A) B z := by
    unfold avg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← pr_chain M ∅ W B (T ∪ A), union_left_comm W T A,
      stable M hG hwt hwa hta h hq, mul_assoc]
  rw [e, union_comm W A, ← pr_chain M ∅ A W T, union_comm A T]
  ring

include hG in
private lemma drop_A (hwt : Disjoint W T) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B)
    (hta : Disjoint T A) (htb : Disjoint T B)
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (h : DSep G B W (T ∪ A) ∨
       (DSep G T W A ∧ DSep G T W (A ∪ B)) ∨
       (DSep G T W A ∧ DSep G Y W (T ∪ (A ∪ B)))) (x : ∀ j, V j) :
    expr M T Y (W ∪ A) B x = expr M T Y A B x := by
  rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · have hb := disjoint_union_right.mpr ⟨htb.symm, hab.symm⟩
    have hw := disjoint_union_right.mpr ⟨hwt, hwa⟩
    refine integrate M hwt hwy hwa hwb (union_assoc W A B) ?_ x
    intro z
    have e : avg M T (W ∪ A) B z = avg M T A B z := by
      unfold avg
      simp only [union_left_comm T W A, obs_drop M hG hwb.symm hb hw h]
    rw [e, union_comm W A, ← pr_chain M ∅ A W T, union_comm A T,
      ← obs_drop M hG hwb hw hb h.symm z, union_left_comm B T A, union_comm B A]
    ring
  · rw [move_to_B M hG hwt hwa hta h]
    exact drop_B M hG hwt hwy hwa hwb hta htb hyt hya hyb (Or.inl h') x
  · rw [move_to_B M hG hwt hwa hta h]
    exact drop_B M hG hwt hwy hwa hwb hta htb hyt hya hyb (Or.inr h') x

private lemma eval_expr (R : Fin 4 → Finset ι) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = expr M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, expr, avg, pr,
    Model.doJoint_empty, off]

end

section Bindings

variable {n : ℕ} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private lemma remove_binding (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have sub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases hj : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact sdiff_subset
    rw [remove, Function.update_of_ne hj]
  constructor
  · rw [remove, Function.update_of_ne ((show ∀ j : Fin 2, (0 : Fin 4) ≠ j.succ.succ by decide) i)]
    exact hr.treatment
  · rw [remove, Function.update_of_ne ((show ∀ j : Fin 2, (1 : Fin 4) ≠ j.succ.succ by decide) i)]
    exact hr.outcome
  · intro a b hab
    exact Finset.disjoint_of_subset_left (sub a)
      (Finset.disjoint_of_subset_right (sub b) (hr.disjoint a b hab))

private lemma remove_eval {G : Graph (Fin n)} {V : Fin n → Type}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (M : Model G V) (hG : Acyclic G)
    (hr : Binding R t y) {i : Fin 2} {v : Fin n} (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  have hw (j : Fin 4) : Disjoint {v} (remove R i v j) := by
    by_cases hj : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact disjoint_sdiff
    rw [remove, Function.update_of_ne hj]
    exact Finset.disjoint_of_subset_left (singleton_subset_iff.mpr hv)
      (hr.disjoint _ _ (Ne.symm hj))
  have hs := (remove_binding hr i v).disjoint
  have hu : {v} ∪ remove R i v i.succ.succ = R i.succ.succ := by
    rw [remove, Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  rw [eval_expr, eval_expr]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    have e := drop_A M hG (hw 0) (hw 1) (hw 2) (hw 3)
      (hs 0 2 (by decide)) (hs 0 3 (by decide)) (hs 1 0 (by decide))
      (hs 1 2 (by decide)) (hs 1 3 (by decide)) (hs 2 3 (by decide)) hd x
    change {v} ∪ remove R 0 v 2 = R 2 at hu
    rw [hu] at e
    exact e
  · simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
    have e := drop_B M hG (hw 0) (hw 1) (hw 2) (hw 3)
      (hs 0 2 (by decide)) (hs 0 3 (by decide)) (hs 1 0 (by decide))
      (hs 1 2 (by decide)) (hs 1 3 (by decide)) hd x
    change {v} ∪ remove R 1 v 3 = R 3 at hu
    rw [hu] at e
    exact e

end Bindings

private theorem mem_ancestors_singleton_iff {n : ℕ} (G : Graph (Fin n)) (i j : Fin n) :
    i ∈ ancestors G {j} ↔ Reaches G i j := by
  rw [anc_iff_reaches]
  simp

private theorem reach_under_or_through {n : ℕ} {G : Graph (Fin n)} (S : Finset (Fin n))
    {s v : Fin n} (p : Reaches G s v) :
    Reaches (under G S) s v ∨ ∃ u ∈ S, Reaches G s u ∧ Reaches G u v := by
  induction p with
  | refl => exact Or.inl .refl
  | @tail i j p he ih =>
    rcases ih with ph | ⟨u, hu, hp, hq⟩
    · by_cases hi : i ∈ S
      · exact Or.inr ⟨i, hi, p, .single he⟩
      · exact Or.inl (ph.tail (mem_sdiff.mpr ⟨he, hi⟩))
    · exact Or.inr ⟨u, hu, hp, hq.tail he⟩

section Sets

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

private theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

private theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)

variable {R : Fin 4 → Finset (Fin n)}

private theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  have hh (i j : Fin 4) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_,?_,?_,hh 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.treatment] using hh 0 3 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)
  · simpa [hr.outcome] using hh 1 3 (by decide)

private theorem dropA_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
    DSep G (R 3) {v} (insert t (R 2 \ {v})) ∨
    (DSep G {t} {v} (R 2 \ {v}) ∧ DSep G {t} {v} ((R 2 \ {v}) ∪ R 3)) ∨
    (DSep G {t} {v} (R 2 \ {v}) ∧ DSep G {y} {v} (insert t ((R 2 \ {v}) ∪ R 3))) := by
  have h0 : isolateRole R 0 v 0 = {t} := by
    change remove R 0 v 0 = _
    exact (remove_binding hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (remove_binding hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = R 3 := by
    change Function.update R 2 (R 2 \ {v}) 3 = _
    rw [Function.update_of_ne (by decide)]
  have h4 : isolateRole R 0 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

private theorem dropB_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
    DSep G {t} {v} (R 2 ∪ (R 3 \ {v})) ∨ DSep G {y} {v} (insert t (R 2 ∪ (R 3 \ {v}))) := by
  have h1 : isolateRole R 1 v 1 = {y} := (remove_binding hr 1 v).outcome
  have h0 : isolateRole R 1 v 0 = {t} := (remove_binding hr 1 v).treatment
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D,h1, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h2,h3,h4]

private theorem eraseA {a : Fin n} (ab : Disjoint A B) (ha : a ∈ A) :
    (A \ {a}) ∪ B = (A ∪ B) \ {a} := by
  have h := disjoint_left.mp ab ha
  ext i
  by_cases e : i = a <;> simp [e,h]

private theorem eraseB {b : Fin n} (ab : Disjoint A B) (hb : b ∈ B) :
    A ∪ (B \ {b}) = (A ∪ B) \ {b} := by
  rw [union_comm, eraseA ab.symm hb, union_comm B A]

private theorem anc_trans {i j : Fin n} (p : Reaches G i j) (h : j ∈ ancestors G A) :
    i ∈ ancestors G A := by
  obtain ⟨k,hk,q⟩ := anc_iff_reaches.mp h
  exact anc_iff_reaches.mpr ⟨k,hk,p.trans q⟩

private theorem anc_sub {i : Fin n} (h : i ∈ ancestors G A) (ab : A ⊆ B) :
    i ∈ ancestors G B := by
  obtain ⟨j,hj,q⟩ := anc_iff_reaches.mp h
  exact anc_iff_reaches.mpr ⟨j,ab hj,q⟩

private def Both (G : Graph (Fin n)) (t y : Fin n) (S : Finset (Fin n)) (v : Fin n) :=
  ¬ DSep G {t} {v} (S \ {v}) ∧ ¬ DSep G {y} {v} (insert t (S \ {v}))

private def Reduced (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  (∀ v ∈ B, Both G t y (A ∪ B) v) ∧
  (B = ∅ → A = ∅)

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

private theorem reduce_necessary (hG : Acyclic G)
    (base : ∀ R : Fin 4 → Finset (Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y →
      Reduced G t y (R 2) (R 3) → H n G R)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    H n G R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply GraphCond.Pruned.step R i v hin hd
      refine ih _ ((size_remove i v hin).trans_eq hm) (remove_binding hr i v) ?_ rfl
      intro card M x
      rw [← remove_eval M hG hr hin hd, hv card M x]
    · refine base R hr hv ⟨?_,?_⟩
      · intro v h
        unfold Both
        rw [← eraseB (apart hr).2.2.2.2.2 h]
        exact not_or.mp (fun hh => rem ⟨1,v,h,(dropB_iff G hr v).mpr hh⟩)
      · intro eb
        apply eq_empty_iff_forall_notMem.mpr
        intro v h
        apply rem
        refine ⟨0,v,h,(dropA_iff G hr v).mpr (.inl ?_)⟩
        rw [eb]
        exact (sepEmpty _ _ _).symm

end Sets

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
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

private abbrev State (n : ℕ) := Fin n → Fin 4

-- Use four assignments, one for each numerator. If a numerator
-- requires one unlikely table entry, so must its denominator.
private theorem rare_obstruction (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (good : Fin n → State n → Fin 4 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 3)
    (w₀ w₁ w₂ w₃ : State n)
    (agreeA : ∀ i ∈ R 2, w₀ i = w₁ i)
    (agreeAB : ∀ i ∈ R 2 ∪ R 3, w₂ i = w₁ i)
    (hT : w₃ t = w₁ t)
    (hT₀ : w₀ t = w₂ t)
    (h₃ : ∀ i, good i w₃ (w₃ i))
    (p q : Fin n)
    (h₀ : ∀ i, i ≠ q → good i w₀ (w₀ i))
    (c₀ : good q w₀ (w₀ q) ∨ ∀ x, x t = w₂ t → (∀ i, good i x (x i)) → False)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (h₂ : ∀ i, i ≠ q → good i w₂ (w₂ i))
    (c₁ : good p w₁ (w₁ p) ∨ ∀ x, (∀ i ∈ insert t (R 2), x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₂ : good q w₂ (w₂ q) ∨ ∀ x, (∀ i ∈ insert t (R 2 ∪ R 3), x i = w₂ i) → (∀ i, good i x (x i)) → False)
    (c₃ : ∀ x, x t = w₂ t → x y = w₂ y → (∀ i, i ≠ t → good i x (x i)) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/4 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let e := min 1 ((L*L*L*L) / (N*N*N*N) / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos (mul_pos (mul_pos hl hl) hl) hl) (mul_pos (mul_pos (mul_pos hn hn) hn) hn)))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*N*N*N*e < L*L*L*L := by
    rw [mul_comm, ← lt_div_iff₀ (mul_pos (mul_pos (mul_pos hn hn) hn) hn)]
    exact (min_le_right _ _).trans_lt (half_lt_self (by
      exact div_pos (mul_pos (mul_pos (mul_pos hl hl) hl) hl) (mul_pos (mul_pos (mul_pos hn hn) hn) hn)))
  let f (i : Fin n) (x : State n) (v : Fin 4) : ℝ := if good i x v then 1 else e
  have fp (i x v) : 0 < f i x v := by unfold f; split <;> first | exact zero_lt_one | exact ep
  have fle (i x v) : f i x v ≤ 1 := by unfold f; split <;> first | exact le_rfl | exact es
  let d (i : Fin n) (x : State n) := ∑ v, f i x v
  have dlo (i x) : 1 ≤ d i x := by
    have hh := single_le_sum (s := univ) (f := f i x) (fun v _ => (fp i x v).le) (mem_univ 3)
    simpa only [f, ite_eq_left (hd i x)] using hh
  have dhi (i x) : d i x ≤ 4 := by
    have hh := sum_le_sum (s := univ) (fun v _ => fle i x v)
    simpa [d] using hh
  have dp (i x) : 0 < d i x := zero_lt_one.trans_le (dlo i x)
  let M : Model G (fun _ => Fin 4) := {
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
  have low (i x) (h : good i x (x i)) : 1 / 4 ≤ M.cpt i x (x i) := by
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
    have eq : L = ∏ _i : Fin n, (1/4 : ℝ) := by simp [L]
    rw [eq, ← mul_prod_erase _ _ (mem_univ k), Model.joint,
      ← mul_prod_erase _ _ (mem_univ k), ← mul_assoc]
    refine mul_le_mul ?_ (prod_le_prod₀ (by intros; norm_num)
      (fun i hi => low i x (h i (ne_of_mem_erase hi)))) (prod_nonneg (by intros; norm_num)) (M.pos _ _ _).le
    change _ ≤ f k x _ / d k x
    rw [← mul_div_assoc, mul_one]
    exact div_le_div₀ (fp _ _ _).le (by unfold f; split; exact es; exact le_rfl)
      (dp _ _) (dhi _ _)
  have lo₃ : L ≤ M.joint w₃ := by
    have eq : L = ∏ _i : Fin n, (1/4 : ℝ) := by simp [L]
    rw [eq]
    exact prod_le_prod₀ (by intros; norm_num) (fun i _ => low i w₃ (h₃ i))
  have up (P : State n → ℝ) (S : Finset (Fin n)) (z : State n)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ e) : marg P S z ≤ N * e := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, e := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : State n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
      _ = _ := by simp [N]

  obtain ⟨hty,ta,tb,hya,hyb,_⟩ := apart hr
  let z := w₂
  let u := Function.update z t (w₁ t)
  have hu : u ∈ off {t} z := by simp [off,u]; intros; exact Function.update_of_ne (by assumption) _ _
  have ut : u t = w₁ t := Function.update_self _ _ _
  have us (i) (hi : i ∈ R 2 ∪ R 3) : u i = w₁ i := by
    have ne : i ≠ t := ne_of_mem_of_not_mem hi (by simp [ta,tb])
    rw [show u i = z i from Function.update_of_ne ne _ _, show z i = w₁ i from agreeAB _ hi]
  have ua (i) (hi : i ∈ insert t (R 2)) : u i = w₁ i := by
    rcases mem_insert.mp hi with rfl | h
    · exact ut
    · exact us _ (mem_union_left _ h)
  have u₃ : M.effect t y z ≤ N * e := by
    apply up
    intro w hw
    unfold Model.doJoint
    split
    next hh =>
      exact upper w _ fun h => c₃ w (hh t (by simp))
        (hw y (by simp)) (fun i hi => h i (by simp [hi]))
    next => exact ep.le
  have lm (z : State n) (S : Finset (Fin n)) (w : State n) (h : ∀ i ∈ S, w i = z i) :
      M.joint w ≤ marg M.joint S z := by
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => (joint_pos M w).le) (mem_agree.mpr h)

  have bound (z : State n) (U W : Finset (Fin n)) (w : State n) (k : Fin n)
      (hw : ∀ i ∈ U ∪ W, w i = z i) (hk : ∀ i, i ≠ k → good i w (w i))
      (hc : good k w (w k) ∨ ∀ x, (∀ i ∈ W, x i = z i) → (∀ i, good i x (x i)) → False) :
      L / N ≤ cond M.joint U W z := by
    rw [cond,div_le_div_iff₀ hn (positive_margin M _ _)]
    rcases hc with h|h
    · have low' : L ≤ M.joint w := by
        rw [show L = ∏ _i : Fin n, (1/4 : ℝ) by simp [L]]
        refine prod_le_prod₀ (by intros; norm_num) fun i _ => low i w ?_
        by_cases e : i = k
        · exact e.symm ▸ h
        exact hk i e
      have hu : marg M.joint W z ≤ N := by
        rw [marg_eq_agree]
        calc
          _ ≤ ∑ _w ∈ agree W z, (1:ℝ) := sum_le_sum fun x _ =>
            prod_le_one₀ (fun i _ => (M.pos _ _ _).le) (fun i _ => hi i x)
          _ ≤ ∑ _w : State n, (1:ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; norm_num)
          _ = _ := by simp [N]
      exact mul_le_mul (low'.trans (lm z _ _ hw)) hu (positive_margin _ _ _).le (positive_margin _ _ _).le
    have hu := up M.joint W z fun x hx => upper x univ fun g => h x hx (fun i => g i (mem_univ _))
    calc
      _ ≤ L * (N * e) := mul_le_mul_of_nonneg_left hu hl.le
      _ = (e * L) * N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((lower w k hk).trans (lm z _ _ hw)) hn.le

  have l₁ : L / N ≤ cond M.joint (R 3) (insert t (R 2)) u := by
    refine bound u _ _ w₁ p ?_ h₁ (c₁.imp_right ?_)
    · intro i hi
      exact (mem_union.mp hi).elim (fun h => (us i (mem_union_right _ h)).symm) (fun h => (ua i h).symm)
    · exact fun h w hw => h w fun i hi => (hw i hi).trans (ua _ hi)
  have l₂ : L / N ≤ cond M.joint {y} (insert t (R 2 ∪ R 3)) z :=
    bound z _ _ w₂ q (fun _ _ => rfl) h₂ c₂
  have nm (v : State n) (S : Finset (Fin n)) : cond M.joint S ∅ v = marg M.joint S v := by
    rw [cond, union_empty, marg_empty, ← M.doJoint_empty v, M.sum_doJoint hG,div_one]
  have l₀ : L/N ≤ cond M.joint (R 2) {t} z := by
    refine bound z _ _ w₀ q ?_ h₀ (c₀.imp_right ?_)
    · intro i hi
      rcases mem_union.mp hi with h|h
      · exact (agreeA i h).trans (agreeAB i (mem_union_left _ h)).symm
      · rw [mem_singleton.mp h]; exact hT₀
    · exact fun h w hw => h w (hw t (mem_singleton_self t))
  have l₃ : L ≤ cond M.joint {t} ∅ u := by
    rw [nm]
    apply lo₃.trans (lm u _ _ ?_)
    simpa only [mem_singleton, forall_eq] using hT.trans ut.symm
  have hval := hv (fun _ => 4) M z
  simp only [eval_expr,expr,avg,pr,Model.doJoint_empty,hr.treatment,hr.outcome,singleton_union] at hval
  have nn (S H : Finset (Fin n)) (w : State n) : 0 ≤ cond M.joint S H w :=
    (div_pos (positive_margin _ _ _) (positive_margin _ _ _)).le
  have lo (v : State n) : 0 ≤ ∑ w ∈ off {t} v,
      cond M.joint (R 3) (insert t (R 2)) w * cond M.joint {t} ∅ w :=
    sum_nonneg fun _ _ => mul_nonneg (nn _ _ _) (nn _ _ _)
  have inner : L/N * L ≤ ∑ w ∈ off {t} z,
      cond M.joint (R 3) (insert t (R 2)) w * cond M.joint {t} ∅ w :=
    (mul_le_mul l₁ l₃ hl.le (nn _ _ _)).trans
      (single_le_sum (fun w _ => mul_nonneg (nn _ _ w) (nn _ _ w)) hu)
  have nl := (div_pos hl hn).le
  have bad : L/N * (L/N * (L/N * L)) ≤ N * e := by
    apply le_trans _ u₃
    rw [← hval]
    exact (mul_le_mul l₀ (mul_le_mul l₂ inner (mul_nonneg nl hl.le) (nn _ _ _))
      (mul_nonneg nl (mul_nonneg nl hl.le)) (nn _ _ _)).trans
        (single_le_sum (fun v _ => mul_nonneg (nn _ _ v) (mul_nonneg (nn _ _ v) (lo v)))
          (show z ∈ off (R 2 ∪ R 3) z by simp [off]))
  have last : L*L*L*L ≤ N*N*N*N*e := by
    calc
      _ = (L/N * (L/N * (L/N * L))) * (N*N*N) := by
        rw [show L/N * (L/N * (L/N * L)) * (N*N*N) =
          L * ((L/N * N) * ((L/N * N) * (L/N * N))) by ring, div_mul_cancel₀ _ hn.ne']
        ring
      _ ≤ (N*e) * (N*N*N) := mul_le_mul_of_nonneg_right bad (mul_pos (mul_pos hn hn) hn).le
      _ = _ := by ring
  exact (not_lt_of_ge last) small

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
    (p : Reaches G u v) : Reaches (under G Z) u v ∨ u ∈ ancestors G Z := by
  rcases reach_under_or_through Z p with h | ⟨i,hi,hui,_⟩
  · exact Or.inl h
  · exact Or.inr (anc_iff_reaches.mpr ⟨i,hi,hui⟩)

private def ClosedOn (G : Graph (Fin n)) (A : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ c ∈ ancestors G A, ∀ i ∈ insert c (G c), i ∉ A →
    ∀ j ∈ insert c (G c), j ∉ A → (P i ↔ P j)

private theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := anc_iff_reaches.mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

-- The treatment component in the ancestors of t and B, avoiding B.
private def Linked (G : Graph (Fin n)) (t : Fin n) (B : Finset (Fin n)) (u : Fin n) :=
  ∀ P : Fin n → Prop, P t → (∀ c ∈ ancestors G (insert t B),
    ∀ i ∈ insert c (G c), i ∉ B → ∀ j ∈ insert c (G c), j ∉ B → (P i ↔ P j)) → P u

private theorem link_step {c i j : Fin n} (hc : c ∈ ancestors G (insert t B))
    (hi : i ∈ insert c (G c)) (ib : i ∉ B) (hj : j ∈ insert c (G c)) (jb : j ∉ B)
    (h : Linked G t B i) : Linked G t B j :=
  fun P ht he => (he c hc i hi ib j hj jb).mp (h P ht he)

private theorem link_self (G : Graph (Fin n)) (t : Fin n) (B : Finset (Fin n)) :
    Linked G t B t := fun _ ht _ => ht

-- Components of the moral graph on the ancestors of A and B, avoiding B.
-- We mark the components meeting A.
private def Active (G : Graph (Fin n)) (A B : Finset (Fin n)) (u : Fin n) :=
  ∀ P : Fin n → Prop, (∀ a ∈ A, P a) → (∀ c ∈ ancestors G (A ∪ B),
    ∀ i ∈ insert c (G c), i ∉ B → ∀ j ∈ insert c (G c), j ∉ B → (P i ↔ P j)) → P u

private theorem active_step {c i j : Fin n} (hc : c ∈ ancestors G (A ∪ B))
    (hi : i ∈ insert c (G c)) (ib : i ∉ B) (hj : j ∈ insert c (G c)) (jb : j ∉ B)
    (h : Active G A B i) : Active G A B j :=
  fun P ht he => (he c hc i hi ib j hj jb).mp (h P ht he)

private theorem active_of_mem {i : Fin n} (hi : i ∈ A) : Active G A B i :=
  fun _ h _ => h _ hi

private theorem sink_parent {b : Fin n} (hb : b ∈ B) (ht : t ∉ B)
    (hs : ∀ c ∈ ancestors G (insert t B), b ∉ G c)
    (h : ¬ DSep G {t} {b} (B \ {b})) :
    ∃ p ∈ G b, p ∉ B ∧ Linked G t B p := by
  classical
  have hu : {t} ∪ {b} ∪ (B \ {b}) = insert t B := by
    rw [union_assoc, ← insert_eq, ← insert_eq, ← erase_eq, insert_erase hb]
  by_contra hn
  apply h
  apply sep_coloring (fun i => i ∉ B ∧ Linked G t B i)
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨ht,link_self _ _ _⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact fun hi => hi.1 hb
  · rw [hu]
    intro c hc i hi ib j hj jb
    have step (i j) (hi : i ∈ insert c (G c)) (hj : j ∈ insert c (G c))
        (jb : j ∉ B \ {b}) (ip : i ∉ B ∧ Linked G t B i) : j ∉ B ∧ Linked G t B j := by
      by_cases he : j = b
      · subst j
        rcases mem_insert.mp hj with rfl | hj
        · rcases mem_insert.mp hi with rfl | hi
          · exact (ip.1 hb).elim
          exact (hn ⟨_,hi,ip⟩).elim
        exact (hs _ hc hj).elim
      · have nb : j ∉ B := fun h => jb (mem_sdiff.mpr ⟨h,by simp [he]⟩)
        exact ⟨nb,link_step hc hi ip.1 hj nb ip.2⟩
    exact ⟨step i j hi hj jb,step j i hj hi ib⟩

-- Propagate a forced value back from the outcome, stopping at W.
private theorem conflict {W : Finset (Fin n)} (ht : t ∈ W) (hy : y ∉ W)
    {u : Fin n} (hu : u ∈ ancestors (under G W) {y})
    (x : State n) (xy : x y = 1)
    (step : ∀ i, i ∉ W → x i = 1 → i ≠ t →
      i ≠ u ∧ ∀ j ∈ G i, j ∉ W → x j = 1) : False := by
  have h : ∀ i ∈ ancestors (under G W) {y}, i ∉ W ∧ x i = 1 := by
    apply back_prop
    · intro i hi; obtain rfl := mem_singleton.mp hi; exact ⟨hy,xy⟩
    intro i hi j e
    obtain ⟨e,nj⟩ := mem_sdiff.mp e
    exact ⟨nj,(step _ hi.1 hi.2 (ne_of_mem_of_not_mem ht hi.1).symm).2 _ e nj⟩
  exact (step _ (h _ hu).1 (h _ hu).2 (ne_of_mem_of_not_mem ht (h _ hu).1).symm).1 rfl

-- A color constant across each family outside W stays constant
-- after adjoining the ancestors of y if it misses all paths to y
-- whose edges start outside W.
private def ClosedAt (G : Graph (Fin n)) (L W : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ c ∈ L, ∀ i ∈ insert c (G c), i ∉ W →
    ∀ j ∈ insert c (G c), j ∉ W → (P i ↔ P j)

variable {S W L Z X : Finset (Fin n)} {P : Fin n → Prop} {a : Fin n}

private theorem extend_color (hc : ClosedOn G W P)
    (h : ∀ i, P i → i ∈ ancestors (under G W) {y} → False) :
    ClosedAt G (ancestors G (insert y W)) W P ∧ ¬ P y := by
  refine ⟨?_,fun e => h _ e (ancSelf _ _ (mem_singleton_self _))⟩
  intro c ac i hi ni j hj nj
  by_cases aw : c ∈ ancestors G W
  · exact hc c aw i hi ni j hj nj
  have p : Reaches (under G W) c y := by
    obtain ⟨v,hv,q⟩ := anc_iff_reaches.mp ac
    rcases mem_insert.mp hv with rfl|hv
    · exact (reach_cut_last q).resolve_right aw
    exact (aw (anc_iff_reaches.mpr ⟨_,hv,q⟩)).elim
  have no (k) (hk : k ∈ insert c (G c)) (nk : k ∉ W) : ¬ P k := by
    intro e
    apply h k e
    apply (mem_ancestors_singleton_iff _ _ _).mpr
    rcases mem_insert.mp hk with rfl|hk
    · exact p
    exact p.head (mem_sdiff.mpr ⟨hk,nk⟩)
  exact iff_of_false (no i hi ni) (no j hj nj)

-- For a child s of t outside An(t,A), a path from s through B
-- to y would force an unlikely entry both in the conditioning event
-- and in the interventional outcome. The assignment for P(A | t)
-- can freely use the default value on every descendant of s.
private theorem no_path (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) {b : Fin n}
    (hb' : b ∈ R 2 ∪ R 3) {s : Fin n} (ts : t ∈ G s)
    (ns : s ∉ ancestors G (insert t (R 2))) (sb : Reaches G s b)
    (pa : Reaches G b y) : False := by
  classical
  let w₀ : State n := fun i => if i = t then 0 else 1
  let w₁ : State n := fun _ => 1
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ (v = w₀ i ∧ ∀ j ∈ G i, x j = w₀ j) ∨
      (i ≠ s ∧ v = 1 ∧ ∀ j ∈ G i, x j = 1)
  obtain ⟨r,h⟩ := hG
  have block (x : State n) (xt : x t = 1) (hg : ∀ i, i ≠ t → good i x (x i))
      {u} (p : Reaches G s u) (xu : x u = 1) : False := by
    induction p with
    | refl =>
      have ne : s ≠ t := fun e => lt_irrefl _ (e ▸ h s t ts : r t < r t)
      rcases hg s ne with hd|hd|hd
      · rw [xu] at hd; contradiction
      · have e := hd.2 _ ts; simp [xt,w₀] at e
      · exact hd.1 rfl
    | @tail i j p e ih =>
      have hi : r t < r i := (h s t ts).trans_le (rank_le_reaches h p)
      have hj := hi.trans (h j i e)
      apply ih
      rcases hg j (ne_of_apply_ne r (ne_of_gt hj)) with hd|hd|hd
      · rw [xu] at hd; contradiction
      · exact (hd.2 i e).trans (ite_eq_right (ne_of_apply_ne r (ne_of_gt hi)))
      · exact hd.2.2 _ e

  obtain ⟨ty,ta,tb,_⟩ := apart hr
  have ts' : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
  have ok (i) : good i w₀ (w₀ i) := Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)
  let a : State n := fun i => if Reaches G s i then 3 else 1
  have ag (i) (hi : i ∈ insert t (R 2)) : a i = 1 :=
    ite_eq_right (fun p => ns (anc_iff_reaches.mpr ⟨i,hi,p⟩))
  have ga (i) : good i a (a i) := by
    by_cases h : Reaches G s i
    · exact Or.inl (ite_eq_left h)
    exact Or.inr (Or.inr ⟨fun e => h (e ▸ Relation.ReflTransGen.refl),ite_eq_right h,
      fun j hj => ite_eq_right fun p => h (p.tail hj)⟩)
  refine rare_obstruction ⟨r,h⟩ hr hv good ?_ (fun _ _ => Or.inl rfl) a w₀ w₁ w₀
    (fun i hi => (ag i (mem_insert_of_mem hi)).trans
      (ite_eq_right (ne_of_mem_of_not_mem hi ta)).symm) (fun i hi => (ite_eq_right (α := Fin 4)
      (ne_of_mem_of_not_mem hi ts')).symm) rfl (ag t (mem_insert_self _ _)) ok t s
    (fun i _ => ga i) (Or.inl (ga s))
    (fun i _ => ok i) (fun i hi => Or.inr (Or.inr ⟨hi,rfl,fun _ _ => rfl⟩))
    (Or.inl (ok t)) (Or.inr ?_) ?_
  · intro i x x' h
    funext v
    have e (w : State n) : (∀ j ∈ G i, x j = w j) = (∀ j ∈ G i, x' j = w j) :=
      propext (forall₂_congr fun j hj => by rw [h j hj])
    unfold good
    rw [e, show (∀ j ∈ G i, x j = 1) = (∀ j ∈ G i, x' j = 1) from e w₁]
  · intro x hx hg
    exact block x (hx _ (mem_insert_self _ _)) (fun i _ => hg i) sb (hx _ (mem_insert_of_mem hb'))

  intro x hx hY hg
  exact block x hx hg (sb.trans pa) hY

-- A common source reaching t outside S and y outside S and t
-- would force the same rare entry in the treatment and outcome events.
private theorem common_test (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) {u : Fin n}
    (p : Reaches (under G (R 2 ∪ R 3)) u t)
    (hu : u ∈ ancestors (under G (insert t (R 2 ∪ R 3))) {y}) : False := by
  classical
  obtain ⟨ty,ta,tb,ya,yb,_⟩ := apart hr
  let S := R 2 ∪ R 3
  have nt : t ∉ S := by simp [S,ta,tb]
  have ny : y ∉ insert t S := by simp [S,ty.symm,ya,yb]
  let w : State n := fun i => if i ∈ S then 0 else 1
  let z : State n := fun _ => 0
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ (v = 0 ∧ ∀ j ∈ G i, x j = 0) ∨
      (i ≠ u ∧ v = w i ∧ ∀ j ∈ G i, x j = w j)
  have ok (i) : good i z (z i) := Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)
  have force (x : State n) (i) (e : x i = 1) (h : good i x (x i)) :
      i ≠ u ∧ ∀ j ∈ G i, x j = w j := by
    rcases h with h | h | h
    · rw [e] at h; contradiction
    · rw [e] at h; exact (by decide : (1 : Fin 4) ≠ 0) h.1 |>.elim
    exact ⟨h.1,h.2.2⟩
  have block (x : State n) (xt : x t = w t) (hg : ∀ i, good i x (x i)) : False := by
    have m : ∀ i ∈ ancestors (under G S) {t}, x i = 1 := by
      apply back_prop
      · simpa only [mem_singleton,forall_eq] using xt.trans (ite_eq_right nt)
      intro i h j e
      obtain ⟨ej,nj⟩ := mem_sdiff.mp e
      exact ((force x i h (hg i)).2 j ej).trans (ite_eq_right nj)
    exact (force x u (m _ ((mem_ancestors_singleton_iff _ _ _).mpr p)) (hg u)).1 rfl
  have one i (h : i ≠ u) : good i w (w i) :=
    Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩)
  refine rare_obstruction hG hr hv good ?_ (fun _ _ => Or.inl rfl) w z w z
    (fun _ h => ite_eq_left (mem_union_left _ h)) (fun _ h => ite_eq_left h)
    rfl rfl ok t u one (Or.inr block) (fun i _ => ok i) one
    (Or.inl (ok t)) (Or.inr (fun x hx => block x (hx _ (mem_insert_self _ _)))) ?_
  · intro i x x' h
    funext v
    have e (a : State n) : (∀ j ∈ G i, x j = a j) = (∀ j ∈ G i, x' j = a j) :=
      propext (forall₂_congr fun j hj => by rw [h j hj])
    unfold good
    rw [e w, show (∀ j ∈ G i, x j = 0) = (∀ j ∈ G i, x' j = 0) from e z]
  · intro x _ xy hg
    apply conflict (mem_insert_self _ _) ny hu x
      (xy.trans (ite_eq_right (fun h => ny (mem_insert_of_mem h))))
    intro i _ hi ne
    have d := force x i hi (hg i ne)
    exact ⟨d.1,fun j hj nj => (d.2 _ hj).trans (ite_eq_right (fun h => nj (mem_insert_of_mem h)))⟩

private theorem free_ancestor {u : Fin n} (ny : y ∉ W)
    (hu : u ∈ ancestors (under G W) {y}) : u ∉ W := by
  have f : ∀ i ∈ ancestors (under G W) {y}, i ∉ W := by
    apply back_prop
    · simpa using ny
    exact fun _ _ _ h => (mem_sdiff.mp h).2
  exact f u hu

-- The outcome denominator fixes t and both summed blocks. The
-- treatment side excludes the all-zero assignment. The B side
-- excludes the assignment witnessing the outer weight P(A | t).
private theorem outer_test (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) {u : Fin n}
    (link : Linked G t (R 2 ∪ R 3) u)
    (act : Active G (R 3) (insert t (R 2)) u)
    (hu : u ∈ ancestors (under G (insert t (R 2 ∪ R 3))) {y}) : False := by
  classical
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let S := R 2 ∪ R 3
  have nt : t ∉ S := by simp [S,ta,tb]
  have ny : y ∉ insert t S := by simp [S,ty.symm,ya,yb]
  have free := free_ancestor ny hu
  let a : State n := fun i => if i ∈ R 2 then 0 else if i = t then 1 else 2
  let w : State n := fun i => if i ∈ S then 0 else 1
  let z : State n := fun _ => 0
  let fits (i : Fin n) (x : State n) (v : Fin 4) (d : State n) :=
    v = d i ∧ ∀ j ∈ G i, x j = d j
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ fits i x v a ∨ fits i x v z ∨ (i ≠ u ∧ fits i x v w)
  have ok (i) : good i z (z i) := Or.inr (Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩))
  have ga (i) : good i a (a i) := Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)
  have force (x : State n) (i) (ni : i ∉ insert t S) (e : x i = 1) (h : good i x (x i)) :
      i ≠ u ∧ ∀ j ∈ G i, x j = w j := by
    have it := ne_of_mem_of_not_mem (mem_insert_self t S) ni
    rcases h with h | h | h | h
    · rw [e] at h; contradiction
    · have d := h.1; rw [e] at d; unfold a at d; split_ifs at d <;> first | contradiction | exact (it (by symm; assumption)).elim
    · have d := h.1; rw [e] at d; exact (by decide : (1 : Fin 4) ≠ 0) d |>.elim
    exact ⟨h.1,h.2.2⟩
  refine rare_obstruction hG hr hv good ?_ (fun _ _ => Or.inl rfl) a z w z
    (fun _ h => ite_eq_left h) (fun _ h => ite_eq_left h) rfl (by simp [a,w,ta,nt])
    ok t u (fun i _ => ga i) (Or.inl (ga _)) (fun i _ => ok i)
    (fun i h => Or.inr (Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩)))
    (Or.inl (ok _)) (Or.inr ?_) ?_
  · intro i x x' h
    funext v
    have e (d : State n) : fits i x v d = fits i x' v d := by
      unfold fits
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h j hj])
    simp only [good,e]
  · intro x hx hg
    have nd : ∀ i ∈ ancestors G (insert t S), x i ≠ 3 := by
      apply back_prop
      · intro i hi; rw [hx _ hi]; unfold w; split <;> decide
      intro i hi j hj
      rcases hg i with d | d | d | d
      · exact (hi d).elim
      · rw [d.2 _ hj]; unfold a; split_ifs <;> decide
      · rw [d.2 _ hj]; decide
      · rw [d.2.2 _ hj]; unfold w; split <;> decide
    have all (c) (d : State n) (h : fits c x (x c) d) (i) (hi : i ∈ insert c (G c)) :
        x i = d i := (mem_insert.mp hi).elim (fun e => e.symm ▸ h.1) (h.2 i)
    have nozero : x u ≠ 0 := by
      apply link (fun i => x i ≠ 0)
      · rw [hx _ (mem_insert_self _ _)]; simp [w,nt]
      intro c hc i hi ni j hj nj
      rcases hg c with d | d | d | d
      · exact (nd c hc d).elim
      · have nia : i ∉ R 2 := fun h => ni (mem_union_left _ h)
        have nja : j ∉ R 2 := fun h => nj (mem_union_left _ h)
        rw [all c a d _ hi,all c a d _ hj]; unfold a
        rw [ite_eq_right nia,ite_eq_right nja]; split_ifs <;> decide
      · rw [all c z d _ hi,all c z d _ hj]
      · rw [all c w d.2 _ hi,all c w d.2 _ hj]
        unfold w; rw [ite_eq_right ni,ite_eq_right nj]
    have notwo : x u ≠ 2 := by
      apply act (fun i => x i ≠ 2)
      · intro i hi
        rw [hx _ (mem_insert_of_mem (mem_union_right _ hi))]
        unfold w; split <;> decide
      intro c hc i hi ni j hj nj
      rw [union_insert,union_comm (R 3)] at hc
      rcases hg c with d | d | d | d
      · exact (nd c hc d).elim
      · obtain ⟨ei,ai⟩ := not_or.mp (mt mem_insert.mpr ni)
        obtain ⟨ej,aj⟩ := not_or.mp (mt mem_insert.mpr nj)
        rw [all c a d _ hi,all c a d _ hj]; simp [a,ai,aj,ei,ej]
      · rw [all c z d _ hi,all c z d _ hj]
      · rw [all c w d.2 _ hi,all c w d.2 _ hj]; unfold w; split_ifs <;> decide
    have inW := link (fun i => i ∈ ancestors G (insert t S)) (ancSelf _ _ (mem_insert_self _ _))
      (fun c hc i hi _ j hj _ => by
        have s : insert c (G c) ⊆ ancestors G (insert t S) := insert_subset hc (paClosed _ _ hc)
        exact iff_of_true (s hi) (s hj))
    have nothree := nd u inW
    exact (force x u free (by omega) (hg u)).1 rfl
  · intro x _ xy hg
    apply conflict (mem_insert_self _ _) ny hu x
      (xy.trans (ite_eq_right (fun h => ny (mem_insert_of_mem h))))
    intro i ni hi ne
    have d := force x i ni hi (hg i ne)
    exact ⟨d.1,fun j hj nj => (d.2 _ hj).trans (ite_eq_right (fun h => nj (mem_insert_of_mem h)))⟩

-- For the denominator at the copied treatment, the treatment
-- component excludes 0 and the components meeting A exclude 2.
-- For the denominator at the original treatment, the components
-- meeting B force 1 outside t and A.
private def Mark (G : Graph (Fin n)) (t : Fin n) (A : Finset (Fin n)) (u : Fin n) :=
  Linked G t A u ∧ Active G A {t} u

private theorem inner_test (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) {u : Fin n}
    (mark : Mark G t (R 2) u)
    (act : Active G (R 3) (insert t (R 2)) u)
    (hu : u ∈ ancestors (under G (insert t (R 2))) {y}) : False := by
  classical
  obtain ⟨ty,ta,tb,ya,_⟩ := apart hr
  let A := R 2
  let W := insert t A
  have ny : y ∉ W := by simp [W,A,ty.symm,ya]
  let a : State n := fun i => if i ∈ A then 1 else 0
  let b : State n := fun i => if i = t then 1 else 2
  let w : State n := fun _ => 1
  let v : State n := fun i => if i = t then 0 else 1
  let high (i : Fin n) (d : Fin 4) := d = 1 ∨ (i = t ∧ d = 0)
  let fits (i : Fin n) (x : State n) (v : Fin 4) (z : State n) :=
    v = z i ∧ ∀ j ∈ G i, x j = z j
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ fits i x v a ∨ fits i x v b ∨
      (i ≠ u ∧ high i v ∧ ∀ j ∈ G i, high j (x j))
  have one i (h : i ≠ u) : good i w (w i) :=
    Or.inr (Or.inr (Or.inr ⟨h,Or.inl rfl,fun _ _ => Or.inl rfl⟩))
  have vh i : high i (v i) := by by_cases e : i = t <;> simp [v,high,e]
  have two i (h : i ≠ u) : good i v (v i) :=
    Or.inr (Or.inr (Or.inr ⟨h,vh _,fun _ _ => vh _⟩))
  have free := free_ancestor ny hu
  have force (x : State n) (i) (ni : i ∉ W) (e : x i = 1) (h : good i x (x i)) :
      i ≠ u ∧ ∀ j ∈ G i, high j (x j) := by
    have d : i ≠ t ∧ i ∉ A := not_or.mp (mt mem_insert.mpr ni)
    rcases h with h | h | h | h
    · rw [e] at h; contradiction
    · simp [fits,a,d.2,e] at h
    · simp [fits,b,d.1,e] at h
    exact ⟨h.1,h.2.2⟩
  have nd (x : State n) (hg : ∀ i, good i x (x i)) (U : Finset (Fin n))
      (hx : ∀ i ∈ U, x i ≠ 3) : ∀ i ∈ ancestors G U, x i ≠ 3 := by
    apply back_prop _ _ _ hx
    intro i hi j hj
    rcases hg i with d | d | d | d
    · exact (hi d).elim
    · rw [d.2 _ hj]; unfold a; split <;> decide
    · rw [d.2 _ hj]; unfold b; split <;> decide
    · rcases d.2.2 j hj with h|⟨_,h⟩ <;> rw [h] <;> decide
  have all (x : State n) (c) (z : State n) (h : fits c x (x c) z) (i)
      (hi : i ∈ insert c (G c)) : x i = z i :=
    (mem_insert.mp hi).elim (fun e => e.symm ▸ h.1) (h.2 i)
  have highAll (x : State n) (c) (h : high c (x c) ∧ ∀ j ∈ G c, high j (x j))
      (i) (hi : i ∈ insert c (G c)) : high i (x i) :=
    (mem_insert.mp hi).elim (fun e => e.symm ▸ h.1) (h.2 i)
  have impossible (x : State n) (hx : ∀ i ∈ W, x i = w i)
      (hg : ∀ i, good i x (x i)) : False := by
    have nd := nd x hg W (fun i hi => by rw [hx _ hi]; decide)
    have all := all x
    have full (c) (h : high c (x c) ∧ ∀ j ∈ G c, high j (x j))
        (i) (hi : i ∈ insert c (G c)) : x i = 1 := by
      rcases highAll x c h i hi with h|⟨rfl,_⟩
      · exact h
      exact hx _ (mem_insert_self _ _)
    have nozero : x u ≠ 0 := by
      apply mark.1 (fun i => x i ≠ 0)
      · rw [hx _ (mem_insert_self _ _)]; decide
      intro c hc i hi ni j hj nj
      rcases hg c with d | d | d | d
      · exact (nd c hc d).elim
      · rw [all c a d _ hi,all c a d _ hj]; unfold a; rw [ite_eq_right ni,ite_eq_right nj]
      · rw [all c b d _ hi,all c b d _ hj]; unfold b; split_ifs <;> decide
      · rw [full c d.2 _ hi,full c d.2 _ hj]
    have notwo : x u ≠ 2 := by
      apply mark.2 (fun i => x i ≠ 2)
      · intro i hi; rw [hx _ (mem_insert_of_mem hi)]; decide
      intro c hc i hi ni j hj nj
      rw [union_comm,singleton_union] at hc
      simp only [mem_singleton] at ni nj
      rcases hg c with d | d | d | d
      · exact (nd c hc d).elim
      · rw [all c a d _ hi,all c a d _ hj]; unfold a; split_ifs <;> decide
      · rw [all c b d _ hi,all c b d _ hj]; unfold b; rw [ite_eq_right ni,ite_eq_right nj]
      · rw [full c d.2 _ hi,full c d.2 _ hj]
    have inW := mark.1 (fun i => i ∈ ancestors G W) (ancSelf _ _ (mem_insert_self _ _))
      (fun c hc i hi _ j hj _ => by
        have s : insert c (G c) ⊆ ancestors G W := insert_subset hc (paClosed _ _ hc)
        exact iff_of_true (s hi) (s hj))
    have nothree := nd u inW
    exact (force _ _ free (by omega) (hg u)).1 rfl
  have ga (i) : good i a (a i) := Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)
  have ts : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
  refine rare_obstruction hG hr hv good ?_ (fun _ _ => Or.inl rfl) a w v b
    (fun _ h => ite_eq_left h) (fun _ h => ite_eq_right (ne_of_mem_of_not_mem h ts))
    (ite_eq_left rfl) (by simp [v,a,A,ta])
    (fun _ => Or.inr (Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)))
    u u (fun i _ => ga i) (Or.inl (ga u)) one two (Or.inr impossible) (Or.inr ?_) ?_
  · intro i x x' h
    funext v
    have e (z : State n) : fits i x v z = fits i x' v z := by
      unfold fits
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h j hj])
    have g : (∀ j ∈ G i, high j (x j)) = (∀ j ∈ G i, high j (x' j)) :=
      propext (forall₂_congr fun j hj => by rw [h j hj])
    simp only [good,e,g]
  · intro x hx hg
    have na := nd x hg (insert t (R 2 ∪ R 3)) (fun i hi => by
      rw [hx _ hi]; unfold v; split <;> decide)
    have m : x u = 1 := by
      apply act (fun i => x i = 1)
      · intro i hi
        rw [hx _ (mem_insert_of_mem (mem_union_right _ hi))]
        exact ite_eq_right (ne_of_mem_of_not_mem hi tb)
      intro c hc i hi ni j hj nj
      rw [union_insert,union_comm (R 3)] at hc
      obtain ⟨ei,ai⟩ := not_or.mp (mt mem_insert.mpr ni)
      obtain ⟨ej,aj⟩ := not_or.mp (mt mem_insert.mpr nj)
      rcases hg c with d | d | d | d
      · exact (na c hc d).elim
      · rw [all x c a d _ hi,all x c a d _ hj]; simp [a,A,ai,aj]
      · rw [all x c b d _ hi,all x c b d _ hj]; simp [b,ei,ej]
      · exact iff_of_true ((highAll x c d.2 i hi).resolve_right (fun h => ei h.1))
          ((highAll x c d.2 j hj).resolve_right (fun h => ej h.1))
    exact (force _ _ free m (hg u)).1 rfl
  · intro x _ xy hg
    apply conflict (mem_insert_self _ _) ny hu x (xy.trans (ite_eq_right ty.symm))
    intro i ni hi ne
    have d := force x i ni hi (hg i ne)
    exact ⟨d.1,fun j hj nj => (d.2 j hj).resolve_right (fun e => nj (mem_insert.mpr (.inl e.1)))⟩

-- Pairs of colors. For each assignment there is a different set
-- of fixed variables in whose complement the color propagates.
private def Outer (G : Graph (Fin n)) (t : Fin n) (A B : Finset (Fin n)) (i : Fin n) :=
  Linked G t (A ∪ B) i ∧ Active G B (insert t A) i

private def Inner (G : Graph (Fin n)) (t : Fin n) (A B : Finset (Fin n)) (i : Fin n) :=
  Mark G t A i ∧ Active G B (insert t A) i

private theorem active_cl (G : Graph (Fin n)) (A B : Finset (Fin n)) :
    ClosedAt G (ancestors G (A ∪ B)) B (Active G A B) :=
  fun _ hc _ hi ni _ hj nj => ⟨active_step hc hi ni hj nj,active_step hc hj nj hi ni⟩

private theorem linked_cl (G : Graph (Fin n)) (t : Fin n) (A : Finset (Fin n)) :
    ClosedAt G (ancestors G (insert t A)) A (Linked G t A) :=
  fun _ hc _ hi ni _ hj nj => ⟨link_step hc hi ni hj nj,link_step hc hj nj hi ni⟩

private theorem mark_cl (G : Graph (Fin n)) (t : Fin n) (A : Finset (Fin n)) :
    ClosedOn G (insert t A) (Mark G t A) := by
  intro c hc i hi ni j hj nj
  obtain ⟨it,ia⟩ := not_or.mp (mt mem_insert.mpr ni)
  obtain ⟨jt,ja⟩ := not_or.mp (mt mem_insert.mpr nj)
  have ac : c ∈ ancestors G (A ∪ {t}) := by rw [union_comm,singleton_union]; exact hc
  exact and_congr (linked_cl G t A c hc i hi ia j hj ja)
    (active_cl G A {t} c ac i hi (by simpa) j hj (by simpa))

private theorem b_cl (G : Graph (Fin n)) (t : Fin n) (A B : Finset (Fin n)) :
    ClosedAt G (ancestors G (insert t (A ∪ B))) (insert t A) (Active G B (insert t A)) := by
  have e := active_cl G B (insert t A)
  rw [union_insert,union_comm B] at e
  exact e

private theorem outer_color (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (es : S = R 2 ∪ R 3) :
    ClosedAt G (ancestors G (insert y (insert t S))) (insert t S) (Outer G t (R 2) (R 3)) ∧
      ¬ Outer G t (R 2) (R 3) y := by
  subst S
  refine extend_color ?_ (fun _ h => outer_test hG hr hv h.1 h.2)
  intro c hc i hi ni j hj nj
  have sub : insert t (R 2) ⊆ insert t (R 2 ∪ R 3) := insert_subset_insert _ subset_union_left
  exact and_congr (linked_cl G t _ c hc i hi (fun h => ni (mem_insert_of_mem h))
    j hj (fun h => nj (mem_insert_of_mem h)))
    (b_cl G t (R 2) (R 3) c hc i hi (mt (@sub i) ni) j hj (mt (@sub j) nj))

private theorem inner_color (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    ClosedAt G (ancestors G (insert y (insert t (R 2)))) (insert t (R 2))
      (Inner G t (R 2) (R 3)) ∧ ¬ Inner G t (R 2) (R 3) y := by
  refine extend_color ?_ (fun _ h => inner_test hG hr hv h.1 h.2)
  intro c hc i hi ni j hj nj
  exact and_congr (mark_cl G t _ c hc i hi ni j hj nj)
    (b_cl G t (R 2) (R 3) c (anc_sub hc (insert_subset_insert _ subset_union_left))
      i hi ni j hj nj)

-- Uncondition a sink whose unconditioned parents all have the same color.
private theorem sink_sep (cl : ClosedAt G L W P)
    (sub : ancestors G (X ∪ {a} ∪ Z) ⊆ L)
    (sink : ∀ c ∈ ancestors G (X ∪ {a} ∪ Z), a ∉ G c)
    (pa : ∀ i ∈ G a, i ∉ W → P i)
    (neg : ∀ i ∈ X, i ≠ a ∧ ¬ P i)
    (cond : ∀ i ∈ W, i ≠ a → i ∈ Z) : DSep G X {a} Z := by
  apply sep_coloring (fun i => ¬ (i = a ∨ P i))
    (fun i hi => not_or.mpr (neg i hi)) (by simp)
  intro c hc i hi ni j hj nj
  apply not_congr
  by_cases ca : c = a
  · subst c
    have yes k (hk : k ∈ insert a (G a)) (nk : k ∉ Z) : k = a ∨ P k := by
      by_cases e : k = a
      · exact Or.inl e
      exact Or.inr (pa k ((mem_insert.mp hk).resolve_left e) (fun m => nk (cond k m e)))
    exact iff_of_true (yes _ hi ni) (yes _ hj nj)
  have no k (hk : k ∈ insert c (G c)) (nk : k ∉ Z) : k ≠ a ∧ k ∉ W := by
    have e : k ≠ a := by
      rintro rfl
      exact (mem_insert.mp hk).elim (Ne.symm ca) (sink _ hc)
    exact ⟨e,fun m => nk (cond k m e)⟩
  obtain ⟨ei,ui⟩ := no i hi ni
  obtain ⟨ej,uj⟩ := no j hj nj
  simp only [ei,ej,false_or]
  exact cl _ (sub hc) _ hi ui _ hj uj

private theorem no_sink (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (es : S = R 2 ∪ R 3)
    (ha : a ∈ S) (hb : a ∈ R 3) (dep : Both G t y S a)
    (sink : ∀ c ∈ ancestors G (insert y (insert t S)), a ∉ G c) : False := by
  obtain ⟨_,ta,tb,ya,yb,ab⟩ := apart hr
  have nt : t ∉ S := by simp [es,ta,tb]
  have ny : y ∉ S := by simp [es,ya,yb]
  obtain ⟨cl,out⟩ := outer_color hG hr hv es
  obtain ⟨p,hp,np,lp⟩ := sink_parent ha nt
    (fun _ h => sink _ (anc_sub h (subset_insert _ _))) dep.1
  have eq : {y} ∪ {a} ∪ insert t (S \ {a}) = insert y (insert t S) := by
    rw [union_assoc,singleton_union,singleton_union,insert_comm a t,← erase_eq,insert_erase ha]
  apply dep.2
  apply sink_sep cl (by rw [eq]) (by rw [eq]; exact sink)
  · intro i hi ni
    subst S
    constructor
    · exact link_step (ancSelf _ _ (mem_insert_of_mem ha)) (mem_insert_of_mem hp) np
        (mem_insert_of_mem hi) (fun h => ni (mem_insert_of_mem h)) lp
    · have na : a ∉ insert t (R 2) := by
        simp [ne_of_mem_of_not_mem hb tb,disjoint_right.mp ab hb]
      have sub : insert t (R 2) ⊆ insert t (R 2 ∪ R 3) :=
        insert_subset_insert _ subset_union_left
      exact (b_cl G t (R 2) (R 3) a (ancSelf _ _ (mem_insert_of_mem ha)) a (mem_insert_self _ _) na
        i (mem_insert_of_mem hi) (mt (@sub i) ni)).mp (active_of_mem hb)
  · simpa using And.intro (ne_of_mem_of_not_mem ha ny).symm out
  · intro i hi ne
    exact mem_insert.mpr ((mem_insert.mp hi).imp_right fun h => mem_sdiff.mpr ⟨h,by simp [ne]⟩)

-- Select a last vertex among a forward-closed set of summed vertices.
private theorem last_vertex (hG : Acyclic G) (bad : Fin n → Prop)
    (fwd : ∀ i j, bad i → Reaches G i j → bad j)
    (nt : ∀ i ∈ S, bad i → Reaches G i t → False)
    (ny : ∀ i ∈ S, bad i → Reaches G i y → False)
    (ex : ∃ i ∈ S, bad i) :
    ∃ a ∈ S, bad a ∧ ∀ c ∈ ancestors G (insert y (insert t S)), a ∉ G c := by
  classical
  obtain ⟨r,le⟩ := hG
  obtain ⟨a,ha,hm⟩ := (S.filter bad).exists_max_image r (by
    obtain ⟨i,hi,h⟩ := ex
    exact ⟨i,mem_filter.mpr ⟨hi,h⟩⟩)
  obtain ⟨ha,ba⟩ := mem_filter.mp ha
  refine ⟨a,ha,ba,?_⟩
  intro c hc e
  obtain ⟨z,hz,q⟩ := anc_iff_reaches.mp hc
  have p : Reaches G a z := q.head e
  rcases mem_insert.mp hz with rfl|hz
  · exact ny a ha ba p
  rcases mem_insert.mp hz with rfl|hz
  · exact nt a ha ba p
  exact not_lt_of_ge (hm z (mem_filter.mpr ⟨hz,fwd a z ba p⟩))
    ((le c a e).trans_le (rank_le_reaches le q))

private theorem ancestry (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (es : S = R 2 ∪ R 3) :
    ancestors G (insert y (insert t S)) ⊆ ancestors G (insert y (insert t (R 2))) := by
  let L := ancestors G (insert y (insert t (R 2)))
  have sub : S ⊆ L := by
    by_contra hn
    obtain ⟨a,ha,ba,sink⟩ := last_vertex (t := t) (y := y) (S := S) hG (fun i => i ∉ L)
      (fun _ _ h p e => h (anc_trans p e))
      (fun _ _ h p => h (anc_trans p (ancSelf _ _ (by simp))))
      (fun _ _ h p => h (anc_trans p (ancSelf _ _ (by simp))))
      (by exact not_subset.mp hn)
    have hb := (mem_union.mp (es ▸ ha : a ∈ R 2 ∪ R 3)).resolve_left
      (fun m => ba (ancSelf _ _ (mem_insert_of_mem (mem_insert_of_mem m))))
    exact no_sink hG hr hv es ha hb (by rw [es]; exact red.1 a hb) sink
  intro i hi
  obtain ⟨v,hv',p⟩ := anc_iff_reaches.mp hi
  apply anc_trans p
  rcases mem_insert.mp hv' with rfl|hv'
  · exact ancSelf _ _ (mem_insert_self _ _)
  rcases mem_insert.mp hv' with rfl|hv'
  · exact ancSelf _ _ (mem_insert_of_mem (mem_insert_self _ _))
  exact sub hv'

private theorem unmarked (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) {b : Fin n} (hb : b ∈ R 3) :
    ¬ Mark G t (R 2) b := by
  obtain ⟨_,_,tb,_,_,ab⟩ := apart hr
  obtain ⟨cl,ny⟩ := inner_color hG hr hv
  intro m
  apply (red.1 b hb).2
  have im : Inner G t (R 2) (R 3) b := ⟨m,active_of_mem hb⟩
  apply sep_coloring (fun i => ¬ Inner G t (R 2) (R 3) i) (by simpa using ny) (by simpa using im)
  intro c hc i hi ni j hj nj
  have bs : b ∈ R 2 ∪ R 3 := mem_union_right _ hb
  have eq : {y} ∪ {b} ∪ insert t ((R 2 ∪ R 3) \ {b}) = insert y (insert t (R 2 ∪ R 3)) := by
    rw [union_assoc,singleton_union,singleton_union,insert_comm b t,← erase_eq,insert_erase bs]
  rw [eq] at hc
  have sub : insert t (R 2) ⊆ insert t ((R 2 ∪ R 3) \ {b}) := by
    apply insert_subset_insert
    intro i hi
    exact mem_sdiff.mpr ⟨mem_union_left _ hi,mt mem_singleton.mp
      (ne_of_mem_of_not_mem hi (disjoint_right.mp ab hb))⟩
  exact not_congr (cl c (ancestry hG hr hv red rfl hc) i hi (mt (@sub i) ni) j hj (mt (@sub j) nj))

private theorem anc_lift {J : Graph (Fin n)} (sub : J.Sub G) {i : Fin n}
    (hi : i ∈ ancestors J S) : i ∈ ancestors G S := by
  obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hi
  exact anc_iff_reaches.mpr ⟨v,hv,reaches_sub sub p⟩

private theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ h => (mem_sdiff.mp h).1

-- A directed path into a block, avoiding the conditioning variables,
-- lies in its active component.
private theorem active_anc (d : Disjoint A W) {i : Fin n}
    (hi : i ∈ ancestors (under G W) A) : Active G A W i := by
  have step : ∀ j ∈ ancestors (under G W) A,
      j ∈ ancestors G (A ∪ W) ∧ j ∉ W ∧ Active G A W j := by
    apply back_prop
    · intro j hj
      exact ⟨ancSelf _ _ (mem_union_left _ hj), disjoint_left.mp d hj,active_of_mem hj⟩
    intro k hk j e
    obtain ⟨ej,nj⟩ := mem_sdiff.mp e
    exact ⟨paClosed _ _ hk.1 ej,nj,active_step hk.1 (mem_insert_self _ _) hk.2.1
      (mem_insert_of_mem ej) nj hk.2.2⟩
  exact (step i hi).2.2

-- Every additional family in An(t,A,B) outside An(t,A) meets the
-- B component through an unconditioned path.
private theorem extra_family (hr : Binding R t y) {c : Fin n}
    (hc : c ∈ ancestors G (insert t (R 2 ∪ R 3)))
    (nc : c ∉ ancestors G (insert t (R 2))) :
    ∀ i ∈ insert c (G c), i ∉ insert t (R 2) → Active G (R 3) (insert t (R 2)) i := by
  obtain ⟨_,_,tb,_,_,ab⟩ := apart hr
  have nx : c ∉ insert t (R 2) := fun h => nc (ancSelf _ _ h)
  obtain ⟨b,hb,p⟩ := anc_iff_reaches.mp hc
  have hb' : b ∈ R 3 := by
    rcases mem_insert.mp hb with e|h
    · exact (nc (anc_iff_reaches.mpr ⟨_,mem_insert.mpr (.inl e),p⟩)).elim
    exact (mem_union.mp h).resolve_left fun e =>
      nc (anc_iff_reaches.mpr ⟨_,mem_insert_of_mem e,p⟩)
  have act : Active G (R 3) (insert t (R 2)) c :=
    active_anc (disjoint_insert_right.mpr ⟨tb,ab.symm⟩)
      (anc_iff_reaches.mpr ⟨b,hb',(reach_cut_last p).resolve_right nc⟩)
  intro i hi ni
  exact (b_cl G t (R 2) (R 3) c hc c (mem_insert_self _ _) nx i hi ni).mp act

private theorem marked_cl (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) :
    ClosedAt G (ancestors G (insert t (R 2 ∪ R 3))) (insert t (R 2)) (Mark G t (R 2)) := by
  intro c hc i hi ni j hj nj
  by_cases h : c ∈ ancestors G (insert t (R 2))
  · exact mark_cl _ _ _ c h i hi ni j hj nj
  have a := extra_family hr hc h
  have b := ancestry hG hr hv red rfl (anc_sub hc (subset_insert _ _))
  have e := (inner_color hG hr hv).1 c b i hi ni j hj nj
  exact ⟨fun m => (e.mp ⟨m,a i hi ni⟩).1,fun m => (e.mpr ⟨m,a j hj nj⟩).1⟩

-- Every child of t relevant to the two blocks must lead to A.
private theorem child_active (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) {c : Fin n}
    (hc : c ∈ ancestors G (insert t (R 2 ∪ R 3))) (tc : t ∈ G c) :
    c ∈ ancestors G (insert t (R 2)) ∧ Active G (R 2) {t} c := by
  have ct := mem_parent_no_reverse hG tc
  have ac : c ∈ ancestors G (insert t (R 2)) := by
    by_contra hn
    obtain ⟨b,hb,p⟩ := anc_iff_reaches.mp hc
    have bs := (mem_insert.mp hb).resolve_left (fun e => ct (e ▸ p))
    have h := ancestry hG hr hv red rfl (ancSelf _ _ (mem_insert_of_mem hb))
    obtain ⟨v,he,q⟩ := anc_iff_reaches.mp h
    rcases mem_insert.mp he with rfl|he
    · exact no_path hG hr hv bs tc hn p q
    exact hn (anc_iff_reaches.mpr ⟨v,he,p.trans q⟩)
  obtain ⟨v,hv',p⟩ := anc_iff_reaches.mp ac
  have va := (mem_insert.mp hv').resolve_left (fun e => ct (e ▸ p))
  exact ⟨ac,active_anc (disjoint_singleton_right.mpr (apart hr).2.1)
    (anc_iff_reaches.mpr ⟨v,va,reach_cut_out_of_no_reaches p ct⟩)⟩

-- If every retained parent of t is active, the marked components
-- separate t from B given A. This includes the graph with t randomized.
private theorem cut (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    {J : Graph (Fin n)} (sub : J.Sub G)
    (parents : ∀ i ∈ J t, Active G (R 2) {t} i)
    (xb : X ⊆ R 3) (az : R 2 ⊆ Z) (xz : X ∪ Z = R 2 ∪ R 3) : DSep J {t} X Z := by
  obtain ⟨_,ta,tb,_,_,_⟩ := apart hr
  apply sep_coloring (fun i => i = t ∨ Mark G t (R 2) i) (by simp)
    (fun i hi => not_or.mpr ⟨ne_of_mem_of_not_mem (xb hi) tb,unmarked hG hr hv red (xb hi)⟩)
  intro c hc i hi ni j hj nj
  rw [union_assoc,xz,singleton_union] at hc
  have ac := anc_lift sub hc
  have f : insert c (J c) ⊆ insert c (G c) := insert_subset_insert _ (sub c)
  by_cases e : t ∈ insert c (J c)
  · have yes (k) (hk : k ∈ insert c (J c)) (nk : k ∉ Z) :
        k = t ∨ Mark G t (R 2) k := by
      by_cases kt : k = t
      · exact Or.inl kt
      right
      have ka : k ∉ R 2 := fun h => nk (az h)
      rcases mem_insert.mp e with e|e
      · subst c
        exact ⟨link_step (ancSelf _ _ (mem_insert_self t (R 2))) (mem_insert_self _ _) ta
          (f hk) ka (link_self _ _ _),parents k ((mem_insert.mp hk).resolve_left kt)⟩
      obtain ⟨ca,act⟩ := child_active hG hr hv red ac (sub c e)
      have ct : c ≠ t := fun h => mem_parent_no_reverse hG (sub c e) (by rw [h])
      refine ⟨link_step ca (mem_insert_of_mem (sub c e)) ta (f hk) ka (link_self _ _ _),?_⟩
      rw [← singleton_union,union_comm] at ca
      exact active_step ca (mem_insert_self _ _) (by simpa) (f hk) (by simpa) act
    exact iff_of_true (yes _ hi ni) (yes _ hj nj)
  have free (k) (hk : k ∈ insert c (J c)) (nk : k ∉ Z) :
      k ≠ t ∧ k ∉ insert t (R 2) := by
    have kt := ne_of_mem_of_not_mem hk e
    exact ⟨kt,mt mem_insert.mp (not_or.mpr ⟨kt,fun h => nk (az h)⟩)⟩
  obtain ⟨it,fw⟩ := free _ hi ni
  obtain ⟨jt,gw⟩ := free _ hj nj
  simp only [it,jt,false_or]
  exact marked_cl hG hr hv red c ac i (f hi) fw j (f hj) gw

-- The parents are a clique in the moral graph. If one met the
-- A component then all would, and every b could be removed.
private theorem no_active_parent (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) :
    ∀ i ∈ G t, ¬ Active G (R 2) {t} i := by
  intro i hi ai
  obtain ⟨b,hb⟩ : (R 3).Nonempty := by
    by_contra he
    have e := red.2 (not_nonempty_iff_eq_empty.mp he)
    rw [e] at ai
    exact ai (fun _ => False) (by simp) (by intros; rfl)
  have nt (j) (hj : j ∈ G t) : j ∉ ({t} : Finset _) := by
    intro h
    have e := mem_singleton.mp h
    exact mem_parent_no_reverse hG hj (by rw [e])
  have all (j) (hj : j ∈ G t) : Active G (R 2) {t} j :=
    active_step (ancSelf _ _ (mem_union_right _ (mem_singleton_self t)))
      (mem_insert_of_mem hi) (nt i hi) (mem_insert_of_mem hj) (nt j hj) ai
  apply (red.1 b hb).1
  have bs := mem_union_right (R 2) hb
  refine cut hG hr hv red (fun _ => Subset.rfl) all (singleton_subset_iff.mpr hb) ?_ ?_
  · intro a ha
    exact mem_sdiff.mpr ⟨mem_union_left _ ha,mt mem_singleton.mp
      (ne_of_mem_of_not_mem ha (disjoint_right.mp (apart hr).2.2.2.2.2 hb))⟩
  · rw [singleton_union,← erase_eq,insert_erase bs]

private theorem sep_A (hr : Binding R t y)
    (np : ∀ i ∈ G t, ¬ Active G (R 2) {t} i) :
    DSep (under G {t}) {t} (R 2) ∅ := by
  apply sep_coloring (fun i => i = t ∨ ¬ Active G (R 2) {t} i) (by simp)
  · intro i hi
    exact not_or.mpr ⟨ne_of_mem_of_not_mem hi (apart hr).2.1,not_not.mpr (active_of_mem hi)⟩
  intro c hc i hi _ j hj _
  have sub := sub_under G {t}
  have ac := anc_lift sub hc
  rw [union_empty,union_comm] at ac
  have f : insert c (under G {t} c) ⊆ insert c (G c) := insert_subset_insert _ (sub c)
  by_cases ct : c = t
  · subst c
    have yes k (hk : k ∈ insert t (G t)) : k = t ∨ ¬ Active G (R 2) {t} k :=
      (mem_insert.mp hk).imp_right (np k)
    exact iff_of_true (yes _ (f hi)) (yes _ (f hj))
  have ne k (hk : k ∈ insert c (under G {t} c)) : k ≠ t := by
    rcases mem_insert.mp hk with rfl|e
    · exact ct
    exact mt mem_singleton.mpr (mem_sdiff.mp e).2
  simp only [ne i hi,ne j hj,false_or]
  exact not_congr (active_cl _ _ _ c ac i (f hi) (mt mem_singleton.mp (ne i hi))
    j (f hj) (mt mem_singleton.mp (ne j hj)))

private theorem to_t (hr : Binding R t y) {i : Fin n}
    (hi : i ∈ ancestors G (insert t (R 2 ∪ R 3)))
    (na : ¬ Active G (R 2) {t} i) (nb : ¬ Active G (R 3) (insert t (R 2)) i) :
    Reaches (under G (R 2 ∪ R 3)) i t := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  have noS (v) (h : v ∈ R 2 ∪ R 3) (p : Reaches (under G {t}) i v) : False := by
    have forbid (a) (ha : a ∈ R 2) (q : Reaches (under G {t}) i a) : False :=
      na (active_anc (disjoint_singleton_right.mpr ta) (anc_iff_reaches.mpr ⟨a,ha,q⟩))
    have vb := (mem_union.mp h).resolve_left (fun va => forbid _ va p)
    rcases reach_under_or_through (R 2) p with q|⟨a,ha,q,_⟩
    · have sub : (under (under G {t}) (R 2)).Sub (under G (insert t (R 2))) := by
        intro j k hk
        simpa only [under,mem_sdiff,mem_singleton,mem_insert,not_or,and_assoc] using hk
      exact nb (active_anc (disjoint_insert_right.mpr ⟨tb,ab.symm⟩)
        (anc_iff_reaches.mpr ⟨v,vb,reaches_sub sub q⟩))
    exact forbid _ ha q
  obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp (ancCut (Or.inl (mem_insert_self _ _)) hi)
  have vt := (mem_insert.mp hv).resolve_right (fun e => noS _ e p)
  subst v
  rcases reach_under_or_through (R 2 ∪ R 3) p with q|⟨a,ha,q,_⟩
  · exact reaches_sub (fun _ _ e => mem_sdiff.mpr
      ⟨(mem_sdiff.mp (mem_sdiff.mp e).1).1,(mem_sdiff.mp e).2⟩) q
  exact (noS _ ha q).elim

-- On the treatment side, keep components meeting B and components
-- missing A. Their paths to y are excluded by the two outer tests.
private def Back (G : Graph (Fin n)) (t : Fin n) (A B : Finset (Fin n)) (i : Fin n) :=
  i = t ∨ (Linked G t (A ∪ B) i ∧ (Active G B (insert t A) i ∨ ¬ Active G A {t} i))

private theorem back_cl (hr : Binding R t y) :
    ClosedOn G (insert t (R 2 ∪ R 3)) (Back G t (R 2) (R 3)) := by
  intro c hc i hi ni j hj nj
  obtain ⟨it,is'⟩ := not_or.mp (mt mem_insert.mpr ni)
  obtain ⟨jt,js⟩ := not_or.mp (mt mem_insert.mpr nj)
  have sub : insert t (R 2) ⊆ insert t (R 2 ∪ R 3) := insert_subset_insert _ subset_union_left
  have ai := mt (@sub i) ni
  have aj := mt (@sub j) nj
  simp only [Back,it,jt,false_or]
  apply and_congr (linked_cl G t _ c hc i hi is' j hj js)
  by_cases h : c ∈ ancestors G (insert t (R 2))
  · rw [← singleton_union,union_comm] at h
    exact or_congr (b_cl G t _ _ c hc i hi ai j hj aj)
      (not_congr (active_cl _ _ _ c h i hi (by simpa) j hj (by simpa)))
  have d := extra_family hr hc h
  exact iff_of_true (Or.inl (d i hi ai)) (Or.inl (d j hj aj))

private theorem back_color (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (es : S = R 2 ∪ R 3) :
    ClosedAt G (ancestors G (insert y (insert t S))) (insert t S) (Back G t (R 2) (R 3)) ∧
      ¬ Back G t (R 2) (R 3) y := by
  subst S
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  apply extend_color (back_cl hr)
  intro i m hu
  have free := free_ancestor (by simp [ty.symm,ya,yb]) hu
  obtain ⟨link,h⟩ := m.resolve_left (fun e => free (mem_insert.mpr (.inl e)))
  have nb : ¬ Active G (R 3) (insert t (R 2)) i := fun a => outer_test hG hr hv link a hu
  have hi := link (fun j => j ∈ ancestors G (insert t (R 2 ∪ R 3)))
    (ancSelf _ _ (mem_insert_self _ _)) (fun c hc u u' _ v v' _ => by
      have s : insert c (G c) ⊆ ancestors G (insert t (R 2 ∪ R 3)) := insert_subset hc (paClosed _ _ hc)
      exact iff_of_true (s u') (s v'))
  exact common_test hG hr hv (to_t hr hi (h.resolve_left nb) nb) hu

private theorem backdoor (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (np : ∀ i ∈ G t, ¬ Active G (R 2) {t} i) (es : S = R 2 ∪ R 3) :
    DSep (under G {t}) {t} {y} S := by
  obtain ⟨cl,ny⟩ := back_color hG hr hv es
  apply sep_coloring (Back G t (R 2) (R 3)) (by simp [Back]) (by simpa using ny)
  intro c hc i hi ni j hj nj
  have sub := sub_under G {t}
  have a : c ∈ ancestors G (insert y (insert t S)) := by
    obtain ⟨v,hv',p⟩ := anc_iff_reaches.mp hc
    apply anc_iff_reaches.mpr
    exact ⟨v,by rw [union_assoc,singleton_union,singleton_union,insert_comm t y] at hv'; exact hv',reaches_sub sub p⟩
  have f : insert c (under G {t} c) ⊆ insert c (G c) := insert_subset_insert _ (sub c)
  by_cases e : c = t
  · subst c
    subst S
    obtain ⟨_,ta,tb,_⟩ := apart hr
    have nt : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
    have ac := ancSelf G (insert t (R 2 ∪ R 3)) (mem_insert_self _ _)
    have yes k (hk : k ∈ insert t (G t)) (nk : k ∉ R 2 ∪ R 3) :
        Back G t (R 2) (R 3) k := by
      rcases mem_insert.mp hk with h|h
      · exact Or.inl h
      exact Or.inr ⟨link_step ac (mem_insert_self _ _) nt hk nk (link_self _ _ _),Or.inr (np k h)⟩
    exact iff_of_true (yes _ (f hi) ni) (yes _ (f hj) nj)
  have aux k (hk : k ∈ insert c (under G {t} c)) (nk : k ∉ S) : k ∉ insert t S := by
    refine mt mem_insert.mp (not_or.mpr ⟨?_,nk⟩)
    rcases mem_insert.mp hk with rfl|p
    · exact e
    exact mt mem_singleton.mpr (mem_sdiff.mp p).2
  exact cl c a i (f hi) (aux i hi ni) j (f hj) (aux j hj nj)

-- In fact step 2 with an empty split suffices on every reduced binding.
private theorem reduced_case (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) : H n G R := by
  have np := no_active_parent hG hr hv red
  have ha := sep_A hr np
  have hy := backdoor hG hr hv np rfl
  have sub : (bar G {t}).Sub G := by intro i; unfold bar; split <;> simp
  have hb : DSep (bar G {t}) {t} (R 3) (R 2) :=
    cut hG hr hv red sub (by simp [bar]) Subset.rfl Subset.rfl (union_comm _ _)
  apply GraphCond.Pruned.base
  refine Or.inr (Or.inr (Or.inl ⟨∅,empty_subset _,?_,Crit.Pruned.base _ trivial⟩))
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty]
  change DSep G ∅ (R 0) ∅ ∧ DSep (under G (R 0)) (R 2 \ ∅) (R 0) ∅ ∧
    DSep (bar G (R 0)) (R 3) (R 0) ((R 2 \ ∅) ∪ ∅) ∧
    DSep (under G (R 0)) (R 1) (R 0) ((R 2 \ ∅) ∪ (R 3 ∪ ∅))
  simp only [sdiff_empty,union_empty,hr.treatment,hr.outcome]
  exact ⟨(sepEmpty G {t} ∅).symm,ha.symm,hb.symm,hy.symm⟩

end Obstacles

theorem necessary : Formula.SetNecessary F H := by
  intro n G hG R t y hr hv
  exact reduce_necessary hG (fun _ h v r => reduced_case hG h v r) hr hv

end Earlier24

namespace Observational
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) {X S K W T Y A B : Finset ι}

-- Split an assignment sum into successive sums over two disjoint blocks.
lemma sum_off_union (h : Disjoint A B) (x : ∀ j, V j)
    (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off (A ∪ B) x, f z = ∑ q ∈ off A x, ∑ z ∈ off B q, f z := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp only [union_empty, off_empty, Finset.sum_singleton]
  | @insert i B hi ih =>
    obtain ⟨hiA, hab⟩ := disjoint_insert_right.mp h
    rw [union_insert, sum_off_insert (by simp [hi, hiA] : i ∉ A ∪ B), ih hab]
    simp only [sum_off_insert hi]

lemma off_agree {z x : ∀ j, V j} (hz : z ∈ off W x) (h : Disjoint W K) :
    ∀ i ∈ K, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_left.mp h.symm hi)

lemma sum_marg_union (f : (∀ j, V j) → ℝ) (h : Disjoint W K)
    (x : ∀ j, V j) :
    ∑ z ∈ off W x, marg f (W ∪ K) z = marg f K x := by
  induction W using Finset.induction_on with
  | empty => simp only [empty_union, off_empty, Finset.sum_singleton]
  | @insert i W hi ih =>
    obtain ⟨hiK, hw⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert f (by simp [hi, hiK] : i ∉ W ∪ K)]
    exact ih hw

-- Intervene on X, observe K, and evaluate the event S.
def pr (X S K : Finset ι) (z : ∀ j, V j) : ℝ :=
  cond (M.doJoint X z) S K z

lemma pr_const (hx : Disjoint W X) (hs : Disjoint W S) (hk : Disjoint W K)
    {z x : ∀ j, V j} (hz : z ∈ off W x) :
    pr M X S K z = pr M X S K x := by
  unfold pr
  rw [M.doJoint_congr X (off_agree hz hx)]
  exact cond_congr _ _ _ (off_agree hz (disjoint_union_right.mpr ⟨hs, hk⟩))

lemma pr_empty (X K : Finset ι) (z : ∀ j, V j) : pr M X ∅ K z = 1 := by
  rw [pr, cond, empty_union, div_self (M.marg_doJoint_pos X K z).ne']

lemma pr_chain (X W S K : Finset ι) (z : ∀ j, V j) :
    pr M X W K z * pr M X S (W ∪ K) z = pr M X (W ∪ S) K z := by
  unfold pr cond
  rw [union_left_comm S W K, union_assoc W S K, div_mul_div_comm,
    mul_comm (marg _ K z), mul_div_mul_left _ _ (M.marg_doJoint_pos X (W ∪ K) z).ne']

lemma pr_marg (hx : Disjoint W X) (hs : Disjoint W S) (hk : Disjoint W K)
    (x : ∀ j, V j) :
    ∑ z ∈ off W x, pr M X (W ∪ S) K z = pr M X S K x := by
  unfold pr cond
  rw [union_assoc W S K, ← sum_marg_union (M.doJoint X x)
    (disjoint_union_right.mpr ⟨hs, hk⟩) x, Finset.sum_div]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [M.doJoint_congr X (off_agree hz hx), marg_congr _ K (off_agree hz hk)]

lemma pr_total (hx : Disjoint W X) (hs : Disjoint W S) (hk : Disjoint W K)
    (x : ∀ j, V j) :
    pr M X S K x = ∑ z ∈ off W x, pr M X W K z * pr M X S (W ∪ K) z := by
  simp only [pr_chain, pr_marg M hx hs hk]

lemma pr_norm (hx : Disjoint W X) (hk : Disjoint W K) (x : ∀ j, V j) :
    ∑ z ∈ off W x, pr M X W K z = 1 := by
  simpa only [union_empty, pr_empty] using pr_marg M hx (disjoint_empty_right W) hk x

def avg (T A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off T x, pr M ∅ B (T ∪ A) z * pr M ∅ T ∅ z

def expr (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, pr M ∅ A T z *
    (pr M ∅ Y (T ∪ (A ∪ B)) z * avg M T A B z)

-- Swap the block W and the copy of the treatment, then marginalize W.
lemma avg_marg (hwt : Disjoint W T) (hwa : Disjoint W A)
    (hwb : Disjoint W B) (x : ∀ j, V j) :
    ∑ z ∈ off W x, avg M T A (W ∪ B) z = avg M T A B x := by
  unfold avg
  rw [← sum_off_union hwt, union_comm W T, sum_off_union hwt.symm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← pr_marg M (disjoint_empty_right W) hwb
    (disjoint_union_right.mpr ⟨hwt, hwa⟩) q, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [pr_const M (disjoint_empty_right W) hwt (disjoint_empty_right W) hz]

variable (hG : Acyclic G)

include hG in
lemma obs_drop (_hsw : Disjoint S W) (_hs : Disjoint S K) (_hw : Disjoint W K)
    (h : DSep G S W K) (z : ∀ j, V j) :
    pr M ∅ S (W ∪ K) z = pr M ∅ S K z := by
  simpa only [pr, Model.doJoint_empty] using SetTools.markov hG M h z

lemma avg_empty (T A : Finset ι) (x : ∀ j, V j) : avg M T A ∅ x = 1 := by
  simp only [avg, pr_empty, one_mul]
  exact pr_norm M (disjoint_empty_right _) (disjoint_empty_right _) _

-- Changing variables outside the blocks T,A,B leaves the average fixed.
lemma avg_const (hwt : Disjoint W T) (hwa : Disjoint W A)
    (hwb : Disjoint W B) {z x : ∀ j, V j} (hz : z ∈ off W x) :
    avg M T A B z = avg M T A B x := by
  let put (q u : ∀ j, V j) := fun i => if i ∈ T then u i else q i
  have mem (q u : ∀ j, V j) : put q u ∈ off T q :=
    mem_filter.mpr ⟨mem_univ _, fun i hi => ite_eq_right hi⟩
  have inv (q r u : ∀ j, V j) (hu : u ∈ off T q) : put q (put r u) = u := by
    funext i
    by_cases hi : i ∈ T
    · simp [put, hi]
    simp [put, hi, (mem_filter.mp hu).2 i hi]
  unfold avg
  refine Finset.sum_nbij' (put x) (put z) (fun u _ => mem x u) (fun u _ => mem z u)
    (inv z x) (inv x z) ?_
  intro u hu
  have hu' : u ∈ off W (put x u) := by
    refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    by_cases hit : i ∈ T
    · simp [put, hit]
    rw [(mem_filter.mp hu).2 i hit, (mem_filter.mp hz).2 i hi]
    exact (ite_eq_right hit).symm
  rw [pr_const M (disjoint_empty_right W) hwb (disjoint_union_right.mpr ⟨hwt, hwa⟩) hu',
    pr_const M (disjoint_empty_right W) hwt (disjoint_empty_right W) hu']

include hG in
lemma stable (hwt : Disjoint W T) (hwk : Disjoint W K) (htk : Disjoint T K)
    (h : DSep G T W K) {z x : ∀ j, V j} (hz : z ∈ off T x) :
    pr M ∅ W (T ∪ K) z = pr M ∅ W (T ∪ K) x := by
  rw [obs_drop M hG hwt hwk htk h.symm, obs_drop M hG hwt hwk htk h.symm]
  exact pr_const M (disjoint_empty_right _) hwt.symm htk hz

-- A common summation step for the two roles. If the added block W

end

end Observational
open Observational
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) {T Y A B W : Finset ι}

def value (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, pr M ∅ A T z * (pr M ∅ Y (A ∪ B) z * avg M T A B z)

lemma eval_value (R : Fin 4 → Finset ι) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = value M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, value, avg, pr,
    Model.doJoint_empty, off]

lemma average_eq (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hG : Acyclic G)
    (hs : DSep G A T ∅ ∨ DSep G T B A) (x : ∀ j, V j) :
    avg M T A B x = pr M ∅ B A x := by
  unfold avg
  rcases hs with hs | hs
  · rw [pr_total M (disjoint_empty_right T) htb hta]
    refine sum_congr rfl fun z _ => ?_
    have e := obs_drop M hG hta (disjoint_empty_right _) (disjoint_empty_right _) hs.symm z
    simp only [union_empty] at e
    rw [e]
    ring
  · have he (z) (hz : z ∈ off T x) : pr M ∅ B (T ∪ A) z = pr M ∅ B A x := by
      rw [obs_drop M hG htb.symm hab.symm hta hs.symm]
      exact pr_const M (disjoint_empty_right _) htb hta hz
    calc
      _ = ∑ z ∈ off T x, pr M ∅ B A x * pr M ∅ T ∅ z := by
        exact sum_congr rfl fun z hz => by rw [he z hz]
      _ = _ := by rw [← mul_sum, pr_norm M (disjoint_empty_right T) (disjoint_empty_right T), mul_one]

lemma value_adjust (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hG : Acyclic G)
    (hs : (DSep G A T ∅ ∨ DSep G T B A) ∨ DSep G B Y A)
    (x : ∀ j, V j) :
    value M T Y A B x = ∑ z ∈ off A x, pr M ∅ A T z * pr M ∅ Y A z := by
  unfold value
  rw [sum_off_union hab]
  refine sum_congr rfl fun q _ => ?_
  have he (z) (hz : z ∈ off B q) : pr M ∅ A T z = pr M ∅ A T q :=
    pr_const M (disjoint_empty_right _) hab.symm htb.symm hz
  trans pr M ∅ A T q * (∑ z ∈ off B q, pr M ∅ Y (A ∪ B) z * avg M T A B z)
  · rw [mul_sum]
    exact sum_congr rfl fun z hz => by rw [he z hz]
  apply congrArg (pr M ∅ A T q * ·)
  rcases hs with hs | hs
  · simp only [average_eq M hta htb hab hG hs, mul_comm (pr M ∅ Y _ _)]
    rw [union_comm A B]
    exact (pr_total M (disjoint_empty_right _) hyb.symm hab.symm q).symm
  · have ey (z) (hz : z ∈ off B q) : pr M ∅ Y (A ∪ B) z = pr M ∅ Y A q := by
      rw [union_comm A B, obs_drop M hG hyb hya hab.symm hs.symm]
      exact pr_const M (disjoint_empty_right _) hyb.symm hab.symm hz
    trans pr M ∅ Y A q * ∑ z ∈ off B q, avg M T A B z
    · rw [mul_sum]
      exact sum_congr rfl fun z hz => by rw [ey z hz]
    have norm : ∑ z ∈ off B q, avg M T A B z = 1 := by
      simpa only [union_empty, avg_empty] using
        avg_marg M htb.symm hab.symm (disjoint_empty_right B) q
    rw [norm, mul_one]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) {T Y A B W : Finset ι}
lemma integrate48 {A' B' : Finset ι}
    (hwt : Disjoint W T) (hwy : Disjoint W Y) (hwa : Disjoint W A) (hwb : Disjoint W B)
    (hu : A' ∪ B' = W ∪ (A ∪ B))
    (hw : ∀ z, pr M ∅ A' T z * avg M T A' B' z =
      pr M ∅ W (A ∪ B) z * (pr M ∅ A T z * avg M T A B z))
    (x : ∀ j, V j) : value M T Y A' B' x = value M T Y A B x := by
  have hd := disjoint_union_right.mpr ⟨hwa, hwb⟩
  unfold value
  rw [hu, union_comm W (A ∪ B), sum_off_union hd.symm]
  refine sum_congr rfl fun q _ => ?_
  rw [pr_total M (disjoint_empty_right W) hwy hd q, sum_mul, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [union_comm (A ∪ B) W, mul_left_comm (pr M ∅ A' T z), hw,
    pr_const M (disjoint_empty_right W) hwa hwt hz, avg_const M hwt hwa hwb hz]
  ring

lemma ignored_B48 (hwt : Disjoint W T) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B)
    (hy : ∀ z, pr M ∅ Y (W ∪ (A ∪ B)) z = pr M ∅ Y (A ∪ B) z)
    (x : ∀ j, V j) : value M T Y A (W ∪ B) x = value M T Y A B x := by
  have hd := disjoint_union_right.mpr ⟨hwa, hwb⟩
  unfold value
  rw [union_left_comm A W B, union_comm W (A ∪ B), sum_off_union hd.symm]
  refine sum_congr rfl fun q _ => ?_
  rw [← avg_marg M hwt hwa hwb q, mul_sum, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [union_comm (A ∪ B) W, hy,
    pr_const M (disjoint_empty_right W) hwy hd hz,
    pr_const M (disjoint_empty_right W) hwa hwt hz]

lemma drop_B48 (hwt : Disjoint W T) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B)
    (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hG : Acyclic G)
    (h : DSep G T W (A ∪ B) ∨ DSep G Y W (A ∪ B)) (x : ∀ j, V j) :
    value M T Y A (W ∪ B) x = value M T Y A B x := by
  rcases h with h | h
  · refine integrate48 M hwt hwy hwa hwb (union_left_comm A W B) ?_ x
    intro z
    have e : avg M T A (W ∪ B) z = pr M ∅ W (A ∪ B) z * avg M T A B z := by
      unfold avg
      rw [mul_sum]
      refine sum_congr rfl fun q hq => ?_
      rw [union_comm W B, ← pr_chain M ∅ B W (T ∪ A),
        union_left_comm B T A, union_comm B A,
        obs_drop M hG hwt (disjoint_union_right.mpr ⟨hwa, hwb⟩)
          (disjoint_union_right.mpr ⟨hta, htb⟩) h.symm,
        pr_const M (disjoint_empty_right T) hwt.symm
          (disjoint_union_right.mpr ⟨hta, htb⟩) hq]
      ring
    rw [e, mul_left_comm]
  · exact ignored_B48 M hwt hwy hwa hwb
      (obs_drop M hG hwy.symm (disjoint_union_right.mpr ⟨hya, hyb⟩)
        (disjoint_union_right.mpr ⟨hwa, hwb⟩) h) x

lemma move48 (hwt : Disjoint W T) (hwa : Disjoint W A) (hta : Disjoint T A)
    (hG : Acyclic G)
    (h : DSep G T W A) (x : ∀ j, V j) :
    value M T Y (W ∪ A) B x = value M T Y A (W ∪ B) x := by
  unfold value
  rw [union_assoc W A B, union_left_comm W A B]
  refine sum_congr rfl fun z _ => ?_
  have e : avg M T A (W ∪ B) z = pr M ∅ W (T ∪ A) z * avg M T (W ∪ A) B z := by
    unfold avg
    rw [mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [← pr_chain M ∅ W B (T ∪ A), union_left_comm W T A,
      stable M hG hwt hwa hta h hq, mul_assoc]
  rw [e, union_comm W A, ← pr_chain M ∅ A W T, union_comm A T]
  ring

lemma ignore_A48 (hwt : Disjoint W T) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B)
    (htb : Disjoint T B) (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hG : Acyclic G)
    (hb : DSep G B W (T ∪ A)) (hy : DSep G Y W (A ∪ B))
    (x : ∀ j, V j) : value M T Y (W ∪ A) B x = value M T Y A B x := by
  have hw := disjoint_union_right.mpr ⟨hwa, hwb⟩
  have ea (z) : avg M T (W ∪ A) B z = avg M T A B z := by
    unfold avg
    simp only [union_left_comm T W A,
      obs_drop M hG hwb.symm (disjoint_union_right.mpr ⟨htb.symm, hab.symm⟩)
        (disjoint_union_right.mpr ⟨hwt, hwa⟩) hb]
  unfold value
  rw [union_assoc W A B, union_comm W (A ∪ B), sum_off_union hw.symm]
  refine sum_congr rfl fun q _ => ?_
  simp only [union_comm (A ∪ B) W, ea,
    obs_drop M hG hwy.symm (disjoint_union_right.mpr ⟨hya, hyb⟩) hw hy]
  trans (∑ z ∈ off W q, pr M ∅ W (A ∪ T) z) *
    (pr M ∅ A T q * (pr M ∅ Y (A ∪ B) q * avg M T A B q))
  · rw [sum_mul]
    refine sum_congr rfl fun z hz => ?_
    rw [union_comm W A, ← pr_chain M ∅ A W T, union_comm A T,
      pr_const M (disjoint_empty_right W) hwa hwt hz,
      pr_const M (disjoint_empty_right W) hwy hw hz, avg_const M hwt hwa hwb hz]
    ring
  rw [pr_norm M (disjoint_empty_right W) (disjoint_union_right.mpr ⟨hwa, hwt⟩), one_mul]

lemma weak_joint (hwb : Disjoint W B) (hwa : Disjoint W A)
    (hba : Disjoint B A) (hwy : Disjoint W Y)
    (hya : Disjoint Y A) (_hyb : Disjoint Y B)
    (hG : Acyclic G)
    (hb : DSep G B W A) (hy : DSep G (Y ∪ B) W A) (z : ∀ j, V j) :
    pr M ∅ Y (W ∪ (A ∪ B)) z = pr M ∅ Y (A ∪ B) z := by
  have hp : pr M ∅ B A z ≠ 0 :=
    (div_pos (M.marg_doJoint_pos _ _ _) (M.marg_doJoint_pos _ _ _)).ne'
  apply mul_left_cancel₀ hp
  have e := pr_chain M ∅ B Y (W ∪ A) z
  rw [obs_drop M hG hwb.symm hba hwa hb,
    union_left_comm B W A, union_comm B A, union_comm B Y,
    obs_drop M hG (disjoint_union_left.mpr ⟨hwy.symm, hwb.symm⟩)
      (disjoint_union_left.mpr ⟨hya, hba⟩) hwa hy,
    union_comm Y B, ← pr_chain M ∅ B Y A, union_comm B A] at e
  exact e

lemma drop_A48 (hwt : Disjoint W T) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B)
    (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hG : Acyclic G)
    (h : (DSep G B W (T ∪ A) ∧ DSep G Y W (A ∪ B)) ∨
      (DSep G T W A ∧ DSep G T W (A ∪ B)) ∨
      (DSep G T W A ∧ DSep G Y W (A ∪ B)) ∨
      (DSep G B W A ∧ DSep G B W (T ∪ A) ∧ DSep G T W A) ∨
      (DSep G B W A ∧ DSep G T W A ∧ DSep G (Y ∪ B) W A))
    (x : ∀ j, V j) : value M T Y (W ∪ A) B x = value M T Y A B x := by
  rcases h with ⟨hb, hy⟩ | ⟨ht, ht'⟩ | ⟨ht, hy⟩ | ⟨hb, hb', ht⟩ | ⟨hb, ht, hy⟩
  · exact ignore_A48 M hwt hwy hwa hwb htb hya hyb hab hG hb hy x
  · rw [move48 M hwt hwa hta hG ht]
    exact drop_B48 M hwt hwy hwa hwb hta htb hya hyb hG (.inl ht') x
  · rw [move48 M hwt hwa hta hG ht]
    exact drop_B48 M hwt hwy hwa hwb hta htb hya hyb hG (.inr hy) x
  · refine integrate48 M hwt hwy hwa hwb (union_assoc W A B) ?_ x
    intro z
    have e : avg M T (W ∪ A) B z = avg M T A B z := by
      unfold avg
      simp only [union_left_comm T W A,
        obs_drop M hG hwb.symm (disjoint_union_right.mpr ⟨htb.symm, hab.symm⟩)
          (disjoint_union_right.mpr ⟨hwt, hwa⟩) hb']
    rw [e, union_comm W A, ← pr_chain M ∅ A W T, union_comm A T,
      obs_drop M hG hwt hwa hta ht.symm,
      ← obs_drop M hG hwb hwa hab.symm hb.symm z, union_comm B A]
    ring
  · rw [move48 M hwt hwa hta hG ht]
    exact ignored_B48 M hwt hwy hwa hwb
      (weak_joint M hwb hwa hab.symm hwy hya hyb hG hb hy) x
end
section Bindings

variable {n : ℕ} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

lemma removal_binding (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have sub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases hj : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact sdiff_subset
    rw [remove, Function.update_of_ne hj]
  constructor
  · rw [remove, Function.update_of_ne ((show ∀ j : Fin 2, (0 : Fin 4) ≠ j.succ.succ by decide) i)]
    exact hr.treatment
  · rw [remove, Function.update_of_ne ((show ∀ j : Fin 2, (1 : Fin 4) ≠ j.succ.succ by decide) i)]
    exact hr.outcome
  · intro a b hab
    exact Finset.disjoint_of_subset_left (sub a)
      (Finset.disjoint_of_subset_right (sub b) (hr.disjoint a b hab))

lemma removal_eval {G : Graph (Fin n)} {V : Fin n → Type}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (M : Model G V) (hG : Acyclic G)
    (hr : Binding R t y) {i : Fin 2} {v : Fin n} (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  have hw (j : Fin 4) : Disjoint {v} (remove R i v j) := by
    by_cases hj : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact disjoint_sdiff
    rw [remove, Function.update_of_ne hj]
    exact Finset.disjoint_of_subset_left (singleton_subset_iff.mpr hv)
      (hr.disjoint _ _ (Ne.symm hj))
  have hs := (removal_binding hr i v).disjoint
  have hu : {v} ∪ remove R i v i.succ.succ = R i.succ.succ := by
    rw [remove, Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  rw [eval_value, eval_value]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    have e := drop_A48 M (hw 0) (hw 1) (hw 2) (hw 3)
      (hs 0 2 (by decide)) (hs 0 3 (by decide))
      (hs 1 2 (by decide)) (hs 1 3 (by decide)) (hs 2 3 (by decide)) hG hd x
    change {v} ∪ remove R 0 v 2 = R 2 at hu
    rw [hu] at e
    exact e
  · simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
    have e := drop_B48 M (hw 0) (hw 1) (hw 2) (hw 3)
      (hs 0 2 (by decide)) (hs 0 3 (by decide))
      (hs 1 2 (by decide)) (hs 1 3 (by decide)) hG hd x
    change {v} ∪ remove R 1 v 3 = R 3 at hu
    rw [hu] at e
    exact e

end Bindings

lemma regroup_four {ι : Type*} [DecidableEq ι] (R : Fin 4 → Finset ι) :
    regroup ![[0], [1], [2], [3]] R = R := by
  funext i
  have cases4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases cases4 i with rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]

section ReductionSteps

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
  {t y : Fin n}

lemma regroup_three (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2]] R = (fun i : Fin 3 => R i.castSucc) := by
  funext i
  rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl | rfl | rfl <;>
    simp [regroup, roleUnion]

lemma trim_binding (hr : Binding R t y) :
    Binding (fun i : Fin 3 => R i.castSucc) t y :=
  ⟨hr.treatment, hr.outcome, fun i j hij =>
    hr.disjoint i.castSucc j.castSucc (fun h => hij (Fin.castSucc_inj.mp h))⟩

lemma step_one_eval {V : Fin n → Type} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (M : Model G V) (hg : Acyclic G)
    (hr : Binding R t y) (hw : W_1.HoldsSets G R) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x =
      (Earlier14.F.bindSets (regroup ![[0], [1], [2]] R)).eval M.joint x := by
  rw [eval_value, regroup_three]
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty] at hw
  have hs : (DSep G (R 2) (R 0) ∅ ∨ DSep G (R 0) (R 3) (R 2)) ∨
      DSep G (R 3) (R 1) (R 2) :=
    hw.elim (fun h => .inl (.inr h.symm)) (fun h => .inr h.symm)
  rw [value_adjust M (hr.disjoint 0 2 (by decide)) (hr.disjoint 0 3 (by decide))
    (hr.disjoint 1 2 (by decide)) (hr.disjoint 1 3 (by decide))
    (hr.disjoint 2 3 (by decide)) hg hs]
  simp only [Earlier14.F, Formula.bindSets, singleton_biUnion, SetFormula.eval_sum,
    SetFormula.eval_mul, SetFormula.eval_prob, pr, Model.doJoint_empty, off]
  rfl

lemma step_one_necessary (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hw : W_1.HoldsSets G R) :
    GraphCond.viaWhole W_1 ![[0], [1], [2]] (C_1.pruned D_1) n G R := by
  refine ⟨hw, ?_⟩
  have hvalid : SetFormula.ValidAll G
      (Earlier14.F.bindSets (regroup ![[0], [1], [2]] R)) t y := by
    intro card M x
    rw [← step_one_eval M hg hr hw, hv card M x]
  have hbind : Binding (regroup ![[0], [1], [2]] R) t y := by
    rw [regroup_three]
    exact trim_binding hr
  exact Earlier14.necessary n G hg _ t y hbind hvalid

lemma step_one_conclusion (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hw : W_1.HoldsSets G R) : H n G R :=
  GraphCond.Pruned.base R (Or.inr (Or.inl (step_one_necessary hg hr hv hw)))

lemma step_two_eval {V : Fin n → Type} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (M : Model G V) (hg : Acyclic G)
    (hr : Binding R t y) (hw : W_2.HoldsSets G R) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = (Earlier24.F.bindSets R).eval M.joint x := by
  rw [eval_value, Earlier24.eval_expr]
  change value M (R 0) (R 1) (R 2) (R 3) x =
    Observational.expr M (R 0) (R 1) (R 2) (R 3) x
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty] at hw
  unfold value Observational.expr
  exact sum_congr rfl fun z _ => by
    rw [obs_drop M hg (hr.disjoint 1 0 (by decide))
      (disjoint_union_right.mpr ⟨hr.disjoint 1 2 (by decide), hr.disjoint 1 3 (by decide)⟩)
      (disjoint_union_right.mpr ⟨hr.disjoint 0 2 (by decide), hr.disjoint 0 3 (by decide)⟩) hw]

lemma step_two_necessary (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hw : W_2.HoldsSets G R) :
    GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] H_2 n G R := by
  refine ⟨hw, ?_⟩
  rw [regroup_four]
  have hvalid : SetFormula.ValidAll G (Earlier24.F.bindSets R) t y := by
    intro card M x
    rw [← step_two_eval M hg hr hw, hv card M x]
  exact Earlier24.necessary n G hg R t y hr hvalid

lemma removal_valid_iff (hg : Acyclic G) (hr : Binding R t y)
    {i : Fin 2} {v : Fin n} (hin : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) :
    SetFormula.ValidAll G (F.bindSets R) t y ↔
      SetFormula.ValidAll G (F.bindSets (remove R i v)) t y := by
  constructor <;> intro hv card M x
  · rw [← removal_eval M hg hr hin hd, hv card M x]
  · rw [removal_eval M hg hr hin hd, hv card M x]

end ReductionSteps

/-- The base condition before the outer removals. -/
def BaseCondition : GraphCond 4 :=
  GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2]] (C_1.pruned D_1))
      (GraphCond.or (GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] H_2)
        (GraphCond.viaWhole W_3 ![[0], [1], [2], [3]] H_3)))

/-- Every currently permitted outer removal has been exhausted. -/
def Reduced {n : ℕ} (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) : Prop :=
  ∀ (i : Fin 2) (v : Fin n), v ∈ R i.succ.succ →
    ¬ (D i).HoldsSets G (isolateRole R i v)

lemma size_removal {n : ℕ} {R : Fin 4 → Finset (Fin n)}
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ) :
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

/-- It suffices to establish the base condition at bindings with no removal. -/
theorem necessary_of_reduced
    (terminal : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
        SetFormula.ValidAll G (F.bindSets R) t y → Reduced G R →
          BaseCondition n G R) : Formula.SetNecessary F H := by
  intro n G hg R t y hr hv
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ (i : Fin 2) (v : Fin n), v ∈ R i.succ.succ ∧
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i, v, hin, hd⟩ := rem
      apply GraphCond.Pruned.step R i v hin hd
      exact ih _ ((size_removal i v hin).trans_eq hm) (remove R i v)
        (removal_binding hr i v) ((removal_valid_iff hg hr hin hd).mp hv) rfl
    · apply GraphCond.Pruned.base
      exact terminal n G hg R t y hr hv (fun i v hin hd => rem ⟨i,v,hin,hd⟩)

/-- The remaining case can exclude the first two reductions outright. -/
theorem necessary_of_terminal
    (terminal : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
        SetFormula.ValidAll G (F.bindSets R) t y → Reduced G R →
          ¬ W_1.HoldsSets G R → ¬ W_2.HoldsSets G R →
            C.HoldsSets G R ∨
              GraphCond.viaWhole W_3 ![[0], [1], [2], [3]] H_3 n G R) :
    Formula.SetNecessary F H := by
  apply necessary_of_reduced
  intro n G hg R t y hr hv red
  classical
  by_cases h₁ : W_1.HoldsSets G R
  · exact .inr (.inl (step_one_necessary hg hr hv h₁))
  by_cases h₂ : W_2.HoldsSets G R
  · exact .inr (.inr (.inl (step_two_necessary hg hr hv h₂)))
  rcases terminal n G hg R t y hr hv red h₁ h₂ with hc | hs
  · exact .inl hc
  · exact .inr (.inr (.inr hs))

section EmptyRoles
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
  {t y : Fin n}

lemma empty_B_conclusion (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hb : R 3 = ∅) : H n G R := by
  apply step_one_conclusion hg hr hv
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty]
  exact .inl (hb ▸ (SetTools.sepEmpty G (R 0) (R 2)).symm)

lemma empty_A_eval {V : Fin n → Type} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (M : Model G V) (hg : Acyclic G)
    (hr : Binding R t y) (ha : R 2 = ∅) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x =
      (Earlier14.F.bindSets (fun i : Fin 3 => R i.castSucc)).eval M.joint x := by
  rw [eval_value, value_adjust M (hr.disjoint 0 2 (by decide))
    (hr.disjoint 0 3 (by decide)) (hr.disjoint 1 2 (by decide))
    (hr.disjoint 1 3 (by decide)) (hr.disjoint 2 3 (by decide)) hg
    (.inl (.inl (ha ▸ (SetTools.sepEmpty G (R 0) ∅).symm)))]
  simp only [Earlier14.F, Formula.bindSets, singleton_biUnion, SetFormula.eval_sum,
    SetFormula.eval_mul, SetFormula.eval_prob, pr, Model.doJoint_empty, off]
  rfl

lemma empty_A_criterion (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (ha : R 2 = ∅) :
    C.HoldsSets G R := by
  have hv' : SetFormula.ValidAll G
      (Earlier14.F.bindSets (fun i : Fin 3 => R i.castSucc)) t y := by
    intro card M x
    rw [← empty_A_eval M hg hr ha, hv card M x]
  have hn := Earlier14.no_directed_path_avoiding_A hg (trim_binding hr) hv'
  change t ∉ ancestors (under G (R 2)) {y} at hn
  rw [ha, under_empty] at hn
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty, hr.treatment, hr.outcome]
  refine .inl ⟨?_, .inl ?_⟩
  · simpa only [mem_singleton, exists_eq_left] using hn
  · rw [ha]
    exact (SetTools.sepEmpty G {t} ∅).symm

lemma empty_A_conclusion (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (ha : R 2 = ∅) : H n G R :=
  GraphCond.Pruned.base R (.inl (empty_A_criterion hg hr hv ha))

lemma reduced_B_connections (hr : Binding R t y) (red : Reduced G R)
    (b : Fin n) (hb : b ∈ R 3) :
    ¬ DSep G {t} {b} (R 2 ∪ (R 3 \ {b})) ∧
      ¬ DSep G {y} {b} (R 2 ∪ (R 3 \ {b})) := by
  apply not_or.mp
  intro hd
  apply red 1 b hb
  have h0 : isolateRole R 1 b 0 = {t} := (removal_binding hr 1 b).treatment
  have h1 : isolateRole R 1 b 1 = {y} := (removal_binding hr 1 b).outcome
  have h2 : isolateRole R 1 b 2 = R 2 := by
    change Function.update R 3 (R 3 \ {b}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 b 3 = R 3 \ {b} := by
    change Function.update R 3 (R 3 \ {b}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 b 4 = {b} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simpa [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0, h1, h2, h3, h4] using hd

end EmptyRoles

/-- The graphical implication is needed only with both roles nonempty. -/
theorem necessary_of_nonempty_terminal
    (terminal : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
        SetFormula.ValidAll G (F.bindSets R) t y → Reduced G R →
          (R 2).Nonempty → (R 3).Nonempty →
          ¬ W_1.HoldsSets G R → ¬ W_2.HoldsSets G R →
            C.HoldsSets G R ∨
              GraphCond.viaWhole W_3 ![[0], [1], [2], [3]] H_3 n G R) :
    Formula.SetNecessary F H := by
  apply necessary_of_terminal
  intro n G hg R t y hr hv red h₁ h₂
  rcases (R 2).eq_empty_or_nonempty with ha | ha
  · exact .inl (empty_A_criterion hg hr hv ha)
  rcases (R 3).eq_empty_or_nonempty with hb | hb
  · apply False.elim
    apply h₁
    simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty, hb]
    exact .inl (SetTools.sepEmpty G (R 0) (R 2)).symm
  exact terminal n G hg R t y hr hv red ha hb h₁ h₂

section IndependentRole
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
  {t y : Fin n}

-- This ancestral separation fact is copied from the graph lemmas of
-- SetShape48/Sufficient, and does not use the do-calculus.
lemma ancestral_disjoint {ι : Type} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {X Y : Finset ι} (h : DSep G X Y ∅) :
    Disjoint (ancestors G X) Y := by
  have hd := h.1
  simp only [DSepDir, sdiff_empty, union_empty] at hd
  let D := ancestors G (X ∪ Y)
  have hx : X ⊆ D := Subset.trans subset_union_left (SetTools.ancSelf _ _)
  have step (S : Finset ι) (hs : S ⊆ D) : addParents G S ⊆ D := by
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact hs hj
    obtain ⟨_, i, hi, he⟩ := mem_filter.mp hj
    exact SetTools.paClosed G (X ∪ Y) (hs hi) he
  have hAnc (k : ℕ) : (addParents G)^[k] X ⊆ D := by
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact step _ ih
  apply Finset.disjoint_of_subset_left _ hd
  unfold ancestors
  change (addParents G)^[Fintype.card ι] X ⊆
    (addNeighbours G D ∅)^[Fintype.card ι] X
  generalize Fintype.card ι = m
  induction m with
  | zero => exact Subset.rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact mem_union_left _ (ih hj)
    obtain ⟨_, i, hi, he⟩ := mem_filter.mp hj
    have hiD := hAnc m hi
    have hjD := SetTools.paClosed G (X ∪ Y) hiD he
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_univ _, notMem_empty _, i, ih hi, hiD, hjD, Or.inl he⟩)

lemma independent_A_criterion (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hat : DSep G (R 2) {t} ∅) : C.HoldsSets G R := by
  have hvalid : SetFormula.ValidAll G
      (Earlier14.F.bindSets (fun i : Fin 3 => R i.castSucc)) t y := by
    intro card M x
    rw [← hv card M x, eval_value]
    rw [value_adjust M (hr.disjoint 0 2 (by decide)) (hr.disjoint 0 3 (by decide))
      (hr.disjoint 1 2 (by decide)) (hr.disjoint 1 3 (by decide))
      (hr.disjoint 2 3 (by decide)) hg
      (.inl (.inl (by simpa only [hr.treatment] using hat)))]
    simp only [Earlier14.F, Formula.bindSets, singleton_biUnion, SetFormula.eval_sum,
      SetFormula.eval_mul, SetFormula.eval_prob, pr, Model.doJoint_empty, off]
    simp only [show (2 : Fin 3).castSucc = (2 : Fin 4) by decide,
      Fin.castSucc_zero, Fin.castSucc_one]
  have hn := Earlier14.no_directed_path_avoiding_A hg (trim_binding hr) hvalid
  change t ∉ ancestors (under G (R 2)) {y} at hn
  have hta : t ∉ ancestors G (R 2) := by
    exact fun ht => disjoint_left.mp (ancestral_disjoint hat) ht (mem_singleton_self t)
  have nty : t ∉ ancestors G {y} := by
    intro hp
    obtain ⟨j, hj, p⟩ := SetTools.anc_iff_reaches.mp hp
    obtain rfl := mem_singleton.mp hj
    rcases Earlier14.reach_under_or_through (R 2) p with p | ⟨a, ha, p, _⟩
    · exact hn (SetTools.anc_iff_reaches.mpr ⟨_, mem_singleton_self _, p⟩)
    · exact hta (SetTools.anc_iff_reaches.mpr ⟨a, ha, p⟩)
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty, hr.treatment, hr.outcome]
  refine .inl ⟨?_, .inl hat⟩
  simpa only [mem_singleton, exists_eq_left] using nty

end IndependentRole

section CausalPathObstruction
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
  {t y : Fin n} {card : Fin n → ℕ}

/-- If every variable of A has one value, the formula is the outcome margin.
The B variables retain arbitrary finite value spaces. -/
lemma value_trivial_A (hg : Acyclic G) (hr : Binding R t y)
    (hA : ∀ i ∈ R 2, card i = 1)
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = marg M.joint {y} x := by
  classical
  have same (i : Fin n) (hi : i ∈ R 2) (u v : Fin (card i)) : u = v :=
    (show Subsingleton (Fin (card i)) by rw [hA i hi]; infer_instance).elim _ _
  have he (S : Finset (Fin n)) (w : ∀ i, Fin (card i)) :
      marg M.joint (S ∪ R 2) w = marg M.joint S w := by
    unfold marg
    apply sum_congr _ (fun _ _ => rfl)
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_union, or_imp, forall_and]
    exact and_iff_left fun i hi => same i hi _ _
  have drop (S K : Finset (Fin n)) (w : ∀ i, Fin (card i)) :
      pr M ∅ S (K ∪ R 2) w = pr M ∅ S K w := by
    simp only [pr, Model.doJoint_empty, cond, ← union_assoc, he]
  have one (w : ∀ i, Fin (card i)) : pr M ∅ (R 2) (R 0) w = 1 := by
    unfold pr cond
    rw [Model.doJoint_empty, union_comm (R 2), he]
    exact div_self (SetTools.massPos M _ _)
  have avg_eq (w : ∀ i, Fin (card i)) :
      avg M (R 0) (R 2) (R 3) w = pr M ∅ (R 3) ∅ w := by
    unfold avg
    simp only [drop]
    simpa only [union_empty, mul_comm] using
      (pr_total M (W := R 0) (S := R 3) (K := ∅) (X := ∅)
        (disjoint_empty_right _) (hr.disjoint 0 3 (by decide))
        (disjoint_empty_right _) w).symm
  have off_eq : off (R 2 ∪ R 3) x = off (R 3) x := by
    ext z
    simp only [off, mem_filter, mem_univ, true_and]
    constructor
    · intro h i hi
      by_cases ha : i ∈ R 2
      · exact same i ha _ _
      exact h i (by simp [ha, hi])
    · intro h i hi
      exact h i (fun h3 => hi (mem_union_right _ h3))
  rw [eval_value]
  unfold value
  simp only [one, one_mul, avg_eq]
  rw [off_eq]
  simp only [union_comm (R 2) (R 3), drop]
  trans pr M ∅ (R 1) ∅ x
  · simpa only [union_empty, mul_comm] using
      (pr_total M (W := R 3) (S := R 1) (K := ∅) (X := ∅)
        (disjoint_empty_right _) (hr.disjoint 3 1 (by decide))
        (disjoint_empty_right _) x).symm
  have hn : ∑ w, M.joint w = 1 := by
    rw [← M.doJoint_empty x, M.sum_doJoint hg]
  simp only [pr, Model.doJoint_empty, hr.outcome, cond, union_empty,
    marg_empty, hn, div_one]

/-- A directed path from t to y must meet A. This obstruction does not
require the binding to be reduced. -/
lemma no_directed_path_avoiding_A (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    t ∉ ancestors (under G (R 2)) {y} := by
  classical
  intro hpath
  have hty : t ≠ y := by
    have h := hr.disjoint 0 1 (by decide)
    simpa [hr.treatment, hr.outcome] using h
  have hta : t ∉ R 2 := by
    have h := hr.disjoint 0 2 (by decide)
    simpa [hr.treatment] using h
  have hya : y ∉ R 2 := by
    have h := hr.disjoint 1 2 (by decide)
    simpa [hr.outcome] using h
  let K := under G (R 2)
  have hsub : K.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hK : Acyclic K := SetTools.acyclic_subgraph hg hsub
  obtain ⟨W⟩ := Earlier14.copyWitness K t (R 2) hta
    (fun i j hi hj => (mem_sdiff.mp hj).2 hi)
  let M := W.model
  let x := W.x
  have hm (b : Fin 2) : (1 / 2 : ℝ) < M.doJoint {t} (x b) (x b) :=
    (by norm_num : (1 / 2 : ℝ) < 15 / 16).trans (W.rootMass b)
  let z := Function.update (x 0) y (x 1 y)
  have hzy : z y = x 1 y := Function.update_self y (x 1 y) (x 0)
  have hzt : z t = x 0 t := Function.update_of_ne hty (x 1 y) (x 0)
  have hdiff : x 0 y ≠ x 1 y :=
    W.different y hya ((Earlier14.mem_ancestors_singleton_iff _ _ _).mp hpath)
  have hleft : (1 / 2 : ℝ) < M.effect t y (x 1) := by
    apply (hm 1).trans_le
    exact single_le_sum (f := M.doJoint {t} (x 1))
      (fun w _ => M.doJoint_nonneg _ _ w) (by simp)
  have hright : M.effect t y z < (1 / 2 : ℝ) := by
    unfold Model.effect
    rw [M.doJoint_congr {t} (x0' := x 0) (by simpa using hzt)]
    convert Earlier14.marginal_lt_of_outside (M.doJoint {t} (x 0))
      (M.doJoint_nonneg _ _) (M.sum_doJoint hK _ _) {y} z (x 0)
      (by simpa [hzy] using hdiff) (hm 0) using 1; norm_num
  have hvalid0 := ((hv W.card).anti hsub) M z
  have hvalid1 := ((hv W.card).anti hsub) M (x 1)
  rw [value_trivial_A hK hr W.oneCard] at hvalid0 hvalid1
  have e : marg M.joint {y} z = marg M.joint {y} (x 1) :=
    marg_congr _ _ (by simpa using hzy)
  change _ = M.effect t y z at hvalid0
  change _ = M.effect t y (x 1) at hvalid1
  linarith

end CausalPathObstruction

namespace Obstruction48

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

abbrev State (n : ℕ) := Fin n → Fin 5

/-- A five-state witness test for this shape. The outcome denominator
contains A and B and does not read the treatment. -/
lemma rare_obstruction (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (good : Fin n → State n → Fin 5 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 4)
    (w₀ w₁ w₂ w₃ : State n)
    (agreeA : ∀ i ∈ R 2, w₀ i = w₁ i)
    (agreeAB : ∀ i ∈ R 2 ∪ R 3, w₂ i = w₁ i)
    (hT : w₃ t = w₁ t)
    (h₃ : ∀ i, good i w₃ (w₃ i))
    (p q : Fin n)
    (h₀ : ∀ i, i ≠ q → good i w₀ (w₀ i))
    (c₀ : good q w₀ (w₀ q) ∨ ∀ x, x t = w₀ t → (∀ i, good i x (x i)) → False)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (h₂ : ∀ i, i ≠ q → good i w₂ (w₂ i))
    (c₁ : good p w₁ (w₁ p) ∨ ∀ x, (∀ i ∈ insert t (R 2), x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₂ : good q w₂ (w₂ q) ∨ ∀ x, (∀ i ∈ R 2 ∪ R 3, x i = w₂ i) → (∀ i, good i x (x i)) → False)
    (c₃ : ∀ x, x t = w₀ t → x y = w₂ y → (∀ i, i ≠ t → good i x (x i)) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/5 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let e := min 1 ((L*L*L*L) / (N*N*N*N) / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos (mul_pos (mul_pos hl hl) hl) hl) (mul_pos (mul_pos (mul_pos hn hn) hn) hn)))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*N*N*N*e < L*L*L*L := by
    rw [mul_comm, ← lt_div_iff₀ (mul_pos (mul_pos (mul_pos hn hn) hn) hn)]
    exact (min_le_right _ _).trans_lt (half_lt_self (by
      exact div_pos (mul_pos (mul_pos (mul_pos hl hl) hl) hl) (mul_pos (mul_pos (mul_pos hn hn) hn) hn)))
  let f (i : Fin n) (x : State n) (v : Fin 5) : ℝ := if good i x v then 1 else e
  have fp (i x v) : 0 < f i x v := by unfold f; split <;> first | exact zero_lt_one | exact ep
  have fle (i x v) : f i x v ≤ 1 := by unfold f; split <;> first | exact le_rfl | exact es
  let d (i : Fin n) (x : State n) := ∑ v, f i x v
  have dlo (i x) : 1 ≤ d i x := by
    have hh := single_le_sum (s := univ) (f := f i x) (fun v _ => (fp i x v).le) (mem_univ 4)
    simpa only [f, ite_eq_left (hd i x)] using hh
  have dhi (i x) : d i x ≤ 5 := by
    have hh := sum_le_sum (s := univ) (fun v _ => fle i x v)
    simpa [d] using hh
  have dp (i x) : 0 < d i x := zero_lt_one.trans_le (dlo i x)
  let M : Model G (fun _ => Fin 5) := {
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
  have low (i x) (h : good i x (x i)) : 1 / 5 ≤ M.cpt i x (x i) := by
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
    have eq : L = ∏ _i : Fin n, (1/5 : ℝ) := by simp [L]
    rw [eq, ← mul_prod_erase _ _ (mem_univ k), Model.joint,
      ← mul_prod_erase _ _ (mem_univ k), ← mul_assoc]
    refine mul_le_mul ?_ (prod_le_prod₀ (by intros; norm_num)
      (fun i hi => low i x (h i (ne_of_mem_erase hi)))) (prod_nonneg (by intros; norm_num)) (M.pos _ _ _).le
    change _ ≤ f k x _ / d k x
    rw [← mul_div_assoc, mul_one]
    exact div_le_div₀ (fp _ _ _).le (by unfold f; split; exact es; exact le_rfl)
      (dp _ _) (dhi _ _)
  have lo₃ : L ≤ M.joint w₃ := by
    have eq : L = ∏ _i : Fin n, (1/5 : ℝ) := by simp [L]
    rw [eq]
    exact prod_le_prod₀ (by intros; norm_num) (fun i _ => low i w₃ (h₃ i))
  have up (P : State n → ℝ) (S : Finset (Fin n)) (z : State n)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ e) : marg P S z ≤ N * e := by
    rw [Earlier24.marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ Earlier24.agree S z, e := sum_le_sum fun w hw => h w (Earlier24.mem_agree.mp hw)
      _ ≤ ∑ _w : State n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
      _ = _ := by simp [N]

  obtain ⟨hty,ta,tb,hya,hyb,_⟩ := Earlier24.apart hr
  let z := Function.update w₂ t (w₀ t)
  have zt : z t = w₀ t := Function.update_self _ _ _
  have zs (i) (hi : i ∈ R 2 ∪ R 3) : z i = w₂ i :=
    Function.update_of_ne (ne_of_mem_of_not_mem hi (by simp [ta,tb])) _ _
  have zy : z y = w₂ y := Function.update_of_ne hty.symm _ _
  let u := Function.update z t (w₁ t)
  have hu : u ∈ off {t} z := by simp [off,u]; intros; exact Function.update_of_ne (by assumption) _ _
  have ut : u t = w₁ t := Function.update_self _ _ _
  have us (i) (hi : i ∈ R 2 ∪ R 3) : u i = w₁ i := by
    have ne : i ≠ t := ne_of_mem_of_not_mem hi (by simp [ta,tb])
    rw [show u i = z i from Function.update_of_ne ne _ _, zs i hi, agreeAB _ hi]
  have ua (i) (hi : i ∈ insert t (R 2)) : u i = w₁ i := by
    rcases mem_insert.mp hi with rfl | h
    · exact ut
    · exact us _ (mem_union_left _ h)
  have u₃ : M.effect t y z ≤ N * e := by
    apply up
    intro w hw
    unfold Model.doJoint
    split
    next hh =>
      exact upper w _ fun h => c₃ w ((hh t (by simp)).trans zt)
        ((hw y (by simp)).trans zy) (fun i hi => h i (by simp [hi]))
    next => exact ep.le
  have lm (z : State n) (S : Finset (Fin n)) (w : State n) (h : ∀ i ∈ S, w i = z i) :
      M.joint w ≤ marg M.joint S z := by
    rw [Earlier24.marg_eq_agree]
    exact single_le_sum (fun w _ => (Earlier24.joint_pos M w).le) (Earlier24.mem_agree.mpr h)

  have bound (z : State n) (U W : Finset (Fin n)) (w : State n) (k : Fin n)
      (hw : ∀ i ∈ U ∪ W, w i = z i) (hk : ∀ i, i ≠ k → good i w (w i))
      (hc : good k w (w k) ∨ ∀ x, (∀ i ∈ W, x i = z i) → (∀ i, good i x (x i)) → False) :
      L / N ≤ cond M.joint U W z := by
    rw [cond,div_le_div_iff₀ hn (Earlier24.positive_margin M _ _)]
    rcases hc with h|h
    · have low' : L ≤ M.joint w := by
        rw [show L = ∏ _i : Fin n, (1/5 : ℝ) by simp [L]]
        refine prod_le_prod₀ (by intros; norm_num) fun i _ => low i w ?_
        by_cases e : i = k
        · exact e.symm ▸ h
        exact hk i e
      have hu : marg M.joint W z ≤ N := by
        rw [Earlier24.marg_eq_agree]
        calc
          _ ≤ ∑ _w ∈ Earlier24.agree W z, (1:ℝ) := sum_le_sum fun x _ =>
            prod_le_one₀ (fun i _ => (M.pos _ _ _).le) (fun i _ => hi i x)
          _ ≤ ∑ _w : State n, (1:ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; norm_num)
          _ = _ := by simp [N]
      exact mul_le_mul (low'.trans (lm z _ _ hw)) hu (Earlier24.positive_margin _ _ _).le (Earlier24.positive_margin _ _ _).le
    have hu := up M.joint W z fun x hx => upper x univ fun g => h x hx (fun i => g i (mem_univ _))
    calc
      _ ≤ L * (N * e) := mul_le_mul_of_nonneg_left hu hl.le
      _ = (e * L) * N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((lower w k hk).trans (lm z _ _ hw)) hn.le

  have l₁ : L / N ≤ cond M.joint (R 3) (insert t (R 2)) u := by
    refine bound u _ _ w₁ p ?_ h₁ (c₁.imp_right ?_)
    · intro i hi
      exact (mem_union.mp hi).elim (fun h => (us i (mem_union_right _ h)).symm) (fun h => (ua i h).symm)
    · exact fun h w hw => h w fun i hi => (hw i hi).trans (ua _ hi)
  have l₂ : L / N ≤ cond M.joint {y} (R 2 ∪ R 3) z :=
    bound z _ _ w₂ q (fun i hi => ((mem_union.mp hi).elim
      (fun h => (mem_singleton.mp h).symm ▸ zy) (zs i)).symm) h₂
        (c₂.imp_right fun h w hw => h w fun i hi => (hw i hi).trans (zs i hi))
  have nm (v : State n) (S : Finset (Fin n)) : cond M.joint S ∅ v = marg M.joint S v := by
    rw [cond, union_empty, marg_empty, ← M.doJoint_empty v, M.sum_doJoint hG,div_one]
  have l₀ : L/N ≤ cond M.joint (R 2) {t} z := by
    refine bound z _ _ w₀ q ?_ h₀ (c₀.imp_right ?_)
    · intro i hi
      rcases mem_union.mp hi with h|h
      · rw [zs _ (mem_union_left _ h),agreeAB i (mem_union_left _ h),agreeA i h]
      · rw [mem_singleton.mp h]; exact zt.symm
    · exact fun h w hw => h w ((hw t (mem_singleton_self t)).trans zt)
  have l₃ : L ≤ cond M.joint {t} ∅ u := by
    rw [nm]
    apply lo₃.trans (lm u _ _ ?_)
    simpa only [mem_singleton, forall_eq] using hT.trans ut.symm
  have hval := hv (fun _ => 5) M z
  simp only [eval_value,value,avg,pr,Model.doJoint_empty,hr.treatment,hr.outcome,singleton_union] at hval
  have nn (S H : Finset (Fin n)) (w : State n) : 0 ≤ cond M.joint S H w :=
    (div_pos (Earlier24.positive_margin _ _ _) (Earlier24.positive_margin _ _ _)).le
  have lo (v : State n) : 0 ≤ ∑ w ∈ off {t} v,
      cond M.joint (R 3) (insert t (R 2)) w * cond M.joint {t} ∅ w :=
    sum_nonneg fun _ _ => mul_nonneg (nn _ _ _) (nn _ _ _)
  have inner : L/N * L ≤ ∑ w ∈ off {t} z,
      cond M.joint (R 3) (insert t (R 2)) w * cond M.joint {t} ∅ w :=
    (mul_le_mul l₁ l₃ hl.le (nn _ _ _)).trans
      (single_le_sum (fun w _ => mul_nonneg (nn _ _ w) (nn _ _ w)) hu)
  have nl := (div_pos hl hn).le
  have bad : L/N * (L/N * (L/N * L)) ≤ N * e := by
    apply le_trans _ u₃
    rw [← hval]
    exact (mul_le_mul l₀ (mul_le_mul l₂ inner (mul_nonneg nl hl.le) (nn _ _ _))
      (mul_nonneg nl (mul_nonneg nl hl.le)) (nn _ _ _)).trans
        (single_le_sum (fun v _ => mul_nonneg (nn _ _ v) (mul_nonneg (nn _ _ v) (lo v)))
          (show z ∈ off (R 2 ∪ R 3) z by simp [off]))
  have last : L*L*L*L ≤ N*N*N*N*e := by
    calc
      _ = (L/N * (L/N * (L/N * L))) * (N*N*N) := by
        rw [show L/N * (L/N * (L/N * L)) * (N*N*N) =
          L * ((L/N * N) * ((L/N * N) * (L/N * N))) by ring, div_mul_cancel₀ _ hn.ne']
        ring
      _ ≤ (N*e) * (N*N*N) := mul_le_mul_of_nonneg_right bad (mul_pos (mul_pos hn hn) hn).le
      _ = _ := by ring
  exact (not_lt_of_ge last) small

end Obstruction48

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open SetTools
namespace Terminal
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
  {t y : Fin n} {S A : Finset (Fin n)}

def triple (t y : Fin n) (S : Finset (Fin n)) : Fin 3 → Finset (Fin n) := ![{t},{y},S]

lemma bind3 (ty : t ≠ y) (ta : t ∉ S) (ya : y ∉ S) : Binding (triple t y S) t y := by
  refine ⟨rfl,rfl,?_⟩
  intro i j
  have cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases cases i with rfl|rfl|rfl <;> rcases cases j with rfl|rfl|rfl <;>
    simp [triple,ta,ya,ty,Ne.symm ty]

lemma source (h : ¬ DSep G A {t} ∅) : ∃ s, Reaches G s t ∧ s ∈ ancestors G A := by
  by_contra! no
  exact h (Earlier14.marginal_sep no).symm

def Three (G : Graph (Fin n)) (t y : Fin n) (A : Finset (Fin n)) :=
  SetFormula.Valid G (fun _ => Fin 3) (Earlier14.F.bindSets (triple t y A)) t y

def Contacts (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  ∀ b ∈ B, ¬ DSep G {t} {b} ((A ∪ B) \ {b}) ∧ ¬ DSep G {y} {b} ((A ∪ B) \ {b})

end Terminal

/- When t reaches the union, the five states distinguish the three
assignments needed by the conditional factors, the assignment for the
treatment margin, and a default value. The missing entry at p makes
the conditioning event for the inner sum rare. A moral connection
from t to the outcome forces the other missing entry at u. -/
namespace Terminal
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
  {t y : Fin n} {S A : Finset (Fin n)}

-- Choose the rare table entry at a child of t on a path to A,
-- or at t itself when the dependence comes from upstream.
lemma selectSite (hg : Acyclic G) (ta : t ∉ A) (h : ¬ DSep G A {t} ∅) :
    ∃ p, (t ∈ G p ∧ p ∈ ancestors (under G {t}) A) ∨
      (p = t ∧ ∃ s, s ≠ t ∧ Reaches G s t ∧ s ∈ ancestors (under G {t}) A) := by
  by_cases ht : t ∈ ancestors G A
  · obtain ⟨a,ha,e⟩ := anc_iff_reaches.mp ht
    rcases e.cases_head with rfl|⟨p,hp,e⟩
    · exact (ta ha).elim
    exact ⟨p,.inl ⟨hp,anc_iff_reaches.mpr ⟨a,ha,
      reach_cut_out_of_no_reaches e (mem_parent_no_reverse hg hp)⟩⟩⟩
  obtain ⟨s,p,ha⟩ := source h
  obtain ⟨a,ham,q⟩ := anc_iff_reaches.mp ha
  exact ⟨t,.inr ⟨rfl,s,fun e => ht (e ▸ ha),p,anc_iff_reaches.mpr
    ⟨a,ham,reach_cut_out q (fun j e r => ht (anc_iff_reaches.mpr ⟨a,ham,r.head e⟩))⟩⟩⟩

open Obstruction48 in
lemma downstream (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hAT : ¬ DSep G (R 2) {t} ∅) (h₁ : ¬ DSep G (R 3) {t} (R 2))
    (h₂ : ¬ DSep G {y} {t} (R 2 ∪ R 3))
    (ht : t ∈ ancestors G (R 2 ∪ R 3)) : False := by
  classical
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := Earlier24.apart hr
  let A := R 2
  let S := R 2 ∪ R 3
  have ts : t ∉ S := by simp [S,ta,tb]
  have ys : y ∉ S := by simp [S,ya,yb]
  obtain ⟨u,us,path,bridge⟩ := Earlier14.out_bridge (bind3 ty ts ys) ht h₂
  change u ∉ S at us
  change Reaches (under G S) u y at path
  obtain ⟨p,site⟩ := selectSite hg ta hAT
  let z : State n := fun _ => 0
  let w : State n := fun i => if i ∈ A then 0 else 1
  let v : State n := fun i => if i ∈ S then w i else 2
  let d : State n := fun i => if i = t then 1 else 3
  let fits (c : Fin n) (x : State n) (k : Fin 5) (r : State n) :=
    k = r c ∧ ∀ j ∈ G c, x j = r j
  let good (c : Fin n) (x : State n) (k : Fin 5) :=
    k = 4 ∨ fits c x k z ∨ (c ≠ p ∧ fits c x k w) ∨
      (c ≠ u ∧ fits c x k v) ∨ fits c x k d
  have all (x r : State n) (c) (h : fits c x (x c) r) (j) (hj : j ∈ insert c (G c)) :
      x j = r j := (mem_insert.mp hj).elim (fun e => e.symm ▸ h.1) (h.2 j)
  have wt : w t = 1 := ite_eq_right ta
  have vt : v t = 2 := ite_eq_right ts
  have dt : d t = 1 := ite_eq_left rfl
  have ng (x : State n) (hx : ∀ i, good i x (x i))
      (ha : ∀ i ∈ A, x i = 0) : x t ≠ 1 := by
    intro et
    have low : ∀ i ∈ ancestors (under G {t}) A, x i ≠ 4 ∧ x i ≠ 3 ∧ i ≠ t := by
      apply Earlier24.back_prop
      · intro i hi
        rw [ha _ hi]
        exact ⟨by decide,by decide,ne_of_mem_of_not_mem hi ta⟩
      intro i hi j hj
      obtain ⟨e,ne⟩ := mem_sdiff.mp hj
      refine ⟨?_,?_,mt mem_singleton.mpr ne⟩ <;>
        rcases hx i with h|h|h|h|h
      all_goals first
        | exact (hi.1 h).elim
        | exact (hi.2.1 (h.1.trans (ite_eq_right hi.2.2))).elim
        | rw [h.2 _ e]; decide
        | rw [h.2.2 _ e]; unfold v w; split_ifs <;> decide
        | rw [h.2.2 _ e]; unfold w; split <;> decide
    rcases site with ⟨e,hp⟩ | ⟨eq,s,ns,r,hs⟩
    · have h := low p hp
      rcases hx p with k|k|k|k|k
      · exact h.1 k
      · exact (by decide : (1 : Fin 5) ≠ 0) (et.symm.trans (k.2 t e))
      · exact k.1 rfl
      · exact (by decide : (1 : Fin 5) ≠ 2) (et.symm.trans ((k.2.2 t e).trans vt))
      · exact h.2.1 (k.1.trans (ite_eq_right h.2.2))
    · have force : ∀ i ∈ ancestors G {t}, x i = d i := by
        apply Earlier24.back_prop
        · simpa only [mem_singleton,forall_eq] using et.trans dt.symm
        intro i hi j hj
        rcases hx i with k|k|k|k|k
        · rw [hi] at k; unfold d at k; split at k <;> contradiction
        · have e := hi.symm.trans k.1; unfold d z at e; split at e <;> contradiction
        · have it : i ≠ t := fun e => k.1 (e.trans eq.symm)
          have e := hi.symm.trans k.2.1; simp [d,it,w] at e; split at e <;> contradiction
        · have e := hi.symm.trans k.2.1
          by_cases it : i = t
          · rw [it,dt,vt] at e; contradiction
          rw [show d i = 3 from ite_eq_right it] at e; unfold v w at e; split_ifs at e <;> contradiction
        exact k.2 _ hj
      exact (low s hs).2.1 ((force s (anc_iff_reaches.mpr ⟨t,mem_singleton_self _,r⟩)).trans
        (ite_eq_right ns))
  have force2 (x : State n) (i) (hi : x i = 2) (h : good i x (x i)) :
      i ≠ u ∧ fits i x (x i) v := by
    rcases h with e|e|e|e|e
    · rw [hi] at e; contradiction
    · exact ((by decide : (2 : Fin 5) ≠ 0) (hi.symm.trans e.1)).elim
    · have k := hi.symm.trans e.2.1; unfold w at k; split at k <;> contradiction
    · exact e
    · have k := hi.symm.trans e.1; unfold d at k; split at k <;> contradiction
  have gz (i) : good i z (z i) := .inr (.inl ⟨rfl,fun _ _ => rfl⟩)
  refine rare_obstruction hg hr hv good ?_ (fun _ _ => .inl rfl) z w v d
    (fun i hi => (show w i = 0 from ite_eq_left hi).symm)
    (fun _ hi => ite_eq_left hi) (dt.trans wt.symm)
    (fun _ => .inr (.inr (.inr (.inr ⟨rfl,fun _ _ => rfl⟩))))
    p u (fun i _ => gz i) (.inl (gz u))
    (fun i h => .inr (.inr (.inl ⟨h,rfl,fun _ _ => rfl⟩)))
    (fun i h => .inr (.inr (.inr (.inl ⟨h,rfl,fun _ _ => rfl⟩)))) (.inr ?_) (.inr ?_) ?_
  · intro c x x' h
    funext k
    have e (r) : fits c x k r = fits c x' k r := by
      unfold fits
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h j hj])
    simp only [good,e]
  · intro x hx g
    exact ng x g (fun i hi => (hx i (mem_insert_of_mem hi)).trans (ite_eq_left hi))
      ((hx t (mem_insert_self _ _)).trans wt)
  · intro x hx g
    have hxs (i) (hi : i ∈ S) : x i = w i := (hx i hi).trans (ite_eq_left hi)
    have nt := ng x g (fun i hi => (hxs i (mem_union_left _ hi)).trans (ite_eq_left hi))
    have lo : ∀ i ∈ ancestors G S, x i ≠ 4 ∧ x i ≠ 3 := by
      apply Earlier24.back_prop
      · intro i hi; rw [hxs _ hi]; unfold w; split <;> decide
      intro i hi j hj
      rcases g i with e|e|e|e|e
      · exact (hi.1 e).elim
      · rw [e.2 _ hj]; decide
      · rw [e.2.2 _ hj]; unfold w; split <;> decide
      · rw [e.2.2 _ hj]; unfold v w; split_ifs <;> decide
      by_cases it : i = t
      · exact (nt ((it ▸ e.1 : x t = d t).trans dt)).elim
      exact (hi.2 (e.1.trans (ite_eq_right it))).elim
    have cases (c) (hc : c ∈ ancestors G S) :
        fits c x (x c) z ∨ fits c x (x c) w ∨ fits c x (x c) v := by
      rcases g c with e|e|e|e|e
      · exact ((lo c hc).1 e).elim
      · exact .inl e
      · exact .inr (.inl e.2)
      · exact .inr (.inr e.2)
      by_cases it : c = t
      · exact (nt ((it ▸ e.1 : x t = d t).trans dt)).elim
      exact ((lo c hc).2 (e.1.trans (ite_eq_right it))).elim
    have nz : x t ≠ 0 := by
      intro et
      apply h₁
      apply DSep.symm
      apply Earlier24.sep_coloring (fun i => x i = 0) (by simpa using et)
      · intro i hi
        rw [hxs _ (mem_union_right _ hi),show w i = 1 from ite_eq_right (disjoint_right.mp ab hi)]
        decide
      intro c hc i hi ia j hj ja
      rw [union_assoc,union_comm (R 3),singleton_union] at hc
      have hc' : c ∈ ancestors G S := by
        obtain ⟨k,hk,e⟩ := anc_iff_reaches.mp hc
        rcases mem_insert.mp hk with rfl | hk
        · exact Earlier24.anc_trans e ht
        exact anc_iff_reaches.mpr ⟨k,hk,e⟩
      have vn (l) (hl : l ∉ A) : v l ≠ 0 := by
        unfold v w; rw [ite_eq_right hl]; split <;> decide
      rcases cases c hc' with h|h|h
      · rw [all x z c h i hi,all x z c h j hj]
      · rw [all x w c h i hi,all x w c h j hj]; simp [w,A,ia,ja]
      rw [all x v c h i hi,all x v c h j hj]
      exact iff_of_false (vn i ia) (vn j ja)
    have et : x t = 2 := by
      have h := lo t ht
      omega
    have eu : x u = 2 := by
      apply bridge (fun i => x i = 2) et
      intro c hc i hi ni j hj nj
      change i ∉ S at ni
      change j ∉ S at nj
      change x i = 2 ↔ x j = 2
      rcases cases c hc with h|h|h
      · rw [all x z c h i hi,all x z c h j hj]
      · rw [all x w c h i hi,all x w c h j hj]
        unfold w; split_ifs <;> decide
      rw [all x v c h i hi,all x v c h j hj]; simp [v,ni,nj]
    exact (force2 x u eu (g u)).1 rfl
  · intro x xt xy g
    have e : ∀ i ∈ ancestors (under G S) {y}, x i = 2 := by
      apply Earlier24.back_prop
      · simpa only [mem_singleton,forall_eq] using xy.trans (show v y = 2 from ite_eq_right ys)
      intro i hi j hj
      have ne : i ≠ t := fun e => (by decide : (2 : Fin 5) ≠ 0) ((e ▸ hi : x t = 2).symm.trans xt)
      exact ((force2 x i hi (g i ne)).2.2 j (mem_sdiff.mp hj).1).trans (ite_eq_right (mem_sdiff.mp hj).2)
    have eu := e u (anc_iff_reaches.mpr ⟨y,mem_singleton_self _,path⟩)
    have ne : u ≠ t := fun e => (by decide : (2 : Fin 5) ≠ 0) ((e ▸ eu : x t = 2).symm.trans xt)
    exact (force2 x u eu (g u ne)).1 rfl
end Terminal

/- Two Shape14 tests at a sink treatment.
The test on the union puts every remaining B in the ancestors of
t, y or A. The test on A supplies a coloring there. A vertex of B
that cannot be removed would have to take both colors. -/

namespace Terminal
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
  {t y b : Fin n} {S A B : Finset (Fin n)}

lemma cover (hg : Acyclic G) (ty : t ≠ y) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (v : Three G t y (A ∪ B)) (red : Contacts G t y A B) :
    ancestors G (A ∪ B) ⊆ ancestors G (insert y (insert t A)) := by
  let L := ancestors G (insert y (insert t A))
  have sub : A ∪ B ⊆ L := by
    by_contra hn
    obtain ⟨a,ha,ba,sink⟩ := Earlier24.last_vertex (t := t) (y := y) hg (fun i => i ∉ L)
      (fun _ _ h p e => h (Earlier24.anc_trans p e))
      (fun _ _ h p => h (Earlier24.anc_trans p (ancSelf _ _ (by simp))))
      (fun _ _ h p => h (Earlier24.anc_trans p (ancSelf _ _ (by simp))))
      (by exact not_subset.mp hn : ∃ i ∈ A ∪ B, i ∉ L)
    have hb := (mem_union.mp ha).resolve_left
      (fun m => ba (ancSelf _ _ (mem_insert_of_mem (mem_insert_of_mem m))))
    obtain ⟨ct,cy⟩ := red a hb
    obtain ⟨p,_,ph,pt,pc⟩ := Earlier14.sink_contact ha ht
      (fun i hi => sink i (Earlier24.anc_sub hi (subset_insert _ _))) ct
    obtain ⟨u,_,_,uy,uc⟩ := Earlier14.sink_contact ha hy
      (fun i hi => sink i (Earlier24.anc_sub hi (insert_subset_insert _ (subset_insert _ _)))) cy
    apply Earlier14.no_color_bridge (bind3 ty ht hy) v
      (anc_iff_reaches.mpr ⟨t,mem_singleton_self _,pt⟩) ph uy
    intro P hp hc
    apply uc P hc
    intro k hk ka
    by_contra hn
    apply pc (fun j => ¬ P j) (fun c h i hi ni j hj nj => not_congr (hc c h i hi ni j hj nj)) _ hp
    exact fun j hj ja hh => hn ((hc a (ancSelf _ _ ha) j
      (mem_insert_of_mem hj) ja k (mem_insert_of_mem hk) ka).mp hh)
  intro i hi
  obtain ⟨j,hj,e⟩ := anc_iff_reaches.mp hi
  exact Earlier24.anc_trans e (sub hj)

lemma endpoint (hb : b ∈ S) (ba : b ∉ A) (asub : A ⊆ S) (ht : t ∉ S)
    (link : ¬ DSep G {t} {b} (S \ {b}))
    (P : Fin n → Prop) (pb : P b)
    (cl : Earlier24.ClosedAt G (ancestors G S) A P) :
    ∃ i ∈ ancestors G S, P i ∧ Reaches (under G A) i t := by
  classical
  by_contra no
  apply link
  apply DSep.symm
  apply Earlier24.sep_coloring (fun i => i ∈ ancestors G S ∧ P i)
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨ancSelf _ _ hb,pb⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact fun h => no ⟨_,h.1,h.2,.refl⟩
  rw [union_comm {b},union_assoc,singleton_union,singleton_union,← erase_eq,insert_erase hb]
  intro c hc i hi ni j hj nj
  have sub : A ⊆ S \ {b} := fun k hk => mem_sdiff.mpr ⟨asub hk,
    mt mem_singleton.mp (ne_of_mem_of_not_mem hk ba)⟩
  rw [erase_eq] at ni nj
  have ia := mt (@sub i) ni
  have ja := mt (@sub j) nj
  by_cases h : c ∈ ancestors G S
  · have inc : insert c (G c) ⊆ ancestors G S := insert_subset h (paClosed _ _ h)
    simp only [inc hi,inc hj,true_and]
    exact cl c h i hi ia j hj ja
  have ct : Reaches (under G A) c t := by
    obtain ⟨k,hk,q⟩ := anc_iff_reaches.mp hc
    rcases mem_insert.mp hk with rfl | hk
    · exact (Earlier24.reach_cut_last q).resolve_right (fun h' => h (Earlier24.anc_sub h' asub))
    exact (h (anc_iff_reaches.mpr ⟨_,hk,q⟩)).elim
  have neg (k) (hk : k ∈ insert c (G c)) (ka : k ∉ A) : ¬ (k ∈ ancestors G S ∧ P k) := by
    intro e
    refine no ⟨_,e.1,e.2,?_⟩
    rcases mem_insert.mp hk with rfl|hk
    · exact ct
    exact ct.head (mem_sdiff.mpr ⟨hk,ka⟩)
  exact iff_of_false (neg i hi ia) (neg j hj ja)

lemma incompatible (hg : Acyclic G) (ty : t ≠ y) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (ab : Disjoint A B) (hb : B.Nonempty)
    (va : Three G t y A) (vs : Three G t y (A ∪ B)) (red : Contacts G t y A B)
    (nc : ∀ i ∈ ancestors G (A ∪ B), Reaches G i t → Reaches G i y → False) : False := by
  classical
  let S := A ∪ B
  have cov := cover hg ty ht hy vs red
  have ta : t ∉ A := fun h => ht (mem_union_left _ h)
  have ya : y ∉ A := fun h => hy (mem_union_left _ h)
  let P (i : Fin n) := ∃ p, Reaches (under G A) p t ∧
      ∀ Q, Q p → Earlier14.ClosedOn G A Q → Q i
  have root (i) (h : Reaches (under G A) i t) : P i := ⟨i,h,fun _ e _ => e⟩
  have neg (i) (hi : i ∈ ancestors G S) (h : Reaches (under G A) i y) : ¬ P i := by
    rintro ⟨p,hp,eq⟩
    by_cases ha : p ∈ ancestors G A
    · exact Earlier14.no_color_bridge (bind3 ty ta ya) va
        (anc_iff_reaches.mpr ⟨t,mem_singleton_self _,hp⟩) ha h eq
    have pi : i = p := by
      apply eq (fun j => j = p) rfl
      intro c hc j hj _ k hk _
      have f : insert c (G c) ⊆ ancestors G A := insert_subset hc (paClosed _ _ hc)
      exact iff_of_false (ne_of_mem_of_not_mem (f hj) ha) (ne_of_mem_of_not_mem (f hk) ha)
    subst i
    exact nc _ hi (reaches_sub (Earlier24.sub_under _ _) hp) (reaches_sub (Earlier24.sub_under _ _) h)
  have cl : Earlier24.ClosedAt G (ancestors G S) A P := by
    intro c hc i hi ia j hj ja
    by_cases ha : c ∈ ancestors G A
    · constructor
      · rintro ⟨p,hp,q⟩
        exact ⟨p,hp,fun Q hq cl => (cl c ha i hi ia j hj ja).mp (q Q hq cl)⟩
      · rintro ⟨p,hp,q⟩
        exact ⟨p,hp,fun Q hq cl => (cl c ha i hi ia j hj ja).mpr (q Q hq cl)⟩
    have f : insert c (G c) ⊆ ancestors G S := insert_subset hc (paClosed _ _ hc)
    obtain ⟨k,hk,q⟩ := anc_iff_reaches.mp (cov hc)
    have e (l) (hl : l ∈ insert c (G c)) (la : l ∉ A) : Reaches (under G A) l k := by
      have p := (Earlier24.reach_cut_last q).resolve_right ha
      rcases mem_insert.mp hl with rfl | hl
      · exact p
      exact p.head (mem_sdiff.mpr ⟨hl,la⟩)
    rcases mem_insert.mp hk with rfl | hk
    · exact iff_of_false (neg i (f hi) (e i hi ia)) (neg j (f hj) (e j hj ja))
    rcases mem_insert.mp hk with rfl | hk
    · exact iff_of_true (root i (e i hi ia)) (root j (e j hj ja))
    exact (ha (anc_iff_reaches.mpr ⟨_,hk,q⟩)).elim
  obtain ⟨b,hb⟩ := hb
  have bs := mem_union_right A hb
  have ba := disjoint_right.mp ab hb
  obtain ⟨ct,cy⟩ := red b hb
  have pb : P b := by
    by_contra h
    obtain ⟨i,_,hn,hit⟩ := endpoint bs ba subset_union_left ht ct (fun i => ¬ P i) h
      (fun c hc i hi ia j hj ja => not_congr (cl c hc i hi ia j hj ja))
    exact hn (root i hit)
  obtain ⟨i,hi,hp,hiy⟩ := endpoint bs ba subset_union_left hy cy P pb cl
  exact neg i hi hiy hp

end Terminal

/- Scale the probability of one treatment value by r, distributing
the remaining mass equally between the two other values. Clear
denominators before evaluating at zero and at the reciprocal of the
treatment margin. These evaluations give the two Shape14 tests. -/
namespace Terminal
open SetTools.Lines
noncomputable section
abbrev X (n : ℕ) := Fin n → Fin 3
abbrev Net {n : ℕ} (G : Graph (Fin n)) := Model G (fun _ => Fin 3)
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
  {t y k : Fin n} {S A B : Finset (Fin n)}

theorem margFix (M : Net G) (hk : k ∉ B) (z : X n) (u : Fin 3) :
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

lemma scale (hg : Acyclic G) (ho : ∀ i, t ∉ G i) (M : Net G) (x : X n)
    (r : ℝ) (hr : 0 < r) (he : r ≤ 1) :
    ∃ N : Net G,
      N.effect t y x = M.effect t y x ∧
      (∀ S, t ∉ S → ∀ z, marg N.joint S z = marg M.joint S z) ∧
      (∀ S, t ∉ S → ∀ z : X n, z t = x t → ∀ u : Fin 3,
        marg N.joint (insert t S) (Function.update z t u) =
          if u = x t then r * marg M.joint (insert t S) z
          else (marg M.joint S z - r * marg M.joint (insert t S) z) / 2) := by
  classical
  let f (i : Fin n) (z : X n) (u : Fin 3) :=
    if i = t then if u = x t then r * M.cpt t z (x t) else (1-r*M.cpt t z (x t))/2
    else M.cpt i z u
  have cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  let N : Net G := {
    cpt := f
    local_ := by
      intro i z w h
      by_cases e : i = t
      · subst i; simp only [f,M.local_ t z w h]
      simp only [f,e,ite_false,M.local_ _ _ _ h]
    pos := by
      intro i z u
      have hm : M.cpt t z (x t) < 1 := by
        have h := M.norm t z
        rw [Fin.sum_univ_three] at h
        rcases cases (x t) with e|e|e <;> rw [e] <;>
          linarith [M.pos t z 0,M.pos t z 1,M.pos t z 2]
      have h := (mul_le_of_le_one_left (M.pos t z (x t)).le he).trans_lt hm
      unfold f
      split_ifs
      · exact mul_pos hr (M.pos _ _ _)
      · linarith
      exact M.pos _ _ _
    norm := by
      intro i z
      by_cases e : i = t
      · rcases cases (x t) with h|h|h <;> simp [f,e,h,Fin.sum_univ_three] <;> ring
      simp [f,e,M.norm]
  }
  have same (i) (h : i ≠ t) : N.cpt i = M.cpt i := by
    funext z u; exact ite_eq_right h
  have s := sameMarginSink hg ho M N (fun i hi => (same i hi).symm)
  refine ⟨N,?_,s,?_⟩
  · unfold Model.effect
    congr 1
    funext z
    unfold Model.doJoint
    split
    · exact prod_congr rfl fun i hi => by rw [same i (by simpa using hi)]
    rfl
  intro S ht z ez
  let a := r * marg M.joint (insert t S) z
  let m (u : Fin 3) := marg N.joint (insert t S) (Function.update z t u)
  have main : m (x t) = a := by
    unfold m a
    rw [← ez,Function.update_eq_self]
    unfold marg
    rw [mul_sum]
    refine sum_congr rfl fun w hw => ?_
    simp only [mem_filter,mem_univ,true_and] at hw
    have et := (hw t (mem_insert_self _ _)).trans ez
    unfold Model.joint
    rw [← mul_prod_erase _ _ (mem_univ t), ← mul_prod_erase _ (fun i => M.cpt i w (w i)) (mem_univ t)]
    have eq : N.cpt t w (w t) = r * M.cpt t w (w t) := by simp [N,f,et]
    rw [eq,mul_assoc]
    congr 2
    exact prod_congr rfl fun i hi => by rw [same i (ne_of_mem_erase hi)]
  have eq (u v : Fin 3) (hu : u ≠ x t) (hv : v ≠ x t) : m u = m v := by
    unfold m
    rw [margFix N ht,margFix N ht]
    refine sum_congr rfl fun w _ => prod_congr rfl fun i _ => ?_
    have e (u : Fin 3) : N.cpt i (Function.update w t u) = N.cpt i w :=
      N.local_ _ _ _ fun j hj => Function.update_of_ne (show j ≠ t by rintro rfl; exact ho i hj) _ _
    rw [e,e]
    by_cases it : i = t
    · subst i; simp [N,f,hu,hv]
    rw [Function.update_of_ne it,Function.update_of_ne it]
  have total : ∑ u, m u = marg M.joint S z := (sum_marg_insert N.joint ht z).trans (s _ ht z)
  rw [Fin.sum_univ_three] at total
  intro u
  change m u = if u = x t then a else (marg M.joint S z - a) / 2
  split
  next eu => rw [eu,main]
  next eu =>
    have each (i : Fin 3) : m i = if i = x t then a else m u := by
      split
      next e => rw [e,main]
      next e => exact eq _ _ e eu
    rw [each 0,each 1,each 2] at total
    rcases cases (x t) with h|h|h <;> simp [h] at total <;> linarith

def den (M : Net G) (t : Fin n) (A : Finset (Fin n)) (z : X n) (r : ℝ) :=
  marg M.joint A z - r * marg M.joint (insert t A) z

def num (M : Net G) (t y : Fin n) (A B : Finset (Fin n)) (z : X n) (r : ℝ) :=
  cond M.joint A {t} z * cond M.joint {y} (A ∪ B) z *
    (cond M.joint B (insert t A) z * (r * marg M.joint {t} z) * den M t A z r +
      (marg M.joint (A ∪ B) z - r * marg M.joint (insert t (A ∪ B)) z) *
        (1 - r * marg M.joint {t} z))

lemma scaled (hg : Acyclic G) (ho : ∀ i, t ∉ G i) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (M : Net G) (x : X n)
    (r : ℝ) (hp : 0 < r) (he : r ≤ 1) :
    (∀ z ∈ off (R 2 ∪ R 3) x, den M t (R 2) z r ≠ 0) ∧
    (∑ z ∈ off (R 2 ∪ R 3) x, num M t y (R 2) (R 3) z r / den M t (R 2) z r) =
      M.effect t y x := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := Earlier24.apart hr
  obtain ⟨N,eff,fixed,h⟩ := scale (y := y) hg ho M x r hp he
  let A := R 2
  let B := R 3
  let S := A ∪ B
  have ts : t ∉ S := by simp [S,A,B,ta,tb]
  have et (z) (hz : z ∈ off S x) : z t = x t := by
    simp only [off,mem_filter,mem_univ,true_and] at hz
    exact hz _ ts
  have hd (z) (hz : z ∈ off S x) : den M t A z r ≠ 0 := by
    obtain ⟨u,hu⟩ := exists_ne (x t)
    have e := massPos N (insert t A) (Function.update z t u)
    rw [h _ ta _ (et z hz),ite_eq_right hu] at e
    exact fun bad => e (by change den M t A z r / 2 = 0; rw [bad,zero_div])
  refine ⟨hd,?_⟩
  rw [← eff,← hv (fun _ => 3) N x,eval_value,value,hr.treatment,hr.outcome]
  refine sum_congr rfl fun z hz => ?_
  have ze := et z hz
  have chosen (U) (hu : t ∉ U) :
      marg N.joint (insert t U) z = r * marg M.joint (insert t U) z := by
    have e := h U hu z ze (x t)
    rw [ite_eq_left rfl,← ze,Function.update_eq_self] at e
    exact e
  have a : pr N ∅ A {t} z = cond M.joint A {t} z := by
    simp only [pr,Model.doJoint_empty,cond,union_comm A {t},singleton_union]
    rw [chosen _ ta,show marg N.joint {t} z = _ from chosen ∅ (notMem_empty t),
      mul_div_mul_left _ _ hp.ne',insert_empty_eq]
  have q : pr N ∅ {y} S z = cond M.joint {y} S z := by
    simp only [pr,Model.doJoint_empty,cond,singleton_union]
    rw [fixed _ (by simp [ty,ts]),fixed _ ts]
  have norm (L : Net G) (w : X n) : marg L.joint ∅ w = 1 := by
    rw [marg_empty,← L.doJoint_empty w,L.sum_doJoint hg]
  let c := cond M.joint B (insert t A) z * (r * marg M.joint {t} z)
  let d := (marg M.joint S z - r * marg M.joint (insert t S) z) / den M t A z r *
    ((1 - r * marg M.joint {t} z) / 2)
  have eB : B ∪ insert t A = insert t S := by rw [union_insert,union_comm B]
  have term (u : Fin 3) :
      pr N ∅ B ({t} ∪ A) (Function.update z t u) *
        pr N ∅ {t} ∅ (Function.update z t u) = if u = x t then c else d := by
    simp only [pr,Model.doJoint_empty,cond,union_empty,norm,div_one,singleton_union,eB]
    have hh := h ∅ (notMem_empty _) z ze u
    simp only [insert_empty_eq,norm] at hh
    rw [h S ts z ze u,h A ta z ze u,hh]
    split
    · unfold c
      rw [cond,eB,mul_div_mul_left _ _ hp.ne']
    · unfold d den
      rw [div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]
  have av : avg N {t} A B z = c + d + d := by
    unfold avg
    rw [← insert_empty_eq,sum_off_insert (notMem_empty t),off_empty,sum_singleton]
    simp only [insert_empty_eq,term,Fin.sum_univ_three]
    rcases (show ∀ u : Fin 3, u = 0 ∨ u = 1 ∨ u = 2 by decide) (x t) with h|h|h <;>
      simp [h] <;> ring
  change num M t y A B z r / den M t A z r = pr N ∅ A {t} z * (pr N ∅ {y} S z * avg N {t} A B z)
  rw [a,q,av]
  unfold num c d
  change _ = cond M.joint A {t} z * (cond M.joint {y} (A ∪ B) z * _)
  rw [div_eq_iff (hd z hz)]
  generalize hm : den M t A z r = D
  have ne := hm ▸ hd z hz
  unfold S
  generalize marg M.joint (A ∪ B) z - r * marg M.joint (insert t (A ∪ B)) z = w
  conv_lhs => rw [← div_mul_cancel₀ w ne]
  ring
end
end Terminal
namespace Terminal
open SetTools.Lines
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
  {t y k : Fin n} {S A B : Finset (Fin n)}

-- Clear the denominators on an infinite set before evaluating elsewhere.
lemma extrapolate {κ : Type} [DecidableEq κ] (U : Finset κ) (D N : κ → ℝ → ℝ)
    (c : ℝ → ℝ) (hc : Poly c) (hd : ∀ i, Poly (D i)) (hn : ∀ i, Poly (N i))
    {I : Set ℝ} (hi : I.Infinite)
    (he : ∀ s ∈ I, (∀ i ∈ U, D i s ≠ 0) ∧ ∑ i ∈ U, N i s / D i s = c s)
    (u : ℝ) (hu : ∀ i ∈ U, D i u ≠ 0) :
    ∑ i ∈ U, N i u / D i u = c u := by
  let f (i : κ) (s : ℝ) := N i s * ∏ j ∈ U.erase i, D j s
  let g (s : ℝ) := (∑ i ∈ U, f i s) - c s * ∏ i ∈ U, D i s
  have pg : Poly g := (sumP U f (fun i _ => (hn i).mul (prodP _ D (fun j _ => hd j)))).sub
    (hc.mul (prodP U D (fun i _ => hd i)))
  have eq (s : ℝ) (h : ∀ i ∈ U, D i s ≠ 0) :
      g s = 0 ↔ ∑ i ∈ U, N i s / D i s = c s := by
    have h' : (∏ i ∈ U, D i s) ≠ 0 := prod_ne_zero_iff.mpr h
    have e : (∑ i ∈ U, f i s) = (∑ i ∈ U, N i s / D i s) * ∏ i ∈ U, D i s := by
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      rw [← mul_prod_erase U (fun j => D j s) hi,← mul_assoc,div_mul_cancel₀ _ (h _ hi)]
    unfold g
    rw [e,sub_eq_zero,mul_left_inj' h']
  exact (eq u hu).mp (pg.zero hi (fun s hs => (eq s (he s hs).1).mpr (he s hs).2) u)

lemma extendScale (hg : Acyclic G) (ho : ∀ i, t ∉ G i) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (M : Net G) (x : X n)
    (u : ℝ) (hu : ∀ z ∈ off (R 2 ∪ R 3) x, den M t (R 2) z u ≠ 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, num M t y (R 2) (R 3) z u / den M t (R 2) z u) =
      M.effect t y x := by
  have v : Poly (fun r => r) := by simpa [blend] using linear 0 1
  have d (z) : Poly (den M t (R 2) z) := (const _).sub (v.mul (const _))
  apply extrapolate _ _ _ _ (const _) d _ (infiniteLine.sdiff (Set.finite_singleton (0:ℝ))) _ u hu
  · intro z
    exact (const _).mul ((((const _).mul (v.mul (const _))).mul (d z)).add
      (((const _).sub (v.mul (const _))).mul ((const _).sub (v.mul (const _)))))
  intro s hs
  exact scaled hg ho hr hv M x s (lt_of_le_of_ne hs.1.1 (Ne.symm hs.2)) hs.1.2

lemma getA (hg : Acyclic G) (ho : ∀ i, t ∉ G i) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) : Three G t y (R 2) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := Earlier24.apart hr
  intro M x
  rw [Earlier14.eval_score (bind3 ty ta ya),Earlier14.score,
    ← extendScale hg ho hr hv M x 0 (by simp only [den,zero_mul,sub_zero]; exact fun _ _ => massPos M _ _)]
  change (∑ z ∈ off (R 2) x, cond M.joint (R 2) {t} z * cond M.joint {y} (R 2) z) = _
  rw [sum_off_union ab]
  refine sum_congr rfl fun w hw => ?_
  have total := pr_total M (disjoint_empty_right (R 3)) (disjoint_singleton_right.mpr yb)
    ab.symm w
  simp only [pr,Model.doJoint_empty] at total
  rw [total,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have a : cond M.joint (R 2) {t} z = cond M.joint (R 2) {t} w :=
    cond_congr _ _ _ (off_agree hz (disjoint_union_right.mpr ⟨ab.symm,disjoint_singleton_right.mpr tb⟩))
  simp only [num,den,zero_mul,mul_zero,zero_add,sub_zero,mul_one,a,union_comm (R 3) (R 2)]
  simp only [cond,union_comm (R 3) (R 2)]
  ring

def gap (M : Net G) (t : Fin n) (A : Finset (Fin n)) (z : X n) :=
  marg M.joint (insert t A) z - marg M.joint A z * marg M.joint {t} z

lemma getUnionGeneric (hg : Acyclic G) (ho : ∀ i, t ∉ G i) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (M : Net G) (x : X n)
    (good : ∀ z ∈ off (R 2 ∪ R 3) x, gap M t (R 2) z ≠ 0) :
    Earlier14.score (card := fun _ => 3) M.joint t y (R 2 ∪ R 3) x = M.effect t y x := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := Earlier24.apart hr
  let p := marg M.joint {t} x
  have eq (z) (hz : z ∈ off (R 2 ∪ R 3) x) : marg M.joint {t} z = p :=
    marg_congr _ _ (off_agree hz (disjoint_singleton_right.mpr (by simp [ta,tb])))
  have hp : p ≠ 0 := massPos M _ _
  have h (z) (hz : z ∈ off (R 2 ∪ R 3) x) : den M t (R 2) z p⁻¹ ≠ 0 := by
    intro e
    apply good z hz
    rw [gap,sub_eq_zero,eq z hz]
    rw [den,sub_eq_zero] at e
    rw [e,mul_comm p⁻¹,mul_assoc,inv_mul_cancel₀ hp,mul_one]
  rw [← extendScale hg ho hr hv M x p⁻¹ h,Earlier14.score]
  refine sum_congr rfl fun z hz => ?_
  rw [num,eq z hz,inv_mul_cancel₀ hp,sub_self,mul_zero,add_zero,mul_one,
    ← mul_assoc,mul_div_cancel_right₀ _ (h z hz)]
  have chain := condChain M (R 2) (R 3) {t} z
  rw [union_comm (R 3),union_comm (R 2) {t},singleton_union] at chain
  rw [chain]
  ring

end
end Terminal

/- The reciprocal evaluation first applies when all the gaps are
nonzero. Copying a common source realizes each gap separately.
Interpolation then gives the test on the union for every ternary model. -/
namespace Terminal
open SetTools.Lines
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
  {t y k : Fin n} {S A B : Finset (Fin n)}

-- Two high-probability configurations, one of them prescribed in advance.
lemma pair (G : Graph (Fin n)) (s : Fin n) (x : X n) :
    ∃ (M : Net G) (w : X n), (∀ i, Reaches G s i → w i ≠ x i) ∧
      (15 / 32 : ℝ) < M.joint x ∧ (15 / 32 : ℝ) < M.joint w := by
  classical
  let U (i : Fin n) := Reaches G s i
  have us : U s := .refl
  let w : X n := fun i => if U i then (exists_ne (x i)).choose else x i
  have diff (i) (hi : U i) : w i ≠ x i := by
    rw [show w i = _ from ite_eq_left hi]
    exact (exists_ne _).choose_spec
  have step (i) (hi : U i) (ne : i ≠ s) : ∃ j ∈ G i, U j := by
    rcases hi.cases_tail with e|⟨j,p,e⟩
    · exact (ne e).elim
    exact ⟨j,e,p⟩
  let pred (i : Fin n) (z : X n) := if ∀ j ∈ G i, z j = x j then x i else w i
  have px (i) : pred i x = x i := ite_eq_left (fun _ _ => rfl)
  have pw (i) (ne : i ≠ s) : pred i w = w i := by
    by_cases ui : U i
    · obtain ⟨j,hj,uj⟩ := step i ui ne
      exact ite_eq_right (fun e => diff _ uj (e j hj))
    simp [pred,show w i = x i from ite_eq_right ui]
  obtain ⟨q,hq,he,hpow⟩ := Earlier14.enough_mass n
  let f (i : Fin n) (z : X n) (u : Fin 3) : ℝ :=
    (if i = s then (if u = x i then q/2 else 0) + (if u = w i then q/2 else 0)
     else if u = pred i z then q else 0) + (1-q)/3
  let M : Net G := {
    cpt := f
    local_ := by
      intro i z z' h
      have eq : pred i z = pred i z' := by
        have e : (∀ j ∈ G i, z j = x j) ↔ (∀ j ∈ G i, z' j = x j) :=
          forall₂_congr fun j hj => by rw [h j hj]
        simp only [pred,e]
      funext u; simp only [f,eq]
    pos := by
      intro i z u
      unfold f
      split_ifs <;> linarith
    norm := by
      intro i z
      by_cases e : i = s <;> simp [f,e,sum_add_distrib] <;> ring
  }
  have large (z : X n) (hz : z = x ∨ z = w) (hp : ∀ i, i ≠ s → pred i z = z i) :
      (15 / 32 : ℝ) < M.joint z := by
    have a : q/2 ≤ M.cpt s z (z s) := by
      change q/2 ≤ f s z (z s)
      have h := diff s us
      rcases hz with rfl|rfl <;> simp [f,h,h.symm] <;> linarith
    have b : q ^ (univ.erase s : Finset (Fin n)).card ≤
        ∏ i ∈ univ.erase s, M.cpt i z (z i) := by
      rw [← prod_const]
      refine prod_le_prod₀ (fun _ _ => hq.le) fun i hi => ?_
      have e := ne_of_mem_erase hi
      change q ≤ f i z (z i)
      simp only [f,ite_eq_right e,hp i e,ite_true]
      linarith
    rw [Model.joint,← mul_prod_erase _ _ (mem_univ s)]
    apply lt_of_lt_of_le _ (mul_le_mul a b (pow_nonneg hq.le _) (M.pos _ _ _).le)
    have h := hpow n le_rfl
    have eq : (univ.erase s : Finset (Fin n)).card + 1 = n := by
      simpa using card_erase_add_one (mem_univ s)
    rw [← eq,pow_succ] at h
    linarith
  exact ⟨M,w,diff,large x (.inl rfl) (fun i _ => px i),large w (.inr rfl) pw⟩

lemma total (hg : Acyclic G) (M : Net G) : ∑ w, M.joint w = 1 := by
  rw [← M.doJoint_empty (fun _ => 0),M.sum_doJoint hg]

lemma positive (M : Net G) (w : X n) : 0 ≤ M.joint w :=
  prod_nonneg fun _ _ => (M.pos _ _ _).le

lemma existsGap (hg : Acyclic G) (h : ¬ DSep G A {t} ∅) (x : X n) :
    ∃ M : Net G, gap M t A x ≠ 0 := by
  obtain ⟨s,pt,ha⟩ := source h
  obtain ⟨a,ha,pa⟩ := anc_iff_reaches.mp ha
  obtain ⟨M,w,d,hx,hw⟩ := pair G s x
  have big := Earlier14.cond_large_of_two_points (card := fun _ => 3) M.joint
    (positive M) (total hg M) {t} A x w hx hw (fun e => d a pa (e a ha))
  have small := Earlier14.marginal_lt_of_outside (card := fun _ => 3) M.joint
    (positive M) (total hg M) {t} x w (fun e => d t pt (e t (mem_singleton_self _))) hw
  refine ⟨M,fun e => ?_⟩
  rw [gap,sub_eq_zero] at e
  rw [cond,singleton_union,e,mul_div_cancel_left₀ _ (massPos M _ _)] at big
  linarith

lemma sinkEffect (hg : Acyclic G) (ho : ∀ i, t ∉ G i) (M : Net G)
    (ty : t ≠ y) (x : X n) : M.effect t y x = marg M.joint {y} x := by
  have e := sameMarginSink hg ho M (tilted M t x)
    (fun i hi => by funext z u; simp [tilted,hi]) {y} (by simp [ty]) x
  rw [tiltedMarg] at e
  unfold Model.effect
  linarith

lemma noTriple (hg : Acyclic G) (ho : ∀ i, t ∉ G i)
    (ty : t ≠ y) (ts : t ∉ S) (ys : y ∉ S) (v : Three G t y S)
    (s) (ha : s ∈ ancestors G S) (pt : Reaches G s t) (py : Reaches G s y) : False := by
  obtain ⟨a,ha,pa⟩ := anc_iff_reaches.mp ha
  let x : X n := fun _ => 0
  obtain ⟨M,w,d,hx,hw⟩ := pair G s x
  have bigA := Earlier14.cond_large_of_two_points (card := fun _ => 3) M.joint
    (positive M) (total hg M) S {t} x w hx hw (fun e => d t pt (e t (mem_singleton_self _)))
  have bigY := Earlier14.cond_large_of_two_points (card := fun _ => 3) M.joint
    (positive M) (total hg M) {y} S x w hx hw (fun e => d a pa (e a ha))
  have small := Earlier14.marginal_lt_of_outside (card := fun _ => 3) M.joint
    (positive M) (total hg M) {y} x w (fun e => d y py (e y (mem_singleton_self _))) hw
  have valid := v M x
  rw [Earlier14.eval_score (bind3 ty ts ys),Earlier14.score,sinkEffect hg ho M ty x] at valid
  change (∑ z ∈ off S x, cond M.joint S {t} z * cond M.joint {y} S z) = _ at valid
  have nn (J K : Finset (Fin n)) (z : X n) : 0 ≤ cond M.joint J K z :=
    div_nonneg (sum_nonneg fun _ _ => positive M _) (sum_nonneg fun _ _ => positive M _)
  have lower : cond M.joint S {t} x * cond M.joint {y} S x ≤ marg M.joint {y} x := by
    rw [← valid]
    exact single_le_sum (fun z _ => mul_nonneg (nn _ _ z) (nn _ _ z)) (by simp [off])
  nlinarith

end
end Terminal
namespace Terminal
open SetTools.Lines
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
  {t y k : Fin n} {S A B : Finset (Fin n)}

noncomputable def line (M N : Net G) (s : ℝ) : X n → ℝ :=
  fun z => ∏ i, blend s (M.cpt i z (z i)) (N.cpt i z (z i))

noncomputable def along (M N : Net G) (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1) : Net G where
  cpt i z v := blend s (M.cpt i z v) (N.cpt i z v)
  local_ i z w h := by rw [M.local_ i z w h,N.local_ i z w h]
  pos i z v := by
    by_cases h : s = 0
    · simpa [blend,h] using M.pos i z v
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr he) (M.pos i z v).le)
        (mul_pos (lt_of_le_of_ne hs (Ne.symm h)) (N.pos i z v))
  norm i z := by
    simp only [blend, sum_add_distrib, ← mul_sum, M.norm, N.norm]
    ring

theorem margPoly (M N : Net G) (Z : Finset (Fin n)) (x : X n) :
    Poly (fun s => marg (line M N s) Z x) := by
  unfold marg line
  exact sumP _ (fun z s => ∏ i, blend s (M.cpt i z (z i)) (N.cpt i z (z i)))
    (fun z _ => prodP _ (fun i s => blend s (M.cpt i z (z i)) (N.cpt i z (z i)))
      (fun _ _ => linear _ _))


def gapLine (M N : Net G) (t : Fin n) (A : Finset (Fin n)) (z : X n) (r : ℝ) :=
  marg (line M N r) (insert t A) z - marg (line M N r) A z * marg (line M N r) {t} z

lemma gapPoly (M N : Net G) (t : Fin n) (A : Finset (Fin n)) (z : X n) :
    Poly (gapLine M N t A z) :=
  (margPoly _ _ _ _).sub ((margPoly _ _ _ _).mul (margPoly _ _ _ _))

lemma atZero (M N : Net G) : line M N 0 = M.joint := by
  funext w; simp [line,blend,Model.joint]

lemma atOne (M N : Net G) : line M N 1 = N.joint := by
  funext w; simp [line,blend,Model.joint]

lemma allGaps (hg : Acyclic G) (ha : ¬ DSep G A {t} ∅) (U : Finset (X n)) :
    ∃ M : Net G, ∀ z ∈ U, gap M t A z ≠ 0 := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    obtain ⟨M,_⟩ := existsGap hg ha (fun _ => 0)
    exact ⟨M,by simp⟩
  | @insert z U hz ih =>
    obtain ⟨M,hm⟩ := ih
    obtain ⟨N,hn⟩ := existsGap hg ha z
    by_contra no
    have f := prodP U (gapLine M N t A) (fun i _ => gapPoly _ _ _ _ _)
    have e : (∏ i ∈ U, gapLine M N t A i 0) ≠ 0 := by
      simp only [gapLine,atZero]
      exact prod_ne_zero_iff.mpr hm
    have g : gapLine M N t A z 1 ≠ 0 := by
      rw [gapLine,atOne]; exact hn
    apply (splitZero f (gapPoly M N t A z) ?_).elim e g
    intro s hs he
    by_contra! contra
    refine no ⟨along M N s hs he,?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact contra.2
    exact prod_ne_zero_iff.mp contra.1 i hi

lemma getUnion (hg : Acyclic G) (ho : ∀ i, t ∉ G i) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (ha : ¬ DSep G (R 2) {t} ∅) :
    Three G t y (R 2 ∪ R 3) := by
  classical
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := Earlier24.apart hr
  let S := R 2 ∪ R 3
  have ht : t ∉ S := by simp [S,ta,tb]
  have hy : y ∉ S := by simp [S,ya,yb]
  intro M x
  rw [Earlier14.eval_score (bind3 ty ht hy),sinkEffect hg ho M ty x]
  let U := off S x
  obtain ⟨N,hn⟩ := allGaps hg ha U
  let g (s : ℝ) := ∏ i ∈ U, gapLine M N t (R 2) i s
  have gp : Poly g := prodP U (gapLine M N t (R 2)) (fun i _ => gapPoly _ _ _ _ _)
  have ne : g 1 ≠ 0 := by
    simp only [g,gapLine,atOne]
    exact prod_ne_zero_iff.mpr hn
  have fs : {s | g s = 0}.Finite :=
    Set.not_infinite.mp (fun h => ne (gp.zero h (fun _ h => h) 1))
  let D (z : X n) (s : ℝ) := marg (line M N s) {t} z * marg (line M N s) S z
  let W (z : X n) (s : ℝ) := marg (line M N s) (S ∪ {t}) z *
    marg (line M N s) ({y} ∪ S) z
  have e := extrapolate U D W (fun s => marg (line M N s) {y} x) (margPoly M N _ _)
    (fun z => (margPoly M N _ z).mul (margPoly M N _ z))
    (fun z => (margPoly M N _ z).mul (margPoly M N _ z))
    (infiniteLine.sdiff fs) (by
      intro s hs
      let L := along M N s hs.1.1 hs.1.2
      have good : ∀ i ∈ U, gap L t (R 2) i ≠ 0 :=
        prod_ne_zero_iff.mp (show (∏ i ∈ U, gapLine M N t (R 2) i s) ≠ 0 from hs.2)
      refine ⟨fun z _ => mul_ne_zero (massPos L _ _) (massPos L _ _),?_⟩
      have v := getUnionGeneric hg ho hr hv L x good
      rw [sinkEffect hg ho L ty x,Earlier14.score] at v
      simp only [cond,div_mul_div_comm] at v
      exact v) 0 (by
        intro z _
        simp only [D,atZero]
        exact mul_ne_zero (massPos M _ _) (massPos M _ _))
  simp only [D,W,atZero] at e
  simp only [Earlier14.score,cond,div_mul_div_comm]
  exact e
end
end Terminal

namespace Terminal
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
  {t y : Fin n} {S A B : Finset (Fin n)}

lemma uncutAway {X Y Z : Finset (Fin n)} (h : t ∉ ancestors G (X ∪ Y ∪ Z))
    (sep : DSep (under G {t}) X Y Z) : DSep G X Y Z := by
  have ac := ancCut (Or.inr h)
  have sub (i) (hi : i ∈ ancestors G (X ∪ Y ∪ Z)) : G i ⊆ under G {t} i := by
    intro j hj
    refine mem_sdiff.mpr ⟨hj,fun e => h ?_⟩
    exact (mem_singleton.mp e) ▸ paClosed _ _ hi hj
  apply transferSep sep
  intro i j _ _ e
  refine ⟨ac e.1,ac e.2.1,?_⟩
  rcases e.2.2 with d | d | ⟨k,hk,a,b⟩
  · exact .inl (sub i e.1 d)
  · exact .inr (.inl (sub j e.2.1 d))
  exact .inr (.inr ⟨k,ac hk,sub k hk a,sub k hk b⟩)

lemma upstream (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G R) (hb : (R 3).Nonempty) (ha : ¬ DSep G (R 2) {t} ∅)
    (nt : t ∉ ancestors G (R 2 ∪ R 3)) : False := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := Earlier24.apart hr
  let S := R 2 ∪ R 3
  have ts : t ∉ S := by simp [S,ta,tb]
  have ys : y ∉ S := by simp [S,ya,yb]
  have na : t ∉ ancestors G (R 2) := fun h => nt (Earlier24.anc_sub h subset_union_left)
  have ny : t ∉ ancestors G (insert y S) := by
    intro e
    obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp e
    rcases mem_insert.mp hk with rfl|hk
    · exact no_directed_path_avoiding_A hg hr hv
        (anc_iff_reaches.mpr ⟨_,mem_singleton_self _,(Earlier24.reach_cut_last p).resolve_right na⟩)
    exact nt (anc_iff_reaches.mpr ⟨_,hk,p⟩)
  let K := under G {t}
  have sub : K.Sub G := fun _ _ e => (mem_sdiff.mp e).1
  have ac := acyclic_subgraph hg sub
  have valid : SetFormula.ValidAll K (F.bindSets R) t y :=
    fun card => (hv card).anti sub
  have ho : ∀ i, t ∉ K i := by simp [K,under]
  have a : ¬ DSep K (R 2) {t} ∅ := fun h =>
    ha (uncutTreatment hg (by rw [union_empty]; exact na) h.symm).symm
  have c : Contacts K t y (R 2) (R 3) := by
    intro b h
    obtain ⟨ct,cy⟩ := reduced_B_connections hr red b h
    rw [Earlier24.eraseB ab h] at ct cy
    have bs := mem_union_right (R 2) h
    refine ⟨fun e => ct (uncutTreatment hg ?_ e),fun e => cy (uncutAway ?_ e)⟩
    · rw [singleton_union,← erase_eq,insert_erase bs]
      exact nt
    rw [union_assoc,singleton_union,singleton_union,← erase_eq,insert_erase bs]
    exact ny
  have vs := getUnion ac ho hr valid a
  exact incompatible ac ty ts ys ab hb (getA ac ho hr valid) vs c
    (noTriple ac ho ty ts ys vs)

end Terminal

theorem necessary : Formula.SetNecessary F H := by
  apply necessary_of_nonempty_terminal
  intro n G hg R t y hr hv red _ hb h₁ h₂
  by_cases ha : DSep G (R 2) {t} ∅
  · exact .inl (independent_A_criterion hg hr hv ha)
  exfalso
  by_cases ht : t ∈ ancestors G (R 2 ∪ R 3)
  · simp only [W_1,W_2,Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,
      List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty,
      hr.treatment,hr.outcome] at h₁ h₂
    exact Terminal.downstream hg hr hv ha (fun h => h₁ (.inl h)) h₂ ht
  exact Terminal.upstream hg hr hv red hb ha ht

end IdTheory.Discovered.Shape48

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape48.F IdTheory.Discovered.Shape48.H :=
  IdTheory.Discovered.Shape48.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape48.F IdTheory.Discovered.Shape48.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape48.necessary

#print axioms IdTheory.Discovered.Shape48.necessary
