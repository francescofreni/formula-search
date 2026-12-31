import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetPart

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
set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Earlier14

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
section GraphLemmas

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G H : Graph ι}
  {X Y Z : Finset ι} {T A B : Finset ι}

omit [Fintype ι] [DecidableEq ι] in
lemma iter_subset {f g : Finset ι → Finset ι}
    (h : ∀ S R, S ⊆ R → f S ⊆ g R) (h₀ : X ⊆ Y) (n : ℕ) :
    f^[n] X ⊆ g^[n] Y := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h _ _ ih

omit [Fintype ι] [DecidableEq ι] in
lemma iter_bound {f : Finset ι → Finset ι}
    (h : ∀ S, S ⊆ Y → f S ⊆ Y) (h₀ : X ⊆ Y) (n : ℕ) :
    f^[n] X ⊆ Y := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h _ ih

lemma par_ext (G : Graph ι) (S : Finset ι) : S ⊆ addParents G S :=
  fun _ hi => mem_union_left _ hi

lemma par_mem {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ G i) :
    j ∈ addParents G S :=
  mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

lemma anc_self (G : Graph ι) (X : Finset ι) : X ⊆ ancestors G X := by
  unfold ancestors
  induction Fintype.card ι with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Subset.trans ih (par_ext _ _)

lemma anc_closed (G : Graph ι) (X : Finset ι) :
    ∀ i ∈ ancestors G X, G i ⊆ ancestors G X := by
  have growth (n : ℕ) : let S := (addParents G)^[n] X;
    addParents G S = S ∨ n ≤ S.card := by
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · exact Or.inl (congrArg (addParents G) h)
      by_cases he : addParents G ((addParents G)^[n] X) = (addParents G)^[n] X
      · exact Or.inl (congrArg (addParents G) he)
      exact Or.inr (Nat.lt_of_le_of_lt h (card_lt_card
        ⟨par_ext _ _, fun hsub => he (Subset.antisymm hsub (par_ext _ _))⟩))
  have fix : addParents G (ancestors G X) = ancestors G X := by
    rcases growth (Fintype.card ι) with h | h
    · exact h
    by_contra hn
    have lt := card_lt_card (show ancestors G X ⊂ addParents G (ancestors G X) from
      ⟨par_ext _ _, fun hs => hn (Subset.antisymm hs (par_ext _ _))⟩)
    exact (Nat.not_lt_of_ge (card_le_univ _)) (Nat.lt_of_le_of_lt h lt)
  intro i hi j hj
  exact fix ▸ (par_mem hi hj : j ∈ addParents G (ancestors G X))

lemma anc_sub (hG : H.Sub G) (h : X ⊆ Y) :
    ancestors H X ⊆ ancestors G Y := by
  apply iter_subset _ h
  intro S R hs j hj
  rcases mem_union.mp hj with hj | hj
  · exact par_ext _ _ (hs hj)
  obtain ⟨_, i, hi, he⟩ := mem_filter.mp hj
  exact par_mem (hs hi) (hG i he)

lemma dir_sub (hG : H.Sub G) (h : DSepDir G X Y Z) : DSepDir H X Y Z := by
  have ha := anc_sub hG (Subset.rfl : X ∪ Y ∪ Z ⊆ X ∪ Y ∪ Z)
  apply Finset.disjoint_of_subset_left _ h
  apply iter_subset _ Subset.rfl
  intro S R hs j hj
  rcases mem_union.mp hj with hj | hj
  · exact mem_union_left _ (hs hj)
  obtain ⟨_, hz, i, hi, hiA, hjA, he⟩ := mem_filter.mp hj
  refine mem_union_right _ (mem_filter.mpr
    ⟨mem_univ _, hz, i, hs hi, ha hiA, ha hjA, ?_⟩)
  rcases he with he | he | ⟨c, hc, hi', hj'⟩
  · exact Or.inl (hG _ he)
  · exact Or.inr (Or.inl (hG _ he))
  · exact Or.inr (Or.inr ⟨c, ha hc, hG c hi', hG c hj'⟩)

lemma sep_sub (hG : H.Sub G) (h : DSep G X Y Z) : DSep H X Y Z :=
  ⟨dir_sub hG h.1, dir_sub hG h.2⟩

-- Unconditional separation puts every ancestor of X outside Y.
lemma anc_disjoint (h : DSep G X Y ∅) : Disjoint (ancestors G X) Y := by
  have hd := h.1
  simp only [DSepDir, sdiff_empty, union_empty] at hd
  let D := ancestors G (X ∪ Y)
  have hx : X ⊆ D := Subset.trans subset_union_left (anc_self _ _)
  have step (S : Finset ι) (hs : S ⊆ D) : addParents G S ⊆ D := by
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact hs hj
    obtain ⟨_, i, hi, he⟩ := mem_filter.mp hj
    exact anc_closed _ _ _ (hs hi) he
  apply Finset.disjoint_of_subset_left _ hd
  unfold ancestors
  change (addParents G)^[Fintype.card ι] X ⊆ (addNeighbours G D ∅)^[Fintype.card ι] X
  generalize Fintype.card ι = n
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact mem_union_left _ (ih hj)
    obtain ⟨_, i, hi, he⟩ := mem_filter.mp hj
    have hiD := iter_bound step hx n hi
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_univ _, notMem_empty _, i, ih hi, hiD, anc_closed _ _ _ hiD he, Or.inl he⟩)

-- The vertices in Z become roots. If a parent-closed set avoids Z,
-- its moral graph cannot connect to the new roots.
lemma sep_root {U : Finset ι} (hX : X ⊆ U) (hd : Disjoint U Z)
    (hc : ∀ i ∈ U, G i ⊆ U) : DSep (bar G Z) X Z ∅ := by
  let K := bar G Z
  let E := ancestors K (X ∪ Z)
  have hp (i : ι) (hi : i ∈ U ∪ Z) : K i ⊆ U := by
    by_cases he : i ∈ Z
    · simp [K, bar, he]
    simpa [K, bar, he] using hc i ((mem_union.mp hi).resolve_right he)
  have ha : E ⊆ U ∪ Z := by
    apply iter_bound _ (union_subset_union hX Subset.rfl)
    intro S hs j hj
    rcases mem_union.mp hj with hj | hj
    · exact hs hj
    obtain ⟨_, i, hi, he⟩ := mem_filter.mp hj
    exact mem_union_left _ (hp i (hs hi) he)
  have adj (i j : ι) (h : moralAdj K E i j) : i ∈ U ∧ j ∈ U := by
    have he (u v : ι) (hu : u ∈ E) (hv : v ∈ K u) : u ∈ U ∧ v ∈ U := by
      refine ⟨(mem_union.mp (ha hu)).resolve_right ?_, hp u (ha hu) hv⟩
      intro huz
      simp [K, bar, huz] at hv
    rcases h with ⟨hi, hj, h | h | ⟨c, hca, hi', hj'⟩⟩
    · exact he i j hi h
    · exact (he j i hj h).symm
    · exact ⟨hp c (ha hca) hi', hp c (ha hca) hj'⟩
  simp only [DSep, DSepDir, union_empty, sdiff_empty]
  constructor
  · apply Finset.disjoint_of_subset_left _ hd
    apply iter_bound _ hX
    intro S hs j hj
    rcases mem_union.mp hj with hj | hj
    · exact hs hj
    obtain ⟨_, _, i, _, he⟩ := mem_filter.mp hj
    exact (adj i j he).2
  · rw [union_comm Z X]
    apply Finset.disjoint_of_subset_left _ (Finset.disjoint_of_subset_right hX hd.symm)
    apply iter_bound _ Subset.rfl
    intro S hs j hj
    rcases mem_union.mp hj with hj | hj
    · exact hs hj
    obtain ⟨_, _, i, hi, he⟩ := mem_filter.mp hj
    exact (disjoint_left.mp hd (adj i j he).1 (hs hi)).elim

lemma sep_reverse (h : DSep (under G T) T A ∅) :
    DSep (bar G A) T A ∅ := by
  have ht : T ⊆ ancestors (under G T) T := anc_self _ _
  refine sep_root ht (anc_disjoint h) ?_
  intro i hi j hj
  by_cases hjt : j ∈ T
  · exact ht hjt
  exact anc_closed (under G T) T i hi (mem_sdiff.mpr ⟨hj, hjt⟩)

lemma sep_pair (ha : DSep G T A ∅)
    (hb : DSep (bar G (A ∪ T)) T B ∅) : DSep (bar G T) (A ∪ B) T ∅ := by
  let U := ancestors G A
  let W := ancestors (bar G (A ∪ T)) B
  have hu : Disjoint U T := anc_disjoint ha.symm
  have hw : Disjoint W T := anc_disjoint hb.symm
  have hau : A ⊆ U := anc_self _ _
  have hbw : B ⊆ W := anc_self _ _
  refine sep_root (union_subset_union hau hbw) (disjoint_union_left.mpr ⟨hu, hw⟩) ?_
  intro i hi j hj
  by_cases hiu : i ∈ U
  · exact mem_union_left _ (anc_closed G A i hiu hj)
  have hiw := (mem_union.mp hi).resolve_left hiu
  have ine : i ∉ A ∪ T := fun h =>
    (mem_union.mp h).elim (fun h' => hiu (hau h')) (disjoint_left.mp hw hiw)
  exact mem_union_right _ (anc_closed (bar G (A ∪ T)) B i hiw (by simpa [bar, ine] using hj))

-- Conditioning on any set of parentless vertices preserves separation.
lemma dir_given_root (ha : ∀ i ∈ A, G i = ∅) (h : DSepDir G X Y ∅) :
    DSepDir G X Y A := by
  let U := ancestors G (X ∪ Y)
  let E := ancestors G (X ∪ Y ∪ A)
  have he : E ⊆ U ∪ A := by
    apply iter_bound _ (union_subset_union (anc_self _ _) Subset.rfl)
    intro S hs j hj
    rcases mem_union.mp hj with hj | hj
    · exact hs hj
    obtain ⟨_, i, hi, hij⟩ := mem_filter.mp hj
    rcases mem_union.mp (hs hi) with hiU | hiA
    · exact mem_union_left _ (anc_closed _ _ i hiU hij)
    simp [ha i hiA] at hij
  have adj (i j : ι) (hi : i ∉ A) (hj : j ∉ A)
      (e : moralAdj G E i j) : moralAdj G U i j := by
    refine ⟨(mem_union.mp (he e.1)).resolve_right hi,
      (mem_union.mp (he e.2.1)).resolve_right hj, ?_⟩
    rcases e.2.2 with e | e | ⟨c, hc, hi', hj'⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    rcases mem_union.mp (he hc) with hcU | hcA
    · exact Or.inr (Or.inr ⟨c, hcU, hi', hj'⟩)
    simp [ha c hcA] at hi'
  have hr (n : ℕ) : (addNeighbours G E A)^[n] (X \ A) ⊆
      ((addNeighbours G U ∅)^[n] X) \ A := by
    induction n with
    | zero => exact Subset.rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · obtain ⟨hm, hn⟩ := mem_sdiff.mp (ih hj)
        exact mem_sdiff.mpr ⟨mem_union_left _ hm, hn⟩
      obtain ⟨_, hj', i, hi, e⟩ := mem_filter.mp hj
      obtain ⟨hm, hn⟩ := mem_sdiff.mp (ih hi)
      exact mem_sdiff.mpr ⟨mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _, notMem_empty _, i, hm, adj i j hn hj' e⟩), hj'⟩
  simp only [DSepDir, sdiff_empty, union_empty] at h
  exact Finset.disjoint_of_subset_left (Subset.trans (hr _) sdiff_subset)
    (Finset.disjoint_of_subset_right sdiff_subset h)

lemma sep_given_root (ha : ∀ i ∈ A, G i = ∅) (h : DSep G X Y ∅) :
    DSep G X Y A := ⟨dir_given_root ha h.1, dir_given_root ha h.2⟩

end GraphLemmas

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

variable (dc : DoCalculus ι V) (hG : Acyclic G)

include dc hG in
lemma obs_drop (hsw : Disjoint S W) (hs : Disjoint S K) (hw : Disjoint W K)
    (h : DSep G S W K) (z : ∀ j, V j) :
    pr M ∅ S (W ∪ K) z = pr M ∅ S K z := by
  exact dc.rule1 G hG M ∅ S W K z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hsw hs hw
    (by simpa only [bar_empty, empty_union] using h)

include dc hG in
lemma obs_do (hsw : Disjoint S W) (hs : Disjoint S K) (hw : Disjoint W K)
    (h : DSep (under G W) S W K) (z : ∀ j, V j) :
    pr M ∅ S (W ∪ K) z = pr M W S K z := by
  have e := dc.rule2 G hG M ∅ S W K z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hsw hs hw
    (by simpa only [bar_empty, empty_union] using h)
  simpa only [pr, empty_union] using e

include dc hG in
lemma do_drop (hsw : Disjoint S W) (h : DSep (bar G W) S W ∅)
    (z : ∀ j, V j) : pr M W S ∅ z = pr M ∅ S ∅ z := by
  have e := dc.rule3 G hG M ∅ S W ∅ z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hsw (by simp) (by simp)
    (by simpa only [bar_empty, ancestors_empty, sdiff_empty, empty_union] using h)
  simpa only [pr, empty_union] using e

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

include dc hG in
lemma stable (hwt : Disjoint W T) (hwk : Disjoint W K) (htk : Disjoint T K)
    (h : DSep G T W K) {z x : ∀ j, V j} (hz : z ∈ off T x) :
    pr M ∅ W (T ∪ K) z = pr M ∅ W (T ∪ K) x := by
  rw [obs_drop M dc hG hwt hwk htk h.symm, obs_drop M dc hG hwt hwk htk h.symm]
  exact pr_const M (disjoint_empty_right _) hwt.symm htk hz

-- A common summation step for the two roles. If the added block W
-- contributes its conditional distribution given T,A,B, integrate it out.
lemma integrate {A' B' : Finset ι}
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
include dc hG in
lemma drop_ignored (hwt : Disjoint W T) (hwy : Disjoint W Y)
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
    obs_drop M dc hG hwy.symm hy hk h, pr_const M (disjoint_empty_right W) hwy hk hz,
    pr_const M (disjoint_empty_right W) hwa hwt hz]

include dc hG in
lemma drop_B (hwt : Disjoint W T) (hwy : Disjoint W Y)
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
        stable M dc hG hwt (disjoint_union_right.mpr ⟨hwa, hwb⟩)
          (disjoint_union_right.mpr ⟨hta, htb⟩) h hq]
      ring
    rw [e, mul_left_comm]
  · exact drop_ignored M dc hG hwt hwy hwa hwb hyt hya hyb h x

-- Under independence from T given A, W has the same conditional
-- distribution at the treatment and at its copy. Move it from A to B.
include dc hG in
lemma move_to_B (hwt : Disjoint W T) (hwa : Disjoint W A) (hta : Disjoint T A)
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
      stable M dc hG hwt hwa hta h hq, mul_assoc]
  rw [e, union_comm W A, ← pr_chain M ∅ A W T, union_comm A T]
  ring

include dc hG in
lemma drop_A (hwt : Disjoint W T) (hwy : Disjoint W Y)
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
      simp only [union_left_comm T W A, obs_drop M dc hG hwb.symm hb hw h]
    rw [e, union_comm W A, ← pr_chain M ∅ A W T, union_comm A T,
      ← obs_drop M dc hG hwb hw hb h.symm z, union_left_comm B T A, union_comm B A]
    ring
  · rw [move_to_B M dc hG hwt hwa hta h]
    exact drop_B M dc hG hwt hwy hwa hwb hta htb hyt hya hyb (Or.inl h') x
  · rw [move_to_B M dc hG hwt hwa hta h]
    exact drop_B M dc hG hwt hwy hwa hwb hta htb hyt hya hyb (Or.inr h') x

-- In the first branch the entire B block can be removed.
include dc hG in
lemma observed_branch (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hy : DSep (under G T) T Y ∅)
    (h : DSep G B T A ∨ DSep G B Y (T ∪ A)) (x : ∀ j, V j) :
    expr M T Y A B x = pr M T Y ∅ x := by
  have hh : DSep G T B (A ∪ ∅) ∨ DSep G Y B (T ∪ (A ∪ ∅)) := by
    rw [union_empty]
    exact h.imp DSep.symm DSep.symm
  have e := drop_B M dc hG htb.symm hyb.symm hab.symm (disjoint_empty_right _)
    hta (disjoint_empty_right _) hty.symm hya (disjoint_empty_right _) hh x
  rw [union_empty] at e
  rw [e, ← obs_do M dc hG hty.symm (disjoint_empty_right _) (disjoint_empty_right _) hy.symm,
    union_empty, pr_total M (disjoint_empty_right A) hya.symm hta.symm]
  simp only [expr, union_empty, avg_empty, mul_one, union_comm T A]

-- With T and A independent, the pair has its observational distribution.
include dc hG in
lemma independent_weight (hta : Disjoint T A) (htb : Disjoint T B)
    (ha : DSep G T A ∅) (hb : DSep (bar G (A ∪ T)) T B ∅) (z : ∀ j, V j) :
    pr M T (A ∪ B) ∅ z = pr M ∅ A T z * avg M T A B z := by
  have ht := disjoint_union_right.mpr ⟨hta, htb⟩
  rw [do_drop M dc hG ht.symm (sep_pair ha hb),
    pr_total M (disjoint_empty_right T) ht (disjoint_empty_right T),
    avg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hc := stable M dc hG hta.symm (disjoint_empty_right _) (disjoint_empty_right _) ha hq
  rw [union_empty] at hc
  rw [union_empty, ← pr_chain M ∅ A B T, hc, union_comm A T]
  ring

include dc hG in
lemma mediated_weight (hta : Disjoint T A) (htb : Disjoint T B)
    (hab : Disjoint A B) (ha : DSep (under G T) T A ∅)
    (hb : DSep (bar G (A ∪ T)) T B ∅)
    (hab' : DSep (under G A) A B T) (z : ∀ j, V j) :
    pr M T (A ∪ B) ∅ z = pr M ∅ A T z * avg M T A B z := by
  have hA : pr M ∅ A T z = pr M T A ∅ z := by
    simpa only [union_empty] using obs_do M dc hG hta.symm
      (disjoint_empty_right _) (disjoint_empty_right _) ha.symm z
  have hsub : (under (bar G T) A).Sub (under G A) := by
    intro i
    by_cases hi : i ∈ T <;> simp [under, bar, hi]
  have hAB : pr M T B A z = pr M (T ∪ A) B ∅ z := by
    have e := dc.rule2 G hG M T B A ∅ z z (fun _ _ => rfl)
      htb hta (by simp) hab.symm (by simp) (by simp)
      (by simpa only [union_empty] using sep_sub hsub hab'.symm)
    simpa only [pr, union_empty] using e
  have hB : pr M (T ∪ A) B ∅ z = pr M A B ∅ z := by
    have ebar : bar (bar G A) T = bar G (A ∪ T) := by
      funext i
      by_cases hi : i ∈ T <;> simp [bar, hi]
    have e := dc.rule3 G hG M A B T ∅ z z (fun _ _ => rfl)
      hab hta.symm (by simp) htb.symm (by simp) (by simp) (by
        rw [ancestors_empty, sdiff_empty, ebar, union_empty]
        exact sep_given_root (fun i hi => by simp [bar, hi]) hb.symm)
    simpa only [pr, union_comm A T] using e
  rw [← pr_chain M T A B ∅, union_empty, hA, hAB, hB]
  congr 1
  rw [pr_total M hta htb (disjoint_empty_right _)]
  unfold avg
  refine Finset.sum_congr rfl fun q _ => ?_
  have hc := obs_do M dc hG hab.symm htb.symm hta.symm hab'.symm q
  rw [union_comm A T] at hc
  rw [do_drop M dc hG hta (sep_reverse ha), union_empty, ← hc, mul_comm]

include dc hG in
lemma adjusted_branch (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hy : DSep (under G T) T Y (A ∪ B))
    (hb : DSep (bar G (A ∪ T)) T B ∅)
    (h : DSep G T A ∅ ∨
      (DSep (under G T) T A ∅ ∧ DSep (under G A) A B T))
    (x : ∀ j, V j) : expr M T Y A B x = pr M T Y ∅ x := by
  have ht := disjoint_union_right.mpr ⟨hta, htb⟩
  have hy' := disjoint_union_right.mpr ⟨hya, hyb⟩
  rw [pr_total M ht.symm hy'.symm (disjoint_empty_right _)]
  unfold expr
  refine Finset.sum_congr rfl fun z _ => ?_
  have weight : pr M T (A ∪ B) ∅ z = pr M ∅ A T z * avg M T A B z := by
    rcases h with ha | ⟨ha, hab'⟩
    · exact independent_weight M dc hG hta htb ha hb z
    · exact mediated_weight M dc hG hta htb hab ha hb hab' z
  rw [weight, union_empty, obs_do M dc hG hty.symm hy' ht hy.symm]
  ring

lemma eval_expr (R : Fin 4 → Finset ι) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = expr M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, expr, avg, pr,
    Model.doJoint_empty, off]

end

section Bindings

variable {n : ℕ} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

lemma remove_binding (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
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

lemma remove_eval {G : Graph (Fin n)} {V : Fin n → Type}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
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
    have e := drop_A M dc hG (hw 0) (hw 1) (hw 2) (hw 3)
      (hs 0 2 (by decide)) (hs 0 3 (by decide)) (hs 1 0 (by decide))
      (hs 1 2 (by decide)) (hs 1 3 (by decide)) (hs 2 3 (by decide)) hd x
    change {v} ∪ remove R 0 v 2 = R 2 at hu
    rw [hu] at e
    exact e
  · simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
    have e := drop_B M dc hG (hw 0) (hw 1) (hw 2) (hw 3)
      (hs 0 2 (by decide)) (hs 0 3 (by decide)) (hs 1 0 (by decide))
      (hs 1 2 (by decide)) (hs 1 3 (by decide)) hd x
    change {v} ∪ remove R 1 v 3 = R 3 at hu
    rw [hu] at e
    exact e

end Bindings

theorem criterion_sufficient : Formula.SetSufficient F C.sets := by
  intro dc n G hG R t y hr hc card M x
  change C.HoldsSets G R at hc
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hc
  have hty := hr.disjoint 0 1 (by decide)
  have hta := hr.disjoint 0 2 (by decide)
  have htb := hr.disjoint 0 3 (by decide)
  have hya := hr.disjoint 1 2 (by decide)
  have hyb := hr.disjoint 1 3 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  rw [eval_expr, M.effect_eq_cond hG, ← hr.treatment, ← hr.outcome]
  rcases hc with ⟨hy, h⟩ | ⟨hy, hb, h⟩
  · exact observed_branch M (dc n card) hG hty hta htb hya hyb hab hy h x
  · exact adjusted_branch M (dc n card) hG hty hta htb hya hyb hab hy hb h x

section ConditionalStep

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
  {T Y A B W : Finset ι}

-- W is the part split off from A. The intervention on the remaining A
-- preserves the joint law of W and T, and hence the law of T given W.
include dc hG in
lemma treatment_given_split (htw : Disjoint T W) (hta : Disjoint T A)
    (hwa : Disjoint W A) (hwt : DSep G W T ∅)
    (hnw : Disjoint (ancestors G W) A) (hnt : Disjoint (ancestors G T) A)
    (z : ∀ j, V j) : pr M A T W z = pr M ∅ T ∅ z := by
  have hjoint : DSep (bar G A) (W ∪ T) A ∅ := by
    refine sep_root (union_subset_union (anc_self G W) (anc_self G T))
      (disjoint_union_left.mpr ⟨hnw, hnt⟩) ?_
    intro i hi j hj
    rcases mem_union.mp hi with hi | hi
    · exact mem_union_left _ (anc_closed G W i hi hj)
    · exact mem_union_right _ (anc_closed G T i hi hj)
  have hw := sep_root (anc_self G W) hnw (anc_closed G W)
  have hpos : 0 < pr M A W ∅ z :=
    div_pos (M.marg_doJoint_pos _ _ _) (M.marg_doJoint_pos _ _ _)
  apply mul_left_cancel₀ hpos.ne'
  have hT := obs_drop M dc hG htw (disjoint_empty_right _) (disjoint_empty_right _) hwt.symm z
  rw [union_empty] at hT
  have e := pr_chain M A W T ∅ z
  rw [union_empty, do_drop M dc hG hwa hw,
    do_drop M dc hG (disjoint_union_left.mpr ⟨hwa, hta⟩) hjoint] at e
  rw [do_drop M dc hG hwa hw, e, ← pr_chain M ∅ W T ∅, union_empty, hT]

-- Given W, exchange observing A for intervening on A, then delete the
-- intervention on T. Average over T under the intervention on A.
include dc hG in
lemma split_average (hta : Disjoint T A) (htb : Disjoint T B)
    (htw : Disjoint T W) (hab : Disjoint A B) (haw : Disjoint A W) (hbw : Disjoint B W)
    (hwt : DSep G W T ∅)
    (hnw : Disjoint (ancestors G W) A) (hnt : Disjoint (ancestors G T) A)
    (hex : DSep (under (bar G T) A) B A (T ∪ W))
    (hdel : DSep (bar G (A ∪ T)) B T (A ∪ W))
    (hobs : DSep (under G A) B A (T ∪ W))
    (z : ∀ j, V j) : pr M T B (A ∪ W) z = avg M T (A ∪ W) B z := by
  have hbar : bar (bar G A) T = bar G (A ∪ T) := by
    funext i
    by_cases hi : i ∈ T <;> simp [bar, hi]
  have hsub : (bar G A).Sub G := by
    intro i
    by_cases hi : i ∈ A <;> simp [bar, hi]
  have hdiff : T \ ancestors (bar G A) W = T :=
    sdiff_eq_self_of_disjoint
      (Finset.disjoint_of_subset_right (anc_sub hsub Subset.rfl) (anc_disjoint hwt).symm)
  have e1 : pr M T B (A ∪ W) z = pr M (T ∪ A) B W z :=
    dc.rule2 G hG M T B A W z z (fun _ _ => rfl) htb hta htw hab.symm hbw haw hex
  have e2 : pr M (A ∪ T) B W z = pr M A B W z :=
    dc.rule3 G hG M A B T W z z (fun _ _ => rfl) hab hta.symm haw htb.symm hbw htw
      (by rw [hdiff, hbar]; exact hdel)
  rw [e1, union_comm T A, e2, pr_total M hta htb htw]
  unfold avg
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [treatment_given_split M dc hG htw hta haw.symm hwt hnw hnt,
    ← obs_do M dc hG hab.symm (disjoint_union_right.mpr ⟨htb.symm, hbw⟩)
      (disjoint_union_right.mpr ⟨hta.symm, haw⟩) hobs,
    union_left_comm A T W, mul_comm]

-- Factor the law of A,W,B under do(T) and use Rule 2 for the outcome.
include dc hG in
lemma split_effect (hty : Disjoint T Y) (hta : Disjoint T A)
    (htb : Disjoint T B) (htw : Disjoint T W)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hyw : Disjoint Y W)
    (hab : Disjoint A B) (haw : Disjoint A W) (hbw : Disjoint B W)
    (hwt : DSep G W T ∅)
    (hnw : Disjoint (ancestors G W) A) (hnt : Disjoint (ancestors G T) A)
    (ha : DSep (under G T) A T W)
    (hex : DSep (under (bar G T) A) B A (T ∪ W))
    (hdel : DSep (bar G (A ∪ T)) B T (A ∪ W))
    (hobs : DSep (under G A) B A (T ∪ W))
    (hy : DSep (under G T) Y T (A ∪ (B ∪ W)))
    (x : ∀ j, V j) : expr M T Y (A ∪ W) B x = pr M T Y ∅ x := by
  have ht := disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨hta, htw⟩, htb⟩
  have hy' := disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨hya, hyw⟩, hyb⟩
  rw [union_comm B W, ← union_assoc] at hy
  rw [pr_total M ht.symm hy'.symm (disjoint_empty_right _)]
  unfold expr
  refine Finset.sum_congr rfl fun z _ => ?_
  have eW : pr M ∅ W T z = pr M T W ∅ z := by
    have hsub : (under G T).Sub G := fun _ => sdiff_subset
    simpa only [union_empty] using obs_do M dc hG htw.symm
      (disjoint_empty_right _) (disjoint_empty_right _) (sep_sub hsub hwt) z
  have eA : pr M T (A ∪ W) ∅ z = pr M ∅ (A ∪ W) T z := by
    rw [union_comm A W, ← pr_chain M T W A ∅, union_empty,
      ← pr_chain M ∅ W A T, union_comm W T, eW, obs_do M dc hG hta.symm haw htw ha]
  rw [union_empty, ← pr_chain M T (A ∪ W) B ∅, union_empty, eA,
    split_average M dc hG hta htb htw hab haw hbw hwt hnw hnt hex hdel hobs,
    obs_do M dc hG hty.symm hy' ht hy]
  ring

end ConditionalStep

theorem via_effect : Formula.SetSufficient F
    (GraphCond.via 0 W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1)) := by
  intro dc n G hG R t y hr hc card M x
  obtain ⟨S, hs, hw, _⟩ := hc
  change S ⊆ R 2 at hs
  have sub : R 2 \ S ⊆ R 2 := sdiff_subset
  have hta := hr.disjoint 0 2 (by decide)
  have hya := hr.disjoint 1 2 (by decide)
  have hba := hr.disjoint 3 2 (by decide)
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  obtain ⟨hwt, ⟨hnw, hnt⟩, ha, hex, hdel, hobs, hy⟩ := hw
  have e := split_effect M (dc n card) hG (hr.disjoint 0 1 (by decide))
    (Finset.disjoint_of_subset_right sub hta) (hr.disjoint 0 3 (by decide))
    (Finset.disjoint_of_subset_right hs hta)
    (Finset.disjoint_of_subset_right sub hya) (hr.disjoint 1 3 (by decide))
    (Finset.disjoint_of_subset_right hs hya)
    (Finset.disjoint_of_subset_left sub hba.symm) disjoint_sdiff.symm
    (Finset.disjoint_of_subset_right hs hba) hwt
    (disjoint_left.mpr fun i hi hi' => hnw ⟨i, hi', hi⟩)
    (disjoint_left.mpr fun i hi hi' => hnt ⟨i, hi', hi⟩)
    ha hex hdel hobs hy x
  rw [union_comm (R 2 \ S) S, union_sdiff_of_subset hs] at e
  rw [eval_expr, M.effect_eq_cond hG, ← hr.treatment, ← hr.outcome]
  exact e

-- Adapt the parent extension and treatment averaging argument of Shape17.
section GraphFacts

variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- The two closures in DSep use this finite bound on inflationary iteration.
omit [DecidableEq ι] in
theorem iter_closed (f : Finset ι → Finset ι) (hf : ∀ s, s ⊆ f s)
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
theorem iter_seed (f : Finset ι → Finset ι) (hf : ∀ s, s ⊆ f s)
    (s : Finset ι) (k : ℕ) : s ⊆ f^[k] s := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Subset.trans ih (hf _)

variable {G : Graph ι} {S A Z X Y : Finset ι} {i j : ι}

theorem anc_parent (hi : i ∈ ancestors G S) (hj : j ∈ G i) :
    j ∈ ancestors G S := anc_closed G S i hi hj

theorem anc_ind (P : ι → Prop) (hs : ∀ i ∈ S, P i)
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

def reach (G : Graph ι) (A Z X : Finset ι) : Finset ι :=
  (addNeighbours G A Z)^[Fintype.card ι] (X \ Z)

theorem reach_seed (G : Graph ι) (A Z X : Finset ι) :
    X \ Z ⊆ reach G A Z X :=
  iter_seed (addNeighbours G A Z) (fun _ => subset_union_left) _ _

theorem reach_step (hi : i ∈ reach G A Z X) (hj : j ∉ Z)
    (h : moralAdj G A i j) : j ∈ reach G A Z X := by
  have he : addNeighbours G A Z (reach G A Z X) = reach G A Z X :=
    iter_closed _ (fun _ => subset_union_left) _
  rw [← he]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hj, i, hi, h⟩)

theorem reach_ind (P : ι → Prop) (hs : ∀ i ∈ X \ Z, P i)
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
theorem adj_symm (h : moralAdj G A i j) : moralAdj G A j i := by
  refine ⟨h.2.1, h.1, ?_⟩
  rcases h.2.2 with h | h | ⟨c, hc, hi, hj⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨c, hc, hj, hi⟩)

-- A partition with no crossing moral edge away from Z proves both directions.
theorem cut_sep (P : ι → Prop) (hx : ∀ i ∈ X, P i) (hy : ∀ i ∈ Y, ¬ P i)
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

-- Contract X ⟂ Z and X ⟂ Y | Z in the same graph. In the larger
-- ancestral graph, the region reachable from X while avoiding Z stays
-- inside the smaller ancestral graph, up to and including its boundary.
lemma sep_contract (hxz : Disjoint X Z) (hyz : Disjoint Y Z)
    (hz : DSep G X Z ∅) (hy : DSep G X Y Z) : DSep G X (Y ∪ Z) ∅ := by
  let D := ancestors G (X ∪ Y ∪ Z)
  let E := ancestors G (X ∪ Z ∪ ∅)
  let R := reach G D Z X
  let Q := reach G E ∅ X
  have zE (k : ι) (hk : k ∈ Z) : k ∈ E :=
    anc_self _ _ (mem_union_left _ (mem_union_right _ hk))
  have farZ (k : ι) (hk : k ∈ Z) (hq : k ∈ Q) : False :=
    disjoint_left.mp hz.1 hq (mem_sdiff.mpr ⟨hk, notMem_empty _⟩)
  have farY (k : ι) (hk : k ∈ Y) (hr : k ∈ R) : False :=
    disjoint_left.mp hy.1 hr (mem_sdiff.mpr ⟨hk, disjoint_left.mp hyz hk⟩)
  have keep : ∀ k ∈ D, k ∈ D ∧ (k ∈ R → k ∈ E) := by
    apply anc_ind
    · intro k hk
      refine ⟨anc_self _ _ hk, fun hr => ?_⟩
      rcases mem_union.mp hk with hk | hk
      · rcases mem_union.mp hk with hk | hk
        · exact anc_self _ _ (mem_union_left _ (mem_union_left _ hk))
        · exact (farY _ hk hr).elim
      · exact zE _ hk
    · rintro k ⟨hk, ih⟩ j hj
      have hjD := anc_parent hk hj
      refine ⟨hjD, fun hr => ?_⟩
      have hkE : k ∈ E := by
        by_cases h : k ∈ Z
        · exact zE _ h
        exact ih (reach_step hr h ⟨hjD, hk, Or.inr (Or.inl hj)⟩)
      exact anc_parent hkE hj
  apply cut_sep (fun i => i ∈ R ∧ i ∈ Q)
  · intro k hk
    exact ⟨reach_seed _ _ _ _ (mem_sdiff.mpr ⟨hk, disjoint_left.mp hxz hk⟩),
      reach_seed _ _ _ _ (mem_sdiff.mpr ⟨hk, notMem_empty _⟩)⟩
  · rintro k hk ⟨hr, hq⟩
    exact (mem_union.mp hk).elim (fun h => farY k h hr) (fun h => farZ k h hq)
  · rintro i ⟨hr, hq⟩ j _ ha
    rw [union_empty, ← union_assoc] at ha
    have hiE := (keep i ha.1).2 hr
    have child (k : ι) (hk : k ∈ D) (hik : i ∈ G k) : k ∈ E := by
      by_cases h : k ∈ Z
      · exact zE _ h
      exact (keep k hk).2 (reach_step hr h ⟨ha.1, hk, Or.inr (Or.inl hik)⟩)
    have he : moralAdj G E i j := by
      rcases ha.2.2 with h | h | ⟨k, hk, hi, hj⟩
      · exact ⟨hiE, anc_parent hiE h, Or.inl h⟩
      · exact ⟨hiE, child _ ha.2.1 h, Or.inr (Or.inl h)⟩
      · have hkE := child _ hk hi
        exact ⟨hiE, anc_parent hkE hj, Or.inr (Or.inr ⟨k, hkE, hi, hj⟩)⟩
    have hjQ := reach_step hq (notMem_empty _) he
    exact ⟨reach_step hr (fun h => farZ _ h hjQ) ha, hjQ⟩

-- Enlarge the outcome by nodes in a parent-closed set L on the far side of the cut.
theorem extend_sep {t : ι} {L U : Finset ι}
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
      · exact Or.inl (anc_self _ _ (by simp [hi]))
      · exact Or.inr (sub hi)
      · exact Or.inl (anc_self _ _ (by simp [hi]))
      · exact Or.inl (anc_self _ _ (by simp [hi]))
    · rintro i (hi|hi) j hj
      · exact Or.inl (anc_parent hi hj)
      · exact Or.inr (closed _ hi _ hj)
  apply cut_sep (fun i => i ∈ D ∧ i ∈ R)
  · intro i hi
    exact ⟨anc_self _ _ (mem_union_left _ (mem_union_left _ hi)),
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
theorem parents_sep {t : ι} (hG : Acyclic G) (ht : t ∉ Z)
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
    exact ⟨anc_self _ _ (by simp [hi]), fun h =>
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
    have htd : t ∈ D := anc_self _ _ (by simp)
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
      refine ⟨anc_self _ _ hi, fun hiB hit => ?_⟩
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

theorem sum_off_one (t : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {t} x, f z = ∑ s : V t, f (Function.update x t s) := by
  simpa only [off_empty, sum_singleton, LawfulSingleton.insert_empty_eq] using
    sum_off_insert (notMem_empty t) x f

theorem pos_joint (M : Model G V) (S : Finset ι) (x : ∀ j, V j) :
    0 < marg M.joint S x := by
  simpa only [M.doJoint_empty] using M.marg_doJoint_pos ∅ S x

theorem cond_empty_eq (M : Model G V) (hG : Acyclic G) (S : Finset ι)
    (x : ∀ j, V j) : cond M.joint S ∅ x = marg M.joint S x := by
  have hs := M.sum_doJoint hG ∅ x
  rw [M.doJoint_empty] at hs
  rw [cond, union_empty, marg_empty, hs, div_one]

theorem obs_indep (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (hty : t ∉ Y) (htz : t ∉ Z) (hyz : Disjoint Y Z)
    (h : DSep G {t} Y Z) (x : ∀ j, V j) :
    cond M.joint Y (insert t Z) x = cond M.joint Y Z x := by
  simpa only [M.doJoint_empty, singleton_union] using
    dc.rule1 G hG M ∅ Y {t} Z x x (by simp) (by simp) (by simp) (by simp)
      (by simpa) hyz (by simpa) (by simpa using h.symm)

theorem exchange (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (htz : t ∉ Z) (h : DSep (under G {t}) {t} Z ∅) (x : ∀ j, V j) :
    cond M.joint Z {t} x = cond (M.doJoint {t} x) Z ∅ x := by
  simpa only [M.doJoint_empty, union_empty, empty_union] using
    dc.rule2 G hG M ∅ Z {t} ∅ x x (by simp) (by simp) (by simp) (by simp)
      (by simpa) (by simp) (by simp) (by simpa using h.symm)

-- Once the parents are fixed, the treatment table factors out of the margin.
theorem factor_marg (M : Model G V) (h : G t ⊆ W) (x : ∀ j, V j) :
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
def randomize (M : Model G V) (t : ι) (base : ∀ j, V j) :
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

theorem randomize_do (M : Model G V) (t : ι) (base x : ∀ j, V j) :
    (randomize M t base).doJoint {t} x = M.doJoint {t} x := by
  funext w
  unfold Model.doJoint
  split_ifs
  · refine prod_congr rfl fun i hi => ?_
    have hi' : i ≠ t := by simpa using (mem_sdiff.mp hi).2
    simp [randomize, hi']
  · rfl

theorem randomize_cond (M : Model G V) (t : ι) (base x : ∀ j, V j)
    (W Z : Finset ι) :
    cond (randomize M t base).joint W (insert t Z) x =
      cond (M.doJoint {t} x) W Z x := by
  let N := randomize M t base
  have ht : bar G {t} t = ∅ := by simp [bar]
  rw [cond, union_insert, factor_marg N (by rw [ht]; exact empty_subset (W ∪ Z)),
    factor_marg N (by rw [ht]; exact empty_subset Z),
    mul_div_mul_left _ _ (N.pos t x (x t)).ne', randomize_do, cond]

theorem stable_cond (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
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
theorem weighted_cond (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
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

-- For an outcome set containing all parents we can sum the table weights directly.
theorem avg_full (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (htw : t ∉ W) (htz : t ∉ Z) (hwz : Disjoint W Z) (hw : G t ⊆ W)
    (hu : DSep (under G {t}) {t} Z ∅) (hb : DSep (bar G {t}) {t} W Z)
    (x : ∀ j, V j) :
    avg M {t} Z W x = pr M {t} W Z x := by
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
  simp only [avg, pr, Model.doJoint_empty, singleton_union, sum_off_one,
    mul_comm (cond M.joint W _ _) (cond M.joint {t} ∅ _),
    weighted_cond dc M hG htz hu hw, he, hc,
    Function.update_self]
  rw [← sum_mul, M.norm, one_mul]

-- Marginalize just the treatment parents outside the B block.
theorem avg_do (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (hty : t ∉ Y) (htz : t ∉ Z) (hyz : Disjoint Y Z)
    (hu : DSep (under G {t}) {t} Z ∅) (hb : DSep (bar G {t}) {t} Y Z)
    (x : ∀ j, V j) :
    avg M {t} Z Y x = pr M {t} Y Z x := by
  obtain ⟨hp, hs⟩ := parents_sep hG htz hyz hu hb
  have ht : t ∉ G t := by
    obtain ⟨r, hr⟩ := hG
    exact fun h => lt_irrefl _ (hr _ _ h)
  let L := G t \ Y
  have hlt : Disjoint L {t} := disjoint_singleton_right.mpr fun h => ht (mem_sdiff.mp h).1
  have hlz := Finset.disjoint_of_subset_left (sdiff_subset : L ⊆ G t) hp
  have hly : Disjoint L Y := sdiff_disjoint
  rw [← avg_marg M hlt hlz hly, ← pr_marg M hlt hly hlz,
    show L ∪ Y = G t ∪ Y from sdiff_union_self_eq_union]
  exact Finset.sum_congr rfl fun z _ => avg_full dc M hG (by simp [ht, hty]) htz
    (disjoint_union_left.mpr ⟨hp, hyz⟩) subset_union_left hu hs z

-- Z is the original A block, including the part split off in W_2.
lemma average_effect (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    {B : Finset ι} (hty : Disjoint {t} Y) (htz : Disjoint {t} Z)
    (htb : Disjoint {t} B) (hyz : Disjoint Y Z) (hyb : Disjoint Y B) (hzb : Disjoint Z B)
    (hu : DSep (under G {t}) {t} Z ∅) (hb : DSep (bar G {t}) B {t} Z)
    (hy : DSep (under G {t}) Y {t} (Z ∪ B))
    (x : ∀ j, V j) : expr M {t} Y Z B x = pr M {t} Y ∅ x := by
  have ht := disjoint_union_right.mpr ⟨htz, htb⟩
  have hy' := disjoint_union_right.mpr ⟨hyz, hyb⟩
  rw [pr_total M ht.symm hy'.symm (disjoint_empty_right _)]
  unfold expr
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : pr M ∅ Z {t} z = pr M {t} Z ∅ z := by
    simpa only [union_empty] using obs_do M dc hG htz.symm
      (disjoint_empty_right _) (disjoint_empty_right _) hu.symm z
  rw [union_empty, ← pr_chain M {t} Z B ∅, union_empty, hz,
    avg_do dc M hG (disjoint_singleton_left.mp htb) (disjoint_singleton_left.mp htz)
      hzb.symm hu hb.symm, obs_do M dc hG hty.symm hy' ht hy]
  ring

end Probabilities

theorem via_average : Formula.SetSufficient F
    (GraphCond.via 0 W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2)) := by
  intro dc n G hG R t y hr hc card M x
  obtain ⟨S, hs, hw, _⟩ := hc
  change S ⊆ R 2 at hs
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  change DSep G S (R 0) ∅ ∧ DSep (under G (R 0)) (R 2 \ S) (R 0) S ∧
    DSep (bar G (R 0)) (R 3) (R 0) ((R 2 \ S) ∪ S) ∧
    DSep (under G (R 0)) (R 1) (R 0) ((R 2 \ S) ∪ (R 3 ∪ S)) at hw
  obtain ⟨hsT, ha, hb, hy⟩ := hw
  have htS := Finset.disjoint_of_subset_right hs (hr.disjoint 0 2 (by decide))
  have sub : (under G (R 0)).Sub G := fun _ => sdiff_subset
  have hu := sep_contract htS disjoint_sdiff.symm (sep_sub sub hsT.symm) ha.symm
  rw [union_comm (R 3) S, ← union_assoc] at hy
  rw [union_comm (R 2 \ S) S, union_sdiff_of_subset hs] at hu hb hy
  rw [eval_expr, M.effect_eq_cond hG, ← hr.outcome]
  have ht := hr.disjoint 0
  rw [hr.treatment] at hu hb hy ht ⊢
  exact average_effect (dc n card) M hG (ht 1 (by decide)) (ht 2 (by decide)) (ht 3 (by decide))
    (hr.disjoint 1 2 (by decide)) (hr.disjoint 1 3 (by decide)) (hr.disjoint 2 3 (by decide))
    hu hb hy x

-- The same removal rules and basic criterion occur at both levels of H.
theorem pruned_or {c : GraphCond 4} (h : Formula.SetSufficient F c) :
    Formula.SetSufficient F (GraphCond.Pruned (GraphCond.or C.sets c) D) := by
  intro dc n G hG R t y hr hc card M x
  induction hc with
  | base R hc =>
    rcases hc with hC | hc
    · exact criterion_sufficient dc n G hG R t y hr hC card M x
    · exact h dc n G hG R t y hr hc card M x
  | step R i v hv hd _ ih =>
    rw [remove_eval M (dc n card) hG hr hv hd x]
    exact ih (remove_binding hr i v)

theorem second_sufficient : Formula.SetSufficient F H_3 :=
  by
    apply pruned_or
    intro dc n G hG R t y hr hc
    rcases hc with h | h
    · exact via_effect dc n G hG R t y hr h
    · exact via_average dc n G hG R t y hr h

section Regroup

variable {n : ℕ} {R R' : Fin 4 → Finset (Fin n)} {t y : Fin n} {S : Finset (Fin n)}

lemma moved_binding (hr : Binding R t y) (hs : S ⊆ R 2)
    (h0 : R' 0 = R 0) (h1 : R' 1 = R 1)
    (h2 : R' 2 = R 2 \ S) (h3 : R' 3 = R 3 ∪ S) :
    Binding R' t y := by
  have sub (i : Fin 4) (hi : i ≠ 3) : R' i ⊆ R i := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [h0]
    · rw [h1]
    · rw [h2]
      exact sdiff_subset
  have last (i : Fin 4) (hi : i ≠ 3) : Disjoint (R' i) (R' 3) := by
    rw [h3]
    refine disjoint_union_right.mpr
      ⟨Finset.disjoint_of_subset_left (sub i hi) (hr.disjoint i 3 hi), ?_⟩
    by_cases he : i = 2
    · rw [he, h2]
      exact disjoint_sdiff.symm
    exact Finset.disjoint_of_subset_left (sub i hi)
      (Finset.disjoint_of_subset_right hs (hr.disjoint i 2 he))
  refine ⟨h0.trans hr.treatment, h1.trans hr.outcome, ?_⟩
  intro i j hij
  by_cases hi : i = 3
  · subst i
    exact (last j hij.symm).symm
  by_cases hj : j = 3
  · subst j
    exact last i hi
  exact Finset.disjoint_of_subset_left (sub i hi)
    (Finset.disjoint_of_subset_right (sub j hj) (hr.disjoint i j hij))

end Regroup

theorem via_move : Formula.SetSufficient F
    (GraphCond.via 0 W_3 ![[0], [1], [2], [3, 4]] H_3) := by
  intro dc n G hG R t y hr hc card M x
  obtain ⟨S, hs, hw, hc⟩ := hc
  change S ⊆ R 2 at hs
  let Q := isolateSet R 0 S
  let R' : Fin 4 → Finset (Fin n) := regroup ![[0], [1], [2], [3, 4]] Q
  have single (i : Fin 5) : roleUnion Q [i] = Q i := by
    simp only [roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
      biUnion_empty, union_empty]
  have h0 : R' 0 = R 0 := single 0
  have h1 : R' 1 = R 1 := single 1
  have h2 : R' 2 = R 2 \ S := single 2
  have h3 : R' 3 = R 3 ∪ S := by
    change roleUnion Q [3, 4] = Q 3 ∪ Q 4
    simp only [roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
      biUnion_empty, union_empty]
  have hr' := moved_binding hr hs h0 h1 h2 h3
  have e := second_sufficient dc n G hG R' t y hr' hc card M x
  simp only [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  change DSep G S (R 0) (R 2 \ S) at hw
  have hta := hr.disjoint 0 2 (by decide)
  have m := move_to_B M (dc n card) hG (Y := R 1) (B := R 3)
    (Finset.disjoint_of_subset_left hs hta.symm) disjoint_sdiff
    (Finset.disjoint_of_subset_right sdiff_subset hta) hw.symm x
  rw [union_sdiff_of_subset hs, union_comm S (R 3)] at m
  rw [eval_expr, h0, h1, h2, h3] at e
  rw [eval_expr, m, e]

theorem sufficient : Formula.SetSufficient F H := by
  apply pruned_or
  intro dc n G hG R t y hr hc
  rcases hc with h | h | h
  · exact via_effect dc n G hG R t y hr h
  · exact via_average dc n G hG R t y hr h
  · exact via_move dc n G hG R t y hr h


end Earlier24

namespace Earlier25

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(y | b, t) (sum_{t} P(b | a, t) P(t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 1 {0, 3}) (.sum {0} (.mul (.prob 3 {0, 2}) (.prob 0 ∅))))))

/-- The criterion: (¬(B ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {} in G[under T])). -/
def C : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 3 3)) (.dsep ⟨[], [0]⟩ [0] [1] []))

/-- When a variable `C` may be removed, from A: (({B} ⊥ {C} | {T, A} in G) ∨ ({T} ⊥ {C} | {A} in G)); from B: (({Y} ⊥ {C} | {B, T} in G) ∨ (for some part D of A: (({C} ⊥ {A, T} | {B, D} in G) ∧ ({D} ⊥ {A} | {B, T} in G)) and B can be emptied one variable E at a time by (({E} ⊥ {T} | {A, B, D} in G) ∨ ({E} ⊥ {D} | {A, B, T} in G)))). -/
def D : Fin 2 → GraphCond 5 := ![(GraphCond.or (Crit.sets ((.dsep ⟨[], []⟩ [3] [4] [0, 2]) : Crit 5))
    (Crit.sets ((.dsep ⟨[], []⟩ [0] [4] [2]) : Crit 5))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[], []⟩ [1] [4] [3, 0]) : Crit 5))
    (GraphCond.someEmptied 0 (.and (.dsep ⟨[], []⟩ [4] [2, 0] [3, 5]) (.dsep ⟨[], []⟩ [5] [2] [3, 0])) 1 (.or (.dsep ⟨[], []⟩ [6] [0] [2, 3, 5]) (.dsep ⟨[], []⟩ [6] [5] [2, 3, 0]))))]

/-- A step to P(y | b, do(t)) averaged with the weights of the formula: ({T} ⊥ {Y} | {B} in G[under T]). -/
def W_1 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [3])

/-- Its criterion: (¬(B ∈ An(B) in G) ∨ (({T} ⊥ {B} | {} in G[bar T]) ∧ (({A} ⊥ {T} | {} in G) ∨ ({A} ⊥ {B} | {T} in G)))). -/
def C_1 : Crit 4 := (.or (.not (.anc ⟨[], []⟩ 3 3)) (.and (.dsep ⟨[0], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] [0]))))

/-- Its removals: (({B} ⊥ {C} | {T, A} in G) ∨ ({T} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {B, T} in G[bar T]) ∨ (for some part D of A: (({C} ⊥ {A, T} | {B, D} in G) ∧ ({D} ⊥ {A} | {B, T} in G) ∧ ({C} ⊥ {T} | {B, D} in G[under T]) ∧ ({D} ⊥ {T} | {B} in G[under T])) and B can be emptied one variable E at a time by (({E} ⊥ {T} | {A, B, D} in G) ∨ ({E} ⊥ {D} | {A, B, T} in G)))). -/
def D_1 : Fin 2 → GraphCond 5 := ![(GraphCond.or (Crit.sets ((.dsep ⟨[], []⟩ [3] [4] [0, 2]) : Crit 5))
    (Crit.sets ((.dsep ⟨[], []⟩ [0] [4] [2]) : Crit 5))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[0], []⟩ [1] [4] [3, 0]) : Crit 5))
    (GraphCond.someEmptied 0 (.and (.dsep ⟨[], []⟩ [4] [2, 0] [3, 5]) (.and (.dsep ⟨[], []⟩ [5] [2] [3, 0]) (.and (.dsep ⟨[], [0]⟩ [4] [0] [3, 5]) (.dsep ⟨[], [0]⟩ [5] [0] [3])))) 1 (.or (.dsep ⟨[], []⟩ [6] [0] [2, 3, 5]) (.dsep ⟨[], []⟩ [6] [5] [2, 3, 0]))))]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ (¬(A ∈ An(C) in G) ∧ ¬(A ∈ An(T) in G)) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {A} | {T, C} in G[bar T; under A]) ∧ ({B} ⊥ {T} | {A, C} in G[bar A,T]) ∧ ({B} ⊥ {A} | {T, C} in G[under A])). -/
def W_1_1 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.and (.not (.anc ⟨[], []⟩ 2 4)) (.not (.anc ⟨[], []⟩ 2 0))) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], [2]⟩ [3] [2] [0, 4]) (.and (.dsep ⟨[2, 0], []⟩ [3] [0] [2, 4]) (.dsep ⟨[], [2]⟩ [3] [2] [0, 4]))))))

/-- Its criterion: true. -/
def C_1_1 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_1_1 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {T} | {A, C} in G[bar T])). -/
def W_1_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.dsep ⟨[0], []⟩ [3] [0] [2, 4])))

/-- Its criterion: true. -/
def C_1_2 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_1_2 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H_1 : GraphCond 4 := GraphCond.PrunedBy
  (GraphCond.or C_1.sets
    (GraphCond.or (GraphCond.via 0 W_1_1 ![[0], [1], [2], [3]] (C_1_1.pruned D_1_1))
    (GraphCond.via 0 W_1_2 ![[0], [1], [2], [3]] (C_1_2.pruned D_1_2)))) D_1

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.PrunedBy
  (GraphCond.or C.sets
    (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] H_1)) D
-- Ancestor and probability lemmas from the earlier set proof.
section GraphLemmas

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G H : Graph ι}
  {X Y Z : Finset ι} {T A B : Finset ι}

omit [Fintype ι] [DecidableEq ι] in
lemma iter_subset {f g : Finset ι → Finset ι}
    (h : ∀ S R, S ⊆ R → f S ⊆ g R) (h₀ : X ⊆ Y) (n : ℕ) :
    f^[n] X ⊆ g^[n] Y := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h _ _ ih

omit [Fintype ι] [DecidableEq ι] in
lemma iter_bound {f : Finset ι → Finset ι}
    (h : ∀ S, S ⊆ Y → f S ⊆ Y) (h₀ : X ⊆ Y) (n : ℕ) :
    f^[n] X ⊆ Y := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h _ ih

lemma par_ext (G : Graph ι) (S : Finset ι) : S ⊆ addParents G S :=
  fun _ hi => mem_union_left _ hi

lemma par_mem {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ G i) :
    j ∈ addParents G S :=
  mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

-- Both ancestor closure and reachability in a moral graph stabilize
-- after at most one iteration per vertex.
omit [DecidableEq ι] in
lemma iter_closed (f : Finset ι → Finset ι) (hf : ∀ R, R ⊆ f R) (X : Finset ι) :
    X ⊆ f^[Fintype.card ι] X ∧ f (f^[Fintype.card ι] X) = f^[Fintype.card ι] X := by
  constructor
  · induction Fintype.card ι with
    | zero => exact Subset.rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hf _)
  have growth (n : ℕ) : let R := f^[n] X; f R = R ∨ n ≤ R.card := by
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with he | hn
      · exact Or.inl (congrArg f he)
      by_cases he : f (f^[n] X) = f^[n] X
      · exact Or.inl (congrArg f he)
      exact Or.inr (Nat.lt_of_le_of_lt hn (card_lt_card
        ⟨hf _, fun hs => he (Subset.antisymm hs (hf _))⟩))
  rcases growth (Fintype.card ι) with h | h
  · exact h
  by_contra hn
  let L := f^[Fintype.card ι] X
  have lt := card_lt_card (show L ⊂ f L from
    ⟨hf _, fun hs => hn (Subset.antisymm hs (hf _))⟩)
  exact (Nat.not_lt_of_ge (card_le_univ _)) (Nat.lt_of_le_of_lt h lt)

lemma anc_self (G : Graph ι) (X : Finset ι) : X ⊆ ancestors G X :=
  (iter_closed (addParents G) (par_ext G) X).1

lemma anc_closed (G : Graph ι) (X : Finset ι) :
    ∀ i ∈ ancestors G X, G i ⊆ ancestors G X := by
  have fix : addParents G (ancestors G X) = ancestors G X :=
    (iter_closed (addParents G) (par_ext G) X).2
  intro i hi j hj
  exact fix ▸ (par_mem hi hj : j ∈ addParents G (ancestors G X))

lemma anc_sub (hG : H.Sub G) (h : X ⊆ Y) :
    ancestors H X ⊆ ancestors G Y := by
  apply iter_subset _ h
  intro S R hs j hj
  rcases mem_union.mp hj with hj | hj
  · exact par_ext _ _ (hs hj)
  obtain ⟨_, i, hi, he⟩ := mem_filter.mp hj
  exact par_mem (hs hi) (hG i he)

lemma dir_sub (hG : H.Sub G) (h : DSepDir G X Y Z) : DSepDir H X Y Z := by
  have ha := anc_sub hG (Subset.rfl : X ∪ Y ∪ Z ⊆ X ∪ Y ∪ Z)
  apply Finset.disjoint_of_subset_left _ h
  apply iter_subset _ Subset.rfl
  intro S R hs j hj
  rcases mem_union.mp hj with hj | hj
  · exact mem_union_left _ (hs hj)
  obtain ⟨_, hz, i, hi, hiA, hjA, he⟩ := mem_filter.mp hj
  refine mem_union_right _ (mem_filter.mpr
    ⟨mem_univ _, hz, i, hs hi, ha hiA, ha hjA, ?_⟩)
  rcases he with he | he | ⟨c, hc, hi', hj'⟩
  · exact Or.inl (hG _ he)
  · exact Or.inr (Or.inl (hG _ he))
  · exact Or.inr (Or.inr ⟨c, ha hc, hG c hi', hG c hj'⟩)

lemma sep_sub (hG : H.Sub G) (h : DSep G X Y Z) : DSep H X Y Z :=
  ⟨dir_sub hG h.1, dir_sub hG h.2⟩

-- Unconditional separation puts every ancestor of X outside Y.
lemma anc_disjoint (h : DSep G X Y ∅) : Disjoint (ancestors G X) Y := by
  have hd := h.1
  simp only [DSepDir, sdiff_empty, union_empty] at hd
  let D := ancestors G (X ∪ Y)
  have hx : X ⊆ D := Subset.trans subset_union_left (anc_self _ _)
  have step (S : Finset ι) (hs : S ⊆ D) : addParents G S ⊆ D := by
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact hs hj
    obtain ⟨_, i, hi, he⟩ := mem_filter.mp hj
    exact anc_closed _ _ _ (hs hi) he
  apply Finset.disjoint_of_subset_left _ hd
  unfold ancestors
  change (addParents G)^[Fintype.card ι] X ⊆ (addNeighbours G D ∅)^[Fintype.card ι] X
  generalize Fintype.card ι = n
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact mem_union_left _ (ih hj)
    obtain ⟨_, i, hi, he⟩ := mem_filter.mp hj
    have hiD := iter_bound step hx n hi
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_univ _, notMem_empty _, i, ih hi, hiD, anc_closed _ _ _ hiD he, Or.inl he⟩)

-- The vertices in Z become roots. If a parent-closed set avoids Z,
-- its moral graph cannot connect to the new roots.
lemma sep_root {U : Finset ι} (hX : X ⊆ U) (hd : Disjoint U Z)
    (hc : ∀ i ∈ U, G i ⊆ U) : DSep (bar G Z) X Z ∅ := by
  let K := bar G Z
  let E := ancestors K (X ∪ Z)
  have hp (i : ι) (hi : i ∈ U ∪ Z) : K i ⊆ U := by
    by_cases he : i ∈ Z
    · simp [K, bar, he]
    simpa [K, bar, he] using hc i ((mem_union.mp hi).resolve_right he)
  have ha : E ⊆ U ∪ Z := by
    apply iter_bound _ (union_subset_union hX Subset.rfl)
    intro S hs j hj
    rcases mem_union.mp hj with hj | hj
    · exact hs hj
    obtain ⟨_, i, hi, he⟩ := mem_filter.mp hj
    exact mem_union_left _ (hp i (hs hi) he)
  have adj (i j : ι) (h : moralAdj K E i j) : i ∈ U ∧ j ∈ U := by
    have he (u v : ι) (hu : u ∈ E) (hv : v ∈ K u) : u ∈ U ∧ v ∈ U := by
      refine ⟨(mem_union.mp (ha hu)).resolve_right ?_, hp u (ha hu) hv⟩
      intro huz
      simp [K, bar, huz] at hv
    rcases h with ⟨hi, hj, h | h | ⟨c, hca, hi', hj'⟩⟩
    · exact he i j hi h
    · exact (he j i hj h).symm
    · exact ⟨hp c (ha hca) hi', hp c (ha hca) hj'⟩
  simp only [DSep, DSepDir, union_empty, sdiff_empty]
  constructor
  · apply Finset.disjoint_of_subset_left _ hd
    apply iter_bound _ hX
    intro S hs j hj
    rcases mem_union.mp hj with hj | hj
    · exact hs hj
    obtain ⟨_, _, i, _, he⟩ := mem_filter.mp hj
    exact (adj i j he).2
  · rw [union_comm Z X]
    apply Finset.disjoint_of_subset_left _ (Finset.disjoint_of_subset_right hX hd.symm)
    apply iter_bound _ Subset.rfl
    intro S hs j hj
    rcases mem_union.mp hj with hj | hj
    · exact hs hj
    obtain ⟨_, _, i, hi, he⟩ := mem_filter.mp hj
    exact (disjoint_left.mp hd (adj i j he).1 (hs hi)).elim

lemma sep_pair (ha : DSep G T A ∅)
    (hb : DSep (bar G (A ∪ T)) T B ∅) : DSep (bar G T) (A ∪ B) T ∅ := by
  let U := ancestors G A
  let W := ancestors (bar G (A ∪ T)) B
  have hu : Disjoint U T := anc_disjoint ha.symm
  have hw : Disjoint W T := anc_disjoint hb.symm
  have hau : A ⊆ U := anc_self _ _
  have hbw : B ⊆ W := anc_self _ _
  refine sep_root (union_subset_union hau hbw) (disjoint_union_left.mpr ⟨hu, hw⟩) ?_
  intro i hi j hj
  by_cases hiu : i ∈ U
  · exact mem_union_left _ (anc_closed G A i hiu hj)
  have hiw := (mem_union.mp hi).resolve_left hiu
  have ine : i ∉ A ∪ T := fun h =>
    (mem_union.mp h).elim (fun h' => hiu (hau h')) (disjoint_left.mp hw hiw)
  exact mem_union_right _ (anc_closed (bar G (A ∪ T)) B i hiw (by simpa [bar, ine] using hj))

end GraphLemmas

section AncestorAdjustment
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {X Y Z U T A B S : Finset ι}

-- A cut in the ancestral moral graph certifies both directions of separation.
lemma cut_iff : DSep G X Y Z ↔ ∃ L : Finset ι,
    X \ Z ⊆ L ∧ Disjoint L (Y \ Z) ∧
    ∀ i j, i ∉ Z → j ∉ Z → moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j →
      i ∈ L → j ∈ L := by
  let E := ancestors G (X ∪ Y ∪ Z)
  let f := addNeighbours G E Z
  have extf (R : Finset ι) : R ⊆ f R := subset_union_left
  constructor
  · intro h
    let L := f^[Fintype.card ι] (X \ Z)
    have fix : f L = L := (iter_closed f extf (X \ Z)).2
    refine ⟨L,(iter_closed f extf _).1,h.1,?_⟩
    intro i j _ hj e hi
    rw [← fix]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hj, i, hi, e⟩)
  · rintro ⟨L,hx,hy,step⟩
    simp only [DSep, DSepDir, union_comm Y X]
    constructor
    · apply disjoint_of_subset_left (show f^[Fintype.card ι] (X \ Z) ⊆ L \ Z from ?_)
        (disjoint_of_subset_left sdiff_subset hy)
      apply iter_bound _ (fun i hi => mem_sdiff.mpr ⟨hx hi,(mem_sdiff.mp hi).2⟩)
      intro R hr j hj
      rcases mem_union.mp hj with h | h
      · exact hr h
      obtain ⟨_,hj,i,hi,e⟩ := mem_filter.mp h
      obtain ⟨hil,hiz⟩ := mem_sdiff.mp (hr hi)
      exact mem_sdiff.mpr ⟨step i j hiz hj e hil,hj⟩
    · have dis : Disjoint ((univ \ L) \ Z) (X \ Z) :=
        disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (mem_sdiff.mp hi).1).2 (hx hj)
      apply disjoint_of_subset_left _ dis
      apply iter_bound _ (fun i hi => mem_sdiff.mpr ⟨mem_sdiff.mpr
        ⟨mem_univ _,disjoint_left.mp hy.symm hi⟩,(mem_sdiff.mp hi).2⟩)
      intro R hr j hj
      rcases mem_union.mp hj with h | h
      · exact hr h
      obtain ⟨_,hj,i,hi,hiE,hjE,e⟩ := mem_filter.mp h
      obtain ⟨hil,hiz⟩ := mem_sdiff.mp (hr hi)
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun h =>
        (mem_sdiff.mp hil).2 (step j i hj hiz ⟨hjE,hiE,?_⟩ h)⟩,hj⟩
      rcases e with e | e | ⟨c,hc,hi',hj'⟩
      · exact Or.inr (Or.inl e)
      · exact Or.inl e
      · exact Or.inr (Or.inr ⟨c,hc,hj',hi'⟩)

lemma anc_bound {D : Finset ι} (hs : X ⊆ D) (hc : ∀ i ∈ D, G i ⊆ D) :
    ancestors G X ⊆ D := by
  apply iter_bound _ hs
  intro R hr j hj
  rcases mem_union.mp hj with h | h
  · exact hr h
  obtain ⟨_,i,hi,he⟩ := mem_filter.mp h
  exact hc i (hr hi) he

-- The strict ancestors of a singleton treatment are parent-closed.
lemma strict_parents (hg : Acyclic G) {t : ι} (ht : T = {t}) :
    ∀ i ∈ ancestors G T, G i ⊆ ancestors G T \ T := by
  subst T
  obtain ⟨r,hr⟩ := hg
  have bound : ancestors G {t} ⊆ univ.filter (fun i => r i ≤ r t) := by
    apply anc_bound
    · simp
    intro i hi j hj
    exact mem_filter.mpr ⟨mem_univ _, (hr i j hj).le.trans (mem_filter.mp hi).2⟩
  intro i hi j hj
  refine mem_sdiff.mpr ⟨anc_closed G _ i hi hj, ?_⟩
  rintro he
  obtain rfl := mem_singleton.mp he
  exact (Nat.not_lt_of_ge (mem_filter.mp (bound hi)).2) (hr i _ hj)

-- With T conditioned, its outgoing edges cannot be used. Every strict
-- ancestor lies on the T side of the cut if the conditioning S avoids
-- the ancestors of T.
lemma anc_given (hs : Disjoint (ancestors G T) S) (has : Disjoint A S)
    (h : DSep (under G T) T A S) :
    Disjoint (ancestors G T \ T) A ∧ DSep G (ancestors G T \ T) A (T ∪ S) := by
  obtain ⟨L,hx,hy,step⟩ := cut_iff.mp h
  let E := ancestors (under G T) (T ∪ A ∪ S)
  have start : T ∪ A ∪ S ⊆ E := anc_self _ _
  have tE : T ⊆ E := (subset_union_left.trans subset_union_left).trans start
  have closed (i : ι) (hi : i ∈ E) : G i ⊆ E := by
    intro j hj
    by_cases ht : j ∈ T
    · exact tE ht
    exact anc_closed (under G T) _ i hi (mem_sdiff.mpr ⟨hj,ht⟩)
  have sub : ancestors G T ⊆ E := anc_bound tE closed
  have tl : T ⊆ L := fun i hi => hx (mem_sdiff.mpr
    ⟨hi,disjoint_left.mp hs (anc_self G T hi)⟩)
  have reach : ancestors G T ⊆ L ∩ ancestors G T := by
    apply anc_bound (subset_inter tl (anc_self _ _))
    intro i hi j hj
    obtain ⟨hiL,hiA⟩ := mem_inter.mp hi
    have hjA := anc_closed G T i hiA hj
    refine mem_inter.mpr ⟨?_,hjA⟩
    by_cases ht : j ∈ T
    · exact tl ht
    exact step i j (disjoint_left.mp hs hiA) (disjoint_left.mp hs hjA)
      ⟨sub hiA,sub hjA,Or.inl (mem_sdiff.mpr ⟨hj,ht⟩)⟩ hiL
  have ul : ancestors G T \ T ⊆ L := fun _ hi => (mem_inter.mp (reach (mem_sdiff.mp hi).1)).1
  rw [sdiff_eq_self_of_disjoint has] at hy
  refine ⟨disjoint_of_subset_left ul hy, cut_iff.mpr
    ⟨L,sdiff_subset.trans ul,disjoint_of_subset_right sdiff_subset hy,?_⟩⟩
  have he : ancestors G ((ancestors G T \ T) ∪ A ∪ (T ∪ S)) ⊆ E := by
    apply anc_bound _ closed
    exact union_subset (union_subset (sdiff_subset.trans sub)
      (subset_union_right.trans subset_union_left |>.trans start))
      (union_subset tE (subset_union_right.trans start))
  rintro i j hi hj ⟨hiE,hjE,e⟩ hil
  obtain ⟨hit,his⟩ := notMem_union.mp hi
  obtain ⟨hjt,hjs⟩ := notMem_union.mp hj
  refine step i j his hjs ⟨he hiE,he hjE,?_⟩ hil
  rcases e with e | e | ⟨c,hc,hi',hj'⟩
  · exact Or.inl (mem_sdiff.mpr ⟨e,hjt⟩)
  · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨e,hit⟩))
  · exact Or.inr (Or.inr ⟨c,he hc,mem_sdiff.mpr ⟨hi',hit⟩,mem_sdiff.mpr ⟨hj',hjt⟩⟩)

-- Once all parents of T are conditioned on, the treatment is isolated
-- in the graph with its outgoing edges cut.
lemma under_given (hp : ∀ i ∈ T ∪ U, G i ⊆ U) (htx : Disjoint T X) :
    DSep (under G T) T X U := by
  refine cut_iff.mpr ⟨T,sdiff_subset,disjoint_of_subset_right sdiff_subset htx,?_⟩
  rintro i j _ hj ⟨_,_,e⟩ hi
  rcases e with e | e | ⟨c,_,e,_⟩
  · exact (hj (hp i (mem_union_left _ hi) (mem_sdiff.mp e).1)).elim
  · exact ((mem_sdiff.mp e).2 hi).elim
  · exact ((mem_sdiff.mp e).2 hi).elim

-- Conditioning on a parent-closed U containing the parents of T
-- blocks the restored incoming edges and any additional moral edges.
lemma bar_given (hp : ∀ i ∈ T ∪ U, G i ⊆ U)
    (h : DSep (bar G T) T B A) : DSep G T (B \ U) (U ∪ A) := by
  obtain ⟨L,hx,hy,step⟩ := cut_iff.mp h
  let E := ancestors (bar G T) (T ∪ B ∪ A)
  have start : T ∪ B ∪ A ⊆ E := anc_self _ _
  have he : ancestors G (T ∪ (B \ U) ∪ (U ∪ A)) ⊆ E ∪ U := by
    apply anc_bound
    · intro i hi
      rcases mem_union.mp hi with h | h
      · rcases mem_union.mp h with h | h
        · exact mem_union_left _ (start (mem_union_left _ (mem_union_left _ h)))
        exact mem_union_left _ (start (mem_union_left _ (mem_union_right _ (mem_sdiff.mp h).1)))
      rcases mem_union.mp h with h | h
      · exact mem_union_right _ h
      exact mem_union_left _ (start (mem_union_right _ h))
    intro i hi j hj
    by_cases ht : i ∈ T ∪ U
    · exact mem_union_right _ (hp i ht hj)
    obtain ⟨hit,hiu⟩ := notMem_union.mp ht
    exact mem_union_left _ (anc_closed (bar G T) _ i ((mem_union.mp hi).resolve_right hiu)
      (by simpa [bar,hit] using hj))
  refine cut_iff.mpr ⟨L,?_,disjoint_of_subset_right ?_ hy,?_⟩
  · intro i hi
    exact hx (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,fun ha =>
      (mem_sdiff.mp hi).2 (mem_union_right _ ha)⟩)
  · intro i hi
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hi).1).1,fun ha =>
      (mem_sdiff.mp hi).2 (mem_union_right _ ha)⟩
  rintro i j hi hj ⟨hiE,hjE,e⟩ hil
  obtain ⟨hiu,hia⟩ := notMem_union.mp hi
  obtain ⟨hju,hja⟩ := notMem_union.mp hj
  refine step i j hia hja ⟨(mem_union.mp (he hiE)).resolve_right hiu,
    (mem_union.mp (he hjE)).resolve_right hju,?_⟩ hil
  have edge {k l : ι} (hkl : k ∈ G l) (hk : k ∉ U) : k ∈ bar G T l ∧ l ∉ U := by
    have hn : l ∉ T ∪ U := fun h => hk (hp l h hkl)
    obtain ⟨hlt,hlu⟩ := notMem_union.mp hn
    exact ⟨by simpa [bar,hlt] using hkl,hlu⟩
  rcases e with e | e | ⟨c,hc,hi',hj'⟩
  · exact Or.inl (edge e hju).1
  · exact Or.inr (Or.inl (edge e hiu).1)
  · exact Or.inr (Or.inr ⟨c,(mem_union.mp (he hc)).resolve_right (edge hi' hiu).2,
      (edge hi' hiu).1,(edge hj' hju).1⟩)

end AncestorAdjustment

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) {X S K W T Y A B E : Finset ι}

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

variable (dc : DoCalculus ι V) (hG : Acyclic G)

include dc hG in
lemma obs_drop (hsw : Disjoint S W) (hs : Disjoint S K) (hw : Disjoint W K)
    (h : DSep G S W K) (z : ∀ j, V j) :
    pr M ∅ S (W ∪ K) z = pr M ∅ S K z := by
  exact dc.rule1 G hG M ∅ S W K z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hsw hs hw
    (by simpa only [bar_empty, empty_union] using h)

include dc hG in
lemma obs_do (hsw : Disjoint S W) (hs : Disjoint S K) (hw : Disjoint W K)
    (h : DSep (under G W) S W K) (z : ∀ j, V j) :
    pr M ∅ S (W ∪ K) z = pr M W S K z := by
  have e := dc.rule2 G hG M ∅ S W K z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hsw hs hw
    (by simpa only [bar_empty, empty_union] using h)
  simpa only [pr, empty_union] using e

include dc hG in
lemma do_drop (hsw : Disjoint S W) (h : DSep (bar G W) S W ∅)
    (z : ∀ j, V j) : pr M W S ∅ z = pr M ∅ S ∅ z := by
  have e := dc.rule3 G hG M ∅ S W ∅ z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hsw (by simp) (by simp)
    (by simpa only [bar_empty, ancestors_empty, sdiff_empty, empty_union] using h)
  simpa only [pr, empty_union] using e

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

include dc hG in
lemma stable (hwt : Disjoint W T) (hwk : Disjoint W K) (htk : Disjoint T K)
    (h : DSep G T W K) {z x : ∀ j, V j} (hz : z ∈ off T x) :
    pr M ∅ W (T ∪ K) z = pr M ∅ W (T ∪ K) x := by
  rw [obs_drop M dc hG hwt hwk htk h.symm, obs_drop M dc hG hwt hwk htk h.symm]
  exact pr_const M (disjoint_empty_right _) hwt.symm htk hz

-- With T and A independent, the pair has its observational distribution.
include dc hG in
lemma independent_weight (hta : Disjoint T A) (htb : Disjoint T B)
    (ha : DSep G T A ∅) (hb : DSep (bar G (A ∪ T)) T B ∅) (z : ∀ j, V j) :
    pr M T (A ∪ B) ∅ z = pr M ∅ A T z * avg M T A B z := by
  have ht := disjoint_union_right.mpr ⟨hta, htb⟩
  rw [do_drop M dc hG ht.symm (sep_pair ha hb),
    pr_total M (disjoint_empty_right T) ht (disjoint_empty_right T),
    avg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hc := stable M dc hG hta.symm (disjoint_empty_right _) (disjoint_empty_right _) ha hq
  rw [union_empty] at hc
  rw [union_empty, ← pr_chain M ∅ A B T, hc, union_comm A T]
  ring

-- Observational independence, expressed as an equality of conditionals.
def CI (X W K : Finset ι) : Prop :=
  ∀ z, pr M ∅ X (W ∪ K) z = pr M ∅ X K z

lemma bayes (S W K : Finset ι) (z : ∀ i, V i) :
    pr M ∅ S K z * pr M ∅ W (S ∪ K) z =
    pr M ∅ W K z * pr M ∅ S (W ∪ K) z := by
  rw [pr_chain, pr_chain, union_comm S W]

lemma ci_sym (h : CI M S W K) : CI M W S K := by
  intro z
  have hp : 0 < pr M ∅ S K z :=
    div_pos (M.marg_doJoint_pos _ _ _) (M.marg_doJoint_pos _ _ _)
  apply mul_left_cancel₀ hp.ne'
  rw [bayes, h, mul_comm]

lemma ci_reduce (h : CI M S (X ∪ W) K)
    (hs : Disjoint X S) (hw : Disjoint X W) (hk : Disjoint X K) :
    CI M S W K := by
  intro z
  rw [pr_total M (disjoint_empty_right _) hs (disjoint_union_right.mpr ⟨hw,hk⟩)]
  calc
    _ = ∑ q ∈ off X z, pr M ∅ X (W ∪ K) q * pr M ∅ S K z := by
      refine sum_congr rfl fun q hq => ?_
      rw [← union_assoc X W K, h q, pr_const M (disjoint_empty_right X) hs hk hq]
    _ = _ := by rw [← sum_mul, pr_norm M (disjoint_empty_right _)
                  (disjoint_union_right.mpr ⟨hw,hk⟩), one_mul]

lemma ci_join (h : CI M S X (W ∪ K)) (h' : CI M S W K) :
    CI M S (X ∪ W) K := by
  intro z
  rw [union_assoc, h z, h' z]

-- X is the intervention in the outcome factor and K is the fixed
-- part of its conditioning set.  The weights are always observational.
def value (X T Y A B K : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, pr M ∅ A T z * (pr M X Y (B ∪ K) z * avg M T A B z)

lemma eval_value (R : Fin 4 → Finset ι) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x =
      value M ∅ (R 0) (R 1) (R 2) (R 3) (R 0) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, value, avg, pr,
    Model.doJoint_empty, off, union_comm (R 3) (R 0)]

lemma ignore_B (het : Disjoint E T) (hey : Disjoint E Y)
    (hea : Disjoint E A) (heb : Disjoint E B) (hek : Disjoint E K)
    (hex : Disjoint E X) (h : ∀ z, pr M X Y (E ∪ (B ∪ K)) z = pr M X Y (B ∪ K) z) (x : ∀ j, V j) :
    value M X T Y A (E ∪ B) K x = value M X T Y A B K x := by
  unfold value
  rw [union_left_comm A E B, union_comm E (A ∪ B),
    sum_off_union (disjoint_union_right.mpr ⟨hea,heb⟩).symm]
  refine sum_congr rfl fun q _ => ?_
  rw [← avg_marg M het hea heb q, mul_sum, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [union_assoc E B K, h z, pr_const M hex hey (disjoint_union_right.mpr ⟨heb,hek⟩) hz,
    pr_const M (disjoint_empty_right _) hea het hz]

-- Reset only the coordinates of the copied treatment.
def resetT (T : Finset ι) (x q : ∀ i, V i) : ∀ i, V i :=
  fun i => if i ∈ T then q i else x i

lemma reset_mem (T : Finset ι) (x q : ∀ i, V i) :
    resetT T x q ∈ off T x :=
  mem_filter.mpr ⟨mem_univ _, fun _ hi => ite_eq_right hi⟩

lemma reset_off {x z : ∀ i, V i} (hz : z ∈ off S x)
    (T : Finset ι) (q : ∀ i, V i) : resetT T z q ∈ off S (resetT T x q) := by
  refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
  simp only [resetT, (mem_filter.mp hz).2 i hi]

lemma avg_reset (T A B : Finset ι) (z x : ∀ i, V i) :
    avg M T A B z =
    ∑ q ∈ off T x, pr M ∅ B (T ∪ A) (resetT T z q) * pr M ∅ T ∅ q := by
  have inv (u v q : ∀ i, V i) (hq : q ∈ off T u) :
      resetT T u (resetT T v q) = q := by
    funext i
    by_cases hi : i ∈ T <;> simp [resetT, hi]
    exact ((mem_filter.mp hq).2 i hi).symm
  symm
  unfold avg
  refine sum_nbij' (resetT T z) (resetT T x) (fun q _ => reset_mem _ _ _)
    (fun q _ => reset_mem _ _ _) (inv x z) (inv z x) ?_
  intro q _
  congr 1
  simp only [pr, Model.doJoint_empty]
  apply cond_congr
  rw [union_empty]
  intro i hi
  simp [resetT, hi]


-- Either B ignores S, or S has the same distribution at both
-- treatment values and may be marginalized inside the average.
include dc hG in
lemma remove_A (hst : Disjoint S T) (hsy : Disjoint S Y)
    (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hat : Disjoint A T) (hsx : Disjoint S X) (hsk : Disjoint S K)
    (h : CI M B S (T ∪ A) ∨ DSep G T S A) (x : ∀ i, V i) :
    value M X T Y (S ∪ A) B K x = value M X T Y A B K x := by
  have hw := disjoint_union_right.mpr ⟨hst,hsa⟩
  have hk := disjoint_union_right.mpr ⟨hsb,hsk⟩
  unfold value
  rw [union_assoc S A B, union_comm S (A ∪ B),
    sum_off_union (disjoint_union_right.mpr ⟨hsa,hsb⟩).symm]
  refine sum_congr rfl fun q _ => ?_
  rcases h with h|h
  · have eq (z : ∀ i, V i) : avg M T (S ∪ A) B z = avg M T A B z := by
      unfold avg
      unfold CI at h
      simp only [union_left_comm T S A, h]
    conv_rhs => rw [← one_mul (pr M ∅ A T q), ← pr_norm M (disjoint_empty_right _) hw q]
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun z hz => ?_
    rw [eq, union_comm S A, ← pr_chain M ∅ A S T, union_comm A T,
      pr_const M (disjoint_empty_right _) hsa hst hz, avg_const M hst hsa hsb hz,
      pr_const M hsx hsy hk hz]
    ring
  · have eq (z : ∀ i, V i) :
        avg M T A (S ∪ B) z = pr M ∅ S (T ∪ A) z * avg M T (S ∪ A) B z := by
      unfold avg
      rw [mul_sum]
      refine sum_congr rfl fun u hu => ?_
      rw [← pr_chain M ∅ S B (T ∪ A), union_left_comm S T A,
        stable M dc hG hst hsa hat.symm h hu, mul_assoc]
    rw [← avg_marg M hst hsa hsb q, mul_sum, mul_sum]
    refine sum_congr rfl fun z hz => ?_
    rw [eq, union_comm S A, ← pr_chain M ∅ A S T, union_comm A T,
      pr_const M (disjoint_empty_right _) hsa hst hz,
      pr_const M hsx hsy hk hz]
    ring


end

-- Disjointness and the two singleton roles survive splitting and trimming.
section Split
variable {n k : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {R : Fin (k + 2) → Finset (Fin n)}

theorem trim_bind {Q : Fin (k + 1 + 2) → Finset (Fin n)} (h : Binding Q t y) :
    Binding (k := k) (fun i => Q i.castSucc) t y := by
  refine ⟨?_, ?_, fun i j hij => h.disjoint _ _ ((Fin.castSucc_injective _).ne hij)⟩
  · exact h.treatment
  · exact h.outcome

theorem split_bind (h : Binding R t y) {i : Fin k} {S : Finset (Fin n)}
    (hs : S ⊆ R i.succ.succ) : Binding (k := k+1) (isolateSet R i S) t y := by
  let j := i.succ.succ
  let r := Function.update R j (R j \ S)
  have sub (a) : r a ⊆ R a := by
    by_cases e : a = j
    · subst a
      simp only [r, Function.update_self]
      exact sdiff_subset
    · rw [show r a = R a from Function.update_of_ne e _ _]
  have sep (a) : Disjoint (r a) S := by
    by_cases e : a = j
    · subst a
      simp only [r, Function.update_self]
      exact sdiff_disjoint
    · exact disjoint_of_subset_left (sub a) (disjoint_of_subset_right hs (h.disjoint _ _ e))
  let q : Fin (k+2+1) → Finset (Fin n) := Fin.snoc (α := fun _ => Finset (Fin n)) r S
  have old (a) : q (Fin.castSucc a) = r a := Fin.snoc_castSucc _ _ _
  have last : q (Fin.last (k+2)) = S := Fin.snoc_last _ _
  refine ⟨?_, ?_, ?_⟩
  · change q (Fin.castSucc (0 : Fin (k+2))) = _
    rw [old, show r 0 = R 0 from Function.update_of_ne (Fin.succ_ne_zero _).symm _ _, h.treatment]
  · change q (Fin.castSucc (1 : Fin (k+2))) = _
    rw [old, show r 1 = R 1 from Function.update_of_ne (Fin.succ_succ_ne_one i).symm _ _, h.outcome]
  · change ∀ a b, a ≠ b → Disjoint (q a) (q b)
    intro a b
    cases a using Fin.lastCases <;> cases b using Fin.lastCases
    · exact fun hne => (hne rfl).elim
    · rw [last, old]
      exact fun _ => (sep _).symm
    · rw [old, last]
      exact fun _ => sep _
    · rw [old, old]
      intro hne
      exact disjoint_of_subset_left (sub _) (disjoint_of_subset_right (sub _)
        (h.disjoint _ _ (fun e => hne (congrArg Fin.castSucc e))))

theorem iso_bind (h : Binding R t y) {i : Fin k} {v : Fin n} (hv : v ∈ R i.succ.succ) :
    Binding (k := k+1) (isolateRole R i v) t y :=
  split_bind h (singleton_subset_iff.mpr hv)

theorem rem_bind (h : Binding R t y) {i : Fin k} {v : Fin n} (hv : v ∈ R i.succ.succ) :
    Binding (remove R i v) t y := by
  have hq := trim_bind (iso_bind h hv)
  simpa only [isolateRole, Fin.snoc_castSucc] using hq

lemma removed_disj (hr : Binding R t y) {i : Fin k} {v : Fin n}
    (hv : v ∈ R i.succ.succ) (j : Fin (k+2)) : Disjoint {v} (remove R i v j) := by
  by_cases hj : j = i.succ.succ
  · subst j
    rw [remove, Function.update_self]
    exact disjoint_sdiff
  rw [remove, Function.update_of_ne hj]
  exact Finset.disjoint_of_subset_left (singleton_subset_iff.mpr hv)
    (hr.disjoint _ _ (Ne.symm hj))

lemma restore {i : Fin k} {v : Fin n} (hv : v ∈ R i.succ.succ) :
    {v} ∪ remove R i v i.succ.succ = R i.succ.succ := by
  rw [remove, Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]

end Split

lemma regroup_same {n : ℕ} (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  have e : (![[0], [1], [2], [3]] : Fin 4 → List (Fin 4)) = fun i => [i] := by
    funext i
    have cases4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases cases4 i with rfl | rfl | rfl | rfl <;> rfl
  rw [e]
  funext i
  simp [regroup, roleUnion]

section SplitWeights

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
    {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
    {T A B S : Finset ι}

omit [Fintype ι] in
lemma bar_le (G : Graph ι) (A : Finset ι) : (bar G A).Sub G := by
  intro i
  by_cases hi : i ∈ A <;> simp [bar, hi]

include dc hG

-- S is the part split off from the first role. Neither S nor T has
-- an ancestor in A. Their joint law is unchanged by intervening on A.
lemma treatment_given_split (hts : Disjoint T S)
    (has : Disjoint A (ancestors G S)) (hat : Disjoint A (ancestors G T))
    (hst : DSep G S T ∅) (z : ∀ i, V i) :
    pr M A T S z = pr M ∅ T ∅ z := by
  have hsa : Disjoint S A := disjoint_of_subset_left (anc_self G S) has.symm
  have hta : Disjoint T A := disjoint_of_subset_left (anc_self G T) hat.symm
  have hs : DSep (bar G A) S A ∅ := sep_root (anc_self G S) has.symm (anc_closed G S)
  have hst' : DSep (bar G A) (S ∪ T) A ∅ := by
    refine sep_root (union_subset_union (anc_self G S) (anc_self G T))
      (disjoint_union_left.mpr ⟨has.symm, hat.symm⟩) ?_
    intro i hi j hj
    rcases mem_union.mp hi with hi | hi
    · exact mem_union_left _ (anc_closed G S i hi hj)
    · exact mem_union_right _ (anc_closed G T i hi hj)
  have hp : 0 < pr M A S ∅ z :=
    div_pos (M.marg_doJoint_pos _ _ _) (M.marg_doJoint_pos _ _ _)
  have hts' := obs_drop M dc hG hts (disjoint_empty_right _)
    (disjoint_empty_right _) hst.symm z
  apply mul_left_cancel₀ hp.ne'
  have e := pr_chain M A S T ∅ z
  rw [union_empty] at e
  rw [e, do_drop M dc hG (disjoint_union_left.mpr ⟨hsa,hta⟩) hst',
    do_drop M dc hG hsa hs, ← pr_chain M ∅ S T ∅, hts']

-- The conditional law of B under do(T), given A and S, is the
-- observational mixture over the copy of T. Exchange A, delete the
-- intervention on T, then expand over T under do(A).
lemma split_avg (hta : Disjoint T A) (htb : Disjoint T B)
    (hts : Disjoint T S) (hab : Disjoint A B) (has : Disjoint A S) (hbs : Disjoint B S)
    (hst : DSep G S T ∅)
    (hsa : Disjoint A (ancestors G S)) (hta' : Disjoint A (ancestors G T))
    (hba : DSep (under (bar G T) A) B A (T ∪ S))
    (hbt : DSep (bar G (A ∪ T)) B T (A ∪ S))
    (hba' : DSep (under G A) B A (T ∪ S)) (z : ∀ i, V i) :
    pr M T B (A ∪ S) z = avg M T (A ∪ S) B z := by
  have e₂ : pr M T B (A ∪ S) z = pr M (T ∪ A) B S z :=
    dc.rule2 G hG M T B A S z z (fun _ _ => rfl) htb hta hts hab.symm hbs has hba
  have e₃ : pr M (A ∪ T) B S z = pr M A B S z := by
    have hd : Disjoint T (ancestors (bar G A) S) :=
      disjoint_of_subset_right (anc_sub (bar_le G A) Subset.rfl) (anc_disjoint hst).symm
    have hb : bar (bar G A) T = bar G (A ∪ T) := by
      funext i
      by_cases hi : i ∈ T <;> simp [bar, hi]
    exact dc.rule3 G hG M A B T S z z (fun _ _ => rfl)
      hab hta.symm has htb.symm hbs hts (by rwa [sdiff_eq_self_of_disjoint hd, hb])
  rw [e₂, union_comm T A, e₃, pr_total M hta htb hts z, avg]
  refine sum_congr rfl fun q _ => ?_
  rw [treatment_given_split M dc hG hts hsa hta' hst,
    ← obs_do M dc hG hab.symm (disjoint_union_right.mpr ⟨htb.symm,hbs⟩)
      (disjoint_union_right.mpr ⟨hta.symm,has⟩) hba',
    union_left_comm A T S, mul_comm]

lemma split_weight (hta : Disjoint T A) (htb : Disjoint T B)
    (hts : Disjoint T S) (hab : Disjoint A B) (has : Disjoint A S) (hbs : Disjoint B S)
    (hst : DSep G S T ∅)
    (hsa : Disjoint A (ancestors G S)) (hta' : Disjoint A (ancestors G T))
    (hat : DSep (under G T) A T S)
    (hba : DSep (under (bar G T) A) B A (T ∪ S))
    (hbt : DSep (bar G (A ∪ T)) B T (A ∪ S))
    (hba' : DSep (under G A) B A (T ∪ S)) (z : ∀ i, V i) :
    pr M T ((A ∪ S) ∪ B) ∅ z = pr M ∅ (A ∪ S) T z * avg M T (A ∪ S) B z := by
  have hs : pr M T S ∅ z = pr M ∅ S T z := by
    rw [do_drop M dc hG hts.symm (sep_sub (bar_le G T) hst)]
    simpa only [union_empty] using (obs_drop M dc hG hts.symm
      (disjoint_empty_right _) (disjoint_empty_right _) hst z).symm
  have he : pr M T (A ∪ S) ∅ z = pr M ∅ (A ∪ S) T z := by
    rw [union_comm A S, ← pr_chain M T S A ∅, ← pr_chain M ∅ S A T, union_empty,
      hs, union_comm S T, obs_do M dc hG hta.symm has hts hat]
  rw [← pr_chain M T (A ∪ S) B ∅, union_empty, he,
    split_avg M dc hG hta htb hts hab has hbs hst hsa hta' hba hbt hba']

end SplitWeights

section ExtendedWeights

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
    {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
    {T U A B S : Finset ι}
include dc hG

-- First put the full set U of strict ancestors in the second role.
-- Given A and U the B factor is constant in the copied treatment.
-- The remaining mixture is simply the marginal of U.
lemma extended_weight (hta : Disjoint T A) (htb : Disjoint T B)
    (htu : Disjoint T U) (hua : Disjoint U A) (hub : Disjoint U B)
    (hab : Disjoint A B) (hp : ∀ i ∈ T ∪ U, G i ⊆ U)
    (hi : CI M U A T) (hb : DSep G T B (U ∪ A)) (z : ∀ i, V i) :
    pr M T (A ∪ (U ∪ B)) ∅ z = pr M ∅ A T z * avg M T A (U ∪ B) z := by
  have ht := disjoint_union_right.mpr ⟨htu,hta⟩
  have ht' := disjoint_union_right.mpr ⟨hta,htb⟩
  have hu := disjoint_union_right.mpr ⟨hua,hub⟩
  have hbu := disjoint_union_right.mpr ⟨hub.symm,hab.symm⟩
  have e : avg M T A (U ∪ B) z =
      pr M ∅ U ∅ z * pr M ∅ B (T ∪ (U ∪ A)) z := by
    rw [pr_total M (disjoint_empty_right _) htu (disjoint_empty_right _), sum_mul, avg]
    refine sum_congr rfl fun q hq => ?_
    rw [← pr_chain M ∅ U B, union_left_comm U T A,
      stable M dc hG htb.symm hbu ht hb hq, union_comm T A, hi q, union_empty]
    ring
  have hd : DSep (bar G T) U T ∅ :=
    sep_root Subset.rfl htu.symm (fun i hi => hp i (mem_union_right _ hi))
  rw [e, union_left_comm A U B, ← pr_chain M T U (A ∪ B), union_empty,
    do_drop M dc hG htu.symm hd,
    ← obs_do M dc hG ht'.symm hu.symm htu (under_given hp ht').symm,
    ← pr_chain M ∅ A B, union_comm T U, ci_sym M hi z,
    show A ∪ (U ∪ T) = T ∪ (U ∪ A) by ac_rfl]
  ring

-- U may overlap B. Augment B by exactly the missing ancestors, then
-- marginalize that difference on both sides of the weight identity.
lemma ancestor_weight (hta : Disjoint T A) (htb : Disjoint T B)
    (hab : Disjoint A B) (htu : Disjoint T U) (hua : Disjoint U A)
    (hp : ∀ i ∈ T ∪ U, G i ⊆ U) (hi : CI M U A T)
    (hb : DSep (bar G T) T B A) (z : ∀ i, V i) :
    pr M T (A ∪ B) ∅ z = pr M ∅ A T z * avg M T A B z := by
  have hwt := disjoint_of_subset_left (sdiff_subset : U \ B ⊆ U) htu.symm
  have hwa := disjoint_of_subset_left (sdiff_subset : U \ B ⊆ U) hua
  have hwb : Disjoint (U \ B) B := sdiff_disjoint
  have eq : (U \ B) ∪ B = U ∪ (B \ U) := by
    rw [sdiff_union_self_eq_union, union_comm U (B \ U), sdiff_union_self_eq_union, union_comm]
  rw [← pr_marg M hwt (disjoint_union_right.mpr ⟨hwa,hwb⟩) (disjoint_empty_right _) z,
    ← avg_marg M hwt hwa hwb z, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [← pr_const M (disjoint_empty_right _) hwa hwt hq]
  rw [union_left_comm (U \ B) A B, eq]
  exact extended_weight M dc hG hta (disjoint_of_subset_right sdiff_subset htb)
    htu hua disjoint_sdiff (disjoint_of_subset_right sdiff_subset hab) hp hi (bar_given hp hb) q

lemma split_ancestor_weight {t : ι} (ht : T = {t})
    (hta : Disjoint T A) (htb : Disjoint T B) (hts : Disjoint T S)
    (hab : Disjoint A B) (has : Disjoint A S) (hbs : Disjoint B S)
    (hst : DSep G S T ∅) (hat : DSep (under G T) A T S)
    (hbt : DSep (bar G T) B T (A ∪ S)) (z : ∀ i, V i) :
    pr M T ((A ∪ S) ∪ B) ∅ z = pr M ∅ (A ∪ S) T z * avg M T (A ∪ S) B z := by
  let U := ancestors G T \ T
  have htu : Disjoint T U := disjoint_sdiff
  have hsub : (under G T).Sub G := fun _ => sdiff_subset
  have hp : ∀ i ∈ T ∪ U, G i ⊆ U := by
    unfold U
    rw [union_sdiff_of_subset (anc_self G T)]
    exact strict_parents hG ht
  obtain ⟨hua,ha⟩ := anc_given (anc_disjoint hst.symm) has hat.symm
  obtain ⟨hus,hs⟩ := anc_given (disjoint_empty_right _) (disjoint_empty_right _)
    (sep_sub hsub hst.symm)
  rw [union_empty] at hs
  have hi : CI M U (A ∪ S) T := by
    apply ci_join
    · rw [union_comm S T]
      exact obs_drop M dc hG hua (disjoint_union_right.mpr ⟨htu.symm,hus⟩)
        (disjoint_union_right.mpr ⟨hta.symm,has⟩) ha
    exact obs_drop M dc hG hus htu.symm hts.symm hs
  exact ancestor_weight M dc hG (disjoint_union_right.mpr ⟨hta,hts⟩) htb
    (disjoint_union_left.mpr ⟨hab,hbs.symm⟩) htu (disjoint_union_right.mpr ⟨hua,hus⟩)
    hp hi hbt.symm z

end ExtendedWeights

section EffectSteps

variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
    {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    {R : Fin 4 → Finset (Fin n)}
include dc hG

-- Both versions of the split give the same weight on the original A,B.
lemma bound_weight (hr : Binding R t y) {S : Finset (Fin n)} (hs : S ⊆ R 2)
    (hw :
      (DSep G S (R 0) ∅ ∧
        ((¬ ∃ i ∈ R 2 \ S, i ∈ ancestors G S) ∧
         (¬ ∃ i ∈ R 2 \ S, i ∈ ancestors G (R 0))) ∧
        DSep (under G (R 0)) (R 2 \ S) (R 0) S ∧
        DSep (under (bar G (R 0)) (R 2 \ S)) (R 3) (R 2 \ S) (R 0 ∪ S) ∧
        DSep (bar G ((R 2 \ S) ∪ R 0)) (R 3) (R 0) ((R 2 \ S) ∪ S) ∧
        DSep (under G (R 2 \ S)) (R 3) (R 2 \ S) (R 0 ∪ S)) ∨
      (DSep G S (R 0) ∅ ∧ DSep (under G (R 0)) (R 2 \ S) (R 0) S ∧
        DSep (bar G (R 0)) (R 3) (R 0) ((R 2 \ S) ∪ S))) :
    ∀ z, pr M (R 0) (R 2 ∪ R 3) ∅ z =
      pr M ∅ (R 2) (R 0) z * avg M (R 0) (R 2) (R 3) z := by
  have d := (split_bind (i := 0) hr hs).disjoint
  rcases hw with ⟨hst,hna,hat,hba,hbt,hba'⟩ | ⟨hst,hat,hbt⟩
  · intro z
    have e := split_weight M dc hG (T := R 0) (A := R 2 \ S) (B := R 3) (S := S)
      (d 0 2 (by decide)) (d 0 3 (by decide)) (d 0 4 (by decide))
      (d 2 3 (by decide)) (d 2 4 (by decide)) (d 3 4 (by decide))
      hst (disjoint_left.mpr fun i hi he => hna.1 ⟨i,hi,he⟩)
      (disjoint_left.mpr fun i hi he => hna.2 ⟨i,hi,he⟩) hat hba hbt hba' z
    rwa [union_comm (R 2 \ S) S, union_sdiff_of_subset hs] at e
  · intro z
    have e := split_ancestor_weight M dc hG (A := R 2 \ S) (B := R 3) (S := S)
      hr.treatment (d 0 2 (by decide)) (d 0 3 (by decide)) (d 0 4 (by decide))
      (d 2 3 (by decide)) (d 2 4 (by decide)) (d 3 4 (by decide)) hst hat hbt z
    rwa [union_comm (R 2 \ S) S, union_sdiff_of_subset hs] at e

end EffectSteps

section Balance
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) {X S K T Y A B E : Finset ι}
  (dc : DoCalculus ι V) (hG : Acyclic G)

-- Keep the remaining A in the conditioning set until all of B has
-- been restored. For fixed values of T and its copy, the weight as a
-- function of S is proportional to the observational law of S given A,B,T.
def Balanced (T A S B : Finset ι) : Prop :=
  ∀ x q : ∀ i, V i, ∃ r : ℝ, ∀ z ∈ off S x,
    pr M ∅ (S ∪ A) T z * pr M ∅ B (T ∪ (S ∪ A)) (resetT T z q) =
      pr M ∅ S (A ∪ (B ∪ T)) z * r

lemma balance_empty (hsa : Disjoint S A) (hst : Disjoint S T) :
    Balanced M T A S ∅ := by
  intro x q
  refine ⟨pr M ∅ A T x, fun z hz => ?_⟩
  rw [pr_empty, mul_one, empty_union, union_comm S A, ← pr_chain M ∅ A S,
    pr_const M (disjoint_empty_right _) hsa hst hz, mul_comm]

include dc hG in
lemma balance_step (het : Disjoint E T) (hea : Disjoint E A)
    (hes : Disjoint E S) (heb : Disjoint E B)
    (hst : Disjoint S T) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hat : Disjoint A T) (hbt : Disjoint B T)
    (h : Balanced M T A S B)
    (he : DSep G E T (A ∪ (B ∪ S)) ∨ DSep G E S (A ∪ (B ∪ T))) :
    Balanced M T A S (E ∪ B) := by
  intro x q
  obtain ⟨r, hr⟩ := h x q
  have hs := disjoint_union_right.mpr ⟨hsa,disjoint_union_right.mpr ⟨hsb,hst⟩⟩
  have hk : A ∪ ((E ∪ B) ∪ T) = E ∪ (A ∪ (B ∪ T)) := by ac_rfl
  rcases he with he | he
  · -- E ignores the treatment copy. Bayes' rule updates the law of S.
    refine ⟨pr M ∅ E (A ∪ (B ∪ T)) x * r, fun z hz => ?_⟩
    have e : pr M ∅ E (B ∪ (T ∪ (S ∪ A))) (resetT T z q) =
        pr M ∅ E (S ∪ (A ∪ (B ∪ T))) z := by
      rw [show B ∪ (T ∪ (S ∪ A)) = T ∪ (A ∪ (B ∪ S)) by ac_rfl,
        show S ∪ (A ∪ (B ∪ T)) = T ∪ (A ∪ (B ∪ S)) by ac_rfl]
      exact stable M dc hG het
        (disjoint_union_right.mpr ⟨hea, disjoint_union_right.mpr ⟨heb,hes⟩⟩)
        (disjoint_union_right.mpr ⟨hat.symm, disjoint_union_right.mpr ⟨hbt.symm,hst.symm⟩⟩)
        he.symm (reset_mem T z q)
    rw [hk, union_comm E B, ← pr_chain M ∅ B E, e, ← mul_assoc, hr z hz,
      mul_right_comm, bayes, pr_const M (disjoint_empty_right _) hes.symm hs hz]
    ring
  · -- E ignores S, so only the proportionality constant changes.
    have e : CI M E S (A ∪ (B ∪ T)) := obs_drop M dc hG hes
      (disjoint_union_right.mpr ⟨hea, disjoint_union_right.mpr ⟨heb,het⟩⟩) hs he
    refine ⟨r * pr M ∅ E (A ∪ (B ∪ T)) (resetT T x q), fun z hz => ?_⟩
    rw [hk, union_comm E B, ← pr_chain M ∅ B E,
      show B ∪ (T ∪ (S ∪ A)) = S ∪ (A ∪ (B ∪ T)) by ac_rfl,
      e _, ci_sym M e z, pr_const M (disjoint_empty_right _) hes.symm hs (reset_off hz T q),
      ← mul_assoc, hr z hz, mul_assoc]

-- Sum the proportionality constants over the treatment copy and use
-- the final independence of S and A to drop A from the conditional.
lemma balanced_avg (h : Balanced M T A S B) (ha : CI M S A (B ∪ T))
    (x : ∀ i, V i) :
    ∃ r : ℝ, ∀ z ∈ off S x, pr M ∅ (S ∪ A) T z * avg M T (S ∪ A) B z =
      pr M ∅ S (B ∪ T) z * r := by
  let f (q : ∀ i, V i) := Classical.choose (h x q)
  refine ⟨∑ q ∈ off T x, f q * pr M ∅ T ∅ q, fun z hz => ?_⟩
  rw [avg_reset M T (S ∪ A) B z x, mul_sum, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [← mul_assoc, Classical.choose_spec (h x q) z hz, ha z, mul_assoc]

-- Marginalize S from the joint law of S and E, then average Y over E.
lemma total_pair (hsx : Disjoint S X) (hsy : Disjoint S Y)
    (hsk : Disjoint S K) (hes : Disjoint E S) (hex : Disjoint E X)
    (hey : Disjoint E Y) (hek : Disjoint E K) (x : ∀ i, V i) :
    (∑ z ∈ off (S ∪ E) x, pr M X S K z * pr M X E (S ∪ K) z *
      pr M X Y (E ∪ K) z) = pr M X Y K x := by
  simp only [pr_chain]
  rw [union_comm S E, sum_off_union hes, pr_total M hex hey hek x]
  refine sum_congr rfl fun q _ => ?_
  rw [← pr_marg M hsx hes.symm hsk q, sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [union_comm E S, pr_const M hsx hsy (disjoint_union_right.mpr ⟨hes.symm,hsk⟩) hz]

-- Under the two displayed law equalities, S and E together have the
-- conditional distribution needed to integrate E out of the outcome.
lemma integrate_pair (hsy : Disjoint S Y)
    (hsa : Disjoint S A) (hsb : Disjoint S B) (hsx : Disjoint S X) (hsk : Disjoint S K)
    (het : Disjoint E T) (hey : Disjoint E Y) (hea : Disjoint E A)
    (hes : Disjoint E S) (heb : Disjoint E B) (hex : Disjoint E X) (hek : Disjoint E K)
    (h : Balanced M T A S B) (ha : CI M S A (B ∪ T))
    (hs : ∀ z, pr M ∅ S (B ∪ T) z = pr M X S (B ∪ K) z)
    (he : ∀ z, avg M T (S ∪ A) (E ∪ B) z =
      pr M X E (S ∪ (B ∪ K)) z * avg M T (S ∪ A) B z)
    (x : ∀ i, V i) :
    value M X T Y (S ∪ A) (E ∪ B) K x = value M X T Y (S ∪ A) B K x := by
  have ds := disjoint_union_right.mpr ⟨hsa,hsb⟩
  have de := disjoint_union_right.mpr ⟨hea,heb⟩
  have dk := disjoint_union_right.mpr ⟨hsb,hsk⟩
  unfold value
  rw [show (S ∪ A) ∪ (E ∪ B) = (A ∪ B) ∪ (S ∪ E) by ac_rfl,
    show (S ∪ A) ∪ B = (A ∪ B) ∪ S by ac_rfl,
    sum_off_union (disjoint_union_right.mpr ⟨ds.symm,de.symm⟩), sum_off_union ds.symm]
  refine sum_congr rfl fun q _ => ?_
  obtain ⟨r,hr⟩ := balanced_avg M h ha q
  trans pr M X Y (B ∪ K) q * r
  · rw [← total_pair M hsx hsy dk hes hex hey (disjoint_union_right.mpr ⟨heb,hek⟩) q,
      sum_mul, sum_off_union hes.symm, sum_off_union hes.symm]
    refine sum_congr rfl fun u hu => sum_congr rfl fun z hz => ?_
    have dea := disjoint_union_right.mpr ⟨hes,hea⟩
    rw [he, union_assoc E B K, pr_const M (disjoint_empty_right _) dea het hz,
      avg_const M het dea heb hz, pr_const M hex hes (disjoint_union_right.mpr ⟨heb,hek⟩) hz,
      ← hs u, mul_right_comm _ _ r, mul_right_comm (pr M ∅ S _ u) _ r, ← hr u hu]
    ring
  · conv_lhs => rw [← one_mul (pr M X Y (B ∪ K) q), ← pr_norm M hsx dk q]
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun z hz => ?_
    rw [pr_const M hsx hsy dk hz, mul_left_comm (pr M ∅ (S ∪ A) T z),
      hr z hz, hs z]
    ring

end Balance

-- The two removal criteria use the same order condition on the rest of B.
def orderRule : Crit 7 :=
  .or (.dsep ⟨[], []⟩ [6] [0] [2, 3, 5]) (.dsep ⟨[], []⟩ [6] [5] [2, 3, 0])

section Part
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
    {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    {Q : Fin 6 → Finset (Fin n)}
include dc hG

lemma balance_order (hq : Binding Q t y) (h : Emptied orderRule 1 n G Q) :
    Balanced M (Q 0) (Q 2) (Q 5) (Q 3) := by
  induction h with
  | done R h =>
    change R 3 = ∅ at h
    rw [h]
    exact balance_empty M (hq.disjoint 5 2 (by decide)) (hq.disjoint 5 0 (by decide))
  | step R v hv he _ ih =>
    simp only [orderRule, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at he
    have hw := removed_disj hq hv
    have hr := rem_bind hq hv
    have d := hr.disjoint
    have e := balance_step M dc hG (hw 0) (hw 2) (hw 5) (hw 3)
      (d 5 0 (by decide)) (d 5 2 (by decide)) (d 5 3 (by decide))
      (d 2 0 (by decide)) (d 3 0 (by decide)) (ih hr) he
    have hu := restore hv
    change {v} ∪ remove R 1 v 3 = R 3 at hu
    rw [hu] at e
    exact e

-- In Q the variable being removed is role 4, and role 5 is the part of A
-- used to integrate it. The two extra exchanges are needed only under do(T).
lemma part_value (hq : Binding Q t y) (ho : Emptied orderRule 1 n G Q)
    (hc : DSep G (Q 4) (Q 2 ∪ Q 0) (Q 3 ∪ Q 5))
    (hd : DSep G (Q 5) (Q 2) (Q 3 ∪ Q 0))
    {X K : Finset (Fin n)}
    (mode : (X = ∅ ∧ K = Q 0) ∨
      (X = Q 0 ∧ K = ∅ ∧ DSep (under G (Q 0)) (Q 4) (Q 0) (Q 3 ∪ Q 5) ∧
        DSep (under G (Q 0)) (Q 5) (Q 0) (Q 3)))
    (x : ∀ i, V i) :
    value M X (Q 0) (Q 1) (Q 5 ∪ Q 2) (Q 4 ∪ Q 3) K x =
    value M X (Q 0) (Q 1) (Q 5 ∪ Q 2) (Q 3) K x := by
  have d := hq.disjoint
  have d40 := d 4 0 (by decide)
  have d50 := d 5 0 (by decide)
  have d435 := disjoint_union_right.mpr ⟨d 4 3 (by decide),d 4 5 (by decide)⟩
  have d235 := disjoint_union_right.mpr ⟨d 2 3 (by decide),d 2 5 (by decide)⟩
  have d035 := disjoint_union_right.mpr ⟨d 0 3 (by decide),d 0 5 (by decide)⟩
  have ec : CI M (Q 4) (Q 2 ∪ Q 0) (Q 3 ∪ Q 5) := obs_drop M dc hG
    (disjoint_union_right.mpr ⟨d 4 2 (by decide),d40⟩) d435
    (disjoint_union_left.mpr ⟨d235,d035⟩) hc
  have ed : CI M (Q 5) (Q 2) (Q 3 ∪ Q 0) := obs_drop M dc hG (d 5 2 (by decide))
    (disjoint_union_right.mpr ⟨d 5 3 (by decide),d50⟩)
    (disjoint_union_right.mpr ⟨d 2 3 (by decide),d 2 0 (by decide)⟩) hd
  have es := ci_reduce M ec (d 2 4 (by decide)) (d 2 0 (by decide)) d235
  have disj (i) (hi : Disjoint (Q i) (Q 0)) : Disjoint (Q i) X ∧ Disjoint (Q i) K := by
    rcases mode with ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩ <;> simp [hi]
  have ex (z : ∀ i, V i) :
      pr M X (Q 4) (Q 5 ∪ (Q 3 ∪ K)) z = pr M ∅ (Q 4) (Q 3 ∪ Q 5) z := by
    rcases mode with ⟨rfl,rfl⟩ | ⟨rfl,rfl,hc',_⟩
    · rw [show Q 5 ∪ (Q 3 ∪ Q 0) = Q 0 ∪ (Q 3 ∪ Q 5) by ac_rfl, es z]
    · rw [union_empty, union_comm (Q 5) (Q 3), ← obs_do M dc hG d40 d435 d035 hc', es z]
  refine integrate_pair M (d 5 1 (by decide)) (d 5 2 (by decide)) (d 5 3 (by decide))
    (disj 5 d50).1 (disj 5 d50).2 d40 (d 4 1 (by decide)) (d 4 2 (by decide))
    (d 4 5 (by decide)) (d 4 3 (by decide)) (disj 4 d40).1 (disj 4 d40).2
    (balance_order M dc hG hq ho) ed ?_ ?_ x
  · intro z
    rcases mode with ⟨rfl,rfl⟩ | ⟨rfl,rfl,_,hd'⟩
    · rfl
    rw [union_empty, union_comm (Q 3) (Q 0)]
    exact obs_do M dc hG d50 (d 5 3 (by decide)) (d 0 3 (by decide)) hd' z
  · intro z
    rw [ex]
    unfold avg
    rw [mul_sum]
    refine sum_congr rfl fun q hq' => ?_
    rw [union_comm (Q 4) (Q 3), ← pr_chain M ∅ (Q 3) (Q 4),
      show Q 3 ∪ (Q 0 ∪ (Q 5 ∪ Q 2)) = (Q 2 ∪ Q 0) ∪ (Q 3 ∪ Q 5) by ac_rfl,
      ec q, pr_const M (disjoint_empty_right _) d40.symm d035 hq']
    ring

end Part

section Removals
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
    {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    {R : Fin 4 → Finset (Fin n)} {Q : Fin 5 → Finset (Fin n)}
    {X K : Finset (Fin n)}
include dc hG

lemma drop_B_value (hq : Binding Q t y)
    (hd : (X = ∅ ∧ K = Q 0 ∧ D 1 n G Q) ∨ (X = Q 0 ∧ K = ∅ ∧ D_1 1 n G Q))
    (x : ∀ j, V j) :
    value M X (Q 0) (Q 1) (Q 2) (Q 4 ∪ Q 3) K x =
    value M X (Q 0) (Q 1) (Q 2) (Q 3) K x := by
  have d := hq.disjoint
  have d40 := d 4 0 (by decide)
  have d41 := d 4 1 (by decide)
  have d42 := d 4 2 (by decide)
  have d43 := d 4 3 (by decide)
  have restoreA (S : Finset (Fin n)) (hs : S ⊆ Q 2) :
      isolateSet Q 0 S 5 ∪ isolateSet Q 0 S 2 = Q 2 := union_sdiff_of_subset hs
  rcases hd with ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩
  · simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, GraphCond.or, Crit.sets,
      GraphCond.someEmptied, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at h
    rcases h with h | ⟨S,hs,⟨hc,hd⟩,ho⟩
    · exact ignore_B M d40 d41 d42 d43 d40 (disjoint_empty_right _)
        (obs_drop M dc hG d41.symm (disjoint_union_right.mpr ⟨d 1 3 (by decide),d 1 0 (by decide)⟩)
          (disjoint_union_right.mpr ⟨d43,d40⟩) h) x
    · have e := part_value M dc hG (split_bind (i := 0) hq hs) ho hc hd
        (X := ∅) (K := Q 0) (.inl ⟨rfl,rfl⟩) x
      rw [restoreA S hs] at e
      exact e
  · simp only [D_1, Matrix.cons_val_one, Matrix.cons_val_zero, GraphCond.or, Crit.sets,
      GraphCond.someEmptied, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at h
    rcases h with h | ⟨S,hs,⟨hc,hd,he,hs'⟩,ho⟩
    · refine ignore_B M d40 d41 d42 d43 (disjoint_empty_right _) d40 ?_ x
      intro z
      rw [union_empty]
      exact dc.rule1 G hG M (Q 0) (Q 1) (Q 4) (Q 3) z z (fun _ _ => rfl)
        (d 0 1 (by decide)) d40.symm (d 0 3 (by decide)) d41.symm (d 1 3 (by decide))
        d43 (by rwa [union_comm])
    · have e := part_value M dc hG (split_bind (i := 0) hq hs) ho hc hd
        (X := Q 0) (K := ∅) (.inr ⟨rfl,rfl,he,hs'⟩) x
      rw [restoreA S hs] at e
      exact e

lemma remove_value (hr : Binding R t y) {i : Fin 2} {v : Fin n}
    (hv : v ∈ R i.succ.succ)
    (hd : (X = ∅ ∧ K = R 0 ∧ D i n G (isolateRole R i v)) ∨
      (X = R 0 ∧ K = ∅ ∧ D_1 i n G (isolateRole R i v)))
    (x : ∀ j, V j) :
    value M X (R 0) (R 1) (R 2) (R 3) K x =
      value M X (remove R i v 0) (remove R i v 1) (remove R i v 2) (remove R i v 3) K x := by
  have hu := restore hv
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · have hw := removed_disj hr hv
    have hs := (rem_bind hr hv).disjoint
    have hxk : Disjoint {v} X ∧ Disjoint {v} K := by
      have hv0 : Disjoint {v} (R 0) := hw 0
      rcases hd with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩
      · exact ⟨disjoint_empty_right _,hv0⟩
      · exact ⟨hv0,disjoint_empty_right _⟩
    have h := hd.imp (fun a => a.2.2) (fun a => a.2.2)
    simp only [D, D_1, Matrix.cons_val_zero, or_self, GraphCond.or, Crit.sets, Crit.HoldsSets, Mut.graphSets,
      roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at h
    have e := remove_A M dc hG (hw 0) (hw 1) (hw 2) (hw 3) (hs 2 0 (by decide))
      hxk.1 hxk.2 (h.imp (fun h' => obs_drop M dc hG (hw 3).symm
        (disjoint_union_right.mpr ⟨hs 3 0 (by decide), hs 3 2 (by decide)⟩)
        (disjoint_union_right.mpr ⟨hw 0,hw 2⟩) h') id) x
    change {v} ∪ remove R 0 v 2 = R 2 at hu
    rw [hu] at e
    exact e
  · have ht : isolateRole R 1 v 0 = R 0 := rfl
    rw [← ht] at hd
    have e := drop_B_value M dc hG (iso_bind hr hv) (X := X) (K := K) hd x
    change isolateRole R 1 v 4 ∪ isolateRole R 1 v 3 = R 3 at hu
    rw [hu] at e
    exact e

end Removals

section Identification
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) {X K T Y A B : Finset ι}
  (dc : DoCalculus ι V) (hG : Acyclic G)

lemma no_B (h : ¬ ∃ i ∈ B, i ∈ ancestors G B) : B = ∅ := by
  exact eq_empty_iff_forall_notMem.mpr fun i hi => h ⟨i,hi,anc_self G B hi⟩

lemma empty_value (hat : Disjoint A T) (hay : Disjoint A Y)
    (hax : Disjoint A X) (hak : Disjoint A K) (x : ∀ i, V i) :
    value M X T Y A ∅ K x = pr M X Y K x := by
  simp only [value, union_empty, empty_union, avg_empty, mul_one]
  conv_rhs => rw [← one_mul (pr M X Y K x), ← pr_norm M (disjoint_empty_right _) hat x]
  rw [sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [pr_const M hax hay hak hz]

-- Once the weights agree with the joint law under do(T), sum out
-- A and use total probability over B in the same interventional law.
lemma weight_value (hat : Disjoint A T) (hay : Disjoint A Y)
    (hab : Disjoint A B) (hbt : Disjoint B T) (hby : Disjoint B Y)
    (hw : ∀ z, pr M T (A ∪ B) ∅ z = pr M ∅ A T z * avg M T A B z)
    (x : ∀ i, V i) : value M T T Y A B ∅ x = pr M T Y ∅ x := by
  unfold value
  rw [union_comm A B, sum_off_union hab.symm,
    pr_total M hbt hby (disjoint_empty_right _) x, union_empty]
  refine sum_congr rfl fun q _ => ?_
  rw [← pr_marg M hat hab (disjoint_empty_right _) q, sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [hw, pr_const M hat hay hab hz]
  ring

include dc hG in
lemma simple_value (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hb : DSep (bar G T) T B ∅)
    (h : DSep G A T ∅ ∨ DSep G A B T) (x : ∀ i, V i) :
    value M T T Y A B ∅ x = pr M T Y ∅ x := by
  rcases h with ha | ha
  · have sub : (bar G (A ∪ T)).Sub (bar G T) := by
      intro i
      by_cases ht : i ∈ T <;> by_cases hx : i ∈ A <;> simp [bar,ht,hx]
    exact weight_value M hta.symm hya.symm hab htb.symm hyb.symm
      (independent_weight M dc hG hta htb ha.symm (sep_sub sub hb)) x
  · have hi : CI M B A (T ∪ ∅) := by
      rw [union_empty]
      exact obs_drop M dc hG hab.symm htb.symm hta.symm ha.symm
    have e := remove_A M dc hG hta.symm hya.symm (disjoint_empty_right _) hab
      (disjoint_empty_left _) hta.symm (disjoint_empty_right _) (.inl hi) x
    rw [union_empty] at e
    rw [e]
    refine weight_value M (disjoint_empty_left _) (disjoint_empty_left _)
      (disjoint_empty_left _) htb.symm hyb.symm ?_ x
    intro z
    rw [empty_union, pr_empty, one_mul, do_drop M dc hG htb.symm hb.symm,
      pr_total M (disjoint_empty_right T) htb (disjoint_empty_right _), avg, union_empty]
    exact sum_congr rfl fun _ _ => mul_comm _ _

include dc hG in
lemma exchange_value (hty : Disjoint T Y) (htb : Disjoint T B) (hyb : Disjoint Y B)
    (h : DSep (under G T) T Y B) (A : Finset ι) (x : ∀ i, V i) :
    value M ∅ T Y A B T x = value M T T Y A B ∅ x := by
  unfold value
  rw [union_empty, union_comm B T]
  refine sum_congr rfl fun z _ => ?_
  rw [obs_do M dc hG hty.symm hyb htb h.symm]

end Identification

section Outcome
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
    {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    {R : Fin 4 → Finset (Fin n)}
include dc hG

lemma split_effect (hr : Binding R t y) {S : Finset (Fin n)} (hs : S ⊆ R 2)
    (hw : W_1_1.HoldsSets G (isolateSet R 0 S) ∨ W_1_2.HoldsSets G (isolateSet R 0 S))
    (x : ∀ i, V i) :
    value M (R 0) (R 0) (R 1) (R 2) (R 3) ∅ x = pr M (R 0) (R 1) ∅ x := by
  simp only [W_1_1, W_1_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  have d := hr.disjoint
  exact weight_value M (d 2 0 (by decide)) (d 2 1 (by decide)) (d 2 3 (by decide))
    (d 3 0 (by decide)) (d 3 1 (by decide)) (bound_weight M dc hG hr hs hw) x

-- The treatment in the outcome factor has already been exchanged.
-- No separation involving the original B is needed after pruning.
lemma outcome_effect (hr : Binding R t y) (hc : H_1 n G R) (x : ∀ i, V i) :
    value M (R 0) (R 0) (R 1) (R 2) (R 3) ∅ x = M.effect t y x := by
  unfold H_1 at hc
  induction hc with
  | base R hc =>
    rw [M.effect_eq_cond hG, ← hr.treatment, ← hr.outcome]
    change _ = pr M (R 0) (R 1) ∅ x
    have d := hr.disjoint
    rcases hc with hc | ⟨S,hs,hw,_⟩ | ⟨S,hs,hw,_⟩
    · simp only [Crit.sets, C_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hc
      rcases hc with h | ⟨hb,ha⟩
      · rw [no_B h]
        exact empty_value M (d 2 0 (by decide)) (d 2 1 (by decide)) (d 2 0 (by decide))
          (disjoint_empty_right _) x
      · exact simple_value M dc hG (d 0 2 (by decide)) (d 0 3 (by decide))
          (d 1 2 (by decide)) (d 1 3 (by decide)) (d 2 3 (by decide)) hb ha x
    · exact split_effect M dc hG hr hs (.inl hw) x
    · exact split_effect M dc hG hr hs (.inr hw) x
  | step R i v hv hd _ ih =>
    have hr' := rem_bind hr hv
    have ht := hr.treatment.trans hr'.treatment.symm
    rw [remove_value M dc hG hr hv (.inr ⟨rfl,rfl,hd⟩) x, ht]
    exact ih hr'

end Outcome

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hr hc card M x
  unfold H at hc
  induction hc with
  | base R hc =>
    rw [eval_value]
    have d := hr.disjoint
    rcases hc with hc | ⟨hw,hc⟩
    · simp only [Crit.sets, C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hc
      rw [no_B hc.1, empty_value M (d 2 0 (by decide)) (d 2 1 (by decide))
        (disjoint_empty_right _) (d 2 0 (by decide)), M.effect_eq_cond hG,
        ← hr.treatment, ← hr.outcome]
      simpa only [pr, union_empty] using obs_do M (dc n card) hG (d 1 0 (by decide))
        (disjoint_empty_right _) (disjoint_empty_right _) hc.2.symm x
    · simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty] at hw
      rw [regroup_same] at hc
      rw [exchange_value M (dc n card) hG (d 0 1 (by decide)) (d 0 3 (by decide))
        (d 1 3 (by decide)) hw]
      exact outcome_effect M (dc n card) hG hr hc x
  | step R i v hv hd _ ih =>
    have hr' := rem_bind hr hv
    have ht := hr.treatment.trans hr'.treatment.symm
    rw [eval_value, remove_value M (dc n card) hG hr hv (.inl ⟨rfl,rfl,hd⟩) x, ht,
      ← eval_value]
    exact ih hr'


end Earlier25

section GraphFacts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G H : Graph ι} {X Y Z A : Finset ι} {t a y : ι}

/- An increasing sequence of sets obtained by iteration has stabilized
   after as many steps as there are vertices. -/
theorem closed_iter (f : Finset ι → Finset ι) (hf : ∀ S, S ⊆ f S)
    (S : Finset ι) :
    f (f^[Fintype.card ι] S) ⊆ f^[Fintype.card ι] S := by
  have grow (n : ℕ) (h : ¬ f (f^[n] S) ⊆ f^[n] S) :
      n < (f (f^[n] S)).card := by
    have hlt := Finset.card_lt_card (Finset.ssubset_def.mpr ⟨hf _, h⟩)
    induction n with
    | zero => exact lt_of_le_of_lt (Nat.zero_le _) hlt
    | succ n ih =>
      have hn : ¬ f (f^[n] S) ⊆ f^[n] S := by
        intro he
        have eq := Finset.Subset.antisymm he (hf _)
        rw [Function.iterate_succ_apply', eq] at h
        exact h he
      have ih' := ih hn (Finset.card_lt_card (Finset.ssubset_def.mpr ⟨hf _, hn⟩))
      rw [Function.iterate_succ_apply'] at hlt ⊢
      exact lt_of_le_of_lt ih' hlt
  intro i hi
  by_contra hn
  exact (Finset.card_le_univ _).not_gt (grow (Fintype.card ι) (fun e => hn (e hi)))

omit [Fintype ι] [DecidableEq ι] in
theorem start_iter (f : Finset ι → Finset ι) (hf : ∀ S, S ⊆ f S)
    (S : Finset ι) (n : ℕ) : S ⊆ f^[n] S := by
  induction n with
  | zero => exact Finset.Subset.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Finset.Subset.trans ih (hf _)

theorem anc_start (G : Graph ι) (X : Finset ι) : X ⊆ ancestors G X :=
  start_iter _ (fun _ => Finset.subset_union_left) _ _

theorem anc_parent {i j : ι} (hi : i ∈ ancestors G X) (hj : j ∈ G i) :
    j ∈ ancestors G X := by
  apply closed_iter (addParents G) (fun _ => Finset.subset_union_left) X
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

theorem anc_ind (P : ι → Prop) (init : ∀ i ∈ X, P i)
    (step : ∀ i j, P i → j ∈ G i → P j) : ∀ i ∈ ancestors G X, P i := by
  unfold ancestors
  generalize Fintype.card ι = n
  induction n with
  | zero => exact init
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with h | h
    · exact ih j h
    · obtain ⟨i, hi, hij⟩ := (mem_filter.mp h).2
      exact step i j (ih i hi) hij

def reached (G : Graph ι) (A Z S : Finset ι) :=
  (addNeighbours G A Z)^[Fintype.card ι] S

theorem reach_start (G : Graph ι) (A Z S : Finset ι) :
    S ⊆ reached G A Z S :=
  start_iter _ (fun _ => Finset.subset_union_left) _ _

theorem reach_next {S : Finset ι} {i j : ι} (hi : i ∈ reached G A Z S)
    (hj : j ∉ Z) (hadj : moralAdj G A i j) : j ∈ reached G A Z S := by
  apply closed_iter (addNeighbours G A Z) (fun _ => Finset.subset_union_left) S
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hj, i, hi, hadj⟩)

theorem reach_ind {S : Finset ι} (P : ι → Prop) (init : ∀ i ∈ S, P i)
    (step : ∀ i j, P i → j ∉ Z → moralAdj G A i j → P j) :
    ∀ i ∈ reached G A Z S, P i := by
  unfold reached
  generalize Fintype.card ι = n
  induction n with
  | zero => exact init
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with h | h
    · exact ih j h
    · obtain ⟨hn, i, hi, hij⟩ := (mem_filter.mp h).2
      exact step i j (ih i hi) hn hij

theorem sep_sub_dir (sub : G.Sub H) (h : DSepDir H X Y Z) :
    DSepDir G X Y Z := by
  let S := X ∪ Y ∪ Z
  have ha : ancestors G S ⊆ ancestors H S :=
    anc_ind (fun i => i ∈ ancestors H S) (fun _ hi => anc_start H S hi)
      (fun i _ hi hj => anc_parent hi (sub i hj))
  apply Finset.disjoint_of_subset_left _ h
  apply reach_ind (fun i => i ∈ reached H (ancestors H S) Z (X \ Z))
    (fun _ hi => reach_start _ _ _ _ hi)
  rintro i j hi hj ⟨hiA, hjA, e⟩
  refine reach_next hi hj ⟨ha hiA, ha hjA, ?_⟩
  rcases e with e | e | ⟨c, hc, h1, h2⟩
  · exact Or.inl (sub i e)
  · exact Or.inr (Or.inl (sub j e))
  · exact Or.inr (Or.inr ⟨c, ha hc, sub c h1, sub c h2⟩)

theorem sep_sub (sub : G.Sub H) (h : DSep H X Y Z) : DSep G X Y Z :=
  ⟨sep_sub_dir sub h.1, sep_sub_dir sub h.2⟩

/- An ancestor of t can still be reached from t by following parents
   when the outgoing edges of t have been cut. -/
theorem no_anc_under (h : DSep (under G {t}) {t} {a} ∅) :
    a ∉ ancestors G {t} := by
  let H := under G {t}
  let A := ancestors H ({t} ∪ {a} ∪ ∅)
  let R := reached H A ∅ ({t} \ ∅)
  have ht : t ∈ A ∧ t ∈ R :=
    ⟨anc_start _ _ (by simp), reach_start _ _ _ _ (by simp)⟩
  have all : ∀ i ∈ ancestors G {t}, i ∈ A ∧ i ∈ R := by
    refine anc_ind (fun i => i ∈ A ∧ i ∈ R) (by simpa using ht) ?_
    intro i j hi hj
    by_cases eq : j = t
    · exact eq.symm ▸ ht
    have e : j ∈ H i := mem_sdiff.mpr ⟨hj, by simpa using eq⟩
    have hjA := anc_parent hi.1 e
    exact ⟨hjA, reach_next hi.2 (notMem_empty _) ⟨hi.1, hjA, Or.inl e⟩⟩
  intro ha
  exact Finset.disjoint_left.mp h.1 (all a ha).2 (by simp)

/- In the ancestral moral graph for rule 3, t is isolated. The other
   intervention vertices X are also roots, so conditioning on X creates
   no new adjacency at t. -/
theorem sep_nonanc (h : t ∉ ancestors (bar G X) {y}) :
    DSep (bar (bar G X) {t}) {y} {t} X := by
  let H := bar (bar G X) {t}
  let A := ancestors H ({y} ∪ {t} ∪ X)
  have hy : y ≠ t := by
    rintro rfl
    exact h (anc_start _ _ (by simp))
  have roots (i : ι) (hi : i = t ∨ i ∈ X) : H i = ∅ := by
    rcases hi with rfl | hi
    · simp [H, bar]
    · simp [H, bar, hi]
  have sub (i : ι) : H i ⊆ bar G X i := by
    by_cases ht : i = t
    · rw [roots i (Or.inl ht)]
      exact empty_subset _
    · simp [H, bar, ht]
  have cover : ∀ i ∈ A, (i = t ∨ i ∈ X) ∨ i ∈ ancestors (bar G X) {y} := by
    refine anc_ind (fun i => (i = t ∨ i ∈ X) ∨ i ∈ ancestors (bar G X) {y}) ?_ ?_
    · intro i hi
      simp only [mem_union, mem_singleton] at hi
      rcases hi with (rfl | ht) | hx
      · exact Or.inr (anc_start _ _ (by simp))
      · exact Or.inl (Or.inl ht)
      · exact Or.inl (Or.inr hx)
    · intro i j hi hj
      rcases hi with hi | hi
      · rw [roots i hi] at hj
        exact False.elim (notMem_empty _ hj)
      · exact Or.inr (anc_parent hi (sub i hj))
  have noChild (i : ι) (hi : i ∈ A) : t ∉ H i := by
    rcases cover i hi with hi | hi
    · rw [roots i hi]
      exact notMem_empty _
    · exact fun ht => h (anc_parent hi (sub i ht))
  have noParent : H t = ∅ := roots t (Or.inl rfl)
  have iso (j : ι) : ¬ moralAdj H A t j := by
    rintro ⟨_, hj, e | e | ⟨c, hc, he, _⟩⟩
    · rw [noParent] at e
      exact notMem_empty _ e
    · exact noChild _ hj e
    · exact noChild _ hc he
  constructor
  · apply Finset.disjoint_left.mpr
    intro i hi hit
    have e := mem_singleton.mp (mem_sdiff.mp hit).1
    have away : ∀ j ∈ reached H A X ({y} \ X), j ≠ t := by
      refine reach_ind (fun j => j ≠ t) ?_ ?_
      · intro j hj
        exact (mem_singleton.mp (mem_sdiff.mp hj).1).symm ▸ hy
      · rintro j k _ _ ⟨hj, hk, edge⟩ rfl
        apply iso j
        refine ⟨hk, hj, ?_⟩
        rcases edge with e | e | ⟨c, hc, h1, h2⟩
        · exact Or.inr (Or.inl e)
        · exact Or.inl e
        · exact Or.inr (Or.inr ⟨c, hc, h2, h1⟩)
    exact away i hi e
  · unfold DSepDir
    rw [union_comm ({t} : Finset ι) {y}]
    apply Finset.disjoint_left.mpr
    intro i hi hiy
    have onlyT : ∀ j ∈ reached H A X ({t} \ X), j = t := by
      refine reach_ind (fun j => j = t) (fun _ hj => mem_singleton.mp (mem_sdiff.mp hj).1) ?_
      rintro j k rfl _ he
      exact False.elim (iso k he)
    exact hy ((mem_singleton.mp (mem_sdiff.mp hiy).1).symm.trans (onlyT i hi))

end GraphFacts

open Earlier24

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
    (dc : DoCalculus ι V) (hG : Acyclic G)
    (hs : DSep G A T ∅ ∨ DSep G T B A) (x : ∀ j, V j) :
    avg M T A B x = pr M ∅ B A x := by
  unfold avg
  rcases hs with hs | hs
  · rw [pr_total M (disjoint_empty_right T) htb hta]
    refine sum_congr rfl fun z _ => ?_
    have e := obs_drop M dc hG hta (disjoint_empty_right _) (disjoint_empty_right _) hs.symm z
    simp only [union_empty] at e
    rw [e]
    ring
  · have he (z) (hz : z ∈ off T x) : pr M ∅ B (T ∪ A) z = pr M ∅ B A x := by
      rw [obs_drop M dc hG htb.symm hab.symm hta hs.symm]
      exact pr_const M (disjoint_empty_right _) htb hta hz
    calc
      _ = ∑ z ∈ off T x, pr M ∅ B A x * pr M ∅ T ∅ z := by
        exact sum_congr rfl fun z hz => by rw [he z hz]
      _ = _ := by rw [← mul_sum, pr_norm M (disjoint_empty_right T) (disjoint_empty_right T), mul_one]

lemma value_adjust (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (dc : DoCalculus ι V) (hG : Acyclic G)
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
  · simp only [average_eq M hta htb hab dc hG hs, mul_comm (pr M ∅ Y _ _)]
    rw [union_comm A B]
    exact (pr_total M (disjoint_empty_right _) hyb.symm hab.symm q).symm
  · have ey (z) (hz : z ∈ off B q) : pr M ∅ Y (A ∪ B) z = pr M ∅ Y A q := by
      rw [union_comm A B, obs_drop M dc hG hyb hya hab.symm hs.symm]
      exact pr_const M (disjoint_empty_right _) hyb.symm hab.symm hz
    trans pr M ∅ Y A q * ∑ z ∈ off B q, avg M T A B z
    · rw [mul_sum]
      exact sum_congr rfl fun z hz => by rw [ey z hz]
    have norm : ∑ z ∈ off B q, avg M T A B z = 1 := by
      simpa only [union_empty, avg_empty] using
        avg_marg M htb.symm hab.symm (disjoint_empty_right B) q
    rw [norm, mul_one]

lemma inactive_sets {t y : ι} (hty : Disjoint ({t} : Finset ι) {y})
    (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (dc : DoCalculus ι V) (hG : Acyclic G) (hn : t ∉ ancestors G {y})
    (hs : DSep G A {t} ∅ ∨ (DSep G A {y} ∅ ∧
      (DSep G {t} B A ∨ DSep G B {y} A))) (x : ∀ j, V j) :
    value M {t} {y} A B x = M.effect t y x := by
  have hs' : (DSep G A {t} ∅ ∨ DSep G {t} B A) ∨ DSep G B {y} A := by
    rcases hs with h | ⟨_, h | h⟩
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr h
  rw [value_adjust M hta htb hya hyb hab dc hG hs', M.effect_eq_cond hG]
  have sep : DSep (bar G {t}) {y} {t} ∅ := by
    have h := sep_nonanc (G := G) (t := t) (y := y) (X := ∅) (by simpa only [bar_empty] using hn)
    rw [bar_empty] at h
    exact h
  change _ = pr M {t} {y} ∅ x
  rw [do_drop M dc hG hty.symm sep]
  have hav := Earlier14.average M dc hG hta hya (disjoint_empty_right _)
    (disjoint_empty_right _) (disjoint_empty_right A)
    (hs.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.1.symm)) x
  simpa only [union_empty, pr, Model.doJoint_empty] using hav

lemma response_sets {t y : ι} (hty : Disjoint ({t} : Finset ι) {y})
    (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (dc : DoCalculus ι V) (hG : Acyclic G)
    (hs : DSep G {t} {y} (A ∪ B))
    (ht : DSep (under G {t}) {t} A ∅)
    (ha : DSep (under G A) A {y} {t}) (x : ∀ j, V j) :
    ∑ z ∈ off B x, pr M ∅ {y} (A ∪ B) z * avg M {t} A B z = pr M A {y} ∅ x := by
  unfold avg
  simp only [mul_sum]
  have hconst (z q : ∀ j, V j) (hq : q ∈ off {t} z) :
      pr M ∅ {y} (A ∪ B) z = pr M ∅ {y} (A ∪ B) q :=
    (pr_const M (disjoint_empty_right _) hty
      (disjoint_union_right.mpr ⟨hta, htb⟩) hq).symm
  trans ∑ z ∈ off B x, ∑ q ∈ off {t} z,
    pr M ∅ {y} (A ∪ B) q * (pr M ∅ B ({t} ∪ A) q * pr M ∅ {t} ∅ q)
  · refine sum_congr rfl fun z _ => sum_congr rfl fun q hq => ?_
    rw [hconst z q hq]
  rw [← sum_off_union htb.symm, union_comm B {t}, sum_off_union htb]
  rw [pr_total M hta hty (disjoint_empty_right _)]
  refine sum_congr rfl fun q hq => ?_
  rw [union_empty, do_drop M dc hG hta (Earlier24.sep_reverse ht)]
  have ea : pr M ∅ {y} (A ∪ {t}) q = pr M A {y} {t} q :=
    obs_do M dc hG hya hty.symm hta.symm ha.symm q
  rw [← ea, pr_total M (disjoint_empty_right B) hyb.symm
    (disjoint_union_right.mpr ⟨hab.symm, htb.symm⟩)]
  rw [mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [union_comm A {t}, union_left_comm B {t} A, union_comm B A,
    obs_drop M dc hG hty.symm (disjoint_union_right.mpr ⟨hya, hyb⟩)
      (disjoint_union_right.mpr ⟨hta, htb⟩) hs.symm]
  rw [pr_const M (disjoint_empty_right B) htb.symm (disjoint_empty_right B) hz]
  ring

end
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) {T Y A B W : Finset ι}

lemma mediator_sets {t y : ι} (hty : Disjoint ({t} : Finset ι) {y})
    (hta : Disjoint {t} A) (hya : Disjoint {y} A)
    (dc : DoCalculus ι V) (hG : Acyclic G)
    (ha : DSep (under G A) A {y} {t}) (hn : t ∉ ancestors (bar G A) {y})
    (x : ∀ j, V j) : pr M {t} {y} A x = pr M A {y} ∅ x := by
  have sub : Graph.Sub (under (bar G {t}) A) (under G A) := by
    intro i j hj
    exact mem_sdiff.mpr ⟨by
      have h := (mem_sdiff.mp hj).1
      by_cases hi : i ∈ ({t} : Finset ι)
      · simp [bar, hi] at h
      · simpa [bar, hi] using h, (mem_sdiff.mp hj).2⟩
  have e := dc.rule2 G hG M {t} {y} A ∅ x x (fun _ _ => rfl)
    hty hta (by simp) hya (by simp) (by simp)
    (by simpa using Earlier24.sep_sub sub ha.symm)
  have e3 := dc.rule3 G hG M A {y} {t} ∅ x x (fun _ _ => rfl)
    hya.symm hta.symm (by simp) hty.symm (by simp) (by simp)
    (by simpa using sep_nonanc hn)
  rw [union_empty, union_comm ({t} : Finset ι) A] at e
  exact e.trans e3

lemma front_sets {t y : ι} (hty : Disjoint ({t} : Finset ι) {y})
    (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (dc : DoCalculus ι V) (hG : Acyclic G)
    (hs : DSep G {t} {y} (A ∪ B))
    (ht : DSep (under G {t}) {t} A ∅)
    (ha : DSep (under G A) A {y} {t}) (hn : t ∉ ancestors (bar G A) {y})
    (x : ∀ j, V j) : value M {t} {y} A B x = M.effect t y x := by
  rw [value, sum_off_union hab, M.effect_eq_cond hG]
  change _ = pr M {t} {y} ∅ x
  rw [pr_total M hta.symm hya.symm (disjoint_empty_right _)]
  refine sum_congr rfl fun q _ => ?_
  have ea := obs_do M dc hG hta.symm (disjoint_empty_right _) (disjoint_empty_right _) ht.symm q
  rw [union_empty] at ea
  rw [union_empty, mediator_sets M hty hta hya dc hG ha hn, ← ea]
  rw [← response_sets M hty hta htb hya hyb hab dc hG hs ht ha q, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [pr_const M (disjoint_empty_right _) hab.symm htb.symm hz]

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
    (dc : DoCalculus ι V) (hG : Acyclic G)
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
        obs_drop M dc hG hwt (disjoint_union_right.mpr ⟨hwa, hwb⟩)
          (disjoint_union_right.mpr ⟨hta, htb⟩) h.symm,
        pr_const M (disjoint_empty_right T) hwt.symm
          (disjoint_union_right.mpr ⟨hta, htb⟩) hq]
      ring
    rw [e, mul_left_comm]
  · exact ignored_B48 M hwt hwy hwa hwb
      (obs_drop M dc hG hwy.symm (disjoint_union_right.mpr ⟨hya, hyb⟩)
        (disjoint_union_right.mpr ⟨hwa, hwb⟩) h) x

lemma move48 (hwt : Disjoint W T) (hwa : Disjoint W A) (hta : Disjoint T A)
    (dc : DoCalculus ι V) (hG : Acyclic G)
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
      stable M dc hG hwt hwa hta h hq, mul_assoc]
  rw [e, union_comm W A, ← pr_chain M ∅ A W T, union_comm A T]
  ring

lemma ignore_A48 (hwt : Disjoint W T) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B)
    (htb : Disjoint T B) (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (dc : DoCalculus ι V) (hG : Acyclic G)
    (hb : DSep G B W (T ∪ A)) (hy : DSep G Y W (A ∪ B))
    (x : ∀ j, V j) : value M T Y (W ∪ A) B x = value M T Y A B x := by
  have hw := disjoint_union_right.mpr ⟨hwa, hwb⟩
  have ea (z) : avg M T (W ∪ A) B z = avg M T A B z := by
    unfold avg
    simp only [union_left_comm T W A,
      obs_drop M dc hG hwb.symm (disjoint_union_right.mpr ⟨htb.symm, hab.symm⟩)
        (disjoint_union_right.mpr ⟨hwt, hwa⟩) hb]
  unfold value
  rw [union_assoc W A B, union_comm W (A ∪ B), sum_off_union hw.symm]
  refine sum_congr rfl fun q _ => ?_
  simp only [union_comm (A ∪ B) W, ea,
    obs_drop M dc hG hwy.symm (disjoint_union_right.mpr ⟨hya, hyb⟩) hw hy]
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
    (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (dc : DoCalculus ι V) (hG : Acyclic G)
    (hb : DSep G B W A) (hy : DSep G (Y ∪ B) W A) (z : ∀ j, V j) :
    pr M ∅ Y (W ∪ (A ∪ B)) z = pr M ∅ Y (A ∪ B) z := by
  have hp : pr M ∅ B A z ≠ 0 :=
    (div_pos (M.marg_doJoint_pos _ _ _) (M.marg_doJoint_pos _ _ _)).ne'
  apply mul_left_cancel₀ hp
  have e := pr_chain M ∅ B Y (W ∪ A) z
  rw [obs_drop M dc hG hwb.symm hba hwa hb,
    union_left_comm B W A, union_comm B A, union_comm B Y,
    obs_drop M dc hG (disjoint_union_left.mpr ⟨hwy.symm, hwb.symm⟩)
      (disjoint_union_left.mpr ⟨hya, hba⟩) hwa hy,
    union_comm Y B, ← pr_chain M ∅ B Y A, union_comm B A] at e
  exact e

lemma drop_A48 (hwt : Disjoint W T) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B)
    (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (dc : DoCalculus ι V) (hG : Acyclic G)
    (h : (DSep G B W (T ∪ A) ∧ DSep G Y W (A ∪ B)) ∨
      (DSep G T W A ∧ DSep G T W (A ∪ B)) ∨
      (DSep G T W A ∧ DSep G Y W (A ∪ B)) ∨
      (DSep G B W A ∧ DSep G B W (T ∪ A) ∧ DSep G T W A) ∨
      (DSep G B W A ∧ DSep G T W A ∧ DSep G (Y ∪ B) W A))
    (x : ∀ j, V j) : value M T Y (W ∪ A) B x = value M T Y A B x := by
  rcases h with ⟨hb, hy⟩ | ⟨ht, ht'⟩ | ⟨ht, hy⟩ | ⟨hb, hb', ht⟩ | ⟨hb, ht, hy⟩
  · exact ignore_A48 M hwt hwy hwa hwb htb hya hyb hab dc hG hb hy x
  · rw [move48 M hwt hwa hta dc hG ht]
    exact drop_B48 M hwt hwy hwa hwb hta htb hya hyb dc hG (.inl ht') x
  · rw [move48 M hwt hwa hta dc hG ht]
    exact drop_B48 M hwt hwy hwa hwb hta htb hya hyb dc hG (.inr hy) x
  · refine integrate48 M hwt hwy hwa hwb (union_assoc W A B) ?_ x
    intro z
    have e : avg M T (W ∪ A) B z = avg M T A B z := by
      unfold avg
      simp only [union_left_comm T W A,
        obs_drop M dc hG hwb.symm (disjoint_union_right.mpr ⟨htb.symm, hab.symm⟩)
          (disjoint_union_right.mpr ⟨hwt, hwa⟩) hb']
    rw [e, union_comm W A, ← pr_chain M ∅ A W T, union_comm A T,
      obs_drop M dc hG hwt hwa hta ht.symm,
      ← obs_drop M dc hG hwb hwa hab.symm hb.symm z, union_comm B A]
    ring
  · rw [move48 M hwt hwa hta dc hG ht]
    exact ignored_B48 M hwt hwy hwa hwb
      (weak_joint M hwb hwa hab.symm hwy hya hyb dc hG hb hy) x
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
    (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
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
      (hs 1 2 (by decide)) (hs 1 3 (by decide)) (hs 2 3 (by decide)) dc hG hd x
    change {v} ∪ remove R 0 v 2 = R 2 at hu
    rw [hu] at e
    exact e
  · simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
    have e := drop_B48 M (hw 0) (hw 1) (hw 2) (hw 3)
      (hs 0 2 (by decide)) (hs 0 3 (by decide))
      (hs 1 2 (by decide)) (hs 1 3 (by decide)) dc hG hd x
    change {v} ∪ remove R 1 v 3 = R 3 at hu
    rw [hu] at e
    exact e

end Bindings

lemma base_sufficient : Formula.SetSufficient F C.sets := by
  intro dc n G hG R t y hr hc card M x
  change C.HoldsSets G R at hc
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hc
  have hty := hr.disjoint 0 1 (by decide)
  have hta := hr.disjoint 0 2 (by decide)
  have htb := hr.disjoint 0 3 (by decide)
  have hya := hr.disjoint 1 2 (by decide)
  have hyb := hr.disjoint 1 3 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  rw [eval_value]
  simp only [hr.treatment, hr.outcome] at hc hty hta htb hya hyb ⊢
  simp only [mem_singleton, exists_eq_left] at hc
  rcases hc with ⟨hn, hs⟩ | ⟨hs, ht, ha, hn⟩
  · exact inactive_sets M hty hta htb hya hyb hab (dc n card) hG hn hs x
  · exact front_sets M hty hta htb hya hyb hab (dc n card) hG hs ht ha hn x

lemma regroup_four {ι : Type*} [DecidableEq ι] (R : Fin 4 → Finset ι) :
    regroup ![[0], [1], [2], [3]] R = R := by
  funext i
  have cases4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases cases4 i with rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]

lemma step_one : Formula.SetSufficient F
    (GraphCond.viaWhole W_1 ![[0], [1], [2]] (C_1.pruned D_1)) := by
  intro dc n G hG R t y hr hc card M x
  obtain ⟨hw, hc⟩ := hc
  let R' : Fin 3 → Finset (Fin n) := fun i => R i.castSucc
  have he : regroup ![[0], [1], [2]] R = R' := by
    funext i
    have cases3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases cases3 i with rfl | rfl | rfl <;> simp [regroup, roleUnion, R']
  rw [he] at hc
  have hr' : Binding R' t y := ⟨hr.treatment, hr.outcome,
    fun i j hij => hr.disjoint i.castSucc j.castSucc (fun h => hij (Fin.castSucc_inj.mp h))⟩
  have e := Earlier14.sufficient dc n G hG R' t y hr' hc card M x
  have h0 : R' 0 = R 0 := rfl
  have h1 : R' 1 = R 1 := rfl
  have h2 : R' 2 = R 2 := rfl
  simp only [Earlier14.F, Formula.bindSets, singleton_biUnion, SetFormula.eval_sum,
    SetFormula.eval_mul, SetFormula.eval_prob, ← off.eq_def, h0, h1, h2] at e
  rw [eval_value]
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  have hs : (DSep G (R 2) (R 0) ∅ ∨ DSep G (R 0) (R 3) (R 2)) ∨
    DSep G (R 3) (R 1) (R 2) := hw.elim (fun h => .inl (.inr h.symm)) (fun h => .inr h.symm)
  rw [value_adjust M (hr.disjoint 0 2 (by decide)) (hr.disjoint 0 3 (by decide))
    (hr.disjoint 1 2 (by decide)) (hr.disjoint 1 3 (by decide))
    (hr.disjoint 2 3 (by decide)) (dc n card) hG hs]
  simpa only [pr, Model.doJoint_empty] using e

lemma step_two : Formula.SetSufficient F
    (GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] H_2) := by
  intro dc n G hG R t y hr hc card M x
  obtain ⟨hw, hc⟩ := hc
  rw [regroup_four] at hc
  have e := Earlier24.sufficient dc n G hG R t y hr hc card M x
  rw [eval_value]
  rw [Earlier24.eval_expr] at e
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  rw [← e]
  unfold value Earlier24.expr
  exact sum_congr rfl fun z _ => by
    rw [obs_drop M (dc n card) hG (hr.disjoint 1 0 (by decide))
      (disjoint_union_right.mpr ⟨hr.disjoint 1 2 (by decide), hr.disjoint 1 3 (by decide)⟩)
      (disjoint_union_right.mpr ⟨hr.disjoint 0 2 (by decide), hr.disjoint 0 3 (by decide)⟩) hw]

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) {S W U K : Finset ι}
lemma drop_part (hsw : Disjoint S W) (hsu : Disjoint S U) (hsk : Disjoint S K)
    (hwu : Disjoint W U) (hwk : Disjoint W K) (huk : Disjoint U K)
    (dc : DoCalculus ι V) (hG : Acyclic G) (h : DSep G S (W ∪ U) K)
    (x : ∀ j, V j) : pr M ∅ S (W ∪ K) x = pr M ∅ S K x := by
  rw [pr_total M (disjoint_empty_right U) hsu.symm (disjoint_union_right.mpr ⟨hwu.symm, huk⟩)]
  have he (z) (hz : z ∈ off U x) : pr M ∅ S (U ∪ (W ∪ K)) z = pr M ∅ S K x := by
    rw [← union_assoc, union_comm U W,
      obs_drop M dc hG (disjoint_union_right.mpr ⟨hsw, hsu⟩) hsk
        (disjoint_union_left.mpr ⟨hwk, huk⟩) h]
    exact pr_const M (disjoint_empty_right U) hsu.symm huk hz
  calc
    _ = ∑ z ∈ off U x, pr M ∅ U (W ∪ K) z * pr M ∅ S K x :=
      sum_congr rfl fun z hz => by rw [he z hz]
    _ = _ := by rw [← sum_mul, pr_norm M (disjoint_empty_right U)
      (disjoint_union_right.mpr ⟨hwu.symm, huk⟩), one_mul]
end

lemma step_three : Formula.SetSufficient F
    (GraphCond.viaWhole W_3 ![[0], [1], [2], [3]] H_3) := by
  intro dc n G hG R t y hr hc card M x
  obtain ⟨hw, hc⟩ := hc
  rw [regroup_four] at hc
  have e := Earlier25.sufficient dc n G hG R t y hr hc card M x
  rw [eval_value]
  rw [Earlier25.eval_value] at e
  simp only [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  rw [← e]
  unfold value Earlier25.value Earlier25.avg Earlier24.avg Earlier25.pr Earlier24.pr
  refine sum_congr rfl fun z _ => ?_
  have h1 := drop_part M (hr.disjoint 1 2 (by decide)) (hr.disjoint 1 0 (by decide))
    (hr.disjoint 1 3 (by decide)) (hr.disjoint 2 0 (by decide))
    (hr.disjoint 2 3 (by decide)) (hr.disjoint 0 3 (by decide)) (dc n card) hG hw z
  have h2 := drop_part M (hr.disjoint 1 0 (by decide)) (hr.disjoint 1 2 (by decide))
    (hr.disjoint 1 3 (by decide)) (hr.disjoint 0 2 (by decide))
    (hr.disjoint 0 3 (by decide)) (hr.disjoint 2 3 (by decide)) (dc n card) hG
    (by simpa only [union_comm (R 0) (R 2)] using hw) z
  simp only [pr, Model.doJoint_empty] at h1 h2
  simp only [Model.doJoint_empty]
  rw [h1, union_comm (R 3) (R 0), h2]

 theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hr hc card M x
  induction hc with
  | base R hc =>
    rcases hc with h | h | h | h
    · exact base_sufficient dc n G hG R t y hr h card M x
    · exact step_one dc n G hG R t y hr h card M x
    · exact step_two dc n G hG R t y hr h card M x
    · exact step_three dc n G hG R t y hr h card M x
  | step R i v hv hd _ ih =>
    rw [removal_eval M (dc n card) hG hr hv hd x]
    exact ih (removal_binding hr i v)

end IdTheory.Discovered.Shape48

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape48.F IdTheory.Discovered.Shape48.H :=
  IdTheory.Discovered.Shape48.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape48.F IdTheory.Discovered.Shape48.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape48.sufficient

#print axioms IdTheory.Discovered.Shape48.sufficient
