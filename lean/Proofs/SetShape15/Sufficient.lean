import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import Mathlib.Tactic.FinCases

namespace IdTheory.Discovered.Shape15

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b | t) (sum_{t} P(t | a) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ ((({T} ⊥ {B} | {A} in G) ∨ ({B} ⊥ {Y} | {A, T} in G)) ∧ (({T} ⊥ {A} | {} in G) ∨ ({A} ⊥ {Y} | {} in G)) ∧ ¬(T ∈ An(Y) in G)) ∨ (¬(T ∈ An(A) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {B} | {A} in G[under T]) ∧ ({B} ⊥ {Y} | {A, T} in G[under B]) ∧ ({T} ⊥ {Y} | {A} in G[bar B,T]) ∧ (({T} ⊥ {A} | {} in G) ∨ ({A} ⊥ {Y} | {T} in G[bar T])))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.or (.and (.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [3] [1] [2, 0])) (.and (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.not (.anc ⟨[], []⟩ 0 1)))) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [3] [2]) (.and (.dsep ⟨[], [3]⟩ [3] [1] [2, 0]) (.and (.dsep ⟨[3, 0], []⟩ [0] [1] [2]) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[0], []⟩ [2] [1] [0])))))))))

/-- When a variable `C` may be removed, from A: ((({B} ⊥ {C} | {T, A} in G) ∧ ({T, B} ⊥ {C} | {A} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T, Y, B} ⊥ {C} | {A} in G)) ∨ (({T, B} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))); from B: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G) ∨ (({A} ⊥ {C} | {T, B} in G) ∧ ({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G) ∧ ({T, Y, A} ⊥ {C} | {B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [0, 3] [4] [2])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0, 1, 3] [4] [2])) (.and (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])))))), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3]))) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.and (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [0, 1, 2] [4] [3]))))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b | t) P(y | a, b): (({Y} ⊥ {T} | {A, B} in G) ∨ ({T} ⊥ {B} | {A} in G)). -/
def W_1 : Crit 4 := (.or (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.dsep ⟨[], []⟩ [0] [3] [2]))

/-- Its criterion: (((T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A, B} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A, B} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {B} | {} in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {} in G) ∧ ({T} ⊥ {B} | {A} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {} in G) ∧ ({Y} ⊥ {B} | {A} in G))). -/
def C_1 : Crit 4 := (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2, 3]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2, 3] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2, 3] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [1] [3] []) (.dsep ⟨[], []⟩ [0] [2] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [2] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [1] [2] []) (.dsep ⟨[], []⟩ [0] [3] [2]))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [1] [3] [2])))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)); (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3]))]

/-- A step to Σ_{a, b} P(a | b, t) P(b | t) [Σ_{t'} P(t') P(y | a, b, t')]: ({T} ⊥ {A} | {} in G). -/
def W_2 : Crit 4 := (.dsep ⟨[], []⟩ [0] [2] [])

/-- Its criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_2 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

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

/-- Its removals: (({Y} ⊥ {E} | {A, B, C} in G[bar B]) ∨ (({E} ⊥ {D, T} | {A, B, C} in G) ∧ ({E} ⊥ {B} | {A, C} in G[under B]))); (({Y} ⊥ {E} | {A, B, C} in G[bar B]) ∨ ((¬(E ∈ An(A) in G) ∧ ¬(E ∈ An(C) in G)) ∧ ({Y} ⊥ {E} | {A, B, C} in G[bar B,E]))); (({Y} ⊥ {E} | {A, B, C} in G[bar B]) ∨ (¬(A ∈ An(A) in G) ∧ ({E} ⊥ {T} | {B, C} in G) ∧ ({E} ⊥ {B} | {C} in G[under B]))); false. -/
def D_4 : Fin 4 → Crit 7 := ![(.or (.dsep ⟨[3], []⟩ [1] [6] [2, 3, 4]) (.and (.dsep ⟨[], []⟩ [6] [5, 0] [2, 3, 4]) (.dsep ⟨[], [3]⟩ [6] [3] [2, 4]))), (.or (.dsep ⟨[3], []⟩ [1] [6] [2, 3, 4]) (.and (.and (.not (.anc ⟨[], []⟩ 6 2)) (.not (.anc ⟨[], []⟩ 6 4))) (.dsep ⟨[3, 6], []⟩ [1] [6] [2, 3, 4]))), (.or (.dsep ⟨[3], []⟩ [1] [6] [2, 3, 4]) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.dsep ⟨[], []⟩ [6] [0] [3, 4]) (.dsep ⟨[], [3]⟩ [6] [3] [4])))), .ff]

/-- A step to the effect: P(y | a, b, do(t)) averaged: ((((¬(T ∈ An(A) in G[bar B]) ∧ ¬(T ∈ An(C) in G[bar B])) ∧ ({Y} ⊥ {T} | {A, C, B} in G[bar B,T])) ∨ ({Y} ⊥ {T} | {A, C, B} in G[bar B])) ∧ ({Y} ⊥ {B} | {A, C, T} in G[bar T; under B])). -/
def W_4_1 : Crit 6 := (.and (.or (.and (.and (.not (.anc ⟨[3], []⟩ 0 2)) (.not (.anc ⟨[3], []⟩ 0 4))) (.dsep ⟨[3, 0], []⟩ [1] [0] [2, 4, 3])) (.dsep ⟨[3], []⟩ [1] [0] [2, 4, 3])) (.dsep ⟨[0], [3]⟩ [1] [3] [2, 4, 0]))

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_4_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: (({Y} ⊥ {C} | {A, B, T} in G[bar T]) ∨ ({C} ⊥ {T} | {A, B} in G[under T])); (({Y} ⊥ {C} | {A, B, T} in G[bar T]) ∨ ({C} ⊥ {T} | {A, B} in G[under T])). -/
def D_4_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[0], []⟩ [1] [4] [2, 3, 0]) (.dsep ⟨[], [0]⟩ [4] [0] [2, 3])), (.or (.dsep ⟨[0], []⟩ [1] [4] [2, 3, 0]) (.dsep ⟨[], [0]⟩ [4] [0] [2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_4 : GraphCond 6 := GraphCond.Pruned
  (GraphCond.or C_4.sets
    (GraphCond.viaWhole W_4_1 ![[0], [1], [3], [2, 4]] (C_4_1.pruned D_4_1))) D_4

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.or (GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2))
    (GraphCond.or (GraphCond.viaWhole W_3 ![[0], [1], [2]] (C_3.pruned D_3))
    (GraphCond.viaTwo 1 1 W_4 ![[0], [1], [2], [3], [5], [3, 4, 5]] H_4))))) D
set_option maxHeartbeats 2000000

namespace Aux05


open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b | t) P(y | a, b)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 {0}) (.prob 1 {2, 3}))))

/-- The criterion: (((T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A, B} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A, B} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {B} | {} in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {} in G) ∧ ({T} ⊥ {B} | {A} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {} in G) ∧ ({Y} ⊥ {B} | {A} in G))). -/
def C : Crit 4 := (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2, 3]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2, 3] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2, 3] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [1] [3] []) (.dsep ⟨[], []⟩ [0] [2] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [2] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [1] [2] []) (.dsep ⟨[], []⟩ [0] [3] [2]))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [1] [3] [2])))))))))

/-- When a variable `C` may be removed, from A: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)); from B: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3]))]
section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem iterate_finset_subset (f : Finset ι → Finset ι) {S U : Finset ι}
    (hS : S ⊆ U) (hf : ∀ R ⊆ U, f R ⊆ U) (n : ℕ) :
    (f^[n]) S ⊆ U := by
  induction n with
  | zero => exact hS
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hf _ ih

theorem iterate_finset_fixed (f : Finset ι → Finset ι)
    (hf : ∀ S, S ⊆ f S) (S : Finset ι) :
    f ((f^[Fintype.card ι]) S) = (f^[Fintype.card ι]) S := by
  have h : ∀ n, f ((f^[n]) S) = (f^[n]) S ∨ n ≤ ((f^[n]) S).card := by
    intro n
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with e | hcard
      · exact Or.inl (congrArg f e)
      · by_cases e : f (f ((f^[n]) S)) = f ((f^[n]) S)
        · exact Or.inl e
        · by_cases e' : f ((f^[n]) S) = (f^[n]) S
          · exact False.elim (e (congrArg f e'))
          · have hlt := Finset.card_lt_card (ssubset_of_subset_of_ne (hf _) (Ne.symm e'))
            exact Or.inr (Nat.lt_of_le_of_lt hcard hlt)
  rcases h (Fintype.card ι) with e | hcard
  · exact e
  · by_contra hne
    have hlt := Finset.card_lt_card (ssubset_of_subset_of_ne (hf _) (Ne.symm hne))
    exact (not_lt_of_ge (Finset.card_le_univ _)) (Nat.lt_of_le_of_lt hcard hlt)

theorem dsep_bar_of_not_ancestor {G : Graph ι} {t y : ι}
    (hty : t ≠ y) (ht : t ∉ ancestors G {y}) :
    DSep (bar G {t}) {y} {t} ∅ := by
  let H := bar G {t}
  let U := ancestors G {y}
  let A := ancestors H ({y} ∪ {t} ∪ ∅)
  have hy : y ∈ U := by
    change y ∈ ((addParents G)^[Fintype.card ι]) {y}
    generalize Fintype.card ι = n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact mem_union_left _ ih
  have hclosed : addParents G U = U :=
    iterate_finset_fixed (addParents G) (fun _ _ hi => mem_union_left _ hi) {y}
  have hparent {i j : ι} (hi : i ∈ U) (hj : j ∈ G i) : j ∈ U := by
    rw [← hclosed]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ⟨i, hi, hj⟩⟩)
  have Ht : H t = ∅ := by simp [H, bar]
  have HA : A ⊆ insert t U := by
    apply iterate_finset_subset
    · intro i hi
      simp only [union_empty, mem_union, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact mem_insert_of_mem hy
      · exact mem_insert_self _ _
    · intro R hR j hj
      rcases mem_union.mp hj with hj | hj
      · exact hR hj
      · obtain ⟨i, hi, hp⟩ := (mem_filter.mp hj).2
        rcases Finset.mem_insert.mp (hR hi) with rfl | hi'
        · simp [Ht] at hp
        · apply mem_insert_of_mem
          apply hparent hi'
          by_cases e : i = t
          · subst i
            simp [Ht] at hp
          · simpa [H, bar, e] using hp
  have Hno {i : ι} (hi : i ∈ A) : t ∉ H i := by
    intro hp
    rcases Finset.mem_insert.mp (HA hi) with rfl | hi'
    · simp [Ht] at hp
    · apply ht (hparent hi' ?_)
      by_cases e : i = t
      · subst i
        simp [Ht] at hp
      · simpa [H, bar, e] using hp
  have no_adj_in (i : ι) : ¬ moralAdj H A i t := by
    rintro ⟨hi, _, hp | hp | ⟨c, hc, _, hp⟩⟩
    · exact Hno hi hp
    · simp [Ht] at hp
    · exact Hno hc hp
  have no_adj_out (i : ι) : ¬ moralAdj H A t i := by
    rintro ⟨_, hi, hp | hp | ⟨c, hc, hp, _⟩⟩
    · simp [Ht] at hp
    · exact Hno hi hp
    · exact Hno hc hp
  constructor
  · change Disjoint (((addNeighbours H A ∅)^[Fintype.card ι]) ({y} \ ∅)) ({t} \ ∅)
    simp only [sdiff_empty, disjoint_singleton_right]
    have hreach : ((addNeighbours H A ∅)^[Fintype.card ι]) {y} ⊆ univ.erase t := by
      apply iterate_finset_subset
      · simp [hty.symm]
      · intro R hR j hj
        rcases mem_union.mp hj with hj | hj
        · exact hR hj
        · obtain ⟨i, _, hji⟩ := (mem_filter.mp hj).2.2
          exact mem_erase.mpr ⟨fun e => no_adj_in i (e ▸ hji), mem_univ _⟩
    exact fun hj => (notMem_erase t univ) (hreach hj)
  · change Disjoint
      (((addNeighbours H (ancestors H ({t} ∪ {y} ∪ ∅)) ∅)^[Fintype.card ι])
        ({t} \ ∅)) ({y} \ ∅)
    rw [union_comm ({t} : Finset ι) {y}]
    change Disjoint (((addNeighbours H A ∅)^[Fintype.card ι]) ({t} \ ∅)) ({y} \ ∅)
    have hfixed : addNeighbours H A ∅ {t} = {t} := by
      apply subset_antisymm
      · intro j hj
        rcases mem_union.mp hj with hj | hj
        · exact hj
        · obtain ⟨i, hi, hji⟩ := (mem_filter.mp hj).2.2
          obtain rfl := mem_singleton.mp hi
          exact False.elim (no_adj_out j hji)
      · exact fun _ hj => mem_union_left _ hj
    simp [Function.iterate_fixed hfixed, hty]

variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem obs_drop {G : Graph ι} (dc : DoCalculus ι V) (hG : Acyclic G)
    (M : Model G V) {Y Z W : Finset ι} (hYZ : Disjoint Y Z)
    (hYW : Disjoint Y W) (hZW : Disjoint Z W) (h : DSep G Y Z W) (z : ∀ i, V i) :
    cond M.joint Y (Z ∪ W) z = cond M.joint Y W z := by
  simpa only [bar_empty, empty_union, M.doJoint_empty] using
    dc.rule1 G hG M ∅ Y Z W z z (fun _ _ => rfl)
      (disjoint_empty_left _) (disjoint_empty_left _) (disjoint_empty_left _) hYZ hYW hZW
      (by simpa only [bar_empty, empty_union] using h)

/-- Split the sum over a union, with the values of the outer block fixed
during the inner sum. Both blocks may be empty. -/
theorem sum_off_union {A B : Finset ι} (hAB : Disjoint A B)
    (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off (A ∪ B) x, f z =
      ∑ w ∈ off B x, ∑ z ∈ off A w, f z := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | insert a A ha ih =>
    obtain ⟨haB, hAB'⟩ := disjoint_insert_left.mp hAB
    have ha' : a ∉ A ∪ B := by simp [ha, haB]
    rw [insert_union, sum_off_insert ha', ih hAB']
    simp only [sum_off_insert ha]

theorem sum_marg_union (P : (∀ i, V i) → ℝ) {A B : Finset ι}
    (hAB : Disjoint A B) (x : ∀ j, V j) :
    ∑ z ∈ off A x, marg P (A ∪ B) z = marg P B x := by
  induction A using Finset.induction_on with
  | empty => simp [off_empty]
  | insert a A ha ih =>
    obtain ⟨haB, hAB'⟩ := disjoint_insert_left.mp hAB
    have ha' : a ∉ A ∪ B := by simp [ha, haB]
    rw [insert_union, sum_off_insert ha]
    simp only [sum_marg_insert P ha']
    exact ih hAB'

theorem agree_off {A S : Finset ι} (h : Disjoint A S)
    {x z : ∀ j, V j} (hz : z ∈ off A x) : ∀ i ∈ S, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_right.mp h hi)

/-- Marginalize the first part of a joint conditional. -/
theorem sum_cond_union (P : (∀ i, V i) → ℝ) {A B K : Finset ι}
    (hAB : Disjoint A B) (hAK : Disjoint A K) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond P (A ∪ B) K z = cond P B K x := by
  unfold cond
  rw [union_assoc, ← sum_marg_union P (disjoint_union_right.mpr ⟨hAB, hAK⟩) x,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [marg_congr P K (agree_off hAK hz)]

theorem chain (P : (∀ i, V i) → ℝ) (hp : ∀ S z, 0 < marg P S z)
    (A B K : Finset ι) (z : ∀ i, V i) :
    cond P A (K ∪ B) z * cond P B K z = cond P (A ∪ B) K z := by
  unfold cond
  rw [union_comm K B, ← union_assoc, ← mul_div_assoc, div_mul_cancel₀ _ (hp _ _).ne']

theorem total (P : (∀ i, V i) → ℝ) (hp : ∀ S z, 0 < marg P S z)
    {A Y K : Finset ι} (hAY : Disjoint A Y) (hAK : Disjoint A K) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond P A K z * cond P Y (K ∪ A) z = cond P Y K x := by
  refine Eq.trans ?_ (sum_cond_union P hAY hAK x)
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_comm, chain P hp, union_comm Y A]

/-- After the chain rule, only the union of the summed roles matters. -/
noncomputable def avg (P : (∀ i, V i) → ℝ) (T Y S : Finset ι)
    (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off S x, cond P S T z * cond P Y S z

variable {G : Graph ι}

theorem joint_pos (M : Model G V) (S : Finset ι) (z : ∀ i, V i) :
    0 < marg M.joint S z := by
  simpa only [M.doJoint_empty] using M.marg_doJoint_pos ∅ S z

theorem eval_avg (M : Model G V) (R : Fin 4 → Finset ι) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = avg M.joint (R 0) (R 1) (R 2 ∪ R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, avg, off,
    ← mul_assoc, chain M.joint (joint_pos M)]

theorem avg_empty (M : Model G V) (T Y : Finset ι) (x : ∀ i, V i) :
    avg M.joint T Y ∅ x = cond M.joint Y ∅ x := by
  rw [avg, off_empty, sum_singleton, cond, empty_union, div_self (joint_pos M _ _).ne',
    one_mul]

/-- Rule 1 allows a whole block A to be summed out if, given the
remaining block B, either the treatment or the outcome is independent of A. -/
theorem avg_drop (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {T Y A B : Finset ι} (hTA : Disjoint T A) (hTB : Disjoint T B)
    (hYA : Disjoint Y A) (hYB : Disjoint Y B) (hAB : Disjoint A B)
    (h : DSep G T A B ∨ DSep G Y A B) (x : ∀ i, V i) :
    avg M.joint T Y (A ∪ B) x = avg M.joint T Y B x := by
  unfold avg
  rw [sum_off_union hAB]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases h with h | h
  · have ha := obs_drop dc hG M hTA.symm hAB hTB h.symm
    have ht := total M.joint (joint_pos M) hYA.symm hAB w
    rw [union_comm B A] at ht
    rw [← ht, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hb := cond_congr M.joint B T
      (agree_off (disjoint_union_right.mpr ⟨hAB, hTA.symm⟩) hz)
    rw [← chain M.joint (joint_pos M) A B T, ha, hb, mul_comm (cond M.joint A B z),
      mul_assoc]
  · have hy := obs_drop dc hG M hYA hYB hAB h
    rw [← sum_cond_union M.joint hAB hTA.symm w, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [hy, cond_congr M.joint Y B
      (agree_off (disjoint_union_right.mpr ⟨hYA.symm, hAB⟩) hz)]

end

section

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem base_case (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hR : Binding R t y) (hc : C.HoldsSets G R)
    (M : Model G V) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  have hty := hR.disjoint 0 1 (by decide)
  have hta := hR.disjoint 0 2 (by decide)
  have htb := hR.disjoint 0 3 (by decide)
  have hya := hR.disjoint 1 2 (by decide)
  have hyb := hR.disjoint 1 3 (by decide)
  have hab := hR.disjoint 2 3 (by decide)
  rw [hR.treatment, hR.outcome] at hty
  rw [hR.treatment] at hta htb
  rw [hR.outcome] at hya hyb
  have ht := disjoint_union_right.mpr ⟨hta, htb⟩
  have hy := disjoint_union_right.mpr ⟨hya, hyb⟩
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty, hR.treatment, hR.outcome, mem_singleton, exists_eq_left] at hc
  rw [eval_avg, hR.treatment, hR.outcome, M.effect_eq_cond hG]
  have no_effect (hn : t ∉ ancestors G {y}) :
      cond (M.doJoint {t} x) {y} ∅ x = cond M.joint {y} ∅ x := by
    simpa only [bar_empty, empty_union, ancestors_empty, sdiff_empty, M.doJoint_empty] using
      dc.rule3 G hG M ∅ {y} {t} ∅ x x (fun _ _ => rfl)
        (by simp) (by simp) (by simp) hty.symm (by simp) (by simp)
        (by simpa only [bar_empty, empty_union, ancestors_empty, sdiff_empty] using
          dsep_bar_of_not_ancestor (disjoint_singleton.mp hty) hn)
  have finish_block {S : Finset (Fin n)} (htS : Disjoint {t} S) (hyS : Disjoint {y} S)
      (h : DSep G {t} S ∅ ∨ DSep G {y} S ∅) :
      avg M.joint {t} {y} S x = cond M.joint {y} ∅ x := by
    simpa only [union_empty, avg_empty] using
      avg_drop dc hG M htS (disjoint_empty_right _) hyS (disjoint_empty_right _)
        (disjoint_empty_right _) h x
  rcases hc with ⟨_, hs, hi⟩ | ⟨hn, hs⟩ | ⟨hn, hs⟩ | ⟨hn, hs, hi⟩ |
    ⟨hn, hs, hi⟩ | ⟨hn, hs, hi⟩ | ⟨hn, hs, hi⟩
  · have exchange : cond M.joint {y} {t} x = cond (M.doJoint {t} x) {y} ∅ x := by
      simpa only [bar_empty, empty_union, union_empty, M.doJoint_empty] using
        dc.rule2 G hG M ∅ {y} {t} ∅ x x (fun _ _ => rfl)
          (by simp) (by simp) (by simp) hty.symm (by simp) (by simp)
          (by simpa only [bar_empty, empty_union] using hs.symm)
    rw [← exchange]
    have he := total M.joint (joint_pos M) hy.symm ht.symm x
    simp only [obs_drop dc hG M hty.symm hy ht hi.symm] at he
    exact he
  · rw [no_effect hn]
    exact finish_block ht hy (.inl hs)
  · rw [no_effect hn]
    exact finish_block ht hy (.inr hs)
  · rw [no_effect hn, avg_drop dc hG M hta htb hya hyb hab (.inl hi)]
    exact finish_block htb hyb (.inr hs)
  · rw [no_effect hn, avg_drop dc hG M hta htb hya hyb hab (.inr hi)]
    exact finish_block htb hyb (.inl hs)
  · rw [no_effect hn, union_comm (R 2) (R 3),
      avg_drop dc hG M htb hta hyb hya hab.symm (.inl hi)]
    exact finish_block hta hya (.inr hs)
  · rw [no_effect hn, union_comm (R 2) (R 3),
      avg_drop dc hG M htb hta hyb hya hab.symm (.inr hi)]
    exact finish_block hta hya (.inl hs)

theorem binding_remove (hR : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have sub (j : Fin 4) : remove R i v j ⊆ R j := by
    unfold remove
    by_cases e : j = i.succ.succ
    · subst j
      rw [Function.update_self]
      exact sdiff_subset
    · rw [Function.update_of_ne e]
  constructor
  · rw [remove, Function.update_of_ne (Fin.succ_ne_zero i.succ).symm]
    exact hR.treatment
  · have h1 : (1 : Fin 4) ≠ i.succ.succ :=
      fun e => Fin.succ_ne_zero i (Fin.succ_inj.mp e.symm)
    rw [remove, Function.update_of_ne h1]
    exact hR.outcome
  · intro j k hjk
    exact disjoint_of_subset_left (sub j)
      (disjoint_of_subset_right (sub k) (hR.disjoint j k hjk))

theorem split_remove (hR : Binding R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) :
    R 2 ∪ R 3 = {v} ∪ (remove R i v 2 ∪ remove R i v 3) ∧
      Disjoint {v} (remove R i v 2 ∪ remove R i v 3) := by
  have hab := hR.disjoint 2 3 (by decide)
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    change R 2 ∪ R 3 = {v} ∪ (R 2 \ {v} ∪ R 3) ∧ Disjoint {v} (R 2 \ {v} ∪ R 3)
    rw [← union_assoc, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
    exact ⟨rfl, disjoint_union_right.mpr
      ⟨disjoint_sdiff, disjoint_singleton_left.mpr (disjoint_left.mp hab hv)⟩⟩
  · change v ∈ R 3 at hv
    change R 2 ∪ R 3 = {v} ∪ (R 2 ∪ R 3 \ {v}) ∧ Disjoint {v} (R 2 ∪ R 3 \ {v})
    rw [union_left_comm, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
    exact ⟨rfl, disjoint_union_right.mpr
      ⟨disjoint_singleton_left.mpr (disjoint_right.mp hab hv), disjoint_sdiff⟩⟩

theorem drop_condition (i : Fin 2) (v : Fin n)
    (hd : (D i).HoldsSets G (isolateRole R i v)) :
    DSep G (remove R i v 0) {v} (remove R i v 2 ∪ remove R i v 3) ∨
    DSep G (remove R i v 1) {v} (remove R i v 2 ∪ remove R i v 3) := by
  have he : D i = D 0 := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
  rw [he] at hd
  simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
    List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty] at hd
  exact hd

theorem eval_remove (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hR : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  have hR' := binding_remove hR i v
  obtain ⟨he, hvS⟩ := split_remove hR i v hv
  have ht := disjoint_union_right.mpr
    ⟨hR.disjoint 0 2 (by decide), hR.disjoint 0 3 (by decide)⟩
  have hy := disjoint_union_right.mpr
    ⟨hR.disjoint 1 2 (by decide), hR.disjoint 1 3 (by decide)⟩
  rw [he, disjoint_union_right, hR.treatment] at ht
  rw [he, disjoint_union_right, hR.outcome] at hy
  have hs := drop_condition i v hd
  rw [hR'.treatment, hR'.outcome] at hs
  rw [eval_avg, eval_avg, hR.treatment, hR.outcome, hR'.treatment, hR'.outcome, he]
  exact avg_drop dc hG M ht.1 ht.2 hy.1 hy.2 hvS hs x

end

theorem sufficient : Formula.SetSufficient F (C.pruned D) := by
  intro dc n G hG R t y hR hc card M x
  change Crit.Pruned C D G R at hc
  induction hc with
  | base R hc => exact base_case (dc n card) hG hR hc M x
  | step R i v hv hd _ ih =>
    exact (eval_remove (dc n card) hG hR i v hv hd M x).trans
      (ih (binding_remove hR i v))


end Aux05

namespace Aux14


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


end Aux14

namespace Aux17


open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b | t) (sum_{t} P(t) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))

/-- When a variable `C` may be removed, from A: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); from B: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]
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

theorem anc_seed (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S :=
  iter_seed (addParents G) (fun _ => subset_union_left) S _

theorem anc_parent (hi : i ∈ ancestors G S) (hj : j ∈ G i) :
    j ∈ ancestors G S := by
  have h : addParents G (ancestors G S) = ancestors G S :=
    iter_closed _ (fun _ => subset_union_left) _
  rw [← h]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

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

theorem off_eq {z x : ∀ j, V j} (hz : z ∈ off U x) :
    ∀ i ∉ U, z i = x i := (mem_filter.mp hz).2

theorem sum_off_one (t : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {t} x, f z = ∑ s : V t, f (Function.update x t s) := by
  simpa only [off_empty, sum_singleton, LawfulSingleton.insert_empty_eq] using
    sum_off_insert (notMem_empty t) x f

theorem sum_off_marg (f : (∀ j, V j) → ℝ) (h : Disjoint U Z) (x : ∀ j, V j) :
    ∑ z ∈ off U x, marg f (U ∪ Z) z = marg f Z x := by
  induction U using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    rw [disjoint_insert_left] at h
    rw [sum_off_insert hi, insert_union]
    have hi' : i ∉ S ∪ Z := by simp [hi, h.1]
    simp only [sum_marg_insert f hi']
    exact ih h.2

theorem sum_off_cond (f : (∀ j, V j) → ℝ) (h : Disjoint U (Y ∪ Z))
    (x : ∀ j, V j) :
    ∑ z ∈ off U x, cond f (U ∪ Y) Z z = cond f Y Z x := by
  unfold cond
  rw [← sum_off_marg f h x, sum_div]
  refine sum_congr rfl fun z hz => ?_
  have e : marg f Z z = marg f Z x :=
    marg_congr _ _ fun i hi => off_eq hz i
      (fun hi' => disjoint_left.mp h hi' (mem_union_right _ hi))
  rw [e, union_assoc]

theorem total_off (f : (∀ j, V j) → ℝ) (h : Disjoint U (Y ∪ Z))
    (x : ∀ j, V j) (hp : ∀ z ∈ off U x, 0 < marg f (U ∪ Z) z) :
    ∑ z ∈ off U x, cond f U Z z * cond f Y (U ∪ Z) z = cond f Y Z x := by
  rw [← sum_off_cond f h x]
  refine sum_congr rfl fun z hz => ?_
  unfold cond
  rw [div_mul_div_comm, mul_comm (marg f Z z), mul_div_mul_left _ _ (hp z hz).ne',
    ← union_assoc, union_comm Y U]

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

theorem update_off (ht : t ∉ U) (x : ∀ j, V j) (s : V t)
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

noncomputable def avg (P : (∀ j, V j) → ℝ) (t : ι) (Y Z : Finset ι)
    (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off {t} x, cond P {t} ∅ z * cond P Y (insert t Z) z

theorem avg_marg (P : (∀ j, V j) → ℝ) (ht : t ∉ U)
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
theorem avg_obs (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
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
theorem avg_full (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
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
theorem avg_do (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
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

theorem identify_sum (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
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
theorem chain_sets (M : Model G V) (A B W : Finset ι) (x : ∀ j, V j) :
    cond M.joint A (B ∪ W) x * cond M.joint B W x =
      cond M.joint (A ∪ B) W x := by
  unfold cond
  rw [union_assoc, div_mul_div_cancel₀ (pos_joint M (B ∪ W) x).ne']

theorem chain_insert (M : Model G V) (v : ι) (A W : Finset ι)
    (x : ∀ j, V j) :
    cond M.joint {v} W x * cond M.joint A (insert v W) x =
      cond M.joint (insert v A) W x := by
  rw [mul_comm]
  simpa only [singleton_union, union_singleton] using chain_sets M A {v} W x

-- If v is independent of treatment given Z, its conditional weight is
-- the same for the outer treatment and each copy in the inner average.
theorem avg_chain (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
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
theorem avg_ignore (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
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

noncomputable def value (M : Model G V) (t : ι) (Y Z : Finset ι)
    (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off Z x, cond M.joint Z {t} z * avg M.joint t Y Z z

theorem value_insert (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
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

theorem eval_binding {V : Fin n → Type} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (M : Model G V) (hR : Binding R t y) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = value M t {y} (R 2 ∪ R 3) x := by
  have pair : ∀ z : ∀ j, V j, cond M.joint (R 2) (insert t (R 3)) z *
      cond M.joint (R 3) {t} z = cond M.joint (R 2 ∪ R 3) {t} z := by
    intro z
    simpa only [union_singleton] using chain_sets M (R 2) (R 3) {t} z
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    hR.treatment, hR.outcome, singleton_union, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, ← mul_assoc, pair]
  rfl

theorem binding_disjoint (hR : Binding R t y) :
    t ∉ ({y} : Finset (Fin n)) ∧ t ∉ R 2 ∪ R 3 ∧
      Disjoint ({y} : Finset (Fin n)) (R 2 ∪ R 3) := by
  rw [← disjoint_singleton_left, ← disjoint_singleton_left, ← hR.treatment,
    ← hR.outcome, disjoint_union_right, disjoint_union_right]
  exact ⟨hR.disjoint 0 1 (by decide), ⟨hR.disjoint 0 2 (by decide),
    hR.disjoint 0 3 (by decide)⟩, hR.disjoint 1 2 (by decide), hR.disjoint 1 3 (by decide)⟩

theorem binding_remove (hR : Binding R t y) (i : Fin 2) (v : Fin n) :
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
theorem union_remove (hR : Binding R t y) (i : Fin 2) (v : Fin n)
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

theorem drop_sep (i : Fin 2) (v : Fin n)
    (hr : Binding (remove R i v) t y) (hd : (D i).HoldsSets G (isolateRole R i v)) :
    DSep G {t} {v} (remove R i v 2 ∪ remove R i v 3) ∨
    DSep G {y} {v} (insert t (remove R i v 2 ∪ remove R i v 3)) := by
  have same : ∀ j : Fin 2, D j = D 0 := Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  rw [same i] at hd
  change (Crit.or (.dsep ⟨[], []⟩ [0] [4] [2, 3])
    (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])).HoldsSets G (isolateRole R i v) at hd
  simp only [Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hd
  rw [← singleton_union, ← hr.treatment, ← hr.outcome]
  exact hd

end Bindings

theorem sufficient : Formula.SetSufficient F (C.pruned D) := by
  intro dc n G hG R t y hR hp
  change Crit.Pruned C D G R at hp
  induction hp with
  | base R hc =>
    intro card M x
    obtain ⟨hty, htz, hyz⟩ := binding_disjoint hR
    simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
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


end Aux17

noncomputable section SetProbability

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

def inner (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off T x, cond M.joint T A z * cond M.joint Y (T ∪ (A ∪ B)) z

def value (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint (A ∪ B) T z * inner M T Y A B z

theorem eval_value (R : Fin 4 → Finset ι) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = value M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob,
    ← mul_assoc, union_comm (R 0) (R 3), Aux17.chain_sets, value, inner, off]

theorem inner_const {T Y A B : Finset ι}
    (hTA : Disjoint T A) (hTB : Disjoint T B) (hTY : Disjoint T Y)
    (h : ∀ z, cond M.joint Y (T ∪ (A ∪ B)) z = cond M.joint Y (A ∪ B) z)
    (x : ∀ j, V j) : inner M T Y A B x = cond M.joint Y (A ∪ B) x := by
  unfold inner
  have he : ∀ z ∈ off T x, cond M.joint Y (A ∪ B) z = cond M.joint Y (A ∪ B) x :=
    fun z hz => cond_congr _ _ _ (Aux05.agree_off
      (disjoint_union_right.mpr ⟨hTY, disjoint_union_right.mpr ⟨hTA, hTB⟩⟩) hz)
  calc
    _ = ∑ z ∈ off T x, cond M.joint T A z * cond M.joint Y (A ∪ B) x := by
      exact sum_congr rfl fun z hz => by rw [h z, he z hz]
    _ = _ := by rw [← sum_mul, Aux14.weights_one M hTA, one_mul]

theorem inner_total {T Y A B : Finset ι}
    (hTA : Disjoint T A) (hTB : Disjoint T B) (hTY : Disjoint T Y)
    (h : ∀ z, cond M.joint T A z = cond M.joint T (A ∪ B) z)
    (x : ∀ j, V j) : inner M T Y A B x = cond M.joint Y (A ∪ B) x := by
  simp only [inner, h]
  exact Aux14.total M hTY (disjoint_union_right.mpr ⟨hTA, hTB⟩) x

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem inner_step1 {T Y A B : Finset ι}
    (hTY : Disjoint T Y) (hTA : Disjoint T A) (hTB : Disjoint T B)
    (hYA : Disjoint Y A) (hYB : Disjoint Y B) (hAB : Disjoint A B)
    (hs : DSep G Y T (A ∪ B) ∨ DSep G T B A)
    (x : ∀ j, V j) : inner M T Y A B x = cond M.joint Y (A ∪ B) x := by
  rcases hs with hs | hs
  · exact inner_const M hTA hTB hTY (Aux05.obs_drop dc hG M hTY.symm
      (disjoint_union_right.mpr ⟨hYA,hYB⟩)
      (disjoint_union_right.mpr ⟨hTA,hTB⟩) hs) x
  · exact inner_total M hTA hTB hTY (fun z => by
      rw [union_comm A B]
      exact (Aux05.obs_drop dc hG M hTB hTA hAB.symm hs z).symm) x

theorem value_step1 {T Y A B : Finset ι}
    (hTY : Disjoint T Y) (hTA : Disjoint T A) (hTB : Disjoint T B)
    (hYA : Disjoint Y A) (hYB : Disjoint Y B) (hAB : Disjoint A B)
    (hs : DSep G Y T (A ∪ B) ∨ DSep G T B A)
    (x : ∀ j, V j) :
    value M T Y A B x = Aux05.avg M.joint T Y (A ∪ B) x := by
  simp only [value, Aux05.avg, inner_step1 M dc hG hTY hTA hTB hYA hYB hAB hs]

theorem value_step2 {T Y A B : Finset ι}
    (hTA : Disjoint T A) (hs : DSep G T A ∅) (x : ∀ j, V j) :
    value M T Y A B x =
      ∑ z ∈ off (A ∪ B) x, cond M.joint (A ∪ B) T z *
        ∑ w ∈ off T z, cond M.joint T ∅ w * cond M.joint Y (T ∪ (A ∪ B)) w := by
  have he (z : ∀ j, V j) : cond M.joint T A z = cond M.joint T ∅ z := by
    simpa only [union_empty] using Aux05.obs_drop dc hG M hTA
      (disjoint_empty_right _) (disjoint_empty_right _) hs z
  simp only [value, inner, he]

theorem inner_step3 {T Y A B : Finset ι}
    (hTY : Disjoint T Y) (hTA : Disjoint T A) (hTB : Disjoint T B)
    (hYA : Disjoint Y A) (hYB : Disjoint Y B) (hAB : Disjoint A B)
    (hs : DSep G Y B (A ∪ T)) (x : ∀ j, V j) :
    inner M T Y A B x = cond M.joint Y A x := by
  have he (z : ∀ j, V j) :
      cond M.joint Y (T ∪ (A ∪ B)) z = cond M.joint Y (T ∪ A) z := by
    rw [show T ∪ (A ∪ B) = B ∪ (A ∪ T) by
      ext i; simp only [mem_union]; tauto, union_comm T A]
    exact Aux05.obs_drop dc hG M hYB
      (disjoint_union_right.mpr ⟨hYA,hTY.symm⟩)
      (disjoint_union_right.mpr ⟨hAB.symm,hTB.symm⟩) hs z
  simp only [inner, he]
  exact Aux14.total M hTY hTA x

theorem value_step3 {T Y A B : Finset ι}
    (hTY : Disjoint T Y) (hTA : Disjoint T A) (hTB : Disjoint T B)
    (hYA : Disjoint Y A) (hYB : Disjoint Y B) (hAB : Disjoint A B)
    (hs : DSep G Y B (A ∪ T)) (x : ∀ j, V j) :
    value M T Y A B x = Aux14.adjust M T Y A x := by
  simp only [value, inner_step3 M dc hG hTY hTA hTB hYA hYB hAB hs]
  rw [union_comm A B, Aux05.sum_off_union hAB.symm]
  unfold Aux14.adjust
  refine sum_congr rfl fun z _ => ?_
  have he : ∀ w ∈ off B z, cond M.joint Y A w = cond M.joint Y A z :=
    fun w hw => cond_congr _ _ _ (Aux05.agree_off
      (disjoint_union_right.mpr ⟨hYB.symm,hAB.symm⟩) hw)
  calc
    _ = (∑ w ∈ off B z, cond M.joint (B ∪ A) T w) * cond M.joint Y A z := by
      rw [sum_mul]
      exact sum_congr rfl fun w hw => by rw [he w hw]
    _ = _ := by rw [Aux05.sum_cond_union M.joint hAB.symm hTB.symm]

end SetProbability

section SetSteps

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

lemma eval_step1 (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hR : Binding R t y) (hw : W_1.HoldsSets G R) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (Aux05.F.bindSets R).eval M.joint x := by
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion,
    List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
    union_empty, under_empty, bar_empty] at hw
  rw [eval_value, Aux05.eval_avg]
  exact value_step1 M dc hG (hR.disjoint 0 1 (by decide))
    (hR.disjoint 0 2 (by decide)) (hR.disjoint 0 3 (by decide))
    (hR.disjoint 1 2 (by decide)) (hR.disjoint 1 3 (by decide))
    (hR.disjoint 2 3 (by decide)) hw x

lemma eval_step2 (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hR : Binding R t y) (hw : W_2.HoldsSets G R) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (Aux17.F.bindSets R).eval M.joint x := by
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion,
    List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
    union_empty, under_empty, bar_empty] at hw
  rw [eval_value, value_step2 M dc hG (hR.disjoint 0 2 (by decide)) hw]
  simp only [Aux17.F, Formula.bindSets, biUnion_insert, singleton_biUnion,
    biUnion_empty, SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob,
    ← mul_assoc, union_comm (R 0) (R 3), Aux17.chain_sets, off]

lemma eval_step3 (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hR : Binding R t y) (hw : W_3.HoldsSets G R) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x =
      (Aux14.F.bindSets (regroup ![[0], [1], [2]] R)).eval M.joint x := by
  simp only [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion,
    List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
    union_empty, under_empty, bar_empty] at hw
  rw [eval_value, value_step3 M dc hG (hR.disjoint 0 1 (by decide))
    (hR.disjoint 0 2 (by decide)) (hR.disjoint 0 3 (by decide))
    (hR.disjoint 1 2 (by decide)) (hR.disjoint 1 3 (by decide))
    (hR.disjoint 2 3 (by decide)) hw]
  simp [Aux14.adjust, Aux14.F, Formula.bindSets, regroup,roleUnion,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob,off]

lemma sufficient_step1 : Formula.SetSufficient F
    (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1)) := by
  intro dc n G hG R t y hR hp card M x
  obtain ⟨hw,hc⟩ := hp
  have he : regroup ![[0], [1], [2], [3]] R = R := by
    funext i
    fin_cases i <;> simp [regroup,roleUnion]
  rw [he] at hc
  exact (eval_step1 (dc n card) hG hR hw M x).trans
    (Aux05.sufficient dc n G hG R t y hR hc card M x)

lemma sufficient_step2 : Formula.SetSufficient F
    (GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2)) := by
  intro dc n G hG R t y hR hp card M x
  obtain ⟨hw,hc⟩ := hp
  have he : regroup ![[0], [1], [2], [3]] R = R := by
    funext i
    fin_cases i <;> simp [regroup,roleUnion]
  rw [he] at hc
  exact (eval_step2 (dc n card) hG hR hw M x).trans
    (Aux17.sufficient dc n G hG R t y hR hc card M x)

lemma sufficient_step3 : Formula.SetSufficient F
    (GraphCond.viaWhole W_3 ![[0], [1], [2]] (C_3.pruned D_3)) := by
  intro dc n G hG R t y hR hp card M x
  obtain ⟨hw,hc⟩ := hp
  let S := regroup ![[0], [1], [2]] R
  have hS (i : Fin 3) : S i = R i.castSucc := by
    fin_cases i <;> simp [S,regroup,roleUnion]
  have hb : Binding S t y := by
    refine ⟨(hS 0).trans hR.treatment, (hS 1).trans hR.outcome, ?_⟩
    intro i j hij
    rw [hS i,hS j]
    exact hR.disjoint _ _ (fun he => hij (Fin.castSucc_inj.mp he))
  exact (eval_step3 (dc n card) hG hR hw M x).trans
    (Aux14.sufficient dc n G hG S t y hb hc card M x)

end SetSteps

noncomputable section DirectCases

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

lemma no_effect {t y : ι} (hne : t ≠ y) (hn : t ∉ ancestors G {y})
    (x : ∀ j, V j) : cond (M.doJoint {t} x) {y} ∅ x = cond M.joint {y} ∅ x := by
  simpa only [bar_empty, empty_union, ancestors_empty, sdiff_empty, M.doJoint_empty] using
    dc.rule3 G hG M ∅ {y} {t} ∅ x x (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (by simpa using hne.symm) (by simp) (by simp)
      (by simpa only [bar_empty, empty_union, ancestors_empty, sdiff_empty] using
        Aux05.dsep_bar_of_not_ancestor hne hn)

lemma first_case_sets {t y : ι} {A B : Finset ι}
    (hTY : Disjoint ({t} : Finset ι) {y}) (hTA : Disjoint {t} A) (hTB : Disjoint {t} B)
    (hYA : Disjoint {y} A) (hYB : Disjoint {y} B) (hAB : Disjoint A B)
    (d : DSep G {t} {y} (A ∪ B)) (du : DSep (under G {t}) {t} {y} ∅)
    (x : ∀ j, V j) : value M {t} {y} A B x = M.effect t y x := by
  rw [M.effect_eq_cond hG, value_step1 M dc hG hTY hTA hTB hYA hYB hAB (.inl d.symm)]
  have he := Aux14.total M (disjoint_union_right.mpr ⟨hYA,hYB⟩).symm
    (disjoint_union_right.mpr ⟨hTA,hTB⟩).symm x
  rw [union_comm (A ∪ B) {t}] at he
  simp only [Aux05.obs_drop dc hG M hTY.symm
    (disjoint_union_right.mpr ⟨hYA,hYB⟩)
    (disjoint_union_right.mpr ⟨hTA,hTB⟩) d.symm] at he
  exact he.trans (Aux17.exchange dc M hG (by simpa using hTY : t ∉ ({y} : Finset ι)) du x)

lemma second_case_sets {t y : ι} {A B : Finset ι}
    (hTY : Disjoint ({t} : Finset ι) {y}) (hTA : Disjoint {t} A) (hTB : Disjoint {t} B)
    (hYA : Disjoint {y} A) (hYB : Disjoint {y} B) (hAB : Disjoint A B)
    (db : DSep G {t} B A ∨ DSep G B {y} (A ∪ {t}))
    (da : DSep G {t} A ∅ ∨ DSep G A {y} ∅)
    (hn : t ∉ ancestors G {y}) (x : ∀ j, V j) :
    value M {t} {y} A B x = M.effect t y x := by
  rw [M.effect_eq_cond hG, no_effect M dc hG (by simpa using hTY) hn]
  have finish : Aux05.avg M.joint {t} {y} A x = cond M.joint {y} ∅ x := by
    have hs : DSep G {t} A ∅ ∨ DSep G {y} A ∅ := da.imp id DSep.symm
    simpa only [union_empty, Aux05.avg_empty] using
      Aux05.avg_drop dc hG M hTA (disjoint_empty_right _) hYA
        (disjoint_empty_right _) (disjoint_empty_right _) hs x
  rcases db with db | db
  · rw [value_step1 M dc hG hTY hTA hTB hYA hYB hAB (.inr db), union_comm A B,
      Aux05.avg_drop dc hG M hTB hTA hYB hYA hAB.symm (.inl db)]
    exact finish
  · rw [value_step3 M dc hG hTY hTA hTB hYA hYB hAB db.symm]
    exact finish

end DirectCases

namespace GF
section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G H : Graph ι} {S W X Y Z : Finset ι} {i j t y : ι}

lemma anc_seed (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S := by
  suffices ∀ k : ℕ, S ⊆ (addParents G)^[k] S from this _
  intro k
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ h => mem_union_left _ (ih h)

lemma anc_ind {P : ι → Prop} (s : ∀ i ∈ S, P i)
    (p : ∀ i, P i → ∀ j ∈ G i, P j) (h : i ∈ ancestors G S) : P i := by
  suffices ∀ k : ℕ, ∀ j ∈ (addParents G)^[k] S, P j from this _ _ h
  intro k
  induction k with
  | zero => exact s
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with h' | h'
    · exact ih j h'
    obtain ⟨l, hl, hjl⟩ := (mem_filter.mp h').2
    exact p l (ih l hl) j hjl

-- Each iteration before stabilization strictly increases cardinality.
lemma anc_parent (hi : i ∈ ancestors G S) (hj : j ∈ G i) :
    j ∈ ancestors G S := by
  let f := addParents G
  have step (A : Finset ι) (hne : f A ≠ A) : A.card < (f A).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun _ h => mem_union_left _ h, Ne.symm hne⟩)
  have grow (k : ℕ) (hk : f (f^[k] S) ≠ f^[k] S) : k < (f (f^[k] S)).card := by
    induction k with
    | zero => exact lt_of_le_of_lt (Nat.zero_le _) (step _ hk)
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at hk ⊢
      have hne : f (f^[k] S) ≠ f^[k] S := fun e => hk (congrArg f e)
      exact lt_of_le_of_lt (ih hne) (step _ hk)
  have fixed : addParents G (ancestors G S) = ancestors G S := by
    by_contra h
    exact (not_lt_of_ge (card_le_univ _)) (grow (Fintype.card ι) h)
  have hm : j ∈ addParents G (ancestors G S) :=
    mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)
  rwa [fixed] at hm

lemma anc_mono (g : G.Sub H) (s : S ⊆ W) : ancestors G S ⊆ ancestors H W :=
  fun _ h => anc_ind (P := fun v => v ∈ ancestors H W)
    (fun _ hv => anc_seed H W (s hv)) (fun _ hv _ he => anc_parent hv (g _ he)) h

lemma anc_trans (h : i ∈ ancestors G {j}) (e : j ∈ ancestors G S) :
    i ∈ ancestors G S :=
  anc_ind (P := fun v => v ∈ ancestors G S)
    (by simpa using e) (fun _ hv _ he => anc_parent hv he) h

lemma anc_asymm (hg : Acyclic G) (hne : i ≠ j) (h : i ∈ ancestors G {j}) :
    j ∉ ancestors G {i} := by
  obtain ⟨r, hr⟩ := hg
  have rank {a b : ι} (ha : a ∈ ancestors G {b}) : a = b ∨ r a < r b := by
    refine anc_ind (P := fun v => v = b ∨ r v < r b) (by simp) ?_ ha
    rintro v (rfl | hv) w hw
    · exact Or.inr (hr v w hw)
    · exact Or.inr (lt_trans (hr v w hw) hv)
  intro e
  exact lt_asymm ((rank h).resolve_left hne) ((rank e).resolve_left hne.symm)

omit [Fintype ι] in
lemma bar_sub (G : Graph ι) (S : Finset ι) : (bar G S).Sub G := by
  intro i
  by_cases hi : i ∈ S <;> simp [bar, hi]

-- D-separation persists when deleting edges and additionally conditioning
-- on nodes that have no parents in the smaller graph.
lemma dir_restrict (g : G.Sub H) (hZ : Z ⊆ W)
    (root : ∀ v ∈ W, v ∉ Z → G v = ∅) (d : DSepDir H X Y Z) :
    DSepDir G X Y W := by
  let A := ancestors G (X ∪ Y ∪ W)
  let D := ancestors H (X ∪ Y ∪ Z)
  have cover (v : ι) (hv : v ∈ A) : v ∈ D ∨ (v ∈ W ∧ G v = ∅) := by
    refine anc_ind (P := fun u => u ∈ D ∨ (u ∈ W ∧ G u = ∅)) ?_ ?_ hv
    · intro u hu
      rcases mem_union.mp hu with h | h
      · exact Or.inl (anc_seed H _ (mem_union_left _ h))
      by_cases hz : u ∈ Z
      · exact Or.inl (anc_seed H _ (mem_union_right _ hz))
      exact Or.inr ⟨h, root u h hz⟩
    · rintro u (h | ⟨_, h⟩) w hw
      · exact Or.inl (anc_parent h (g _ hw))
      · simp [h] at hw
  have edge {a b : ι} (ha : a ∉ W) (hb : b ∉ W)
      (he : moralAdj G A a b) : moralAdj H D a b := by
    obtain ⟨h1, h2, h3⟩ := he
    refine ⟨(cover a h1).resolve_right (fun h => ha h.1),
      (cover b h2).resolve_right (fun h => hb h.1), ?_⟩
    rcases h3 with h | h | ⟨c, hc, hca, hcb⟩
    · exact Or.inl (g _ h)
    · exact Or.inr (Or.inl (g _ h))
    · rcases cover c hc with e | ⟨_, e⟩
      · exact Or.inr (Or.inr ⟨c, e, g _ hca, g _ hcb⟩)
      · simp [e] at hca
  have reach (k : ℕ) : ∀ v ∈ (addNeighbours G A W)^[k] (X \ W),
      v ∈ (addNeighbours H D Z)^[k] (X \ Z) ∧ v ∉ W := by
    induction k with
    | zero =>
      intro v hv
      obtain ⟨hx, hw⟩ := mem_sdiff.mp hv
      exact ⟨mem_sdiff.mpr ⟨hx, fun hz => hw (hZ hz)⟩, hw⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro v hv
      rcases mem_union.mp hv with h | h
      · exact ⟨mem_union_left _ (ih v h).1, (ih v h).2⟩
      obtain ⟨hw, u, hu, he⟩ := (mem_filter.mp h).2
      obtain ⟨hu', hwu⟩ := ih u hu
      exact ⟨mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _, fun hz => hw (hZ hz), u, hu', edge hwu hw he⟩), hw⟩
  apply disjoint_left.mpr
  intro v hv hy
  obtain ⟨hr, hw⟩ := reach _ v hv
  exact disjoint_left.mp d hr (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, fun hz => hw (hZ hz)⟩)

lemma sep_restrict (g : G.Sub H) (hZ : Z ⊆ W)
    (root : ∀ v ∈ W, v ∉ Z → G v = ∅) (d : DSep H X Y Z) :
    DSep G X Y W :=
  ⟨dir_restrict g hZ root d.1, dir_restrict g hZ root d.2⟩


lemma dir_cut (P : ι → Prop) (hx : ∀ v ∈ X, P v) (hy : ∀ v ∈ Y, ¬ P v)
    (he : ∀ u v, moralAdj G (ancestors G (X ∪ Y ∪ W)) u v → P u → P v) :
    DSepDir G X Y W := by
  have reach (k : ℕ) : ∀ v ∈ (addNeighbours G (ancestors G (X ∪ Y ∪ W)) W)^[k]
      (X \ W), P v := by
    induction k with
    | zero => exact fun v hv => hx v (mem_sdiff.mp hv).1
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro v hv
      rcases mem_union.mp hv with h | h
      · exact ih v h
      obtain ⟨_, u, hu, e⟩ := (mem_filter.mp h).2
      exact he u v e (ih u hu)
  exact disjoint_left.mpr fun _ hv hw => hy _ (mem_sdiff.mp hw).1 (reach _ _ hv)

-- In the ancestral moral graph, a barred node that is an ancestor
-- of neither the target nor the conditioning set is isolated.
lemma sep_nonanc (hne : y ≠ t) (ht : t ∉ ancestors G {y})
    (hw : t ∉ ancestors G W) : DSep (bar G {t}) {y} {t} W := by
  let H := bar G {t}
  let A := ancestors H ({y} ∪ {t} ∪ W)
  have root : H t = ∅ := by simp [H, bar]
  have noChild (v : ι) (hv : v ∈ A) : t ∉ H v := by
    have hv' : v = t ∨ v ∈ ancestors G {y} ∨ v ∈ ancestors G W := by
      refine anc_ind (P := fun u => u = t ∨ u ∈ ancestors G {y} ∨ u ∈ ancestors G W)
        ?_ ?_ hv
      · intro u hu
        rcases mem_union.mp hu with hu | hu
        · rcases mem_union.mp hu with hu | hu
          · exact Or.inr (Or.inl (anc_seed G _ hu))
          · exact Or.inl (mem_singleton.mp hu)
        exact Or.inr (Or.inr (anc_seed G _ hu))
      · rintro u (rfl | h | h) w hw'
        · simp [H, bar] at hw'
        · exact Or.inr (Or.inl (anc_parent h (bar_sub G _ _ hw')))
        · exact Or.inr (Or.inr (anc_parent h (bar_sub G _ _ hw')))
    intro he
    rcases hv' with rfl | h | h
    · simp [H, bar] at he
    · exact ht (anc_parent h (bar_sub G _ _ he))
    · exact hw (anc_parent h (bar_sub G _ _ he))
  have isolated (v : ι) (e : moralAdj H A t v) : False := by
    rcases e with ⟨_, hv, e | e | ⟨c, hc, ec, _⟩⟩
    · simp [root] at e
    · exact noChild v hv e
    · exact noChild c hc ec
  constructor
  · refine dir_cut (fun v => v ≠ t) (by simp [hne]) (by simp) ?_
    rintro u v ⟨hu, hv, e⟩ _ rfl
    apply isolated u
    refine ⟨hv, hu, ?_⟩
    rcases e with h | h | ⟨c, hc, h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨c, hc, h2, h1⟩)
  · refine dir_cut (fun v => v = t) (by simp) (by simp [hne]) ?_
    intro u v he hu
    subst u
    rw [Finset.union_comm ({t} : Finset ι) {y}] at he
    exact (isolated v he).elim


end
end GF

section GraphSetFacts
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Graph ι} {t : ι} {S X Y Z : Finset ι}

lemma anc_rank (hg : Acyclic G) {i j : ι} (ha : i ∈ ancestors G {j}) :
    ∀ r : ι → ℕ, (∀ v w, w ∈ G v → r w < r v) → r i ≤ r j := by
  intro r hr
  exact GF.anc_ind (P := fun v => r v ≤ r j) (by simp)
    (fun v hv w hw => (hr v w hw).le.trans hv) ha

lemma sep_ancestral_eq {H : Graph ι}
    (ha : ancestors G (X ∪ Y ∪ Z) = ancestors H (X ∪ Y ∪ Z))
    (he : ∀ i ∈ ancestors G (X ∪ Y ∪ Z), G i = H i) :
    DSep G X Y Z ↔ DSep H X Y Z := by
  have one {A B : Finset ι}
      (ha : ancestors G (A ∪ B ∪ Z) = ancestors H (A ∪ B ∪ Z))
      (he : ∀ i ∈ ancestors G (A ∪ B ∪ Z), G i = H i) :
      DSepDir G A B Z ↔ DSepDir H A B Z := by
    have hm : ∀ i j, moralAdj G (ancestors G (A ∪ B ∪ Z)) i j ↔
        moralAdj H (ancestors H (A ∪ B ∪ Z)) i j := by
      intro i j
      rw [← ha]
      unfold moralAdj
      constructor <;> rintro ⟨hi,hj,hh⟩ <;> refine ⟨hi,hj,?_⟩
      · rcases hh with hh | hh | ⟨c,hc,hci,hcj⟩
        · exact Or.inl ((he i hi) ▸ hh)
        · exact Or.inr (Or.inl ((he j hj) ▸ hh))
        · exact Or.inr (Or.inr ⟨c,hc,(he c hc) ▸ hci,(he c hc) ▸ hcj⟩)
      · rcases hh with hh | hh | ⟨c,hc,hci,hcj⟩
        · exact Or.inl ((he i hi).symm ▸ hh)
        · exact Or.inr (Or.inl ((he j hj).symm ▸ hh))
        · exact Or.inr (Or.inr ⟨c,hc,(he c hc).symm ▸ hci,(he c hc).symm ▸ hcj⟩)
    have hn : addNeighbours G (ancestors G (A ∪ B ∪ Z)) Z =
        addNeighbours H (ancestors H (A ∪ B ∪ Z)) Z := by
      funext U
      unfold addNeighbours
      simp only [hm]
    simp only [DSepDir, hn]
  exact and_congr (one ha he)
    (one (by simpa only [union_comm Y X] using ha)
      (by simpa only [union_comm Y X] using he))

lemma sep_reverse_selective {B A : Finset ι} (hg : Acyclic G)
    (hna : t ∉ ancestors G A) (hs : DSep (under G {t}) {t} B A) :
    DSep (bar G (B \ ancestors G A)) {t} B A := by
  let Q := B \ ancestors G A
  let H := bar G Q
  let K := under H {t}
  let U := ({t} : Finset ι) ∪ B ∪ A
  have hHK : K.Sub H := fun i => sdiff_subset
  have nochild (i : ι) (hi : i ∈ ancestors H U) : t ∉ H i := by
    have hi' : i ∈ Q ∨ i ∈ ancestors G A ∨ i ∈ ancestors G {t} := by
      refine GF.anc_ind (P := fun v => v ∈ Q ∨ v ∈ ancestors G A ∨
        v ∈ ancestors G {t}) ?_ ?_ hi
      · intro v hv
        rcases mem_union.mp hv with hv | hv
        · rcases mem_union.mp hv with hv | hv
          · exact Or.inr (Or.inr (GF.anc_seed G _ hv))
          · by_cases ha : v ∈ ancestors G A
            · exact Or.inr (Or.inl ha)
            · exact Or.inl (mem_sdiff.mpr ⟨hv,ha⟩)
        · exact Or.inr (Or.inl (GF.anc_seed G _ hv))
      · rintro v (hv|hv|hv) w hw
        · simp [H,bar,hv] at hw
        · exact Or.inr (Or.inl (GF.anc_parent hv (GF.bar_sub G Q _ hw)))
        · exact Or.inr (Or.inr (GF.anc_parent hv (GF.bar_sub G Q _ hw)))
    intro he
    rcases hi' with hi' | hi' | hi'
    · simp [H,bar,hi'] at he
    · exact hna (GF.anc_parent hi' (GF.bar_sub G Q _ he))
    · obtain ⟨r,hr⟩ := hg
      exact (not_lt_of_ge (anc_rank ⟨r,hr⟩ hi' r hr)) (hr _ _ (GF.bar_sub G Q _ he))
  have he : ∀ i ∈ ancestors H U, H i = K i := by
    intro i hi
    exact (sdiff_eq_self_of_disjoint (disjoint_singleton_right.mpr (nochild i hi))).symm
  have ha : ancestors H U = ancestors K U := by
    apply subset_antisymm
    · intro i hi
      exact (GF.anc_ind (P := fun v => v ∈ ancestors H U ∧ v ∈ ancestors K U)
        (fun v hv => ⟨GF.anc_seed H U hv,GF.anc_seed K U hv⟩)
        (fun v hv w hw => ⟨GF.anc_parent hv.1 hw,
          GF.anc_parent hv.2 ((he v hv.1) ▸ hw)⟩) hi).2
    · exact GF.anc_mono hHK Subset.rfl
  apply (sep_ancestral_eq ha he).mpr
  apply GF.sep_restrict (G := K) (H := under G {t}) ?_ Subset.rfl
    (fun _ hv hn => (hn hv).elim) hs
  intro i j hj
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
  exact mem_sdiff.mpr ⟨GF.bar_sub G Q _ hj,hn⟩

end GraphSetFacts

section SetNoEffect
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Graph ι} {t : ι} {Y W : Finset ι}

lemma sep_nonanc_sets (hTY : Disjoint ({t} : Finset ι) Y)
    (ht : t ∉ ancestors G Y) (hw : t ∉ ancestors G W) :
    DSep (bar G {t}) Y {t} W := by
  let H := bar G {t}
  let A := ancestors H (Y ∪ {t} ∪ W)
  have root : H t = ∅ := by simp [H,bar]
  have nochild (v : ι) (hv : v ∈ A) : t ∉ H v := by
    have hv' : v = t ∨ v ∈ ancestors G Y ∨ v ∈ ancestors G W := by
      refine GF.anc_ind (P := fun u => u = t ∨ u ∈ ancestors G Y ∨ u ∈ ancestors G W)
        ?_ ?_ hv
      · intro u hu
        rcases mem_union.mp hu with hu | hu
        · rcases mem_union.mp hu with hu | hu
          · exact Or.inr (Or.inl (GF.anc_seed G _ hu))
          · exact Or.inl (mem_singleton.mp hu)
        · exact Or.inr (Or.inr (GF.anc_seed G _ hu))
      · rintro u (rfl | h | h) w hw'
        · simp [H,bar] at hw'
        · exact Or.inr (Or.inl (GF.anc_parent h (GF.bar_sub G _ _ hw')))
        · exact Or.inr (Or.inr (GF.anc_parent h (GF.bar_sub G _ _ hw')))
    intro he
    rcases hv' with rfl | h | h
    · simp [root] at he
    · exact ht (GF.anc_parent h (GF.bar_sub G _ _ he))
    · exact hw (GF.anc_parent h (GF.bar_sub G _ _ he))
  have isolated (v : ι) (he : moralAdj H A t v) : False := by
    rcases he with ⟨_,hv,he|he|⟨c,hc,he,_⟩⟩
    · simp [root] at he
    · exact nochild v hv he
    · exact nochild c hc he
  constructor
  · apply GF.dir_cut (fun v => v ≠ t)
      (fun v hv he => disjoint_left.mp hTY (mem_singleton.mpr he) hv)
      (by simp)
    rintro u v he _ rfl
    exact (isolated u (Aux17.adj_symm he)).elim
  · apply GF.dir_cut (fun v => v = t) (by simp)
      (fun v hv he => disjoint_left.mp hTY (mem_singleton.mpr he) hv)
    intro u v he hu
    subst u
    rw [union_comm ({t} : Finset ι) Y] at he
    exact (isolated v he).elim

variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

lemma no_effect_set (hTY : Disjoint ({t} : Finset ι) Y)
    (hYW : Disjoint Y W) (hTW : Disjoint ({t} : Finset ι) W)
    (ht : t ∉ ancestors G Y) (hw : t ∉ ancestors G W) (x : ∀ j, V j) :
    cond (M.doJoint {t} x) Y W x = cond M.joint Y W x := by
  have cut : {t} \ ancestors G W = {t} :=
    sdiff_eq_self_of_disjoint (disjoint_singleton_left.mpr hw)
  simpa only [bar_empty, empty_union, Model.doJoint_empty, cut] using
    dc.rule3 G hG M ∅ Y {t} W x x (fun _ _ => rfl)
      (by simp) (by simp) (by simp) hTY.symm hYW hTW
      (by simpa only [bar_empty, empty_union, cut] using sep_nonanc_sets hTY ht hw)

lemma inner_third {t y : ι} {A B : Finset ι}
    (hTY : Disjoint ({t} : Finset ι) {y}) (hTA : Disjoint {t} A) (hTB : Disjoint {t} B)
    (hYA : Disjoint {y} A) (hYB : Disjoint {y} B) (hAB : Disjoint A B)
    (nta : t ∉ ancestors G A)
    (dtb : DSep (under G {t}) {t} B A)
    (dby : DSep (under G B) B {y} (A ∪ {t}))
    (x : ∀ j, V j) : inner M {t} {y} A B x = cond (M.doJoint B x) {y} A x := by
  have wt (z : ∀ j, V j) : cond (M.doJoint B z) {t} A z = cond M.joint {t} A z := by
    simpa only [bar_empty, empty_union, Model.doJoint_empty] using
      dc.rule3 G hG M ∅ {t} B A z z (fun _ _ => rfl)
        (by simp) (by simp) (by simp) hTB hTA hAB.symm
        (by simpa only [bar_empty,empty_union] using sep_reverse_selective hG nta dtb)
  have reg (z : ∀ j, V j) :
      cond M.joint {y} ({t} ∪ (A ∪ B)) z = cond (M.doJoint B z) {y} ({t} ∪ A) z := by
    rw [show ({t} : Finset ι) ∪ (A ∪ B) = B ∪ (A ∪ {t}) by
      ext i; simp only [mem_union]; tauto, union_comm ({t} : Finset ι) A]
    simpa only [bar_empty,empty_union,Model.doJoint_empty] using
      dc.rule2 G hG M ∅ {y} B (A ∪ {t}) z z (fun _ _ => rfl)
        (by simp) (by simp) (by simp) hYB
        (disjoint_union_right.mpr ⟨hYA,hTY.symm⟩)
        (disjoint_union_right.mpr ⟨hAB.symm,hTB.symm⟩)
        (by simpa only [bar_empty,empty_union] using dby.symm)
  have he (z : ∀ j, V j) (hz : z ∈ off {t} x) : M.doJoint B z = M.doJoint B x :=
    M.doJoint_congr _ (Aux05.agree_off hTB hz)
  unfold inner
  calc
    _ = ∑ z ∈ off {t} x, cond (M.doJoint B x) {t} A z *
        cond (M.doJoint B x) {y} ({t} ∪ A) z := by
      exact sum_congr rfl fun z hz => by rw [← wt z, reg z, he z hz]
    _ = _ := Aux17.total_off _ (disjoint_union_right.mpr ⟨hTY,hTA⟩) x
      (fun z hz => by rw [← he z hz]; exact M.marg_doJoint_pos _ _ _)


end SetNoEffect

noncomputable section ThirdCase
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

lemma third_case_sets {t y : ι} {A B : Finset ι}
    (hTY : Disjoint ({t} : Finset ι) {y}) (hTA : Disjoint {t} A) (hTB : Disjoint {t} B)
    (hYA : Disjoint {y} A) (hYB : Disjoint {y} B) (hAB : Disjoint A B)
    (nta : t ∉ ancestors G A)
    (dtb : DSep (under G {t}) {t} B A)
    (dby : DSep (under G B) B {y} (A ∪ {t}))
    (dty : DSep (bar G (B ∪ {t})) {t} {y} A)
    (da : DSep G {t} A ∅ ∨ DSep (bar G {t}) A {y} {t})
    (x : ∀ j, V j) : value M {t} {y} A B x = M.effect t y x := by
  have dty' : DSep (bar G (B ∪ {t})) {t} {y} (B ∪ A) := by
    apply GF.sep_restrict (fun _ => Subset.rfl) subset_union_right ?_ dty
    intro v hv hn
    have hvB := (mem_union.mp hv).resolve_right hn
    simp [bar,hvB]
  have bars : bar (bar G B) {t} = bar G (B ∪ {t}) := by
    funext v; by_cases hv : v ∈ B <;> by_cases ht : v = t <;> simp [bar,hv,ht]
  have ntabar : t ∉ ancestors (bar G B) A :=
    fun h => nta (GF.anc_mono (GF.bar_sub G B) Subset.rfl h)
  have cut : {t} \ ancestors (bar G B) A = {t} :=
    sdiff_eq_self_of_disjoint (disjoint_singleton_left.mpr ntabar)
  have drop (z : ∀ j, V j) :
      cond (M.doJoint (B ∪ {t}) z) {y} A z = cond (M.doJoint B z) {y} A z := by
    exact dc.rule3 G hG M B {y} {t} A z z (fun _ _ => rfl)
      hYB.symm hTB.symm hAB.symm hTY.symm hYA hTA
      (by rw [cut,bars]; exact dty'.symm)
  have dby' : DSep (under (bar G {t}) B) B {y} ({t} ∪ A) := by
    rw [union_comm ({t} : Finset ι) A]
    apply GF.sep_restrict ?_ Subset.rfl (fun _ hv hn => (hn hv).elim) dby
    intro v i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨GF.bar_sub G {t} _ hi,hn⟩
  have reg (z : ∀ j, V j) :
      cond (M.doJoint {t} z) {y} (B ∪ A) z = cond (M.doJoint B z) {y} A z := by
    have h := dc.rule2 G hG M {t} {y} B A z z (fun _ _ => rfl)
      hTY hTB hTA hYB hYA hAB.symm dby'.symm
    rw [union_comm ({t} : Finset ι) B,drop] at h
    exact h
  have wb (z : ∀ j, V j) :
      cond M.joint B ({t} ∪ A) z = cond (M.doJoint {t} z) B A z := by
    simpa only [bar_empty,empty_union,Model.doJoint_empty] using
      dc.rule2 G hG M ∅ B {t} A z z (fun _ _ => rfl)
        (by simp) (by simp) (by simp) hTB.symm hAB.symm hTA
        (by simpa only [bar_empty,empty_union] using dtb.symm)
  have wa (z : ∀ j, V j) :
      cond (M.doJoint {t} z) A ∅ z = cond M.joint A ∅ z :=
    no_effect_set M dc hG hTA (by simp) (by simp) nta (by simp) z
  have body (z : ∀ j, V j) :
      ∑ w ∈ off B z, cond M.joint B ({t} ∪ A) w *
        inner M {t} {y} A B w = cond (M.doJoint {t} z) {y} A z := by
    have he (w : ∀ j, V j) (hw : w ∈ off B z) :
        M.doJoint {t} w = M.doJoint {t} z := M.doJoint_congr _ (Aux05.agree_off hTB.symm hw)
    calc
      _ = ∑ w ∈ off B z, cond (M.doJoint {t} z) B A w *
          cond (M.doJoint {t} z) {y} (B ∪ A) w := by
        exact sum_congr rfl fun w hw => by
          rw [wb,inner_third M dc hG hTY hTA hTB hYA hYB hAB nta dtb dby,← reg,he w hw]
      _ = _ := Aux17.total_off _ (disjoint_union_right.mpr ⟨hYB.symm,hAB.symm⟩) z
        (fun w hw => by rw [← he w hw]; exact M.marg_doJoint_pos _ _ _)
  have outer : value M {t} {y} A B x =
      ∑ z ∈ off A x, cond M.joint A {t} z * cond (M.doJoint {t} z) {y} A z := by
    unfold value
    rw [union_comm A B,Aux05.sum_off_union hAB.symm]
    refine sum_congr rfl fun z _ => ?_
    rw [← body z,mul_sum]
    refine sum_congr rfl fun w hw => ?_
    have hc := cond_congr M.joint A {t}
      (Aux05.agree_off (disjoint_union_right.mpr ⟨hAB.symm,hTB.symm⟩) hw)
    rw [← hc,union_comm B A,← Aux14.chain M A B {t} w,union_comm A {t},mul_assoc]
  rw [outer,M.effect_eq_cond hG]
  have he (z : ∀ j, V j) (hz : z ∈ off A x) :
      M.doJoint {t} z = M.doJoint {t} x := M.doJoint_congr _ (Aux05.agree_off hTA.symm hz)
  rcases da with da | da
  · have hw (z : ∀ j, V j) : cond M.joint A {t} z = cond (M.doJoint {t} z) A ∅ z := by
      rw [wa z]
      simpa only [union_empty] using Aux05.obs_drop dc hG M hTA.symm (by simp) (by simp) da.symm z
    calc
      _ = ∑ z ∈ off A x, cond (M.doJoint {t} x) A ∅ z *
          cond (M.doJoint {t} x) {y} (A ∪ ∅) z := by
        exact sum_congr rfl fun z hz => by rw [hw,he z hz,union_empty]
      _ = _ := Aux17.total_off _ (by simpa using hYA.symm) x
        (fun z hz => by rw [← he z hz]; exact M.marg_doJoint_pos _ _ _)
  · have hy (z : ∀ j, V j) :
        cond (M.doJoint {t} z) {y} A z = cond (M.doJoint {t} z) {y} ∅ z := by
      simpa only [union_empty] using dc.rule1 G hG M {t} {y} A ∅ z z (fun _ _ => rfl)
        hTY hTA (by simp) hYA (by simp) (by simp) (by simpa using da.symm)
    have hc (z : ∀ j, V j) (hz : z ∈ off A x) :
        cond (M.doJoint {t} z) {y} A z = cond (M.doJoint {t} x) {y} ∅ x := by
      rw [hy z,he z hz]
      exact cond_congr _ _ _ (by simpa using Aux05.agree_off hYA.symm hz)
    calc
      _ = (∑ z ∈ off A x,cond M.joint A {t} z) * cond (M.doJoint {t} x) {y} ∅ x := by
        rw [sum_mul]; exact sum_congr rfl fun z hz => by rw [hc z hz]
      _ = _ := by rw [Aux14.weights_one M hTA.symm,one_mul]

end ThirdCase

lemma sufficient_core : Formula.SetSufficient F C.sets := by
  intro dc n G hG R t y hR hc card M x
  have hty := hR.disjoint 0 1 (by decide)
  have hta := hR.disjoint 0 2 (by decide)
  have htb := hR.disjoint 0 3 (by decide)
  have hya := hR.disjoint 1 2 (by decide)
  have hyb := hR.disjoint 1 3 (by decide)
  have hab := hR.disjoint 2 3 (by decide)
  simp only [hR.treatment,hR.outcome] at hty hta htb hya hyb
  change C.HoldsSets G R at hc
  simp only [C,Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,List.toFinset_nil,
    biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty,
    hR.treatment,hR.outcome,mem_singleton,exists_eq_left] at hc
  rw [eval_value,hR.treatment,hR.outcome]
  rcases hc with ⟨d,du⟩ | ⟨db,da,hn⟩ | ⟨nta,_,dtb,dby,dty,da⟩
  · exact first_case_sets M (dc n card) hG hty hta htb hya hyb hab d du x
  · exact second_case_sets M (dc n card) hG hty hta htb hya hyb hab db da hn x
  · exact third_case_sets M (dc n card) hG hty hta htb hya hyb hab nta dtb dby dty da x

section SeparationRules
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Graph ι} {X Y Z U V W : Finset ι}

lemma dir_decomp (h : DSepDir G X Y Z) (hU : U ⊆ X) (hV : V ⊆ Y) :
    DSepDir G U V Z := by
  have ha : ancestors G (U ∪ V ∪ Z) ⊆ ancestors G (X ∪ Y ∪ Z) := by
    apply GF.anc_mono (fun _ => Subset.rfl)
    exact union_subset_union (union_subset_union hU hV) Subset.rfl
  have edge {i j : ι} (he : moralAdj G (ancestors G (U ∪ V ∪ Z)) i j) :
      moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j := by
    refine ⟨ha he.1,ha he.2.1,?_⟩
    rcases he.2.2 with he | he | ⟨c,hc,hci,hcj⟩
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr ⟨c,ha hc,hci,hcj⟩)
  have reach : ∀ k : ℕ,
      (addNeighbours G (ancestors G (U ∪ V ∪ Z)) Z)^[k] (U \ Z) ⊆
      (addNeighbours G (ancestors G (X ∪ Y ∪ Z)) Z)^[k] (X \ Z) := by
    intro k
    induction k with
    | zero => exact sdiff_subset_sdiff hU Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with hi | hi
      · exact mem_union_left _ (ih hi)
      · obtain ⟨_,hn,j,hj,he⟩ := mem_filter.mp hi
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hn,j,ih hj,edge he⟩)
  exact Disjoint.mono (reach _) (sdiff_subset_sdiff hV Subset.rfl) h

lemma sep_decomp (h : DSep G X Y Z) (hU : U ⊆ X) (hV : V ⊆ Y) :
    DSep G U V Z := ⟨dir_decomp h.1 hU hV,dir_decomp h.2 hV hU⟩

-- The same moral ancestral set with more conditioning and fewer endpoints.
lemma dir_move (h : DSepDir G X Y Z)
    (he : U ∪ V ∪ W = X ∪ Y ∪ Z)
    (hu : U ⊆ X) (hv : V ⊆ Y) (hw : Z ⊆ W) : DSepDir G U V W := by
  unfold DSepDir
  rw [he]
  let A := ancestors G (X ∪ Y ∪ Z)
  let L := (addNeighbours G A Z)^[Fintype.card ι] (X \ Z)
  have hL : addNeighbours G A Z L = L :=
    Aux17.iter_closed _ (fun _ => subset_union_left) _
  have hs (k : ℕ) : (addNeighbours G A W)^[k] (U \ W) ⊆ L := by
    induction k with
    | zero =>
      have hi : X \ Z ⊆ L := Aux17.iter_seed (addNeighbours G A Z)
        (fun _ => subset_union_left) _ _
      exact fun j hj => hi (mem_sdiff.mpr
        ⟨hu (mem_sdiff.mp hj).1,fun e => (mem_sdiff.mp hj).2 (hw e)⟩)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with hi | hi
      · exact ih hi
      obtain ⟨_,hiW,j,hj,he⟩ := mem_filter.mp hi
      rw [← hL]
      exact mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _,fun e => hiW (hw e),j,ih hj,he⟩)
  exact Disjoint.mono (hs _) (fun _ hj => mem_sdiff.mpr
    ⟨hv (mem_sdiff.mp hj).1,fun e => (mem_sdiff.mp hj).2 (hw e)⟩) h

lemma sep_weakunion (h : DSep G (X ∪ U) Y Z) : DSep G X Y (U ∪ Z) := by
  have he : X ∪ Y ∪ (U ∪ Z) = (X ∪ U) ∪ Y ∪ Z := by
    ext i; simp only [mem_union]; tauto
  have hr : Y ∪ X ∪ (U ∪ Z) = Y ∪ (X ∪ U) ∪ Z := by
    ext i; simp only [mem_union]; tauto
  exact ⟨dir_move h.1 he subset_union_left Subset.rfl subset_union_right,
    dir_move h.2 hr Subset.rfl subset_union_left subset_union_right⟩

end SeparationRules

noncomputable section ConditionalAverages
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {t v : ι} {A Y Z : Finset ι}

def cavg (P : (∀ j, V j) → ℝ) (t : ι) (A Y Z : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off {t} x, cond P {t} A z * cond P Y (insert t Z) z

def cvalue (M : Model G V) (t : ι) (A Y Z : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off Z x, cond M.joint Z {t} z * cavg M.joint t A Y Z z

lemma cavg_marg (P : (∀ j, V j) → ℝ) (htv : t ≠ v) (hvA : v ∉ A)
    (hvy : v ∉ Y) (hvz : v ∉ Z) (x : ∀ j, V j) :
    (∑ u : V v, cavg P t A (insert v Y) Z (Function.update x v u)) = cavg P t A Y Z x := by
  simp only [cavg,Aux17.sum_off_one]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have he (u : V v) :
      cond P {t} A (Function.update (Function.update x v u) t s) =
        cond P {t} A (Function.update x t s) := by
    rw [Function.update_comm htv.symm]
    exact cond_congr _ _ _ fun i hi => Function.update_of_ne
      (by rintro rfl; simp [htv.symm,hvA] at hi) _ _
  have hd : Disjoint ({v} : Finset ι) (insert t Z) := by simp [htv.symm,hvz]
  calc
    _ = cond P {t} A (Function.update x t s) *
        ∑ u : V v, cond P (insert v Y) (insert t Z) (Function.update (Function.update x t s) v u) := by
      rw [mul_sum]
      exact sum_congr rfl fun u _ => by rw [he u,Function.update_comm htv.symm]
    _ = _ := congrArg (fun a => cond P {t} A (Function.update x t s) * a)
      (by
        simpa only [Aux17.sum_off_one,singleton_union] using
          (Aux05.sum_cond_union P (A := {v}) (B := Y) (K := insert t Z)
            (disjoint_singleton_left.mpr hvy) hd (Function.update x t s)))

lemma cavg_chain (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (htv : t ≠ v) (htz : t ∉ Z) (hvz : v ∉ Z)
    (h : DSep G {t} {v} Z) (Y A : Finset ι) (x : ∀ j, V j) :
    cond M.joint {v} (insert t Z) x * cavg M.joint t A Y (insert v Z) x =
      cavg M.joint t A (insert v Y) Z x := by
  have hind := Aux17.obs_indep dc M hG (by simpa using htv : t ∉ ({v} : Finset ι))
    htz (disjoint_singleton_left.mpr hvz) h
  unfold cavg
  rw [mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have e : cond M.joint {v} Z z = cond M.joint {v} Z x := by
    apply cond_congr
    intro i hi
    exact Aux17.off_eq hz i (by
      intro hit
      rw [mem_singleton.mp hit] at hi
      simp [htv,htz] at hi)
  rw [hind x,← e,← hind z,insert_comm t v,mul_left_comm,Aux17.chain_insert]

lemma cavg_ignore (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (htv : t ≠ v) (hty : t ∉ Y) (hvy : v ∉ Y) (hvz : v ∉ Z) (hvA : v ∉ A)
    (hyz : Disjoint Y Z) (h : DSep G Y {v} (insert t Z))
    (x : ∀ j, V j) (u : V v) :
    cavg M.joint t A Y (insert v Z) (Function.update x v u) = cavg M.joint t A Y Z x := by
  have hv : v ∉ insert t Z := by simp [htv.symm,hvz]
  have hind := Aux17.obs_indep dc M hG hvy hv (disjoint_insert_right.mpr ⟨hty,hyz⟩) h.symm
  simp only [cavg,Aux17.sum_off_one,insert_comm t v,hind,Function.update_comm htv.symm]
  refine sum_congr rfl fun s _ => ?_
  congr 1
  · exact cond_congr _ _ _ fun i hi => Function.update_of_ne
      (by rintro rfl; simp [htv.symm,hvA] at hi) _ _
  · exact cond_congr _ _ _ fun i hi => Function.update_of_ne
      (by rintro rfl; simp [hvy,htv.symm,hvz] at hi) _ _

lemma cvalue_insert (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (hty : t ∉ Y) (htv : t ≠ v) (htz : t ∉ Z) (hvy : v ∉ Y)
    (hvz : v ∉ Z) (hvA : v ∉ A) (hyz : Disjoint Y Z)
    (h : DSep G {t} {v} Z ∨ DSep G Y {v} (insert t Z)) (x : ∀ j, V j) :
    cvalue M t A Y (insert v Z) x = cvalue M t A Y Z x := by
  unfold cvalue
  rw [sum_off_insert hvz]
  refine sum_congr rfl fun z _ => ?_
  have e : ∀ u : V v, cond M.joint Z {t} (Function.update z v u) =
      cond M.joint Z {t} z := fun u =>
    cond_congr _ _ _ fun i hi => Function.update_of_ne
      (by rintro rfl; simp [hvz,htv.symm] at hi) _ _
  have factor : ∀ w : ∀ j, V j, cond M.joint (insert v Z) {t} w =
      cond M.joint Z {t} w * cond M.joint {v} (insert t Z) w := by
    intro w
    rw [mul_comm]
    simpa only [union_singleton,singleton_union] using (Aux17.chain_sets M {v} Z {t} w).symm
  simp only [factor,e,mul_assoc,← mul_sum]
  rcases h with h | h
  · simp only [cavg_chain dc M hG htv htz hvz h]
    exact congrArg (fun a => cond M.joint Z {t} z * a)
      (cavg_marg M.joint htv hvA hvy hvz z)
  · simp only [cavg_ignore dc M hG htv hty hvy hvz hvA hyz h,← sum_mul]
    rw [sum_cond_one M.joint (by simp [htv.symm,hvz] : v ∉ insert t Z) z
      (Aux17.pos_joint M _ z),one_mul]

lemma cvalue_drop_weight (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (htv : t ≠ v) (htA : t ∉ A) (hvA : v ∉ A) (hs : DSep G {t} {v} A)
    (Y Z : Finset ι) (x : ∀ j, V j) :
    cvalue M t (insert v A) Y Z x = cvalue M t A Y Z x := by
  have he := Aux05.obs_drop dc hG M (show Disjoint ({t} : Finset ι) {v} by simpa)
    (by simpa) (by simpa) hs
  simp only [cvalue,cavg,← singleton_union v A,he]

lemma value_cvalue (M : Model G V) (t : ι) (Y A B : Finset ι) (x : ∀ j, V j) :
    value M {t} Y A B x = cvalue M t A Y (A ∪ B) x := by
  rfl

end ConditionalAverages

section RemovalConditions
variable {n : ℕ} {G : Graph (Fin n)} {S : Fin 4 → Finset (Fin n)} {v : Fin n}

lemma removal_A_condition (hd : (D 0).HoldsSets G (Fin.snoc S {v})) :
    DSep G (S 0) {v} (S 2) ∧
      (DSep G (S 0) {v} (S 2 ∪ S 3) ∨
        DSep G (S 1) {v} (S 0 ∪ (S 2 ∪ S 3))) := by
  simp only [D,Matrix.cons_val_zero,Crit.HoldsSets,Mut.graphSets,roleUnion,
    List.toFinset_cons,List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,
    bar_empty,under_empty] at hd
  change
    (DSep G (S 3) {v} (S 0 ∪ S 2) ∧ DSep G (S 0 ∪ S 3) {v} (S 2)) ∨
    (DSep G (S 0) {v} (S 2) ∧ DSep G (S 0) {v} (S 2 ∪ S 3)) ∨
    (DSep G (S 0) {v} (S 2) ∧ DSep G (S 1) {v} (S 0 ∪ (S 2 ∪ S 3))) ∨
    (DSep G (S 0) {v} (S 2 ∪ S 3) ∧ DSep G (S 0 ∪ (S 1 ∪ S 3)) {v} (S 2)) ∨
    (DSep G (S 0 ∪ S 3) {v} (S 2) ∧ DSep G (S 1) {v} (S 0 ∪ (S 2 ∪ S 3))) at hd
  rcases hd with ⟨_,h⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
  · exact ⟨sep_decomp h subset_union_left Subset.rfl,
      .inl (by simpa only [union_comm (S 2) (S 3)] using sep_weakunion h)⟩
  · exact ⟨h,.inl k⟩
  · exact ⟨h,.inr k⟩
  · exact ⟨sep_decomp k subset_union_left Subset.rfl,.inl h⟩
  · exact ⟨sep_decomp h subset_union_left Subset.rfl,.inr k⟩

lemma removal_B_condition (hd : (D 1).HoldsSets G (Fin.snoc S {v})) :
    DSep G (S 0) {v} (S 2 ∪ S 3) ∨
      DSep G (S 1) {v} (S 0 ∪ (S 2 ∪ S 3)) := by
  simp only [D,Matrix.cons_val_one,Matrix.cons_val_zero,Crit.HoldsSets,Mut.graphSets,roleUnion,
    List.toFinset_cons,List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,
    bar_empty,under_empty] at hd
  change
    DSep G (S 0) {v} (S 2 ∪ S 3) ∨
    DSep G (S 1) {v} (S 0 ∪ (S 2 ∪ S 3)) ∨
    (DSep G (S 2) {v} (S 0 ∪ S 3) ∧ DSep G (S 0) {v} (S 3) ∧
      DSep G (S 0 ∪ S 2) {v} (S 3)) ∨
    (DSep G (S 0) {v} (S 3) ∧ DSep G (S 0 ∪ S 2) {v} (S 3) ∧
      DSep G (S 0 ∪ (S 1 ∪ S 2)) {v} (S 3)) at hd
  rcases hd with h | h | ⟨_,_,h⟩ | ⟨_,h,_⟩
  · exact .inl h
  · exact .inr h
  · exact .inl (sep_weakunion h)
  · exact .inl (sep_weakunion h)

end RemovalConditions

lemma eval_remove {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (dc : DoCalculus (Fin n) V) (hG : Acyclic G) (hR : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  let S := remove R i v
  have hS : Binding S t y := Aux17.binding_remove hR i v
  obtain ⟨he,hvZ⟩ := Aux17.union_remove hR i v hv
  have hTY := hS.disjoint 0 1 (by decide)
  have hTZ := disjoint_union_right.mpr ⟨hS.disjoint 0 2 (by decide),hS.disjoint 0 3 (by decide)⟩
  have hYZ := disjoint_union_right.mpr ⟨hS.disjoint 1 2 (by decide),hS.disjoint 1 3 (by decide)⟩
  simp only [hS.treatment,hS.outcome,disjoint_singleton_left,mem_singleton] at hTY hTZ hYZ
  have hvT : v ≠ t := by
    have ht := Aux17.binding_disjoint hR
    rw [he] at ht
    exact fun h => ht.2.1 (mem_insert.mpr (.inl h.symm))
  have hvY : v ≠ y := by
    have hy := (Aux17.binding_disjoint hR).2.2
    rw [he,disjoint_insert_right,disjoint_singleton_left] at hy
    exact fun h => hy.1 (mem_singleton.mpr h)
  have hvA : v ∉ S 2 := fun h => hvZ (mem_union_left _ h)
  rw [eval_value,eval_value]
  change value M (R 0) (R 1) (R 2) (R 3) x = value M (S 0) (S 1) (S 2) (S 3) x
  change R 2 ∪ R 3 = insert v (S 2 ∪ S 3) at he
  change v ∉ S 2 ∪ S 3 at hvZ
  rw [hR.treatment,hR.outcome,hS.treatment,hS.outcome,value_cvalue,value_cvalue,he]
  fin_cases i
  · have hs := removal_A_condition (S := S) (v := v) hd
    rw [hS.treatment,hS.outcome] at hs
    have ha : R 2 = insert v (S 2) := by
      change R 2 = insert v (R 2 \ {v})
      change v ∈ R 2 at hv
      rw [sdiff_singleton_eq_erase,insert_erase (show v ∈ _ from hv)]
    rw [ha,cvalue_drop_weight dc M hG hvT.symm
      (by simpa only [← disjoint_singleton_left,hS.treatment] using hS.disjoint 0 2 (by decide))
      hvA hs.1]
    exact cvalue_insert dc M hG (by simpa using hTY) hvT.symm hTZ
      (by simpa using hvY) hvZ hvA (disjoint_singleton_left.mpr hYZ)
      (by simpa only [← singleton_union] using hs.2) x
  · have hs := removal_B_condition (S := S) (v := v) hd
    rw [hS.treatment,hS.outcome] at hs
    have ha : R 2 = S 2 := rfl
    rw [ha]
    exact cvalue_insert dc M hG (by simpa using hTY) hvT.symm hTZ
      (by simpa using hvY) hvZ hvA (disjoint_singleton_left.mpr hYZ)
      (by simpa only [← singleton_union] using hs) x

-- All branches except the two-part step, with arbitrary permitted removals.
def H_basic : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.or (GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2))
    (GraphCond.viaWhole W_3 ![[0], [1], [2]] (C_3.pruned D_3))))) D

lemma sufficient_basic : Formula.SetSufficient F H_basic := by
  intro dc n G hG R t y hR hp
  induction hp with
  | base R hc =>
    rcases hc with hc | hc | hc | hc
    · exact sufficient_core dc n G hG R t y hR hc
    · exact sufficient_step1 dc n G hG R t y hR hc
    · exact sufficient_step2 dc n G hG R t y hR hc
    · exact sufficient_step3 dc n G hG R t y hR hc
  | step R i v hv hd _ ih =>
    intro card M x
    exact (eval_remove (dc n card) hG hR i v hv hd M x).trans
      (ih (Aux17.binding_remove hR i v) card M x)

lemma sufficient_of_step4
    (h4 : Formula.SetSufficient F
      (GraphCond.viaTwo 1 1 W_4 ![[0], [1], [2], [3], [5], [3, 4, 5]] H_4)) :
    Formula.SetSufficient F H := by
  intro dc n G hG R t y hR hp
  induction hp with
  | base R hc =>
    rcases hc with hc | hc | hc | hc | hc
    · exact sufficient_core dc n G hG R t y hR hc
    · exact sufficient_step1 dc n G hG R t y hR hc
    · exact sufficient_step2 dc n G hG R t y hR hc
    · exact sufficient_step3 dc n G hG R t y hR hc
    · exact h4 dc n G hG R t y hR hc
  | step R i v hv hd _ ih =>
    intro card M x
    exact (eval_remove (dc n card) hG hR i v hv hd M x).trans
      (ih (Aux17.binding_remove hR i v) card M x)

noncomputable section FourthStepAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

omit dc hG in
lemma cond_as_ratio (P : (∀ j, V j) → ℝ) (U C : Finset ι) (x : ∀ j, V j)
    (h0 : marg P ∅ x ≠ 0) :
    cond P U C x = cond P (U ∪ C) ∅ x / cond P C ∅ x := by
  simp only [cond,union_empty]
  rw [div_div_div_cancel_right₀ h0]

lemma step4_inner {t : ι} {Y A B C E : Finset ι}
    (hTY : Disjoint ({t} : Finset ι) Y) (hTA : Disjoint {t} A)
    (hTB : Disjoint {t} B) (hTC : Disjoint {t} C) (hTE : Disjoint {t} E)
    (hYA : Disjoint Y A) (hYB : Disjoint Y B) (hYC : Disjoint Y C) (hYE : Disjoint Y E)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAE : Disjoint A E)
    (hBC : Disjoint B C) (hBE : Disjoint B E) (hCE : Disjoint C E)
    (h1 : DSep G Y C (A ∪ (B ∪ (E ∪ {t}))))
    (h2 : DSep (under G B) Y B (A ∪ (E ∪ {t})))
    (h3 : DSep (bar G B) B (A ∪ {t}) ∅)
    (h4 : DSep (bar G B) {t} (B ∪ E) A)
    (x : ∀ j, V j) :
    inner M {t} Y A (B ∪ (C ∪ E)) x = cond (M.doJoint B x) Y (A ∪ E) x := by
  have qAT (z : ∀ j, V j) : cond (M.doJoint B z) ({t} ∪ A) ∅ z =
      cond M.joint ({t} ∪ A) ∅ z := by
    simpa only [bar_empty,empty_union,Model.doJoint_empty,ancestors_empty,sdiff_empty] using
      dc.rule3 G hG M ∅ ({t} ∪ A) B ∅ z z (fun _ _ => rfl)
        (by simp) (by simp) (by simp) (disjoint_union_left.mpr ⟨hTB,hAB⟩)
        (by simp) (by simp) (by simpa only [bar_empty,empty_union,ancestors_empty,sdiff_empty,
          Finset.union_comm] using h3.symm)
  have qA (z : ∀ j, V j) : cond (M.doJoint B z) A ∅ z = cond M.joint A ∅ z := by
    simpa only [bar_empty,empty_union,Model.doJoint_empty,ancestors_empty,sdiff_empty] using
      dc.rule3 G hG M ∅ A B ∅ z z (fun _ _ => rfl)
        (by simp) (by simp) (by simp) hAB (by simp) (by simp)
        (by simpa only [bar_empty,empty_union,ancestors_empty,sdiff_empty] using
          sep_decomp h3.symm subset_union_left Subset.rfl)
  have wt (z : ∀ j, V j) : cond M.joint {t} A z = cond (M.doJoint B z) {t} A z := by
    rw [cond_as_ratio _ _ _ _ (Aux05.joint_pos M ∅ z).ne',
      cond_as_ratio _ _ _ _ (M.marg_doJoint_pos B ∅ z).ne',qAT,qA]
  have reg (z : ∀ j, V j) :
      cond M.joint Y ({t} ∪ (A ∪ (B ∪ (C ∪ E)))) z =
      cond (M.doJoint B z) Y ({t} ∪ (A ∪ E)) z := by
    have e1 : {t} ∪ (A ∪ (B ∪ (C ∪ E))) = C ∪ (A ∪ (B ∪ (E ∪ {t}))) := by
      ext i; simp only [mem_union]; tauto
    rw [e1,Aux05.obs_drop dc hG M hYC
      (by simp only [disjoint_union_right]; exact ⟨hYA,hYB,hYE,hTY.symm⟩)
      (by simp only [disjoint_union_right]; exact ⟨hAC.symm,hBC.symm,hCE,hTC.symm⟩) h1]
    have e2 : A ∪ (B ∪ (E ∪ {t})) = B ∪ (A ∪ (E ∪ {t})) := by
      rw [union_left_comm]
    rw [e2]
    have hh := dc.rule2 G hG M ∅ Y B (A ∪ (E ∪ {t})) z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) hYB
      (by simp only [disjoint_union_right]; exact ⟨hYA,hYE,hTY.symm⟩)
      (by simp only [disjoint_union_right]; exact ⟨hAB.symm,hBE,hTB.symm⟩)
      (by simpa only [bar_empty,empty_union] using h2)
    simpa only [Model.doJoint_empty,empty_union,
      show A ∪ (E ∪ {t}) = {t} ∪ (A ∪ E) by ext i; simp only [mem_union]; tauto] using hh
  have hw (z : ∀ j, V j) :
      cond (M.doJoint B z) {t} A z = cond (M.doJoint B z) {t} (A ∪ E) z := by
    have hs : DSep (bar G B) {t} E (B ∪ A) := by
      have hh : DSep (bar G B) (E ∪ B) {t} A := by
        rw [union_comm E B]; exact h4.symm
      exact (sep_weakunion hh).symm
    have hh := dc.rule1 G hG M B {t} E A z z (fun _ _ => rfl)
      hTB.symm hBE hAB.symm hTE hTA hAE.symm hs
    rw [union_comm E A] at hh
    exact hh.symm
  have he (z : ∀ j, V j) (hz : z ∈ off {t} x) : M.doJoint B z = M.doJoint B x :=
    M.doJoint_congr _ (Aux05.agree_off hTB hz)
  unfold inner
  calc
    _ = ∑ z ∈ off {t} x, cond (M.doJoint B x) {t} (A ∪ E) z *
        cond (M.doJoint B x) Y ({t} ∪ (A ∪ E)) z := by
      exact sum_congr rfl fun z hz => by rw [wt,hw,reg,he z hz]
    _ = _ := Aux17.total_off _ (disjoint_union_right.mpr ⟨hTY,
      disjoint_union_right.mpr ⟨hTA,hTE⟩⟩) x
      (fun z hz => by rw [← he z hz]; exact M.marg_doJoint_pos _ _ _)

end FourthStepAlgebra

noncomputable section WeightedInterventions
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

def wavg (T K : Finset ι) (f : (∀ j, V j) → ℝ) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off K x, cond M.joint K T z * f z

def iavg (t : ι) (Y X W : Finset ι) (x : ∀ j, V j) : ℝ :=
  wavg M {t} (X ∪ W) (fun z => cond (M.doJoint X z) Y W z) x

lemma reg_congr {X Y W : Finset ι} {z x : ∀ j, V j}
    (h : ∀ i ∈ X ∪ (Y ∪ W), z i = x i) :
    cond (M.doJoint X z) Y W z = cond (M.doJoint X x) Y W x := by
  rw [M.doJoint_congr X (fun i hi => h i (mem_union_left _ hi))]
  exact cond_congr _ _ _ (fun i hi => h i (mem_union_right _ hi))

lemma wavg_reduce {T K L : Finset ι} (hLK : L ⊆ K) (hTK : Disjoint T K)
    {f : (∀ j, V j) → ℝ}
    (hf : ∀ z w, (∀ i ∉ K \ L, w i = z i) → f w = f z) (x : ∀ j, V j) :
    wavg M T K f x = wavg M T L f x := by
  have e : K \ L ∪ L = K := sdiff_union_of_subset hLK
  have hd : Disjoint (K \ L) L := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (mem_sdiff.mp hi).2 hj
  unfold wavg
  conv_lhs => rw [← e, Aux05.sum_off_union hd]
  apply sum_congr rfl
  intro z hz
  calc
    _ = (∑ w ∈ off (K \ L) z, cond M.joint ((K \ L) ∪ L) T w) * f z := by
      rw [sum_mul]
      exact sum_congr rfl fun w hw => by rw [hf z w ((mem_filter.mp hw).2)]
    _ = _ := by rw [Aux05.sum_cond_union M.joint hd
      (disjoint_of_subset_left sdiff_subset hTK.symm)]

lemma wavg_insert {t v : ι} {K : Finset ι} (hvK : v ∉ K) (hvt : v ≠ t)
    (f g : (∀ j, V j) → ℝ)
    (hf : ∀ z, (∑ w ∈ off {v} z, cond M.joint {v} ({t} ∪ K) w * f w) = g z)
    (x : ∀ j, V j) :
    wavg M {t} (insert v K) f x = wavg M {t} K g x := by
  unfold wavg
  rw [← singleton_union, Aux05.sum_off_union (disjoint_singleton_left.mpr hvK)]
  apply sum_congr rfl
  intro z hz
  rw [← hf z,mul_sum]
  apply sum_congr rfl
  intro w hw
  have hc := cond_congr M.joint K {t}
    (Aux05.agree_off (by simp [hvK,hvt] : Disjoint ({v} : Finset ι) (K ∪ {t})) hw)
  rw [← Aux17.chain_sets M {v} K {t} w,hc,union_comm K {t}]
  ring

lemma iavg_ignore {t v : ι} {Y X W : Finset ι}
    (hv : v ∉ X ∪ (Y ∪ W)) (ht : Disjoint ({t} : Finset ι) (insert v (X ∪ W)))
    (he : ∀ z, cond (M.doJoint X z) Y (insert v W) z = cond (M.doJoint X z) Y W z)
    (x : ∀ j, V j) :
    iavg M t Y X (insert v W) x = iavg M t Y X W x := by
  have e : X ∪ insert v W = insert v (X ∪ W) := by ext i; simp
  simp only [iavg,e,he]
  apply wavg_reduce M (subset_insert _ _) ht
  intro z w hw
  apply reg_congr M
  intro i hi
  apply hw
  have hne : i ≠ v := fun h => hv (h ▸ hi)
  simp only [mem_sdiff,mem_insert]
  tauto

lemma iavg_chain {t v : ι} {Y X W : Finset ι}
    (hvX : v ∉ X) (hvW : v ∉ W) (hvY : v ∉ Y) (hvt : v ≠ t)
    (hw : ∀ z, cond M.joint {v} ({t} ∪ (X ∪ W)) z =
      cond (M.doJoint X z) {v} W z)
    (x : ∀ j, V j) :
    iavg M t Y X (insert v W) x = iavg M t Y X W x := by
  have e : X ∪ insert v W = insert v (X ∪ W) := by ext i; simp
  unfold iavg
  rw [e]
  apply wavg_insert M (by simp [hvX,hvW]) hvt
  intro z
  have he (w : ∀ j, V j) (hh : w ∈ off {v} z) :
      M.doJoint X w = M.doJoint X z :=
    M.doJoint_congr _ (Aux05.agree_off (by simpa using hvX) hh)
  calc
    _ = ∑ w ∈ off {v} z, cond (M.doJoint X z) {v} W w *
        cond (M.doJoint X z) Y ({v} ∪ W) w := by
      exact sum_congr rfl fun w hh => by rw [hw,he w hh,singleton_union]
    _ = _ := Aux17.total_off _ (by simp [hvY,hvW]) z
      (fun w hh => by rw [← he w hh]; exact M.marg_doJoint_pos _ _ _)

end WeightedInterventions

noncomputable section InterventionRemovals
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

lemma iavg_drop_context {t v : ι} {Y X W : Finset ι}
    (hvX : v ∉ X) (hvW : v ∉ W) (hvY : v ∉ Y) (hvt : v ≠ t)
    (hXY : Disjoint X Y) (hXW : Disjoint X W) (hYW : Disjoint Y W)
    (ht : Disjoint ({t} : Finset ι) (insert v (X ∪ W)))
    (hs : DSep (bar G X) Y {v} (X ∪ W) ∨
      (DSep G {v} {t} (X ∪ W) ∧ DSep (under G X) {v} X W))
    (x : ∀ j, V j) :
    iavg M t Y X (insert v W) x = iavg M t Y X W x := by
  rcases hs with hs | ⟨h1,h2⟩
  · apply iavg_ignore M (by simp [hvX,hvY,hvW]) ht
    intro z
    simpa only [singleton_union] using dc.rule1 G hG M X Y {v} W z z (fun _ _ => rfl)
      hXY (by simpa using hvX) hXW (by simpa using hvY) hYW (by simpa using hvW) hs
  · apply iavg_chain M hvX hvW hvY hvt
    intro z
    rw [Aux05.obs_drop dc hG M (by simpa using hvt)
      (by simp [hvX,hvW]) (by simpa using (disjoint_insert_right.mp ht).2) h1]
    simpa only [bar_empty,empty_union,Model.doJoint_empty] using
      dc.rule2 G hG M ∅ {v} X W z z (fun _ _ => rfl)
        (by simp) (by simp) (by simp) (by simpa using hvX)
        (by simpa using hvW) hXW (by simpa only [bar_empty,empty_union] using h2)

lemma drop_intervention {v : ι} {Y X W : Finset ι}
    (hvX : v ∉ X) (hvW : v ∉ W) (hvY : v ∉ Y)
    (hXY : Disjoint X Y) (hXW : Disjoint X W) (hYW : Disjoint Y W)
    (hs : DSep (bar G X) Y {v} (X ∪ W) ∨
      (v ∉ ancestors G W ∧ DSep (bar G (insert v X)) Y {v} (X ∪ W)))
    (z : ∀ j, V j) :
    cond (M.doJoint (insert v X) z) Y W z = cond (M.doJoint X z) Y W z := by
  rcases hs with hs | ⟨hn,hs⟩
  · have hu : DSep (under (bar G X) {v}) Y {v} (X ∪ W) := by
      apply GF.sep_restrict (fun i => sdiff_subset) Subset.rfl (fun _ h hn => (hn h).elim) hs
    have he := dc.rule2 G hG M X Y {v} W z z (fun _ _ => rfl)
      hXY (by simpa using hvX) hXW (by simpa using hvY) hYW (by simpa using hvW) hu
    have hd := dc.rule1 G hG M X Y {v} W z z (fun _ _ => rfl)
      hXY (by simpa using hvX) hXW (by simpa using hvY) hYW (by simpa using hvW) hs
    rw [union_singleton] at he
    exact he.symm.trans hd
  · have hn' : v ∉ ancestors (bar G X) W :=
      fun h => hn (GF.anc_mono (GF.bar_sub G X) Subset.rfl h)
    have cut : {v} \ ancestors (bar G X) W = {v} :=
      sdiff_eq_self_of_disjoint (by simpa using hn')
    have bars : bar (bar G X) {v} = bar G (insert v X) := by
      funext i; by_cases hi : i = v <;> by_cases hx : i ∈ X <;> simp [bar,hi,hx]
    simpa only [union_singleton] using
      dc.rule3 G hG M X Y {v} W z z (fun _ _ => rfl)
        hXY (by simpa using hvX) hXW (by simpa using hvY) hYW (by simpa using hvW)
        (by rw [cut,bars]; exact hs)

lemma iavg_drop_intervention {t v : ι} {Y X W : Finset ι}
    (hvX : v ∉ X) (hvW : v ∉ W) (hvY : v ∉ Y)
    (hXY : Disjoint X Y) (hXW : Disjoint X W) (hYW : Disjoint Y W)
    (ht : Disjoint ({t} : Finset ι) (insert v (X ∪ W)))
    (hs : DSep (bar G X) Y {v} (X ∪ W) ∨
      (v ∉ ancestors G W ∧ DSep (bar G (insert v X)) Y {v} (X ∪ W)))
    (x : ∀ j, V j) :
    iavg M t Y (insert v X) W x = iavg M t Y X W x := by
  simp only [iavg,insert_union,drop_intervention M dc hG hvX hvW hvY hXY hXW hYW hs]
  apply wavg_reduce M (subset_insert _ _) ht
  intro z w hw
  apply reg_congr M
  intro i hi
  apply hw
  have hne : i ≠ v := fun h => by subst i; simpa [hvX,hvY,hvW] using hi
  simp only [mem_sdiff,mem_insert]
  tauto

def eavg (t : ι) (Y K : Finset ι) (x : ∀ j, V j) : ℝ :=
  wavg M {t} K (fun z => cond (M.doJoint {t} z) Y K z) x

lemma eavg_remove {t v : ι} {Y K : Finset ι}
    (htY : Disjoint ({t} : Finset ι) Y) (htK : t ∉ K)
    (hvY : v ∉ Y) (hvK : v ∉ K) (hvt : v ≠ t) (hYK : Disjoint Y K)
    (hs : DSep (bar G {t}) Y {v} (K ∪ {t}) ∨ DSep (under G {t}) {v} {t} K)
    (x : ∀ j, V j) : eavg M t Y (insert v K) x = eavg M t Y K x := by
  rcases hs with hs | hs
  · have hd (z : ∀ j, V j) : cond (M.doJoint {t} z) Y (insert v K) z =
        cond (M.doJoint {t} z) Y K z := by
      simpa only [singleton_union] using dc.rule1 G hG M {t} Y {v} K z z (fun _ _ => rfl)
        htY (by simpa using hvt.symm) (by simpa using htK)
        (by simpa using hvY) hYK (by simpa using hvK) (by simpa only [union_comm K {t}] using hs)
    simp only [eavg,hd]
    apply wavg_reduce M (subset_insert _ _) (by simp [htK,hvt.symm])
    intro z w hw
    apply reg_congr M
    intro i hi
    apply hw
    have hne : i ≠ v := fun h => by subst i; simpa [hvt,hvY,hvK] using hi
    simp only [mem_sdiff,mem_insert]; tauto
  · unfold eavg
    apply wavg_insert M hvK hvt
    intro z
    have he (w : ∀ j, V j) (hh : w ∈ off {v} z) : M.doJoint {t} w = M.doJoint {t} z :=
      M.doJoint_congr _ (Aux05.agree_off (by simpa using hvt) hh)
    have hw (w : ∀ j, V j) : cond M.joint {v} ({t} ∪ K) w =
        cond (M.doJoint {t} w) {v} K w := by
      simpa only [bar_empty,empty_union,Model.doJoint_empty] using
        dc.rule2 G hG M ∅ {v} {t} K w w (fun _ _ => rfl)
          (by simp) (by simp) (by simp) (by simpa using hvt)
          (by simpa using hvK) (by simpa using htK)
          (by simpa only [bar_empty,empty_union] using hs)
    calc
      _ = ∑ w ∈ off {v} z, cond (M.doJoint {t} z) {v} K w *
          cond (M.doJoint {t} z) Y ({v} ∪ K) w := by
        exact sum_congr rfl fun w hh => by rw [hw,he w hh,singleton_union]
      _ = _ := Aux17.total_off _ (by simp [hvY,hvK]) z
        (fun w hh => by rw [← he w hh]; exact M.marg_doJoint_pos _ _ _)

end InterventionRemovals

set_option maxHeartbeats 200000

lemma terminal_removal_condition {n : ℕ} {G : Graph (Fin n)}
    {S : Fin 4 → Finset (Fin n)} {v : Fin n} (i : Fin 2)
    (hd : (D_4_1 i).HoldsSets G (Fin.snoc S {v})) :
    DSep (bar G (S 0)) (S 1) {v} (S 2 ∪ (S 3 ∪ S 0)) ∨
      DSep (under G (S 0)) {v} (S 0) (S 2 ∪ S 3) := by
  have he : D_4_1 i = D_4_1 0 := by fin_cases i <;> rfl
  rw [he] at hd
  simp only [D_4_1,Matrix.cons_val_zero,Crit.HoldsSets,
    Mut.graphSets,roleUnion,List.toFinset_cons,List.toFinset_nil,biUnion_insert,
    biUnion_empty,union_empty,bar_empty,under_empty] at hd
  exact hd

lemma fourth_D0 {n : ℕ} {G : Graph (Fin n)}
    {S : Fin 6 → Finset (Fin n)} {v : Fin n}
    (hd : (D_4 0).HoldsSets G (Fin.snoc S {v})) :
    DSep (bar G (S 3)) (S 1) {v} (S 2 ∪ (S 3 ∪ S 4)) ∨
      (DSep G {v} (S 5 ∪ S 0) (S 2 ∪ (S 3 ∪ S 4)) ∧
        DSep (under G (S 3)) {v} (S 3) (S 2 ∪ S 4)) := by
  simp only [D_4,Matrix.cons_val_zero,Crit.HoldsSets,Mut.graphSets,roleUnion,
    List.toFinset_cons,List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,
    bar_empty,under_empty] at hd
  exact hd

lemma fourth_D1 {n : ℕ} {G : Graph (Fin n)}
    {S : Fin 6 → Finset (Fin n)} {v : Fin n}
    (hd : (D_4 1).HoldsSets G (Fin.snoc S {v})) :
    DSep (bar G (S 3)) (S 1) {v} (S 2 ∪ (S 3 ∪ S 4)) ∨
      ((¬ ∃ w ∈ ({v} : Finset (Fin n)), w ∈ ancestors G (S 2)) ∧
       (¬ ∃ w ∈ ({v} : Finset (Fin n)), w ∈ ancestors G (S 4))) ∧
       DSep (bar G (S 3 ∪ {v})) (S 1) {v} (S 2 ∪ (S 3 ∪ S 4)) := by
  simp only [D_4,Matrix.cons_val_one,Matrix.cons_val_zero,Crit.HoldsSets,Mut.graphSets,roleUnion,
    List.toFinset_cons,List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,
    bar_empty,under_empty] at hd
  exact hd

lemma fourth_D2 {n : ℕ} {G : Graph (Fin n)}
    {S : Fin 6 → Finset (Fin n)} {v : Fin n}
    (hd : (D_4 2).HoldsSets G (Fin.snoc S {v})) :
    DSep (bar G (S 3)) (S 1) {v} (S 2 ∪ (S 3 ∪ S 4)) ∨
      ((¬ ∃ w ∈ S 2, w ∈ ancestors G (S 2)) ∧
        DSep G {v} (S 0) (S 3 ∪ S 4) ∧ DSep (under G (S 3)) {v} (S 3) (S 4)) := by
  simp only [D_4,Matrix.cons_val_two,Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.head_cons,Matrix.tail_cons,Crit.HoldsSets,Mut.graphSets,roleUnion,
    List.toFinset_cons,List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,
    bar_empty,under_empty] at hd
  exact hd

lemma fourth_D3 {n : ℕ} {G : Graph (Fin n)}
    {S : Fin 6 → Finset (Fin n)} {v : Fin n}
    (hd : (D_4 3).HoldsSets G (Fin.snoc S {v})) : False := by
  exact hd

lemma eavg_pruned {n : ℕ} {G : Graph (Fin n)}
    {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    {R : Fin 4 → Finset (Fin n)} {t y : Fin n} (hR : Binding R t y)
    (hc : C_4_1.pruned D_4_1 n G R) (x : ∀ j, V j) :
    eavg M t {y} (R 2 ∪ R 3) x = M.effect t y x := by
  induction hc with
  | base R hc =>
    simp only [C_4_1,Crit.HoldsSets,Mut.graphSets,roleUnion,
      List.toFinset_nil,biUnion_empty,bar_empty,under_empty] at hc
    have e2 : R 2 = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => hc.1 ⟨v,hv,GF.anc_seed _ _ hv⟩
    have e3 : R 3 = ∅ := eq_empty_iff_forall_notMem.mpr fun v hv => hc.2 ⟨v,hv,GF.anc_seed _ _ hv⟩
    rw [e2,e3,union_empty,M.effect_eq_cond hG]
    simp only [eavg,wavg,off_empty,sum_singleton]
    rw [show cond M.joint ∅ {t} x = 1 by
      simp only [cond,empty_union]; exact div_self (Aux05.joint_pos M {t} x).ne',one_mul]
  | step R i v hv hd _ ih =>
    let S := remove R i v
    have hS : Binding S t y := Aux17.binding_remove hR i v
    obtain ⟨he,hvK⟩ := Aux17.union_remove hR i v hv
    have htK := (Aux17.binding_disjoint hS).2.1
    have hyK := (Aux17.binding_disjoint hS).2.2
    have hvT : v ≠ t := by
      have ht := (Aux17.binding_disjoint hR).2.1
      rw [he] at ht
      exact fun h => ht (mem_insert.mpr (.inl h.symm))
    have hvY : v ≠ y := by
      have hy := (Aux17.binding_disjoint hR).2.2
      rw [he,disjoint_insert_right] at hy
      exact fun h => hy.1 (by simpa using h)
    change (D_4_1 i).HoldsSets G (Fin.snoc S {v}) at hd
    have hs0 := terminal_removal_condition (S := S) i hd
    have hs : DSep (bar G {t}) {y} {v} ((S 2 ∪ S 3) ∪ {t}) ∨
        DSep (under G {t}) {v} {t} (S 2 ∪ S 3) := by
      simpa only [hS.treatment,hS.outcome,union_assoc] using hs0
    rw [he]
    have hTY : Disjoint ({t} : Finset (Fin n)) {y} := by
      rw [← hR.treatment,← hR.outcome]
      exact hR.disjoint 0 1 (by decide)
    exact (eavg_remove M dc hG hTY htK (by simpa using hvY) hvK hvT
      (by simpa only [hS.outcome] using hyK) hs x).trans (ih hS)

noncomputable section TerminalExchange
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

lemma terminal_exchange {t : ι} {Y B W : Finset ι}
    (hTY : Disjoint ({t} : Finset ι) Y) (hTB : Disjoint {t} B) (hTW : Disjoint {t} W)
    (hYB : Disjoint Y B) (hYW : Disjoint Y W) (hBW : Disjoint B W)
    (hs : ((t ∉ ancestors (bar G B) W ∧
        DSep (bar G (B ∪ {t})) Y {t} (B ∪ W)) ∨
        DSep (bar G B) Y {t} (B ∪ W)) ∧
        DSep (under (bar G {t}) B) Y B ({t} ∪ W))
    (x : ∀ j, V j) :
    iavg M t Y B W x = eavg M t Y (B ∪ W) x := by
  have drop (z : ∀ j, V j) :
      cond (M.doJoint (B ∪ {t}) z) Y W z = cond (M.doJoint B z) Y W z := by
    rcases hs.1 with ⟨hn,hd⟩ | hd
    · have cut : {t} \ ancestors (bar G B) W = {t} :=
        sdiff_eq_self_of_disjoint (by simpa using hn)
      have bars : bar (bar G B) {t} = bar G (B ∪ {t}) := by
        funext i; by_cases hi : i ∈ B <;> by_cases ht : i = t <;> simp [bar,hi,ht]
      exact dc.rule3 G hG M B Y {t} W z z (fun _ _ => rfl)
        hYB.symm hTB.symm hBW hTY.symm hYW hTW (by rw [cut,bars]; exact hd)
    · simpa only [union_singleton] using drop_intervention M dc hG
        (by simpa using hTB) (by simpa using hTW) (by simpa using hTY)
        hYB.symm hBW hYW (.inl hd) z
  have reg (z : ∀ j, V j) :
      cond (M.doJoint {t} z) Y (B ∪ W) z = cond (M.doJoint B z) Y W z := by
    have he := dc.rule2 G hG M {t} Y B W z z (fun _ _ => rfl)
      hTY hTB hTW hYB hYW hBW hs.2
    rw [union_comm {t} B,drop] at he
    exact he
  unfold iavg eavg wavg
  exact sum_congr rfl fun z _ => congrArg (fun a => cond M.joint (B ∪ W) {t} z * a) (reg z).symm

end TerminalExchange

section BindingTools
variable {k n : ℕ} {R S : Fin (k+2) → Finset (Fin n)} {t y : Fin n}

lemma binding_shrink (hR : Binding R t y) (h0 : S 0 = R 0) (h1 : S 1 = R 1)
    (hsub : ∀ j, S j ⊆ R j) : Binding S t y where
  treatment := h0.trans hR.treatment
  outcome := h1.trans hR.outcome
  disjoint i j hn := disjoint_of_subset_left (hsub i)
    (disjoint_of_subset_right (hsub j) (hR.disjoint i j hn))

lemma binding_remove_general (hR : Binding R t y) (i : Fin k) (v : Fin n) :
    Binding (remove R i v) t y := by
  apply binding_shrink hR
  · have hn : (0 : Fin (k+2)) ≠ i.succ.succ := by intro h; have := congrArg Fin.val h; simp at this
    simp [remove,hn]
  · have hn : (1 : Fin (k+2)) ≠ i.succ.succ := by intro h; have := congrArg Fin.val h; simp at this
    simp [remove,hn]
  · intro j
    unfold remove
    by_cases hj : j = i.succ.succ
    · subst j; simp only [Function.update_self]; exact sdiff_subset
    · simpa only [Function.update_of_ne hj] using (Subset.rfl : R j ⊆ R j)

lemma binding_isolate_set (hR : Binding R t y) (i : Fin k)
    (L : Finset (Fin n)) (hL : L ⊆ R i.succ.succ) :
    Binding (isolateSet R i L) t y := by
  have hsmall : Binding (Function.update R i.succ.succ (R i.succ.succ \ L)) t y := by
    apply binding_shrink hR
    · have hn : (0 : Fin (k+2)) ≠ i.succ.succ := by intro h; have := congrArg Fin.val h; simp at this
      simp [hn]
    · have hn : (1 : Fin (k+2)) ≠ i.succ.succ := by intro h; have := congrArg Fin.val h; simp at this
      simp [hn]
    · intro j
      by_cases hj : j = i.succ.succ
      · subst j; simp only [Function.update_self]; exact sdiff_subset
      · simpa only [Function.update_of_ne hj] using (Subset.rfl : R j ⊆ R j)
  refine ⟨?_,?_,?_⟩
  · change (isolateSet R i L) (0 : Fin (k+2)).castSucc = {t}
    simpa only [isolateSet,Fin.snoc_castSucc] using hsmall.treatment
  · change (isolateSet R i L) (1 : Fin (k+2)).castSucc = {y}
    simpa only [isolateSet,Fin.snoc_castSucc] using hsmall.outcome
  · intro a b
    refine Fin.lastCases ?_ (fun a => ?_) a
    · refine Fin.lastCases ?_ (fun b => ?_) b
      · intro hab; exact (hab rfl).elim
      · intro hab
        simp only [isolateSet,Fin.snoc_last,Fin.snoc_castSucc]
        by_cases hb : b = i.succ.succ
        · subst b
          simp only [Function.update_self]
          exact disjoint_left.mpr fun v hv hw => (mem_sdiff.mp hw).2 hv
        · rw [Function.update_of_ne hb]
          exact disjoint_of_subset_left hL (hR.disjoint _ _ (Ne.symm hb))
    · refine Fin.lastCases ?_ (fun b => ?_) b
      · intro hab
        simp only [isolateSet,Fin.snoc_last,Fin.snoc_castSucc]
        by_cases ha : a = i.succ.succ
        · subst a
          simp only [Function.update_self]
          exact disjoint_left.mpr fun v hv hw => (mem_sdiff.mp hv).2 hw
        · rw [Function.update_of_ne ha]
          exact disjoint_of_subset_right hL (hR.disjoint _ _ ha)
      · intro hab
        simp only [isolateSet,Fin.snoc_castSucc]
        exact hsmall.disjoint a b (fun h => hab (congrArg Fin.castSucc h))

end BindingTools

lemma terminal_base {n : ℕ} {G : Graph (Fin n)}
    {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    {R : Fin 6 → Finset (Fin n)} {t y : Fin n}
    (hR : Binding (fun j : Fin 5 => R j.castSucc) t y)
    (hc : (GraphCond.viaWhole W_4_1 ![[0], [1], [3], [2, 4]] (C_4_1.pruned D_4_1)) n G R)
    (x : ∀ j, V j) :
    iavg M t {y} (R 3) (R 2 ∪ R 4) x = M.effect t y x := by
  obtain ⟨hw,hc⟩ := hc
  have ht : R 0 = {t} := hR.treatment
  have hy : R 1 = {y} := hR.outcome
  have hd (i j : Fin 5) (hn : i ≠ j) : Disjoint (R i.castSucc) (R j.castSucc) := hR.disjoint i j hn
  have hTY : Disjoint ({t} : Finset (Fin n)) {y} := by rw [← ht,← hy]; exact hd 0 1 (by decide)
  have hTB : Disjoint ({t} : Finset (Fin n)) (R 3) := by rw [← ht]; exact hd 0 3 (by decide)
  have hTW : Disjoint ({t} : Finset (Fin n)) (R 2 ∪ R 4) := by
    rw [← ht]; exact disjoint_union_right.mpr ⟨hd 0 2 (by decide),hd 0 4 (by decide)⟩
  have hYB : Disjoint ({y} : Finset (Fin n)) (R 3) := by rw [← hy]; exact hd 1 3 (by decide)
  have hYW : Disjoint ({y} : Finset (Fin n)) (R 2 ∪ R 4) := by
    rw [← hy]; exact disjoint_union_right.mpr ⟨hd 1 2 (by decide),hd 1 4 (by decide)⟩
  have hBW : Disjoint (R 3) (R 2 ∪ R 4) :=
    disjoint_union_right.mpr ⟨hd 3 2 (by decide),hd 3 4 (by decide)⟩
  simp only [W_4_1,Crit.HoldsSets,Mut.graphSets,roleUnion,
    List.toFinset_cons,List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,
    bar_empty,under_empty,ht,hy] at hw
  have hs : ((t ∉ ancestors (bar G (R 3)) (R 2 ∪ R 4) ∧
      DSep (bar G (R 3 ∪ {t})) {y} {t} (R 3 ∪ (R 2 ∪ R 4))) ∨
      DSep (bar G (R 3)) {y} {t} (R 3 ∪ (R 2 ∪ R 4))) ∧
      DSep (under (bar G {t}) (R 3)) {y} (R 3) ({t} ∪ (R 2 ∪ R 4)) := by
    constructor
    · rcases hw.1 with ⟨⟨ha,hb⟩,h⟩ | h
      · refine .inl ⟨?_,?_⟩
        · intro hm
          have hu : ancestors (bar G (R 3)) (R 2 ∪ R 4) ⊆
              ancestors (bar G (R 3)) (R 2) ∪ ancestors (bar G (R 3)) (R 4) := by
            intro v hv
            apply GF.anc_ind (P := fun u => u ∈ ancestors (bar G (R 3)) (R 2) ∪
              ancestors (bar G (R 3)) (R 4)) ?_ ?_ hv
            · intro u hh
              rcases mem_union.mp hh with hh | hh
              · exact mem_union_left _ (GF.anc_seed _ _ hh)
              · exact mem_union_right _ (GF.anc_seed _ _ hh)
            · intro u hh v hv
              rcases mem_union.mp hh with hh | hh
              · exact mem_union_left _ (GF.anc_parent hh hv)
              · exact mem_union_right _ (GF.anc_parent hh hv)
          have hm := hu hm
          rcases mem_union.mp hm with hm | hm
          · exact ha ⟨t,by simp,hm⟩
          · exact hb ⟨t,by simp,hm⟩
        · simpa only [union_assoc,union_left_comm,union_comm] using h
      · exact .inr (by simpa only [union_assoc,union_left_comm,union_comm] using h)
    · simpa only [union_assoc,union_left_comm,union_comm] using hw.2
  rw [terminal_exchange M dc hG hTY hTB hTW hYB hYW hBW hs]
  let S : Fin 4 → Finset (Fin n) := ![{t},{y},R 3,R 2 ∪ R 4]
  have he : regroup ![[0], [1], [3], [2, 4]] R = S := by
    funext i; fin_cases i <;> simp [regroup,roleUnion,S,ht,hy]
  rw [he] at hc
  have hS : Binding S t y := by
    refine ⟨rfl,rfl,?_⟩
    have hYT := hTY.symm
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [S,disjoint_comm]
  exact eavg_pruned M dc hG hS hc x

lemma binding_removed_apart {k n : ℕ} {R : Fin (k+2) → Finset (Fin n)} {t y : Fin n}
    (hR : Binding R t y) (i : Fin k) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (j : Fin (k+2)) : v ∉ remove R i v j := by
  by_cases hj : j = i.succ.succ
  · subst j; simp [remove]
  · rw [remove,Function.update_of_ne hj]
    exact disjoint_left.mp (hR.disjoint _ _ (Ne.symm hj)) hv

lemma truncated_binding_remove {n : ℕ} {R : Fin 6 → Finset (Fin n)} {t y : Fin n}
    (hR : Binding (fun j : Fin 5 => R j.castSucc) t y) (i : Fin 4) (v : Fin n) :
    Binding (fun j : Fin 5 => remove R i v j.castSucc) t y := by
  apply binding_shrink hR
  · have hn : (0 : Fin 6) ≠ i.succ.succ := by intro h; have := congrArg Fin.val h; simp at this
    simp [remove,hn]
  · have hn : (1 : Fin 6) ≠ i.succ.succ := by intro h; have := congrArg Fin.val h; simp at this
    simp [remove,hn]
  · intro j
    unfold remove
    by_cases hj : j.castSucc = i.succ.succ
    · rw [hj,Function.update_self]; exact sdiff_subset
    · simpa only [Function.update_of_ne hj] using (Subset.rfl : R j.castSucc ⊆ R j.castSucc)

lemma fourth_remove {n : ℕ} {G : Graph (Fin n)}
    {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    {R : Fin 6 → Finset (Fin n)} {t y : Fin n}
    (hR : Binding (fun j : Fin 5 => R j.castSucc) t y)
    (i : Fin 4) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D_4 i).HoldsSets G (isolateRole R i v)) (x : ∀ j, V j) :
    iavg M t {y} (R 3) (R 2 ∪ R 4) x =
      iavg M t {y} (remove R i v 3) (remove R i v 2 ∪ remove R i v 4) x := by
  let S := remove R i v
  have hS : Binding (fun j : Fin 5 => S j.castSucc) t y := truncated_binding_remove hR i v
  have ht : S 0 = {t} := hS.treatment
  have hy : S 1 = {y} := hS.outcome
  have hTY : Disjoint ({t} : Finset (Fin n)) {y} := by
    rw [← ht,← hy]; exact hS.disjoint 0 1 (by decide)
  have hTB : Disjoint ({t} : Finset (Fin n)) (S 3) := by
    rw [← ht]; exact hS.disjoint 0 3 (by decide)
  have hTW : Disjoint ({t} : Finset (Fin n)) (S 2 ∪ S 4) := by
    rw [← ht]; exact disjoint_union_right.mpr ⟨hS.disjoint 0 2 (by decide),hS.disjoint 0 4 (by decide)⟩
  have hYB : Disjoint ({y} : Finset (Fin n)) (S 3) := by
    rw [← hy]; exact hS.disjoint 1 3 (by decide)
  have hYW : Disjoint ({y} : Finset (Fin n)) (S 2 ∪ S 4) := by
    rw [← hy]; exact disjoint_union_right.mpr ⟨hS.disjoint 1 2 (by decide),hS.disjoint 1 4 (by decide)⟩
  have hBW : Disjoint (S 3) (S 2 ∪ S 4) :=
    disjoint_union_right.mpr ⟨hS.disjoint 3 2 (by decide),hS.disjoint 3 4 (by decide)⟩
  change iavg M t {y} (R 3) (R 2 ∪ R 4) x = iavg M t {y} (S 3) (S 2 ∪ S 4) x
  fin_cases i <;> simp only [Fin.succ_mk, Fin.castSucc_mk] at *
  · have hv' : v ∈ (fun j : Fin 5 => R j.castSucc) (0 : Fin 3).succ.succ := hv
    have hfar (j : Fin 5) : v ∉ S j.castSucc := by
      have hh := binding_removed_apart hR 0 v hv' j
      by_cases hj : j = 2
      · subst j; simpa [S,remove] using hh
      · have hj6 : j.castSucc ≠ (2 : Fin 6) := fun h => hj (by
          apply Fin.ext
          exact congrArg (fun a : Fin 6 => a.val) h)
        change v ∉ Function.update R (2 : Fin 6) (R 2 \ {v}) j.castSucc
        rw [Function.update_of_ne hj6]
        change v ∉ Function.update (fun j : Fin 5 => R j.castSucc)
          (2 : Fin 5) (R 2 \ {v}) j at hh
        rw [Function.update_of_ne hj] at hh
        exact hh
    have hvT : v ≠ t := by
      have h : v ∉ S 0 := hfar 0
      simpa only [ht,mem_singleton] using h
    have hvY : v ∉ ({y} : Finset (Fin n)) := by
      have h : v ∉ S 1 := hfar 1
      simpa only [hy] using h
    have hvB : v ∉ S 3 := hfar 3
    have hvW : v ∉ S 2 ∪ S 4 := by
      exact fun h => (mem_union.mp h).elim (hfar 2) (hfar 4)
    have eA : R 2 = insert v (S 2) := by
      change R 2 = insert v (R 2 \ {v}); rw [sdiff_singleton_eq_erase,insert_erase (show v ∈ R 2 from hv)]
    have eB : R 3 = S 3 := rfl
    have eC : R 4 = S 4 := rfl
    rw [eA,eB,eC,insert_union]
    apply iavg_drop_context M dc hG hvB hvW hvY hvT hYB.symm hBW hYW
      (by simp only [disjoint_singleton_left,mem_insert,mem_union];
          exact not_or.mpr ⟨hvT.symm,not_or.mpr ⟨by simpa using hTB,by simpa using hTW⟩⟩)
    have hd := fourth_D0 (S := S) hd
    rw [ht,hy] at hd
    rcases hd with hd | ⟨h1,h2⟩
    · exact .inl (by simpa only [union_assoc,union_left_comm,union_comm] using hd)
    · refine .inr ⟨?_,h2⟩
      simpa only [union_assoc,union_left_comm,union_comm] using
        (sep_decomp h1 Subset.rfl subset_union_right)
  · have hv' : v ∈ (fun j : Fin 5 => R j.castSucc) (1 : Fin 3).succ.succ := hv
    have hfar (j : Fin 5) : v ∉ S j.castSucc := by
      have hh := binding_removed_apart hR 1 v hv' j
      by_cases hj : j = 3
      · subst j; simpa [S,remove] using hh
      · have hj6 : j.castSucc ≠ (3 : Fin 6) := fun h => hj (by
          apply Fin.ext
          exact congrArg (fun a : Fin 6 => a.val) h)
        change v ∉ Function.update R (3 : Fin 6) (R 3 \ {v}) j.castSucc
        rw [Function.update_of_ne hj6]
        change v ∉ Function.update (fun j : Fin 5 => R j.castSucc)
          (3 : Fin 5) (R 3 \ {v}) j at hh
        rw [Function.update_of_ne hj] at hh
        exact hh
    have hvT : v ≠ t := by
      have h : v ∉ S 0 := hfar 0
      simpa only [ht,mem_singleton] using h
    have hvY : v ∉ ({y} : Finset (Fin n)) := by
      have h : v ∉ S 1 := hfar 1
      simpa only [hy] using h
    have hvB : v ∉ S 3 := hfar 3
    have hvW : v ∉ S 2 ∪ S 4 := by
      exact fun h => (mem_union.mp h).elim (hfar 2) (hfar 4)
    have eA : R 2 = S 2 := rfl
    have eB : R 3 = insert v (S 3) := by
      change R 3 = insert v (R 3 \ {v}); rw [sdiff_singleton_eq_erase,insert_erase (show v ∈ R 3 from hv)]
    have eC : R 4 = S 4 := rfl
    rw [eA,eB,eC]
    apply iavg_drop_intervention M dc hG hvB hvW hvY hYB.symm hBW hYW
      (by simp only [disjoint_singleton_left,mem_insert,mem_union];
          exact not_or.mpr ⟨hvT.symm,not_or.mpr ⟨by simpa using hTB,by simpa using hTW⟩⟩)
    have hd := fourth_D1 (S := S) hd
    rw [hy] at hd
    rcases hd with hd | ⟨⟨ha,hc⟩,hd⟩
    · exact .inl (by simpa only [union_assoc,union_left_comm,union_comm] using hd)
    · refine .inr ⟨?_,?_⟩
      · intro hm
        have hm' : v ∈ ancestors G (S 2) ∨ v ∈ ancestors G (S 4) := by
          apply GF.anc_ind (P := fun u => u ∈ ancestors G (S 2) ∨ u ∈ ancestors G (S 4)) ?_ ?_ hm
          · intro u hu
            rcases mem_union.mp hu with h | h
            · exact .inl (GF.anc_seed _ _ h)
            · exact .inr (GF.anc_seed _ _ h)
          · rintro u (h | h) w hw
            · exact .inl (GF.anc_parent h hw)
            · exact .inr (GF.anc_parent h hw)
        rcases hm' with hm | hm
        · exact ha ⟨v,by simp,hm⟩
        · exact hc ⟨v,by simp,hm⟩
      · simpa only [union_singleton,union_assoc,union_left_comm,union_comm] using hd
  · have hv' : v ∈ (fun j : Fin 5 => R j.castSucc) (2 : Fin 3).succ.succ := hv
    have hfar (j : Fin 5) : v ∉ S j.castSucc := by
      have hh := binding_removed_apart hR 2 v hv' j
      by_cases hj : j = 4
      · subst j; simpa [S,remove] using hh
      · have hj6 : j.castSucc ≠ (4 : Fin 6) := fun h => hj (by
          apply Fin.ext
          exact congrArg (fun a : Fin 6 => a.val) h)
        change v ∉ Function.update R (4 : Fin 6) (R 4 \ {v}) j.castSucc
        rw [Function.update_of_ne hj6]
        change v ∉ Function.update (fun j : Fin 5 => R j.castSucc)
          (4 : Fin 5) (R 4 \ {v}) j at hh
        rw [Function.update_of_ne hj] at hh
        exact hh
    have hvT : v ≠ t := by
      have h : v ∉ S 0 := hfar 0
      simpa only [ht,mem_singleton] using h
    have hvY : v ∉ ({y} : Finset (Fin n)) := by
      have h : v ∉ S 1 := hfar 1
      simpa only [hy] using h
    have hvB : v ∉ S 3 := hfar 3
    have hvW : v ∉ S 2 ∪ S 4 := by
      exact fun h => (mem_union.mp h).elim (hfar 2) (hfar 4)
    have eA : R 2 = S 2 := rfl
    have eB : R 3 = S 3 := rfl
    have eC : R 4 = insert v (S 4) := by
      change R 4 = insert v (R 4 \ {v}); rw [sdiff_singleton_eq_erase,insert_erase (show v ∈ R 4 from hv)]
    rw [eA,eB,eC]
    have eW : S 2 ∪ insert v (S 4) = insert v (S 2 ∪ S 4) := by ext w; simp
    rw [eW]
    apply iavg_drop_context M dc hG hvB hvW hvY hvT hYB.symm hBW hYW
      (by simp only [disjoint_singleton_left,mem_insert,mem_union];
          exact not_or.mpr ⟨hvT.symm,not_or.mpr ⟨by simpa using hTB,by simpa using hTW⟩⟩)
    have hd := fourth_D2 (S := S) hd
    rw [ht,hy] at hd
    rcases hd with hd | ⟨ha,h1,h2⟩
    · exact .inl (by simpa only [union_assoc,union_left_comm,union_comm] using hd)
    · have ea : S 2 = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw => ha ⟨w,hw,GF.anc_seed _ _ hw⟩
      exact .inr (by simpa only [ea,empty_union] using (And.intro h1 h2))
  · exact (fourth_D3 (S := S) hd).elim

lemma fourth_pruned {n : ℕ} {G : Graph (Fin n)}
    {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    {R : Fin 6 → Finset (Fin n)} {t y : Fin n}
    (hR : Binding (fun j : Fin 5 => R j.castSucc) t y) (hc : H_4 n G R)
    (x : ∀ j, V j) : iavg M t {y} (R 3) (R 2 ∪ R 4) x = M.effect t y x := by
  induction hc with
  | base R hc =>
    rcases hc with hc | hc
    · exact hc.elim
    · exact terminal_base M dc hG hR hc x
  | step R i v hv hd _ ih =>
    exact (fourth_remove M dc hG hR i v hv hd x).trans
      (ih (truncated_binding_remove hR i v))

noncomputable section InitialStep
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

lemma iavg_reduce {t : ι} {Y X W K : Finset ι}
    (hs : X ∪ W ⊆ K) (ht : Disjoint ({t} : Finset ι) K) (hy : Disjoint Y K)
    (x : ∀ j, V j) :
    wavg M {t} K (fun z => cond (M.doJoint X z) Y W z) x = iavg M t Y X W x := by
  apply wavg_reduce M hs ht
  intro z w hw
  apply reg_congr M
  intro i hi
  apply hw
  intro hh
  obtain ⟨hk,hl⟩ := mem_sdiff.mp hh
  rcases mem_union.mp hi with hi | hi
  · exact hl (mem_union_left _ hi)
  · rcases mem_union.mp hi with hi | hi
    · exact disjoint_left.mp hy hi hk
    · exact hl (mem_union_right _ hi)

end InitialStep

lemma sufficient_step4 : Formula.SetSufficient F
    (GraphCond.viaTwo 1 1 W_4 ![[0], [1], [2], [3], [5], [3, 4, 5]] H_4) := by
  intro dc n G hG R t y hR hc card M x
  obtain ⟨L,hL,E,hE,hw,hc⟩ := hc
  let R' := isolateSet (isolateSet R 1 L) (1 : Fin 3) E
  have hb : Binding R' t y := binding_isolate_set (binding_isolate_set hR 1 L hL) 1 E hE
  have ht : R' 0 = {t} := hb.treatment
  have hy : R' 1 = {y} := hb.outcome
  have ht0 : R 0 = R' 0 := rfl
  have hy0 : R 1 = R' 1 := rfl
  have ha0 : R 2 = R' 2 := rfl
  have hz0 : R 3 = R' 3 ∪ (R' 4 ∪ R' 5) := by
    have hE' : E ⊆ R 3 \ L := hE
    change R 3 = ((R 3 \ L) \ E) ∪ (L ∪ E)
    ext i
    have hLi := hL (x := i)
    have hEi := hE' (x := i)
    simp only [mem_union,mem_sdiff] at *
    tauto
  have hd (i j : Fin 6) (hn : i ≠ j) : Disjoint (R' i) (R' j) := hb.disjoint i j hn
  have hw' : W_4.HoldsSets G R' := hw
  simp only [W_4,Crit.HoldsSets,Mut.graphSets,roleUnion,
    List.toFinset_cons,List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,
    bar_empty,under_empty,ht,hy] at hw'
  have hin (z : ∀ j, Fin (card j)) :
      inner M {t} {y} (R' 2) (R' 3 ∪ (R' 4 ∪ R' 5)) z =
        cond (M.doJoint (R' 3) z) {y} (R' 2 ∪ R' 5) z := by
    apply step4_inner M (dc n card) hG
    · rw [← ht,← hy]; exact hd 0 1 (by decide)
    · rw [← ht]; exact hd 0 2 (by decide)
    · rw [← ht]; exact hd 0 3 (by decide)
    · rw [← ht]; exact hd 0 4 (by decide)
    · rw [← ht]; exact hd 0 5 (by decide)
    · rw [← hy]; exact hd 1 2 (by decide)
    · rw [← hy]; exact hd 1 3 (by decide)
    · rw [← hy]; exact hd 1 4 (by decide)
    · rw [← hy]; exact hd 1 5 (by decide)
    · exact hd 2 3 (by decide)
    · exact hd 2 4 (by decide)
    · exact hd 2 5 (by decide)
    · exact hd 3 4 (by decide)
    · exact hd 3 5 (by decide)
    · exact hd 4 5 (by decide)
    · exact hw'.1
    · exact hw'.2.1
    · exact hw'.2.2.1
    · exact hw'.2.2.2
  rw [eval_value,ht0,hy0,ha0,hz0,ht,hy]
  change value M {t} {y} (R' 2) (R' 3 ∪ (R' 4 ∪ R' 5)) x = M.effect t y x
  have eval : value M {t} {y} (R' 2) (R' 3 ∪ (R' 4 ∪ R' 5)) x =
      iavg M t {y} (R' 3) (R' 2 ∪ R' 5) x := by
    unfold value
    simp only [hin]
    apply iavg_reduce M
    · intro i hi
      simp only [mem_union] at hi ⊢
      tauto
    · rw [← ht]
      exact disjoint_union_right.mpr ⟨hd 0 2 (by decide),
        disjoint_union_right.mpr ⟨hd 0 3 (by decide),
          disjoint_union_right.mpr ⟨hd 0 4 (by decide),hd 0 5 (by decide)⟩⟩⟩
    · rw [← hy]
      exact disjoint_union_right.mpr ⟨hd 1 2 (by decide),
        disjoint_union_right.mpr ⟨hd 1 3 (by decide),
          disjoint_union_right.mpr ⟨hd 1 4 (by decide),hd 1 5 (by decide)⟩⟩⟩
  rw [eval]
  let S : Fin 6 → Finset (Fin n) := regroup ![[0],[1],[2],[3],[5],[3,4,5]] R'
  have hs (j : Fin 5) : S j.castSucc = R' (![0,1,2,3,5] j) := by
    fin_cases j <;> simp [S,regroup,roleUnion]
  have hbS : Binding (fun j : Fin 5 => S j.castSucc) t y := by
    refine ⟨?_,?_,?_⟩
    · rw [hs]; exact ht
    · rw [hs]; exact hy
    · intro i j hij
      rw [hs,hs]
      apply hd
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  have hh := fourth_pruned M (dc n card) hG hbS hc x
  have h2 : S 2 = R' 2 := by simp [S,regroup,roleUnion]
  have h3 : S 3 = R' 3 := by simp [S,regroup,roleUnion]
  have h4 : S 4 = R' 5 := by simp [S,regroup,roleUnion]
  simpa only [h2,h3,h4] using hh

theorem sufficient : Formula.SetSufficient F H :=
  sufficient_of_step4 sufficient_step4

end IdTheory.Discovered.Shape15

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape15.F IdTheory.Discovered.Shape15.H :=
  IdTheory.Discovered.Shape15.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape15.F IdTheory.Discovered.Shape15.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape15.sufficient

#print axioms IdTheory.Discovered.Shape15.sufficient
