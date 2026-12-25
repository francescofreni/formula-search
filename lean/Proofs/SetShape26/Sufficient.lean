import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetCancel
import IdTheory.SetCancelTwo
import IdTheory.SetVia

namespace IdTheory.Discovered.Shape26

open IdTheory Finset

/-- The shape: ((sum_{a, b} P(a) P(b) P(t | a, b) P(y | a, b, t))) / ((sum_{a, b, y} P(a) P(b) P(t | a, b) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.div (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3}))))) (.sum {1, 2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({A} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {A, B} | {T} in G) ∨ ({A} ⊥ {T, Y} | {B} in G) ∨ ({B} ⊥ {T, Y} | {A} in G))) ∨ (({T} ⊥ {A} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {A} in G[under T]) ∧ ({T} ⊥ {A} | {B} in G) ∧ ({Y} ⊥ {B} | {T, A} in G)) ∨ (({T} ⊥ {B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({T} ⊥ {B} | {A} in G) ∧ ({Y} ⊥ {A} | {T, B} in G)) ∨ (({B} ⊥ {Y} | {T} in G[bar T,B]) ∧ ({T} ⊥ {Y} | {B} in G[bar B; under T]) ∧ ({B} ⊥ {A} | {} in G[bar B]) ∧ ({B} ⊥ {T, Y} | {A} in G[under B])) ∨ (({A} ⊥ {Y} | {T} in G[bar T,A]) ∧ ({T} ⊥ {Y} | {A} in G[bar A; under T]) ∧ ({A} ⊥ {B} | {} in G[bar A]) ∧ ({A} ⊥ {T, Y} | {B} in G[under A]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.or (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.or (.dsep ⟨[], []⟩ [2] [0, 1] [3]) (.dsep ⟨[], []⟩ [3] [0, 1] [2]))))) (.or (.and (.dsep ⟨[0], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2]) (.and (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [3] [0, 2])))) (.or (.and (.dsep ⟨[0], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.and (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [2] [0, 3])))) (.or (.and (.dsep ⟨[0, 3], []⟩ [3] [1] [0]) (.and (.dsep ⟨[3], [0]⟩ [0] [1] [3]) (.and (.dsep ⟨[3], []⟩ [3] [2] []) (.dsep ⟨[], [3]⟩ [3] [0, 1] [2])))) (.and (.dsep ⟨[0, 2], []⟩ [2] [1] [0]) (.and (.dsep ⟨[2], [0]⟩ [0] [1] [2]) (.and (.dsep ⟨[2], []⟩ [2] [3] []) (.dsep ⟨[], [2]⟩ [2] [0, 1] [3]))))))))

/-- When a variable `C` may be removed, from A: (({T, Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); from B: (({T, Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [0, 1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- The part `C` of A and the part `D` of B are shared: ({T} ⊥ {A, B} | {C, D} in G). -/
def W : Crit 6 := (.dsep ⟨[], []⟩ [0] [2, 3] [4, 5])

/-- The treatment leaves the outcome factor: ({Y} ⊥ {T} | {A, B, C, D} in G). -/
def L : Crit 6 := (.dsep ⟨[], []⟩ [1] [0] [2, 3, 4, 5])

/-- A variable leaves the outcome factor with the treatment: (({Y} ⊥ {E} | {A, B, C, D, T} in G) ∨ ({E} ⊥ {B, D, T} | {A, C} in G)); (({Y} ⊥ {E} | {A, B, C, D, T} in G) ∨ ({E} ⊥ {A, C, T} | {B, D} in G)); (({Y} ⊥ {E} | {A, B, C, D, T} in G) ∧ ({A} ⊥ {E} | {C} in G)); (({Y} ⊥ {E} | {A, B, C, D, T} in G) ∧ ({B} ⊥ {E} | {D} in G)). -/
def D₁ : Fin 4 → Crit 7 := ![(.or (.dsep ⟨[], []⟩ [1] [6] [2, 3, 4, 5, 0]) (.dsep ⟨[], []⟩ [6] [3, 5, 0] [2, 4])), (.or (.dsep ⟨[], []⟩ [1] [6] [2, 3, 4, 5, 0]) (.dsep ⟨[], []⟩ [6] [2, 4, 0] [3, 5])), (.and (.dsep ⟨[], []⟩ [1] [6] [2, 3, 4, 5, 0]) (.dsep ⟨[], []⟩ [2] [6] [4])), (.and (.dsep ⟨[], []⟩ [1] [6] [2, 3, 4, 5, 0]) (.dsep ⟨[], []⟩ [3] [6] [5]))]

/-- A variable leaves the outcome factor without the treatment: (({Y} ⊥ {E} | {A, B, C, D} in G) ∨ ({E} ⊥ {B, D} | {A, C} in G)); (({Y} ⊥ {E} | {A, B, C, D} in G) ∨ ({E} ⊥ {A, C} | {B, D} in G)); (({Y} ⊥ {E} | {A, B, C, D} in G) ∧ ({A} ⊥ {E} | {C} in G)); (({Y} ⊥ {E} | {A, B, C, D} in G) ∧ ({B} ⊥ {E} | {D} in G)). -/
def D₂ : Fin 4 → Crit 7 := ![(.or (.dsep ⟨[], []⟩ [1] [6] [2, 3, 4, 5]) (.dsep ⟨[], []⟩ [6] [3, 5] [2, 4])), (.or (.dsep ⟨[], []⟩ [1] [6] [2, 3, 4, 5]) (.dsep ⟨[], []⟩ [6] [2, 4] [3, 5])), (.and (.dsep ⟨[], []⟩ [1] [6] [2, 3, 4, 5]) (.dsep ⟨[], []⟩ [2] [6] [4])), (.and (.dsep ⟨[], []⟩ [1] [6] [2, 3, 4, 5]) (.dsep ⟨[], []⟩ [3] [6] [5]))]

/-- The criterion that remains with the treatment: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({Y} ⊥ {T} | {A} in G[under T])) ∨ (({Y} ⊥ {A} | {T, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T])) ∨ (({A} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {A, B} in G[under T]))). -/
def C_E1 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [1] [0] [2]))) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [3]))) (.and (.dsep ⟨[], []⟩ [2] [3] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3])))))))

/-- Its removals: (({T, B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_E1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_E1_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: (¬(T ∈ An(Y) in G) ∧ ¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_E1_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_E1_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the effect: P(y | a, b, do(t)) averaged: ({T} ⊥ {Y} | {A, B} in G[under T]). -/
def W_E1_2 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_E1_2 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: ((({C} ⊥ {B} | {A} in G[bar T]) ∧ (¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])); ((({C} ⊥ {A} | {B} in G[bar T]) ∧ (¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])). -/
def D_E1_2 : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[0], []⟩ [4] [3] [2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3])), (.or (.and (.dsep ⟨[0], []⟩ [4] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_E1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_E1.sets
    (GraphCond.or (GraphCond.viaWhole W_E1_1 ![[0], [1], [2], [3]] (C_E1_1.pruned D_E1_1))
    (GraphCond.viaWhole W_E1_2 ![[0], [1], [2], [3]] (C_E1_2.pruned D_E1_2)))) D_E1

/-- The criterion that remains without the treatment: (¬(T ∈ An(Y) in G) ∧ ¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def E₂ : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def DE₂ : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the effect: (({B} ⊥ {A, C} | {D} in G[bar A]) ∧ ¬(A ∈ An(D) in G) ∧ ({A} ⊥ {T, Y} | {B, C, D} in G[under A]) ∧ ({T} ⊥ {Y} | {A, C, D} in G[bar A; under T]) ∧ (({Y} ⊥ {A, C, D} | {T} in G[bar A,T]) ∨ ((¬(T ∈ An(D) in G) ∧ ({T} ⊥ {D} | {A, C} in G[bar A])) ∧ ({Y} ⊥ {A, C} | {T, D} in G[bar A,T])))). -/
def W_1 : Crit 6 := (.and (.dsep ⟨[2], []⟩ [3] [2, 4] [5]) (.and (.not (.anc ⟨[], []⟩ 2 5)) (.and (.dsep ⟨[], [2]⟩ [2] [0, 1] [3, 4, 5]) (.and (.dsep ⟨[2], [0]⟩ [0] [1] [2, 4, 5]) (.or (.dsep ⟨[2, 0], []⟩ [1] [2, 4, 5] [0]) (.and (.and (.not (.anc ⟨[], []⟩ 0 5)) (.dsep ⟨[2], []⟩ [0] [5] [2, 4])) (.dsep ⟨[2, 0], []⟩ [1] [2, 4] [0, 5])))))))

/-- Its criterion: true. -/
def C_1 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_1 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to the effect: (({A} ⊥ {B, D} | {C} in G[bar B]) ∧ ¬(B ∈ An(C) in G) ∧ ({B} ⊥ {T, Y} | {A, D, C} in G[under B]) ∧ ({T} ⊥ {Y} | {B, D, C} in G[bar B; under T]) ∧ (({Y} ⊥ {B, D, C} | {T} in G[bar B,T]) ∨ ((¬(T ∈ An(C) in G) ∧ ({T} ⊥ {C} | {B, D} in G[bar B])) ∧ ({Y} ⊥ {B, D} | {T, C} in G[bar B,T])))). -/
def W_2 : Crit 6 := (.and (.dsep ⟨[3], []⟩ [2] [3, 5] [4]) (.and (.not (.anc ⟨[], []⟩ 3 4)) (.and (.dsep ⟨[], [3]⟩ [3] [0, 1] [2, 5, 4]) (.and (.dsep ⟨[3], [0]⟩ [0] [1] [3, 5, 4]) (.or (.dsep ⟨[3, 0], []⟩ [1] [3, 5, 4] [0]) (.and (.and (.not (.anc ⟨[], []⟩ 0 4)) (.dsep ⟨[3], []⟩ [0] [4] [3, 5])) (.dsep ⟨[3, 0], []⟩ [1] [3, 5] [0, 4])))))))

/-- Its criterion: true. -/
def C_2 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_2 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.cancelTwo 0 1 W L D₁ D₂
    H_E1 (E₂.pruned DE₂))
    (GraphCond.or (GraphCond.viaTwo 0 1 W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.viaTwo 0 1 W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2))))) D
private theorem parentClosure_fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S : Finset ι) :
    addParents G (ancestors G S) = ancestors G S := by
  let f := addParents G
  have step (R : Finset ι) : R ⊆ f R := by
    exact subset_union_left
  -- Every earlier step was strict if the current iterate is still growing.
  have growth (k : ℕ) : f (f^[k] S) ≠ f^[k] S → k ≤ (f^[k] S).card := by
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro h
      have hne : f (f^[k] S) ≠ f^[k] S := fun e => h (congrArg f e)
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨step _, hne.symm⟩)
      exact Nat.lt_of_le_of_lt (ih hne) hlt
  by_contra h
  change f (f^[Fintype.card ι] S) ≠ f^[Fintype.card ι] S at h
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨step _, h.symm⟩)
  exact (not_lt_of_ge (card_le_univ _)) (lt_of_le_of_lt (growth _ h) hlt)

private theorem parentClosure_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G H : Graph ι} (hGH : G.Sub H) (S : Finset ι) (k : ℕ) :
    (addParents G)^[k] S ⊆ (addParents H)^[k] S := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro j hj
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hj ⊢
    rcases hj with hj | ⟨i, hi, hp⟩
    · exact Or.inl (ih hj)
    · exact Or.inr ⟨i, ih hi, hGH i hp⟩

private theorem ancestors_union_shape13 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S R : Finset ι) :
    ancestors G (S ∪ R) = ancestors G S ∪ ancestors G R := by
  have step (U V : Finset ι) : addParents G (U ∪ V) =
      addParents G U ∪ addParents G V := by
    ext j
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro ((hu | hv) | ⟨i, (hi | hi), hp⟩)
      · exact Or.inl (Or.inl hu)
      · exact Or.inr (Or.inl hv)
      · exact Or.inl (Or.inr ⟨i, hi, hp⟩)
      · exact Or.inr (Or.inr ⟨i, hi, hp⟩)
    · rintro ((hu | ⟨i, hi, hp⟩) | (hv | ⟨i, hi, hp⟩))
      · exact Or.inl (Or.inl hu)
      · exact Or.inr ⟨i, Or.inl hi, hp⟩
      · exact Or.inl (Or.inr hv)
      · exact Or.inr ⟨i, Or.inr hi, hp⟩
  unfold ancestors
  induction Fintype.card ι with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, step]

/-- After cutting the incoming edges of a nonancestor, it is isolated in the
ancestral moral graph used for this separation. -/
private theorem separated_after_cut {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {t : ι} {X W : Finset ι}
    (h : t ∉ ancestors G (X ∪ W)) :
    DSep (bar G {t}) X {t} W := by
  let H := bar G {t}
  let A := ancestors H (X ∪ W ∪ {t})
  have hsub : H.Sub G := by
    intro i
    by_cases hi : i = t <;> simp [H, bar, hi]
  have htH : H t = ∅ := by simp [H, bar]
  have htXW : t ∉ X ∪ W := by
    apply mt _ h
    intro ht
    unfold ancestors
    induction Fintype.card ι with
    | zero => exact ht
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact mem_union_left _ ih
  have htX : t ∉ X := fun hx => htXW (mem_union_left _ hx)
  have htW : t ∉ W := fun hw => htXW (mem_union_right _ hw)
  have hroot : ancestors H {t} = {t} := by
    unfold ancestors
    exact Function.iterate_fixed (by simp [addParents, htH]) _
  have hA : A = ancestors H (X ∪ W) ∪ {t} := by
    simp only [A, ancestors_union_shape13 H (X ∪ W) {t}, hroot]
  have hnoParent {i : ι} (hi : i ∈ A) : t ∉ H i := by
    rw [hA, mem_union, mem_singleton] at hi
    rcases hi with hi | rfl
    · intro hp
      apply h
      have hi' : i ∈ ancestors G (X ∪ W) := parentClosure_mono hsub _ _ hi
      rw [← parentClosure_fixed G (X ∪ W)]
      apply mem_union_right
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨i, hi', hsub i hp⟩
    · simp [htH]
  have hleft (i : ι) : ¬ moralAdj H A i t := by
    rintro ⟨hi, _, hp | hp | ⟨c, hc, _, hp⟩⟩
    · exact hnoParent hi hp
    · simp [htH] at hp
    · exact hnoParent hc hp
  have hright (i : ι) : ¬ moralAdj H A t i := by
    rintro ⟨_, hi, hp | hp | ⟨c, hc, hp, _⟩⟩
    · simp [htH] at hp
    · exact hnoParent hi hp
    · exact hnoParent hc hp
  have htDiff : ({t} : Finset ι) \ W = {t} := sdiff_eq_left.mpr (by simp [htW])
  have hfwd (k : ℕ) : t ∉ (addNeighbours H A W)^[k] (X \ W) := by
    induction k with
    | zero => exact fun ht => htX (mem_sdiff.mp ht).1
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and]
      rintro (hm | ⟨_, i, _, hadj⟩)
      · exact ih hm
      · exact hleft i hadj
  have hrev : addNeighbours H A W {t} = {t} := by
    ext j
    simp only [addNeighbours, mem_union, mem_filter, mem_univ, mem_singleton,
      exists_eq_left, hright, and_false, or_false]
  constructor
  · unfold DSepDir
    rw [show X ∪ {t} ∪ W = X ∪ W ∪ {t} by ac_rfl, htDiff]
    exact disjoint_singleton_right.mpr (hfwd _)
  · unfold DSepDir
    rw [show {t} ∪ X ∪ W = X ∪ W ∪ {t} by ac_rfl, htDiff]
    change Disjoint ((addNeighbours H A W)^[Fintype.card ι] {t}) (X \ W)
    rw [Function.iterate_fixed hrev]
    exact disjoint_singleton_left.mpr (fun hm => htX (mem_sdiff.mp hm).1)


/-- Conditioning on a root preserves separation. In the enlarged ancestral
graph the only possible new vertex is the root itself. It is blocked, and
has no parents to connect by moralization. -/
private theorem condition_root {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {t : ι} {X Y K : Finset ι}
    (hr : G t = ∅) (hd : DSep G X Y K) : DSep G X Y ({t} ∪ K) := by
  have hroot : ancestors G {t} = {t} := by
    unfold ancestors
    exact Function.iterate_fixed (by simp [addParents, hr]) _
  let L := {t} ∪ K
  have go (U W : Finset ι) (h : DSepDir G U W K) : DSepDir G U W L := by
    let D := ancestors G (U ∪ W ∪ L)
    let E := ancestors G (U ∪ W ∪ K)
    have hDE : D = E ∪ {t} := by
      unfold D L E
      rw [union_comm {t} K, ← union_assoc, ancestors_union_shape13, hroot]
    have old {i : ι} (hi : i ∈ D) (hni : i ∉ L) : i ∈ E := by
      rw [hDE] at hi
      exact (mem_union.mp hi).resolve_right (fun e => hni (mem_union_left _ e))
    have edge {i j : ι} (hi : i ∉ L) (hj : j ∉ L) (he : moralAdj G D i j) :
        moralAdj G E i j := by
      refine ⟨old he.1 hi, old he.2.1 hj, ?_⟩
      rcases he.2.2 with hij | hji | ⟨c, hc, hic, hjc⟩
      · exact Or.inl hij
      · exact Or.inr (Or.inl hji)
      · rw [hDE, mem_union, mem_singleton] at hc
        rcases hc with hc | rfl
        · exact Or.inr (Or.inr ⟨c, hc, hic, hjc⟩)
        · simp [hr] at hic
    have avoid {j : ι} (hj : j ∉ L) : j ∉ K := fun e => hj (mem_union_right _ e)
    have reach (m : ℕ) : ∀ j ∈ (addNeighbours G D L)^[m] (U \ L),
        j ∉ L ∧ j ∈ (addNeighbours G E K)^[m] (U \ K) := by
      induction m with
      | zero =>
        intro j hj
        obtain ⟨hu, hl⟩ := mem_sdiff.mp hj
        exact ⟨hl, mem_sdiff.mpr ⟨hu, avoid hl⟩⟩
      | succ m ih =>
        intro j hj
        rw [Function.iterate_succ_apply', addNeighbours, mem_union, mem_filter] at hj
        rw [Function.iterate_succ_apply']
        rcases hj with hj | ⟨_, hl, i, hi, hij⟩
        · exact ⟨(ih j hj).1, mem_union_left _ (ih j hj).2⟩
        · exact ⟨hl, mem_union_right _ (mem_filter.mpr
            ⟨mem_univ _, avoid hl, i, (ih i hi).2, edge (ih i hi).1 hl hij⟩)⟩
    apply disjoint_left.mpr
    intro j h1 h2
    obtain ⟨hw, hl⟩ := mem_sdiff.mp h2
    exact disjoint_left.mp h (reach _ j h1).2 (mem_sdiff.mpr ⟨hw, avoid hl⟩)
  exact ⟨go X Y hd.1, go Y X hd.2⟩


noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {A B J K S U X Y Z : Finset ι} {t y : ι}

open Function

-- Split an assignment sum into two disjoint blocks, including empty blocks.
private theorem split_sum (h : Disjoint A B) (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ w ∈ off (A ∪ B) x, f w =
    ∑ z ∈ off B x, ∑ w ∈ off A z, f w := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i A hi ih =>
    rw [disjoint_insert_left] at h
    rw [insert_union, sum_off_insert (by simp [hi, h.1]), ih h.2]
    simp only [sum_off_insert hi]

private theorem sum_marg (h : Disjoint A B) (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off A x, marg f (A ∪ B) z = marg f B x := by
  induction A using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i A hi ih =>
    rw [disjoint_insert_left] at h
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert f (show i ∉ A ∪ B by simp [hi, h.1]), ih h.2]

private theorem agree {w z : ∀ i, V i} (hw : w ∈ off A z) (h : Disjoint A B) :
    ∀ i ∈ B, w i = z i :=
  fun i hi => (mem_filter.mp hw).2 i (fun ha => disjoint_left.mp h ha hi)

private theorem fixed_cond {w z : ∀ i, V i} (hw : w ∈ off A z)
    (h : Disjoint A (B ∪ S)) : cond M.joint B S w = cond M.joint B S z :=
  cond_congr _ _ _ (agree hw h)

private theorem obs_pos (S : Finset ι) (z : ∀ i, V i) :
    0 < marg M.joint S z := by
  simpa only [M.doJoint_empty] using M.marg_doJoint_pos ∅ S z

private theorem chain (f : (∀ i, V i) → ℝ) (A B J : Finset ι) (z : ∀ i, V i)
    (h : 0 < marg f (A ∪ J) z) :
    cond f (A ∪ B) J z = cond f A J z * cond f B (A ∪ J) z := by
  unfold cond
  rw [div_mul_div_comm, mul_comm (marg f J z), mul_div_mul_left _ _ h.ne',
      union_comm A B, union_assoc]

private theorem total (f : (∀ i, V i) → ℝ) (h : Disjoint A (S ∪ J))
    (x : ∀ i, V i) (hp : ∀ z ∈ off A x, 0 < marg f (A ∪ J) z) :
    (∑ z ∈ off A x, cond f A J z * cond f S (A ∪ J) z) = cond f S J x := by
  have hj := (disjoint_union_right.mp h).2
  conv_rhs => rw [cond, ← sum_marg h x f, Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [← chain f A S J z (hp z hz), cond, union_assoc,
    marg_congr f J (agree hz hj)]

private def avg (A J : Finset ι) (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off A x, cond M.joint A J z * f z

private theorem avg_const {f : (∀ i, V i) → ℝ} {x : ∀ i, V i} {c : ℝ}
    (h : Disjoint A J) (hf : ∀ z ∈ off A x, f z = c) :
    avg M A J f x = c := by
  have hn : ∑ z ∈ off A x, cond M.joint A J z = 1 := by
    calc
      _ = ∑ z ∈ off A x, marg M.joint (A ∪ J) z / marg M.joint J x := by
        refine sum_congr rfl fun z hz => ?_
        rw [cond, marg_congr _ J (agree hz h)]
      _ = 1 := by rw [← Finset.sum_div, sum_marg h, div_self (obs_pos M _ _).ne']
  unfold avg
  conv_rhs => rw [← one_mul c, ← hn, Finset.sum_mul]
  exact sum_congr rfl fun z hz => by rw [hf z hz]

private theorem avg_total (h : Disjoint A S) (x : ∀ i, V i) :
    avg M A ∅ (cond M.joint S A) x = cond M.joint S ∅ x := by
  simpa only [avg, union_empty] using
    total M.joint (A := A) (S := S) (J := ∅) (by simpa) x (fun _ _ => obs_pos M _ _)

private theorem avg_scale {f g : (∀ i, V i) → ℝ} {x : ∀ i, V i} {c : ℝ}
    (h : ∀ z ∈ off A x, f z = g z * c) :
    avg M A J f x = avg M A J g x * c := by
  unfold avg
  rw [Finset.sum_mul]
  exact sum_congr rfl fun z hz => by rw [h z hz, mul_assoc]

private theorem avg_pair (ha : Disjoint A (B ∪ K)) (J : Finset ι)
    (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) :
    (∑ z ∈ off (A ∪ B) x, cond M.joint A J z * (cond M.joint B K z * f z)) =
      avg M B K (avg M A J f) x := by
  rw [split_sum (disjoint_union_right.mp ha).1]
  unfold avg
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun w hw => by rw [fixed_cond M hw ha, mul_left_comm]

-- The same average handles the joint target {t,y} and the outcome alone.
-- J,K are the shared blocks. U is the extra conditioning set.
private def mix (A B J K S U : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A J z * (cond M.joint B K z *
    cond M.joint S (A ∪ (B ∪ (J ∪ (K ∪ U)))) z)

private def plain (A B S U : Finset ι) := mix M A B ∅ ∅ S U

private theorem swap (A B J K S U : Finset ι) :
    mix M A B J K S U = mix M B A K J S U := by
  funext x
  unfold mix
  rw [union_comm A B, show A ∪ (B ∪ (J ∪ (K ∪ U))) = B ∪ (A ∪ (K ∪ (J ∪ U))) by ac_rfl]
  exact sum_congr rfl fun z _ => mul_left_comm _ _ _

private theorem nested (hab : Disjoint A B) (S U : Finset ι) :
    plain M A B S U =
    avg M B ∅ (avg M A ∅ (cond M.joint S (U ∪ (A ∪ B)))) := by
  funext x
  unfold plain mix
  simp only [empty_union, show A ∪ (B ∪ U) = U ∪ (A ∪ B) by ac_rfl]
  exact avg_pair M (by simpa using hab) ∅ _ x


private def Stable (y : ι) (g : (∀ i, V i) → ℝ) :=
  ∀ (z : ∀ i, V i) (u : V y), g (update z y u) = g z

private theorem stable_sum {g : (∀ i, V i) → ℝ} (hy : y ∉ A) (hg : Stable y g) :
    Stable y (fun z => ∑ w ∈ off A z, g w) := by
  induction A using Finset.induction_on generalizing g with
  | empty => simpa only [off_empty, sum_singleton] using hg
  | @insert i A hi ih =>
    simp only [Finset.mem_insert, not_or] at hy
    simp only [sum_off_insert hi]
    apply ih hy.2
    intro z u
    exact sum_congr rfl fun v _ => by rw [update_comm hy.1, hg]

private theorem stable_cond (h : y ∉ S ∪ U) : Stable y (cond M.joint S U) := by
  intro z u
  exact cond_congr _ _ _ fun i hi => update_of_ne (by rintro rfl; exact h hi) _ _

private theorem stable_avg {g : (∀ i, V i) → ℝ} (hy : y ∉ A) (hg : Stable y g) :
    Stable y (avg M A ∅ g) := by
  apply stable_sum hy
  intro z u
  simp only [hg z, stable_cond M (show y ∉ A ∪ ∅ by simpa) z u]

private def Scaled (t y : ι) (f : (∀ i, V i) → ℝ) : Prop :=
  ∃ g, Stable y g ∧ ∀ x, f x = g x * M.effect t y x

private theorem fixed_effect {w z : ∀ i, V i} (hw : w ∈ off A z)
    (ht : t ∉ A) (hy : y ∉ A) : M.effect t y w = M.effect t y z := by
  unfold Model.effect
  rw [M.doJoint_congr {t} (agree hw (disjoint_singleton_right.mpr ht))]
  exact marg_congr _ _ (agree hw (disjoint_singleton_right.mpr hy))

private theorem scaled_avg {f : (∀ i, V i) → ℝ} (ht : t ∉ A) (hy : y ∉ A)
    (h : Scaled M t y f) : Scaled M t y (avg M A ∅ f) := by
  obtain ⟨g, hg, hh⟩ := h
  refine ⟨avg M A ∅ g, stable_avg M hy hg, fun x => avg_scale M fun z hz => ?_⟩
  rw [hh, fixed_effect M hz ht hy]

private def q (t y : ι) (A B : Finset ι) :=
  plain M A B ({t} ∪ {y}) ∅

private theorem swap_q (t y : ι) (A B : Finset ι) : q M t y A B = q M t y B A :=
  swap M A B ∅ ∅ _ _

private def integrand (t y : ι) (A B : Finset ι) (z : ∀ i, V i) : ℝ :=
  cond M.joint A ∅ z * (cond M.joint B ∅ z *
    (cond M.joint {t} (A ∪ B) z * cond M.joint {y} ({t} ∪ (A ∪ B)) z))

private theorem sum_q (t y : ι) (A B : Finset ι) (x : ∀ i, V i) :
    ∑ z ∈ off (A ∪ B) x, integrand M t y A B z = q M t y A B x := by
  unfold q plain mix integrand
  simp only [union_empty]
  refine sum_congr rfl fun z _ => ?_
  rw [chain _ _ _ _ _ (obs_pos M _ _)]

private theorem normalize (hG : Acyclic G) (hty : t ≠ y) (hy : y ∉ A ∪ B)
    (h : Scaled M t y (q M t y A B)) (x : ∀ i, V i) :
    (∑ z ∈ off (A ∪ B) x, integrand M t y A B z) /
      (∑ z ∈ off ({y} ∪ (A ∪ B)) x, integrand M t y A B z) = M.effect t y x := by
  have hp (z : ∀ i, V i) : 0 < integrand M t y A B z := by
    have cp (S D : Finset ι) : 0 < cond M.joint S D z :=
      div_pos (obs_pos M _ _) (obs_pos M _ _)
    exact mul_pos (cp _ _) (mul_pos (cp _ _) (mul_pos (cp _ _) (cp _ _)))
  have den : 0 < ∑ z ∈ off ({y} ∪ (A ∪ B)) x, integrand M t y A B z :=
    Finset.sum_pos' (fun z _ => (hp z).le) ⟨x, by simp [off], hp x⟩
  obtain ⟨g, hg, hc⟩ := h
  have sumY : (∑ u : V y, M.effect t y (update x y u)) = 1 := by
    have he (u : V y) : M.doJoint {t} (update x y u) = M.doJoint {t} x :=
      M.doJoint_congr _ (by simp [hty])
    simp only [Model.effect, he]
    rw [← LawfulSingleton.insert_empty_eq y, sum_marg_insert _ (notMem_empty y),
      marg_empty, M.sum_doJoint hG]
  have eqden : ∑ z ∈ off ({y} ∪ (A ∪ B)) x, integrand M t y A B z = g x := by
    rw [union_comm {y}, split_sum (disjoint_singleton_right.mpr hy),
      ← LawfulSingleton.insert_empty_eq y, sum_off_insert (notMem_empty y), off_empty,
      sum_singleton]
    simp only [sum_q, hc, hg x, ← Finset.mul_sum, sumY, mul_one]
  rw [eqden] at den
  rw [sum_q, hc, eqden, mul_div_cancel_left₀ _ den.ne']

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem drop_obs (h : DSep G S U X)
    (hsu : Disjoint S U) (hsx : Disjoint S X) (hux : Disjoint U X) (x : ∀ i, V i) :
    cond M.joint S (U ∪ X) x = cond M.joint S X x := by
  have e := dc.rule1 G hG M ∅ S U X x x (by simp) (by simp) (by simp) (by simp)
    hsu hsx hux (by simpa using h)
  simpa only [M.doJoint_empty] using e

private theorem exchange (h : DSep (under G X) X S U)
    (hxs : Disjoint X S) (hsu : Disjoint S U) (hxu : Disjoint X U) (x : ∀ i, V i) :
    cond M.joint S (X ∪ U) x = cond (M.doJoint X x) S U x := by
  have e := dc.rule2 G hG M ∅ S X U x x (by simp) (by simp) (by simp) (by simp)
    hxs.symm hsu hxu (by simpa using h.symm)
  simpa only [M.doJoint_empty, empty_union] using e

private theorem remove_do (h : DSep (bar G (X ∪ B)) B S X)
    (hxs : Disjoint X S) (hbx : Disjoint B X) (hbs : Disjoint B S) (x : ∀ i, V i) :
    cond (M.doJoint (X ∪ B) x) S ∅ x = cond (M.doJoint X x) S ∅ x := by
  have cut : bar (bar G X) B = bar G (X ∪ B) := by
    funext i
    by_cases hi : i ∈ B <;> simp [bar, hi]
  exact dc.rule3 G hG M X S B ∅ x x (fun _ _ => rfl)
    hxs hbx.symm (by simp) hbs.symm (by simp) (by simp)
    (by simpa only [ancestors_empty, sdiff_empty, cut, union_empty] using h.symm)

private theorem adjust (hxa : Disjoint X A) (hxs : Disjoint X S) (has : Disjoint A S)
    (h₁ : DSep (bar G X) X A ∅) (h₂ : DSep (under G X) X S A) (x : ∀ i, V i) :
    avg M A ∅ (cond M.joint S (X ∪ A)) x = cond (M.doJoint X x) S ∅ x := by
  have inv (z) (hz : z ∈ off A x) : M.doJoint X z = M.doJoint X x :=
    M.doJoint_congr _ (agree hz hxa.symm)
  have hm (z : ∀ i, V i) :
      cond (M.doJoint X z) A ∅ z = cond M.joint A ∅ z := by
    simpa only [empty_union, M.doJoint_empty] using
      remove_do M dc hG (X := ∅) (S := A) (B := X) (by simpa using h₁)
        (by simp) (by simp) hxa z
  have hp (z) (hz : z ∈ off A x) : 0 < marg (M.doJoint X x) (A ∪ ∅) z := by
    rw [← inv z hz]
    exact M.marg_doJoint_pos _ _ _
  rw [← total (M.doJoint X x) (S := S) (by simpa) x hp]
  refine sum_congr rfl fun z hz => ?_
  rw [union_empty, ← inv z hz, hm, exchange M dc hG h₂ hxs has.symm hxa]

private theorem unconfounded (hty : t ≠ y) (h : DSep (under G {t}) {t} {y} ∅)
    (x : ∀ i, V i) : cond M.joint {y} {t} x = M.effect t y x := by
  rw [M.effect_eq_cond hG]
  simpa only [union_empty] using exchange M dc hG h (by simp [hty]) (by simp) (by simp) x


-- Either the response is constant in A, or its weight is the conditional
-- law of A given the entire remaining conditioning set.
private theorem reduce_avg (has : Disjoint A S) (haj : Disjoint A J)
    (hae : Disjoint A B) (hs : Disjoint S (B ∪ J)) (hbj : Disjoint B J)
    (h : DSep G S A (B ∪ J) ∨ DSep G A B J) (x : ∀ i, V i) :
    avg M A J (cond M.joint S (A ∪ (B ∪ J))) x = cond M.joint S (B ∪ J) x := by
  have hh := disjoint_union_right.mpr ⟨hae, haj⟩
  rcases h with h | h
  · apply avg_const M haj
    intro z hz
    rw [drop_obs M dc hG h has.symm hs hh]
    exact fixed_cond M hz (disjoint_union_right.mpr ⟨has, hh⟩)
  · have eq := drop_obs M dc hG h hae haj hbj
    simpa only [avg, eq] using total M.joint (S := S) (J := B ∪ J)
      (disjoint_union_right.mpr ⟨has, hh⟩) x (fun _ _ => obs_pos M _ _)

private theorem scaled_joint (hty : t ≠ y) (hta : t ∉ A) (htb : t ∉ B)
    (hya : y ∉ A) (hyb : y ∉ B) (hab : Disjoint A B)
    (h₀ : DSep (under G {t}) {t} {y} ∅)
    (h : DSep G A B ∅ ∨ DSep G A ({t} ∪ {y}) B) :
    Scaled M t y (q M t y A B) := by
  have ha : Disjoint A ({t} ∪ {y}) := by simp [hta, hya]
  have hb : Disjoint B ({t} ∪ {y}) := by simp [htb, hyb]
  have e := reduce_avg M dc hG ha (J := ∅) (by simp) hab (by simpa using hb.symm)
    (by simp) (by rw [union_empty]; exact h.symm.imp_left DSep.symm)
  rw [q, nested M hab, empty_union]
  simp only [union_empty] at e
  refine ⟨cond M.joint {t} ∅, stable_cond M (by simp [hty.symm]), fun x => ?_⟩
  rw [funext e, avg_total M hb, chain _ _ _ _ _ (obs_pos M _ _), union_empty,
    unconfounded M dc hG hty h₀]

private theorem scaled_outcome (hty : t ≠ y) (hta : t ∉ A) (htb : t ∉ B)
    (hya : y ∉ A) (hyb : y ∉ B) (hab : Disjoint A B)
    (h₀ : DSep (under G {t}) {t} {y} ∅) (h : DSep G {y} (A ∪ B) {t}) :
    Scaled M t y (q M t y A B) := by
  have e := drop_obs M dc hG h (by simp [hya, hyb]) (by simp [hty.symm])
    (by simp [hta, htb])
  rw [q, nested M hab, empty_union]
  apply scaled_avg M htb hyb
  apply scaled_avg M hta hya
  refine ⟨cond M.joint {t} (A ∪ B), stable_cond M (by simp [hty.symm, hya, hyb]),
    fun x => ?_⟩
  rw [chain _ _ _ _ _ (obs_pos M _ _), union_comm {t} (A ∪ B), e,
    unconfounded M dc hG hty h₀]

private theorem scaled_adjust (hty : t ≠ y) (hta : t ∉ A) (htb : t ∉ B)
    (hya : y ∉ A) (hyb : y ∉ B) (hab : Disjoint A B)
    (h₁ : DSep (bar G {t}) {t} A ∅) (h₂ : DSep (under G {t}) {t} {y} A)
    (h₃ : DSep G {t} A B) (h₄ : DSep G {y} B ({t} ∪ A)) :
    Scaled M t y (q M t y A B) := by
  have et := drop_obs M dc hG h₃ (by simp [hta]) (by simp [htb]) hab
  have ey := drop_obs M dc hG h₄ (by simp [hyb]) (by simp [hty.symm, hya])
    (by simp [htb, hab.symm])
  rw [q, nested M hab, empty_union]
  apply scaled_avg M htb hyb
  refine ⟨cond M.joint {t} B, stable_cond M (by simp [hty.symm, hyb]), fun x => ?_⟩
  rw [M.effect_eq_cond hG, ← adjust M dc hG (by simp [hta]) (by simp [hty])
    (by simp [hya]) h₁ h₂, mul_comm]
  apply avg_scale M
  intro z hz
  rw [chain _ _ _ _ _ (obs_pos M _ _), et,
      show {t} ∪ (A ∪ B) = B ∪ ({t} ∪ A) by ac_rfl, ey,
      fixed_cond M hz (show Disjoint A ({t} ∪ B) by simp [hta, hab]),
      mul_comm]

private theorem scaled_do (hty : t ≠ y) (hta : t ∉ A) (htb : t ∉ B)
    (hya : y ∉ A) (hyb : y ∉ B) (hab : Disjoint A B)
    (h₁ : DSep (bar G ({t} ∪ B)) B {y} {t})
    (h₂ : DSep (under (bar G B) {t}) {t} {y} B)
    (h₃ : DSep (bar G B) B A ∅) (h₄ : DSep (under G B) B ({t} ∪ {y}) A) :
    Scaled M t y (q M t y A B) := by
  have ed (z : ∀ i, V i) : cond (M.doJoint B z) {y} {t} z = M.effect t y z := by
    have e := dc.rule2 G hG M B {y} {t} ∅ z z (fun _ _ => rfl)
      (by simp [hyb]) (by simp [htb]) (by simp) (by simp [hty.symm])
      (by simp) (by simp) (by simpa using h₂.symm)
    have d := remove_do M dc hG h₁ (by simp [hty]) (by simp [htb]) (by simp [hyb]) z
    rw [M.effect_eq_cond hG, ← d, union_comm ({t} : Finset ι) B]
    simpa only [union_empty] using e
  rw [q, nested M hab, empty_union, union_comm A B]
  apply scaled_avg M htb hyb
  refine ⟨fun z => cond (M.doJoint B z) {t} ∅ z, ?_, fun z => ?_⟩
  · intro z u
    have eb : M.doJoint B (update z y u) = M.doJoint B z :=
      M.doJoint_congr _ fun i hi => update_of_ne (by rintro rfl; exact hyb hi) _ _
    simp only [eb]
    exact cond_congr _ _ _ (by simp [hty])
  · rw [adjust M dc hG hab.symm (by simp [htb, hyb])
        (by simp [hta, hya]) h₃ h₄,
        chain _ _ _ _ _ (M.marg_doJoint_pos _ _ _), union_empty, ed]


-- Marginalize one block of the first role while keeping J,K fixed.
private theorem mix_drop_block (hxa : Disjoint X A) (hxj : Disjoint X J)
    (hxb : Disjoint X (B ∪ (K ∪ U))) (hxs : Disjoint X S)
    (hs : Disjoint S (A ∪ (B ∪ (J ∪ (K ∪ U)))))
    (hb : Disjoint (B ∪ (K ∪ U)) (A ∪ J))
    (hd : DSep G S X (A ∪ (B ∪ (J ∪ (K ∪ U)))) ∨ DSep G X (B ∪ (K ∪ U)) (A ∪ J)) :
    mix M (X ∪ A) B J K S U = mix M A B J K S U := by
  have hxaj := disjoint_union_right.mpr ⟨hxa, hxj⟩
  have hxbk : Disjoint X (B ∪ K) := by
    simp only [disjoint_union_right] at hxb ⊢
    exact ⟨hxb.1, hxb.2.1⟩
  have hx : Disjoint X (A ∪ B) :=
    disjoint_union_right.mpr ⟨hxa, (disjoint_union_right.mp hxb).1⟩
  have he : A ∪ (B ∪ (J ∪ (K ∪ U))) = (B ∪ (K ∪ U)) ∪ (A ∪ J) := by ac_rfl
  have red := reduce_avg M dc hG hxs hxaj hxb (he ▸ hs) hb (by rwa [← he])
  funext x
  unfold mix
  rw [union_assoc X A B, split_sum hx]
  refine sum_congr rfl fun z _ => ?_
  rw [he, ← red z, avg, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [union_assoc X A, he, union_comm X A, chain _ A X J w (obs_pos M _ _),
    fixed_cond M hw hxaj, fixed_cond M hw hxbk]
  ac_rfl

private def MayDrop (G : Graph ι) (A B J K S U : Finset ι) (v : ι) :=
  DSep G S {v} (A ∪ (B ∪ (J ∪ (K ∪ U)))) ∨ DSep G {v} (B ∪ (K ∪ U)) (A ∪ J)

private theorem mix_drop (ha : Disjoint A J)
    (hab : Disjoint (A ∪ J) (B ∪ (K ∪ U)))
    (hs : Disjoint S (A ∪ (B ∪ (J ∪ (K ∪ U)))))
    {v : ι} (hv : v ∈ A) (hd : MayDrop G (A \ {v}) B J K S U v) :
    mix M A B J K S U = mix M (A \ {v}) B J K S U := by
  have hsub : {v} ⊆ A := singleton_subset_iff.mpr hv
  have sub : A \ {v} ⊆ A := sdiff_subset
  have ea : {v} ∪ (A \ {v}) = A := union_sdiff_of_subset hsub
  have e := mix_drop_block M dc hG (X := {v}) (A := A \ {v}) disjoint_sdiff
    (disjoint_of_subset_left hsub ha)
    (disjoint_of_subset_left hsub (disjoint_union_left.mp hab).1)
    (disjoint_of_subset_left hsub (disjoint_union_right.mp hs).1.symm)
    (disjoint_of_subset_right (union_subset_union sub Subset.rfl) hs)
    (disjoint_of_subset_right (union_subset_union sub Subset.rfl) hab.symm) hd
  rwa [ea] at e

-- A removed shared variable is fixed throughout the inner average.
private def MayForget (G : Graph ι) (A B J K S U : Finset ι) (v : ι) :=
  DSep G S {v} (A ∪ (B ∪ (J ∪ (K ∪ U)))) ∧ DSep G A {v} J

private theorem mix_forget (ha : Disjoint A J)
    (hb : Disjoint J (B ∪ (K ∪ U)))
    (hs : Disjoint S (A ∪ (B ∪ (J ∪ (K ∪ U)))))
    {v : ι} (hv : v ∈ J) (hd : MayForget G A B (J \ {v}) K S U v) :
    mix M A B J K S U = mix M A B (J \ {v}) K S U := by
  have hsub : {v} ⊆ J := singleton_subset_iff.mpr hv
  have sub : J \ {v} ⊆ J := sdiff_subset
  have ea : {v} ∪ (J \ {v}) = J := union_sdiff_of_subset hsub
  have e := drop_obs M dc hG hd.2 (disjoint_of_subset_right hsub ha)
    (disjoint_of_subset_right sub ha) disjoint_sdiff
  rw [ea] at e
  have hvb := disjoint_of_subset_left hsub hb
  simp only [disjoint_union_right] at hs hvb
  have f := drop_obs M dc hG hd.1 (disjoint_of_subset_right hsub hs.2.2.1)
    (by simp only [disjoint_union_right]; exact ⟨hs.1, hs.2.1,
      disjoint_of_subset_right sub hs.2.2.1, hs.2.2.2⟩)
    (by simp only [disjoint_union_right]; exact ⟨disjoint_of_subset_left hsub ha.symm,
      hvb.1, disjoint_sdiff, hvb.2⟩)
  rw [show {v} ∪ (A ∪ (B ∪ ((J \ {v}) ∪ (K ∪ U)))) =
    A ∪ (B ∪ (({v} ∪ (J \ {v})) ∪ (K ∪ U))) by ac_rfl, ea] at f
  unfold mix
  simp only [e, f]

private theorem plain_drop (ha : Disjoint A (B ∪ U)) (hs : Disjoint S (A ∪ (B ∪ U)))
    {v : ι} (hv : v ∈ A)
    (hd : DSep G S {v} ((A \ {v}) ∪ (B ∪ U)) ∨ DSep G {v} (B ∪ U) (A \ {v})) :
    plain M A B S U = plain M (A \ {v}) B S U := by
  apply mix_drop M dc hG (by simp) (by simpa using ha) (by simpa using hs) hv
  simpa only [MayDrop, empty_union, union_empty] using hd



-- Factor the joint average into an outer sum over shared variables
-- and an inner average over A and B given their respective shared parts.
private theorem scaled_shared (hta : t ∉ A ∪ B) (htj : t ∉ J ∪ K)
    (hyj : y ∉ J ∪ K) (hty : t ≠ y) (hd : Disjoint (A ∪ B) (J ∪ K))
    (hjk : Disjoint J K)
    (hw : DSep G {t} (A ∪ B) (J ∪ K))
    (hm : ∀ x, mix M A B J K {y} {t} x = M.effect t y x) :
    Scaled M t y (q M t y (A ∪ J) (B ∪ K)) := by
  have et := drop_obs M dc hG hw (by simp [hta]) (by simp [htj]) hd
  have ee : q M t y (A ∪ J) (B ∪ K) =
      avg M K ∅ (avg M J ∅ (fun z => cond M.joint {t} (J ∪ K) z * M.effect t y z)) := by
    funext x
    rw [← avg_pair M (by simpa using hjk)]
    unfold q plain mix
    simp only [union_empty]
    rw [show A ∪ J ∪ (B ∪ K) = A ∪ B ∪ (J ∪ K) by ac_rfl, split_sum hd]
    refine sum_congr rfl fun z _ => ?_
    rw [← hm z, mix, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun w hw' => ?_
    have hj := (disjoint_union_right.mp hd).1
    have hk := (disjoint_union_right.mp hd).2
    rw [union_comm A J, union_comm B K,
      chain _ J A ∅ w (obs_pos M _ _), chain _ K B ∅ w (obs_pos M _ _),
      chain _ {t} {y} _ w (obs_pos M _ _), union_empty, union_empty, et,
      fixed_cond M hw' (show Disjoint (A ∪ B) (J ∪ ∅) by simpa using hj),
      fixed_cond M hw' (show Disjoint (A ∪ B) (K ∪ ∅) by simpa using hk),
      fixed_cond M hw' (show Disjoint (A ∪ B) ({t} ∪ (J ∪ K)) from
        disjoint_union_right.mpr ⟨disjoint_singleton_right.mpr hta, hd⟩),
      show {t} ∪ (A ∪ B ∪ (J ∪ K)) = A ∪ (B ∪ (J ∪ (K ∪ {t}))) by ac_rfl]
    ac_rfl
  rw [ee]
  simp only [mem_union, not_or] at htj hyj
  apply scaled_avg M htj.2 hyj.2
  apply scaled_avg M htj.1 hyj.1
  exact ⟨_, stable_cond M (by simp [hty.symm, hyj]), fun _ => rfl⟩

private theorem adjust_anc (hty : t ≠ y) (hta : t ∉ A) (hya : y ∉ A)
    (hn : t ∉ ancestors G A) (he : DSep (under G {t}) {y} {t} A) (x : ∀ i, V i) :
    avg M A ∅ (cond M.joint {y} ({t} ∪ A)) x = M.effect t y x := by
  rw [M.effect_eq_cond hG]
  exact adjust M dc hG (by simp [hta]) (by simp [hty]) (by simp [hya])
    (DSep.symm (separated_after_cut (by simpa))) he.symm x

private theorem one_adjust (hty : t ≠ y) (hta : t ∉ A) (htb : t ∉ B)
    (hya : y ∉ A) (hyb : y ∉ B) (hab : Disjoint A B)
    (hc : DSep G {y} B ({t} ∪ A)) (hn : t ∉ ancestors G A)
    (he : DSep (under G {t}) {y} {t} A) (x : ∀ i, V i) :
    plain M A B {y} {t} x = M.effect t y x := by
  have ey := drop_obs M dc hG hc (by simp [hyb]) (by simp [hty.symm, hya])
    (by simp [htb, hab.symm])
  rw [nested M hab, show {t} ∪ (A ∪ B) = B ∪ ({t} ∪ A) by ac_rfl, funext ey,
    funext (adjust_anc M dc hG hty hta hya hn he)]
  exact avg_const M (by simp) fun z hz => fixed_effect M hz htb hyb

private theorem two_adjust (hty : t ≠ y) (hta : t ∉ A) (htb : t ∉ B)
    (hya : y ∉ A) (hyb : y ∉ B) (hab : Disjoint A B)
    (hc : DSep G A B ∅) (hn : t ∉ ancestors G A) (hn' : t ∉ ancestors G B)
    (he : DSep (under G {t}) {y} {t} (A ∪ B)) (x : ∀ i, V i) :
    plain M A B {y} {t} x = M.effect t y x := by
  have hna : t ∉ ancestors G (A ∪ B) := by rw [ancestors_union_shape13]; simp [hn, hn']
  have ha := drop_obs M dc hG hc hab (by simp) (by simp)
  simp only [union_empty] at ha
  rw [← adjust_anc M dc hG hty (by simp [hta, htb]) (by simp [hya, hyb]) hna he]
  unfold plain mix avg
  simp only [empty_union, show A ∪ (B ∪ {t}) = {t} ∪ (A ∪ B) by ac_rfl]
  refine sum_congr rfl fun z _ => ?_
  rw [show cond M.joint (A ∪ B) ∅ z = cond M.joint B ∅ z * cond M.joint A ∅ z by
    rw [union_comm, chain _ _ _ _ _ (obs_pos M _ _), union_empty, ha]]
  ac_rfl

private theorem no_adjust (hty : t ≠ y) (hta : t ∉ A) (htb : t ∉ B)
    (hya : y ∉ A) (hyb : y ∉ B) (hab : Disjoint A B)
    (hc : DSep G {y} (A ∪ B) {t}) (he : DSep (under G {t}) {y} {t} ∅)
    (x : ∀ i, V i) : plain M A B {y} {t} x = M.effect t y x := by
  have ey := drop_obs M dc hG hc (by simp [hya, hyb]) (by simp [hty.symm])
    (by simp [hta, htb])
  rw [nested M hab, union_comm {t}, funext ey, funext (unconfounded M dc hG hty he.symm)]
  apply avg_const M (by simp)
  intro z hz
  rw [← fixed_effect M hz htb hyb]
  exact avg_const M (by simp) fun w hw => fixed_effect M hw hta hya

private theorem no_treat (hty : t ≠ y) (hn : t ∉ ancestors G {y})
    (x : ∀ i, V i) : plain M ∅ ∅ {y} ∅ x = M.effect t y x := by
  have hs : DSep (bar G {t}) {y} {t} ∅ := separated_after_cut (by simpa)
  have e := remove_do M dc hG (X := ∅) (B := {t}) (S := {y})
    (by simpa using hs.symm) (by simp) (by simp) (by simp [hty]) x
  rw [M.effect_eq_cond hG]
  have emp : cond M.joint ∅ ∅ x = 1 := by
    rw [cond, union_empty, div_self (obs_pos M _ _).ne']
  simpa only [plain, mix, empty_union, off_empty, sum_singleton, emp, one_mul,
    M.doJoint_empty] using e.symm

/- Rule 3 for the marginal of any set of non-descendants. -/
include dc hG in
private theorem unchanged {t : ι} {B : Finset ι} (htb : Disjoint {t} B)
    (hn : t ∉ ancestors G B) (z : ∀ i, V i) :
    cond (M.doJoint {t} z) B ∅ z = cond M.joint B ∅ z := by
  have sep : DSep (bar G {t}) B {t} ∅ :=
    separated_after_cut (by simpa only [union_empty] using hn)
  simpa only [empty_union, Model.doJoint_empty] using
    dc.rule3 G hG M ∅ B {t} ∅ z z (fun _ _ => rfl) (by simp) (by simp)
      (by simp) htb.symm (by simp) (by simp) (by
        simpa only [bar_empty, ancestors_empty, sdiff_empty, empty_union] using sep)

/- In the second step the two weights are still observational. Only the
outcome conditional uses the interventional law. -/
private noncomputable def doAverage (t : ι) (Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A ∅ z *
    (cond M.joint B ∅ z * cond (M.doJoint {t} z) Y (A ∪ B) z)

omit dc hG in
private theorem doAverage_swap (t : ι) (Y A B : Finset ι) (x : ∀ i, V i) :
    doAverage M t Y A B x = doAverage M t Y B A x := by
  unfold doAverage
  rw [union_comm A B]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem do_markov {t : ι} {Y Z K : Finset ι}
    (hty : Disjoint {t} Y) (htz : Disjoint {t} Z) (htk : Disjoint {t} K)
    (hyz : Disjoint Y Z) (hyk : Disjoint Y K) (hzk : Disjoint Z K)
    (hs : DSep (bar G {t}) Y Z K) (z : ∀ i, V i) :
    cond (M.doJoint {t} z) Y (Z ∪ K) z = cond (M.doJoint {t} z) Y K z :=
  dc.rule1 G hG M {t} Y Z K z z (fun _ _ => rfl) hty htz htk hyz hyk hzk
    (condition_root (by simp [bar]) hs)

/- If S and A are both non-descendants, Rule 3 also applies to the
conditional weight of S given A. -/
private theorem unchanged_given {t : ι} {S A : Finset ι}
    (hts : Disjoint {t} S) (hta : Disjoint {t} A) (hsa : Disjoint S A)
    (ha : t ∉ ancestors G A) (hs : t ∉ ancestors G S) (z : ∀ i, V i) :
    cond (M.doJoint {t} z) S A z = cond M.joint S A z := by
  have sep : DSep (bar G {t}) S {t} A := by
    apply separated_after_cut
    rw [ancestors_union_shape13, mem_union]
    exact not_or.mpr ⟨hs, ha⟩
  have cut : ({t} : Finset ι) \ ancestors G A = {t} :=
    sdiff_eq_left.mpr (disjoint_singleton_left.mpr ha)
  simpa only [empty_union, Model.doJoint_empty] using
    dc.rule3 G hG M ∅ S {t} A z z (fun _ _ => rfl) (by simp) (by simp)
      (by simp) hts.symm hsa hta (by simpa only [bar_empty, cut, empty_union] using sep)

/- For the first removal rule, the weight is exactly the interventional
conditional needed for total probability. For the other rule, the outcome
ignores S and the observational weight sums to one. -/
private theorem do_collapse {t : ι} {S Y A B : Finset ι}
    (hts : Disjoint {t} S) (hty : Disjoint {t} Y)
    (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hsa : Disjoint S A) (hsb : Disjoint S B) (hab : Disjoint A B)
    (hsy : Disjoint S Y) (hy : Disjoint Y (A ∪ B))
    (hd : (DSep (bar G {t}) S B A ∧ t ∉ ancestors G A ∧ t ∉ ancestors G S) ∨
      DSep (bar G {t}) S Y (A ∪ B)) (x : ∀ i, V i) :
    ∑ z ∈ off S x, cond M.joint S A z * cond (M.doJoint {t} z) Y (S ∪ (A ∪ B)) z =
      cond (M.doJoint {t} x) Y (A ∪ B) x := by
  have hw := disjoint_union_right.mpr ⟨hsa, hsb⟩
  have fixed (z : ∀ i, V i) (hz : z ∈ off S x) :
      M.doJoint {t} z = M.doJoint {t} x :=
    M.doJoint_congr {t} (agree hz hts.symm)
  rcases hd with ⟨hsep, ha, hs⟩ | hsep
  · have weight (z : ∀ i, V i) :
        cond (M.doJoint {t} z) S (A ∪ B) z = cond M.joint S A z := by
      rw [union_comm, do_markov M dc hG hts htb hta hsb hsa hab.symm hsep,
        unchanged_given M dc hG hts hta hsa ha hs]
    have hp : ∀ z ∈ off S x, 0 < marg (M.doJoint {t} x) (S ∪ (A ∪ B)) z := by
      intro z hz
      rw [← fixed z hz]
      exact M.marg_doJoint_pos _ _ _
    rw [← total _ (disjoint_union_right.mpr ⟨hsy, hw⟩) x hp]
    exact sum_congr rfl fun z hz => by rw [← weight, fixed z hz]
  · have ht := disjoint_union_right.mpr ⟨hta, htb⟩
    have e (z : ∀ i, V i) (hz : z ∈ off S x) :
        cond (M.doJoint {t} z) Y (S ∪ (A ∪ B)) z = cond (M.doJoint {t} x) Y (A ∪ B) x := by
      rw [do_markov M dc hG hty hts ht hsy.symm hy hw hsep.symm, fixed z hz]
      exact cond_congr _ _ _ (agree hz (disjoint_union_right.mpr ⟨hsy, hw⟩))
    exact avg_const M hsa e

private theorem do_drop_part {t : ι} {S Y A B : Finset ι}
    (hts : Disjoint {t} S) (hty : Disjoint {t} Y)
    (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hsa : Disjoint S A) (hsb : Disjoint S B) (hab : Disjoint A B)
    (hsy : Disjoint S Y) (hy : Disjoint Y (A ∪ B))
    (hd : (DSep (bar G {t}) S B A ∧ t ∉ ancestors G A ∧ t ∉ ancestors G S) ∨
      DSep (bar G {t}) S Y (A ∪ B)) (x : ∀ i, V i) :
    doAverage M t Y (S ∪ A) B x = doAverage M t Y A B x := by
  unfold doAverage
  rw [union_assoc S A B, split_sum (disjoint_union_right.mpr ⟨hsa, hsb⟩)]
  refine sum_congr rfl fun z _ => ?_
  rw [← do_collapse M dc hG hts hty hta htb hsa hsb hab hsy hy hd z,
    Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [union_comm S A, chain M.joint A S ∅ w (obs_pos M _ _),
    cond_congr M.joint A ∅ (agree hw (by simpa only [union_empty] using hsa)),
    cond_congr M.joint B ∅ (agree hw (by simpa only [union_empty] using hsb)),
    union_empty]
  ac_rfl


end


noncomputable section Context
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Graph ι} {A B J K S X Y Z : Finset ι} {t y : ι}

-- Moving some endpoints into the conditioning set, or dropping them,
-- only shrinks the ancestral graph and the reachable sets.
private theorem dir_shrink {U V W : Finset ι} (h : DSepDir G X Y Z)
    (hu : U ⊆ X) (hv : V ⊆ Y) (hz : Z ⊆ W)
    (hw : U ∪ V ∪ W ⊆ X ∪ Y ∪ Z) : DSepDir G U V W := by
  have ha : ancestors G (U ∪ V ∪ W) ⊆ ancestors G (X ∪ Y ∪ Z) := by
    have e := ancestors_union_shape13 G (U ∪ V ∪ W) (X ∪ Y ∪ Z)
    rw [union_eq_right.mpr hw] at e
    exact union_eq_right.mp e.symm
  have reach (k : ℕ) :
      (addNeighbours G (ancestors G (U ∪ V ∪ W)) W)^[k] (U \ W) ⊆
      (addNeighbours G (ancestors G (X ∪ Y ∪ Z)) Z)^[k] (X \ Z) := by
    induction k with
    | zero =>
      intro i hi
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨hu a, fun e => b (hz e)⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with old | new
      · exact mem_union_left _ (ih old)
      obtain ⟨_, hj, i, hi, ai, aj, he⟩ := mem_filter.mp new
      refine mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _, fun e => hj (hz e), i, ih hi, ha ai, ha aj, ?_⟩)
      rcases he with p | p | ⟨c,hc,p,q⟩
      · exact .inl p
      · exact .inr (.inl p)
      · exact .inr (.inr ⟨c, ha hc, p, q⟩)
  apply disjoint_left.mpr
  intro j hj he
  obtain ⟨a,b⟩ := mem_sdiff.mp he
  exact disjoint_left.mp h (reach _ hj) (mem_sdiff.mpr ⟨hv a, fun e => b (hz e)⟩)

private theorem split_sep (h : DSep G S (A ∪ J) K) :
    DSep G S J (A ∪ K) ∧ DSep G S A K := by
  refine ⟨⟨dir_shrink h.1 Subset.rfl subset_union_right subset_union_right ?_,
    dir_shrink h.2 subset_union_right Subset.rfl subset_union_right ?_⟩,
    ⟨dir_shrink h.1 Subset.rfl subset_union_left Subset.rfl ?_,
    dir_shrink h.2 subset_union_left Subset.rfl Subset.rfl ?_⟩⟩
  · exact (show S ∪ J ∪ (A ∪ K) = S ∪ (A ∪ J) ∪ K by ac_rfl).subset
  · exact (show J ∪ S ∪ (A ∪ K) = A ∪ J ∪ S ∪ K by ac_rfl).subset
  · exact union_subset_union (union_subset_union Subset.rfl subset_union_left) Subset.rfl
  · exact union_subset_union (union_subset_union subset_union_left Subset.rfl) Subset.rfl

variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)

-- Split the second marginal into the context K and the remaining block B.
private theorem avg_split (hb : Disjoint B K) (f : (∀ i, V i) → ℝ) :
    avg M (B ∪ K) ∅ f = avg M K ∅ (avg M B K f) := by
  funext x
  unfold avg
  rw [split_sum hb]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [union_comm B K, chain _ K B ∅ w (obs_pos M _ _), union_empty,
    fixed_cond M hw (show Disjoint B (K ∪ ∅) by simpa), mul_assoc]

private theorem stable_do (h : y ∉ A) (hs : y ∉ S ∪ J) :
    Stable y (fun z => cond (M.doJoint A z) S J z) := by
  intro z u
  have e : M.doJoint A (Function.update z y u) = M.doJoint A z :=
    M.doJoint_congr _ fun i hi => Function.update_of_ne (by rintro rfl; exact h hi) _ _
  simp only [e]
  exact cond_congr _ _ _ fun i hi => Function.update_of_ne (by rintro rfl; exact hs hi) _ _

include dc hG

-- Remove observations J by Rule 1 and then the intervention on A by
-- Rule 3, retaining both the intervention X and observations K.
private theorem drop_context
    (hax : Disjoint A X) (has : Disjoint A S) (haj : Disjoint A J) (hak : Disjoint A K)
    (hxs : Disjoint X S) (hxj : Disjoint X J) (hxk : Disjoint X K)
    (hsj : Disjoint S J) (hsk : Disjoint S K) (hjk : Disjoint J K)
    (hn : Disjoint A (ancestors G K))
    (h : DSep (bar G (A ∪ X)) S (A ∪ J) (X ∪ K)) (z : ∀ i, V i) :
    cond (M.doJoint (A ∪ X) z) S (J ∪ K) z = cond (M.doJoint X z) S K z := by
  obtain ⟨hj, ha⟩ := split_sep h
  rw [← union_assoc] at hj
  have cut : bar (bar G X) A = bar G (A ∪ X) := by
    funext i
    by_cases hi : i ∈ A <;> simp [bar, hi]
  have sub : (bar G X).Sub G := by
    intro i
    unfold bar
    split <;> simp
  have diff : A \ ancestors (bar G X) K = A :=
    sdiff_eq_left.mpr (disjoint_of_subset_right (parentClosure_mono sub K _) hn)
  rw [dc.rule1 G hG M (A ∪ X) S J K z z (fun _ _ => rfl)
    (disjoint_union_left.mpr ⟨has, hxs⟩) (disjoint_union_left.mpr ⟨haj, hxj⟩)
    (disjoint_union_left.mpr ⟨hak, hxk⟩) hsj hsk hjk hj, union_comm A X]
  exact dc.rule3 G hG M X S A K z z (fun _ _ => rfl) hxs hax.symm hxk
    has.symm hsk hak (by rwa [diff, cut])

-- The adjusted joint law at fixed A, J, K is obtained by averaging
-- over B with the observational conditional weight P(B | K).
private theorem context_joint
    (hab : Disjoint A B) (haj : Disjoint A J) (hak : Disjoint A K)
    (hbj : Disjoint B J) (hbk : Disjoint B K) (hjk : Disjoint J K)
    (has : Disjoint A S) (hbs : Disjoint B S) (hjs : Disjoint J S) (hks : Disjoint K S)
    (hn : Disjoint A (ancestors G K))
    (hb : DSep (bar G A) B (A ∪ J) K)
    (he : DSep (under G A) A S (B ∪ (J ∪ K))) :
    avg M B K (cond M.joint S (A ∪ (B ∪ (J ∪ K)))) =
    fun z => cond (M.doJoint A z) S (J ∪ K) z := by
  have weight := drop_context M dc hG (X := ∅) (by simp) hab haj hak
    (by simp) (by simp) (by simp) hbj hbk hjk hn (by simpa using hb)
  simp only [union_empty, M.doJoint_empty] at weight
  have e := exchange M dc hG he has (by simp [hbs.symm, hjs.symm, hks.symm])
    (by simp [hab, haj, hak])
  funext z
  have fix (w : ∀ i, V i) (hw : w ∈ off B z) : M.doJoint A w = M.doJoint A z :=
    M.doJoint_congr _ (agree hw hab.symm)
  have hp (w) (hw : w ∈ off B z) : 0 < marg (M.doJoint A z) (B ∪ (J ∪ K)) w := by
    rw [← fix w hw]
    exact M.marg_doJoint_pos _ _ _
  rw [← total _ (S := S) (by simp [hbs, hbj, hbk]) z hp]
  exact sum_congr rfl fun w hw => by rw [e, ← weight, fix w hw]

-- With K unaffected by treatment, its observed marginal averages the
-- interventional conditional back to the effect.
private theorem avg_do_effect (ht : t ∉ K) (hy : y ∉ K)
    (hn : t ∉ ancestors G K) (x : ∀ i, V i) :
    avg M K ∅ (fun z => cond (M.doJoint {t} z) {y} K z) x = M.effect t y x := by
  have ht' := disjoint_singleton_left.mpr ht
  have fix (z : ∀ i, V i) (hz : z ∈ off K x) : M.doJoint {t} z = M.doJoint {t} x :=
    M.doJoint_congr _ (agree hz ht'.symm)
  have hp (z) (hz : z ∈ off K x) : 0 < marg (M.doJoint {t} x) (K ∪ ∅) z := by
    rw [← fix z hz]
    exact M.marg_doJoint_pos _ _ _
  rw [M.effect_eq_cond hG, ← total _ (S := {y}) (by simp [hy]) x hp]
  refine sum_congr rfl fun z hz => ?_
  rw [union_empty, ← fix z hz, unchanged M dc hG ht' hn]

private theorem scaled_inner (hty : t ≠ y)
    (hta : t ∉ A) (htj : t ∉ J) (htk : t ∉ K)
    (hya : y ∉ A) (hyj : y ∉ J) (hyk : y ∉ K)
    (haj : Disjoint A J) (hak : Disjoint A K) (hjk : Disjoint J K)
    (hn : Disjoint A (ancestors G K))
    (he : DSep (under (bar G A) {t}) {t} {y} (A ∪ (J ∪ K)))
    (h : DSep (bar G (A ∪ {t})) {y} (A ∪ (J ∪ K)) {t} ∨
      ((t ∉ ancestors G K ∧ DSep (bar G A) {t} K (A ∪ J)) ∧
        DSep (bar G (A ∪ {t})) {y} (A ∪ J) ({t} ∪ K))) :
    Scaled M t y
      (avg M K ∅ (fun z => cond (M.doJoint A z) ({t} ∪ {y}) (J ∪ K) z)) := by
  have ex (z : ∀ i, V i) :
      cond (M.doJoint A z) ({t} ∪ {y}) (J ∪ K) z =
      cond (M.doJoint A z) {t} (J ∪ K) z *
        cond (M.doJoint (A ∪ {t}) z) {y} (J ∪ K) z := by
    rw [chain _ _ _ _ _ (M.marg_doJoint_pos _ _ _)]
    congr 1
    exact dc.rule2 G hG M A {y} {t} (J ∪ K) z z (fun _ _ => rfl)
      (by simp [hya]) (by simp [hta]) (by simp [haj, hak]) (by simp [hty.symm])
      (by simp [hyj, hyk]) (by simp [htj, htk]) he.symm
  rcases h with h | ⟨⟨hnt,ht⟩,h⟩
  · have ey := drop_context M dc hG (A := A) (X := {t}) (S := {y}) (J := J ∪ K)
      (K := ∅) (by simp [hta]) (by simp [hya]) (by simp [haj, hak]) (by simp)
      (by simp [hty]) (by simp [htj, htk]) (by simp) (by simp [hyj, hyk])
      (by simp) (by simp) (by simp) (by simpa only [union_empty] using h)
    simp only [union_empty] at ey
    apply scaled_avg M htk hyk
    refine ⟨_, stable_do M (S := {t}) (J := J ∪ K) hya
      (by simp [hty.symm, hyj, hyk]), fun z => ?_⟩
    simp only [ex, ey, M.effect_eq_cond hG]
  · have ey := drop_context M dc hG (A := A) (X := {t}) (S := {y}) (J := J) (K := K)
      (by simp [hta]) (by simp [hya]) haj hak (by simp [hty]) (by simp [htj])
      (by simp [htk]) (by simp [hyj]) (by simp [hyk]) hjk hn h
    have et (z : ∀ i, V i) : cond (M.doJoint A z) {t} (J ∪ K) z =
        cond (M.doJoint A z) {t} J z := by
      rw [union_comm J K]
      exact dc.rule1 G hG M A {t} K J z z (fun _ _ => rfl)
        (by simp [hta]) hak haj (by simp [htk]) (by simp [htj]) hjk.symm ht
    refine ⟨_, stable_do M (S := {t}) (J := J) hya (by simp [hty.symm, hyj]), fun x => ?_⟩
    rw [← avg_do_effect M dc hG htk hyk hnt x, mul_comm]
    apply avg_scale M
    intro z hz
    have fix : M.doJoint A z = M.doJoint A x := M.doJoint_congr _ (agree hz hak.symm)
    have same : cond (M.doJoint A z) {t} J z = cond (M.doJoint A x) {t} J x := by
      rw [fix]
      exact cond_congr _ _ _ (agree hz (by simp [htk, hjk.symm]))
    rw [ex, ey, et, same, mul_comm]

-- J and K are the parts split from the two original roles. The argument
-- applies in either order of the roles.
private theorem scaled_context (hty : t ≠ y)
    (hta : t ∉ A) (htb : t ∉ B) (htj : t ∉ J) (htk : t ∉ K)
    (hya : y ∉ A) (hyb : y ∉ B) (hyj : y ∉ J) (hyk : y ∉ K)
    (hab : Disjoint A B) (haj : Disjoint A J) (hak : Disjoint A K)
    (hbj : Disjoint B J) (hbk : Disjoint B K) (hjk : Disjoint J K)
    (hb : DSep (bar G A) B (A ∪ J) K)
    (hna : ¬ ∃ i ∈ A, i ∈ ancestors G K)
    (ha : DSep (under G A) A ({t} ∪ {y}) (B ∪ (J ∪ K)))
    (he : DSep (under (bar G A) {t}) {t} {y} (A ∪ (J ∪ K)))
    (h : DSep (bar G (A ∪ {t})) {y} (A ∪ (J ∪ K)) {t} ∨
      ((t ∉ ancestors G K ∧ DSep (bar G A) {t} K (A ∪ J)) ∧
        DSep (bar G (A ∪ {t})) {y} (A ∪ J) ({t} ∪ K))) :
    Scaled M t y (q M t y (A ∪ J) (B ∪ K)) := by
  have hn : Disjoint A (ancestors G K) :=
    disjoint_left.mpr fun i hi h => hna ⟨i, hi, h⟩
  have hd : Disjoint (B ∪ K) (A ∪ J) := by
    simp [hab.symm, hbj, hak.symm, hjk.symm]
  have e := context_joint M dc hG hab haj hak hbj hbk hjk
    (by simp [hta, hya]) (by simp [htb, hyb]) (by simp [htj, hyj])
    (by simp [htk, hyk]) hn hb ha
  rw [swap_q, q, nested M hd, empty_union, avg_split M hbk,
    show B ∪ K ∪ (A ∪ J) = A ∪ (B ∪ (J ∪ K)) by ac_rfl, e]
  exact scaled_avg M (by simp [hta, htj]) (by simp [hya, hyj])
    (scaled_inner M dc hG hty hta htj htk hya hyj hyk haj hak hjk hn he h)

end Context

section Bindings

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)

private theorem bind_remove {k : ℕ} {R : Fin (k+2) → Finset (Fin n)}
    (h : Binding R t y) (i : Fin k) (v : Fin n) : Binding (remove R i v) t y := by
  have sub (j) : remove R i v j ⊆ R j := by
    unfold remove
    by_cases e : j = i.succ.succ
    · subst j; rw [Function.update_self]; exact sdiff_subset
    · rw [Function.update_of_ne e]
  constructor
  · rw [remove, Function.update_of_ne (Fin.succ_ne_zero _).symm, h.treatment]
  · rw [remove, Function.update_of_ne (show (1 : Fin (k+2)) ≠ i.succ.succ from fun e => Fin.succ_ne_zero i (Fin.succ_inj.mp e.symm)), h.outcome]
  · exact fun a b e => disjoint_of_subset_left (sub a)
      (disjoint_of_subset_right (sub b) (h.disjoint a b e))

variable {R : Fin 4 → Finset (Fin n)}

private theorem four (h : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  have d := h.disjoint
  refine ⟨?_, ?_, ?_, ?_, ?_, d 2 3 (by decide)⟩
  · simpa [h.treatment, h.outcome] using d 0 1 (by decide)
  · simpa [h.treatment] using d 0 2 (by decide)
  · simpa [h.treatment] using d 0 3 (by decide)
  · simpa [h.outcome] using d 1 2 (by decide)
  · simpa [h.outcome] using d 1 3 (by decide)

private theorem empty_of_not_anc {S : Finset (Fin n)}
    (h : ¬ ∃ i ∈ S, i ∈ ancestors G S) : S = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  apply h
  refine ⟨i, hi, ?_⟩
  unfold ancestors
  induction Fintype.card (Fin n) with
  | zero => exact hi
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact mem_union_left _ ih

include dc hG

private theorem baseC (hr : Binding R t y) (hc : C.HoldsSets G R) :
    Scaled M t y (q M t y (R 2) (R 3)) := by
  obtain ⟨hty, hta, htb, hya, hyb, hab⟩ := four hr
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
    hr.treatment, hr.outcome] at hc
  rcases hc with ⟨h₀, h⟩ | ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ |
    ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
  · rcases h with h | h | h | h
    · exact scaled_joint M dc hG hty hta htb hya hyb hab h₀ (.inl h)
    · exact scaled_outcome M dc hG hty hta htb hya hyb hab h₀ h
    · exact scaled_joint M dc hG hty hta htb hya hyb hab h₀ (.inr h)
    · rw [swap_q]
      exact scaled_joint M dc hG hty htb hta hyb hya hab.symm h₀ (.inr h)
  · exact scaled_adjust M dc hG hty hta htb hya hyb hab h₁ h₂ h₃ h₄
  · rw [swap_q]
    exact scaled_adjust M dc hG hty htb hta hyb hya hab.symm h₁ h₂ h₃ h₄
  · exact scaled_do M dc hG hty hta htb hya hyb hab h₁ h₂ h₃ h₄
  · rw [swap_q]
    exact scaled_do M dc hG hty htb hta hyb hya hab.symm h₁ h₂ h₃ h₄

private theorem baseE₁ (hr : Binding R t y) (hc : C_E1.HoldsSets G R) (x : ∀ i, V i) :
    plain M (R 2) (R 3) {y} {t} x = M.effect t y x := by
  obtain ⟨hty, hta, htb, hya, hyb, hab⟩ := four hr
  simp only [C_E1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
    hr.treatment, hr.outcome, mem_singleton, exists_eq_left] at hc
  rcases hc with ⟨hc, he⟩ | ⟨hc, hn, he⟩ | ⟨hc, hn, he⟩ | ⟨hc, hn, hn', he⟩
  · exact no_adjust M dc hG hty hta htb hya hyb hab hc he x
  · exact one_adjust M dc hG hty hta htb hya hyb hab hc hn he x
  · rw [plain, swap]
    exact one_adjust M dc hG hty htb hta hyb hya hab.symm hc hn he x
  · exact two_adjust M dc hG hty hta htb hya hyb hab hc hn hn' he x

private theorem baseE₂ (hr : Binding R t y) (hc : E₂.HoldsSets G R) (x : ∀ i, V i) :
    plain M (R 2) (R 3) {y} ∅ x = M.effect t y x := by
  simp only [E₂, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_nil,
    biUnion_empty, bar_empty, under_empty, hr.treatment, hr.outcome, mem_singleton,
    exists_eq_left] at hc
  rw [empty_of_not_anc hc.2.1, empty_of_not_anc hc.2.2]
  exact no_treat M dc hG (four hr).1 hc.1 x

-- The three pruning relations differ only in their target S and
-- additional observations U.
private theorem prune_avg {S U : Finset (Fin n)} (hab : Disjoint (R 2) (R 3))
    (hu : Disjoint (R 2 ∪ R 3) U) (hs : Disjoint S (R 2 ∪ (R 3 ∪ U)))
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : DSep G S {v} (U ∪ (remove R i v 2 ∪ remove R i v 3)) ∨
      DSep G (U ∪ R (if i = 0 then 3 else 2)) {v} (remove R i v i.succ.succ)) :
    plain M (R 2) (R 3) S U = plain M (remove R i v 2) (remove R i v 3) S U := by
  rw [disjoint_union_left] at hu
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · apply plain_drop M dc hG (disjoint_union_right.mpr ⟨hab, hu.1⟩) hs hv
    change DSep G S {v} (U ∪ ((R 2 \ {v}) ∪ R 3)) ∨
      DSep G (U ∪ R 3) {v} (R 2 \ {v}) at hd
    rw [show U ∪ ((R 2 \ {v}) ∪ R 3) = (R 2 \ {v}) ∪ (R 3 ∪ U) by ac_rfl,
        union_comm U (R 3)] at hd
    exact hd.imp_right DSep.symm
  · change plain M _ _ _ _ = plain M (R 2) (R 3 \ {v}) S U
    unfold plain
    rw [swap M (R 2) (R 3), swap M (R 2) (R 3 \ {v})]
    rw [union_left_comm] at hs
    apply plain_drop M dc hG (disjoint_union_right.mpr ⟨hab.symm, hu.2⟩) hs hv
    change DSep G S {v} (U ∪ (R 2 ∪ (R 3 \ {v}))) ∨
      DSep G (U ∪ R 2) {v} (R 3 \ {v}) at hd
    rw [show U ∪ (R 2 ∪ (R 3 \ {v})) = (R 3 \ {v}) ∪ (R 2 ∪ U) by ac_rfl,
        union_comm U (R 2)] at hd
    exact hd.imp_right DSep.symm


private theorem prune_q (hr : Binding R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (hd : (D i).HoldsSets G (isolateRole R i v)) :
    q M t y (R 2) (R 3) = q M t y (remove R i v 2) (remove R i v 3) := by
  obtain ⟨_, hta, htb, hya, hyb, hab⟩ := four hr
  apply prune_avg M dc hG (S := {t} ∪ {y}) (U := ∅) hab (by simp)
    (by simp [hta, htb, hya, hyb]) i v hv
  rw [← hr.treatment, ← hr.outcome, empty_union, empty_union]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  all_goals
    simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
      biUnion_empty, union_empty, bar_empty, under_empty] at hd
    exact hd

private theorem pruned₂ (hr : Binding R t y) (hc : Crit.Pruned E₂ DE₂ G R)
    (x : ∀ i, V i) : plain M (R 2) (R 3) {y} ∅ x = M.effect t y x := by
  induction hc with
  | base R h => exact baseE₂ M dc hG hr h x
  | step R i v hv hd _ ih =>
    obtain ⟨_, _, _, hya, hyb, hab⟩ := four hr
    refine Eq.trans (congrFun (prune_avg M dc hG hab (U := ∅) (S := {y})
      (by simp) (by simp [hya, hyb]) i v hv ?_) x) (ih (bind_remove hr i v))
    rw [← hr.outcome, empty_union, empty_union]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    all_goals
      simp only [DE₂, Matrix.cons_val_zero, Matrix.cons_val_one, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] at hd
      exact hd


omit dc hG in
private theorem outcome_ne : ∀ i : Fin 2, (1 : Fin 4) ≠ i.succ.succ := by decide

omit dc hG in
private theorem isolated_disjoint (hR : Binding (k := 2) R t y) {i : Fin 2} {v : Fin n}
    (hv : v ∈ R i.succ.succ) (j : Fin 4) :
    Disjoint {v} (remove R i v j) := by
  by_cases hj : j = i.succ.succ
  · subst j
    rw [remove, Function.update_self]
    exact disjoint_sdiff
  · rw [remove, Function.update_of_ne hj]
    exact disjoint_of_subset_left (singleton_subset_iff.mpr hv) (hR.disjoint _ _ (Ne.symm hj))

omit dc hG in
private theorem regroup_id (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  have hs : ∀ i : Fin 4, (![[0], [1], [2], [3]] : Fin 4 → List (Fin 4)) i = [i] :=
    by decide
  funext i
  simp only [regroup, hs, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty]

private theorem do_removal (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (hd : (D_E1_2 i).HoldsSets G (isolateRole R i v))
    (x : ∀ j, V j) :
    doAverage M t (R 1) (R 2) (R 3) x =
      doAverage M t (remove R i v 1) (remove R i v 2) (remove R i v 3) x := by
  let P := remove R i v
  have hp : Binding (k := 2) P t y := bind_remove hR i v
  have hs : ∀ j, Disjoint {v} (P j) := isolated_disjoint hR hv
  have orig (j : Fin 4) (hj : j ≠ i.succ.succ) : R j = P j := by
    unfold P remove
    rw [Function.update_of_ne hj]
  have restore : R i.succ.succ = {v} ∪ P i.succ.succ := by
    unfold P remove
    rw [Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  have ht : isolateRole R i v 0 = {t} := hp.treatment
  have hts : Disjoint ({t} : Finset (Fin n)) {v} := by
    rw [← hp.treatment]
    exact (hs 0).symm
  have htr (j : Fin 4) (hj : 0 ≠ j) : Disjoint {t} (P j) := by
    rw [← hp.treatment]
    exact hp.disjoint 0 j hj
  have hya := hp.disjoint 1 2 (by decide)
  have hyb := hp.disjoint 1 3 (by decide)
  have hab := hp.disjoint 2 3 (by decide)
  rw [orig 1 (outcome_ne i)]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · change R 2 = {v} ∪ P 2 at restore
    rw [restore, orig 3 (by decide)]
    refine do_drop_part M dc hG hts (htr 1 (by decide)) (htr 2 (by decide))
      (htr 3 (by decide)) (hs 2) (hs 3) hab (hs 1)
      (disjoint_union_right.mpr ⟨hya, hyb⟩) ?_ x
    simp only [D_E1_2, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      under_empty, bar_empty, ht, mem_singleton, exists_eq_left] at hd
    exact hd
  · change R 3 = {v} ∪ P 3 at restore
    rw [restore, orig 2 (by decide), doAverage_swap,
      doAverage_swap M t (P 1) (P 2) (P 3)]
    refine do_drop_part M dc hG hts (htr 1 (by decide)) (htr 3 (by decide))
      (htr 2 (by decide)) (hs 3) (hs 2) hab.symm (hs 1)
      (disjoint_union_right.mpr ⟨hyb, hya⟩) ?_ x
    rw [union_comm (P 3) (P 2)]
    simp only [D_E1_2, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
      biUnion_empty, union_empty, under_empty, bar_empty, ht, mem_singleton,
      exists_eq_left] at hd
    exact hd

private theorem do_pruned (hR : Binding (k := 2) R t y)
    (hc : Crit.Pruned C_E1_2 D_E1_2 G R) (x : ∀ i, V i) :
    doAverage M t (R 1) (R 2) (R 3) x = M.effect t y x := by
  induction hc with
  | base R hc =>
    simp only [C_E1_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_nil,
      biUnion_empty, bar_empty, under_empty] at hc
    have hone : cond M.joint ∅ ∅ x = 1 := by
      rw [cond, empty_union, div_self (obs_pos M _ _).ne']
    rw [empty_of_not_anc hc.1, empty_of_not_anc hc.2, hR.outcome,
      doAverage, empty_union, off_empty, sum_singleton, hone, one_mul, one_mul,
      M.effect_eq_cond hG]
  | step R i v hv hd _ ih =>
    rw [do_removal M dc hG hR i v hv hd x]
    exact ih (bind_remove hR i v)

private theorem pruned₁ (hr : Binding R t y) (hc : H_E1 n G R)
    (x : ∀ i, V i) : plain M (R 2) (R 3) {y} {t} x = M.effect t y x := by
  unfold H_E1 at hc
  induction hc with
  | base R h =>
    rcases h with h | ⟨hw, he⟩ | ⟨hw, he⟩
    · exact baseE₁ M dc hG hr h x
    · rw [regroup_id] at he
      obtain ⟨hty, hta, htb, hya, hyb, hab⟩ := four hr
      simp only [W_E1_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
        hr.treatment, hr.outcome] at hw
      have e := drop_obs M dc hG hw (by simp [hty.symm]) (by simp [hya, hyb])
        (by simp [hta, htb])
      rw [← pruned₂ M dc hG hr he x, nested M hab, nested M hab, empty_union, funext e]
    · rw [regroup_id] at he
      obtain ⟨hty, hta, htb, hya, hyb, hab⟩ := four hr
      simp only [W_E1_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
        hr.treatment, hr.outcome] at hw
      have e := exchange M dc hG hw (by simp [hty]) (by simp [hya, hyb]) (by simp [hta, htb])
      rw [← do_pruned M dc hG hr he x, hr.outcome]
      unfold plain mix doAverage
      simp only [empty_union, show R 2 ∪ (R 3 ∪ {t}) = {t} ∪ (R 2 ∪ R 3) by ac_rfl, e]
  | step R i v hv hd _ ih =>
    obtain ⟨hty, hta, htb, hya, hyb, hab⟩ := four hr
    refine Eq.trans (congrFun (prune_avg M dc hG hab (U := {t}) (S := {y})
      (by simp [hta, htb]) (by simp [hya, hyb, hty.symm]) i v hv ?_) x)
      (ih (bind_remove hr i v))
    rw [← hr.treatment, ← hr.outcome, or_comm]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    all_goals
      simp only [D_E1, Matrix.cons_val_zero, Matrix.cons_val_one, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] at hd
      exact hd

variable {P : Fin 6 → Finset (Fin n)}

omit dc hG in
private theorem vec2 (a b c d : Crit 7) : ![a,b,c,d] 2 = c := rfl

omit dc hG in
private theorem vec3 (a b c d : Crit 7) : ![a,b,c,d] 3 = d := rfl

private theorem cancel_step (hr : Binding P t y) (b : Bool) (i : Fin 4) (v : Fin n)
    (hv : v ∈ P i.succ.succ)
    (hd : ((bif b then D₁ else D₂) i).HoldsSets G (isolateRole P i v)) :
    mix M (P 2) (P 3) (P 4) (P 5) (P 1) (bif b then P 0 else ∅) =
    mix M (remove P i v 2) (remove P i v 3) (remove P i v 4) (remove P i v 5)
      (P 1) (bif b then P 0 else ∅) := by
  let U := bif b then P 0 else ∅
  have hu (j : Fin 6) (hj : j ≠ 0) : Disjoint (P j) U := by
    cases b
    · exact disjoint_empty_right _
    · exact hr.disjoint j 0 hj
  have ha := hr.disjoint 2 4 (by decide)
  have hb := hr.disjoint 3 5 (by decide)
  have hab : Disjoint (P 2 ∪ P 4) (P 3 ∪ (P 5 ∪ U)) := by
    simp only [disjoint_union_left, disjoint_union_right]
    repeat' first | apply And.intro | exact hu _ (by decide) | exact hr.disjoint _ _ (by decide)
  have hba : Disjoint (P 3 ∪ P 5) (P 2 ∪ (P 4 ∪ U)) := by
    simp only [disjoint_union_left, disjoint_union_right]
    repeat' first | apply And.intro | exact hu _ (by decide) | exact hr.disjoint _ _ (by decide)
  have hs : Disjoint (P 1) (P 2 ∪ (P 3 ∪ (P 4 ∪ (P 5 ∪ U)))) := by
    simp only [disjoint_union_right]
    repeat' first | apply And.intro | exact hu _ (by decide) | exact hr.disjoint _ _ (by decide)
  have hs' : Disjoint (P 1) (P 3 ∪ (P 2 ∪ (P 5 ∪ (P 4 ∪ U)))) := by
    rw [union_left_comm (P 3) (P 2), union_left_comm (P 5) (P 4)]
    exact hs
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · apply mix_drop M dc hG ha hab hs hv
    cases b
    · simp only [Bool.cond_false, D₂, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
        roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, bar_empty, under_empty] at hd
      simp only [MayDrop, U, Bool.cond_false, union_empty]
      exact hd
    · simp only [Bool.cond_true, D₁, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
        roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, bar_empty, under_empty] at hd
      exact hd
  · rw [swap M (P 2), swap M (remove P 1 v 2)]
    apply mix_drop M dc hG hb hba hs' hv
    rw [MayDrop, union_left_comm (P 3 \ {v}) (P 2), union_left_comm (P 5) (P 4)]
    cases b
    · simp only [Bool.cond_false, D₂, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] at hd
      simp only [U, Bool.cond_false, union_empty]
      exact hd
    · simp only [Bool.cond_true, D₁, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] at hd
      exact hd
  · apply mix_forget M dc hG ha (disjoint_union_left.mp hab).2 hs hv
    cases b
    · simp only [Bool.cond_false, D₂, vec2, Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
        bar_empty, under_empty] at hd
      simp only [MayForget, U, Bool.cond_false, union_empty]
      exact hd
    · simp only [Bool.cond_true, D₁, vec2, Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
        bar_empty, under_empty] at hd
      exact hd
  · rw [swap M (P 2), swap M (remove P 3 v 2)]
    apply mix_forget M dc hG hb (disjoint_union_left.mp hba).2 hs' hv
    rw [MayForget, union_left_comm (P 3) (P 2), union_left_comm (P 5 \ {v}) (P 4)]
    cases b
    · simp only [Bool.cond_false, D₂, vec3, Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
        bar_empty, under_empty] at hd
      simp only [U, Bool.cond_false, union_empty]
      exact hd
    · simp only [Bool.cond_true, D₁, vec3, Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
        bar_empty, under_empty] at hd
      exact hd


private theorem cancel_treatment (hr : Binding P t y) (hl : L.HoldsSets G P) :
    mix M (P 2) (P 3) (P 4) (P 5) (P 1) (P 0) =
    mix M (P 2) (P 3) (P 4) (P 5) (P 1) ∅ := by
  simp only [L, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hl
  have e := drop_obs M dc hG hl (hr.disjoint 1 0 (by decide))
    (by simp only [disjoint_union_right]; repeat' first | apply And.intro | exact hr.disjoint _ _ (by decide))
    (by simp only [disjoint_union_right]; repeat' first | apply And.intro | exact hr.disjoint _ _ (by decide))
  unfold mix
  rw [show P 2 ∪ (P 3 ∪ (P 4 ∪ (P 5 ∪ P 0))) =
    P 0 ∪ (P 2 ∪ (P 3 ∪ (P 4 ∪ P 5))) by ac_rfl]
  simp only [e, union_empty]

private theorem cancelled (hr : Binding P t y) {b : Bool}
    (hc : CancelsTwo L D₁ D₂ H_E1 (E₂.pruned DE₂) n G b P)
    (x : ∀ i, V i) :
    mix M (P 2) (P 3) (P 4) (P 5) (P 1) (bif b then P 0 else ∅) x =
      M.effect t y x := by
  induction hc with
  | done b P h5 h4 he =>
    change P 5 = ∅ at h5
    change P 4 = ∅ at h4
    have hb : Binding (k := 2) (fun i => P i.castSucc.castSucc) t y := by
      refine ⟨hr.treatment, hr.outcome, fun i j hij => hr.disjoint _ _ ?_⟩
      simpa using hij
    rw [h5, h4, hr.outcome, hr.treatment]
    cases b
    · exact pruned₂ M dc hG hb he x
    · exact pruned₁ M dc hG hb he x
  | treatment P hl _ ih =>
    rw [Bool.cond_true, cancel_treatment M dc hG hr hl]
    exact ih hr
  | step b P i v hv hd _ ih =>
    rw [cancel_step M dc hG hr b i v hv hd]
    have hb := bind_remove hr i v
    have e := ih hb
    rw [hb.outcome, hb.treatment, ← hr.outcome, ← hr.treatment] at e
    exact e


omit dc hG in
private theorem bind_split {k : ℕ} {Q : Fin (k + 2) → Finset (Fin n)}
    (h : Binding Q t y) (i : Fin k) {J : Finset (Fin n)} (hj : J ⊆ Q i.succ.succ) :
    Binding (isolateSet Q i J) t y := by
  let Q' := Function.update Q i.succ.succ (Q i.succ.succ \ J)
  have old (a : Fin (k+2)) : isolateSet Q i J a.castSucc = Q' a := by
    unfold isolateSet
    rw [Fin.snoc_castSucc]
  have new : isolateSet Q i J (Fin.last (k+2)) = J := by
    unfold isolateSet
    rw [Fin.snoc_last]
  have sub (a) : Q' a ⊆ Q a := by
    unfold Q'
    by_cases e : a = i.succ.succ
    · subst a; rw [Function.update_self]; exact sdiff_subset
    · rw [Function.update_of_ne e]
  have sep (a) : Disjoint (Q' a) J := by
    unfold Q'
    by_cases e : a = i.succ.succ
    · subst a; rw [Function.update_self]; exact sdiff_disjoint
    · rw [Function.update_of_ne e]
      exact disjoint_of_subset_right hj (h.disjoint _ _ e)
  constructor
  · refine (old 0).trans ?_
    unfold Q'
    rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, h.treatment]
  · refine (old 1).trans ?_
    unfold Q'
    rw [Function.update_of_ne (show (1 : Fin (k+2)) ≠ i.succ.succ from
      fun e => Fin.succ_ne_zero i (Fin.succ_inj.mp e.symm)), h.outcome]
  · intro a b
    refine Fin.lastCases ?_ (fun j => ?_) a
    · refine Fin.lastCases ?_ (fun l => ?_) b
      · exact fun h => (h rfl).elim
      · intro _
        rw [new, old]
        exact (sep l).symm
    · refine Fin.lastCases ?_ (fun l => ?_) b
      · intro _
        rw [new, old]
        exact sep j
      · intro he
        rw [old, old]
        exact disjoint_of_subset_left (sub j) (disjoint_of_subset_right (sub l)
          (h.disjoint j l (fun e => he (congrArg Fin.castSucc e))))

private theorem baseCancel (hr : Binding R t y)
    (hc : GraphCond.cancelTwo 0 1 W L D₁ D₂ H_E1 (E₂.pruned DE₂) n G R) :
    Scaled M t y (q M t y (R 2) (R 3)) := by
  obtain ⟨J, hj, K, hk, hw, hc⟩ := hc
  have hp := bind_split (bind_split hr 0 hj) (Fin.castSucc (1 : Fin 2)) hk
  change J ⊆ R 2 at hj
  change K ⊆ R 3 at hk
  simp only [W, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hw
  change DSep G (R 0) ((R 2 \ J) ∪ (R 3 \ K)) (J ∪ K) at hw
  rw [hr.treatment] at hw
  have hm := cancelled M dc hG hp hc
  change ∀ x, mix M (R 2 \ J) (R 3 \ K) J K (R 1) (R 0) x = M.effect t y x at hm
  rw [hr.treatment, hr.outcome] at hm
  obtain ⟨hty, hta, htb, hya, hyb, hab⟩ := four hr
  have hd : Disjoint ((R 2 \ J) ∪ (R 3 \ K)) (J ∪ K) := by
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨sdiff_disjoint, disjoint_of_subset_left sdiff_subset
        (disjoint_of_subset_right hk hab)⟩,
      disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right hj hab.symm),
      sdiff_disjoint⟩
  have hjk := disjoint_of_subset_left hj (disjoint_of_subset_right hk hab)
  have e := scaled_shared M dc hG
    (show t ∉ (R 2 \ J) ∪ (R 3 \ K) by simp [hta, htb])
    (show t ∉ J ∪ K by simp [mt (@hj t) hta, mt (@hk t) htb])
    (show y ∉ J ∪ K by simp [mt (@hj y) hya, mt (@hk y) hyb])
    hty hd hjk hw hm
  rwa [sdiff_union_of_subset hj, sdiff_union_of_subset hk] at e


private theorem via_parts (hr : Binding P t y)
    (hw : W_1.HoldsSets G P ∨ W_2.HoldsSets G P) :
    Scaled M t y (q M t y (P 2 ∪ P 4) (P 3 ∪ P 5)) := by
  have hty : t ≠ y := by
    simpa [hr.treatment, hr.outcome] using hr.disjoint 0 1 (by decide)
  have ht (i : Fin 6) (hi : 0 ≠ i) : t ∉ P i := by
    simpa [hr.treatment] using hr.disjoint 0 i hi
  have hy (i : Fin 6) (hi : 1 ≠ i) : y ∉ P i := by
    simpa [hr.outcome] using hr.disjoint 1 i hi
  simp only [W_1, W_2, Crit.HoldsSets, Mut.graphSets, roleUnion,
    List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty, hr.treatment, hr.outcome, mem_singleton, exists_eq_left] at hw
  rcases hw with ⟨hb, hn, ha, he, h⟩ | ⟨hb, hn, ha, he, h⟩
  · refine scaled_context M dc hG hty ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hb hn ha he h
    all_goals first | exact ht _ (by decide) | exact hy _ (by decide)
                    | exact hr.disjoint _ _ (by decide)
  · rw [swap_q]
    refine scaled_context M dc hG hty ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hb hn ha he h
    all_goals first | exact ht _ (by decide) | exact hy _ (by decide)
                    | exact hr.disjoint _ _ (by decide)

private theorem baseVia (hr : Binding R t y) {w : Crit 6} {c : GraphCond 4}
    (hw : w = W_1 ∨ w = W_2)
    (hc : GraphCond.viaTwo 0 1 w ![[0], [1], [2], [3]] c n G R) :
    Scaled M t y (q M t y (R 2) (R 3)) := by
  obtain ⟨J, hj, K, hk, h, _⟩ := hc
  have hp := bind_split (bind_split hr 0 hj) (Fin.castSucc (1 : Fin 2)) hk
  have e := via_parts M dc hG hp (by
    rcases hw with rfl | rfl
    · exact .inl h
    · exact .inr h)
  change J ⊆ R 2 at hj
  change K ⊆ R 3 at hk
  change Scaled M t y (q M t y ((R 2 \ J) ∪ J) ((R 3 \ K) ∪ K)) at e
  rwa [sdiff_union_of_subset hj, sdiff_union_of_subset hk] at e

private theorem scaled_pruned (hr : Binding R t y) (hc : H n G R) :
    Scaled M t y (q M t y (R 2) (R 3)) := by
  unfold H at hc
  induction hc with
  | base R h =>
    rcases h with h | h | h | h
    · exact baseC M dc hG hr h
    · exact baseCancel M dc hG hr h
    · exact baseVia M dc hG hr (w := W_1) (.inl rfl) h
    · exact baseVia M dc hG hr (w := W_2) (.inr rfl) h
  | step R i v hv hd _ ih =>
    rw [prune_q M dc hG hr i v hv hd]
    exact ih (bind_remove hr i v)

end Bindings

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hr hc card M x
  obtain ⟨hty, _, _, hya, hyb, _⟩ := four hr
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_div, SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob,
    hr.treatment, hr.outcome]
  exact normalize M hG hty (by simp [hya, hyb]) (scaled_pruned M (dc n card) hG hr hc) x


end IdTheory.Discovered.Shape26

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape26.F IdTheory.Discovered.Shape26.H :=
  IdTheory.Discovered.Shape26.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape26.F IdTheory.Discovered.Shape26.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape26.sufficient

#print axioms IdTheory.Discovered.Shape26.sufficient
