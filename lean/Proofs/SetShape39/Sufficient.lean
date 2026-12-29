import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetPart

namespace IdTheory.Discovered.Shape39

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(y | a, b, t) (sum_{t} P(b | t) P(t | a))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 1 {0, 2, 3}) (.sum {0} (.mul (.prob 3 {0}) (.prob 0 {2}))))))

/-- The criterion: false. -/
def C : Crit 4 := .ff

/-- When a variable `C` may be removed, from A: ((({B} ⊥ {C} | {T, A} in G) ∧ ({T} ⊥ {C} | {A} in G)) ∨ (({B} ⊥ {C} | {T, A} in G) ∧ ({T, Y, B} ⊥ {C} | {A} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T, B} ⊥ {C} | {A} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))); from B: (({Y} ⊥ {C} | {T, A, B} in G) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [0] [4] [2])) (.or (.and (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [0, 1, 3] [4] [2])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0, 3] [4] [2])) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))), (.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3])))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): ({T} ⊥ {A} | {} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [0] [2] [])

/-- Its criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({Y} ⊥ {T} | {A} in G[under T])) ∨ (({Y} ⊥ {A} | {T, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T])) ∨ (({A} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {A, B} in G[under T]))). -/
def C_1 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [1] [0] [2]))) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [3]))) (.and (.dsep ⟨[], []⟩ [2] [3] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3])))))))

/-- Its removals: (({T, B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_1_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: (¬(T ∈ An(Y) in G) ∧ ¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_1_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_1_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the effect: P(y | a, b, do(t)) averaged: ({T} ⊥ {Y} | {A, B} in G[under T]). -/
def W_1_2 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_1_2 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: ((({C} ⊥ {B} | {A} in G[bar T]) ∧ (¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])); ((({C} ⊥ {A} | {B} in G[bar T]) ∧ (¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])). -/
def D_1_2 : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[0], []⟩ [4] [3] [2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3])), (.or (.and (.dsep ⟨[0], []⟩ [4] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_1.sets
    (GraphCond.or (GraphCond.viaWhole W_1_1 ![[0], [1], [2], [3]] (C_1_1.pruned D_1_1))
    (GraphCond.viaWhole W_1_2 ![[0], [1], [2], [3]] (C_1_2.pruned D_1_2)))) D_1

/-- A step to P(y | do(a), t, c, b) averaged with the weights of the formula: ({Y} ⊥ {A} | {B, C, T} in G[under A]). -/
def W_2 : Crit 5 := (.dsep ⟨[], [2]⟩ [1] [2] [3, 4, 0])

/-- Its criterion: ((¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G) ∧ ¬(C ∈ An(C) in G)) ∧ ({T} ⊥ {Y} | {} in G[under T])). -/
def C_2 : Crit 5 := (.and (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.not (.anc ⟨[], []⟩ 3 3)) (.not (.anc ⟨[], []⟩ 4 4)))) (.dsep ⟨[], [0]⟩ [0] [1] []))

/-- Its removals: (({Y} ⊥ {D} | {T, A, B, C} in G[bar A]) ∨ ((¬(D ∈ An(B) in G) ∧ ¬(D ∈ An(C) in G) ∧ ¬(D ∈ An(T) in G)) ∧ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,D]))); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A]) ∨ (({D} ⊥ {A} | {B, T} in G[under A]) ∧ (¬(C ∈ An(C) in G) ∨ (({T} ⊥ {C} | {} in G) ∧ ({D} ⊥ {C} | {T, A, B} in G[bar A]))))); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A]) ∨ (for some part E of A: (({D} ⊥ {T} | {C} in G) ∧ ¬(E ∈ An(C) in G) ∧ ({D} ⊥ {A, E} | {C} in G[bar E]) ∧ ({D} ⊥ {B, T} | {A, E, C} in G[bar A,E])))). -/
def D_2 : Fin 3 → GraphCond 6 := ![(GraphCond.or (Crit.sets ((.dsep ⟨[2], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (Crit.sets ((.and (.and (.not (.anc ⟨[], []⟩ 5 3)) (.and (.not (.anc ⟨[], []⟩ 5 4)) (.not (.anc ⟨[], []⟩ 5 0)))) (.dsep ⟨[2, 5], []⟩ [1] [5] [0, 2, 3, 4])) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (Crit.sets ((.and (.dsep ⟨[], [2]⟩ [5] [2] [3, 0]) (.or (.not (.anc ⟨[], []⟩ 4 4)) (.and (.dsep ⟨[], []⟩ [0] [4] []) (.dsep ⟨[2], []⟩ [5] [4] [0, 2, 3])))) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (GraphCond.somePart 0 (.and (.dsep ⟨[], []⟩ [5] [0] [4]) (.and (.not (.anc ⟨[], []⟩ 6 4)) (.and (.dsep ⟨[6], []⟩ [5] [2, 6] [4]) (.dsep ⟨[2, 6], []⟩ [5] [3, 0] [2, 6, 4]))))))]

/-- A step to P(y | do(a, t), c, b) averaged with the weights of the formula: ({Y} ⊥ {A, T} | {B, C} in G[under A,T]). -/
def W_3 : Crit 5 := (.dsep ⟨[], [2, 0]⟩ [1] [2, 0] [3, 4])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G) ∧ ¬(C ∈ An(C) in G)). -/
def C_3 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.not (.anc ⟨[], []⟩ 3 3)) (.not (.anc ⟨[], []⟩ 4 4))))

/-- Its removals: (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ ((¬(D ∈ An(B) in G) ∧ ¬(D ∈ An(C) in G)) ∧ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T,D]))); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (({D} ⊥ {A, T} | {B} in G[under A,T]) ∧ (¬(C ∈ An(C) in G) ∨ (({T} ⊥ {C} | {} in G) ∧ ({D} ⊥ {C} | {T, A, B} in G[bar A,T]))))); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (for some part E of A: (({D} ⊥ {T} | {C} in G) ∧ ¬(E ∈ An(C) in G) ∧ ({D} ⊥ {A, E} | {C} in G[bar E]) ∧ ({D} ⊥ {B, T} | {A, E, C} in G[bar A,T,E])))). -/
def D_3 : Fin 3 → GraphCond 6 := ![(GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (Crit.sets ((.and (.and (.not (.anc ⟨[], []⟩ 5 3)) (.not (.anc ⟨[], []⟩ 5 4))) (.dsep ⟨[2, 0, 5], []⟩ [1] [5] [0, 2, 3, 4])) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (Crit.sets ((.and (.dsep ⟨[], [2, 0]⟩ [5] [2, 0] [3]) (.or (.not (.anc ⟨[], []⟩ 4 4)) (.and (.dsep ⟨[], []⟩ [0] [4] []) (.dsep ⟨[2, 0], []⟩ [5] [4] [0, 2, 3])))) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (GraphCond.somePart 0 (.and (.dsep ⟨[], []⟩ [5] [0] [4]) (.and (.not (.anc ⟨[], []⟩ 6 4)) (.and (.dsep ⟨[6], []⟩ [5] [2, 6] [4]) (.dsep ⟨[2, 0, 6], []⟩ [5] [3, 0] [2, 6, 4]))))))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] H_1)
    (GraphCond.or (GraphCond.via 0 W_2 ![[0], [1], [2], [4], [3]] (GraphCond.PrunedBy C_2.sets D_2))
    (GraphCond.via 0 W_3 ![[0], [1], [2], [4], [3]] (GraphCond.PrunedBy C_3.sets D_3))))) D
/- Set probability, graph lemmas and the two simpler averages, adapted
from the set sufficiency proofs of Shapes 13 and 12. -/
private theorem seed_subset_ancestors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S := by
  unfold ancestors
  generalize Fintype.card ι = m
  induction m with
  | zero => exact Subset.rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans subset_union_left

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
  have htXW : t ∉ X ∪ W := fun ht => h (seed_subset_ancestors G _ ht)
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

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Split off the inner sum over S, including when S is empty. -/
private theorem split_sum {S R : Finset ι} (h : Disjoint S R)
    (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off (S ∪ R) x, f z = ∑ z ∈ off R x, ∑ w ∈ off S z, f w := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hiR, hSR⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_off_insert (by simp [hi, hiR]), ih hSR]
    exact sum_congr rfl fun z _ => (sum_off_insert hi z f).symm

private theorem sum_marg_set (f : (∀ i, V i) → ℝ) {S K : Finset ι}
    (h : Disjoint S K) (x : ∀ i, V i) :
    ∑ z ∈ off S x, marg f (S ∪ K) z = marg f K x := by
  induction S using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hiK, hSK⟩ := disjoint_insert_left.mp h
    have hn : i ∉ S ∪ K := by simp [hi, hiK]
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert f hn, ih hSK]

private theorem agree_off {S K : Finset ι} {x z : ∀ i, V i}
    (hz : z ∈ off S x) (h : Disjoint S K) :
    ∀ i ∈ K, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (fun hs => disjoint_left.mp h hs hi)

private theorem chain (f : (∀ i, V i) → ℝ) (S A U : Finset ι)
    (z : ∀ i, V i) (hp : 0 < marg f (A ∪ U) z) :
    cond f (S ∪ A) U z = cond f A U z * cond f S (A ∪ U) z := by
  unfold cond
  rw [union_assoc, div_mul_div_comm, mul_comm (marg f U z),
    mul_div_mul_left _ _ hp.ne']

private theorem total_set (f : (∀ i, V i) → ℝ) {S Y K : Finset ι}
    (hy : Disjoint S Y) (hk : Disjoint S K) (x : ∀ i, V i)
    (hp : ∀ z ∈ off S x, 0 < marg f (S ∪ K) z) :
    ∑ z ∈ off S x, cond f S K z * cond f Y (S ∪ K) z = cond f Y K x := by
  calc
    _ = ∑ z ∈ off S x, marg f (S ∪ (Y ∪ K)) z / marg f K x := by
      refine sum_congr rfl fun z hz => ?_
      rw [← chain f Y S K z (hp z hz)]
      unfold cond
      rw [union_comm Y S, union_assoc, marg_congr f K (agree_off hz hk)]
    _ = _ := by
      rw [← Finset.sum_div, sum_marg_set f (disjoint_union_right.mpr ⟨hy, hk⟩)]
      rfl

variable {G : Graph ι} (M : Model G V)

private theorem joint_pos (K : Finset ι) (x : ∀ i, V i) :
    0 < marg M.joint K x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos _ _ _

private theorem normalized {S K : Finset ι} (h : Disjoint S K) (x : ∀ i, V i) :
    ∑ z ∈ off S x, cond M.joint S K z = 1 := by
  calc
    _ = ∑ z ∈ off S x, marg M.joint (S ∪ K) z / marg M.joint K x := by
      refine sum_congr rfl fun z hz => ?_
      unfold cond
      rw [marg_congr M.joint K (agree_off hz h)]
    _ = _ := by
      rw [← Finset.sum_div, sum_marg_set _ h, div_self (joint_pos M K x).ne']

variable (dc : DoCalculus ι V) (hG : Acyclic G)

include dc hG in
private theorem markov {Y Z K : Finset ι} (hyz : Disjoint Y Z)
    (hyk : Disjoint Y K) (hzk : Disjoint Z K) (hs : DSep G Y Z K)
    (z : ∀ i, V i) :
    cond M.joint Y (Z ∪ K) z = cond M.joint Y K z := by
  simpa only [Model.doJoint_empty] using
    dc.rule1 G hG M ∅ Y Z K z z (fun _ _ => rfl) (by simp) (by simp)
      (by simp) hyz hyk hzk (by simpa only [bar_empty, empty_union] using hs)

/- The weight of S can be conditioned on L as well as K, or the
outcome can ignore S. Both allow us to sum out S. -/
include dc hG in
private theorem collapse {S Y K L : Finset ι} (hsk : Disjoint S K)
    (hsl : Disjoint S L) (hkl : Disjoint K L) (hsy : Disjoint S Y)
    (hy : Disjoint Y (K ∪ L))
    (hs : DSep G L S K ∨ DSep G Y S (K ∪ L)) (x : ∀ i, V i) :
    ∑ z ∈ off S x, cond M.joint S K z * cond M.joint Y (S ∪ (K ∪ L)) z =
      cond M.joint Y (K ∪ L) x := by
  have hw := disjoint_union_right.mpr ⟨hsk, hsl⟩
  rcases hs with hs | hs
  · have e (z : ∀ i, V i) : cond M.joint S (K ∪ L) z = cond M.joint S K z := by
      rw [union_comm]
      exact markov M dc hG hsl hsk hkl.symm hs.symm z
    simpa only [e] using total_set M.joint hsy hw x (fun z _ => joint_pos M _ z)
  · calc
      _ = ∑ z ∈ off S x, cond M.joint S K z * cond M.joint Y (K ∪ L) x := by
        refine sum_congr rfl fun z hz => ?_
        rw [markov M dc hG hsy.symm hy hw hs z,
          cond_congr M.joint Y (K ∪ L) (agree_off hz (disjoint_union_right.mpr ⟨hsy, hw⟩))]
      _ = _ := by rw [← Finset.sum_mul, normalized M hsk, one_mul]

/-- T is the set of treatment variables in the outcome conditional.
It is empty after the step to the simpler formula. -/
private noncomputable def average (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A ∅ z *
    (cond M.joint B ∅ z * cond M.joint Y (T ∪ (A ∪ B)) z)

private theorem average_swap (T Y A B : Finset ι) (x : ∀ i, V i) :
    average M T Y A B x = average M T Y B A x := by
  unfold average
  rw [union_comm A B]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem average_empty (T Y B : Finset ι) (x : ∀ i, V i) :
    average M T Y ∅ B x =
      ∑ z ∈ off B x, cond M.joint B ∅ z * cond M.joint Y (T ∪ B) z := by
  have e (z : ∀ i, V i) : cond M.joint ∅ ∅ z = 1 := by
    rw [cond, empty_union, div_self (joint_pos M _ _).ne']
  simp only [average, empty_union, e, one_mul]

/- Split S off from the first role, factor its weight by the chain rule
and sum it out under either of the two removal conditions. -/
include dc hG in
private theorem drop_part {S T Y A B : Finset ι}
    (hsa : Disjoint S A) (hsl : Disjoint S (T ∪ B))
    (hal : Disjoint A (T ∪ B)) (hsy : Disjoint S Y)
    (hy : Disjoint Y (T ∪ (A ∪ B)))
    (hs : DSep G (T ∪ B) S A ∨ DSep G Y S (T ∪ (A ∪ B)))
    (x : ∀ i, V i) :
    average M T Y (S ∪ A) B x = average M T Y A B x := by
  have hsb := (disjoint_union_right.mp hsl).2
  have hsr := disjoint_union_right.mpr ⟨hsa, hsb⟩
  rw [union_left_comm T A B] at hy hs
  unfold average
  rw [union_assoc S A B, split_sum hsr]
  refine sum_congr rfl fun z _ => ?_
  rw [union_left_comm T A B, ← collapse M dc hG hsa hsl hal hsy hy hs z,
    Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [chain M.joint S A ∅ w (joint_pos M _ _),
    cond_congr M.joint A ∅ (agree_off hw (by simpa only [union_empty] using hsa)),
    cond_congr M.joint B ∅ (agree_off hw (by simpa only [union_empty] using hsb)),
    union_empty, union_left_comm T S, union_left_comm T A B]
  ac_rfl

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

include dc hG in
private theorem observe {t y : ι} {B : Finset ι} (hyt : Disjoint ({y} : Finset ι) {t})
    (hyb : Disjoint {y} B) (htb : Disjoint {t} B)
    (hs : DSep (under G {t}) {y} {t} B) (z : ∀ i, V i) :
    cond M.joint {y} ({t} ∪ B) z = cond (M.doJoint {t} z) {y} B z := by
  simpa only [Model.doJoint_empty, empty_union] using
    dc.rule2 G hG M ∅ {y} {t} B z z (fun _ _ => rfl) (by simp) (by simp)
      (by simp) hyt hyb htb (by simpa only [bar_empty, empty_union] using hs)

/- In the second step the two weights are still observational. Only the
outcome conditional uses the interventional law. -/
private noncomputable def doAverage (t : ι) (Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A ∅ z *
    (cond M.joint B ∅ z * cond (M.doJoint {t} z) Y (A ∪ B) z)

private theorem doAverage_swap (t : ι) (Y A B : Finset ι) (x : ∀ i, V i) :
    doAverage M t Y A B x = doAverage M t Y B A x := by
  unfold doAverage
  rw [union_comm A B]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

include dc hG in
private theorem do_markov {t : ι} {Y Z K : Finset ι}
    (hty : Disjoint {t} Y) (htz : Disjoint {t} Z) (htk : Disjoint {t} K)
    (hyz : Disjoint Y Z) (hyk : Disjoint Y K) (hzk : Disjoint Z K)
    (hs : DSep (bar G {t}) Y Z K) (z : ∀ i, V i) :
    cond (M.doJoint {t} z) Y (Z ∪ K) z = cond (M.doJoint {t} z) Y K z :=
  dc.rule1 G hG M {t} Y Z K z z (fun _ _ => rfl) hty htz htk hyz hyk hzk
    (condition_root (by simp [bar]) hs)

/- If S and A are both non-descendants, Rule 3 also applies to the
conditional weight of S given A. -/
include dc hG in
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
include dc hG in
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
    M.doJoint_congr {t} (agree_off hz hts.symm)
  rcases hd with ⟨hsep, ha, hs⟩ | hsep
  · have weight (z : ∀ i, V i) :
        cond (M.doJoint {t} z) S (A ∪ B) z = cond M.joint S A z := by
      rw [union_comm, do_markov M dc hG hts htb hta hsb hsa hab.symm hsep,
        unchanged_given M dc hG hts hta hsa ha hs]
    have hp : ∀ z ∈ off S x, 0 < marg (M.doJoint {t} x) (S ∪ (A ∪ B)) z := by
      intro z hz
      rw [← fixed z hz]
      exact M.marg_doJoint_pos _ _ _
    rw [← total_set _ hsy hw x hp]
    exact sum_congr rfl fun z hz => by rw [← weight, fixed z hz]
  · have ht := disjoint_union_right.mpr ⟨hta, htb⟩
    have e (z : ∀ i, V i) (hz : z ∈ off S x) :
        cond (M.doJoint {t} z) Y (S ∪ (A ∪ B)) z = cond (M.doJoint {t} x) Y (A ∪ B) x := by
      rw [do_markov M dc hG hty hts ht hsy.symm hy hw hsep.symm, fixed z hz]
      exact cond_congr _ _ _ (agree_off hz (disjoint_union_right.mpr ⟨hsy, hw⟩))
    rw [← one_mul (cond (M.doJoint {t} x) Y (A ∪ B) x), ← normalized M hsa x,
      Finset.sum_mul]
    exact sum_congr rfl fun z hz => by rw [e z hz]

include dc hG in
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
  rw [chain M.joint S A ∅ w (joint_pos M _ _),
    cond_congr M.joint A ∅ (agree_off hw (by simpa only [union_empty] using hsa)),
    cond_congr M.joint B ∅ (agree_off hw (by simpa only [union_empty] using hsb)),
    union_empty]
  ac_rfl

include dc hG in
private theorem adjust_cut {t y : ι} {B : Finset ι} (hyt : Disjoint ({y} : Finset ι) {t})
    (hyb : Disjoint {y} B) (htb : Disjoint {t} B) (hn : DSep (bar G {t}) B {t} ∅)
    (hs : DSep (under G {t}) {y} {t} B) (x : ∀ i, V i) :
    ∑ z ∈ off B x, cond M.joint B ∅ z * cond M.joint {y} ({t} ∪ B) z =
      M.effect t y x := by
  have invariant (z : ∀ i, V i) :
      cond (M.doJoint {t} z) B ∅ z = cond M.joint B ∅ z := by
    simpa only [empty_union, Model.doJoint_empty] using
      dc.rule3 G hG M ∅ B {t} ∅ z z (fun _ _ => rfl) (by simp) (by simp)
        (by simp) htb.symm (by simp) (by simp) (by
          simpa only [bar_empty, ancestors_empty, sdiff_empty, empty_union] using hn)
  have fixed (z : ∀ i, V i) (hz : z ∈ off B x) :
      M.doJoint {t} z = M.doJoint {t} x :=
    M.doJoint_congr {t} (agree_off hz htb.symm)
  have hp : ∀ z ∈ off B x, 0 < marg (M.doJoint {t} x) (B ∪ ∅) z := by
    intro z hz
    rw [← fixed z hz]
    exact M.marg_doJoint_pos _ _ _
  rw [M.effect_eq_cond hG, ← total_set _ hyb.symm (by simp) x hp]
  refine sum_congr rfl fun z hz => ?_
  rw [union_empty, ← fixed z hz, invariant, observe M dc hG hyt hyb htb hs]

include dc hG in
private theorem adjust {t y : ι} {B : Finset ι} (hyt : Disjoint ({y} : Finset ι) {t})
    (hyb : Disjoint {y} B) (htb : Disjoint {t} B) (hn : t ∉ ancestors G B)
    (hs : DSep (under G {t}) {y} {t} B) (x : ∀ i, V i) :
    ∑ z ∈ off B x, cond M.joint B ∅ z * cond M.joint {y} ({t} ∪ B) z =
      M.effect t y x := by
  exact adjust_cut M dc hG hyt hyb htb
    (separated_after_cut (by simpa only [union_empty] using hn)) hs x

/- If the outcome ignores the first role, adjust for the second. -/
include dc hG in
private theorem adjust_one {t y : ι} {A B : Finset ι}
    (hyt : Disjoint ({y} : Finset ι) {t})
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B)
    (hta : Disjoint {t} A) (htb : Disjoint {t} B) (hab : Disjoint A B)
    (hi : DSep G {y} A ({t} ∪ B)) (hn : t ∉ ancestors G B)
    (he : DSep (under G {t}) {y} {t} B) (x : ∀ i, V i) :
    average M {t} {y} A B x = M.effect t y x := by
  have hd := drop_part M dc hG (S := A) (T := {t}) (Y := {y}) (A := ∅) (B := B)
    (by simp) (disjoint_union_right.mpr ⟨hta.symm, hab⟩) (by simp) hya.symm
    (by simpa only [empty_union] using disjoint_union_right.mpr ⟨hyt, hyb⟩)
    (Or.inr (by simpa only [empty_union] using hi)) x
  rw [union_empty] at hd
  rw [hd, average_empty]
  exact adjust M dc hG hyt hyb htb hn he x

/- When both roles are ignored, their weights separately sum to one. -/
include dc hG in
private theorem ignore_both {T Y A B : Finset ι}
    (hyt : Disjoint Y T) (hys : Disjoint Y (A ∪ B))
    (hts : Disjoint T (A ∪ B)) (hab : Disjoint A B)
    (hi : DSep G Y (A ∪ B) T) (x : ∀ i, V i) :
    average M T Y A B x = cond M.joint Y T x := by
  have he (z : ∀ i, V i) (hz : z ∈ off (A ∪ B) x) :
      cond M.joint Y (T ∪ (A ∪ B)) z = cond M.joint Y T x := by
    rw [union_comm, markov M dc hG hys hyt hts.symm hi z]
    exact cond_congr _ _ _ (agree_off hz (disjoint_union_right.mpr ⟨hys.symm, hts.symm⟩))
  unfold average
  calc
    _ = ∑ z ∈ off (A ∪ B) x, cond M.joint A ∅ z *
          (cond M.joint B ∅ z * cond M.joint Y T x) := by
        exact sum_congr rfl fun z hz => by rw [he z hz]
    _ = ∑ z ∈ off B x, cond M.joint B ∅ z * cond M.joint Y T x := by
        rw [split_sum hab]
        refine sum_congr rfl fun z _ => ?_
        have hb (w : ∀ i, V i) (hw : w ∈ off A z) :
            cond M.joint B ∅ w = cond M.joint B ∅ z :=
          cond_congr _ _ _ (agree_off hw (by simpa only [union_empty] using hab))
        rw [← one_mul (cond M.joint B ∅ z * _), ← normalized M (S := A) (K := ∅) (by simp) z,
          Finset.sum_mul]
        exact sum_congr rfl fun w hw => by rw [hb w hw]
    _ = _ := by rw [← Finset.sum_mul, normalized M (by simp), one_mul]

end

private def F13 : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.prob 1 {0, 2, 3}))))

section

variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem eval_average (R : Fin 4 → Finset (Fin n)) (x : ∀ i, V i) :
    (F13.bindSets R).eval M.joint x = average M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F13, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, biUnion_empty,
    average, off]

include dc hG in
private theorem base_case (hR : Binding (k := 2) R t y) (hc : C_1.HoldsSets G R)
    (x : ∀ i, V i) : (F13.bindSets R).eval M.joint x = M.effect t y x := by
  rw [eval_average, hR.treatment, hR.outcome]
  simp only [C_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
    hR.treatment, hR.outcome, mem_singleton, exists_eq_left] at hc
  let A := R 2
  let B := R 3
  have hyt : Disjoint ({y} : Finset (Fin n)) {t} := by
    simpa only [hR.treatment, hR.outcome] using hR.disjoint 1 0 (by decide)
  have hya : Disjoint {y} A := by
    simpa only [hR.outcome] using hR.disjoint 1 2 (by decide)
  have hyb : Disjoint {y} B := by
    simpa only [hR.outcome] using hR.disjoint 1 3 (by decide)
  have hta : Disjoint {t} A := by
    simpa only [hR.treatment] using hR.disjoint 0 2 (by decide)
  have htb : Disjoint {t} B := by
    simpa only [hR.treatment] using hR.disjoint 0 3 (by decide)
  have hab : Disjoint A B := hR.disjoint 2 3 (by decide)
  have hys := disjoint_union_right.mpr ⟨hya, hyb⟩
  have hts := disjoint_union_right.mpr ⟨hta, htb⟩
  rcases hc with ⟨hi, he⟩ | ⟨hi, hn, he⟩ | ⟨hi, hn, he⟩ | ⟨hi, ha, hb, he⟩
  · rw [ignore_both M dc hG hyt hys hts hab hi, M.effect_eq_cond hG]
    simpa only [union_empty] using observe M dc hG hyt (by simp) (by simp) he x
  · rw [average_swap]
    exact adjust_one M dc hG hyt hyb hya htb hta hab.symm hi hn he x
  · exact adjust_one M dc hG hyt hya hyb hta htb hab hi hn he x
  · -- Independence makes the joint adjustment weight equal to the product.
    have hn : t ∉ ancestors G (A ∪ B) := by
      rw [ancestors_union_shape13, mem_union]
      exact not_or.mpr ⟨ha, hb⟩
    unfold average
    refine Eq.trans ?_ (adjust M dc hG hyt hys hts hn he x)
    refine sum_congr rfl fun z _ => ?_
    have hw := markov M dc hG hab (by simp) (by simp) hi z
    rw [union_empty] at hw
    rw [chain M.joint A B ∅ z (joint_pos M _ _), union_empty, hw]
    ac_rfl

private theorem treatment_ne : ∀ i : Fin 2, (0 : Fin 4) ≠ i.succ.succ := by decide
private theorem outcome_ne : ∀ i : Fin 2, (1 : Fin 4) ≠ i.succ.succ := by decide

private theorem binding_remove (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n) :
    Binding (k := 2) (remove R i v) t y := by
  have sub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases hj : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact sdiff_subset
    · rw [remove, Function.update_of_ne hj]
  constructor
  · rw [remove, Function.update_of_ne (treatment_ne i), hR.treatment]
  · rw [remove, Function.update_of_ne (outcome_ne i), hR.outcome]
  · intro j k hjk
    exact disjoint_of_subset_left (sub j) (disjoint_of_subset_right (sub k) (hR.disjoint j k hjk))

private theorem isolated_disjoint (hR : Binding (k := 2) R t y) {i : Fin 2} {v : Fin n}
    (hv : v ∈ R i.succ.succ) (j : Fin 4) :
    Disjoint {v} (remove R i v j) := by
  by_cases hj : j = i.succ.succ
  · subst j
    rw [remove, Function.update_self]
    exact disjoint_sdiff
  · rw [remove, Function.update_of_ne hj]
    exact disjoint_of_subset_left (singleton_subset_iff.mpr hv) (hR.disjoint _ _ (Ne.symm hj))

/- Removals for both formulas. In the simpler formula the conditioning
set T is empty and the two alternatives occur in reverse order. -/
include dc hG in
private theorem removal (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (T : Finset (Fin n))
    (hd : (T = R 0 ∧ (D_1 i).HoldsSets G (isolateRole R i v)) ∨
          (T = ∅ ∧ (D_1_1 i).HoldsSets G (isolateRole R i v)))
    (x : ∀ j, V j) :
    average M T (R 1) (R 2) (R 3) x =
      average M T (remove R i v 1) (remove R i v 2) (remove R i v 3) x := by
  let P := remove R i v
  have hp : Binding (k := 2) P t y := binding_remove hR i v
  have hs : ∀ j, Disjoint {v} (P j) := isolated_disjoint hR hv
  have orig (j : Fin 4) (hj : j ≠ i.succ.succ) : R j = P j := by
    unfold P remove
    rw [Function.update_of_ne hj]
  have restore : R i.succ.succ = {v} ∪ P i.succ.succ := by
    unfold P remove
    rw [Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  have ht : T ⊆ P 0 := by
    rw [← orig 0 (treatment_ne i)]
    rcases hd with ⟨e, _⟩ | ⟨e, _⟩ <;> simp [e]
  have hst := disjoint_of_subset_right ht (hs 0)
  have hyt := disjoint_of_subset_right ht (hp.disjoint 1 0 (by decide))
  have hat := disjoint_of_subset_right ht (hp.disjoint 2 0 (by decide))
  have hbt := disjoint_of_subset_right ht (hp.disjoint 3 0 (by decide))
  have hya := hp.disjoint 1 2 (by decide)
  have hyb := hp.disjoint 1 3 (by decide)
  have hab := hp.disjoint 2 3 (by decide)
  rw [orig 1 (outcome_ne i)]
  rw [orig 0 (treatment_ne i)] at hd
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · change R 2 = {v} ∪ P 2 at restore
    rw [restore, orig 3 (by decide)]
    refine drop_part M dc hG (hs 2) (disjoint_union_right.mpr ⟨hst, hs 3⟩)
      (disjoint_union_right.mpr ⟨hat, hab⟩) (hs 1)
      (disjoint_union_right.mpr ⟨hyt, disjoint_union_right.mpr ⟨hya, hyb⟩⟩) ?_ x
    simp only [D_1, D_1_1, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    rcases hd with ⟨e, h⟩ | ⟨e, h⟩
    · rw [e]
      exact h
    · rw [e, empty_union, empty_union, or_comm]
      exact h
  · change R 3 = {v} ∪ P 3 at restore
    rw [restore, orig 2 (by decide), average_swap,
      average_swap M T (P 1) (P 2) (P 3)]
    refine drop_part M dc hG (hs 3) (disjoint_union_right.mpr ⟨hst, hs 2⟩)
      (disjoint_union_right.mpr ⟨hbt, hab.symm⟩) (hs 1)
      (disjoint_union_right.mpr ⟨hyt, disjoint_union_right.mpr ⟨hyb, hya⟩⟩) ?_ x
    rw [union_comm (P 3) (P 2)]
    simp only [D_1, D_1_1, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
    rcases hd with ⟨e, h⟩ | ⟨e, h⟩
    · rw [e]
      exact h
    · rw [e, empty_union, empty_union, or_comm]
      exact h

/- A nonempty set always contains a variable ancestral to itself. -/
private theorem empty_of_no_ancestor {S : Finset (Fin n)}
    (h : ¬ ∃ i ∈ S, i ∈ ancestors G S) : S = ∅ := by
  ext i
  simp only [notMem_empty, iff_false]
  exact fun hi => h ⟨i, hi, seed_subset_ancestors G S hi⟩

include dc hG in
private theorem simpler (hR : Binding (k := 2) R t y)
    (hc : Crit.Pruned C_1_1 D_1_1 G R) (x : ∀ i, V i) :
    average M ∅ (R 1) (R 2) (R 3) x = M.effect t y x := by
  induction hc with
  | base R hc =>
    simp only [C_1_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_nil,
      biUnion_empty, bar_empty, under_empty, hR.treatment, hR.outcome,
      mem_singleton, exists_eq_left] at hc
    obtain ⟨hn, ha, hb⟩ := hc
    have hty : Disjoint ({t} : Finset (Fin n)) {y} := by
      simpa only [hR.treatment, hR.outcome] using hR.disjoint 0 1 (by decide)
    rw [empty_of_no_ancestor ha, empty_of_no_ancestor hb, hR.outcome,
      average_empty, off_empty, sum_singleton, empty_union, M.effect_eq_cond hG,
      unchanged M dc hG hty hn]
    have hone : cond M.joint ∅ ∅ x = 1 := by
      rw [cond, empty_union, div_self (joint_pos M _ _).ne']
    rw [hone, one_mul]
  | step R i v hv hd _ ih =>
    rw [removal M dc hG hR i v hv ∅ (Or.inr ⟨rfl, hd⟩) x]
    exact ih (binding_remove hR i v)

private theorem regroup_id (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  have hs : ∀ i : Fin 4, (![[0], [1], [2], [3]] : Fin 4 → List (Fin 4)) i = [i] :=
    by decide
  funext i
  simp only [regroup, hs, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty]

include dc hG in
private theorem via_simpler (hR : Binding (k := 2) R t y)
    (hw : W_1_1.HoldsSets G R) (hc : Crit.Pruned C_1_1 D_1_1 G R) (x : ∀ i, V i) :
    (F13.bindSets R).eval M.joint x = M.effect t y x := by
  simp only [W_1_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  have hy := disjoint_union_right.mpr
    ⟨hR.disjoint 1 2 (by decide), hR.disjoint 1 3 (by decide)⟩
  have ht := disjoint_union_right.mpr
    ⟨hR.disjoint 0 2 (by decide), hR.disjoint 0 3 (by decide)⟩
  rw [eval_average, ← simpler M dc hG hR hc x]
  unfold average
  refine sum_congr rfl fun z _ => ?_
  rw [empty_union, markov M dc hG (hR.disjoint 1 0 (by decide)) hy ht hw z]

include dc hG in
private theorem do_removal (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (hd : (D_1_2 i).HoldsSets G (isolateRole R i v))
    (x : ∀ j, V j) :
    doAverage M t (R 1) (R 2) (R 3) x =
      doAverage M t (remove R i v 1) (remove R i v 2) (remove R i v 3) x := by
  let P := remove R i v
  have hp : Binding (k := 2) P t y := binding_remove hR i v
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
    simp only [D_1_2, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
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
    simp only [D_1_2, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
      biUnion_empty, union_empty, under_empty, bar_empty, ht, mem_singleton,
      exists_eq_left] at hd
    exact hd

include dc hG in
private theorem do_pruned (hR : Binding (k := 2) R t y)
    (hc : Crit.Pruned C_1_2 D_1_2 G R) (x : ∀ i, V i) :
    doAverage M t (R 1) (R 2) (R 3) x = M.effect t y x := by
  induction hc with
  | base R hc =>
    simp only [C_1_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_nil,
      biUnion_empty, bar_empty, under_empty] at hc
    have hone : cond M.joint ∅ ∅ x = 1 := by
      rw [cond, empty_union, div_self (joint_pos M _ _).ne']
    rw [empty_of_no_ancestor hc.1, empty_of_no_ancestor hc.2, hR.outcome,
      doAverage, empty_union, off_empty, sum_singleton, hone, one_mul, one_mul,
      M.effect_eq_cond hG]
  | step R i v hv hd _ ih =>
    rw [do_removal M dc hG hR i v hv hd x]
    exact ih (binding_remove hR i v)

include dc hG in
private theorem via_do (hR : Binding (k := 2) R t y)
    (hw : W_1_2.HoldsSets G R) (hc : Crit.Pruned C_1_2 D_1_2 G R) (x : ∀ i, V i) :
    (F13.bindSets R).eval M.joint x = M.effect t y x := by
  simp only [W_1_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    hR.treatment, hR.outcome] at hw
  have hyt : Disjoint ({y} : Finset (Fin n)) {t} := by
    simpa only [hR.treatment, hR.outcome] using hR.disjoint 1 0 (by decide)
  have hy : Disjoint {y} (R 2 ∪ R 3) := by
    rw [← hR.outcome]
    exact disjoint_union_right.mpr ⟨hR.disjoint 1 2 (by decide), hR.disjoint 1 3 (by decide)⟩
  have ht : Disjoint {t} (R 2 ∪ R 3) := by
    rw [← hR.treatment]
    exact disjoint_union_right.mpr ⟨hR.disjoint 0 2 (by decide), hR.disjoint 0 3 (by decide)⟩
  rw [eval_average, ← do_pruned M dc hG hR hc x, hR.treatment, hR.outcome]
  unfold average doAverage
  exact sum_congr rfl fun z _ => by rw [observe M dc hG hyt hy ht hw.symm z]

end

private theorem sufficient13 : Formula.SetSufficient F13 H_1 := by
  intro dc n G hG R t y hR hc card M x
  unfold H_1 at hc
  induction hc with
  | base R hc =>
    rcases hc with hc | ⟨hw, hs⟩ | ⟨hw, hs⟩
    · exact base_case M (dc n card) hG hR hc x
    · unfold Crit.pruned at hs
      rw [regroup_id] at hs
      exact via_simpler M (dc n card) hG hR hw hs x
    · unfold Crit.pruned at hs
      rw [regroup_id] at hs
      exact via_do M (dc n card) hG hR hw hs x
  | step R i v hv hd _ ih =>
    rw [eval_average, removal M (dc n card) hG hR i v hv (R 0) (Or.inl ⟨rfl, hd⟩) x]
    have h := ih (binding_remove hR i v)
    rw [eval_average, (binding_remove hR i v).treatment] at h
    rw [hR.treatment]
    exact h

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
variable {S T A B Y K Q : Finset ι}

/- Decomposition and weak union. Shrinking the ancestral set and
blocking more vertices can only shrink the sets reached at each step. -/
private theorem restrict_sep_dir {X Z U W L : Finset ι} (h : DSepDir G X Z K)
    (hu : U ⊆ X) (hw : W ⊆ Z) (hl : K ⊆ L) (he : U ∪ W ∪ L ⊆ X ∪ Z ∪ K) :
    DSepDir G U W L := by
  let E := ancestors G (U ∪ W ∪ L)
  let D := ancestors G (X ∪ Z ∪ K)
  have hed : E ⊆ D := by
    have hsub := congrArg (ancestors G) (union_eq_right.mpr he)
    rw [ancestors_union_shape13] at hsub
    exact union_eq_right.mp hsub
  have edge {i j : ι} (he' : moralAdj G E i j) : moralAdj G D i j := by
    refine ⟨hed he'.1, hed he'.2.1, ?_⟩
    rcases he'.2.2 with e | e | ⟨c,hc,hi,hj⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨c,hed hc,hi,hj⟩)
  have sub (m : ℕ) : (addNeighbours G E L)^[m] (U \ L) ⊆
      (addNeighbours G D K)^[m] (X \ K) := by
    induction m with
    | zero => exact sdiff_subset_sdiff hu hl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with hi | hi
      · exact mem_union_left _ (ih hi)
      obtain ⟨hiL,j,hj,he'⟩ := (mem_filter.mp hi).2
      exact mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _, fun hiK => hiL (hl hiK), j, ih hj, edge he'⟩)
  exact Disjoint.mono (sub _) (sdiff_subset_sdiff hw hl) h

private theorem restrict_sep {X Z U W L : Finset ι} (h : DSep G X Z K)
    (hu : U ⊆ X) (hw : W ⊆ Z) (hl : K ⊆ L) (he : U ∪ W ∪ L ⊆ X ∪ Z ∪ K) :
    DSep G U W L :=
  ⟨restrict_sep_dir h.1 hu hw hl he, restrict_sep_dir h.2 hw hu hl
    (by rw [union_comm W U, union_comm Z X]; exact he)⟩

private theorem sep_left {X Z U : Finset ι} (h : DSep G X Z K) (hu : U ⊆ X) :
    DSep G U Z K :=
  restrict_sep h hu Subset.rfl Subset.rfl
    (union_subset_union (union_subset_union hu Subset.rfl) Subset.rfl)

private theorem sep_move {X Z U : Finset ι} (h : DSep G (X ∪ U) Z K) :
    DSep G U Z (X ∪ K) :=
  restrict_sep h subset_union_right Subset.rfl subset_union_right (by
    rw [show U ∪ Z ∪ (X ∪ K) = X ∪ U ∪ Z ∪ K by ac_rfl])

/-- A sum over T preserves invariance under changing S. -/
private theorem sum_invariant (f : (∀ i, V i) → ℝ) (hst : Disjoint S T)
    (hf : ∀ x z, z ∈ off S x → f z = f x)
    {x z : ∀ i, V i} (hz : z ∈ off S x) :
    ∑ w ∈ off T z, f w = ∑ w ∈ off T x, f w := by
  induction T using Finset.induction_on generalizing f with
  | empty => simpa only [off_empty, sum_singleton] using hf x z hz
  | @insert i T hi ih =>
    rw [sum_off_insert hi, sum_off_insert hi]
    apply ih _ (disjoint_insert_right.mp hst).2
    intro a b hb
    refine sum_congr rfl fun u _ => hf _ _ ?_
    refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩
    by_cases hji : j = i
    · subst j
      simp only [Function.update_self]
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]
      exact (mem_filter.mp hb).2 j hj

private theorem fixed_cond (hs : Disjoint S (Y ∪ K))
    {x z : ∀ i, V i} (hz : z ∈ off S x) :
    cond M.joint Y K z = cond M.joint Y K x :=
  cond_congr _ _ _ (agree_off hz hs)

/-- The treatment is rebound inside this sum. -/
private noncomputable def mix (T A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ w ∈ off T x, cond M.joint B T w * cond M.joint T A w

/-- Q records the current conditioning set of the outcome factor. -/
private noncomputable def value (T Y A B Q : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A T z *
    (cond M.joint Y Q z * mix M T A B z)

private theorem mix_fixed (hst : Disjoint S T) (hsa : Disjoint S A) (hsb : Disjoint S B)
    {x z : ∀ i, V i} (hz : z ∈ off S x) :
    mix M T A B z = mix M T A B x := by
  refine sum_invariant _ hst (fun a b hb => ?_) hz
  rw [fixed_cond M (disjoint_union_right.mpr ⟨hsb,hst⟩) hb,
    fixed_cond M (disjoint_union_right.mpr ⟨hst,hsa⟩) hb]

private theorem mix_empty (hta : Disjoint T A) (x : ∀ i, V i) :
    mix M T A ∅ x = 1 := by
  have e (w : ∀ i, V i) : cond M.joint ∅ T w = 1 := by
    rw [cond, empty_union, div_self (joint_pos M _ _).ne']
  simp only [mix, e, one_mul, normalized M hta]

/-- Marginalize a subset of B by exchanging its sum with the treatment sum. -/
private theorem mix_sum (hst : Disjoint S T) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (x : ∀ i, V i) :
    ∑ z ∈ off S x, mix M T A (S ∪ B) z = mix M T A B x := by
  unfold mix
  rw [← split_sum hst.symm, union_comm T S, split_sum hst]
  refine sum_congr rfl fun z _ => ?_
  have hd := disjoint_union_right.mpr ⟨hsb,hst⟩
  rw [← mul_one (cond M.joint B T z * _), ← normalized M hd z, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [chain M.joint S B T w (joint_pos M _ _), fixed_cond M hd hw,
    fixed_cond M (disjoint_union_right.mpr ⟨hst,hsa⟩) hw]
  ac_rfl

include dc hG in
private theorem mix_marginal (hta : Disjoint T A) (htb : Disjoint T B)
    (h : DSep G T A ∅ ∨ DSep G T B ∅) (x : ∀ i, V i) :
    mix M T A B x = cond M.joint B ∅ x := by
  unfold mix
  rcases h with ha | hb
  · have e := markov M dc hG hta (by simp) (by simp) ha
    simp only [union_empty] at e
    rw [← total_set M.joint htb (disjoint_empty_right _) x (fun z _ => joint_pos M _ z)]
    refine sum_congr rfl fun z _ => ?_
    rw [union_empty, e, mul_comm]
  · have e := markov M dc hG htb.symm (by simp) (by simp) hb.symm
    simp only [union_empty] at e
    rw [← mul_one (cond M.joint B ∅ x), ← normalized M hta x, Finset.mul_sum]
    refine sum_congr rfl fun z hz => ?_
    rw [e, fixed_cond M (by rw [union_empty]; exact htb) hz]

include dc hG in
private theorem mix_forget (hst : Disjoint S T) (hsa : Disjoint S A) (hta : Disjoint T A)
    (h : DSep G T S A) (B : Finset ι) (x : ∀ i, V i) :
    mix M T (S ∪ A) B x = mix M T A B x := by
  simp only [mix, markov M dc hG hst.symm hta hsa h]

include dc hG in
private theorem mix_extend (hst : Disjoint S T) (hsb : Disjoint S B) (htb : Disjoint T B)
    (h : DSep G T S B) (A : Finset ι) (x : ∀ i, V i) :
    mix M T A (S ∪ B) x = cond M.joint S B x * mix M T A B x := by
  unfold mix
  rw [Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [chain M.joint S B T w (joint_pos M _ _), union_comm B T,
    markov M dc hG hst hsb htb h.symm, fixed_cond M (disjoint_union_right.mpr
      ⟨hst.symm,htb⟩) hw]
  ac_rfl
end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
variable {S T A B Y K Q : Finset ι}

include dc hG in
private theorem forget_input (hys : Disjoint Y S) (hyq : Disjoint Y Q)
    (hsq : Disjoint S Q) (h : DSep G Y S Q) (T A B : Finset ι) (x : ∀ i, V i) :
    value M T Y A B (S ∪ Q) x = value M T Y A B Q x := by
  simp only [value, markov M dc hG hys hyq hsq h]

/-- With S absent from the outcome, summing over S in B just
marginalizes the inner mixture. -/
private theorem sum_B (hst : Disjoint S T) (hsa : Disjoint S A)
    (hsb : Disjoint S B) (hsy : Disjoint S Y) (hsq : Disjoint S Q) (x : ∀ i, V i) :
    value M T Y A (S ∪ B) Q x = value M T Y A B Q x := by
  unfold value
  rw [union_left_comm A S B, split_sum (disjoint_union_right.mpr ⟨hsa,hsb⟩)]
  refine sum_congr rfl fun z _ => ?_
  rw [← mix_sum M hst hsa hsb z, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [fixed_cond M (disjoint_union_right.mpr ⟨hsa,hst⟩) hw,
    fixed_cond M (disjoint_union_right.mpr ⟨hsy,hsq⟩) hw]

/- Otherwise, independence given B lets us extract P(S | B) from
the mixture and apply total probability to the outcome. -/
include dc hG in
private theorem chain_B (hst : Disjoint S T) (hsa : Disjoint S A)
    (hsb : Disjoint S B) (hsy : Disjoint S Y) (htb : Disjoint T B)
    (hsk : Disjoint S K) (hbk : Disjoint B K) (hy : Disjoint Y (B ∪ K))
    (ht : DSep G T S B) (hk : DSep G K S B) (x : ∀ i, V i) :
    value M T Y A (S ∪ B) (S ∪ (B ∪ K)) x = value M T Y A B (B ∪ K) x := by
  unfold value
  rw [union_left_comm A S B, split_sum (disjoint_union_right.mpr ⟨hsa,hsb⟩)]
  refine sum_congr rfl fun z _ => ?_
  rw [← collapse M dc hG hsb hsk hbk hsy hy (Or.inl hk) z, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [mix_extend M dc hG hst hsb htb ht, mix_fixed M hst hsa hsb hw,
    fixed_cond M (disjoint_union_right.mpr ⟨hsa,hst⟩) hw]
  ac_rfl

/- The treatment factor in the mixture forgets S. Only the A weight
and the outcome remain to be averaged over S. -/
include dc hG in
private theorem sum_A {Q' : Finset ι} (hst : Disjoint S T) (hsa : Disjoint S A)
    (hsb : Disjoint S B) (hta : Disjoint T A) (ht : DSep G T S A)
    (hy : ∀ z : ∀ i, V i, ∑ w ∈ off S z, cond M.joint S (A ∪ T) w *
      cond M.joint Y Q' w = cond M.joint Y Q z) (x : ∀ i, V i) :
    value M T Y (S ∪ A) B Q' x = value M T Y A B Q x := by
  unfold value
  rw [union_assoc S A B, split_sum (disjoint_union_right.mpr ⟨hsa,hsb⟩)]
  refine sum_congr rfl fun z _ => ?_
  rw [← hy z, Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [mix_forget M dc hG hst hsa hta ht, mix_fixed M hst hsa hsb hw,
    chain M.joint S A T w (joint_pos M _ _),
    fixed_cond M (disjoint_union_right.mpr ⟨hsa,hst⟩) hw]
  ac_rfl

private theorem sum_unused (hsk : Disjoint S K) (hsy : Disjoint S Y)
    (hsq : Disjoint S Q) (x : ∀ i, V i) :
    ∑ z ∈ off S x, cond M.joint S K z * cond M.joint Y Q z =
      cond M.joint Y Q x := by
  rw [← one_mul (cond M.joint Y Q x), ← normalized M hsk x, Finset.sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [fixed_cond M (disjoint_union_right.mpr ⟨hsy,hsq⟩) hw]

/- K can be any part of the A role, including all of it or none of it. -/
private theorem nested_total (hka : K ⊆ A) (hat : Disjoint A T) (hay : Disjoint A Y)
    (x : ∀ i, V i) :
    ∑ z ∈ off A x, cond M.joint A T z * cond M.joint Y (K ∪ T) z =
      cond M.joint Y T x := by
  have hs : Disjoint (A \ K) (K ∪ T) := disjoint_union_right.mpr
    ⟨sdiff_disjoint, disjoint_of_subset_left sdiff_subset hat⟩
  have hh := split_sum (S := A \ K) (R := K) sdiff_disjoint x
    (fun z => cond M.joint A T z * cond M.joint Y (K ∪ T) z)
  rw [sdiff_union_of_subset hka] at hh
  rw [hh, ← total_set M.joint (disjoint_of_subset_left hka hay)
    (disjoint_of_subset_left hka hat) x (fun z _ => joint_pos M _ z)]
  refine sum_congr rfl fun z _ => ?_
  have e (w : ∀ i, V i) : cond M.joint A T w =
      cond M.joint K T w * cond M.joint (A \ K) (K ∪ T) w := by
    rw [← chain M.joint _ _ _ w (joint_pos M _ _), sdiff_union_of_subset hka]
  rw [← sum_unused M hs (disjoint_of_subset_left sdiff_subset hay) hs z, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [e, fixed_cond M hs hw, mul_assoc]

include dc hG in
private theorem direct {t y : ι} (hyt : Disjoint ({y} : Finset ι) {t})
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B)
    (hta : Disjoint {t} A) (htb : Disjoint {t} B) (hab : Disjoint A B)
    (hka : K ⊆ A) (hs : DSep (under G {t}) {t} {y} ∅)
    (hi : DSep G {y} B (K ∪ {t})) (x : ∀ i, V i) :
    value M {t} {y} A B (B ∪ (K ∪ {t})) x = M.effect t y x := by
  have hy := disjoint_union_right.mpr ⟨disjoint_of_subset_right hka hya,hyt⟩
  have hb := disjoint_union_right.mpr ⟨disjoint_of_subset_right hka hab.symm,htb.symm⟩
  have e := sum_B M htb.symm hab.symm (disjoint_empty_right B) hyb.symm hb x
  rw [union_empty] at e
  rw [forget_input M dc hG hyb hy hb hi, e, M.effect_eq_cond hG]
  simp only [value, union_empty, mix_empty M hta, mul_one]
  rw [nested_total M hka hta.symm hya.symm]
  simpa only [union_empty] using observe M dc hG hyt (by simp) (by simp) hs.symm x

/- Once the mixture is marginal, average over A and adjust over B. -/
include dc hG in
private theorem by_adjustment {t y : ι} (hyt : Disjoint ({y} : Finset ι) {t})
    (hyb : Disjoint {y} B) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hab : Disjoint A B) (hb : DSep (bar G {t}) B {t} ∅)
    (hs : DSep (under G {t}) {t} {y} B) (hm : DSep G {t} A ∅ ∨ DSep G {t} B ∅)
    (ha : ∀ z : ∀ i, V i, ∑ w ∈ off A z, cond M.joint A {t} w * cond M.joint {y} Q w =
      cond M.joint {y} ({t} ∪ B) z) (x : ∀ i, V i) :
    value M {t} {y} A B Q x = M.effect t y x := by
  rw [value, split_sum hab, ← adjust_cut M dc hG hyt hyb htb hb hs.symm]
  refine sum_congr rfl fun z _ => ?_
  rw [← ha z, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [mix_marginal M dc hG hta htb hm, fixed_cond M (Y := B) (K := ∅)
    (by rw [union_empty]; exact hab) hw]
  ac_rfl
end
section
private def Dold : Fin 2 → Crit 5 := ![(.dsep ⟨[], []⟩ [0] [4] [2]), (.or (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 3]))]
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- The flag indicates whether the outcome still reads A. -/
private noncomputable def shaped (b : Bool) (R : Fin 4 → Finset (Fin n))
    (x : ∀ i, V i) : ℝ :=
  value M (R 0) (R 1) (R 2) (R 3) (R 3 ∪ ((if b then R 2 else ∅) ∪ R 0)) x

private theorem eval_shaped (R : Fin 4 → Finset (Fin n)) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = shaped M true R x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, shaped, ite_true,
    value, mix, off, union_comm, union_assoc]

include dc hG in
private theorem remove_mix (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (b : Bool)
    (hd : ((if b then D else Dold) i).HoldsSets G (isolateRole R i v))
    (x : ∀ j, V j) :
    shaped M b R x = shaped M b (remove R i v) x := by
  let P := remove R i v
  have hp : Binding (k := 2) P t y := binding_remove hR i v
  have hs : ∀ j, Disjoint {v} (P j) := isolated_disjoint hR hv
  have orig (j : Fin 4) (hj : j ≠ i.succ.succ) : R j = P j := by
    unfold P remove
    rw [Function.update_of_ne hj]
  have restore : R i.succ.succ = {v} ∪ P i.succ.succ := by
    unfold P remove
    rw [Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  have hyt := hp.disjoint 1 0 (by decide)
  have hya := hp.disjoint 1 2 (by decide)
  have hyb := hp.disjoint 1 3 (by decide)
  have hta := hp.disjoint 0 2 (by decide)
  have htb := hp.disjoint 0 3 (by decide)
  have hab := hp.disjoint 2 3 (by decide)
  have hsat := disjoint_union_right.mpr ⟨hs 2,hs 0⟩
  have hi : i = 0 ∨ i = 1 := by omega
  change shaped M b R x = shaped M b P x
  unfold shaped
  rw [orig 1 (outcome_ne i), orig 0 (treatment_ne i)]
  rcases hi with rfl | rfl
  · change R 2 = {v} ∪ P 2 at restore
    rw [restore, orig 3 (by decide)]
    cases b
    · simp only [Bool.false_eq_true, ite_false, empty_union]
      simp only [Bool.false_eq_true, ite_false, Dold, Matrix.cons_val_zero,
        Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
      exact sum_A M dc hG (hs 0) (hs 2) (hs 3) hta hd
        (sum_unused M hsat (hs 1) (disjoint_union_right.mpr ⟨hs 3,hs 0⟩)) x
    · simp only [ite_true]
      simp only [ite_true, D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
      change (DSep G (P 3) {v} (P 0 ∪ P 2) ∧ DSep G (P 0) {v} (P 2)) ∨
        (DSep G (P 3) {v} (P 0 ∪ P 2) ∧ DSep G (P 0 ∪ (P 1 ∪ P 3)) {v} (P 2)) ∨
        (DSep G (P 0) {v} (P 2) ∧ DSep G (P 0 ∪ P 3) {v} (P 2)) ∨
        (DSep G (P 0) {v} (P 2) ∧ DSep G (P 1) {v} (P 0 ∪ (P 2 ∪ P 3))) at hd
      have h : DSep G (P 0) {v} (P 2) ∧
          (DSep G (P 3) {v} (P 0 ∪ P 2) ∨
            DSep G (P 1) {v} (P 0 ∪ (P 2 ∪ P 3))) := by
        rcases hd with ⟨hb,ht⟩ | ⟨hb,ht⟩ | ⟨ht,hb⟩ | ⟨ht,hy⟩
        · exact ⟨ht,Or.inl hb⟩
        · exact ⟨sep_left ht subset_union_left,Or.inl hb⟩
        · exact ⟨ht,Or.inl (sep_move hb)⟩
        · exact ⟨ht,Or.inr hy⟩
      have hc := collapse M dc hG hsat (hs 3) (disjoint_union_left.mpr ⟨hab,htb⟩)
        (hs 1) (disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨hya,hyt⟩,hyb⟩)
        (by simpa only [union_assoc, union_comm, union_left_comm] using h.2)
      rw [union_assoc {v} (P 2) (P 0), union_left_comm (P 3) {v},
        union_comm (P 3) (P 2 ∪ P 0)]
      exact sum_A M dc hG (hs 0) (hs 2) (hs 3) hta h.1 hc x
  · change R 3 = {v} ∪ P 3 at restore
    rw [restore, orig 2 (by decide)]
    let K := (if b then P 2 else ∅) ∪ P 0
    have hk : K ⊆ P 2 ∪ P 0 := by
      cases b <;> simp [K]
    have hyk := disjoint_of_subset_right hk (disjoint_union_right.mpr ⟨hya,hyt⟩)
    have hbk := disjoint_of_subset_right hk (disjoint_union_right.mpr ⟨hab.symm,htb.symm⟩)
    have hsk := disjoint_of_subset_right hk hsat
    have hy := disjoint_union_right.mpr ⟨hyb,hyk⟩
    have h : DSep G (P 1) {v} (P 3 ∪ K) ∨
        (DSep G (P 0) {v} (P 3) ∧ DSep G K {v} (P 3)) := by
      cases b
      · simp only [Bool.false_eq_true, ite_false, Dold, Matrix.cons_val_one,
          Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
        change DSep G (P 0) {v} (P 3) ∨ DSep G (P 1) {v} (P 0 ∪ P 3) at hd
        simp only [K, Bool.false_eq_true, ite_false, empty_union, union_comm (P 3) (P 0)]
        exact hd.elim (fun h => Or.inr ⟨h,h⟩) Or.inl
      · simp only [ite_true, D, Matrix.cons_val_one, Matrix.cons_val_zero,
          Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
        change DSep G (P 1) {v} (P 0 ∪ (P 2 ∪ P 3)) ∨
          (DSep G (P 0) {v} (P 3) ∧ DSep G (P 0 ∪ P 2) {v} (P 3)) at hd
        simpa only [K, ite_true, union_assoc, union_comm, union_left_comm] using hd
    change value M (P 0) (P 1) (P 2) ({v} ∪ P 3) (({v} ∪ P 3) ∪ K) x =
      value M (P 0) (P 1) (P 2) (P 3) (P 3 ∪ K) x
    rw [union_assoc]
    rcases h with h | ⟨ht,hk'⟩
    · have hsq := disjoint_union_right.mpr ⟨hs 3,hsk⟩
      rw [forget_input M dc hG (hs 1).symm hy hsq h]
      exact sum_B M (hs 0) (hs 2) (hs 3) (hs 1) hsq x
    · exact chain_B M dc hG (hs 0) (hs 2) (hs 3) (hs 1) htb hsk hbk hy ht hk' x
end

namespace Kernel
noncomputable section
set_option maxHeartbeats 400000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

abbrev Fn (V : ι → Type) := (∀ j, V j) → ℝ

def total (A : Finset ι) (f : Fn V) : Fn V := fun x => ∑ z ∈ off A x, f z

def Free (A : Finset ι) (f : Fn V) : Prop :=
  ∀ x, ∀ z ∈ off A x, f z = f x

variable {A B S U Z X Y T J K : Finset ι} {f g : Fn V}

theorem sameOff {x z : ∀ j, V j} (hz : z ∈ off A x) (h : Disjoint A B) :
    ∀ i ∈ B, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (fun ha => disjoint_left.mp h ha hi)

theorem free_cond (p : Fn V) (h : Disjoint A (B ∪ S)) :
    Free A (cond p B S) :=
  fun _ _ hz => cond_congr p B S (sameOff hz h)

theorem Free.mul (hf : Free A f) (hg : Free A g) : Free A (f * g) :=
  fun x z hz => congrArg₂ (· * ·) (hf x z hz) (hg x z hz)

theorem Free.div (hf : Free A f) (hg : Free A g) : Free A (f / g) :=
  fun x z hz => congrArg₂ (· / ·) (hf x z hz) (hg x z hz)

theorem total_empty (f : Fn V) : total ∅ f = f := by
  funext x
  simp [total, off_empty]

theorem total_union (h : Disjoint A B) (f : Fn V) :
    total (A ∪ B) f = total A (total B f) := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp [total_empty]
  | @insert i B hi ih =>
    rw [disjoint_insert_right] at h
    have e (D : Finset ι) (hd : i ∉ D) :
        total (insert i D) f =
        total D (fun z => ∑ u : V i, f (Function.update z i u)) :=
      funext fun x => sum_off_insert hd x f
    rw [union_insert, e _ (by simp [h.1, hi]), e _ hi, ih h.2]

theorem total_comm (h : Disjoint A B) (f : Fn V) :
    total A (total B f) = total B (total A f) := by
  rw [← total_union h, union_comm, total_union h.symm]

theorem Free.totalOf (hf : Free A f) (h : Disjoint A B) : Free A (total B f) := by
  induction B using Finset.induction_on generalizing f with
  | empty => simpa [total_empty] using hf
  | @insert i B hi ih =>
    rw [disjoint_insert_right] at h
    have e : total (insert i B) f =
        total B (fun z => ∑ u : V i, f (Function.update z i u)) :=
      funext fun x => sum_off_insert hi x f
    rw [e]
    apply ih _ h.2
    intro x z hz
    refine sum_congr rfl fun u _ => hf _ _ ?_
    rw [off, mem_filter]
    refine ⟨mem_univ _, fun j hj => ?_⟩
    by_cases e : j = i
    · subst j; simp
    · rw [Function.update_of_ne e, Function.update_of_ne e]
      exact (mem_filter.mp hz).2 _ hj

theorem total_mul (h : Free A f) (g : Fn V) :
    total A (f * g) = f * total A g := by
  funext x
  simp only [total, Pi.mul_apply, mul_sum]
  exact sum_congr rfl fun z hz => congrArg (· * g z) (h x z hz)

theorem total_marg (p : Fn V) (h : Disjoint A B) :
    total A (marg p (A ∪ B)) = marg p B := by
  induction A using Finset.induction_on with
  | empty => simp [total_empty]
  | @insert i A hi ih =>
    rw [disjoint_insert_left] at h
    have e := sum_marg_insert p (show i ∉ A ∪ B by simp [hi, h.1])
    funext x
    rw [insert_union, total, sum_off_insert hi]
    simp only [e]
    exact congrFun (ih h.2) x

theorem total_cond (p : Fn V) (h : Disjoint A (B ∪ S)) :
    total A (cond p (A ∪ B) S) = cond p B S := by
  funext x
  have eq (z : ∀ j, V j) (hz : z ∈ off A x) :
      marg p S z = marg p S x :=
    marg_congr p S (sameOff hz (disjoint_union_right.mp h).2)
  unfold cond
  rw [union_assoc, ← congrFun (total_marg p h) x]
  simp only [total, sum_div]
  exact sum_congr rfl fun z hz => by rw [eq z hz]

theorem chain (p : Fn V) (U Y S : Finset ι) (x : ∀ j, V j)
    (hp : 0 < marg p (U ∪ S) x) :
    cond p (U ∪ Y) S x = cond p U S x * cond p Y (U ∪ S) x := by
  unfold cond
  rw [div_mul_div_comm, mul_comm (marg p S x), mul_div_mul_left _ _ hp.ne',
    union_comm U Y, union_assoc]

variable (M : Model G V)

def P (A S : Finset ι) : Fn V := cond M.joint A S

def av (A S : Finset ι) (f : Fn V) := total A (P M A S * f)

theorem obs_pos (A : Finset ι) (x : ∀ j, V j) : 0 < marg M.joint A x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos _ _ _

theorem Ppos (A S : Finset ι) (x : ∀ j, V j) : 0 < P M A S x :=
  div_pos (obs_pos M _ _) (obs_pos M _ _)

theorem Pfree (h : Disjoint A (B ∪ S)) : Free A (P M B S) :=
  free_cond M.joint h

theorem Pchain (A B S : Finset ι) :
    P M (A ∪ B) S = P M A S * P M B (A ∪ S) :=
  funext fun z => chain _ _ _ _ z (obs_pos M _ _)

theorem av_total (h : Disjoint A (B ∪ S)) :
    av M A S (P M B (A ∪ S)) = P M B S := by
  rw [av, ← Pchain]
  exact total_cond _ h

theorem av_mul (h : Free A f) (S : Finset ι) (g : Fn V) :
    av M A S (f * g) = f * av M A S g := by
  unfold av
  rw [mul_left_comm, total_mul h]

theorem av_div (h : Free A g) (S : Finset ι) (f : Fn V) :
    av M A S (f / g) = av M A S f / g := by
  funext x
  simp only [av, total, Pi.mul_apply, Pi.div_apply, sum_div]
  exact sum_congr rfl fun z hz => by rw [h x z hz, mul_div_assoc]

theorem av_const (h : Disjoint A S) (hf : Free A f) : av M A S f = f := by
  have e : total A (P M A S) = 1 := by
    have ht := total_cond M.joint (A := A) (B := ∅) (S := S) (by simpa using h)
    rw [union_empty] at ht
    funext x
    rw [P, ht, cond, empty_union, div_self (obs_pos M _ _).ne']
    rfl
  rw [av, mul_comm, total_mul hf, e, mul_one]

theorem av_empty (S : Finset ι) (f : Fn V) : av M ∅ S f = f := by
  apply av_const M (disjoint_empty_left _)
  intro x z hz
  rw [off_empty, mem_singleton] at hz
  rw [hz]

theorem av_pos (A S : Finset ι) (hf : ∀ z, 0 < f z) (x : ∀ j, V j) :
    0 < av M A S f x :=
  sum_pos (fun z _ => mul_pos (Ppos M _ _ z) (hf z)) ⟨x, by simp [off]⟩

theorem av_free (h : Disjoint A (B ∪ S)) (hf : Free A f) : Free A (av M B S f) :=
  ((Pfree M h).mul hf).totalOf (disjoint_union_right.mp h).1

theorem av_split (h : Disjoint B (A ∪ S)) (f : Fn V) :
    av M (A ∪ B) S f = av M A S (av M B (A ∪ S) f) := by
  unfold av
  rw [total_union (disjoint_union_right.mp h).1.symm, Pchain, mul_assoc, total_mul (Pfree M h)]

theorem av_comm (h : Disjoint A (B ∪ S)) (k : Disjoint B (A ∪ Z)) (f : Fn V) :
    av M A Z (av M B S f) = av M B S (av M A Z f) := by
  unfold av
  rw [← total_mul (Pfree M k), total_comm (disjoint_union_right.mp h).1,
    mul_left_comm, total_mul (Pfree M h)]

theorem av_comm0 (h : Disjoint A B) (f : Fn V) :
    av M A ∅ (av M B ∅ f) = av M B ∅ (av M A ∅ f) :=
  av_comm M (by simpa using h) (by simpa using h.symm) f

theorem av_split0 (h : Disjoint A B) (f : Fn V) :
    av M (A ∪ B) ∅ f = av M A ∅ (av M B A f) := by
  rw [av_split M (by simpa using h.symm), union_empty]


omit [Fintype ι] in
theorem dj (h : Disjoint A B) (k : Disjoint A S) : Disjoint A (B ∪ S) :=
  disjoint_union_right.mpr ⟨h,k⟩

omit [Fintype ι] in
theorem jd (h : Disjoint A S) (k : Disjoint B S) : Disjoint (A ∪ B) S :=
  disjoint_union_left.mpr ⟨h,k⟩

omit [Fintype ι] in
theorem de (h : Disjoint A B) : Disjoint A (B ∪ ∅) := by simpa using h

theorem av_change (h : P M A S = P M A Z) (f : Fn V) :
    av M A S f = av M A Z f := by rw [av, av, h]

theorem av_marg (h : Disjoint A B) (hf : Free A f) :
    av M A ∅ (av M B A f) = av M B ∅ f := by
  rw [← av_split0 M h, union_comm, av_split0 M h.symm, av_const M h hf]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem div_cancel (f g : Fn V) (h : ∀ x, 0 < f x) : f * g / f = g := by
  funext x
  exact mul_div_cancel_left₀ _ (h x).ne'

def act (X Y S : Finset ι) : Fn V := fun x => cond (M.doJoint X x) Y S x

theorem act_free (h : Disjoint A X) (k : Disjoint A (Y ∪ S)) :
    Free A (act M X Y S) := by
  intro x z hz
  unfold act
  rw [M.doJoint_congr _ (sameOff hz h)]
  exact cond_congr _ _ _ (sameOff hz k)

theorem total_act (h : Disjoint A X) (k : Disjoint A (Y ∪ S)) :
    total A (act M X (A ∪ Y) S) = act M X Y S := by
  funext x
  refine Eq.trans ?_ (congrFun (total_cond (M.doJoint X x) k) x)
  refine sum_congr rfl fun z hz => ?_
  rw [act, M.doJoint_congr _ (sameOff hz h)]

section Causal
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem obs (hs : DSep G Y X S) (hyx : Disjoint Y X)
    (hy : Disjoint Y S) (hx : Disjoint X S) :
    P M Y (X ∪ S) = P M Y S := by
  funext x
  have e := dc.rule1 G hG M ∅ Y X S x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hyx hy hx (by simpa using hs)
  simpa only [Model.doJoint_empty] using! e

theorem indep (hs : DSep G Y X ∅) (h : Disjoint Y X) :
    P M Y X = P M Y ∅ := by
  simpa only [union_empty] using obs M dc hG hs h (by simp) (by simp)

theorem exchange (hs : DSep (under G X) Y X S) (hyx : Disjoint Y X)
    (hy : Disjoint Y S) (hx : Disjoint X S) :
    P M Y (X ∪ S) = act M X Y S := by
  funext x
  have e := dc.rule2 G hG M ∅ Y X S x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hyx hy hx (by simpa using hs)
  simpa only [Model.doJoint_empty, empty_union] using! e

-- Either the response does not depend on the extra variables,
-- or their weights are the correct conditional weights.
theorem collapse (h : Disjoint X (Y ∪ (Z ∪ S))) (hy : Disjoint Y (Z ∪ S))
    (hz : Disjoint Z S) (ci : DSep G Y X (Z ∪ S) ∨ DSep G X Z S) :
    av M X S (P M Y (X ∪ (Z ∪ S))) = P M Y (Z ∪ S) := by
  obtain ⟨hxy,hx⟩ := disjoint_union_right.mp h
  obtain ⟨hxz,hxs⟩ := disjoint_union_right.mp hx
  rcases ci with ci | ci
  · rw [obs M dc hG ci hxy.symm hy hx, av_const M hxs (Pfree M h)]
  · rw [← av_change M (obs M dc hG ci hxz hxs hz), av_total M h]

end Causal
end
noncomputable section
set_option maxHeartbeats 700000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}
variable {A B S U Z X Y T J K : Finset ι} {f g : Fn V}

-- Compare the two searches in the ancestral moral graphs. This allows
-- shrinking an endpoint, moving part of it to the conditioning set,
-- and conditioning on roots in an intervention graph.
theorem restrictDir {G' : Graph ι} {X' Y' S' : Finset ι}
    (h : DSepDir G X Y S) (hx : X' ⊆ X) (hy : Y' ⊆ Y) (hs : S ⊆ S')
    (hm : ∀ i j, i ∉ S' → j ∉ S' →
      moralAdj G' (ancestors G' (X' ∪ Y' ∪ S')) i j →
      moralAdj G (ancestors G (X ∪ Y ∪ S)) i j) :
    DSepDir G' X' Y' S' := by
  let L := addNeighbours G' (ancestors G' (X' ∪ Y' ∪ S')) S'
  let R := addNeighbours G (ancestors G (X ∪ Y ∪ S)) S
  have sub (k : ℕ) : ∀ i ∈ L^[k] (X' \ S'), i ∈ R^[k] (X \ S) ∧ i ∉ S' := by
    induction k with
    | zero =>
      intro i hi
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      exact ⟨mem_sdiff.mpr ⟨hx a, fun e => b (hs e)⟩, b⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with hi | hi
      · exact ⟨mem_union_left _ (ih i hi).1, (ih i hi).2⟩
      obtain ⟨ni,j,hj,he⟩ := (mem_filter.mp hi).2
      exact ⟨mem_union_right _ (mem_filter.mpr ⟨mem_univ _, fun e => ni (hs e),
        j, (ih j hj).1, hm _ _ (ih j hj).2 ni he⟩), ni⟩
  exact Disjoint.mono (fun i hi => (sub (Fintype.card ι) i hi).1)
    (fun _ hj => mem_sdiff.mpr ⟨hy (mem_sdiff.mp hj).1,
      fun e => (mem_sdiff.mp hj).2 (hs e)⟩) h

theorem sepPart {B' S' : Finset ι} (h : DSep G A B S)
    (hb : B' ⊆ B) (hs : S ⊆ S') (he : B' ∪ S' ⊆ B ∪ S) :
    DSep G A B' S' := by
  have sub : ancestors G (A ∪ B' ∪ S') ⊆ ancestors G (A ∪ B ∪ S) := by
    have eq : A ∪ B' ∪ S' ∪ (A ∪ B ∪ S) = A ∪ B ∪ S := by
      rw [union_assoc A B', union_assoc A B S, union_eq_right]
      exact union_subset_union Subset.rfl he
    exact union_eq_right.mp (by rw [← ancestors_union_shape13, eq])
  have hm (i j : ι) (m : moralAdj G (ancestors G (A ∪ B' ∪ S')) i j) :
      moralAdj G (ancestors G (A ∪ B ∪ S)) i j := by
    refine ⟨sub m.1, sub m.2.1, m.2.2.imp_right (Or.imp_right ?_)⟩
    rintro ⟨c,hc,e⟩
    exact ⟨c,sub hc,e⟩
  refine ⟨restrictDir (G' := G) h.1 Subset.rfl hb hs (fun i j _ _ => hm i j),
    restrictDir (G' := G) h.2 hb Subset.rfl hs ?_⟩
  rw [union_comm B' A, union_comm B A]
  exact fun i j _ _ => hm i j

theorem sepFirst (h : DSep G Y (A ∪ B) S) : DSep G Y A S :=
  sepPart h subset_union_left Subset.rfl (union_subset_union subset_union_left Subset.rfl)

theorem sepRootDir (h : DSepDir (bar G T) Y B S) :
    DSepDir (bar G T) Y B (T ∪ S) := by
  refine restrictDir (G' := bar G T) h Subset.rfl Subset.rfl subset_union_right ?_
  have root : ancestors (bar G T) T = T := by
    unfold ancestors
    apply Function.iterate_fixed
    ext i
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and]
    refine or_iff_left ?_
    rintro ⟨c,hc,hic⟩
    simp [bar,hc] at hic
  intro i j hi hj
  rw [show Y ∪ B ∪ (T ∪ S) = T ∪ (Y ∪ B ∪ S) by ac_rfl, ancestors_union_shape13, root]
  rintro ⟨ai,aj,e⟩
  refine ⟨(mem_union.mp ai).resolve_left (fun e => hi (mem_union_left _ e)),
    (mem_union.mp aj).resolve_left (fun e => hj (mem_union_left _ e)),
    e.imp_right (Or.imp_right ?_)⟩
  rintro ⟨c,hc,hic,hjc⟩
  rcases mem_union.mp hc with hc | hc
  · simp [bar,hc] at hic
  · exact ⟨c,hc,hic,hjc⟩

theorem sepRoot (h : DSep (bar G T) Y B S) : DSep (bar G T) Y B (T ∪ S) :=
  ⟨sepRootDir h.1, sepRootDir h.2⟩

variable (M : Model G V)

theorem act_chain (T A B S : Finset ι) :
    act M T (A ∪ B) S = act M T A S * act M T B (A ∪ S) :=
  funext fun x => chain _ _ _ _ x (M.marg_doJoint_pos _ _ _)

theorem av_act (hat : Disjoint A T) (ha : Disjoint A (Y ∪ S))
    (hw : P M A Z = act M T A S) :
    av M A Z (act M T Y (A ∪ S)) = act M T Y S := by
  rw [av, hw, ← act_chain, total_act M hat ha]

theorem act_pos (T A S : Finset ι) (x : ∀ j, V j) :
    0 < act M T A S x :=
  div_pos (M.marg_doJoint_pos _ _ _) (M.marg_doJoint_pos _ _ _)

theorem act_empty (Y S : Finset ι) : act M ∅ Y S = P M Y S := by
  funext x
  simp only [act, Model.doJoint_empty, P]

omit [Fintype ι] in
theorem bar_twice (G : Graph ι) (A T : Finset ι) : bar (bar G T) A = bar G (A ∪ T) := by
  funext i
  by_cases hi : i ∈ A <;> simp [bar, hi]

omit [Fintype ι] in
theorem barSub (G : Graph ι) (T : Finset ι) : (bar G T).Sub G := by
  intro i
  by_cases hi : i ∈ T <;> simp [bar,hi]

theorem noAncBar (ha : ¬ ∃ i ∈ A, i ∈ ancestors G S) (T : Finset ι) :
    ¬ ∃ i ∈ A, i ∈ ancestors (bar G T) S := by
  rintro ⟨i,hi,hi'⟩
  exact ha ⟨i, hi, parentClosure_mono (barSub G T) _ _ hi'⟩

theorem noAncUnion (ha : ¬ ∃ i ∈ A, i ∈ ancestors G J)
    (hb : ¬ ∃ i ∈ A, i ∈ ancestors G K) : ¬ ∃ i ∈ A, i ∈ ancestors G (J ∪ K) := by
  rw [ancestors_union_shape13]
  rintro ⟨i,hi,h⟩
  exact (mem_union.mp h).elim (fun e => ha ⟨i,hi,e⟩) (fun e => hb ⟨i,hi,e⟩)

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem act_obs (hty : Disjoint T Y) (htx : Disjoint T X) (hts : Disjoint T S)
    (hyx : Disjoint Y X) (hys : Disjoint Y S) (hxs : Disjoint X S)
    (hs : DSep (bar G T) Y X (T ∪ S)) :
    act M T Y (X ∪ S) = act M T Y S :=
  funext fun z => dc.rule1 G hG M T Y X S z z (fun _ _ => rfl) hty htx hts hyx hys hxs hs

theorem act_exchange (hty : Disjoint T Y) (htx : Disjoint T X) (hts : Disjoint T S)
    (hyx : Disjoint Y X) (hys : Disjoint Y S) (hxs : Disjoint X S)
    (hs : DSep (under (bar G T) X) Y X (T ∪ S)) :
    act M T Y (X ∪ S) = act M (T ∪ X) Y S :=
  funext fun z => dc.rule2 G hG M T Y X S z z (fun _ _ => rfl) hty htx hts hyx hys hxs hs

theorem act_drop (hty : Disjoint T Y) (htx : Disjoint T X) (hts : Disjoint T S)
    (hyx : Disjoint Y X) (hys : Disjoint Y S) (hxs : Disjoint X S)
    (hn : ¬ ∃ i ∈ X, i ∈ ancestors (bar G T) S)
    (hs : DSep (bar G (X ∪ T)) Y X (T ∪ S)) :
    act M (X ∪ T) Y S = act M T Y S := by
  have e : X \ ancestors (bar G T) S = X :=
    sdiff_eq_left.mpr (disjoint_left.mpr fun i hi ha => hn ⟨i,hi,ha⟩)
  rw [union_comm X T]
  exact funext fun z => dc.rule3 G hG M T Y X S z z (fun _ _ => rfl)
    hty htx hts hyx hys hxs (by rw [e, bar_twice]; exact hs)

end

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}
variable {A B S U Z X Y T J K : Finset ι}

-- Deleting arrows preserves both directions of separation.
theorem sepDirSub {G' : Graph ι} (hg : G'.Sub G) (h : DSepDir G X Y S) :
    DSepDir G' X Y S := by
  let N := ancestors G (X ∪ Y ∪ S)
  let N' := ancestors G' (X ∪ Y ∪ S)
  have sub : N' ⊆ N := parentClosure_mono hg (X ∪ Y ∪ S) (Fintype.card ι)
  have edge {i j : ι} (e : moralAdj G' N' i j) : moralAdj G N i j := by
    obtain ⟨hi,hj,e⟩ := e
    refine ⟨sub hi, sub hj, ?_⟩
    rcases e with e | e | ⟨c,hc,ei,ej⟩
    · exact Or.inl (hg i e)
    · exact Or.inr (Or.inl (hg j e))
    · exact Or.inr (Or.inr ⟨c,sub hc,hg c ei,hg c ej⟩)
  exact restrictDir h Subset.rfl Subset.rfl Subset.rfl (fun i j _ _ => edge)

theorem sepUnder (h : DSep G Y X S) : DSep (under G X) Y X S := by
  have sub : (under G X).Sub G := fun _ => sdiff_subset
  exact ⟨sepDirSub sub h.1, sepDirSub sub h.2⟩

variable (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

-- If an observation can be discarded, Rule 2 first lets us
-- replace the corresponding action by that observation.
theorem irrelevant_action (hty : Disjoint T Y) (htx : Disjoint T X)
    (hts : Disjoint T S) (hyx : Disjoint Y X) (hys : Disjoint Y S)
    (hxs : Disjoint X S) (hs : DSep (bar G T) Y X (T ∪ S)) :
    act M T Y S = act M (T ∪ X) Y S :=
  (act_obs M dc hG hty htx hts hyx hys hxs hs).symm.trans
    (act_exchange M dc hG hty htx hts hyx hys hxs (sepUnder hs))

-- The two removals using somePart need the same conditional weight.
-- First intervene on A \ E by Rule 3. In that graph E is still
-- separated from X given K and the intervened roots, so we may also
-- intervene on E by Rules 1 and 2.
theorem part_weight {E : Finset ι} (he : E ⊆ A)
    (hxa : Disjoint X A) (hak : Disjoint A K) (hxk : Disjoint X K)
    (hs : DSep G X E K ∧ (¬ ∃ i ∈ A \ E, i ∈ ancestors G K) ∧
      DSep (bar G (A \ E)) X (A \ E) K) :
    P M X K = act M A X K := by
  have hxr : Disjoint X (A \ E) := disjoint_of_subset_right sdiff_subset hxa
  have hrk : Disjoint (A \ E) K := disjoint_of_subset_left sdiff_subset hak
  have hxe := disjoint_of_subset_right he hxa
  have hek := disjoint_of_subset_left he hak
  have e : act M (A \ E) X K = P M X K := by
    have h := act_drop M dc hG (disjoint_empty_left X) (disjoint_empty_left (A \ E))
      (disjoint_empty_left K) hxr hxk hrk (noAncBar hs.2.1 ∅)
      (by rw [union_empty, empty_union]; exact hs.2.2)
    rwa [union_empty, act_empty] at h
  have hsep : DSep (bar G (A \ E)) X E K :=
    ⟨sepDirSub (barSub _ _) hs.1.1, sepDirSub (barSub _ _) hs.1.2⟩
  have h := irrelevant_action M dc hG hxr.symm sdiff_disjoint hrk hxe hxk hek (sepRoot hsep)
  rw [sdiff_union_of_subset he] at h
  exact e.symm.trans h

-- Marginalizing X from the interventional joint or its T margin.
end
noncomputable section
set_option maxHeartbeats 500000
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

theorem two (i : Fin 2) : i = 0 ∨ i = 1 := by revert i; decide
theorem three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
end
end Kernel

namespace Kernel
noncomputable section
set_option maxHeartbeats 1000000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {O T Y A B C X I J K L E : Finset ι} {f : Fn V}

def weighted (O T C : Finset ι) (f : Fn V) : Fn V :=
  av M O T (total C (mix M T O C * f))

def response (b : Bool) (T Y A B C : Finset ι) : Fn V :=
  act M (A ∪ (if b then T else ∅)) Y ((if b then ∅ else T) ∪ (B ∪ C))

def stage (b : Bool) (O T Y A B C : Finset ι) : Fn V :=
  weighted M O T C (response M b T Y A B C)

theorem weighted_marginal (hot : Disjoint O T) (htc : Disjoint T C)
    (hm : mix M T O C = P M C ∅) :
    weighted M O T C f = av M O T (av M C ∅ f) := by
  rw [weighted, hm]
  rfl

theorem av_shrink (hl : L ⊆ O) (hot : Disjoint O T) (hf : Free (O \ L) f) :
    av M O T f = av M L T f := by
  have h := av_split M (dj (sdiff_disjoint : Disjoint (O \ L) L)
    (disjoint_of_subset_left sdiff_subset hot)) f
  rw [union_comm L (O \ L), sdiff_union_of_subset hl, av_const M (dj sdiff_disjoint
    (disjoint_of_subset_left sdiff_subset hot)) hf] at h
  exact h

theorem av_act_const (hxi : Disjoint X I) (hxs : Disjoint X K)
    (hfree : Disjoint X (Y ∪ K)) :
    av M X K (act M I Y K) = act M I Y K :=
  av_const M hxs (act_free M hxi hfree)

theorem mix_total (hot : Disjoint O T) (hoc : Disjoint O C) (htc : Disjoint T C) :
    total C (mix M T O C) = 1 := by
  funext x
  have h := mix_sum M htc.symm hoc.symm (disjoint_empty_right C) x
  simpa only [union_empty, mix_empty M hot.symm, total, Pi.one_apply] using h

theorem weighted_const (hot : Disjoint O T) (hoc : Disjoint O C)
    (htc : Disjoint T C) (hco : Free C f) (hoo : Free O f) :
    weighted M O T C f = f := by
  rw [weighted, mul_comm, total_mul hco, mix_total M hot hoc htc, mul_one,
    av_const M hot hoo]

theorem stage_A_eq (b : Bool) (he : response M b T Y (A ∪ X) B C =
    response M b T Y A B C) :
    stage M b O T Y (A ∪ X) B C = stage M b O T Y A B C := by
  rw [stage, stage, he]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem action_remove (hiy : Disjoint I Y) (hix : Disjoint I X)
    (his : Disjoint I K) (hyx : Disjoint Y X) (hys : Disjoint Y K)
    (hxs : Disjoint X K)
    (h : DSep (bar G I) Y X (I ∪ K) ∨
      ((¬ ∃ i ∈ X, i ∈ ancestors G K) ∧ DSep (bar G (X ∪ I)) Y X (I ∪ K))) :
    act M (X ∪ I) Y K = act M I Y K := by
  rcases h with h | ⟨hn,h⟩
  · rw [union_comm X I]
    exact (irrelevant_action M dc hG hiy hix his hyx hys hxs h).symm
  · exact act_drop M dc hG hiy hix his hyx hys hxs (noAncBar hn I) h

-- Intervene on E first, then on the rest of A. J is either empty or T.
theorem part_weight_new (he : E ⊆ A)
    (hja : Disjoint J A) (hjx : Disjoint J X) (hjc : Disjoint J C)
    (hax : Disjoint A X) (hac : Disjoint A C) (hxc : Disjoint X C)
    (hw : P M X C = act M J X C)
    (hn : ¬ ∃ i ∈ E, i ∈ ancestors G C)
    (hs : DSep (bar G E) X A C) :
    P M X C = act M (A ∪ J) X C := by
  have hje := disjoint_of_subset_right he hja
  have hex := disjoint_of_subset_left he hax
  have hec := disjoint_of_subset_left he hac
  have hp := sepPart hs he Subset.rfl (union_subset_union he Subset.rfl)
  have hp' : DSep (bar G (E ∪ J)) X E (J ∪ C) := by
    have hs' : DSep (bar (bar G E) J) X E C :=
      ⟨sepDirSub (barSub _ _) hp.1, sepDirSub (barSub _ _) hp.2⟩
    simpa only [bar_twice, union_comm E J] using sepRoot hs'
  have drop := act_drop M dc hG hjx hje hjc hex.symm hxc hec
    (noAncBar hn J) hp'
  have hrx : Disjoint (A \ E) X := disjoint_of_subset_left sdiff_subset hax
  have hrc : Disjoint (A \ E) C := disjoint_of_subset_left sdiff_subset hac
  have hjr : Disjoint J (A \ E) := disjoint_of_subset_right sdiff_subset hja
  have hsep : DSep (bar G (E ∪ J)) X (A \ E) C := by
    have h := sepPart hs (sdiff_subset : A \ E ⊆ A) Subset.rfl
      (union_subset_union sdiff_subset Subset.rfl)
    have hh : DSep (bar (bar G E) J) X (A \ E) C :=
      ⟨sepDirSub (barSub _ _) h.1, sepDirSub (barSub _ _) h.2⟩
    simpa only [bar_twice, union_comm J E] using hh
  have add := irrelevant_action M dc hG (jd hex hjx)
    (jd disjoint_sdiff hjr) (jd hec hjc) hrx.symm hxc hrc (sepRoot hsep)
  rw [show E ∪ J ∪ (A \ E) = A ∪ J by
    rw [union_right_comm, union_sdiff_of_subset he]] at add
  exact hw.trans (drop.symm.trans add)

-- The mixture factor can lose X by a conditional total-probability step.
theorem weighted_C (hot : Disjoint O T) (hoc : Disjoint O C)
    (htc : Disjoint T C) (hxo : Disjoint X O) (hxt : Disjoint X T)
    (hxc : Disjoint X C) (hxi : Disjoint X I) (hxy : Disjoint X Y)
    (hxk : Disjoint X K) (h : DSep G T X C)
    (hw : P M X C = act M I X K) :
    weighted M O T (C ∪ X) (act M I Y (X ∪ K)) =
      weighted M O T C (act M I Y K) := by
  have hm : mix M T O (C ∪ X) = P M X C * mix M T O C := by
    funext x
    rw [union_comm C X]
    exact mix_extend M dc hG hxt hxc htc h O x
  rw [weighted, weighted, total_union hxc.symm, hm]
  apply congrArg (av M O T)
  apply congrArg (total C)
  rw [mul_assoc, mul_left_comm, total_mul
    (show Free X (mix M T O C) from fun x z hz => mix_fixed M hxt hxo hxc hz)]
  congr 1
  change av M X C (act M I Y (X ∪ K)) = act M I Y K
  exact av_act M hxi (dj hxy hxk) hw
end
end Kernel

namespace Kernel
noncomputable section
set_option maxHeartbeats 1000000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {O T Y A B C X : Finset ι}

theorem response_free (b : Bool) (hxt : Disjoint X T) (hxy : Disjoint X Y)
    (hxa : Disjoint X A) (hxb : Disjoint X B) (hxc : Disjoint X C) :
    Free X (response M b T Y A B C) := by
  cases b <;> simp only [response, Bool.false_eq_true, ite_false, ite_true,
    union_empty, empty_union]
  · exact act_free M hxa (dj hxy (dj hxt (dj hxb hxc)))
  · exact act_free M (dj hxa hxt) (dj hxy (dj hxb hxc))

theorem stage_marginal (b : Bool) (hsub : A ∪ B ⊆ O)
    (hot : Disjoint O T) (hoy : Disjoint O Y) (hoc : Disjoint O C)
    (htc : Disjoint T C) (hm : mix M T O C = P M C ∅) :
    stage M b O T Y A B C =
      av M (A ∪ B) T (av M C ∅ (response M b T Y A B C)) := by
  rw [stage, weighted_marginal M hot htc hm]
  apply av_shrink M hsub hot
  have ha : Disjoint (O \ (A ∪ B)) A :=
    disjoint_of_subset_right subset_union_left sdiff_disjoint
  have hb : Disjoint (O \ (A ∪ B)) B :=
    disjoint_of_subset_right subset_union_right sdiff_disjoint
  apply av_free M (de (disjoint_of_subset_left sdiff_subset hoc))
  exact response_free M b (disjoint_of_subset_left sdiff_subset hot)
    (disjoint_of_subset_left sdiff_subset hoy) ha hb
    (disjoint_of_subset_left sdiff_subset hoc)

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem stage_B_chain (b : Bool)
    (hsub : A ∪ (B ∪ X) ⊆ O)
    (hot : Disjoint O T) (hoy : Disjoint O Y) (hoc : Disjoint O C)
    (htc : Disjoint T C) (hxc : Disjoint X C)
    (hxa : Disjoint X A) (hxb : Disjoint X B) (hxt : Disjoint X T)
    (hxy : Disjoint X Y) (hab : Disjoint A B)
    (hat : Disjoint A T) (hbt : Disjoint B T)
    (hcy : Disjoint C Y) (hca : Disjoint C A) (hcb : Disjoint C B)
    (hm : mix M T O C = P M C ∅)
    (hw : P M X ((A ∪ B) ∪ T) =
      act M (A ∪ (if b then T else ∅)) X ((if b then ∅ else T) ∪ (B ∪ C))) :
    stage M b O T Y A (B ∪ X) C = stage M b O T Y A B C := by
  have hs : A ∪ B ⊆ O := (union_subset_union (Subset.rfl : A ⊆ A) (subset_union_left : B ⊆ B ∪ X)).trans hsub
  rw [stage_marginal M b hsub hot hoy hoc htc hm,
    stage_marginal M b hs hot hoy hoc htc hm,
    show A ∪ (B ∪ X) = (A ∪ B) ∪ X by ac_rfl,
    av_split M (dj (dj hxa hxb) hxt),
    av_comm M (de hxc) (dj hxc.symm (dj (dj hca hcb) htc.symm))]
  apply congrArg (av M (A ∪ B) T)
  apply congrArg (av M C ∅)
  have hxI : Disjoint X (A ∪ (if b then T else ∅)) := by
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, union_empty]
    · exact hxa
    · exact dj hxa hxt
  have hxK : Disjoint X ((if b then ∅ else T) ∪ (B ∪ C)) := by
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, empty_union]
    · exact dj hxt (dj hxb hxc)
    · exact dj hxb hxc
  simpa only [response, union_assoc, union_comm, union_left_comm] using
    av_act M hxI (dj hxy hxK) hw
end
end Kernel

namespace Kernel
noncomputable section
set_option maxHeartbeats 1000000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {O T C X : Finset ι} {f : Fn V}

theorem weighted_C_ignore (hxt : Disjoint X T) (hxo : Disjoint X O)
    (hxc : Disjoint X C) (hf : Free X f) :
    weighted M O T (C ∪ X) f = weighted M O T C f := by
  rw [weighted, weighted, total_union hxc.symm]
  apply congrArg (av M O T)
  apply congrArg (total C)
  rw [mul_comm, total_mul hf, mul_comm]
  congr 1
  funext x
  rw [total, union_comm C X]
  exact mix_sum M hxt hxo hxc x
end

noncomputable section
set_option maxHeartbeats 1000000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {R : Fin 6 → Finset (Fin n)} {O : Finset (Fin n)}
include dc hG

theorem stage3_A (hR : Binding R t y) (hd : D_3 0 n G R) :
    stage M true O (R 0) (R 1) (R 2 ∪ R 5) (R 3) (R 4) =
      stage M true O (R 0) (R 1) (R 2) (R 3) (R 4) := by
  have d := hR.disjoint
  apply stage_A_eq
  simp only [response, ite_true, empty_union]
  rw [show R 2 ∪ R 5 ∪ R 0 = R 5 ∪ (R 2 ∪ R 0) by ac_rfl]
  apply action_remove M dc hG (jd (d 2 1 (by decide)) (d 0 1 (by decide)))
    (jd (d 2 5 (by decide)) (d 0 5 (by decide)))
    (jd (dj (d 2 3 (by decide)) (d 2 4 (by decide)))
      (dj (d 0 3 (by decide)) (d 0 4 (by decide))))
    (d 1 5 (by decide)) (dj (d 1 3 (by decide)) (d 1 4 (by decide)))
    (dj (d 5 3 (by decide)) (d 5 4 (by decide)))
  simp only [D_3, Matrix.cons_val_zero, GraphCond.or, Crit.sets, Crit.HoldsSets,
    Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty, under_empty, bar_empty] at hd
  rcases hd with hs | ⟨⟨hb,hc⟩,hs⟩
  · exact Or.inl (by simpa only [union_assoc, union_comm, union_left_comm] using hs)
  · exact Or.inr ⟨noAncUnion hb hc, by
      simpa only [union_assoc, union_comm, union_left_comm] using hs⟩

theorem stage3_B (hR : Binding R t y)
    (hsub : R 2 ∪ (R 3 ∪ R 5) ⊆ O)
    (hot : Disjoint O (R 0)) (hoy : Disjoint O (R 1)) (hoc : Disjoint O (R 4))
    (hd : D_3 1 n G R) :
    stage M true O (R 0) (R 1) (R 2) (R 3 ∪ R 5) (R 4) =
      stage M true O (R 0) (R 1) (R 2) (R 3) (R 4) := by
  have d := hR.disjoint
  simp only [D_3, Matrix.cons_val_one, Matrix.cons_val_zero, GraphCond.or, Crit.sets,
    Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty, under_empty, bar_empty] at hd
  rcases hd with hs | ⟨he,hc⟩
  · have e : response M true (R 0) (R 1) (R 2) (R 3 ∪ R 5) (R 4) =
        response M true (R 0) (R 1) (R 2) (R 3) (R 4) := by
      simp only [response, ite_true, empty_union]
      rw [show (R 3 ∪ R 5) ∪ R 4 = R 5 ∪ (R 3 ∪ R 4) by ac_rfl]
      exact act_obs M dc hG (jd (d 2 1 (by decide)) (d 0 1 (by decide)))
        (jd (d 2 5 (by decide)) (d 0 5 (by decide)))
        (jd (dj (d 2 3 (by decide)) (d 2 4 (by decide)))
          (dj (d 0 3 (by decide)) (d 0 4 (by decide))))
        (d 1 5 (by decide)) (dj (d 1 3 (by decide)) (d 1 4 (by decide)))
        (dj (d 5 3 (by decide)) (d 5 4 (by decide)))
        (by simpa only [union_assoc, union_comm, union_left_comm] using hs)
    unfold stage
    rw [e]
  · have hw : P M (R 5) ((R 2 ∪ R 3) ∪ R 0) =
        act M (R 2 ∪ R 0) (R 5) (R 3) := by
      rw [show (R 2 ∪ R 3) ∪ R 0 = (R 2 ∪ R 0) ∪ R 3 by ac_rfl]
      exact exchange M dc hG he (dj (d 5 2 (by decide)) (d 5 0 (by decide)))
        (d 5 3 (by decide)) (jd (d 2 3 (by decide)) (d 0 3 (by decide)))
    have hm : mix M (R 0) O (R 4) = P M (R 4) ∅ := by
      rcases hc with hc | ⟨hi,_⟩
      · have e := empty_of_no_ancestor hc
        rw [e]
        funext x
        rw [mix_empty M hot.symm, P, cond, empty_union, div_self (obs_pos M _ _).ne']
      · exact funext fun x => mix_marginal M dc hG hot.symm (d 0 4 (by decide)) (Or.inr hi) x
    apply stage_B_chain M dc hG true hsub hot hoy hoc (d 0 4 (by decide))
      (d 5 4 (by decide)) (d 5 2 (by decide)) (d 5 3 (by decide))
      (d 5 0 (by decide)) (d 5 1 (by decide)) (d 2 3 (by decide))
      (d 2 0 (by decide)) (d 3 0 (by decide)) (d 4 1 (by decide))
      (d 4 2 (by decide)) (d 4 3 (by decide)) hm
    simp only [ite_true, empty_union]
    rw [hw]
    rcases hc with hc | ⟨_,hs⟩
    · rw [empty_of_no_ancestor hc, union_empty]
    · symm
      rw [union_comm (R 3) (R 4)]
      exact act_obs M dc hG (jd (d 2 5 (by decide)) (d 0 5 (by decide)))
        (jd (d 2 4 (by decide)) (d 0 4 (by decide)))
        (jd (d 2 3 (by decide)) (d 0 3 (by decide)))
        (d 5 4 (by decide)) (d 5 3 (by decide)) (d 4 3 (by decide))
        (by simpa only [union_assoc, union_comm, union_left_comm] using hs)

theorem stage3_C (hR : Binding R t y)
    (hot : Disjoint O (R 0)) (hoc : Disjoint O (R 4)) (hox : Disjoint O (R 5))
    (hd : D_3 2 n G R) :
    stage M true O (R 0) (R 1) (R 2) (R 3) (R 4 ∪ R 5) =
      stage M true O (R 0) (R 1) (R 2) (R 3) (R 4) := by
  have d := hR.disjoint
  simp only [D_3, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    GraphCond.or, GraphCond.somePart, Crit.sets, Crit.HoldsSets, Mut.graphSets,
    roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
    union_empty, under_empty, bar_empty] at hd
  rcases hd with hs | ⟨E,he,ht,hn,ha,hb⟩
  · have e : response M true (R 0) (R 1) (R 2) (R 3) (R 4 ∪ R 5) =
        response M true (R 0) (R 1) (R 2) (R 3) (R 4) := by
      simp only [response, ite_true, empty_union]
      rw [show R 3 ∪ (R 4 ∪ R 5) = R 5 ∪ (R 3 ∪ R 4) by ac_rfl]
      exact act_obs M dc hG (jd (d 2 1 (by decide)) (d 0 1 (by decide)))
        (jd (d 2 5 (by decide)) (d 0 5 (by decide)))
        (jd (dj (d 2 3 (by decide)) (d 2 4 (by decide)))
          (dj (d 0 3 (by decide)) (d 0 4 (by decide))))
        (d 1 5 (by decide)) (dj (d 1 3 (by decide)) (d 1 4 (by decide)))
        (dj (d 5 3 (by decide)) (d 5 4 (by decide)))
        (by simpa only [union_assoc, union_comm, union_left_comm] using hs)
    rw [stage, e, stage]
    exact weighted_C_ignore M (d 5 0 (by decide)) hox.symm (d 5 4 (by decide))
      (response_free M true (d 5 0 (by decide)) (d 5 1 (by decide))
        (d 5 2 (by decide)) (d 5 3 (by decide)) (d 5 4 (by decide)))
  · change E ⊆ R 2 at he
    change DSep G (R 5) (R 0) (R 4) at ht
    change (¬ ∃ i ∈ E, i ∈ ancestors G (R 4)) at hn
    change DSep (bar G E) (R 5) ((R 2 \ E) ∪ E) (R 4) at ha
    rw [sdiff_union_of_subset he] at ha
    change DSep (bar G ((R 2 \ E) ∪ (R 0 ∪ E))) (R 5) (R 3 ∪ R 0)
      ((R 2 \ E) ∪ (E ∪ R 4)) at hb
    rw [union_comm (R 0) E, ← union_assoc, sdiff_union_of_subset he,
      ← union_assoc, sdiff_union_of_subset he] at hb
    have hw0 : P M (R 5) (R 4) = act M (R 0) (R 5) (R 4) :=
      (obs M dc hG ht (d 5 0 (by decide)) (d 5 4 (by decide)) (d 0 4 (by decide))).symm.trans
        (exchange M dc hG (sepUnder ht) (d 5 0 (by decide))
          (d 5 4 (by decide)) (d 0 4 (by decide)))
    have hw := part_weight_new M dc hG he (d 0 2 (by decide)) (d 0 5 (by decide))
      (d 0 4 (by decide)) (d 2 5 (by decide)) (d 2 4 (by decide))
      (d 5 4 (by decide)) hw0 hn ha
    have hh : DSep (bar G (R 2 ∪ R 0)) (R 5) (R 3) ((R 2 ∪ R 0) ∪ R 4) := by
      have h := sepPart hb subset_union_left Subset.rfl
        (union_subset_union subset_union_left Subset.rfl)
      simpa only [union_assoc, union_left_comm, union_comm, union_self, union_left_idem] using sepRoot h
    have hw' := act_obs M dc hG (jd (d 2 5 (by decide)) (d 0 5 (by decide)))
      (jd (d 2 3 (by decide)) (d 0 3 (by decide)))
      (jd (d 2 4 (by decide)) (d 0 4 (by decide)))
      (d 5 3 (by decide)) (d 5 4 (by decide)) (d 3 4 (by decide)) hh
    simp only [stage, response, ite_true, empty_union]
    rw [show R 3 ∪ (R 4 ∪ R 5) = R 5 ∪ (R 3 ∪ R 4) by ac_rfl]
    exact weighted_C M dc hG hot hoc (d 0 4 (by decide)) hox.symm
      (d 5 0 (by decide)) (d 5 4 (by decide))
      (dj (d 5 2 (by decide)) (d 5 0 (by decide))) (d 5 1 (by decide))
      (dj (d 5 3 (by decide)) (d 5 4 (by decide))) ht.symm (hw.trans hw'.symm)
end
end Kernel

namespace Kernel
noncomputable section
set_option maxHeartbeats 1000000
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {Q : Fin 4 → Finset (Fin n)} {R : Fin 5 → Finset (Fin n)} {t y : Fin n}
include dc hG

theorem stage3_pruned (hQ : Binding Q t y) (hR : Binding R t y)
    (hc : GraphCond.PrunedBy C_3.sets D_3 n G R)
    (ht : R 0 = Q 0) (hy : R 1 = Q 1)
    (hab : R 2 ∪ R 3 ⊆ Q 2) (hcc : R 4 ⊆ Q 3) :
    stage M true (Q 2) (R 0) (R 1) (R 2) (R 3) (R 4) =
      act M (Q 0) (Q 1) ∅ := by
  induction hc with
  | base R hc =>
    simp only [C_3, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_nil, biUnion_empty, bar_empty, under_empty] at hc
    obtain ⟨ha,hb,hc⟩ := hc
    rw [empty_of_no_ancestor ha, empty_of_no_ancestor hb, empty_of_no_ancestor hc]
    simp only [stage, response, ite_true, empty_union, union_empty, ht, hy]
    apply weighted_const M (hQ.disjoint 2 0 (by decide)) (disjoint_empty_right _)
      (disjoint_empty_right _)
    · exact act_free M (disjoint_empty_left _) (disjoint_empty_left _)
    · exact act_free M (hQ.disjoint 2 0 (by decide))
        (by simpa only [union_empty] using hQ.disjoint 2 1 (by decide))
  | step R i v hv hd _ ih =>
    have hP := rem_bind hR hv
    have hS := iso_bind hR hv
    have e0 : remove R i v 0 = R 0 :=
      Function.update_of_ne (Fin.succ_ne_zero _).symm _ _
    have e1 : remove R i v 1 = R 1 :=
      Function.update_of_ne (Fin.succ_succ_ne_one i).symm _ _
    have hot : Disjoint (Q 2) (R 0) := by rw [ht]; exact hQ.disjoint 2 0 (by decide)
    have hoy : Disjoint (Q 2) (R 1) := by rw [hy]; exact hQ.disjoint 2 1 (by decide)
    have hoc : Disjoint (Q 2) (R 4) := disjoint_of_subset_right hcc (hQ.disjoint 2 3 (by decide))
    have eq := (sdiff_union_of_subset (singleton_subset_iff.mpr hv)).symm
    rcases three i with rfl | rfl | rfl
    · change R 2 = (R 2 \ {v}) ∪ {v} at eq
      have hs := stage3_A M dc hG (O := Q 2) hS hd
      change stage M true (Q 2) (R 0) (R 1) ((R 2 \ {v}) ∪ {v}) (R 3) (R 4) = _ at hs
      rw [← eq] at hs
      rw [hs]
      exact ih hP (e0.trans ht) (e1.trans hy)
        ((union_subset_union sdiff_subset Subset.rfl).trans hab) hcc
    · change R 3 = (R 3 \ {v}) ∪ {v} at eq
      have sub : R 2 ∪ ((R 3 \ {v}) ∪ {v}) ⊆ Q 2 := by rw [← eq]; exact hab
      have hs := stage3_B M dc hG hS sub hot hoy hoc hd
      change stage M true (Q 2) (R 0) (R 1) (R 2) ((R 3 \ {v}) ∪ {v}) (R 4) = _ at hs
      rw [← eq] at hs
      rw [hs]
      exact ih hP (e0.trans ht) (e1.trans hy)
        ((union_subset_union Subset.rfl sdiff_subset).trans hab) hcc
    · change R 4 = (R 4 \ {v}) ∪ {v} at eq
      have hoc' : Disjoint (Q 2) (R 4 \ {v}) := disjoint_of_subset_right sdiff_subset hoc
      have hox : Disjoint (Q 2) {v} := disjoint_of_subset_right
        (singleton_subset_iff.mpr hv) hoc
      have hs := stage3_C M dc hG hS hot hoc' hox hd
      change stage M true (Q 2) (R 0) (R 1) (R 2) (R 3) ((R 4 \ {v}) ∪ {v}) = _ at hs
      rw [← eq] at hs
      rw [hs]
      exact ih hP (e0.trans ht) (e1.trans hy) hab (sdiff_subset.trans hcc)
end
end Kernel

namespace Kernel
noncomputable section
set_option maxHeartbeats 1000000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

theorem value_weighted (O T Y C K : Finset ι)
    (hoc : Disjoint O C) (htc : Disjoint T C) :
    (fun x => value M T Y O C K x) = weighted M O T C (P M Y K) := by
  change total (O ∪ C) (P M O T * (P M Y K * mix M T O C)) =
    total O (P M O T * total C (mix M T O C * P M Y K))
  rw [total_union hoc, total_mul (Pfree M (dj hoc.symm htc.symm)),
    mul_comm (P M Y K) (mix M T O C)]
end

noncomputable section
set_option maxHeartbeats 1000000
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem five (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  revert i
  decide

def splitRoles (R : Fin 4 → Finset (Fin n)) (S : Finset (Fin n)) :
    Fin 5 → Finset (Fin n) := ![R 0, R 1, R 2 \ S, S, R 3]

theorem regroup_split (R : Fin 4 → Finset (Fin n)) (S : Finset (Fin n)) :
    regroup ![[0], [1], [2], [4], [3]] (isolateSet R 0 S) = splitRoles R S := by
  funext i
  rcases five i with rfl | rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion, isolateSet, splitRoles, Fin.snoc] <;> rfl

theorem binding_splitRoles (hR : Binding R t y) {S : Finset (Fin n)}
    (hs : S ⊆ R 2) : Binding (splitRoles R S) t y := by
  have h := split_bind hR (i := 0) hs
  let p : Fin 5 → Fin 5 := ![0, 1, 2, 4, 3]
  have hp : Function.Injective p := by decide
  have eq : splitRoles R S = fun i => isolateSet R 0 S (p i) := by
    funext i
    rcases five i with rfl | rfl | rfl | rfl | rfl <;> simp [splitRoles, isolateSet, p, Fin.snoc]
  rw [eq]
  exact ⟨h.treatment, h.outcome, fun i j hij => h.disjoint _ _ (hp.ne hij)⟩

include dc hG in
theorem via3_valid (hR : Binding R t y)
    (hc : GraphCond.via 0 W_3 ![[0], [1], [2], [4], [3]]
      (GraphCond.PrunedBy C_3.sets D_3) n G R) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  obtain ⟨S,hs,hw,hc⟩ := hc
  change S ⊆ R 2 at hs
  rw [regroup_split] at hc
  have hP := binding_splitRoles hR hs
  have hab : splitRoles R S 2 ∪ splitRoles R S 3 ⊆ R 2 := by
    change (R 2 \ S) ∪ S ⊆ R 2
    rw [sdiff_union_of_subset hs]
  have hfinal := stage3_pruned M dc hG hR hP hc rfl rfl hab Subset.rfl
  change stage M true (R 2) (R 0) (R 1) (R 2 \ S) S (R 3) = _ at hfinal
  have d := hP.disjoint
  have he : P M (R 1) (R 0 ∪ (R 2 ∪ R 3)) =
      response M true (R 0) (R 1) (R 2 \ S) S (R 3) := by
    simp only [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty] at hw
    change DSep (under G ((R 2 \ S) ∪ R 0)) (R 1) ((R 2 \ S) ∪ R 0) (R 3 ∪ S) at hw
    simp only [response, ite_true, empty_union]
    have e : R 0 ∪ (R 2 ∪ R 3) = ((R 2 \ S) ∪ R 0) ∪ (S ∪ R 3) := by
      calc
        _ = R 0 ∪ (((R 2 \ S) ∪ S) ∪ R 3) := by rw [sdiff_union_of_subset hs]
        _ = _ := by ac_rfl
    rw [e]
    exact exchange M dc hG (by simpa only [union_comm] using hw)
      (dj (d 1 2 (by decide)) (d 1 0 (by decide)))
      (dj (d 1 3 (by decide)) (d 1 4 (by decide)))
      (jd (dj (d 2 3 (by decide)) (d 2 4 (by decide)))
        (dj (d 0 3 (by decide)) (d 0 4 (by decide))))
  rw [eval_shaped, shaped]
  simp only [ite_true]
  rw [show R 3 ∪ (R 2 ∪ R 0) = R 0 ∪ (R 2 ∪ R 3) by ac_rfl]
  rw [congrFun (value_weighted M (R 2) (R 0) (R 1) (R 3)
    (R 0 ∪ (R 2 ∪ R 3)) (hR.disjoint 2 3 (by decide))
    (hR.disjoint 0 3 (by decide))) x, he]
  change stage M true (R 2) (R 0) (R 1) (R 2 \ S) S (R 3) x = _
  rw [congrFun hfinal x, act, hR.treatment, hR.outcome, M.effect_eq_cond hG]
end
end Kernel

section
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
include dc hG

private theorem via1_valid (hR : Binding R t y)
    (hc : GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] H_1 n G R)
    (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = (F13.bindSets R).eval M.joint x := by
  obtain ⟨hw,_⟩ := hc
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  have hm := mix_marginal M dc hG (hR.disjoint 0 2 (by decide))
    (hR.disjoint 0 3 (by decide)) (Or.inl hw)
  have ha := markov M dc hG (hR.disjoint 2 0 (by decide)) (by simp) (by simp) hw.symm
  rw [union_empty] at ha
  rw [eval_average, eval_shaped, shaped, value, average]
  simp only [ite_true, hm, ha,
    show R 3 ∪ (R 2 ∪ R 0) = R 0 ∪ (R 2 ∪ R 3) by ac_rfl]
  exact sum_congr rfl fun _ _ => by ac_rfl
end

/-- Sufficiency of the second via branch, used in the outer pruning induction. -/
def Step2Sufficient : Prop :=
  DoCalculusAll → ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
    ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      GraphCond.via 0 W_2 ![[0], [1], [2], [4], [3]]
        (GraphCond.PrunedBy C_2.sets D_2) n G R →
      SetFormula.ValidAll G (F.bindSets R) t y

theorem sufficient_of_step2 (h2 : Step2Sufficient) : Formula.SetSufficient F H := by
  intro dc n G hG R t y hR hc card M x
  unfold H at hc
  induction hc with
  | base R hc =>
    rcases hc with hc | hc | hc | hc
    · exact False.elim hc
    · rw [via1_valid M (dc n card) hG hR hc x]
      have hh := hc.2
      rw [regroup_id] at hh
      exact sufficient13 dc n G hG R t y hR hh card M x
    · exact h2 dc n G hG R t y hR hc card M x
    · exact Kernel.via3_valid M (dc n card) hG hR hc x
  | step R i v hv hd _ ih =>
    rw [eval_shaped, remove_mix M (dc n card) hG hR i v hv true hd x, ← eval_shaped]
    exact ih (binding_remove hR i v)

namespace Kernel
noncomputable section
set_option maxHeartbeats 1000000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {R : Fin 6 → Finset (Fin n)} {O : Finset (Fin n)}
include dc hG

theorem stage2_B (hR : Binding R t y)
    (hsub : R 2 ∪ (R 3 ∪ R 5) ⊆ O)
    (hot : Disjoint O (R 0)) (hoy : Disjoint O (R 1)) (hoc : Disjoint O (R 4))
    (hd : D_2 1 n G R) :
    stage M false O (R 0) (R 1) (R 2) (R 3 ∪ R 5) (R 4) =
      stage M false O (R 0) (R 1) (R 2) (R 3) (R 4) := by
  have d := hR.disjoint
  simp only [D_2, Matrix.cons_val_one, Matrix.cons_val_zero, GraphCond.or, Crit.sets,
    Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty, under_empty, bar_empty] at hd
  rcases hd with hs | ⟨he,hc⟩
  · have e : response M false (R 0) (R 1) (R 2) (R 3 ∪ R 5) (R 4) =
        response M false (R 0) (R 1) (R 2) (R 3) (R 4) := by
      simp only [response, Bool.false_eq_true, ite_false, union_empty]
      rw [show R 0 ∪ ((R 3 ∪ R 5) ∪ R 4) = R 5 ∪ (R 0 ∪ (R 3 ∪ R 4)) by ac_rfl]
      exact act_obs M dc hG (d 2 1 (by decide)) (d 2 5 (by decide))
        (dj (d 2 0 (by decide)) (dj (d 2 3 (by decide)) (d 2 4 (by decide))))
        (d 1 5 (by decide))
        (dj (d 1 0 (by decide)) (dj (d 1 3 (by decide)) (d 1 4 (by decide))))
        (dj (d 5 0 (by decide)) (dj (d 5 3 (by decide)) (d 5 4 (by decide))))
        (by simpa only [union_assoc, union_comm, union_left_comm] using hs)
    unfold stage
    rw [e]
  · have hw : P M (R 5) ((R 2 ∪ R 3) ∪ R 0) =
        act M (R 2) (R 5) (R 0 ∪ R 3) := by
      rw [show (R 2 ∪ R 3) ∪ R 0 = R 2 ∪ (R 0 ∪ R 3) by ac_rfl]
      exact exchange M dc hG (by simpa only [union_comm] using he) (d 5 2 (by decide))
        (dj (d 5 0 (by decide)) (d 5 3 (by decide)))
        (dj (d 2 0 (by decide)) (d 2 3 (by decide)))
    have hm : mix M (R 0) O (R 4) = P M (R 4) ∅ := by
      rcases hc with hc | ⟨hi,_⟩
      · rw [empty_of_no_ancestor hc]
        funext x
        rw [mix_empty M hot.symm, P, cond, empty_union, div_self (obs_pos M _ _).ne']
      · exact funext fun x => mix_marginal M dc hG hot.symm (d 0 4 (by decide)) (Or.inr hi) x
    apply stage_B_chain M dc hG false hsub hot hoy hoc (d 0 4 (by decide))
      (d 5 4 (by decide)) (d 5 2 (by decide)) (d 5 3 (by decide))
      (d 5 0 (by decide)) (d 5 1 (by decide)) (d 2 3 (by decide))
      (d 2 0 (by decide)) (d 3 0 (by decide)) (d 4 1 (by decide))
      (d 4 2 (by decide)) (d 4 3 (by decide)) hm
    simp only [Bool.false_eq_true, ite_false, union_empty]
    rw [hw]
    rcases hc with hc | ⟨_,hs⟩
    · rw [empty_of_no_ancestor hc, union_empty]
    · symm
      rw [show R 0 ∪ (R 3 ∪ R 4) = R 4 ∪ (R 0 ∪ R 3) by ac_rfl]
      exact act_obs M dc hG (d 2 5 (by decide)) (d 2 4 (by decide))
        (dj (d 2 0 (by decide)) (d 2 3 (by decide)))
        (d 5 4 (by decide)) (dj (d 5 0 (by decide)) (d 5 3 (by decide)))
        (dj (d 4 0 (by decide)) (d 4 3 (by decide)))
        (by simpa only [union_assoc, union_comm, union_left_comm] using hs)

theorem stage2_C (hR : Binding R t y)
    (hot : Disjoint O (R 0)) (hoc : Disjoint O (R 4)) (hox : Disjoint O (R 5))
    (hd : D_2 2 n G R) :
    stage M false O (R 0) (R 1) (R 2) (R 3) (R 4 ∪ R 5) =
      stage M false O (R 0) (R 1) (R 2) (R 3) (R 4) := by
  have d := hR.disjoint
  simp only [D_2, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    GraphCond.or, GraphCond.somePart, Crit.sets, Crit.HoldsSets, Mut.graphSets,
    roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
    union_empty, under_empty, bar_empty] at hd
  rcases hd with hs | ⟨E,he,ht,hn,ha,hb⟩
  · have e : response M false (R 0) (R 1) (R 2) (R 3) (R 4 ∪ R 5) =
        response M false (R 0) (R 1) (R 2) (R 3) (R 4) := by
      simp only [response, Bool.false_eq_true, ite_false, union_empty]
      rw [show R 0 ∪ (R 3 ∪ (R 4 ∪ R 5)) = R 5 ∪ (R 0 ∪ (R 3 ∪ R 4)) by ac_rfl]
      exact act_obs M dc hG (d 2 1 (by decide)) (d 2 5 (by decide))
        (dj (d 2 0 (by decide)) (dj (d 2 3 (by decide)) (d 2 4 (by decide))))
        (d 1 5 (by decide))
        (dj (d 1 0 (by decide)) (dj (d 1 3 (by decide)) (d 1 4 (by decide))))
        (dj (d 5 0 (by decide)) (dj (d 5 3 (by decide)) (d 5 4 (by decide))))
        (by simpa only [union_assoc, union_comm, union_left_comm] using hs)
    rw [stage, e, stage]
    exact weighted_C_ignore M (d 5 0 (by decide)) hox.symm (d 5 4 (by decide))
      (response_free M false (d 5 0 (by decide)) (d 5 1 (by decide))
        (d 5 2 (by decide)) (d 5 3 (by decide)) (d 5 4 (by decide)))
  · change E ⊆ R 2 at he
    change DSep G (R 5) (R 0) (R 4) at ht
    change (¬ ∃ i ∈ E, i ∈ ancestors G (R 4)) at hn
    change DSep (bar G E) (R 5) ((R 2 \ E) ∪ E) (R 4) at ha
    rw [sdiff_union_of_subset he] at ha
    change DSep (bar G ((R 2 \ E) ∪ E)) (R 5) (R 3 ∪ R 0)
      ((R 2 \ E) ∪ (E ∪ R 4)) at hb
    rw [sdiff_union_of_subset he, ← union_assoc, sdiff_union_of_subset he] at hb
    have hw0 : P M (R 5) (R 4) = act M ∅ (R 5) (R 4) := (act_empty M _ _).symm
    have hw := part_weight_new M dc hG he (disjoint_empty_left _) (disjoint_empty_left _)
      (disjoint_empty_left _) (d 2 5 (by decide)) (d 2 4 (by decide))
      (d 5 4 (by decide)) hw0 hn ha
    rw [union_empty] at hw
    have hh : DSep (bar G (R 2)) (R 5) (R 0 ∪ R 3) (R 2 ∪ R 4) := by
      simpa only [union_comm, union_assoc, union_left_comm, union_self, union_left_idem] using sepRoot hb
    have hw' := act_obs M dc hG (d 2 5 (by decide))
      (dj (d 2 0 (by decide)) (d 2 3 (by decide))) (d 2 4 (by decide))
      (dj (d 5 0 (by decide)) (d 5 3 (by decide))) (d 5 4 (by decide))
      (jd (d 0 4 (by decide)) (d 3 4 (by decide))) hh
    simp only [stage, response, Bool.false_eq_true, ite_false, union_empty]
    rw [show R 0 ∪ (R 3 ∪ (R 4 ∪ R 5)) = R 5 ∪ (R 0 ∪ (R 3 ∪ R 4)) by ac_rfl]
    apply weighted_C M dc hG hot hoc (d 0 4 (by decide)) hox.symm
      (d 5 0 (by decide)) (d 5 4 (by decide)) (d 5 2 (by decide)) (d 5 1 (by decide))
      (dj (d 5 0 (by decide)) (dj (d 5 3 (by decide)) (d 5 4 (by decide)))) ht.symm
    simpa only [union_assoc] using hw.trans hw'.symm
end
end Kernel

namespace Kernel
noncomputable section
set_option maxHeartbeats 1000000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

theorem stage2_A_direct {R : Fin 6 → Finset (Fin n)} {O : Finset (Fin n)}
    (hR : Binding R t y)
    (hs : DSep (bar G (R 2)) (R 1) (R 5)
      (R 0 ∪ (R 2 ∪ (R 3 ∪ R 4)))) :
    stage M false O (R 0) (R 1) (R 2 ∪ R 5) (R 3) (R 4) =
      stage M false O (R 0) (R 1) (R 2) (R 3) (R 4) := by
  have d := hR.disjoint
  apply stage_A_eq
  simp only [response, Bool.false_eq_true, ite_false, union_empty]
  rw [union_comm (R 2) (R 5)]
  exact action_remove M dc hG (d 2 1 (by decide)) (d 2 5 (by decide))
    (dj (d 2 0 (by decide)) (dj (d 2 3 (by decide)) (d 2 4 (by decide))))
    (d 1 5 (by decide))
    (dj (d 1 0 (by decide)) (dj (d 1 3 (by decide)) (d 1 4 (by decide))))
    (dj (d 5 0 (by decide)) (dj (d 5 3 (by decide)) (d 5 4 (by decide))))
    (Or.inl (by simpa only [union_assoc, union_comm, union_left_comm] using hs))

theorem stage2_base {Q : Fin 4 → Finset (Fin n)} {R : Fin 5 → Finset (Fin n)}
    (hQ : Binding Q t y) (hR : Binding R t y)
    (ht : R 0 = Q 0) (hy : R 1 = Q 1) (hc : C_2.HoldsSets G R) :
    stage M false (Q 2) (R 0) (R 1) (R 2) (R 3) (R 4) =
      act M (Q 0) (Q 1) ∅ := by
  simp only [C_2, Crit.HoldsSets, Mut.graphSets, roleUnion,
    List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
    union_empty, bar_empty] at hc
  obtain ⟨⟨ha,hb,hc⟩,hs⟩ := hc
  rw [empty_of_no_ancestor ha, empty_of_no_ancestor hb, empty_of_no_ancestor hc]
  simp only [stage, response, Bool.false_eq_true, ite_false, empty_union, union_empty, ht, hy]
  rw [weighted_const M (hQ.disjoint 2 0 (by decide)) (disjoint_empty_right _)
    (disjoint_empty_right _) (act_free M (disjoint_empty_left _) (disjoint_empty_left _))
    (act_free M (disjoint_empty_right _) (dj (hQ.disjoint 2 1 (by decide))
      (hQ.disjoint 2 0 (by decide)))), act_empty]
  rw [ht,hy] at hs
  have he := exchange M dc hG hs.symm (hQ.disjoint 1 0 (by decide))
    (disjoint_empty_right _) (disjoint_empty_right _)
  simpa only [union_empty] using he

theorem via2_exchange {R : Fin 4 → Finset (Fin n)} (hR : Binding R t y)
    {S : Finset (Fin n)} (hs : S ⊆ R 2)
    (hw : W_2.HoldsSets G (isolateSet R 0 S)) :
    (fun x => (F.bindSets R).eval M.joint x) =
      stage M false (R 2) (R 0) (R 1) (R 2 \ S) S (R 3) := by
  have hP := binding_splitRoles hR hs
  have d := hP.disjoint
  have he : P M (R 1) (R 0 ∪ (R 2 ∪ R 3)) =
      response M false (R 0) (R 1) (R 2 \ S) S (R 3) := by
    simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty] at hw
    change DSep (under G (R 2 \ S)) (R 1) (R 2 \ S) (R 3 ∪ (S ∪ R 0)) at hw
    simp only [response, Bool.false_eq_true, ite_false, union_empty]
    have e : R 0 ∪ (R 2 ∪ R 3) = (R 2 \ S) ∪ (R 0 ∪ (S ∪ R 3)) := by
      calc
        _ = R 0 ∪ (((R 2 \ S) ∪ S) ∪ R 3) := by rw [sdiff_union_of_subset hs]
        _ = _ := by ac_rfl
    rw [e]
    exact exchange M dc hG
      (by simpa only [union_assoc, union_comm, union_left_comm] using hw)
      (d 1 2 (by decide))
      (dj (d 1 0 (by decide)) (dj (d 1 3 (by decide)) (d 1 4 (by decide))))
      (dj (d 2 0 (by decide)) (dj (d 2 3 (by decide)) (d 2 4 (by decide))))
  funext x
  rw [eval_shaped, shaped]
  simp only [ite_true]
  rw [show R 3 ∪ (R 2 ∪ R 0) = R 0 ∪ (R 2 ∪ R 3) by ac_rfl]
  rw [congrFun (value_weighted M (R 2) (R 0) (R 1) (R 3)
    (R 0 ∪ (R 2 ∪ R 3)) (hR.disjoint 2 3 (by decide))
    (hR.disjoint 0 3 (by decide))) x, he]
  rfl
end
end Kernel

namespace Kernel
noncomputable section
set_option maxHeartbeats 1000000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

theorem stage2_A {R : Fin 6 → Finset (Fin n)} {O : Finset (Fin n)}
    (hR : Binding R t y) (hd : D_2 0 n G R) :
    stage M false O (R 0) (R 1) (R 2 ∪ R 5) (R 3) (R 4) =
      stage M false O (R 0) (R 1) (R 2) (R 3) (R 4) := by
  have d := hR.disjoint
  apply stage_A_eq
  simp only [response, Bool.false_eq_true, ite_false, union_empty]
  rw [union_comm (R 2) (R 5)]
  apply action_remove M dc hG (d 2 1 (by decide)) (d 2 5 (by decide))
    (dj (d 2 0 (by decide)) (dj (d 2 3 (by decide)) (d 2 4 (by decide))))
    (d 1 5 (by decide))
    (dj (d 1 0 (by decide)) (dj (d 1 3 (by decide)) (d 1 4 (by decide))))
    (dj (d 5 0 (by decide)) (dj (d 5 3 (by decide)) (d 5 4 (by decide))))
  simp only [D_2, Matrix.cons_val_zero, GraphCond.or, Crit.sets, Crit.HoldsSets,
    Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty, under_empty, bar_empty] at hd
  rcases hd with hs | ⟨⟨hb,hc,ht⟩,hs⟩
  · exact Or.inl (by simpa only [union_assoc, union_comm, union_left_comm] using hs)
  · exact Or.inr ⟨noAncUnion ht (noAncUnion hb hc), by
      simpa only [union_assoc, union_comm, union_left_comm] using hs⟩

theorem stage2_pruned {Q : Fin 4 → Finset (Fin n)} {R : Fin 5 → Finset (Fin n)}
    (hQ : Binding Q t y) (hR : Binding R t y)
    (hc : GraphCond.PrunedBy C_2.sets D_2 n G R)
    (ht : R 0 = Q 0) (hy : R 1 = Q 1)
    (hab : R 2 ∪ R 3 ⊆ Q 2) (hcc : R 4 ⊆ Q 3) :
    stage M false (Q 2) (R 0) (R 1) (R 2) (R 3) (R 4) =
      act M (Q 0) (Q 1) ∅ := by
  induction hc with
  | base R hc => exact stage2_base M dc hG hQ hR ht hy hc
  | step R i v hv hd _ ih =>
    have hP := rem_bind hR hv
    have hS := iso_bind hR hv
    have e0 : remove R i v 0 = R 0 :=
      Function.update_of_ne (Fin.succ_ne_zero _).symm _ _
    have e1 : remove R i v 1 = R 1 :=
      Function.update_of_ne (Fin.succ_succ_ne_one i).symm _ _
    have hot : Disjoint (Q 2) (R 0) := by rw [ht]; exact hQ.disjoint 2 0 (by decide)
    have hoy : Disjoint (Q 2) (R 1) := by rw [hy]; exact hQ.disjoint 2 1 (by decide)
    have hoc : Disjoint (Q 2) (R 4) := disjoint_of_subset_right hcc (hQ.disjoint 2 3 (by decide))
    have eq := (sdiff_union_of_subset (singleton_subset_iff.mpr hv)).symm
    rcases three i with rfl | rfl | rfl
    · change R 2 = (R 2 \ {v}) ∪ {v} at eq
      have hs := stage2_A M dc hG (O := Q 2) hS hd
      change stage M false (Q 2) (R 0) (R 1) ((R 2 \ {v}) ∪ {v}) (R 3) (R 4) = _ at hs
      rw [← eq] at hs
      rw [hs]
      exact ih hP (e0.trans ht) (e1.trans hy)
        ((union_subset_union sdiff_subset Subset.rfl).trans hab) hcc
    · change R 3 = (R 3 \ {v}) ∪ {v} at eq
      have sub : R 2 ∪ ((R 3 \ {v}) ∪ {v}) ⊆ Q 2 := by rw [← eq]; exact hab
      have hs := stage2_B M dc hG hS sub hot hoy hoc hd
      change stage M false (Q 2) (R 0) (R 1) (R 2) ((R 3 \ {v}) ∪ {v}) (R 4) = _ at hs
      rw [← eq] at hs
      rw [hs]
      exact ih hP (e0.trans ht) (e1.trans hy)
        ((union_subset_union Subset.rfl sdiff_subset).trans hab) hcc
    · change R 4 = (R 4 \ {v}) ∪ {v} at eq
      have hoc' : Disjoint (Q 2) (R 4 \ {v}) := disjoint_of_subset_right sdiff_subset hoc
      have hox : Disjoint (Q 2) {v} := disjoint_of_subset_right
        (singleton_subset_iff.mpr hv) hoc
      have hs := stage2_C M dc hG hS hot hoc' hox hd
      change stage M false (Q 2) (R 0) (R 1) (R 2) (R 3) ((R 4 \ {v}) ∪ {v}) = _ at hs
      rw [← eq] at hs
      rw [hs]
      exact ih hP (e0.trans ht) (e1.trans hy) hab (sdiff_subset.trans hcc)

theorem via2_valid {R : Fin 4 → Finset (Fin n)} (hR : Binding R t y)
    (hc : GraphCond.via 0 W_2 ![[0], [1], [2], [4], [3]]
      (GraphCond.PrunedBy C_2.sets D_2) n G R) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  obtain ⟨S,hs,hw,hc⟩ := hc
  change S ⊆ R 2 at hs
  rw [regroup_split] at hc
  have hP := binding_splitRoles hR hs
  have hab : splitRoles R S 2 ∪ splitRoles R S 3 ⊆ R 2 := by
    change (R 2 \ S) ∪ S ⊆ R 2
    rw [sdiff_union_of_subset hs]
  have hfinal := stage2_pruned M dc hG hR hP hc rfl rfl hab Subset.rfl
  change stage M false (R 2) (R 0) (R 1) (R 2 \ S) S (R 3) = _ at hfinal
  rw [congrFun (via2_exchange M dc hG hR hs hw) x]
  change stage M false (R 2) (R 0) (R 1) (R 2 \ S) S (R 3) x = _
  rw [congrFun hfinal x, act, hR.treatment, hR.outcome, M.effect_eq_cond hG]
end
end Kernel

theorem sufficient : Formula.SetSufficient F H := by
  apply sufficient_of_step2
  intro dc n G hG R t y hR hc card M x
  exact Kernel.via2_valid M (dc n card) hG hR hc x

end IdTheory.Discovered.Shape39

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape39.F IdTheory.Discovered.Shape39.H :=
  IdTheory.Discovered.Shape39.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape39.F IdTheory.Discovered.Shape39.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape39.sufficient

#print axioms IdTheory.Discovered.Shape39.sufficient
