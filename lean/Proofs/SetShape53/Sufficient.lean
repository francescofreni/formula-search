import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace IdTheory.Discovered.Shape53

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (P(t | a, b, y) P(y | b)) / ((sum_{y} P(t | a, b, y) P(y | b)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 2, 3}) (.prob 1 {3})) (.sum {1} (.mul (.prob 0 {1, 2, 3}) (.prob 1 {3})))))))

/-- The criterion: ((({A} ⊥ {T} | {B, Y} in G) ∧ ((({T} ⊥ {B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G)))) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {A, B} in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [2] [0] [3, 1]) (.or (.and (.dsep ⟨[0], []⟩ [0] [3] []) (.dsep ⟨[], [0]⟩ [0] [1] [3])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [3] [1] [0])))) (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))

/-- When a variable `C` may be removed, from A: (({T} ⊥ {C} | {A, B, Y} in G) ∨ (({Y} ⊥ {C} | {A, B, T} in G) ∧ ({Y} ⊥ {C} | {A, B} in G))); from B: (((({T} ⊥ {C} | {A, B, Y} in G) ∧ ({Y} ⊥ {C} | {B} in G)) ∨ (({A} ⊥ {C} | {B, Y} in G) ∧ ({Y} ⊥ {C} | {A, B, T} in G))) ∧ (({A} ⊥ {C} | {B, T} in G) ∨ ({T} ⊥ {C} | {B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3, 1]) (.and (.dsep ⟨[], []⟩ [1] [4] [2, 3, 0]) (.dsep ⟨[], []⟩ [1] [4] [2, 3]))), (.and (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3, 1]) (.dsep ⟨[], []⟩ [1] [4] [3])) (.and (.dsep ⟨[], []⟩ [2] [4] [3, 1]) (.dsep ⟨[], []⟩ [1] [4] [2, 3, 0]))) (.or (.dsep ⟨[], []⟩ [2] [4] [3, 0]) (.dsep ⟨[], []⟩ [0] [4] [3])))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): (({T} ⊥ {A} | {B, Y} in G) ∨ ({Y} ⊥ {A} | {B} in G)). -/
def W_1 : Crit 4 := (.or (.dsep ⟨[], []⟩ [0] [2] [3, 1]) (.dsep ⟨[], []⟩ [1] [2] [3]))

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

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.viaWhole W_1 ![[0], [1], [3], []] H_1)) D
set_option maxHeartbeats 1600000

namespace Local13
/-- The shape: (sum_{a, b} P(a) P(b) P(y | a, b, t)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.prob 1 {0, 2, 3}))))

/-- The criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({Y} ⊥ {T} | {A} in G[under T])) ∨ (({Y} ⊥ {A} | {T, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T])) ∨ (({A} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {A, B} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [1] [0] [2]))) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [3]))) (.and (.dsep ⟨[], []⟩ [2] [3] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3])))))))

/-- When a variable `C` may be removed, from A: (({T, B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); from B: (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: (¬(T ∈ An(Y) in G) ∧ ¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the effect: P(y | a, b, do(t)) averaged: ({T} ⊥ {Y} | {A, B} in G[under T]). -/
def W_2 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_2 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: ((({C} ⊥ {B} | {A} in G[bar T]) ∧ (¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])); ((({C} ⊥ {A} | {B} in G[bar T]) ∧ (¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])). -/
def D_2 : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[0], []⟩ [4] [3] [2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3])), (.or (.and (.dsep ⟨[0], []⟩ [4] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2)))) D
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
private theorem adjust {t y : ι} {B : Finset ι} (hyt : Disjoint ({y} : Finset ι) {t})
    (hyb : Disjoint {y} B) (htb : Disjoint {t} B) (hn : t ∉ ancestors G B)
    (hs : DSep (under G {t}) {y} {t} B) (x : ∀ i, V i) :
    ∑ z ∈ off B x, cond M.joint B ∅ z * cond M.joint {y} ({t} ∪ B) z =
      M.effect t y x := by
  have fixed (z : ∀ i, V i) (hz : z ∈ off B x) :
      M.doJoint {t} z = M.doJoint {t} x :=
    M.doJoint_congr {t} (agree_off hz htb.symm)
  have hp : ∀ z ∈ off B x, 0 < marg (M.doJoint {t} x) (B ∪ ∅) z := by
    intro z hz
    rw [← fixed z hz]
    exact M.marg_doJoint_pos _ _ _
  rw [M.effect_eq_cond hG, ← total_set _ hyb.symm (by simp) x hp]
  refine sum_congr rfl fun z hz => ?_
  rw [union_empty, ← fixed z hz, unchanged M dc hG htb hn, observe M dc hG hyt hyb htb hs]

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

section

variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem eval_average (R : Fin 4 → Finset (Fin n)) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = average M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, biUnion_empty,
    average, off]

include dc hG in
private theorem base_case (hR : Binding (k := 2) R t y) (hc : C.HoldsSets G R)
    (x : ∀ i, V i) : (F.bindSets R).eval M.joint x = M.effect t y x := by
  rw [eval_average, hR.treatment, hR.outcome]
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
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
    (hd : (T = R 0 ∧ (D i).HoldsSets G (isolateRole R i v)) ∨
          (T = ∅ ∧ (D_1 i).HoldsSets G (isolateRole R i v)))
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
    simp only [D, D_1, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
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
    simp only [D, D_1, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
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
    (hc : Crit.Pruned C_1 D_1 G R) (x : ∀ i, V i) :
    average M ∅ (R 1) (R 2) (R 3) x = M.effect t y x := by
  induction hc with
  | base R hc =>
    simp only [C_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_nil,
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
    (hw : W_1.HoldsSets G R) (hc : Crit.Pruned C_1 D_1 G R) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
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
    (hv : v ∈ R i.succ.succ) (hd : (D_2 i).HoldsSets G (isolateRole R i v))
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
    simp only [D_2, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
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
    simp only [D_2, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
      biUnion_empty, union_empty, under_empty, bar_empty, ht, mem_singleton,
      exists_eq_left] at hd
    exact hd

include dc hG in
private theorem do_pruned (hR : Binding (k := 2) R t y)
    (hc : Crit.Pruned C_2 D_2 G R) (x : ∀ i, V i) :
    doAverage M t (R 1) (R 2) (R 3) x = M.effect t y x := by
  induction hc with
  | base R hc =>
    simp only [C_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_nil,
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
    (hw : W_2.HoldsSets G R) (hc : Crit.Pruned C_2 D_2 G R) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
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

theorem sufficient13 : Formula.SetSufficient F H := by
  intro dc n G hG R t y hR hc card M x
  unfold H at hc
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

end Local13

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
open Function

private noncomputable def norm (y : ι) (q : (∀ i, V i) → ℝ) (z : ∀ i, V i) : ℝ :=
  q z / ∑ u : V y, q (update z y u)

private theorem norm_congr (y : ι) {q r : (∀ i, V i) → ℝ}
    (h : ∀ z, q z = r z) (z : ∀ i, V i) : norm y q z = norm y r z := by
  simp only [norm, h]

private theorem cond_pos (U K : Finset ι) (z : ∀ i, V i) :
    0 < cond M.joint U K z :=
  div_pos (Local13.joint_pos M _ _) (Local13.joint_pos M _ _)

private theorem cond_fixed {y : ι} {U K : Finset ι}
    (h : y ∉ U ∪ K) (z : ∀ i, V i) (u : V y) :
    cond M.joint U K (update z y u) = cond M.joint U K z := by
  apply cond_congr
  intro i hi
  apply update_of_ne
  rintro rfl
  exact h hi

private theorem norm_scale (y : ι) (c q : (∀ i, V i) → ℝ)
    (hp : ∀ z, c z ≠ 0) (hc : ∀ z u, c (update z y u) = c z)
    (z : ∀ i, V i) : norm y (fun w => c w * q w) z = norm y q z := by
  simp only [norm, hc, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (hp z)

private theorem norm_cond {y : ι} {K : Finset ι} (hy : y ∉ K) (z : ∀ i, V i) :
    norm y (cond M.joint {y} K) z = cond M.joint {y} K z := by
  rw [norm, sum_cond_one _ hy z (Local13.joint_pos M _ _), div_one]

private theorem norm_reads {y : ι} {K : Finset ι} {q : (∀ i, V i) → ℝ}
    (hq : ∀ x z, (∀ i ∈ K, z i = x i) → q z = q x)
    {x z : ∀ i, V i} (he : ∀ i ∈ K, z i = x i) : norm y q z = norm y q x := by
  unfold norm
  rw [hq x z he]
  congr 1
  apply sum_congr rfl
  intro u _
  apply hq
  intro i hi
  by_cases h : i = y
  · subst i; simp only [update_self]
  · simpa only [update_of_ne h] using he i hi

private noncomputable def score (T Y A B : Finset ι) (z : ∀ i, V i) : ℝ :=
  cond M.joint T (Y ∪ (A ∪ B)) z * cond M.joint Y B z

private noncomputable def posterior (T A B : Finset ι) (y : ι) : (∀ i, V i) → ℝ :=
  norm y (score M T {y} A B)

private noncomputable def average (T A B : Finset ι) (y : ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A (T ∪ B) z *
    (cond M.joint B ∅ z * posterior M T A B y z)

private theorem score_bayes (T Y A B : Finset ι) (z : ∀ i, V i) :
    score M T Y A B z = cond M.joint T (A ∪ B) z *
      (cond M.joint Y (T ∪ (A ∪ B)) z * cond M.joint Y B z /
        cond M.joint Y (A ∪ B) z) := by
  unfold score cond
  have h1 := (Local13.joint_pos M (A ∪ B) z).ne'
  have h2 := (Local13.joint_pos M (Y ∪ (A ∪ B)) z).ne'
  have h3 := (Local13.joint_pos M (T ∪ (A ∪ B)) z).ne'
  rw [show Y ∪ (T ∪ (A ∪ B)) = T ∪ (Y ∪ (A ∪ B)) by ac_rfl]
  have h0 := (Local13.joint_pos M B z).ne'
  field_simp
  <;> ring

private theorem score_bayes2 (T Y A B : Finset ι) (z : ∀ i, V i) :
    score M T Y A B z = (cond M.joint T (A ∪ B) z * cond M.joint A B z) *
      (cond M.joint Y (T ∪ (A ∪ B)) z / cond M.joint A (Y ∪ B) z) := by
  rw [score_bayes]
  unfold cond
  rw [show A ∪ (Y ∪ B) = Y ∪ (A ∪ B) by ac_rfl,
    show Y ∪ (T ∪ (A ∪ B)) = T ∪ (Y ∪ (A ∪ B)) by ac_rfl]
  have h1 := (Local13.joint_pos M (A ∪ B) z).ne'
  have h2 := (Local13.joint_pos M (Y ∪ (A ∪ B)) z).ne'
  have h3 := (Local13.joint_pos M (T ∪ (A ∪ B)) z).ne'
  have h4 := (Local13.joint_pos M (Y ∪ B) z).ne'
  have h0 := (Local13.joint_pos M B z).ne'
  field_simp
  <;> ring

private theorem posterior_bayes {T A B : Finset ι} {y : ι}
    (hy : y ∉ T ∪ (A ∪ B)) (z : ∀ i, V i) :
    posterior M T A B y z = norm y (fun w =>
      cond M.joint {y} (T ∪ (A ∪ B)) w * cond M.joint {y} B w /
        cond M.joint {y} (A ∪ B) w) z := by
  unfold posterior
  rw [norm_congr y (score_bayes M T {y} A B)]
  exact norm_scale y _ _ (fun w => (cond_pos M _ _ w).ne')
    (fun w u => cond_fixed M hy w u) z

private theorem posterior_bayes2 {T A B : Finset ι} {y : ι}
    (hy : y ∉ T ∪ (A ∪ B)) (z : ∀ i, V i) :
    posterior M T A B y z = norm y (fun w =>
      cond M.joint {y} (T ∪ (A ∪ B)) w / cond M.joint A ({y} ∪ B) w) z := by
  unfold posterior
  rw [norm_congr y (score_bayes2 M T {y} A B)]
  apply norm_scale y _ _ (fun w => mul_ne_zero (cond_pos M _ _ w).ne' (cond_pos M _ _ w).ne')
  intro w u
  rw [cond_fixed M hy, cond_fixed M (show y ∉ A ∪ B from fun h => hy (mem_union_right _ h))]

private theorem posterior_reads {T A B S : Finset ι} {y : ι}
    (h : Disjoint S ({y} ∪ (T ∪ (A ∪ B)))) {x z : ∀ i, V i} (hz : z ∈ off S x) :
    posterior M T A B y z = posterior M T A B y x := by
  apply norm_reads (K := {y} ∪ (T ∪ (A ∪ B)))
  · intro u w he
    unfold score
    rw [cond_congr M.joint T ({y} ∪ (A ∪ B)) (fun i hi => he i (by
      simpa only [mem_union, or_assoc, or_left_comm, or_comm] using hi)),
      cond_congr M.joint {y} B (fun i hi => he i (by
        simp only [mem_union] at hi ⊢; tauto))]
  · exact Local13.agree_off hz h

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem posterior_drop_A {T A B S : Finset ι} {y : ι}
    (h : Disjoint S ({y} ∪ (T ∪ (A ∪ B))))
    (hy : Disjoint {y} (T ∪ (A ∪ B)))
    (ht : Disjoint T (A ∪ B))
    (hd : DSep G T S ({y} ∪ (A ∪ B)) ∨
      (DSep G {y} S (T ∪ (A ∪ B)) ∧ DSep G {y} S (A ∪ B)))
    (z : ∀ i, V i) : posterior M T (S ∪ A) B y z = posterior M T A B y z := by
  have hs := disjoint_union_right.mp h
  have hsr := disjoint_union_right.mp hs.2
  have hyn : y ∉ T ∪ (A ∪ B) := disjoint_singleton_left.mp hy
  rcases hd with hd | ⟨h1,h2⟩
  · unfold posterior
    apply norm_congr
    intro w
    unfold score
    rw [union_assoc S A B, union_left_comm {y} S,
      Local13.markov M dc hG hsr.1.symm
        (disjoint_union_right.mpr ⟨(disjoint_union_right.mp hy).1.symm, ht⟩)
        (disjoint_union_right.mpr ⟨hs.1, hsr.2⟩) hd]
  · rw [posterior_bayes M (by
      simpa only [union_assoc, union_left_comm T S] using
        disjoint_singleton_left.mp (disjoint_union_right.mpr ⟨hs.1.symm,hy⟩)),
      posterior_bayes M hyn]
    apply norm_congr
    intro w
    rw [union_assoc S A B, union_left_comm T S,
      Local13.markov M dc hG hs.1.symm hy hs.2 h1,
      Local13.markov M dc hG hs.1.symm (disjoint_union_right.mp hy).2 hsr.2 h2]

private theorem posterior_drop_B {T A B S : Finset ι} {y : ι}
    (h : Disjoint S ({y} ∪ (T ∪ (A ∪ B))))
    (hy : Disjoint {y} (T ∪ (A ∪ B)))
    (ht : Disjoint T (A ∪ B)) (ha : Disjoint A B)
    (hd : (DSep G T S ({y} ∪ (A ∪ B)) ∧ DSep G {y} S B) ∨
      (DSep G A S (B ∪ {y}) ∧ DSep G {y} S (A ∪ (B ∪ T))))
    (z : ∀ i, V i) : posterior M T A (S ∪ B) y z = posterior M T A B y z := by
  have hs := disjoint_union_right.mp h
  have hsr := disjoint_union_right.mp hs.2
  have hsa := disjoint_union_right.mp hsr.2
  have hyn : y ∉ T ∪ (A ∪ B) := disjoint_singleton_left.mp hy
  rcases hd with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · unfold posterior
    apply norm_congr
    intro w
    unfold score
    rw [show {y} ∪ (A ∪ (S ∪ B)) = S ∪ ({y} ∪ (A ∪ B)) by ac_rfl,
      Local13.markov M dc hG hsr.1.symm
        (disjoint_union_right.mpr ⟨(disjoint_union_right.mp hy).1.symm, ht⟩)
        (disjoint_union_right.mpr ⟨hs.1,hsr.2⟩) h1,
      Local13.markov M dc hG hs.1.symm
        ((disjoint_union_right.mp (disjoint_union_right.mp hy).2).2) hsa.2 h2]
  · rw [posterior_bayes2 M (by
      simpa only [union_assoc, union_left_comm T S, union_left_comm A S] using
        disjoint_singleton_left.mp (disjoint_union_right.mpr ⟨hs.1.symm,hy⟩)),
      posterior_bayes2 M hyn]
    apply norm_congr
    intro w
    rw [show T ∪ (A ∪ (S ∪ B)) = S ∪ (A ∪ (B ∪ T)) by ac_rfl,
      Local13.markov M dc hG hs.1.symm
        (by simpa only [union_assoc, union_comm, union_left_comm] using hy)
        (by simpa only [union_assoc, union_comm, union_left_comm] using hs.2) h2,
      show {y} ∪ (S ∪ B) = S ∪ (B ∪ {y}) by ac_rfl,
      Local13.markov M dc hG hsa.1.symm
        (disjoint_union_right.mpr ⟨ha,(disjoint_union_right.mp (disjoint_union_right.mp hy).2).1.symm⟩)
        (disjoint_union_right.mpr ⟨hsa.2,hs.1⟩) h1]
    simp only [union_assoc, union_comm, union_left_comm]

private theorem drop_A {T A B S : Finset ι} {y : ι}
    (h : Disjoint S ({y} ∪ (T ∪ (A ∪ B))))
    (hy : Disjoint {y} (T ∪ (A ∪ B)))
    (ht : Disjoint T (A ∪ B)) (ha : Disjoint A B)
    (hd : DSep G T S ({y} ∪ (A ∪ B)) ∨
      (DSep G {y} S (T ∪ (A ∪ B)) ∧ DSep G {y} S (A ∪ B)))
    (x : ∀ i, V i) : average M T (S ∪ A) B y x = average M T A B y x := by
  have hs := disjoint_union_right.mp h
  have hsr := disjoint_union_right.mp hs.2
  have hsa := disjoint_union_right.mp hsr.2
  unfold average
  rw [union_assoc, Local13.split_sum hsr.2]
  apply sum_congr rfl
  intro z _
  calc
    _ = (cond M.joint A (T ∪ B) z * (cond M.joint B ∅ z * posterior M T A B y z)) *
        ∑ w ∈ off S z, cond M.joint S (A ∪ (T ∪ B)) w := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro w hw
      rw [posterior_drop_A M dc hG h hy ht hd,
        posterior_reads M h hw, Local13.chain M.joint S A (T ∪ B) w (Local13.joint_pos M _ _),
        cond_congr M.joint A (T ∪ B) (Local13.agree_off hw (by
          simpa only [union_assoc, union_comm, union_left_comm] using hs.2)),
        cond_congr M.joint B ∅ (Local13.agree_off hw (by simpa using hsa.2))]
      ring
    _ = _ := by
      rw [Local13.normalized M (by
        simpa only [union_assoc, union_comm, union_left_comm] using hs.2), mul_one]

private theorem drop_B {T A B S : Finset ι} {y : ι}
    (h : Disjoint S ({y} ∪ (T ∪ (A ∪ B))))
    (hy : Disjoint {y} (T ∪ (A ∪ B)))
    (ht : Disjoint T (A ∪ B)) (ha : Disjoint A B)
    (hd : ((DSep G T S ({y} ∪ (A ∪ B)) ∧ DSep G {y} S B) ∨
      (DSep G A S (B ∪ {y}) ∧ DSep G {y} S (A ∪ (B ∪ T)))) ∧
      (DSep G A S (B ∪ T) ∨ DSep G T S B))
    (x : ∀ i, V i) : average M T A (S ∪ B) y x = average M T A B y x := by
  have hs := disjoint_union_right.mp h
  have hsr := disjoint_union_right.mp hs.2
  have hsa := disjoint_union_right.mp hsr.2
  have ht' := disjoint_union_right.mp ht
  have hcollapse := Local13.collapse M dc hG hsa.2 hsr.1 ht'.2.symm hsa.1
    (disjoint_union_right.mpr ⟨ha,ht'.1.symm⟩)
    (Or.symm hd.2)
  unfold average
  rw [show A ∪ (S ∪ B) = S ∪ (A ∪ B) by ac_rfl, Local13.split_sum hsr.2]
  apply sum_congr rfl
  intro z _
  calc
    _ = (cond M.joint B ∅ z * posterior M T A B y z) *
        ∑ w ∈ off S z, cond M.joint S B w * cond M.joint A (S ∪ (B ∪ T)) w := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro w hw
      rw [posterior_drop_B M dc hG h hy ht ha hd.1,
        posterior_reads M h hw, Local13.chain M.joint S B ∅ w (Local13.joint_pos M _ _),
        cond_congr M.joint B ∅ (Local13.agree_off hw (by simpa using hsa.2)), union_empty]
      rw [show T ∪ (S ∪ B) = S ∪ (B ∪ T) by ac_rfl]
      ring
    _ = _ := by rw [hcollapse, union_comm B T]; ring

private theorem posterior_indep {T A B : Finset ι} {y : ι}
    (hy : Disjoint {y} (T ∪ (A ∪ B))) (ht : Disjoint T (A ∪ B))
    (ha : Disjoint A B) (hd : DSep G T A (B ∪ {y})) (z : ∀ i, V i) :
    posterior M T A B y z = cond M.joint {y} (T ∪ B) z := by
  have hy' := disjoint_union_right.mp hy
  have hyab := disjoint_union_right.mp hy'.2
  have ht' := disjoint_union_right.mp ht
  have he (w : ∀ i, V i) : score M T {y} A B w =
      cond M.joint T B w * cond M.joint {y} (T ∪ B) w := by
    unfold score
    rw [show {y} ∪ (A ∪ B) = A ∪ (B ∪ {y}) by ac_rfl,
      Local13.markov M dc hG ht'.1 (disjoint_union_right.mpr ⟨ht'.2,hy'.1.symm⟩)
        (disjoint_union_right.mpr ⟨ha,hyab.1.symm⟩) hd]
    rw [union_comm B {y}]
    rw [mul_comm, ← Local13.chain M.joint T {y} B w (Local13.joint_pos M _ _),
      union_comm T {y}, Local13.chain M.joint {y} T B w (Local13.joint_pos M _ _)]
  unfold posterior
  rw [norm_congr y he, norm_scale y _ _ (fun w => (cond_pos M _ _ w).ne')
    (fun w u => cond_fixed M (disjoint_singleton_left.mp (disjoint_union_right.mpr ⟨hy'.1,hyab.2⟩)) w u)]
  exact norm_cond M (disjoint_singleton_left.mp (disjoint_union_right.mpr ⟨hy'.1,hyab.2⟩)) z

private theorem posterior_no_t {T A B : Finset ι} {y : ι}
    (hy : Disjoint {y} (T ∪ (A ∪ B))) (ht : Disjoint T (A ∪ B))
    (hs : DSep G T {y} (A ∪ B)) (z : ∀ i, V i) :
    posterior M T A B y z = cond M.joint {y} B z := by
  have hy' := disjoint_union_right.mp hy
  have he (w : ∀ i, V i) : score M T {y} A B w =
      cond M.joint T (A ∪ B) w * cond M.joint {y} B w := by
    unfold score
    rw [Local13.markov M dc hG hy'.1.symm ht hy'.2 hs]
  unfold posterior
  rw [norm_congr y he, norm_scale y _ _ (fun w => (cond_pos M _ _ w).ne')
    (fun w u => cond_fixed M (disjoint_singleton_left.mp hy) w u)]
  exact norm_cond M (disjoint_singleton_left.mp (disjoint_union_right.mp hy'.2).2) z

private theorem posterior_outcome {T A B : Finset ι} {y : ι}
    (hy : Disjoint {y} (T ∪ (A ∪ B))) (ha : Disjoint A B)
    (hd : DSep G {y} A B) (z : ∀ i, V i) :
    posterior M T A B y z = cond M.joint {y} (T ∪ (A ∪ B)) z := by
  rw [posterior_bayes M (disjoint_singleton_left.mp hy)]
  have he (w : ∀ i, V i) :
      cond M.joint {y} (T ∪ (A ∪ B)) w * cond M.joint {y} B w /
        cond M.joint {y} (A ∪ B) w = cond M.joint {y} (T ∪ (A ∪ B)) w := by
    rw [Local13.markov M dc hG (disjoint_union_right.mp (disjoint_union_right.mp hy).2).1
      (disjoint_union_right.mp (disjoint_union_right.mp hy).2).2 ha hd,
      mul_div_cancel_right₀ _ (cond_pos M _ _ w).ne']
  rw [norm_congr y he]
  exact norm_cond M (disjoint_singleton_left.mp hy) z

private theorem reduce_average {T A B E : Finset ι} {y : ι}
    (ha : Disjoint A (T ∪ B)) (hae : Disjoint A ({y} ∪ E))
    (hab : Disjoint A B)
    (he : ∀ z, posterior M T A B y z = cond M.joint {y} E z)
    (x : ∀ i, V i) : average M T A B y x =
      ∑ z ∈ off B x, cond M.joint B ∅ z * cond M.joint {y} E z := by
  unfold average
  rw [Local13.split_sum hab]
  apply sum_congr rfl
  intro z _
  simp only [he]
  calc
    _ = (∑ w ∈ off A z, cond M.joint A (T ∪ B) w) *
        (cond M.joint B ∅ z * cond M.joint {y} E z) := by
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro w hw
      rw [cond_congr M.joint B ∅ (Local13.agree_off hw (by simpa using hab)),
        cond_congr M.joint {y} E (Local13.agree_off hw hae)]
    _ = _ := by rw [Local13.normalized M ha, one_mul]

private theorem drop_do {t : ι} {B : Finset ι} (ht : Disjoint {t} B)
    (hs : DSep (bar G {t}) {t} B ∅) (z : ∀ i, V i) :
    cond (M.doJoint {t} z) B ∅ z = cond M.joint B ∅ z := by
  simpa only [Model.doJoint_empty, empty_union] using
    dc.rule3 G hG M ∅ B {t} ∅ z z (fun _ _ => rfl) (by simp) (by simp)
      (by simp) ht.symm (by simp) (by simp) (by
        simpa only [bar_empty, ancestors_empty, sdiff_empty, empty_union] using hs.symm)

private theorem adjust {t y : ι} {B : Finset ι}
    (hyt : Disjoint ({y} : Finset ι) {t}) (hyb : Disjoint {y} B)
    (htb : Disjoint {t} B)
    (hc : (DSep (bar G {t}) {t} B ∅ ∧ DSep (under G {t}) {t} {y} B) ∨
      (DSep (under G {t}) {t} {y} ∅ ∧ DSep G B {y} {t}))
    (x : ∀ i, V i) :
    (∑ z ∈ off B x, cond M.joint B ∅ z * cond M.joint {y} ({t} ∪ B) z) =
      M.effect t y x := by
  rw [M.effect_eq_cond hG]
  rcases hc with ⟨hb,hy⟩ | ⟨hy,hby⟩
  · have fixed (z : ∀ i, V i) (hz : z ∈ off B x) : M.doJoint {t} z = M.doJoint {t} x :=
      M.doJoint_congr {t} (Local13.agree_off hz htb.symm)
    have hp : ∀ z ∈ off B x, 0 < marg (M.doJoint {t} x) (B ∪ ∅) z := by
      intro z hz
      rw [← fixed z hz]
      exact M.marg_doJoint_pos _ _ _
    rw [← Local13.total_set _ hyb.symm (by simp) x hp]
    apply sum_congr rfl
    intro z hz
    rw [union_empty, ← fixed z hz, drop_do M dc hG htb hb,
      Local13.observe M dc hG hyt hyb htb hy.symm]
  · have he (z : ∀ i, V i) : cond M.joint {y} ({t} ∪ B) z = cond M.joint {y} {t} z := by
      rw [union_comm]
      exact Local13.markov M dc hG hyb hyt htb.symm hby.symm z
    calc
      _ = (∑ z ∈ off B x, cond M.joint B ∅ z) * cond M.joint {y} {t} x := by
        rw [Finset.sum_mul]
        apply sum_congr rfl
        intro z hz
        rw [he, cond_congr M.joint {y} {t}
          (Local13.agree_off hz (disjoint_union_right.mpr ⟨hyb.symm,htb.symm⟩))]
      _ = _ := by
        rw [Local13.normalized M (by simp), one_mul]
        simpa only [union_empty] using Local13.observe M dc hG hyt (by simp) (by simp) hy.symm x

end

section
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem eval_average (hR : Binding (k := 2) R t y) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = average M (R 0) (R 2) (R 3) y x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, SetFormula.eval_div, biUnion_insert, singleton_biUnion,
    biUnion_empty, average, posterior, norm, score, hR.outcome, off]
  apply sum_congr rfl
  intro z _
  congr 2
  congr 1
  have e : (∑ w ∈ off {y} z, score M (R 0) {y} (R 2) (R 3) w) =
      ∑ u : V y, score M (R 0) {y} (R 2) (R 3) (Function.update z y u) := by
    simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
      sum_off_insert (notMem_empty y) z (score M (R 0) {y} (R 2) (R 3))
  exact e

include dc hG in
private theorem base_case (hR : Binding (k := 2) R t y) (hc : C.HoldsSets G R)
    (x : ∀ i, V i) : (F.bindSets R).eval M.joint x = M.effect t y x := by
  rw [eval_average M hR, hR.treatment]
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
    hR.treatment, hR.outcome] at hc
  have hyt : Disjoint ({y} : Finset (Fin n)) {t} := by
    simpa only [hR.outcome, hR.treatment] using hR.disjoint 1 0 (by decide)
  have hya : Disjoint {y} (R 2) := by
    simpa only [hR.outcome] using hR.disjoint 1 2 (by decide)
  have hyb : Disjoint {y} (R 3) := by
    simpa only [hR.outcome] using hR.disjoint 1 3 (by decide)
  have hta : Disjoint {t} (R 2) := by
    simpa only [hR.treatment] using hR.disjoint 0 2 (by decide)
  have htb : Disjoint {t} (R 3) := by
    simpa only [hR.treatment] using hR.disjoint 0 3 (by decide)
  have hab := hR.disjoint 2 3 (by decide)
  have hy := disjoint_union_right.mpr ⟨hyt,disjoint_union_right.mpr ⟨hya,hyb⟩⟩
  have ht := disjoint_union_right.mpr ⟨hta,htb⟩
  have ha := disjoint_union_right.mpr ⟨hta.symm,hab⟩
  rcases hc with ⟨hs,hc⟩ | ⟨hno,hs⟩
  · have hq := posterior_indep M dc hG hy ht hab hs.symm
    exact (reduce_average M dc hG ha (disjoint_union_right.mpr ⟨hya.symm,ha⟩) hab hq x).trans
      (adjust M dc hG hyt hyb htb hc x)
  · have hq := posterior_no_t M dc hG hy ht hs
    rw [reduce_average M dc hG ha (disjoint_union_right.mpr ⟨hya.symm,hab⟩) hab hq,
      M.effect_eq_cond hG, drop_do M dc hG hyt.symm hno]
    simpa only [union_empty] using Local13.total_set M.joint (S := R 3) (Y := {y}) (K := ∅)
      hyb.symm (by simp) x (fun z _ => Local13.joint_pos M _ z)

include dc hG in
private theorem removal (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (hd : (D i).HoldsSets G (isolateRole R i v))
    (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  let P := remove R i v
  have hp : Binding (k := 2) P t y := Local13.binding_remove hR i v
  have hs : ∀ j, Disjoint {v} (P j) := Local13.isolated_disjoint hR hv
  have orig (j : Fin 4) (hj : j ≠ i.succ.succ) : R j = P j := by
    unfold P remove
    rw [Function.update_of_ne hj]
  have restore : R i.succ.succ = {v} ∪ P i.succ.succ := by
    unfold P remove
    rw [Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  have hst : Disjoint {v} (P 0) := hs 0
  have hsy : Disjoint ({v} : Finset (Fin n)) {y} := by rw [← hp.outcome]; exact hs 1
  have hy := disjoint_union_right.mpr
    ⟨hp.disjoint 1 0 (by decide), disjoint_union_right.mpr
      ⟨hp.disjoint 1 2 (by decide),hp.disjoint 1 3 (by decide)⟩⟩
  rw [hp.outcome] at hy
  have ht := disjoint_union_right.mpr
    ⟨hp.disjoint 0 2 (by decide),hp.disjoint 0 3 (by decide)⟩
  have hab := hp.disjoint 2 3 (by decide)
  have hsp := disjoint_union_right.mpr ⟨hsy, disjoint_union_right.mpr
    ⟨hst,disjoint_union_right.mpr ⟨hs 2,hs 3⟩⟩⟩
  rw [eval_average M hR, eval_average M hp, orig 0 (Local13.treatment_ne i)]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · change R 2 = {v} ∪ P 2 at restore
    rw [restore, orig 3 (by decide)]
    apply drop_A M dc hG hsp hy ht hab
    simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    change DSep G (P 0) {v} (P 2 ∪ (P 3 ∪ P 1)) ∨
      (DSep G (P 1) {v} (P 2 ∪ (P 3 ∪ P 0)) ∧ DSep G (P 1) {v} (P 2 ∪ P 3)) at hd
    rw [hp.outcome] at hd
    simpa only [union_assoc, union_comm, union_left_comm] using hd
  · change R 3 = {v} ∪ P 3 at restore
    rw [restore, orig 2 (by decide)]
    apply drop_B M dc hG hsp hy ht hab
    simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
      roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    change ((DSep G (P 0) {v} (P 2 ∪ (P 3 ∪ P 1)) ∧ DSep G (P 1) {v} (P 3)) ∨
      (DSep G (P 2) {v} (P 3 ∪ P 1) ∧ DSep G (P 1) {v} (P 2 ∪ (P 3 ∪ P 0)))) ∧
      (DSep G (P 2) {v} (P 3 ∪ P 0) ∨ DSep G (P 0) {v} (P 3)) at hd
    rw [hp.outcome] at hd
    simpa only [union_assoc, union_comm, union_left_comm] using hd

include dc hG in
private theorem step_value (hR : Binding (k := 2) R t y) (hw : W_1.HoldsSets G R)
    (x : ∀ i, V i) : (F.bindSets R).eval M.joint x =
      ∑ z ∈ off (R 3) x, cond M.joint (R 3) ∅ z * cond M.joint {y} ({t} ∪ R 3) z := by
  rw [eval_average M hR, hR.treatment]
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
    hR.treatment, hR.outcome] at hw
  have hyt : Disjoint ({y} : Finset (Fin n)) {t} := by
    simpa only [hR.outcome, hR.treatment] using hR.disjoint 1 0 (by decide)
  have hya : Disjoint {y} (R 2) := by
    simpa only [hR.outcome] using hR.disjoint 1 2 (by decide)
  have hyb : Disjoint {y} (R 3) := by
    simpa only [hR.outcome] using hR.disjoint 1 3 (by decide)
  have hta : Disjoint {t} (R 2) := by
    simpa only [hR.treatment] using hR.disjoint 0 2 (by decide)
  have htb : Disjoint {t} (R 3) := by
    simpa only [hR.treatment] using hR.disjoint 0 3 (by decide)
  have hab := hR.disjoint 2 3 (by decide)
  have hy := disjoint_union_right.mpr ⟨hyt,disjoint_union_right.mpr ⟨hya,hyb⟩⟩
  have ht := disjoint_union_right.mpr ⟨hta,htb⟩
  have ha := disjoint_union_right.mpr ⟨hta.symm,hab⟩
  rcases hw with hw | hw
  · exact reduce_average M dc hG ha (disjoint_union_right.mpr ⟨hya.symm,ha⟩) hab
      (posterior_indep M dc hG hy ht hab hw) x
  · unfold average
    simp only [posterior_outcome M dc hG hy hab hw]
    rw [Local13.split_sum hab]
    apply sum_congr rfl
    intro z _
    calc
      _ = cond M.joint (R 3) ∅ z *
          ∑ w ∈ off (R 2) z, cond M.joint (R 2) ({t} ∪ R 3) w *
            cond M.joint {y} (R 2 ∪ ({t} ∪ R 3)) w := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro w hw
        rw [cond_congr M.joint (R 3) ∅ (Local13.agree_off hw (by simpa using hab)),
          union_left_comm {t} (R 2)]
        ring
      _ = _ := by
        rw [Local13.total_set M.joint hya.symm ha z (fun w _ => Local13.joint_pos M _ w)]

private theorem regroup_step (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [3], []] R = ![R 0,R 1,R 3,∅] := by
  funext i
  fin_cases i <;> simp [regroup,roleUnion]

private theorem step_binding (hR : Binding (k := 2) R t y) :
    Binding (k := 2) ![R 0,R 1,R 3,∅] t y := by
  refine ⟨hR.treatment,hR.outcome,?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | exact hR.disjoint 0 1 (by decide)
    | exact hR.disjoint 0 3 (by decide)
    | exact hR.disjoint 1 0 (by decide)
    | exact hR.disjoint 1 3 (by decide)
    | exact hR.disjoint 3 0 (by decide)
    | exact hR.disjoint 3 1 (by decide)
    | simp


end

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hR hc card M x
  unfold H at hc
  induction hc with
  | base R hc =>
    rcases hc with hc | ⟨hw,hs⟩
    · exact base_case M (dc n card) hG hR hc x
    · have he := step_value M (dc n card) hG hR hw x
      change H_1 n G (regroup ![[0],[1],[3],[]] R) at hs
      rw [regroup_step] at hs
      have hs' : Local13.H n G ![R 0,R 1,R 3,∅] := hs
      have hv := Local13.sufficient13 dc n G hG _ t y (step_binding hR) hs' card M x
      rw [Local13.eval_average] at hv
      change Local13.average M (R 0) (R 1) (R 3) ∅ x = M.effect t y x at hv
      rw [Local13.average_swap, Local13.average_empty, hR.treatment, hR.outcome] at hv
      exact he.trans hv
  | step R i v hv hd _ ih =>
    rw [removal M (dc n card) hG hR i v hv hd x]
    exact ih (Local13.binding_remove hR i v)

end IdTheory.Discovered.Shape53

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape53.F IdTheory.Discovered.Shape53.H :=
  IdTheory.Discovered.Shape53.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape53.F IdTheory.Discovered.Shape53.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape53.sufficient

#print axioms IdTheory.Discovered.Shape53.sufficient
