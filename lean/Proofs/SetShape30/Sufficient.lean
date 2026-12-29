import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia

namespace IdTheory.Discovered.Shape30

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b | a) P(t | a, b, y) P(y | b))) / ((sum_{b, y} P(b | a) P(t | a, b, y) P(y | b)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 {2}) (.mul (.prob 0 {1, 2, 3}) (.prob 1 {3})))) (.sum {1, 3} (.mul (.prob 3 {2}) (.mul (.prob 0 {1, 2, 3}) (.prob 1 {3})))))))

/-- The criterion: ((({A} ⊥ {Y} | {B} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({A} ⊥ {Y} | {B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G)) ∨ (({T} ⊥ {A} | {B, Y} in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({A} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {T} in G)) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {Y} | {A, B} in G) ∧ (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {} in G)) ∧ ¬(T ∈ An(Y) in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [2] [1] [3]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2]))) (.or (.and (.dsep ⟨[], []⟩ [2] [1] [3]) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [0]))) (.or (.and (.dsep ⟨[], []⟩ [0] [2] [3, 1]) (.and (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [1] [3] [0]))) (.dsep ⟨[], [0]⟩ [0] [1] []))) (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.and (.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [])) (.not (.anc ⟨[], []⟩ 0 1)))))))

/-- When a variable `C` may be removed, from A: ((({T} ⊥ {C} | {A, B, Y} in G) ∧ ({B} ⊥ {C} | {A} in G)) ∨ (({Y} ⊥ {C} | {A, B} in G) ∧ ({B, Y} ⊥ {C} | {A, T} in G))); from B: ((({Y} ⊥ {C} | {B} in G) ∧ (({T} ⊥ {C} | {A, B, Y} in G) ∨ ({Y} ⊥ {C} | {A, B} in G))) ∨ (({A} ⊥ {C} | {B} in G) ∧ (({T} ⊥ {C} | {A, B, Y} in G) ∨ ({A} ⊥ {C} | {B, Y} in G)))). -/
def D : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3, 1]) (.dsep ⟨[], []⟩ [3] [4] [2])) (.and (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3, 1] [4] [2, 0]))), (.or (.and (.dsep ⟨[], []⟩ [1] [4] [3]) (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3, 1]) (.dsep ⟨[], []⟩ [1] [4] [2, 3]))) (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3, 1]) (.dsep ⟨[], []⟩ [2] [4] [3, 1]))))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): ({Y} ⊥ {A} | {B} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [2] [3])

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

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a): ({T} ⊥ {Y} | {A, B} in G). -/
def W_2 : Crit 4 := (.dsep ⟨[], []⟩ [0] [1] [2, 3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[under T])) ∨ ((T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ (T ∈ An(B) in G) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]))). -/
def C_2 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [0] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [2] [0] [3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], [0]⟩ [2] [0] []))))))))

/-- Its removals: (({Y} ⊥ {C} | {A} in G) ∨ ({C} ⊥ {T, B} | {A} in G)); (({T} ⊥ {C} | {B} in G) ∨ ({A} ⊥ {C} | {B, T} in G)). -/
def D_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2]) (.dsep ⟨[], []⟩ [4] [0, 3] [2])), (.or (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [3, 0]))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], []] H_1)
    (GraphCond.viaWhole W_2 ![[0], [1], [3], [2]] (C_2.pruned D_2)))) D
/- SetShape13 applied to the corresponding subcondition of H. -/
namespace Adjustment

private def adjFormula : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.prob 1 {0, 2, 3}))))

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
    (adjFormula.bindSets R).eval M.joint x = average M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [adjFormula, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, biUnion_empty,
    average, off]

include dc hG in
private theorem base_case (hR : Binding (k := 2) R t y) (hc : C_1.HoldsSets G R)
    (x : ∀ i, V i) : (adjFormula.bindSets R).eval M.joint x = M.effect t y x := by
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
    (adjFormula.bindSets R).eval M.joint x = M.effect t y x := by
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
    (adjFormula.bindSets R).eval M.joint x = M.effect t y x := by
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

private theorem sufficient : Formula.SetSufficient adjFormula H_1 := by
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

end Adjustment

/- SetShape06 applied to the corresponding subcondition of H. -/
namespace Mediation

private def medFormula : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.prob 1 {2}))))

section GraphLemmas

variable {ι : Type*}

private theorem iterate_subset {f g : Finset ι → Finset ι}
    (h : ∀ ⦃U W⦄, U ⊆ W → f U ⊆ g W)
    {U W : Finset ι} (hUW : U ⊆ W) (k : ℕ) :
    f^[k] U ⊆ g^[k] W := by
  induction k with
  | zero => exact hUW
  | succ k ih => simpa only [Function.iterate_succ_apply'] using h ih

private theorem iterate_stays {f : Finset ι → Finset ι} {S U : Finset ι}
    (h : ∀ ⦃R⦄, R ⊆ U → f R ⊆ U) (hS : S ⊆ U) (k : ℕ) :
    f^[k] S ⊆ U := by
  induction k with
  | zero => exact hS
  | succ k ih => simpa only [Function.iterate_succ_apply'] using h ih

variable [Fintype ι] [DecidableEq ι]

private theorem addParents_subset {G H : Graph ι} (hGH : G.Sub H)
    {U W : Finset ι} (hUW : U ⊆ W) : addParents G U ⊆ addParents H W := by
  intro j hj
  simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hj ⊢
  rcases hj with hj | ⟨i, hi, hji⟩
  · exact Or.inl (hUW hj)
  · exact Or.inr ⟨i, hUW hi, hGH i hji⟩

private theorem neighbours_subset {G H : Graph ι} (hGH : G.Sub H)
    {U W Z R Q : Finset ι} (hUW : U ⊆ W) (hRQ : R ⊆ Q) :
    addNeighbours G U Z R ⊆ addNeighbours H W Z Q := by
  intro j hj
  simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj ⊢
  rcases hj with hj | ⟨hjZ, i, hiR, hi, hj, hEdge⟩
  · exact Or.inl (hRQ hj)
  refine Or.inr ⟨hjZ, i, hRQ hiR, hUW hi, hUW hj, ?_⟩
  rcases hEdge with hjG | hiG | ⟨c, hc, hic, hjc⟩
  · exact Or.inl (hGH i hjG)
  · exact Or.inr (Or.inl (hGH j hiG))
  · exact Or.inr (Or.inr ⟨c, hUW hc, hGH c hic, hGH c hjc⟩)

private theorem dsep_of_sub {G H : Graph ι} (hGH : G.Sub H)
    {X Y Z : Finset ι} (hsep : DSep H X Y Z) : DSep G X Y Z := by
  have dir {U W : Finset ι} (hd : DSepDir H U W Z) : DSepDir G U W Z := by
    have hAnc : ancestors G (U ∪ W ∪ Z) ⊆ ancestors H (U ∪ W ∪ Z) :=
      iterate_subset (fun _ _ h => addParents_subset hGH h) Subset.rfl _
    exact Finset.disjoint_of_subset_left
      (iterate_subset (fun _ _ h => neighbours_subset hGH hAnc h) Subset.rfl _) hd
  exact ⟨dir hsep.1, dir hsep.2⟩

private theorem addParents_ancestors (G : Graph ι) (S : Finset ι) :
    addParents G (ancestors G S) = ancestors G S := by
  let f := addParents G
  have step (k : ℕ) : f^[k] S ⊆ f^[k + 1] S := by
    rw [Function.iterate_succ_apply']
    exact subset_union_left
  change f (f^[Fintype.card ι] S) = f^[Fintype.card ι] S
  by_contra h
  -- If the closure still grows at the cardinality bound, every earlier step was strict.
  have strict (k : ℕ) (hk : k ≤ Fintype.card ι) : f^[k] S ⊂ f^[k + 1] S := by
    apply ssubset_of_subset_of_ne (step k)
    intro he
    have hFix : f (f^[k] S) = f^[k] S := by
      rw [← Function.iterate_succ_apply' f k S]
      exact he.symm
    apply h
    have hStable : f^[Fintype.card ι] S = f^[k] S := by
      rw [← Nat.sub_add_cancel hk, Function.iterate_add_apply, Function.iterate_fixed hFix]
    rwa [hStable]
  have size (k : ℕ) (hk : k ≤ Fintype.card ι + 1) : k ≤ (f^[k] S).card := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hl := Finset.card_lt_card (strict k (by omega))
      have hp := ih (by omega)
      omega
  have hl := size (Fintype.card ι + 1) le_rfl
  have hu := Finset.card_le_univ (f^[Fintype.card ι + 1] S)
  omega

private theorem seed_subset_ancestors (G : Graph ι) (S : Finset ι) :
    S ⊆ ancestors G S := by
  have grow (k : ℕ) : S ⊆ (addParents G)^[k] S := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans subset_union_left
  exact grow _

private theorem parent_mem_ancestors {G : Graph ι} {S : Finset ι} {i j : ι}
    (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S := by
  rw [← addParents_ancestors G S]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

private theorem dsep_bar_of_not_ancestor {G : Graph ι} {t : ι} {S : Finset ι}
    (ht : t ∉ ancestors G S) : DSep (bar G {t}) S {t} ∅ := by
  let H := bar G {t}
  let U := ancestors G S
  let A := ancestors H (S ∪ {t} ∪ ∅)
  have hs : S ⊆ U := seed_subset_ancestors G S
  -- The mutilated ancestral graph can only contain the ancestors of S and the root t.
  have hA : A ⊆ insert t U := by
    apply iterate_stays
    · intro R hR j hj
      simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hj
      rcases hj with hj | ⟨i, hi, hji⟩
      · exact hR hj
      have hit : i ≠ t := by
        intro e
        subst i
        simp [H, bar] at hji
      have hiU := (mem_insert.mp (hR hi)).resolve_left hit
      exact mem_insert_of_mem (parent_mem_ancestors hiU (by simpa [H, bar, hit] using hji))
    · exact union_subset (union_subset (hs.trans (subset_insert _ _))
        (singleton_subset_iff.mpr (mem_insert_self t U))) (empty_subset _)
  have noParents : H t = ∅ := by simp [H, bar]
  have noChild {i : ι} (hi : i ∈ A) : t ∉ H i := by
    rcases mem_insert.mp (hA hi) with rfl | hiU
    · simp [noParents]
    · intro hti
      have hit : i ≠ t := fun e => ht (e ▸ hiU)
      exact ht (parent_mem_ancestors hiU (by simpa [H, bar, hit] using hti))
  have isolated (i : ι) : ¬ moralAdj H A t i := by
    rintro ⟨_, hi, hti | hit | ⟨c, hc, htc, _⟩⟩
    · simp [noParents] at hti
    · exact noChild hi hit
    · exact noChild hc htc
  have isolated' (i : ι) : ¬ moralAdj H A i t := by
    rintro ⟨hi, _, hit | hti | ⟨c, hc, _, htc⟩⟩
    · exact noChild hi hit
    · simp [noParents] at hti
    · exact noChild hc htc
  have hts : t ∉ S := fun h => ht (hs h)
  have forward : (addNeighbours H A ∅)^[Fintype.card ι] S ⊆ univ.erase t := by
    apply iterate_stays _ (fun i hi => mem_erase.mpr ⟨by rintro rfl; exact hts hi, mem_univ _⟩)
    intro R hR j hj
    simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj
    rcases hj with hj | ⟨_, i, _, hij⟩
    · exact hR hj
    · refine mem_erase.mpr ⟨?_, mem_univ _⟩
      rintro rfl
      exact isolated' i hij
  have backward : (addNeighbours H A ∅)^[Fintype.card ι] {t} ⊆ {t} := by
    apply iterate_stays _ Subset.rfl
    intro R hR j hj
    simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj
    rcases hj with hj | ⟨_, i, hi, hij⟩
    · exact hR hj
    · have e := mem_singleton.mp (hR hi)
      subst i
      exact (isolated j hij).elim
  constructor
  · unfold DSepDir
    simp only [sdiff_empty]
    exact Finset.disjoint_of_subset_left forward (by simp)
  · unfold DSepDir
    simp only [sdiff_empty, union_comm ({t} : Finset ι) S]
    exact Finset.disjoint_of_subset_left backward (by simp [hts])

end GraphLemmas

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

/- Splitting a sum and marginalizing a block of variables. -/
private theorem sum_blocks {S L : Finset ι} (hd : Disjoint S L)
    (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off (S ∪ L) x, f z = ∑ z ∈ off S x, ∑ w ∈ off L z, f w := by
  induction L using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i L hi ih =>
    obtain ⟨hiS, hSL⟩ := disjoint_insert_right.mp hd
    rw [union_insert, sum_off_insert (by simp [hiS, hi]), ih hSL]
    exact sum_congr rfl fun z _ => (sum_off_insert hi z f).symm

private theorem sum_block_marg (f : (∀ j, V j) → ℝ) {S U : Finset ι}
    (hd : Disjoint S U) (x : ∀ j, V j) :
    ∑ z ∈ off S x, marg f (S ∪ U) z = marg f U x := by
  induction S using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hiU, hSU⟩ := disjoint_insert_left.mp hd
    rw [insert_union, sum_off_insert hi]
    have hn : i ∉ S ∪ U := by simp [hi, hiU]
    simp only [sum_marg_insert f hn]
    exact ih hSU

private theorem agree_off {S U : Finset ι} {x z : ∀ j, V j}
    (hz : z ∈ off S x) (hd : Disjoint S U) : ∀ i ∈ U, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_left.mp hd.symm hi)

variable (M : Model G V)

/-- Conditional of a block under an intervention at the current assignment. -/
private def p (X U W : Finset ι) (z : ∀ j, V j) : ℝ :=
  cond (M.doJoint X z) U W z

private theorem p_off {X U W S : Finset ι} {x z : ∀ j, V j}
    (hz : z ∈ off S x) (hX : Disjoint S X) (hU : Disjoint S U) (hW : Disjoint S W) :
    p M X U W z = p M X U W x := by
  unfold p
  rw [M.doJoint_congr X (agree_off hz hX)]
  exact cond_congr _ _ _ (agree_off hz (disjoint_union_right.mpr ⟨hU, hW⟩))

private theorem p_chain (X U S W : Finset ι) (z : ∀ j, V j) :
    p M X (U ∪ S) W z = p M X S W z * p M X U (S ∪ W) z := by
  unfold p cond
  rw [union_assoc, div_mul_div_comm, mul_comm (marg _ W z),
    mul_div_mul_left _ _ (M.marg_doJoint_pos X (S ∪ W) z).ne']

private theorem p_sum {S X U W : Finset ι} (hX : Disjoint S X)
    (hU : Disjoint S U) (hW : Disjoint S W) (x : ∀ j, V j) :
    ∑ z ∈ off S x, p M X (S ∪ U) W z = p M X U W x := by
  unfold p cond
  rw [union_assoc, ← sum_block_marg (M.doJoint X x)
    (disjoint_union_right.mpr ⟨hU, hW⟩) x, Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [M.doJoint_congr X (agree_off hz hX), marg_congr _ W (agree_off hz hW)]

private theorem p_total {S X U W : Finset ι} (hX : Disjoint S X)
    (hU : Disjoint S U) (hW : Disjoint S W) (x : ∀ j, V j) :
    ∑ z ∈ off S x, p M X S W z * p M X U (S ∪ W) z = p M X U W x := by
  simp only [← p_chain, union_comm U S]
  exact p_sum M hX hU hW x

private theorem p_one {S W : Finset ι} (hW : Disjoint S W) (x : ∀ j, V j) :
    ∑ z ∈ off S x, p M ∅ S W z = 1 := by
  have h := p_sum M (X := ∅) (U := ∅) (by simp) (by simp) hW x
  rw [union_empty] at h
  rw [h]
  unfold p cond
  rw [empty_union, div_self (M.marg_doJoint_pos ∅ W x).ne']

variable (dc : DoCalculus ι V) (hG : Acyclic G)

section Rules
include dc hG

private theorem obs {U Z W : Finset ι} (hu : Disjoint U Z) (hw : Disjoint U W)
    (hz : Disjoint Z W) (hs : DSep G U Z W) (x : ∀ j, V j) :
    p M ∅ U (Z ∪ W) x = p M ∅ U W x :=
  dc.rule1 G hG M ∅ U Z W x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hu hw hz (by simpa using hs)

private theorem exch {U T W : Finset ι} (hu : Disjoint U T) (hw : Disjoint U W)
    (ht : Disjoint T W) (hs : DSep (under G T) U T W) (x : ∀ j, V j) :
    p M ∅ U (T ∪ W) x = p M T U W x := by
  have h := dc.rule2 G hG M ∅ U T W x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hu hw ht (by simpa using hs)
  rw [empty_union] at h
  exact h

private theorem drop_do {U : Finset ι} {t : ι} (hu : Disjoint U {t})
    (ht : t ∉ ancestors G U) (x : ∀ j, V j) :
    p M {t} U ∅ x = p M ∅ U ∅ x := by
  have h := dc.rule3 G hG M ∅ U {t} ∅ x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hu (by simp) (by simp)
    (by simpa using dsep_bar_of_not_ancestor ht)
  rw [empty_union] at h
  exact h

end Rules

private theorem p_average {S X U : Finset ι} (hX : Disjoint S X)
    (hU : Disjoint S U) (x : ∀ j, V j) :
    ∑ z ∈ off S x, p M X S ∅ z * p M X U S z = p M X U ∅ x := by
  simpa only [union_empty] using p_total M hX hU (W := ∅) (by simp) x

private def mix (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, p M ∅ A (T ∪ B) z * (p M ∅ B ∅ z * p M ∅ Y A z)

/-- If the outcome factor is constant in A, sum out A first, then B. -/
private theorem mix_constant {T Y A B : Finset ι}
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
private theorem mix_reduce {T Y A B X : Finset ι}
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

private theorem base_cases {t y : ι} {A B : Finset ι}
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
private theorem pruneA {T Y A B L : Finset ι}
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
private theorem pruneB {T Y A B L : Finset ι}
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

private theorem eval_mix (R : Fin 4 → Finset ι) (x : ∀ j, V j) :
    (medFormula.bindSets R).eval M.joint x = mix M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [medFormula, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, mix, p,
    M.doJoint_empty, off]

end

section Bindings
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem base_valid (dc : DoCalculusAll) (hG : Acyclic G)
    (hR : Binding R t y) (hc : C_2.HoldsSets G R) :
    SetFormula.ValidAll G (medFormula.bindSets R) t y := by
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
  simpa only [C_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty, ht, hy, mem_singleton, exists_eq_left] using hc

private theorem fixed_roles : ∀ i : Fin 2, 0 ≠ i.succ.succ ∧ 1 ≠ i.succ.succ := by
  decide

private theorem remove_binding (hR : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have sub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases e : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact sdiff_subset
    · rw [remove, Function.update_of_ne e]
  constructor
  · rw [remove, Function.update_of_ne (fixed_roles i).1]
    exact hR.treatment
  · rw [remove, Function.update_of_ne (fixed_roles i).2]
    exact hR.outcome
  · intro j k hjk
    exact disjoint_of_subset_left (sub j)
      (disjoint_of_subset_right (sub k) (hR.disjoint j k hjk))

private theorem remove_valid (dc : DoCalculusAll) (hG : Acyclic G)
    (hR : Binding R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (hd : (D_2 i).HoldsSets G (isolateRole R i v))
    (hr : SetFormula.ValidAll G (medFormula.bindSets (remove R i v)) t y) :
    SetFormula.ValidAll G (medFormula.bindSets R) t y := by
  intro card M x
  rw [← hr card M x, eval_mix, eval_mix]
  have hS := remove_binding hR i v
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
    simpa [D_2, Crit.HoldsSets, Mut.graphSets, roleUnion, h0, h1, h2, h3, h4] using hd
  · change R 3 = {v} ∪ remove R 1 v 3 at restore
    rw [same 2 (by decide), restore]
    apply pruneB M (dc n card) hG (hl 0) (hl 1) (hl 2) (hl 3)
      (hS.disjoint 2 0 (by decide)) (hS.disjoint 3 0 (by decide))
      (hS.disjoint 2 3 (by decide)) _ x
    simpa [D_2, Crit.HoldsSets, Mut.graphSets, roleUnion, h0, h1, h2, h3, h4] using hd

end Bindings

private theorem sufficient : Formula.SetSufficient medFormula (C_2.pruned D_2) := by
  intro dc n G hG R t y hR hc
  change Crit.Pruned C_2 D_2 G R at hc
  induction hc with
  | base R h => exact base_valid dc hG hR h
  | step R i v hv hd _ ih =>
    exact remove_valid dc hG hR i v hv hd (ih (remove_binding hR i v))

end Mediation

/- Sums of kernels over a block of coordinates. -/
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

private def block (S : Finset ι) (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) :=
  ∑ z ∈ off S x, f z

private def ignores (S : Finset ι) (f : (∀ i, V i) → ℝ) : Prop :=
  ∀ ⦃x z : ∀ i, V i⦄, z ∈ off S x → f z = f x

private theorem ignores_mul {S : Finset ι} {f g : (∀ i, V i) → ℝ}
    (hf : ignores S f) (hg : ignores S g) : ignores S (fun z => f z * g z) :=
  fun _ _ h => congrArg₂ (· * ·) (hf h) (hg h)

private theorem block_split {S R : Finset ι} (h : Disjoint S R)
    (f : (∀ i, V i) → ℝ) : block (S ∪ R) f = block R (block S f) :=
  funext fun x => Adjustment.split_sum h x f

private theorem block_pull {S : Finset ι} {f : (∀ i, V i) → ℝ}
    (hf : ignores S f) (g : (∀ i, V i) → ℝ) (x : ∀ i, V i) :
    block S (fun z => f z * g z) x = f x * block S g x := by
  unfold block
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ hz => congrArg (· * _) (hf hz)

private theorem ignores_block {L S : Finset ι} (h : Disjoint L S)
    {f : (∀ i, V i) → ℝ} (hf : ignores L f) : ignores L (block S f) := by
  induction S using Finset.induction_on generalizing f with
  | empty => simpa only [ignores, block, off_empty, sum_singleton] using hf
  | @insert i S hi ih =>
    have step : ignores L (fun z => ∑ u : V i, f (Function.update z i u)) := by
      intro x z hz
      refine sum_congr rfl fun u _ => hf ?_
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro j hj
      by_cases e : j = i
      · subst j
        simp
      · rw [Function.update_of_ne e, Function.update_of_ne e]
        exact (mem_filter.mp hz).2 j hj
    intro x z hz
    unfold block
    rw [sum_off_insert hi, sum_off_insert hi]
    exact ih (disjoint_insert_right.mp h).2 step hz

private def ratio (Y B : Finset ι) (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) :=
  block B f x / block (Y ∪ B) f x

private theorem ignores_ratio {L Y B : Finset ι} (hy : Disjoint L Y)
    (hb : Disjoint L B) {f : (∀ i, V i) → ℝ} (hf : ignores L f) :
    ignores L (ratio Y B f) :=
  fun _ _ hz => congrArg₂ (· / ·) (ignores_block hb hf hz)
    (ignores_block (disjoint_union_right.mpr ⟨hy, hb⟩) hf hz)

private theorem ratio_scale {Y B : Finset ι} {c f g : (∀ i, V i) → ℝ}
    (hc : ∀ z, 0 < c z) (hb : ignores B c) (hyb : ignores (Y ∪ B) c)
    (e : ∀ z, f z = c z * g z) : ratio Y B f = ratio Y B g := by
  funext x
  unfold ratio
  rw [funext e, block_pull hb, block_pull hyb, mul_div_mul_left _ _ (hc x).ne']

variable (M : Model G V)

private def q (U K : Finset ι) := cond M.joint U K

private def avg (S K : Finset ι) (f : (∀ i, V i) → ℝ) :=
  block S (fun z => q M S K z * f z)

private theorem qpos (S K : Finset ι) (x : ∀ i, V i) : 0 < q M S K x :=
  div_pos (Adjustment.joint_pos M _ _) (Adjustment.joint_pos M _ _)

private theorem ignores_q {S U K : Finset ι} (hu : Disjoint S U) (hk : Disjoint S K) :
    ignores S (q M U K) :=
  fun _ _ hz => cond_congr _ _ _ (Adjustment.agree_off hz
    (disjoint_union_right.mpr ⟨hu, hk⟩))

private theorem q_chain (U S K : Finset ι) (x : ∀ i, V i) :
    q M (U ∪ S) K x = q M S K x * q M U (S ∪ K) x :=
  Adjustment.chain _ _ _ _ _ (Adjustment.joint_pos M _ _)

private theorem q_swap (U S K : Finset ι) (x : ∀ i, V i) :
    q M U K x * q M S (U ∪ K) x = q M S K x * q M U (S ∪ K) x := by
  rw [← q_chain, union_comm, q_chain]

private theorem q_one {S K : Finset ι} (hd : Disjoint S K) (x : ∀ i, V i) :
    block S (q M S K) x = 1 := Adjustment.normalized M hd x

private theorem avg_total {S U K : Finset ι} (hu : Disjoint S U) (hk : Disjoint S K) :
    avg M S K (q M U (S ∪ K)) = q M U K :=
  funext fun x => Adjustment.total_set _ hu hk x (fun _ _ => Adjustment.joint_pos M _ _)

private theorem avg_fixed {S K : Finset ι} (hk : Disjoint S K) {f : (∀ i, V i) → ℝ}
    (hf : ignores S f) : avg M S K f = f := by
  funext x
  unfold avg
  simp only [mul_comm (q M S K _)]
  rw [block_pull hf, q_one M hk, mul_one]

private theorem avg_change {S K J : Finset ι} (h : q M S K = q M S J)
    (f : (∀ i, V i) → ℝ) : avg M S K f = avg M S J f := by
  unfold avg
  rw [h]

private theorem avg_pair {A B : Finset ι} (hab : Disjoint A B) (K : Finset ι)
    (f : (∀ i, V i) → ℝ) :
    avg M A ∅ (avg M B K f) =
      block (B ∪ A) (fun z => q M A ∅ z * (q M B K z * f z)) := by
  unfold avg
  rw [block_split hab.symm]
  funext x
  exact sum_congr rfl fun _ _ => (block_pull (ignores_q M hab.symm (by simp)) _ _).symm

private theorem avg_collapse {A B : Finset ι} (hab : Disjoint A B)
    {f : (∀ i, V i) → ℝ} (hf : ignores A f) :
    avg M A ∅ (avg M B A f) = avg M B ∅ f := by
  have ht : avg M A ∅ (q M B A) = q M B ∅ := by
    simpa only [union_empty] using avg_total M hab (K := ∅) (by simp)
  rw [avg_pair M hab, union_comm, block_split hab]
  funext x
  refine sum_congr rfl fun z _ => ?_
  change block A _ z = q M B ∅ z * f z
  simp only [← mul_assoc, mul_comm _ (f _)]
  simp only [mul_assoc]
  rw [block_pull hf]
  exact congrArg (f z * ·) (congrFun ht z)

private theorem avg_drop {L A : Finset ι} (hla : Disjoint L A)
    {f : (∀ i, V i) → ℝ} (hf : ignores L f) :
    avg M (L ∪ A) ∅ f = avg M A ∅ f := by
  conv_rhs => rw [← avg_fixed M hla hf, avg_pair M hla.symm]
  unfold avg
  funext x
  refine sum_congr rfl fun z _ => ?_
  dsimp only
  rw [q_chain, union_empty, mul_assoc]

/- Normalize the inner sum by summing the outcome conditional to one. -/
private theorem ratio_weight {Y B K : Finset ι} {w f : (∀ i, V i) → ℝ}
    (hyb : Disjoint Y B) (hyk : Disjoint Y K) (hw : ignores Y w)
    (e : ∀ z, f z = w z * q M Y K z) (x : ∀ i, V i) :
    ratio Y B f x = block B (fun z => w z * q M Y K z) x / block B w x := by
  have den : block Y f = w := by
    funext z
    rw [funext e, block_pull hw, q_one M hyk, mul_one]
  unfold ratio
  rw [block_split hyb, den, funext e]

private theorem ratio_avg {Y B K J : Finset ι} {c f : (∀ i, V i) → ℝ}
    (hyb : Disjoint Y B) (hyj : Disjoint Y J) (hbj : Disjoint B J)
    (hyk : Disjoint Y K) (hc : ∀ z, 0 < c z)
    (hb : ignores B c) (hy : ignores (Y ∪ B) c)
    (e : ∀ z, f z = c z * (q M B J z * q M Y K z)) :
    ratio Y B f = avg M B J (q M Y K) := by
  rw [ratio_scale hc hb hy e]
  funext x
  rw [ratio_weight M hyb hyk (ignores_q M hyb hyj) (fun _ => rfl),
    q_one M hbj, div_one]
  rfl

private theorem ratio_fixed {Y B K : Finset ι} {w f : (∀ i, V i) → ℝ}
    (hyb : Disjoint Y B) (hyk : Disjoint Y K) (hbk : Disjoint B K)
    (hw : ignores Y w) (hp : ∀ z, 0 < w z)
    (e : ∀ z, f z = w z * q M Y K z) : ratio Y B f = q M Y K := by
  funext x
  have hn : 0 < block B w x :=
    sum_pos (fun z _ => hp z) ⟨x, mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩⟩
  rw [ratio_weight M hyb hyk hw e]
  simp only [mul_comm (w _) (q M Y K _)]
  rw [block_pull (ignores_q M hyb.symm hbk), mul_div_cancel_right₀ _ hn.ne']

private def kernel (T Y A B : Finset ι) (z : ∀ i, V i) :=
  q M B A z * (q M T (Y ∪ (A ∪ B)) z * q M Y B z)

private def value (T Y A B : Finset ι) :=
  avg M A ∅ (ratio Y B (kernel M T Y A B))

private theorem eval_value (R : Fin 4 → Finset ι) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = value M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_div, SetFormula.eval_prob, biUnion_insert, singleton_biUnion,
    biUnion_empty, value, avg, ratio, block, kernel, q, off]

variable {T Y A B L : Finset ι}
variable (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)

/- Factor out P(t|a) after exchanging the order of B and T. -/
include hty htb hya hyb hab in
private theorem given_ta {K : Finset ι} (hk : Disjoint Y K)
    (e : ∀ z, kernel M T Y A B z = q M B A z * (q M T (A ∪ B) z * q M Y K z)) :
    ratio Y B (kernel M T Y A B) = avg M B (T ∪ A) (q M Y K) := by
  refine ratio_avg M hyb (disjoint_union_right.mpr ⟨hty.symm, hya⟩)
    (disjoint_union_right.mpr ⟨htb.symm, hab.symm⟩) hk (qpos M T A)
    (ignores_q M htb.symm hab.symm)
    (ignores_q M (disjoint_union_left.mpr ⟨hty.symm, htb.symm⟩)
      (disjoint_union_left.mpr ⟨hya, hab.symm⟩)) ?_
  intro z
  rw [e, ← mul_assoc, union_comm A B, q_swap, mul_assoc]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem ci {U S K : Finset ι} (hu : Disjoint U S)
    (hk : Disjoint U K) (hs : Disjoint S K) (hd : DSep G U S K) :
    q M U (S ∪ K) = q M U K :=
  funext (Adjustment.markov M dc hG hu hk hs hd)

private theorem indep {U S : Finset ι} (hu : Disjoint U S) (hd : DSep G U S ∅) :
    q M U S = q M U ∅ := by
  simpa only [union_empty] using ci M dc hG hu (by simp) (by simp) hd

/- The first reduction reconstructs the outcome conditional given T,A. -/
include hty htb hya hyb hab in
private theorem ratio_adjust (hd : DSep G Y A B) :
    ratio Y B (kernel M T Y A B) = q M Y (T ∪ A) := by
  have he := ci M dc hG hya hyb hab hd
  have hb := disjoint_union_right.mpr ⟨htb.symm, hab.symm⟩
  refine Eq.trans ?_ (avg_total M hyb.symm hb)
  refine given_ta M hty htb hya hyb hab
    (disjoint_union_right.mpr ⟨hyb, disjoint_union_right.mpr ⟨hty.symm, hya⟩⟩) ?_
  intro z
  unfold kernel
  rw [← he, mul_comm (q M T _ z), q_swap, show T ∪ (A ∪ B) = B ∪ (T ∪ A) by ac_rfl]

/- In the second reduction the treatment conditional ignores Y. -/
include hty hta htb hya hyb hab in
private theorem ratio_mix (hd : DSep G T Y (A ∪ B)) :
    ratio Y B (kernel M T Y A B) = avg M B (T ∪ A) (q M Y B) := by
  have he := ci M dc hG hty (disjoint_union_right.mpr ⟨hta, htb⟩)
    (disjoint_union_right.mpr ⟨hya, hyb⟩) hd
  refine given_ta M hty htb hya hyb hab hyb ?_
  intro z
  rw [kernel, he]

/- When T ignores A given B,Y, the weight in the ratio is P(b|a)P(t|b). -/
include hty hta htb hya hyb hab in
private theorem case_three (hs : DSep G T A (B ∪ Y))
    (halt : DSep G T B ∅ ∨ DSep G A B ∅ ∨ DSep G Y B T) :
    value M T Y A B = q M Y T := by
  rw [union_comm] at hs
  have e := ci M dc hG hta (disjoint_union_right.mpr ⟨hty, htb⟩)
    (disjoint_union_right.mpr ⟨hya.symm, hab⟩) hs
  have eqn (z : ∀ i, V i) : kernel M T Y A B z =
      q M B A z * q M T B z * q M Y (B ∪ T) z := by
    rw [kernel, union_left_comm Y A, e, mul_comm (q M T _ z), q_swap,
      union_comm T B, mul_assoc]
  have tot := avg_total M hyb.symm htb.symm
  have fixed := avg_fixed M (S := A) (K := ∅) (by simp)
    (ignores_q M hya.symm hta.symm)
  have hybt := disjoint_union_right.mpr ⟨hyb, hty.symm⟩
  have hct := ignores_q M (disjoint_union_left.mpr ⟨hty.symm, htb.symm⟩)
    (K := ∅) (by simp)
  unfold value
  rcases halt with h | h | h
  · have et := indep M dc hG htb h
    have eb := indep M dc hG htb.symm h.symm
    have er : ratio Y B (kernel M T Y A B) = avg M B A (q M Y (B ∪ T)) := by
      refine ratio_avg M hyb hya hab.symm hybt (qpos M T ∅)
        (ignores_q M htb.symm (by simp)) hct ?_
      intro z
      rw [eqn, et, mul_comm (q M B A z), mul_assoc]
    rw [er, avg_collapse M hab (ignores_q M hya.symm
      (disjoint_union_right.mpr ⟨hab, hta.symm⟩)), avg_change M eb.symm, tot]
  · have eb := indep M dc hG hab.symm h.symm
    have er : ratio Y B (kernel M T Y A B) = avg M B T (q M Y (B ∪ T)) := by
      refine ratio_avg M hyb hty.symm htb.symm hybt (qpos M T ∅)
        (ignores_q M htb.symm (by simp)) hct ?_
      intro z
      have swap := q_swap M B T ∅ z
      rw [union_empty, union_empty] at swap
      rw [eqn, eb, swap, mul_assoc]
    rw [er, tot, fixed]
  · have ey := ci M dc hG hyb hty.symm htb.symm h
    have er : ratio Y B (kernel M T Y A B) = q M Y T := by
      refine ratio_fixed M hyb hty.symm htb.symm
        (ignores_mul (ignores_q M hyb hya) (ignores_q M hty.symm hyb))
        (fun z => mul_pos (qpos M _ _ z) (qpos M _ _ z)) ?_
      intro z
      rw [eqn, ey]
    rw [er, fixed]

include hty hta htb hya hyb hab in
private theorem case_four (hs : DSep G T Y (A ∪ B))
    (halt : DSep G T B A ∨ DSep G Y B ∅) :
    value M T Y A B = q M Y ∅ := by
  rw [value, ratio_mix M hty hta htb hya hyb hab dc hG hs]
  rcases halt with h | h
  · have eb := ci M dc hG htb.symm hab.symm hta h.symm
    rw [avg_change M eb, avg_collapse M hab (ignores_q M hya.symm hab)]
    simpa only [union_empty] using avg_total M hyb.symm (K := ∅) (by simp)
  · rw [indep M dc hG hyb h,
      avg_fixed M (disjoint_union_right.mpr ⟨htb.symm, hab.symm⟩)
        (ignores_q M hyb.symm (by simp)),
      avg_fixed M (by simp) (ignores_q M hya.symm (by simp))]

private theorem direct {t y : ι} (hd : Disjoint ({t} : Finset ι) {y})
    (hs : DSep (under G {t}) {t} {y} ∅) (x : ∀ i, V i) :
    q M {y} {t} x = M.effect t y x := by
  rw [M.effect_eq_cond hG]
  simpa only [q, union_empty] using
    Adjustment.observe M dc hG hd.symm (by simp) (by simp) hs.symm x

private theorem base_cases {t y : ι} (hty : Disjoint ({t} : Finset ι) {y})
    (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (hc :
      (DSep G A {y} B ∧ t ∉ ancestors G A ∧ DSep (under G {t}) {t} {y} A) ∨
      (DSep G A {y} B ∧ DSep (under G {t}) {t} {y} ∅ ∧ DSep G A {y} {t}) ∨
      (DSep G {t} A (B ∪ {y}) ∧ (DSep G {t} B ∅ ∨ DSep G A B ∅ ∨ DSep G {y} B {t}) ∧
        DSep (under G {t}) {t} {y} ∅) ∨
      (DSep G {t} {y} (A ∪ B) ∧ (DSep G {t} B A ∨ DSep G {y} B ∅) ∧
        t ∉ ancestors G {y})) (x : ∀ i, V i) :
    value M {t} {y} A B x = M.effect t y x := by
  rcases hc with ⟨h, hn, hs⟩ | ⟨h, hs, ha⟩ | ⟨h, halt, hs⟩ | ⟨h, halt, hn⟩
  · rw [value, ratio_adjust M hty htb hya hyb hab dc hG h.symm]
    exact Adjustment.adjust M dc hG hty.symm hya hta hn hs.symm x
  · rw [value, ratio_adjust M hty htb hya hyb hab dc hG h.symm,
      union_comm {t} A, ci M dc hG hya hty.symm hta.symm ha.symm,
      avg_fixed M (by simp) (ignores_q M hya.symm hta.symm)]
    exact direct M dc hG hty hs x
  · rw [case_three M hty hta htb hya hyb hab dc hG h halt]
    exact direct M dc hG hty hs x
  · rw [case_four M hty hta htb hya hyb hab dc hG h halt, M.effect_eq_cond hG]
    exact (Adjustment.unchanged M dc hG hty hn x).symm

/- A second factorization of the same ratio. Moving T to the front
leaves P(b,y|a,t) times the correction P(y|b)/P(y|a,b). -/
omit dc hG in
include hty htb hya hab in
private theorem refactor :
    ratio Y B (kernel M T Y A B) =
      ratio Y B (fun z => q M (B ∪ Y) (A ∪ T) z * q M Y B z / q M Y (A ∪ B) z) := by
  refine ratio_scale (qpos M T A) (ignores_q M htb.symm hab.symm)
    (ignores_q M (disjoint_union_left.mpr ⟨hty.symm, htb.symm⟩)
      (disjoint_union_left.mpr ⟨hya, hab.symm⟩)) ?_
  intro z
  rw [kernel, ← mul_div_assoc, eq_div_iff (qpos M Y (A ∪ B) z).ne',
    ← mul_assoc (q M T A z), union_comm A T, ← q_swap M (B ∪ Y) T A z,
    union_comm B Y, q_chain M Y B A z, union_assoc Y B A, union_comm B A]
  ac_rfl

variable (hlt : Disjoint L T) (hly : Disjoint L Y)
    (hla : Disjoint L A) (hlb : Disjoint L B)

include hty hta htb hya hyb hab hlt hly hla hlb

private theorem remove_A
    (hs : (DSep G T L (A ∪ (B ∪ Y)) ∧ DSep G B L A) ∨
          (DSep G Y L (A ∪ B) ∧ DSep G (B ∪ Y) L (A ∪ T))) :
    value M T Y (L ∪ A) B = value M T Y A B := by
  have hlab := disjoint_union_right.mpr ⟨hla, hlb⟩
  have hlyab := disjoint_union_right.mpr ⟨hly, hlab⟩
  have hr : ratio Y B (kernel M T Y (L ∪ A) B) = ratio Y B (kernel M T Y A B) := by
    rcases hs with ⟨ht, hb⟩ | ⟨hy, hby⟩
    · rw [show A ∪ (B ∪ Y) = Y ∪ (A ∪ B) by ac_rfl] at ht
      have et := ci M dc hG hlt.symm
        (disjoint_union_right.mpr ⟨hty, disjoint_union_right.mpr ⟨hta, htb⟩⟩) hlyab ht
      have eb := ci M dc hG hlb.symm hab.symm hla hb
      congr 1
      funext z
      rw [kernel, kernel, eb, union_assoc L A B, union_left_comm Y L, et]
    · have ey := ci M dc hG hly.symm (disjoint_union_right.mpr ⟨hya, hyb⟩) hlab hy
      have eby := ci M dc hG (disjoint_union_left.mpr ⟨hlb.symm, hly.symm⟩)
        (disjoint_union_left.mpr
          ⟨disjoint_union_right.mpr ⟨hab.symm, htb.symm⟩,
           disjoint_union_right.mpr ⟨hya, hty.symm⟩⟩)
        (disjoint_union_right.mpr ⟨hla, hlt⟩) hby
      rw [refactor M hty htb (disjoint_union_right.mpr ⟨hly.symm, hya⟩)
        (disjoint_union_left.mpr ⟨hlb, hab⟩), refactor M hty htb hya hab,
        union_assoc L A T, union_assoc L A B, ey, eby]
  unfold value
  rw [hr]
  exact avg_drop M hla (ignores_ratio hly hlb (ignores_mul (ignores_q M hlb hla)
    (ignores_mul (ignores_q M hlt hlyab) (ignores_q M hly hlb))))

/- After splitting B into L and B, exchange L with Y. The conditional
weight for L either sums to one against a constant treatment factor,
or has exactly the conditioning set needed for total probability. -/
private theorem remove_B
    (hs : (DSep G Y L B ∧ (DSep G T L (A ∪ (B ∪ Y)) ∨ DSep G Y L (A ∪ B))) ∨
          (DSep G A L B ∧ (DSep G T L (A ∪ (B ∪ Y)) ∨ DSep G A L (B ∪ Y)))) :
    value M T Y A (L ∪ B) = value M T Y A B := by
  let J := Y ∪ (A ∪ B)
  have hlab := disjoint_union_right.mpr ⟨hla, hlb⟩
  have hlj : Disjoint L J := disjoint_union_right.mpr ⟨hly, hlab⟩
  have htj : Disjoint T J :=
    disjoint_union_right.mpr ⟨hty, disjoint_union_right.mpr ⟨hta, htb⟩⟩
  rw [show A ∪ (B ∪ Y) = J by unfold J; ac_rfl] at hs
  have weight : ∃ K, Disjoint L K ∧ (DSep G T L J ∨ K = J) ∧
      ∀ z, q M L (A ∪ B) z * q M Y (L ∪ B) z = q M Y B z * q M L K z := by
    rcases hs with ⟨hy, h⟩ | ⟨ha, h⟩
    · have ey := ci M dc hG hly.symm hyb hlb hy
      rcases h with ht | hy'
      · refine ⟨A ∪ B, hlab, Or.inl ht, fun z => ?_⟩
        rw [ey, mul_comm]
      · have el : q M L J = q M L (A ∪ B) :=
          ci M dc hG hly hlab (disjoint_union_right.mpr ⟨hya, hyb⟩) hy'.symm
        refine ⟨J, hlj, Or.inr rfl, fun z => ?_⟩
        rw [ey, el, mul_comm]
    · have el := ci M dc hG hla hlb hab ha.symm
      have hlyb := disjoint_union_right.mpr ⟨hly, hlb⟩
      rcases h with ht | ha'
      · refine ⟨Y ∪ B, hlyb, Or.inl ht, fun z => ?_⟩
        rw [el, q_swap]
      · rw [union_comm B Y] at ha'
        have el' : q M L J = q M L (Y ∪ B) := by
          unfold J
          rw [union_left_comm]
          exact ci M dc hG hla hlyb (disjoint_union_right.mpr ⟨hya.symm, hab⟩) ha'.symm
        refine ⟨J, hlj, Or.inr rfl, fun z => ?_⟩
        rw [el, q_swap, el']
  obtain ⟨K, hlk, hkt, ew⟩ := weight
  have total : avg M L K (q M T (L ∪ J)) = q M T J := by
    rcases hkt with ht | rfl'
    · rw [ci M dc hG hlt.symm htj hlj ht, avg_fixed M hlk (ignores_q M hlt hlj)]
    · rw [rfl']
      exact avg_total M hlt hlj
  have fac (z : ∀ i, V i) : kernel M T Y A (L ∪ B) z =
      (q M B A z * q M Y B z) * (q M L K z * q M T (L ∪ J) z) := by
    rw [kernel, q_chain M L B A, union_comm B A, union_left_comm A L B,
      union_left_comm Y L, show Y ∪ (A ∪ B) = J from rfl]
    calc
      _ = q M B A z * ((q M L (A ∪ B) z * q M Y (L ∪ B) z) * q M T (L ∪ J) z) := by ac_rfl
      _ = _ := by rw [ew]; ac_rfl
  have hk : block L (kernel M T Y A (L ∪ B)) = kernel M T Y A B := by
    funext x
    rw [funext fac, block_pull (ignores_mul (ignores_q M hlb hla) (ignores_q M hly hlb))]
    change _ * avg M L K (q M T (L ∪ J)) x = _
    rw [total, kernel]
    unfold J
    ac_rfl
  have hr : ratio Y (L ∪ B) (kernel M T Y A (L ∪ B)) = ratio Y B (kernel M T Y A B) := by
    funext x
    unfold ratio
    rw [union_left_comm Y L, block_split hlb, block_split (disjoint_union_right.mpr ⟨hly, hlb⟩), hk]
  rw [value, hr]
  rfl

end

section Bindings

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable (dc : DoCalculusAll) (hG : Acyclic G) (hR : Binding R t y)
include dc hG hR

private theorem base_valid (hc : C.HoldsSets G R) :
    SetFormula.ValidAll G (F.bindSets R) t y := by
  intro card M x
  have ht : R 0 = {t} := hR.treatment
  have hy : R 1 = {y} := hR.outcome
  rw [eval_value, ht, hy]
  have hty := hR.disjoint 0 1 (by decide)
  have hta := hR.disjoint 0 2 (by decide)
  have htb := hR.disjoint 0 3 (by decide)
  have hya := hR.disjoint 1 2 (by decide)
  have hyb := hR.disjoint 1 3 (by decide)
  rw [ht, hy] at hty
  rw [ht] at hta htb
  rw [hy] at hya hyb
  refine base_cases M (dc n card) hG hty hta htb hya hyb (hR.disjoint 2 3 (by decide)) ?_ x
  simpa only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty, ht, hy, mem_singleton, exists_eq_left] using hc

private theorem via_adjust (hw : W_1.HoldsSets G R)
    (hs : H_1 n G (regroup ![[0], [1], [2], []] R)) :
    SetFormula.ValidAll G (F.bindSets R) t y := by
  let S : Fin 4 → Finset (Fin n) := regroup ![[0], [1], [2], []] R
  have e0 : S 0 = R 0 := by simp [S, regroup, roleUnion]
  have e1 : S 1 = R 1 := by simp [S, regroup, roleUnion]
  have e2 : S 2 = R 2 := by simp [S, regroup, roleUnion]
  have e3 : S 3 = ∅ := by simp [S, regroup, roleUnion]
  have sub (i : Fin 4) : S i ⊆ R i := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl <;> simp [e0, e1, e2, e3]
  have hS : Binding S t y :=
    ⟨e0.trans hR.treatment, e1.trans hR.outcome, fun i j h =>
      disjoint_of_subset_left (sub i) (disjoint_of_subset_right (sub j) (hR.disjoint i j h))⟩
  intro card M x
  have e := Adjustment.sufficient dc n G hG S t y hS hs card M x
  rw [Adjustment.eval_average, e0, e1, e2, e3, Adjustment.average_swap,
    Adjustment.average_empty] at e
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  rw [eval_value, value, ratio_adjust M (hR.disjoint 0 1 (by decide))
    (hR.disjoint 0 3 (by decide)) (hR.disjoint 1 2 (by decide))
    (hR.disjoint 1 3 (by decide)) (hR.disjoint 2 3 (by decide)) (dc n card) hG hw]
  exact e

private theorem via_mix (hw : W_2.HoldsSets G R)
    (hs : C_2.pruned D_2 n G (regroup ![[0], [1], [3], [2]] R)) :
    SetFormula.ValidAll G (F.bindSets R) t y := by
  let S : Fin 4 → Finset (Fin n) := regroup ![[0], [1], [3], [2]] R
  let perm : Fin 4 → Fin 4 := ![0,1,3,2]
  have ne : ∀ i j, i ≠ j → perm i ≠ perm j := by unfold perm; decide
  have es (i : Fin 4) : S i = R (perm i) := by
    have hp : ∀ i : Fin 4, (![[0], [1], [3], [2]] : Fin 4 → List (Fin 4)) i = [perm i] :=
      by unfold perm; decide
    simp [S, regroup, hp, roleUnion]
  have hS : Binding S t y := by
    constructor
    · rw [es]; exact hR.treatment
    · rw [es]; exact hR.outcome
    · intro i j h
      rw [es, es]
      exact hR.disjoint _ _ (ne i j h)
  intro card M x
  have e := Mediation.sufficient dc n G hG S t y hS hs card M x
  rw [Mediation.eval_mix, es, es, es, es] at e
  change Mediation.mix M (R 0) (R 1) (R 3) (R 2) x = _ at e
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  have hab := hR.disjoint 2 3 (by decide)
  rw [eval_value, value, ratio_mix M (hR.disjoint 0 1 (by decide))
    (hR.disjoint 0 2 (by decide)) (hR.disjoint 0 3 (by decide))
    (hR.disjoint 1 2 (by decide)) (hR.disjoint 1 3 (by decide)) hab (dc n card) hG hw,
    avg_pair M hab, ← e]
  simp only [Mediation.mix, Mediation.p, Model.doJoint_empty, block, q]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem remove_valid (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (hd : (D i).HoldsSets G (isolateRole R i v))
    (hr : SetFormula.ValidAll G (F.bindSets (remove R i v)) t y) :
    SetFormula.ValidAll G (F.bindSets R) t y := by
  intro card M x
  rw [← hr card M x, eval_value, eval_value]
  let S := remove R i v
  have hS : Binding S t y := Adjustment.binding_remove hR i v
  have hl : ∀ j, Disjoint {v} (S j) := Adjustment.isolated_disjoint hR hv
  have same (j : Fin 4) (h : j ≠ i.succ.succ) : R j = S j :=
    (Function.update_of_ne h _ _).symm
  have restore : R i.succ.succ = {v} ∪ S i.succ.succ := by
    unfold S remove
    rw [Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  rw [same 0 (Adjustment.treatment_ne i), same 1 (Adjustment.outcome_ne i)]
  have hty := hS.disjoint 0 1 (by decide)
  have hta := hS.disjoint 0 2 (by decide)
  have htb := hS.disjoint 0 3 (by decide)
  have hya := hS.disjoint 1 2 (by decide)
  have hyb := hS.disjoint 1 3 (by decide)
  have hab := hS.disjoint 2 3 (by decide)
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · change R 2 = {v} ∪ S 2 at restore
    rw [restore, same 3 (by decide)]
    refine congrFun (remove_A M hty hta htb hya hyb hab (dc n card) hG
      (hl 0) (hl 1) (hl 2) (hl 3) ?_) x
    simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    exact hd
  · change R 3 = {v} ∪ S 3 at restore
    rw [same 2 (by decide), restore]
    refine congrFun (remove_B M hty hta htb hya hyb hab (dc n card) hG
      (hl 0) (hl 1) (hl 2) (hl 3) ?_) x
    simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
    exact hd

end Bindings

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hR hc
  unfold H at hc
  induction hc with
  | base R h =>
    rcases h with h | ⟨hw, hs⟩ | ⟨hw, hs⟩
    · exact base_valid dc hG hR h
    · exact via_adjust dc hG hR hw hs
    · exact via_mix dc hG hR hw hs
  | step R i v hv hd _ ih =>
    exact remove_valid dc hG hR i v hv hd (ih (Adjustment.binding_remove hR i v))

end IdTheory.Discovered.Shape30

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape30.F IdTheory.Discovered.Shape30.H :=
  IdTheory.Discovered.Shape30.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape30.F IdTheory.Discovered.Shape30.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape30.sufficient

#print axioms IdTheory.Discovered.Shape30.sufficient
