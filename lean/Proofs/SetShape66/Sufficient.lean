import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia

namespace IdTheory.Discovered.Shape66

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (P(t | a, b, y) P(y | a)) / ((sum_{y} P(t | a, b, y) P(y | a)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})) (.sum {1} (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})))))))

/-- The criterion: ((({Y} ⊥ {B} | {A} in G) ∧ ((¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {T} in G)))) ∨ (({T} ⊥ {B} | {A, Y} in G) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {A} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {Y} | {} in G) ∨ ({T} ⊥ {A} | {B} in G)))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [3] [2]) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [3] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [2] [0])))) (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [1] []) (.dsep ⟨[], []⟩ [0] [2] [3]))))))

/-- When a variable `C` may be removed, from A: ((({T} ⊥ {C} | {A, B, Y} in G) ∧ ({Y} ⊥ {C} | {A} in G)) ∨ (({B} ⊥ {C} | {A, Y} in G) ∧ ({Y} ⊥ {C} | {A, B, T} in G))); from B: ((({T} ⊥ {C} | {A, B, Y} in G) ∨ (({Y} ⊥ {C} | {A, B, T} in G) ∧ ({Y} ⊥ {C} | {A, B} in G))) ∧ (({A} ⊥ {C} | {B, T} in G) ∨ ({T} ⊥ {C} | {B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3, 1]) (.dsep ⟨[], []⟩ [1] [4] [2])) (.and (.dsep ⟨[], []⟩ [3] [4] [2, 1]) (.dsep ⟨[], []⟩ [1] [4] [2, 3, 0]))), (.and (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3, 1]) (.and (.dsep ⟨[], []⟩ [1] [4] [2, 3, 0]) (.dsep ⟨[], []⟩ [1] [4] [2, 3]))) (.or (.dsep ⟨[], []⟩ [2] [4] [3, 0]) (.dsep ⟨[], []⟩ [0] [4] [3])))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): ({Y} ⊥ {B} | {A} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [3] [2])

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

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a, t): ({T} ⊥ {B} | {A, Y} in G). -/
def W_2 : Crit 4 := (.dsep ⟨[], []⟩ [0] [3] [2, 1])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {B} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({B} ⊥ {Y} | {A, T} in G))). -/
def C_2 : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [3] [])) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [3] [0])) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [0])) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [3] [1] [2, 0]))))))

/-- Its removals: (({Y} ⊥ {C} | {A, T} in G) ∨ ({C} ⊥ {B} | {A, T} in G)); (({T} ⊥ {C} | {B} in G) ∨ ({A} ⊥ {C} | {B, T} in G)). -/
def D_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 0]) (.dsep ⟨[], []⟩ [4] [3] [2, 0])), (.or (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [3, 0]))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a): ({T} ⊥ {Y} | {A, B} in G). -/
def W_3 : Crit 4 := (.dsep ⟨[], []⟩ [0] [1] [2, 3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[under T])) ∨ ((T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ (T ∈ An(B) in G) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]))). -/
def C_3 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [0] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [2] [0] [3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], [0]⟩ [2] [0] []))))))))

/-- Its removals: (({Y} ⊥ {C} | {A} in G) ∨ ({C} ⊥ {T, B} | {A} in G)); (({T} ⊥ {C} | {B} in G) ∨ ({A} ⊥ {C} | {B, T} in G)). -/
def D_3 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2]) (.dsep ⟨[], []⟩ [4] [0, 3] [2])), (.or (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [3, 0]))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [3], []] H_1)
    (GraphCond.or (GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2))
    (GraphCond.viaWhole W_3 ![[0], [1], [2], [3]] (C_3.pruned D_3))))) D
/- SetShape13, with its two nested steps and their removal rules. -/
namespace Adj

private def formula : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.prob 1 {0, 2, 3}))))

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
    (formula.bindSets R).eval M.joint x = average M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [formula, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, biUnion_empty,
    average, off]

include dc hG in
private theorem base_case (hR : Binding (k := 2) R t y) (hc : C_1.HoldsSets G R)
    (x : ∀ i, V i) : (formula.bindSets R).eval M.joint x = M.effect t y x := by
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
    (formula.bindSets R).eval M.joint x = M.effect t y x := by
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
    (formula.bindSets R).eval M.joint x = M.effect t y x := by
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

private theorem sound : Formula.SetSufficient formula H_1 := by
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

end Adj

/- SetShape08 uses the outcome conditional given A and T. -/
namespace Direct

private def formula : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.prob 1 {0, 2}))))

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

private theorem cond_off (p : (∀ j, V j) → ℝ) {U S W : Finset ι}
    {x z : ∀ j, V j} (hz : z ∈ off U x) (hs : Disjoint U S) (hw : Disjoint U W) :
    cond p S W z = cond p S W x :=
  cond_congr p S W (Adj.agree_off hz (disjoint_union_right.mpr ⟨hs, hw⟩))

private theorem sum_normalized (p : (∀ j, V j) → ℝ)
    {U W : Finset ι} (h : Disjoint U W) (x : ∀ j, V j)
    (hp : 0 < marg p W x) :
    ∑ z ∈ off U x, cond p U W z = 1 := by
  unfold cond
  calc
    _ = ∑ z ∈ off U x, marg p (U ∪ W) z / marg p W x := by
      refine sum_congr rfl fun z hz => ?_
      rw [marg_congr p W (Adj.agree_off hz h)]
    _ = 1 := by rw [← Finset.sum_div, Adj.sum_marg_set p h, div_self hp.ne']

/-- Average a conditional over U. Either the conditional ignores U, or
    the weight is the conditional distribution of U given W. -/
private theorem average (M : Model G V) {U Y H W : Finset ι}
    (hy : Disjoint U Y) (hh : Disjoint U H) (hw : Disjoint U W)
    (h : (∀ z, cond M.joint Y (U ∪ W) z = cond M.joint Y W z) ∨
         (∀ z, cond M.joint U H z = cond M.joint U W z)) (x : ∀ j, V j) :
    ∑ z ∈ off U x, cond M.joint U H z * cond M.joint Y (U ∪ W) z =
      cond M.joint Y W x := by
  rcases h with h | h
  · calc
      _ = ∑ z ∈ off U x, cond M.joint U H z * cond M.joint Y W x := by
        refine sum_congr rfl fun z hz => ?_
        rw [h z, cond_off M.joint hz hy hw]
      _ = _ := by
        rw [← Finset.sum_mul, sum_normalized _ hh x (Adj.joint_pos M _ _), one_mul]
  · simp only [h]
    exact Adj.total_set _ hy hw x fun _ _ => Adj.joint_pos M _ _

private theorem markov (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    {Y U W : Finset ι} (hyu : Disjoint Y U) (hyw : Disjoint Y W)
    (huw : Disjoint U W) (h : DSep G Y U W) (z : ∀ j, V j) :
    cond M.joint Y (U ∪ W) z = cond M.joint Y W z := by
  simpa only [M.doJoint_empty] using dc.rule1 G hg M ∅ Y U W z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hyu hyw huw (by simpa using h)

private structure Apart (T Y A B : Finset ι) : Prop where
  ty : Disjoint T Y
  ta : Disjoint T A
  tb : Disjoint T B
  ya : Disjoint Y A
  yb : Disjoint Y B
  ab : Disjoint A B

private noncomputable def value (p : (∀ j, V j) → ℝ) (T Y A B : Finset ι)
    (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x,
    cond p A (B ∪ T) z * (cond p B ∅ z * cond p Y (A ∪ T) z)

/-- Split U out of A and sum over it first. -/
private theorem dropA (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    {T Y A B U : Finset ι} (d : Apart T Y A B)
    (ut : Disjoint U T) (uy : Disjoint U Y) (ua : Disjoint U A) (ub : Disjoint U B)
    (h : DSep G Y U (A ∪ T) ∨ DSep G U B (A ∪ T)) (x : ∀ j, V j) :
    value M.joint T Y (U ∪ A) B x = value M.joint T Y A B x := by
  have uw := disjoint_union_right.mpr ⟨ua, ut⟩
  have uh := disjoint_union_right.mpr ⟨ua, disjoint_union_right.mpr ⟨ub, ut⟩⟩
  have hm : ∀ z, ∑ w ∈ off U z, cond M.joint U (A ∪ (B ∪ T)) w *
      cond M.joint Y (U ∪ (A ∪ T)) w = cond M.joint Y (A ∪ T) z := by
    apply average M uy uh uw
    rcases h with h | h
    · exact Or.inl (markov dc hg M uy.symm
        (disjoint_union_right.mpr ⟨d.ya, d.ty.symm⟩) uw h)
    · right
      rw [Finset.union_left_comm A B]
      exact markov dc hg M ub uw (disjoint_union_right.mpr ⟨d.ab.symm, d.tb.symm⟩) h
  unfold value
  rw [Finset.union_assoc U A B, Adj.split_sum (disjoint_union_right.mpr ⟨ua, ub⟩)]
  refine sum_congr rfl fun z _ => ?_
  rw [← hm z, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [Adj.chain M.joint U A _ w (Adj.joint_pos M _ _), Finset.union_assoc U A T,
    cond_off M.joint hw ua (disjoint_union_right.mpr ⟨ub, ut⟩),
    cond_off M.joint hw ub (disjoint_empty_right U)]
  ring

/-- Split U out of B and sum over it first. -/
private theorem dropB (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    {T Y A B U : Finset ι} (d : Apart T Y A B)
    (ut : Disjoint U T) (uy : Disjoint U Y) (ua : Disjoint U A) (ub : Disjoint U B)
    (h : DSep G T U B ∨ DSep G A U (B ∪ T)) (x : ∀ j, V j) :
    value M.joint T Y A (U ∪ B) x = value M.joint T Y A B x := by
  have uw := disjoint_union_right.mpr ⟨ub, ut⟩
  have hm : ∀ z, ∑ w ∈ off U z, cond M.joint U B w *
      cond M.joint A (U ∪ (B ∪ T)) w = cond M.joint A (B ∪ T) z := by
    apply average M ua ub uw
    rcases h with h | h
    · right
      rw [Finset.union_comm B T]
      exact fun z => (markov dc hg M ut ub d.tb h.symm z).symm
    · exact Or.inl (markov dc hg M ua.symm
        (disjoint_union_right.mpr ⟨d.ab, d.ta.symm⟩) uw h)
  unfold value
  rw [Finset.union_left_comm A U B, Adj.split_sum (disjoint_union_right.mpr ⟨ua, ub⟩)]
  refine sum_congr rfl fun z _ => ?_
  rw [← hm z, Finset.sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [Adj.chain M.joint U B ∅ w (Adj.joint_pos M _ _), Finset.union_empty B,
    Finset.union_assoc U B T, cond_off M.joint hw ub (disjoint_empty_right U),
    cond_off M.joint hw uy (disjoint_union_right.mpr ⟨ua, ut⟩)]
  ring

private theorem cond_none (M : Model G V) (W : Finset ι) (z : ∀ j, V j) :
    cond M.joint ∅ W z = 1 := by
  rw [cond, Finset.empty_union, div_self (Adj.joint_pos M _ _).ne']

/-- In the first two cases of C_2, the whole block B can be removed.
    In the third case the whole block A can be removed. -/
private theorem observational (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    {T Y A B : Finset ι} (d : Apart T Y A B)
    (h : DSep G T B ∅ ∨ DSep G A B T ∨ DSep G A Y T) (x : ∀ j, V j) :
    value M.joint T Y A B x = cond M.joint Y T x := by
  rcases or_assoc.mpr h with hb | ha
  · have d' : Apart T Y A ∅ := ⟨d.ty, d.ta, by simp, d.ya, by simp, by simp⟩
    have e := dropB dc hg M d' d.tb.symm d.yb.symm d.ab.symm (disjoint_empty_right B)
      (by simpa only [Finset.empty_union] using hb) x
    rw [Finset.union_empty] at e
    rw [e]
    simp only [value, Finset.union_empty, Finset.empty_union, cond_none, one_mul]
    exact Adj.total_set _ d.ya.symm d.ta.symm x fun _ _ => Adj.joint_pos M _ _
  · have d' : Apart T Y ∅ B := ⟨d.ty, by simp, d.tb, by simp, d.yb, by simp⟩
    have e := dropA dc hg M d' d.ta.symm d.ya.symm (disjoint_empty_right A) d.ab
      (Or.inl (by simpa only [Finset.empty_union] using ha.symm)) x
    rw [Finset.union_empty] at e
    rw [e]
    simp only [value, Finset.empty_union, cond_none, one_mul]
    calc
      _ = ∑ z ∈ off B x, cond M.joint B ∅ z * cond M.joint Y T x := by
        refine sum_congr rfl fun z hz => ?_
        rw [cond_off M.joint hz d.yb.symm d.tb.symm]
      _ = _ := by
        rw [← Finset.sum_mul, sum_normalized _ (disjoint_empty_right B) x
          (Adj.joint_pos M _ _), one_mul]

private theorem exchange (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    {T Y W : Finset ι} (ty : Disjoint T Y) (tw : Disjoint T W) (yw : Disjoint Y W)
    (h : DSep (under G T) T Y W) (z : ∀ j, V j) :
    cond M.joint Y (W ∪ T) z = cond (M.doJoint T z) Y W z := by
  rw [Finset.union_comm W T]
  simpa only [M.doJoint_empty, Finset.empty_union] using
    dc.rule2 G hg M ∅ Y T W z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) ty.symm yw tw (by simpa using h.symm)

/-- In the last case, summing over A produces the adjustment formula
    for B. Rules 2 and 3 turn both factors into interventional ones. -/
private theorem adjusted (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    {t : ι} {Y A B : Finset ι} (d : Apart {t} Y A B) (hn : t ∉ ancestors G B)
    (h : DSep (under G {t}) {t} Y B) (hs : DSep G B Y (A ∪ {t})) (x : ∀ j, V j) :
    value M.joint {t} Y A B x = cond (M.doJoint {t} x) Y ∅ x := by
  have hb := Adj.unchanged M dc hg d.tb hn
  have hy (w : ∀ j, V j) :
      cond M.joint Y (A ∪ (B ∪ {t})) w = cond M.joint Y (A ∪ {t}) w := by
    rw [Finset.union_left_comm A B]
    exact markov dc hg M d.yb (disjoint_union_right.mpr ⟨d.ya, d.ty.symm⟩)
      (disjoint_union_right.mpr ⟨d.ab.symm, d.tb.symm⟩) hs.symm w
  have hdo (z : ∀ j, V j) (hz : z ∈ off B x) : M.doJoint {t} z = M.doJoint {t} x :=
    M.doJoint_congr _ (Adj.agree_off hz d.tb.symm)
  have hp (z : ∀ j, V j) (hz : z ∈ off B x) :
      0 < marg (M.doJoint {t} x) (B ∪ ∅) z := by
    rw [← hdo z hz]
    exact M.marg_doJoint_pos _ _ _
  unfold value
  rw [Adj.split_sum d.ab, ← Adj.total_set _ d.yb.symm (disjoint_empty_right B) x hp]
  refine sum_congr rfl fun z hz => ?_
  rw [← hdo z hz, hb z, Finset.union_empty,
    ← exchange dc hg M d.ty d.tb d.yb h z,
    ← Adj.total_set M.joint d.ya.symm (disjoint_union_right.mpr ⟨d.ab, d.ta.symm⟩)
      z (fun _ _ => Adj.joint_pos M _ _), Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [hy w, cond_off M.joint hw d.ab (disjoint_empty_right A)]
  ring

end

section
variable {n : ℕ} {G : Graph (Fin n)}
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem eval_bound (R : Fin 4 → Finset (Fin n)) (p : (∀ j, V j) → ℝ)
    (x : ∀ j, V j) :
    (formula.bindSets R).eval p x = value p (R 0) (R 1) (R 2) (R 3) x := by
  simp only [formula, Formula.bindSets, biUnion_insert, singleton_biUnion,
    biUnion_empty, SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob,
    value, off, Finset.union_comm (R 0) (R 3), Finset.union_comm (R 0) (R 2)]

private theorem apart_of_binding (hr : Binding R t y) :
    Apart (R 0) (R 1) (R 2) (R 3) :=
  ⟨hr.disjoint 0 1 (by decide), hr.disjoint 0 2 (by decide),
   hr.disjoint 0 3 (by decide), hr.disjoint 1 2 (by decide),
   hr.disjoint 1 3 (by decide), hr.disjoint 2 3 (by decide)⟩

private theorem base_case (dc : DoCalculus (Fin n) V) (hg : Acyclic G)
    (hr : Binding R t y) (hc : C_2.HoldsSets G R) (M : Model G V) (x : ∀ j, V j) :
    (formula.bindSets R).eval M.joint x = M.effect t y x := by
  have d := apart_of_binding hr
  rw [hr.treatment, hr.outcome] at d
  rw [eval_bound, hr.treatment, hr.outcome, M.effect_eq_cond hg]
  simp only [C_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, Finset.union_empty,
    bar_empty, under_empty, hr.treatment, hr.outcome, Finset.mem_singleton,
    exists_eq_left] at hc
  have simple (h : DSep (under G {t}) {t} {y} ∅)
      (hs : DSep G {t} (R 3) ∅ ∨ DSep G (R 2) (R 3) {t} ∨ DSep G (R 2) {y} {t}) :
      value M.joint {t} {y} (R 2) (R 3) x = cond (M.doJoint {t} x) {y} ∅ x := by
    rw [observational dc hg M d hs]
    simpa only [Finset.empty_union] using
      exchange dc hg M d.ty (by simp) (by simp) h x
  rcases hc with ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨h, hs⟩ | ⟨hn, h, hs⟩
  · exact simple h (.inl hs)
  · exact simple h (.inr (.inl hs))
  · exact simple h (.inr (.inr hs))
  · exact adjusted dc hg M d hn h hs x

private theorem remove_value (dc : DoCalculus (Fin n) V) (hg : Acyclic G)
    (hr : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D_2 i).HoldsSets G (isolateRole R i v)) (M : Model G V) (x : ∀ j, V j) :
    (formula.bindSets R).eval M.joint x = (formula.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_bound, eval_bound]
  have d := apart_of_binding hr
  have dr := apart_of_binding (Adj.binding_remove hr i v)
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · have sub : {v} ⊆ R 2 := singleton_subset_iff.mpr hv
    change Apart (R 0) (R 1) (R 2 \ {v}) (R 3) at dr
    simp [D_2, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
    have e := dropA dc hg M dr (disjoint_of_subset_left sub d.ta.symm)
      (disjoint_of_subset_left sub d.ya.symm) disjoint_sdiff
      (disjoint_of_subset_left sub d.ab) hd x
    rw [Finset.union_sdiff_of_subset sub] at e
    exact e
  · have sub : {v} ⊆ R 3 := singleton_subset_iff.mpr hv
    change Apart (R 0) (R 1) (R 2) (R 3 \ {v}) at dr
    simp [D_2, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
    have e := dropB dc hg M dr (disjoint_of_subset_left sub d.tb.symm)
      (disjoint_of_subset_left sub d.yb.symm) (disjoint_of_subset_left sub d.ab.symm)
      disjoint_sdiff hd x
    rw [Finset.union_sdiff_of_subset sub] at e
    exact e

end

private theorem sound : Formula.SetSufficient formula (C_2.pruned D_2) := by
  intro dc n G hg R t y hr hc card M x
  change Crit.Pruned C_2 D_2 G R at hc
  induction hc with
  | base R h =>
    exact base_case (dc n card) hg hr h M x
  | step R i v hv hd _ ih =>
    rw [remove_value (dc n card) hg hr i v hv hd M x]
    exact ih (Adj.binding_remove hr i v)

end Direct

/- SetShape06 uses the outcome conditional given A. -/
namespace Mediated

private def formula : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.prob 1 {2}))))

section GraphLemmas

variable {ι : Type*}

private theorem iterate_subset {f g : Finset ι → Finset ι}
    (h : ∀ ⦃U W⦄, U ⊆ W → f U ⊆ g W)
    {U W : Finset ι} (hUW : U ⊆ W) (k : ℕ) :
    f^[k] U ⊆ g^[k] W := by
  induction k with
  | zero => exact hUW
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

variable (M : Model G V)

/-- Conditional of a block under an intervention at the current assignment. -/
private def p (X U W : Finset ι) (z : ∀ j, V j) : ℝ :=
  cond (M.doJoint X z) U W z

private theorem p_off {X U W S : Finset ι} {x z : ∀ j, V j}
    (hz : z ∈ off S x) (hX : Disjoint S X) (hU : Disjoint S U) (hW : Disjoint S W) :
    p M X U W z = p M X U W x := by
  unfold p
  rw [M.doJoint_congr X (Adj.agree_off hz hX)]
  exact cond_congr _ _ _ (Adj.agree_off hz (disjoint_union_right.mpr ⟨hU, hW⟩))

private theorem p_chain (X U S W : Finset ι) (z : ∀ j, V j) :
    p M X (U ∪ S) W z = p M X S W z * p M X U (S ∪ W) z := by
  unfold p cond
  rw [union_assoc, div_mul_div_comm, mul_comm (marg _ W z),
    mul_div_mul_left _ _ (M.marg_doJoint_pos X (S ∪ W) z).ne']

private theorem p_sum {S X U W : Finset ι} (hX : Disjoint S X)
    (hU : Disjoint S U) (hW : Disjoint S W) (x : ∀ j, V j) :
    ∑ z ∈ off S x, p M X (S ∪ U) W z = p M X U W x := by
  unfold p cond
  rw [union_assoc, ← Adj.sum_marg_set (M.doJoint X x)
    (disjoint_union_right.mpr ⟨hU, hW⟩) x, Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [M.doJoint_congr X (Adj.agree_off hz hX), marg_congr _ W (Adj.agree_off hz hW)]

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
  simpa only [p, M.doJoint_empty] using Adj.unchanged M dc hG hu.symm ht x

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
    (formula.bindSets R).eval M.joint x = mix M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [formula, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, mix, p,
    M.doJoint_empty, off]

end

section Bindings
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem base_valid (dc : DoCalculusAll) (hG : Acyclic G)
    (hR : Binding R t y) (hc : C_3.HoldsSets G R) :
    SetFormula.ValidAll G (formula.bindSets R) t y := by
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
  simpa only [C_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty, ht, hy, mem_singleton, exists_eq_left] using hc

private theorem fixed_roles : ∀ i : Fin 2, 0 ≠ i.succ.succ ∧ 1 ≠ i.succ.succ := by
  decide

private theorem remove_valid (dc : DoCalculusAll) (hG : Acyclic G)
    (hR : Binding R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (hd : (D_3 i).HoldsSets G (isolateRole R i v))
    (hr : SetFormula.ValidAll G (formula.bindSets (remove R i v)) t y) :
    SetFormula.ValidAll G (formula.bindSets R) t y := by
  intro card M x
  rw [← hr card M x, eval_mix, eval_mix]
  have hS := Adj.binding_remove hR i v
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
    simpa [D_3, Crit.HoldsSets, Mut.graphSets, roleUnion, h0, h1, h2, h3, h4] using hd
  · change R 3 = {v} ∪ remove R 1 v 3 at restore
    rw [same 2 (by decide), restore]
    apply pruneB M (dc n card) hG (hl 0) (hl 1) (hl 2) (hl 3)
      (hS.disjoint 2 0 (by decide)) (hS.disjoint 3 0 (by decide))
      (hS.disjoint 2 3 (by decide)) _ x
    simpa [D_3, Crit.HoldsSets, Mut.graphSets, roleUnion, h0, h1, h2, h3, h4] using hd

end Bindings

private theorem sound : Formula.SetSufficient formula (C_3.pruned D_3) := by
  intro dc n G hG R t y hR hc
  change Crit.Pruned C_3 D_3 G R at hc
  induction hc with
  | base R h => exact base_valid dc hG hR h
  | step R i v hv hd _ ih =>
    exact remove_valid dc hG hR i v hv hd (ih (Adj.binding_remove hR i v))

end Mediated

/- Normalization over the outcome. All functions here take full assignments.
The sum in the denominator also respects agreement outside the removed block. -/
noncomputable section

open Direct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B U K : Finset ι}

private def normY (Y : Finset ι) (f : (∀ j, V j) → ℝ) (x : ∀ j, V j) : ℝ :=
  f x / ∑ z ∈ off Y x, f z

private def ratio (T Y A B : Finset ι) : (∀ j, V j) → ℝ :=
  normY Y fun z =>
    cond M.joint T (Y ∪ (A ∪ B)) z * cond M.joint Y A z

private def estimate (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A (B ∪ T) z *
    (cond M.joint B ∅ z * ratio M T Y A B z)

private theorem eval_estimate (R : Fin 4 → Finset ι) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = estimate M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_div, SetFormula.eval_prob,
    estimate, ratio, normY, off, union_comm (R 0) (R 3)]

private theorem sum_off_congr (Y : Finset ι) (f : (∀ j, V j) → ℝ)
    (hf : ∀ x z, z ∈ off U x → f z = f x) {x z : ∀ j, V j} (hz : z ∈ off U x) :
    ∑ w ∈ off Y z, f w = ∑ w ∈ off Y x, f w := by
  induction Y using Finset.induction_on generalizing f with
  | empty => simpa only [off_empty, sum_singleton] using hf x z hz
  | @insert i Y hi ih =>
    rw [sum_off_insert hi, sum_off_insert hi]
    apply ih
    intro a b hb
    refine sum_congr rfl fun u _ => hf _ _ ?_
    apply mem_filter.mpr
    refine ⟨mem_univ _, fun j hj => ?_⟩
    by_cases he : j = i
    · subst j
      simp
    · rw [Function.update_of_ne he, Function.update_of_ne he]
      exact (mem_filter.mp hb).2 j hj

private theorem ratio_off (ut : Disjoint U T) (uy : Disjoint U Y)
    (ua : Disjoint U A) (ub : Disjoint U B) {x z : ∀ j, V j} (hz : z ∈ off U x) :
    ratio M T Y A B z = ratio M T Y A B x := by
  let f := fun w => cond M.joint T (Y ∪ (A ∪ B)) w * cond M.joint Y A w
  have hf (a b : ∀ j, V j) (hb : b ∈ off U a) : f b = f a := by
    unfold f
    rw [cond_off _ hb ut (disjoint_union_right.mpr
      ⟨uy, disjoint_union_right.mpr ⟨ua, ub⟩⟩), cond_off _ hb uy ua]
  exact congrArg₂ (· / ·) (hf x z hz) (sum_off_congr Y f hf hz)

private theorem cond_ne (U K : Finset ι) (x : ∀ j, V j) :
    cond M.joint U K x ≠ 0 :=
  div_ne_zero (Adj.joint_pos M _ _).ne' (Adj.joint_pos M _ _).ne'

/-- A positive conditional that does not read Y cancels in normalization. -/
private theorem norm_scale (hu : Disjoint Y U) (hk : Disjoint Y K)
    (f g : (∀ j, V j) → ℝ)
    (h : ∀ z, f z = cond M.joint U K z * g z) :
    normY Y f = normY Y g := by
  funext x
  have den : ∑ z ∈ off Y x, f z = cond M.joint U K x * ∑ z ∈ off Y x, g z := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun z hz => by rw [h, cond_off _ hz hu hk]
  rw [normY, normY, den, h, mul_div_mul_left _ _ (cond_ne M _ _ _)]

private theorem norm_cond (hk : Disjoint Y K) :
    normY Y (cond M.joint Y K) = cond M.joint Y K := by
  funext x
  rw [normY, Adj.normalized M hk, div_one]

private theorem swap_cond (T Y K : Finset ι) (z : ∀ j, V j) :
    cond M.joint T (Y ∪ K) z * cond M.joint Y K z =
      cond M.joint T K z * cond M.joint Y (T ∪ K) z := by
  rw [mul_comm, ← Adj.chain _ T Y K z (Adj.joint_pos M _ _),
    ← Adj.chain _ Y T K z (Adj.joint_pos M _ _), union_comm T Y]

/-- Expose the two conditionals of Y which can ignore part of B. -/
private theorem ratio_by_outcome (yt : Disjoint Y T) (ya : Disjoint Y A)
    (yb : Disjoint Y B) :
    ratio M T Y A B = normY Y (fun z => cond M.joint Y (T ∪ (A ∪ B)) z *
      (cond M.joint Y A z / cond M.joint Y (A ∪ B) z)) := by
  apply norm_scale M yt (disjoint_union_right.mpr ⟨ya, yb⟩)
  intro z
  rw [← mul_assoc, ← swap_cond, mul_assoc, mul_comm (cond M.joint Y (A ∪ B) z),
    div_mul_cancel₀ _ (cond_ne M _ _ _)]

/-- Bayes' rule exposes the two conditionals which can ignore part of A. -/
private theorem ratio_by_block (yt : Disjoint Y T) (ya : Disjoint Y A)
    (yb : Disjoint Y B) :
    ratio M T Y A B = normY Y (fun z => cond M.joint Y (T ∪ (A ∪ B)) z /
      cond M.joint B (Y ∪ A) z) := by
  rw [ratio_by_outcome M yt ya yb]
  apply norm_scale M yb ya
  intro z
  have e : cond M.joint Y A z / cond M.joint Y (A ∪ B) z =
      cond M.joint B A z / cond M.joint B (Y ∪ A) z := by
    rw [div_eq_div_iff (cond_ne M _ _ _) (cond_ne M _ _ _), mul_comm, union_comm A B]
    exact swap_cond M B Y A z
  rw [e, ← mul_div_assoc, ← mul_div_assoc, mul_comm _ (cond M.joint B A z)]

variable (dc : DoCalculus ι V) (hg : Acyclic G)

section Removal
include dc hg

/-- Drop U from a conditional with three conditioning blocks. -/
private theorem ignore_part {X L : Finset ι}
    (ux : Disjoint U X) (ul : Disjoint U L) (ua : Disjoint U A) (ub : Disjoint U B)
    (xl : Disjoint X L) (xa : Disjoint X A) (xb : Disjoint X B)
    (h : DSep G X U (A ∪ (B ∪ L))) :
    cond M.joint X (L ∪ (U ∪ (A ∪ B))) = cond M.joint X (L ∪ (A ∪ B)) := by
  rw [union_left_comm L U, show L ∪ (A ∪ B) = A ∪ (B ∪ L) by ac_rfl]
  exact funext (markov dc hg M ux.symm
    (disjoint_union_right.mpr ⟨xa, disjoint_union_right.mpr ⟨xb, xl⟩⟩)
    (disjoint_union_right.mpr ⟨ua, disjoint_union_right.mpr ⟨ub, ul⟩⟩) h)

private theorem ratio_dropA (d : Apart T Y A B)
    (ut : Disjoint U T) (uy : Disjoint U Y) (ua : Disjoint U A) (ub : Disjoint U B)
    (h : (DSep G T U (A ∪ (B ∪ Y)) ∧ DSep G Y U A) ∨
         (DSep G B U (A ∪ Y) ∧ DSep G Y U (A ∪ (B ∪ T)))) :
    ratio M T Y (U ∪ A) B = ratio M T Y A B := by
  rcases h with ⟨ht, hy⟩ | ⟨hb, hy⟩
  · simp only [ratio, union_assoc U A B,
      ignore_part M dc hg ut uy ua ub d.ty d.ta d.tb ht,
      markov dc hg M uy.symm d.ya ua hy]
  · have e : cond M.joint B (Y ∪ (U ∪ A)) = cond M.joint B (Y ∪ A) := by
      rw [union_left_comm Y U A, union_comm Y A]
      exact funext (markov dc hg M ub.symm
        (disjoint_union_right.mpr ⟨d.ab.symm, d.yb.symm⟩)
        (disjoint_union_right.mpr ⟨ua, uy⟩) hb)
    rw [ratio_by_block M d.ty.symm (disjoint_union_right.mpr ⟨uy.symm, d.ya⟩) d.yb,
      ratio_by_block M d.ty.symm d.ya d.yb, union_assoc U A B, e,
      ignore_part M dc hg uy ut ua ub d.ty.symm d.ya d.yb hy]

private theorem ratio_dropB (d : Apart T Y A B)
    (ut : Disjoint U T) (uy : Disjoint U Y) (ua : Disjoint U A) (ub : Disjoint U B)
    (h : DSep G T U (A ∪ (B ∪ Y)) ∨
         (DSep G Y U (A ∪ (B ∪ T)) ∧ DSep G Y U (A ∪ B))) :
    ratio M T Y A (U ∪ B) = ratio M T Y A B := by
  rcases h with ht | ⟨hy, hy'⟩
  · simp only [ratio, union_left_comm A U B, ignore_part M dc hg ut uy ua ub d.ty d.ta d.tb ht]
  · rw [ratio_by_outcome M d.ty.symm d.ya (disjoint_union_right.mpr ⟨uy.symm, d.yb⟩),
      ratio_by_outcome M d.ty.symm d.ya d.yb, union_left_comm A U B,
      ignore_part M dc hg uy ut ua ub d.ty.symm d.ya d.yb hy]
    simp only [markov dc hg M uy.symm (disjoint_union_right.mpr ⟨d.ya, d.yb⟩)
      (disjoint_union_right.mpr ⟨ua, ub⟩) hy']

/-- After simplifying the ratio the conditional weight of U sums to one. -/
private theorem removeA (d : Apart T Y A B)
    (ut : Disjoint U T) (uy : Disjoint U Y) (ua : Disjoint U A) (ub : Disjoint U B)
    (h : (DSep G T U (A ∪ (B ∪ Y)) ∧ DSep G Y U A) ∨
         (DSep G B U (A ∪ Y) ∧ DSep G Y U (A ∪ (B ∪ T)))) (x : ∀ j, V j) :
    estimate M T Y (U ∪ A) B x = estimate M T Y A B x := by
  have uw := disjoint_union_right.mpr ⟨ub, ut⟩
  have uh := disjoint_union_right.mpr ⟨ua, uw⟩
  unfold estimate
  rw [ratio_dropA M dc hg d ut uy ua ub h, union_assoc U A B,
    Adj.split_sum (disjoint_union_right.mpr ⟨ua, ub⟩)]
  refine sum_congr rfl fun z _ => ?_
  rw [← one_mul (cond M.joint A (B ∪ T) z * _), ← Adj.normalized M uh z, Finset.sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [Adj.chain M.joint U A _ w (Adj.joint_pos M _ _), cond_off _ hw ua uw,
    cond_off _ hw ub (disjoint_empty_right U), ratio_off M ut uy ua ub hw]
  ac_rfl

/-- After simplifying the ratio we can average A's conditional over U. -/
private theorem removeB (d : Apart T Y A B)
    (ut : Disjoint U T) (uy : Disjoint U Y) (ua : Disjoint U A) (ub : Disjoint U B)
    (h : (DSep G T U (A ∪ (B ∪ Y)) ∨
         (DSep G Y U (A ∪ (B ∪ T)) ∧ DSep G Y U (A ∪ B))) ∧
         (DSep G A U (B ∪ T) ∨ DSep G T U B)) (x : ∀ j, V j) :
    estimate M T Y A (U ∪ B) x = estimate M T Y A B x := by
  have uw := disjoint_union_right.mpr ⟨ub, ut⟩
  have hm : ∀ z, ∑ w ∈ off U z, cond M.joint U B w *
      cond M.joint A (U ∪ (B ∪ T)) w = cond M.joint A (B ∪ T) z := by
    apply Direct.average M ua ub uw
    rcases h.2 with ha | ht
    · exact Or.inl (markov dc hg M ua.symm
        (disjoint_union_right.mpr ⟨d.ab, d.ta.symm⟩) uw ha)
    · right
      rw [union_comm B T]
      exact fun z => (markov dc hg M ut ub d.tb ht.symm z).symm
  unfold estimate
  rw [ratio_dropB M dc hg d ut uy ua ub h.1, union_left_comm A U B,
    Adj.split_sum (disjoint_union_right.mpr ⟨ua, ub⟩)]
  refine sum_congr rfl fun z _ => ?_
  rw [← hm z, Finset.sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [Adj.chain M.joint U B ∅ w (Adj.joint_pos M _ _), union_empty B,
    union_assoc U B T, cond_off _ hw ub (disjoint_empty_right U),
    ratio_off M ut uy ua ub hw]
  ac_rfl

end Removal
end

/- The three equalities between formulas, independent of which criterion
will be used to identify the simpler formula. -/
section Steps
open Direct
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (dc : DoCalculus ι V) (hg : Acyclic G)
variable {T Y A B : Finset ι}
include dc hg

/-- The first independence gives the actual posterior of Y given T, A, B.
Summing out A leaves adjustment for B alone. -/
private theorem reduce_first (d : Apart T Y A B) (h : DSep G Y B A) (x : ∀ j, V j) :
    estimate M T Y A B x = Adj.average M T Y B ∅ x := by
  have yab := disjoint_union_right.mpr ⟨d.ya, d.yb⟩
  have post : ratio M T Y A B = cond M.joint Y (T ∪ (A ∪ B)) := by
    refine Eq.trans ?_ (norm_cond M (disjoint_union_right.mpr ⟨d.ty.symm, yab⟩))
    apply norm_scale M d.ty.symm yab
    intro z
    have e : cond M.joint Y (A ∪ B) z = cond M.joint Y A z := by
      rw [union_comm]
      exact markov dc hg M d.yb d.ya d.ab.symm h z
    rw [← e, swap_cond]
  unfold estimate
  rw [post, Adj.average_swap, Adj.average_empty, Adj.split_sum d.ab]
  refine sum_congr rfl fun z _ => ?_
  rw [union_comm T B, ← Adj.total_set M.joint d.ya.symm
    (disjoint_union_right.mpr ⟨d.ab, d.ta.symm⟩) z (fun _ _ => Adj.joint_pos M _ _),
    Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [cond_off _ hw d.ab (disjoint_empty_right A),
    show T ∪ (A ∪ B) = A ∪ (B ∪ T) by ac_rfl, mul_left_comm]

private theorem reduce_second (d : Apart T Y A B) (h : DSep G T B (A ∪ Y))
    (x : ∀ j, V j) :
    estimate M T Y A B x = value M.joint T Y A B x := by
  have post : ratio M T Y A B = cond M.joint Y (T ∪ A) := by
    refine Eq.trans ?_ (norm_cond M (disjoint_union_right.mpr ⟨d.ty.symm, d.ya⟩))
    apply norm_scale M d.ty.symm d.ya
    intro z
    rw [union_comm A Y] at h
    rw [union_comm A B, union_left_comm Y B,
      markov dc hg M d.tb (disjoint_union_right.mpr ⟨d.ty, d.ta⟩)
        (disjoint_union_right.mpr ⟨d.yb.symm, d.ab.symm⟩) h, swap_cond]
  unfold estimate value
  rw [post, union_comm T A]

private theorem reduce_third (d : Apart T Y A B) (h : DSep G T Y (A ∪ B))
    (x : ∀ j, V j) :
    estimate M T Y A B x = Mediated.mix M T Y A B x := by
  have yab := disjoint_union_right.mpr ⟨d.ya, d.yb⟩
  have post : ratio M T Y A B = cond M.joint Y A := by
    refine Eq.trans ?_ (norm_cond M d.ya)
    apply norm_scale M d.ty.symm yab
    intro z
    rw [markov dc hg M d.ty (disjoint_union_right.mpr ⟨d.ta, d.tb⟩) yab h]
  simp only [estimate, post, Mediated.mix, Mediated.p, M.doJoint_empty, union_comm B T]

end Steps

section Bindings
open Direct
variable {n : ℕ} {G : Graph (Fin n)}
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem remove_value (dc : DoCalculus (Fin n) V) (hg : Acyclic G)
    (hr : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_estimate, eval_estimate]
  have d := apart_of_binding hr
  have dr := apart_of_binding (Adj.binding_remove hr i v)
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · have sub : {v} ⊆ R 2 := singleton_subset_iff.mpr hv
    change Apart (R 0) (R 1) (R 2 \ {v}) (R 3) at dr
    simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
    have e := removeA M dc hg dr (disjoint_of_subset_left sub d.ta.symm)
      (disjoint_of_subset_left sub d.ya.symm) disjoint_sdiff
      (disjoint_of_subset_left sub d.ab) hd x
    rw [Finset.union_sdiff_of_subset sub] at e
    exact e
  · have sub : {v} ⊆ R 3 := singleton_subset_iff.mpr hv
    change Apart (R 0) (R 1) (R 2) (R 3 \ {v}) at dr
    simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
    have e := removeB M dc hg dr (disjoint_of_subset_left sub d.tb.symm)
      (disjoint_of_subset_left sub d.yb.symm) (disjoint_of_subset_left sub d.ab.symm)
      disjoint_sdiff hd x
    rw [Finset.union_sdiff_of_subset sub] at e
    exact e

private def reduced (R : Fin 4 → Finset (Fin n)) : Fin 4 → Finset (Fin n) :=
  ![R 0, R 1, R 3, ∅]

private theorem four (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

private theorem regroup_first (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [3], []] R = reduced R := by
  funext i
  rcases four i with rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion, reduced]

private theorem binding_first (hr : Binding R t y) : Binding (reduced R) t y := by
  let f : Fin 4 → Fin 4 := ![0, 1, 3, 2]
  have inj : ∀ i j, i ≠ j → f i ≠ f j := by unfold f; decide
  have sub (i : Fin 4) : reduced R i ⊆ R (f i) := by
    rcases four i with rfl | rfl | rfl | rfl <;> simp [f, reduced]
  exact ⟨hr.treatment, hr.outcome,
    fun i j h => (hr.disjoint _ _ (inj i j h)).mono (sub i) (sub j)⟩

private theorem sep_empty (G : Graph (Fin n)) (X Z : Finset (Fin n)) :
    DSep G X ∅ Z := by
  have fixed (A : Finset (Fin n)) : addNeighbours G A Z ∅ = ∅ := by
    simp [addNeighbours]
  simp only [DSep, DSepDir, empty_sdiff, disjoint_empty_right, true_and]
  rw [Function.iterate_fixed (fixed _)]
  exact disjoint_empty_left _

end Bindings

section
variable {n : ℕ} {G : Graph (Fin n)}
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- The alternatives after evaluating the role unions for each step. -/
private def steps (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) : Prop :=
  (W_1.HoldsSets G R ∧ H_1 n G (reduced R)) ∨
  (W_2.HoldsSets G R ∧ Crit.Pruned C_2 D_2 G R) ∨
  (W_3.HoldsSets G R ∧ Crit.Pruned C_3 D_3 G R)

/-- Each direct case is already a step whose simpler criterion needs
zero removals. The first step uses B in the first summed role. -/
private theorem direct_steps (hc : C.HoldsSets G R) : steps G R := by
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hc
  unfold steps
  simp only [W_1, W_2, W_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty]
  rcases hc with ⟨hw, h⟩ | ⟨hw, he, h⟩ | ⟨hw, hn, h⟩
  · refine Or.inl ⟨hw, GraphCond.Pruned.base _ (Or.inl ?_)⟩
    change C_1.HoldsSets G (reduced R)
    simp only [C_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
      show reduced R 0 = R 0 from rfl, show reduced R 1 = R 1 from rfl,
      show reduced R 2 = R 3 from rfl, show reduced R 3 = ∅ from rfl]
    rcases h with ⟨hn, he⟩ | ⟨he, hi⟩
    · exact Or.inr (Or.inl ⟨sep_empty _ _ _, hn, he.symm⟩)
    · exact Or.inl ⟨hi, he.symm⟩
  · refine Or.inr (Or.inl ⟨hw, Crit.Pruned.base _ ?_⟩)
    simp only [C_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty]
    rcases h with h | h
    · exact Or.inl ⟨he, h⟩
    · exact Or.inr (Or.inr (Or.inl ⟨he, h.symm⟩))
  · refine Or.inr (Or.inr ⟨hw.symm, Crit.Pruned.base _ ?_⟩)
    simp only [C_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty]
    rcases h with h | h
    · exact Or.inl ⟨hn, h⟩
    · exact Or.inr (Or.inl ⟨hn, h.symm⟩)

private theorem steps_valid (dc : DoCalculusAll) (hg : Acyclic G) (hr : Binding R t y)
    (hs : steps G R) : SetFormula.ValidAll G (F.bindSets R) t y := by
  intro card M x
  have d := Direct.apart_of_binding hr
  rw [eval_estimate]
  simp only [steps, W_1, W_2, W_3, Crit.HoldsSets, Mut.graphSets, roleUnion,
    List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
    union_empty, bar_empty, under_empty] at hs
  rcases hs with ⟨hw, hc⟩ | ⟨hw, hc⟩ | ⟨hw, hc⟩
  · rw [reduce_first M (dc n card) hg d hw,
      ← Adj.sound dc n G hg _ t y (binding_first hr) hc card M x, Adj.eval_average]
    rfl
  · rw [reduce_second M (dc n card) hg d hw,
      ← Direct.sound dc n G hg R t y hr hc card M x, Direct.eval_bound]
  · rw [reduce_third M (dc n card) hg d hw,
      ← Mediated.sound dc n G hg R t y hr hc card M x, Mediated.eval_mix]

end

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hg R t y hr hc
  unfold H at hc
  induction hc with
  | base R h =>
    apply steps_valid dc hg hr
    rcases h with h | h
    · exact direct_steps h
    · unfold GraphCond.or GraphCond.viaWhole at h
      rw [regroup_first, Adj.regroup_id] at h
      exact h
  | step R i v hv hd _ ih =>
    intro card M x
    rw [remove_value (dc n card) hg hr i v hv hd M x]
    exact ih (Adj.binding_remove hr i v) card M x

end IdTheory.Discovered.Shape66

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape66.F IdTheory.Discovered.Shape66.H :=
  IdTheory.Discovered.Shape66.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape66.F IdTheory.Discovered.Shape66.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape66.sufficient

#print axioms IdTheory.Discovered.Shape66.sufficient
