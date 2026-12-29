import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

namespace IdTheory.Discovered.Shape55

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) (P(t | a, b, y) P(y | b)) / ((sum_{y} P(t | a, b, y) P(y | b)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 2, 3}) (.prob 1 {3})) (.sum {1} (.mul (.prob 0 {1, 2, 3}) (.prob 1 {3})))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ (({T} ⊥ {A} | {B, Y} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({T} ⊥ {A} | {B, Y} in G) ∧ ({B} ⊥ {Y} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [1] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [2] [3, 1]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.and (.dsep ⟨[], []⟩ [0] [2] [3, 1]) (.and (.dsep ⟨[], []⟩ [3] [1] [0]) (.dsep ⟨[], [0]⟩ [0] [1] [])))))

/-- When a variable `C` may be removed, from A: (({T} ⊥ {C} | {A, B, Y} in G) ∨ (({Y} ⊥ {C} | {A, B, T} in G) ∧ ({Y} ⊥ {C} | {A, B} in G))); from B: ((({T} ⊥ {C} | {A, B, Y} in G) ∧ ({Y} ⊥ {C} | {B} in G)) ∨ (({A} ⊥ {C} | {B, Y} in G) ∧ ({Y} ⊥ {C} | {A, B, T} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3, 1]) (.and (.dsep ⟨[], []⟩ [1] [4] [2, 3, 0]) (.dsep ⟨[], []⟩ [1] [4] [2, 3]))), (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3, 1]) (.dsep ⟨[], []⟩ [1] [4] [3])) (.and (.dsep ⟨[], []⟩ [2] [4] [3, 1]) (.dsep ⟨[], []⟩ [1] [4] [2, 3, 0])))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): ({T} ⊥ {A} | {B, Y} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [0] [2] [3, 1])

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

/-- A step to Σ_{a, b} P(a | t) P(b) P(y | a, b, t): ({Y} ⊥ {A} | {B} in G). -/
def W_2 : Crit 4 := (.dsep ⟨[], []⟩ [1] [2] [3])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {A, T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({Y} ⊥ {A} | {B, T} in G))). -/
def C_2 : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [3] [2, 0])) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [2] [3] [0]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])))))

/-- Its removals: (({B} ⊥ {C} | {T, A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [3], []] H_1)
    (GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2)))) D
set_option maxHeartbeats 400000
namespace S12

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) P(y | a, b, t)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.prob 1 {0, 2, 3}))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {A, T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({Y} ⊥ {A} | {B, T} in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [3] [2, 0])) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [2] [3] [0]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])))))

/-- When a variable `C` may be removed, from A: (({B} ⊥ {C} | {T, A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); from B: (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]
theorem addParents_ancestors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S : Finset ι) :
    addParents G (ancestors G S) = ancestors G S := by
  let A (m : ℕ) := (addParents G)^[m] S
  have next (m : ℕ) : A (m + 1) = addParents G (A m) :=
    Function.iterate_succ_apply' _ _ _
  have strict (m : ℕ) (h : A m ≠ A (m + 1)) : A m ⊂ A (m + 1) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, h⟩
    rw [next m]
    exact Finset.subset_union_left
  have growth (m : ℕ) : A m ≠ A (m + 1) → m + 1 ≤ (A (m + 1)).card := by
    induction m with
    | zero =>
      intro h
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (card_lt_card (strict 0 h)))
    | succ m ih =>
      intro h
      have prev : A m ≠ A (m + 1) := by
        intro e
        apply h
        exact (next m).trans ((congrArg (addParents G) e).trans (next (m + 1)).symm)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih prev) (card_lt_card (strict (m + 1) h)))
  change addParents G (A (Fintype.card ι)) = A (Fintype.card ι)
  rw [← next]
  by_contra h
  exact (Nat.not_succ_le_self _) (le_trans (growth _ (Ne.symm h)) (card_le_univ _))

theorem seed_subset_ancestors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S := by
  unfold ancestors
  generalize Fintype.card ι = m
  induction m with
  | zero => exact Subset.rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans subset_union_left

theorem barDsep_of_not_ancestor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) {t : ι} {S : Finset ι} (ht : t ∉ ancestors G S) :
    DSep (bar G {t}) S {t} ∅ := by
  let H := bar G {t}
  let B := ancestors G S
  have hb : S ⊆ B := seed_subset_ancestors G S
  have hbt : t ∉ S := fun h => ht (hb h)
  have root : H t = ∅ := by simp [H, bar]
  have parent_closed {i j : ι} (hi : i ∈ B) (hj : j ∈ G i) : j ∈ B := by
    change j ∈ ancestors G S
    rw [← addParents_ancestors G S]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)
  have ancestry (m : ℕ) : (addParents H)^[m] (S ∪ {t}) ⊆ insert t B := by
    induction m with
    | zero =>
      change S ∪ {t} ⊆ insert t B
      exact union_subset (hb.trans (subset_insert _ _)) (singleton_subset_iff.mpr (mem_insert_self _ _))
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · exact ih hj
      · obtain ⟨i, hi, hji⟩ := (mem_filter.mp hj).2
        have hit : i ≠ t := by rintro rfl; simp [root] at hji
        have hiB := (mem_insert.mp (ih hi)).resolve_left hit
        exact mem_insert_of_mem (parent_closed hiB (by simpa [H, bar, hit] using hji))
  let U := ancestors H (S ∪ {t})
  have isolated (i : ι) : ¬ moralAdj H U t i := by
    rintro ⟨_, hiU, hi | hi | ⟨c, hcU, hc, _⟩⟩
    · simp [root] at hi
    · have hit : i ≠ t := by rintro rfl; simp [root] at hi
      exact ht (parent_closed ((mem_insert.mp (ancestry _ hiU)).resolve_left hit)
        (by simpa [H, bar, hit] using hi))
    · have hct : c ≠ t := by rintro rfl; simp [root] at hc
      exact ht (parent_closed ((mem_insert.mp (ancestry _ hcU)).resolve_left hct)
        (by simpa [H, bar, hct] using hc))
  have forward (m : ℕ) : t ∉ (addNeighbours H U ∅)^[m] S := by
    induction m with
    | zero => exact hbt
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro h
      rcases mem_union.mp h with h | h
      · exact ih h
      · obtain ⟨i, _, hi, htU, edge⟩ := (mem_filter.mp h).2.2
        apply isolated i
        refine ⟨htU, hi, ?_⟩
        rcases edge with edge | edge | ⟨c, hc, hic, htc⟩
        · exact Or.inr (Or.inl edge)
        · exact Or.inl edge
        · exact Or.inr (Or.inr ⟨c, hc, htc, hic⟩)
  have backward (m : ℕ) : (addNeighbours H U ∅)^[m] {t} = {t} := by
    apply Function.iterate_fixed
    ext i
    constructor
    · intro hi
      rcases mem_union.mp hi with hi | hi
      · exact hi
      · obtain ⟨j, hj, hji⟩ := (mem_filter.mp hi).2.2
        obtain rfl := mem_singleton.mp hj
        exact (isolated i hji).elim
    · exact mem_union_left _
  constructor
  · simpa [DSepDir, H, U, disjoint_singleton_right] using forward (Fintype.card ι)
  · change DSepDir H {t} S ∅
    unfold DSepDir
    rw [union_empty, union_comm ({t} : Finset ι) S, sdiff_empty, sdiff_empty]
    change Disjoint ((addNeighbours H U ∅)^[Fintype.card ι] {t}) S
    rw [backward]
    exact disjoint_singleton_left.mpr hbt

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Split off the inner sum over S, including when S is empty. -/
theorem split_sum {S R : Finset ι} (h : Disjoint S R)
    (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off (S ∪ R) x, f z = ∑ z ∈ off R x, ∑ w ∈ off S z, f w := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hiR, hSR⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_off_insert (by simp [hi, hiR]), ih hSR]
    exact sum_congr rfl fun z _ => (sum_off_insert hi z f).symm

theorem sum_marg_set (f : (∀ i, V i) → ℝ) {S K : Finset ι}
    (h : Disjoint S K) (x : ∀ i, V i) :
    ∑ z ∈ off S x, marg f (S ∪ K) z = marg f K x := by
  induction S using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hiK, hSK⟩ := disjoint_insert_left.mp h
    have hn : i ∉ S ∪ K := by simp [hi, hiK]
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert f hn, ih hSK]

theorem agree_off {S K : Finset ι} {x z : ∀ i, V i}
    (hz : z ∈ off S x) (h : Disjoint S K) :
    ∀ i ∈ K, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (fun hs => disjoint_left.mp h hs hi)

theorem chain (f : (∀ i, V i) → ℝ) (S A U : Finset ι)
    (z : ∀ i, V i) (hp : 0 < marg f (A ∪ U) z) :
    cond f (S ∪ A) U z = cond f A U z * cond f S (A ∪ U) z := by
  unfold cond
  rw [union_assoc, div_mul_div_comm, mul_comm (marg f U z),
    mul_div_mul_left _ _ hp.ne']

theorem total_set (f : (∀ i, V i) → ℝ) {S Y K : Finset ι}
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

theorem joint_pos (K : Finset ι) (x : ∀ i, V i) :
    0 < marg M.joint K x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos _ _ _

theorem normalized {S K : Finset ι} (h : Disjoint S K) (x : ∀ i, V i) :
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
theorem markov {Y Z K : Finset ι} (hyz : Disjoint Y Z)
    (hyk : Disjoint Y K) (hzk : Disjoint Z K) (hs : DSep G Y Z K)
    (z : ∀ i, V i) :
    cond M.joint Y (Z ∪ K) z = cond M.joint Y K z := by
  simpa only [Model.doJoint_empty] using
    dc.rule1 G hG M ∅ Y Z K z z (fun _ _ => rfl) (by simp) (by simp)
      (by simp) hyz hyk hzk (by simpa only [bar_empty, empty_union] using hs)

/- The weight of S can be conditioned on L as well as K, or the
outcome can ignore S. Both allow us to sum out S. -/
include dc hG in
theorem collapse {S Y K L : Finset ι} (hsk : Disjoint S K)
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

/-- The two weighted roles, with conditioning sets U and W respectively.
The given formula takes U to be the treatment and W to be empty. -/
private noncomputable def average (Y A U B W : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A U z *
    (cond M.joint B W z * cond M.joint Y ((A ∪ U) ∪ (B ∪ W)) z)

theorem average_swap (Y A U B W : Finset ι) (x : ∀ i, V i) :
    average M Y A U B W x = average M Y B W A U x := by
  unfold average
  rw [union_comm A B, union_comm (A ∪ U) (B ∪ W)]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/- Splitting S from the first role factors its weight by the chain rule.
After summing over S the two remaining weights are unchanged. -/
include dc hG in
theorem drop_part {S Y A U B W : Finset ι}
    (hsk : Disjoint S (A ∪ U)) (hsl : Disjoint S (B ∪ W))
    (hkl : Disjoint (A ∪ U) (B ∪ W)) (hsy : Disjoint S Y)
    (hy : Disjoint Y ((A ∪ U) ∪ (B ∪ W)))
    (hs : DSep G (B ∪ W) S (A ∪ U) ∨ DSep G Y S ((A ∪ U) ∪ (B ∪ W)))
    (x : ∀ i, V i) :
    average M Y (S ∪ A) U B W x = average M Y A U B W x := by
  have hsr : Disjoint S (A ∪ B) :=
    disjoint_union_right.mpr ⟨(disjoint_union_right.mp hsk).1, (disjoint_union_right.mp hsl).1⟩
  unfold average
  rw [union_assoc S A B, split_sum hsr]
  refine sum_congr rfl fun z _ => ?_
  rw [← collapse M dc hG hsk hsl hkl hsy hy hs z, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [chain M.joint S A U w (joint_pos M _ _),
    cond_congr M.joint A U (agree_off hw hsk),
    cond_congr M.joint B W (agree_off hw hsl),
    union_assoc S A U, union_assoc S (A ∪ U)]
  ac_rfl

theorem average_empty (Y U B W : Finset ι) (x : ∀ i, V i) :
    average M Y ∅ U B W x =
      ∑ z ∈ off B x, cond M.joint B W z * cond M.joint Y (U ∪ (B ∪ W)) z := by
  have e (z : ∀ i, V i) : cond M.joint ∅ U z = 1 := by
    rw [cond, empty_union, div_self (joint_pos M _ _).ne']
  simp only [average, empty_union, e, one_mul]

include dc hG in
theorem observe {t y : ι} {B : Finset ι} (hyt : Disjoint ({y} : Finset ι) {t})
    (hyb : Disjoint {y} B) (htb : Disjoint {t} B)
    (hs : DSep (under G {t}) {t} {y} B) (z : ∀ i, V i) :
    cond M.joint {y} ({t} ∪ B) z = cond (M.doJoint {t} z) {y} B z := by
  simpa only [Model.doJoint_empty, empty_union] using
    dc.rule2 G hG M ∅ {y} {t} B z z (fun _ _ => rfl) (by simp) (by simp)
      (by simp) hyt hyb htb (by simpa only [bar_empty, empty_union] using hs.symm)

include dc hG in
theorem adjust {t y : ι} {B : Finset ι} (hyt : Disjoint ({y} : Finset ι) {t})
    (hyb : Disjoint {y} B) (htb : Disjoint {t} B) (hn : t ∉ ancestors G B)
    (hs : DSep (under G {t}) {t} {y} B) (x : ∀ i, V i) :
    ∑ z ∈ off B x, cond M.joint B ∅ z * cond M.joint {y} ({t} ∪ B) z =
      M.effect t y x := by
  have hb (z : ∀ i, V i) :
      cond (M.doJoint {t} z) B ∅ z = cond M.joint B ∅ z := by
    simpa only [empty_union, Model.doJoint_empty] using
      dc.rule3 G hG M ∅ B {t} ∅ z z (fun _ _ => rfl) (by simp) (by simp)
        (by simp) htb.symm (by simp) (by simp) (by
          simpa only [bar_empty, ancestors_empty, sdiff_empty, empty_union] using
            barDsep_of_not_ancestor G hn)
  have fixed (z : ∀ i, V i) (hz : z ∈ off B x) :
      M.doJoint {t} z = M.doJoint {t} x :=
    M.doJoint_congr {t} (agree_off hz htb.symm)
  have hp : ∀ z ∈ off B x, 0 < marg (M.doJoint {t} x) (B ∪ ∅) z := by
    intro z hz
    rw [← fixed z hz]
    exact M.marg_doJoint_pos _ _ _
  rw [M.effect_eq_cond hG, ← total_set _ hyb.symm (by simp) x hp]
  refine sum_congr rfl fun z hz => ?_
  rw [union_empty, ← fixed z hz, hb, observe M dc hG hyt hyb htb hs]

end

section

variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem eval_average (R : Fin 4 → Finset (Fin n)) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = average M (R 1) (R 2) (R 0) (R 3) ∅ x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, biUnion_empty,
    average, off, union_empty, union_comm (R 2) (R 0), union_assoc]

include dc hG in
theorem base_case (hR : Binding (k := 2) R t y) (hc : C.HoldsSets G R)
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
  rcases hc with ⟨h1, h2⟩ | hc
  · -- Summing out B leaves the ordinary law of total probability over A.
    have hd := drop_part M dc hG (S := B) (Y := {y}) (A := ∅) (U := ∅)
      (B := A) (W := {t}) (by simp) (disjoint_union_right.mpr ⟨hab.symm, htb.symm⟩)
      (by simp) hyb.symm (by simpa only [empty_union] using disjoint_union_right.mpr ⟨hya, hyt⟩)
      (Or.inr (by simpa only [empty_union] using h2)) x
    rw [union_empty] at hd
    rw [average_swap, hd, average_empty, empty_union,
      total_set M.joint hya.symm hta.symm x (fun z _ => joint_pos M _ z),
      M.effect_eq_cond hG]
    simpa only [union_empty] using observe M dc hG hyt (by simp) (by simp) h1 x
  · -- In either remaining branch A can be summed out before adjusting for B.
    have common : t ∉ ancestors G B ∧ DSep (under G {t}) {t} {y} B ∧
        (DSep G B A {t} ∨ DSep G {y} A ({t} ∪ B)) := by
      rcases hc with ⟨hn, hs, ha⟩ | ⟨hn, hs, ha⟩
      · exact ⟨hn, hs, Or.inl ha.symm⟩
      · exact ⟨hn, hs, Or.inr (by rw [union_comm]; exact ha)⟩
    obtain ⟨hn, hs, ha⟩ := common
    have hd := drop_part M dc hG (S := A) (Y := {y}) (A := ∅) (U := {t})
      (B := B) (W := ∅) (by simpa only [empty_union] using hta.symm)
      (by simpa only [union_empty] using hab)
      (by simpa only [empty_union, union_empty] using htb) hya.symm
      (by simpa only [empty_union, union_empty] using disjoint_union_right.mpr ⟨hyt, hyb⟩)
      (by simpa only [empty_union, union_empty] using ha) x
    rw [union_empty] at hd
    rw [hd, average_empty, union_empty]
    exact adjust M dc hG hyt hyb htb hn hs x

theorem treatment_ne : ∀ i : Fin 2, (0 : Fin 4) ≠ i.succ.succ := by decide
theorem outcome_ne : ∀ i : Fin 2, (1 : Fin 4) ≠ i.succ.succ := by decide

theorem binding_remove (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n) :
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

theorem isolated_disjoint (hR : Binding (k := 2) R t y) {i : Fin 2} {v : Fin n}
    (hv : v ∈ R i.succ.succ) (j : Fin 4) :
    Disjoint {v} (remove R i v j) := by
  by_cases hj : j = i.succ.succ
  · subst j
    rw [remove, Function.update_self]
    exact disjoint_sdiff
  · rw [remove, Function.update_of_ne hj]
    exact disjoint_of_subset_left (singleton_subset_iff.mpr hv) (hR.disjoint _ _ (Ne.symm hj))

include dc hG in
theorem removal (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (hd : (D i).HoldsSets G (isolateRole R i v))
    (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  let P := remove R i v
  have hp : Binding (k := 2) P t y := binding_remove hR i v
  have hs : ∀ j, Disjoint {v} (P j) := isolated_disjoint hR hv
  have orig (j : Fin 4) (hj : j ≠ i.succ.succ) : R j = P j := by
    unfold P remove
    rw [Function.update_of_ne hj]
  have restore : R i.succ.succ = {v} ∪ P i.succ.succ := by
    unfold P remove
    rw [Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  have hab : Disjoint (P 2 ∪ P 0) (P 3) :=
    disjoint_union_left.mpr ⟨hp.disjoint 2 3 (by decide), hp.disjoint 0 3 (by decide)⟩
  have hya : Disjoint (P 1) (P 2 ∪ P 0) :=
    disjoint_union_right.mpr ⟨hp.disjoint 1 2 (by decide), hp.disjoint 1 0 (by decide)⟩
  have hyb := hp.disjoint 1 3 (by decide)
  have hsa : Disjoint {v} (P 2 ∪ P 0) := disjoint_union_right.mpr ⟨hs 2, hs 0⟩
  rw [eval_average, eval_average, orig 1 (outcome_ne i), orig 0 (treatment_ne i)]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · change R 2 = {v} ∪ P 2 at restore
    rw [restore, orig 3 (by decide)]
    simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    change DSep G (P 3) {v} (P 0 ∪ P 2) ∨ DSep G (P 1) {v} (P 0 ∪ (P 2 ∪ P 3)) at hd
    exact drop_part M dc hG hsa (by simpa only [union_empty] using hs 3)
      (by simpa only [union_empty] using hab) (hs 1)
      (by simpa only [union_empty] using disjoint_union_right.mpr ⟨hya, hyb⟩)
      (by simpa only [union_empty, empty_union, union_assoc, union_left_comm, union_comm] using hd) x
  · change R 3 = {v} ∪ P 3 at restore
    rw [restore, orig 2 (by decide)]
    simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    change DSep G (P 0 ∪ P 2) {v} (P 3) ∨ DSep G (P 1) {v} (P 0 ∪ (P 2 ∪ P 3)) at hd
    rw [average_swap, average_swap M _ (P 2) (P 0) (P 3) ∅]
    exact drop_part M dc hG (by simpa only [union_empty] using hs 3) hsa
      (by simpa only [union_empty] using hab.symm) (hs 1)
      (by simpa only [union_empty] using disjoint_union_right.mpr ⟨hyb, hya⟩)
      (by simpa only [union_empty, empty_union, union_assoc, union_left_comm, union_comm] using hd) x

end

theorem sufficient : Formula.SetSufficient F (C.pruned D) := by
  intro dc n G hG R t y hR hc card M x
  change Crit.Pruned C D G R at hc
  induction hc with
  | base R hc => exact base_case M (dc n card) hG hR hc x
  | step R i v hv hd _ ih =>
    rw [removal M (dc n card) hG hR i v hv hd x]
    exact ih (binding_remove hR i v)


end S12
namespace S13

open IdTheory Finset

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
theorem seed_subset_ancestors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S := by
  unfold ancestors
  generalize Fintype.card ι = m
  induction m with
  | zero => exact Subset.rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans subset_union_left

theorem parentClosure_fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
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

theorem parentClosure_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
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

theorem ancestors_union_shape13 {ι : Type*} [Fintype ι] [DecidableEq ι]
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
theorem condition_root {ι : Type*} [Fintype ι] [DecidableEq ι]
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
theorem separated_after_cut {ι : Type*} [Fintype ι] [DecidableEq ι]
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
theorem split_sum {S R : Finset ι} (h : Disjoint S R)
    (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off (S ∪ R) x, f z = ∑ z ∈ off R x, ∑ w ∈ off S z, f w := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hiR, hSR⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_off_insert (by simp [hi, hiR]), ih hSR]
    exact sum_congr rfl fun z _ => (sum_off_insert hi z f).symm

theorem sum_marg_set (f : (∀ i, V i) → ℝ) {S K : Finset ι}
    (h : Disjoint S K) (x : ∀ i, V i) :
    ∑ z ∈ off S x, marg f (S ∪ K) z = marg f K x := by
  induction S using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hiK, hSK⟩ := disjoint_insert_left.mp h
    have hn : i ∉ S ∪ K := by simp [hi, hiK]
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert f hn, ih hSK]

theorem agree_off {S K : Finset ι} {x z : ∀ i, V i}
    (hz : z ∈ off S x) (h : Disjoint S K) :
    ∀ i ∈ K, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (fun hs => disjoint_left.mp h hs hi)

theorem chain (f : (∀ i, V i) → ℝ) (S A U : Finset ι)
    (z : ∀ i, V i) (hp : 0 < marg f (A ∪ U) z) :
    cond f (S ∪ A) U z = cond f A U z * cond f S (A ∪ U) z := by
  unfold cond
  rw [union_assoc, div_mul_div_comm, mul_comm (marg f U z),
    mul_div_mul_left _ _ hp.ne']

theorem total_set (f : (∀ i, V i) → ℝ) {S Y K : Finset ι}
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

theorem joint_pos (K : Finset ι) (x : ∀ i, V i) :
    0 < marg M.joint K x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos _ _ _

theorem normalized {S K : Finset ι} (h : Disjoint S K) (x : ∀ i, V i) :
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
theorem markov {Y Z K : Finset ι} (hyz : Disjoint Y Z)
    (hyk : Disjoint Y K) (hzk : Disjoint Z K) (hs : DSep G Y Z K)
    (z : ∀ i, V i) :
    cond M.joint Y (Z ∪ K) z = cond M.joint Y K z := by
  simpa only [Model.doJoint_empty] using
    dc.rule1 G hG M ∅ Y Z K z z (fun _ _ => rfl) (by simp) (by simp)
      (by simp) hyz hyk hzk (by simpa only [bar_empty, empty_union] using hs)

/- The weight of S can be conditioned on L as well as K, or the
outcome can ignore S. Both allow us to sum out S. -/
include dc hG in
theorem collapse {S Y K L : Finset ι} (hsk : Disjoint S K)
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

theorem average_swap (T Y A B : Finset ι) (x : ∀ i, V i) :
    average M T Y A B x = average M T Y B A x := by
  unfold average
  rw [union_comm A B]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem average_empty (T Y B : Finset ι) (x : ∀ i, V i) :
    average M T Y ∅ B x =
      ∑ z ∈ off B x, cond M.joint B ∅ z * cond M.joint Y (T ∪ B) z := by
  have e (z : ∀ i, V i) : cond M.joint ∅ ∅ z = 1 := by
    rw [cond, empty_union, div_self (joint_pos M _ _).ne']
  simp only [average, empty_union, e, one_mul]

/- Split S off from the first role, factor its weight by the chain rule
and sum it out under either of the two removal conditions. -/
include dc hG in
theorem drop_part {S T Y A B : Finset ι}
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
theorem unchanged {t : ι} {B : Finset ι} (htb : Disjoint {t} B)
    (hn : t ∉ ancestors G B) (z : ∀ i, V i) :
    cond (M.doJoint {t} z) B ∅ z = cond M.joint B ∅ z := by
  have sep : DSep (bar G {t}) B {t} ∅ :=
    separated_after_cut (by simpa only [union_empty] using hn)
  simpa only [empty_union, Model.doJoint_empty] using
    dc.rule3 G hG M ∅ B {t} ∅ z z (fun _ _ => rfl) (by simp) (by simp)
      (by simp) htb.symm (by simp) (by simp) (by
        simpa only [bar_empty, ancestors_empty, sdiff_empty, empty_union] using sep)

include dc hG in
theorem observe {t y : ι} {B : Finset ι} (hyt : Disjoint ({y} : Finset ι) {t})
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

theorem doAverage_swap (t : ι) (Y A B : Finset ι) (x : ∀ i, V i) :
    doAverage M t Y A B x = doAverage M t Y B A x := by
  unfold doAverage
  rw [union_comm A B]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

include dc hG in
theorem do_markov {t : ι} {Y Z K : Finset ι}
    (hty : Disjoint {t} Y) (htz : Disjoint {t} Z) (htk : Disjoint {t} K)
    (hyz : Disjoint Y Z) (hyk : Disjoint Y K) (hzk : Disjoint Z K)
    (hs : DSep (bar G {t}) Y Z K) (z : ∀ i, V i) :
    cond (M.doJoint {t} z) Y (Z ∪ K) z = cond (M.doJoint {t} z) Y K z :=
  dc.rule1 G hG M {t} Y Z K z z (fun _ _ => rfl) hty htz htk hyz hyk hzk
    (condition_root (by simp [bar]) hs)

/- If S and A are both non-descendants, Rule 3 also applies to the
conditional weight of S given A. -/
include dc hG in
theorem unchanged_given {t : ι} {S A : Finset ι}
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
theorem do_collapse {t : ι} {S Y A B : Finset ι}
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
theorem do_drop_part {t : ι} {S Y A B : Finset ι}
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
theorem adjust {t y : ι} {B : Finset ι} (hyt : Disjoint ({y} : Finset ι) {t})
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
theorem adjust_one {t y : ι} {A B : Finset ι}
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
theorem ignore_both {T Y A B : Finset ι}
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

theorem eval_average (R : Fin 4 → Finset (Fin n)) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = average M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, biUnion_empty,
    average, off]

include dc hG in
theorem base_case (hR : Binding (k := 2) R t y) (hc : C.HoldsSets G R)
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

theorem treatment_ne : ∀ i : Fin 2, (0 : Fin 4) ≠ i.succ.succ := by decide
theorem outcome_ne : ∀ i : Fin 2, (1 : Fin 4) ≠ i.succ.succ := by decide

theorem binding_remove (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n) :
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

theorem isolated_disjoint (hR : Binding (k := 2) R t y) {i : Fin 2} {v : Fin n}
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
theorem removal (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n)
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
theorem empty_of_no_ancestor {S : Finset (Fin n)}
    (h : ¬ ∃ i ∈ S, i ∈ ancestors G S) : S = ∅ := by
  ext i
  simp only [notMem_empty, iff_false]
  exact fun hi => h ⟨i, hi, seed_subset_ancestors G S hi⟩

include dc hG in
theorem simpler (hR : Binding (k := 2) R t y)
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

theorem regroup_id (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  have hs : ∀ i : Fin 4, (![[0], [1], [2], [3]] : Fin 4 → List (Fin 4)) i = [i] :=
    by decide
  funext i
  simp only [regroup, hs, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty]

include dc hG in
theorem via_simpler (hR : Binding (k := 2) R t y)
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
theorem do_removal (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n)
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
theorem do_pruned (hR : Binding (k := 2) R t y)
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
theorem via_do (hR : Binding (k := 2) R t y)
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

theorem sufficient : Formula.SetSufficient F H := by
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


end S13

open S12 (split_sum agree_off chain total_set joint_pos normalized markov
  binding_remove isolated_disjoint treatment_ne outcome_ne)

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

private noncomputable def norm (y : ι) (q : (∀ i, V i) → ℝ) (x : ∀ i, V i) : ℝ :=
  q x / ∑ u : V y, q (Function.update x y u)

private noncomputable def num (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  cond M.joint T (Y ∪ (A ∪ B)) x * cond M.joint Y B x

private noncomputable def rat (t y : ι) (A B : Finset ι) : (∀ i, V i) → ℝ :=
  norm y (num M {t} {y} A B)

private noncomputable def value (t y : ι) (A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A {t} z * (cond M.joint B ∅ z * rat M t y A B z)

private theorem cond_pos (U K : Finset ι) (x : ∀ i, V i) :
    0 < cond M.joint U K x := div_pos (joint_pos M _ _) (joint_pos M _ _)

private theorem norm_scale (y : ι) (p q : (∀ i, V i) → ℝ)
    (hp : ∀ x, p x ≠ 0) (hi : ∀ x u, p (Function.update x y u) = p x)
    (x : ∀ i, V i) : norm y (fun z => p z * q z) x = norm y q x := by
  simp only [norm, hi, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (hp x)

private theorem cond_update {U K : Finset ι} {y : ι} (hy : y ∉ U ∪ K)
    (x : ∀ i, V i) (u : V y) :
    cond M.joint U K (Function.update x y u) = cond M.joint U K x := by
  apply cond_congr
  intro i hi
  exact Function.update_of_ne (show i ≠ y from fun e => hy (e ▸ hi)) _ _

private theorem norm_cond {y : ι} {K : Finset ι} (hy : y ∉ K) (x : ∀ i, V i) :
    norm y (cond M.joint {y} K) x = cond M.joint {y} K x := by
  rw [norm, sum_cond_one M.joint hy x (joint_pos M _ _), div_one]

private theorem bayes1 (T Y A B : Finset ι) (x : ∀ i, V i) :
    num M T Y A B x = cond M.joint T (A ∪ B) x *
      (cond M.joint Y (T ∪ (A ∪ B)) x * cond M.joint Y B x /
        cond M.joint Y (A ∪ B) x) := by
  unfold num cond
  simp only [union_assoc, union_left_comm, union_comm]
  field_simp [(joint_pos M _ x).ne']

private theorem bayes2 (T Y A B : Finset ι) (x : ∀ i, V i) :
    num M T Y A B x = (cond M.joint T (A ∪ B) x * cond M.joint A B x) *
      (cond M.joint Y (T ∪ (A ∪ B)) x / cond M.joint A (Y ∪ B) x) := by
  unfold num cond
  simp only [union_assoc, union_left_comm, union_comm]
  field_simp [(joint_pos M _ x).ne']

private theorem rat_congr {t y : ι} {A B S : Finset ι} {x z : ∀ i, V i}
    (hs : Disjoint S ({t} ∪ ({y} ∪ (A ∪ B)))) (hz : z ∈ off S x) :
    rat M t y A B z = rat M t y A B x := by
  have he := agree_off hz hs
  have hn (u : V y) : num M {t} {y} A B (Function.update z y u) =
      num M {t} {y} A B (Function.update x y u) := by
    have ha : ∀ i ∈ {t} ∪ ({y} ∪ (A ∪ B)),
        Function.update z y u i = Function.update x y u i := by
      intro i hi
      by_cases h : i = y
      · subst i; simp
      · simpa only [Function.update_of_ne h] using he i hi
    unfold num
    rw [cond_congr M.joint {t} ({y} ∪ (A ∪ B)) ha,
      cond_congr M.joint {y} B (fun i hi => ha i (by simp only [mem_union] at hi ⊢; tauto))]
  unfold rat norm num
  rw [cond_congr M.joint {t} ({y} ∪ (A ∪ B)) he,
    cond_congr M.joint {y} B (fun i hi => he i (by simp only [mem_union] at hi ⊢; tauto))]
  congr 1
  exact Finset.sum_congr rfl fun u _ => hn u

private theorem sum_one_role (y : ι) (x : ∀ i, V i) (q : (∀ i, V i) → ℝ) :
    ∑ z ∈ off {y} x, q z = ∑ u : V y, q (Function.update x y u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty y) x q

variable (dc : DoCalculus ι V) (hG : Acyclic G)

include dc hG in
private theorem rat_dropA {t y : ι} {A B S : Finset ι}
    (hst : Disjoint S {t}) (hsy : Disjoint S {y})
    (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hty : Disjoint ({t} : Finset ι) {y})
    (ht : Disjoint {t} (A ∪ B)) (hy : Disjoint {y} (A ∪ B))
    (hd : DSep G {t} S (A ∪ (B ∪ {y})) ∨
      (DSep G {y} S (A ∪ (B ∪ {t})) ∧ DSep G {y} S (A ∪ B)))
    (x : ∀ i, V i) : rat M t y (S ∪ A) B x = rat M t y A B x := by
  have hs := disjoint_union_right.mpr ⟨hsa, hsb⟩
  rcases hd with hd | ⟨h1, h2⟩
  · have e (z : ∀ i, V i) : num M {t} {y} (S ∪ A) B z = num M {t} {y} A B z := by
      unfold num
      have hd' : DSep G {t} S ({y} ∪ (A ∪ B)) := by
        simpa only [union_assoc, union_left_comm, union_comm] using hd
      have hm := markov M dc hG hst.symm (disjoint_union_right.mpr ⟨hty, ht⟩)
        (disjoint_union_right.mpr ⟨hsy, hs⟩) hd' z
      simpa only [union_assoc, union_left_comm, union_comm] using
        congrArg (fun q => q * cond M.joint {y} B z) hm
    simp only [rat, norm, e]
  · have e (AA : Finset ι) (hh : AA = S ∪ A ∨ AA = A) :
        rat M t y AA B x = norm y (fun z =>
          cond M.joint {y} ({t} ∪ (A ∪ B)) z * cond M.joint {y} B z /
          cond M.joint {y} (A ∪ B) z) x := by
      have eqn (z : ∀ i, V i) : num M {t} {y} AA B z =
          cond M.joint {t} (AA ∪ B) z *
          (cond M.joint {y} ({t} ∪ (A ∪ B)) z * cond M.joint {y} B z /
          cond M.joint {y} (A ∪ B) z) := by
        rw [bayes1]
        rcases hh with rfl | rfl
        · have m1 := markov M dc hG hsy.symm
            (disjoint_union_right.mpr ⟨hty.symm, hy⟩)
            (disjoint_union_right.mpr ⟨hst, hs⟩)
            (by simpa only [union_assoc, union_left_comm, union_comm] using h1) z
          have m2 := markov M dc hG hsy.symm hy hs h2 z
          simpa only [union_assoc, union_left_comm, union_comm] using
            congrArg₂ (fun p q : ℝ => cond M.joint {t} ((S ∪ A) ∪ B) z *
              (p * cond M.joint {y} B z / q)) m1 m2
        · rfl
      unfold rat
      rw [funext eqn]
      apply norm_scale
      · intro z; exact (cond_pos M _ _ _).ne'
      · intro z u
        apply cond_update
        have hAA : Disjoint {y} AA := by
          rcases hh with rfl | rfl
          · exact disjoint_union_right.mpr ⟨hsy.symm, (disjoint_union_right.mp hy).1⟩
          · exact (disjoint_union_right.mp hy).1
        simpa only [disjoint_singleton_left] using
          disjoint_union_right.mpr ⟨hty.symm, disjoint_union_right.mpr ⟨hAA, (disjoint_union_right.mp hy).2⟩⟩
    exact (e _ (Or.inl rfl)).trans (e _ (Or.inr rfl)).symm

include dc hG in
private theorem rat_dropB {t y : ι} {A B S : Finset ι}
    (hst : Disjoint S {t}) (hsy : Disjoint S {y})
    (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hty : Disjoint ({t} : Finset ι) {y})
    (ht : Disjoint {t} (A ∪ B)) (hy : Disjoint {y} (A ∪ B)) (hab : Disjoint A B)
    (hd : (DSep G {t} S (A ∪ (B ∪ {y})) ∧ DSep G {y} S B) ∨
      (DSep G A S (B ∪ {y}) ∧ DSep G {y} S (A ∪ (B ∪ {t}))))
    (x : ∀ i, V i) : rat M t y A (S ∪ B) x = rat M t y A B x := by
  have hs := disjoint_union_right.mpr ⟨hsa, hsb⟩
  rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e (z : ∀ i, V i) : num M {t} {y} A (S ∪ B) z = num M {t} {y} A B z := by
      have m1 := markov M dc hG hst.symm (disjoint_union_right.mpr ⟨hty, ht⟩)
        (disjoint_union_right.mpr ⟨hsy, hs⟩)
        (by simpa only [union_assoc, union_left_comm, union_comm] using h1) z
      have m2 := markov M dc hG hsy.symm (disjoint_union_right.mp hy).2 hsb h2 z
      unfold num
      simpa only [union_assoc, union_left_comm, union_comm] using congrArg₂ (· * ·) m1 m2
    simp only [rat, norm, e]
  · have e (BB : Finset ι) (hh : BB = S ∪ B ∨ BB = B) :
        rat M t y A BB x = norm y (fun z =>
          cond M.joint {y} ({t} ∪ (A ∪ B)) z / cond M.joint A ({y} ∪ B) z) x := by
      have eqn (z : ∀ i, V i) : num M {t} {y} A BB z =
          (cond M.joint {t} (A ∪ BB) z * cond M.joint A BB z) *
          (cond M.joint {y} ({t} ∪ (A ∪ B)) z / cond M.joint A ({y} ∪ B) z) := by
        rw [bayes2]
        rcases hh with rfl | rfl
        · have m1 := markov M dc hG hsy.symm
            (disjoint_union_right.mpr ⟨hty.symm, hy⟩)
            (disjoint_union_right.mpr ⟨hst, hs⟩)
            (by simpa only [union_assoc, union_left_comm, union_comm] using h2) z
          have m2 := markov M dc hG hsa.symm
            (disjoint_union_right.mpr ⟨(disjoint_union_right.mp hy).1.symm, hab⟩)
            (disjoint_union_right.mpr ⟨hsy, hsb⟩)
            (by simpa only [union_comm] using h1) z
          simpa only [union_assoc, union_left_comm, union_comm] using
            congrArg₂ (fun p q : ℝ =>
              (cond M.joint {t} (A ∪ (S ∪ B)) z * cond M.joint A (S ∪ B) z) *
              (p / q)) m1 m2
        · rfl
      unfold rat
      rw [funext eqn]
      apply norm_scale
      · intro z; exact mul_ne_zero (cond_pos M _ _ _).ne' (cond_pos M _ _ _).ne'
      · intro z u
        have hBB : Disjoint {y} BB := by
          rcases hh with rfl | rfl
          · exact disjoint_union_right.mpr ⟨hsy.symm, (disjoint_union_right.mp hy).2⟩
          · exact (disjoint_union_right.mp hy).2
        rw [cond_update M (by simpa only [disjoint_singleton_left] using
          disjoint_union_right.mpr ⟨hty.symm,
            disjoint_union_right.mpr ⟨(disjoint_union_right.mp hy).1, hBB⟩⟩),
          cond_update M (by simpa only [disjoint_singleton_left] using
            disjoint_union_right.mpr ⟨(disjoint_union_right.mp hy).1, hBB⟩)]
    exact (e _ (Or.inl rfl)).trans (e _ (Or.inr rfl)).symm

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

private theorem weighted_drop {S A U B W : Finset ι}
    (hsa : Disjoint S A) (hsu : Disjoint S U) (hsb : Disjoint S B)
    (hsw : Disjoint S W) (q : (∀ i, V i) → ℝ)
    (hq : ∀ x z, z ∈ off S x → q z = q x) (x : ∀ i, V i) :
    (∑ z ∈ off ((S ∪ A) ∪ B) x,
      cond M.joint (S ∪ A) U z * (cond M.joint B W z * q z)) =
    ∑ z ∈ off (A ∪ B) x, cond M.joint A U z * (cond M.joint B W z * q z) := by
  rw [union_assoc S A B, split_sum (disjoint_union_right.mpr ⟨hsa, hsb⟩)]
  refine sum_congr rfl fun z _ => ?_
  have he (w : ∀ i, V i) (hw : w ∈ off S z) :
      cond M.joint (S ∪ A) U w * (cond M.joint B W w * q w) =
      cond M.joint S (A ∪ U) w *
        (cond M.joint A U z * (cond M.joint B W z * q z)) := by
    rw [chain M.joint S A U w (joint_pos M _ _),
      cond_congr M.joint A U (agree_off hw (disjoint_union_right.mpr ⟨hsa, hsu⟩)),
      cond_congr M.joint B W (agree_off hw (disjoint_union_right.mpr ⟨hsb, hsw⟩)), hq z w hw]
    ring
  simp_rw [Finset.sum_congr rfl he]
  rw [← sum_mul, normalized M (disjoint_union_right.mpr ⟨hsa, hsu⟩), one_mul]

private theorem value_dropA {t y : ι} {A B S : Finset ι}
    (hst : Disjoint S {t}) (hsy : Disjoint S {y})
    (hsa : Disjoint S A) (hsb : Disjoint S B)
    (he : ∀ z, rat M t y (S ∪ A) B z = rat M t y A B z)
    (x : ∀ i, V i) : value M t y (S ∪ A) B x = value M t y A B x := by
  unfold value
  simp_rw [he]
  exact weighted_drop M hsa hst hsb (by simp) _
    (fun _ _ hz => rat_congr M (disjoint_union_right.mpr
      ⟨hst, disjoint_union_right.mpr ⟨hsy, disjoint_union_right.mpr ⟨hsa, hsb⟩⟩⟩) hz) x

private theorem value_dropB {t y : ι} {A B S : Finset ι}
    (hst : Disjoint S {t}) (hsy : Disjoint S {y})
    (hsa : Disjoint S A) (hsb : Disjoint S B)
    (he : ∀ z, rat M t y A (S ∪ B) z = rat M t y A B z)
    (x : ∀ i, V i) : value M t y A (S ∪ B) x = value M t y A B x := by
  unfold value
  simp_rw [he]
  rw [union_comm A (S ∪ B), union_comm A B]
  simp_rw [mul_left_comm (cond M.joint A {t} _) (cond M.joint (S ∪ B) ∅ _),
    mul_left_comm (cond M.joint A {t} _) (cond M.joint B ∅ _)]
  exact weighted_drop M hsb (by simp) hsa hst _
    (fun _ _ hz => rat_congr M (disjoint_union_right.mpr
      ⟨hst, disjoint_union_right.mpr ⟨hsy, disjoint_union_right.mpr ⟨hsa, hsb⟩⟩⟩) hz) x

private theorem collapse_value {t y : ι} {A B K : Finset ι}
    (hat : Disjoint A {t}) (hab : Disjoint A B) (hay : Disjoint A {y})
    (hak : Disjoint A K) (he : ∀ z, rat M t y A B z = cond M.joint {y} K z)
    (x : ∀ i, V i) : value M t y A B x =
      ∑ z ∈ off B x, cond M.joint B ∅ z * cond M.joint {y} K z := by
  unfold value
  simp_rw [he]
  have h := weighted_drop M (S := A) (A := ∅) (U := {t}) (B := B) (W := ∅)
    (by simp) hat hab (by simp) (cond M.joint {y} K)
    (fun _ _ hz => cond_congr _ _ _ (agree_off hz (disjoint_union_right.mpr ⟨hay, hak⟩))) x
  have hone (z : ∀ i, V i) : cond M.joint ∅ {t} z = 1 := by
    rw [cond, empty_union, div_self (joint_pos M _ _).ne']
  simpa only [union_empty, empty_union, hone, one_mul] using h

variable (dc : DoCalculus ι V) (hG : Acyclic G)

include dc hG in
private theorem ratio_step1 {t y : ι} {A B : Finset ι}
    (hty : Disjoint ({t} : Finset ι) {y}) (hta : Disjoint {t} A)
    (htb : Disjoint {t} B) (hya : Disjoint {y} A) (hyb : Disjoint {y} B)
    (hab : Disjoint A B) (hs : DSep G {t} A (B ∪ {y})) (x : ∀ i, V i) :
    rat M t y A B x = cond M.joint {y} ({t} ∪ B) x := by
  have en (z : ∀ i, V i) : num M {t} {y} A B z =
      cond M.joint {t} B z * cond M.joint {y} ({t} ∪ B) z := by
    unfold num
    have hm := markov M dc hG hta (disjoint_union_right.mpr ⟨hty, htb⟩)
      (disjoint_union_right.mpr ⟨hya.symm, hab⟩)
      (by simpa only [union_comm] using hs) z
    rw [show {y} ∪ (A ∪ B) = A ∪ ({y} ∪ B) by ac_rfl, hm]
    unfold cond
    simp only [union_assoc, union_left_comm, union_comm]
    field_simp [(joint_pos M _ z).ne']
  have hno : y ∉ {t} ∪ B := by
    simpa only [disjoint_singleton_left] using disjoint_union_right.mpr ⟨hty.symm, hyb⟩
  unfold rat
  rw [funext en]
  trans norm y (cond M.joint {y} ({t} ∪ B)) x
  · apply norm_scale
    · intro z; exact (cond_pos M _ _ z).ne'
    · intro z u; exact cond_update M hno z u
  · exact norm_cond M hno x

include dc hG in
private theorem ratio_step2 {t y : ι} {A B : Finset ι}
    (hty : Disjoint ({t} : Finset ι) {y}) (hya : Disjoint {y} A)
    (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (hs : DSep G {y} A B) (x : ∀ i, V i) :
    rat M t y A B x = cond M.joint {y} ({t} ∪ (A ∪ B)) x := by
  have en (z : ∀ i, V i) : num M {t} {y} A B z =
      cond M.joint {t} (A ∪ B) z * cond M.joint {y} ({t} ∪ (A ∪ B)) z := by
    rw [bayes1, markov M dc hG hya hyb hab hs]
    rw [mul_div_cancel_right₀ _ (cond_pos M _ _ z).ne']
  have hno : y ∉ {t} ∪ (A ∪ B) := by
    simpa only [disjoint_singleton_left] using
      disjoint_union_right.mpr ⟨hty.symm, disjoint_union_right.mpr ⟨hya, hyb⟩⟩
  unfold rat
  rw [funext en]
  trans norm y (cond M.joint {y} ({t} ∪ (A ∪ B))) x
  · apply norm_scale
    · intro z; exact (cond_pos M _ _ z).ne'
    · intro z u; exact cond_update M hno z u
  · exact norm_cond M hno x

end

section
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem eval_value (hR : Binding (k := 2) R t y) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = value M t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_div, SetFormula.eval_prob, biUnion_insert, singleton_biUnion,
    biUnion_empty, union_empty, hR.treatment, hR.outcome, value, rat, norm, num]
  change (∑ z ∈ off (R 2 ∪ R 3) x, _) = _
  refine sum_congr rfl fun z _ => ?_
  change cond M.joint (R 2) {t} z * (cond M.joint (R 3) ∅ z *
      (num M {t} {y} (R 2) (R 3) z / ∑ w ∈ off {y} z, num M {t} {y} (R 2) (R 3) w)) = _
  rw [sum_one_role]
  rfl

include dc hG in
private theorem removal (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (hd : (D i).HoldsSets G (isolateRole R i v))
    (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  let P := remove R i v
  have hp : Binding (k := 2) P t y := binding_remove hR i v
  have hs : ∀ j, Disjoint {v} (P j) := isolated_disjoint hR hv
  have orig (j : Fin 4) (hj : j ≠ i.succ.succ) : R j = P j := by
    unfold P remove
    rw [Function.update_of_ne hj]
  have restore : R i.succ.succ = {v} ∪ P i.succ.succ := by
    unfold P remove
    rw [Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  have hst : Disjoint ({v} : Finset (Fin n)) {t} := by rw [← hp.treatment]; exact hs 0
  have hsy : Disjoint ({v} : Finset (Fin n)) {y} := by rw [← hp.outcome]; exact hs 1
  have hty : Disjoint ({t} : Finset (Fin n)) {y} := by
    rw [← hp.treatment, ← hp.outcome]; exact hp.disjoint 0 1 (by decide)
  have ht : Disjoint ({t} : Finset (Fin n)) (P 2 ∪ P 3) := by
    rw [← hp.treatment]
    exact disjoint_union_right.mpr ⟨hp.disjoint 0 2 (by decide), hp.disjoint 0 3 (by decide)⟩
  have hy : Disjoint ({y} : Finset (Fin n)) (P 2 ∪ P 3) := by
    rw [← hp.outcome]
    exact disjoint_union_right.mpr ⟨hp.disjoint 1 2 (by decide), hp.disjoint 1 3 (by decide)⟩
  rw [eval_value M hR, eval_value M hp]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · change R 2 = {v} ∪ P 2 at restore
    rw [restore, orig 3 (by decide)]
    apply value_dropA M hst hsy (hs 2) (hs 3)
    intro z
    apply rat_dropA M dc hG hst hsy (hs 2) (hs 3) hty ht hy
    simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    change DSep G (P 0) {v} (P 2 ∪ (P 3 ∪ P 1)) ∨
      (DSep G (P 1) {v} (P 2 ∪ (P 3 ∪ P 0)) ∧ DSep G (P 1) {v} (P 2 ∪ P 3)) at hd
    simpa only [hp.treatment, hp.outcome] using hd
  · change R 3 = {v} ∪ P 3 at restore
    rw [restore, orig 2 (by decide)]
    apply value_dropB M hst hsy (hs 2) (hs 3)
    intro z
    apply rat_dropB M dc hG hst hsy (hs 2) (hs 3) hty ht hy (hp.disjoint 2 3 (by decide))
    simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
      roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    change (DSep G (P 0) {v} (P 2 ∪ (P 3 ∪ P 1)) ∧ DSep G (P 1) {v} (P 3)) ∨
      (DSep G (P 2) {v} (P 3 ∪ P 1) ∧ DSep G (P 1) {v} (P 2 ∪ (P 3 ∪ P 0))) at hd
    simpa only [hp.treatment, hp.outcome] using hd

end

section
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

include dc hG in
private theorem base_case (hR : Binding (k := 2) R t y) (hc : C.HoldsSets G R)
    (x : ∀ i, V i) : (F.bindSets R).eval M.joint x = M.effect t y x := by
  rw [eval_value M hR]
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
    hR.treatment, hR.outcome, mem_singleton, exists_eq_left] at hc
  let A := R 2
  let B := R 3
  have hty : Disjoint ({t} : Finset (Fin n)) {y} := by
    simpa only [hR.treatment, hR.outcome] using hR.disjoint 0 1 (by decide)
  have hya : Disjoint {y} A := by
    simpa only [hR.outcome] using hR.disjoint 1 2 (by decide)
  have hyb : Disjoint {y} B := by
    simpa only [hR.outcome] using hR.disjoint 1 3 (by decide)
  have hta : Disjoint {t} A := by
    simpa only [hR.treatment] using hR.disjoint 0 2 (by decide)
  have htb : Disjoint {t} B := by
    simpa only [hR.treatment] using hR.disjoint 0 3 (by decide)
  have hab : Disjoint A B := hR.disjoint 2 3 (by decide)
  have common (hs : DSep G {t} A (B ∪ {y})) : value M t y A B x =
      ∑ z ∈ off B x, cond M.joint B ∅ z * cond M.joint {y} ({t} ∪ B) z :=
    collapse_value M hta.symm hab hya.symm (disjoint_union_right.mpr ⟨hta.symm, hab⟩)
      (ratio_step1 M dc hG hty hta htb hya hyb hab hs) x
  rcases hc with ⟨hn, hs⟩ | ⟨ha, hn, hs⟩ | ⟨ha, hi, hs⟩
  · have en (z : ∀ i, V i) : num M {t} {y} A B z =
        cond M.joint {t} (A ∪ B) z * cond M.joint {y} B z := by
      unfold num
      rw [markov M dc hG hty (disjoint_union_right.mpr ⟨hta, htb⟩)
        (disjoint_union_right.mpr ⟨hya, hyb⟩) hs]
    have er (z : ∀ i, V i) : rat M t y A B z = cond M.joint {y} B z := by
      unfold rat
      rw [funext en]
      trans norm y (cond M.joint {y} B) z
      · apply norm_scale
        · intro w; exact (cond_pos M _ _ w).ne'
        · intro w u
          apply cond_update
          simpa only [disjoint_singleton_left] using
            disjoint_union_right.mpr ⟨hty.symm, disjoint_union_right.mpr ⟨hya, hyb⟩⟩
      · exact norm_cond M (disjoint_singleton_left.mp hyb) z
    rw [collapse_value M hta.symm hab hya.symm hab er x]
    rw [M.effect_eq_cond hG, S13.unchanged M dc hG hty hn]
    simpa only [union_empty] using total_set M.joint (S := B) (Y := {y}) (K := ∅) hyb.symm (by simp) x
      (fun z _ => joint_pos M _ z)
  · rw [common ha]
    exact S12.adjust M dc hG hty.symm hyb htb hn hs x
  · rw [common ha, M.effect_eq_cond hG, ← S12.observe M dc hG hty.symm (by simp) (by simp) hs]
    simp only [union_empty]
    have hd (z : ∀ i, V i) : cond M.joint {y} ({t} ∪ B) z = cond M.joint {y} {t} z := by
      rw [union_comm]
      exact markov M dc hG hyb hty.symm htb.symm hi.symm z
    have he (z : ∀ i, V i) (hz : z ∈ off B x) :
        cond M.joint {y} {t} z = cond M.joint {y} {t} x :=
      cond_congr _ _ _ (agree_off hz (disjoint_union_right.mpr ⟨hyb.symm, htb.symm⟩))
    simp_rw [hd]
    calc
      _ = ∑ z ∈ off B x, cond M.joint B ∅ z * cond M.joint {y} {t} x :=
        sum_congr rfl fun z hz => by rw [he z hz]
      _ = _ := by rw [← sum_mul, normalized M (by simp), one_mul]

private def pick (R : Fin 4 → Finset (Fin n)) : Fin 4 → Finset (Fin n) :=
  ![R 0, R 1, R 3, ∅]

private theorem regroup_pick (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [3], []] R = pick R := by
  funext i
  fin_cases i <;> simp [regroup, roleUnion, pick]

private theorem binding_pick (hR : Binding (k := 2) R t y) : Binding (k := 2) (pick R) t y := by
  constructor
  · simpa [pick] using hR.treatment
  · simpa [pick] using hR.outcome
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [pick]
    all_goals first | exact hR.disjoint _ _ (by decide) | exact False.elim (hij rfl)

include dc hG in
private theorem step1 (hR : Binding (k := 2) R t y) (hw : W_1.HoldsSets G R)
    (x : ∀ i, V i) : (F.bindSets R).eval M.joint x = (S13.F.bindSets (pick R)).eval M.joint x := by
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
    hR.treatment, hR.outcome] at hw
  have hty : Disjoint ({t} : Finset (Fin n)) {y} := by
    simpa only [hR.treatment, hR.outcome] using hR.disjoint 0 1 (by decide)
  have hya : Disjoint {y} (R 2) := by simpa only [hR.outcome] using hR.disjoint 1 2 (by decide)
  have hyb : Disjoint {y} (R 3) := by simpa only [hR.outcome] using hR.disjoint 1 3 (by decide)
  have hta : Disjoint {t} (R 2) := by simpa only [hR.treatment] using hR.disjoint 0 2 (by decide)
  have htb : Disjoint {t} (R 3) := by simpa only [hR.treatment] using hR.disjoint 0 3 (by decide)
  have hab := hR.disjoint 2 3 (by decide)
  rw [eval_value M hR, collapse_value M hta.symm hab hya.symm
    (disjoint_union_right.mpr ⟨hta.symm, hab⟩)
    (ratio_step1 M dc hG hty hta htb hya hyb hab hw) x]
  have hone (z : ∀ i, V i) : cond M.joint ∅ ∅ z = 1 := by
    rw [cond, empty_union, div_self (joint_pos M _ _).ne']
  simp [S13.F, Formula.bindSets, SetFormula.eval, pick,
    hR.treatment, hR.outcome, off, hone]

include dc hG in
private theorem step2 (hR : Binding (k := 2) R t y) (hw : W_2.HoldsSets G R)
    (x : ∀ i, V i) : (F.bindSets R).eval M.joint x = (S12.F.bindSets R).eval M.joint x := by
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
    hR.treatment, hR.outcome] at hw
  have hty : Disjoint ({t} : Finset (Fin n)) {y} := by
    simpa only [hR.treatment, hR.outcome] using hR.disjoint 0 1 (by decide)
  have hya : Disjoint {y} (R 2) := by simpa only [hR.outcome] using hR.disjoint 1 2 (by decide)
  have hyb : Disjoint {y} (R 3) := by simpa only [hR.outcome] using hR.disjoint 1 3 (by decide)
  rw [eval_value M hR]
  simp only [S12.F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, biUnion_empty,
    hR.treatment, hR.outcome, value, ratio_step2 M dc hG hty hya hyb (hR.disjoint 2 3 (by decide)) hw]
  rfl

end

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hR hc card M x
  unfold H at hc
  induction hc with
  | base R hc =>
    rcases hc with hc | ⟨hw, hs⟩ | ⟨hw, hs⟩
    · exact base_case M (dc n card) hG hR hc x
    · rw [step1 M (dc n card) hG hR hw x]
      rw [regroup_pick] at hs
      exact S13.sufficient dc n G hG (pick R) t y (binding_pick hR) hs card M x
    · rw [step2 M (dc n card) hG hR hw x]
      rw [S13.regroup_id] at hs
      exact S12.sufficient dc n G hG R t y hR hs card M x
  | step R i v hv hd _ ih =>
    rw [removal M (dc n card) hG hR i v hv hd x]
    exact ih (binding_remove hR i v)

end IdTheory.Discovered.Shape55

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape55.F IdTheory.Discovered.Shape55.H :=
  IdTheory.Discovered.Shape55.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape55.F IdTheory.Discovered.Shape55.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape55.sufficient

#print axioms IdTheory.Discovered.Shape55.sufficient
