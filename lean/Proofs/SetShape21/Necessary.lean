import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape21

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (sum_{t} P(t) P(y | a, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G[bar A]) ∧ (({A} ⊥ {Y} | {T} in G) ∨ (((({T} ⊥ {A} | {B} in G[under T]) ∧ ¬(T ∈ An(B) in G)) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G))) ∧ ((({A} ⊥ {Y} | {T} in G[under A]) ∧ ¬(A ∈ An(T) in G)) ∨ ({T} ⊥ {A} | {} in G) ∨ (¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G)))))) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]) ∧ ((¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T])) ∨ ({A} ⊥ {B} | {T} in G)))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [1] [0]) (.and (.or (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.not (.anc ⟨[], []⟩ 0 3))) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], []⟩ [2] [3] [0]))) (.or (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.not (.anc ⟨[], []⟩ 2 0))) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], []⟩ [0] [1] [2]))))))) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[0], []⟩ [0] [1] [2]) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [2] [3])) (.dsep ⟨[], []⟩ [2] [3] [0])))))

/-- When a variable `C` may be removed, from A: (({Y} ⊥ {C} | {T, A} in G) ∨ ({T, B} ⊥ {C} | {A} in G)); from B: (({A} ⊥ {C} | {T, B} in G) ∨ ({T} ⊥ {C} | {B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [0, 2]) (.dsep ⟨[], []⟩ [0, 3] [4] [2])), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [0] [4] [3]))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a): ({Y} ⊥ {T} | {A} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[under T])) ∨ ((T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ (T ∈ An(B) in G) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]))). -/
def C_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [0] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [2] [0] [3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], [0]⟩ [2] [0] []))))))))

/-- Its removals: (({Y} ⊥ {C} | {A} in G) ∨ ({C} ⊥ {T, B} | {A} in G)); (({T} ⊥ {C} | {B} in G) ∨ ({A} ⊥ {C} | {B, T} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2]) (.dsep ⟨[], []⟩ [4] [0, 3] [2])), (.or (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [3, 0]))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: (({T} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {B} | {C, T} in G)). -/
def W_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [2] [3] [4, 0]))

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C_2 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: ({T} ⊥ {C} | {B} in G). -/
def W_2_1 : Crit 5 := (.dsep ⟨[], []⟩ [0] [4] [3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C_2_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2.sets
    (GraphCond.via 0 W_2_1 ![[0], [1], [2], [3, 4]] (C_2_1.pruned D_2_1))) D_2

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.via 0 W_2 ![[0], [1], [2], [4]] H_2))) D
/-
Necessity for Shape21 with set-valued roles.

After pruning, the case Y independent of T given A uses the accepted
Shape06 theorem. In the other case a four-state witness excludes every
active contact of T with the outcome component. This yields both the
randomized-treatment separation and the independence in the graph with
outgoing treatment arrows removed.

To obtain the adjustment condition for B we use signed tests of the
outcome component. Only tests depending on A and variables separated
from T given A are needed. Their conditional averages over the copy of
T reduce to ordinary conditional averages, so the stability argument
of Shape06 applies. This proves the second disjunct of C directly.
-/
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

noncomputable section
open IdTheory.SetTools

section Algebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

private theorem restrictDir {X Y Z X' Y' Z' : Finset ι} (h : DSepDir G X Y Z)
    (hx : X' ⊆ X) (hy : Y' ⊆ Y) (hz : Z ⊆ Z')
    (hs : X' ∪ Y' ∪ Z' ⊆ X ∪ Y ∪ Z) : DSepDir G X' Y' Z' := by
  have ha : ancestors G (X' ∪ Y' ∪ Z') ⊆ ancestors G (X ∪ Y ∪ Z) := by
    unfold ancestors
    induction Fintype.card ι with
    | zero => exact hs
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine union_subset_union ih ?_
      intro j hj
      obtain ⟨hu, i, hi, e⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hu, i, ih hi, e⟩
  unfold DSepDir at h ⊢
  dsimp only at h ⊢
  refine Finset.disjoint_of_subset_right (sdiff_subset_sdiff hy hz)
    (Finset.disjoint_of_subset_left ?_ h)
  induction Fintype.card ι with
  | zero => exact sdiff_subset_sdiff hx hz
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine union_subset_union ih ?_
    intro j hj
    obtain ⟨hu, hjz, i, hi, hiA, hjA, he⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hu, fun h' => hjz (hz h'), i, ih hi, ha hiA, ha hjA, ?_⟩
    rcases he with e | e | ⟨c, hc, e⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨c, ha hc, e⟩)

private theorem restrictSep {X Y Z Y' Z' : Finset ι} (h : DSep G X Y Z)
    (hy : Y' ⊆ Y) (hz : Z ⊆ Z') (hs : Z' ⊆ Y ∪ Z) : DSep G X Y' Z' := by
  have sub : X ∪ Y' ∪ Z' ⊆ X ∪ Y ∪ Z := by
    rw [union_assoc, union_assoc]
    exact union_subset_union Subset.rfl (union_subset (hy.trans subset_union_left) hs)
  refine ⟨restrictDir h.1 Subset.rfl hy hz sub, restrictDir h.2 hy Subset.rfl hz ?_⟩
  rwa [union_comm Y' X, union_comm Y X]

/-- The outcome factor, averaged over a fresh treatment value. -/
def response (P : (∀ i, V i) → ℝ) (A : Finset ι) (t y : ι)
    (x : ∀ i, V i) : ℝ :=
  ∑ u : V t, cond P {t} ∅ (Function.update x t u) *
    cond P {y} (A ∪ {t}) (Function.update x t u)

/-- The bound formula written using assignment sums. -/
def score21 (P : (∀ i, V i) → ℝ) (A B : Finset ι) (t y : ι)
    (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond P A (B ∪ {t}) z *
    (cond P B ∅ z * response P A t y z)

private theorem response_congr (P : (∀ i, V i) → ℝ) (A : Finset ι) (t y : ι)
    {x z : ∀ i, V i} (h : ∀ i ∈ insert y A, x i = z i) :
    response P A t y x = response P A t y z := by
  unfold response
  apply sum_congr rfl
  intro u _
  congr 1
  · apply cond_congr
    intro i hi
    have hi : i = t := by simpa using hi
    subst i
    simp
  · apply cond_congr
    intro i hi
    by_cases hit : i = t
    · subst i; simp
    · rw [Function.update_of_ne hit, Function.update_of_ne hit]
      apply h
      simp only [mem_union, mem_singleton] at hi
      rcases hi with hi | hi | hi
      · exact mem_insert.mpr (Or.inl hi)
      · exact mem_insert_of_mem hi
      · exact (hit hi).elim

private theorem response_update (P : (∀ i, V i) → ℝ)
    {A : Finset ι} {c t y : ι} (hA : c ∉ A) (hy : c ≠ y)
    (x : ∀ i, V i) (u : V c) :
    response P A t y (Function.update x c u) = response P A t y x := by
  apply response_congr
  intro i hi
  apply Function.update_of_ne
  intro e
  subst i
  simp [hy, hA] at hi

private theorem average_const (_hG : Acyclic G) (M : Model G V) (t : ι)
    (x : ∀ i, V i) (r : ℝ) :
    (∑ u : V t, cond M.joint {t} ∅ (Function.update x t u) * r) = r := by
  rw [← sum_mul]
  have hs := sumCond M (A := ∅) (D := ∅) (c := t) (by simp) x
  have ht : cond M.joint ∅ ∅ x = 1 := by
    simp only [cond, union_empty]
    exact div_self (massPos M _ _)
  simpa only [insert_empty, ht, one_mul] using congrArg (· * r) hs

/-- Step 1 is a numerical identity under its stated separation. -/
theorem response_of_W1 (hG : Acyclic G) (M : Model G V)
    {A : Finset ι} {t y : ι} (ht : t ∉ A) (hy : y ≠ t)
    (h : DSep G {y} {t} A) (x : ∀ i, V i) :
    response M.joint A t y x = cond M.joint {y} A x := by
  have hm (z : ∀ i, V i) :
      cond M.joint {y} (A ∪ {t}) z = cond M.joint {y} A z := by
    rw [union_comm]
    exact markov hG M h z
  have hc (u : V t) := condEq M.joint (U := {y}) (W := A)
    (c := t) (by simp [ht, hy.symm]) x u
  simp only [response, hm, hc]
  exact average_const hG M t x _

/-- Either alternative of D for A permits deletion, for arbitrary finite value spaces. -/
theorem delete_A (hG : Acyclic G) (M : Model G V)
    {A B : Finset ι} {c t y : ι} (ha : c ∉ A) (hb : c ∉ B)
    (ht : c ≠ t) (hy : c ≠ y) (hta : t ∉ A)
    (hd : DSep G {y} {c} (A ∪ {t}) ∨ DSep G (insert t B) {c} A)
    (x : ∀ i, V i) :
    score21 M.joint (insert c A) B t y x = score21 M.joint A B t y x := by
  unfold score21
  rw [insert_union, sum_off_insert (by simp [ha, hb])]
  apply sum_congr rfl
  intro z _
  have bfix (v : V c) := condEq M.joint (U := B) (W := ∅)
    (c := c) (by simp [hb]) z v
  rcases hd with hd | hd
  · have rfix (w : ∀ i, V i) :
        response M.joint (insert c A) t y w = response M.joint A t y w := by
      unfold response
      apply sum_congr rfl
      intro u _
      congr 1
      rw [insert_union]
      exact markov hG M hd _
    simp only [rfix, bfix, response_update M.joint ha hy,
      ← mul_assoc, ← sum_mul]
    rw [sumCond M (A := A) (D := B ∪ {t}) (c := c) (by simp [ha, hb, ht])]
  · have hd' : DSep G {c} {t} A :=
      restrictSep hd.symm (by simp) Subset.rfl subset_union_right
    have cfull (w : ∀ i, V i) :
        cond M.joint {c} (A ∪ (B ∪ {t})) w = cond M.joint {c} A w := by
      rw [union_comm, union_comm B, singleton_union]
      exact markov hG M hd.symm w
    have csmall (w : ∀ i, V i) :
        cond M.joint {c} (A ∪ {t}) w = cond M.joint {c} A w := by
      rw [union_comm]
      exact markov hG M hd' w
    have afix (v : V c) := condEq M.joint (U := A) (W := B ∪ {t})
      (c := c) (by simp [ha, hb, ht]) z v
    have ptfix (v : V c) (u : V t) :
        cond M.joint {t} ∅ (Function.update (Function.update z c v) t u) =
          cond M.joint {t} ∅ (Function.update z t u) := by
      rw [Function.update_comm ht]
      exact condEq M.joint (by simp [ht]) _ _
    have cf (v : V c) (u : V t) :
        cond M.joint {c} A (Function.update z c v) =
          cond M.joint {c} (A ∪ {t}) (Function.update (Function.update z t u) c v) := by
      rw [csmall, Function.update_comm ht.symm]
      exact (condEq M.joint (by simp [ht.symm, hta]) _ _).symm
    have total (u : V t) :
        (∑ v : V c, cond M.joint {c} (A ∪ {t}) (Function.update (Function.update z t u) c v) *
          cond M.joint {y} (insert c (A ∪ {t})) (Function.update (Function.update z t u) c v)) =
          cond M.joint {y} (A ∪ {t}) (Function.update z t u) := by
      have hh (w : ∀ i, V i) := (condChain M {c} {y} (A ∪ {t}) w).symm
      simp only [singleton_union] at hh
      have eq (w : ∀ i, V i) :
          cond M.joint {c} (A ∪ {t}) w * cond M.joint {y} (insert c (A ∪ {t})) w =
            cond M.joint (insert c {y}) (A ∪ {t}) w := by
        simpa only [Finset.pair_comm] using hh w
      simp only [eq]
      exact sumCond M (by simp [ha, ht, hy]) _
    have term (v : V c) :
        cond M.joint (insert c A) (B ∪ {t}) (Function.update z c v) *
          (cond M.joint B ∅ (Function.update z c v) *
            response M.joint (insert c A) t y (Function.update z c v)) =
        (cond M.joint A (B ∪ {t}) z * cond M.joint B ∅ z) *
          ∑ u : V t, cond M.joint {t} ∅ (Function.update z t u) *
            (cond M.joint {c} (A ∪ {t}) (Function.update (Function.update z t u) c v) *
            cond M.joint {y} (insert c (A ∪ {t})) (Function.update (Function.update z t u) c v)) := by
      have hh := condChain M A {c} (B ∪ {t}) (Function.update z c v)
      rw [singleton_union] at hh
      rw [hh, cfull, afix, bfix]
      simp only [response, mul_sum]
      apply sum_congr rfl
      intro u _
      rw [ptfix, cf, Function.update_comm ht]
      rw [insert_union]
      ring
    simp only [term, ← mul_sum]
    rw [sum_comm]
    simp only [← mul_sum, total]
    unfold response
    ring

/-- Either alternative of D for B permits deletion. -/
theorem delete_B (hG : Acyclic G) (M : Model G V)
    {A B : Finset ι} {c t y : ι} (ha : c ∉ A) (hb : c ∉ B)
    (ht : c ≠ t) (hy : c ≠ y)
    (hd : DSep G A {c} (B ∪ {t}) ∨ DSep G {t} {c} B)
    (x : ∀ i, V i) :
    score21 M.joint A (insert c B) t y x = score21 M.joint A B t y x := by
  unfold score21
  rw [union_insert, sum_off_insert (by simp [ha, hb])]
  apply sum_congr rfl
  intro z _
  simp only [response_update M.joint ha hy, ← mul_assoc, ← sum_mul]
  apply congrArg (· * response M.joint A t y z)
  have hh := eliminatePair M (A := B) (D := ∅) (Y := A) (E := B ∪ {t})
    (c := c) (by simp [hb]) (by simp [ha, hb, ht])
  have eq (w : ∀ i, V i) :
      cond M.joint A (insert c B ∪ {t}) w * cond M.joint (insert c B) ∅ w =
        cond M.joint (insert c B) ∅ w * cond M.joint A (insert c (B ∪ {t})) w := by
    rw [insert_union, mul_comm]
  simp only [eq]
  rw [mul_comm (cond M.joint A (B ∪ {t}) z)]
  apply hh
  rcases hd with hd | hd
  · left; intro w
    exact markov hG M hd w
  · right; intro w
    rw [union_empty, union_comm B]
    exact (markov hG M hd.symm w).symm

/-- Total probability, summing a whole block of variables. -/
theorem sum_total_set (M : Model G V) {U B D : Finset ι}
    (h : Disjoint B (U ∪ D)) (x : ∀ i, V i) :
    (∑ z ∈ off B x, cond M.joint B D z * cond M.joint U (B ∪ D) z) =
      cond M.joint U D x := by
  have chain (z : ∀ i, V i) := (condChain M B U D z).symm
  simp only [chain]
  have eq (z : ∀ i, V i) (hz : z ∈ off B x) :
      marg M.joint D z = marg M.joint D x := by
    apply marg_congr
    intro i hi
    exact (mem_filter.mp hz).2 i (fun hb => disjoint_left.mp h hb (mem_union_right _ hi))
  simp only [cond, union_assoc]
  rw [show U ∪ (B ∪ D) = B ∪ (U ∪ D) by ac_rfl]
  trans ∑ z ∈ off B x, marg M.joint (B ∪ (U ∪ D)) z / marg M.joint D x
  · apply sum_congr rfl
    intro z hz
    rw [eq z hz]
  · rw [← sum_div, sumMargSet M.joint h x]

end Algebra
section Bindings
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
variable {t y : Fin n} {R : Fin 4 → Finset (Fin n)}

private theorem eval_score21 (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = score21 P (R 2) (R 3) t y x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, biUnion_empty,
    hr.treatment, hr.outcome]
  change (∑ z ∈ off (R 2 ∪ R 3) x, cond P (R 2) ({t} ∪ R 3) z *
    (cond P (R 3) ∅ z * ∑ w ∈ off {t} z,
      cond P {t} ∅ w * cond P {y} ({t} ∪ R 2) w)) = _
  simp only [union_comm ({t} : Finset (Fin n))]
  unfold score21 response
  apply sum_congr rfl
  intro z _
  rw [show ({t} : Finset (Fin n)) = insert t ∅ by rfl,
    sum_off_insert (notMem_empty t), off_empty, sum_singleton]

private theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  have hh (i j : Fin 4) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_,?_,?_,hh 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.treatment] using hh 0 3 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)
  · simpa [hr.outcome] using hh 1 3 (by decide)

private theorem removed (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have hsub (j : Fin 4) : remove R i v j ⊆ R j := by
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
    DSep G {y} {v} ((R 2 \ {v}) ∪ {t}) ∨
      DSep G (insert t (R 3)) {v} (R 2 \ {v}) := by
  have h0 : isolateRole R 0 v 0 = {t} := (removed hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (removed hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = R 3 := by
    change Function.update R 2 (R 2 \ {v}) 3 = _
    rw [Function.update_of_ne (by decide)]
  have h4 : isolateRole R 0 v 4 = {v} := Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0, h1, h2, h3, h4, union_comm]

private theorem dropB_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
    DSep G (R 2) {v} ((R 3 \ {v}) ∪ {t}) ∨ DSep G {t} {v} (R 3 \ {v}) := by
  have h0 : isolateRole R 1 v 0 = {t} := (removed hr 1 v).treatment
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0, h2, h3, h4, union_comm]

/-- Every permitted removal preserves the value on every positive model. -/
theorem removal_preserves (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_score21 hr, eval_score21 (removed hr i v)]
  obtain ⟨_, hta, htb, hya, hyb, hab⟩ := apart hr
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    change score21 _ _ _ _ _ _ =
      score21 _ (Function.update R 2 (R 2 \ {v}) 2)
        (Function.update R 2 (R 2 \ {v}) 3) _ _ _
    rw [Function.update_self, Function.update_of_ne (by decide)]
    have hh := delete_A hG M (by simp : v ∉ R 2 \ {v}) (disjoint_left.mp hab hv)
      (ne_of_mem_of_not_mem hv hta) (ne_of_mem_of_not_mem hv hya)
      (fun e => hta (sdiff_subset e)) ((dropA_iff G hr v).mp hd) x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh
  · change v ∈ R 3 at hv
    change score21 _ _ _ _ _ _ =
      score21 _ (Function.update R 3 (R 3 \ {v}) 2)
        (Function.update R 3 (R 3 \ {v}) 3) _ _ _
    rw [Function.update_self, Function.update_of_ne (by decide)]
    have hh := delete_B hG M (disjoint_left.mp hab.symm hv) (by simp : v ∉ R 3 \ {v})
      (ne_of_mem_of_not_mem hv htb) (ne_of_mem_of_not_mem hv hyb) ((dropB_iff G hr v).mp hd) x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh

/-- In particular, validity transfers to the binding with a removed variable. -/
theorem valid_remove (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (h : SetFormula.ValidAll G (F.bindSets R) t y) :
    SetFormula.ValidAll G (F.bindSets (remove R i v)) t y := by
  intro card M x
  rw [← removal_preserves hG hr i v hv hd, h card M x]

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


/-- A reduced binding is one with no permitted single-variable removal. -/
def Reduced21 (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) : Prop :=
  ∀ i : Fin 2, ∀ v ∈ R i.succ.succ, ¬ (D i).HoldsSets G (isolateRole R i v)

/-- The remaining obligation can be restricted to reduced bindings. -/
theorem necessary_of_reduced
    (core : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Reduced21 G R →
      (GraphCond.or C.sets
        (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
          (GraphCond.via 0 W_2 ![[0], [1], [2], [4]] H_2))) n G R) :
    Formula.SetNecessary F H := by
  intro n G hG R t y hr hv
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i, v, hin, hd⟩ := rem
      apply GraphCond.Pruned.step R i v hin hd
      exact ih _ ((size_remove i v hin).trans_eq hm) (remove R i v) (removed hr i v)
        (valid_remove hG hr i v hin hd hv) rfl
    · apply GraphCond.Pruned.base
      apply core n G hG R t y hr hv
      intro i v hin hd
      exact rem ⟨i, v, hin, hd⟩

end Bindings

-- The accepted necessity proof of the first simpler formula is copied here.
namespace StepOne
/-- The shape: (sum_{a, b} P(a | b, t) P(b) P(y | a)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.prob 1 {2}))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[under T])) ∨ ((T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ (T ∈ An(B) in G) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [0] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [2] [0] [3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], [0]⟩ [2] [0] []))))))))

/-- When a variable `C` may be removed, from A: (({Y} ⊥ {C} | {A} in G) ∨ ({C} ⊥ {T, B} | {A} in G)); from B: (({T} ⊥ {C} | {B} in G) ∨ ({A} ⊥ {C} | {B, T} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2]) (.dsep ⟨[], []⟩ [4] [0, 3] [2])), (.or (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [3, 0]))]
-- Shape 06, necessity with set-valued roles.
-- necessary_pre handles both causal and noncausal cases with no descendant of T in B.
-- necessary_of_post reduces the general result to reduced bindings with a descendant in B.
-- The last section proves this case by considering subgraphs at the treatment
-- and coupling models of two such subgraphs at their treatment tables.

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

private theorem reach_rank_strict {n : ℕ} {G : Graph (Fin n)} {rank : Fin n → ℕ}
    (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {s v : Fin n} (p : Reach G s v) (hsv : s ≠ v) : rank s < rank v := by
  cases p with
  | refl => exact (hsv rfl).elim
  | tail p he => exact (reach_rank hRank p).trans_lt (hRank _ _ he)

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

private theorem reach_under_of_no_through {n : ℕ} {G : Graph (Fin n)}
    (S : Finset (Fin n)) {s v : Fin n} (p : Reach G s v)
    (hS : ∀ u ∈ S, ¬ (Reach G s u ∧ Reach G u v)) :
    Reach (under G S) s v := by
  rcases reach_under_or_through S p with ph | ⟨u, hu, hs, hv⟩
  · exact ph
  · exact (hS u hu ⟨hs, hv⟩).elim

private theorem reach_from_sink {n : ℕ} {G : Graph (Fin n)} {s v : Fin n}
    (hs : ∀ i, s ∉ G i) (p : Reach G s v) : s = v := by
  rcases p.cases_head with h | ⟨i, hi, _⟩
  · exact h
  · exact (hs i hi).elim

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
    {t y : Fin n} {A B : Finset (Fin n)}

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
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x,
    cond P A (insert t B) z * (cond P B ∅ z * cond P {y} A z)

private theorem eval_score {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = score P t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion,
    hr.treatment, hr.outcome, score, ← insert_eq]
  unfold off
  apply sum_congr _ (fun _ _ => rfl)
  ext
  simp only [mem_filter]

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

private theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G {y} {v} A ∨ DSep G {v} (insert t B) A)
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) B x = score M.joint t y A B x := by
  have htB : v ∉ insert t B := by simp [ht,hb]
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]
  unfold score
  rw [insert_union, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [const_cond M.joint hb (notMem_empty v)]
  rcases hd with hd | hd
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v A) w = cond M.joint {y} A w :=
      globalMarkov hG M hd w
    simp only [he, const_cond M.joint hyv ha, ← sum_mul]
    rw [sum_cond_added _ _ _ ha htB]
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {v} (A ∪ insert t B) w = cond M.joint {v} A w := by
      rw [union_comm]
      exact globalMarkov hG M hd w
    simp only [chain M A (insert t B) v, he, const_cond M.joint ha htB]
    rw [← tot M {y} A hyv ha z, mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

private theorem delB (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G {t} {v} B ∨ DSep G A {v} (insert t B))
    (x : ∀ i, Fin (card i)) :
    score M.joint t y A (insert v B) x = score M.joint t y A B x := by
  have htB : v ∉ insert t B := by simp [ht,hb]
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]
  unfold score
  rw [union_insert, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [const_cond M.joint hyv ha, insert_comm t v]
  rcases hd with hd | hd
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {v} B w = cond M.joint {v} (insert t B) w :=
      (globalMarkov hG M hd.symm w).symm
    simp only [chain M B ∅ v, union_empty, he, const_cond M.joint hb (notMem_empty v)]
    rw [← tot M A (insert t B) ha htB z, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint A (insert v (insert t B)) w = cond M.joint A (insert t B) w :=
      globalMarkov hG M hd w
    simp only [he, const_cond M.joint ha htB, ← mul_sum, ← sum_mul]
    rw [sum_cond_added _ _ _ hb (notMem_empty v)]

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

private theorem removed (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have hsub (j : Fin 4) : remove R i v j ⊆ R j := by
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
    DSep G {y} {v} (R 2 \ {v}) ∨ DSep G {v} (insert t (R 3)) (R 2 \ {v}) := by
  have h0 : isolateRole R 0 v 0 = {t} := by
    change remove R 0 v 0 = _
    exact (removed hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (removed hr 0 v).outcome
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
    DSep G {t} {v} (R 3 \ {v}) ∨ DSep G (R 2) {v} (insert t (R 3 \ {v})) := by
  have h0 : isolateRole R 1 v 0 = {t} := (removed hr 1 v).treatment
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h2,h3,h4, union_comm]

-- Both alternatives for each of the two roles give equality for every
-- model, even when the set left after deleting the variable is empty.
theorem removal_preserves (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_score hr, eval_score (removed hr i v)]
  obtain ⟨_,hta,htb,hya,hyb,hab⟩ := apart hr
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    change score _ _ _ _ _ _ =
      score _ _ _ (Function.update R 2 (R 2 \ {v}) 2) (Function.update R 2 (R 2 \ {v}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have hh := delA hG M (by simp : v ∉ R 2 \ {v}) (disjoint_left.mp hab hv)
      (ne_of_mem_of_not_mem hv hta) (ne_of_mem_of_not_mem hv hya) ((dropA_iff G hr v).mp hd) x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh
  · change v ∈ R 3 at hv
    change score _ _ _ _ _ _ =
      score _ _ _ (Function.update R 3 (R 3 \ {v}) 2) (Function.update R 3 (R 3 \ {v}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have hh := delB hG M (disjoint_left.mp hab.symm hv) (by simp : v ∉ R 3 \ {v})
      (ne_of_mem_of_not_mem hv htb) (ne_of_mem_of_not_mem hv hyb) ((dropB_iff G hr v).mp hd) x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh

def Reduced (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  (∀ v ∈ A, ¬ DSep G {y} {v} (A \ {v}) ∧ ¬ DSep G {v} (insert t B) (A \ {v})) ∧
  (∀ v ∈ B, ¬ DSep G {t} {v} (B \ {v}) ∧ ¬ DSep G A {v} (insert t (B \ {v})))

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

theorem reduce_necessary (hG : Acyclic G)
    (base : ∀ R : Fin 4 → Finset (Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y →
      Reduced G t y (R 2) (R 3) → C.HoldsSets G R)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    Crit.Pruned C D G R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply Crit.Pruned.step R i v hin hd
      refine ih _ ((size_remove i v hin).trans_eq hm) (removed hr i v) ?_ rfl
      intro card M x
      rw [← removal_preserves hG hr i v hin hd, hv card M x]
    · apply Crit.Pruned.base
      refine base R hr hv ⟨?_,?_⟩
      · intro v h
        exact not_or.mp (fun hh => rem ⟨0,v,h,(dropA_iff G hr v).mpr hh⟩)
      · intro v h
        exact not_or.mp (fun hh => rem ⟨1,v,h,(dropB_iff G hr v).mpr hh⟩)

theorem criterion_iff (G : Graph (Fin n)) (hr : Binding R t y) :
    C.HoldsSets G R ↔
    (t ∉ ancestors G {y} ∧ DSep G (R 2) {y} ∅) ∨
    (t ∉ ancestors G {y} ∧ DSep G (R 2) {t} (R 3)) ∨
    (t ∈ ancestors G {y} ∧ DSep G {y} {t} (R 2) ∧
      t ∉ ancestors G (R 3) ∧ DSep (under G {t}) (R 2) {t} (R 3)) ∨
    (t ∈ ancestors G {y} ∧ DSep G {y} {t} (R 2) ∧
      t ∈ ancestors G (R 3) ∧ DSep G (R 2) (R 3) {t} ∧ DSep (under G {t}) (R 2) {t} ∅) := by
  simp [C, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment, hr.outcome]

end Sets
-- Copy witnesses and noisy transmission, adapted from the single-role proof.
private theorem iterParents_path {n : ℕ} (H : Graph (Fin n)) (y : Fin n)
    (m : ℕ) {t : Fin n} (ht : t ∈ (addParents H)^[m] {y}) :
    Relation.ReflTransGen (fun p c => p ∈ H c) t y := by
  induction m generalizing t with
  | zero =>
    have : t = y := mem_singleton.mp ht
    subst t
    exact .refl
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at ht
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at ht
    rcases ht with ht | ⟨c, hc, he⟩
    · exact ih ht
    · exact (Relation.ReflTransGen.single he).trans (ih hc)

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
  rowsEqual : ∀ i, model.cpt i (x 0) (x 0 i) = model.cpt i (x 1) (x 1 i)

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
  refine ⟨⟨card, M, x, ?_, ?_, hroot, hobs, ?_⟩⟩
  · intro i hi
    exact ite_eq_right (fun h : R i => h.1 hi)
  · intro i hi hp e
    have he := congrArg Fin.val e
    simp [x, show R i from ⟨hi, hp⟩] at he
  · intro i
    change f i (x 0) (x 0 i) = f i (x 1) (x 1 i)
    by_cases hi : i = s
    · simp [f, hi]
    · simp [f, hi, hpred 0 i hi, hpred 1 i hi]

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

private theorem enough_mass_precise (n : ℕ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ k : ℕ, k ≤ n → (127 / 128 : ℝ) < q ^ k := by
  let e : ℝ := 1 / (128 * ((n : ℝ) + 1))
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hd : 0 < 128 * ((n : ℝ) + 1) := by linarith
  have he : 0 < e := one_div_pos.mpr hd
  have heHalf : e ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨1 - e, by linarith, by linarith, ?_⟩
  intro k hk
  have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
  have hke : (k : ℝ) * e < 1 / 128 := by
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

private noncomputable def stageChance (u v : Fin 2) : ℝ :=
  if u = v then 3 / 4 else 1 / 4

private theorem stageChance_pos (u v : Fin 2) : 0 < stageChance u v := by
  unfold stageChance
  split_ifs <;> norm_num

private structure StageWitness {n : ℕ} (G : Graph (Fin n)) (t : Fin n)
    (D : Finset (Fin n)) where
  card : Fin n → ℕ
  model : Model G (fun i => Fin (card i))
  x : Fin 2 → Fin 2 → ∀ i, Fin (card i)
  treatmentVal : ∀ u v, (x u v t).val = u.val
  outcomeVal : ∀ u v i, i ∈ D → (x u v i).val = v.val
  same : ∀ u w v i, i ≠ t → x u v i = x w v i
  outcomeCard : ∀ i ∈ D, card i = 2
  doMass : ∀ u v, (127 / 128 : ℝ) * stageChance u v < model.doJoint {t} (x u v) (x u v)
  obsMass : ∀ u v, (127 / 256 : ℝ) * stageChance u v < model.joint (x u v)

private theorem stageWitness {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    {t a : Fin n} (hta : t ≠ a) (p : t ∈ G a)
    (W : Finset (Fin n)) (hW : ∀ i ∈ W, Reach G a i) :
    Nonempty (StageWitness G t W) := by
  classical
  obtain ⟨rank, hr⟩ := hG
  let U (i : Fin n) := i = t
  let D (i : Fin n) := Reach G a i
  let R (i : Fin n) := U i ∨ D i
  have htU : U t := rfl
  have haD : D a := .refl
  have noU {i : Fin n} (hi : D i) : ¬ U i := by
    intro h
    change i = t at h
    subst i
    exact (not_lt_of_ge (reach_rank hr hi)) (hr a t p)
  have existsParent (i : Fin n) (hi : R i) (hit : i ≠ t) :
      ∃ j ∈ G i, ((i = a ∨ U i) ∧ U j) ∨ (i ≠ a ∧ D i ∧ D j) := by
    by_cases hie : i = a
    · subst i
      exact ⟨t, p, Or.inl ⟨Or.inl rfl, rfl⟩⟩
    · rcases hi with hu | hd
      · exact (hit hu).elim
      · rcases hd.cases_tail with e | ⟨j, hp, he⟩
        · exact (hie e).elim
        · exact ⟨j, he, Or.inr ⟨hie, hd, hp⟩⟩
  let card (i : Fin n) := if R i then 2 else 1
  have hc (i : Fin n) : 0 < card i := by
    dsimp [card]
    split_ifs <;> decide
  let x (u v : Fin 2) (i : Fin n) : Fin (card i) :=
    if hi : R i then ⟨(if U i then u else v).val, by
        rw [show card i = 2 by simp [card, hi]]
        exact (if U i then u else v).isLt⟩ else ⟨0, hc i⟩
  have hxU (u v : Fin 2) {i : Fin n} (hi : U i) : (x u v i).val = u.val := by
    simp [x, hi, show R i from Or.inl hi]
  have hxD (u v : Fin 2) {i : Fin n} (hi : D i) : (x u v i).val = v.val := by
    simp [x, noU hi, show R i from Or.inr hi]
  let prediction (i : Fin n) (z : ∀ j, Fin (card j)) : Fin (card i) :=
    if hi : R i ∧ i ≠ t then
      ⟨(z (existsParent i hi.1 hi.2).choose).val, by
        have hpar := (existsParent i hi.1 hi.2).choose_spec.2
        have hR : R (existsParent i hi.1 hi.2).choose :=
          hpar.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2.2)
        simpa [card, hR, hi.1] using (z (existsParent i hi.1 hi.2).choose).isLt⟩
    else ⟨0, hc i⟩
  have hpA (u v : Fin 2) : (prediction a (x u v)).val = u.val := by
    have hh : R a ∧ a ≠ t := ⟨Or.inr haD, hta.symm⟩
    simp only [prediction, dite_eq_left hh]
    rcases (existsParent a hh.1 hh.2).choose_spec.2 with hp | hp
    · exact hxU u v hp.2
    · exact (hp.1 rfl).elim
  have hpred (u v : Fin 2) (i : Fin n) (hit : i ≠ t) (hia : i ≠ a) :
      prediction i (x u v) = x u v i := by
    apply Fin.ext
    by_cases hi : R i
    · have hh : R i ∧ i ≠ t := ⟨hi, hit⟩
      simp only [prediction, dite_eq_left hh]
      rcases (existsParent i hh.1 hh.2).choose_spec.2 with hp | hp
      · rw [hxU u v hp.2, hxU u v (hp.1.resolve_left hia)]
      · rw [hxD u v hp.2.2, hxD u v hp.2.1]
    · simp [prediction, x, hi]
  obtain ⟨q, hq, hq1, hlarge⟩ := enough_mass_precise n
  let qAt (i : Fin n) : ℝ := if i = a then 1 / 2 else q
  have hqAt (i : Fin n) : 0 < qAt i ∧ qAt i < 1 := by
    by_cases hi : i = a
    · norm_num [qAt, hi]
    · simpa [qAt, hi] using And.intro hq hq1
  let f (i : Fin n) (z : ∀ j, Fin (card j)) (v : Fin (card i)) : ℝ :=
    if i = t then 1 / (card i : ℝ)
    else (if v = prediction i z then qAt i else 0) + (1 - qAt i) / (card i : ℝ)
  let M : Model G (fun i => Fin (card i)) := {
    cpt := f
    local_ := by
      intro i z w e
      have hpred' : prediction i z = prediction i w := by
        by_cases hi : R i ∧ i ≠ t
        · simp only [prediction, dite_eq_left hi, Fin.mk.injEq]
          exact congrArg Fin.val (e _ (existsParent i hi.1 hi.2).choose_spec.1)
        · simp only [prediction, dite_eq_right hi]
      funext v
      simp [f, hpred']
    pos := by
      intro i z v
      have hp : 0 < (1 - qAt i) / (card i : ℝ) :=
        div_pos (sub_pos.mpr (hqAt i).2) (Nat.cast_pos.mpr (hc i))
      dsimp [f]
      split_ifs <;> try linarith [(hqAt i).1]
      exact one_div_pos.mpr (Nat.cast_pos.mpr (hc i))
    norm := by
      intro i z
      have hc' : (card i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hc i).ne'
      by_cases hi : i = t
      · subst i
        simp [f, hc']
      · simp [f, hi, Finset.sum_add_distrib]
        rw [mul_comm (card i : ℝ), div_mul_cancel₀ _ hc']
        ring
  }
  have hA (u v : Fin 2) : M.cpt a (x u v) (x u v a) = stageChance u v := by
    have hdiff : x u v a = prediction a (x u v) ↔ v = u := by
      rw [← Fin.val_inj, hxD u v haD, hpA u v, Fin.val_inj]
    have ha : card a = 2 := ite_eq_left (Or.inr haD)
    change f a (x u v) (x u v a) = _
    by_cases huv : u = v
    · have he := hdiff.mpr huv.symm
      simp only [f, ite_eq_right hta.symm, ite_eq_left he, qAt, ite_true,
        ha, stageChance, ite_eq_left huv]
      norm_num
    · have he := fun he => huv (hdiff.mp he).symm
      simp only [f, ite_eq_right hta.symm, ite_eq_right he, qAt, ite_true,
        ha, stageChance, ite_eq_right huv]
      norm_num
  have hdo (u v : Fin 2) :
      (127 / 128 : ℝ) * stageChance u v < M.doJoint {t} (x u v) (x u v) := by
    unfold Model.doJoint
    rw [ite_eq_left (fun _ _ => rfl)]
    let S : Finset (Fin n) := univ \ {t}
    have ha : a ∈ S := by simp [S, hta.symm]
    rw [← Finset.mul_prod_erase S _ ha, hA]
    have hl : q ^ (S.erase a).card ≤ ∏ i ∈ S.erase a, M.cpt i (x u v) (x u v i) := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => hq.le) (fun i hi => ?_)
      have hi' : i ≠ a ∧ i ≠ t := by simpa [S] using hi
      change q ≤ f i (x u v) (x u v i)
      rw [show f i (x u v) (x u v i) = q + (1 - q) / (card i : ℝ) by
        simp [f, hi'.2, hpred u v i hi'.2 hi'.1, qAt, hi'.1]]
      exact le_add_of_nonneg_right
        (div_nonneg (sub_nonneg.mpr hq1.le) (Nat.cast_nonneg _))
    rw [mul_comm (127 / 128 : ℝ)]
    exact mul_lt_mul_of_pos_left
      ((hlarge _ (by simpa using Finset.card_le_univ (S.erase a))).trans_le hl)
      (stageChance_pos u v)
  have hobs (u v : Fin 2) : (127 / 256 : ℝ) * stageChance u v < M.joint (x u v) := by
    have ht : card t = 2 := ite_eq_left (Or.inl htU)
    have hval : M.cpt t (x u v) (x u v t) = 1 / 2 := by
      change f t (x u v) (x u v t) = _
      norm_num [f, ht]
    have he : M.joint (x u v) = (1 / 2) * M.doJoint {t} (x u v) (x u v) := by
      unfold Model.joint Model.doJoint
      rw [ite_eq_left (fun _ _ => rfl), ← Finset.erase_eq,
        ← Finset.mul_prod_erase univ _ (Finset.mem_univ t), hval]
    rw [he]
    linarith [hdo u v]
  exact ⟨⟨card, M, x, fun u v => hxU u v htU, fun u v i hi => hxD u v (hW i hi),
    (by intro u w v i hi; simp [x, show ¬ U i from hi]),
    fun i hi => ite_eq_left (Or.inr (hW i hi)), hdo, hobs⟩⟩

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

private theorem agree_anti {n : ℕ} {card : Fin n → ℕ}
    {S D : Finset (Fin n)} (h : S ⊆ D) (z : ∀ i, Fin (card i)) :
    agree D z ⊆ agree S z :=
  fun _ hw => mem_agree.mpr (fun i hi => mem_agree.mp hw i (h hi))

section Obstacles

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

private theorem weight_sum (P : (∀ i, Fin (card i)) → ℝ) (hp : ∀ w, 0 < P w)
    (ha : t ∉ A) (hab : Disjoint A B) (z : ∀ i, Fin (card i)) :
    ∑ w ∈ off (A ∪ B) z, cond P A (insert t B) w * cond P B ∅ w = 1 := by
  classical
  have hpos (H : Finset (Fin n)) : 0 < marg P H z := marg_pos (fun w => (hp w).le) H (hp z)
  induction A using Finset.induction_on with
  | empty =>
    have he (w : ∀ i, Fin (card i)) : cond P ∅ (insert t B) w = 1 := by
      simp only [cond, empty_union]
      exact div_self (marg_pos (fun v => (hp v).le) _ (hp w)).ne'
    simp only [he, one_mul, empty_union]
    clear he hab
    induction B using Finset.induction_on with
    | empty => simp [off_empty, cond, (hpos ∅).ne']
    | @insert v B hv ih =>
      rw [sum_off_insert hv]
      simp only [sum_cond_added P B ∅ hv (notMem_empty _)]
      exact ih
  | @insert v A hv ih =>
    rw [disjoint_insert_left] at hab
    have hvt : v ≠ t := by rintro rfl; exact ha (mem_insert_self _ _)
    rw [insert_union, sum_off_insert (by simp [hv,hab.1])]
    simp only [const_cond P hab.1 (notMem_empty v), ← sum_mul,
      sum_cond_added P A (insert t B) hv (by simp [hvt,hab.1])]
    exact ih (fun h => ha (mem_insert_of_mem h)) hab.2

private theorem score_trivial_A (hG : Acyclic G) (hr : Binding R t y)
    (hA : ∀ i ∈ R 2, card i = 1)
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = marg M.joint {y} x := by
  obtain ⟨_,hta,_,hya,hyb,hab⟩ := apart hr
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
  rw [eval_score hr, score, ← one_mul (marg _ _ x), ← weight_sum _ (joint_pos M) hta hab x, sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [mul_assoc]
  have hwy : w y = x y := by
    simp only [off, mem_filter, mem_univ, true_and] at hw
    exact hw y (by simp [hya,hyb])
  have hy : cond M.joint {y} (R 2) w = marg M.joint {y} x := by
    rw [cond, he, hz, div_one]
    exact marg_congr _ _ (by simpa using hwy)
  rw [hy]

theorem no_directed_path_avoiding_A (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    t ∉ ancestors (under G (R 2)) {y} := by
  classical
  intro hpath
  obtain ⟨hty,hta,_,hya,_,_⟩ := apart hr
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
    W.different y hya (iterParents_path H y _ hpath)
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

theorem no_common_source_avoiding_T_and_B (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (s : Fin n) :
    let H := under G (insert t (R 3))
    ¬ (s ∈ ancestors H {t} ∧ s ∈ ancestors H (R 2) ∧ s ∈ ancestors H {y}) := by
  classical
  dsimp only
  rintro ⟨ht, ha, hy⟩
  obtain ⟨hty,_,htb,_,hyb,hab⟩ := apart hr
  let A := R 2
  let B := R 3
  let H := under G (insert t B)
  obtain ⟨a, haA, hpa⟩ := (mem_ancestors_iff_reaches _ _ _).mp ha
  have hs : s ∉ B := by
    intro hs
    have e := reach_from_sink (G := H) (s := s)
      (fun i hi => (mem_sdiff.mp hi).2 (mem_insert_of_mem hs)) (iterParents_path H t _ ht)
    exact htb (e ▸ hs)
  have hsub : H.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hH : Acyclic H := by
    obtain ⟨rank, hrank⟩ := hG
    exact ⟨rank, fun i j hj => hrank i j (hsub i hj)⟩
  have htH (j : Fin n) : t ∉ H j := fun h => (mem_sdiff.mp h).2 (by simp)
  obtain ⟨W⟩ := copyWitness H s B hs
    (fun i j hi hj => (mem_sdiff.mp hj).2 (mem_insert_of_mem hi))
  let card := W.card
  let M := W.model
  let x := W.x
  have hdt : x 0 t ≠ x 1 t :=
    W.different t htb (iterParents_path H t _ ht)
  have hda : x 0 a ≠ x 1 a :=
    W.different a (disjoint_left.mp hab haA) hpa
  have hdy : x 0 y ≠ x 1 y :=
    W.different y hyb (iterParents_path H y _ hy)
  have hf (w : ∀ i, Fin (card i)) : 0 ≤ M.joint w :=
    Finset.prod_nonneg fun i _ => (M.pos i w (w i)).le
  have hn : ∑ w, M.joint w = 1 := by
    rw [← M.doJoint_empty (x 0), M.sum_doJoint hH]
  have hA : (3 / 4 : ℝ) < cond M.joint A (insert t B) (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (W.obsMass 1) (W.obsMass 0) (fun h => hdt (h t (by simp)))
  have hY : (3 / 4 : ℝ) < cond M.joint {y} A (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (W.obsMass 1) (W.obsMass 0) (fun h => hda (h a haA))
  have hB : cond M.joint B ∅ (x 1) = 1 := by
    have he : marg M.joint B (x 1) = marg M.joint ∅ (x 1) := by
      unfold marg
      apply sum_congr _ (fun _ _ => rfl)
      ext w
      simp only [mem_filter, mem_univ, true_and, notMem_empty, false_implies, implies_true,
        iff_true]
      intro i hi
      have hc : card i = 1 := W.oneCard i hi
      exact (show Subsingleton (Fin (card i)) by rw [hc]; infer_instance).elim _ _
    simp [cond, he, marg_empty, hn]
  have hformula : (9 / 16 : ℝ) < (F.bindSets R).eval M.joint (x 1) := by
    rw [eval_score hr, score]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (a := x 1) (f := fun w =>
      cond M.joint A (insert t B) w * (cond M.joint B ∅ w * cond M.joint {y} A w)) ?_ ?_)
    · rw [hB, one_mul]
      have h := mul_lt_mul hA hY.le (by norm_num) (by linarith : 0 ≤ cond M.joint A (insert t B) (x 1))
      linarith
    · intro w _
      have hnonneg (S D : Finset (Fin n)) : 0 ≤ cond M.joint S D w := by
        unfold cond
        exact div_nonneg (Finset.sum_nonneg fun v _ => hf v)
          (Finset.sum_nonneg fun v _ => hf v)
      exact mul_nonneg (hnonneg _ _) (mul_nonneg (hnonneg _ _) (hnonneg _ _))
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

private theorem eval_le_one_sub_summand_deficit
    (P : (∀ i, Fin (card i)) → ℝ) (hp : ∀ w, 0 < P w) (hr : Binding R t y)
    (z : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P z ≤
      1 - cond P (R 2) (insert t (R 3)) z * (cond P (R 3) ∅ z * (1 - cond P {y} (R 2) z)) := by
  classical
  obtain ⟨_,hat,_,_,_,hab⟩ := apart hr
  let A := R 2
  let B := R 3
  let wgt (w : ∀ i, Fin (card i)) := cond P A (insert t B) w * cond P B ∅ w
  let out (w : ∀ i, Fin (card i)) := cond P {y} A w
  let S := off (A ∪ B) z
  have hpos (D : Finset (Fin n)) (w : ∀ i, Fin (card i)) : 0 < marg P D w :=
    marg_pos (fun v => (hp v).le) D (hp w)
  have hcond (U D : Finset (Fin n)) (w : ∀ i, Fin (card i)) :
      0 ≤ cond P U D w ∧ cond P U D w ≤ 1 := by
    unfold cond
    refine ⟨div_nonneg (hpos _ _).le (hpos _ _).le, (div_le_one (hpos _ _)).mpr ?_⟩
    rw [marg_eq_agree, marg_eq_agree]
    exact sum_le_sum_of_subset_of_nonneg (agree_anti subset_union_right w)
      (fun v _ _ => (hp v).le)

  have hsum : ∑ w ∈ S, wgt w = 1 := weight_sum P hp hat hab z
  have hnonneg (w : ∀ i, Fin (card i)) : 0 ≤ wgt w * (1 - out w) :=
    mul_nonneg (mul_nonneg (hcond _ _ _).1 (hcond _ _ _).1)
      (sub_nonneg.mpr (hcond _ _ _).2)
  have hsingle := Finset.single_le_sum (s := S) (a := z)
    (fun w _ => hnonneg w) (by simp [S, off])
  simp only [mul_sub, mul_one, sum_sub_distrib, hsum] at hsingle
  have hval : (F.bindSets R).eval P z = ∑ w ∈ S, wgt w * out w := by

    rw [eval_score hr, score]
    exact sum_congr rfl fun w _ => (mul_assoc _ _ _).symm
  rw [hval]
  have he : wgt z * out z = cond P A (insert t B) z * (cond P B ∅ z * out z) :=
    mul_assoc _ _ _
  rw [he] at hsingle
  simp only [mul_sub, mul_one]
  linarith

-- A noisy copy just after T cannot feed A, B and Y simultaneously.
-- The first stage uses T alone, so the assignments at fixed second-stage
-- value agree on the entire set B even if B has many elements.
theorem no_shared_child (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    {s a b : Fin n} (hpa : t ∈ G s) (haA : a ∈ R 2) (hbB : b ∈ R 3)
    (hsa : Reach G s a) (hsb : Reach G s b) (hsy : Reach G s y) : False := by
  classical
  obtain ⟨hty,hta,htb,hya,hyb,hab⟩ := apart hr
  have hay' := ne_of_mem_of_not_mem haA hya
  have hby := ne_of_mem_of_not_mem hbB hyb
  let A := R 2
  let B := R 3
  have hts : t ≠ s := by
    obtain ⟨rank,hh⟩ := hG
    exact fun e => (ne_of_lt (hh s t hpa)) (congrArg rank e)
  let D : Finset (Fin n) := {a, b, y}
  have haD : a ∈ D := by simp [D]
  have hbD : b ∈ D := by simp [D]
  have hyD : y ∈ D := by simp [D]
  obtain ⟨W⟩ := stageWitness G hG hts hpa D (by
    intro i hi
    simp only [D, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact hsa
    · exact hsb
    · exact hsy)
  let P := W.model.joint
  let x := W.x
  let z := Function.update (x 1 0) y (x 1 1 y)
  have hza : (z a).val = 0 := by
    dsimp only [z]
    rw [Function.update_of_ne (show a ≠ y from hay')]
    exact W.outcomeVal 1 0 a haD
  have hzb : (z b).val = 0 := by
    dsimp only [z]
    rw [Function.update_of_ne (show b ≠ y from hby)]
    exact W.outcomeVal 1 0 b hbD
  have hzy : (z y).val = 1 := by
    dsimp only [z]
    rw [Function.update_self]
    exact W.outcomeVal 1 1 y hyD
  have hzt : (z t).val = 1 := by
    dsimp only [z]
    rw [Function.update_of_ne (show t ≠ y from hty)]
    exact W.treatmentVal 1 0
  have hp (w : ∀ i, Fin (W.card i)) : 0 < P w :=
    Finset.prod_pos (fun i _ => W.model.pos i w (w i))
  have hnorm : ∑ w, P w = 1 := by
    rw [show P = W.model.joint from rfl, ← W.model.doJoint_empty z, W.model.sum_doJoint hG]
  have hpos (S : Finset (Fin n)) : 0 < marg P S z :=
    marg_pos (fun w => (hp w).le) S (hp z)
  let good := (univ : Finset (Fin 2 × Fin 2)).image (fun p => x p.1 p.2)
  have hg : (127 / 128 : ℝ) < ∑ w ∈ good, P w := by
    have hinj : Function.Injective (fun p : Fin 2 × Fin 2 => x p.1 p.2) := by
      intro p q h
      apply Prod.ext
      · apply Fin.ext
        exact (W.treatmentVal p.1 p.2).symm.trans
          ((congrArg (fun w => (w t).val) h).trans (W.treatmentVal q.1 q.2))
      · apply Fin.ext
        exact (W.outcomeVal _ _ _ haD).symm.trans
          ((congrArg (fun w => (w a).val) h).trans (W.outcomeVal _ _ _ haD))
    change _ < ∑ w ∈ good, W.model.joint w
    rw [show ∑ w ∈ good, W.model.joint w =
      ∑ p : Fin 2 × Fin 2, W.model.joint (x p.1 p.2) from sum_image hinj.injOn,
      ← univ_product_univ, sum_product]
    simp only [Fin.sum_univ_two]
    have h00 := W.obsMass 0 0
    have h01 := W.obsMass 0 1
    have h10 := W.obsMass 1 0
    have h11 := W.obsMass 1 1
    norm_num [stageChance] at h00 h01 h10 h11
    linarith
  have badMass (S : Finset (∀ i, Fin (W.card i))) (h : Disjoint S good) :
      ∑ w ∈ S, P w < (1 / 128 : ℝ) := by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := P)
      (Finset.subset_univ (S ∪ good)) (fun w _ _ => (hp w).le)
    rw [sum_union h, hnorm] at hh
    linarith
  have hY : cond P {y} A z < (1 / 8 : ℝ) := by
    have hbad : Disjoint (agree ({y} ∪ A) z) good := by
      apply Finset.disjoint_left.mpr
      intro w hw hg
      rcases mem_image.mp hg with ⟨⟨u, v⟩, _, rfl⟩
      have h1 := congrArg Fin.val (mem_agree.mp hw a (mem_union_right _ haA))
      have h2 := congrArg Fin.val (mem_agree.mp hw y (by simp))
      rw [W.outcomeVal _ _ _ haD, hza] at h1
      rw [W.outcomeVal _ _ _ hyD, hzy] at h2
      omega
    have hnum := badMass _ hbad
    have hden : (127 / 256 : ℝ) * stageChance 0 0 < marg P A z := by
      rw [marg_eq_agree]
      apply (W.obsMass 0 0).trans_le
      exact single_le_sum (fun w _ => (hp w).le) (show x 0 0 ∈ agree A z from
        mem_agree.mpr (by
          intro i hi

          exact (W.same 0 1 0 i (ne_of_mem_of_not_mem hi hta)).trans
            (Function.update_of_ne (ne_of_mem_of_not_mem hi hya) _ _).symm))
    unfold cond
    rw [div_lt_iff₀ (hpos _)]
    rw [← marg_eq_agree] at hnum
    norm_num [stageChance] at hden
    linarith
  have hztb : x 1 0 ∈ agree ((insert t B) : Finset (Fin n)) z := by
    apply mem_agree.mpr
    intro i hi

    exact (Function.update_of_ne (show i ≠ y by
      rintro rfl; simp [hty.symm,B,hyb] at hi) _ _).symm
  have hA : (7 / 8 : ℝ) < cond P A (insert t B) z := by
    let Q : Finset (Fin n) := (insert t B)
    have hsub : agree (A ∪ Q) z ⊆ agree Q z := agree_anti subset_union_right z
    have hbad : Disjoint (agree Q z \ agree (A ∪ Q) z) good := by
      apply Finset.disjoint_left.mpr
      intro w hw hg
      rcases mem_image.mp hg with ⟨⟨u, v⟩, _, rfl⟩
      obtain ⟨hin, hout⟩ := mem_sdiff.mp hw
      have hb0 := congrArg Fin.val (mem_agree.mp hin b (mem_insert_of_mem hbB))
      apply hout
      apply mem_agree.mpr
      intro i hi

      rcases mem_union.mp hi with hi | hi
      · have hv0 : v = 0 := Fin.ext (by
          rw [W.outcomeVal _ _ _ hbD, hzb] at hb0
          exact hb0)
        subst v
        exact (W.same u 1 0 i (ne_of_mem_of_not_mem hi hta)).trans
          (Function.update_of_ne (ne_of_mem_of_not_mem hi hya) _ _).symm
      · exact mem_agree.mp hin i hi
    have herr := badMass _ hbad
    rw [sum_sdiff_eq_sub hsub] at herr
    rw [← marg_eq_agree, ← marg_eq_agree] at herr
    have hden : (127 / 256 : ℝ) * stageChance 1 0 < marg P Q z := by
      rw [marg_eq_agree]
      exact (W.obsMass 1 0).trans_le (single_le_sum (fun w _ => (hp w).le) hztb)
    unfold cond
    rw [lt_div_iff₀ (hpos _)]
    change _ * marg P Q z < marg P (A ∪ Q) z
    norm_num [stageChance] at hden
    linarith
  have hB : (3 / 8 : ℝ) < cond P B ∅ z := by
    simp only [cond, union_empty, marg_empty, hnorm, div_one]
    have hne : x 0 0 ≠ x 1 0 := by
      intro he
      have hh : (0 : ℕ) = 1 := (W.treatmentVal 0 0).symm.trans
        ((congrArg (fun w => (w t).val) he).trans (W.treatmentVal 1 0))
      omega
    have hS : {x 0 0, x 1 0} ⊆ agree B z := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact mem_agree.mpr (by
        intro i hi

        exact (W.same _ 1 0 i (ne_of_mem_of_not_mem hi htb)).trans
          (Function.update_of_ne (ne_of_mem_of_not_mem hi hyb) _ _).symm)
    have he := sum_le_sum_of_subset_of_nonneg (f := P) hS (fun w _ _ => (hp w).le)
    rw [sum_pair hne] at he
    rw [← marg_eq_agree] at he
    have h00 := W.obsMass 0 0
    have h10 := W.obsMass 1 0
    norm_num [stageChance] at h00 h10
    change W.model.joint _ + W.model.joint _ ≤ _ at he
    linarith
  have hdef : (147 / 512 : ℝ) <
      cond P A (insert t B) z * (cond P B ∅ z * (1 - cond P {y} A z)) := by
    have h0 : (7 / 8 : ℝ) < 1 - cond P {y} A z := by linarith
    have h1 := mul_lt_mul hB h0.le (by norm_num)
      (show 0 ≤ cond P B ∅ z by linarith)
    have h2 := mul_lt_mul hA h1.le (by norm_num)
      (show 0 ≤ cond P A (insert t B) z by linarith)
    norm_num at h2
    exact h2
  have hF := eval_le_one_sub_summand_deficit P hp hr z
  have hdo : (381 / 512 : ℝ) < W.model.effect t y z := by
    unfold Model.effect
    rw [W.model.doJoint_congr {t} (x0' := x 1 1) (by
      intro i hi
      obtain rfl := mem_singleton.mp hi
      exact Fin.ext (hzt.trans (W.treatmentVal 1 1).symm))]
    have hsingle := single_le_sum
      (f := W.model.doJoint {t} (x 1 1))
      (fun w _ => W.model.doJoint_nonneg _ _ w)
      (show x 1 1 ∈ agree {y} z from mem_agree.mpr (by
        intro i hi
        obtain rfl := mem_singleton.mp hi
        exact Fin.ext ((W.outcomeVal _ _ _ hyD).trans hzy.symm)))
    have he := W.doMass 1 1
    norm_num [stageChance] at he
    rw [marg_eq_agree]
    exact he.trans_le hsingle
  have hvalid := hv W.card W.model z
  change (F.bindSets R).eval P z = W.model.effect t y z at hvalid
  change (F.bindSets R).eval P z ≤
    1 - cond P A (insert t B) z * (cond P B ∅ z * (1 - cond P {y} A z)) at hF
  linarith

private theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

private theorem causal_start (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (ht : t ∈ ancestors G {y}) :
    t ∈ ancestors (under G (R 3)) (R 2) := by
  have hn := no_directed_path_avoiding_A hG hr hv
  rw [mem_ancestors_singleton_iff] at ht hn
  rcases reach_under_or_through (R 2) ht with h | ⟨a, ha, hta, hay⟩
  · exact (hn h).elim
  apply (mem_ancestors_iff_reaches _ _ _).mpr
  refine ⟨a, ha, reach_under_of_no_through _ hta ?_⟩
  rintro b hb ⟨htb,hba⟩
  rcases htb.cases_head with e | ⟨s, hp, hsb⟩
  · exact (apart hr).2.2.1 (e.symm ▸ hb)
  · exact no_shared_child hG hr hv hp ha hb (hsb.trans hba) hsb ((hsb.trans hba).trans hay)

private abbrev State (n : ℕ) := Fin n → Fin 4

private def Balanced (G : Graph (Fin n)) (t : Fin n) (A B : Finset (Fin n)) :=
  ∀ (M : Model G (fun _ => Fin 4)) (x : State n),
    cond M.joint A (insert t B) x * cond M.joint B ∅ x ≤ marg M.joint A x

-- Witness with four possible states per node. Give a row entry weight 1
-- if it is good, and weight e otherwise, then normalize each row. The
-- assignment w₀ witnesses B, w₁ witnesses A,T,B and w₂ witnesses A,Y.
-- The three joint masses are bounded below by L, eL and eL, respectively.
-- Each of the events T,B and A requires a small factor. The same holds
-- for the intervened outcome unless Balanced already bounds the summand.
-- Cross multiplication would give (eL)^2 L ≤ (Ne)^3, ruled out by e.
private theorem rare_obstruction (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (good : Fin n → State n → Fin 4 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 3)
    (w₀ w₁ w₂ : State n)
    (hB : ∀ i ∈ R 3, w₀ i = w₁ i)
    (hA : ∀ i ∈ R 2, w₂ i = w₁ i)
    (h₀ : ∀ i, good i w₀ (w₀ i))
    (p q : Fin n)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (h₂ : ∀ i, i ≠ q → good i w₂ (w₂ i))
    (c₁ : ∀ x, (∀ i ∈ insert t (R 3), x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₂ : ∀ x, (∀ i ∈ R 2, x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₃ : ¬ Balanced G t (R 2) (R 3) → ∀ x, x t = w₁ t → x y = w₂ y → (∀ i, i ≠ t → good i x (x i)) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/4 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let e := min 1 ((L*L*L) / (N*N*N) / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos (mul_pos hl hl) hl) (mul_pos (mul_pos hn hn) hn)))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*N*N*e < L*L*L := by
    rw [mul_comm, ← lt_div_iff₀ (mul_pos (mul_pos hn hn) hn)]
    exact (min_le_right _ _).trans_lt (half_lt_self (by
      exact div_pos (mul_pos (mul_pos hl hl) hl) (mul_pos (mul_pos hn hn) hn)))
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
  have lo₀ : L ≤ M.joint w₀ := by
    have eq : L = ∏ _i : Fin n, (1/4 : ℝ) := by simp [L]
    rw [eq]
    exact prod_le_prod₀ (by intros; norm_num) (fun i _ => low i w₀ (h₀ i))
  have up (P : State n → ℝ) (S : Finset (Fin n)) (z : State n)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ e) : marg P S z ≤ N * e := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, e := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : State n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
      _ = _ := by simp [N]
  obtain ⟨hty,_,_,hya,hyb,_⟩ := apart hr
  let z := Function.update w₁ y (w₂ y)
  have hz (i : Fin n) (h : i ≠ y) : z i = w₁ i := Function.update_of_ne h _ _
  have ht : z t = w₁ t := hz t hty
  have hy : z y = w₂ y := Function.update_self _ _ _
  have zA (i) (h : i ∈ R 2) := hz i (ne_of_mem_of_not_mem h hya)
  have zB (i) (h : i ∈ R 3) := hz i (ne_of_mem_of_not_mem h hyb)
  have zT (i) (h : i ∈ insert t (R 3)) : z i = w₁ i := by
    rcases mem_insert.mp h with rfl | h
    · exact ht
    · exact zB _ h
  have u₁ : marg M.joint (insert t (R 3)) z ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => c₁ w
      (fun i hi => (hw i hi).trans (zT _ hi)) (fun i => h i (mem_univ _))
  have u₂ : marg M.joint (R 2) z ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => c₂ w
      (fun i hi => (hw i hi).trans (zA _ hi)) (fun i => h i (mem_univ _))
  have u₃ (nb : ¬ Balanced G t (R 2) (R 3)) : M.effect t y z ≤ N * e := by
    apply up
    intro w hw
    unfold Model.doJoint
    split
    next hh =>
      exact upper w _ fun h => c₃ nb w ((hh t (by simp)).trans ht)
        ((hw y (by simp)).trans hy) (fun i hi => h i (by simp [hi]))
    next => exact ep.le
  have lm (S : Finset (Fin n)) (w : State n) (h : ∀ i ∈ S, w i = z i) :
      M.joint w ≤ marg M.joint S z := by
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => (joint_pos M w).le) (mem_agree.mpr h)
  have l₁ : e * L ≤ marg M.joint (R 2 ∪ insert t (R 3)) z := by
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
  have l₀ : L ≤ marg M.joint (R 3) z :=
    lo₀.trans (lm _ _ fun i hi => (hB i hi).trans (zB i hi).symm)
  have hval := hv (fun _ => 4) M z
  rw [eval_score hr,score] at hval
  have one : cond M.joint (R 2) (insert t (R 3)) z *
      (cond M.joint (R 3) ∅ z * cond M.joint {y} (R 2) z) ≤ N * e := by
    by_cases hb : Balanced G t (R 2) (R 3)
    · rw [← mul_assoc]
      refine (mul_le_of_le_one_right (mul_nonneg
        (div_nonneg (positive_margin M _ _).le (positive_margin M _ _).le)
        (div_nonneg (positive_margin M _ _).le (positive_margin M _ _).le)) ?_).trans
        ((hb M z).trans u₂)
      apply (div_le_one (positive_margin M _ _)).mpr
      rw [marg_eq_agree,marg_eq_agree]
      exact sum_le_sum_of_subset_of_nonneg (agree_anti subset_union_right _)
        (fun w _ _ => (joint_pos M w).le)
    apply le_trans _ (u₃ hb)
    rw [← hval]
    have nn (S H : Finset (Fin n)) (w : State n) : 0 ≤ cond M.joint S H w :=
      (div_pos (positive_margin _ _ _) (positive_margin _ _ _)).le
    exact single_le_sum (fun w _ => mul_nonneg (nn _ _ w) (mul_nonneg (nn _ _ w) (nn _ _ w))) (by simp [off])
  have nm : marg M.joint ∅ z = 1 := by rw [marg_empty, ← M.doJoint_empty z, M.sum_doJoint hG]
  rw [cond,cond,cond,nm,div_one,union_empty, ← mul_div_assoc, div_mul_div_comm,
    div_le_iff₀ (mul_pos (positive_margin M _ _) (positive_margin M _ _))] at one
  have lo := mul_le_mul l₁ (mul_le_mul l₀ l₂ (mul_pos ep hl).le
    (positive_margin M _ _).le)
    (mul_pos hl (mul_pos ep hl)).le (positive_margin M _ _).le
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
    exact hy _ (apart hr).2.2.2.1 .refl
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
theorem no_color_bridge (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    {p u : Fin n} (hp : p ∈ ancestors (under G (R 2 ∪ R 3)) {t})
    (hs : p ∈ ancestors (under G (R 3)) (R 2))
    (huy : Reach (under G (R 2)) u y)
    (hu : ∀ P, P p → ClosedOn G (R 2) P → P u) : False := by
  classical
  obtain ⟨hty,htA,htB,hyA,hyB,hab⟩ := apart hr
  let A := R 2
  let B := R 3
  let w₀ : State n := fun i => if i ∈ B then 1 else 0
  let w₁ : State n := fun _ => 1
  let w₂ : State n := fun i => if i ∈ A then 1 else 2
  let fits (i : Fin n) (x w : State n) (v : Fin 4) :=
    v = w i ∧ ∀ j ∈ G i, x j = w j
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ fits i x w₀ v ∨ (i ≠ p ∧ fits i x w₁ v) ∨ (i ≠ u ∧ fits i x w₂ v)
  have h₀ (i) : w₀ i = (if i ∈ B then 1 else 0) := rfl
  have h₂ (i) : w₂ i = (if i ∈ A then 1 else 2) := rfl
  have aux : ∀ i ∈ ancestors (under G (A ∪ B)) {t}, i ∉ A ∧ i ∉ B := by
    apply back_prop
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact ⟨htA,htB⟩
    intro i _ j hj
    exact not_or.mp (fun h => (mem_sdiff.mp hj).2 (mem_union.mpr h))
  have hpab := aux p hp
  have noT (x : State n) (h : good p x (x p)) : x p ≠ 1 := by
    simp [good, fits, w₀,w₂, show p ∉ B from hpab.2, show p ∉ A from hpab.1] at h
    rcases h with h | ⟨h,_⟩ | ⟨_,h,_⟩ <;> rw [h] <;> decide
  have noU (x : State n) (i : Fin n) (h : good i x (x i)) (hh : x i = 2) :
      i ≠ u ∧ fits i x w₂ (x i) := by
    rcases h with h | h | h | h
    · exact (by rw [hh] at h; contradiction)
    · have e := hh.symm.trans h.1
      rw [h₀] at e
      split at e <;> contradiction
    · have e : (2 : Fin 4) = 1 := hh.symm.trans h.2.1
      contradiction
    · exact h
  apply rare_obstruction hG hr hv good _ (fun _ _ => Or.inl rfl) w₀ w₁ w₂
    (fun _ h => ite_eq_left h) (fun _ h => ite_eq_left h)
    (fun _ => Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)) p u
    (fun _ h => Or.inr (Or.inr (Or.inl ⟨h,rfl,fun _ _ => rfl⟩)))
    (fun _ h => Or.inr (Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩)))
  · intro x h hx
    apply noT x (hx p)
    have hs' : ∀ i ∈ ancestors (under G (A ∪ B)) {t}, i ∉ A ∧ i ∉ B ∧ x i = 1 := by
      apply back_prop
      · intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨htA,htB,h _ (mem_insert_self _ _)⟩
      intro i hi j hj
      obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
      obtain ⟨na,nb⟩ := not_or.mp (fun h => hn (mem_union.mpr h))
      refine ⟨na,nb,?_⟩
      rcases hx i with hd | h0 | h1 | h2
      · exact (by rw [hi.2.2] at hd; contradiction)
      · have e := hi.2.2.symm.trans h0.1
        simp [w₀,hi.2.1] at e
      · exact h1.2.2 _ hj
      · have e := hi.2.2.symm.trans h2.2.1
        simp [w₂,hi.1] at e
    exact (hs' p hp).2.2
  · intro x h hx
    have nonzero : ∀ i ∈ ancestors (under G B) A, i ∉ B ∧ (x i = 1 ∨ x i = 2) := by
      refine back_prop _ _ _ (fun i hi => ⟨disjoint_left.mp hab hi, Or.inl (h i hi)⟩) ?_
      intro i hi j hj
      obtain ⟨hj,hb⟩ := mem_sdiff.mp hj
      obtain ⟨hib,hi⟩ := hi
      refine ⟨hb,?_⟩
      rcases hx i with hd | h0 | h1 | h2
      · rcases hi with hi|hi <;> rw [hd] at hi <;> contradiction
      · have he := h0.1
        rw [h₀,ite_eq_right hib] at he
        rcases hi with hi|hi <;> rw [he] at hi <;> contradiction
      · exact Or.inl (h1.2.2 j hj)
      · rw [h2.2.2 j hj,h₂]
        split <;> simp
    have xt : x p = 2 := (nonzero p hs).2.resolve_left (noT _ (hx p))
    have nd : ∀ i ∈ ancestors G A, x i ≠ 3 := by
      apply back_prop G A
      · intro i hi
        rw [h i hi]
        exact (by decide : (1 : Fin 4) ≠ 3)
      intro i hi j hj
      rcases hx i with hd|h0|h1|h2
      · exact (hi hd).elim
      · rw [h0.2 j hj,h₀]; split <;> decide
      · rw [h1.2.2 j hj]; exact (by decide : (1 : Fin 4) ≠ 3)
      · rw [h2.2.2 j hj,h₂]; split <;> decide
    have xp : ClosedOn G A (fun i => x i = 2) := by
      intro c hc i hi ia j hj ja
      change x i = 2 ↔ x j = 2
      have all (w : State n) (hw : fits c x w (x c)) :
          ∀ k ∈ insert c (G c), x k = w k := by
        intro k hk
        rcases mem_insert.mp hk with rfl | h
        · exact hw.1
        · exact hw.2 _ h
      rcases hx c with hd|h0|h1|h2
      · exact (nd c hc hd).elim
      · rw [all _ h0 _ hi, all _ h0 _ hj,h₀,h₀]
        split_ifs <;> decide
      · rw [all _ h1.2 _ hi, all _ h1.2 _ hj]
      · rw [all _ h2.2 _ hi, all _ h2.2 _ hj,h₂,h₂,ite_eq_right ia,ite_eq_right ja]
    exact (noU x u (hx u) (hu _ xt xp)).1 rfl
  · intro _ x hxt hxy hx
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

theorem causal_outcome_separation (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ht : t ∈ ancestors G {y}) : DSep G {y} {t} (R 2) := by
  classical
  have hs := causal_start hG hr hv ht
  have hta : t ∈ ancestors G (R 2) := by
    obtain ⟨i,hi,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp hs
    exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨i,hi,reach_mono (sub_under _ _) h⟩
  by_contra hf
  obtain ⟨u,hua,huy,hu⟩ := out_bridge hr hta hf
  exact no_color_bridge hG hr hv (seed_mem_ancestors _ _ (mem_singleton_self t)) hs huy hu

-- Membership in the moral component of T in the ancestors of T and B,
-- avoiding B, expressed by universal quantification over closed predicates.
private def Linked (G : Graph (Fin n)) (t : Fin n) (B : Finset (Fin n)) (u : Fin n) :=
  ∀ P : Fin n → Prop, P t → (∀ c ∈ ancestors G (insert t B),
    ∀ i ∈ insert c (G c), i ∉ B → ∀ j ∈ insert c (G c), j ∉ B → (P i ↔ P j)) → P u

private theorem no_linked_source_aux (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) {u : Fin n}
    (hl : Linked G t (R 3) u)
    (ha : u ∈ ancestors (under G (R 3)) (R 2))
    (hy : ¬ Balanced G t (R 2) (R 3) → u ∈ ancestors (under G (insert t (R 3))) {y}) : False := by
  classical
  obtain ⟨hty,htA,htB,hyA,hyB,hab⟩ := apart hr
  let B := R 3
  let w₀ : State n := fun i => if i ∈ B then 1 else 0
  let w₁ : State n := fun _ => 1
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ (v = w₀ i ∧ ∀ j ∈ G i, x j = w₀ j) ∨
      (i ≠ u ∧ v = 1 ∧ ∀ j ∈ G i, x j = 1)
  have is1 (x : State n) (i : Fin n) (hi : i ∉ B) (he : x i = 1)
      (hg : good i x (x i)) : i ≠ u ∧ ∀ j ∈ G i, x j = 1 := by
    simpa [good,w₀,hi,he] using hg
  have hu : u ∉ B := by
    refine back_prop (under G B) (R 2) (fun i => i ∉ B)
      (fun _ h => disjoint_left.mp hab h) (fun _ _ _ h => (mem_sdiff.mp h).2) _ ha
  apply rare_obstruction hG hr hv good _ (fun _ _ => Or.inl rfl) w₀ w₁ w₁
    (fun _ h => ite_eq_left h) (fun _ _ => rfl)
    (fun _ => Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)) u u
    (fun _ h => Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩))
    (fun _ h => Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩))
  · intro x h hx
    have nd : ∀ i ∈ ancestors G (insert t B), x i ≠ 3 := by
      apply back_prop
      · intro i hi
        rw [h i hi]
        exact (by decide : (1 : Fin 4) ≠ 3)
      intro i hi j hj
      rcases hx i with hd|h0|h1
      · exact (hi hd).elim
      · rw [h0.2 j hj]; unfold w₀; split <;> decide
      · rw [h1.2.2 j hj]; decide
    refine (is1 x u hu (hl (fun i => x i = 1) (h _ (mem_insert_self _ _)) ?_) (hx u)).1 rfl
    intro c hc i hi ib j hj jb
    rcases hx c with hd|h0|h1
    · exact (nd c hc hd).elim
    · have all (k) (hk : k ∈ insert c (G c)) : x k = w₀ k := by
        rcases mem_insert.mp hk with rfl | hk
        · exact h0.1
        · exact h0.2 k hk
      rw [all i hi,all j hj]
      simp [w₀,B,ib,jb]
    · have all (k) (hk : k ∈ insert c (G c)) : x k = 1 := by
        rcases mem_insert.mp hk with rfl | hk
        · exact h1.2.1
        · exact h1.2.2 k hk
      exact iff_of_true (all _ hi) (all _ hj)
  · intro x h hx
    have hs : ∀ i ∈ ancestors (under G B) (R 2), i ∉ B ∧ x i = 1 := by
      apply back_prop
      · exact fun i hi => ⟨disjoint_left.mp hab hi, h i hi⟩
      intro i hi j hj
      exact ⟨(mem_sdiff.mp hj).2,(is1 x i hi.1 hi.2 (hx i)).2 _ (mem_sdiff.mp hj).1⟩
    exact (is1 x u hu (hs _ ha).2 (hx u)).1 rfl
  · intro nb x _ hxy hx
    specialize hy nb
    have hs : ∀ i ∈ ancestors (under G (insert t B)) {y}, i ≠ t ∧ i ∉ B ∧ x i = 1 := by
      apply back_prop
      · intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨hty.symm,hyB,hxy⟩
      intro i hi j hj
      obtain ⟨hj,hjb⟩ := mem_sdiff.mp hj
      simp only [mem_insert,not_or] at hjb
      exact ⟨hjb.1,hjb.2,(is1 x i hi.2.1 hi.2.2 (hx i hi.1)).2 _ hj⟩
    exact (is1 x u hu (hs _ hy).2.2 (hx u (hs _ hy).1)).1 rfl
  · intro i x x' h
    funext v
    have e (w : State n) : (∀ j ∈ G i, x j = w j) = (∀ j ∈ G i, x' j = w j) :=
      propext (forall₂_congr fun j hj => by rw [h j hj])
    unfold good
    rw [e, show (∀ j ∈ G i, x j = 1) = (∀ j ∈ G i, x' j = 1) from e w₁]

theorem no_linked_source (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) {u : Fin n}
    (hl : Linked G t (R 3) u)
    (ha : u ∈ ancestors (under G (R 3)) (R 2))
    (hy : u ∈ ancestors (under G (insert t (R 3))) {y}) : False :=
  no_linked_source_aux hG hr hv hl ha (fun _ => hy)

private theorem link_step {c i j : Fin n} (hc : c ∈ ancestors G (insert t B))
    (hi : i ∈ insert c (G c)) (ib : i ∉ B) (hj : j ∈ insert c (G c)) (jb : j ∉ B)
    (h : Linked G t B i) : Linked G t B j :=
  fun P ht he => (he c hc i hi ib j hj jb).mp (h P ht he)

private theorem link_self (G : Graph (Fin n)) (t : Fin n) (B : Finset (Fin n)) :
    Linked G t B t := fun _ ht _ => ht

private theorem linked_separation {H : Graph (Fin n)} (sub : H.Sub G)
    (_htB : t ∉ B) (_htA : t ∉ A) (_hab : Disjoint A B)
    (hn : ∀ i, Linked G t B i → i ∉ ancestors (under H B) A) :
    DSep H A {t} B := by
  classical
  let L := ancestors G (insert t B)
  have hA (i) (hi : i ∈ A) : ¬ Linked G t B i :=
    fun h => hn i h (seed_mem_ancestors _ _ hi)
  apply DSep.symm
  apply sep_coloring (Linked G t B) _ hA
  · intro c hc i hi ib j hj jb
    by_cases h : c ∈ L
    · have hs : insert c (H c) ⊆ insert c (G c) := insert_subset_insert _ (sub c)
      exact ⟨link_step h (hs hi) ib (hs hj) jb,link_step h (hs hj) jb (hs hi) ib⟩
    have hc' : c ∈ ancestors (under H B) A := by
      obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      have neg (hv : v ∈ insert t B) : False :=
        h ((mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,reach_mono sub p⟩)
      simp only [mem_union,mem_singleton] at hv
      rcases hv with (rfl|hv)|hv
      · exact (neg (mem_insert_self _ _)).elim
      · rcases reach_cut_last (Z := B) p with q | q
        · exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,q⟩
        obtain ⟨b,hb,hcb⟩ := (mem_ancestors_iff_reaches _ _ _).mp q
        exact (h ((mem_ancestors_iff_reaches _ _ _).mpr
          ⟨b,mem_insert_of_mem hb,reach_mono sub hcb⟩)).elim
      · exact (neg (mem_insert_of_mem hv)).elim
    have neg (k) (hk : k ∈ insert c (H c)) (kb : k ∉ B) : ¬ Linked G t B k := by
      intro hl
      apply hn k hl
      rcases mem_insert.mp hk with rfl | hk
      · exact hc'
      exact ancestors_parent_closed _ _ hc' (mem_sdiff.mpr ⟨hk,kb⟩)
    exact iff_of_false (neg _ hi ib) (neg _ hj jb)
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact link_self _ _ _

private theorem desc_sink (hG : Acyclic G) (htB : t ∉ B) (h : t ∈ ancestors G B) :
    ∃ b ∈ B, Reach G t b ∧ ∀ c ∈ ancestors G (insert t B), b ∉ G c := by
  classical
  obtain ⟨r,hr⟩ := hG
  let K := B.filter (Reach G t)
  obtain ⟨b,hb,hmax⟩ := K.exists_max_image r (by
    obtain ⟨b,hb,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    exact ⟨b,mem_filter.mpr ⟨hb,p⟩⟩)
  obtain ⟨hb,p⟩ := mem_filter.mp hb
  refine ⟨b,hb,p,?_⟩
  intro c hc he
  obtain ⟨d,hd,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  have hlt := (hr c b he).trans_le (reach_rank hr q)
  rcases mem_insert.mp hd with rfl | hd
  · exact (not_lt_of_ge (reach_rank hr p)) hlt
  · exact (not_lt_of_ge (hmax d (mem_filter.mpr ⟨hd,(p.tail he).trans q⟩))) hlt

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

private theorem sink_separation {b : Fin n} (hb : b ∈ B) (ht : t ∉ B)
    (hs : ∀ c ∈ ancestors G (insert t B), b ∉ G c)
    (hp : ∃ p ∈ G b, p ∉ B ∧ Linked G t B p)
    (hba : b ∉ ancestors G A)
    (hn : ∀ i, Linked G t B i → i ∉ ancestors (under G (insert t B)) A) :
    DSep G A {b} (insert t (B \ {b})) := by
  classical
  let L := ancestors G (insert t B)
  let Z := insert t (B \ {b})
  let P (i : Fin n) := i = b ∨ (i ∉ B ∧ Linked G t B i)
  have hbt : b ≠ t := ne_of_mem_of_not_mem hb ht
  have hu : {b} ∪ A ∪ Z = insert t B ∪ A := by
    ext i
    simp only [Z,mem_union,mem_insert,mem_sdiff,mem_singleton]
    have hh : i = b → i ∈ B := fun e => e ▸ hb
    tauto
  have hA (i) (hi : i ∈ A) : ¬ P i := by
    rintro (rfl | ⟨_,h⟩)
    · exact hba (seed_mem_ancestors _ _ hi)
    exact hn _ h (seed_mem_ancestors _ _ hi)
  apply DSep.symm
  refine sep_coloring P (fun i hi => Or.inl (mem_singleton.mp hi)) hA ?_
  rw [hu]
  intro c hc i hi ib j hj jb
  by_cases hl : c ∈ L
  · by_cases hcb : c = b
    · subst c
      obtain ⟨p,hp,nb,lo⟩ := hp
      have all (i) (hi : i ∈ insert b (G b)) (hz : i ∉ Z) : P i := by
        by_cases e : i = b
        · exact Or.inl e
        have ni : i ∉ B := fun h => hz (mem_insert_of_mem (mem_sdiff.mpr ⟨h,by simp [e]⟩))
        exact Or.inr ⟨ni,link_step hl (mem_insert_of_mem hp) nb hi ni lo⟩
      exact iff_of_true (all _ hi ib) (all _ hj jb)
    · have ne (i) (hi : i ∈ insert c (G c)) (hz : i ∉ Z) : i ≠ b ∧ i ∉ B := by
        have e : i ≠ b := by
          rintro rfl
          exact (mem_insert.mp hi).elim (Ne.symm hcb) (hs c hl)
        exact ⟨e,fun h => hz (mem_insert_of_mem (mem_sdiff.mpr ⟨h,by simp [e]⟩))⟩
      obtain ⟨ei,ni⟩ := ne _ hi ib
      obtain ⟨ej,nj⟩ := ne _ hj jb
      simp only [P,ei,ej,ni,nj,not_false_eq_true,true_and,false_or]
      exact ⟨link_step hl hi ni hj nj,link_step hl hj nj hi ni⟩
  · obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    have ha := (mem_union.mp hv).resolve_left (fun h =>
      hl ((mem_ancestors_iff_reaches _ _ _).mpr ⟨v,h,p⟩))
    have pc := (reach_cut_last (Z := insert t B) p).resolve_right hl
    have neg (i) (hi : i ∈ insert c (G c)) (hz : i ∉ Z) : ¬ P i := by
      rintro (rfl | ⟨nb,h⟩)
      · apply hba
        apply (mem_ancestors_iff_reaches _ _ _).mpr
        refine ⟨v,ha,?_⟩
        rcases mem_insert.mp hi with rfl|he
        · exact p
        · exact p.head he
      · apply hn _ h
        apply (mem_ancestors_iff_reaches _ _ _).mpr
        refine ⟨v,ha,?_⟩
        rcases mem_insert.mp hi with rfl | hi
        · exact pc
        · exact pc.head (mem_sdiff.mpr ⟨hi,fun h => (mem_insert.mp h).elim
            (fun e => hz (mem_insert.mpr (Or.inl e))) nb⟩)
    exact iff_of_false (neg _ hi ib) (neg _ hj jb)

private theorem no_desc_B_anc_Y (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    {b : Fin n} (hb : b ∈ R 3) (p : Reach G t b) (q : Reach G b y) : False := by
  rcases p.cases_head with e|⟨s,he,hs⟩
  · exact (apart hr).2.2.1 (e.symm ▸ hb)
  have hsy : Reach G s y := hs.trans q
  have htA := (apart hr).2.1
  rcases reach_under_or_through (R 2) hsy with h|⟨a,ha,hsa,_⟩
  · exact no_directed_path_avoiding_A hG hr hv
      ((mem_ancestors_singleton_iff _ _ _).mpr (h.head (mem_sdiff.mpr ⟨he,htA⟩)))
  · exact no_shared_child hG hr hv he ha hb hsa hs hsy

private theorem criterion_of_no_links (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2) (R 3))
    (none : ∀ i, Linked G t (R 3) i → i ∉ ancestors (under G (insert t (R 3))) (R 2))
    (h_sink : ∀ b ∈ R 3, Reach G t b → b ∉ ancestors G (R 2))
    (ht : t ∈ ancestors G {y}) : C.HoldsSets G R := by
  obtain ⟨_,hta,htb,_,_,hab⟩ := apart hr
  have hn : t ∉ ancestors G (R 3) := by
    intro h
    obtain ⟨b,hb,p,hs⟩ := desc_sink hG htb h
    obtain ⟨h1,h2⟩ := red.2 b hb
    apply h2
    apply sink_separation hb htb hs (sink_parent hb htb hs h1) _ none
    exact h_sink _ hb p
  apply (criterion_iff G hr).mpr
  refine Or.inr (Or.inr (Or.inl ⟨ht,causal_outcome_separation hG hr hv ht,hn,?_⟩))
  apply linked_separation (sub_under G {t}) htb hta hab
  have he : under (under G {t}) (R 3) = under G (insert t (R 3)) := by
    funext i
    ext j
    simp [under]
    tauto
  rw [he]
  exact none

theorem criterion_for_ancestors (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2) (R 3))
    (hay : R 2 ⊆ ancestors (under G (insert t (R 3))) {y}) : C.HoldsSets G R := by
  let H := under G (insert t (R 3))
  have hsub : H.Sub (under G (R 3)) := by
    intro i j hj
    obtain ⟨h,n⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨h, fun he => n (mem_insert_of_mem he)⟩
  have no : ∀ i, Linked G t (R 3) i → i ∉ ancestors H (R 2) := by
    intro i hi h
    obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    apply no_linked_source hG hr hv hi
    · exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,reach_mono hsub p⟩
    · exact (mem_ancestors_singleton_iff _ _ _).mpr
        (p.trans ((mem_ancestors_singleton_iff _ _ _).mp (hay ha)))
  by_cases ht : t ∈ ancestors G {y}
  · apply criterion_of_no_links hG hr hv red no _ ht
    intro b hb p h
    obtain ⟨a,ha,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    exact no_desc_B_anc_Y hG hr hv hb p (q.trans
      (reach_mono (sub_under _ _) ((mem_ancestors_singleton_iff _ _ _).mp (hay ha))))
  · apply (criterion_iff _ hr).mpr
    refine Or.inr (Or.inl ⟨ht,?_⟩)
    obtain ⟨_,hta,htb,_,_,hab⟩ := apart hr
    apply linked_separation (G := G) (fun _ => Subset.rfl) htb hta hab
    intro i hi h
    obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    apply no i hi
    apply (mem_ancestors_iff_reaches _ _ _).mpr
    refine ⟨a,ha,?_⟩
    have he : H = under (under G (R 3)) {t} := by
      funext i; ext j
      simp [H,under]
      tauto
    rw [he]
    apply reach_under_of_no_through _ p
    rintro j hj ⟨_,q⟩
    obtain rfl := mem_singleton.mp hj
    apply ht
    exact (mem_ancestors_singleton_iff _ _ _).mpr ((reach_mono (sub_under _ _) q).trans
      (reach_mono (sub_under _ _) ((mem_ancestors_singleton_iff _ _ _).mp (hay ha))))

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

private theorem emptyB_ancestry (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2) (R 3))
    (hb : R 3 = ∅) :
    ∀ i ∈ R 2, Reach G i t ∨ Reach G i y := by
  classical
  obtain ⟨r,le⟩ := hG
  have hG : Acyclic G := ⟨r,le⟩
  obtain ⟨_,hta,_,hya,_,_⟩ := apart hr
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
  obtain ⟨hy,ht⟩ := red.1 _ ha
  rw [hb,insert_empty] at ht
  obtain ⟨p,pa,ph,pt,pc⟩ := sink_contact ha hta (sink t (Or.inl rfl))
    (fun h => ht h.symm)
  obtain ⟨u,ua,uh,uy,uc⟩ := sink_contact ha hya (sink y (Or.inr rfl)) hy
  apply no_color_bridge hG hr hv (p := p) _ _ uy
  · intro P hp hc
    apply uc P hc
    intro k hk ka
    by_contra hn
    apply pc (fun j => ¬ P j) (fun c h i hi ni j hj nj => not_congr (hc c h i hi ni j hj nj)) _ hp
    exact fun j hj ja hh => hn ((hc a (seed_mem_ancestors _ _ ha) j
      (mem_insert_of_mem hj) ja k (mem_insert_of_mem hk) ka).mp hh)
  · simpa only [hb, union_empty, mem_ancestors_singleton_iff] using pt
  · simpa [hb] using ph

private theorem moral_region (G : Graph (Fin n)) {X Y Z : Finset (Fin n)}
    (hd : DSep G X Y Z) :
    ∃ P : Fin n → Prop, (∀ i ∈ X, i ∉ Z → P i) ∧ (∀ i ∈ Y, i ∉ Z → ¬ P i) ∧
    (∀ c ∈ ancestors G (X ∪ Y ∪ Z),
     ∀ i ∈ insert c (G c), i ∉ Z → ∀ j ∈ insert c (G c), j ∉ Z → P i → P j) := by
  let S := ancestors G (X ∪ Y ∪ Z)
  let L := addNeighbours G S Z
  let R := L^[n] (X \ Z)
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
  refine ⟨fun i => i ∈ R,fun i h hz => hx (mem_sdiff.mpr ⟨h,hz⟩),
    fun i hi hz hr => disjoint_left.mp hy hr (mem_sdiff.mpr ⟨hi,hz⟩),?_⟩
  intro c hc i hi _ j hj jz hir
  by_cases he : i = j
  · exact he ▸ hir
  rw [← hr]
  simp only [L, addNeighbours, mem_union, mem_filter, mem_univ, true_and]
  have hu : insert c (G c) ⊆ S :=
    insert_subset hc (fun _ e => ancestors_parent_closed G _ hc e)
  refine Or.inr ⟨jz,i,hir,hu hi,hu hj,?_⟩
  rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
  · exact (he rfl).elim
  · exact Or.inl hj
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr ⟨c,hc,hi,hj⟩)

private theorem emptyB_proper (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2) (R 3))
    (hb : R 3 = ∅) : R 2 ⊆ ancestors (under G {t}) {y} := by
  classical
  obtain ⟨hty,hta,_,hya,_,_⟩ := apart hr
  let A := R 2
  let K := ancestors (under G {t}) {y}
  let S := ancestors G ({y} ∪ {t} ∪ A)
  let L := ancestors G (insert y A)
  have classif := emptyB_ancestry hG hr hv red hb
  have kt : t ∉ K := fun h => hty (reach_from_sink
    (fun i he => (mem_sdiff.mp he).2 (mem_singleton_self t))
    ((mem_ancestors_singleton_iff _ _ _).mp h))
  have tL : t ∈ L → t ∈ ancestors G {y} := by
    intro hh
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hh
    apply (mem_ancestors_singleton_iff _ _ _).mpr
    rcases mem_insert.mp hv with rfl | hv
    · exact p
    rcases classif _ hv with q|q
    · obtain ⟨r,he⟩ := hG
      exact ((not_lt_of_ge (reach_rank he q))
        (reach_rank_strict he p (fun e => hta (e.symm ▸ hv)))).elim
    exact p.trans q
  have pre (c) (hc : c ∈ L) (nc : c ∉ K) : Reach G c t := by
    have neg (p : Reach G c y) : Reach G c t := by
      rcases reach_under_or_through {t} p with p|⟨v,hv,hct,_⟩
      · exact (nc ((mem_ancestors_singleton_iff _ _ _).mpr p)).elim
      · exact mem_singleton.mp hv ▸ hct
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    rcases mem_insert.mp hv with rfl | hv
    · exact neg p
    rcases classif _ hv with q|q
    · exact p.trans q
    · exact neg (p.trans q)
  have ss : L ⊆ S := by
    intro i hi
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
    apply (mem_ancestors_iff_reaches _ _ _).mpr
    exact ⟨v,by simp only [mem_insert] at hv; simp only [mem_union,mem_singleton]; tauto,p⟩
  have region : ∃ P : Fin n → Prop, P y ∧ (t ∈ L → ¬ P t) ∧
      ∀ c ∈ S, ∀ i ∈ insert c (G c), i ∉ A → ∀ j ∈ insert c (G c), j ∉ A → P i → P j := by
    by_cases ht : t ∈ L
    · obtain ⟨P,hp,hn,he⟩ := moral_region G (causal_outcome_separation hG hr hv (tL ht))
      exact ⟨P,hp y (mem_singleton_self _) hya,fun _ => hn t (mem_singleton_self _) hta,he⟩
    exact ⟨fun _ => True,trivial,fun h => (ht h).elim,fun _ _ _ _ _ _ _ _ _ => trivial⟩
  obtain ⟨P,py,pt,pm⟩ := region
  have dark (c) (hc : c ∈ L) (nc : c ∉ K) (i) (hi : i ∈ insert c (G c))
      (ia : i ∉ A) : ¬ (i ∈ K ∧ P i) := by
    rintro ⟨ik,pi⟩
    have q := pre c hc nc
    have hit : Reach G i t := by
      rcases mem_insert.mp hi with rfl|he
      · exact q
      · exact q.head he
    by_cases hL : t ∈ L
    · have nd (v : Fin n) (h : Reach G v t) (hs : v ∈ S)
          (ha : v ∉ A) (hP : P v) (vk : v ∈ K) : False := by
        rcases reach_under_or_through A h with hh|⟨a,ha',p,hat'⟩
        · apply pt hL
          have step {j} (p : Reach (under G A) v j) :
              j ∈ S → j ∉ A → P j := by
            induction p with
            | refl => exact fun _ _ => hP
            | @tail b d p e ih =>
              intro ds da
              obtain ⟨e,ba⟩ := mem_sdiff.mp e
              exact pm d ds b (mem_insert_of_mem e) ba d (mem_insert_self _ _) da
                (ih (ancestors_parent_closed _ _ ds e) ba)
          exact step hh (ss hL) hta
        · have no := no_common_source_avoiding_T_and_B hG hr hv v
          simp only [hb, insert_empty] at no
          obtain ⟨rank,he⟩ := hG
          have vt : Reach (under G {t}) v t := reach_under_of_rank he _ h
            (fun u hu => Or.inl (by rw [mem_singleton.mp hu]))
          have va : Reach (under G {t}) v a := by
            apply reach_under_of_no_through _ p
            rintro u hu ⟨_,ht'⟩
            obtain rfl := mem_singleton.mp hu
            have hAt : Reach G a u := by
              exact hat'
            exact (not_lt_of_ge (reach_rank he hAt))
              (reach_rank_strict he ht' (fun e => hta (e.symm ▸ ha')))
          exact no ⟨(mem_ancestors_singleton_iff _ _ _).mpr vt,
            (mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha',va⟩,vk⟩
      exact nd i hit (insert_subset (ss hc)
        (fun _ h => ancestors_parent_closed _ _ (ss hc) h) hi) ia pi ik
    · have hma : c ∈ ancestors G A := by
        obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
        rcases mem_insert.mp hv with rfl|hv
        · rcases reach_under_or_through {t} p with p|⟨a,ha,_,qy⟩
          · exact (nc ((mem_ancestors_singleton_iff _ _ _).mpr p)).elim
          obtain rfl := mem_singleton.mp ha
          exact (hL ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,mem_insert_self _ _,qy⟩)).elim
        · exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,p⟩
      have hia : i ∈ ancestors G A :=
        insert_subset hma (fun _ h => ancestors_parent_closed _ _ hma h) hi
      have no := no_common_source_avoiding_T_and_B hG hr hv i
      simp only [hb,insert_empty] at no
      obtain ⟨rank,he⟩ := hG
      obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hia
      have va : Reach (under G {t}) i a := by
        apply reach_under_of_no_through _ p
        rintro u hu ⟨_,qu⟩
        obtain rfl := mem_singleton.mp hu
        exact hL ((mem_ancestors_iff_reaches _ _ _).mpr ⟨a,mem_insert_of_mem ha,qu⟩)
      exact no ⟨(mem_ancestors_singleton_iff _ _ _).mpr (reach_under_of_rank he _ hit
        (fun u hu => Or.inl (by rw [mem_singleton.mp hu]))),
        (mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,va⟩,ik⟩
  intro a ha
  by_contra hn
  apply (red.1 a ha).1
  have hu : {y} ∪ {a} ∪ (R 2 \ {a}) = insert y A := by
    rw [union_assoc, ← insert_eq, ← insert_eq, ← erase_eq, insert_erase ha]
  refine sep_coloring (fun i => i ∈ K ∧ P i) ?_ ?_ ?_
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨seed_mem_ancestors _ _ (mem_singleton_self _),py⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact fun h => hn h.1
  rw [hu]
  intro c hc i hi ia j hj ja
  by_cases ck : c ∈ K
  · have step (i j) (hi : i ∈ insert c (G c)) (ia : i ∉ R 2 \ {a})
        (hj : j ∈ insert c (G c)) (ja : j ∉ R 2 \ {a})
        (h : i ∈ K ∧ P i) : j ∈ K ∧ P j := by
      have ij (k) (hk : k ∈ insert c (G c)) (ka : k ∉ R 2 \ {a}) : k ∉ A := by
        intro ha'
        have e : k = a := by
          by_contra hh
          exact ka (mem_sdiff.mpr ⟨ha',by simp [hh]⟩)
        subst k
        rcases mem_insert.mp hk with rfl | hk
        · exact hn ck
        exact hn (ancestors_parent_closed _ _ ck (mem_sdiff.mpr ⟨hk,
          fun h => hta (mem_singleton.mp h ▸ ha)⟩))
      have pj := pm c (ss hc) i hi (ij i hi ia) j hj (ij j hj ja) h.2
      refine ⟨?_,pj⟩
      rcases mem_insert.mp hj with rfl | hj
      · exact ck
      apply ancestors_parent_closed _ _ ck
      refine mem_sdiff.mpr ⟨hj,?_⟩
      intro h
      obtain rfl := mem_singleton.mp h
      exact pt (ancestors_parent_closed _ _ hc hj) pj
    exact ⟨step _ _ hi ia hj ja,step _ _ hj ja hi ia⟩
  · have no (i) (hi : i ∈ insert c (G c)) (ia : i ∉ R 2 \ {a}) : ¬ (i ∈ K ∧ P i) := by
      by_cases e : i = a
      · subst i; exact fun h => hn h.1
      exact dark c hc ck i hi (fun h => ia (mem_sdiff.mpr ⟨h,by simp [e]⟩))
    exact iff_of_false (no _ hi ia) (no _ hj ja)

theorem criterion_emptyB (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2) (R 3))
    (hb : R 3 = ∅) : C.HoldsSets G R := by
  apply criterion_for_ancestors hG hr hv red
  rw [hb,insert_empty]
  exact emptyB_proper hG hr hv red hb

theorem proper_causal_mediators (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    {a : Fin n} (ha : a ∈ R 2) (ht : Reach G t a) (hy : Reach G a y) :
    a ∈ ancestors (under G (insert t (R 3))) {y} := by
  rw [mem_ancestors_singleton_iff]
  apply reach_under_of_no_through _ hy
  rintro b hb ⟨p,q⟩
  rcases mem_insert.mp hb with rfl | hb
  · obtain ⟨rank,he⟩ := hG
    exact (not_lt_of_ge (reach_rank he p)) (reach_rank_strict he ht
      (fun e => (apart hr).2.1 (e.symm ▸ ha)))
  exact no_desc_B_anc_Y hG hr hv hb (ht.trans p) q

theorem criterion_singleA_causal (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2) (R 3))
    (hc : (R 2).card ≤ 1) (ht : t ∈ ancestors G {y}) : C.HoldsSets G R := by
  apply criterion_for_ancestors hG hr hv red
  have hn := no_directed_path_avoiding_A hG hr hv
  rw [mem_ancestors_singleton_iff] at ht hn
  rcases reach_under_or_through (R 2) ht with h|⟨a,ha,h1,h2⟩
  · exact (hn h).elim
  intro i hi
  rw [card_le_one_iff.mp hc hi ha]
  exact proper_causal_mediators hG hr hv ha h1 h2

theorem necessary_emptyB (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hb : R 3 = ∅) :
    Crit.Pruned C D G R := by
  classical
  induction hm : (R 2).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases hd : ∃ v ∈ R 2, (D 0).HoldsSets G (isolateRole R 0 v)
    · obtain ⟨v,hv',hd⟩ := hd
      apply Crit.Pruned.step R 0 v hv' hd
      have he : remove R 0 v 3 = ∅ := by
        change Function.update R 2 (R 2 \ {v}) 3 = _
        rw [Function.update_of_ne (by decide),hb]
      have lt : (remove R 0 v 2).card < m := by
        have h := size_remove (R := R) 0 v hv'
        simpa [he,hb,hm] using h
      refine ih _ lt (removed hr 0 v) ?_ he rfl
      intro card M x
      rw [← removal_preserves hG hr 0 v hv' hd, hv card M x]
    apply Crit.Pruned.base
    apply criterion_emptyB hG hr hv _ hb
    exact ⟨fun v h => not_or.mp (fun hh => hd ⟨v,h,(dropA_iff G hr v).mpr hh⟩),by simp [hb]⟩

-- Elementary interpolation on a line of conditional probability tables.
private def Degree : ℕ → (ℝ → ℝ) → Prop
  | 0, f => ∀ x y, f x = f y
  | k+1, f => ∀ a, ∃ g, Degree k g ∧ ∀ x, f x - f a = (x-a)*g x

private theorem deg_const (k : ℕ) (c : ℝ) : Degree k (fun _ => c) := by
  induction k generalizing c with
  | zero => exact fun _ _ => rfl
  | succ k ih => exact fun _ => ⟨_,ih 0,fun _ => by ring⟩

private theorem deg_succ {k : ℕ} {f : ℝ → ℝ} (h : Degree k f) : Degree (k+1) f := by
  induction k generalizing f with
  | zero =>
    exact fun a => ⟨_,deg_const 0 0,fun x => by rw [h x a]; ring⟩
  | succ k ih =>
    intro a
    obtain ⟨g,hg,e⟩ := h a
    exact ⟨g,ih hg,e⟩

private theorem deg_mono {k l : ℕ} {f : ℝ → ℝ} (h : Degree k f) (e : k ≤ l) :
    Degree l f := by
  induction e with
  | refl => exact h
  | step _ ih => exact deg_succ ih

private theorem deg_add {k : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree k g) :
    Degree k (fun x => f x + g x) := by
  induction k generalizing f g with
  | zero => exact fun x y => congrArg₂ (· + ·) (hf x y) (hg x y)
  | succ k ih =>
    intro a
    obtain ⟨p,hp,ep⟩ := hf a
    obtain ⟨q,hq,eq⟩ := hg a
    refine ⟨_,ih hp hq,fun x => ?_⟩
    rw [mul_add,← ep,← eq]
    ring

private theorem deg_scale {k : ℕ} {f : ℝ → ℝ} (hf : Degree k f) (c : ℝ) :
    Degree k (fun x => c * f x) := by
  induction k generalizing f with
  | zero => exact fun x y => congrArg (c * ·) (hf x y)
  | succ k ih =>
    intro a
    obtain ⟨g,hg,e⟩ := hf a
    refine ⟨_,ih hg,fun x => ?_⟩
    rw [← mul_sub, e]
    ring

private theorem deg_mul {k l : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree l g) :
    Degree (k+l) (fun x => f x * g x) := by
  induction k generalizing f with
  | zero =>
    rw [zero_add, show (fun x => f x * g x) = (fun x => f 0 * g x) from
      funext (fun x => congrArg (· * g x) (hf x 0))]
    exact deg_scale hg _
  | succ k ih =>
    rw [Nat.succ_add]
    intro a
    obtain ⟨p,hp,ep⟩ := hf a
    obtain ⟨q,hq,eq⟩ := deg_succ hg a
    refine ⟨_,deg_add (ih hp) (deg_mono (deg_scale hq (f a)) (by omega)),fun x => ?_⟩
    change f x * g x - f a * g a = (x-a)*(p x * g x + f a * q x)
    rw [mul_add, ← mul_assoc, ← ep, mul_left_comm (x-a) (f a), ← eq]
    ring

private theorem deg_eq {k : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree k g)
    {b : ℝ} (hb : 0 < b) (h : ∀ x, 0 < x → x < b → f x = g x) : f = g := by
  induction k generalizing f g b with
  | zero =>
    funext x
    exact (hf x (b/2)).trans ((h _ (half_pos hb) (half_lt_self hb)).trans (hg _ _))
  | succ k ih =>
    let a := b/2
    have ha := h a (half_pos hb) (half_lt_self hb)
    obtain ⟨p,hp,ep⟩ := hf a
    obtain ⟨q,hq,eq⟩ := hg a
    have he : p = q := by
      apply ih hp hq (half_pos hb)
      intro x hx hxa
      apply mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_lt hxa))
      rw [← ep,← eq,ha,h x hx (hxa.trans (half_lt_self hb))]
    funext x
    exact sub_left_inj.mp (by rw [← ha] at eq; rw [ep x, eq x, he] :
      f x - f a = g x - f a)

private def Pol (f : ℝ → ℝ) := ∃ k, Degree k f

private theorem pol_add {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g) :
    Pol (fun z => f z + g z) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨k+l,deg_add (deg_mono hk (by omega)) (deg_mono hl (by omega))⟩

private theorem pol_mul {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g) :
    Pol (fun z => f z * g z) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨_,deg_mul hk hl⟩

private theorem pol_sum {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i, Pol (f i)) :
    Pol (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (show Pol (fun _ => 0) from ⟨0,deg_const 0 0⟩)
  | insert i S hi ih => simp only [sum_insert hi]; exact pol_add (h i) ih

private theorem pol_prod {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i, Pol (f i)) :
    Pol (fun z => ∏ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (show Pol (fun _ => 1) from ⟨0,deg_const 0 1⟩)
  | insert i S hi ih => simp only [prod_insert hi]; exact pol_mul (h i) ih

private theorem interpolate_sum {ι : Type} (S : Finset ι)
    (f g : ι → ℝ → ℝ) (q : ℝ → ℝ) (hf : ∀ i, Pol (f i)) (hg : ∀ i, Pol (g i))
    (hq : Pol q) (hn : ∀ i, ∀ z, 0 < z → z ≤ 1 → 0 < g i z)
    {b : ℝ} (hb : 0 < b) (hle : b ≤ 1)
    (h : ∀ z, 0 < z → z < b → ∑ i ∈ S, f i z / g i z = q z) :
    ∑ i ∈ S, f i 1 / g i 1 = q 1 := by
  classical
  let F (z : ℝ) := ∑ i ∈ S, f i z * ∏ j ∈ S.erase i, g j z
  let G (z : ℝ) := ∏ i ∈ S, g i z
  have eq (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1) :
      F z = (∑ i ∈ S, f i z / g i z) * G z := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    unfold G
    rw [← mul_prod_erase _ _ hi, ← mul_assoc, div_mul_cancel₀ _ (hn i z hz hz').ne']
  have hp : Pol F := pol_sum S (fun i x => f i x * ∏ j ∈ S.erase i, g j x)
    (fun i => pol_mul (hf i) (pol_prod _ _ hg))
  obtain ⟨k,hk⟩ := hp
  obtain ⟨l,hl⟩ := pol_mul hq (pol_prod S g hg)
  have e : F = fun z => q z * G z := by
    apply deg_eq (deg_mono hk (show k ≤ k+l by omega)) (deg_mono hl (by omega)) hb
    intro z hz hz'
    rw [eq z hz (hz'.le.trans hle), h z hz hz']
  have hG : 0 < G 1 := prod_pos (fun i _ => hn i 1 zero_lt_one le_rfl)
  exact mul_right_cancel₀ hG.ne' ((eq 1 zero_lt_one le_rfl).symm.trans (congrFun e 1))
private theorem effect_eq_marg_four {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (M : Model G (fun _ => Fin 4)) (t y : Fin n) (ht : t ∉ ancestors G {y})
    (x : Fin n → Fin 4) :
    M.effect t y x = marg M.joint {y} x := by
  classical
  let K (i : Fin n) (z : Fin n → Fin 4) (v : Fin 4) : ℝ :=
    if i = t then (if v = x t then 1 else 0) else M.cpt i z v
  have hK (i : Fin n) (z z' : Fin n → Fin 4) (h : ∀ j ∈ G i, z j = z' j) :
      K i z = K i z' := by
    funext v
    simp [K, M.local_ i z z' h]
  have hn (i : Fin n) (z : Fin n → Fin 4) : ∑ v, K i z v = 1 := by
    by_cases hi : i = t <;> simp [K, hi, M.norm]
  have e : M.doJoint {t} x = fun z => ∏ i, K i z (z i) := by
    funext z
    rw [Model.doJoint, ← erase_eq, ← mul_prod_erase _ _ (mem_univ t)]
    have hp : ∏ i ∈ univ.erase t, K i z (z i) = ∏ i ∈ univ.erase t, M.cpt i z (z i) :=
      prod_congr rfl (fun i hi => ite_eq_right (ne_of_mem_erase hi))
    simp only [hp, K, ite_eq_left rfl, mem_singleton, forall_eq]
    split_ifs <;> simp
  let A := ancestors G {y}
  have ha : ∀ i ∈ A, G i ⊆ A := fun _ hi _ hj => ancestors_parent_closed _ _ hi hj
  have hsub : {y} ⊆ A := seed_mem_ancestors _ _
  unfold Model.effect Model.joint
  rw [e, ancestral hG K hK hn ha _ hsub, ancestral hG M.cpt M.local_ M.norm ha _ hsub]
  exact sum_congr rfl (fun z _ => prod_congr rfl (fun i hi =>
    ite_eq_right (show i ≠ t from fun e => ht (e ▸ hi))))

private noncomputable def adj (P : State n → ℝ) (t a : Fin n) (B : Finset (Fin n))
    (x : State n) (u : Fin 4) : ℝ :=
  ∑ z ∈ off B x, cond P {a} (insert t B) (Function.update z a u) *
    cond P B ∅ (Function.update z a u)

private theorem adj_equation (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (ht : t ∉ ancestors G {y})
    {a : Fin n} (ha : R 2 = {a}) (M : Model G (fun _ => Fin 4))
    (x : State n) (v : Fin 4) :
    ∑ u, (adj M.joint t a (R 3) x u - marg M.joint {a} (Function.update x a u)) *
      cond M.joint {y} {a} (Function.update (Function.update x y v) a u) = 0 := by
  classical
  obtain ⟨hty,hta,htb,hya,hyb,hab⟩ := apart hr
  rw [ha,disjoint_singleton_left] at hab
  simp only [ha,mem_singleton] at hta hya
  let w := Function.update x y v
  have hval := hv (fun _ => 4) M w
  rw [effect_eq_marg_four hG M t y ht,eval_score hr,ha,score,← insert_eq,
    sum_off_insert hab, sum_comm] at hval
  have hu (u : Fin 4) : adj M.joint t a (R 3) x u *
      cond M.joint {y} {a} (Function.update w a u) =
      ∑ z ∈ off (R 3) w, cond M.joint {a} (insert t (R 3)) (Function.update z a u) *
        (cond M.joint (R 3) ∅ (Function.update z a u) *
          cond M.joint {y} {a} (Function.update z a u)) := by
    rw [adj,sum_mul]
    refine sum_nbij' (fun z => Function.update z y v) (fun z => Function.update z y (x y))
      ?_ ?_ ?_ ?_ ?_
    · intro z hz
      simp only [w, off,mem_filter,mem_univ,true_and] at hz ⊢
      intro i hi
      by_cases e : i = y
      · subst i; simp
      simp [Function.update_of_ne e,hz i hi]
    · intro z hz
      simp only [w, off,mem_filter,mem_univ,true_and] at hz ⊢
      intro i hi
      by_cases e : i = y
      · subst i; simp
      rw [Function.update_of_ne e,hz _ hi,Function.update_of_ne e]
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at hz
      rw [Function.update_idem,← hz y hyb,Function.update_eq_self]
    · intro z hz
      simp only [w,off,mem_filter,mem_univ,true_and] at hz
      have hzy : z y = v := (hz y hyb).trans (Function.update_self _ _ _)
      rw [Function.update_idem,← hzy,Function.update_eq_self]
    · intro z _
      have h (S H : Finset (Fin n)) (hy : y ∉ S ∪ H) :
          cond M.joint S H (Function.update z a u) =
            cond M.joint S H (Function.update (Function.update z y v) a u) := by
        apply cond_congr
        intro i hi
        have iy : i ≠ y := fun e => hy (e ▸ hi)
        by_cases e : i = a
        · subst i; simp
        simp [Function.update_of_ne e,Function.update_of_ne iy]
      rw [mul_assoc, h {a} (insert t (R 3)) (by simp [hya,hty.symm,hyb]),
        h (R 3) ∅ (by simp [hyb])]
      congr 2
      apply cond_congr
      intro i hi
      simp only [mem_union,mem_singleton] at hi
      rcases hi with rfl|rfl <;> simp [w,Function.update_of_ne hya]
  have hp (u : Fin 4) : marg M.joint {a} (Function.update x a u) *
      cond M.joint {y} {a} (Function.update w a u) =
      marg M.joint (insert a {y}) (Function.update w a u) := by
    have he : marg M.joint {a} (Function.update x a u) =
        marg M.joint {a} (Function.update w a u) := marg_congr _ _ (by simp)
    rw [he, cond, mul_div_cancel₀ _ (positive_margin M _ _).ne', union_comm,← insert_eq]
  dsimp only [w] at hu hp hval
  simp only [sub_mul, sum_sub_distrib, hu, hp, hval]
  exact sub_eq_zero.mpr (sum_marg_insert M.joint (by simp [Ne.symm hya] : a ∉ ({y} : Finset (Fin n))) _).symm

-- The four equations for the outcome probabilities give a homogeneous
-- linear system. If the observational mass is concentrated near four
-- copies of a common signal, diagonal dominance forces every adjustment
-- discrepancy to vanish. Use a coordinate of maximum absolute value.
private theorem adj_diag (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (ht : t ∉ ancestors G {y})
    {a : Fin n} (ha : R 2 = {a}) (M : Model G (fun _ => Fin 4))
    (x : State n) (u : Fin 4) (w : Fin 4 → State n)
    (wa : ∀ i, w i a = i) (wy : ∀ i, w i y = i)
    (hw : ∀ i, 15 / 64 < M.joint (w i)) :
    adj M.joint t a (R 3) x u = marg M.joint {a} (Function.update x a u) := by
  classical
  have hya := (apart hr).2.2.2.1
  simp only [ha,mem_singleton] at hya
  let z (i j : Fin 4) := Function.update (Function.update x y i) a j
  let m (j : Fin 4) := marg M.joint {a} (Function.update x a j)
  let d (j : Fin 4) := (adj M.joint t a (R 3) x j - m j) / m j
  let p (i j : Fin 4) := marg M.joint (insert a {y}) (z i j)
  have eq (i) : ∑ j, d j * p i j = 0 := by
    rw [← adj_equation hG hr hv ht ha M x i]
    refine sum_congr rfl fun j _ => ?_
    have hm : marg M.joint {a} (z i j) = m j := marg_congr _ _ (by simp [z])
    change (_ / m j) * marg _ _ _ = (_ - m j) * cond _ _ _ (z i j)
    rw [cond,hm,union_comm,← insert_eq]
    ring
  have ll (i) : 15/64 < p i i := by
    apply (hw i).trans_le
    rw [show p i i = _ from marg_eq_agree _ _ _]
    exact single_le_sum (fun v _ => (joint_pos M v).le)
      (mem_agree.mpr (by simp [z,wa,wy,Function.update_of_ne hya]))
  have total (i) : ∑ j, p i j = marg M.joint {y} (Function.update x y i) :=
    sum_marg_insert M.joint (by simp [Ne.symm hya] : a ∉ ({y} : Finset (Fin n))) _
  have uy (i) : marg M.joint {y} (Function.update x y i) ≤ 1 - 3 * (15 / 64) := by
    let f (j : Fin 4) := marg M.joint {y} (Function.update x y j)
    have all : ∑ j, f j = 1 := by
      have h := sum_marg_insert M.joint (notMem_empty y) x
      rw [insert_empty,marg_empty,← M.doJoint_empty x,M.sum_doJoint hG, M.doJoint_empty] at h
      exact h
    have hle : ∑ _j ∈ univ.erase i, (15/64 : ℝ) ≤ ∑ j ∈ univ.erase i, f j := by
      apply sum_le_sum
      intro j _
      rw [show f j = _ from marg_eq_agree _ _ _]
      exact (hw j).le.trans (single_le_sum (fun v _ => (joint_pos M v).le)
        (mem_agree.mpr (by simp [wy])))

    norm_num [card_erase_of_mem] at hle
    change f i ≤ _
    linarith
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun j => |d j|) univ_nonempty
  have e : |d i| = 0 := by
    by_contra he
    have hd := lt_of_le_of_ne (abs_nonneg (d i)) (Ne.symm he)
    have bound : |∑ j ∈ univ.erase i, d j * p i j| ≤
        |d i| * ∑ j ∈ univ.erase i, p i j := by
      rw [mul_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro j _
      have hp : 0 < p i j := positive_margin _ _ _
      rw [abs_mul,abs_of_pos hp]
      exact mul_le_mul_of_nonneg_right (hi _ (mem_univ _)) hp.le
    specialize eq i
    specialize total i
    rw [← add_sum_erase _ _ (mem_univ i)] at eq total
    have pp : 0 < p i i := by linarith [ll i]
    rw [eq_neg_of_add_eq_zero_right eq, abs_neg,abs_mul,abs_of_pos pp] at bound
    have := le_of_mul_le_mul_left bound hd
    linarith [ll i, uy i]
  have hu : d u = 0 := abs_eq_zero.mp (le_antisymm ((hi u (mem_univ _)).trans_eq e) (abs_nonneg _))
  have mp : 0 < m u := positive_margin _ _ _
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hu).resolve_right mp.ne')

-- For a singleton A with a common source with Y, approach a deterministic
-- copy of that source along a line through any target model M. The
-- diagonal argument gives the adjustment identity on an interval.
-- Clearing denominators and interpolation extend it to M.
private theorem balanced_from_common (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (ht : t ∉ ancestors G {y})
    {a s : Fin n} (ha : R 2 = {a}) (sa : Reach G s a) (sy : Reach G s y) :
    Balanced G t (R 2) (R 3) := by
  classical
  intro M x
  let E (i : Fin n) := Reach G s i
  have par (i) (hi : E i ∧ i ≠ s) : ∃ j ∈ G i, E j := by
    rcases hi.1.cases_tail with e | ⟨j,p,h⟩
    · exact (hi.2 e).elim
    · exact ⟨j,h,p⟩
  let pred (i : Fin n) (x : State n) := if h : E i ∧ i ≠ s then
      x (par i h).choose else (0 : Fin 4)
  let w (v : Fin 4) (i : Fin n) := if E i then v else (0 : Fin 4)
  let K (i : Fin n) (x : State n) (v : Fin 4) : ℝ :=
    if i = s then 1/4 else if v = pred i x then 1 else 0
  have kl (i : Fin n) (x x' : State n) (h : ∀ j ∈ G i, x j = x' j) :
      K i x = K i x' := by
    have hp : pred i x = pred i x' := by
      unfold pred
      split
      next he => exact h _ (par i he).choose_spec.1
      next => rfl
    simp only [K,hp]
  have kj (v : Fin 4) : ∏ i, K i (w v) (w v i) = 1/4 := by
    rw [← mul_prod_erase _ _ (mem_univ s)]
    have h : ∏ i ∈ univ.erase s, K i (w v) (w v i) = 1 := by
      apply prod_eq_one
      intro i hi
      have ne := ne_of_mem_erase hi
      have hp : w v i = pred i (w v) := by
        by_cases he : E i
        · simp only [pred, dite_eq_left (And.intro he ne), w,
            ite_eq_left he,ite_eq_left (par i ⟨he,ne⟩).choose_spec.2]
        simp [pred,w,he]
      rw [show K i (w v) (w v i) = _ from ite_eq_right ne]
      exact ite_eq_left hp
    rw [h,mul_one]
    exact ite_eq_left rfl
  let f (z : ℝ) (i : Fin n) (x : State n) (v : Fin 4) :=
    (1-z) * K i x v + z * M.cpt i x v
  have kp (i x v) : 0 ≤ K i x v := by unfold K; split_ifs <;> norm_num
  let N (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1) : Model G (fun _ => Fin 4) := {
    cpt := f z
    local_ := by
      intro i x x' h
      simp only [f,kl i x x' h,M.local_ i x x' h]
    pos := fun i x v => add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hz') (kp _ _ _)) (mul_pos hz (M.pos i x v))
    norm := by
      intro i v
      have kn : ∑ u, K i v u = 1 := by
        by_cases he : i = s <;> norm_num [K,he]
      simp only [f,sum_add_distrib,← mul_sum,kn,M.norm]
      ring
  }
  let P (z : ℝ) (x : State n) := ∏ i, f z i x (x i)
  have pol (S : Finset (Fin n)) (x : State n) : Pol (fun z => marg (P z) S x) := by
    simp only [marg_eq_agree]
    apply pol_sum _ (fun x z => P z x)
    intro u
    apply pol_prod _ (fun i z => f z i u (u i))
    intro i
    refine ⟨1,?_⟩
    intro b
    refine ⟨_,deg_const 0 (M.cpt i u (u i) - K i u (u i)),fun z => ?_⟩
    unfold f
    ring
  have hp (S : Finset (Fin n)) (v : State n) (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1) :
      0 < marg (P z) S v := positive_margin (N z hz hz') _ _
  obtain ⟨q,hq,hq1,hl⟩ := enough_mass n
  have large (z : ℝ) (hz : 0 < z) (hz' : z < 1-q) (i : Fin 4) :
      15/64 < P z (w i) := by
    have h : (15/16 : ℝ) < q^n := hl n le_rfl
    have e : q^n * (1/4 : ℝ) = ∏ j, q * K j (w i) (w i j) := by
      rw [prod_mul_distrib,kj,prod_const,card_univ,Fintype.card_fin]
    apply lt_of_lt_of_le (show 15/64 < q^n * (1/4 : ℝ) by linarith)
    rw [e]
    exact prod_le_prod₀ (fun _ _ => mul_nonneg hq.le (kp _ _ _))
      (fun j _ => le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
        (by linarith : q ≤ 1-z) (kp j _ _)) (mul_pos hz (M.pos j _ _)).le)
  let V (u : State n) := Function.update u a (x a)
  let B := R 3
  have idn : adj (P 1) t a B x (x a) = marg (P 1) {a} x := by
    let F' (u : State n) (z : ℝ) :=
      marg (P z) ({a} ∪ insert t B) (V u) * marg (P z) (B ∪ ∅) (V u)
    let D' (u : State n) (z : ℝ) := marg (P z) (insert t B) (V u) * marg (P z) ∅ (V u)
    have e (z : ℝ) : adj (P z) t a B x (x a) = ∑ u ∈ off B x, F' u z / D' u z := by
      unfold adj
      exact sum_congr rfl (fun u _ => div_mul_div_comm _ _ _ _)
    rw [e]
    apply interpolate_sum _ F' D' (fun z => marg (P z) {a} x)
      (fun _ => pol_mul (pol _ _) (pol _ _))
      (fun _ => pol_mul (pol _ _) (pol _ _)) (pol _ _)
      (fun _ z hz hz' => mul_pos (hp _ _ z hz hz') (hp _ _ z hz hz'))
      (sub_pos.mpr hq1) (by linarith)
    intro z hz hz'
    rw [← e]
    have hd := adj_diag hG hr hv ht ha (N z hz (by linarith)) x (x a) w
      (fun _ => ite_eq_left sa) (fun _ => ite_eq_left sy) (large z hz hz')
    rw [Function.update_eq_self] at hd
    exact hd
  have e : P 1 = M.joint := by funext v; simp [P,f,Model.joint]
  rw [e] at idn
  rw [ha,← idn]
  unfold adj
  have nn (S H : Finset (Fin n)) (w : State n) : 0 ≤ cond M.joint S H w :=
    (div_pos (positive_margin _ _ _) (positive_margin _ _ _)).le
  have hl := single_le_sum (s := off B x) (a := x)
    (f := fun z => cond M.joint {a} (insert t B) (V z) * cond M.joint B ∅ (V z))
    (fun z _ => mul_nonneg (nn _ _ _) (nn _ _ _)) (by simp [off])
  simpa only [V, Function.update_eq_self] using hl

private theorem common_source {a : Fin n} (h : ¬ DSep G {a} {y} ∅) :
    ∃ s, Reach G s a ∧ Reach G s y := by
  by_contra hn
  apply h
  apply sep_coloring (fun i => Reach G i a)
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact .refl
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact fun p => hn ⟨i,p,.refl⟩
  · intro c hc i hi _ j hj _
    have up (v) (hv : v ∈ insert c (G c)) : Reach G v c := by
      rcases mem_insert.mp hv with rfl|hv
      · exact .refl
      · exact .single hv
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    simp only [union_empty,mem_union,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact iff_of_true ((up i hi).trans p) ((up j hj).trans p)
    · exact iff_of_false (fun q => hn ⟨i,q,(up i hi).trans p⟩)
        (fun q => hn ⟨j,q,(up j hj).trans p⟩)

theorem criterion_singleA (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2) (R 3))
    (hc : (R 2).card ≤ 1) : C.HoldsSets G R := by
  classical
  by_cases ht : t ∈ ancestors G {y}
  · exact criterion_singleA_causal hG hr hv red hc ht
  rcases (R 2).eq_empty_or_nonempty with he | he
  · exact criterion_for_ancestors hG hr hv red (by simp [he])
  obtain ⟨a,ha⟩ := card_eq_one.mp (le_antisymm hc (card_pos.mpr he))
  apply (criterion_iff _ hr).mpr
  by_cases h : DSep G {a} {y} ∅
  · exact Or.inl ⟨ht,ha.symm ▸ h⟩
  obtain ⟨s,sa,sy⟩ := common_source h
  have hb := balanced_from_common hG hr hv ht ha sa sy
  obtain ⟨_,hta,htb,_,_,hab⟩ := apart hr
  refine Or.inr (Or.inl ⟨ht,?_⟩)
  apply linked_separation (G := G) (fun _ => Subset.rfl) htb hta hab
  exact fun i hi hia => no_linked_source_aux hG hr hv hi hia (fun e => (e hb).elim)

-- The induction can also retain a hereditary property of the binding.
private theorem prune_with (hG : Acyclic G)
    (P : Finset (Fin n) → Finset (Fin n) → Prop)
    (sub : ∀ A B A' B', A' ⊆ A → B' ⊆ B → P A B → P A' B')
    (base : ∀ S : Fin 4 → Finset (Fin n), Binding S t y →
      SetFormula.ValidAll G (F.bindSets S) t y →
      Reduced G t y (S 2) (S 3) → P (S 2) (S 3) → C.HoldsSets G S)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hp : P (R 2) (R 3)) : Crit.Pruned C D G R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply Crit.Pruned.step R i v hin hd
      have hs (j : Fin 4) : remove R i v j ⊆ R j := by
        by_cases h : j = i.succ.succ
        · subst j
          rw [remove,Function.update_self]
          exact sdiff_subset
        · simp [remove,Function.update_of_ne h]
      refine ih _ ((size_remove i v hin).trans_eq hm) (removed hr i v) ?_
        (sub _ _ _ _ (hs 2) (hs 3) hp) rfl
      intro card M x
      rw [← removal_preserves hG hr i v hin hd, hv card M x]
    · apply Crit.Pruned.base
      refine base R hr hv ⟨?_,?_⟩ hp
      · intro v h
        exact not_or.mp (fun hh => rem ⟨0,v,h,(dropA_iff G hr v).mpr hh⟩)
      · intro v h
        exact not_or.mp (fun hh => rem ⟨1,v,h,(dropB_iff G hr v).mpr hh⟩)

theorem necessary_singleA (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hc : (R 2).card ≤ 1) :
    Crit.Pruned C D G R :=
  prune_with hG (fun A _ => A.card ≤ 1)
    (fun _ _ _ _ hs _ h => (card_le_card hs).trans h)
    (fun _ h v r => criterion_singleA hG h v r) hr hv hc

theorem necessary_proper (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (h : R 2 ⊆ ancestors (under G (insert t (R 3))) {y}) :
    Crit.Pruned C D G R := by
  refine prune_with hG (fun A B => A ⊆ ancestors (under G (insert t B)) {y}) ?_
    (fun _ h v r => criterion_for_ancestors hG h v r) hr hv h
  intro A B A' B' sa sb hh i hi
  rw [mem_ancestors_singleton_iff]
  refine reach_mono ?_ ((mem_ancestors_singleton_iff _ _ _).mp (hh (sa hi)))
  intro c j hj
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,fun e =>
    (mem_sdiff.mp hj).2 (insert_subset_insert _ sb e)⟩

-- A noncausal effect also constrains each subgraph where the other
-- members of A are isolated. Here B can still contain arbitrary colliders.
theorem singleA_subgraph (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    {H : Graph (Fin n)} (hs : H.Sub G) (ht : t ∉ ancestors H {y})
    {a : Fin n} (ha : a ∈ R 2)
    (iso : ∀ i ∈ R 2, i ≠ a → H i = ∅ ∧ ∀ j, i ∉ H j) :
    DSep H {a} {y} ∅ ∨ DSep H {a} {t} (R 3) := by
  classical
  have hh : Acyclic H := by
    obtain ⟨r,h⟩ := hG
    exact ⟨r,fun i j hj => h i j (hs i hj)⟩
  have v : SetFormula.ValidAll H (F.bindSets R) t y := fun c => (hv c).anti hs
  clear hv
  induction hm : (R 2).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases he : R 2 = {a}
    · by_cases h : DSep H {a} {y} ∅
      · exact Or.inl h
      obtain ⟨s,sa,sy⟩ := common_source h
      have hb := balanced_from_common hh hr v ht he sa sy
      obtain ⟨_,hta,htb,_,_,hab⟩ := apart hr
      right
      rw [← he]
      apply linked_separation (G := H) (fun _ => Subset.rfl) htb hta hab
      exact fun i hi hia => no_linked_source_aux hh hr v hi hia (fun e => (e hb).elim)
    have ex : ∃ i ∈ R 2, i ≠ a := by
      by_contra hn
      exact he (Subset.antisymm (fun i hi => mem_singleton.mpr
        (by_contra fun ne => hn ⟨i,hi,ne⟩)) (singleton_subset_iff.mpr ha))
    obtain ⟨i,hi,ne⟩ := ex
    obtain ⟨emp,child⟩ := iso i hi ne
    have hd : (D 0).HoldsSets H (isolateRole R 0 i) := by
      apply (dropA_iff _ hr _).mpr
      left
      apply DSep.symm
      apply sep_coloring (fun j => j = i)
      · exact fun _ h => mem_singleton.mp h
      · intro j hj
        obtain rfl := mem_singleton.mp hj
        exact fun e => (apart hr).2.2.2.1 (e.symm ▸ hi)
      intro c _ u hu _ w hw _
      by_cases e : c = i
      · subst c
        simp [emp] at hu hw
        exact iff_of_true hu hw
      have h (j) (hj : j ∈ insert c (H c)) : j ≠ i := by
        rintro rfl
        exact (mem_insert.mp hj).elim (Ne.symm e) (child c)
      exact iff_of_false (h _ hu) (h _ hw)
    have h2 : remove R 0 i 2 = (R 2).erase i := by
      change Function.update R 2 (R 2 \ {i}) 2 = _
      rw [Function.update_self,erase_eq]
    have h3 : remove R 0 i 3 = R 3 := by
      change Function.update R 2 (R 2 \ {i}) 3 = _
      rw [Function.update_of_ne (by decide)]
    have lt : (remove R 0 i 2).card < m := by
      rw [h2,← hm]
      exact card_erase_lt_of_mem hi
    rw [← h3]
    apply ih _ lt (removed hr 0 i) _ _ _ rfl
    all_goals first
      | exact (by rw [h2]; exact mem_erase.mpr ⟨ne.symm,ha⟩)
      | exact (by rw [h2]; exact fun j hj => iso j (mem_of_mem_erase hj))
      | exact (by
          intro c M x
          rw [← removal_preserves hh hr 0 i hi hd, v c M x])

-- If C fails after pruning, there is a specific member of A at the
-- end of one of two kinds of paths. This isolates the remaining problem.
private def Exposed (G : Graph (Fin n)) (t y : Fin n) (B : Finset (Fin n))
    (a : Fin n) : Prop :=
  (∃ u, Linked G t B u ∧ Reach (under G B) u a ∧
    (t ∈ ancestors G {y} → Reach (under G (insert t B)) u a)) ∨
  (t ∈ ancestors G {y} ∧ ∃ b ∈ B, Reach G t b ∧ Reach G b a)

private theorem exposed_not_proper (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) {a : Fin n}
    (ha : a ∈ R 2) (he : Exposed G t y (R 3) a) :
    a ∉ ancestors (under G (insert t (R 3))) {y} := by
  intro h
  have q := (mem_ancestors_singleton_iff _ _ _).mp h
  rcases he with ⟨u,hl,p,hp⟩ | ⟨_,b,hb,pt,p⟩
  · have hcut : Reach (under G (insert t (R 3))) u a := by
      by_cases ht : t ∈ ancestors G {y}
      · exact hp ht
      have e : under G (insert t (R 3)) = under (under G (R 3)) {t} := by
        funext i; ext j; simp [under]; tauto
      rw [e]
      apply reach_under_of_no_through _ p
      rintro j hj ⟨_,p'⟩
      obtain rfl := mem_singleton.mp hj
      apply ht
      exact (mem_ancestors_singleton_iff _ _ _).mpr ((reach_mono (sub_under _ _) p').trans
        (reach_mono (sub_under _ _) q))
    exact no_linked_source hG hr hv hl
      ((mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,p⟩)
      ((mem_ancestors_singleton_iff _ _ _).mpr (hcut.trans q))
  · exact no_desc_B_anc_Y hG hr hv hb pt (p.trans (reach_mono (sub_under _ _) q))

private theorem exposed_of_failure (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2) (R 3))
    (h : ¬ C.HoldsSets G R) : ∃ a ∈ R 2, Exposed G t y (R 3) a := by
  classical
  by_contra hn
  apply h
  by_cases ht : t ∈ ancestors G {y}
  · apply criterion_of_no_links hG hr hv red _ _ ht
    · intro i hl hi
      obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
      have hsub : (under G (insert t (R 3))).Sub (under G (R 3)) :=
        fun _ _ hj => mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,
          fun h => (mem_sdiff.mp hj).2 (mem_insert_of_mem h)⟩
      exact hn ⟨a,ha,Or.inl ⟨i,hl,reach_mono hsub p,fun _ => p⟩⟩
    · intro b hb p hba
      obtain ⟨a,ha,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp hba
      exact hn ⟨a,ha,Or.inr ⟨ht,b,hb,p,q⟩⟩
  · obtain ⟨_,hta,htb,_,_,hab⟩ := apart hr
    apply (criterion_iff _ hr).mpr
    refine Or.inr (Or.inl ⟨ht,?_⟩)
    apply linked_separation (G := G) (fun _ => Subset.rfl) htb hta hab
    intro i hl hi
    obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
    exact hn ⟨a,ha,Or.inl ⟨i,hl,p,fun hh => (ht hh).elim⟩⟩

theorem necessary_of_remaining
    (rest : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Reduced G t y (R 2) (R 3) →
      (R 3).Nonempty → 1 < (R 2).card →
      (t ∈ ancestors G {y} → DSep G {y} {t} (R 2)) →
      ∀ a ∈ R 2, Exposed G t y (R 3) a →
      a ∉ ancestors (under G (insert t (R 3))) {y} →
      C.HoldsSets G R) : Formula.SetNecessary F (C.pruned D) := by
  classical
  intro n G hG R t y hr hv
  refine reduce_necessary hG ?_ hr hv
  intro S hs val red
  rcases (S 3).eq_empty_or_nonempty with hb|hb
  · exact criterion_emptyB hG hs val red hb
  by_cases h : C.HoldsSets G S
  · exact h
  obtain ⟨a,ha,he⟩ := exposed_of_failure hG hs val red h
  exact rest n G hG S t y hs val red hb
    (lt_of_not_ge (fun hc => h (criterion_singleA hG hs val red hc)))
    (causal_outcome_separation hG hs val) a ha he (exposed_not_proper hG hs val ha he)

theorem no_linked_bridge (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    {p u : Fin n} (hl : Linked G t (R 3) p)
    (hp : p ∈ ancestors (under G (R 2)) (insert t (R 3)))
    (hs : p ∈ ancestors (under G (R 3)) (R 2))
    (huy : Reach (under G (R 2)) u y)
    (hu : ∀ P, P p → ClosedOn G (R 2) P → P u) : False := by
  classical
  obtain ⟨hty,htA,htB,hyA,hyB,hab⟩ := apart hr
  let A := R 2
  let B := R 3
  let w₀ : State n := fun i => if i ∈ B then 1 else 0
  let w₁ : State n := fun _ => 1
  let w₂ : State n := fun i => if i ∈ A then 1 else 2
  let fits (i : Fin n) (x w : State n) (v : Fin 4) :=
    v = w i ∧ ∀ j ∈ G i, x j = w j
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ fits i x w₀ v ∨ (i ≠ p ∧ fits i x w₁ v) ∨ (i ≠ u ∧ fits i x w₂ v)
  have h₀ (i) : w₀ i = (if i ∈ B then 1 else 0) := rfl
  have h₂ (i) : w₂ i = (if i ∈ A then 1 else 2) := rfl
  have hpab : p ∉ A ∧ p ∉ B := by
    refine ⟨?_,?_⟩
    · refine back_prop (under G A) (insert t B) (fun i => i ∉ A) ?_
        (fun _ _ _ h => (mem_sdiff.mp h).2) _ hp
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact htA
      exact disjoint_right.mp hab hi
    · refine back_prop (under G B) A (fun i => i ∉ B)
        (fun _ h => disjoint_left.mp hab h) (fun _ _ _ h => (mem_sdiff.mp h).2) _ hs
  have noT (x : State n) (h : good p x (x p)) : x p ≠ 1 := by
    simp [good, fits, w₀,w₂, show p ∉ B from hpab.2, show p ∉ A from hpab.1] at h
    rcases h with h | ⟨h,_⟩ | ⟨_,h,_⟩ <;> rw [h] <;> decide
  have noU (x : State n) (i : Fin n) (h : good i x (x i)) (hh : x i = 2) :
      i ≠ u ∧ fits i x w₂ (x i) := by
    rcases h with h | h | h | h
    · exact (by rw [hh] at h; contradiction)
    · have e := hh.symm.trans h.1
      rw [h₀] at e
      split at e <;> contradiction
    · have e : (2 : Fin 4) = 1 := hh.symm.trans h.2.1
      contradiction
    · exact h
  apply rare_obstruction hG hr hv good _ (fun _ _ => Or.inl rfl) w₀ w₁ w₂
    (fun _ h => ite_eq_left h) (fun _ h => ite_eq_left h)
    (fun _ => Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)) p u
    (fun _ h => Or.inr (Or.inr (Or.inl ⟨h,rfl,fun _ _ => rfl⟩)))
    (fun _ h => Or.inr (Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩)))
  · intro x h hx
    apply noT x (hx p)
    have nd : ∀ i ∈ ancestors G (insert t B), x i ≠ 3 := by
      apply back_prop
      · intro i hi
        rw [h i hi]
        exact (by decide : (1 : Fin 4) ≠ 3)
      intro i hi j hj
      rcases hx i with hd|h0|h1|h2
      · exact (hi hd).elim
      · rw [h0.2 j hj,h₀]; split <;> decide
      · rw [h1.2.2 j hj]; decide
      · rw [h2.2.2 j hj,h₂]; split <;> decide
    have nz : x p = 1 ∨ x p = 2 := by
      refine hl (fun i => x i = 1 ∨ x i = 2) (Or.inl (h _ (mem_insert_self _ _))) ?_
      intro c hc i hi ib j hj jb
      have all (w : State n) (hw : fits c x w (x c)) :
          ∀ k ∈ insert c (G c), x k = w k := by
        intro k hk
        rcases mem_insert.mp hk with rfl | h
        · exact hw.1
        · exact hw.2 _ h
      rcases hx c with hd|h0|h1|h2
      · exact (nd c hc hd).elim
      · rw [all _ h0 _ hi, all _ h0 _ hj,h₀,h₀,ite_eq_right ib,ite_eq_right jb]
      · rw [all _ h1.2 _ hi, all _ h1.2 _ hj]
      · rw [all _ h2.2 _ hi, all _ h2.2 _ hj,h₂,h₂]
        split_ifs <;> decide
    have nt : ∀ i ∈ ancestors (under G A) (insert t B),
        i ∉ A ∧ i ∈ ancestors G (insert t B) ∧ x i ≠ 2 := by
      apply back_prop
      · intro i hi
        refine ⟨?_,seed_mem_ancestors _ _ hi,?_⟩
        · rcases mem_insert.mp hi with rfl|hi
          · exact htA
          exact disjoint_right.mp hab hi
        · rw [h i hi]; decide
      intro i hi j hj
      obtain ⟨hj,ha⟩ := mem_sdiff.mp hj
      refine ⟨ha,ancestors_parent_closed _ _ hi.2.1 hj,?_⟩
      rcases hx i with hd|h0|h1|h2
      · exact (nd i hi.2.1 hd).elim
      · rw [h0.2 j hj,h₀]; split <;> decide
      · rw [h1.2.2 j hj]; decide
      · exact (hi.2.2 (h2.2.1.trans (ite_eq_right hi.1))).elim
    exact nz.resolve_right (nt p hp).2.2
  · intro x h hx
    have nonzero : ∀ i ∈ ancestors (under G B) A, i ∉ B ∧ (x i = 1 ∨ x i = 2) := by
      refine back_prop _ _ _ (fun i hi => ⟨disjoint_left.mp hab hi, Or.inl (h i hi)⟩) ?_
      intro i hi j hj
      obtain ⟨hj,hb⟩ := mem_sdiff.mp hj
      obtain ⟨hib,hi⟩ := hi
      refine ⟨hb,?_⟩
      rcases hx i with hd | h0 | h1 | h2
      · rcases hi with hi|hi <;> rw [hd] at hi <;> contradiction
      · have he := h0.1
        rw [h₀,ite_eq_right hib] at he
        rcases hi with hi|hi <;> rw [he] at hi <;> contradiction
      · exact Or.inl (h1.2.2 j hj)
      · rw [h2.2.2 j hj,h₂]
        split <;> simp
    have xt : x p = 2 := (nonzero p hs).2.resolve_left (noT _ (hx p))
    have nd : ∀ i ∈ ancestors G A, x i ≠ 3 := by
      apply back_prop G A
      · intro i hi
        rw [h i hi]
        exact (by decide : (1 : Fin 4) ≠ 3)
      intro i hi j hj
      rcases hx i with hd|h0|h1|h2
      · exact (hi hd).elim
      · rw [h0.2 j hj,h₀]; split <;> decide
      · rw [h1.2.2 j hj]; exact (by decide : (1 : Fin 4) ≠ 3)
      · rw [h2.2.2 j hj,h₂]; split <;> decide
    have xp : ClosedOn G A (fun i => x i = 2) := by
      intro c hc i hi ia j hj ja
      change x i = 2 ↔ x j = 2
      have all (w : State n) (hw : fits c x w (x c)) :
          ∀ k ∈ insert c (G c), x k = w k := by
        intro k hk
        rcases mem_insert.mp hk with rfl | h
        · exact hw.1
        · exact hw.2 _ h
      rcases hx c with hd|h0|h1|h2
      · exact (nd c hc hd).elim
      · rw [all _ h0 _ hi, all _ h0 _ hj,h₀,h₀]
        split_ifs <;> decide
      · rw [all _ h1.2 _ hi, all _ h1.2 _ hj]
      · rw [all _ h2.2 _ hi, all _ h2.2 _ hj,h₂,h₂,ite_eq_right ia,ite_eq_right ja]
    exact (noU x u (hx u) (hu _ xt xp)).1 rfl
  · intro _ x hxt hxy hx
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

theorem no_linked_suffix (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    {p a c : Fin n} (hl : Linked G t (R 3) p)
    (ha : a ∈ R 2) (hpa : Reach (under G (insert t (R 3))) p a)
    (he : a ∈ G c) (hy : Reach (under G (R 2)) c y) : False := by
  classical
  obtain ⟨hty,htA,htB,hyA,hyB,hab⟩ := apart hr
  let A := R 2
  let B := R 3
  let w₀ : State n := fun i => if i ∈ B then 1 else 0
  let w₁ : State n := fun _ => 1
  let w₂ : State n := fun i => if i ∈ A then 1 else 2
  let fits (i : Fin n) (x w : State n) (v : Fin 4) :=
    v = w i ∧ ∀ j ∈ G i, x j = w j
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ fits i x w₀ v ∨ (i ≠ p ∧ fits i x w₁ v) ∨ (i ≠ p ∧ fits i x w₂ v)
  have h₀ (i) : w₀ i = (if i ∈ B then 1 else 0) := rfl
  have h₂ (i) : w₂ i = (if i ∈ A then 1 else 2) := rfl
  have hpa' : p ∈ ancestors (under G (insert t B)) A :=
    (mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,hpa⟩
  have hpab : p ∉ insert t B := by
    refine back_prop _ _ (fun i => i ∉ insert t B) ?_ (fun _ _ _ h => (mem_sdiff.mp h).2) _ hpa'
    intro i hi
    simp only [mem_insert,not_or]
    exact ⟨ne_of_mem_of_not_mem hi htA,disjoint_left.mp hab hi⟩
  have noT (x : State n) (h : good p x (x p)) : ¬ (x p = 1 ∨ x p = 2) := by
    have np : p ∉ B := fun h => hpab (mem_insert_of_mem h)
    simp [good,fits,w₀,np] at h
    rcases h with h|⟨h,_⟩ <;> rw [h] <;> decide
  have noU (x : State n) (i : Fin n) (h : good i x (x i)) (hh : x i = 2) :
      i ≠ p ∧ fits i x w₂ (x i) := by
    rcases h with h | h | h | h
    · exact (by rw [hh] at h; contradiction)
    · have e := hh.symm.trans h.1
      rw [h₀] at e
      split at e <;> contradiction
    · have e : (2 : Fin 4) = 1 := hh.symm.trans h.2.1
      contradiction
    · exact h
  apply rare_obstruction hG hr hv good _ (fun _ _ => Or.inl rfl) w₀ w₁ w₂
    (fun _ h => ite_eq_left h) (fun _ h => ite_eq_left h)
    (fun _ => Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)) p p
    (fun _ h => Or.inr (Or.inr (Or.inl ⟨h,rfl,fun _ _ => rfl⟩)))
    (fun _ h => Or.inr (Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩)))
  · intro x h hx
    apply noT x (hx p)
    have nd : ∀ i ∈ ancestors G (insert t B), x i ≠ 3 := by
      apply back_prop
      · intro i hi
        rw [h i hi]
        exact (by decide : (1 : Fin 4) ≠ 3)
      intro i hi j hj
      rcases hx i with hd|h0|h1|h2
      · exact (hi hd).elim
      · rw [h0.2 j hj,h₀]; split <;> decide
      · rw [h1.2.2 j hj]; decide
      · rw [h2.2.2 j hj,h₂]; split <;> decide
    have nz : x p = 1 ∨ x p = 2 := by
      refine hl (fun i => x i = 1 ∨ x i = 2) (Or.inl (h _ (mem_insert_self _ _))) ?_
      intro c hc i hi ib j hj jb
      have all (w : State n) (hw : fits c x w (x c)) :
          ∀ k ∈ insert c (G c), x k = w k := by
        intro k hk
        rcases mem_insert.mp hk with rfl | h
        · exact hw.1
        · exact hw.2 _ h
      rcases hx c with hd|h0|h1|h2
      · exact (nd c hc hd).elim
      · rw [all _ h0 _ hi, all _ h0 _ hj,h₀,h₀,ite_eq_right ib,ite_eq_right jb]
      · rw [all _ h1.2 _ hi, all _ h1.2 _ hj]
      · rw [all _ h2.2 _ hi, all _ h2.2 _ hj,h₂,h₂]
        split_ifs <;> decide
    exact nz
  · intro x h hx
    apply noT x (hx p)
    have nonzero : ∀ i ∈ ancestors (under G (insert t B)) A,
        i ∉ insert t B ∧ (x i = 1 ∨ x i = 2) := by
      apply back_prop
      · intro i hi
        exact ⟨by simp only [mem_insert,not_or]; exact
          ⟨ne_of_mem_of_not_mem hi htA,disjoint_left.mp hab hi⟩,Or.inl (h _ hi)⟩
      intro i hi j hj
      obtain ⟨hj,hb⟩ := mem_sdiff.mp hj
      obtain ⟨hib,hi⟩ := hi
      have nb : i ∉ B := fun h => hib (mem_insert_of_mem h)
      refine ⟨hb,?_⟩
      rcases hx i with hd | h0 | h1 | h2
      · rcases hi with hi|hi <;> rw [hd] at hi <;> contradiction
      · have he := h0.1
        rw [h₀,ite_eq_right nb] at he
        rcases hi with hi|hi <;> rw [he] at hi <;> contradiction
      · exact Or.inl (h1.2.2 j hj)
      · rw [h2.2.2 j hj,h₂]
        split <;> simp
    exact (nonzero p hpa').2
  · intro _ x hxt hxy hx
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
    have xc := (step c ((mem_ancestors_singleton_iff _ _ _).mpr hy)).2
    have ct : c ≠ t := by
      rintro rfl
      rw [ht'] at xc
      contradiction
    have xa : x a = 1 := ((noU x c (hx c ct) xc).2.2 a he).trans (ite_eq_left ha)
    have nz : ∀ i ∈ ancestors (under G (insert t B)) {a},
        i ∉ insert t B ∧ (x i = 1 ∨ x i = 2) := by
      apply back_prop
      · intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨by simp only [mem_insert,not_or]; exact
          ⟨ne_of_mem_of_not_mem ha htA,disjoint_left.mp hab ha⟩,Or.inl xa⟩
      intro i hi j hj
      obtain ⟨hj,hb⟩ := mem_sdiff.mp hj
      obtain ⟨hib,hi⟩ := hi
      have nb : i ∉ B := fun h => hib (mem_insert_of_mem h)
      refine ⟨hb,?_⟩
      rcases hx i (fun e => hib (mem_insert.mpr (Or.inl e))) with hd | h0 | h1 | h2
      · rcases hi with hi|hi <;> rw [hd] at hi <;> contradiction
      · have he := h0.1
        rw [h₀,ite_eq_right nb] at he
        rcases hi with hi|hi <;> rw [he] at hi <;> contradiction
      · exact Or.inl (h1.2.2 j hj)
      · rw [h2.2.2 j hj,h₂]
        split <;> simp
    exact noT x (hx p (fun e => hpab (mem_insert.mpr (Or.inl e))))
      (nz p ((mem_ancestors_singleton_iff _ _ _).mpr hpa)).2
  · intro i x x' h
    funext v
    have e (w : State n) : fits i x w v = fits i x' w v := by
      unfold fits
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h j hj])
    simp only [good,e]

-- Propagate a predicate outside A along an oriented part of a moral path.
private theorem along_closed {p a : Fin n} (ha : a ∈ A) (hp : p ∉ A)
    (path : Reach (under G A) p a)
    {P : Fin n → Prop} (start : P p) (cl : ClosedOn G A P) :
    ∀ i ∈ G a, i ∉ A → P i := by
  have walk {j} (q : Reach (under G A) p j) :
      j ∈ ancestors G A → j ∉ A → P j := by
    induction q with
    | refl => exact fun _ _ => start
    | @tail b d _ e ih =>
      intro hd nd
      obtain ⟨e,nb⟩ := mem_sdiff.mp e
      exact (cl d hd b (mem_insert_of_mem e) nb d (mem_insert_self _ _) nd).mp
        (ih (ancestors_parent_closed _ _ hd e) nb)
  intro i hi ni
  have h := seed_mem_ancestors G _ ha
  rcases path.cases_tail with rfl|⟨b,q,e⟩
  · exact (hp ha).elim
  obtain ⟨e,nb⟩ := mem_sdiff.mp e
  exact (cl _ h _ (mem_insert_of_mem e) nb i (mem_insert_of_mem hi) ni).mp
    (walk q (ancestors_parent_closed _ _ h e) nb)

private theorem no_exposed_suffix (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    {a : Fin n} (ha : a ∈ R 2) (he : Exposed G t y (R 3) a)
    {c : Fin n} (e : a ∈ G c) (q : Reach (under G (R 2)) c y) : False := by
  have ay : Reach G a y := (reach_mono (sub_under _ _) q).head e
  rcases he with ⟨p,hl,h,h'⟩|⟨_,b,hb,ht,pa⟩
  · apply no_linked_suffix hG hr hv hl ha _ e q
    by_cases hty : t ∈ ancestors G {y}
    · exact h' hty
    have eq : under G (insert t (R 3)) = under (under G (R 3)) {t} := by
      funext i; ext j; simp [under]; tauto
    rw [eq]
    apply reach_under_of_no_through _ h
    rintro i hi ⟨_,h1⟩
    obtain rfl := mem_singleton.mp hi
    exact hty ((mem_ancestors_singleton_iff _ _ _).mpr
      ((reach_mono (sub_under _ _) h1).trans ay))
  exact no_desc_B_anc_Y hG hr hv hb ht (pa.trans ay)

private theorem sink_away {a : Fin n} (_ha : a ∈ A) (hG : Acyclic G)
    (hy : ¬ Reach G a y)
    (hw : ∀ j ∈ A, Reach G a j → a = j) :
    ∀ c ∈ ancestors G (insert y A), a ∉ G c := by
  intro c hc e
  obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  rcases mem_insert.mp hj with rfl | hj
  · exact hy (p.head e)
  obtain rfl := hw j hj (p.head e)
  obtain ⟨r,h⟩ := hG
  exact (not_lt_of_ge (reach_rank h p)) (h c _ e)

private theorem exposed_sink_contact (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2) (R 3))
    {a : Fin n} (ha : a ∈ R 2) (he : Exposed G t y (R 3) a)
    (hw : ∀ j ∈ R 2, Reach G a j → a = j) :
    ∃ u, u ∉ R 2 ∧ u ∈ ancestors G (R 2) ∧ Reach (under G (R 2)) u y ∧
      ∀ P, ClosedOn G (R 2) P → (∀ k ∈ G a, k ∉ R 2 → P k) → P u := by
  apply sink_contact ha (apart hr).2.2.2.1 _ (red.1 _ ha).1
  apply sink_away ha hG _ hw
  intro ay
  rcases ay.cases_head with e | ⟨c,e,p⟩
  · exact (apart hr).2.2.2.1 (e ▸ ha)
  apply no_exposed_suffix hG hr hv ha he e
  apply reach_under_of_no_through _ p
  rintro i hi ⟨q,_⟩
  obtain rfl := hw i hi (q.head e)
  obtain ⟨r,h⟩ := hG
  exact (not_lt_of_ge (reach_rank h q)) (h c _ e)

private theorem exposed_sink_block (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2) (R 3))
    {a : Fin n} (ha : a ∈ R 2) (he : Exposed G t y (R 3) a)
    (hw : ∀ j ∈ R 2, Reach G a j → a = j)
    {p : Fin n} (pp : Reach (under G (R 2)) p a) (np : p ∉ R 2) :
    (p = t → t ∈ ancestors G {y} → False) ∧
    (Linked G t (R 3) p → p ∈ ancestors (under G (R 2)) (insert t (R 3)) →
      p ∈ ancestors (under G (R 3)) (R 2) → False) := by
  obtain ⟨u,_,_,uy,uc⟩ := exposed_sink_contact hG hr hv red ha he hw
  have bridge (P : Fin n → Prop) (s : P p) (cl : ClosedOn G (R 2) P) : P u :=
    uc P cl (along_closed ha np pp s cl)
  constructor
  · rintro rfl ht
    apply no_color_bridge hG hr hv (p := p) (seed_mem_ancestors _ _ (mem_singleton_self _))
      (causal_start hG hr hv ht) uy bridge
  · exact fun hl hp hs => no_linked_bridge hG hr hv hl hp hs uy bridge

private theorem linked_anc {p : Fin n} (hl : Linked G t B p) :
    p ∈ ancestors G (insert t B) := by
  refine hl (fun i => i ∈ ancestors G (insert t B))
    (seed_mem_ancestors _ _ (mem_insert_self _ _)) ?_
  intro c hc i hi _ j hj _
  have sub : insert c (G c) ⊆ ancestors G (insert t B) :=
    insert_subset hc fun _ he => ancestors_parent_closed _ _ hc he
  exact iff_of_true (sub hi) (sub hj)

private theorem linked_hit {p : Fin n} (hl : Linked G t B p)
    (h : p ∉ ancestors (under G A) (insert t B)) :
    ∃ j ∈ A, Linked G t B j := by
  classical
  obtain ⟨v,hv,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp (linked_anc hl)
  by_contra hn
  apply h
  apply (mem_ancestors_iff_reaches _ _ _).mpr
  have step {j} (w : Reach G p j) (hj : j ∈ ancestors G (insert t B)) :
      (∃ i ∈ insert t B, Reach (under G A) p i) ∨
      (Reach (under G A) p j ∧ Linked G t B j) := by
    induction w with
    | refl => exact Or.inr ⟨.refl,hl⟩
    | @tail i j w e ih =>
      rcases ih (ancestors_parent_closed _ _ hj e) with out|⟨r,l⟩
      · exact Or.inl out
      by_cases bi : i ∈ B
      · exact Or.inl ⟨i,mem_insert_of_mem bi,r⟩
      have path : Reach (under G A) p j := r.tail (mem_sdiff.mpr ⟨e,fun hh => hn ⟨i,hh,l⟩⟩)
      by_cases bj : j ∈ B
      · exact Or.inl ⟨j,mem_insert_of_mem bj,path⟩
      exact Or.inr ⟨path,link_step hj (mem_insert_of_mem e) bi (mem_insert_self _ _) bj l⟩
  rcases step q (seed_mem_ancestors _ _ hv) with out|⟨r,_⟩
  · exact out
  · exact ⟨v,hv,r⟩

-- Any counterexample after pruning must contain one of two specific
-- connections between the members of A and the other conditioned variables.
private theorem chain_or_link (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2) (R 3))
    (hf : ¬ C.HoldsSets G R) :
    (∃ i ∈ R 2, ∃ j ∈ R 2, i ≠ j ∧ Reach G i j) ∨
    (∃ i ∈ R 2, Linked G t (R 3) i) := by
  classical
  by_contra hn
  obtain ⟨nc,nl⟩ := not_or.mp hn
  have ant (a) (ha : a ∈ R 2) (j) (hj : j ∈ R 2) (p : Reach G a j) : a = j :=
    by_contra fun ne => nc ⟨a,ha,j,hj,ne,p⟩
  obtain ⟨a,ha,he⟩ := exposed_of_failure hG hr hv red hf
  have path (i) (ni : i ∉ R 2) (p : Reach G i a) : Reach (under G (R 2)) i a := by
    obtain ⟨rank,h⟩ := hG
    rcases p.cases_tail with rfl | ⟨b,q,e⟩
    · exact (ni ha).elim
    have nb (j) (hj : j ∈ R 2) (r : Reach G j b) : False := by
      obtain rfl := ant j hj a ha (r.tail e)
      exact (not_lt_of_ge (reach_rank h r)) (h _ _ e)
    exact (reach_under_of_no_through _ q (fun j hj v => nb j hj v.2)).tail
      (mem_sdiff.mpr ⟨e,fun hh => nb b hh .refl⟩)
  have b {p : Fin n} := exposed_sink_block hG hr hv red ha he (ant a ha) (p := p)
  rcases he with ⟨p,hl,pa,_⟩|⟨ty,v,_,tv,va⟩
  · have np : p ∉ R 2 := fun h => nl ⟨p,h,hl⟩
    apply (b (path p np (reach_mono (sub_under _ _) pa)) np).2 hl
    · exact by_contra fun h => nl (linked_hit hl h)
    · exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,pa⟩
  · have nt := (apart hr).2.1
    exact (b (path t nt (tv.trans va)) nt).1 rfl ty

/-- Necessity when no node of A is an ancestor of T, B or another node of A. -/
theorem necessary_terminal (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ha : ∀ i ∈ R 2, i ∉ ancestors G (insert t (R 3)) ∧
      ∀ j ∈ R 2, i ∈ ancestors G {j} → i = j) : Crit.Pruned C D G R := by
  apply prune_with hG (fun A B => ∀ i ∈ A, i ∉ ancestors G (insert t B) ∧
      ∀ j ∈ A, i ∈ ancestors G {j} → i = j) _ _ hr hv ha
  · intro A B A' B' sa sb h i hi
    obtain ⟨h₁,h₂⟩ := h i (sa hi)
    refine ⟨fun hh => h₁ ?_,fun j hj => h₂ j (sa hj)⟩
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hh
    exact (mem_ancestors_iff_reaches _ _ _).mpr
      ⟨v,insert_subset_insert _ sb hv,p⟩
  intro S hs val red h
  by_contra hf
  rcases chain_or_link hG hs val red hf with ⟨i,hi,j,hj,ne,p⟩|⟨i,hi,hl⟩
  · exact ne ((h i hi).2 _ hj ((mem_ancestors_singleton_iff _ _ _).mpr p))
  · exact (h i hi).1 (linked_anc hl)

-- Testing the formula against any real function of the outcome.
private theorem test_marginal (P : (∀ i, Fin (card i)) → ℝ)
    (y : Fin n) (g : Fin (card y) → ℝ) (hy : y ∉ A)
    (z : ∀ i, Fin (card i)) :
    ∑ v, g v * marg P (insert y A) (Function.update z y v) =
      marg (fun w => g (w y) * P w) A z := by
  classical
  simp only [marg, sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  have e (v : Fin (card y)) : (∀ i ∈ insert y A, w i = Function.update z y v i) ↔
      w y = v ∧ (∀ i ∈ A, w i = z i) := by
    simp only [forall_mem_insert,Function.update_self]
    exact and_congr_right fun _ => forall₂_congr fun i hi => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hy)]
  simp only [e, ite_and, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]

private theorem weighted_valid (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ) (x : ∀ i, Fin (card i)) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (insert t (R 3)) z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w y) * M.joint w) (R 2) z / marg M.joint (R 2) z))) =
      ∑ w, g (w y) * M.doJoint {t} x w := by
  classical
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have yu : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  have eq (v : Fin (card y)) :
      (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (insert t (R 3)) z *
        (cond M.joint (R 3) ∅ z *
          (marg M.joint (insert y (R 2)) (Function.update z y v) /
            marg M.joint (R 2) z))) =
      marg (M.doJoint {t} x) (insert y ∅) (Function.update x y v) := by
    have e := hv card M (Function.update x y v)
    rw [eval_score hr,score,Model.effect,M.doJoint_congr {t} (x0' := x)
      (by simp [Function.update_of_ne ty])] at e
    rw [insert_empty,← e]
    apply sum_nbij' (fun z => Function.update z y v) (fun z => Function.update z y (x y))
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at *
      intro i hi
      by_cases h : i = y
      · subst i; simp
      simp [Function.update_of_ne h,hz i hi]
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at *
      intro i hi
      by_cases h : i = y
      · subst i; simp
      simpa [Function.update_of_ne h] using hz i hi
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at hz
      have h := hz y yu
      simp [← h]
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at hz
      have h := hz y yu
      rw [Function.update_self] at h
      simp [← h]
    · intro z _
      have cm (S H) (h : y ∉ S ∪ H) :
          cond M.joint S H (Function.update z y v) = cond M.joint S H z :=
        cond_congr _ _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi h) _ _
      rw [cm (R 2) _ (by simp [ya,yb,Ne.symm ty]),cm (R 3) _ (by simp [yb])]
      simp only [cond]
      rw [← insert_eq, marg_congr M.joint (R 2) (z' := z)
        (z := Function.update z y v) (fun i hi => Function.update_of_ne
          (ne_of_mem_of_not_mem hi ya) _ _)]
  have e := congrArg (fun f : Fin (card y) → ℝ => ∑ v, g v * f v) (funext eq)
  rw [test_marginal _ _ _ (notMem_empty _) _,marg_empty] at e
  rw [← e]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := off _ _)]
  apply sum_congr rfl
  intro z _
  rw [← test_marginal M.joint y g ya z, sum_div, mul_sum, mul_sum]
  apply sum_congr rfl
  intro v _
  ring

private theorem effect_eq_marg_uniform {n m : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (M : Model G (fun _ => Fin m)) (t y : Fin n) (ht : t ∉ ancestors G {y})
    (x : Fin n → Fin m) :
    M.effect t y x = marg M.joint {y} x := by
  classical
  let K (i : Fin n) (z : Fin n → Fin m) (v : Fin m) : ℝ :=
    if i = t then (if v = x t then 1 else 0) else M.cpt i z v
  have hK (i : Fin n) (z z' : Fin n → Fin m) (h : ∀ j ∈ G i, z j = z' j) :
      K i z = K i z' := by
    funext v
    simp [K, M.local_ i z z' h]
  have hn (i : Fin n) (z : Fin n → Fin m) : ∑ v, K i z v = 1 := by
    by_cases hi : i = t <;> simp [K, hi, M.norm]
  have e : M.doJoint {t} x = fun z => ∏ i, K i z (z i) := by
    funext z
    rw [Model.doJoint, ← erase_eq, ← mul_prod_erase _ _ (mem_univ t)]
    have hp : ∏ i ∈ univ.erase t, K i z (z i) = ∏ i ∈ univ.erase t, M.cpt i z (z i) :=
      prod_congr rfl (fun i hi => ite_eq_right (ne_of_mem_erase hi))
    simp only [hp, K, ite_eq_left rfl, mem_singleton, forall_eq]
    split_ifs <;> simp
  let A := ancestors G {y}
  have ha : ∀ i ∈ A, G i ⊆ A := fun _ hi _ hj => ancestors_parent_closed _ _ hi hj
  have hsub : {y} ⊆ A := seed_mem_ancestors _ _
  unfold Model.effect Model.joint
  rw [e, ancestral hG K hK hn ha _ hsub, ancestral hG M.cpt M.local_ M.norm ha _ hsub]
  exact sum_congr rfl (fun z _ => prod_congr rfl (fun i hi =>
    ite_eq_right (show i ≠ t from fun e => ht (e ▸ hi))))

-- Transfer a signed outcome test to the unperturbed adjustment weights.
-- All proper subsets of the marked families have zero outcome moment.
private theorem test_transfer (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ)
    (x : ∀ i, Fin (card i)) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (D : Finset (Fin n)) (ht : Disjoint H D)
    (hd : ∀ N : Model G (fun i => Fin (card i)),
      (∑ w, g (w y) * N.doJoint {t} x w) = ∑ w, g (w y) * N.doJoint D x w)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (R 2) z = 0)
    (target : ∀ S : Finset (Fin n), Disjoint S D → S ≠ H →
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (insert t (R 3)) z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (R 2) z /
        marg M.joint (R 2) z))) =
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, L i w (w i) := by
  classical
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (R 2) z
  let goal := ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, f w i
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) (R 2) z = (1-s)^H.card * q z := by
    simp only [P,expn,marg,mul_sum]
    rw [sum_comm, sum_eq_single_of_mem H (mem_powerset.mpr (subset_univ _))]
    · simp only [q,marg,mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    · intro J _ ne
      have h := congrArg ((1-s)^J.card * ·) (zero J ne z)
      simp only [marg,mul_sum,mul_zero] at h
      rw [← h]
      apply sum_congr rfl
      intro w _
      change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
      ring
  have ex (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
      ∃ N : Model G (fun i => Fin (card i)), N.joint = P s ∧
        ∑ w, g (w y) * N.doJoint D x w = (1-s)^H.card * goal := by
    let N : Model G (fun i => Fin (card i)) := {
      cpt := fun i w v => M.cpt i w v * ((1-s) * L i w v + 1)
      local_ := by intro i w w' h; rw [M.local_ _ _ _ h,loc _ _ _ h]
      pos := by
        intro i w v
        apply mul_pos (M.pos _ _ _)
        linarith [mul_le_mul_of_nonneg_left (small i w v) (sub_nonneg.mpr hs')]
      norm := by
        intro i w
        simp only [mul_add,mul_one,mul_left_comm (M.cpt i w _) (1-s),sum_add_distrib,
          ← mul_sum,norm,M.norm,mul_zero,zero_add]
    }
    refine ⟨N,?_,?_⟩
    · funext w
      simp only [N, P, Model.joint,prod_mul_distrib]
      rfl
    have ed (w) : N.doJoint D x w = M.doJoint D x w * ∏ i ∈ U, K s w i := by
      simp only [Model.doJoint,N,prod_mul_distrib]
      split
      · rfl
      · rw [zero_mul]
    simp only [ed,expn,mul_sum]
    rw [sum_comm]
    have sub : H ⊆ U := fun i hi => mem_sdiff.mpr ⟨mem_univ _,
      disjoint_left.mp ht hi⟩
    rw [sum_eq_single_of_mem H (mem_powerset.mpr sub)]
    · simp only [goal,mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    intro J hJ ne
    have h := congrArg ((1-s)^J.card * ·) (target J (disjoint_left.mpr fun _ hi =>
      (mem_sdiff.mp (mem_powerset.mp hJ hi)).2) ne)
    simp only [mul_sum,mul_zero] at h
    rw [← h]
    apply sum_congr rfl
    intro w _
    change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
    ring
  let a := R 2
  let b := R 3
  let d := insert t b
  let numer (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) (a ∪ d) z * (marg (P s) (b ∪ ∅) z * q z)
  let denom (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) d z * (marg (P s) ∅ z * marg (P s) a z)
  have pol (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
      Pol (fun s => marg (P s) S z) := by
    apply pol_sum _ (fun w s => P s w)
    intro w
    refine pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_)
    intro i
    refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
    intro s
    unfold K
    ring
  have frac (z s) :
      numer z s / denom z s = cond (P s) a d z *
        (cond (P s) b ∅ z * (q z / marg (P s) a z)) := by
    simp only [numer,denom,cond,div_mul_div_comm]
  have h : ∑ z ∈ off (a ∪ b) x, numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) ⟨0,deg_const _ _⟩))
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) (pol _ _)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le
      have eq := weighted_valid hr hv N g x
      rw [hd,he,e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [← eq,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [frac,signed]
      change _ = cond (P s) a d z * (cond (P s) b ∅ z * (_ / marg (P s) a z))
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (mul_pos (positive_margin _ _ _) (positive_margin _ _ _))
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [frac,ep] at h
  exact h

-- A set of marked tables, connected by arrows whose tails are outside
-- the conditioning set A. Each of these arrows will get an independent sign.
structure Network (G : Graph (Fin n)) (A : Finset (Fin n)) (t y : Fin n) where
  H : Finset (Fin n)
  E : Finset (Fin n × Fin n)
  start : y ∈ H
  omitT : t ∈ ancestors G {y} → t ∉ H
  edge : ∀ e ∈ E, e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  exit : ∀ i ∈ H, i ∉ A → i ≠ y → ∃ j, (i,j) ∈ E
  connected : ∀ S ⊆ H, y ∈ S → (∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S) → S = H

private noncomputable def signs (E : Finset (Fin n × Fin n))
    (bit : Fin n → Fin n → ℝ) (i : Fin n) :=
    ∏ e ∈ E, ((if i = e.1 then bit e.1 e.2 else (1 : ℝ)) *
               (if i = e.2 then bit e.1 e.2 else (1 : ℝ)))

private theorem signs_prod (E : Finset (Fin n × Fin n))
    (bit : Fin n → Fin n → ℝ) (S : Finset (Fin n)) :
    (∏ i ∈ S, signs E bit i) =
    ∏ e ∈ E, ((if e.1 ∈ S then bit e.1 e.2 else (1 : ℝ)) *
               (if e.2 ∈ S then bit e.1 e.2 else (1 : ℝ))) := by
  unfold signs
  rw [prod_comm]
  simp only [prod_mul_distrib,prod_ite_eq']

private theorem sign_cut {E : Finset (Fin n × Fin n)}
    {bit bit' : Fin n → Fin n → ℝ} {i j : Fin n} (S : Finset (Fin n))
    (e : (i,j) ∈ E) (cut : ¬ (i ∈ S ↔ j ∈ S))
    (diff : bit' i j = -bit i j)
    (same : ∀ a b, (a,b) ≠ (i,j) → bit' a b = bit a b) :
    (∏ k ∈ S, signs E bit' k) = -(∏ k ∈ S, signs E bit k) := by
  rw [signs_prod,signs_prod,← mul_prod_erase _ _ e,← mul_prod_erase _ _ e]
  let z (b : Fin n → Fin n → ℝ) (u : Fin n × Fin n) :=
    (if u.1 ∈ S then b u.1 u.2 else 1) * (if u.2 ∈ S then b u.1 u.2 else 1)
  have eq : ∏ u ∈ E.erase (i,j), z bit' u = ∏ u ∈ E.erase (i,j), z bit u := by
    refine prod_congr rfl fun u hu => ?_
    unfold z
    rw [same _ _ (ne_of_mem_erase hu)]
  change z bit' (i,j) * (∏ u ∈ E.erase (i,j), z bit' u) =
    -(z bit (i,j) * (∏ u ∈ E.erase (i,j), z bit u))
  rw [eq,← neg_mul]
  congr 1
  simp only [z,diff]
  split_ifs <;> first | ring1 | tauto

private abbrev Shade (n : ℕ) := Fin n → Bool
private abbrev Colors (n m : ℕ) := Fin (Fintype.card (Fin m × Shade n))

variable {m : ℕ}
private noncomputable def paint (n m : ℕ) := Fintype.equivFin (Fin m × Shade n)
private noncomputable def core (v : Colors n m) : Fin m := ((paint n m).symm v).1
private noncomputable def tint (v : Colors n m) (j : Fin n) : ℝ :=
  if ((paint n m).symm v).2 j then 1 else -1
private noncomputable def toggle (v : Colors n m) (j : Fin n) : Colors n m :=
  let z := (paint n m).symm v
  paint n m (z.1, Function.update z.2 j (!z.2 j))
private theorem toggled (v : Colors n m) (j : Fin n) :
    toggle (toggle v j) j = v ∧ core (toggle v j) = core v ∧
    tint (toggle v j) j = -tint v j ∧
    (∀ i, i ≠ j → tint (toggle v j) i = tint v i) := by
  simp only [toggle,core,tint,Equiv.symm_apply_apply,Function.update_self,
    Function.update_idem,Bool.not_not,Function.update_eq_self,Prod.mk.eta,
    Equiv.apply_symm_apply,true_and]
  constructor
  · cases ((paint n m).symm v).2 j <;> simp
  intro i hi
  rw [Function.update_of_ne hi]

private abbrev Scene (n m : ℕ) := Fin n → Colors n m

private noncomputable def reverseBit (w : Scene n m) (i j : Fin n) : Scene n m :=
  Function.update w i (toggle (w i) j)

private theorem reverse_prop (w : Scene n m) (i j : Fin n) :
    reverseBit (reverseBit w i j) i j = w ∧ core ∘ reverseBit w i j = core ∘ w ∧
    tint (reverseBit w i j i) j = -tint (w i) j ∧
    (∀ a b, (a,b) ≠ (i,j) → tint (reverseBit w i j a) b = tint (w a) b) := by
  have h := toggled (w i) j
  simp only [reverseBit,Function.update_self,Function.update_idem,h.1,Function.update_eq_self]
  refine ⟨trivial,?_,h.2.2.1,?_⟩
  · funext a
    by_cases e : a = i
    · subst a; simp [h.2.1]
    simp [e]
  intro a b ne
  by_cases e : a = i
  · subst a
    rw [Function.update_self]
    exact h.2.2.2 b (fun e => ne (by rw [e]))
  rw [Function.update_of_ne e]

private theorem vanish {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (u : ι → ι) (inv : ∀ w, u (u w) = w) (mem : ∀ w ∈ s, u w ∈ s)
    (neg : ∀ w, f (u w) = -f w) : ∑ w ∈ s, f w = 0 := by
  apply sum_involution (fun w _ => u w)
  · intro w _; rw [neg]; ring
  · intro w _ h e
    have he := neg w
    rw [e] at he
    exact h (by linarith)
  · exact mem
  · exact fun w _ => inv w

private noncomputable def marked (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (i : Fin n) (w : Scene n m) : ℝ :=
  if i ∈ N.H then K i (core ∘ w) *
    ((if i = y then tint (w y) y else 1) * signs N.E (tint ∘ w) i) else 0

private theorem marked_prod (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (S : Finset (Fin n)) (hs : S ⊆ N.H)
    (w : Scene n m) :
    (∏ i ∈ S, marked N K i w) = (∏ i ∈ S, K i (core ∘ w)) *
    ((if y ∈ S then tint (w y) y else 1) * ∏ i ∈ S, signs N.E (tint ∘ w) i) := by
  unfold marked
  rw [prod_congr rfl (fun i hi => ite_eq_left (hs hi))]
  simp only [prod_mul_distrib,prod_ite_eq']

private theorem marked_all (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (w : Scene n m) :
    tint (w y) y * (∏ i ∈ N.H, marked N K i w) = ∏ i ∈ N.H, K i (core ∘ w) := by
  have sq (a b : Fin n) : tint (w a) b * tint (w a) b = 1 := by
    unfold tint; split <;> norm_num
  rw [marked_prod N K _ Subset.rfl,ite_eq_left N.start, signs_prod]
  have eq : (∏ e ∈ N.E,
    ((if e.1 ∈ N.H then tint (w e.1) e.2 else 1) *
    (if e.2 ∈ N.H then tint (w e.1) e.2 else 1))) = 1 := by
    apply prod_eq_one
    intro e he
    rw [ite_eq_left (N.edge e he).1,ite_eq_left (N.edge e he).2.1,sq]
  simp only [Function.comp_apply,eq,mul_one]
  rw [mul_left_comm, sq, mul_one]

private theorem not_loop (hG : Acyclic G) (N : Network G A t y) (i : Fin n) :
    (i,i) ∉ N.E := by
  obtain ⟨r,hr⟩ := hG
  exact fun h => lt_irrefl _ (hr i i (N.edge _ h).2.2.2)

private theorem marked_zero (hG : Acyclic G) (hy : y ∉ A)
    (N : Network G A t y) (K : Fin n → (Fin n → Fin m) → ℝ)
    (S : Finset (Fin n)) (ne : S ≠ N.H)
    (D : Finset (Scene n m)) (P : Scene n m → ℝ)
    (hD : ∀ i ∉ A, i ∈ N.H → ∀ j w, w ∈ D → reverseBit w i j ∈ D)
    (hP : ∀ i ∉ A, i ∈ N.H → ∀ j w, P (reverseBit w i j) = P w) :
    ∑ w ∈ D, tint (w y) y * P w * ∏ i ∈ S, marked N K i w = 0 := by
  classical
  by_cases sub : S ⊆ N.H
  case neg =>
    obtain ⟨i,hi,ni⟩ := not_subset.mp sub
    exact sum_eq_zero fun w _ => by rw [prod_eq_zero hi (by simp [marked,ni]),mul_zero]
  have nt (i) (h : i ∈ N.H) := h
  by_cases ys : y ∈ S
  · have h : ∃ e ∈ N.E, ¬ (e.1 ∈ S ↔ e.2 ∈ S) := by
      by_contra hn
      exact ne (N.connected _ sub ys fun e he => by_contra fun n => hn ⟨e,he,n⟩)
    obtain ⟨⟨i,j⟩,e,cut⟩ := h
    have ia : i ∉ A := (N.edge _ e).2.2.1
    have it : i ∈ N.H := nt i (N.edge _ e).1
    apply vanish D _ (fun w => reverseBit w i j) (fun w => (reverse_prop w i j).1) (hD i ia it j)
    intro w
    have r := reverse_prop w i j
    have yy : (y,y) ≠ (i,j) := fun h => not_loop hG N y (h.symm ▸ e)
    rw [marked_prod _ _ _ sub,marked_prod N K S sub w, hP i ia it, r.2.1, r.2.2.2 _ _ yy,
      sign_cut (bit' := tint ∘ reverseBit w i j) (bit := tint ∘ w) S e cut r.2.2.1 r.2.2.2]
    ring
  · have yt := nt y N.start
    apply vanish D _ (fun w => reverseBit w y y) (fun w => (reverse_prop w y y).1) (hD y hy yt y)
    intro w
    have r := reverse_prop w y y
    rw [marked_prod _ _ _ sub,marked_prod N K S sub w, hP y hy yt, r.2.1, r.2.2.1,ite_eq_right ys]
    have eq (i : Fin n) : signs N.E (tint ∘ reverseBit w y y) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      have h : (e.1,e.2) ≠ (y,y) := fun h => not_loop hG N y (h ▸ he)
      simp only [Function.comp_apply,r.2.2.2 _ _ h]
    simp only [eq,ys,ite_false]
    ring

private theorem marked_local (N : Network G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (i : Fin n) (w w' : Scene n m) (h : ∀ j ∈ insert i (G i), w j = w' j) :
    marked N K i w = marked N K i w' := by
  have s : signs N.E (tint ∘ w) i = signs N.E (tint ∘ w') i := by
    apply prod_congr rfl
    intro e he
    by_cases ei : i = e.1
    · rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert.mpr (Or.inl ei.symm))]
    by_cases ej : i = e.2
    · subst i
      rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert_of_mem (N.edge _ he).2.2.2)]
    simp [ei,ej]
  unfold marked
  rw [s,loc i (core ∘ w) (core ∘ w') (fun j hj => congrArg core (h j hj))]
  by_cases e : i = y
  · subst i; rw [h y (mem_insert_self _ _)]
  simp [e]

private theorem marked_bound (N : Network G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
    (bound : ∀ i w, |K i w| ≤ 1) (i : Fin n) (w : Scene n m) :
    -1 ≤ marked N K i w := by
  have abs (a b : Fin n) : |tint (w a) b| = 1 := by
    unfold tint; split <;> norm_num
  apply (abs_le.mp (show |marked N K i w| ≤ 1 from ?_)).1
  unfold marked
  split
  · rw [abs_mul,abs_mul]
    have h : |signs N.E (tint ∘ w) i| = 1 := by
      unfold signs
      rw [show ∀ (s : Finset (Fin n × Fin n)) (f : Fin n × Fin n → ℝ), |∏ i ∈ s, f i| = ∏ i ∈ s, |f i| by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s h ih => rw [prod_insert h,prod_insert h,abs_mul,ih]]
      apply prod_eq_one
      intro e _
      rw [abs_mul]
      split_ifs <;> simp [abs]
    rw [h]
    split <;> simpa [abs] using bound i (core ∘ w)
  · simp

private noncomputable def wide (M : Model G (fun _ => Fin m)) :
    Model G (fun _ => Colors n m) where
  cpt i w v := M.cpt i (core ∘ w) (core v) / Fintype.card (Shade n)
  local_ i w w' h := by rw [M.local_ _ (core ∘ w) (core ∘ w') (fun j hj => congrArg core (h j hj))]
  pos i w v := div_pos (M.pos _ _ _) (Nat.cast_pos.mpr Fintype.card_pos)
  norm i w := by
    rw [← (paint n m).sum_comp, Fintype.sum_prod_type]
    have h : (Fintype.card (Shade n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    simp only [core,Equiv.symm_apply_apply,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ h,M.norm]

private theorem core_update (w : Scene n m) (i : Fin n) (v : Colors n m) :
    core ∘ Function.update w i v = Function.update (core ∘ w) i (core v) := by
  funext j
  by_cases e : j = i <;> simp [e]

private theorem marked_norm (hG : Acyclic G) (N : Network G A t y)
    (M : Model G (fun _ => Fin m)) (K : Fin n → (Fin n → Fin m) → ℝ)
    (norm : ∀ i ∈ N.H, i ∈ A → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0)
    (i : Fin n) (w : Scene n m) :
    ∑ v, (wide M).cpt i w v * marked N K i (Function.update w i v) = 0 := by
  classical
  by_cases hi : i ∈ N.H
  case neg => simp [marked,hi]
  by_cases ha : i ∈ A ∧ i ≠ y
  · have sig (v) : signs N.E (tint ∘ Function.update w i v) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      have ni : e.1 ≠ i := ne_of_mem_of_not_mem ha.1 (N.edge e he).2.2.1 |>.symm
      simp only [Function.comp_apply,Function.update_of_ne ni]
    simp only [marked,ite_eq_left hi,ite_eq_right ha.2,sig,wide,one_mul,core_update]
    rw [← (paint n m).sum_comp,Fintype.sum_prod_type]
    simp only [core,Equiv.symm_apply_apply,sum_const,card_univ,nsmul_eq_mul]
    have nn := norm i hi ha.1 (core ∘ w)
    have hs : (Fintype.card (Shade n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    rw [← zero_mul (signs N.E (tint ∘ w) i),← nn,sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hs]
  obtain ⟨j,hj⟩ : ∃ j, (i = y ∧ j = y) ∨ ((i,j) ∈ N.E ∧ i ≠ y) := by
    by_cases e : i = y
    · exact ⟨y,Or.inl ⟨e,rfl⟩⟩
    obtain ⟨j,h⟩ := N.exit i hi (fun h => ha ⟨h,e⟩) e
    exact ⟨j,Or.inr ⟨h,e⟩⟩
  apply vanish _ _ (fun v => toggle v j) (fun v => (toggled v j).1) (fun _ _ => mem_univ _)
  intro v
  let z := Function.update w i v
  have eq : Function.update w i (toggle v j) = reverseBit z i j := by simp [reverseBit,z]
  have h := reverse_prop z i j
  have wideeq : (wide M).cpt i w (toggle v j) = (wide M).cpt i w v := by
    simp only [wide,(toggled v j).2.1]
  rw [wideeq,eq]
  change _ = -(_ * marked N K i z)
  simp only [marked,ite_eq_left hi,h.2.1]
  rcases hj with ⟨rfl,rfl⟩|⟨e,iy⟩
  · have sig : signs N.E (tint ∘ reverseBit z j j) j = signs N.E (tint ∘ z) j := by
      apply prod_congr rfl
      intro a he
      have ne : (a.1,a.2) ≠ (j,j) := fun h => not_loop hG N j (h ▸ he)
      simp only [Function.comp_apply,h.2.2.2 _ _ ne]
    rw [sig]; simp [h.2.2.1]
  · have ji : j ≠ i := fun e' => not_loop hG N i (e' ▸ e)
    have sig := sign_cut (bit' := tint ∘ reverseBit z i j) (bit := tint ∘ z) {i} e
      (by simp [ji]) h.2.2.1 h.2.2.2
    rw [prod_singleton,prod_singleton] at sig
    simp [iy,sig]

private noncomputable def tagSet (S : Finset (Fin n)) : Finset (Fin n → Shade n) :=
  univ.filter fun b => ∀ i ∈ S, b i = fun _ => false

private theorem expand_sum (S : Finset (Fin n)) (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ agree S x, f (core ∘ z)) =
      ((tagSet S).card : ℝ) * marg f S (core ∘ x) := by
  classical
  let enc := paint n m
  let tag (z : Scene n m) (i : Fin n) := (enc.symm (z i)).2
  let pack (w : Fin n → Fin m) (b : Fin n → Shade n) (i : Fin n) :=
    enc (w i,if i ∈ S then tag x i else b i)
  let unpack (z : Scene n m) (i : Fin n) := if i ∈ S then (fun _ => false) else tag z i
  have cp (w b) : core ∘ pack w b = w := by funext i; simp [core,pack,enc]
  rw [marg_eq_agree,← nsmul_eq_mul,← sum_const,← sum_product']
  apply sum_nbij' (fun z => (unpack z,core ∘ z)) (fun p => pack p.2 p.1)
  · intro z hz
    refine mem_product.mpr ⟨by simp [tagSet,unpack]; intros; simp_all,?_⟩
    exact mem_agree.mpr fun i hi => congrArg core (mem_agree.mp hz i hi)
  · intro p hp
    refine mem_agree.mpr fun i hi => ?_
    have h : p.2 i = core (x i) := mem_agree.mp (mem_product.mp hp).2 _ hi
    simp [pack,h,hi,tag,core,enc]
  · intro z hz
    funext i
    by_cases h : i ∈ S
    · simp [pack,h,tag,core,enc,mem_agree.mp hz i h]
    · simp [pack,h,tag,core,enc,unpack]
  · intro p hp
    refine Prod.ext ?_ (cp _ _)
    funext i
    have ht := (mem_product.mp hp).1
    simp only [tagSet,mem_filter,mem_univ,true_and] at ht
    by_cases h : i ∈ S
    · exact (ite_eq_left h).trans (ht i h).symm
    simp [unpack,tag,pack,h]
  · intro z _; rfl

private theorem wide_marg (M : Model G (fun _ => Fin m)) (S : Finset (Fin n))
    (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    marg (fun z => (wide M).joint z * f (core ∘ z)) S x =
      ((tagSet S).card / (Fintype.card (Shade n) : ℝ)^n) *
      marg (fun z => M.joint z * f z) S (core ∘ x) := by
  rw [marg_eq_agree,div_mul_eq_mul_div,← expand_sum, sum_div]
  apply sum_congr rfl
  intro w _
  simp only [wide,Model.joint,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,div_mul_eq_mul_div]
  rfl

private theorem expand_off (S : Finset (Fin n)) (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ off S x, f (core ∘ z)) =
      ((tagSet Sᶜ).card : ℝ) * ∑ z ∈ off S (core ∘ x), f z := by
  have h := expand_sum Sᶜ x f
  simpa [agree,off,marg] using h

private theorem projected_do (hG : Acyclic G) (M : Model G (fun _ => Fin m))
    (x : Scene n m) (D : Finset (Fin n)) (f : (Fin n → Fin m) → ℝ) :
    (∑ z, (wide M).doJoint D x z * f (core ∘ z)) =
      ∑ z, M.doJoint D (core ∘ x) z * f z := by
  let W := univ \ D
  let c := (tagSet D).card / (Fintype.card (Shade n) : ℝ)^W.card
  have expand (g : (Fin n → Fin m) → ℝ) :
      (∑ z, (wide M).doJoint D x z * g (core ∘ z)) =
        c * ∑ z, M.doJoint D (core ∘ x) z * g z := by
    let h (z : Fin n → Fin m) := (∏ i ∈ W, M.cpt i z (z i)) * g z
    have eq : (∑ z, M.doJoint D (core ∘ x) z * g z) = marg h D (core ∘ x) := by
      simp only [Model.doJoint,marg,h,W,sum_filter,ite_mul,zero_mul]
    rw [eq]
    unfold c
    rw [div_mul_eq_mul_div,← expand_sum,sum_div]
    simp only [wide,Model.doJoint,prod_div_distrib,prod_const,agree,sum_filter,h,W,
      ite_mul,zero_mul,div_mul_eq_mul_div]
    rfl
  have one := expand (fun _ => 1)
  simp only [mul_one, Model.sum_doJoint _ hG] at one
  rw [expand,← one,one_mul]

private theorem projected_adjust (M : Model G (fun _ => Fin m))
    (x : Scene n m) (ha : t ∉ A) (hab : Disjoint A B) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ off (A ∪ B) x, cond (wide M).joint A (insert t B) z *
      (cond (wide M).joint B ∅ z * f (core ∘ z))) =
    ∑ z ∈ off (A ∪ B) (core ∘ x), cond M.joint A (insert t B) z *
      (cond M.joint B ∅ z * f z) := by
  let r (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n
  let c := (r (A ∪ insert t B) / r (insert t B)) * (r (B ∪ ∅) / r ∅) *
    (tagSet (A ∪ B)ᶜ).card
  have wc (z : Scene n m) (U V : Finset (Fin n)) :
      cond (wide M).joint U V z = r (U ∪ V) / r V * cond M.joint U V (core ∘ z) := by
    have e (S : Finset (Fin n)) : marg (wide M).joint S z = r S * marg M.joint S (core ∘ z) := by
      simpa only [mul_one] using wide_marg M S z (fun _ => 1)
    rw [cond,cond,e,e,div_mul_div_comm]
  have expand (g : (Fin n → Fin m) → ℝ) :
      (∑ z ∈ off (A ∪ B) x, cond (wide M).joint A (insert t B) z *
        (cond (wide M).joint B ∅ z * g (core ∘ z))) =
      c * ∑ z ∈ off (A ∪ B) (core ∘ x), cond M.joint A (insert t B) z *
        (cond M.joint B ∅ z * g z) := by
    unfold c
    rw [mul_assoc _ ((tagSet (A ∪ B)ᶜ).card : ℝ),← expand_off, mul_sum]
    apply sum_congr rfl
    intro z _
    rw [wc,wc]
    ring
  have one := expand (fun _ => 1)
  simp only [mul_one,weight_sum _ (joint_pos _) ha hab] at one
  rw [expand,← one,one_mul]

/-- A family of necessary moment identities, indexed by connected sets
of tables in the outcome component. K is arbitrary on internal nodes
and conditionally centered at the nodes in A. -/
theorem network_identity (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (R 2) t y)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ R 2 → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (insert t (R 3)) z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (R 2) z /
        marg M.joint (R 2) z))) =
      ∑ w, M.doJoint (if t ∈ ancestors G {y} then {t} else ∅) x w * ∏ i ∈ N.H, K i w := by
  classical
  obtain ⟨_,ta,_,ya,_,ab⟩ := apart hr
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := marked N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply marked_local N loc
    intro j hj
    by_cases e : j = i
    · subst j; simp
    rw [Function.update_of_ne e,Function.update_of_ne e,h j ((mem_insert.mp hj).resolve_left e)]
  have inv (i j : Fin n) (w : Scene n m) (a : Fin n) :
      (wide M).cpt a (reverseBit w i j) (reverseBit w i j a) = (wide M).cpt a w (w a) := by
    have e := (reverse_prop w i j).2.1
    have h : core (reverseBit w i j a) = core (w a) := congrFun e a
    simp only [wide,e,h]
  have zero (S : Finset (Fin n)) (ne : S ≠ N.H) (v : Scene n m) :
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (R 2) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)
  let D : Finset (Fin n) := if t ∈ ancestors G {y} then {t} else ∅
  have dis : Disjoint N.H D := by
    unfold D; split
    · exact disjoint_singleton_right.mpr (N.omitT ‹_›)
    · simp
  have hd (W : Model G (fun _ => Colors n m)) :
      (∑ w, g (w y) * W.doJoint {t} z w) = ∑ w, g (w y) * W.doJoint D z w := by
    unfold D; split
    · rfl
    next ht =>
      rw [W.doJoint_empty,← marg_empty _ z,← marg_empty (fun w => g (w y) * W.joint w) z,
        ← test_marginal (W.doJoint {t} z) y g (notMem_empty y) z,← test_marginal W.joint y g (notMem_empty y) z]
      refine sum_congr rfl fun v _ => ?_
      rw [insert_empty, W.doJoint_congr {t} (x0' := Function.update z y v)
        (by simp [Function.update_of_ne (apart hr).1])]
      exact congrArg (g v * ·) (effect_eq_marg_uniform hG W t y ht _)
  have target (S : Finset (Fin n)) (_ : Disjoint S D) (ne : S ≠ N.H) :
      ∑ w, g (w y) * (wide M).doJoint D z w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S ne _ _ (fun _ _ _ _ _ _ => mem_univ _)
    intro i _ it j w
    have h : (∀ a ∈ D, reverseBit w i j a = z a) ↔ ∀ a ∈ D, w a = z a :=
      forall₂_congr fun a ha => by
        rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (disjoint_left.mp dis it))]
    simp only [Model.doJoint,h,inv]
    split <;> rfl
  have e := test_transfer hr hv (wide M) g z N.H L ll (marked_norm hG N M K norm)
    (fun i w v => marked_bound N bound i _) D dis hd zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,marked_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) (R 2) u / marg (wide M).joint (R 2) u =
        marg (fun w => M.joint w * k w) (R 2) (core ∘ u) / marg M.joint (R 2) (core ∘ u) := by
    have h := wide_marg M (R 2) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio,projected_do hG] at e
  rw [projected_adjust M z ta ab (fun v => marg (fun w => M.joint w * k w) (R 2) v /
    marg M.joint (R 2) v),zx] at e
  exact e

-- Build the connected set of families in the ancestors of A and Y
-- that contain Y or can be joined to it by shared variables outside A.
private theorem outcome_network (hr : Binding R t y) (red : Reduced G t y (R 2) (R 3))
    (hs : t ∈ ancestors G {y} → DSep G {y} {t} (R 2)) :
    ∃ N : Network G (R 2) t y,
      N.H ⊆ ancestors G (insert y (R 2)) ∧
      (∀ a ∈ R 2, ∃ c ∈ N.H, a ∈ insert c (G c)) ∧
      (∀ c ∈ N.H, ∀ i ∈ G c, i ∉ R 2 → (i,c) ∈ N.E) := by
  classical
  let A := R 2
  let U := ancestors G (insert y A)
  let L (v : Fin n) := ∀ P : Fin n → Prop, P y →
    (∀ c ∈ U, ∀ j ∈ G c, j ∉ A → (P j ↔ P c)) → P v
  let H := univ.filter L
  have mem (v) : v ∈ H ↔ L v := by simp [H]
  have ym : y ∈ H := (mem _).mpr fun _ h _ => h
  have sub : H ⊆ U := by
    intro i hi
    refine (mem _).mp hi (fun i => i ∈ U) (seed_mem_ancestors _ _ (mem_insert_self _ _)) ?_
    exact fun _ hc _ e _ => iff_of_true (ancestors_parent_closed _ _ hc e) hc
  have edge {c j} (hu : c ∈ U) (e : j ∈ G c) (nj : j ∉ A) : j ∈ H ↔ c ∈ H := by
    rw [mem,mem]
    exact ⟨fun l P hy h => (h c hu j e nj).mp (l P hy h),
      fun l P hy h => (h c hu j e nj).mpr (l P hy h)⟩
  let E := (univ : Finset (Fin n × Fin n)).filter fun e =>
    e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  have em (i j) : (i,j) ∈ E ↔ j ∈ H ∧ i ∉ A ∧ i ∈ G j := by simp [E]
  obtain ⟨_,ta,_,ya,_,_⟩ := apart hr
  have omitT (ty : t ∈ ancestors G {y}) : t ∉ H := by
    obtain ⟨P,py,pt,cl⟩ := moral_region G (hs ty)
    intro ht
    apply pt t (mem_singleton_self _) ta
    let Q (i) := (i ∉ A → P i) ∧ (∀ j ∈ G i, j ∉ A → P j)
    have lift (c) (hc : c ∈ U) : c ∈ ancestors G ({y} ∪ {t} ∪ R 2) := by
      obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      apply (mem_ancestors_iff_reaches _ _ _).mpr
      exact ⟨i,by simp only [mem_insert] at hi; simp only [mem_union,mem_singleton]; tauto,p⟩
    have gen (c) (hc : c ∈ U) (j) (hj : j ∈ insert c (G c)) (nj : j ∉ A)
        (p : P j) : Q c := by
      exact ⟨fun na => cl c (lift _ hc) j hj nj c (mem_insert_self _ _) na p,
        fun k hk nk => cl c (lift _ hc) j hj nj k (mem_insert_of_mem hk) nk p⟩
    have qt : Q t := by
      apply (mem _).mp ht Q (gen y (sub ym) _ (mem_insert_self _ _) ya (py _ (mem_singleton_self _) ya))
      intro c hc j hj nj
      exact ⟨fun h => gen c hc j (mem_insert_of_mem hj) nj (h.1 nj),
        fun h => gen j (ancestors_parent_closed _ _ hc hj) j (mem_insert_self _ _) nj (h.2 j hj nj)⟩
    exact qt.1 ta
  have out (i) (hi : i ∈ H) (ni : i ∉ A) (ny : i ≠ y) : ∃ j, (i,j) ∈ E := by
    obtain ⟨d,hd,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp (sub hi)
    rcases q.cases_head with rfl | ⟨j,e,r⟩
    · exact ((mem_insert.mp hd).elim ny ni).elim
    have uj := (mem_ancestors_iff_reaches _ _ _).mpr ⟨d,hd,r⟩
    exact ⟨j,(em i j).mpr ⟨(edge uj e ni).mp hi,ni,e⟩⟩
  have conn (S : Finset (Fin n)) (ss : S ⊆ H) (sy : y ∈ S)
      (he : ∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S) : S = H := by
    refine Subset.antisymm ss ?_
    intro v hv
    apply (mem _).mp hv (fun i => i ∈ S) sy
    intro c hc j e nj
    by_cases h : c ∈ H
    · exact he (j,c) ((em _ _).mpr ⟨h,nj,e⟩)
    exact iff_of_false (fun h' => h ((edge hc e nj).mp (ss h'))) fun h' => h (ss h')
  let N : Network G (R 2) t y := {
    H := H, E := E, start := ym, omitT := omitT, exit := out, connected := conn
    edge := by
      rintro ⟨i,j⟩ he
      obtain ⟨hj,ni,e⟩ := (em _ _).mp he
      exact ⟨(edge (sub hj) e ni).mpr hj,hj,ni,e⟩
  }
  refine ⟨N,sub,?_,fun c hc i e ni => (em i c).mpr ⟨hc,ni,e⟩⟩
  intro a ha
  by_contra hn
  apply (red.1 a ha).1
  have hu : {y} ∪ {a} ∪ (R 2 \ {a}) = insert y A := by
    rw [union_assoc, ← insert_eq, ← insert_eq, ← erase_eq, insert_erase ha]
  apply sep_coloring (fun i => i ∈ H ∧ i ∉ A)
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨ym,ya⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact fun h => h.2 ha
  rw [hu]
  intro c hc i hi ni j hj nj
  have prop (k) (hk : k ∈ insert c (G c)) (nk : k ∉ R 2 \ {a}) :
      (k ∈ H ∧ k ∉ A) ↔ c ∈ H := by
    have ne (h : c ∈ H) : k ∉ A := by
      intro m
      have e : k = a := by_contra fun h => nk (mem_sdiff.mpr ⟨m,by simp [h]⟩)
      exact hn ⟨c,h,e ▸ hk⟩
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun h => ⟨h,ne h⟩⟩
    exact ⟨fun h => (edge hc e h.2).mp h.1,fun h => ⟨(edge hc e (ne h)).mpr h,ne h⟩⟩
  exact (prop i hi ni).trans (prop j hj nj).symm

private theorem network_exit (hG : Acyclic G) (N : Network G A t y)
    {c : Fin n} (hc : c ∈ N.H) :
    Reach (under G A) c y ∨ ∃ a ∈ A, a ∈ N.H ∧ Reach (under G A) c a := by
  classical
  obtain ⟨r,hr⟩ := hG
  let S := N.H.filter (Reach (under G A) c)
  obtain ⟨d,hd,mx⟩ := S.exists_max_image r ⟨c,mem_filter.mpr ⟨hc,.refl⟩⟩
  obtain ⟨hd,p⟩ := mem_filter.mp hd
  by_cases dy : d = y
  · exact Or.inl (dy ▸ p)
  by_cases da : d ∈ A
  · exact Or.inr ⟨d,da,hd,p⟩
  obtain ⟨j,hj⟩ := N.exit d hd da dy
  obtain ⟨_,jh,_,e⟩ := N.edge _ hj
  have path : Reach (under G A) c j := p.tail (mem_sdiff.mpr ⟨e,da⟩)
  exact ((not_lt_of_ge (mx j (mem_filter.mpr ⟨jh,path⟩))) (hr _ _ e)).elim

private theorem network_collider (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (R 2) t y)
    (cover : ∀ a ∈ R 2, ∃ c ∈ N.H, a ∈ insert c (G c))
    {a : Fin n} (ha : a ∈ R 2) (he : Exposed G t y (R 3) a) :
    ∃ i ∈ R 2, i ∈ N.H ∧ Reach G a i := by
  obtain ⟨c,hc,e⟩ := cover a ha
  rcases mem_insert.mp e with rfl|e
  · exact ⟨a,ha,hc,.refl⟩
  rcases network_exit hG N hc with p|⟨i,hi,h,p⟩
  · exact (no_exposed_suffix hG hr hv ha he e p).elim
  exact ⟨i,hi,h,(reach_mono (sub_under _ _) p).head e⟩

private noncomputable def replacement (H : Finset (Fin n))
    (M : Model G (fun _ => Fin m)) (Q : Fin n → (Fin n → Fin m) → Fin m → ℝ)
    (i : Fin n) (w : Fin n → Fin m) : ℝ :=
  if i ∈ H then Q i w (w i) else M.cpt i w (w i)

-- The marked tables can be replaced simultaneously by signed tables.
-- On the A boundary these must have zero row sums. All other tables
-- in H may be prescribed independently, including point masses.
private theorem replacement_identity (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (R 2) t y)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (Q : Fin n → (Fin n → Fin m) → Fin m → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → Q i w = Q i w')
    (norm : ∀ i ∈ N.H, i ∈ R 2 → ∀ z, ∑ v, Q i z v = 0) :
    let D : Finset (Fin n) := if t ∈ ancestors G {y} then {t} else ∅
    let L := replacement N.H M Q
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (insert t (R 3)) z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => ∏ i, L i w) (R 2) z / marg M.joint (R 2) z))) =
      ∑ w : Fin n → Fin m, if ∀ i ∈ D, w i = x i then ∏ i ∈ univ \ D, L i w else 0 := by
  classical
  intro D L
  let f (i : Fin n) (w : Fin n → Fin m) := Q i w (w i) / M.cpt i w (w i)
  let C := 1 + ∑ i, ∑ w, |f i w|
  have pos : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
  let K (i : Fin n) (w : Fin n → Fin m) := f i w / C
  have bound (i w) : |K i w| ≤ 1 := by
    unfold K
    rw [abs_div,abs_of_pos pos,div_le_one pos]
    apply le_add_of_nonneg_of_le zero_le_one
    exact (single_le_sum (f := fun w => |f i w|) (fun _ _ => abs_nonneg _) (mem_univ w)).trans
      (single_le_sum (f := fun i => ∑ w, |f i w|) (fun _ _ => sum_nonneg
        (fun _ _ => abs_nonneg _)) (mem_univ i))
  have kLoc (i w w') (h : ∀ j ∈ insert i (G i), w j = w' j) : K i w = K i w' := by
    have h' : ∀ j ∈ G i, w j = w' j := fun j hj => h j (mem_insert_of_mem hj)
    simp only [K,f,loc i _ _ h',M.local_ i _ _ h',h i (mem_insert_self _ _)]
  have mulK (i w) : M.cpt i w (w i) * K i w = Q i w (w i) / C := by
    unfold K f
    rw [← mul_div_assoc,mul_div_cancel₀ _ (M.pos _ _ _).ne']
  have kn (i) (hi : i ∈ N.H) (ha : i ∈ R 2) (z : Fin n → Fin m) :
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0 := by
    have e (v : Fin m) : M.cpt i z v * K i (Function.update z i v) = Q i z v / C := by
      have hh : ∀ j ∈ G i, Function.update z i v j = z j := by
        obtain ⟨r,h⟩ := hG
        intro j hj
        exact Function.update_of_ne (show j ≠ i from fun e => lt_irrefl _ (h i i (e ▸ hj))) _ _
      simpa only [Function.update_self,M.local_ _ _ _ hh,loc _ _ _ hh] using
        mulK i (Function.update z i v)
    simp only [e,← sum_div,norm i hi ha,zero_div]
  have factor (w : Fin n → Fin m) (S : Finset (Fin n)) (hs : N.H ⊆ S) :
      (∏ i ∈ S, M.cpt i w (w i)) * (∏ i ∈ N.H, K i w) =
      (∏ i ∈ S, L i w) / C^N.H.card := by
    rw [← prod_sdiff hs,← prod_sdiff (f := fun i => L i w) hs,mul_assoc,← prod_mul_distrib]
    have eq : (∏ i ∈ S \ N.H, M.cpt i w (w i)) = ∏ i ∈ S \ N.H, L i w :=
      prod_congr rfl (fun i hi => (ite_eq_right (mem_sdiff.mp hi).2).symm)
    rw [eq,mul_div_assoc]
    congr 1
    rw [← show (∏ _i ∈ N.H, C) = C^N.H.card by rw [prod_const],← prod_div_distrib]
    apply prod_congr rfl
    intro i hi
    simp only [mulK,L,replacement,ite_eq_left hi]
  have obs (w) : M.joint w * ∏ i ∈ N.H, K i w = (∏ i, L i w) / C^N.H.card :=
    factor _ _ (subset_univ _)
  have act (w) : M.doJoint D x w * (∏ i ∈ N.H, K i w) =
      (if ∀ i ∈ D, w i = x i then ∏ i ∈ univ \ D, L i w else 0) / C^N.H.card := by
    rw [Model.doJoint]
    split
    · apply factor
      intro i hi
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      unfold D
      split
      next h => exact fun e => N.omitT h (mem_singleton.mp e ▸ hi)
      · simp
    rw [zero_mul,zero_div]
  have eq := network_identity hG hr hv N M x K kLoc bound kn
  unfold D at act
  simp only [obs,act,← sum_div] at eq
  apply (div_left_inj₀ (pow_pos pos N.H.card).ne').mp
  rw [← eq, sum_div]
  apply sum_congr rfl
  intro z _
  simp only [marg,← sum_div]
  ring

/-- Each member of A has a path to Y whose internal nodes lie outside A.
The path can pass through B. -/
def LastToY (G : Graph (Fin n)) (y : Fin n) (A : Finset (Fin n)) : Prop :=
  ∀ a ∈ A, ∃ c, a ∈ G c ∧ Reach (under G A) c y

theorem necessary_last (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hy : LastToY G y (R 2)) :
    Crit.Pruned C D G R := by
  refine prune_with hG (fun A _ => LastToY G y A) ?_ ?_ hr hv hy
  · intro A B A' B' sa _ h a ha
    obtain ⟨c,e,p⟩ := h a (sa ha)
    exact ⟨c,e,reach_mono (fun _ _ hj => mem_sdiff.mpr
      ⟨(mem_sdiff.mp hj).1,fun h => (mem_sdiff.mp hj).2 (sa h)⟩) p⟩
  intro S hs val red h
  by_contra hf
  obtain ⟨a,ha,he⟩ := exposed_of_failure hG hs val red hf
  obtain ⟨c,e,p⟩ := h a ha
  exact no_exposed_suffix hG hs val ha he e p

-- Interpolation also permits signed observational tables, as long as
-- the denominators of the particular evaluation are nonzero.
private theorem transfer_ratios {ι : Type} (S : Finset ι)
    (f g : ι → ℝ → ℝ) (q : ℝ → ℝ) (hf : ∀ i, Pol (f i)) (hg : ∀ i, Pol (g i))
    (hq : Pol q) {b : ℝ} (hb : 0 < b)
    (hn : ∀ i ∈ S, ∀ z, 0 < z → z < b → g i z ≠ 0)
    (he : ∀ i ∈ S, g i 1 ≠ 0)
    (h : ∀ z, 0 < z → z < b → ∑ i ∈ S, f i z / g i z = q z) :
    ∑ i ∈ S, f i 1 / g i 1 = q 1 := by
  classical
  let F (z : ℝ) := ∑ i ∈ S, f i z * ∏ j ∈ S.erase i, g j z
  let G (z : ℝ) := ∏ i ∈ S, g i z
  have eq (z : ℝ) (hz : ∀ i ∈ S, g i z ≠ 0) :
      F z = (∑ i ∈ S, f i z / g i z) * G z := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    unfold G
    rw [← mul_prod_erase _ _ hi, ← mul_assoc, div_mul_cancel₀ _ (hz i hi)]
  have hp : Pol F := pol_sum S (fun i x => f i x * ∏ j ∈ S.erase i, g j x)
    (fun i => pol_mul (hf i) (pol_prod _ _ hg))
  obtain ⟨k,hk⟩ := hp
  obtain ⟨l,hl⟩ := pol_mul hq (pol_prod S g hg)
  have e : F = fun z => q z * G z := by
    apply deg_eq (deg_mono hk (show k ≤ k+l by omega)) (deg_mono hl (by omega)) hb
    intro z hz hz'
    rw [eq z (fun i hi => hn i hi z hz hz'), h z hz hz']
  have hG : G 1 ≠ 0 := prod_ne_zero_iff.mpr he
  exact mul_right_cancel₀ hG ((eq 1 he).symm.trans (congrFun e 1))

private abbrev Tables (n m : ℕ) := Fin n → (Fin n → Fin m) → Fin m → ℝ

private def LocalTables (G : Graph (Fin n)) (P : Tables n m) : Prop :=
  ∀ i w w', (∀ j ∈ G i, w j = w' j) → P i w = P i w'

private noncomputable def law (P : Tables n m) (w : Fin n → Fin m) : ℝ := ∏ i, P i w (w i)

private noncomputable def repl (H : Finset (Fin n)) (P Q : Tables n m) : Tables n m :=
  fun i => if i ∈ H then Q i else P i

private noncomputable def den (A B : Finset (Fin n)) (t : Fin n)
    (P : Tables n m) (z : Fin n → Fin m) :=
    marg (law P) (insert t B) z * (marg (law P) ∅ z * marg (law P) A z)

private noncomputable def num (A B H : Finset (Fin n)) (t : Fin n)
    (P Q : Tables n m) (z : Fin n → Fin m) :=
    marg (law P) (A ∪ insert t B) z *
      (marg (law P) (B ∪ ∅) z * marg (law (repl H P Q)) A z)

private noncomputable def total (D : Finset (Fin n)) (x : Fin n → Fin m) (P : Tables n m) :=
  ∑ w : Fin n → Fin m, if ∀ i ∈ D, w i = x i then ∏ i ∈ univ \ D, P i w (w i) else 0

private theorem signed_identity (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (R 2) t y)
    (P Q : Tables n m) (x : Fin n → Fin m)
    (lp : LocalTables G P) (lq : LocalTables G Q)
    (pn : ∀ i z, ∑ v, P i z v = 1)
    (qn : ∀ i ∈ N.H, i ∈ R 2 → ∀ z, ∑ v, Q i z v = 0)
    (nz : ∀ z ∈ off (R 2 ∪ R 3) x, den (R 2) (R 3) t P z ≠ 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, num (R 2) (R 3) N.H t P Q z / den (R 2) (R 3) t P z) =
    total (if t ∈ ancestors G {y} then {t} else ∅) x (repl N.H P Q) := by
  classical
  let u : ℝ := 1 / m
  have mn : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (x t).isLt)
  have up : 0 < u := div_pos zero_lt_one mn
  let l (s : ℝ) : Tables n m := fun i z v => u + s * (P i z v - u)
  let r := 1 + ∑ i, ∑ w, ∑ v, |P i w v - u|
  have rp : 0 < r := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
  have ex (s : ℝ) (hs : 0 < s) (hs' : s < u / r) :
      ∃ M : Model G (fun _ => Fin m), M.cpt = l s := by
    refine ⟨⟨l s,?_,?_,?_⟩,rfl⟩
    · intro i w w' e
      simp only [l,lp _ _ _ e]
    · intro i w v
      have b : |P i w v - u| ≤ r := by
        apply le_add_of_nonneg_of_le zero_le_one
        apply le_trans _ (single_le_sum (f := fun i => ∑ w, ∑ v, |P i w v - u|)
          (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i))
        apply le_trans _ (single_le_sum (f := fun w => ∑ v, |P i w v - u|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ w))
        exact single_le_sum (f := fun v => |P i w v - u|) (fun _ _ => abs_nonneg _) (mem_univ v)
      unfold l
      linarith [(lt_div_iff₀ rp).mp hs',
        mul_le_mul_of_nonneg_left (abs_le.mp b).1 hs.le]
    · intro i w
      have e : ∑ _v : Fin m, u = 1 := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        exact mul_div_cancel₀ _ mn.ne'
      simp only [l,sum_add_distrib,← mul_sum,sum_sub_distrib,pn,e,sub_self,mul_zero,add_zero]
  have p1 (i z v) : Pol (fun s => l s i z v) := by
    refine ⟨1,fun a => ⟨_,deg_const 0 (P i z v - u),?_⟩⟩
    intro s; unfold l; ring
  have p2 (i z v) : Pol (fun s => repl N.H (l s) Q i z v) := by
    unfold repl
    by_cases h : i ∈ N.H
    · simp only [ite_eq_left h]; exact ⟨0,deg_const _ _⟩
    · simp only [ite_eq_right h]; exact p1 _ _ _
  have pm (Z : Finset (Fin n)) (z : Fin n → Fin m) : Pol (fun s => marg (law (l s)) Z z) :=
    pol_sum _ (fun w s => law (l s) w) fun w =>
      pol_prod _ (fun i s => l s i w (w i)) fun i => p1 _ _ _
  let D : Finset (Fin n) := if t ∈ ancestors G {y} then {t} else ∅
  have pt : Pol (fun s => total D x (repl N.H (l s) Q)) := by
    refine pol_sum univ (fun w s => if ∀ i ∈ D, w i = x i then
      ∏ i ∈ univ \ D, repl N.H (l s) Q i w (w i) else 0) ?_
    intro w
    by_cases h : ∀ i ∈ D, w i = x i
    · simp only [ite_eq_left h]
      exact pol_prod _ (fun i s => repl N.H (l s) Q i w (w i)) fun i => p2 _ _ _
    · simp only [ite_eq_right h]
      exact ⟨0,deg_const _ _⟩
  have ep : l 1 = P := by funext i z v; simp [l]
  have np (z) : Pol (fun s => num (R 2) (R 3) N.H t (l s) Q z) :=
    pol_mul (pm (R 2 ∪ insert t (R 3)) z) (pol_mul (pm (R 3 ∪ ∅) z)
      (pol_sum _ (fun w s => law (repl N.H (l s) Q) w)
      fun w => pol_prod _ (fun i s => repl N.H (l s) Q i w (w i)) fun i => p2 _ _ _))
  have dp (z) : Pol (fun s => den (R 2) (R 3) t (l s) z) :=
    pol_mul (pm (insert t (R 3)) z) (pol_mul (pm ∅ z) (pm (R 2) z))
  rw [← ep]
  refine transfer_ratios (off (R 2 ∪ R 3) x)
    (fun z s => num (R 2) (R 3) N.H t (l s) Q z)
    (fun z s => den (R 2) (R 3) t (l s) z)
    (fun s => total D x (repl N.H (l s) Q)) np dp pt (div_pos up rp) ?_ (by rw [ep]; exact nz) ?_
  · intro i _ s hs hs'
    obtain ⟨M,e⟩ := ex s hs hs'
    rw [← e]
    exact (mul_pos (positive_margin M (insert t (R 3)) i)
      (mul_pos (positive_margin M ∅ i) (positive_margin M (R 2) i))).ne'
  intro s hs hs'
  obtain ⟨M,e⟩ := ex s hs hs'
  rw [← e]
  have h := replacement_identity hG hr hv N M x Q lq qn
  dsimp only at h

  have er (i w) : repl N.H M.cpt Q i w (w i) = replacement N.H M Q i w := by
    simp only [repl,replacement]; split <;> rfl
  have er2 : law (repl N.H M.cpt Q) = fun w => ∏ i, replacement N.H M Q i w := by
    funext w; exact prod_congr rfl (fun i _ => er i w)
  simp only [num,den,total,er,er2,D]
  simp only [cond,div_mul_div_comm] at h
  exact h

-- A witness now needs only two collections of real tables. P has
-- row sums one and nonzero denominators at the query. Q has row sums
-- zero on H ∩ A. Neither collection needs positivity.
private def SignedWitness (N : Network G A t y) (B : Finset (Fin n)) : Prop :=
  ∃ (m : ℕ) (P Q : Tables n m) (x : Fin n → Fin m),
    LocalTables G P ∧ LocalTables G Q ∧
    (∀ i z, ∑ v, P i z v = 1) ∧
    (∀ i ∈ N.H, i ∈ A → ∀ z, ∑ v, Q i z v = 0) ∧
    (∀ z ∈ off (A ∪ B) x, den A B t P z ≠ 0) ∧
    (∑ z ∈ off (A ∪ B) x, num A B N.H t P Q z / den A B t P z) ≠
      total (if t ∈ ancestors G {y} then {t} else ∅) x (repl N.H P Q)

private theorem remaining_network
    (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (hf : ¬ C.HoldsSets G R) :
    ∃ N : Network G (R 2) t y,
      N.H ⊆ ancestors G (insert y (R 2)) ∧
      (∀ a ∈ R 2, ∃ c ∈ N.H, a ∈ insert c (G c)) ∧
      (∀ c ∈ N.H, ∀ i ∈ G c, i ∉ R 2 → (i,c) ∈ N.E) ∧
      (N.H ∩ R 2).Nonempty ∧
      (∀ a ∈ R 2, Exposed G t y (R 3) a →
        (∀ c, a ∈ G c → ¬ Reach (under G (R 2)) c y) ∧
        a ∉ ancestors (under G (insert t (R 3))) {y} ∧
        a ∈ ancestors G (N.H ∩ R 2)) ∧
      ¬ SignedWitness N (R 3) := by
  obtain ⟨N,sub,cover,cl⟩ := outcome_network hr red (causal_outcome_separation hG hr hv)
  have down (a) (ha : a ∈ R 2) (he : Exposed G t y (R 3) a) :
      a ∈ ancestors G (N.H ∩ R 2) := by
    obtain ⟨i,hi,h,p⟩ := network_collider hG hr hv N cover ha he
    exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨i,mem_inter.mpr ⟨h,hi⟩,p⟩
  refine ⟨N,sub,cover,cl,?_,?_,?_⟩
  · obtain ⟨a,ha,he⟩ := exposed_of_failure hG hr hv red hf
    obtain ⟨i,hi,_⟩ := (mem_ancestors_iff_reaches _ _ _).mp (down a ha he)
    exact ⟨i,hi⟩
  · exact fun a ha he => ⟨fun _ e => no_exposed_suffix hG hr hv ha he e,
      exposed_not_proper hG hr hv ha he,down a ha he⟩
  · rintro ⟨m,P,Q,x,lp,lq,pn,qn,nz,ne⟩
    exact ne (signed_identity hG hr hv N P Q x lp lq pn qn nz)

theorem necessary_of_network
    (rest : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Reduced G t y (R 2) (R 3) →
      (R 3).Nonempty → 1 < (R 2).card →
      (t ∈ ancestors G {y} → DSep G {y} {t} (R 2)) →
      ((∃ i ∈ R 2, ∃ j ∈ R 2, i ≠ j ∧ Reach G i j) ∨ (∃ i ∈ R 2, Linked G t (R 3) i)) →
      (∃ a ∈ R 2, Exposed G t y (R 3) a) →
      ∀ N : Network G (R 2) t y,
      N.H ⊆ ancestors G (insert y (R 2)) →
      (∀ a ∈ R 2, ∃ c ∈ N.H, a ∈ insert c (G c)) →
      (∀ c ∈ N.H, ∀ i ∈ G c, i ∉ R 2 → (i,c) ∈ N.E) →
      (N.H ∩ R 2).Nonempty →
      (∀ a ∈ R 2, Exposed G t y (R 3) a →
        (∀ c, a ∈ G c → ¬ Reach (under G (R 2)) c y) ∧
        a ∉ ancestors (under G (insert t (R 3))) {y} ∧
        a ∈ ancestors G (N.H ∩ R 2)) →
      ¬ SignedWitness N (R 3) → C.HoldsSets G R) :
    Formula.SetNecessary F (C.pruned D) := by
  apply necessary_of_remaining
  intro n G hG R t y hr hv red hb hc hs a ha he _
  by_contra hf
  obtain ⟨N,sub,cover,cl,ne,all,no⟩ := remaining_network hG hr hv red hf
  exact hf (rest n G hG R t y hr hv red hb hc hs (chain_or_link hG hr hv red hf)
    ⟨a,ha,he⟩ N sub cover cl ne all no)



-- Products of tests permit a different coordinate to center each marked row.
private abbrev Vec (n m : ℕ) := Fin n → Fin m

private structure Test (G : Graph (Fin n)) where
  k : ℕ
  M : Model G (fun _ => Fin k)
  x : Vec n k
  K : Fin n → Vec n k → ℝ
  loc : ∀ i z w, (∀ j ∈ insert i (G i), z j = w j) → K i z = K i w
  bd : ∀ i z, |K i z| ≤ 1

private def Center (P : Test G) (a : Fin n) :=
  ∀ z, ∑ v, P.M.cpt a z v * P.K a (Function.update z a v) = 0

private noncomputable def lhsV (H A B : Finset (Fin n)) (t : Fin n) (P : Test G) :=
  ∑ z ∈ off (A ∪ B) P.x, cond P.M.joint A (insert t B) z * (cond P.M.joint B ∅ z *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) A z / marg P.M.joint A z))

private noncomputable def rhsV (H D : Finset (Fin n)) (P : Test G) :=
  ∑ w, P.M.doJoint D P.x w * ∏ i ∈ H, P.K i w

private noncomputable def zipVal (m k : ℕ) := Fintype.equivFin (Fin m × Fin k)
private abbrev Zip (m k : ℕ) := Fin (Fintype.card (Fin m × Fin k))
variable {k : ℕ}

private noncomputable def fstV (w : Fin n → Zip m k) : Vec n m :=
  fun i => ((zipVal m k).symm (w i)).1
private noncomputable def sndV (w : Fin n → Zip m k) : Vec n k :=
  fun i => ((zipVal m k).symm (w i)).2
private noncomputable def zipV (u : Vec n m) (v : Vec n k) : Fin n → Zip m k :=
  fun i => zipVal m k (u i,v i)

private theorem fz (u : Vec n m) (v : Vec n k) : fstV (zipV u v) = u := by
  funext i; simp [fstV,zipV]
private theorem sz (u : Vec n m) (v : Vec n k) : sndV (zipV u v) = v := by
  funext i; simp [sndV,zipV]

private theorem zipSum (x : Fin n → Zip m k) (S : Finset (Fin n))
    (f : Vec n m → ℝ) (g : Vec n k → ℝ) :
    marg (fun w => f (fstV w) * g (sndV w)) S x =
    marg f S (fstV x) * marg g S (sndV x) := by
  simp only [marg_eq_agree, sum_mul_sum]
  rw [← sum_product']
  symm
  apply sum_nbij' (fun z => zipV z.1 z.2) (fun w => (fstV w,sndV w))
  · rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := mem_product.mp h; dsimp only at hu hv
    refine mem_agree.mpr fun i hi => ?_
    simp only [zipV,mem_agree.mp hu i hi,mem_agree.mp hv i hi,fstV,sndV,
      Prod.mk.eta,Equiv.apply_symm_apply]
  · intro w h
    refine mem_product.mpr ⟨mem_agree.mpr ?_,mem_agree.mpr ?_⟩ <;>
      intro i hi <;> simp [fstV,sndV,mem_agree.mp h i hi]
  · rintro ⟨u,v⟩ _
    simp [fz,sz]
  · intro w _
    funext i; simp [zipV,fstV,sndV]
  · rintro ⟨u,v⟩ _
    simp [fz,sz]

private theorem zipOne (f : Fin m → ℝ) (g : Fin k → ℝ) :
    (∑ v : Zip m k, f ((zipVal m k).symm v).1 * g ((zipVal m k).symm v).2) =
    (∑ v, f v) * ∑ v, g v := by
  rw [← Equiv.sum_comp (zipVal m k)]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,← mul_sum,← sum_mul]

private noncomputable abbrev pairTest (P Q : Test G) : Test G where
  k := Fintype.card (Fin P.k × Fin Q.k)
  M := {
    cpt := fun i z v => P.M.cpt i (fstV z) ((zipVal P.k Q.k).symm v).1 *
      Q.M.cpt i (sndV z) ((zipVal P.k Q.k).symm v).2
    local_ := by
      intro i z w h
      rw [P.M.local_ i (fstV z) (fstV w) (by intro j hj; simp [fstV,h j hj]),
        Q.M.local_ i (sndV z) (sndV w) (by intro j hj; simp [sndV,h j hj])]
    pos := fun _ _ _ => mul_pos (P.M.pos _ _ _) (Q.M.pos _ _ _)
    norm := by
      intro i z
      rw [zipOne, P.M.norm,Q.M.norm,one_mul]
  }
  x := zipV P.x Q.x
  K := fun i z => P.K i (fstV z) * Q.K i (sndV z)
  loc := by
    intro i z w h
    rw [P.loc i (fstV z) (fstV w) (by intro j hj; simp [fstV,h j hj]),
      Q.loc i (sndV z) (sndV w) (by intro j hj; simp [sndV,h j hj])]
  bd := by
    intro i z
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (P.bd _ _)).trans (Q.bd _ _)

private theorem pair_center (P Q : Test G) (a) (h : Center P a ∨ Center Q a) :
    Center (pairTest P Q) a := by
  intro z
  change Fin n → Zip P.k Q.k at z
  have ef (v : Zip P.k Q.k) :
      fstV (Function.update z a v) =
      Function.update (fstV z) a ((zipVal P.k Q.k).symm v).1 := by
    funext j
    by_cases hj : j = a <;> simp [hj,fstV]
  have eg (v : Zip P.k Q.k) :
      sndV (Function.update z a v) =
      Function.update (sndV z) a ((zipVal P.k Q.k).symm v).2 := by
    funext j
    by_cases hj : j = a <;> simp [hj,sndV]
  simp only [pairTest,ef,eg]
  refine Eq.trans ?_ ((zipOne
    (fun v => P.M.cpt a (fstV z) v * P.K a (Function.update (fstV z) a v))
    (fun v => Q.M.cpt a (sndV z) v * Q.K a (Function.update (sndV z) a v))).trans ?_)
  · apply sum_congr rfl; intros; ring
  rcases h with h|h
  · rw [h,zero_mul]
  · rw [h,mul_zero]


private theorem pair_lhs (P Q : Test G) (H : Finset (Fin n)) :
    lhsV H A B t (pairTest P Q) = lhsV H A B t P * lhsV H A B t Q := by
  let f (U : Test G) (z : Vec n U.k) :=
    cond U.M.joint A (insert t B) z * (cond U.M.joint B ∅ z *
      (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) A z / marg U.M.joint A z))
  have e (U : Test G) : lhsV H A B t U = marg (f U) (A ∪ B)ᶜ U.x := by
    unfold lhsV marg off
    simp [f,marg]
  have val (w : Fin n → Zip P.k Q.k) :
      (pairTest P Q).M.joint w = P.M.joint (fstV w) * Q.M.joint (sndV w) := by
    simp only [Model.joint,prod_mul_distrib,fstV,sndV]
  have mv (S) (w : Fin n → Zip P.k Q.k) :
      marg (pairTest P Q).M.joint S w =
      marg P.M.joint S (fstV w) * marg Q.M.joint S (sndV w) := by
    rw [← zipSum]
    exact congrArg (fun g => marg g S w) (funext val)
  have mk (w : Fin n → Zip P.k Q.k) :
      marg (fun z => (pairTest P Q).M.joint z * ∏ i ∈ H, (pairTest P Q).K i z) A w =
      marg (fun z => P.M.joint z * ∏ i ∈ H, P.K i z) A (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) A (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g A w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib]
    ring
  have eq : f (pairTest P Q) = fun z => f P (fstV z) * f Q (sndV z) := by
    funext z
    simp only [f,cond,mv,mk,← div_mul_div_comm]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

private theorem pair_rhs (P Q : Test G) (H D : Finset (Fin n)) :
    rhsV H D (pairTest P Q) = rhsV H D P * rhsV H D Q := by
  let g (U : Test G) (z : Vec n U.k) :=
    (∏ i ∈ univ \ D, U.M.cpt i z (z i)) * ∏ i ∈ H, U.K i z
  have e (U : Test G) : rhsV H D U = marg (g U) D U.x := by
    simp only [rhsV,Model.doJoint,marg,g,sum_filter,ite_mul,zero_mul]
  have eq : g (pairTest P Q) = fun z => g P (fstV z) * g Q (sndV z) := by
    funext z
    simp only [g,pairTest,prod_mul_distrib,fstV,sndV]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]


private def Muted (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → lhsV H A B t P = 0

private theorem tensor_reduction (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (R 2) t y)
    (hn : ∀ a ∈ N.H ∩ R 2, ¬ Muted G N.H (R 2) (R 3) t a)
    (P : Test G) :
    lhsV N.H (R 2) (R 3) t P =
      rhsV N.H (if t ∈ ancestors G {y} then {t} else ∅) P := by
  let L := lhsV (G := G) N.H (R 2) (R 3) t
  let J := rhsV (G := G) N.H (if t ∈ ancestors G {y} then {t} else ∅)
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ R 2) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨P.k,P.M,P.x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,?_,by simp⟩
      have eq : L Q = 1 := by
        have h (x) : marg P.M.joint (R 2) x / marg P.M.joint (R 2) x = 1 :=
          div_self (positive_margin _ _ _).ne'
        simp only [L,Q,lhsV,prod_const_one,mul_one,h]
        exact weight_sum _ (joint_pos _) (apart hr).2.1 (apart hr).2.2.2.2.2 P.x
      exact eq ▸ one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [pair_lhs]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl
  have ok (U : Test G) (c : ∀ a ∈ N.H ∩ R 2, Center U a) : L U = J U :=
    network_identity hG hr hv N U.M U.x U.K U.loc U.bd
      (fun i hi ha => c i (mem_inter.mpr ⟨hi,ha⟩))
  have e := ok (pairTest P Q) fun a ha => pair_center P Q a (Or.inr (cq a ha))
  have eq := ok Q cq
  unfold L J at e eq
  rw [pair_lhs,pair_rhs,← eq] at e
  exact mul_right_cancel₀ nq e


private def ActiveBalance (G : Graph (Fin n)) (A B : Finset (Fin n)) (t : Fin n)
    (D : Finset (Fin n)) :=
  ∀ (M : Model G (fun _ => Fin 4)) (x : State n),
    cond M.joint A (insert t B) x * cond M.joint B ∅ x ≤ marg (M.doJoint D x) A x

private theorem balance_of_unmuted (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (R 2) t y)
    (cover : ∀ a ∈ R 2, ∃ c ∈ N.H, a ∈ insert c (G c))
    (hn : ∀ a ∈ N.H ∩ R 2, ¬ Muted G N.H (R 2) (R 3) t a) :
    ActiveBalance G (R 2) (R 3) t (if t ∈ ancestors G {y} then {t} else ∅) := by
  classical
  intro M x
  let K (i : Fin n) (w : State n) : ℝ :=
    if ∀ j ∈ R 2, j ∈ insert i (G i) → w j = x j then 1 else 0
  have loc (i z w) (he : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have e : (∀ j ∈ R 2, j ∈ insert i (G i) → z j = x j) ↔
        (∀ j ∈ R 2, j ∈ insert i (G i) → w j = x j) := by
      exact ⟨fun h j hj e => (he j e).symm.trans (h _ hj e),
        fun h j hj e => (he j e).trans (h _ hj e)⟩
    simp only [K,e]
  let P : Test G := ⟨4,M,x,K,loc,by intros; unfold K; split <;> simp⟩
  let D := if t ∈ ancestors G {y} then ({t} : Finset (Fin n)) else ∅
  have all (w) (hw : ∀ i ∈ R 2, w i = x i) : ∏ i ∈ N.H, K i w = 1 :=
    prod_eq_one fun i _ => ite_eq_left fun j hj _ => hw _ hj
  have pos (w) : 0 ≤ M.joint w * ∏ i ∈ N.H, K i w :=
    mul_nonneg (joint_pos M w).le (prod_nonneg fun i _ => by unfold K; split <;> simp)
  have e : rhsV N.H D P = marg (M.doJoint D x) (R 2) x := by
    rw [marg,sum_filter]
    apply sum_congr rfl
    intro w _
    change M.doJoint D x w * (∏ i ∈ N.H, K i w) = _
    split
    next h => rw [all w h,mul_one]
    next h =>
      obtain ⟨i,hi⟩ := not_forall.mp h
      obtain ⟨hi,ne⟩ := not_imp.mp hi
      obtain ⟨c,hc,hic⟩ := cover _ hi
      rw [prod_eq_zero hc (show K c w = 0 from ite_eq_right fun h => ne (h i hi hic)),mul_zero]
  rw [← e,← tensor_reduction hG hr hv N hn P]
  have a : marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (R 2) x = marg M.joint (R 2) x := by
    rw [marg_eq_agree,marg_eq_agree]
    exact sum_congr rfl fun w hw => by rw [all _ (mem_agree.mp hw),mul_one]
  unfold lhsV
  dsimp only [P]
  have nn (U V) (w) : 0 ≤ cond M.joint U V w :=
    (div_pos (positive_margin _ _ _) (positive_margin _ _ _)).le
  apply le_trans _ (single_le_sum (a := x) (s := off (R 2 ∪ R 3) x)
    (fun w _ => mul_nonneg (nn (R 2) (insert t (R 3)) w) (mul_nonneg (nn (R 3) ∅ w)
      (div_nonneg (show 0 ≤ marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (R 2) w from
        sum_nonneg fun w _ => pos w) (positive_margin M (R 2) w).le))) (by simp [off]))
  rw [a,div_self (positive_margin M _ _).ne',mul_one]

private theorem rare_balance (hG : Acyclic G) (_hr : Binding R t y)
    (D : Finset (Fin n)) (hb : ActiveBalance G (R 2) (R 3) t D)
    (good : Fin n → State n → Fin 4 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 3)
    (w₀ w₁ : State n)
    (hB : ∀ i ∈ R 3, w₀ i = w₁ i)
    (h₀ : ∀ i, good i w₀ (w₀ i))
    (p : Fin n)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (c₁ : ∀ x, (∀ i ∈ insert t (R 3), x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₂ : ∀ x, (∀ i ∈ D, x i = w₁ i) → (∀ i ∈ R 2, x i = w₁ i) →
      (∀ i ∉ D, good i x (x i)) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/4 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let e := min 1 ((L*L) / (N*N) / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos hl hl) (mul_pos hn hn)))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*N*e < L*L := by
    rw [mul_comm, ← lt_div_iff₀ (mul_pos hn hn)]
    exact (min_le_right _ _).trans_lt (half_lt_self (by
      exact div_pos (mul_pos hl hl) (mul_pos hn hn)))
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
  have lo₀ : L ≤ M.joint w₀ := by
    have eq : L = ∏ _i : Fin n, (1/4 : ℝ) := by simp [L]
    rw [eq]
    exact prod_le_prod₀ (by intros; norm_num) (fun i _ => low i w₀ (h₀ i))
  have up (P : State n → ℝ) (S : Finset (Fin n)) (z : State n)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ e) : marg P S z ≤ N * e := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, e := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : State n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
      _ = _ := by simp [N]
  have u₁ : marg M.joint (insert t (R 3)) w₁ ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => c₁ w hw (fun i => h i (mem_univ _))
  have u₂ : marg (M.doJoint D w₁) (R 2) w₁ ≤ N * e := by
    apply up
    intro w hw
    unfold Model.doJoint
    split
    next hh => exact upper w _ fun h => c₂ w hh hw (fun i hi => h i (by simp [hi]))
    next => exact ep.le
  have lm (S : Finset (Fin n)) (w : State n) (h : ∀ i ∈ S, w i = w₁ i) :
      M.joint w ≤ marg M.joint S w₁ := by
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => (joint_pos M w).le) (mem_agree.mpr h)
  have l₁ : e * L ≤ marg M.joint (R 2 ∪ insert t (R 3)) w₁ :=
    (lower w₁ p h₁).trans (lm _ _ fun _ _ => rfl)
  have l₀ : L ≤ marg M.joint (R 3) w₁ := lo₀.trans (lm _ _ hB)
  have one := (hb M w₁).trans u₂
  have nm : marg M.joint ∅ w₁ = 1 := by rw [marg_empty, ← M.doJoint_empty w₁, M.sum_doJoint hG]
  rw [cond,cond,nm,div_one,union_empty,div_mul_eq_mul_div,
    div_le_iff₀ (positive_margin M _ _)] at one
  have bad := (mul_le_mul l₁ l₀ hl.le (positive_margin M _ _).le).trans
    (one.trans (mul_le_mul_of_nonneg_left u₁ (mul_pos hn ep).le))
  linarith only [mul_lt_mul_of_pos_right small ep,bad]

private theorem balance_no_desc (hG : Acyclic G) (hr : Binding R t y)
    (hb : ActiveBalance G (R 2) (R 3) t {t}) {a b : Fin n}
    (ha : a ∈ R 2) (hb' : b ∈ R 3) (pt : Reach G t b) (pa : Reach G b a) : False := by
  classical
  rcases pt.cases_head with rfl|⟨s,ts,sb⟩
  · exact (apart hr).2.2.1 hb'
  let w₀ : State n := fun i => if i = t then 0 else 1
  let w₁ : State n := fun _ => 1
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ (v = w₀ i ∧ ∀ j ∈ G i, x j = w₀ j) ∨
      (i ≠ s ∧ v = 1 ∧ ∀ j ∈ G i, x j = 1)
  obtain ⟨r,h⟩ := hG
  have block (x : State n) (xt : x t = 1) (hg : ∀ i, i ≠ t → good i x (x i))
      {u} (p : Reach G s u) (xu : x u = 1) : False := by
    induction p with
    | refl =>
      have ne : s ≠ t := fun e => lt_irrefl _ (e ▸ h s t ts : r t < r t)
      rcases hg s ne with hd|hd|hd
      · rw [xu] at hd; contradiction
      · have e := hd.2 _ ts; simp [xt,w₀] at e
      · exact hd.1 rfl
    | @tail i j p e ih =>
      have hi : r t < r i := (h s t ts).trans_le (reach_rank h p)
      have hj := hi.trans (h j i e)
      apply ih
      rcases hg j (ne_of_apply_ne r (ne_of_gt hj)) with hd|hd|hd
      · rw [xu] at hd; contradiction
      · exact (hd.2 i e).trans (ite_eq_right (ne_of_apply_ne r (ne_of_gt hi)))
      · exact hd.2.2 _ e
  refine rare_balance ⟨r,h⟩ hr {t} hb good ?_ (fun _ _ => Or.inl rfl) w₀ w₁
    (fun i hi => ite_eq_right (ne_of_mem_of_not_mem hi (apart hr).2.2.1))
    (fun _ => Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)) s
    (fun i hi => Or.inr (Or.inr ⟨hi,rfl,fun _ _ => rfl⟩)) ?_ ?_
  · intro i x x' h
    funext v
    have e (w : State n) : (∀ j ∈ G i, x j = w j) = (∀ j ∈ G i, x' j = w j) :=
      propext (forall₂_congr fun j hj => by rw [h j hj])
    unfold good
    rw [e, show (∀ j ∈ G i, x j = 1) = (∀ j ∈ G i, x' j = 1) from e w₁]
  · intro x hx hg
    exact block x (hx _ (mem_insert_self _ _)) (fun i _ => hg i) sb (hx _ (mem_insert_of_mem hb'))
  intro x hx hA hg
  exact block x (hx _ (mem_singleton_self _)) (fun i hi => hg _ (by simp [hi]))
    (sb.trans pa) (hA a ha)


private theorem balance_no_link (hG : Acyclic G) (hr : Binding R t y)
    (D : Finset (Fin n)) (hb : ActiveBalance G (R 2) (R 3) t D) (dd : D ⊆ {t})
    {u : Fin n} (hl : Linked G t (R 3) u)
    (ha : u ∈ ancestors (under G (D ∪ R 3)) (R 2)) : False := by
  classical
  obtain ⟨_,ta,_,_,_,hab⟩ := apart hr
  let B := R 3
  let w₀ : State n := fun i => if i ∈ B then 1 else 0
  let w₁ : State n := fun _ => 1
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ (v = w₀ i ∧ ∀ j ∈ G i, x j = w₀ j) ∨
      (i ≠ u ∧ v = 1 ∧ ∀ j ∈ G i, x j = 1)
  have is1 (x : State n) (i : Fin n) (hi : i ∉ B) (he : x i = 1)
      (hg : good i x (x i)) : i ≠ u ∧ ∀ j ∈ G i, x j = 1 := by
    simpa [good,w₀,hi,he] using hg
  have st (x : State n) (h : ∀ i ∈ R 2, x i = w₁ i)
      (hx : ∀ i ∉ D, good i x (x i)) :
      ∀ i ∈ ancestors (under G (D ∪ B)) (R 2), i ∉ D ∧ i ∉ B ∧ x i = 1 := by
    apply back_prop
    · intro i hi
      exact ⟨fun hh => ta (mem_singleton.mp (dd hh) ▸ hi),disjoint_left.mp hab hi,h i hi⟩
    intro i hi j hj
    obtain ⟨hj,hjb⟩ := mem_sdiff.mp hj
    simp only [mem_union,not_or] at hjb
    exact ⟨hjb.1,hjb.2,(is1 x i hi.2.1 hi.2.2 (hx i hi.1)).2 _ hj⟩
  have hu : u ∉ B := by
    refine back_prop (under G (D ∪ B)) (R 2) (fun i => i ∉ B)
      (fun _ h => disjoint_left.mp hab h)
      (fun _ _ _ h hh => (mem_sdiff.mp h).2 (mem_union_right _ hh)) _ ha
  apply rare_balance hG hr D hb good _ (fun _ _ => Or.inl rfl) w₀ w₁
    (fun _ h => ite_eq_left h) (fun _ => Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)) u
    (fun _ h => Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩))
  · intro x h hx
    have nd : ∀ i ∈ ancestors G (insert t B), x i ≠ 3 := by
      apply back_prop
      · intro i hi
        rw [h i hi]
        exact (by decide : (1 : Fin 4) ≠ 3)
      intro i hi j hj
      rcases hx i with hd|h0|h1
      · exact (hi hd).elim
      · rw [h0.2 j hj]; unfold w₀; split <;> decide
      · rw [h1.2.2 j hj]; decide
    refine (is1 x u hu (hl (fun i => x i = 1) (h _ (mem_insert_self _ _)) ?_) (hx u)).1 rfl
    intro c hc i hi ib j hj jb
    rcases hx c with hd|h0|h1
    · exact (nd c hc hd).elim
    · have all (k) (hk : k ∈ insert c (G c)) : x k = w₀ k := by
        rcases mem_insert.mp hk with rfl | hk
        · exact h0.1
        · exact h0.2 k hk
      rw [all i hi,all j hj]
      simp [w₀,B,ib,jb]
    · have all (k) (hk : k ∈ insert c (G c)) : x k = 1 := by
        rcases mem_insert.mp hk with rfl | hk
        · exact h1.2.1
        · exact h1.2.2 k hk
      exact iff_of_true (all _ hi) (all _ hj)
  · intro x _ h hx
    obtain ⟨ud,_,hu1⟩ := st x h hx u ha
    exact (is1 x u hu hu1 (hx u ud)).1 rfl
  · intro i x x' h
    funext v
    have e (w : State n) : (∀ j ∈ G i, x j = w j) = (∀ j ∈ G i, x' j = w j) :=
      propext (forall₂_congr fun j hj => by rw [h j hj])
    unfold good
    rw [e, show (∀ j ∈ G i, x j = 1) = (∀ j ∈ G i, x' j = 1) from e w₁]


private theorem must_mute (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (hf : ¬ C.HoldsSets G R)
    (N : Network G (R 2) t y)
    (cover : ∀ a ∈ R 2, ∃ c ∈ N.H, a ∈ insert c (G c)) :
    ∃ a ∈ N.H ∩ R 2, Muted G N.H (R 2) (R 3) t a := by
  classical
  by_contra hn
  have hb := balance_of_unmuted hG hr hv N cover (fun a ha e => hn ⟨a,ha,e⟩)
  obtain ⟨a,ha,he⟩ := exposed_of_failure hG hr hv red hf
  rcases he with ⟨u,hl,h,h'⟩ | ⟨ht,b,hb',tb,ba⟩
  · let D := if t ∈ ancestors G {y} then ({t} : Finset (Fin n)) else ∅
    apply balance_no_link hG hr D hb (by unfold D; split <;> simp) hl
    refine (mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,?_⟩
    unfold D
    split
    next ht => rw [singleton_union]; exact h' ht
    next => rw [empty_union]; exact h
  rw [ite_eq_left ht] at hb
  exact balance_no_desc hG hr hb ha hb' tb ba


variable {H : Finset (Fin n)} {a : Fin n}

private noncomputable def adjusted (M : Model G (fun _ => Fin m))
    (A B : Finset (Fin n)) (t : Fin n) (x : Vec n m) :=
  ∑ z ∈ off B x, cond M.joint A (insert t B) z * cond M.joint B ∅ z

private noncomputable def truncRatio (M : Model G (fun _ => Fin m))
    (A B : Finset (Fin n)) (t a : Fin n) (x : Vec n m) :=
  adjusted M A B t x * (marg (M.doJoint {a} x) A x / marg M.joint A x)

private theorem trunc_eval (ha : a ∈ A) (ab : Disjoint A B) (_at : t ∉ A)
    (M : Model G (fun _ => Fin m)) (x u : Vec n m) (hu : ∀ i ∉ A, u i = x i) :
    (∑ z ∈ off (A ∪ B) x, cond M.joint A (insert t B) z * (cond M.joint B ∅ z *
      (marg (fun w => if ∀ j ∈ A, w j = u j then M.joint w / M.cpt a w (w a) else 0)
        A z / marg M.joint A z))) = truncRatio M A B t a u := by
  classical
  let g (w : Vec n m) := if ∀ j ∈ A, w j = u j then M.joint w / M.cpt a w (w a) else 0
  have eq : marg g A u = marg (M.doJoint {a} u) A u := by
    simp only [marg_eq_agree]
    apply sum_congr rfl
    intro w hw
    have ww := mem_agree.mp hw
    have hwa : ∀ i ∈ ({a} : Finset (Fin n)), w i = u i := by simpa using ww _ ha
    rw [Model.doJoint,ite_eq_left hwa, show g w = M.joint w / M.cpt a w (w a) from ite_eq_left ww]
    rw [Model.joint, ← prod_sdiff (subset_univ ({a} : Finset (Fin n))), prod_singleton,
      mul_div_cancel_right₀ _ (M.pos _ _ _).ne']
  unfold truncRatio adjusted
  rw [sum_mul]
  symm
  have sub : off B u ⊆ off (A ∪ B) x := by
    intro z hz
    simp only [off,mem_filter,mem_univ,true_and,mem_union,not_or] at hz ⊢
    exact fun i hi => (hz i hi.2).trans (hu i hi.1)
  refine Eq.trans ?_ (sum_subset sub ?_)
  · apply sum_congr rfl
    intro z hz
    simp only [off,mem_filter,mem_univ,true_and] at hz
    have ze : ∀ i ∈ A, z i = u i := fun i hi => hz i (disjoint_left.mp ab hi)
    rw [mul_assoc, marg_congr M.joint A ze, marg_congr g A ze,eq]
  · intro z hz nz
    simp only [off,mem_filter,mem_univ,true_and,mem_union,not_or] at hz nz
    have e : marg g A z = 0 := by
      rw [marg_eq_agree]
      apply sum_eq_zero
      intro w hw
      apply ite_eq_right
      intro h
      apply nz
      intro i hi
      by_cases hia : i ∈ A
      · exact (mem_agree.mp hw i hia).symm.trans (h i hia)
      exact (hz i ⟨hia,hi⟩).trans (hu i hia).symm
    change _ * (_ * (marg g A z / _)) = _
    rw [e,zero_div,mul_zero,mul_zero]


-- The remaining constraint contains neither Y nor the outcome component.
private def Stable (G : Graph (Fin n)) (A B : Finset (Fin n)) (t a : Fin n) : Prop :=
  ∀ (m : ℕ) (M : Model G (fun _ => Fin m)) (x u : Vec n m),
    (∀ i, i ≠ a → u i = x i) → truncRatio M A B t a x = truncRatio M A B t a u

private theorem muted_stable (hG : Acyclic G) (ht : t ∉ A) (ab : Disjoint A B)
    (cover : ∀ i ∈ A, ∃ c ∈ H, i ∈ insert c (G c))
    (ah : a ∈ H) (ha : a ∈ A) (mu : Muted G H A B t a) : Stable G A B t a := by
  classical
  intro m M x u hx
  let δ (z w : Vec n m) : ℝ := if w a = z a then 1 else 0
  let r (w : Vec n m) := (δ x w - δ u w) / M.cpt a w (w a)
  let C := 1 + ∑ w, |r w|
  have cp : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => abs_nonneg _)
  let L (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → w j = x j then 1 else 0
  let K (i : Fin n) (w : Vec n m) := L i w * (if i = a then r w / C else 1)
  have loc (i z w) (h : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have e : L i z = L i w := by
      have hh : (∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → z j = x j) ↔
          (∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → w j = x j) := by
        exact ⟨fun g j hj n e => (h j e).symm.trans (g _ hj n e),
          fun g j hj n e => (h j e).trans (g _ hj n e)⟩
      simp only [L,hh]
    by_cases ei : i = a
    · subst i
      simp only [K,e,r,δ,h a (mem_insert_self _ _),M.local_ a z w
        (fun j hj => h j (mem_insert_of_mem hj))]
    simp only [K,e,ite_eq_right ei]
  have bd (i w) : |K i w| ≤ 1 := by
    have h : |r w / C| ≤ 1 := by
      rw [abs_div,abs_of_pos cp,div_le_one cp]
      exact le_add_of_nonneg_of_le zero_le_one
        (single_le_sum (f := fun z => |r z|) (fun _ _ => abs_nonneg _) (mem_univ w))
    unfold K L
    split_ifs <;> simp [h]
  let P : Test G := ⟨m,M,x,K,loc,bd⟩
  have cen : Center P a := by
    intro z
    change (∑ v, M.cpt a z v * K a (Function.update z a v)) = 0
    have eq (v) : M.cpt a z v * K a (Function.update z a v) =
        (L a z / C) * ((if v = x a then 1 else 0) - (if v = u a then 1 else 0)) := by
      have el : L a (Function.update z a v) = L a z := by
        unfold L
        congr 1
        apply propext
        apply forall_congr'; intro j
        apply forall_congr'; intro _
        apply forall_congr'; intro ne
        rw [Function.update_of_ne ne]
      have em : M.cpt a (Function.update z a v) = M.cpt a z := by
        apply M.local_
        obtain ⟨rank,hh⟩ := hG
        exact fun j hj => Function.update_of_ne (ne_of_apply_ne rank (ne_of_lt (hh _ _ hj))) _ _
      simp only [K,el,r,δ,ite_true,Function.update_self,em]
      rw [mul_left_comm,← mul_div_assoc,mul_div_cancel₀ _ (M.pos _ _ _).ne']
      ring
    simp only [eq,← mul_sum,sum_sub_distrib]
    simp
  let f (z w : Vec n m) := if ∀ j ∈ A, w j = z j then M.joint w / M.cpt a w (w a) else 0
  have eq (w) : C * (M.joint w * ∏ i ∈ H, K i w) = f x w - f u w := by
    have e : (∏ i ∈ H, K i w) = (∏ i ∈ H, L i w) * (r w / C) := by
      simp only [K,prod_mul_distrib,prod_ite_eq',ite_eq_left ah]
    rw [e]
    by_cases h : ∀ j ∈ A, j ≠ a → w j = x j
    · have px : (∏ i ∈ H, L i w) = 1 :=
        prod_eq_one fun i _ => ite_eq_left fun j hj ne _ => h j hj ne
      have p (z : Vec n m) (hz : ∀ i, i ≠ a → z i = x i) :
          (∀ j ∈ A, w j = z j) ↔ w a = z a := by
        refine ⟨fun hh => hh _ ha,fun he j hj => ?_⟩
        by_cases ne : j = a
        · exact ne.symm ▸ he
        exact (h j hj ne).trans (hz j ne).symm
      rw [px,one_mul,mul_left_comm,mul_div_cancel₀ _ cp.ne']
      simp only [f,p x (fun _ _ => rfl),p u hx,r,δ]
      split_ifs <;> ring
    obtain ⟨j,hj⟩ := not_forall.mp h
    obtain ⟨hj,hj'⟩ := not_imp.mp hj
    obtain ⟨ne,no⟩ := not_imp.mp hj'
    obtain ⟨c,hc,e⟩ := cover j hj
    have l : L c w = 0 := ite_eq_right fun h => no (h j hj ne e)
    have fx : f x w = 0 := ite_eq_right fun h => no (h j hj)
    have fu : f u w = 0 := ite_eq_right fun h => no ((h j hj).trans (hx j ne))
    rw [prod_eq_zero hc l,fx,fu]; ring
  have mm (z) : C * marg (fun w => M.joint w * ∏ i ∈ H, K i w) A z =
      marg (f x) A z - marg (f u) A z := by
    simp only [marg,mul_sum,eq,sum_sub_distrib]
  apply sub_eq_zero.mp
  rw [← trunc_eval ha ab ht M x x (fun _ _ => rfl),
    ← trunc_eval ha ab ht M x u (fun i hi => hx i (fun e => hi (e.symm ▸ ha))),
    ← sum_sub_distrib]
  refine Eq.trans ?_ ((congrArg (C * ·) (mu P cen)).trans (mul_zero _))
  unfold lhsV
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  dsimp only [P]
  rw [mul_left_comm C, mul_left_comm C, ← mul_div_assoc C, mm]
  unfold f
  ring


private theorem stable_anti (s : Stable G A B t a) {J : Graph (Fin n)} (h : J.Sub G) :
    Stable J A B t a :=
  fun m M => s m (M.lift h)

private theorem adjusted_sep (hG : Acyclic G) (hab : Disjoint A B)
    (h : DSep G A {t} B) (M : Model G (fun _ => Fin m)) (x : Vec n m) :
    adjusted M A B t x = marg M.joint A x := by
  have e (z : Vec n m) :
      cond M.joint A (insert t B) z * cond M.joint B ∅ z = marg M.joint (A ∪ B) z := by
    have ez : marg M.joint ∅ z = 1 := by
      rw [marg_empty, ← M.doJoint_empty z, M.sum_doJoint hG]
    rw [← singleton_union,globalMarkov hG M h,cond,cond,union_empty,ez,div_one,
      div_mul_cancel₀ _ (positive_margin M _ _).ne']
  simp only [adjusted,e]
  clear e h
  induction B using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    rw [disjoint_insert_right] at hab
    rw [sum_off_insert hi, union_insert]
    simp only [sum_marg_insert (w := i) M.joint (show i ∉ A ∪ S by simp [hi,hab.1])]
    exact ih hab.2

private theorem binary_copy (G : Graph (Fin n)) (a : Fin n) :
    ∃ (M : Model G (fun _ => Fin 2)) (x : Fin 2 → Vec n 2),
      (∀ i, Reach G a i → x 0 i ≠ x 1 i) ∧
      ∀ b, (15 / 16 : ℝ) < M.doJoint {a} (x b) (x b) := by
  classical
  let U := fun i => Reach G a i
  have step (i : Fin n) (hi : U i ∧ i ≠ a) : ∃ p ∈ G i, U p := by
    rcases hi.1.cases_tail with h | ⟨p, hp, he⟩
    · exact (hi.2 h).elim
    exact ⟨p, he, hp⟩
  let x (b : Fin 2) (i : Fin n) := if U i then b else 0
  let prediction (i : Fin n) (z : Vec n 2) :=
    if hi : U i ∧ i ≠ a then z (step i hi).choose else 0
  obtain ⟨q,hq,hq1,hlarge⟩ := enough_mass n
  let M : Model G (fun _ => Fin 2) := {
    cpt := fun i z v => (if v = prediction i z then q else 0) + (1-q)/2
    local_ := by
      intro i z w e
      have h : prediction i z = prediction i w := by
        unfold prediction
        split
        next hi => exact e _ (step _ hi).choose_spec.1
        · rfl
      rw [h]
    pos := by intros; split <;> linarith
    norm := by
      intros
      rw [sum_add_distrib]
      simp
      ring
  }
  refine ⟨M,x,fun i hi => by simp [x,show U i from hi],?_⟩
  intro b
  apply (hlarge (univ \ {a} : Finset (Fin n)).card
    (by simpa using card_le_univ (univ \ {a} : Finset (Fin n)))).trans_le
  rw [Model.doJoint,ite_eq_left (fun _ _ => rfl),← prod_const]
  refine prod_le_prod₀ (fun _ _ => hq.le) fun i hi => ?_
  have ne : i ≠ a := by simpa using hi
  have e : prediction i (x b) = x b i := by
    by_cases h : U i
    · simp [prediction,x,h,ne,(step i ⟨h,ne⟩).choose_spec.2]
    simp [prediction,x,h]
  simp only [M,e,ite_true]
  linarith

private theorem stable_sink (hG : Acyclic G) (ht : t ∉ A) (ab : Disjoint A B)
    (_ha : a ∈ A) (hs : Stable G A B t a) {j : Fin n} (hj : j ∈ A)
    (p : Reach (under G {t}) a j) : a = j := by
  classical
  let J := bar (under G {t}) {t}
  have sub : J.Sub G := by
    intro i
    unfold J bar
    split
    · exact empty_subset _
    exact sub_under G _ _
  have ac : Acyclic J := by
    obtain ⟨r,h⟩ := hG
    exact ⟨r,fun i k hk => h _ _ (sub _ hk)⟩
  have jt : ∀ i, t ∉ J i := by
    intro i
    by_cases e : i = t <;> simp [J,bar,under,e]
  have sep : DSep J A {t} B := by
    refine sep_coloring (fun i => i ≠ t) (fun i hi => ne_of_mem_of_not_mem hi ht)
      (fun i hi => not_not.mpr (mem_singleton.mp hi)) ?_
    intro c _ i hi _ j hj _
    have iff (k) (hk : k ∈ insert c (J c)) : k = t ↔ c = t := by
      rcases mem_insert.mp hk with rfl|e
      · rfl
      exact iff_of_false (fun he => jt c (he ▸ e)) (fun he => by simp [J,bar,he] at e)
    exact not_congr ((iff i hi).trans (iff j hj).symm)
  have path : Reach J a j := by
    have lift {v : Fin n} (q : Reach (under G {t}) a v) (ne : v ≠ t) : Reach J a v := by
      induction q with
      | refl => exact .refl
      | @tail u v _ e ih =>
        have nt : u ≠ t := by simpa using (mem_sdiff.mp e).2
        exact (ih nt).tail (by simpa [J,bar,ne] using e)
    exact lift p (ne_of_mem_of_not_mem hj ht)
  by_contra ne
  obtain ⟨M,x,d,h⟩ := binary_copy J a
  let u := Function.update (x 0) a (x 1 a)
  have eq := stable_anti hs sub 2 M (x 0) u (fun _ h => Function.update_of_ne h _ _)
  have rep (w) : truncRatio M A B t a w = marg (M.doJoint {a} w) A w := by
    rw [truncRatio, adjusted_sep ac ab sep,mul_div_cancel₀ _ (positive_margin _ _ _).ne']
  rw [rep,rep,M.doJoint_congr {a} (x0 := u) (x0' := x 1) (by simp [u])] at eq
  have low : (15/16 : ℝ) < marg (M.doJoint {a} (x 0)) A (x 0) := by
    refine (h 0).trans_le ?_
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => M.doJoint_nonneg _ _ _) (mem_agree.mpr fun _ _ => rfl)
  have high := marginal_lt_of_outside _ (M.doJoint_nonneg {a} (x 1)) (M.sum_doJoint ac _ _)
    A u (x 1) (fun g => d j path ((g _ hj).trans (Function.update_of_ne (Ne.symm ne) _ _)).symm) (h 1)
  linarith


private theorem muted_bound (hG : Acyclic G) (hta : t ∉ A) (ab : Disjoint A B) (ha : a ∈ A)
    (ah : a ∈ H) (mu : Muted G H A B t a) (M : Model G (fun _ => Fin m))
    (x : Vec n m) {b : ℝ} (hb : ∀ w, M.cpt a w (x a) ≤ b) :
    cond M.joint A (insert t B) x * cond M.joint B ∅ x ≤ b := by
  classical
  let f (w : Vec n m) : ℝ := (if w a = x a then 1 else 0) - M.cpt a w (x a)
  let K (i : Fin n) (w : Vec n m) := if i = a then f w else 1
  have loc (i z w) (h : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    by_cases ei : i = a
    · subst i
      simp only [K,f,h a (mem_insert_self _ _),M.local_ a z w
        (fun j hj => h j (mem_insert_of_mem hj))]
    simp only [K,ite_eq_right ei]
  have bd (i w) : |K i w| ≤ 1 := by
    have le : M.cpt a w (x a) ≤ 1 := by
      rw [← M.norm a w]
      exact single_le_sum (fun v _ => (M.pos a w v).le) (mem_univ (x a))
    unfold K f
    rw [abs_le]
    split_ifs <;> constructor <;> linarith [M.pos a w (x a)]
  let P : Test G := ⟨m,M,x,K,loc,bd⟩
  have cen : Center P a := by
    intro z
    change (∑ v, M.cpt a z v * K a (Function.update z a v)) = 0
    have em (v) : M.cpt a (Function.update z a v) (x a) = M.cpt a z (x a) := by
      obtain ⟨r,hr⟩ := hG
      have e : a ∉ G a := fun h => lt_irrefl _ (hr _ _ h)
      rw [M.local_ a (Function.update z a v) z (fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj e) _ _)]
    simp [K,f,em,mul_sub,sum_sub_distrib,← sum_mul,M.norm]
  let W (z : Vec n m) := cond M.joint A (insert t B) z * cond M.joint B ∅ z
  let g (z) := marg (fun w => M.joint w * f w) A z / marg M.joint A z
  have eq : (∑ z ∈ off (A ∪ B) x, W z * g z) = 0 := by
    have h := mu P cen
    simpa only [P,lhsV,K,prod_ite_eq',ite_eq_left ah,W,g,mul_assoc] using h
  have pos (z) : 0 ≤ W z :=
    mul_nonneg (div_nonneg (positive_margin M _ _).le (positive_margin M _ _).le)
      (div_nonneg (positive_margin M _ _).le (positive_margin M _ _).le)
  have h (z : Vec n m) : (if z a = x a then (1:ℝ) else 0) ≤ g z + b := by
    unfold g
    rw [← sub_le_iff_le_add,le_div_iff₀ (positive_margin M _ _)]
    rw [marg_eq_agree,marg_eq_agree,mul_sum]
    refine sum_le_sum fun w hw => ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (joint_pos M w).le
    simp only [f,mem_agree.mp hw a ha]
    exact sub_le_sub_left (hb w) _
  have e : ∑ z ∈ off (A ∪ B) x, W z * (g z + b) = b := by
    have s : ∑ z ∈ off (A ∪ B) x, W z = 1 := weight_sum _ (joint_pos M) hta ab x
    rw [show (fun z => W z * (g z + b)) = (fun z => W z * g z + W z * b)
      by funext; ring,sum_add_distrib,eq,← sum_mul,s,zero_add,one_mul]
  have one := single_le_sum (s := off (A ∪ B) x) (a := x)
    (f := fun z => W z * (g z + b)) (fun z _ => mul_nonneg (pos z)
      (le_trans (by split <;> simp) (h z))) (by simp [off])
  apply le_trans _ (one.trans_eq e)
  simpa only [ite_true,mul_one] using mul_le_mul_of_nonneg_left (h x) (pos x)


private theorem rare_muted (hG : Acyclic G) (hr : Binding R t y)
    (ah : a ∈ H) (ha : a ∈ R 2) (mu : Muted G H (R 2) (R 3) t a)
    (good : Fin n → State n → Fin 4 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 3)
    (w₀ w₁ : State n)
    (hB : ∀ i ∈ R 3, w₀ i = w₁ i)
    (h₀ : ∀ i, good i w₀ (w₀ i))
    (h₁ : ∀ i, i ≠ a → good i w₁ (w₁ i))
    (c₁ : ∀ x, (∀ i ∈ insert t (R 3), x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (bad : ∀ w, ¬ good a w (w₁ a)) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/4 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let e := min 1 ((L*L) / N / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos hl hl) hn))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*e < L*L := by
    rw [mul_comm, ← lt_div_iff₀ hn]
    exact (min_le_right _ _).trans_lt (half_lt_self (by
      exact div_pos (mul_pos hl hl) hn))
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
  have lo₀ : L ≤ M.joint w₀ := by
    have eq : L = ∏ _i : Fin n, (1/4 : ℝ) := by simp [L]
    rw [eq]
    exact prod_le_prod₀ (by intros; norm_num) (fun i _ => low i w₀ (h₀ i))
  have up (P : State n → ℝ) (S : Finset (Fin n)) (z : State n)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ e) : marg P S z ≤ N * e := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, e := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : State n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
      _ = _ := by simp [N]
  have u₁ : marg M.joint (insert t (R 3)) w₁ ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => c₁ w hw (fun i => h i (mem_univ _))
  have lm (S : Finset (Fin n)) (w : State n) (h : ∀ i ∈ S, w i = w₁ i) :
      M.joint w ≤ marg M.joint S w₁ := by
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => (joint_pos M w).le) (mem_agree.mpr h)
  have l₁ : e * L ≤ marg M.joint (R 2 ∪ insert t (R 3)) w₁ :=
    (lower w₁ a h₁).trans (lm _ _ fun _ _ => rfl)
  have l₀ : L ≤ marg M.joint (R 3) w₁ := lo₀.trans (lm _ _ hB)
  have low (w) : M.cpt a w (w₁ a) ≤ e := by
    change f a w (w₁ a) / d a w ≤ e
    rw [show f a w (w₁ a) = e from ite_eq_right (bad w)]
    exact div_le_self ep.le (dlo _ _)
  have one := muted_bound hG (apart hr).2.1 (apart hr).2.2.2.2.2 ha ah mu M w₁ low
  have nm : marg M.joint ∅ w₁ = 1 := by rw [marg_empty, ← M.doJoint_empty w₁, M.sum_doJoint hG]
  rw [cond,cond,nm,div_one,union_empty,div_mul_eq_mul_div,
    div_le_iff₀ (positive_margin M _ _)] at one
  have bad := (mul_le_mul l₁ l₀ hl.le (positive_margin M _ _).le).trans
    (one.trans (mul_le_mul_of_nonneg_left u₁ ep.le))
  linarith only [mul_lt_mul_of_pos_right small ep,bad]

private theorem muted_unlinked (hG : Acyclic G) (hr : Binding R t y)
    {u : Fin n} (ah : u ∈ H) (ha : u ∈ R 2)
    (mu : Muted G H (R 2) (R 3) t u) (hl : Linked G t (R 3) u) : False := by
  classical
  obtain ⟨_,_,_,_,_,hab⟩ := apart hr
  let B := R 3
  let w₀ : State n := fun i => if i ∈ B then 1 else 0
  let w₁ : State n := fun _ => 1
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ (v = w₀ i ∧ ∀ j ∈ G i, x j = w₀ j) ∨
      (i ≠ u ∧ v = 1 ∧ ∀ j ∈ G i, x j = 1)
  have is1 (x : State n) (i : Fin n) (hi : i ∉ B) (he : x i = 1)
      (hg : good i x (x i)) : i ≠ u ∧ ∀ j ∈ G i, x j = 1 := by
    simpa [good,w₀,hi,he] using hg
  have hu : u ∉ B := disjoint_left.mp hab ha
  apply rare_muted hG hr ah ha mu good _ (fun _ _ => Or.inl rfl) w₀ w₁
    (fun _ h => ite_eq_left h) (fun _ => Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩))
    (fun _ h => Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩))
  · intro x h hx
    have nd : ∀ i ∈ ancestors G (insert t B), x i ≠ 3 := by
      apply back_prop
      · intro i hi
        rw [h i hi]
        exact (by decide : (1 : Fin 4) ≠ 3)
      intro i hi j hj
      rcases hx i with hd|h0|h1
      · exact (hi hd).elim
      · rw [h0.2 j hj]; unfold w₀; split <;> decide
      · rw [h1.2.2 j hj]; decide
    refine (is1 x u hu (hl (fun i => x i = 1) (h _ (mem_insert_self _ _)) ?_) (hx u)).1 rfl
    intro c hc i hi ib j hj jb
    rcases hx c with hd|h0|h1
    · exact (nd c hc hd).elim
    · have all (k) (hk : k ∈ insert c (G c)) : x k = w₀ k := by
        rcases mem_insert.mp hk with rfl | hk
        · exact h0.1
        · exact h0.2 k hk
      rw [all i hi,all j hj]
      simp [w₀,B,ib,jb]
    · have all (k) (hk : k ∈ insert c (G c)) : x k = 1 := by
        rcases mem_insert.mp hk with rfl | hk
        · exact h1.2.1
        · exact h1.2.2 k hk
      exact iff_of_true (all _ hi) (all _ hj)
  · intro w
    simp [good,w₀,w₁,hu]
  · intro i x x' h
    funext v
    have e (w : State n) : (∀ j ∈ G i, x j = w j) = (∀ j ∈ G i, x' j = w j) :=
      propext (forall₂_congr fun j hj => by rw [h j hj])
    unfold good
    rw [e, show (∀ j ∈ G i, x j = 1) = (∀ j ∈ G i, x' j = 1) from e w₁]

private theorem muted_leaf (hG : Acyclic G) (ht : t ∉ A) (hab : Disjoint A B)
    (ah : a ∈ H) (mu : Muted G H A B t a) :
    ∀ i ∈ H, a ∉ G i := by
  classical
  intro i hi e
  obtain ⟨r,h⟩ := hG
  have ne : i ≠ a := (ne_of_apply_ne r (ne_of_lt (h i a e))).symm
  let M : Model G (fun _ => Fin 2) := {
    cpt := fun _ _ _ => 1/2
    local_ := by intros; rfl
    pos := by intros; norm_num
    norm := by intros; norm_num
  }
  let K (j : Fin n) (w : Vec n 2) : ℝ :=
    if j ∈ ({a,i} : Finset (Fin n)) then if w a = 0 then 1 else -1 else 1
  have loc (j z w) (hj : ∀ k ∈ insert j (G j), z k = w k) : K j z = K j w := by
    by_cases hh : j ∈ ({a,i} : Finset (Fin n))
    · have ha : a ∈ insert j (G j) := by
        simp only [mem_insert,mem_singleton] at hh
        rcases hh with rfl|rfl
        · simp
        exact mem_insert_of_mem e
      simp only [K,hj _ ha]
    simp only [K,ite_eq_right hh]
  let P : Test G := ⟨2,M,fun _ => 0,K,loc,by intros; unfold K; split_ifs <;> norm_num⟩
  have cen : Center P a := by
    intro z
    change (∑ v : Fin 2, (1/2 : ℝ) * K a (Function.update z a v)) = 0
    norm_num [Fin.sum_univ_two,K]
  have val (w) : ∏ j ∈ H, K j w = 1 := by
    rw [← mul_prod_erase H _ ah, ← mul_prod_erase (H.erase a) _ (mem_erase.mpr ⟨ne,hi⟩)]
    have p : ∏ j ∈ (H.erase a).erase i, K j w = 1 := by
      apply prod_eq_one
      intro j hj
      simp only [mem_erase] at hj
      simp [K,hj.1,hj.2.1]
    rw [p]; simp [K]; split <;> norm_num
  have div (z : Vec n 2) : marg M.joint A z / marg M.joint A z = 1 :=
    div_self (positive_margin M A z).ne'
  have h0 := mu P cen
  simp only [lhsV,P,val,mul_one,div,weight_sum _ (joint_pos M) ht hab] at h0
  exact one_ne_zero h0

private theorem muted_structure (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (hf : ¬ C.HoldsSets G R) :
    ∃ a ∈ R 2, Stable G (R 2) (R 3) t a ∧ ¬ Linked G t (R 3) a ∧
      (∀ i ∈ R 2, Reach (under G {t}) a i → a = i) ∧
      (∀ j, a ∈ G j → ¬ Reach (under G (R 2)) j y) := by
  obtain ⟨_,ta,_,_,_,ab⟩ := apart hr
  obtain ⟨N,_,cov,cl⟩ := outcome_network hr red (causal_outcome_separation hG hr hv)
  obtain ⟨a,ha,mu⟩ := must_mute hG hr hv red hf N cov
  obtain ⟨ah,ha⟩ := mem_inter.mp ha
  have st := muted_stable hG ta ab cov ah ha mu
  refine ⟨a,ha,st,muted_unlinked hG hr ah ha mu,fun _ hi => stable_sink hG ta ab ha st hi,?_⟩
  intro j e p
  apply muted_leaf hG ta ab ah mu j _ e
  exact Relation.ReflTransGen.head_induction_on p N.start fun he _ ih =>
    (N.edge _ (cl _ ih _ (mem_sdiff.mp he).1 (mem_sdiff.mp he).2)).1


private theorem multi_contact {a : Fin n} {X : Finset (Fin n)} (ha : a ∈ A) (hv : Disjoint X A)
    (sink : ∀ c ∈ ancestors G (X ∪ A), a ∉ G c)
    (h : ¬ DSep G X {a} (A \ {a})) :
    ∃ u, u ∉ A ∧ u ∈ ancestors G A ∧ u ∈ ancestors (under G A) X ∧
      ∀ P, ClosedOn G A P → (∀ k ∈ G a, k ∉ A → P k) → P u := by
  classical
  let W (i : Fin n) := ∀ P, ClosedOn G A P → (∀ k ∈ G a, k ∉ A → P k) → P i
  let P (i : Fin n) := i = a ∨ (i ∈ ancestors G A ∧ W i)
  by_contra hn
  have neg (i) (ia : i ∉ A) (p : i ∈ ancestors (under G A) X) : ¬ P i := by
    rintro (rfl|⟨hi,hw⟩)
    · exact ia ha
    exact hn ⟨i,ia,hi,p,hw⟩
  have hu : {a} ∪ X ∪ (A \ {a}) = X ∪ A := by
    rw [union_comm {a},union_assoc,← insert_eq,← erase_eq,insert_erase ha]
  apply h
  apply DSep.symm
  refine sep_coloring P (fun _ hi => Or.inl (mem_singleton.mp hi)) ?_ ?_
  · intro i hi
    exact neg _ (disjoint_left.mp hv hi) (seed_mem_ancestors _ _ hi)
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
  · have hp : c ∈ ancestors (under G A) X := by
      obtain ⟨z,hz,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      rcases mem_union.mp hz with hz | hz
      · exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨z,hz,(reach_cut_last p).resolve_right hl⟩
      · exact (hl ((mem_ancestors_iff_reaches _ _ _).mpr ⟨z,hz,p⟩)).elim
    have no (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A) : ¬ P k := by
      apply neg k nk
      rcases mem_insert.mp hk with rfl | hk
      · exact hp
      · exact ancestors_parent_closed _ _ hp (mem_sdiff.mpr ⟨hk,nk⟩)
    exact iff_of_false (no _ hi ni) (no _ hj nj)


private theorem linked_all (_ht : t ∉ B)
    (h : ∀ b ∈ B, ∃ p ∈ G b, p ∉ B ∧ Linked G t B p) :
    ∀ i ∈ ancestors G (insert t B), i ∉ B → Linked G t B i := by
  let X := insert t B
  have all : ∀ i ∈ ancestors G X, i ∈ ancestors G X ∧ (i ∉ B → Linked G t B i) := by
    apply back_prop
    · intro i hi
      refine ⟨seed_mem_ancestors _ _ hi,fun ni => ?_⟩
      obtain rfl := (mem_insert.mp hi).resolve_right ni
      exact link_self _ _ _
    intro c hc i e
    refine ⟨ancestors_parent_closed _ _ hc.1 e,fun ni => ?_⟩
    by_cases cb : c ∈ B
    · obtain ⟨p,hp,pb,l⟩ := h c cb
      exact link_step hc.1 (mem_insert_of_mem hp) pb (mem_insert_of_mem e) ni l
    exact link_step hc.1 (mem_insert_self _ _) cb (mem_insert_of_mem e) ni (hc.2 cb)
  exact fun i hi => (all i hi).2

private theorem bridge_between {p u : Fin n} (ha : a ∈ A)
    (hp : ∀ P, ClosedOn G A P → (∀ k ∈ G a, k ∉ A → P k) → P p)
    (hu : ∀ P, ClosedOn G A P → (∀ k ∈ G a, k ∉ A → P k) → P u) :
    ∀ P, P p → ClosedOn G A P → P u := by
  intro P h hc
  apply hu P hc
  intro k hk ka
  by_contra hn
  apply hp (fun j => ¬ P j) (fun c h i hi ni j hj nj => not_congr (hc c h i hi ni j hj nj)) _ h
  exact fun j hj ja hh => hn ((hc a (seed_mem_ancestors _ _ ha) j
    (mem_insert_of_mem hj) ja k (mem_insert_of_mem hk) ka).mp hh)

private theorem muted_bridge (hG : Acyclic G) (hr : Binding R t y)
    (red : Reduced G t y (R 2) (R 3))
    (ha : a ∈ R 2)
    (hX : a ∉ ancestors G (insert t (R 3)))
    (hs : ∀ i ∈ R 2, Reach (under G {t}) a i → a = i)
    (leaf : ∀ j, a ∈ G j → ¬ Reach (under G (R 2)) j y) :
    ∃ p u, p ∈ ancestors G (R 2) ∧ p ∈ ancestors (under G (R 2)) (insert t (R 3)) ∧
      Reach (under G (R 2)) u y ∧
      ∀ P, P p → ClosedOn G (R 2) P → P u := by
  obtain ⟨_,ta,_,ya,_,ab⟩ := apart hr
  have nt : ¬ Reach G a t := fun h =>
    hX ((mem_ancestors_iff_reaches _ _ _).mpr ⟨t,mem_insert_self _ _,h⟩)
  have sink (i) (hi : i ∈ R 2) (p : Reach G a i) : a = i := by
    apply hs i hi
    apply reach_under_of_no_through _ p
    rintro j hj ⟨e,_⟩
    exact nt (mem_singleton.mp hj ▸ e)
  have ay : ¬ Reach G a y := by
    intro p
    rcases p.cases_head with rfl|⟨j,hj,q⟩
    · exact ya ha
    apply leaf _ hj
    apply reach_under_of_no_through _ q
    rintro i hi ⟨r,_⟩
    obtain rfl := sink _ hi (r.head hj)
    obtain ⟨rank,h⟩ := hG
    exact (not_lt_of_ge (reach_rank h r)) (h j _ hj)
  have away : ∀ c ∈ ancestors G (insert t (R 3) ∪ R 2), a ∉ G c := by
    intro c hc he
    obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    rcases mem_union.mp hi with h|h
    · exact hX ((mem_ancestors_iff_reaches _ _ _).mpr ⟨i,h,p.head he⟩)
    obtain rfl := sink _ h (p.head he)
    obtain ⟨r,e⟩ := hG
    exact (not_lt_of_ge (reach_rank e p)) (e c _ he)
  obtain ⟨u,_,_,uy,uc⟩ := sink_contact ha ya (sink_away ha hG ay sink) (red.1 _ ha).1
  obtain ⟨p,_,pa,px,pc⟩ := multi_contact ha (disjoint_insert_left.mpr ⟨ta,ab.symm⟩)
    away (fun h => (red.1 _ ha).2 h.symm)
  exact ⟨p,u,pa,px,uy,bridge_between ha pc uc⟩

private theorem residual_B (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (hf : ¬ C.HoldsSets G R) :
    ∃ b ∈ R 3, b ∈ ancestors G (R 2) ∨
      ((∃ c ∈ ancestors G (insert t (R 3)), b ∈ G c) ∧
       ¬ ∃ p ∈ G b, p ∉ R 3 ∧ Linked G t (R 3) p) := by
  classical
  obtain ⟨a,ha,_,nl,sink,leaf⟩ := muted_structure hG hr hv red hf
  obtain ⟨_,_,tb,_,_,ab⟩ := apart hr
  by_contra hn
  have bfree (i) (hi : i ∈ ancestors G (R 2)) : i ∉ R 3 :=
    fun h => hn ⟨i,h,Or.inl hi⟩
  have all (b) (hb : b ∈ R 3) : ∃ p ∈ G b, p ∉ R 3 ∧ Linked G t (R 3) p := by
    by_cases out : ∃ c ∈ ancestors G (insert t (R 3)), b ∈ G c
    · exact by_contra fun h => hn ⟨b,hb,Or.inr ⟨out,h⟩⟩
    exact sink_parent hb tb (fun c hc h => out ⟨c,hc,h⟩) (red.2 b hb).1
  have nx : a ∉ ancestors G (insert t (R 3)) :=
    fun h => nl (linked_all tb all _ h (disjoint_left.mp ab ha))
  obtain ⟨p,u,pa,px,uy,path⟩ := muted_bridge hG hr red ha nx sink leaf
  have lp : Linked G t (R 3) p := by
    obtain ⟨i,hi,e⟩ := (mem_ancestors_iff_reaches _ _ _).mp px
    exact linked_all tb all _ ((mem_ancestors_iff_reaches _ _ _).mpr
      ⟨i,hi,reach_mono (sub_under _ _) e⟩) (bfree p pa)
  apply no_linked_bridge hG hr hv lp px _ uy path
  obtain ⟨i,hi,e⟩ := (mem_ancestors_iff_reaches _ _ _).mp pa
  refine (mem_ancestors_iff_reaches _ _ _).mpr ⟨i,hi,reach_under_of_no_through _ e ?_⟩
  rintro b hb ⟨_,q⟩
  exact bfree b ((mem_ancestors_iff_reaches _ _ _).mpr ⟨i,hi,q⟩) hb


-- A hereditary condition on the B role. A member that has children in
-- the ancestors of T and B must be reachable from T without passing B.
def DownstreamB (G : Graph (Fin n)) (A B : Finset (Fin n)) (t : Fin n) : Prop :=
  ∀ b ∈ B, b ∉ ancestors G A ∧
    ((∀ c ∈ ancestors G (insert t B), b ∉ G c) ∨ Reach (under G B) t b)

private theorem down_link {b : Fin n} (hb : b ∈ B) (ht : t ∉ B)
    (path : Reach (under G B) t b) : ∃ p ∈ G b, p ∉ B ∧ Linked G t B p := by
  have walk {j} (p : Reach (under G B) t j) :
      j ∈ ancestors G (insert t B) → j ∉ B → Linked G t B j := by
    induction p with
    | refl => exact fun _ _ => link_self _ _ _
    | @tail i j _ e ih =>
      obtain ⟨e,ib⟩ := mem_sdiff.mp e
      intro h nb
      exact link_step h (mem_insert_of_mem e) ib (mem_insert_self _ _) nb
        (ih (ancestors_parent_closed _ _ h e) ib)
  rcases path.cases_tail with rfl|⟨p,q,e⟩
  · exact (ht hb).elim
  obtain ⟨ep,nb⟩ := mem_sdiff.mp e
  exact ⟨p,ep,nb,walk q (ancestors_parent_closed _ _
    (seed_mem_ancestors _ _ (mem_insert_of_mem hb)) ep) nb⟩

theorem necessary_downstreamB (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (h : DownstreamB G (R 2) (R 3) t) :
    Crit.Pruned C D G R := by
  apply prune_with hG (fun A B => DownstreamB G A B t) _ _ hr hv h
  · intro A B A' B' sa sb h b hb
    obtain ⟨nb,k⟩ := h b (sb hb)
    refine ⟨fun h => nb ?_,?_⟩
    · obtain ⟨i,hi,e⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
      exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨i,sa hi,e⟩
    rcases k with k|k
    · left
      intro c hc e
      apply k c _ e
      obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨i,insert_subset_insert _ sb hi,p⟩
    exact Or.inr (reach_mono (fun _ _ he => mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,
      fun hh => (mem_sdiff.mp he).2 (sb hh)⟩) k)
  intro S hs val red h
  by_contra hf
  obtain ⟨b,hb,k⟩ := residual_B hG hs val red hf
  obtain ⟨nb,alt⟩ := h b hb
  obtain ⟨⟨c,hc,e⟩,bad⟩ := k.resolve_left nb
  exact bad (down_link hb (apart hs).2.2.1 (alt.resolve_left fun hh => hh c hc e))

-- In particular B may be any set of sinks, with no restriction on A.
theorem necessary_sinkB (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (h : ∀ b ∈ R 3, ∀ c ∈ ancestors G (insert t (R 2 ∪ R 3)), b ∉ G c) :
    Crit.Pruned C D G R := by
  apply necessary_downstreamB hG hr hv
  intro b hb
  refine ⟨?_,Or.inl ?_⟩
  · intro hu
    obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hu
    rcases p.cases_head with rfl|⟨c,e,q⟩
    · exact disjoint_left.mp (apart hr).2.2.2.2.2 hi hb
    exact h b hb c ((mem_ancestors_iff_reaches _ _ _).mpr
      ⟨i,mem_insert_of_mem (mem_union_left _ hi),q⟩) e
  intro c hc
  obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  exact h b hb c ((mem_ancestors_iff_reaches _ _ _).mpr
    ⟨i,insert_subset_insert _ subset_union_right hi,p⟩)

-- Every remaining obstruction requires a terminal member of A that
-- obeys the truncation identity for all models of the graph.
theorem necessary_of_stable
    (rest : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Reduced G t y (R 2) (R 3) →
      1 < (R 2).card →
      (t ∈ ancestors G {y} → DSep G {y} {t} (R 2)) →
      (∃ v ∈ R 2, Exposed G t y (R 3) v) →
      (∃ b ∈ R 3, b ∈ ancestors G (R 2) ∨
        ((∃ c ∈ ancestors G (insert t (R 3)), b ∈ G c) ∧
         ¬ ∃ p ∈ G b, p ∉ R 3 ∧ Linked G t (R 3) p)) →
      ∀ a ∈ R 2, Stable G (R 2) (R 3) t a → ¬ Linked G t (R 3) a →
      (∀ i ∈ R 2, Reach (under G {t}) a i → a = i) →
      (∀ j, a ∈ G j → ¬ Reach (under G (R 2)) j y) →
      (a ∈ ancestors G (insert t (R 3)) ∨
        ∃ p u, p ∈ ancestors G (R 2) ∧ p ∈ ancestors (under G (R 2)) (insert t (R 3)) ∧
          Reach (under G (R 2)) u y ∧
          ∀ P, P p → ClosedOn G (R 2) P → P u) →
      C.HoldsSets G R) : Formula.SetNecessary F (C.pruned D) := by
  apply necessary_of_remaining
  intro n G hG R t y hr hv red _ hc hs v hv' he _
  by_contra hf
  obtain ⟨a,ha,s,nl,sink,leaf⟩ := muted_structure hG hr hv red hf
  exact hf (rest n G hG R t y hr hv red hc hs ⟨v,hv',he⟩ (residual_B hG hr hv red hf)
    a ha s nl sink leaf (or_iff_not_imp_left.mpr fun nx =>
      muted_bridge hG hr red ha nx sink leaf))


-- Polynomial inequalities which can be witnessed separately can also
-- be witnessed simultaneously, including by strictly positive tables.
private def Normal (G : Graph (Fin n)) (P : Tables n m) : Prop :=
  LocalTables G P ∧ (∀ i z v, 0 ≤ P i z v) ∧ ∀ i z, ∑ v, P i z v = 1

private noncomputable def segment (P Q : Tables n m) (s : ℝ) : Tables n m :=
  fun i z v => (1-s) * P i z v + s * Q i z v

private def Algebraic (f : Tables n m → ℝ) :=
  ∀ P Q, Pol (fun s => f (segment P Q s))

private theorem alg_margin (S : Finset (Fin n)) (x : Vec n m) :
    Algebraic (fun P => marg (law P) S x) := by
  intro P Q
  apply pol_sum _ (fun w s => law (segment P Q s) w)
  intro w
  apply pol_prod _ (fun i s => segment P Q s i w (w i))
  intro i
  refine ⟨1,fun _ => ⟨_,deg_const 0 (Q i w (w i) - P i w (w i)),?_⟩⟩
  intro s; unfold segment; ring

private theorem alg_mul {f g : Tables n m → ℝ} (hf : Algebraic f) (hg : Algebraic g) :
    Algebraic (fun P => f P * g P) :=
  fun _ _ => pol_mul (hf _ _) (hg _ _)

private theorem alg_sub {f g : Tables n m → ℝ} (hf : Algebraic f) (hg : Algebraic g) :
    Algebraic (fun P => f P - g P) := by
  intro P Q
  simpa only [neg_one_mul,sub_eq_add_neg] using
    pol_add (hf P Q) (pol_mul (show Pol (fun _ => -1) from ⟨0,deg_const 0 _⟩) (hg P Q))

private theorem pol_zero {f : ℝ → ℝ} (h : Pol f)
    (zero : ∀ x, 0 < x → x < 1 → f x = 0) : ∀ x, f x = 0 := by
  obtain ⟨k,h⟩ := h
  exact fun x => congrFun (deg_eq h (deg_const k 0) zero_lt_one zero) x

private theorem pol_cancel {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g)
    (h : ∀ x, f x * g x = 0) (h₀ : f 0 ≠ 0) : ∀ x, g x = 0 := by
  obtain ⟨k,hk⟩ := hg
  suffices aux : ∀ (k : ℕ) (g : ℝ → ℝ), Degree k g →
      (∀ x, f x * g x = 0) → ∀ x, g x = 0 from aux k g hk h
  intro l
  induction l with
  | zero =>
    intro g d z x
    rw [d x 0]
    exact (mul_eq_zero.mp (z 0)).resolve_left h₀
  | succ l ih =>
    intro g d z x
    obtain ⟨p,hp,e⟩ := d 0
    have gz := (mul_eq_zero.mp (z 0)).resolve_left h₀
    have eq (y) : g y = y * p y := by simpa [gz] using e y
    have pp : ∀ y, f y * p y = 0 := by
      apply pol_zero (pol_mul hf ⟨l,hp⟩)
      intro y hy _
      apply mul_left_cancel₀ hy.ne'
      rw [mul_left_comm,← eq,z,mul_zero]
    rw [eq, ih p hp pp, mul_zero]

private theorem algebraic_exists (hm : 0 < m) {ι : Type} (S : Finset ι)
    (f : ι → Tables n m → ℝ) (hf : ∀ i, Algebraic (f i))
    (wit : ∀ i ∈ S, ∃ P, Normal G P ∧ f i P ≠ 0) :
    ∃ M : Model G (fun _ => Fin m), ∀ i ∈ S, f i M.cpt ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    let M : Model G (fun _ => Fin m) := {
      cpt := fun _ _ _ => 1 / m
      local_ := by intros; rfl
      pos := by intros; exact one_div_pos.mpr hp
      norm := by intros; simp [hp.ne']
    }
    exact ⟨M,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨M,ok⟩ := ih (fun j hj => wit j (mem_insert_of_mem hj))
    obtain ⟨Q,⟨lq,pq,nq⟩,nzQ⟩ := wit i (mem_insert_self _ _)
    let F (s : ℝ) := ∏ j ∈ S, f j (segment M.cpt Q s)
    let g (s : ℝ) := f i (segment M.cpt Q s)
    have pf : Pol F := pol_prod _ _ (fun j => hf j M.cpt Q)
    have pg : Pol g := hf _ M.cpt Q
    have nz : F 0 ≠ 0 := by
      have e : segment M.cpt Q 0 = M.cpt := by funext i w v; simp [segment]
      unfold F; rw [e]
      exact prod_ne_zero_iff.mpr ok
    have ng : g 1 ≠ 0 := by
      have e : segment M.cpt Q 1 = Q := by funext i w v; simp [segment]
      unfold g; rw [e]; exact nzQ
    by_contra h
    apply ng
    refine pol_cancel pf pg (pol_zero (pol_mul pf pg) ?_) nz 1
    intro s hs he
    let W : Model G (fun _ => Fin m) := {
      cpt := segment M.cpt Q s
      local_ := by intro i w z e; funext v; simp only [segment,M.local_ i w z e,lq i w z e]
      pos := fun j w v => add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr he) (M.pos _ _ _)) (mul_nonneg hs.le (pq _ _ _))
      norm := by
        intro j w
        simp only [segment,sum_add_distrib,← mul_sum,M.norm,nq]
        ring
    }
    by_contra hn
    apply h
    refine ⟨W,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact right_ne_zero_of_mul hn
    exact prod_ne_zero_iff.mp (show F s ≠ 0 from left_ne_zero_of_mul hn) _ hj


private theorem colored_support {X Y Z : Finset (Fin n)} (yz : Disjoint Y Z) (h : ¬ DSep G X Y Z)
    (x u d : Vec n m) (dv : ∀ i, d i ≠ x i ∧ d i ≠ u i)
    (dif : ∀ i ∉ Z, x i ≠ u i) :
    ∃ P : Tables n m, Normal G P ∧
      0 < law P x ∧ 0 < law P u ∧
      ∀ w, (∀ i ∈ X, w i = x i) → (∀ i ∈ Y, w i = u i) →
        (∀ i ∈ Z, w i = x i ∨ w i = u i) →
        marg (law P) (X ∪ Y ∪ Z) w = 0 := by
  classical
  let ok (i : Fin n) (w : Vec n m) (v : Fin m) :=
    v = d i ∨ (v = x i ∧ ∀ j ∈ G i, w j = x j) ∨
      (v = u i ∧ ∀ j ∈ G i, w j = u j)
  let f (i w v) : ℝ := if ok i w v then 1 else 0
  let c (i w) := ∑ v, f i w v
  let P : Tables n m := fun i w v => f i w v / c i w
  have nn (i w v) : 0 ≤ f i w v := by unfold f; split <;> simp
  have cp (i w) : 0 < c i w := by
    apply lt_of_lt_of_le _ (single_le_sum (f := f i w) (fun _ _ => nn _ _ _) (mem_univ (d i)))
    simp [f,ok]
  have norm : Normal G P := by
    refine ⟨?_,fun i w v => div_nonneg (nn _ _ _) (cp _ _).le,?_⟩
    · intro i w z he
      have e : f i w = f i z := by
        funext v
        have eq (s : Vec n m) : (∀ j ∈ G i, w j = s j) ↔ (∀ j ∈ G i, z j = s j) :=
          forall₂_congr fun j hj => by rw [he j hj]
        simp only [f,ok,eq]
      funext v
      simp only [P,c,e]
    · intro i z
      simp only [P,← sum_div]
      exact div_self (cp _ _).ne'
  have pos (w) (h : ∀ i, ok i w (w i)) : 0 < law P w :=
    prod_pos fun i _ => div_pos (by simp [f,h]) (cp _ _)
  refine ⟨P,norm,pos x (fun i => Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)),
    pos u (fun i => Or.inr (Or.inr ⟨rfl,fun _ _ => rfl⟩)),?_⟩
  intro w hx hy hz
  rw [marg_eq_agree]
  refine sum_eq_zero fun v hv => ?_
  have vw := mem_agree.mp hv
  have xx (i) (hi : i ∈ X) := (vw i (mem_union_left _ (mem_union_left _ hi))).trans (hx i hi)
  have yy (i) (hi : i ∈ Y) := (vw i (mem_union_left _ (mem_union_right _ hi))).trans (hy i hi)
  by_contra hn
  have fits (i) : ok i v (v i) := by
    by_contra he
    exact hn (prod_eq_zero (mem_univ i) (by simp [P,f,he]))
  have nd : ∀ i ∈ ancestors G (X ∪ Y ∪ Z), v i ≠ d i := by
    apply back_prop
    · intro i hi
      rcases mem_union.mp hi with h|h
      · rcases mem_union.mp h with h|h
        · rw [xx i h]; exact (dv i).1.symm
        rw [yy i h]; exact (dv i).2.symm
      rw [vw i (mem_union_right _ h)]
      exact (hz i h).elim (fun e => e.symm ▸ (dv i).1.symm) (fun e => e.symm ▸ (dv i).2.symm)
    intro i hi j hj
    rcases (fits i).resolve_left hi with h|h
    · rw [h.2 _ hj]; exact (dv j).1.symm
    rw [h.2 _ hj]; exact (dv j).2.symm
  apply h
  apply sep_coloring (fun i => i ∈ X ∨ (i ∉ Z ∧ v i = x i))
  · exact fun i hi => Or.inl hi
  · intro i hi
    rintro (hx|⟨nz,e⟩)
    · exact dif i (disjoint_left.mp yz hi) ((xx i hx).symm.trans (yy i hi))
    exact dif i nz (e.symm.trans (yy i hi))
  intro c hc i hi ni j hj nj
  have step (k) (_hk : k ∈ insert c (G c)) (nk : k ∉ Z) :
      (k ∈ X ∨ (k ∉ Z ∧ v k = x k)) ↔ v k = x k :=
    ⟨fun e => e.elim (xx k) And.right,fun e => Or.inr ⟨nk,e⟩⟩
  rw [step i hi ni,step j hj nj]
  have all (s : Vec n m) (h : v c = s c ∧ ∀ j ∈ G c, v j = s j) :
      ∀ k ∈ insert c (G c), v k = s k := by
    intro k hk
    rcases mem_insert.mp hk with rfl|e
    · exact h.1
    exact h.2 k e
  rcases (fits c).resolve_left (nd _ hc) with h|h
  · exact iff_of_true (all _ h _ hi) (all _ h _ hj)
  rw [all _ h _ hi,all _ h _ hj]
  exact iff_of_false (dif i ni).symm (dif j nj).symm


private theorem alg_force (hm : 0 < m) {ι : Type} (S : Finset ι)
    (f : ι → Tables n m → ℝ) (hf : ∀ i, Algebraic (f i))
    (wit : ∀ i ∈ S, ∃ P, Normal G P ∧ f i P ≠ 0)
    (g : Tables n m → ℝ) (hg : Algebraic g)
    (h : ∀ M : Model G (fun _ => Fin m), (∀ i ∈ S, f i M.cpt ≠ 0) → g M.cpt = 0)
    (P : Tables n m) (pn : Normal G P) : g P = 0 := by
  classical
  by_contra hn
  let F : Option ι → Tables n m → ℝ := fun i => i.elim g f
  obtain ⟨M,e⟩ := algebraic_exists (G := G) hm (insert none (S.image some)) F
    (by intro i; cases i; exact hg; exact hf _) (by
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact ⟨P,pn,hn⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact wit j hj)
  exact e none (mem_insert_self _ _) (h M fun i hi => e (some i)
    (mem_insert_of_mem (mem_image_of_mem _ hi)))

private theorem normal_law {P : Tables n m} (hn : Normal G P)
    {x : Vec n m} (hx : 0 < law P x) (S : Finset (Fin n)) :
    0 < marg (law P) S x :=
  marg_pos (fun w => prod_nonneg fun i _ => hn.2.1 i w _) S hx

private theorem distinct_color (hm : 3 ≤ m) (x y : Fin m) :
    ∃ d : Fin m, d ≠ x ∧ d ≠ y := by
  by_contra hn
  have su : univ ⊆ ({x,y} : Finset (Fin m)) := by
    intro d _
    by_cases h : d = x
    · simp [h]
    exact mem_insert_of_mem (mem_singleton.mpr (by_contra fun e => hn ⟨d,h,e⟩))
  have h := (card_le_card su).trans (card_insert_le x {y})
  simp only [card_univ,Fintype.card_fin,card_singleton] at h
  omega

private noncomputable def distinctB (B : Finset (Fin n)) (t : Fin n) (x z : Vec n m)
    (P : Tables n m) :=
  marg (law P) (insert t B) x * marg (law P) B z -
  marg (law P) (insert t B) z * marg (law P) B x

private theorem distinguish_B (hm : 3 ≤ m) (nt : t ∉ B)
    (red : ∀ i ∈ B, ¬ DSep G {t} {i} (B \ {i}))
    (x z : Vec n m) (hz : z ∈ (off B x).erase x) :
    ∃ P : Tables n m, Normal G P ∧ distinctB B t x z P ≠ 0 := by
  classical
  obtain ⟨ne,hz⟩ := mem_erase.mp hz
  simp only [off,mem_filter,mem_univ,true_and] at hz
  obtain ⟨i,hi,ei⟩ : ∃ i ∈ B, x i ≠ z i := by
    by_contra hn
    apply ne
    funext i
    by_cases h : i ∈ B
    · exact Eq.symm (by_contra fun e => hn ⟨i,h,e⟩)
    exact hz i h
  let u : Vec n m := fun j => if j ∈ B then z j else
    (distinct_color hm (x j) (x j)).choose
  let d : Vec n m := fun j => (distinct_color hm (x j) (u j)).choose
  have hu (j) (hj : j ∈ B) : u j = z j := ite_eq_left hj
  have dif (j) (hj : j ∉ B \ {i}) : x j ≠ u j := by
    by_cases h : j ∈ B
    · have e : j = i := by_contra fun e => hj (mem_sdiff.mpr ⟨h, by simp [e]⟩)
      subst j; rw [hu _ hi]; exact ei
    unfold u; rw [ite_eq_right h]
    exact (distinct_color hm _ _).choose_spec.1.symm
  obtain ⟨P,pn,px,pu,zero⟩ := colored_support (by simp : Disjoint ({i} : Finset _) (B \ {i}))
    (red i hi) x u d (fun _ => (distinct_color hm _ _).choose_spec) dif
  have h := zero z (by simpa using hz _ nt) (by simpa using (hu i hi).symm)
    (fun j hj => Or.inr (hu _ (mem_sdiff.mp hj).1).symm)
  rw [union_assoc,singleton_union i,← erase_eq,insert_erase hi, singleton_union] at h
  refine ⟨P,pn,?_⟩
  rw [distinctB,h,zero_mul,sub_zero,marg_congr (law P) B (z := z) (z' := u)
    (fun j hj => (hu _ hj).symm)]
  exact (mul_pos (normal_law pn px _) (normal_law pn pu _)).ne'


private theorem single_pole {ι : Type} [DecidableEq ι] (S : Finset ι)
    (f g : ι → ℝ → ℝ) (hf : ∀ i, Pol (f i)) (hg : ∀ i, Pol (g i))
    (hn : ∀ i ∈ S, ∀ z, 0 < z → z < 1 → g i z ≠ 0)
    (h : ∀ z, 0 < z → z < 1 → ∑ i ∈ S, f i z / g i z = 0)
    (i : ι) (hi : i ∈ S) (b : ℝ) (hb : g i b = 0)
    (he : ∀ j ∈ S.erase i, g j b ≠ 0) : f i b = 0 := by
  let F (z : ℝ) := ∑ j ∈ S, f j z * ∏ k ∈ S.erase j, g k z
  have hp : Pol F := pol_sum S (fun j x => f j x * ∏ k ∈ S.erase j, g k x)
    (fun j => pol_mul (hf j) (pol_prod _ _ hg))
  have hh : F b = 0 := by
    refine pol_zero hp ?_ b
    intro z hz hz'
    have q := congrArg (· * (∏ j ∈ S, g j z)) (h z hz hz')
    rw [sum_mul,zero_mul] at q
    refine Eq.trans (sum_congr rfl ?_) q
    intro j hj
    rw [← mul_prod_erase _ _ hj, ← mul_assoc, div_mul_cancel₀ _ (hn j hj z hz hz')]
  unfold F at hh
  rw [sum_eq_single_of_mem i hi] at hh
  · exact (mul_eq_zero.mp hh).resolve_right (prod_ne_zero_iff.mpr he)
  intro j _ ne
  rw [prod_eq_zero (mem_erase.mpr ⟨ne.symm,hi⟩) hb,mul_zero]

private theorem marg_no_source (hG : Acyclic G) (M : Model G (fun _ => Fin m))
    (h : a ∉ ancestors G A) (x : Vec n m) :
    marg (M.doJoint {a} x) A x = marg M.joint A x := by
  let K (i : Fin n) (z : Vec n m) (v : Fin m) :=
    if i = a then (if v = x a then (1:ℝ) else 0) else M.cpt i z v
  have hK (i : Fin n) (z z' : Vec n m) (h : ∀ j ∈ G i, z j = z' j) :
      K i z = K i z' := by
    funext v
    simp [K, M.local_ i z z' h]
  have hn (i : Fin n) (z : Vec n m) : ∑ v, K i z v = 1 := by
    by_cases hi : i = a <;> simp [K, hi, M.norm]
  have e : M.doJoint {a} x = fun z => ∏ i, K i z (z i) := by
    funext z
    rw [Model.doJoint, ← erase_eq, ← mul_prod_erase _ _ (mem_univ a)]
    have hp : ∏ i ∈ univ.erase a, K i z (z i) = ∏ i ∈ univ.erase a, M.cpt i z (z i) :=
      prod_congr rfl (fun i hi => ite_eq_right (ne_of_mem_erase hi))
    simp only [hp,K,ite_eq_left rfl,mem_singleton,forall_eq]
    split_ifs <;> simp
  have hc : ∀ i ∈ ancestors G A, G i ⊆ ancestors G A :=
    fun _ hi _ hj => ancestors_parent_closed _ _ hi hj
  have sub := seed_mem_ancestors G A
  unfold Model.joint
  rw [e, ancestral hG K hK hn hc _ sub, ancestral hG M.cpt M.local_ M.norm hc _ sub]
  exact sum_congr rfl (fun z _ => prod_congr rfl (fun i hi =>
    ite_eq_right (show i ≠ a from fun e => h (e ▸ hi))))

private theorem stable_ratio (hG : Acyclic G) (ht : t ∉ A) (ab : Disjoint A B)
    (ha : a ∈ A) (hs : Stable G A B t a) (ts : ∀ i, t ∉ G i)
    (M : Model G (fun _ => Fin m)) (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i) :
    adjusted M A B t x * marg M.joint A u =
    adjusted M A B t u * marg M.joint A x := by
  have nt : a ∉ ancestors G (A.erase a) := by
    intro h
    obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    apply ne.symm
    apply stable_sink hG ht ab ha hs hj
    exact reach_mono (H := under G {t}) (fun i k hk => mem_sdiff.mpr
      ⟨hk,fun h => ts i (mem_singleton.mp h ▸ hk)⟩) p
  have h (w) : marg (M.doJoint {a} w) A w = marg M.joint (A.erase a) w := by
    rw [← marg_no_source hG M nt]
    rw [marg,sum_filter,marg,sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases eq : z a = w a
    · have c : (∀ j ∈ A,z j = w j) ↔ (∀ j ∈ A.erase a,z j = w j) := by
        exact ⟨fun h j hj => h j (mem_of_mem_erase hj),fun h j hj => by
          by_cases ja : j = a
          · rwa [ja]
          exact h _ (mem_erase.mpr ⟨ja,hj⟩)⟩
      split_ifs <;> first | rfl | tauto
    simp [Model.doJoint,eq]
  have eq := hs m M x u e
  rw [truncRatio,truncRatio,h,h,marg_congr M.joint (A.erase a) (z := u)
    (z' := x) (fun i hi => e i (ne_of_mem_erase hi)),← mul_div_assoc,← mul_div_assoc,
    div_eq_div_iff (positive_margin M _ _).ne' (positive_margin M _ _).ne',
    mul_right_comm,mul_right_comm (adjusted M A B t u)] at eq
  exact mul_right_cancel₀ (positive_margin _ _ _).ne' eq


private theorem shift_t (hG : Acyclic G) (ts : ∀ i, t ∉ G i)
    (M : Model G (fun _ => Fin m)) (s : ℝ) (ps : 0 < s) :
    ∃ W : Model G (fun _ => Fin m), ∀ S : Finset (Fin n), t ∉ S → ∀ z : Vec n m,
      marg W.joint S z = marg M.joint S z ∧
      marg W.joint (insert t S) z =
        (marg M.joint (insert t S) z + s * marg M.joint S z) / (1 + m * s) := by
  classical
  have den : 0 < (1:ℝ) + m * s :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Nat.cast_nonneg _) ps.le)
  let W : Model G (fun _ => Fin m) := {
    cpt := fun i w v => if i = t then (M.cpt i w v + s) / (1 + m*s) else M.cpt i w v
    local_ := by intro i w z e; rw [M.local_ i w z e]
    pos := by
      intro i w v
      split
      · exact div_pos (add_pos (M.pos _ _ _) ps) den
      exact M.pos _ _ _
    norm := by
      intro i z
      by_cases e : i = t
      · simp only [ite_eq_left e,← sum_div,sum_add_distrib,M.norm,sum_const,card_univ,
          Fintype.card_fin,nsmul_eq_mul]
        exact div_self den.ne'
      simp [e,M.norm]
  }
  refine ⟨W,fun S nt z => ?_⟩
  have na : t ∉ ancestors G S := by
    intro h
    obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    exact nt ((reach_from_sink ts p).symm ▸ hi)
  have act : W.doJoint {t} z = M.doJoint {t} z := by
    funext w
    unfold Model.doJoint
    split
    · exact prod_congr rfl fun i hi => ite_eq_right (show i ≠ t by simpa using hi)
    rfl
  constructor
  · rw [← marg_no_source hG W na,act,marg_no_source hG M na]
  have eq : marg (M.doJoint {t} z) (insert t S) z = marg M.joint S z := by
    rw [← marg_no_source hG M na,marg,sum_filter,marg,sum_filter]
    apply sum_congr rfl
    intro w _
    by_cases e : w t = z t <;> simp [Model.doJoint,e]
  rw [← eq,marg,marg,marg,mul_sum,← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro w hw
  have wt : w t = z t := by simp only [mem_filter] at hw; exact hw.2 t (mem_insert_self _ _)
  have step (N : Model G (fun _ => Fin m)) :
      N.joint w = N.cpt t w (w t) * N.doJoint {t} z w := by
    rw [Model.joint, Model.doJoint, ite_eq_left (by simpa using wt),
      ← erase_eq]
    exact (mul_prod_erase _ _ (mem_univ _)).symm
  rw [step W,step M,act]
  simp only [W,ite_true]
  ring

private noncomputable def partialAssoc (A B : Finset (Fin n)) (t : Fin n)
    (x : Vec n m) (P : Tables n m) :=
  marg (law P) (insert t (A ∪ B)) x * marg (law P) B x -
    marg (law P) (A ∪ B) x * marg (law P) (insert t B) x

private theorem assoc_alg (A B : Finset (Fin n)) (t : Fin n) (x : Vec n m) :
    Algebraic (partialAssoc A B t x) :=
  alg_sub (alg_mul (alg_margin _ _) (alg_margin _ _)) (alg_mul (alg_margin _ _) (alg_margin _ _))

private theorem ratio_pole (hG : Acyclic G) (ht : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ A) (hs : Stable G A B t a) (ts : ∀ i, t ∉ G i)
    (M : Model G (fun _ => Fin m)) (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i)
    (dist : ∀ z ∈ (off B x).erase x, distinctB B t x z M.cpt ≠ 0) :
    partialAssoc A B t x M.cpt * marg M.joint A u =
    partialAssoc A B t u M.cpt * marg M.joint A x := by
  classical
  let p := marg M.joint
  let v (z : Vec n m) := Function.update z a (u a)
  let num (z : Vec n m) (s : ℝ) := p (insert t (A ∪ B)) z + s * p (A ∪ B) z
  let d (z : Vec n m) (s : ℝ) := p (insert t B) z + s * p B z
  let f (z : Vec n m) (s : ℝ) :=
    (num z s * p A u - num (v z) s * p A x) * p B z
  have pos (S z) : 0 < p S z := positive_margin M S z
  have hv (z) : (∀ i ∈ insert t B, v z i = z i) := by
    intro i hi
    exact Function.update_of_ne (ne_of_mem_of_not_mem hi (show a ∉ insert t B by
      simp [ne_of_mem_of_not_mem ha ht,disjoint_left.mp ab ha])) _ _
  have vb (z) : p B (v z) = p B z := marg_congr _ _ fun i h => hv z _ (mem_insert_of_mem h)
  have vt (z) : p (insert t B) (v z) = p (insert t B) z := marg_congr _ _ (hv z)
  have vx : v x = u := by
    funext i
    by_cases h : i = a
    · simp [v,h]
    exact (Function.update_of_ne h _ _).trans (e i h).symm
  have h (s) (ps : 0 < s) (_ : s < 1) :
      (∑ z ∈ off B x, f z s / d z s) = 0 := by
    obtain ⟨W,eq⟩ := shift_t hG ts M s ps
    have step (z) :
        cond W.joint A (insert t B) z * cond W.joint B ∅ z = num z s / d z s * p B z := by
      have norm : marg W.joint ∅ z = 1 := by
        rw [marg_empty, ← W.doJoint_empty z,W.sum_doJoint hG]
      have dn : 0 < (1:ℝ) + m * s :=
        add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Nat.cast_nonneg _) ps.le)
      rw [cond,cond,union_empty,norm,div_one,union_insert,(eq B tb z).1,(eq B tb z).2,
        (eq (A ∪ B) (by simp [ht,tb]) z).2,div_div_div_cancel_right₀ dn.ne']
    have q := stable_ratio hG ht ab ha hs ts W x u e
    rw [(eq A ht _).1,(eq A ht _).1] at q
    have tr (g : Vec n m → ℝ) : (∑ z ∈ off B u, g z) = ∑ z ∈ off B x, g (v z) := by
      symm
      apply sum_nbij' v (fun z => Function.update z a (x a))
      · intro z hz
        simp only [off,mem_filter,mem_univ,true_and] at hz ⊢
        intro i hi
        by_cases h : i = a
        · simp [v,h]
        unfold v; rw [Function.update_of_ne h,hz _ hi,e _ h]
      · intro z hz
        simp only [off,mem_filter,mem_univ,true_and] at hz ⊢
        intro i hi
        by_cases h : i = a
        · simp [h]
        rw [Function.update_of_ne h,hz _ hi,e _ h]
      · intro z hz
        simp only [off,mem_filter,mem_univ,true_and] at hz
        simp only [v,Function.update_idem,← hz a (disjoint_left.mp ab ha),Function.update_eq_self]
      · intro z hz
        simp only [off,mem_filter,mem_univ,true_and] at hz
        simp only [v,Function.update_idem,← hz a (disjoint_left.mp ab ha),Function.update_eq_self]
      · intros; rfl
    unfold adjusted at q
    rw [tr] at q
    simp only [step,sum_mul] at q
    refine Eq.trans ?_ (sub_eq_zero.mpr q)
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    simp only [f,d,vb,vt,p]
    ring
  have lin (r w : ℝ) : Pol (fun z => r + z*w) := by
    refine ⟨1,fun _ => ⟨_,deg_const 0 w,?_⟩⟩
    intro z; ring
  let b := -(p (insert t B) x / p B x)
  have bx := (pos B x).ne'
  have db : d x b = 0 := by simp [d,b,neg_mul,div_mul_cancel₀ _ bx]
  have ne (z) (hz : z ∈ (off B x).erase x) : d z b ≠ 0 := by
    intro zero
    apply dist z hz
    change p (insert t B) x * p B z - p (insert t B) z * p B x = 0
    have v := congrArg (· * p B x) zero
    simp only [d,b,add_mul,neg_mul,zero_mul,mul_right_comm (_ / _) _ (p B x),
      div_mul_cancel₀ _ bx] at v
    linarith
  have fp (z) : Pol (f z) := by
    have pf (v) : Pol (fun s => num v s) := lin _ _
    have c (w : ℝ) : Pol (fun _ => w) := ⟨0,deg_const 0 w⟩
    apply pol_mul _ (c _)
    simpa only [sub_eq_add_neg,mul_neg] using
      pol_add (pol_mul (pf z) (c (p A u))) (pol_mul (pf (v z)) (c (-p A x)))
  have zero := single_pole _ f d fp (fun _ => lin _ _)
    (fun z _ s ps _ => (add_pos (pos _ _) (mul_pos ps (pos _ _))).ne') h x
    (by simp [off]) b db ne
  have e1 := vb x
  have e2 := vt x
  rw [vx] at e1 e2
  rw [show f x b = (num x b * p A u - num u b * p A x) * p B x by unfold f; rw [vx]] at zero
  have eq (w) : num w b * p B x =
      p (insert t (A ∪ B)) w * p B x - p (A ∪ B) w * p (insert t B) x := by
    unfold num b
    rw [add_mul,mul_right_comm (-(_ / _)) _ (p B x),neg_mul,div_mul_cancel₀ _ bx]
    ring
  change (p (insert t (A ∪ B)) x * p B x - p (A ∪ B) x * p (insert t B) x) * p A u =
    (p (insert t (A ∪ B)) u * p B u - p (A ∪ B) u * p (insert t B) u) * p A x
  rw [e1,e2,← eq,← eq]
  rw [sub_mul,mul_right_comm (num x b),mul_right_comm (num u b)] at zero
  exact sub_eq_zero.mp zero


private theorem stable_assoc (hG : Acyclic G) (ht : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ A) (hs : Stable G A B t a) (ts : ∀ i, t ∉ G i)
    (red : ∀ i ∈ B, ¬ DSep G {t} {i} (B \ {i}))
    (hm : 3 ≤ m) (Q : Tables n m) (nq : Normal G Q)
    (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i) :
    partialAssoc A B t x Q * marg (law Q) A u =
    partialAssoc A B t u Q * marg (law Q) A x := by
  apply sub_eq_zero.mp
  apply alg_force (by omega : 0 < m) ((off B x).erase x) (fun z => distinctB B t x z)
    _ (distinguish_B hm tb red x) (fun P =>
      partialAssoc A B t x P * marg (law P) A u - partialAssoc A B t u P * marg (law P) A x)
    _ _ Q nq
  · intro z
    exact alg_sub (alg_mul (alg_margin _ _) (alg_margin _ _)) (alg_mul (alg_margin _ _) (alg_margin _ _))
  · exact alg_sub (alg_mul (assoc_alg _ _ _ _) (alg_margin _ _))
      (alg_mul (assoc_alg _ _ _ _) (alg_margin _ _))
  intro M dist
  exact sub_eq_zero.mpr (ratio_pole hG ht tb ab ha hs ts M x u e dist)

private theorem prod_table {k : ℕ} {P : Tables n m} {Q : Tables n k}
    (np : Normal G P) (nq : Normal G Q) :
    ∃ W : Tables n (Fintype.card (Fin m × Fin k)), Normal G W ∧
      ∀ S x z, marg (law W) S (zipV x z) = marg (law P) S x * marg (law Q) S z := by
  let W (i : Fin n) (z : Fin n → Zip m k) (v : Zip m k) :=
    P i (fstV z) ((zipVal m k).symm v).1 * Q i (sndV z) ((zipVal m k).symm v).2
  refine ⟨W,⟨?_,fun _ _ _ => mul_nonneg (np.2.1 _ _ _) (nq.2.1 _ _ _),?_⟩,?_⟩
  · intro i z w e
    funext v
    unfold W
    rw [np.1 i (fstV z) (fstV w) (by intro j hj; simp [fstV,e _ hj]),
      nq.1 i (sndV z) (sndV w) (by intro j hj; simp [sndV,e _ hj])]
  · intro i z
    unfold W
    rw [zipOne,np.2.2,nq.2.2,mul_one]
  intro S x z
  have eq : law W = fun w => law P (fstV w) * law Q (sndV w) := by
    funext w
    simp only [law,W,prod_mul_distrib,fstV,sndV]
  rw [eq,zipSum,fz,sz]

private theorem contrast {X Y Z : Finset (Fin n)}
    (xy : Disjoint X Y) (_xz : Disjoint X Z) (yz : Disjoint Y Z)
    (h : ¬ DSep G X Y Z) :
    ∃ (P : Tables n 4) (w : State n), Normal G P ∧
      0 < marg (law P) (X ∪ Z) w ∧
      0 < marg (law P) (Y ∪ Z) w ∧
      marg (law P) (X ∪ Y ∪ Z) w = 0 := by
  let x : State n := fun _ => 0
  let u : State n := fun i => if i ∈ Z then 0 else 1
  let d : State n := fun _ => 3
  obtain ⟨P,np,px,pu,zero⟩ := colored_support yz h x u d
    (by intro i; simp [x,u,d]; split <;> decide)
    (by intro i ni; simp only [x,u,ite_eq_right ni]; decide)
  let w : State n := fun i => if i ∈ Y then 1 else 0
  have hx (i) (hi : i ∈ X) : w i = x i := ite_eq_right (disjoint_left.mp xy hi)
  have hy (i) (hi : i ∈ Y) : w i = u i := by simp [w,u,hi,disjoint_left.mp yz hi]
  have hz (i) (hi : i ∈ Z) : w i = x i := ite_eq_right (disjoint_right.mp yz hi)
  refine ⟨P,w,np,?_,?_,zero w hx hy (fun _ hi => Or.inl (hz _ hi))⟩
  · rw [marg_congr (law P) _ (z := w) (z' := x)
      (fun i hi => (mem_union.mp hi).elim (hx i) (hz i))]
    exact normal_law np px _
  rw [marg_congr (law P) _ (z := w) (z' := u)
    (fun i hi => (mem_union.mp hi).elim (hy i) (fun h => by simp [w,u,h,disjoint_right.mp yz h]))]
  exact normal_law np pu _

private theorem stable_sep (hG : Acyclic G) (ht : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ A) (hs : Stable G A B t a) (ts : ∀ i, t ∉ G i)
    (red : ∀ i ∈ B, ¬ DSep G {t} {i} (B \ {i}))
    (contact : ¬ DSep G {a} (insert t B) (A \ {a})) : DSep G A {t} B := by
  by_contra h
  obtain ⟨P,w,np,ap,tp,z⟩ := contrast (disjoint_singleton_right.mpr ht) ab
    (disjoint_singleton_left.mpr tb) h
  rw [singleton_union] at tp
  rw [union_comm A,union_assoc,singleton_union] at z
  have da : Disjoint A (insert t B) := disjoint_insert_right.mpr ⟨ht,ab⟩
  let x : State n := fun _ => 0
  let u : State n := fun i => if i ∈ A \ {a} then 0 else 1
  obtain ⟨Q,nq,px,pu,zero⟩ := colored_support (da.symm.mono_right sdiff_subset)
    contact x u (fun _ => 3)
    (by intro i; simp [x,u]; split <;> decide)
    (by intro i ni; simp only [x,u,ite_eq_right ni]; decide)
  let v : State n := Function.update u a (x a)
  have eq (i) (ne : i ≠ a) : v i = u i := Function.update_of_ne ne _ _
  have ax : 0 < marg (law Q) A v := by
    have vu (i) (hi : i ∈ A) : v i = x i := by
      by_cases e : i = a
      · simp [v,e]
      rw [eq i e]
      exact ite_eq_left (mem_sdiff.mpr ⟨hi,by simp [e]⟩)
    rw [marg_congr _ _ vu]
    exact normal_law nq px _
  have no : marg (law Q) (insert t (A ∪ B)) v = 0 := by
    have e : {a} ∪ insert t B ∪ (A \ {a}) = insert t (A ∪ B) := by
      rw [union_comm {a},union_assoc,← insert_eq,← erase_eq,insert_erase ha,insert_union,union_comm B]
    rw [← e]
    apply zero v
    · simp [v]
    · exact fun i hi => eq i (ne_of_mem_of_not_mem hi (disjoint_left.mp da ha))
    · exact fun i hi => Or.inr (eq i (by simpa using (mem_sdiff.mp hi).2))
  have av := stable_assoc hG ht tb ab ha hs ts red (by decide) Q nq u v eq
  have bv : marg (law Q) B v = marg (law Q) B u :=
    marg_congr _ _ fun _ hi => eq _ (ne_of_mem_of_not_mem hi (disjoint_left.mp ab ha))
  have tv : marg (law Q) (insert t B) v = marg (law Q) (insert t B) u :=
    marg_congr _ _ fun _ hi => eq _ (ne_of_mem_of_not_mem hi (disjoint_left.mp da ha))
  obtain ⟨W,nw,ww⟩ := prod_table np nq
  have e := stable_assoc hG ht tb ab ha hs ts red (by norm_num) W nw
    (zipV w u) (zipV w v) (fun i ne => by simp only [zipV,eq i ne])
  have posA : 0 < marg (law P) A w := by
    apply ap.trans_le
    rw [marg_eq_agree,marg_eq_agree]
    exact sum_le_sum_of_subset_of_nonneg (agree_anti subset_union_left _)
      fun z _ _ => prod_nonneg fun i _ => np.2.1 _ _ _
  have factor := mul_pos (mul_pos ap tp)
    (mul_pos posA (normal_law nq pu (insert t B)))
  simp only [partialAssoc,ww,z,tv,zero_mul,zero_sub] at e
  have d : marg (law Q) (A ∪ B) u * marg (law Q) A v =
      marg (law Q) (A ∪ B) v * marg (law Q) A u := by
    apply mul_left_cancel₀ factor.ne'
    linarith only [e]
  simp only [partialAssoc,no,tv,bv,zero_mul] at av
  have nn := mul_pos (mul_pos (normal_law nq pu (insert t (A ∪ B)))
    (normal_law nq pu B)) ax
  linarith only [nn,av,congrArg (· * marg (law Q) (insert t B) u) d]


private theorem cutAnc (G : Graph (Fin n)) (ht : t ∈ A) :
    ancestors (under G {t}) A = ancestors G A := by
  ext i
  rw [mem_ancestors_iff_reaches,mem_ancestors_iff_reaches]
  constructor
  · rintro ⟨j,h,p⟩
    exact ⟨j,h,reach_mono (sub_under _ _) p⟩
  rintro ⟨j,h,p⟩
  have go {j} (p : Reach G i j) : Reach (under G {t}) i j ∨ Reach (under G {t}) i t := by
    induction p with
    | refl => exact Or.inl .refl
    | @tail k j _ e ih =>
      rcases ih with r|r
      · by_cases h : k = t
        · exact Or.inr (h ▸ r)
        exact Or.inl (r.tail (mem_sdiff.mpr ⟨e,by simp [h]⟩))
      exact Or.inr r
  exact (go p).elim (fun r => ⟨j,h,r⟩) (fun r => ⟨t,ht,r⟩)

private theorem cut_contact (hG : Acyclic G) (hr : Binding R t y)
    (red : Reduced G t y (R 2) (R 3))
    (ha : a ∈ R 2)
    (sink : ∀ i ∈ R 2, Reach (under G {t}) a i → a = i)
    (leaf : ∀ j, a ∈ G j → ¬ Reach (under G (R 2)) j y)
    (sep : DSep G {y} {t} (R 2)) :
    ¬ DSep (under G {t}) {a} (insert t (R 3)) (R 2 \ {a}) := by
  classical
  obtain ⟨_,ta,_,ya,_,ab⟩ := apart hr
  let A := R 2
  let X := insert t (R 3)
  let Z := A \ {a}
  let J := under G {t}
  have xt : t ∈ X := mem_insert_self _ _
  have ax : Disjoint X A := disjoint_insert_left.mpr ⟨ta,ab.symm⟩
  have sets : {a} ∪ X ∪ Z = X ∪ A := by
    rw [union_comm {a},union_assoc]
    unfold Z
    rw [← insert_eq,← erase_eq,insert_erase ha]
  intro hd
  obtain ⟨Q,qa,qx,cq⟩ := moral_region J hd
  change ∀ c ∈ ancestors J ({a} ∪ X ∪ Z), _ at cq
  rw [sets,cutAnc G (mem_union_left _ xt)] at cq
  have q0 : Q a := qa a (mem_singleton_self _) (by simp)
  have nt (j) (q : Q j) (nz : j ∉ Z) : j ≠ t :=
    fun e => qx _ (e.symm ▸ xt) nz q
  have outside {j} (p : j ∈ ancestors (under G A) X) : ¬ Q j := by
    have all : ∀ i ∈ ancestors (under G A) X,
        i ∉ A ∧ i ∈ ancestors G (X ∪ A) ∧ ¬ Q i := by
      apply back_prop
      · intro i hi
        have n := disjoint_left.mp ax hi
        exact ⟨n,seed_mem_ancestors _ _ (mem_union_left _ hi),qx _ hi (fun h => n (mem_sdiff.mp h).1)⟩
      intro i hi k e
      obtain ⟨e,nk⟩ := mem_sdiff.mp e
      have nz : k ∉ Z := fun h => nk (mem_sdiff.mp h).1
      refine ⟨nk,ancestors_parent_closed _ _ hi.2.1 e,fun q => hi.2.2 ?_⟩
      exact cq i hi.2.1 k (mem_insert_of_mem (mem_sdiff.mpr ⟨e,by simp [nt k q nz]⟩)) nz
        i (mem_insert_self _ _) (fun h => hi.1 (mem_sdiff.mp h).1) q
    exact (all _ p).2.2
  have step (j) (hj : j ∈ ancestors G (X ∪ A)) (e : a ∈ G j) (nj : j ∉ A) : Q j :=
    cq j hj a (mem_insert_of_mem (mem_sdiff.mpr ⟨e,by simp [ne_of_mem_of_not_mem ha ta]⟩))
      (by simp) j (mem_insert_self _ _) (fun h => nj (mem_sdiff.mp h).1) q0

  have nx : a ∉ ancestors G X := by
    intro h
    rw [← cutAnc G xt] at h
    obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    rcases p.cases_head with rfl | ⟨j,e,r⟩
    · exact disjoint_left.mp ax hi ha
    have cut (k) (hk : k ∈ A) (p : Reach J j k) : False := by
      obtain rfl := sink _ hk (p.head e)
      obtain ⟨rank,h⟩ := hG
      exact (not_lt_of_ge (reach_rank h (reach_mono (sub_under _ _) p))) (h _ _ (mem_sdiff.mp e).1)
    have p' := reach_under_of_no_through A r (fun k hk h => cut k hk h.1)
    have p'' : Reach (under G A) j i := reach_mono
      (fun _ _ e => mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp e).1).1,(mem_sdiff.mp e).2⟩) p'
    apply outside ((mem_ancestors_iff_reaches _ _ _).mpr ⟨i,hi,p''⟩)
    exact step _ ((mem_ancestors_iff_reaches _ _ _).mpr ⟨i,mem_union_left _ hi,
      reach_mono (sub_under _ _) r⟩) (mem_sdiff.mp e).1 (fun hh => cut _ hh .refl)
  have naT : ¬ Reach G a t := fun h =>
    nx ((mem_ancestors_iff_reaches _ _ _).mpr ⟨t,mem_insert_self _ _,h⟩)
  have sink (i) (hi : i ∈ R 2) (p : Reach G a i) : a = i := by
    apply sink i hi
    apply reach_under_of_no_through _ p
    rintro j hj ⟨e,_⟩
    exact naT (mem_singleton.mp hj ▸ e)
  have ay : ¬ Reach G a y := by
    intro p
    rcases p.cases_head with rfl|⟨j,hj,q⟩
    · exact ya ha
    apply leaf _ hj
    apply reach_under_of_no_through _ q
    rintro i hi ⟨r,_⟩
    obtain rfl := sink _ hi (r.head hj)
    obtain ⟨rank,h⟩ := hG
    exact (not_lt_of_ge (reach_rank h r)) (h j _ hj)
  have away : ∀ c ∈ ancestors G (insert t (R 3) ∪ R 2), a ∉ G c := by
    intro c hc he
    obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    rcases mem_union.mp hi with h|h
    · exact nx ((mem_ancestors_iff_reaches _ _ _).mpr ⟨i,h,p.head he⟩)
    obtain rfl := sink _ h (p.head he)
    obtain ⟨r,e⟩ := hG
    exact (not_lt_of_ge (reach_rank e p)) (e c _ he)
  obtain ⟨u,_,_,uy,uc⟩ := sink_contact ha ya (sink_away ha hG ay sink) (red.1 _ ha).1
  obtain ⟨p,_,_,px,pc⟩ := multi_contact ha (disjoint_insert_left.mpr ⟨ta,ab.symm⟩)
    away (fun h => (red.1 _ ha).2 h.symm)
  obtain ⟨P,py,pt,cp⟩ := moral_region G sep
  have sub (U V : Finset (Fin n)) (s : U ⊆ V) : ancestors G U ⊆ ancestors G V := by
    intro i hi
    obtain ⟨j,hj,e⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
    exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨j,s hj,e⟩
  have pc' : ClosedOn G A P := by
    intro c hc i hi ni j hj nj
    have h := sub _ _ (show A ⊆ {y} ∪ {t} ∪ R 2 from subset_union_right) hc
    exact ⟨cp c h i hi ni j hj nj,cp c h j hj nj i hi ni⟩
  have pu : P u := by
    have go {v} (p : Reach (under G A) v y) :
        v ∈ ancestors G ({y} ∪ {t} ∪ R 2) ∧ P v := by
      induction p using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨seed_mem_ancestors _ _ (by simp),py y (mem_singleton_self _) ya⟩
      | @head i j e p ih =>
        obtain ⟨e,ni⟩ := mem_sdiff.mp e
        have nj : j ∉ A := by
          rcases p.cases_head with rfl|⟨k,h,_⟩
          · exact ya
          exact (mem_sdiff.mp h).2
        exact ⟨ancestors_parent_closed _ _ ih.1 e,cp j ih.1 j (mem_insert_self _ _) nj i
          (mem_insert_of_mem e) ni ih.2⟩
    exact (go uy).2
  have pp (k) (hk : k ∈ G a) (ka : k ∉ A) : P k := by
    by_contra hn
    apply uc (fun i => ¬ P i) (fun c h i hi ni j hj nj => not_congr
      (pc' c h i hi ni j hj nj)) _ pu
    exact fun j hj ja hh => hn ((pc' a (seed_mem_ancestors _ _ ha) j
      (mem_insert_of_mem hj) ja k (mem_insert_of_mem hk) ka).mp hh)
  have cl : ClosedOn G A (fun i => P i ∧ Q i) := by
    intro c hc i hi ni j hj nj
    have mv (i j) (hi : i ∈ insert c (G c)) (ni : i ∉ A)
        (hj : j ∈ insert c (G c)) (nj : j ∉ A) (pi : P i ∧ Q i) : P j ∧ Q j := by
      have pj := (pc' _ hc _ hi ni _ hj nj).mp pi.1
      have cut (k) (hk : k ∈ insert c (G c)) (pk : P k) : k ∈ insert c (J c) := by
        rcases mem_insert.mp hk with rfl|hk
        · exact mem_insert_self _ _
        exact mem_insert_of_mem (mem_sdiff.mpr ⟨hk,fun h => pt t (mem_singleton_self _)
          ta (mem_singleton.mp h ▸ pk)⟩)
      exact ⟨pj,cq c (sub A (X ∪ A) subset_union_right hc) i (cut i hi pi.1)
        (fun h => ni (mem_sdiff.mp h).1) j (cut j hj pj)
        (fun h => nj (mem_sdiff.mp h).1) pi.2⟩
    exact ⟨mv _ _ hi ni hj nj,mv _ _ hj nj hi ni⟩
  apply outside px
  refine (pc _ cl ?_).2
  intro k hk ka
  have pk := pp _ hk ka
  have nk : k ≠ t := by
    rintro rfl
    exact pt _ (mem_singleton_self _) ta pk
  exact ⟨pk,cq a (seed_mem_ancestors _ _ (mem_union_right _ ha)) a (mem_insert_self _ _)
    (by simp) k (mem_insert_of_mem (mem_sdiff.mpr ⟨hk,by simp [nk]⟩))
      (fun h => ka (mem_sdiff.mp h).1) q0⟩


private theorem cut_B (hG : Acyclic G) (ht : t ∉ ancestors G B) (tb : t ∉ B)
    {b} (hb : b ∈ B) (dep : ¬ DSep G {t} {b} (B \ {b})) :
    ¬ DSep (under G {t}) {t} {b} (B \ {b}) := by
  intro h
  obtain ⟨P,pt,pb,cl⟩ := moral_region _ h
  have eq : {t} ∪ {b} ∪ (B \ {b}) = insert t B := by
    rw [union_assoc,← insert_eq,← insert_eq,← erase_eq,insert_erase hb]
  rw [eq,cutAnc G (mem_insert_self _ _)] at cl
  apply dep
  refine sep_coloring P (fun i hi => pt _ hi ?_) (fun i hi => pb _ hi ?_) ?_
  · obtain rfl := mem_singleton.mp hi; simp [tb]
  · obtain rfl := mem_singleton.mp hi; simp
  rw [eq]
  intro c hc i hi ni j hj nj
  have cut (k) (hk : k ∈ insert c (G c)) : k ∈ insert c (under G {t} c) := by
    rcases mem_insert.mp hk with rfl|hk
    · exact mem_insert_self _ _
    refine mem_insert_of_mem (mem_sdiff.mpr ⟨hk,?_⟩)
    intro e
    obtain rfl := mem_singleton.mp e
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    rcases mem_insert.mp hv with rfl|hv
    · obtain ⟨rank,hr⟩ := (show Acyclic G from hG)
      exact (not_lt_of_ge (reach_rank hr p)) (hr _ _ hk)
    exact ht ((mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,p.head hk⟩)
  exact ⟨cl c hc i (cut _ hi) ni j (cut _ hj) nj,
    cl c hc j (cut _ hj) nj i (cut _ hi) ni⟩

private theorem cut_separation (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (hf : ¬ C.HoldsSets G R)
    (ht : t ∉ ancestors G (R 3)) (sep : DSep G {y} {t} (R 2)) :
    DSep (under G {t}) (R 2) {t} (R 3) := by
  obtain ⟨a,ha,st,_,sink,leaf⟩ := muted_structure hG hr hv red hf
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  have ac : Acyclic (under G {t}) := by
    obtain ⟨r,h⟩ := hG
    exact ⟨r,fun i j hj => h _ _ (mem_sdiff.mp hj).1⟩
  exact stable_sep ac ta tb ab ha (stable_anti st (sub_under _ _))
    (fun i => by simp [under])
    (fun b hb => cut_B hG ht tb hb (red.2 _ hb).1) (cut_contact hG hr red ha sink leaf sep)

theorem necessary_causal_pre (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ty : t ∈ ancestors G {y}) (ht : t ∉ ancestors G (R 3)) :
    Crit.Pruned C D G R := by
  apply prune_with hG (fun _ B => t ∉ ancestors G B) _ _ hr hv ht
  · intro A B A' B' _ sb h e
    obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp e
    exact h ((mem_ancestors_iff_reaches _ _ _).mpr ⟨i,sb hi,p⟩)
  intro S hs val red h
  by_contra hf
  have sep := causal_outcome_separation hG hs val ty
  exact hf ((criterion_iff G hs).mpr (Or.inr (Or.inr (Or.inl
    ⟨ty,sep,h,cut_separation hG hs val red hf h sep⟩))))

theorem necessary_sinkT (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ts : ∀ i, t ∉ G i) : Crit.Pruned C D G R := by
  apply reduce_necessary hG _ hr hv
  intro S hs val red
  obtain ⟨ty,ta,tb,_,_,ab⟩ := apart hs
  by_contra hf
  obtain ⟨a,ha,st,_⟩ := muted_structure hG hs val red hf
  have sep := stable_sep hG ta tb ab ha st ts (fun b hb => (red.2 b hb).1) (red.1 _ ha).2
  exact hf ((criterion_iff G hs).mpr (Or.inr (Or.inl ⟨fun h =>
    ty (reach_from_sink ts ((mem_ancestors_singleton_iff _ _ _).mp h)),sep⟩)))


private theorem cut_depends (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (hf : ¬ C.HoldsSets G R)
    (ht : t ∉ ancestors G (R 3)) (sep : DSep G {y} {t} (R 2)) :
    ∀ i, Linked G t (R 3) i → i ∉ ancestors (under G (insert t (R 3))) (R 2) := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  let A := R 2
  let B := R 3
  let X := insert t B
  let J := under G {t}
  obtain ⟨P,pt,pa,cl⟩ := moral_region _ (cut_separation hG hr hv red hf ht sep).symm
  have eq : {t} ∪ A ∪ B = X ∪ A := by
    unfold X; rw [union_right_comm,singleton_union]
  change ∀ c ∈ ancestors J ({t} ∪ A ∪ B), _ at cl
  rw [eq,cutAnc G (mem_union_left _ (mem_insert_self _ _))] at cl
  have ac : ∀ i ∈ ancestors G X, i ∈ ancestors G (X ∪ A) := by
    intro i hi
    obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
    exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨j,mem_union_left _ hj,p⟩
  have cut (c) (hc : c ∈ ancestors G X) (i) (hi : i ∈ insert c (G c)) :
      i ∈ insert c (J c) := by
    rcases mem_insert.mp hi with rfl|hi
    · exact mem_insert_self _ _
    refine mem_insert_of_mem (mem_sdiff.mpr ⟨hi,?_⟩)
    intro e
    obtain rfl := mem_singleton.mp e
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    rcases mem_insert.mp hv with rfl|hv
    · obtain ⟨r,h⟩ := hG
      exact (not_lt_of_ge (reach_rank h p)) (h _ _ hi)
    exact ht ((mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,p.head hi⟩)
  intro i hi h
  have pi := hi P (pt _ (mem_singleton_self _) tb) (fun c hc j hj nj k hk nk =>
    ⟨cl c (ac _ hc) j (cut _ hc _ hj) nj k (cut _ hc _ hk) nk,
     cl c (ac _ hc) k (cut _ hc _ hk) nk j (cut _ hc _ hj) nj⟩)
  have go : ∀ j ∈ ancestors (under G X) A, j ∈ ancestors G (X ∪ A) ∧ j ∉ B ∧ ¬ P j := by
    apply back_prop
    · intro j hj
      have n := disjoint_left.mp ab hj
      exact ⟨seed_mem_ancestors _ _ (mem_union_right _ hj),n,pa _ hj n⟩
    intro c hc j he
    obtain ⟨e,n⟩ := mem_sdiff.mp he
    have nb : j ∉ B := fun h => n (mem_insert_of_mem h)
    exact ⟨ancestors_parent_closed _ _ hc.1 e,nb,fun pj => hc.2.2 (cl c hc.1 j
      (mem_insert_of_mem (mem_sdiff.mpr ⟨e,fun h => n (mem_insert.mpr (Or.inl (mem_singleton.mp h)))⟩))
      nb c (mem_insert_self _ _) hc.2.1 pj)⟩
  exact (go _ h).2.2 pi

private theorem no_linked_inputs (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (none : ∀ i, Linked G t (R 3) i → i ∉ ancestors (under G (insert t (R 3))) (R 2))
    (start : t ∈ ancestors (under G (R 3)) (R 2)) (ty : t ∉ ancestors G {y}) : False := by
  classical
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  let A := R 2
  let B := R 3
  let X := insert t B
  obtain ⟨v,hv',tv⟩ := (mem_ancestors_iff_reaches _ _ _).mp start
  have p := reach_mono (sub_under _ _) tv
  have at' := (mem_ancestors_iff_reaches G A t).mpr ⟨v,hv',p⟩
  obtain ⟨rank,e⟩ := hG
  have hG : Acyclic G := ⟨rank,e⟩
  have all : ancestors G X ⊆ ancestors G A := by
    suffices main : ∀ i ∈ X, i ∈ ancestors G A from
      back_prop G X (fun i => i ∈ ancestors G A) main
        (fun i hi j hj => ancestors_parent_closed G _ hi hj)
    intro i hi
    by_contra hn
    let K := X \ ancestors G A
    obtain ⟨b,hb,mx⟩ := K.exists_max_image rank ⟨i,mem_sdiff.mpr ⟨hi,hn⟩⟩
    obtain ⟨bx,ba⟩ := mem_sdiff.mp hb
    have bb : b ∈ B := (mem_insert.mp bx).resolve_left (fun h => ba (h.symm ▸ at'))
    have sink (c) (hc : c ∈ ancestors G X) (he : b ∈ G c) : False := by
      obtain ⟨j,hj,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      apply (not_lt_of_ge (mx j _)) ((e _ _ he).trans_le (reach_rank e r))
      refine mem_sdiff.mpr ⟨hj,fun h => ba ?_⟩
      obtain ⟨k,hk,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
      exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨k,hk,(r.head he).trans q⟩
    exact (red.2 b bb).2 (sink_separation bb tb sink
      (sink_parent bb tb sink (red.2 _ bb).1) ba none)
  have color (P : Fin n → Prop) (pt : P t) (cl : ClosedOn G A P) :
      ∀ i, Linked G t B i → P i := by
    have na (i) (li : Linked G t B i) : i ∉ A :=
      fun h => none i li (seed_mem_ancestors _ _ h)
    intro i li
    apply li (fun j => Linked G t B j → P j) (fun _ => pt)
    · intro c hc j hj nj k hk nk
      constructor
      · intro pj lk
        have lj := link_step hc hk nk hj nj lk
        exact (cl _ (all hc) _ hj (na _ lj) _ hk (na _ lk)).mp (pj lj)
      intro pk lj
      have lk := link_step hc hj nj hk nk lj
      exact (cl _ (all hc) _ hj (na _ lj) _ hk (na _ lk)).mpr (pk lk)
    exact li
  have colorB (P : Fin n → Prop) (pt : P t) (cl : ClosedOn G A P) (b) (hb : b ∈ B) : P b := by
    by_contra nb
    have lt : ∀ i, Linked G t B i → i ∉ A :=
      fun i li h => none i li (seed_mem_ancestors _ _ h)
    apply (red.2 b hb).1
    apply sep_coloring (fun i => Linked G t B i ∧ i ∉ B)
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact ⟨link_self _ _ _,tb⟩
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact fun h => h.2 hb
    rw [union_assoc,← insert_eq,← insert_eq,← erase_eq,insert_erase hb]
    intro c hc i hi ni j hj nj
    have go (i j) (hi : i ∈ insert c (G c)) (hj : j ∈ insert c (G c))
        (nj : j ∉ B \ {b}) (h : Linked G t B i ∧ i ∉ B) : Linked G t B j ∧ j ∉ B := by
      by_cases eq : j = b
      · subst j
        exact (nb ((cl _ (all hc) _ hi (lt _ h.1) _ hj (disjoint_right.mp ab hb)).mp
          (color P pt cl i h.1))).elim
      have n : j ∉ B := fun h => nj (mem_sdiff.mpr ⟨h,by simp [eq]⟩)
      exact ⟨link_step hc hi h.2 hj n h.1,n⟩
    exact ⟨go i j hi hj (by rw [← erase_eq]; exact nj),go j i hj hi (by rw [← erase_eq]; exact ni)⟩
  let K := A.filter (Reach G t)
  obtain ⟨a,ha,mx⟩ := K.exists_max_image rank ⟨v,mem_filter.mpr ⟨hv',p⟩⟩
  obtain ⟨ha,pa⟩ := mem_filter.mp ha
  have sink (i) (hi : i ∈ A) (q : Reach G a i) : a = i := by
    by_contra ne
    exact (not_lt_of_ge (mx _ (mem_filter.mpr ⟨hi,pa.trans q⟩))) (reach_rank_strict e q ne)
  have nx : a ∉ ancestors G X := by
    intro h
    obtain ⟨i,hi,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    have ai := all (seed_mem_ancestors _ _ hi)
    obtain ⟨j,hj,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp ai
    obtain rfl := sink j hj (q.trans r)
    have ne : a ≠ i := ne_of_mem_of_not_mem ha (disjoint_left.mp
      (disjoint_insert_left.mpr ⟨ta,ab.symm⟩) hi)
    exact (not_lt_of_ge (reach_rank e r)) (reach_rank_strict e q ne)
  have leaf (j) (aj : a ∈ G j) (p : Reach (under G A) j y) : False :=
    ty ((mem_ancestors_singleton_iff _ _ _).mpr (pa.trans ((reach_mono (sub_under _ _) p).head aj)))
  obtain ⟨s,u,_,sx,uy,br⟩ := muted_bridge hG hr red ha nx
    (fun i hi h => sink i hi (reach_mono (sub_under _ _) h)) leaf
  apply no_color_bridge hG hr hv (p := t) (seed_mem_ancestors _ _ (mem_singleton_self _)) start uy
  intro P pt cl
  apply br P _ cl
  have go : ∀ i ∈ ancestors (under G A) X, i ∈ ancestors G A ∧ i ∉ A ∧ P i := by
    apply back_prop
    · intro i hi
      refine ⟨all (seed_mem_ancestors _ _ hi),disjoint_left.mp (disjoint_insert_left.mpr ⟨ta,ab.symm⟩) hi,?_⟩
      rcases mem_insert.mp hi with rfl|hi
      · exact pt
      exact colorB P pt cl i hi
    intro c hc j hj
    obtain ⟨e,na⟩ := mem_sdiff.mp hj
    exact ⟨ancestors_parent_closed _ _ hc.1 e,na,(cl _ hc.1 _ (mem_insert_self _ _) hc.2.1
      _ (mem_insert_of_mem e) na).mp hc.2.2⟩
  exact (go _ sx).2.2


private theorem cut_inactive (hG : Acyclic G) (ht : t ∉ ancestors G (A ∪ B))
    {X Y Z : Finset (Fin n)} (sub : X ∪ Y ∪ Z = insert t (A ∪ B))
    (dx : Disjoint X Z) (dy : Disjoint Y Z)
    (sep : DSep (under G {t}) X Y Z) : DSep G X Y Z := by
  obtain ⟨P,hx,hy,cl⟩ := moral_region _ sep
  apply sep_coloring P (fun i hi => hx _ hi (disjoint_left.mp dx hi))
    (fun i hi => hy _ hi (disjoint_left.mp dy hi))
  rw [sub,cutAnc _ (mem_insert_self _ _)] at cl
  rw [sub]
  intro c hc i hi ni j hj nj
  have ne : t ∉ G c := by
    intro e
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    rcases mem_insert.mp hv with rfl|hv
    · obtain ⟨rank,h⟩ := hG
      exact (not_lt_of_ge (reach_rank h p)) (h _ _ e)
    exact ht ((mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,p.head e⟩)
  have eq : under G {t} c = G c := by simp [under,← erase_eq,ne]
  specialize cl c hc
  rw [eq] at cl
  exact ⟨cl i hi ni j hj nj,cl j hj nj i hi ni⟩

private theorem pre_reduced (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (ht : t ∉ ancestors G (R 3)) :
    C.HoldsSets G R := by
  classical
  by_contra hf
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  by_cases ty : t ∈ ancestors G {y}
  · have sep := causal_outcome_separation hG hr hv ty
    exact hf ((criterion_iff G hr).mpr (Or.inr (Or.inr (Or.inl
      ⟨ty,sep,ht,cut_separation hG hr hv red hf ht sep⟩))))
  by_cases at' : t ∈ ancestors G (R 2)
  · have st : t ∈ ancestors (under G (R 3)) (R 2) := by
      obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp at'
      exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨i,hi,(reach_cut_last p).resolve_right ht⟩
    have sep : DSep G {y} {t} (R 2) := by
      by_contra hn
      obtain ⟨u,_,uy,br⟩ := out_bridge hr at' hn
      exact no_color_bridge hG hr hv (seed_mem_ancestors _ _ (mem_singleton_self t)) st uy br
    exact no_linked_inputs hG hr hv red (cut_depends hG hr hv red hf ht sep) st ty
  have inactive : t ∉ ancestors G (R 2 ∪ R 3) := by
    intro h
    obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    rcases mem_union.mp hi with hi|hi
    · exact at' ((mem_ancestors_iff_reaches _ _ _).mpr ⟨i,hi,p⟩)
    exact ht ((mem_ancestors_iff_reaches _ _ _).mpr ⟨i,hi,p⟩)
  obtain ⟨a,ha,st,_⟩ := muted_structure hG hr hv red hf
  have ac : Acyclic (under G {t}) := by
    obtain ⟨r,h⟩ := hG
    exact ⟨r,fun i j hj => h _ _ (mem_sdiff.mp hj).1⟩
  apply hf
  apply (criterion_iff G hr).mpr
  refine Or.inr (Or.inl ⟨ty,cut_inactive hG inactive ?_ ab (disjoint_singleton_left.mpr tb) ?_⟩)
  · rw [union_comm (R 2),union_assoc,singleton_union]
  apply stable_sep ac ta tb ab ha (stable_anti st (sub_under _ _))
    (fun i => by simp [under]) (fun b hb => cut_B hG ht tb hb (red.2 b hb).1)
  intro h
  apply (red.1 a ha).2
  apply cut_inactive hG inactive _ (by simp)
    ((disjoint_insert_left.mpr ⟨ta,ab.symm⟩).mono_right sdiff_subset) h
  rw [union_comm {a},union_assoc,← insert_eq,← erase_eq,insert_erase ha,insert_union,union_comm (R 3)]

theorem necessary_pre (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ht : t ∉ ancestors G (R 3)) : Crit.Pruned C D G R := by
  apply prune_with hG (fun _ B => t ∉ ancestors G B) _ _ hr hv ht
  · intro A B A' B' _ sb h e
    obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp e
    exact h ((mem_ancestors_iff_reaches _ _ _).mpr ⟨i,sb hi,p⟩)
  exact fun S hs val red h => pre_reduced hG hs val red h

theorem necessary_of_post
    (post : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Reduced G t y (R 2) (R 3) →
      t ∈ ancestors G (R 3) → C.HoldsSets G R) :
    Formula.SetNecessary F (C.pruned D) := by
  intro n G hG R t y hr hv
  apply reduce_necessary hG _ hr hv
  intro S hs val red
  by_cases h : t ∈ ancestors G (S 3)
  · exact post n G hG S t y hs val red h
  exact pre_reduced hG hs val red h

end Obstacles

section Obstacles
variable {n m : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y a : Fin n} {A B H : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

-- For a root with a single child, mixing the child's table with its
-- average over t has the same effect on the relevant margins as shifting
-- the table of a terminal treatment. This permits the same pole argument.
private def SimpleT (G : Graph (Fin n)) (t : Fin n) : Prop :=
  (∀ i, t ∉ G i) ∨ (G t = ∅ ∧ ∃ c, t ≠ c ∧ ∀ i, i ≠ c → t ∉ G i)

private theorem trial_shift (hG : Acyclic G) (ts : SimpleT G t)
    (M : Model G (fun _ => Fin m)) (s : ℝ) (ps : 0 < s) (v : Fin m) :
    ∃ (W : Model G (fun _ => Fin m)) (d : ℝ), 0 < d ∧
    ∀ S : Finset (Fin n), t ∉ S → ∀ z : Vec n m,
      marg W.joint S z = marg M.joint S z ∧
      (z t = v → marg W.joint (insert t S) z =
        (marg M.joint (insert t S) z + s * marg M.joint S z) / d) := by
  classical
  rcases ts with ts|⟨rt,c,tc,one⟩
  · obtain ⟨W,e⟩ := shift_t hG ts M s ps
    exact ⟨W,_,add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Nat.cast_nonneg _) ps.le),
      fun S h z => ⟨(e S h z).1,fun _ => (e S h z).2⟩⟩
  let p := M.cpt t (fun _ => v)
  have pt (w) : M.cpt t w = p := M.local_ _ _ _ (by simp [rt])
  have pos (k) : 0 < p k := M.pos _ _ _
  have tot : ∑ k, p k = 1 := M.norm _ _
  let r := s / p v
  have pr : 0 < r := div_pos ps (pos _)
  have pd := add_pos zero_lt_one pr
  let U (w : Vec n m) (k : Fin m) := Function.update w t k
  let f (w : Vec n m) (u : Fin m) := ∑ k, p k * M.cpt c (U w k) u
  have fm (w z : Vec n m) (e : ∀ j ∈ G c, w j = z j) : f w = f z := by
    funext u
    refine sum_congr rfl fun k _ => ?_
    rw [M.local_ c (U w k) (U z k) (by
      intro j hj
      by_cases h : j = t
      · simp [U,h]
      simp [U,h,e j hj])]
  let W : Model G (fun _ => Fin m) := {
    cpt := fun i w u => if i = c then (M.cpt c w u + r * f w u) / (1+r) else M.cpt i w u
    local_ := by
      intro i w z e
      by_cases h : i = c
      · subst i; simp [fm w z e,M.local_ c w z e]
      simp [h,M.local_ i w z e]
    pos := by
      intro i w u; split
      · exact div_pos (add_pos_of_pos_of_nonneg (M.pos _ _ _) (mul_nonneg pr.le
          (sum_nonneg fun k _ => (mul_pos (pos _) (M.pos _ _ _)).le))) pd
      exact M.pos _ _ _
    norm := by
      intro i w
      by_cases h : i = c
      · have hsum : ∑ u, f w u = 1 := by
          unfold f
          rw [sum_comm]
          simp only [← mul_sum,M.norm,mul_one,tot]
        simp only [ite_eq_left h,← sum_div,sum_add_distrib,← mul_sum,M.norm,hsum,mul_one]
        exact div_self pd.ne'
      simp [h,M.norm]
  }
  have eq (w : Vec n m) :
      W.joint w = (M.joint w + r * p (w t) * ∑ k, M.joint (U w k)) / (1+r) := by
    let D := (univ.erase t).erase c
    let b := ∏ j ∈ D, M.cpt j w (w j)
    have ek (k) : M.joint (U w k) = p k * (M.cpt c (U w k) (w c) * b) := by
      rw [Model.joint,← mul_prod_erase _ _ (mem_univ t),← mul_prod_erase _ _
        (mem_erase.mpr ⟨tc.symm,mem_univ c⟩),pt]
      have q : ∏ j ∈ D, M.cpt j (U w k) (U w k j) = b := by
        refine prod_congr rfl fun i hi => ?_
        obtain ⟨ic,h⟩ := mem_erase.mp hi
        rw [M.local_ i (U w k) w (fun j hj => Function.update_of_ne
          (ne_of_mem_of_not_mem hj (one i ic)) _ _)]
        simp [U,ne_of_mem_erase h]
      rw [q]; simp [U,tc.symm]
    have mw := ek (w t)
    simp only [U,Function.update_eq_self] at mw
    rw [mw,Model.joint,← mul_prod_erase _ _ (mem_univ t),← mul_prod_erase _ _
        (mem_erase.mpr ⟨tc.symm,mem_univ c⟩)]
    have q : ∏ j ∈ D, W.cpt j w (w j) = b :=
      prod_congr rfl fun i hi => ite_eq_right (ne_of_mem_erase hi)
    rw [q]
    simp only [W,ite_eq_right tc,ite_true,pt,ek,mul_assoc]
    unfold f
    simp only [← mul_assoc (p _) _ b,← sum_mul]
    ring
  have mix (S : Finset (Fin n)) (nt : t ∉ S) (z : Vec n m) :
      marg W.joint (insert t S) z =
        (marg M.joint (insert t S) z + r * p (z t) * marg M.joint S z) / (1+r) := by
    have su : (∑ w ∈ agree (insert t S) z, ∑ k, M.joint (U w k)) = marg M.joint S z := by
      rw [sum_comm,← sum_marg_insert M.joint nt z]
      refine sum_congr rfl fun k _ => ?_
      rw [marg_eq_agree]
      apply sum_nbij' (fun w => U w k) (fun w => U w (z t))
      · intro w hw
        refine mem_agree.mpr fun i hi => ?_
        by_cases h : i = t
        · simp [U,h]
        simp [U,h,mem_agree.mp hw i hi]
      · intro w hw
        refine mem_agree.mpr fun i hi => ?_
        by_cases h : i = t
        · simp [U,h]
        simp [U,h,mem_agree.mp hw i hi]
      · intro w hw
        have h := mem_agree.mp hw t (mem_insert_self _ _)
        simp [U,← h]
      · intro w hw
        have h : w t = k := by simpa using mem_agree.mp hw t (mem_insert_self _ _)
        simp only [U,Function.update_idem,← h,Function.update_eq_self]
      · intros; rfl
    rw [marg_eq_agree,marg_eq_agree M.joint (insert t S),← su,mul_sum,← sum_add_distrib,sum_div]
    refine sum_congr rfl fun w hw => ?_
    rw [eq,mem_agree.mp hw t (mem_insert_self _ _)]
  refine ⟨W,1+r,pd,fun S nt z => ⟨?_,fun h => ?_⟩⟩
  · rw [← sum_marg_insert W.joint nt z]
    simp only [mix S nt,Function.update_self,marg_congr M.joint S (z' := z)
      (z := Function.update z t _) (fun j hj =>
        Function.update_of_ne (ne_of_mem_of_not_mem hj nt) _ _)]
    rw [← sum_div,sum_add_distrib,sum_marg_insert M.joint nt z,← sum_mul,← mul_sum,tot]
    apply (div_eq_iff pd.ne').mpr; ring
  rw [mix S nt,h,show r * p v = s from div_mul_cancel₀ _ (pos _).ne']

private theorem tri_stable_ratio (hG : Acyclic G) (ht : t ∉ A) (ab : Disjoint A B)
    (ha : a ∈ A) (hs : Stable G A B t a) (ts : SimpleT G t)
    (M : Model G (fun _ => Fin m)) (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i) :
    adjusted M A B t x * marg M.joint A u =
    adjusted M A B t u * marg M.joint A x := by
  have nt : a ∉ ancestors G (A.erase a) := by
    intro h
    obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    obtain ⟨ne,hj⟩ := mem_erase.mp hj
    apply ne.symm
    apply stable_sink hG ht ab ha hs hj
    rcases ts with ts|⟨rt,_⟩
    · exact reach_mono (H := under G {t}) (fun i k hk => mem_sdiff.mpr
        ⟨hk,fun h => ts i (mem_singleton.mp h ▸ hk)⟩) p
    apply reach_under_of_no_through _ p
    rintro i hi ⟨q,_⟩
    obtain rfl := mem_singleton.mp hi
    rcases q.cases_tail with rfl|⟨j,_,e⟩
    · exact ht ha
    simp [rt] at e
  have h (w) : marg (M.doJoint {a} w) A w = marg M.joint (A.erase a) w := by
    rw [← marg_no_source hG M nt]
    rw [marg,sum_filter,marg,sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases eq : z a = w a
    · have c : (∀ j ∈ A,z j = w j) ↔ (∀ j ∈ A.erase a,z j = w j) := by
        exact ⟨fun h j hj => h j (mem_of_mem_erase hj),fun h j hj => by
          by_cases ja : j = a
          · rwa [ja]
          exact h _ (mem_erase.mpr ⟨ja,hj⟩)⟩
      split_ifs <;> first | rfl | tauto
    simp [Model.doJoint,eq]
  have eq := hs m M x u e
  rw [truncRatio,truncRatio,h,h,marg_congr M.joint (A.erase a) (z := u)
    (z' := x) (fun i hi => e i (ne_of_mem_erase hi)),← mul_div_assoc,← mul_div_assoc,
    div_eq_div_iff (positive_margin M _ _).ne' (positive_margin M _ _).ne',
    mul_right_comm,mul_right_comm (adjusted M A B t u)] at eq
  exact mul_right_cancel₀ (positive_margin _ _ _).ne' eq

private theorem tri_ratio_pole (hG : Acyclic G) (ht : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ A) (hs : Stable G A B t a) (ts : SimpleT G t)
    (M : Model G (fun _ => Fin m)) (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i)
    (dist : ∀ z ∈ (off B x).erase x, distinctB B t x z M.cpt ≠ 0) :
    partialAssoc A B t x M.cpt * marg M.joint A u =
    partialAssoc A B t u M.cpt * marg M.joint A x := by
  classical
  let p := marg M.joint
  let v (z : Vec n m) := Function.update z a (u a)
  let num (z : Vec n m) (s : ℝ) := p (insert t (A ∪ B)) z + s * p (A ∪ B) z
  let d (z : Vec n m) (s : ℝ) := p (insert t B) z + s * p B z
  let f (z : Vec n m) (s : ℝ) :=
    (num z s * p A u - num (v z) s * p A x) * p B z
  have pos (S z) : 0 < p S z := positive_margin M S z
  have hv (z) : (∀ i ∈ insert t B, v z i = z i) := by
    intro i hi
    exact Function.update_of_ne (ne_of_mem_of_not_mem hi (show a ∉ insert t B by
      simp [ne_of_mem_of_not_mem ha ht,disjoint_left.mp ab ha])) _ _
  have vb (z) : p B (v z) = p B z := marg_congr _ _ fun i h => hv z _ (mem_insert_of_mem h)
  have vt (z) : p (insert t B) (v z) = p (insert t B) z := marg_congr _ _ (hv z)
  have vx : v x = u := by
    funext i
    by_cases h : i = a
    · simp [v,h]
    exact (Function.update_of_ne h _ _).trans (e i h).symm
  have h (s) (ps : 0 < s) (_ : s < 1) :
      (∑ z ∈ off B x, f z s / d z s) = 0 := by
    obtain ⟨W,dn1,dn,eq⟩ := trial_shift hG ts M s ps (x t)
    have step (z) (ez : z t = x t) :
        cond W.joint A (insert t B) z * cond W.joint B ∅ z = num z s / d z s * p B z := by
      have norm : marg W.joint ∅ z = 1 := by
        rw [marg_empty, ← W.doJoint_empty z,W.sum_doJoint hG]
      rw [cond,cond,union_empty,norm,div_one,union_insert,(eq B tb z).1,(eq B tb z).2 ez,
        (eq (A ∪ B) (by simp [ht,tb]) z).2 ez,div_div_div_cancel_right₀ dn.ne']
    have q := tri_stable_ratio hG ht ab ha hs ts W x u e
    rw [(eq A ht _).1,(eq A ht _).1] at q
    have tr (g : Vec n m → ℝ) : (∑ z ∈ off B u, g z) = ∑ z ∈ off B x, g (v z) := by
      symm
      apply sum_nbij' v (fun z => Function.update z a (x a))
      · intro z hz
        simp only [off,mem_filter,mem_univ,true_and] at hz ⊢
        intro i hi
        by_cases h : i = a
        · simp [v,h]
        unfold v; rw [Function.update_of_ne h,hz _ hi,e _ h]
      · intro z hz
        simp only [off,mem_filter,mem_univ,true_and] at hz ⊢
        intro i hi
        by_cases h : i = a
        · simp [h]
        rw [Function.update_of_ne h,hz _ hi,e _ h]
      · intro z hz
        simp only [off,mem_filter,mem_univ,true_and] at hz
        simp only [v,Function.update_idem,← hz a (disjoint_left.mp ab ha),Function.update_eq_self]
      · intro z hz
        simp only [off,mem_filter,mem_univ,true_and] at hz
        simp only [v,Function.update_idem,← hz a (disjoint_left.mp ab ha),Function.update_eq_self]
      · intros; rfl
    unfold adjusted at q
    rw [tr] at q
    simp only [sum_mul] at q
    refine Eq.trans ?_ (sub_eq_zero.mpr q)
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro z hz
    have ez : z t = x t := by simp only [off,mem_filter] at hz; exact hz.2 _ tb
    rw [step z ez,step (v z) ((hv z t (mem_insert_self _ _)).trans ez)]
    simp only [f,d,vb,vt,p]
    ring
  have lin (r w : ℝ) : Pol (fun z => r + z*w) := by
    refine ⟨1,fun _ => ⟨_,deg_const 0 w,?_⟩⟩
    intro z; ring
  let b := -(p (insert t B) x / p B x)
  have bx := (pos B x).ne'
  have db : d x b = 0 := by simp [d,b,neg_mul,div_mul_cancel₀ _ bx]
  have ne (z) (hz : z ∈ (off B x).erase x) : d z b ≠ 0 := by
    intro zero
    apply dist z hz
    change p (insert t B) x * p B z - p (insert t B) z * p B x = 0
    have v := congrArg (· * p B x) zero
    simp only [d,b,add_mul,neg_mul,zero_mul,mul_right_comm (_ / _) _ (p B x),
      div_mul_cancel₀ _ bx] at v
    linarith
  have fp (z) : Pol (f z) := by
    have pf (v) : Pol (fun s => num v s) := lin _ _
    have c (w : ℝ) : Pol (fun _ => w) := ⟨0,deg_const 0 w⟩
    apply pol_mul _ (c _)
    simpa only [sub_eq_add_neg,mul_neg] using
      pol_add (pol_mul (pf z) (c (p A u))) (pol_mul (pf (v z)) (c (-p A x)))
  have zero := single_pole _ f d fp (fun _ => lin _ _)
    (fun z _ s ps _ => (add_pos (pos _ _) (mul_pos ps (pos _ _))).ne') h x
    (by simp [off]) b db ne
  have e1 := vb x
  have e2 := vt x
  rw [vx] at e1 e2
  rw [show f x b = (num x b * p A u - num u b * p A x) * p B x by unfold f; rw [vx]] at zero
  have eq (w) : num w b * p B x =
      p (insert t (A ∪ B)) w * p B x - p (A ∪ B) w * p (insert t B) x := by
    unfold num b
    rw [add_mul,mul_right_comm (-(_ / _)) _ (p B x),neg_mul,div_mul_cancel₀ _ bx]
    ring
  change (p (insert t (A ∪ B)) x * p B x - p (A ∪ B) x * p (insert t B) x) * p A u =
    (p (insert t (A ∪ B)) u * p B u - p (A ∪ B) u * p (insert t B) u) * p A x
  rw [e1,e2,← eq,← eq]
  rw [sub_mul,mul_right_comm (num x b),mul_right_comm (num u b)] at zero
  exact sub_eq_zero.mp zero


private theorem tri_stable_assoc (hG : Acyclic G) (ht : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ A) (hs : Stable G A B t a) (ts : SimpleT G t)
    (red : ∀ i ∈ B, ¬ DSep G {t} {i} (B \ {i}))
    (hm : 3 ≤ m) (Q : Tables n m) (nq : Normal G Q)
    (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i) :
    partialAssoc A B t x Q * marg (law Q) A u =
    partialAssoc A B t u Q * marg (law Q) A x := by
  apply sub_eq_zero.mp
  apply alg_force (by omega : 0 < m) ((off B x).erase x) (fun z => distinctB B t x z)
    _ (distinguish_B hm tb red x) (fun P =>
      partialAssoc A B t x P * marg (law P) A u - partialAssoc A B t u P * marg (law P) A x)
    _ _ Q nq
  · intro z
    exact alg_sub (alg_mul (alg_margin _ _) (alg_margin _ _)) (alg_mul (alg_margin _ _) (alg_margin _ _))
  · exact alg_sub (alg_mul (assoc_alg _ _ _ _) (alg_margin _ _))
      (alg_mul (assoc_alg _ _ _ _) (alg_margin _ _))
  intro M dist
  exact sub_eq_zero.mpr (tri_ratio_pole hG ht tb ab ha hs ts M x u e dist)

private theorem tri_stable_sep (hG : Acyclic G) (ht : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ A) (hs : Stable G A B t a) (ts : SimpleT G t)
    (red : ∀ i ∈ B, ¬ DSep G {t} {i} (B \ {i}))
    (contact : ¬ DSep G {a} (insert t B) (A \ {a})) : DSep G A {t} B := by
  by_contra h
  obtain ⟨P,w,np,ap,tp,z⟩ := contrast (disjoint_singleton_right.mpr ht) ab
    (disjoint_singleton_left.mpr tb) h
  rw [singleton_union] at tp
  rw [union_comm A,union_assoc,singleton_union] at z
  have da : Disjoint A (insert t B) := disjoint_insert_right.mpr ⟨ht,ab⟩
  let x : State n := fun _ => 0
  let u : State n := fun i => if i ∈ A \ {a} then 0 else 1
  obtain ⟨Q,nq,px,pu,zero⟩ := colored_support (da.symm.mono_right sdiff_subset)
    contact x u (fun _ => 3)
    (by intro i; simp [x,u]; split <;> decide)
    (by intro i ni; simp only [x,u,ite_eq_right ni]; decide)
  let v : State n := Function.update u a (x a)
  have eq (i) (ne : i ≠ a) : v i = u i := Function.update_of_ne ne _ _
  have ax : 0 < marg (law Q) A v := by
    have vu (i) (hi : i ∈ A) : v i = x i := by
      by_cases e : i = a
      · simp [v,e]
      rw [eq i e]
      exact ite_eq_left (mem_sdiff.mpr ⟨hi,by simp [e]⟩)
    rw [marg_congr _ _ vu]
    exact normal_law nq px _
  have no : marg (law Q) (insert t (A ∪ B)) v = 0 := by
    have e : {a} ∪ insert t B ∪ (A \ {a}) = insert t (A ∪ B) := by
      rw [union_comm {a},union_assoc,← insert_eq,← erase_eq,insert_erase ha,insert_union,union_comm B]
    rw [← e]
    apply zero v
    · simp [v]
    · exact fun i hi => eq i (ne_of_mem_of_not_mem hi (disjoint_left.mp da ha))
    · exact fun i hi => Or.inr (eq i (by simpa using (mem_sdiff.mp hi).2))
  have av := tri_stable_assoc hG ht tb ab ha hs ts red (by decide) Q nq u v eq
  have bv : marg (law Q) B v = marg (law Q) B u :=
    marg_congr _ _ fun _ hi => eq _ (ne_of_mem_of_not_mem hi (disjoint_left.mp ab ha))
  have tv : marg (law Q) (insert t B) v = marg (law Q) (insert t B) u :=
    marg_congr _ _ fun _ hi => eq _ (ne_of_mem_of_not_mem hi (disjoint_left.mp da ha))
  obtain ⟨W,nw,ww⟩ := prod_table np nq
  have e := tri_stable_assoc hG ht tb ab ha hs ts red (by norm_num) W nw
    (zipV w u) (zipV w v) (fun i ne => by simp only [zipV,eq i ne])
  have posA : 0 < marg (law P) A w := by
    apply ap.trans_le
    rw [marg_eq_agree,marg_eq_agree]
    exact sum_le_sum_of_subset_of_nonneg (agree_anti subset_union_left _)
      fun z _ _ => prod_nonneg fun i _ => np.2.1 _ _ _
  have factor := mul_pos (mul_pos ap tp)
    (mul_pos posA (normal_law nq pu (insert t B)))
  simp only [partialAssoc,ww,z,tv,zero_mul,zero_sub] at e
  have d : marg (law Q) (A ∪ B) u * marg (law Q) A v =
      marg (law Q) (A ∪ B) v * marg (law Q) A u := by
    apply mul_left_cancel₀ factor.ne'
    linarith only [e]
  simp only [partialAssoc,no,tv,bv,zero_mul] at av
  have nn := mul_pos (mul_pos (normal_law nq pu (insert t (A ∪ B)))
    (normal_law nq pu B)) ax
  linarith only [nn,av,congrArg (· * marg (law Q) (insert t B) u) d]


private theorem sub_ac {J : Graph (Fin n)} (hG : Acyclic G) (s : J.Sub G) : Acyclic J := by
  obtain ⟨r,h⟩ := hG
  exact ⟨r, fun i j e => h i j (s _ e)⟩

private theorem completeSep {X Y Z : Finset (Fin n)}
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (h : ∀ (M : Model G (fun _ => Fin 4)) (w : State n),
      cond M.joint X (Y ∪ Z) w = cond M.joint X Z w) : DSep G X Y Z := by
  by_contra ne
  obtain ⟨P,w,pn,l,r,z⟩ := contrast xy xz yz ne
  let f (Q : Tables n 4) :=
    marg (law Q) (X ∪ Y ∪ Z) w * marg (law Q) Z w -
    marg (law Q) (X ∪ Z) w * marg (law Q) (Y ∪ Z) w
  have a : Algebraic f :=
    alg_sub (alg_mul (alg_margin _ _) (alg_margin _ _)) (alg_mul (alg_margin _ _) (alg_margin _ _))
  obtain ⟨M,hm⟩ := algebraic_exists (G := G) (by decide : 0 < 4) ({0} : Finset ℕ)
    (fun _ => f) (fun _ => a) (fun _ _ => ⟨P,pn,by
      simp only [f,z,zero_mul,zero_sub,neg_ne_zero]; exact (mul_pos l r).ne'⟩)
  apply hm 0 (mem_singleton_self _)
  have eq := h M w
  rw [cond,cond,← union_assoc,div_eq_div_iff (positive_margin _ _ _).ne'
    (positive_margin _ _ _).ne'] at eq
  exact sub_eq_zero.mpr eq

set_option maxHeartbeats 250000 in
private theorem small_trial (hG : Acyclic G) (hr : Binding R t y) (haR : R 2 = A) (hbR : R 3 = B) (ht : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ A) (st : Stable G A B t a) (ts : SimpleT G t)
    (active : ¬ DSep G A {t} B) :
    ∃ S ⊆ B, DSep G {a} (insert t S) (A \ {a}) ∧
      ∀ b ∈ B, ¬ DSep G {t} {b} (B \ {b}) → b ∈ S := by
  classical
  have work (U : Finset (Fin n)) (sub : U ⊆ B)
      (adj : ∀ (m : ℕ) (M : Model G (fun _ => Fin m)) (w : Vec n m),
        adjusted M A B t w = adjusted M A U t w)
      (ct : ∀ (M : Model G (fun _ => Fin 4)) (w : State n),
        cond M.joint {t} B w = cond M.joint {t} U w) :
      ∃ S ⊆ B, DSep G {a} (insert t S) (A \ {a}) ∧
        ∀ b ∈ B, ¬ DSep G {t} {b} (B \ {b}) → b ∈ S := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      by_cases red : ∀ i ∈ U, ¬ DSep G {t} {i} (U \ {i})
      · have act : ¬ DSep G A {t} U := by
          intro h
          apply active
          have b : ActiveBalance G A B t ∅ := by
            intro N x
            rw [N.doJoint_empty,← adjusted_sep hG (ab.mono_right sub) h N x,← adj]
            unfold adjusted
            have nn (S V : Finset (Fin n)) (z : State n) : 0 ≤ cond N.joint S V z :=
              (div_pos (positive_margin N (S ∪ V) z) (positive_margin N V z)).le
            exact single_le_sum (s := off B x) (a := x)
              (fun z _ => mul_nonneg (nn A (insert t B) z) (nn B ∅ z)) (by simp [off])
          apply linked_separation (G := G) (fun _ => Subset.rfl) tb ht ab
          intro i hi hh
          subst A B
          exact balance_no_link hG hr ∅ b (empty_subset _) hi (by rwa [empty_union])
        have st' : Stable G A U t a := by
          intro m M x u e
          simp only [truncRatio,← adj]
          exact st _ M _ _ e
        refine ⟨U,sub,by_contra fun h => act (tri_stable_sep hG ht (fun e => tb (sub e))
          (ab.mono_right sub) ha st' ts red h),?_⟩
        intro b hb ne
        by_contra nu
        apply ne
        apply completeSep (by simpa using ne_of_mem_of_not_mem hb tb |>.symm)
          (disjoint_singleton_left.mpr fun h => tb (mem_sdiff.mp h).1) (by simp)
        intro M w
        rw [← insert_eq,← erase_eq,insert_erase hb,ct]
        have e := completeSep (G := G) (X := ({t} : Finset _)) (Y := B \ U) (Z := U)
          (disjoint_singleton_left.mpr fun h => tb (mem_sdiff.mp h).1)
          (disjoint_singleton_left.mpr fun h => tb (sub h)) (disjoint_left.mpr fun _ h e => (mem_sdiff.mp h).2 e)
          (fun M w => by rw [sdiff_union_of_subset sub,ct])
        obtain ⟨P,pt,pb,cl⟩ := moral_region G e
        rw [union_assoc,sdiff_union_of_subset sub] at cl
        symm
        have ss : U ⊆ B \ {b} := by
          intro j hj
          exact mem_sdiff.mpr ⟨sub hj,fun h => nu (mem_singleton.mp h ▸ hj)⟩
        let V := (B \ {b}) \ U
        have d : DSep G {t} V U := by
          refine sep_coloring P (fun i hi => pt i hi ?_) (fun i hi => pb i ?_ (mem_sdiff.mp hi).2) ?_
          · obtain rfl := mem_singleton.mp hi; exact fun h => tb (sub h)
          · exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hi).1).1,(mem_sdiff.mp hi).2⟩
          unfold V
          rw [union_assoc,sdiff_union_of_subset ss]
          intro c hc i hi ni j hj nj
          obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
          have h := (mem_ancestors_iff_reaches G ({t} ∪ B) c).mpr
            ⟨k,union_subset_union Subset.rfl sdiff_subset hk,p⟩
          exact ⟨cl _ h _ hi ni _ hj nj,cl _ h _ hj nj _ hi ni⟩
        rw [erase_eq]; simpa only [V,sdiff_union_of_subset ss] using globalMarkov hG M d w
      push Not at red
      obtain ⟨i,hi,d⟩ := red
      have ni : i ∉ U.erase i := notMem_erase _ _
      have ai : i ∉ A := disjoint_right.mp ab (sub hi)
      have it : i ≠ t := ne_of_mem_of_not_mem (sub hi) tb
      rw [← erase_eq] at d
      refine ih _ (erase_ssubset hi) (Subset.trans (erase_subset _ _) sub) ?_ ?_
      · intro m M w
        rw [adj]
        conv => lhs; rw [← insert_erase hi,adjusted,sum_off_insert ni]
        have he (z : Vec n m) : cond M.joint {i} (U.erase i) z =
            cond M.joint {i} (insert t (U.erase i)) z := (globalMarkov hG M d.symm z).symm
        apply sum_congr rfl
        intro z _
        simp only [insert_comm t i,chain M (U.erase i) ∅ i,union_empty,he,
          const_cond M.joint ni (notMem_empty i)]
        rw [← tot M A (insert t (U.erase i)) ai (by simp [it]) z,sum_mul]
        exact sum_congr rfl fun _ _ => by ring
      intro M w
      rw [ct]
      simpa only [← insert_eq,insert_erase hi] using globalMarkov hG M d w
  exact work B Subset.rfl (by intros; rfl) (by intros; rfl)

private def trial (G : Graph (Fin n)) (t d : Fin n) : Graph (Fin n) :=
  fun i => if d = t then under G {t} i else if i = t then ∅ else
    if i = d then G i else under G {t} i

private theorem tri_in (G : Graph (Fin n)) (t : Fin n) : trial G t t = under G {t} := by
  funext i; simp [trial]

private theorem tri_sub (G : Graph (Fin n)) (t d : Fin n) : (trial G t d).Sub G := by
  intro i
  unfold trial
  split_ifs <;> first | exact sub_under _ _ _ | exact empty_subset _ | exact Subset.rfl

private theorem tri_simple (G : Graph (Fin n)) (t d : Fin n) : SimpleT (trial G t d) t := by
  by_cases h : d = t
  · subst d
    exact Or.inl fun i => by simp [tri_in,under]
  exact Or.inr ⟨by simp [trial,h],d,Ne.symm h,fun i e => by
    by_cases it : i = t <;> simp [trial,h,it,e,under]⟩

private theorem keep_edge {i j : Fin n} (d : Fin n) (e : j ∈ G i) (it : i ≠ t) (jt : j ≠ t) :
    j ∈ trial G t d i := by
  simp only [trial,it,ite_false,under]
  split_ifs <;> simp [e,jt]

private theorem keep_family {c i : Fin n} (d : Fin n) (hc : c ≠ t)
    (h : i ∈ insert c (G c)) (hi : i ≠ t) : i ∈ insert c (trial G t d c) :=
  mem_insert.mpr ((mem_insert.mp h).imp_right fun e => keep_edge d e hc hi)

private theorem lift_anc {J : Graph (Fin n)} {i : Fin n} (s : J.Sub G) (h : A ⊆ B)
    (p : i ∈ ancestors J A) : i ∈ ancestors G B := by
  obtain ⟨k,hk,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp p
  exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨k,h hk,reach_mono s q⟩

-- Either a family is retained, or every unconditioned member of it
-- belongs to the incoming component of t.
private theorem retained {c : Fin n} (d : Fin n) (tb : t ∉ B)
    (hc : c ∈ ancestors G (insert t B)) :
    (c ≠ t ∧ c ∈ ancestors (trial G t d) (insert t B)) ∨
      c ∉ B ∧ ∀ i ∈ insert c (G c), i ∉ B → Linked (trial G t t) t B i := by
  have all : ∀ j ∈ ancestors G (insert t B),
      j ∈ ancestors (trial G t t) (insert t B) ∧
      ((j ≠ t ∧ j ∈ ancestors (trial G t d) (insert t B)) ∨
       (j ∉ B ∧ Linked (trial G t t) t B j)) := by
    apply back_prop
    · intro j hj
      refine ⟨seed_mem_ancestors _ _ hj,?_⟩
      by_cases jt : j = t
      · exact Or.inr (jt.symm ▸ (show t ∉ B ∧ Linked (trial G t t) t B t from
          ⟨tb,link_self _ _ _⟩))
      exact Or.inl ⟨jt,seed_mem_ancestors _ _ hj⟩
    intro k hk j e
    by_cases jt : j = t
    · subst j
      exact ⟨seed_mem_ancestors _ _ (mem_insert_self _ _),Or.inr ⟨tb,link_self _ _ _⟩⟩
    have je : j ∈ trial G t t k := by
      rw [tri_in]; exact mem_sdiff.mpr ⟨e,by simp [jt]⟩
    refine ⟨ancestors_parent_closed _ _ hk.1 je,?_⟩
    by_cases jb : j ∈ B
    · exact Or.inl ⟨jt,seed_mem_ancestors _ _ (mem_insert_of_mem jb)⟩
    rcases hk.2 with ⟨kt,p⟩|⟨kb,l⟩
    · exact Or.inl ⟨jt,ancestors_parent_closed _ _ p (keep_edge d e kt jt)⟩
    exact Or.inr ⟨jb,link_step hk.1 (mem_insert_self _ _) kb (mem_insert_of_mem je) jb l⟩
  obtain ⟨ac,h|⟨cb,l⟩⟩ := all c hc
  · exact Or.inl h
  refine Or.inr ⟨cb,?_⟩
  intro i hi ib
  by_cases it : i = t
  · subst i; exact link_self _ _ _
  exact link_step ac (mem_insert_self _ _) cb (by simpa [tri_in,under,it] using hi) ib l

private theorem linked_across {i : Fin n} (tb : t ∉ B) (h : Linked G t B i) :
    ∃ d, Linked (trial G t d) t B i := by
  apply h (fun k => ∃ d, Linked (trial G t d) t B k) ⟨t,link_self _ _ _⟩
  intro c hc j hj jb k hk kb
  have go (j k) (hj : j ∈ insert c (G c)) (jb : j ∉ B)
      (hk : k ∈ insert c (G c)) (kb : k ∉ B)
      (e : ∃ d, Linked (trial G t d) t B j) : ∃ d, Linked (trial G t d) t B k := by
    obtain ⟨d,l⟩ := e
    by_cases kt : k = t
    · subst k; exact ⟨t,link_self _ _ _⟩
    by_cases jt : j = t
    · subst j
      rcases retained c tb hc with ⟨ct,p⟩|r
      · exact ⟨c,link_step p (by simpa [trial,ct] using hj) jb
          (keep_family c ct hk kt) kb (link_self _ _ _)⟩
      exact ⟨t,r.2 _ hk kb⟩
    rcases retained d tb hc with ⟨ct,p⟩|r
    · exact ⟨d,link_step p (keep_family d ct hj jt) jb (keep_family d ct hk kt) kb l⟩
    exact ⟨t,r.2 _ hk kb⟩
  exact ⟨go _ _ hj jb hk kb,go _ _ hk kb hj jb⟩

private def NearB (G : Graph (Fin n)) (t : Fin n) (B : Finset (Fin n)) (b : Fin n) :=
  ¬ DSep G {t} {b} (B \ {b})

private theorem near_of_link {c i b : Fin n} (tb : t ∉ B) (hb : b ∈ B)
    (hc : c ∈ ancestors G (insert t B)) (hi : i ∈ insert c (G c)) (ib : i ∉ B)
    (l : Linked G t B i) (bc : b ∈ insert c (G c)) : NearB G t B b := by
  intro h
  obtain ⟨P,pt,pb,cl⟩ := moral_region _ h
  rw [union_assoc,← insert_eq,← insert_eq,← erase_eq,insert_erase hb] at cl
  have pi := l P (pt _ (mem_singleton_self _) (by simp [tb])) (fun k hk j hj nj u hu nu =>
    ⟨cl _ hk _ hj (by simp [nj]) _ hu (by simp [nu]),
     cl _ hk _ hu (by simp [nu]) _ hj (by simp [nj])⟩)
  exact pb b (mem_singleton_self _) (by simp)
    (cl c hc i hi (by simp [ib]) b bc (by simp) pi)

private theorem near_trial {b : Fin n} (tb : t ∉ B) (hb : b ∈ B) (near : NearB G t B b) :
    ∃ d, NearB (trial G t d) t B b := by
  classical
  by_contra hn
  apply near
  refine sep_coloring (fun i => i ∉ B ∧ Linked G t B i) ?_ ?_ ?_
  · intro i hi; obtain rfl := mem_singleton.mp hi; exact ⟨tb,link_self _ _ _⟩
  · intro i hi; obtain rfl := mem_singleton.mp hi; exact fun h => h.1 hb
  rw [union_assoc,← insert_eq,← insert_eq,← erase_eq,insert_erase hb]
  intro c hc i hi ni j hj nj
  have go (i j) (hi : i ∈ insert c (G c)) (hj : j ∈ insert c (G c))
      (nj : j ∉ B.erase b) (li : i ∉ B ∧ Linked G t B i) : j ∉ B ∧ Linked G t B j := by
    by_cases jb : j ∈ B
    · have e : j = b := by_contra fun ne => nj (mem_erase.mpr ⟨ne,jb⟩)
      subst j
      obtain ⟨d,l⟩ := linked_across tb li.2
      have bt := ne_of_mem_of_not_mem hb tb
      have inc (r : c ∉ B ∧ ∀ k ∈ insert c (G c), k ∉ B → Linked (trial G t t) t B k) : False :=
        hn ⟨t,near_of_link tb hb (c := c) (by rw [tri_in,cutAnc _ (mem_insert_self _ _)]; exact hc)
          (mem_insert_self _ _) r.1 (r.2 _ (mem_insert_self _ _) r.1) (by simpa [tri_in,under,bt] using hj)⟩
      exfalso
      by_cases it : i = t
      · subst i
        rcases retained c tb hc with ⟨ct,p⟩|r
        · exact hn ⟨c,near_of_link tb hb p (i := t) (by simpa [trial,ct] using hi)
            tb (link_self _ _ _) (keep_family _ ct hj bt)⟩
        exact inc r
      rcases retained d tb hc with ⟨ct,p⟩|r
      · exact hn ⟨d,near_of_link tb hb p (keep_family d ct hi it) li.1 l (keep_family d ct hj bt)⟩
      exact inc r
    exact ⟨jb,link_step hc hi li.1 hj jb li.2⟩
  exact ⟨go _ _ hi hj nj,go _ _ hj hi ni⟩

private theorem link_banned (_ht : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (h : DSep G A {t} B) {i : Fin n} (l : Linked G t B i) (_ib : i ∉ B)
    (p : i ∈ ancestors (under G B) A) : False := by
  obtain ⟨P,pt,pa,cl⟩ := moral_region _ h.symm
  rw [union_right_comm,singleton_union] at cl
  have li : P i := l P (pt _ (mem_singleton_self _) tb) fun c hc j hj nj k hk nk =>
    have f := cl c (lift_anc (J := G) (G := G) (fun _ => Subset.rfl) subset_union_left hc)
    ⟨f _ hj nj _ hk nk,f _ hk nk _ hj nj⟩
  have no : ∀ j ∈ ancestors (under G B) A, j ∉ B ∧ j ∈ ancestors G (insert t B ∪ A) ∧ ¬ P j := by
    apply back_prop
    · intro j hj
      have n := disjoint_left.mp ab hj
      exact ⟨n,seed_mem_ancestors _ _ (mem_union_right _ hj),pa _ hj n⟩
    intro c hc j h
    obtain ⟨e,n⟩ := mem_sdiff.mp h
    exact ⟨n,ancestors_parent_closed _ _ hc.2.1 e,fun pj => hc.2.2
      (cl _ hc.2.1 _ (mem_insert_of_mem e) n _ (mem_insert_self _ _) hc.1 pj)⟩
  exact (no _ p).2.2 li

private theorem keep_anc (d : Fin n) (ht : t ∉ A) {i}
    (p : i ∈ ancestors (under G {t}) A) : i ∈ ancestors (trial G t d) A := by
  have all : ∀ k ∈ ancestors (under G {t}) A, k ≠ t ∧ k ∈ ancestors (trial G t d) A := by
    apply back_prop
    · exact fun k h => ⟨ne_of_mem_of_not_mem h ht,seed_mem_ancestors _ _ h⟩
    intro c hc j e
    have ne : j ≠ t := by simpa using (mem_sdiff.mp e).2
    exact ⟨ne,ancestors_parent_closed _ _ hc.2 (keep_edge _ (mem_sdiff.mp e).1 hc.1 ne)⟩
  exact (all _ p).2

private theorem keep_path (d : Fin n) (ht : t ∉ A) {i}
    (p : i ∈ ancestors (under G (insert t B)) A) :
    i ∈ ancestors (under (trial G t d) B) A := by
  have all : ∀ k ∈ ancestors (under G (insert t B)) A,
      k ≠ t ∧ k ∈ ancestors (under (trial G t d) B) A := by
    apply back_prop
    · exact fun k h => ⟨ne_of_mem_of_not_mem h ht,seed_mem_ancestors _ _ h⟩
    intro c hc j e
    obtain ⟨h,n⟩ := mem_sdiff.mp e
    simp only [mem_insert,not_or] at n
    exact ⟨n.1,ancestors_parent_closed _ _ hc.2 (mem_sdiff.mpr ⟨keep_edge _ h hc.1 n.1,n.2⟩)⟩
  exact (all _ p).2

private theorem sink_active (ht : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    {b : Fin n} (hb : b ∈ B) (nb : b ∉ ancestors G A)
    (hs : ∀ c ∈ ancestors G (insert t B), b ∉ G c)
    (red : NearB G t B b) (dep : ¬ DSep G A {b} (insert t (B \ {b}))) :
    ∃ d, NearB (trial G t d) t B b ∧ ¬ DSep (trial G t d) A {t} B := by
  classical
  obtain ⟨d,hd,pref⟩ : ∃ d, NearB (trial G t d) t B b ∧
      (d = t ∨ ¬ NearB (trial G t t) t B b) := by
    by_cases h : NearB (trial G t t) t B b
    · exact ⟨t,h,Or.inl rfl⟩
    obtain ⟨d,e⟩ := near_trial tb hb red
    exact ⟨d,e,Or.inr h⟩
  refine ⟨d,hd,?_⟩
  intro sep
  let J := trial G t d
  let I := trial G t t
  let Q (i) := Linked J t B i ∧ (d = t ∨ ¬ Linked I t B i)
  have inc {c} (hc : c ∈ ancestors G (insert t B)) : c ∈ ancestors I (insert t B) := by
    rwa [show I = _ from tri_in G t,cutAnc G (mem_insert_self _ _)]
  have move {c i j} (hc : c ∈ ancestors G (insert t B))
      (hi : i ∈ insert c (G c)) (ib : i ∉ B) (it : i ≠ t)
      (hj : j ∈ insert c (G c)) (jb : j ∉ B) (jt : j ≠ t) (q : Q i) : Q j := by
    have ii : i ∈ insert c (I c) := by simpa [I,tri_in,under,it] using hi
    have ij : j ∈ insert c (I c) := by simpa [I,tri_in,under,jt] using hj
    rcases q.2 with e|n
    · subst d; exact ⟨link_step (inc hc) ii ib ij jb q.1,Or.inl rfl⟩
    rcases retained d tb hc with ⟨ct,p⟩|r
    · exact ⟨link_step p (keep_family d ct hi it) ib (keep_family d ct hj jt) jb q.1,
        Or.inr fun l => n (link_step (inc hc) ij jb ii ib l)⟩
    exact (n (r.2 _ hi ib)).elim
  have bt := ne_of_mem_of_not_mem hb tb
  obtain ⟨p,hp,np,lp⟩ := sink_parent (G := J) hb tb
    (fun c hc e => hs c (lift_anc (tri_sub G t d) Subset.rfl hc) (tri_sub G t d c e)) hd
  have par {i} (hi : i ∈ G b) (ib : i ∉ B) (it : i ≠ t) : Q i := by
    have root : b ∈ ancestors J (insert t B) := seed_mem_ancestors _ _ (mem_insert_of_mem hb)
    refine ⟨link_step root (mem_insert_of_mem hp) np (mem_insert_of_mem (keep_edge d hi bt it)) ib lp,?_⟩
    exact pref.imp_right fun h l => h (near_of_link tb hb (c := b)
      (seed_mem_ancestors _ _ (mem_insert_of_mem hb))
      (mem_insert_of_mem (keep_edge t hi bt it)) ib l (mem_insert_self _ _))
  have hn (i) (l : Q i) (ib : i ∉ B) (p : i ∈ ancestors (under G (insert t B)) A) :=
    link_banned ht tb ab sep l.1 ib (keep_path d ht p)
  apply dep
  let L := ancestors G (insert t B)
  let Z := insert t (B \ {b})
  let P (i : Fin n) := i = b ∨ (i ∉ B ∧ Q i)
  have hbt : b ≠ t := ne_of_mem_of_not_mem hb tb
  have hu : {b} ∪ A ∪ Z = insert t B ∪ A := by
    unfold Z
    rw [union_right_comm,union_insert,← insert_eq,← erase_eq,insert_erase hb]
  have hA (i) (hi : i ∈ A) : ¬ P i := by
    rintro (rfl | ⟨_,h⟩)
    · exact nb (seed_mem_ancestors _ _ hi)
    exact hn _ h (disjoint_left.mp ab hi) (seed_mem_ancestors _ _ hi)
  apply DSep.symm
  refine sep_coloring P (fun i hi => Or.inl (mem_singleton.mp hi)) hA ?_
  rw [hu]
  intro c hc i hi ib j hj jb
  by_cases hl : c ∈ L
  · by_cases hcb : c = b
    · subst c
      have all (i) (hi : i ∈ insert b (G b)) (hz : i ∉ Z) : P i := by
        by_cases e : i = b
        · exact Or.inl e
        have ni : i ∉ B := fun h => hz (mem_insert_of_mem (mem_sdiff.mpr ⟨h,by simp [e]⟩))
        exact Or.inr ⟨ni,par ((mem_insert.mp hi).resolve_left e) ni
          (fun q => hz (mem_insert.mpr (Or.inl q)))⟩
      exact iff_of_true (all _ hi ib) (all _ hj jb)
    · have ne (i) (hi : i ∈ insert c (G c)) (hz : i ∉ Z) : i ≠ b ∧ i ∉ B := by
        have e : i ≠ b := by
          rintro rfl
          exact (mem_insert.mp hi).elim (Ne.symm hcb) (hs c hl)
        exact ⟨e,fun h => hz (mem_insert_of_mem (mem_sdiff.mpr ⟨h,by simp [e]⟩))⟩
      obtain ⟨ei,ni⟩ := ne _ hi ib
      obtain ⟨ej,nj⟩ := ne _ hj jb
      simp only [P,ei,ej,ni,nj,not_false_eq_true,true_and,false_or]
      have it : i ≠ t := fun e => ib (mem_insert.mpr (Or.inl e))
      have jt : j ≠ t := fun e => jb (mem_insert.mpr (Or.inl e))
      exact ⟨move hl hi ni it hj nj jt,move hl hj nj jt hi ni it⟩
  · obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    have ha := (mem_union.mp hv).resolve_left (fun h =>
      hl ((mem_ancestors_iff_reaches _ _ _).mpr ⟨v,h,p⟩))
    have pc := (reach_cut_last (Z := insert t B) p).resolve_right hl
    have neg (i) (hi : i ∈ insert c (G c)) (hz : i ∉ Z) : ¬ P i := by
      rintro (rfl | ⟨nb,h⟩)
      · apply nb
        apply (mem_ancestors_iff_reaches _ _ _).mpr
        refine ⟨v,ha,?_⟩
        rcases mem_insert.mp hi with rfl|he
        · exact p
        · exact p.head he
      · apply hn _ h nb
        apply (mem_ancestors_iff_reaches _ _ _).mpr
        refine ⟨v,ha,?_⟩
        rcases mem_insert.mp hi with rfl | hi
        · exact pc
        · exact pc.head (mem_sdiff.mpr ⟨hi,fun h => (mem_insert.mp h).elim
            (fun e => hz (mem_insert.mpr (Or.inl e))) nb⟩)
    exact iff_of_false (neg _ hi ib) (neg _ hj jb)


-- The colorings separating a from t in each trial must also separate a
-- from every member of B in the original graph. First extend the colors
-- from the ancestors of A to families above t and the terminal nodes of B.
-- Then use the two dependencies required of each member of B.
private theorem assemble (hG : Acyclic G) (hr : Binding R t y)
    (red : Reduced G t y (R 2) (R 3)) (ha : a ∈ R 2) (st : Stable G (R 2) (R 3) t a)
    (inactive : ∀ d, DSep (trial G t d) (R 2) {t} (R 3) →
      DSep (trial G t d) {a} {t} (R 2 \ {a})) : False := by
  classical
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  let A := R 2
  let B := R 3
  let Z := A \ {a}
  let X := insert t B
  let J := trial G t
  let K := ancestors (under G {t}) A
  let L := ancestors G X
  let U := ancestors G (X ∪ A)
  have sets (d) : ∃ S ⊆ B, DSep (J d) {a} (insert t S) Z ∧
      ∀ b ∈ B, NearB (J d) t B b → ¬ DSep (J d) A {t} B → b ∈ S := by
    by_cases e : DSep (J d) A {t} B
    · exact ⟨∅,empty_subset _,by rw [insert_empty]; exact inactive d e,fun _ _ _ h => (h e).elim⟩
    obtain ⟨S,h,d',p⟩ := small_trial (sub_ac hG (tri_sub G t d)) hr rfl rfl ta tb ab ha
      (stable_anti st (tri_sub _ _ _)) (tri_simple _ _ _) e
    exact ⟨S,h,d',fun b hb k _ => p b hb k⟩
  choose S sub sp has using sets
  let V d := insert t (S d) ∪ A
  have region (d) : ∃ P : Fin n → Prop, P a ∧ (∀ i ∈ insert t (S d), ¬ P i) ∧
      ∀ c ∈ ancestors (J d) (V d), ∀ i ∈ insert c (J d c), i ∉ Z →
      ∀ j ∈ insert c (J d c), j ∉ Z → P i → P j := by
    obtain ⟨P,pa,px,cl⟩ := moral_region _ (sp d)
    have eq : {a} ∪ insert t (S d) ∪ Z = V d := by
      unfold V Z
      rw [union_comm {a},union_assoc,← insert_eq,← erase_eq,insert_erase ha]
    rw [eq] at cl
    refine ⟨P,pa a (mem_singleton_self _) (by simp [Z]),fun i hi => px i hi ?_,cl⟩
    exact fun h => disjoint_left.mp (disjoint_insert_left.mpr ⟨ta,ab.symm⟩)
      (insert_subset_insert _ (sub d) hi) (mem_sdiff.mp h).1
  choose Q qa qn cl using region
  let P (i : Fin n) := i ∈ K ∧ ∀ d, Q d i
  have nt : ¬ P t := fun h => qn t _ (mem_insert_self _ _) (h.2 t)
  have tz : t ∉ Z := fun h => ta (mem_sdiff.mp h).1
  have kt : t ∉ K := by
    intro h
    obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    exact ta ((reach_from_sink (fun i => by simp [under]) p).symm ▸ hi)
  have kz (i) (hi : i ∈ Z) : i ∈ K := seed_mem_ancestors _ _ (mem_sdiff.mp hi).1
  have outside (c) (hc : c ∈ U) (nc : c ∉ K) :
      ∃ d, c ∈ ancestors (J d) (V d) ∧ ¬ Q d c ∧ (c = t → d = t) := by
    obtain ⟨rank,e⟩ := hG
    have base (i) (hi : i ∈ U) (ni : i ∉ K) : i ∈ L := by
      obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
      rcases mem_union.mp hj with h|h
      · exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨j,h,p⟩
      rcases reach_cut_last (Z := {t}) p with q|q
      · exact (ni ((mem_ancestors_iff_reaches _ _ _).mpr ⟨j,h,q⟩)).elim
      exact lift_anc (J := G) (G := G) (fun _ => Subset.rfl) (singleton_subset_iff.mpr (mem_insert_self _ _)) q
    have toT (i) (p : Reach G i t) (ni : i ∉ K) :
        i ∈ ancestors (J t) (V t) ∧ ¬ Q t i := by
      induction p using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨seed_mem_ancestors _ _ (mem_union_left _ (mem_insert_self _ _)),
          qn t _ (mem_insert_self _ _)⟩
      | @head i j h p ih =>
        have it : i ≠ t := fun f => (not_lt_of_ge (reach_rank e p)) (f ▸ e _ _ h)
        have nj : j ∉ K := fun hj => ni (ancestors_parent_closed _ _ hj
          (mem_sdiff.mpr ⟨h,by simp [it]⟩))
        have je : i ∈ J t j := by simp [J,tri_in,under,it,h]
        obtain ⟨m,k⟩ := ih nj
        exact ⟨ancestors_parent_closed _ _ m je,fun q => k (cl _ _ m _ (mem_insert_of_mem je)
          (fun z => ni (kz _ z)) _ (mem_insert_self _ _) (fun z => nj (kz _ z)) q)⟩
    by_cases ct : Reach G c t
    · exact ⟨t,(toT c ct nc).1,(toT c ct nc).2,fun _ => rfl⟩
    have noK {i} (p : Reach G c i) : i ∉ K := by
      intro h
      have q := (reach_cut_last (Z := {t}) p).resolve_right
        (fun r => ct ((mem_ancestors_singleton_iff _ _ _).mp r))
      obtain ⟨j,hj,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
      exact nc ((mem_ancestors_iff_reaches _ _ _).mpr ⟨j,hj,q.trans r⟩)
    let W := X.filter (Reach G c)
    obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp (base _ hc nc)
    obtain ⟨b,hb,mx⟩ := W.exists_max_image rank ⟨j,mem_filter.mpr ⟨hj,p⟩⟩
    obtain ⟨bx,cb⟩ := mem_filter.mp hb
    have bb : b ∈ B := (mem_insert.mp bx).resolve_left (fun f => ct (f ▸ cb))
    have sink (i) (hi : i ∈ L) (h : b ∈ G i) : False := by
      obtain ⟨j,hj,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
      exact (not_lt_of_ge (mx j (mem_filter.mpr ⟨hj,(cb.tail h).trans q⟩)))
        ((e _ _ h).trans_le (reach_rank e q))
    have ba : b ∉ ancestors G A := by
      intro h
      obtain ⟨i,hi,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
      exact noK (cb.trans q) (seed_mem_ancestors _ _ hi)
    obtain ⟨d,hd,act⟩ := sink_active ta tb ab bb ba sink (red.2 b bb).1 (red.2 b bb).2
    have bs : b ∈ insert t (S d) := mem_insert_of_mem (has d b bb hd act)
    have go {i} (ci : Reach G c i) (ib : Reach G i b) :
        i ∈ ancestors (J d) (V d) ∧ ¬ Q d i := by
      induction ib using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨seed_mem_ancestors _ _ (mem_union_left _ bs),qn _ _ bs⟩
      | @head i j h p ih =>
        have ne {k} (ck : Reach G c k) : k ≠ t := fun f => ct (f ▸ ck)
        have je := keep_edge d h (ne (ci.tail h)) (ne ci)
        obtain ⟨m,k⟩ := ih (ci.tail h)
        exact ⟨ancestors_parent_closed _ _ m je,fun q => k (cl _ _ m _ (mem_insert_of_mem je)
          (fun z => noK ci (kz _ z)) _ (mem_insert_self _ _)
          (fun z => noK (ci.tail h) (kz _ z)) q)⟩
    exact ⟨d,(go .refl cb).1,(go .refl cb).2,fun f => (ct (f ▸ Relation.ReflTransGen.refl)).elim⟩
  have step (c) (hc : c ∈ U) (i) (hi : i ∈ insert c (G c)) (ni : i ∉ Z)
      (j) (hj : j ∈ insert c (G c)) (nj : j ∉ Z) (pi : P i) : P j := by
    have it : i ≠ t := ne_of_mem_of_not_mem pi.1 kt
    by_cases ck : c ∈ K
    · have ct := ne_of_mem_of_not_mem ck kt
      have hu (d) : c ∈ ancestors (J d) (V d) :=
        lift_anc (J := J d) (fun _ => Subset.rfl) subset_union_right (keep_anc d ta ck)
      have jt : j ≠ t := by
        rintro rfl
        apply qn c _ (mem_insert_self _ _)
        exact cl c _ (hu _) i (keep_family c ct hi it) ni j (by simpa [J,trial,ct] using hj)
          nj (pi.2 c)
      refine ⟨?_,fun d => cl _ _ (hu d) _ (keep_family d ct hi it) ni _
        (keep_family d ct hj jt) nj (pi.2 d)⟩
      rcases mem_insert.mp hj with rfl|e
      · exact ck
      exact ancestors_parent_closed _ _ ck (mem_sdiff.mpr ⟨e,by simp [jt]⟩)
    obtain ⟨d,m,k,r⟩ := outside c hc ck
    have ii : i ∈ insert c (J d c) := by
      by_cases ct : c = t
      · rw [r ct]; simpa [J,tri_in,under,it] using hi
      exact keep_family _ ct hi it
    exact (k (cl d _ m i ii ni _ (mem_insert_self _ _) (fun e => ck (kz _ e)) (pi.2 d))).elim
  have noB (b) (hb : b ∈ B) (pb : P b) : False := by
    obtain ⟨d,near⟩ := near_trial tb hb (red.2 b hb).1
    have sep : DSep (J d) A {t} B := by
      by_contra h
      exact qn d b (mem_insert_of_mem (has d _ hb near h)) (pb.2 d)
    apply near
    let F (i) := (i ∉ B ∧ Linked (J d) t B i)
    refine sep_coloring F ?_ (fun i hi h => h.1 (mem_singleton.mp hi ▸ hb)) ?_
    · intro i hi; obtain rfl := mem_singleton.mp hi; exact ⟨tb,link_self _ _ _⟩
    rw [union_assoc,← insert_eq,← insert_eq,← erase_eq,insert_erase hb]
    intro c hc i hi ni j hj nj
    have go (i j) (hi : i ∈ insert c (J d c)) (hj : j ∈ insert c (J d c))
        (nj : j ∉ B.erase b) (fi : F i) : F j := by
      by_cases h : j = b
      · subst j
        have root (k) (l : Linked (J d) t B k) (kb : k ∉ B) : ¬ P k := by
          intro pk
          have neg (u) (lu : Linked (J d) t B u) (ub : u ∉ B) : u ∉ Z := fun e =>
            link_banned ta tb ab sep lu ub (seed_mem_ancestors _ _ (mem_sdiff.mp e).1)
          have f : ¬ P k := by
            apply l (fun v => Linked (J d) t B v → v ∉ B → ¬ P v) (fun _ _ => nt)
            · intro a' ha' u hu nu w hw nw
              have sub' := insert_subset_insert a' (tri_sub G t d a')
              have au : a' ∈ U := lift_anc (tri_sub G t d) subset_union_left ha'
              constructor
              · intro e lw _ pw
                have lu := link_step ha' hw nw hu nu lw
                exact e lu nu (step _ au _ (sub' hw) (neg _ lw nw) _ (sub' hu) (neg _ lu nu) pw)
              intro e lu _ pu
              have lw := link_step ha' hu nu hw nw lu
              exact e lw nw (step _ au _ (sub' hu) (neg _ lu nu) _ (sub' hw) (neg _ lw nw) pu)
            · exact l
            exact kb
          exact f pk
        have cs := insert_subset_insert c (tri_sub G t d c)
        exact (root i fi.2 fi.1 (step _ (lift_anc (tri_sub G t d) subset_union_left hc)
          _ (cs hj) (fun e => disjoint_right.mp ab hb (mem_sdiff.mp e).1)
          _ (cs hi) (fun e => link_banned ta tb ab sep fi.2 fi.1
            (seed_mem_ancestors _ _ (mem_sdiff.mp e).1)) pb)).elim
      have jb : j ∉ B := fun e => nj (mem_erase.mpr ⟨h,e⟩)
      exact ⟨jb,link_step hc hi fi.1 hj jb fi.2⟩
    exact ⟨go _ _ hi hj nj,go _ _ hj hi ni⟩
  apply (red.1 a ha).2
  refine sep_coloring P (fun i hi => ?_) (fun i hi => ?_) ?_
  · obtain rfl := mem_singleton.mp hi; exact ⟨seed_mem_ancestors _ _ ha,qa⟩
  · rcases mem_insert.mp hi with rfl|h
    · exact nt
    exact noB _ h
  rw [union_comm {a},union_assoc,← insert_eq,← erase_eq,insert_erase ha]
  exact fun c hc i hi ni j hj nj => ⟨step c hc i hi (by rwa [erase_eq] at ni) j hj (by rwa [erase_eq] at nj),step c hc j hj (by rwa [erase_eq] at nj) i hi (by rwa [erase_eq] at ni)⟩

private abbrev BinM {n : ℕ} (G : Graph (Fin n)) := Model G (fun _ => Fin 4)
private abbrev JointState (n : ℕ) := Fin n → Zip 4 4
private noncomputable def bil (p r a b u v : ℝ) :=
  a*b + (u-p*a)*(v-r*b)/2
private noncomputable def pick (x y : Fin 4) : ℝ := if x = y then 1 else 0

private theorem bil_sum {ι : Type} [DecidableEq ι] (D : Finset ι) (p r : ℝ) (a b u v : ι → ℝ) :
    (∑ i ∈ D, bil p r (a i) (b i) (u i) (v i)) =
    (∑ i ∈ D, a i * b i) + ((∑ i ∈ D, u i * v i) - r*(∑ i ∈ D, u i * b i) -
    p*((∑ i ∈ D, a i * v i)-r*(∑ i ∈ D, a i * b i)))/2 := by
  simp only [mul_sum,← sum_sub_distrib,sum_div,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold bil; ring

private theorem law_tilt (x z : State n) (t : Fin n) (p r : ℝ)
    (f g : State n → ℝ) (H : JointState n → ℝ)
    (e : ∀ w, H w = f (fstV w) * g (sndV w) *
      (1 + (pick (fstV w t) (x t) - p)*(pick (sndV w t) (z t) - r)/2))
    (S : Finset (Fin n)) (w : JointState n) (wx : fstV w t = x t) (wz : sndV w t = z t) :
    marg H S w = bil p r (marg f S (fstV w)) (marg g S (sndV w))
      (marg f (insert t S) (fstV w)) (marg g (insert t S) (sndV w)) := by
  let l (f : State n → ℝ) (v : Fin 4) (s : State n) := f s * pick (s t) v
  have eq (f : State n → ℝ) (s : State n) :
      marg (l f (s t)) S s = marg f (insert t S) s := by
    simp only [marg,sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases h : u t = s t <;> simp [l,pick,h]
  have eh (u) : H u = bil p r (f (fstV u)) (g (sndV u))
      (l f (x t) (fstV u)) (l g (z t) (sndV u)) := by rw [e]; unfold bil l; ring
  simp only [marg_eq_agree H,eh]
  rw [bil_sum]
  simp only [← marg_eq_agree,zipSum,← wx,← wz,eq]
  unfold bil; ring

-- Multiply the product law by a positive factor depending only on the
-- two treatment values. One treatment table is constant across parent
-- assignments, so the factor can be normalized at that table alone.
private theorem coupled (M N : BinM G) (x z : State n)
    (root : G t = ∅ ∨ (∃ p, ∀ w, M.cpt t w = p) ∨ (∃ r, ∀ w, N.cpt t w = r)) :
    ∃ (W : Model G (fun _ => Zip 4 4)) (p r : ℝ), (r = 0 ∨ ∀ w, N.cpt t w (z t) = r) ∧
      (∀ w, W.joint w = M.joint (fstV w) * N.joint (sndV w) *
        (1 + (pick (fstV w t) (x t) - p)*(pick (sndV w t) (z t) - r)/2)) ∧
      ∀ a : Fin n, a ≠ t → ∀ u w, W.doJoint {a} u w =
        M.doJoint {a} (fstV u) (fstV w) * N.doJoint {a} (sndV u) (sndV w) *
        (1 + (pick (fstV w t) (x t) - p)*(pick (sndV w t) (z t) - r)/2) := by
  classical
  have bound (U : BinM G) (w : State n) (v : Fin 4) : U.cpt t w v < 1 := by
    have h := U.norm t w
    have a := U.pos t w 0
    have b := U.pos t w 1
    have c := U.pos t w 2
    have d := U.pos t w 3
    norm_num [Fin.sum_univ_succ] at h
    rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with rfl|rfl|rfl|rfl <;> linarith
  obtain ⟨p,r,p0,p1,r0,r1,re,e⟩ :
      ∃ p r : ℝ, 0 ≤ p ∧ p < 1 ∧ 0 ≤ r ∧ r < 1 ∧ (r = 0 ∨ ∀ w, N.cpt t w (z t) = r) ∧
      ((∀ w, M.cpt t w (x t) = p) ∨ (∀ w, N.cpt t w (z t) = r)) := by
    rcases root with h|⟨_,e⟩|⟨_,e⟩
    · exact ⟨_,0,(M.pos t x (x t)).le,bound _ _ _,le_rfl,zero_lt_one,Or.inl rfl,Or.inl fun w =>
        congrFun (M.local_ _ _ _ (by simp [h])) _⟩
    · exact ⟨_,0,(M.pos t x (x t)).le,bound _ _ _,le_rfl,zero_lt_one,Or.inl rfl,Or.inl fun w =>
        congrFun ((e w).trans (e x).symm) _⟩
    exact ⟨0,_,le_rfl,zero_lt_one,(N.pos t z (z t)).le,bound _ _ _,Or.inr (fun w => congrFun ((e w).trans (e z).symm) _),Or.inr fun w =>
      congrFun ((e w).trans (e z).symm) _⟩
  let k (v : Zip 4 4) := 1 + (pick ((zipVal 4 4).symm v).1 (x t) - p) *
    (pick ((zipVal 4 4).symm v).2 (z t) - r)/2
  have kp (v) : 0 < k v := by
    unfold k pick
    split_ifs <;> nlinarith
  let W : Model G (fun _ => Zip 4 4) := {
    cpt := fun i w v => M.cpt i (fstV w) ((zipVal 4 4).symm v).1 *
      N.cpt i (sndV w) ((zipVal 4 4).symm v).2 * (if i = t then k v else 1)
    local_ := by
      intro i w w' h
      rw [M.local_ i (fstV w) (fstV w') (by intro j hj; simp [fstV,h j hj]),
        N.local_ i (sndV w) (sndV w') (by intro j hj; simp [sndV,h j hj])]
    pos := by
      intro i w v
      exact mul_pos (mul_pos (M.pos _ _ _) (N.pos _ _ _)) (by split; exact kp _; exact zero_lt_one)
    norm := by
      intro i w
      by_cases it : i = t
      case neg => simp only [ite_eq_right it,mul_one]; rw [zipOne,M.norm,N.norm,one_mul]
      subst i
      let f := M.cpt t (fstV w)
      let g := N.cpt t (sndV w)
      have h (f : Fin 4 → ℝ) (nf : ∑ i, f i = 1) (c : Fin 4) (b : ℝ) :
          (∑ i, f i * (pick i c - b)) = f c - b := by
        simp [pick,mul_sub,sum_sub_distrib,← sum_mul,nf]
      have eq (v : Zip 4 4) : f ((zipVal 4 4).symm v).1 * g ((zipVal 4 4).symm v).2 * k v =
          f ((zipVal 4 4).symm v).1 * g ((zipVal 4 4).symm v).2 +
          (f ((zipVal 4 4).symm v).1 * (pick ((zipVal 4 4).symm v).1 (x t) - p)) *
          (g ((zipVal 4 4).symm v).2 * (pick ((zipVal 4 4).symm v).2 (z t) - r))/2 := by
        unfold k; ring
      simp only [ite_true]
      change ∑ v : Zip 4 4, f ((zipVal 4 4).symm v).1 * g ((zipVal 4 4).symm v).2 * k v = 1
      simp only [eq,sum_add_distrib,← sum_div]
      rw [zipOne,zipOne (fun i => f i * (pick i (x t)-p)) (fun i => g i * (pick i (z t)-r)),
        h f (M.norm _ _),h g (N.norm _ _)]
      unfold f g
      rcases e with e|e <;> simp [e,M.norm,N.norm]
  }
  have prod (D : Finset (Fin n)) (td : t ∈ D) (w : JointState n) :
      ∏ i ∈ D, W.cpt i w (w i) =
      (∏ i ∈ D, M.cpt i (fstV w) (fstV w i)) *
      (∏ i ∈ D, N.cpt i (sndV w) (sndV w i)) * k (w t) := by
    simp only [W,prod_mul_distrib,prod_ite_eq',td,ite_true,fstV,sndV]
  refine ⟨W,p,r,?_,fun w => prod _ (mem_univ _) w,?_⟩
  · exact re
  intro a at' u w
  have iff : w a = u a ↔ fstV w a = fstV u a ∧ sndV w a = sndV u a := by
    rw [← (zipVal 4 4).symm.injective.eq_iff,Prod.ext_iff]; rfl
  simp only [Model.doJoint,mem_singleton,forall_eq,iff,prod (univ \ {a}) (by simp [Ne.symm at'])]
  split_ifs <;> first | rfl | simp_all only [zero_mul,mul_zero]
  all_goals tauto

private theorem adj_marg {k : ℕ} (hG : Acyclic G) (M : Model G (fun _ => Fin k))
    (ab : Disjoint A B) (tb : t ∉ B) (x : Vec n k) :
    adjusted M A B t x =
      marg (fun w => cond M.joint A (insert t B) w * marg M.joint B w) Bᶜ x ∧
    marg M.joint (insert t A) x =
      marg (fun w => cond M.joint A (insert t B) w * marg M.joint (insert t B) w) Bᶜ x := by
  have norm (w : Vec n k) : marg M.joint ∅ w = 1 := by
    rw [marg_empty, ← M.doJoint_empty w,M.sum_doJoint hG]
  constructor
  · simp [adjusted,cond,norm,marg_eq_agree,agree,off]
  have val (w : Vec n k) : cond M.joint A (insert t B) w * marg M.joint (insert t B) w =
      marg M.joint (insert t A ∪ B) w := by
    rw [cond, div_mul_cancel₀ _ (positive_margin M _ _).ne',union_insert,insert_union]
  simp only [val]
  clear val norm
  have ds := disjoint_insert_left.mpr ⟨tb,ab⟩
  suffices aux : ∀ S : Finset (Fin n), Disjoint (insert t A) S →
      (∑ w ∈ off S x, marg M.joint (insert t A ∪ S) w) = marg M.joint (insert t A) x by
    simpa [off,marg_eq_agree,agree] using (aux B ds).symm
  intro S
  induction S using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    intro d
    rw [disjoint_insert_right] at d
    rw [sum_off_insert hi,union_insert]
    simp only [sum_marg_insert (w := i) M.joint (show i ∉ insert t A ∪ S by
      rw [mem_union]; exact not_or.mpr ⟨d.1,hi⟩)]
    exact ih d.2

private theorem adj_tilt (hG : Acyclic G) (ab : Disjoint A B) (tb : t ∉ B)
    (M N : BinM G) (W : Model G (fun _ => Zip 4 4)) (x z : State n) (p r : ℝ)
    (e : ∀ w, W.joint w = M.joint (fstV w) * N.joint (sndV w) *
      (1 + (pick (fstV w t) (x t) - p)*(pick (sndV w t) (z t) - r)/2)) :
    adjusted W A B t (zipV x z) = bil p r (adjusted M A B t x) (adjusted N A B t z)
      (marg M.joint (insert t A) x) (marg N.joint (insert t A) z) := by
  let f (U : BinM G) (S : Finset (Fin n)) (w : State n) :=
    cond U.joint A (insert t B) w * marg U.joint S w
  let w := zipV x z
  let j := 1 + (1-p)*(1-r)/2
  have mx (S) (u) (ux : fstV u t = x t) (uz : sndV u t = z t) (ts : t ∈ S) :
      marg W.joint S u = marg M.joint S (fstV u) * marg N.joint S (sndV u) * j := by
    rw [← zipSum, marg_eq_agree,marg_eq_agree,sum_mul]
    apply sum_congr rfl
    intro v hv
    have h := mem_agree.mp hv t ts
    have h1 : fstV v t = x t := by simpa only [fstV,h] using ux
    have h2 : sndV v t = z t := by simpa only [sndV,h] using uz
    simp [e,h1,h2,pick,j]
  have nz : j ≠ 0 := by
    have h := e w
    simp only [w,fz,sz,pick,ite_true] at h
    exact right_ne_zero_of_mul (h ▸ (joint_pos W w).ne' : M.joint x * N.joint z * j ≠ 0)
  have term (u) (hu : u ∈ agree Bᶜ w) :
      cond W.joint A (insert t B) u * marg W.joint B u =
      bil p r (f M B (fstV u)) (f N B (sndV u))
        (f M (insert t B) (fstV u)) (f N (insert t B) (sndV u)) := by
    have h := mem_agree.mp hu t (mem_compl.mpr tb)
    have ux : fstV u t = x t := by simp [fstV,h,w,zipV]
    have uz : sndV u t = z t := by simp [sndV,h,w,zipV]
    rw [cond,mx _ u ux uz (mem_union_right _ (mem_insert_self _ _)),
      mx _ u ux uz (mem_insert_self _ _),mul_div_mul_right _ _ nz,
      law_tilt x z t p r M.joint N.joint _ e B u ux uz]
    rw [← div_mul_div_comm]
    unfold bil f cond; ring
  obtain ⟨ma,mt⟩ := adj_marg hG M ab tb x
  obtain ⟨na,nt⟩ := adj_marg hG N ab tb z
  rw [(adj_marg hG W ab tb w).1,marg_eq_agree,sum_congr rfl term,bil_sum]
  simp only [← marg_eq_agree,zipSum,w,fz,sz,ma,mt,na,nt]
  unfold f
  unfold bil; ring

private theorem post_inputs (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (none : ∀ i, Linked G t (R 3) i → i ∉ ancestors (under G (insert t (R 3))) (R 2))
    (start : t ∈ ancestors (under G (R 3)) (R 2)) (avoid : ∃ j ∈ R 2, Reach G t j ∧ ¬ Reach G j y) : False := by
  classical
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  let A := R 2
  let B := R 3
  let X := insert t B
  obtain ⟨v,hv',tv⟩ := (mem_ancestors_iff_reaches _ _ _).mp start
  have p := reach_mono (sub_under _ _) tv
  have at' := (mem_ancestors_iff_reaches G A t).mpr ⟨v,hv',p⟩
  obtain ⟨rank,e⟩ := hG
  have hG : Acyclic G := ⟨rank,e⟩
  have all : ancestors G X ⊆ ancestors G A := by
    suffices main : ∀ i ∈ X, i ∈ ancestors G A from
      back_prop G X (fun i => i ∈ ancestors G A) main
        (fun i hi j hj => ancestors_parent_closed G _ hi hj)
    intro i hi
    by_contra hn
    let K := X \ ancestors G A
    obtain ⟨b,hb,mx⟩ := K.exists_max_image rank ⟨i,mem_sdiff.mpr ⟨hi,hn⟩⟩
    obtain ⟨bx,ba⟩ := mem_sdiff.mp hb
    have bb : b ∈ B := (mem_insert.mp bx).resolve_left (fun h => ba (h.symm ▸ at'))
    have sink (c) (hc : c ∈ ancestors G X) (he : b ∈ G c) : False := by
      obtain ⟨j,hj,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      apply (not_lt_of_ge (mx j _)) ((e _ _ he).trans_le (reach_rank e r))
      refine mem_sdiff.mpr ⟨hj,fun h => ba ?_⟩
      obtain ⟨k,hk,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
      exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨k,hk,(r.head he).trans q⟩
    exact (red.2 b bb).2 (sink_separation bb tb sink
      (sink_parent bb tb sink (red.2 _ bb).1) ba none)
  have color (P : Fin n → Prop) (pt : P t) (cl : ClosedOn G A P) :
      ∀ i, Linked G t B i → P i := by
    have na (i) (li : Linked G t B i) : i ∉ A :=
      fun h => none i li (seed_mem_ancestors _ _ h)
    intro i li
    apply li (fun j => Linked G t B j → P j) (fun _ => pt)
    · intro c hc j hj nj k hk nk
      constructor
      · intro pj lk
        have lj := link_step hc hk nk hj nj lk
        exact (cl _ (all hc) _ hj (na _ lj) _ hk (na _ lk)).mp (pj lj)
      intro pk lj
      have lk := link_step hc hj nj hk nk lj
      exact (cl _ (all hc) _ hj (na _ lj) _ hk (na _ lk)).mpr (pk lk)
    exact li
  have colorB (P : Fin n → Prop) (pt : P t) (cl : ClosedOn G A P) (b) (hb : b ∈ B) : P b := by
    by_contra nb
    have lt : ∀ i, Linked G t B i → i ∉ A :=
      fun i li h => none i li (seed_mem_ancestors _ _ h)
    apply (red.2 b hb).1
    apply sep_coloring (fun i => Linked G t B i ∧ i ∉ B)
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact ⟨link_self _ _ _,tb⟩
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact fun h => h.2 hb
    rw [union_assoc,← insert_eq,← insert_eq,← erase_eq,insert_erase hb]
    intro c hc i hi ni j hj nj
    have go (i j) (hi : i ∈ insert c (G c)) (hj : j ∈ insert c (G c))
        (nj : j ∉ B \ {b}) (h : Linked G t B i ∧ i ∉ B) : Linked G t B j ∧ j ∉ B := by
      by_cases eq : j = b
      · subst j
        exact (nb ((cl _ (all hc) _ hi (lt _ h.1) _ hj (disjoint_right.mp ab hb)).mp
          (color P pt cl i h.1))).elim
      have n : j ∉ B := fun h => nj (mem_sdiff.mpr ⟨h,by simp [eq]⟩)
      exact ⟨link_step hc hi h.2 hj n h.1,n⟩
    exact ⟨go i j hi hj (by rw [← erase_eq]; exact nj),go j i hj hi (by rw [← erase_eq]; exact ni)⟩
  obtain ⟨v,hv',p,np⟩ := avoid
  let K := A.filter fun k => Reach G t k ∧ ¬ Reach G k y
  obtain ⟨a,ha,mx⟩ := K.exists_max_image rank ⟨v,mem_filter.mpr ⟨hv',p,np⟩⟩
  obtain ⟨ha,pa,ny⟩ := mem_filter.mp ha
  have sink (i) (hi : i ∈ A) (q : Reach G a i) : a = i := by
    by_contra ne
    exact (not_lt_of_ge (mx _ (mem_filter.mpr ⟨hi,pa.trans q,fun h => ny (q.trans h)⟩))) (reach_rank_strict e q ne)
  have nx : a ∉ ancestors G X := by
    intro h
    obtain ⟨i,hi,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    have ai := all (seed_mem_ancestors _ _ hi)
    obtain ⟨j,hj,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp ai
    obtain rfl := sink j hj (q.trans r)
    have ne : a ≠ i := ne_of_mem_of_not_mem ha (disjoint_left.mp
      (disjoint_insert_left.mpr ⟨ta,ab.symm⟩) hi)
    exact (not_lt_of_ge (reach_rank e r)) (reach_rank_strict e q ne)
  have leaf (j) (aj : a ∈ G j) (p : Reach (under G A) j y) : False :=
    ny ((reach_mono (sub_under _ _) p).head aj)
  obtain ⟨s,u,_,sx,uy,br⟩ := muted_bridge hG hr red ha nx
    (fun i hi h => sink i hi (reach_mono (sub_under _ _) h)) leaf
  apply no_color_bridge hG hr hv (p := t) (seed_mem_ancestors _ _ (mem_singleton_self _)) start uy
  intro P pt cl
  apply br P _ cl
  have go : ∀ i ∈ ancestors (under G A) X, i ∈ ancestors G A ∧ i ∉ A ∧ P i := by
    apply back_prop
    · intro i hi
      refine ⟨all (seed_mem_ancestors _ _ hi),disjoint_left.mp (disjoint_insert_left.mpr ⟨ta,ab.symm⟩) hi,?_⟩
      rcases mem_insert.mp hi with rfl|hi
      · exact pt
      exact colorB P pt cl i hi
    intro c hc j hj
    obtain ⟨e,na⟩ := mem_sdiff.mp hj
    exact ⟨ancestors_parent_closed _ _ hc.1 e,na,(cl _ hc.1 _ (mem_insert_self _ _) hc.2.1
      _ (mem_insert_of_mem e) na).mp hc.2.2⟩
  exact (go _ sx).2.2


private theorem find_link (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (hf : ¬ C.HoldsSets G R) :
    ∃ d i, Linked (trial G t d) t (R 3) i ∧
      i ∈ ancestors (under (trial G t d) (insert t (R 3))) (R 2) := by
  classical
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  by_contra hn
  have none (i) (l : Linked G t (R 3) i)
      (p : i ∈ ancestors (under G (insert t (R 3))) (R 2)) : False := by
    obtain ⟨d,ld⟩ := linked_across tb l
    have q := keep_path d ta p
    obtain ⟨j,hj,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp p
    have path : ∀ k ∈ ancestors (under G (insert t (R 3))) (R 2),
        k ≠ t ∧ k ∈ ancestors (under (trial G t d) (insert t (R 3))) (R 2) := by
      apply back_prop
      · exact fun k h => ⟨ne_of_mem_of_not_mem h ta,seed_mem_ancestors _ _ h⟩
      intro c hc k e
      obtain ⟨h,nk⟩ := mem_sdiff.mp e
      have ne := ne_of_mem_of_not_mem (mem_insert_self t (R 3)) nk
      exact ⟨ne.symm,ancestors_parent_closed _ _ hc.2 (mem_sdiff.mpr ⟨keep_edge _ h hc.1 ne.symm,nk⟩)⟩
    exact hn ⟨d,i,ld,(path i p).2⟩
  obtain ⟨a,ha,he⟩ := exposed_of_failure hG hr hv red hf
  rcases he with ⟨i,l,p,q⟩|⟨ty,b,hb,r,p⟩
  · by_cases ty : t ∈ ancestors G {y}
    · exact none i l ((mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,q ty⟩)
    rcases reach_under_or_through {t} p with h|⟨j,hj,_,tj⟩
    · apply none i l
      exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,reach_mono (fun k u e => by
        simpa only [under,mem_sdiff,mem_insert,mem_singleton,not_or] using
          (show u ∈ G k ∧ u ≠ t ∧ u ∉ R 3 from ⟨(mem_sdiff.mp (mem_sdiff.mp e).1).1,
            by simpa using (mem_sdiff.mp e).2,(mem_sdiff.mp (mem_sdiff.mp e).1).2⟩)) h⟩
    obtain rfl := mem_singleton.mp hj
    exact no_linked_inputs hG hr hv red none ((mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,tj⟩) ty
  exact post_inputs hG hr hv red none (causal_start hG hr hv ty)
    ⟨a,ha,r.trans p,fun h => no_desc_B_anc_Y hG hr hv hb r (p.trans h)⟩

private theorem no_ancestor (hG : Acyclic G) (ta : t ∉ A) (ab : Disjoint A B)
    (ha : a ∈ A) (st : Stable G A B t a) (nt : ¬ Reach G a t) :
    a ∉ ancestors G (A.erase a) := by
  intro h
  obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  obtain ⟨ne,hj⟩ := mem_erase.mp hj
  apply ne.symm
  apply stable_sink hG ta ab ha st hj
  exact (reach_cut_last p).resolve_right fun h => nt ((mem_ancestors_singleton_iff _ _ _).mp h)

private theorem root_not (rt : G t = ∅) (at' : a ≠ t) : ¬ Reach G a t := by
  intro q
  rcases q.cases_tail with rfl|⟨i,_,e⟩
  · exact at' rfl
  simp [rt] at e

private theorem noncontact (hG : Acyclic G) (hr : Binding R t y)
    (ha : a ∈ R 2) (st : Stable G (R 2) (R 3) t a) (d : Fin n)
    (act : ¬ DSep (trial G t d) (R 2) {t} (R 3)) :
    DSep (trial G t d) {a} {t} (R 2 \ {a}) := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  have s := tri_sub G t d
  obtain ⟨S,_,h,_⟩ := small_trial (sub_ac hG s) hr rfl rfl ta tb ab ha
    (stable_anti st s) (tri_simple _ _ _) act
  obtain ⟨P,pa,px,cl⟩ := moral_region _ h
  refine sep_coloring P (fun i hi => pa i hi ?_) (fun i hi => px i ?_ ?_) ?_
  · obtain rfl := mem_singleton.mp hi; simp
  · obtain rfl := mem_singleton.mp hi; exact mem_insert_self _ _
  · obtain rfl := mem_singleton.mp hi; exact fun h => ta (mem_sdiff.mp h).1
  intro c hc i hi ni j hj nj
  have h := cl c (lift_anc (J := trial G t d) (fun _ => Subset.rfl)
    (union_subset_union (union_subset_union Subset.rfl (singleton_subset_iff.mpr
      (mem_insert_self _ _))) Subset.rfl) hc)
  exact ⟨h i hi ni j hj nj,h j hj nj i hi ni⟩

private theorem affected (ta : t ∉ A) (ha : a ∈ A)
    (nd : ¬ DSep G {a} {t} (A \ {a})) :
    ∃ (M : BinM G) (x u : State n), (∀ i, i ≠ a → u i = x i) ∧
      marg M.joint (insert t A) x * marg M.joint A u ≠
        marg M.joint (insert t A) u * marg M.joint A x := by
  classical
  by_contra hn
  apply nd
  apply DSep.symm
  rw [← erase_eq]
  have at' := ne_of_mem_of_not_mem ha ta
  apply completeSep (by simpa using at'.symm)
    (disjoint_singleton_left.mpr fun h => ta (mem_of_mem_erase h)) (by simp)
  intro M w
  rw [← insert_eq,insert_erase ha,cond,cond,singleton_union,singleton_union,
    div_eq_div_iff (positive_margin _ _ _).ne' (positive_margin _ _ _).ne']
  have atn : a ∉ insert t (A.erase a) := by simp [at']
  rw [← sum_marg_insert M.joint (notMem_erase a A) w,← sum_marg_insert M.joint atn w,
    insert_comm a t,insert_erase ha,mul_sum,sum_mul]
  apply sum_congr rfl
  intro v _
  exact by_contra fun h => hn ⟨M,w,Function.update w a v,fun _ e => Function.update_of_ne e _ _,h⟩

private theorem unbalanced (hG : Acyclic G) (hr : Binding R t y)
    {i : Fin n} (l : Linked G t (R 3) i)
    (p : i ∈ ancestors (under G (insert t (R 3))) (R 2)) (D : Finset (Fin n)) (dd : D ⊆ {t}) :
    ∃ (N : BinM G) (z : State n), adjusted N (R 2) (R 3) t z ≠
      marg (N.doJoint D z) (R 2) z := by
  by_contra hn
  apply balance_no_link hG hr D _ dd l
  · exact lift_anc (fun c j h => mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,
      fun e => (mem_sdiff.mp h).2 ((show D ∪ R 3 ⊆ insert t (R 3) from by
        rw [← singleton_union]; exact union_subset_union dd Subset.rfl) e)⟩) Subset.rfl p
  intro N x
  have eq : adjusted N (R 2) (R 3) t x = marg (N.doJoint D x) (R 2) x :=
    by_contra fun e => hn ⟨N,x,e⟩
  rw [← eq,adjusted]
  have nn (S V : Finset (Fin n)) (z : State n) : 0 ≤ cond N.joint S V z :=
    (div_pos (positive_margin N (S ∪ V) z) (positive_margin N V z)).le
  exact single_le_sum (s := off (R 3) x) (a := x)
    (fun z _ => mul_nonneg (nn (R 2) (insert t (R 3)) z) (nn (R 3) ∅ z)) (by simp [off])

private theorem do_root (M : BinM G) (rt : ∀ w, M.cpt a w = M.cpt a (fun _ => 0))
    (S : Finset (Fin n)) (ha : a ∈ S) (x : State n) :
    marg M.joint S x = M.cpt a (fun _ => 0) (x a) * marg (M.doJoint {a} x) S x := by
  rw [marg_eq_agree,marg_eq_agree,mul_sum]
  apply sum_congr rfl
  intro w hw
  have e := mem_agree.mp hw a ha
  rw [Model.doJoint,ite_eq_left (by simpa using e),← erase_eq,Model.joint,
    ← mul_prod_erase _ _ (mem_univ a),rt w,e]

private theorem do_sink (hG : Acyclic G) (M : Model G (fun _ => Fin m))
    (nt : a ∉ ancestors G (A.erase a)) (w : Vec n m) :
    marg (M.doJoint {a} w) A w = marg M.joint (A.erase a) w := by
  rw [← marg_no_source hG M nt]
  rw [marg,sum_filter,marg,sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases eq : z a = w a
  · have c : (∀ j ∈ A,z j = w j) ↔ (∀ j ∈ A.erase a,z j = w j) := by
      exact ⟨fun h j hj => h j (mem_of_mem_erase hj),fun h j hj => by
        by_cases ja : j = a
        · rwa [ja]
        exact h _ (mem_erase.mpr ⟨ja,hj⟩)⟩
    split_ifs <;> first | rfl | tauto
  simp [Model.doJoint,eq]

private theorem tri_root {d : Fin n} (ne : d ≠ t)
    (M : BinM (trial G t d)) : ∃ p, ∀ w, M.cpt t w = p :=
  ⟨M.cpt t (fun _ => 0),fun w => M.local_ _ _ _ (by simp [trial,ne])⟩

private theorem bil_ne {p r m n u v s h q : ℝ}
    (dist : u*s ≠ h*m) (nv : v ≠ 0) (nq : q ≠ n) :
    bil p r m q u v * bil p r s n h v ≠ bil p r s q h v * bil p r m n u v := by
  intro e
  have k := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr dist) nv) (sub_ne_zero.mpr nq)
  apply k
  unfold bil at e
  linarith only [e]

private theorem link_bad (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    {i : Fin n} (l : Linked G t B i)
    (p : i ∈ ancestors (under G (insert t B)) A) : ¬ DSep G A {t} B := by
  intro h
  have ib : i ∉ B := by
    refine back_prop (under G (insert t B)) A (fun i => i ∉ B)
      (fun j hj => disjoint_left.mp ab hj) ?_ i p
    exact fun _ _ _ e b => (mem_sdiff.mp e).2 (mem_insert_of_mem b)
  exact link_banned ta tb ab h l ib (lift_anc (fun _ _ e => mem_sdiff.mpr
    ⟨(mem_sdiff.mp e).1,fun k => (mem_sdiff.mp e).2 (mem_insert_of_mem k)⟩) Subset.rfl p)

-- In one coordinate adjustment recovers the marginal of A. In the
-- other it differs from that marginal. Under the coupling, stability
-- therefore forces the treatment odds in the first coordinate to be
-- unchanged when just a varies.
private theorem zip_ratio (hG : Acyclic G) (hr : Binding R t y)
    (ha : a ∈ R 2) (st : Stable G (R 2) (R 3) t a)
    (nt : ¬ Reach G a t) {d i : Fin n}
    (l : Linked (trial G t d) t (R 3) i)
    (p : i ∈ ancestors (under (trial G t d) (insert t (R 3))) (R 2))
    (j : Fin n) (sep : DSep (trial G t j) (R 2) {t} (R 3)) :
    DSep (trial G t j) {a} {t} (R 2 \ {a}) := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  have sj := tri_sub G t j
  have sd := tri_sub G t d
  by_contra nd
  obtain ⟨M,x,u,e,dist⟩ := affected ta ha nd
  obtain ⟨N,z,hq⟩ := unbalanced (sub_ac hG sd) hr l p ∅ (empty_subset _)
  rw [N.doJoint_empty] at hq
  have root : G t = ∅ ∨ (∃ b, ∀ w, (M.lift sj).cpt t w = b) ∨
      (∃ b, ∀ w, (N.lift sd).cpt t w = b) := by
    by_cases jt : j = t
    · have dt : d ≠ t := fun eq => link_bad ta tb ab l p (by rw [eq.trans jt.symm]; exact sep : DSep (trial G t d) (R 2) {t} (R 3))
      exact Or.inr (Or.inr (tri_root dt N))
    exact Or.inr (Or.inl (tri_root jt M))
  obtain ⟨W,b,r,_,lawW,_⟩ := coupled (M.lift sj) (N.lift sd) x z root
  let A := R 2
  let B := R 3
  have ez (w : State n) (wt : w t = x t) :
      marg W.joint A (zipV w z) =
        bil b r (marg M.joint A w) (marg N.joint A z)
          (marg M.joint (insert t A) w) (marg N.joint (insert t A) z) := by
    rw [law_tilt x z t b r M.joint N.joint _ lawW A _ (by rw [fz,wt]) (by rw [sz]),fz,sz]
  have eq (w : State n) (wt : w t = x t) :
      adjusted W A B t (zipV w z) =
        bil b r (marg M.joint A w) (adjusted N A B t z)
          (marg M.joint (insert t A) w) (marg N.joint (insert t A) z) := by
    rw [← adjusted_sep (sub_ac hG sj) ab sep M w]
    exact adj_tilt hG ab tb (M.lift sj) (N.lift sd) W w z b r (by rw [wt]; exact lawW)
  have h := st _ W (zipV x z) (zipV u z) (fun k ne => by simp only [zipV,e _ ne])
  have ut := e t (ne_of_mem_of_not_mem ha ta).symm
  have no := no_ancestor hG ta ab ha st nt
  have den : marg W.joint (A.erase a) (zipV u z) = marg W.joint (A.erase a) (zipV x z) :=
    marg_congr _ _ fun k hk => by simp only [zipV,e _ (ne_of_mem_erase hk)]
  change adjusted W A B t _ * (marg (W.doJoint {a} _) A _ / marg W.joint A _) =
    adjusted W A B t _ * (marg (W.doJoint {a} _) A _ / marg W.joint A _) at h
  rw [do_sink hG W no,do_sink hG W no,den,← mul_div_assoc,← mul_div_assoc,
    div_eq_div_iff (positive_margin _ _ _).ne' (positive_margin _ _ _).ne',
    mul_right_comm,mul_right_comm (adjusted W A B t (zipV u z))] at h
  have cross := mul_right_cancel₀ (positive_margin W _ _).ne' h
  rw [eq x rfl,eq u ut,ez x rfl,ez u ut] at cross
  exact bil_ne dist (positive_margin N _ _).ne' hq cross

private theorem root_path (hG : Acyclic G) (ta : t ∉ A) (ab : Disjoint A B)
    (ha : a ∈ A) (st : Stable G A B t a) (q : Reach G a t) :
    ¬ DSep (trial G t t) {a} {t} (A \ {a}) ∧
    ¬ DSep (bar (trial G t t) {a}) {a} {t} (A \ {a}) := by
  have p : Reach (trial G t t) a t := by
    rw [tri_in,← mem_ancestors_singleton_iff,cutAnc _ (mem_singleton_self _)]
    exact (mem_ancestors_singleton_iff _ _ _).mpr q
  have b (J : Graph (Fin n)) (s : J.Sub (trial G t t)) (r : Reach J a t) :
      ¬ DSep J {a} {t} (A \ {a}) := by
    intro h
    obtain ⟨P,pa,pt,cl⟩ := moral_region _ h
    have path {i} (ai : Reach J a i) (it : Reach J i t) : P i ∧ i ∉ A \ {a} := by
      have no {j} (aj : Reach J a j) : j ∉ A \ {a} := by
        intro m
        obtain ⟨ja,ne⟩ := mem_sdiff.mp m
        apply ne
        rw [mem_singleton]
        exact (stable_sink hG ta ab ha st ja (by rw [← tri_in]; exact reach_mono s aj)).symm
      induction ai with
      | refl => exact ⟨pa _ (mem_singleton_self _) (by simp),by simp⟩
      | @tail i j ai e ih =>
        have h := ih (it.head e)
        have m := (mem_ancestors_iff_reaches J ({a} ∪ {t} ∪ (A \ {a})) j).mpr
          ⟨t,by simp,it⟩
        exact ⟨cl j m _ (mem_insert_of_mem e) h.2 _ (mem_insert_self _ _) (no (ai.tail e)) h.1,no (ai.tail e)⟩
    exact pt _ (mem_singleton_self _) (path r .refl).2 (path r .refl).1
  refine ⟨b _ (fun _ => Subset.rfl) p,b _ (fun i => by
    unfold bar; split; exact empty_subset _; exact Subset.rfl) ?_⟩
  have lift {i} (r : Reach (trial G t t) a i) : Reach (bar (trial G t t) {a}) a i := by
    induction r with
    | refl => exact .refl
    | @tail i j _ e ih =>
      by_cases h : j = a
      · subst j; exact .refl
      exact ih.tail (by simpa [bar,h] using e)
  exact lift p

private theorem do_scale (hG : Acyclic G) (ta : t ∉ A) (ab : Disjoint A B)
    (ha : a ∈ A) (st : Stable G A B t a) (nt : ¬ Reach G a t)
    (sep : DSep G {a} {t} (A \ {a})) (N : BinM G) (z : State n) :
    ∃ c : ℝ, 0 < c ∧
      marg N.joint A z = c * marg (N.doJoint {a} z) A z ∧
      marg N.joint (insert t A) z = c * marg (N.doJoint {a} z) (insert t A) z := by
  have e := no_ancestor hG ta ab ha st nt
  have at' := ne_of_mem_of_not_mem ha ta
  have eq : (insert t A).erase a = insert t (A.erase a) := by
    ext i; simp only [mem_erase,mem_insert]; grind
  have e' : a ∉ ancestors G ((insert t A).erase a) := by
    rw [eq]
    intro h
    obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    rcases mem_insert.mp hi with rfl|hi
    · exact nt p
    exact e ((mem_ancestors_iff_reaches _ _ _).mpr ⟨i,hi,p⟩)
  rw [← erase_eq] at sep
  refine ⟨cond N.joint {a} (A.erase a) z,div_pos (positive_margin _ _ _) (positive_margin _ _ _),?_,?_⟩
  · rw [do_sink hG _ e,cond,← insert_eq,insert_erase ha,div_mul_cancel₀ _ (positive_margin _ _ _).ne']
  rw [do_sink hG _ e',eq,← globalMarkov hG N sep,cond,← insert_eq,← insert_eq,
    insert_comm a t,insert_erase ha,div_mul_cancel₀ _ (positive_margin _ _ _).ne']

private theorem bil_scale (b r m n u v s c : ℝ) :
    bil b r (s*m) (c*n) (s*u) (c*v) = s*c*bil b r m n u v := by
  unfold bil; ring

private theorem bil_ne2 {b r m u v s h q : ℝ}
    (dist : u*s ≠ h*m) (nq : v ≠ r*q) :
    bil b r m q u v * s ≠ bil b r s q h v * m := by
  intro e
  have k := mul_ne_zero (sub_ne_zero.mpr dist) (sub_ne_zero.mpr nq)
  apply k
  unfold bil at e
  linarith only [e]

-- When a reaches t, use the incoming trial with a made a root. Here
-- the intervention at a can change the other members of A through t.
-- The comparison is with adjustment for do(t) in the second coordinate.
private theorem zip_ancestor (hG : Acyclic G) (hr : Binding R t y)
    (ha : a ∈ R 2) (st : Stable G (R 2) (R 3) t a)
    (at' : Reach G a t) {d i : Fin n}
    (l : Linked (trial G t d) t (R 3) i)
    (p : i ∈ ancestors (under (trial G t d) (insert t (R 3))) (R 2)) : False := by
  classical
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  let A := R 2
  let B := R 3
  let I := trial G t t
  let J := bar I {a}
  have sj : J.Sub I := by
    intro i; unfold J bar
    split; exact empty_subset _; exact Subset.rfl
  have si := tri_sub G t t
  have sg : J.Sub G := fun i => Subset.trans (sj i) (si i)
  have ac := sub_ac hG si
  have sd := tri_sub G t d
  have adn := sub_ac hG sd
  obtain ⟨noI,noJ⟩ := root_path hG ta ab ha st at'
  have sep : DSep I A {t} B := by
    by_contra h
    exact noI (noncontact hG hr ha st t h)
  have act := link_bad ta tb ab l p
  have dt : d ≠ t := fun e => act (by rw [e]; exact sep)
  have rt : trial G t d t = ∅ := by simp [trial,dt]
  obtain ⟨M,x,u,e,dist⟩ := affected ta ha noJ
  obtain ⟨N,z,hq⟩ := unbalanced adn hr l p {t} Subset.rfl
  have nt := noncontact hG hr ha st d act
  have ne := ne_of_mem_of_not_mem ha ta
  obtain ⟨c,hc,cn,ct⟩ := do_scale adn ta ab ha (stable_anti st sd) (root_not rt ne) nt N z
  have root : ∀ w, M.cpt a w = M.cpt a (fun _ => 0) := fun w =>
    M.local_ _ _ _ (by simp [bar])
  obtain ⟨W,b,r,rr,lawW,lawD⟩ := coupled (t := t) (M.lift sg) (N.lift sd) x z
    (Or.inr (Or.inr (tri_root dt N)))
  have diff : marg N.joint (insert t A) z ≠ r * adjusted N A B t z := by
    rcases rr with rfl|rN
    · rw [zero_mul]; exact (positive_margin N _ _).ne'
    have val : N.cpt t (fun _ => 0) (z t) = r := rN _
    have f := do_root (a := t) N (fun w => N.local_ _ _ _ (by simp [rt]))
      _ (mem_insert_self t A) z
    have q : marg (N.doJoint {t} z) (insert t A) z = marg (N.doJoint {t} z) A z := by
      rw [marg,sum_filter,marg,sum_filter]
      apply sum_congr rfl
      intro v _
      by_cases ht : v t = z t <;> simp [Model.doJoint,ht]
    rw [f,q,val]
    exact fun g => hq (mul_left_cancel₀ (val ▸ (N.pos t (fun _ => 0) (z t)).ne') g).symm
  let m (w : State n) := marg M.joint A w
  let v (w : State n) := marg M.joint (insert t A) w
  let f (w : State n) := M.cpt a (fun _ => 0) (w a)
  have pos (w) : 0 < f w := M.pos _ _ _
  have scale (w : State n) (wt : w t = x t) :
      marg W.joint A (zipV w z) =
        f w * c * marg (W.doJoint {a} (zipV w z)) A (zipV w z) := by
    have g := lawD a ne (zipV w z)
    rw [law_tilt x z t b r M.joint N.joint _ lawW A _ (by rw [fz,wt]) (by rw [sz]),
      law_tilt x z t b r (M.doJoint {a} (fstV (zipV w z))) (N.doJoint {a} (sndV (zipV w z)))
        _ g A _ (by rw [fz,wt]) (by rw [sz]),fz,sz,do_root M root A ha w,
      do_root M root _ (mem_insert_of_mem ha) w,cn,ct,bil_scale]
  have eq (w : State n) (wt : w t = x t) :
      truncRatio W A B t a (zipV w z) =
        bil b r (m w) (adjusted N A B t z) (v w) (marg N.joint (insert t A) z) / (f w * c) := by
    have val : adjusted W A B t (zipV w z) =
        bil b r (m w) (adjusted N A B t z) (v w) (marg N.joint (insert t A) z) := by
      have mw : adjusted (M.lift sg) A B t w = m w := adjusted_sep ac ab sep (M.lift sj) w
      rw [adj_tilt hG ab tb (M.lift sg) (N.lift sd) W w z b r (by rw [wt]; exact lawW),mw]
      rfl
    have pn := (positive_margin W A (zipV w z)).ne'
    rw [scale w wt] at pn
    rw [truncRatio,val,scale w wt,← mul_div_assoc,mul_div_mul_right _ _ (right_ne_zero_of_mul pn)]
  have h := st _ W (zipV x z) (zipV u z) (fun k nk => by simp only [zipV,e _ nk])
  rw [eq x rfl,eq u (e _ ne.symm),div_eq_div_iff (mul_pos (pos x) hc).ne'
    (mul_pos (pos u) hc).ne',← mul_assoc,← mul_assoc] at h
  have cross := mul_right_cancel₀ hc.ne' h
  have mac := sub_ac hG sg
  have sink : a ∉ ancestors J (A.erase a) := by
    intro h
    obtain ⟨k,hk,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    obtain ⟨nk,hk⟩ := mem_erase.mp hk
    apply nk.symm
    exact stable_sink hG ta ab ha st hk (by rw [← tri_in]; exact reach_mono sj q)
  have mx (w : State n) : m w = f w * marg M.joint (A.erase a) w := by
    unfold m
    rw [do_root M root A ha w,do_sink mac M sink]
  have eu := marg_congr M.joint (A.erase a) (z := u) (z' := x)
    (fun k hk => e _ (ne_of_mem_erase hk))
  apply bil_ne2 (b := b) dist diff
  change bil b r (m x) _ (v x) _ * m u = bil b r (m u) _ (v u) _ * m x
  have last := congrArg (· * marg M.joint (A.erase a) x) cross
  rw [mul_assoc,mul_assoc _ (f x),← eu,← mx u,eu,← mx x] at last
  exact last

theorem necessary : Formula.SetNecessary F (C.pruned D) := by
  apply necessary_of_post
  intro n G hG R t y hr hv red _
  by_contra hf
  obtain ⟨a,ha,st,_⟩ := muted_structure hG hr hv red hf
  obtain ⟨d,i,l,p⟩ := find_link hG hr hv red hf
  by_cases at' : Reach G a t
  · exact zip_ancestor hG hr ha st at' l p
  exact assemble hG hr red ha st (zip_ratio hG hr ha st at' l p)

end Obstacles

end StepOne

section StepOneTransfer
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- Under W_1 the original and first simpler formula agree model by model. -/
theorem eval_of_W1 (hG : Acyclic G) (hr : Binding R t y)
    (hw : W_1.HoldsSets G R) {card : Fin n → ℕ}
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = (StepOne.F.bindSets R).eval M.joint x := by
  have hs : DSep G {y} {t} (R 2) := by
    simpa [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment, hr.outcome] using hw
  obtain ⟨hty, hta, _, _, _, _⟩ := apart hr
  rw [eval_score21 hr, StepOne.eval_score hr]
  have hm (z : ∀ i, Fin (card i)) := response_of_W1 hG M hta hty.symm hs z
  simp only [score21, StepOne.score, hm, union_comm (R 3) {t}, singleton_union]

/-- Under W_1 the first whole-set step satisfies its exact condition. -/
theorem condition_of_W1 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hw : W_1.HoldsSets G R) :
    (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1)) n G R := by
  have valid : SetFormula.ValidAll G (StepOne.F.bindSets R) t y := by
    intro card M x
    rw [← eval_of_W1 hG hr hw, hv card M x]
  have hc := StepOne.necessary n G hG R t y hr valid
  have identity : regroup ![[0], [1], [2], [3]] R = R := by
    funext j
    have cases4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases cases4 j with rfl|rfl|rfl|rfl <;> simp [regroup, roleUnion]
  refine ⟨hw, ?_⟩
  rw [identity]
  exact hc

/-- Necessity is proved in full for the W_1 branch. -/
theorem necessary_when_W1 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hw : W_1.HoldsSets G R) :
    H n G R := by
  exact GraphCond.Pruned.base R (Or.inr (Or.inl (condition_of_W1 hG hr hv hw)))

end StepOneTransfer

namespace FrontDoor
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y k : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
abbrev X (n : ℕ) := Fin n → Fin 2

theorem pos (M : Net G) (S : Finset (Fin n)) (z : X n) : 0 < marg M.joint S z :=
  marg_pos (fun w => (prod_pos (fun i _ => M.pos i w (w i))).le) S (prod_pos (fun i _ => M.pos i z _))
-- Composition and contraction for singleton endpoints.
theorem unite {a b c : Fin n}
    (hg : Acyclic G) (h : DSep G {a} {b} Z) (e : DSep G {a} {c} Z) :
    DSep G {a} {b,c} Z := by
  apply complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  have d : DSep G {i} {j} Z := by
    rcases mem_insert.mp hj with rfl|p
    · exact h
    · rwa [mem_singleton.mp p]
  have q := markov hg M d (nil (Fin n))
  simp only [cond,singleton_union] at q
  rw [div_eq_div_iff (massPos M _ _) (massPos M _ _)] at q
  exact sub_eq_zero.mpr q

theorem byCond {a b : Fin n} (hg : Acyclic G)
    (h : ∀ M : Net G, cond M.joint {a} (insert b Z) (nil _) =
        cond M.joint {a} Z (nil _)) : DSep G {a} {b} Z := by
  apply complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  obtain rfl := mem_singleton.mp hj
  have q := h M
  simp only [cond,singleton_union] at q
  rw [div_eq_div_iff (massPos M _ _) (massPos M _ _)] at q
  exact sub_eq_zero.mpr q

theorem addCond {a b c : Fin n} (hg : Acyclic G)
    (h : DSep G {a} {b} Z)
    (e : DSep G {a} {c} Z ∨ DSep G {a} {c} (insert b Z)) :
    DSep G {a} {b} (insert c Z) := by
  rcases e with e|e
  · have s := unite hg h e
    apply byCond hg
    intro M
    have p := markov hg M s (nil _)
    have q := markov hg M e (nil _)
    simp only [insert_union,singleton_union] at p q
    exact p.trans q.symm
  · have d : DSep G {a} {c} Z := by
      apply byCond hg
      intro M
      have eq (x : X n) : cond M.joint {a} (insert b (insert c Z)) x =
          cond M.joint {a} Z x := by
        rw [insert_comm,← singleton_union,markov hg M e,← singleton_union,markov hg M h]
      by_cases hb : b ∈ insert c Z
      · simpa only [insert_eq_of_mem hb] using eq (nil _)
      by_cases ba : b = a
      · subst b
        by_cases ha : a ∈ Z
        · simp [cond,ha,massPos M,div_self]
        exact (noSelf ha M (by
          have hh := markov hg M h (nil _)
          simp only [cond,singleton_union] at hh
          exact sub_eq_zero.mpr ((div_eq_div_iff (massPos M _ _) (massPos M _ _)).mp hh))).elim
      have u := cond_total M.joint (v := a) hb (Ne.symm ba) (nil _) (fun _ => pos M _ _)
      have hb' := (not_or.mp (mt mem_insert.mpr hb)).2
      simp only [eq,condEq M.joint (show b ∉ ({a} : Finset _) ∪ Z by simp [ba,hb']),
        ← sum_mul,sum_cond_one M.joint hb _ (pos M _ _),one_mul] at u
      exact u
    apply byCond hg
    intro M
    rw [insert_comm,← singleton_union,markov hg M e,← singleton_union,markov hg M h]
    exact (by simpa only [singleton_union] using (markov hg M d (nil _)).symm)

theorem barSub (G : Graph (Fin n)) (S : Finset (Fin n)) : (bar G S).Sub G := by
  intro i
  unfold bar
  split <;> simp

end
end FrontDoor

section FrontDoorTransfer
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem mem_off21 {card : Fin n → ℕ} {U : Finset (Fin n)}
    {z x : ∀ i, Fin (card i)} : z ∈ off U x ↔ ∀ i ∉ U, z i = x i := by
  simp only [off,mem_filter,mem_univ,true_and]

private theorem sep_subsets21 {X Y Z X' Y' : Finset (Fin n)}
    (h : DSep G X Y Z) (hx : X' ⊆ X) (hy : Y' ⊆ Y) : DSep G X' Y' Z := by
  classical
  exact ⟨restrictDir h.1 hx hy Subset.rfl
      (union_subset_union (union_subset_union hx hy) Subset.rfl),
    restrictDir h.2 hy hx Subset.rfl
      (union_subset_union (union_subset_union hy hx) Subset.rfl)⟩

private theorem sep_anti21 {K : Graph (Fin n)} {X Y Z : Finset (Fin n)}
    (sub : K.Sub G) (h : DSep G X Y Z) : DSep K X Y Z := by
  classical
  apply transferSep h
  have an {U : Finset (Fin n)} : ancestors K U ⊆ ancestors G U := by
    intro i hi
    obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hi
    exact anc_iff_reaches.mpr ⟨w,hw,reaches_sub sub p⟩
  intro i j _ _ e
  refine ⟨an e.1,an e.2.1,?_⟩
  rcases e.2.2 with p|p|⟨k,hk,p,q⟩
  · exact .inl (sub i p)
  · exact .inr (.inl (sub j p))
  · exact .inr (.inr ⟨k,an hk,sub k p,sub k q⟩)

end FrontDoorTransfer

section DirectedObstruction21
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    {card : Fin n → ℕ}

/-- Averaging the observational response without covariates gives the outcome marginal. -/
theorem response_empty21 (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    (hty : t ≠ y) (x : ∀ i, Fin (card i)) :
    response M.joint ∅ t y x = marg M.joint {y} x := by
  classical
  have eq := sum_total_set M (U := {y}) (B := {t}) (D := ∅) (by simp [hty]) x
  rw [← insert_empty_eq,sum_off_insert (notMem_empty t),off_empty,sum_singleton] at eq
  simpa only [response,empty_union,union_empty,insert_empty_eq,cond,div_one,
    marg_empty,← M.doJoint_empty x,M.sum_doJoint hG] using eq

/-- One-element value spaces for all members of A erase that role from the formula. -/
theorem score21_trivialA (hG : Acyclic G) (hr : Binding R t y)
    {card : Fin n → ℕ} (hA : ∀ i ∈ R 2, card i = 1)
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = marg M.joint {y} x := by
  classical
  obtain ⟨ty,hta,_,hya,hyb,ab⟩ := apart hr
  have same (i : Fin n) (hi : i ∈ R 2) (u v : Fin (card i)) : u = v :=
    (show Subsingleton (Fin (card i)) by rw [hA i hi]; infer_instance).elim _ _
  have he (S : Finset (Fin n)) (w : ∀ i, Fin (card i)) :
      marg M.joint (S ∪ R 2) w = marg M.joint S w := by
    unfold marg
    apply sum_congr _ (fun _ _ => rfl)
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_union,or_imp,forall_and]
    exact and_iff_left fun i hi => same i hi _ _
  have resp (w : ∀ i, Fin (card i)) :
      response M.joint (R 2) t y w = marg M.joint {y} w := by
    rw [← response_empty21 hG M ty]
    unfold response
    apply sum_congr rfl
    intro u _
    congr 1
    rw [cond,cond,empty_union,
      show ({y} : Finset (Fin n)) ∪ (R 2 ∪ {t}) = ({y} ∪ {t}) ∪ R 2 by ac_rfl,
      union_comm (R 2) {t},he,he]
  rw [eval_score21 hr,score21]
  simp only [union_comm (R 3) ({t} : Finset (Fin n)),singleton_union]
  rw [← one_mul (marg _ _ x),← StepOne.weight_sum M.joint (StepOne.joint_pos M) hta ab x,
    sum_mul]
  apply sum_congr rfl
  intro z hz
  rw [resp,mul_assoc]
  congr 2
  exact marg_congr _ _ (by
    intro i hi
    have iy : i = y := mem_singleton.mp hi
    subst i
    exact (mem_off21.mp hz) y (by simp [hya,hyb]))

/-- Validity forces every directed treatment-outcome path to pass through A. -/
theorem no_directed_bypass21 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    t ∉ ancestors (under G (R 2)) {y} := by
  classical
  intro hpath
  obtain ⟨hty,hta,_,hya,_,_⟩ := apart hr
  let A := R 2
  let K := under G A
  have sub : K.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hK := acyclic_subgraph hG sub
  obtain ⟨W⟩ := StepOne.copyWitness K t A hta
    (fun i j hi hj => (mem_sdiff.mp hj).2 hi)
  let M := W.model
  let x := W.x
  have hm (b : Fin 2) : (1 / 2 : ℝ) < M.doJoint {t} (x b) (x b) :=
    (by norm_num : (1 / 2 : ℝ) < 15 / 16).trans (W.rootMass b)
  let z := Function.update (x 0) y (x 1 y)
  have hzy : z y = x 1 y := Function.update_self y (x 1 y) (x 0)
  have hzt : z t = x 0 t := Function.update_of_ne hty (x 1 y) (x 0)
  have diff : x 0 y ≠ x 1 y :=
    W.different y hya (StepOne.iterParents_path K y _ hpath)
  have left : (1 / 2 : ℝ) < M.effect t y (x 1) := by
    apply (hm 1).trans_le
    exact Finset.single_le_sum (f := M.doJoint {t} (x 1))
      (fun w _ => M.doJoint_nonneg _ _ w) (by simp)
  have right : M.effect t y z < (1 / 2 : ℝ) := by
    unfold Model.effect
    rw [M.doJoint_congr {t} (x0' := x 0) (by simpa using hzt)]
    convert StepOne.marginal_lt_of_outside (M.doJoint {t} (x 0)) (M.doJoint_nonneg _ _)
      (M.sum_doJoint hK _ _) {y} z (x 0) (by simpa [hzy] using diff) (hm 0) using 1
    norm_num
  have v0 := ((hv W.card).anti sub) M z
  have v1 := ((hv W.card).anti sub) M (x 1)
  rw [score21_trivialA hK hr W.oneCard] at v0 v1
  have e : marg M.joint {y} z = marg M.joint {y} (x 1) :=
    marg_congr _ _ (by simpa using hzy)
  change _ = M.effect t y z at v0
  change _ = M.effect t y (x 1) at v1
  linarith

end DirectedObstruction21


namespace StepOne

section
variable {n m : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y a : Fin n} {A B H : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
-- Use a likely assignment for each marginal. Either conditional
-- may require an unlikely table entry, provided that its conditioning
-- event also requires such an entry. A single summand then gives a
-- positive lower bound, while every interventional term is small.
private theorem rare21 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape21.F.bindSets R) t y)
    (good : Fin n → State n → Fin 4 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 3)
    (w₀ wB w₁ w₂ : State n)
    (hcopy : w₀ t = w₂ t)
    (hB : ∀ i ∈ R 3, wB i = w₁ i)
    (hA : ∀ i ∈ R 2, w₂ i = w₁ i)
    (h₀ : ∀ i, good i w₀ (w₀ i)) (hb : ∀ i, good i wB (wB i))
    (p q : Fin n)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (h₂ : ∀ i, i ≠ q → good i w₂ (w₂ i))
    (c₁ : good p w₁ (w₁ p) ∨ ∀ x, (∀ i ∈ insert t (R 3), x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₂ : good q w₂ (w₂ q) ∨ ∀ x, (∀ i ∈ insert t (R 2), x i = w₂ i) → (∀ i, good i x (x i)) → False)
    (c₃ : ∀ x, x t = w₁ t → x y = w₂ y → (∀ i, i ≠ t → good i x (x i)) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/4 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let e := min 1 ((L*L*L*L) / (N*N*N) / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos (mul_pos (mul_pos hl hl) hl) hl) (mul_pos (mul_pos hn hn) hn)))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*N*N*e < L*L*L*L := by
    rw [mul_comm, ← lt_div_iff₀ (mul_pos (mul_pos hn hn) hn)]
    exact (min_le_right _ _).trans_lt (half_lt_self (by
      exact div_pos (mul_pos (mul_pos (mul_pos hl hl) hl) hl) (mul_pos (mul_pos hn hn) hn)))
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
  have lo₀ (w₀ : State n) (h₀ : ∀ i, good i w₀ (w₀ i)) : L ≤ M.joint w₀ := by
    have eq : L = ∏ _i : Fin n, (1/4 : ℝ) := by simp [L]
    rw [eq]
    exact prod_le_prod₀ (by intros; norm_num) (fun i _ => low i w₀ (h₀ i))
  have up (P : State n → ℝ) (S : Finset (Fin n)) (z : State n)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ e) : marg P S z ≤ N * e := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, e := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : State n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
      _ = _ := by simp [N]
  obtain ⟨hty,_,_,hya,hyb,_⟩ := apart hr
  let z := Function.update w₁ y (w₂ y)
  have hz (i : Fin n) (h : i ≠ y) : z i = w₁ i := Function.update_of_ne h _ _
  have ht : z t = w₁ t := hz t hty
  have hy : z y = w₂ y := Function.update_self _ _ _
  have zA (i) (h : i ∈ R 2) := hz i (ne_of_mem_of_not_mem h hya)
  have zB (i) (h : i ∈ R 3) := hz i (ne_of_mem_of_not_mem h hyb)
  have zT (i) (h : i ∈ insert t (R 3)) : z i = w₁ i := by
    rcases mem_insert.mp h with rfl | h
    · exact ht
    · exact zB _ h

  have zS (i) (h : i ∈ R 2 ∪ R 3) : z i = w₁ i :=
    (mem_union.mp h).elim (zA i) (zB i)
  have u₃ : M.effect t y z ≤ N * e := by
    apply up
    intro w hw
    unfold Model.doJoint
    split
    next hh =>
      exact upper w _ fun h => c₃ w ((hh t (by simp)).trans ht)
        ((hw y (by simp)).trans hy) (fun i hi => h i (by simp [hi]))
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
  have l₁ : L / N ≤ cond M.joint (R 2) (insert t (R 3)) z := by
    refine bound z _ _ w₁ p ?_ h₁ (c₁.imp_right ?_)
    · intro i hi
      exact (mem_union.mp hi).elim (fun h => (zA i h).symm) (fun h => (zT i h).symm)
    · exact fun h w hw => h w fun i hi => (hw i hi).trans (zT _ hi)
  let z' := Function.update z t (w₂ t)
  have ez (i) (hi : i ∈ insert t (R 2)) : z' i = w₂ i := by
    by_cases e : i = t
    · simp [z',e]
    have his := (mem_insert.mp hi).resolve_left e
    rw [show z' i = z i from Function.update_of_ne e _ _,zA i his,hA i his]
  have l₂ : L / N ≤ cond M.joint {y} (insert t (R 2)) z' := by
    refine bound z' _ _ w₂ q ?_ h₂ (c₂.imp_right ?_)
    · intro i hi
      rcases mem_union.mp hi with h|h
      · obtain rfl := mem_singleton.mp h
        exact (Eq.trans (Function.update_of_ne hty.symm _ _) hy).symm
      exact (ez i h).symm
    · exact fun h w hw => h w fun i hi => (hw i hi).trans (ez _ hi)

  have lt' : L ≤ marg M.joint {t} z' := by
    refine (lo₀ w₀ h₀).trans (lm z' _ _ ?_)
    intro i hi
    obtain rfl := mem_singleton.mp hi
    exact hcopy.trans (ez _ (mem_insert_self _ _)).symm
  have lb' : L ≤ marg M.joint (R 3) z :=
    (lo₀ wB hb).trans (lm z _ _ (fun i hi => (hB i hi).trans (zB i hi).symm))
  have hval := hv (fun _ => 4) M z
  rw [Shape21.eval_score21 hr, score21, union_comm (R 3) {t},singleton_union] at hval
  have nn (S H : Finset (Fin n)) (w : State n) : 0 ≤ cond M.joint S H w :=
    (div_pos (positive_margin _ _ _) (positive_margin _ _ _)).le
  have nnI (w : State n) : 0 ≤ response M.joint (R 2) t y w :=
    sum_nonneg fun u _ => mul_nonneg (nn _ _ _) (nn _ _ _)
  have ll : L * (L / N) ≤ response M.joint (R 2) t y z := by
    unfold response
    rw [union_comm (R 2) {t},singleton_union]
    apply le_trans _ (single_le_sum (fun u _ => mul_nonneg (nn _ _ _) (nn _ _ _))
      (mem_univ (w₂ t)))
    change _ ≤ cond M.joint {t} ∅ z' * _
    rw [cond, union_empty, show marg M.joint ∅ z' = 1 by
      rw [marg_empty, ← M.doJoint_empty z, M.sum_doJoint hG], div_one]
    exact mul_le_mul lt' l₂ (div_pos hl hn).le (positive_margin _ _ _).le
  have bad : L / N * (L * (L * (L / N))) ≤ N * e := by
    apply le_trans _ u₃
    rw [← hval]
    apply le_trans _ (single_le_sum (fun w _ => mul_nonneg (nn _ _ _)
      (mul_nonneg (nn _ _ _) (nnI w))) (show z ∈ off (R 2 ∪ R 3) z by simp [off]))
    have lB : L ≤ cond M.joint (R 3) ∅ z := by
      rw [cond, union_empty, show marg M.joint ∅ z = 1 by
        rw [marg_empty, ← M.doJoint_empty z, M.sum_doJoint hG], div_one]
      exact lb'
    exact mul_le_mul l₁ (mul_le_mul lB ll (mul_pos hl (div_pos hl hn)).le (nn _ _ _))
      (mul_pos hl (mul_pos hl (div_pos hl hn))).le (nn _ _ _)
  rw [← mul_div_assoc,← mul_div_assoc,div_mul_div_comm,div_le_iff₀ (mul_pos hn hn)] at bad
  linarith only [small,bad]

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

-- Each good family (other than the default value 3) must agree with
-- one of three assignments, including all its parents.
private def Fits (G : Graph (Fin n)) (w : State n) (i : Fin n) (x : State n) (v : Fin 4) :=
  v = w i ∧ ∀ j ∈ G i, x j = w j

private theorem family {w x : State n} {i : Fin n} (h : Fits G w i x (x i))
    (j : Fin n) (hj : j ∈ insert i (G i)) : x j = w j := by
  rcases mem_insert.mp hj with rfl|hj
  · exact h.1
  exact h.2 _ hj

private theorem fits_local {i : Fin n} {x x' : State n} (h : ∀ j ∈ G i, x j = x' j)
    (v : Fin 4) (w : State n) : Fits G w i x v = Fits G w i x' v := by
  unfold Fits
  congr 1
  exact propext (forall₂_congr fun j hj => by rw [h j hj])

-- Start in a family containing t, and continue off the observed set Z
-- in its ancestral moral graph.
private def Touch (G : Graph (Fin n)) (t : Fin n) (Z : Finset (Fin n)) (i : Fin n) :=
  ∃ c ∈ ancestors G Z, t ∈ insert c (G c) ∧
    ∃ p ∈ insert c (G c), p ∉ Z ∧
      ∀ P, P p → ClosedOn G Z P → P i

private theorem touch_seed {Z : Finset (Fin n)} {c i : Fin n}
    (hc : c ∈ ancestors G Z) (ht : t ∈ insert c (G c))
    (hi : i ∈ insert c (G c)) (ni : i ∉ Z) : Touch G t Z i :=
  ⟨c,hc,ht,i,hi,ni,fun _ h _ => h⟩

private theorem touch_step {Z : Finset (Fin n)} {c i j : Fin n}
    (hc : c ∈ ancestors G Z) (hi : i ∈ insert c (G c)) (ni : i ∉ Z)
    (hj : j ∈ insert c (G c)) (nj : j ∉ Z)
    (h : Touch G t Z i) : Touch G t Z j := by
  obtain ⟨k,hk,ht,p,hp,np,l⟩ := h
  exact ⟨k,hk,ht,p,hp,np,fun P hP cl => (cl c hc i hi ni j hj nj).mp (l P hP cl)⟩

private theorem active_closed (G : Graph (Fin n)) (S : Finset (Fin n)) (t : Fin n) :
    ClosedOn G (insert t S) (Active G S {t}) := by
  intro c hc i hi ni j hj nj
  have h : c ∈ ancestors G (S ∪ {t}) := by rwa [union_singleton]
  have it : i ∉ ({t} : Finset _) := fun e => ni (by simp [mem_singleton.mp e])
  have jt : j ∉ ({t} : Finset _) := fun e => nj (by simp [mem_singleton.mp e])
  exact ⟨active_step h hi it hj jt,active_step h hj jt hi it⟩

-- When the two contacts are in one component, the treatment value
-- read by the outcome is chosen to differ from the intervention.
private theorem no_touch (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape21.F.bindSets R) t y) {u : Fin n}
    (ha : Active G (R 2) {t} u)
    (hy : Reaches (under G (insert t (R 2))) u y)
    (h : Touch G t (insert t (R 2)) u) : False := by
  classical
  obtain ⟨hty,htA,htB,hyA,hyB,hab⟩ := apart hr
  let A := R 2
  let B := R 3
  let X := insert t B
  let Z := insert t (A)
  obtain ⟨c,hc,tc,p,pc,np,link⟩ := h
  have ap : Active G (A) {t} p := by
    by_contra hn
    exact link (fun i => ¬ Active G (A) {t} i) hn
      (fun d hd i hi ni j hj nj => not_congr (active_closed G (A) t d hd i hi ni j hj nj)) ha
  let w₀ : State n := fun _ => 0
  let w₁ : State n := fun _ => 1
  let w₂ : State n := fun i => if i = t then 0 else if i ∈ A then 1 else 2
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ Fits G w₀ i x v ∨ Fits G w₁ i x v ∨
      (i ≠ u ∧ Fits G w₂ i x v)
  have z0 (i) (_hi : i ∉ Z) : w₀ i = 0 := rfl
  have z2 (i) (hi : i ∉ Z) : w₂ i = 2 := by
    simp [Z,not_or] at hi
    simp [w₂,hi]
  have only2 (x : State n) (i : Fin n) (hg : good i x (x i)) (e : x i = 2) :
      i ≠ u ∧ Fits G w₂ i x (x i) := by
    rcases hg with h|h|h|h
    · rw [e] at h; contradiction
    · have he := e.symm.trans h.1
      simp [w₀] at he
    · have he : (2 : Fin 4) = 1 := e.symm.trans h.1
      contradiction
    · exact h
  refine rare21 hG hr hv good ?_ (fun _ _ => Or.inl rfl) w₀ w₁ w₁ w₂
    (by simp [w₀,w₂]) (fun _ _ => rfl)
    (fun i hi => by
      have ne := ne_of_mem_of_not_mem hi (by simp [htA] : t ∉ R 2)
      simp only [w₂,w₁,ite_eq_right ne,ite_eq_left (show i ∈ A from hi)])
    (fun _ => Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩))
    (fun _ => Or.inr (Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩))) p u
    (fun _ e => Or.inr (Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)))
    (fun _ e => Or.inr (Or.inr (Or.inr ⟨e,rfl,fun _ _ => rfl⟩))) ?_ ?_ ?_
  · intro i x x' h
    funext v
    simp only [good,fits_local h]
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)))
  · right; intro x h hx
    have xt : x t = 0 := (h t (mem_insert_self _ _)).trans (by simp [w₂])
    have nd : ∀ i ∈ ancestors G Z, x i ≠ 3 := by
      apply back_prop
      · intro i hi; rw [h i hi]; unfold w₂; split_ifs <;> decide
      intro i hi j hj
      rcases hx i with hd|h0|h1|h2
      · exact (hi hd).elim
      · rw [h0.2 _ hj]; decide
      · rw [h1.2 _ hj]; decide
      · rw [h2.2.2 _ hj]; unfold w₂; split_ifs <;> decide
    have nz : x p ≠ 0 := by
      apply ap (fun i => x i ≠ 0)
      · intro a ha
        rw [h a (mem_insert_of_mem ha)]
        have ne := ne_of_mem_of_not_mem ha (by simp [A,htA] : t ∉ A)
        simp only [w₂,ite_eq_right ne,ite_eq_left ha]; decide
      intro d hd i hi ni j hj nj
      rw [union_singleton] at hd
      simp only [mem_singleton] at ni nj
      rcases hx d with hd'|h0|h1|h2
      · exact (nd d hd hd').elim
      · rw [family h0 _ hi,family h0 _ hj]
      · rw [family h1 _ hi,family h1 _ hj]
      · rw [family h2.2 _ hi,family h2.2 _ hj]
        simp only [w₂,ite_eq_right ni,ite_eq_right nj]; split_ifs <;> decide
    have xp : x p = 2 := by
      rcases hx c with hd|h0|h1|h2
      · exact (nd c hc hd).elim
      · exact (nz ((family h0 _ pc).trans (z0 p np))).elim
      · have e : (0 : Fin 4) = 1 := xt.symm.trans (family h1 _ tc)
        contradiction
      · exact (family h2.2 _ pc).trans (z2 p np)
    have cl : ClosedOn G Z (fun i => x i = 2) := by
      intro d hd i hi ni j hj nj
      change x i = 2 ↔ x j = 2
      rcases hx d with hd'|h0|h1|h2
      · exact (nd d hd hd').elim
      · rw [family h0 _ hi,family h0 _ hj]
      · rw [family h1 _ hi,family h1 _ hj]
      · rw [family h2.2 _ hi,family h2.2 _ hj,z2 i ni,z2 j nj]
    exact (only2 x u (hx u) (link _ xp cl)).1 rfl
  · intro x hxt hxy hx
    have step : ∀ i ∈ ancestors (under G Z) {y}, i ∉ Z ∧ x i = 2 := by
      apply back_prop
      · intro i hi
        have e : i = y := mem_singleton.mp hi
        subst i
        have n : y ∉ Z := by simp [Z,A,hty.symm,hyA]
        exact ⟨n,hxy.trans (z2 _ n)⟩
      intro i hi j hj
      have it : i ≠ t := fun h => hi.1 (mem_insert.mpr (Or.inl h))
      obtain ⟨e,nj⟩ := mem_sdiff.mp hj
      exact ⟨nj,((only2 x i (hx i it) hi.2).2.2 j e).trans (z2 j nj)⟩
    obtain ⟨nu,xu⟩ := step u ((mem_ancestors_singleton_iff _ _ _).mpr hy)
    exact (only2 x u (hx u (fun h => nu (mem_insert.mpr (Or.inl h)))) xu).1 rfl

private def Near21 (G : Graph (Fin n)) (A : Finset (Fin n)) (t i : Fin n) :=
  i = t ∨ Touch G t (insert t A) i

private theorem near_step21 {c i j : Fin n} (hc : c ∈ ancestors G (insert t A))
    (hi : i ∈ insert c (G c)) (ni : i ∉ A) (hj : j ∈ insert c (G c)) (nj : j ∉ A)
    (h : Near21 G A t i) : Near21 G A t j := by
  by_cases jt : j = t
  · exact .inl jt
  right
  by_cases it : i = t
  · subst i; exact touch_seed hc hi hj (by simp [jt,nj])
  exact touch_step hc hi (by simp [it,ni]) hj (by simp [jt,nj]) (h.resolve_left it)

private theorem active_anc21 {i : Fin n} (ht : t ∉ A)
    (h : i ∈ ancestors (under G {t}) A) : i ≠ t ∧ Active G A {t} i := by
  obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp h
  clear h
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨ne_of_mem_of_not_mem hj ht,active_of_mem hj⟩
  | @head u v e q ih =>
    have n := (mem_sdiff.mp e).2
    exact ⟨fun he => n (mem_singleton.mpr he),active_step
      (anc_iff_reaches.mpr ⟨_,mem_union_left _ hj,reaches_sub (sub_under G _) q⟩)
      (mem_insert_self _ _) (by simp [ih.1]) (mem_insert_of_mem (mem_sdiff.mp e).1) n ih.2⟩

private theorem stop21 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape21.F.bindSets R) t y)
    {u : Fin n} (h : Near21 G (R 2) t u) (ac : Active G (R 2) {t} u)
    (p : Reach (under G (R 2)) u y) : False := by
  have n := no_directed_bypass21 hG hr hv
  have nu : u ≠ t := fun e => n (anc_iff_reaches.mpr ⟨y,by simp,e ▸ p⟩)
  apply no_touch hG hr hv ac _ (h.resolve_left nu)
  apply reach_mono (G := under (under G (R 2)) {t})
  · intro i j e
    simp only [under,mem_sdiff,mem_singleton,mem_insert,not_or] at *; tauto
  apply reach_under_of_no_through _ p
  rintro v h ⟨_,q⟩
  exact n (anc_iff_reaches.mpr ⟨y,by simp,mem_singleton.mp h ▸ q⟩)

-- The portion of the treatment component that can meet an A-family.
private def Zone21 (G : Graph (Fin n)) (A : Finset (Fin n)) (t i : Fin n) :=
  i ∈ ancestors G (insert t A) ∧ Near21 G A t i ∧ (i = t ∨ Active G A {t} i)

private theorem zone_step21 (hG : Acyclic G) (ht : t ∉ A)
    {c i j : Fin n} (hc : c ∈ ancestors G (insert t A))
    (hi : i ∈ insert c (G c)) (ni : i ∉ A) (hj : j ∈ insert c (G c)) (nj : j ∉ A)
    (par : c = t → j ≠ t → Active G A {t} j)
    (h : Zone21 G A t i) : Zone21 G A t j := by
  have jc : j ∈ ancestors G (insert t A) :=
    (insert_subset hc (fun _ he => ancestors_parent_closed G _ hc he)) hj
  refine ⟨jc,near_step21 hc hi ni hj nj h.2.1,?_⟩
  by_cases jt : j = t
  · exact .inl jt
  right
  by_cases ct : c = t
  · exact par ct jt
  have hc' : c ∈ ancestors G (A ∪ {t}) := by rwa [union_singleton]
  by_cases it : i = t
  · subst i
    have e := (mem_insert.mp hi).resolve_left (Ne.symm ct)
    have ca : c ∈ ancestors (under G {t}) A := by
      obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
      have nt : c ∉ ancestors G {t} := by
        intro hh
        obtain ⟨r,lt⟩ := hG
        exact (not_lt_of_ge (reach_rank lt ((mem_ancestors_singleton_iff _ _ _).mp hh))) (lt _ _ e)
      exact anc_iff_reaches.mpr ⟨v,(mem_insert.mp hv).resolve_left
        (fun he => nt (anc_iff_reaches.mpr ⟨v,mem_singleton.mpr he,p⟩)),
        (reach_cut_last p).resolve_right nt⟩
    exact active_step hc' (mem_insert_self _ _) (by simp [ct]) hj (by simp [jt])
      (active_anc21 ht ca).2
  exact active_step hc' hi (by simp [it]) hj (by simp [jt]) (h.2.2.resolve_left it)

private theorem zone_excl21 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape21.F.bindSets R) t y)
    {i : Fin n} (p : Reach (under G (R 2)) i y) : ¬ Zone21 G (R 2) t i := by
  rintro ⟨_,hi,e|ac⟩
  · exact no_directed_bypass21 hG hr hv (anc_iff_reaches.mpr ⟨y,by simp,e ▸ p⟩)
  exact stop21 hG hr hv hi ac p

private theorem zone_sep21 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape21.F.bindSets R) t y)
    {J : Graph (Fin n)} (sub : J.Sub G) (par : ∀ i ∈ J t, Active G (R 2) {t} i) :
    DSep J {t} {y} (R 2) := by
  apply sep_coloring (Zone21 G (R 2) t)
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨ancSelf _ _ (mem_insert_self _ _),.inl rfl,.inl rfl⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact zone_excl21 hG hr hv .refl
  intro c hc i hi ni j hj nj
  have subc := insert_subset_insert c (sub c)
  by_cases m : c ∈ ancestors G (insert t (R 2))
  · have pa (k) (hk : k ∈ insert c (J c)) (e : c = t) (ne : k ≠ t) :
        Active G (R 2) {t} k := by
      subst c; exact par k ((mem_insert.mp hk).resolve_left ne)
    exact ⟨zone_step21 hG (apart hr).2.1 m (subc hi) ni (subc hj) nj (pa j hj),
      zone_step21 hG (apart hr).2.1 m (subc hj) nj (subc hi) ni (pa i hi)⟩
  have p : Reach (under G (R 2)) c y := by
    obtain ⟨v,hv',q⟩ := anc_iff_reaches.mp hc
    have q' := reaches_sub sub q
    have ex (h : v ∈ insert t (R 2)) : False := m (anc_iff_reaches.mpr ⟨_,h,q'⟩)
    simp only [mem_union,mem_singleton] at hv'
    rcases hv' with (rfl|rfl)|h
    · exact (ex (mem_insert_self _ _)).elim
    · exact (reach_cut_last q').resolve_right fun h =>
        m (lift_anc (fun _ => Subset.rfl) (subset_insert _ _) h)
    exact (ex (mem_insert_of_mem h)).elim
  have neg (k) (hk : k ∈ insert c (G c)) (nk : k ∉ R 2) : ¬ Zone21 G (R 2) t k := by
    apply zone_excl21 hG hr hv
    rcases mem_insert.mp hk with rfl | hk
    · exact p
    exact p.head (mem_sdiff.mpr ⟨hk,nk⟩)
  exact iff_of_false (neg i (subc hi) ni) (neg j (subc hj) nj)

private theorem under_indep21 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape21.F.bindSets R) t y)
    (nw : ¬ DSep G {y} {t} (R 2)) : DSep (under G {t}) {t} (R 2) ∅ := by
  have no (i) (hi : i ∈ G t) (ac : Active G (R 2) {t} i) : False := by
    apply nw
    apply DSep.symm
    apply zone_sep21 hG hr hv (fun _ => Subset.rfl)
    intro j hj
    obtain ⟨r,lt⟩ := hG
    have ne (k) (hk : k ∈ G t) : k ∉ ({t} : Finset _) :=
      fun h => ne_of_apply_ne r (ne_of_lt (lt _ _ hk)) (mem_singleton.mp h)
    exact active_step (ancSelf _ _ (mem_union_right _ (mem_singleton_self t)))
      (mem_insert_of_mem hi) (ne _ hi) (mem_insert_of_mem hj) (ne _ hj) ac
  apply DSep.symm
  apply sep_coloring (fun i => i ≠ t ∧ Active G (R 2) {t} i)
  · exact fun i hi => ⟨ne_of_mem_of_not_mem hi (apart hr).2.1,active_of_mem hi⟩
  · exact fun i hi h => h.1 (mem_singleton.mp hi)
  rw [union_empty]
  intro c hc i hi _ j hj _
  have f := insert_subset_insert c (sub_under G {t} c)
  by_cases ct : c = t
  · subst c
    have ng (k) (hk : k ∈ insert t (G t)) : ¬ (k ≠ t ∧ Active G (R 2) {t} k) :=
      fun h => no k ((mem_insert.mp hk).resolve_left h.1) h.2
    exact iff_of_false (ng i (f hi)) (ng j (f hj))
  have ne (k) (hk : k ∈ insert c (under G {t} c)) : k ≠ t :=
    (mem_insert.mp hk).elim (fun e => e.symm ▸ ct) fun e => fun h =>
      (mem_sdiff.mp e).2 (mem_singleton.mpr h)
  have u := lift_anc (sub_under G {t}) Subset.rfl hc
  exact ⟨fun h => ⟨ne j hj,active_step u (f hi) (by simp [ne i hi])
    (f hj) (by simp [ne j hj]) h.2⟩,fun h => ⟨ne i hi,active_step u
    (f hj) (by simp [ne j hj]) (f hi) (by simp [ne i hi]) h.2⟩⟩
private theorem outcome_network21 (hr : Binding R t y) (red : ∀ a ∈ R 2, ¬ DSep G {y} {a} (R 2 \ {a}))
    (hs : t ∈ ancestors G {y} → DSep G {y} {t} (R 2)) :
    ∃ N : Network G (R 2) t y,
      N.H ⊆ ancestors G (insert y (R 2)) ∧
      (∀ a ∈ R 2, ∃ c ∈ N.H, a ∈ insert c (G c)) ∧
      (∀ c ∈ N.H, ∀ i ∈ G c, i ∉ R 2 → (i,c) ∈ N.E) := by
  classical
  let A := R 2
  let U := ancestors G (insert y A)
  let L (v : Fin n) := ∀ P : Fin n → Prop, P y →
    (∀ c ∈ U, ∀ j ∈ G c, j ∉ A → (P j ↔ P c)) → P v
  let H := univ.filter L
  have mem (v) : v ∈ H ↔ L v := by simp [H]
  have ym : y ∈ H := (mem _).mpr fun _ h _ => h
  have sub : H ⊆ U := by
    intro i hi
    refine (mem _).mp hi (fun i => i ∈ U) (seed_mem_ancestors _ _ (mem_insert_self _ _)) ?_
    exact fun _ hc _ e _ => iff_of_true (ancestors_parent_closed _ _ hc e) hc
  have edge {c j} (hu : c ∈ U) (e : j ∈ G c) (nj : j ∉ A) : j ∈ H ↔ c ∈ H := by
    rw [mem,mem]
    exact ⟨fun l P hy h => (h c hu j e nj).mp (l P hy h),
      fun l P hy h => (h c hu j e nj).mpr (l P hy h)⟩
  let E := (univ : Finset (Fin n × Fin n)).filter fun e =>
    e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  have em (i j) : (i,j) ∈ E ↔ j ∈ H ∧ i ∉ A ∧ i ∈ G j := by simp [E]
  obtain ⟨_,ta,_,ya,_,_⟩ := apart hr
  have omitT (ty : t ∈ ancestors G {y}) : t ∉ H := by
    obtain ⟨P,py,pt,cl⟩ := moral_region G (hs ty)
    intro ht
    apply pt t (mem_singleton_self _) ta
    let Q (i) := (i ∉ A → P i) ∧ (∀ j ∈ G i, j ∉ A → P j)
    have lift (c) (hc : c ∈ U) : c ∈ ancestors G ({y} ∪ {t} ∪ R 2) := by
      obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      apply (mem_ancestors_iff_reaches _ _ _).mpr
      exact ⟨i,by simp only [mem_insert] at hi; simp only [mem_union,mem_singleton]; tauto,p⟩
    have gen (c) (hc : c ∈ U) (j) (hj : j ∈ insert c (G c)) (nj : j ∉ A)
        (p : P j) : Q c := by
      exact ⟨fun na => cl c (lift _ hc) j hj nj c (mem_insert_self _ _) na p,
        fun k hk nk => cl c (lift _ hc) j hj nj k (mem_insert_of_mem hk) nk p⟩
    have qt : Q t := by
      apply (mem _).mp ht Q (gen y (sub ym) _ (mem_insert_self _ _) ya (py _ (mem_singleton_self _) ya))
      intro c hc j hj nj
      exact ⟨fun h => gen c hc j (mem_insert_of_mem hj) nj (h.1 nj),
        fun h => gen j (ancestors_parent_closed _ _ hc hj) j (mem_insert_self _ _) nj (h.2 j hj nj)⟩
    exact qt.1 ta
  have out (i) (hi : i ∈ H) (ni : i ∉ A) (ny : i ≠ y) : ∃ j, (i,j) ∈ E := by
    obtain ⟨d,hd,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp (sub hi)
    rcases q.cases_head with rfl | ⟨j,e,r⟩
    · exact ((mem_insert.mp hd).elim ny ni).elim
    have uj := (mem_ancestors_iff_reaches _ _ _).mpr ⟨d,hd,r⟩
    exact ⟨j,(em i j).mpr ⟨(edge uj e ni).mp hi,ni,e⟩⟩
  have conn (S : Finset (Fin n)) (ss : S ⊆ H) (sy : y ∈ S)
      (he : ∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S) : S = H := by
    refine Subset.antisymm ss ?_
    intro v hv
    apply (mem _).mp hv (fun i => i ∈ S) sy
    intro c hc j e nj
    by_cases h : c ∈ H
    · exact he (j,c) ((em _ _).mpr ⟨h,nj,e⟩)
    exact iff_of_false (fun h' => h ((edge hc e nj).mp (ss h'))) fun h' => h (ss h')
  let N : Network G (R 2) t y := {
    H := H, E := E, start := ym, omitT := omitT, exit := out, connected := conn
    edge := by
      rintro ⟨i,j⟩ he
      obtain ⟨hj,ni,e⟩ := (em _ _).mp he
      exact ⟨(edge (sub hj) e ni).mpr hj,hj,ni,e⟩
  }
  refine ⟨N,sub,?_,fun c hc i e ni => (em i c).mpr ⟨hc,ni,e⟩⟩
  intro a ha
  by_contra hn
  apply red a ha
  have hu : {y} ∪ {a} ∪ (R 2 \ {a}) = insert y A := by
    rw [union_assoc, ← insert_eq, ← insert_eq, ← erase_eq, insert_erase ha]
  apply sep_coloring (fun i => i ∈ H ∧ i ∉ A)
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨ym,ya⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact fun h => h.2 ha
  rw [hu]
  intro c hc i hi ni j hj nj
  have prop (k) (hk : k ∈ insert c (G c)) (nk : k ∉ R 2 \ {a}) :
      (k ∈ H ∧ k ∉ A) ↔ c ∈ H := by
    have ne (h : c ∈ H) : k ∉ A := by
      intro m
      have e : k = a := by_contra fun h => nk (mem_sdiff.mpr ⟨m,by simp [h]⟩)
      exact hn ⟨c,h,e ▸ hk⟩
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun h => ⟨h,ne h⟩⟩
    exact ⟨fun h => (edge hc e h.2).mp h.1,fun h => ⟨(edge hc e (ne h)).mpr h,ne h⟩⟩
  exact (prop i hi ni).trans (prop j hj nj).symm

open scoped Classical

private def Safe21 (G : Graph (Fin n)) (A : Finset (Fin n)) (t : Fin n) :=
  (ancestors G (insert t A)).filter fun i => i ∉ A ∧ ¬ Near21 G A t i

private theorem safe_sep21 (G : Graph (Fin n)) (A : Finset (Fin n)) (t : Fin n) :
    DSep G {t} (Safe21 G A t) A := by
  apply sep_coloring (Near21 G A t)
  · exact fun _ h => .inl (mem_singleton.mp h)
  · exact fun _ h => (mem_filter.mp h).2.2
  intro c hc i hi ni j hj nj
  have u : c ∈ ancestors G (insert t A) := by
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
    have va : v ∈ ancestors G (insert t A) := by
      rcases mem_union.mp hv with h | h
      · rcases mem_union.mp h with h | h
        · exact ancSelf _ _ (mem_insert.mpr (.inl (mem_singleton.mp h)))
        exact (mem_filter.mp h).1
      exact ancSelf _ _ (mem_insert_of_mem h)
    obtain ⟨k,hk,q⟩ := anc_iff_reaches.mp va
    exact anc_iff_reaches.mpr ⟨k,hk,p.trans q⟩
  exact ⟨near_step21 u hi ni hj nj,near_step21 u hj nj hi ni⟩

private theorem reduced_data21 (hG : Acyclic G) (hr : Binding R t y) (rd : Reduced21 G R)
    (ind : DSep (under G {t}) {t} (R 2) ∅) :
    Reduced G t y (R 2) (R 3) ∧
    ∀ a ∈ R 2, ¬ DSep (under G {t}) {y} {a} (R 2 \ {a}) := by
  have h (a) (ha : a ∈ R 2) : ¬ DSep (under G {t}) {y} {a} (R 2 \ {a}) := by
    intro sep
    apply rd 0 a ha
    apply (Shape21.dropA_iff G hr a).mpr
    left
    rw [union_singleton]
    apply uncutCond (mem_insert_self _ _)
    apply DSep.symm
    apply FrontDoor.addCond (by
      -- acyclicity is supplied by the original graph
      exact acyclic_subgraph hG (sub_under G _)) sep.symm
    exact .inl (restrictSep ind (singleton_subset_iff.mpr ha) (empty_subset _)
      (sdiff_subset.trans subset_union_left)).symm
  refine ⟨⟨?_,?_⟩,h⟩
  · intro a ha
    refine ⟨fun s => h a ha (sep_anti21 (sub_under G _) s),fun s => ?_⟩
    exact rd 0 a ha ((Shape21.dropA_iff G hr a).mpr (.inr s.symm))
  intro b hb
  constructor
  · exact fun s => rd 1 b hb ((Shape21.dropB_iff G hr b).mpr (.inr s))
  · intro s
    apply rd 1 b hb
    exact (Shape21.dropB_iff G hr b).mpr (.inl (by rwa [union_singleton]))

private theorem build_network21 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape21.F.bindSets R) t y)
    (rd : ∀ a ∈ R 2, ¬ DSep (under G {t}) {y} {a} (R 2 \ {a})) :
    ∃ N : Network G (R 2) t y, t ∉ N.H ∧
      (∀ a ∈ R 2, ∃ c ∈ N.H, a ∈ insert c (G c)) ∧
      (∀ a ∈ N.H ∩ R 2, G a ⊆ R 2 ∪ Safe21 G (R 2) t) := by
  classical
  let A := R 2
  let J := under G {t}
  have sub : J.Sub G := sub_under _ _
  obtain ⟨ty,ta,_,ya,_⟩ := apart hr
  have nt : t ∉ ancestors J (insert y A) := by
    intro h
    obtain ⟨v,hv',p⟩ := anc_iff_reaches.mp h
    have e : t = v := reach_from_sink (fun i => by simp [J,under]) p
    simp [← e,ty,ta,A] at hv'
  obtain ⟨N,ua,cov,_⟩ := outcome_network21 (G := J) hr rd
    (fun h => (nt (lift_anc (J := J) (fun _ => Subset.rfl) (singleton_subset_iff.mpr
      (mem_insert_self _ _)) h)).elim)
  have om : t ∉ N.H := fun h => nt (ua h)
  let M : Network G A t y :=
    ⟨N.H,N.E,N.start,fun _ => om,fun e he => by
      obtain ⟨u,v,w,h⟩ := N.edge e he; exact ⟨u,v,w,sub _ h⟩,
      N.exit,N.connected⟩
  refine ⟨M,om,fun a ha => ?_,?_⟩
  · obtain ⟨c,hc,hac⟩ := cov a ha
    exact ⟨c,hc,insert_subset_insert _ (sub c) hac⟩
  let good (c : Fin n) := ∀ j ∈ insert c (J c), j ∉ A → ¬ Zone21 G A t j
  have uniform (c) (hc : c ∈ N.H) (i) (hi : i ∈ insert c (J c)) (ni : i ∉ A) :
      good c ↔ ¬ Zone21 G A t i := by
    refine ⟨fun g => g i hi ni,?_⟩
    intro ng j hj nj pos
    by_cases ca : c ∈ ancestors J A
    · have m := lift_anc sub (subset_insert t A) ca
      have ct : c ≠ t := ne_of_mem_of_not_mem hc om
      have s := insert_subset_insert c (sub c)
      exact ng (zone_step21 hG ta m (s hj) nj (s hi) ni (fun e => (ct e).elim) pos)
    have cy : Reach (under J A) c y := by
      obtain ⟨v,hv',p⟩ := anc_iff_reaches.mp (ua hc)
      obtain rfl := (mem_insert.mp hv').resolve_right fun h =>
        ca (anc_iff_reaches.mpr ⟨v,h,p⟩)
      exact (reach_cut_last p).resolve_right ca
    have p : Reach (under G A) c y := reach_mono (fun k => sdiff_subset_sdiff (sub k) Subset.rfl) cy
    apply zone_excl21 hG hr hv _ pos
    rcases mem_insert.mp hj with rfl | hj
    · exact p
    exact p.head (mem_sdiff.mpr ⟨sub _ hj,nj⟩)
  have all : N.H.filter good = N.H := by
    apply N.connected _ (filter_subset _ _)
    · exact mem_filter.mpr ⟨N.start,(uniform _ N.start _ (mem_insert_self _ _) ya).mpr
        (zone_excl21 hG hr hv .refl)⟩
    intro e he
    obtain ⟨u,v,w,h⟩ := N.edge _ he
    simp only [mem_filter,u,v,true_and]
    exact (uniform _ u _ (mem_insert_self _ _) w).trans
      (uniform _ v _ (mem_insert_of_mem h) w).symm
  intro a ha
  obtain ⟨ah,ha⟩ := mem_inter.mp ha
  have ga : good a := (mem_filter.mp (show a ∈ N.H.filter good from all.symm ▸ ah)).2
  have safe (i) (hi : i ∈ J a) (ia : i ∉ A) : i ∈ Safe21 G A t := by
    have m : i ∈ ancestors J A := paClosed J A (ancSelf _ _ ha) hi
    have l := lift_anc sub (subset_insert t A) m
    exact mem_filter.mpr ⟨l,ia,fun h => ga i (mem_insert_of_mem hi) ia
      ⟨l,h,.inr (active_anc21 ta m).2⟩⟩
  have incident : ∃ i ∈ J a, i ∉ A := by
    by_contra hn
    have eq : N.H.erase a = N.H := by
      apply N.connected _ (erase_subset _ _)
      · exact mem_erase.mpr ⟨(ne_of_mem_of_not_mem ha ya).symm,N.start⟩
      intro e he
      obtain ⟨u,v,w,h⟩ := N.edge _ he
      have ne : e.2 ≠ a := fun eq => hn ⟨e.1,eq ▸ h,w⟩
      simp [ne,ne_of_mem_of_not_mem ha w |>.symm,u,v]
    exact notMem_erase a N.H (eq.symm ▸ ah)
  intro j hj
  by_cases ja : j ∈ A
  · exact mem_union_left _ ja
  apply mem_union_right
  by_cases jt : j = t
  · subst j
    obtain ⟨i,hi,ia⟩ := incident
    exact ((mem_filter.mp (safe i hi ia)).2.2 (near_step21
      (ancSelf G (insert t A) (mem_insert_of_mem ha)) (mem_insert_of_mem hj) ta
      (mem_insert_of_mem (sub _ hi)) ia (.inl rfl))).elim
  exact safe j (mem_sdiff.mpr ⟨hj,by simp [jt]⟩) ja


-- A test measurable on A and Safe21 has the same conditional mean
-- for every value of the inner copy of T.
private theorem project21 (hG : Acyclic G) (ht : t ∉ A)
    (M : Model G (fun i => Fin (card i))) (k : (∀ i, Fin (card i)) → ℝ)
    (dep : ∀ v w, (∀ i ∈ A ∪ Safe21 G A t, v i = w i) → k v = k w)
    (z : ∀ i, Fin (card i)) :
    (∑ u, cond M.joint {t} ∅ (Function.update z t u) *
      (marg (fun w => M.joint w * k w) (insert t A) (Function.update z t u) /
       marg M.joint (insert t A) (Function.update z t u))) =
    marg (fun w => M.joint w * k w) A z / marg M.joint A z := by
  let S := Safe21 G A t
  have da : Disjoint S A := disjoint_left.mpr fun _ h => (mem_filter.mp h).2.1
  have nt : t ∉ S := fun h => (mem_filter.mp h).2.2 (.inl rfl)
  have dt : Disjoint S (insert t A) := disjoint_insert_right.mpr ⟨nt,da⟩
  let f := fun w => M.joint w * k w
  have expand (X) (sub : A ⊆ X) (d : Disjoint S X) (v : ∀ i, Fin (card i)) :
      marg f X v / marg M.joint X v =
      ∑ w ∈ off S v, cond M.joint S X w * k w := by
    rw [← sumMargSet f d,sum_div]
    apply sum_congr rfl
    intro w hw
    have h : marg f (S ∪ X) w = marg M.joint (S ∪ X) w * k w := by
      rw [marg_eq_agree,marg_eq_agree,sum_mul]
      apply sum_congr rfl
      intro u hu
      exact congrArg (M.joint u * ·) (dep u w fun i hi => (mem_agree.mp hu) i
        ((mem_union.mp hi).elim (fun h => mem_union_right _ (sub h)) (mem_union_left _)))
    rw [h,cond,marg_congr M.joint X (z := w) (z' := v)
      (fun i hi => (mem_off21.mp hw) i (disjoint_right.mp d hi))]
    ring
  have inv (v : ∀ i, Fin (card i)) : marg f (insert t A) v / marg M.joint (insert t A) v =
      marg f A v / marg M.joint A v := by
    rw [expand _ (subset_insert _ _) dt,expand _ Subset.rfl da]
    exact sum_congr rfl fun w _ => congrArg (· * k w)
      (by simpa only [singleton_union] using markov hG M (safe_sep21 G A t).symm w)
  have eq (u : Fin (card t)) :
      marg f (insert t A) (Function.update z t u) /
          marg M.joint (insert t A) (Function.update z t u) = marg f A z / marg M.joint A z := by
    rw [inv]
    have he (i) (hi : i ∈ A) : Function.update z t u i = z i :=
      Function.update_of_ne (ne_of_mem_of_not_mem hi ht) _ _
    rw [marg_congr f A he,marg_congr M.joint A he]
  change (∑ u, cond M.joint {t} ∅ (Function.update z t u) * (marg f (insert t A) (Function.update z t u) / marg M.joint (insert t A) (Function.update z t u))) = _
  simp only [eq]
  exact average_const hG M t z _

private theorem weighted21 (hr : Binding R t y) (hv : SetFormula.ValidAll G (Shape21.F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ) (x : ∀ i, Fin (card i)) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (insert t (R 3)) z *
      (cond M.joint (R 3) ∅ z *
      (∑ u, cond M.joint {t} ∅ (Function.update z t u) *
        (marg (fun w => g (w y) * M.joint w) (insert t (R 2)) (Function.update z t u) /
         marg M.joint (insert t (R 2)) (Function.update z t u))))) =
      ∑ w, g (w y) * M.doJoint {t} x w := by
  classical
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have yu : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  have eq (v : Fin (card y)) :
      (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (insert t (R 3)) z *
        (cond M.joint (R 3) ∅ z *
          (∑ u, cond M.joint {t} ∅ (Function.update z t u) *
            (marg M.joint (insert y (insert t (R 2))) (Function.update (Function.update z t u) y v) /
             marg M.joint (insert t (R 2)) (Function.update z t u))))) =
      marg (M.doJoint {t} x) (insert y ∅) (Function.update x y v) := by
    have e := hv card M (Function.update x y v)
    rw [Shape21.eval_score21 hr,score21,union_comm (R 3) {t},singleton_union,Model.effect,M.doJoint_congr {t} (x0' := x)
      (by simp [Function.update_of_ne ty])] at e
    rw [insert_empty,← e]
    apply sum_nbij' (fun z => Function.update z y v) (fun z => Function.update z y (x y))
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at *
      intro i hi
      by_cases h : i = y
      · subst i; simp
      simp [Function.update_of_ne h,hz i hi]
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at *
      intro i hi
      by_cases h : i = y
      · subst i; simp
      simpa [Function.update_of_ne h] using hz i hi
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at hz
      have h := hz y yu
      simp [← h]
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at hz
      have h := hz y yu
      rw [Function.update_self] at h
      simp [← h]
    · intro z _
      have cm (S H) (h : y ∉ S ∪ H) :
          cond M.joint S H (Function.update z y v) = cond M.joint S H z :=
        cond_congr _ _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi h) _ _
      rw [cm (R 2) _ (by simp [ya,yb,Ne.symm ty]),cm (R 3) _ (by simp [yb])]

      unfold response
      rw [union_singleton]
      congr 2
      apply sum_congr rfl
      intro u _
      rw [Function.update_comm ty.symm]
      let w := Function.update z t u
      have e : cond M.joint {t} ∅ (Function.update w y v) = cond M.joint {t} ∅ w :=
        cond_congr _ _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi
          (by simp [ty.symm] : y ∉ ({t} : Finset _) ∪ ∅)) _ _
      rw [e]
      simp only [cond,singleton_union]
      rw [marg_congr M.joint (insert t (R 2)) (z' := w)
        (z := Function.update w y v) (fun i hi => Function.update_of_ne
          (ne_of_mem_of_not_mem hi (by simp [ty.symm,ya])) _ _)]
  have e := congrArg (fun f : Fin (card y) → ℝ => ∑ v, g v * f v) (funext eq)
  rw [test_marginal _ _ _ (notMem_empty _) _,marg_empty] at e
  rw [← e]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := off _ _)]
  apply sum_congr rfl
  intro z _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [← test_marginal M.joint y g (show y ∉ insert t (R 2) by simp [ty.symm,ya])
    (Function.update z t u), sum_div, mul_sum, mul_sum, mul_sum]
  apply sum_congr rfl
  intro v _
  ring

-- Clear the denominators for all pairs of an outer assignment and
-- an inner treatment value. The signed test isolates the full product.
private theorem transfer21 (hr : Binding R t y) (hv : SetFormula.ValidAll G (Shape21.F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ)
    (x : ∀ i, Fin (card i)) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (D : Finset (Fin n)) (ht : Disjoint H D)
    (hd : ∀ N : Model G (fun i => Fin (card i)),
      (∑ w, g (w y) * N.doJoint {t} x w) = ∑ w, g (w y) * N.doJoint D x w)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2)) z = 0)
    (target : ∀ S : Finset (Fin n), Disjoint S D → S ≠ H →
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (insert t (R 3)) z *
      (cond M.joint (R 3) ∅ z *
      (∑ u, cond M.joint {t} ∅ (Function.update z t u) *
        (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i))
           (insert t (R 2)) (Function.update z t u) /
          marg M.joint (insert t (R 2)) (Function.update z t u))))) =
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, L i w (w i) := by
  classical
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (insert t (R 2)) z
  let goal := ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, f w i
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) (insert t (R 2)) z = (1-s)^H.card * q z := by
    simp only [P,expn,marg,mul_sum]
    rw [sum_comm, sum_eq_single_of_mem H (mem_powerset.mpr (subset_univ _))]
    · simp only [q,marg,mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    · intro J _ ne
      have h := congrArg ((1-s)^J.card * ·) (zero J ne z)
      simp only [marg,mul_sum,mul_zero] at h
      rw [← h]
      apply sum_congr rfl
      intro w _
      change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
      ring
  have ex (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
      ∃ N : Model G (fun i => Fin (card i)), N.joint = P s ∧
        ∑ w, g (w y) * N.doJoint D x w = (1-s)^H.card * goal := by
    let N : Model G (fun i => Fin (card i)) := {
      cpt := fun i w v => M.cpt i w v * ((1-s) * L i w v + 1)
      local_ := by intro i w w' h; rw [M.local_ _ _ _ h,loc _ _ _ h]
      pos := by
        intro i w v
        apply mul_pos (M.pos _ _ _)
        linarith [mul_le_mul_of_nonneg_left (small i w v) (sub_nonneg.mpr hs')]
      norm := by
        intro i w
        simp only [mul_add,mul_one,mul_left_comm (M.cpt i w _) (1-s),sum_add_distrib,
          ← mul_sum,norm,M.norm,mul_zero,zero_add]
    }
    refine ⟨N,?_,?_⟩
    · funext w
      simp only [N, P, Model.joint,prod_mul_distrib]
      rfl
    have ed (w) : N.doJoint D x w = M.doJoint D x w * ∏ i ∈ U, K s w i := by
      simp only [Model.doJoint,N,prod_mul_distrib]
      split
      · rfl
      · rw [zero_mul]
    simp only [ed,expn,mul_sum]
    rw [sum_comm]
    have sub : H ⊆ U := fun i hi => mem_sdiff.mpr ⟨mem_univ _,
      disjoint_left.mp ht hi⟩
    rw [sum_eq_single_of_mem H (mem_powerset.mpr sub)]
    · simp only [goal,mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    intro J hJ ne
    have h := congrArg ((1-s)^J.card * ·) (target J (disjoint_left.mpr fun _ hi =>
      (mem_sdiff.mp (mem_powerset.mp hJ hi)).2) ne)
    simp only [mul_sum,mul_zero] at h
    rw [← h]
    apply sum_congr rfl
    intro w _
    change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
    ring
  let a := R 2
  let b := R 3
  let d := insert t b

  let I := (off (a ∪ b) x) ×ˢ (univ : Finset (Fin (card t)))
  let w (z : (∀ i, Fin (card i)) × Fin (card t)) := Function.update z.1 t z.2
  let numer (z : (∀ i, Fin (card i)) × Fin (card t)) (s : ℝ) :=
    marg (P s) (a ∪ d) z.1 * (marg (P s) (b ∪ ∅) z.1 *
      (marg (P s) ({t} ∪ ∅) (w z) * q (w z)))
  let denom (z : (∀ i, Fin (card i)) × Fin (card t)) (s : ℝ) :=
    marg (P s) d z.1 * (marg (P s) ∅ z.1 * (marg (P s) ∅ (w z) *
      marg (P s) (insert t a) (w z)))
  have pol (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
      Pol (fun s => marg (P s) S z) := by
    apply pol_sum _ (fun w s => P s w)
    intro w
    refine pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_)
    intro i
    refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
    intro s
    unfold K
    ring

  have frac (z s) :
      numer z s / denom z s = cond (P s) a d z.1 *
        (cond (P s) b ∅ z.1 * (cond (P s) {t} ∅ (w z) *
          (q (w z) / marg (P s) (insert t a) (w z)))) := by
    simp only [numer,denom,cond,div_mul_div_comm]
  have h : ∑ z ∈ I, numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) (pol_mul (pol _ _) ⟨0,deg_const _ _⟩)))
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) (pol_mul (pol _ _) (pol _ _))))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le
      have eq := weighted21 hr hv N g x
      rw [hd,he,e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      unfold I
      rw [← eq,Finset.sum_product]
      simp only [mul_sum]
      refine sum_congr rfl fun z _ => sum_congr rfl fun u _ => ?_
      rw [frac,signed]
      dsimp only [w,a,b,d]
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (mul_pos (positive_margin _ _ _)
        (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)))
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  unfold I at h
  rw [Finset.sum_product] at h
  simp only [frac,ep,w] at h
  simp only [mul_sum]
  exact h
private theorem network21 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape21.F.bindSets R) t y)
    (N : Network G (R 2) t y) (om : t ∉ N.H)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (eligible : ∀ i ∈ N.H, ∀ v w, (∀ j ∈ R 2 ∪ Safe21 G (R 2) t, v j = w j) → K i v = K i w)
    (norm : ∀ i ∈ N.H, i ∈ R 2 → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (insert t (R 3)) z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (R 2) z /
        marg M.joint (R 2) z))) =
      ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w := by
  classical
  obtain ⟨_,ta,_,ya,_,ab⟩ := apart hr
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := marked N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply marked_local N loc
    intro j hj
    by_cases e : j = i
    · subst j; simp
    rw [Function.update_of_ne e,Function.update_of_ne e,h j ((mem_insert.mp hj).resolve_left e)]
  have inv (i j : Fin n) (w : Scene n m) (a : Fin n) :
      (wide M).cpt a (reverseBit w i j) (reverseBit w i j a) = (wide M).cpt a w (w a) := by
    have e := (reverse_prop w i j).2.1
    have h : core (reverseBit w i j a) = core (w a) := congrFun e a
    simp only [wide,e,h]
  have zero (S : Finset (Fin n)) (ne : S ≠ N.H) (v : Scene n m) :
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2)) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S ne
    · intro i hi ih j w hw
      have hi : i ∉ insert t (R 2) := by simp [hi,ne_of_mem_of_not_mem ih om]
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)

  let D : Finset (Fin n) := {t}
  have dis : Disjoint N.H D := disjoint_singleton_right.mpr om
  have target (S : Finset (Fin n)) (_ : Disjoint S D) (ne : S ≠ N.H) :
      ∑ w, g (w y) * (wide M).doJoint D z w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S ne _ _ (fun _ _ _ _ _ _ => mem_univ _)
    intro i _ it j w
    have h : (∀ a ∈ D, reverseBit w i j a = z a) ↔ ∀ a ∈ D, w a = z a :=
      forall₂_congr fun a ha => by
        rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (disjoint_left.mp dis it))]
    simp only [Model.doJoint,h,inv]
    split <;> rfl
  have e := transfer21 hr hv (wide M) g z N.H L ll (marked_norm hG N M K norm)
    (fun i w v => marked_bound N bound i _) D dis (fun _ => rfl) zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,marked_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) (R 2) u / marg (wide M).joint (R 2) u =
        marg (fun w => M.joint w * k w) (R 2) (core ∘ u) / marg M.joint (R 2) (core ∘ u) := by
    have h := wide_marg M (R 2) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h

  have dep (v w : Scene n m)
      (h : ∀ j ∈ R 2 ∪ Safe21 G (R 2) t, v j = w j) : k (core ∘ v) = k (core ∘ w) :=
    prod_congr rfl fun i hi => eligible _ hi _ _ (fun j hj => congrArg core (h _ hj))
  have eq := project21 hG ta (wide M) (fun w => k (core ∘ w)) dep
  simp only [e',eq,ratio,projected_do hG] at e
  rw [projected_adjust M z ta ab (fun v => marg (fun w => M.joint w * k w) (R 2) v /
    marg M.joint (R 2) v),zx] at e
  exact e


private def Eligible21 (H A : Finset (Fin n)) (t : Fin n) (P : Test G) :=
  ∀ i ∈ H, ∀ v w, (∀ j ∈ A ∪ Safe21 G A t, v j = w j) → P.K i v = P.K i w

private theorem pair21 {P Q : Test G} (hp : Eligible21 H A t P) (hq : Eligible21 H A t Q) :
    Eligible21 H A t (pairTest P Q) := by
  intro i hi v w h
  exact congrArg₂ (· * ·)
    (hp i hi (fstV v) (fstV w) (by intro j hj; simp [fstV,h j hj]))
    (hq i hi (sndV v) (sndV w) (by intro j hj; simp [sndV,h j hj]))

private def Muted21 (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Eligible21 H A t P → Center P a → lhsV H A B t P = 0

-- Products of eligible tests remain eligible. Thus each required
-- centering condition can be imposed in a separate coordinate.
private theorem tensor21 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape21.F.bindSets R) t y)
    (N : Network G (R 2) t y) (om : t ∉ N.H)
    (hn : ∀ a ∈ N.H ∩ R 2, ¬ Muted21 G N.H (R 2) (R 3) t a)
    (P : Test G) (ep : Eligible21 N.H (R 2) t P) :
    lhsV N.H (R 2) (R 3) t P =
      rhsV N.H {t} P := by
  let L := lhsV (G := G) N.H (R 2) (R 3) t
  let J := rhsV (G := G) N.H {t}
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ R 2) :
      ∃ Q : Test G, Eligible21 N.H (R 2) t Q ∧ L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨P.k,P.M,P.x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,by intros i hi v w h; rfl,?_,by simp⟩
      have eq : L Q = 1 := by
        have h (x) : marg P.M.joint (R 2) x / marg P.M.joint (R 2) x = 1 :=
          div_self (positive_margin _ _ _).ne'
        simp only [L,Q,lhsV,prod_const_one,mul_one,h]
        exact weight_sum _ (joint_pos _) (apart hr).2.1 (apart hr).2.2.2.2.2 P.x
      exact eq ▸ one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,eq,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨eu,hu⟩ := not_imp.mp hu
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,pair21 eu eq,?_,?_⟩
      · unfold L; rw [pair_lhs]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,eq,nq,cq⟩ := work _ Subset.rfl
  have ok (U : Test G) (eu : Eligible21 N.H (R 2) t U) (c : ∀ a ∈ N.H ∩ R 2, Center U a) : L U = J U :=
    network21 hG hr hv N om U.M U.x U.K U.loc U.bd eu
      (fun i hi ha => c i (mem_inter.mpr ⟨hi,ha⟩))
  have e := ok (pairTest P Q) (pair21 ep eq) fun a ha => pair_center P Q a (Or.inr (cq a ha))
  have eq := ok Q eq cq
  unfold L J at e eq
  rw [pair_lhs,pair_rhs,← eq] at e
  exact mul_right_cancel₀ nq e


private theorem balance21 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape21.F.bindSets R) t y)
    (N : Network G (R 2) t y) (om : t ∉ N.H)
    (cover : ∀ a ∈ R 2, ∃ c ∈ N.H, a ∈ insert c (G c))
    (hn : ∀ a ∈ N.H ∩ R 2, ¬ Muted21 G N.H (R 2) (R 3) t a) :
    ActiveBalance G (R 2) (R 3) t {t} := by
  classical
  intro M x
  let K (i : Fin n) (w : State n) : ℝ :=
    if ∀ j ∈ R 2, j ∈ insert i (G i) → w j = x j then 1 else 0
  have loc (i z w) (he : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have e : (∀ j ∈ R 2, j ∈ insert i (G i) → z j = x j) ↔
        (∀ j ∈ R 2, j ∈ insert i (G i) → w j = x j) := by
      exact ⟨fun h j hj e => (he j e).symm.trans (h _ hj e),
        fun h j hj e => (he j e).trans (h _ hj e)⟩
    simp only [K,e]
  let P : Test G := ⟨4,M,x,K,loc,by intros; unfold K; split <;> simp⟩
  let D := ({t} : Finset (Fin n))
  have all (w) (hw : ∀ i ∈ R 2, w i = x i) : ∏ i ∈ N.H, K i w = 1 :=
    prod_eq_one fun i _ => ite_eq_left fun j hj _ => hw _ hj
  have pos (w) : 0 ≤ M.joint w * ∏ i ∈ N.H, K i w :=
    mul_nonneg (joint_pos M w).le (prod_nonneg fun i _ => by unfold K; split <;> simp)
  have e : rhsV N.H D P = marg (M.doJoint D x) (R 2) x := by
    rw [marg,sum_filter]
    apply sum_congr rfl
    intro w _
    change M.doJoint D x w * (∏ i ∈ N.H, K i w) = _
    split
    next h => rw [all w h,mul_one]
    next h =>
      obtain ⟨i,hi⟩ := not_forall.mp h
      obtain ⟨hi,ne⟩ := not_imp.mp hi
      obtain ⟨c,hc,hic⟩ := cover _ hi
      rw [prod_eq_zero hc (show K c w = 0 from ite_eq_right fun h => ne (h i hi hic)),mul_zero]
  have ep : Eligible21 N.H (R 2) t P := by
    intro i _ v w h
    change K i v = K i w
    have e : (∀ j ∈ R 2, j ∈ insert i (G i) → v j = x j) ↔
        (∀ j ∈ R 2, j ∈ insert i (G i) → w j = x j) := by
      exact forall₂_congr fun j hj => by rw [h j (mem_union_left _ hj)]
    simp only [K,e]
  rw [← e,← tensor21 hG hr hv N om hn P ep]
  have a : marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (R 2) x = marg M.joint (R 2) x := by
    rw [marg_eq_agree,marg_eq_agree]
    exact sum_congr rfl fun w hw => by rw [all _ (mem_agree.mp hw),mul_one]
  unfold lhsV
  dsimp only [P]
  have nn (U V) (w) : 0 ≤ cond M.joint U V w :=
    (div_pos (positive_margin _ _ _) (positive_margin _ _ _)).le
  apply le_trans _ (single_le_sum (a := x) (s := off (R 2 ∪ R 3) x)
    (fun w _ => mul_nonneg (nn (R 2) (insert t (R 3)) w) (mul_nonneg (nn (R 3) ∅ w)
      (div_nonneg (show 0 ≤ marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (R 2) w from
        sum_nonneg fun w _ => pos w) (positive_margin M (R 2) w).le))) (by simp [off]))
  rw [a,div_self (positive_margin M _ _).ne',mul_one]

private theorem stable21 (hG : Acyclic G) (ht : t ∉ A) (ab : Disjoint A B)
    (cover : ∀ i ∈ A, ∃ c ∈ H, i ∈ insert c (G c))
    (ah : a ∈ H) (ha : a ∈ A) (pa : G a ⊆ A ∪ Safe21 G A t)
    (mu : Muted21 G H A B t a) : Stable G A B t a := by
  classical
  intro m M x u hx
  let δ (z w : Vec n m) : ℝ := if w a = z a then 1 else 0
  let r (w : Vec n m) := (δ x w - δ u w) / M.cpt a w (w a)
  let C := 1 + ∑ w, |r w|
  have cp : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => abs_nonneg _)
  let L (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → w j = x j then 1 else 0
  let K (i : Fin n) (w : Vec n m) := L i w * (if i = a then r w / C else 1)
  have loc (i z w) (h : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have e : L i z = L i w := by
      have hh : (∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → z j = x j) ↔
          (∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → w j = x j) := by
        exact ⟨fun g j hj n e => (h j e).symm.trans (g _ hj n e),
          fun g j hj n e => (h j e).trans (g _ hj n e)⟩
      simp only [L,hh]
    by_cases ei : i = a
    · subst i
      simp only [K,e,r,δ,h a (mem_insert_self _ _),M.local_ a z w
        (fun j hj => h j (mem_insert_of_mem hj))]
    simp only [K,e,ite_eq_right ei]
  have bd (i w) : |K i w| ≤ 1 := by
    have h : |r w / C| ≤ 1 := by
      rw [abs_div,abs_of_pos cp,div_le_one cp]
      exact le_add_of_nonneg_of_le zero_le_one
        (single_le_sum (f := fun z => |r z|) (fun _ _ => abs_nonneg _) (mem_univ w))
    unfold K L
    split_ifs <;> simp [h]
  let P : Test G := ⟨m,M,x,K,loc,bd⟩
  have cen : Center P a := by
    intro z
    change (∑ v, M.cpt a z v * K a (Function.update z a v)) = 0
    have eq (v) : M.cpt a z v * K a (Function.update z a v) =
        (L a z / C) * ((if v = x a then 1 else 0) - (if v = u a then 1 else 0)) := by
      have el : L a (Function.update z a v) = L a z := by
        unfold L
        congr 1
        apply propext
        apply forall_congr'; intro j
        apply forall_congr'; intro _
        apply forall_congr'; intro ne
        rw [Function.update_of_ne ne]
      have em : M.cpt a (Function.update z a v) = M.cpt a z := by
        apply M.local_
        obtain ⟨rank,hh⟩ := hG
        exact fun j hj => Function.update_of_ne (ne_of_apply_ne rank (ne_of_lt (hh _ _ hj))) _ _
      simp only [K,el,r,δ,ite_true,Function.update_self,em]
      rw [mul_left_comm,← mul_div_assoc,mul_div_cancel₀ _ (M.pos _ _ _).ne']
      ring
    simp only [eq,← mul_sum,sum_sub_distrib]
    simp
  let f (z w : Vec n m) := if ∀ j ∈ A, w j = z j then M.joint w / M.cpt a w (w a) else 0
  have eq (w) : C * (M.joint w * ∏ i ∈ H, K i w) = f x w - f u w := by
    have e : (∏ i ∈ H, K i w) = (∏ i ∈ H, L i w) * (r w / C) := by
      simp only [K,prod_mul_distrib,prod_ite_eq',ite_eq_left ah]
    rw [e]
    by_cases h : ∀ j ∈ A, j ≠ a → w j = x j
    · have px : (∏ i ∈ H, L i w) = 1 :=
        prod_eq_one fun i _ => ite_eq_left fun j hj ne _ => h j hj ne
      have p (z : Vec n m) (hz : ∀ i, i ≠ a → z i = x i) :
          (∀ j ∈ A, w j = z j) ↔ w a = z a := by
        refine ⟨fun hh => hh _ ha,fun he j hj => ?_⟩
        by_cases ne : j = a
        · exact ne.symm ▸ he
        exact (h j hj ne).trans (hz j ne).symm
      rw [px,one_mul,mul_left_comm,mul_div_cancel₀ _ cp.ne']
      simp only [f,p x (fun _ _ => rfl),p u hx,r,δ]
      split_ifs <;> ring
    obtain ⟨j,hj⟩ := not_forall.mp h
    obtain ⟨hj,hj'⟩ := not_imp.mp hj
    obtain ⟨ne,no⟩ := not_imp.mp hj'
    obtain ⟨c,hc,e⟩ := cover j hj
    have l : L c w = 0 := ite_eq_right fun h => no (h j hj ne e)
    have fx : f x w = 0 := ite_eq_right fun h => no (h j hj)
    have fu : f u w = 0 := ite_eq_right fun h => no ((h j hj).trans (hx j ne))
    rw [prod_eq_zero hc l,fx,fu]; ring
  have mm (z) : C * marg (fun w => M.joint w * ∏ i ∈ H, K i w) A z =
      marg (f x) A z - marg (f u) A z := by
    simp only [marg,mul_sum,eq,sum_sub_distrib]
  have ep : Eligible21 H A t P := by
    intro i hi v w he
    have e : L i v = L i w := by
      have hh : (∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → v j = x j) ↔
          (∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → w j = x j) :=
        forall₂_congr fun j hj => by rw [he j (mem_union_left _ hj)]
      simp only [L,hh]
    change K i v = K i w
    simp only [K,e,r,δ,he a (mem_union_left _ ha),
      M.local_ a v w (fun j hj => he j (pa hj))]
  apply sub_eq_zero.mp
  rw [← trunc_eval ha ab ht M x x (fun _ _ => rfl),
    ← trunc_eval ha ab ht M x u (fun i hi => hx i (fun e => hi (e.symm ▸ ha))),
    ← sum_sub_distrib]
  refine Eq.trans ?_ ((congrArg (C * ·) (mu P ep cen)).trans (mul_zero _))
  unfold lhsV
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  dsimp only [P]
  rw [mul_left_comm C, mul_left_comm C, ← mul_div_assoc C, mm]
  unfold f
  ring



-- A table whose tests always vanish would have to be a sink in A.
-- Its remaining parents lie outside the treatment component.
private theorem stable_sep21 (hG : Acyclic G) (hr : Binding R t y)
    (ind : DSep (under G {t}) {t} (R 2) ∅)
    (ha : a ∈ R 2) (pa : G a ⊆ R 2 ∪ Safe21 G (R 2) t)
    (st : Stable G (R 2) (R 3) t a) : DSep G {a} {t} (R 2 \ {a}) := by
  obtain ⟨_,ta,_,_,_,ab⟩ := apart hr
  have nt : ¬ Reach G a t := by
    intro q
    have p : Reach (under G {t}) a t := by
      rw [← mem_ancestors_singleton_iff,cutAnc G (mem_singleton_self _)]
      exact (mem_ancestors_singleton_iff _ _ _).mpr q
    exact not_sep_of_common_source (under G {t}) (under G {t}) (fun _ => Subset.rfl)
      t a ∅ (by simp) (by simp) (fun _ _ _ h => notMem_empty _ h) a p .refl
      (sep_subsets21 ind Subset.rfl (singleton_subset_iff.mpr ha))
  have sink := no_ancestor hG ta ab ha st nt
  have absent (c) (hc : c ∈ ancestors G (insert t (R 2))) : a ∉ G c := by
    intro e
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
    rcases mem_insert.mp hv with rfl|hv
    · exact nt (p.head e)
    by_cases va : v = a
    · subst v
      obtain ⟨r,h⟩ := hG
      exact (not_lt_of_ge (reach_rank h p)) (h _ _ e)
    exact sink (anc_iff_reaches.mpr ⟨v,mem_erase.mpr ⟨va,hv⟩,p.head e⟩)
  apply DSep.symm
  apply sep_coloring (fun i => i ∉ R 2 ∧ Near21 G (R 2) t i)
  · intro i hi; obtain rfl := mem_singleton.mp hi; exact ⟨ta,.inl rfl⟩
  · intro i hi; obtain rfl := mem_singleton.mp hi; exact fun h => h.1 ha
  rw [union_assoc,← insert_eq,← insert_eq,← erase_eq,insert_erase ha,erase_eq]
  intro c hc i hi ni j hj nj
  have step (i j) (hi : i ∈ insert c (G c)) (hj : j ∈ insert c (G c))
      (nj : j ∉ R 2 \ {a}) (pi : i ∉ R 2 ∧ Near21 G (R 2) t i) :
      j ∉ R 2 ∧ Near21 G (R 2) t j := by
    have ja : j ∉ R 2 := by
      intro h
      have e : j = a := mem_singleton.mp (by_contra fun ne => nj (mem_sdiff.mpr ⟨h,ne⟩))
      subst j
      have ca := (mem_insert.mp hj).resolve_right (absent c hc)
      subst c
      have ig := (mem_insert.mp hi).resolve_left (ne_of_mem_of_not_mem ha pi.1).symm
      have safe := (mem_union.mp (pa ig)).resolve_left pi.1
      exact (mem_filter.mp safe).2.2 pi.2
    exact ⟨ja,near_step21 hc hi pi.1 hj ja pi.2⟩
  exact ⟨step _ _ hi hj nj,step _ _ hj hi ni⟩

private theorem balance_criterion21 (hG : Acyclic G) (hr : Binding R t y)
    (red : Reduced G t y (R 2) (R 3))
    (bal : ActiveBalance G (R 2) (R 3) t {t}) :
    t ∉ ancestors G (R 3) ∧ DSep (under G {t}) {t} (R 2) (R 3) := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  have none : ∀ i, Linked G t (R 3) i →
      i ∉ ancestors (under G (insert t (R 3))) (R 2) := by
    intro i hi h
    exact balance_no_link hG hr {t} bal Subset.rfl hi (by rwa [singleton_union])
  constructor
  · intro h
    obtain ⟨b,hb,p,hs⟩ := desc_sink hG tb h
    obtain ⟨h1,h2⟩ := red.2 b hb
    apply h2
    apply sink_separation hb tb hs (sink_parent hb tb hs h1) _ none
    intro ha
    obtain ⟨v,hv,q⟩ := anc_iff_reaches.mp ha
    exact balance_no_desc hG hr bal hv hb p q
  apply DSep.symm
  apply linked_separation (sub_under G {t}) tb ta ab
  have e : under (under G {t}) (R 3) = under G (insert t (R 3)) := by
    funext i
    ext j
    simp [under]
    tauto
  rw [e]
  exact none

theorem core21 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape21.F.bindSets R) t y)
    (rd : Reduced21 G R) (nw : ¬ W_1.HoldsSets G R) : Shape21.C.HoldsSets G R := by
  classical
  have ind := under_indep21 hG hr hv (fun h => nw (by
    simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using h))
  have barSep : DSep (bar G {t}) {t} {y} (R 2) :=
    zone_sep21 hG hr hv (FrontDoor.barSub _ _) (by simp [bar])
  obtain ⟨red,dep⟩ := reduced_data21 hG hr rd ind
  obtain ⟨N,om,cov,pa⟩ := build_network21 hG hr hv dep
  have bal : ActiveBalance G (R 2) (R 3) t {t} := by
    apply balance21 hG hr hv N om cov
    intro a ha mu
    have st := stable21 hG (apart hr).2.1 (apart hr).2.2.2.2.2 cov
      (mem_inter.mp ha).1 (mem_inter.mp ha).2 (pa _ ha) mu
    have sep := stable_sep21 hG hr ind (mem_inter.mp ha).2 (pa _ ha) st
    exact assemble hG hr red (mem_inter.mp ha).2 st fun d _ => sep_anti21 (tri_sub _ _ d) sep
  have adjust := balance_criterion21 hG hr red bal
  apply Or.inr
  simp only [Crit.HoldsSets]
  refine ⟨?_,?_,.inl ?_⟩
  · simpa [Mut.graphSets,roleUnion,hr.treatment] using ind
  · simpa [Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using barSep
  · simpa [Mut.graphSets,roleUnion,hr.treatment] using adjust


end
end StepOne

theorem necessary : Formula.SetNecessary F H := by
  apply necessary_of_reduced
  intro n G hG R t y hr hv rd
  by_cases hw : W_1.HoldsSets G R
  · exact .inr (.inl (condition_of_W1 hG hr hv hw))
  · exact .inl (StepOne.core21 hG hr hv rd hw)

end

end IdTheory.Discovered.Shape21

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape21.F IdTheory.Discovered.Shape21.H :=
  IdTheory.Discovered.Shape21.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape21.F IdTheory.Discovered.Shape21.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape21.necessary

#print axioms IdTheory.Discovered.Shape21.necessary
