import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetNecessity
import Mathlib.Tactic.FieldSimp

namespace IdTheory.Discovered.Shape63

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a) P(b) (P(t | a, y) P(y | a, b)) / ((sum_{y} P(t | a, y) P(y | a, b)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 2}) (.prob 1 {2, 3})) (.sum {1} (.mul (.prob 0 {1, 2}) (.prob 1 {2, 3})))))))

/-- The criterion: ((({B} ⊥ {Y} | {A} in G) ∧ ((¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({Y} ⊥ {A} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])))) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A} in G) ∧ (({A} ⊥ {B} | {} in G) ∨ ({A} ⊥ {Y} | {B} in G)))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [3] [1] [2]) (.or (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2])) (.and (.dsep ⟨[], []⟩ [1] [2] [0]) (.dsep ⟨[], [0]⟩ [0] [1] [])))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [2] [1] [3])))))

/-- When a variable `C` may be removed, from A: ((({T} ⊥ {C} | {A, Y} in G) ∧ ({Y} ⊥ {C} | {B, A} in G)) ∨ (({B} ⊥ {C} | {A, Y} in G) ∧ ({Y} ⊥ {C} | {A, T} in G))); from B: ({Y} ⊥ {C} | {B, A} in G). -/
def D : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 1]) (.dsep ⟨[], []⟩ [1] [4] [3, 2])) (.and (.dsep ⟨[], []⟩ [3] [4] [2, 1]) (.dsep ⟨[], []⟩ [1] [4] [2, 0]))), (.dsep ⟨[], []⟩ [1] [4] [3, 2])]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): ({T} ⊥ {B} | {A, Y} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [0] [3] [2, 1])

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

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): ({Y} ⊥ {B} | {A} in G). -/
def W_2 : Crit 4 := (.dsep ⟨[], []⟩ [1] [3] [2])

/-- Its criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({Y} ⊥ {T} | {A} in G[under T])) ∨ (({Y} ⊥ {A} | {T, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T])) ∨ (({A} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {A, B} in G[under T]))). -/
def C_2 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [1] [0] [2]))) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [3]))) (.and (.dsep ⟨[], []⟩ [2] [3] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3])))))))

/-- Its removals: (({T, B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_2_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: (¬(T ∈ An(Y) in G) ∧ ¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_2_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the effect: P(y | a, b, do(t)) averaged: ({T} ⊥ {Y} | {A, B} in G[under T]). -/
def W_2_2 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_2_2 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: ((({C} ⊥ {B} | {A} in G[bar T]) ∧ (¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])); ((({C} ⊥ {A} | {B} in G[bar T]) ∧ (¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])). -/
def D_2_2 : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[0], []⟩ [4] [3] [2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3])), (.or (.and (.dsep ⟨[0], []⟩ [4] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2.sets
    (GraphCond.or (GraphCond.viaWhole W_2_1 ![[0], [1], [2], [3]] (C_2_1.pruned D_2_1))
    (GraphCond.viaWhole W_2_2 ![[0], [1], [2], [3]] (C_2_2.pruned D_2_2)))) D_2

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b): ({T} ⊥ {Y} | {A} in G). -/
def W_3 : Crit 4 := (.dsep ⟨[], []⟩ [0] [1] [2])

/-- Its criterion: (¬(T ∈ An(Y) in G) ∧ ¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_3 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_3 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] H_1)
    (GraphCond.or (GraphCond.viaWhole W_2 ![[0], [1], [2], []] H_2)
    (GraphCond.viaWhole W_3 ![[0], [1], [2], [3]] (C_3.pruned D_3))))) D
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/- Probability identities and removal preservation for arbitrary finite sets.
   The Markov property here is a theorem, with no do-calculus hypothesis. -/
namespace Prob
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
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


theorem markov (hG : Acyclic G) {Y Z K : Finset ι}
    (_hyz : Disjoint Y Z) (_hyk : Disjoint Y K) (_hzk : Disjoint Z K)
    (hs : DSep G Y Z K) (z : ∀ i, V i) :
    cond M.joint Y (Z ∪ K) z = cond M.joint Y K z :=
  SetTools.markov hG M hs z
end
section
variable {n : ℕ} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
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
end
end Prob

namespace Kernel
open Prob (split_sum sum_marg_set agree_off chain total_set joint_pos normalized markov)
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

noncomputable def norm (Y : Finset ι) (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) : ℝ :=
  f x / ∑ z ∈ off Y x, f z

noncomputable def weight (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  cond M.joint T (Y ∪ B) x * cond M.joint Y (A ∪ B) x

noncomputable def ratio (T Y A B : Finset ι) : (∀ i, V i) → ℝ :=
  norm Y (weight M T Y A B)

theorem cond_pos (S K : Finset ι) (x : ∀ i, V i) :
    0 < cond M.joint S K x := div_pos (joint_pos M _ _) (joint_pos M _ _)

theorem norm_scale {Y : Finset ι} {f g c : (∀ i, V i) → ℝ}
    (he : ∀ z, f z = c z * g z) (hp : ∀ z, c z ≠ 0)
    (hc : ∀ x z, z ∈ off Y x → c z = c x) : norm Y f = norm Y g := by
  funext x
  unfold norm
  rw [he x]
  have hs : (∑ z ∈ off Y x, f z) = c x * ∑ z ∈ off Y x, g z := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun z hz => by rw [he z, hc x z hz]
  rw [hs, mul_div_mul_left _ _ (hp x)]

theorem normalize_weight {T Y A B K : Finset ι}
    (hyt : Disjoint Y T) (hyb : Disjoint Y B) (hyk : Disjoint Y K)
    (he : ∀ z, weight M T Y A B z = cond M.joint T B z * cond M.joint Y K z) :
    ratio M T Y A B = cond M.joint Y K := by
  unfold ratio
  rw [norm_scale he (fun z => (cond_pos M T B z).ne') (fun x z hz =>
    cond_congr _ _ _ (agree_off hz (disjoint_union_right.mpr ⟨hyt, hyb⟩)))]
  funext x
  rw [norm, normalized M hyk, div_one]

theorem bayes (S Y B : Finset ι) (z : ∀ i, V i) :
    cond M.joint S (Y ∪ B) z * cond M.joint Y B z =
      cond M.joint Y (S ∪ B) z * cond M.joint S B z := by
  calc
    _ = cond M.joint (S ∪ Y) B z := by
      rw [chain M.joint S Y B z (joint_pos M _ _), mul_comm]
    _ = _ := by
      rw [union_comm S Y, chain M.joint Y S B z (joint_pos M _ _), mul_comm]


theorem ratio_dual {T Y A B : Finset ι}
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B) :
    ratio M T Y A B = norm Y (fun z =>
      cond M.joint A (Y ∪ B) z * cond M.joint Y (T ∪ B) z) := by
  unfold ratio
  apply norm_scale (c := fun z => cond M.joint T B z / cond M.joint A B z)
  · intro z
    have ht := bayes M T Y B z
    have ha := bayes M A Y B z
    have hp := (cond_pos M A B z).ne'
    have hy := (cond_pos M Y B z).ne'
    unfold weight
    apply (mul_right_cancel₀ hp)
    field_simp
    nlinarith [congrArg (fun v : ℝ => cond M.joint T (Y ∪ B) z * v) ha,
      congrArg (fun v : ℝ => cond M.joint A (Y ∪ B) z * v) ht]
  · intro z
    exact div_ne_zero (cond_pos M _ _ z).ne' (cond_pos M _ _ z).ne'
  · intro x z hz
    rw [cond_congr M.joint T B (agree_off hz (disjoint_union_right.mpr ⟨hyt, hyb⟩)),
      cond_congr M.joint A B (agree_off hz (disjoint_union_right.mpr ⟨hya, hyb⟩))]

theorem ratio_congr {T Y A B S : Finset ι}
    (hys : Disjoint Y S) {x z : ∀ i, V i} (hz : z ∈ off S x)
    (hs : Disjoint S (T ∪ (Y ∪ (A ∪ B)))) :
    ratio M T Y A B z = ratio M T Y A B x := by
  have eqw {u v : ∀ i, V i} (he : ∀ i ∈ T ∪ (Y ∪ (A ∪ B)), u i = v i) :
      weight M T Y A B u = weight M T Y A B v := by
    unfold weight
    congr 1 <;> apply cond_congr <;> intro i hi <;> apply he i <;>
      simp only [mem_union] at hi ⊢ <;> tauto
  have hn : weight M T Y A B z = weight M T Y A B x := eqw (agree_off hz hs)
  unfold ratio norm
  rw [hn]
  have hoff : off Y z = (off Y x).image (fun w => fun i => if i ∈ Y then w i else z i) := by
    ext u
    simp only [mem_image, off, mem_filter, mem_univ, true_and]
    constructor
    · intro hu
      refine ⟨(fun i => if i ∈ Y then u i else x i), ?_, ?_⟩
      · intro i hi; simp [hi]
      · funext i
        by_cases hi : i ∈ Y
        · simp [hi]
        · simp [hi, hu i hi]
    · rintro ⟨w, hw, rfl⟩ i hi
      simp [hi]
  rw [hoff]
  rw [Finset.sum_image]
  · congr 1
    refine sum_congr rfl fun w hw => ?_
    apply eqw
    intro i hi
    by_cases hy : i ∈ Y
    · simp [hy]
    · simp only [hy, ↓reduceIte]
      rw [agree_off hz hs i hi, (mem_filter.mp hw).2 i hy]
  · intro u hu v hv he
    funext i
    by_cases hi : i ∈ Y
    · simpa [hi] using congrFun he i
    · rw [(mem_filter.mp hu).2 i hi, (mem_filter.mp hv).2 i hi]

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (hG : Acyclic G)
include hG in
theorem ratio_dropA {T Y A B S : Finset ι}
    (hys : Disjoint Y S) (hyk : Disjoint Y (A ∪ B))
    (hsk : Disjoint S (A ∪ B)) (hd : DSep G Y S (A ∪ B)) :
    ratio M T Y (S ∪ A) B = ratio M T Y A B := by
  unfold ratio weight
  simp only [union_assoc, markov M hG hys hyk hsk hd]

include hG in
theorem ratio_dropB {T Y A B S : Finset ι}
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hst : Disjoint S T) (hsy : Disjoint S Y)
    (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hd : (DSep G T S (B ∪ Y) ∧ DSep G Y S (A ∪ B)) ∨
      (DSep G A S (B ∪ Y) ∧ DSep G Y S (B ∪ T))) :
    ratio M T Y A (S ∪ B) = ratio M T Y A B := by
  rcases hd with ⟨ht, hy⟩ | ⟨ha, hy⟩
  · unfold ratio weight
    have et z : cond M.joint T (Y ∪ (S ∪ B)) z = cond M.joint T (Y ∪ B) z := by
      rw [union_left_comm Y S B, union_comm Y B]
      exact markov M hG hst.symm (disjoint_union_right.mpr ⟨htb, hyt.symm⟩)
        (disjoint_union_right.mpr ⟨hsb, hsy⟩) ht z
    have ey z : cond M.joint Y (A ∪ (S ∪ B)) z = cond M.joint Y (A ∪ B) z := by
      rw [union_left_comm A S B]
      exact markov M hG hsy.symm (disjoint_union_right.mpr ⟨hya, hyb⟩)
        (disjoint_union_right.mpr ⟨hsa, hsb⟩) hy z
    simp only [et, ey]
  · rw [ratio_dual M hyt hya (disjoint_union_right.mpr ⟨hsy.symm, hyb⟩),
      ratio_dual M hyt hya hyb]
    have ea z : cond M.joint A (Y ∪ (S ∪ B)) z = cond M.joint A (Y ∪ B) z := by
      rw [union_left_comm Y S B, union_comm Y B]
      exact markov M hG hsa.symm (disjoint_union_right.mpr ⟨hab, hya.symm⟩)
        (disjoint_union_right.mpr ⟨hsb, hsy⟩) ha z
    have ey z : cond M.joint Y (T ∪ (S ∪ B)) z = cond M.joint Y (T ∪ B) z := by
      rw [union_left_comm T S B, union_comm T B]
      exact markov M hG hsy.symm (disjoint_union_right.mpr ⟨hyb, hyt⟩)
        (disjoint_union_right.mpr ⟨hsb, hst⟩) hy z
    simp only [ea, ey]

end
end Kernel


open Prob (split_sum agree_off chain total_set joint_pos normalized markov binding_remove isolated_disjoint)

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

noncomputable def ratio (T Y A B : Finset ι) : (∀ i, V i) → ℝ :=
  Kernel.norm Y (fun z => cond M.joint T (Y ∪ A) z * cond M.joint Y (A ∪ B) z)

theorem ratio_eq (T Y A B : Finset ι) :
    ratio M T Y A B = Kernel.ratio M T Y B A := by
  unfold ratio Kernel.ratio Kernel.weight
  rw [union_comm A B]

noncomputable def weighted (A B : Finset ι) (q : (∀ i, V i) → ℝ)
    (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A ∅ z * (cond M.joint B ∅ z * q z)

noncomputable def average (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  weighted M A B (ratio M T Y A B) x

theorem weighted_swap (A B : Finset ι) (q : (∀ i, V i) → ℝ) (x : ∀ i, V i) :
    weighted M A B q x = weighted M B A q x := by
  unfold weighted
  rw [union_comm A B]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem weighted_drop_left {S A B : Finset ι} {q : (∀ i, V i) → ℝ}
    (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hq : ∀ x z, z ∈ off S x → q z = q x) (x : ∀ i, V i) :
    weighted M (S ∪ A) B q x = weighted M A B q x := by
  unfold weighted
  rw [union_assoc, split_sum (disjoint_union_right.mpr ⟨hsa, hsb⟩)]
  refine sum_congr rfl fun z _ => ?_
  have he (w : ∀ i, V i) (hw : w ∈ off S z) :
      cond M.joint (S ∪ A) ∅ w * (cond M.joint B ∅ w * q w) =
      cond M.joint S A w * (cond M.joint A ∅ z * (cond M.joint B ∅ z * q z)) := by
    rw [chain M.joint S A ∅ w (joint_pos M _ _), union_empty, hq z w hw,
      cond_congr M.joint A ∅ (agree_off hw (by simpa using hsa)),
      cond_congr M.joint B ∅ (agree_off hw (by simpa using hsb))]
    ring
  rw [sum_congr rfl he, ← Finset.sum_mul, normalized M hsa, one_mul]

theorem weighted_drop_right {S A B : Finset ι} {q : (∀ i, V i) → ℝ}
    (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hq : ∀ x z, z ∈ off S x → q z = q x) (x : ∀ i, V i) :
    weighted M A (S ∪ B) q x = weighted M A B q x := by
  rw [weighted_swap, weighted_drop_left M hsb hsa hq, weighted_swap]

theorem ratio_off {T Y A B S : Finset ι}
    (hs : Disjoint S (T ∪ (Y ∪ (A ∪ B)))) {x z : ∀ i, V i}
    (hz : z ∈ off S x) : ratio M T Y A B z = ratio M T Y A B x := by
  rw [ratio_eq]
  apply Kernel.ratio_congr M
    ((disjoint_union_right.mp (disjoint_union_right.mp hs).2).1).symm hz
  simpa only [union_comm B A] using hs

theorem dropA {T Y A B S : Finset ι}
    (hs : Disjoint S (T ∪ (Y ∪ (A ∪ B))))
    (he : ratio M T Y (S ∪ A) B = ratio M T Y A B) (x : ∀ i, V i) :
    average M T Y (S ∪ A) B x = average M T Y A B x := by
  unfold average
  rw [he]
  have hk := (disjoint_union_right.mp (disjoint_union_right.mp hs).2).2
  exact weighted_drop_left M (disjoint_union_right.mp hk).1
    (disjoint_union_right.mp hk).2 (fun _ _ hz => ratio_off M hs hz) x

theorem dropB {T Y A B S : Finset ι}
    (hs : Disjoint S (T ∪ (Y ∪ (A ∪ B))))
    (he : ratio M T Y A (S ∪ B) = ratio M T Y A B) (x : ∀ i, V i) :
    average M T Y A (S ∪ B) x = average M T Y A B x := by
  unfold average
  rw [he]
  have hk := (disjoint_union_right.mp (disjoint_union_right.mp hs).2).2
  exact weighted_drop_right M (disjoint_union_right.mp hk).1
    (disjoint_union_right.mp hk).2 (fun _ _ hz => ratio_off M hs hz) x

theorem normalize_ratio {T Y A B K : Finset ι}
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyk : Disjoint Y K)
    (he : ∀ z, cond M.joint T (Y ∪ A) z * cond M.joint Y (A ∪ B) z =
      cond M.joint T A z * cond M.joint Y K z) :
    ratio M T Y A B = cond M.joint Y K := by
  rw [ratio_eq]
  apply Kernel.normalize_weight M hyt hya hyk
  intro z
  simpa only [Kernel.weight, union_comm B A] using he z

theorem weighted_cond {T Y A B : Finset ι}
    (hba : Disjoint B A) (hby : Disjoint B Y) (hbt : Disjoint B T)
    (x : ∀ i, V i) :
    weighted M A B (cond M.joint Y (T ∪ A)) x =
      ∑ z ∈ off A x, cond M.joint A ∅ z * cond M.joint Y (T ∪ A) z := by
  have he := weighted_drop_right M (S := B) (A := A) (B := ∅) hba (by simp)
    (q := cond M.joint Y (T ∪ A)) (fun _ _ hz => cond_congr _ _ _
      (agree_off hz (disjoint_union_right.mpr ⟨hby, disjoint_union_right.mpr ⟨hbt, hba⟩⟩))) x
  have hone z : cond M.joint ∅ ∅ z = 1 := by
    rw [cond, empty_union, div_self (joint_pos M _ _).ne']
  simpa only [union_empty, weighted, hone, one_mul] using he

variable (hG : Acyclic G)

include hG in
theorem ratio_dropA {T Y A B S : Finset ι}
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hst : Disjoint S T) (hsy : Disjoint S Y)
    (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hd : (DSep G T S (A ∪ Y) ∧ DSep G Y S (B ∪ A)) ∨
      (DSep G B S (A ∪ Y) ∧ DSep G Y S (A ∪ T))) :
    ratio M T Y (S ∪ A) B = ratio M T Y A B := by
  simp only [ratio_eq]
  exact Kernel.ratio_dropB M hG hyt hyb hya hst hsy hsb hsa htb hta hab.symm hd

include hG in
theorem ratio_dropB {T Y A B S : Finset ι}
    (hys : Disjoint Y S) (hyk : Disjoint Y (B ∪ A))
    (hsk : Disjoint S (B ∪ A)) (hd : DSep G Y S (B ∪ A)) :
    ratio M T Y A (S ∪ B) = ratio M T Y A B := by
  simp only [ratio_eq]
  exact Kernel.ratio_dropA M hG hys hyk hsk hd

include hG in
theorem ratio_ignoreB {T Y A B : Finset ι}
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hab : Disjoint A B) (hi : DSep G Y B A) :
    ratio M T Y A B = cond M.joint Y (T ∪ A) := by
  apply normalize_ratio M hyt hya (disjoint_union_right.mpr ⟨hyt, hya⟩)
  intro z
  rw [union_comm A B, markov M hG hyb hya hab.symm hi z,
    Kernel.bayes M T Y A z, mul_comm]

include hG in
theorem ratio_observe {T Y A B : Finset ι}
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hi : DSep G T B (A ∪ Y)) :
    ratio M T Y A B = cond M.joint Y (T ∪ (A ∪ B)) := by
  have et z : cond M.joint T (Y ∪ (A ∪ B)) z = cond M.joint T (Y ∪ A) z := by
    rw [show Y ∪ (A ∪ B) = B ∪ (A ∪ Y) by ac_rfl, union_comm Y A]
    exact markov M hG htb (disjoint_union_right.mpr ⟨hta, hyt.symm⟩)
      (disjoint_union_right.mpr ⟨hab.symm, hyb.symm⟩) hi z
  unfold ratio
  have he z : cond M.joint T (Y ∪ A) z * cond M.joint Y (A ∪ B) z =
      cond M.joint T (A ∪ B) z * cond M.joint Y (T ∪ (A ∪ B)) z := by
    rw [← et, Kernel.bayes M T Y (A ∪ B) z, mul_comm]
  rw [Kernel.norm_scale he (fun z => (Kernel.cond_pos M T (A ∪ B) z).ne')
    (fun x z hz => cond_congr _ _ _ (agree_off hz
      (disjoint_union_right.mpr ⟨hyt, disjoint_union_right.mpr ⟨hya, hyb⟩⟩)))]
  funext z
  rw [Kernel.norm, normalized M
    (disjoint_union_right.mpr ⟨hyt, disjoint_union_right.mpr ⟨hya, hyb⟩⟩), div_one]

include hG in
theorem ratio_marginal {T Y A B : Finset ι}
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hta : Disjoint T A) (hi : DSep G T Y A) :
    ratio M T Y A B = cond M.joint Y (A ∪ B) := by
  apply normalize_ratio M hyt hya (disjoint_union_right.mpr ⟨hya, hyb⟩)
  intro z
  rw [markov M hG hyt.symm hta hya hi z]

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (hG : Acyclic G)

include hG in
theorem weighted_marginal {Y A B : Finset ι}
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hi : DSep G A B ∅ ∨ DSep G A Y B) (x : ∀ i, V i) :
    weighted M A B (cond M.joint Y (A ∪ B)) x = cond M.joint Y ∅ x := by
  rcases hi with hi | hi
  · have hw z : cond M.joint B A z = cond M.joint B ∅ z := by
      simpa only [union_empty] using markov M hG hab.symm (by simp) (by simp) hi.symm z
    have he : weighted M A B (cond M.joint Y (A ∪ B)) x =
        ∑ z ∈ off (A ∪ B) x, cond M.joint (A ∪ B) ∅ z * cond M.joint Y (A ∪ B) z := by
      unfold weighted
      refine sum_congr rfl fun z _ => ?_
      rw [union_comm A B, chain M.joint B A ∅ z (joint_pos M _ _), union_empty, hw]
      ring
    rw [he]
    simpa only [union_empty] using total_set M.joint (S := A ∪ B) (Y := Y) (K := ∅)
      (disjoint_union_left.mpr ⟨hya.symm, hyb.symm⟩) (by simp) x
      (fun z _ => joint_pos M _ z)
  · have he : cond M.joint Y (A ∪ B) = cond M.joint Y B :=
      funext (markov M hG hya hyb hab hi.symm)
    rw [he, weighted_swap]
    have h := weighted_cond M (T := ∅) hab hya.symm (by simp) (Y := Y) x
    simp only [empty_union] at h
    rw [h]
    simpa only [union_empty] using total_set M.joint (S := B) (Y := Y) (K := ∅) hyb.symm (by simp) x
      (fun z _ => joint_pos M _ z)

end


section
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
theorem eval_average (R : Fin 4 → Finset (Fin n)) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = average M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, SetFormula.eval_div, biUnion_insert, singleton_biUnion,
    biUnion_empty, average, weighted, ratio, Kernel.norm, off]

include hG in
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
  have h0 : isolateRole R i v 0 = P 0 := by rfl
  have h1 : isolateRole R i v 1 = P 1 := by rfl
  have h2 : isolateRole R i v 2 = P 2 := by rfl
  have h3 : isolateRole R i v 3 = P 3 := by rfl
  have h4 : isolateRole R i v 4 = {v} := by rfl
  have hst := disjoint_union_right.mpr ⟨hs 0,
    disjoint_union_right.mpr ⟨hs 1, disjoint_union_right.mpr ⟨hs 2, hs 3⟩⟩⟩
  have hyt := hp.disjoint 1 0 (by decide)
  have hya := hp.disjoint 1 2 (by decide)
  have hyb := hp.disjoint 1 3 (by decide)
  have hta := hp.disjoint 0 2 (by decide)
  have htb := hp.disjoint 0 3 (by decide)
  have hab := hp.disjoint 2 3 (by decide)
  rw [eval_average, eval_average, orig 0 (Prob.treatment_ne i), orig 1 (Prob.outcome_ne i)]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · change R 2 = {v} ∪ P 2 at restore
    rw [restore, orig 3 (by decide)]
    apply dropA M hst
    apply ratio_dropA M hG hyt hya hyb (hs 0) (hs 1) (hs 2) (hs 3) hta htb hab
    simpa only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty, h0, h1, h2, h3, h4] using hd
  · change R 3 = {v} ∪ P 3 at restore
    rw [restore, orig 2 (by decide)]
    apply dropB M hst
    apply ratio_dropB M hG (hs 1).symm (disjoint_union_right.mpr ⟨hyb, hya⟩)
      (disjoint_union_right.mpr ⟨hs 3, hs 2⟩)
    simpa only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
      biUnion_empty, union_empty, bar_empty, under_empty, h0, h1, h2, h3, h4] using hd

end

section
variable {n : ℕ} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem fin4_cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

theorem regroup2 (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], []] R = ![R 0, R 1, R 2, ∅] := by
  funext i
  have hi := fin4_cases i
  rcases hi with rfl | rfl | rfl | rfl <;>
    simp [regroup, roleUnion, Matrix.cons_val_succ]

theorem binding_regroup (hR : Binding (k := 2) R t y) :
    Binding (k := 2) ![R 0, R 1, R 2, ∅] t y := by
  constructor
  · simpa using hR.treatment
  · simpa using hR.outcome
  · intro i j hij
    have hi := fin4_cases i
    have hj := fin4_cases j
    rcases hi with rfl | rfl | rfl | rfl <;>
      rcases hj with rfl | rfl | rfl | rfl <;>
      simp_all [Matrix.cons_val_succ, hR.disjoint]

end


/- The accepted set proof for the adjustment average, reproduced locally. -/
namespace AdjProof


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
/-!
We first delete variables using D. For a reduced binding we prove W_2,
and prove that no remaining variable descends from the treatment.
In the graph with incoming treatment edges deleted, a second reduction
then empties both sets. Its steps give exactly the required D_2 steps.

The auxiliary arguments about ancestral margins, connected families,
interpolation and product tests are adapted from the set proofs for
shapes 06 and 12. Here the two resampling laws are both marginal.
-/

set_option maxHeartbeats 1600000
section
def Reach {n : ℕ} (G : Graph (Fin n)) (s i : Fin n) : Prop :=
  Relation.ReflTransGen (fun p c => p ∈ G c) s i

theorem inflate_iterate_fixed {n : ℕ}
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

theorem seed_mem_ancestors {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) : S ⊆ ancestors G S := by
  have h (k : ℕ) : S ⊆ (addParents G)^[k] S := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Finset.subset_union_left
  simpa [ancestors] using h n

theorem ancestors_parent_closed {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) {i j : Fin n}
    (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S := by
  have hf : addParents G (ancestors G S) = ancestors G S := by
    simpa [ancestors] using
      inflate_iterate_fixed (addParents G) (fun _ => Finset.subset_union_left) S
  rw [← hf]
  simp only [addParents, mem_union, mem_filter, mem_univ, true_and]
  exact Or.inr ⟨i, hi, hj⟩

theorem mem_ancestors_iff_reaches {n : ℕ} (G : Graph (Fin n))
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

theorem mem_ancestors_singleton_iff {n : ℕ} (G : Graph (Fin n)) (i j : Fin n) :
    i ∈ ancestors G {j} ↔ Reach G i j := by
  rw [mem_ancestors_iff_reaches]
  simp

theorem reach_rank {n : ℕ} {G : Graph (Fin n)} {rank : Fin n → ℕ}
    (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {s v : Fin n} (p : Reach G s v) : rank s ≤ rank v := by
  induction p with
  | refl => exact le_rfl
  | tail _ he ih => exact ih.trans (hRank _ _ he).le

theorem reach_rank_strict {n : ℕ} {G : Graph (Fin n)} {rank : Fin n → ℕ}
    (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {s v : Fin n} (p : Reach G s v) (hsv : s ≠ v) : rank s < rank v := by
  cases p with
  | refl => exact (hsv rfl).elim
  | tail p he => exact (reach_rank hRank p).trans_lt (hRank _ _ he)

theorem reach_under_or_through {n : ℕ} {G : Graph (Fin n)} (S : Finset (Fin n))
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

theorem reach_under_of_rank {n : ℕ} {G : Graph (Fin n)}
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

theorem reach_under_of_no_through {n : ℕ} {G : Graph (Fin n)}
    (S : Finset (Fin n)) {s v : Fin n} (p : Reach G s v)
    (hS : ∀ u ∈ S, ¬ (Reach G s u ∧ Reach G u v)) :
    Reach (under G S) s v := by
  rcases reach_under_or_through S p with ph | ⟨u, hu, hs, hv⟩
  · exact ph
  · exact (hS u hu ⟨hs, hv⟩).elim

theorem reach_from_sink {n : ℕ} {G : Graph (Fin n)} {s v : Fin n}
    (hs : ∀ i, s ∉ G i) (p : Reach G s v) : s = v := by
  rcases p.cases_head with h | ⟨i, hi, _⟩
  · exact h
  · exact (hs i hi).elim

theorem reach_mono {n : ℕ} {G H : Graph (Fin n)} (h : G.Sub H)
    {s v : Fin n} (p : Reach G s v) : Reach H s v :=
  Relation.ReflTransGen.mono (fun _ j hj => h j hj) s v p

theorem sum_drop_nonancestors {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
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

theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)

theorem ancestral (hG : Acyclic G)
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

theorem off_sub {S Z : Finset (Fin n)} {x z : ∀ j, Fin (card j)} :
    z ∈ off (S \ Z) x ↔ (∀ i ∉ S, z i = x i) ∧ (∀ i ∈ Z, z i = x i) := by
  simp only [off, mem_filter, mem_univ, true_and, mem_sdiff, not_and_or, not_not,
    or_imp, forall_and]

-- Sum away all factors outside the ancestral set. To cross-multiply the
-- conditional probabilities, interchange the X component between two
-- assignments that agree on Z. Each family of parents together with its
-- child is a clique, so the product of their two factors is preserved.
theorem globalMarkov (hG : Acyclic G)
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

noncomputable def score (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x,
    cond P A ∅ z * (cond P B ∅ z * cond P {y} (insert t (A ∪ B)) z)

theorem eval_score {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = score P t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion,
    hr.treatment, hr.outcome, score, ← insert_eq]
  unfold off
  apply sum_congr _ (fun _ _ => rfl)
  ext
  simp only [mem_filter]

theorem sum_cond_added (P : (∀ i, Fin (card i)) → ℝ)
    (S H : Finset (Fin n)) {v : Fin n} (hv : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) :
    ∑ u, cond P (insert v S) H (Function.update x v u) = cond P S H x := by
  have he (u : Fin (card v)) : marg P H (Function.update x v u) = marg P H x :=
    marg_congr _ _ fun i hi => Function.update_of_ne (by rintro rfl; exact hh hi) _ _
  simp only [cond, insert_union, he, ← sum_div]
  rw [sum_marg_insert P (by simp [hv,hh])]

theorem chain (M : Model G (fun i => Fin (card i))) (S H : Finset (Fin n))
    (v : Fin n) (x : ∀ i, Fin (card i)) :
    cond M.joint (insert v S) H x =
      cond M.joint {v} (S ∪ H) x * cond M.joint S H x := by
  simp only [cond, ← insert_eq, insert_union]
  rw [div_mul_div_cancel₀ (positive_margin M _ x).ne']

theorem tot (M : Model G (fun i => Fin (card i))) (S H : Finset (Fin n))
    {v : Fin n} (hs : v ∉ S) (hh : v ∉ H) (x : ∀ i, Fin (card i)) :
    ∑ u, cond M.joint S (insert v H) (Function.update x v u) *
      cond M.joint {v} H (Function.update x v u) = cond M.joint S H x := by
  rw [← sum_cond_added M.joint S H hs hh x]
  apply sum_congr rfl
  intro u _
  simp only [cond, ← insert_eq, insert_union, union_insert]
  rw [div_mul_div_cancel₀ (positive_margin M _ _).ne']

theorem const_cond (P : (∀ i, Fin (card i)) → ℝ)
    {S H : Finset (Fin n)} {v : Fin n} (hs : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) (u : Fin (card v)) :
    cond P S H (Function.update x v u) = cond P S H x :=
  cond_congr _ _ _ fun i hi => Function.update_of_ne
    (fun e : i = v => (show v ∉ S ∪ H by simp [hs,hh]) (e ▸ hi)) _ _

theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G (insert t B) {v} A ∨ DSep G {y} {v} (insert t (A ∪ B)))
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) B x = score M.joint t y A B x := by
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]

  have vt : v ∉ (∅ : Finset (Fin n)) := notMem_empty _
  have vn : v ∉ insert t (A ∪ B) := by simp [ht,ha,hb]
  unfold score
  rw [insert_union, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [const_cond M.joint hb (notMem_empty v), insert_comm t v]
  rcases hd with hd | hd
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {v} (A ∪ ∅) w = cond M.joint {v} (insert t (A ∪ B)) w := by
      simpa [union_comm,union_left_comm,union_assoc] using (globalMarkov hG M hd.symm w).symm
    simp only [chain M A ∅ v, he, const_cond M.joint ha vt]
    rw [← tot M {y} (insert t (A ∪ B)) hyv vn z, mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v (insert t (A ∪ B))) w =
        cond M.joint {y} (insert t (A ∪ B)) w := globalMarkov hG M hd w
    simp only [he,const_cond M.joint hyv vn, ← sum_mul]
    rw [sum_cond_added _ _ _ ha vt]

theorem delB (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G (insert t A) {v} B ∨ DSep G {y} {v} (insert t (A ∪ B)))
    (x : ∀ i, Fin (card i)) :
    score M.joint t y A (insert v B) x = score M.joint t y A B x := by
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]

  have vt : v ∉ (∅ : Finset (Fin n)) := notMem_empty _
  have vn : v ∉ insert t (A ∪ B) := by simp [ht,ha,hb]
  unfold score
  rw [union_insert, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [const_cond M.joint ha vt, insert_comm t v]
  rcases hd with hd | hd
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {v} (B ∪ ∅) w = cond M.joint {v} (insert t (A ∪ B)) w := by
      simpa [union_comm,union_left_comm,union_assoc] using (globalMarkov hG M hd.symm w).symm
    simp only [chain M B ∅ v, he, const_cond M.joint hb (notMem_empty v)]
    rw [← tot M {y} (insert t (A ∪ B)) hyv vn z, mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v (insert t (A ∪ B))) w =
        cond M.joint {y} (insert t (A ∪ B)) w := globalMarkov hG M hd w
    simp only [he,const_cond M.joint hyv vn, ← sum_mul, ← mul_sum]
    rw [sum_cond_added _ _ _ hb (notMem_empty v)]

variable {R : Fin 4 → Finset (Fin n)}

theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  have hh (i j : Fin 4) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_,?_,?_,hh 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.treatment] using hh 0 3 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)
  · simpa [hr.outcome] using hh 1 3 (by decide)

theorem removed (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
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

theorem dropA_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
    DSep G (insert t (R 3)) {v} (R 2 \ {v}) ∨ DSep G {y} {v} (insert t ((R 2 \ {v}) ∪ R 3)) := by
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

theorem dropB_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
    DSep G (insert t (R 2)) {v} (R 3 \ {v}) ∨ DSep G {y} {v} (insert t ((R 2) ∪ (R 3 \ {v}))) := by
  have h1 : isolateRole R 1 v 1 = {y} := (removed hr 1 v).outcome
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
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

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
  (∀ v ∈ A, ¬ DSep G (insert t B) {v} (A \ {v}) ∧ ¬ DSep G {y} {v} (insert t ((A \ {v}) ∪ B))) ∧
  (∀ v ∈ B, ¬ DSep G (insert t A) {v} (B \ {v}) ∧ ¬ DSep G {y} {v} (insert t (A ∪ (B \ {v}))))

theorem size_remove (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ) :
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

end Sets
def agree {n : ℕ} {card : Fin n → ℕ} (S : Finset (Fin n))
    (z : ∀ i, Fin (card i)) : Finset (∀ i, Fin (card i)) :=
  univ.filter (fun w => ∀ i ∈ S, w i = z i)

theorem mem_agree {n : ℕ} {card : Fin n → ℕ}
    {S : Finset (Fin n)} {z w : ∀ i, Fin (card i)} :
    w ∈ agree S z ↔ ∀ i ∈ S, w i = z i := by
  simp [agree]

theorem marg_eq_agree {n : ℕ} {card : Fin n → ℕ}
    (P : (∀ i, Fin (card i)) → ℝ)
    (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
    marg P S z = ∑ w ∈ agree S z, P w := by
  unfold marg
  apply sum_congr ?_ (fun _ _ => rfl)
  ext w
  simp [agree]

theorem agree_anti {n : ℕ} {card : Fin n → ℕ}
    {S D : Finset (Fin n)} (h : S ⊆ D) (z : ∀ i, Fin (card i)) :
    agree D z ⊆ agree S z :=
  fun _ hw => mem_agree.mpr (fun i hi => mem_agree.mp hw i (h hi))

section Obstacles

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

theorem weight_sum (P : (∀ i, Fin (card i)) → ℝ) (hp : ∀ w, 0 < P w)
    (ha : t ∉ A) (hab : Disjoint A B) (z : ∀ i, Fin (card i)) :
    ∑ w ∈ off (A ∪ B) z, cond P A ∅ w * cond P B ∅ w = 1 := by
  classical
  have hpos (H : Finset (Fin n)) : 0 < marg P H z := marg_pos (fun w => (hp w).le) H (hp z)
  induction A using Finset.induction_on with
  | empty =>
    have he (w : ∀ i, Fin (card i)) : cond P ∅ ∅ w = 1 := by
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
      sum_cond_added P A ∅ hv (notMem_empty _)]
    exact ih (fun h => ha (mem_insert_of_mem h)) hab.2

theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

theorem sep_coloring {X Y Z : Finset (Fin n)} (P : Fin n → Prop)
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

-- Elementary interpolation on a line of conditional probability tables.
def Degree : ℕ → (ℝ → ℝ) → Prop
  | 0, f => ∀ x y, f x = f y
  | k+1, f => ∀ a, ∃ g, Degree k g ∧ ∀ x, f x - f a = (x-a)*g x

theorem deg_const (k : ℕ) (c : ℝ) : Degree k (fun _ => c) := by
  induction k generalizing c with
  | zero => exact fun _ _ => rfl
  | succ k ih => exact fun _ => ⟨_,ih 0,fun _ => by ring⟩

theorem deg_succ {k : ℕ} {f : ℝ → ℝ} (h : Degree k f) : Degree (k+1) f := by
  induction k generalizing f with
  | zero =>
    exact fun a => ⟨_,deg_const 0 0,fun x => by rw [h x a]; ring⟩
  | succ k ih =>
    intro a
    obtain ⟨g,hg,e⟩ := h a
    exact ⟨g,ih hg,e⟩

theorem deg_mono {k l : ℕ} {f : ℝ → ℝ} (h : Degree k f) (e : k ≤ l) :
    Degree l f := by
  induction e with
  | refl => exact h
  | step _ ih => exact deg_succ ih

theorem deg_add {k : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree k g) :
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

theorem deg_scale {k : ℕ} {f : ℝ → ℝ} (hf : Degree k f) (c : ℝ) :
    Degree k (fun x => c * f x) := by
  induction k generalizing f with
  | zero => exact fun x y => congrArg (c * ·) (hf x y)
  | succ k ih =>
    intro a
    obtain ⟨g,hg,e⟩ := hf a
    refine ⟨_,ih hg,fun x => ?_⟩
    rw [← mul_sub, e]
    ring

theorem deg_mul {k l : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree l g) :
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

theorem deg_eq {k : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree k g)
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

def Pol (f : ℝ → ℝ) := ∃ k, Degree k f

theorem pol_add {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g) :
    Pol (fun z => f z + g z) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨k+l,deg_add (deg_mono hk (by omega)) (deg_mono hl (by omega))⟩

theorem pol_mul {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g) :
    Pol (fun z => f z * g z) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨_,deg_mul hk hl⟩

theorem pol_sum {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i, Pol (f i)) :
    Pol (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (show Pol (fun _ => 0) from ⟨0,deg_const 0 0⟩)
  | insert i S hi ih => simp only [sum_insert hi]; exact pol_add (h i) ih

theorem pol_prod {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i, Pol (f i)) :
    Pol (fun z => ∏ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (show Pol (fun _ => 1) from ⟨0,deg_const 0 1⟩)
  | insert i S hi ih => simp only [prod_insert hi]; exact pol_mul (h i) ih

theorem interpolate_sum {ι : Type} (S : Finset ι)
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

end Obstacles

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
-- Testing the formula against any real function of the outcome.
theorem test_marginal (P : (∀ i, Fin (card i)) → ℝ)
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

theorem weighted_valid (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ) (x : ∀ i, Fin (card i)) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w y) * M.joint w) (insert t (R 2 ∪ R 3)) z / marg M.joint (insert t (R 2 ∪ R 3)) z))) =
      ∑ w, g (w y) * M.doJoint {t} x w := by
  classical
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have yu : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  have yn : y ∉ (insert t (R 2 ∪ R 3)) := by simp [yu, Ne.symm ty]
  have eq (v : Fin (card y)) :
      (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
        (cond M.joint (R 3) ∅ z *
          (marg M.joint (insert y (insert t (R 2 ∪ R 3))) (Function.update z y v) /
            marg M.joint (insert t (R 2 ∪ R 3)) z))) =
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
      rw [cm (R 2) _ (by simp [ya]),cm (R 3) _ (by simp [yb])]
      simp only [cond]
      rw [← insert_eq, marg_congr M.joint (insert t (R 2 ∪ R 3)) (z' := z)
        (z := Function.update z y v) (fun i hi => Function.update_of_ne
          (ne_of_mem_of_not_mem hi yn) _ _)]
  have e := congrArg (fun f : Fin (card y) → ℝ => ∑ v, g v * f v) (funext eq)
  rw [test_marginal _ _ _ (notMem_empty _) _,marg_empty] at e
  rw [← e]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := off _ _)]
  apply sum_congr rfl
  intro z _
  rw [← test_marginal M.joint y g yn z, sum_div, mul_sum, mul_sum]
  apply sum_congr rfl
  intro v _
  ring

theorem test_transfer (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ)
    (x : ∀ i, Fin (card i)) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (D : Finset (Fin n))
    (hd : ∀ N : Model G (fun i => Fin (card i)),
      (∑ w, g (w y) * N.doJoint {t} x w) = ∑ w, g (w y) * N.doJoint D x w)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2 ∪ R 3)) z = 0)
    (target : ∀ S : Finset (Fin n), Disjoint S D → S ≠ H →
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (insert t (R 2 ∪ R 3)) z /
        marg M.joint (insert t (R 2 ∪ R 3)) z))) =
      if Disjoint H D then ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, L i w (w i) else 0 := by
  classical
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (insert t (R 2 ∪ R 3)) z
  let goal := if Disjoint H D then ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, f w i else 0
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) (insert t (R 2 ∪ R 3)) z = (1-s)^H.card * q z := by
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

    by_cases ht : Disjoint H D
    case neg =>
      rw [show goal = 0 by simp [goal, ht], mul_zero]
      apply sum_eq_zero
      intro J hJ
      have dj : Disjoint J D := disjoint_left.mpr fun _ hi =>
        (mem_sdiff.mp (mem_powerset.mp hJ hi)).2
      have h := congrArg ((1-s)^J.card * ·) (target J dj (by rintro rfl; contradiction))
      simp only [mul_sum,mul_zero] at h
      rw [← h]
      apply sum_congr rfl
      intro w _
      change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
      ring
    have sub : H ⊆ U := fun i hi => mem_sdiff.mpr ⟨mem_univ _,
      disjoint_left.mp ht hi⟩
    rw [sum_eq_single_of_mem H (mem_powerset.mpr sub)]
    · simp only [goal,ite_eq_left ht,mul_sum]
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
  let d : Finset (Fin n) := ∅
  let numer (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) (a ∪ d) z * (marg (P s) (b ∪ ∅) z * q z)
  let denom (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) d z * (marg (P s) ∅ z * marg (P s) (insert t (a ∪ b)) z)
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
        (cond (P s) b ∅ z * (q z / marg (P s) (insert t (a ∪ b)) z)) := by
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
      change _ = cond (P s) a d z * (cond (P s) b ∅ z * (_ / marg (P s) (insert t (a ∪ b)) z))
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
  edge : ∀ e ∈ E, e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  exit : ∀ i ∈ H, i ∉ A → i ≠ y → ∃ j, (i,j) ∈ E
  connected : ∀ S ⊆ H, y ∈ S → (∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S) → S = H

noncomputable def signs (E : Finset (Fin n × Fin n))
    (bit : Fin n → Fin n → ℝ) (i : Fin n) :=
    ∏ e ∈ E, ((if i = e.1 then bit e.1 e.2 else (1 : ℝ)) *
               (if i = e.2 then bit e.1 e.2 else (1 : ℝ)))

theorem signs_prod (E : Finset (Fin n × Fin n))
    (bit : Fin n → Fin n → ℝ) (S : Finset (Fin n)) :
    (∏ i ∈ S, signs E bit i) =
    ∏ e ∈ E, ((if e.1 ∈ S then bit e.1 e.2 else (1 : ℝ)) *
               (if e.2 ∈ S then bit e.1 e.2 else (1 : ℝ))) := by
  unfold signs
  rw [prod_comm]
  simp only [prod_mul_distrib,prod_ite_eq']

theorem sign_cut {E : Finset (Fin n × Fin n)}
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

abbrev Shade (n : ℕ) := Fin n → Bool
abbrev Colors (n m : ℕ) := Fin (Fintype.card (Fin m × Shade n))

variable {m : ℕ}
noncomputable def paint (n m : ℕ) := Fintype.equivFin (Fin m × Shade n)
noncomputable def core (v : Colors n m) : Fin m := ((paint n m).symm v).1
noncomputable def tint (v : Colors n m) (j : Fin n) : ℝ :=
  if ((paint n m).symm v).2 j then 1 else -1
noncomputable def toggle (v : Colors n m) (j : Fin n) : Colors n m :=
  let z := (paint n m).symm v
  paint n m (z.1, Function.update z.2 j (!z.2 j))
theorem toggled (v : Colors n m) (j : Fin n) :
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

abbrev Scene (n m : ℕ) := Fin n → Colors n m

noncomputable def reverseBit (w : Scene n m) (i j : Fin n) : Scene n m :=
  Function.update w i (toggle (w i) j)

theorem reverse_prop (w : Scene n m) (i j : Fin n) :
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

theorem vanish {ι : Type} (s : Finset ι) (f : ι → ℝ)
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

noncomputable def marked (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (i : Fin n) (w : Scene n m) : ℝ :=
  if i ∈ N.H then K i (core ∘ w) *
    ((if i = y then tint (w y) y else 1) * signs N.E (tint ∘ w) i) else 0

theorem marked_prod (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (S : Finset (Fin n)) (hs : S ⊆ N.H)
    (w : Scene n m) :
    (∏ i ∈ S, marked N K i w) = (∏ i ∈ S, K i (core ∘ w)) *
    ((if y ∈ S then tint (w y) y else 1) * ∏ i ∈ S, signs N.E (tint ∘ w) i) := by
  unfold marked
  rw [prod_congr rfl (fun i hi => ite_eq_left (hs hi))]
  simp only [prod_mul_distrib,prod_ite_eq']

theorem marked_all (N : Network G A t y)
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

theorem not_loop (hG : Acyclic G) (N : Network G A t y) (i : Fin n) :
    (i,i) ∉ N.E := by
  obtain ⟨r,hr⟩ := hG
  exact fun h => lt_irrefl _ (hr i i (N.edge _ h).2.2.2)

theorem marked_zero (hG : Acyclic G) (hy : y ∉ A)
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

theorem marked_local (N : Network G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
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

theorem marked_bound (N : Network G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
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

noncomputable def wide (M : Model G (fun _ => Fin m)) :
    Model G (fun _ => Colors n m) where
  cpt i w v := M.cpt i (core ∘ w) (core v) / Fintype.card (Shade n)
  local_ i w w' h := by rw [M.local_ _ (core ∘ w) (core ∘ w') (fun j hj => congrArg core (h j hj))]
  pos i w v := div_pos (M.pos _ _ _) (Nat.cast_pos.mpr Fintype.card_pos)
  norm i w := by
    rw [← (paint n m).sum_comp, Fintype.sum_prod_type]
    have h : (Fintype.card (Shade n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    simp only [core,Equiv.symm_apply_apply,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ h,M.norm]

theorem core_update (w : Scene n m) (i : Fin n) (v : Colors n m) :
    core ∘ Function.update w i v = Function.update (core ∘ w) i (core v) := by
  funext j
  by_cases e : j = i <;> simp [e]

theorem marked_norm (hG : Acyclic G) (N : Network G A t y)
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

noncomputable def tagSet (S : Finset (Fin n)) : Finset (Fin n → Shade n) :=
  univ.filter fun b => ∀ i ∈ S, b i = fun _ => false

theorem expand_sum (S : Finset (Fin n)) (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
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

theorem wide_marg (M : Model G (fun _ => Fin m)) (S : Finset (Fin n))
    (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    marg (fun z => (wide M).joint z * f (core ∘ z)) S x =
      ((tagSet S).card / (Fintype.card (Shade n) : ℝ)^n) *
      marg (fun z => M.joint z * f z) S (core ∘ x) := by
  rw [marg_eq_agree,div_mul_eq_mul_div,← expand_sum, sum_div]
  apply sum_congr rfl
  intro w _
  simp only [wide,Model.joint,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,div_mul_eq_mul_div]
  rfl

theorem expand_off (S : Finset (Fin n)) (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ off S x, f (core ∘ z)) =
      ((tagSet Sᶜ).card : ℝ) * ∑ z ∈ off S (core ∘ x), f z := by
  have h := expand_sum Sᶜ x f
  simpa [agree,off,marg] using h

theorem projected_do (hG : Acyclic G) (M : Model G (fun _ => Fin m))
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

theorem projected_adjust (M : Model G (fun _ => Fin m))
    (x : Scene n m) (ha : t ∉ A) (hab : Disjoint A B) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ off (A ∪ B) x, cond (wide M).joint A ∅ z *
      (cond (wide M).joint B ∅ z * f (core ∘ z))) =
    ∑ z ∈ off (A ∪ B) (core ∘ x), cond M.joint A ∅ z *
      (cond M.joint B ∅ z * f z) := by
  let r (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n
  let c := (r (A ∪ ∅) / r ∅) * (r (B ∪ ∅) / r ∅) *
    (tagSet (A ∪ B)ᶜ).card
  have wc (z : Scene n m) (U V : Finset (Fin n)) :
      cond (wide M).joint U V z = r (U ∪ V) / r V * cond M.joint U V (core ∘ z) := by
    have e (S : Finset (Fin n)) : marg (wide M).joint S z = r S * marg M.joint S (core ∘ z) := by
      simpa only [mul_one] using wide_marg M S z (fun _ => 1)
    rw [cond,cond,e,e,div_mul_div_comm]
  have expand (g : (Fin n → Fin m) → ℝ) :
      (∑ z ∈ off (A ∪ B) x, cond (wide M).joint A ∅ z *
        (cond (wide M).joint B ∅ z * g (core ∘ z))) =
      c * ∑ z ∈ off (A ∪ B) (core ∘ x), cond M.joint A ∅ z *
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
and conditionally centered at the marked nodes in V. If the treatment
is marked, the corresponding term under intervention is zero. -/
theorem network_identity (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ (insert t (R 2 ∪ R 3)) → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (insert t (R 2 ∪ R 3)) z /
        marg M.joint (insert t (R 2 ∪ R 3)) z))) =

      if t ∈ N.H then 0 else ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w := by
  classical
  obtain ⟨ty,ta,_,ya',yb,ab⟩ := apart hr
  have ya : y ∉ (insert t (R 2 ∪ R 3)) := by simp [Ne.symm ty,ya',yb]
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
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2 ∪ R 3)) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)

  let D : Finset (Fin n) := {t}
  have hd (W : Model G (fun _ => Colors n m)) :
      (∑ w, g (w y) * W.doJoint {t} z w) = ∑ w, g (w y) * W.doJoint D z w := rfl
  have target (S : Finset (Fin n)) (_ : Disjoint S D) (ne : S ≠ N.H) :
      ∑ w, g (w y) * (wide M).doJoint D z w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S ne _ _ (fun _ _ _ _ _ _ => mem_univ _)
    intro i ni it j w
    have h : (∀ a ∈ D, reverseBit w i j a = z a) ↔ ∀ a ∈ D, w a = z a :=
      forall₂_congr fun a ha => by
        rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ D from fun h => ni (mem_insert.mpr (Or.inl (mem_singleton.mp h)))))]
    simp only [Model.doJoint,h,inv]
    split <;> rfl
  have e := test_transfer hr hv (wide M) g z N.H L ll (marked_norm hG N M K norm)
    (fun i w v => marked_bound N bound i _) D hd zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,marked_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) (insert t (R 2 ∪ R 3)) u / marg (wide M).joint (insert t (R 2 ∪ R 3)) u =
        marg (fun w => M.joint w * k w) (insert t (R 2 ∪ R 3)) (core ∘ u) / marg M.joint (insert t (R 2 ∪ R 3)) (core ∘ u) := by
    have h := wide_marg M (insert t (R 2 ∪ R 3)) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio,projected_do hG] at e
  rw [projected_adjust M z ta ab (fun v => marg (fun w => M.joint w * k w) (insert t (R 2 ∪ R 3)) v /
    marg M.joint (insert t (R 2 ∪ R 3)) v),zx] at e

  simpa only [D,disjoint_singleton_right,ite_not] using e
-- Products of tests permit a different coordinate to center each marked row.
abbrev Vec (n m : ℕ) := Fin n → Fin m

structure Test (G : Graph (Fin n)) where
  k : ℕ
  M : Model G (fun _ => Fin k)
  x : Vec n k
  K : Fin n → Vec n k → ℝ
  loc : ∀ i z w, (∀ j ∈ insert i (G i), z j = w j) → K i z = K i w
  bd : ∀ i z, |K i z| ≤ 1

def Center (P : Test G) (a : Fin n) :=
  ∀ z, ∑ v, P.M.cpt a z v * P.K a (Function.update z a v) = 0

noncomputable def lhsV (H A B : Finset (Fin n)) (t : Fin n) (P : Test G) :=
  ∑ z ∈ off (A ∪ B) P.x, cond P.M.joint A ∅ z * (cond P.M.joint B ∅ z *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) (insert t (A ∪ B)) z / marg P.M.joint (insert t (A ∪ B)) z))

noncomputable def rhsV (H D : Finset (Fin n)) (P : Test G) :=
  ∑ w, P.M.doJoint D P.x w * ∏ i ∈ H, P.K i w

noncomputable def zipVal (m k : ℕ) := Fintype.equivFin (Fin m × Fin k)
abbrev Zip (m k : ℕ) := Fin (Fintype.card (Fin m × Fin k))
variable {k : ℕ}

noncomputable def fstV (w : Fin n → Zip m k) : Vec n m :=
  fun i => ((zipVal m k).symm (w i)).1
noncomputable def sndV (w : Fin n → Zip m k) : Vec n k :=
  fun i => ((zipVal m k).symm (w i)).2
noncomputable def zipV (u : Vec n m) (v : Vec n k) : Fin n → Zip m k :=
  fun i => zipVal m k (u i,v i)

theorem fz (u : Vec n m) (v : Vec n k) : fstV (zipV u v) = u := by
  funext i; simp [fstV,zipV]
theorem sz (u : Vec n m) (v : Vec n k) : sndV (zipV u v) = v := by
  funext i; simp [sndV,zipV]

theorem zipSum (x : Fin n → Zip m k) (S : Finset (Fin n))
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

theorem zipOne (f : Fin m → ℝ) (g : Fin k → ℝ) :
    (∑ v : Zip m k, f ((zipVal m k).symm v).1 * g ((zipVal m k).symm v).2) =
    (∑ v, f v) * ∑ v, g v := by
  rw [← Equiv.sum_comp (zipVal m k)]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,← mul_sum,← sum_mul]

noncomputable abbrev pairTest (P Q : Test G) : Test G where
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

theorem pair_center (P Q : Test G) (a) (h : Center P a ∨ Center Q a) :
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

theorem pair_lhs (P Q : Test G) (H : Finset (Fin n)) :
    lhsV H A B t (pairTest P Q) = lhsV H A B t P * lhsV H A B t Q := by
  let f (U : Test G) (z : Vec n U.k) :=
    cond U.M.joint A ∅ z * (cond U.M.joint B ∅ z *
      (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) (insert t (A ∪ B)) z / marg U.M.joint (insert t (A ∪ B)) z))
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
      marg (fun z => (pairTest P Q).M.joint z * ∏ i ∈ H, (pairTest P Q).K i z) (insert t (A ∪ B)) w =
      marg (fun z => P.M.joint z * ∏ i ∈ H, P.K i z) (insert t (A ∪ B)) (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) (insert t (A ∪ B)) (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g (insert t (A ∪ B)) w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib]
    ring
  have eq : f (pairTest P Q) = fun z => f P (fstV z) * f Q (sndV z) := by
    funext z
    simp only [f,cond,mv,mk,← div_mul_div_comm]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

theorem pair_rhs (P Q : Test G) (H D : Finset (Fin n)) :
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

def Muted (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → lhsV H A B t P = 0

/- Products of models let us impose each centering condition in a separate
coordinate. Unless some single marked row always gives zero, cancellation
of the product yields the identity for arbitrary tests. -/
theorem tensor_reduction (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (hn : ∀ a ∈ N.H ∩ (insert t (R 2 ∪ R 3)), ¬ Muted G N.H (R 2) (R 3) t a)
    (P : Test G) :
    lhsV N.H (R 2) (R 3) t P =
      if t ∈ N.H then 0 else rhsV N.H {t} P := by
  let L := lhsV (G := G) N.H (R 2) (R 3) t
  let J := fun U : Test G => if t ∈ N.H then 0 else rhsV N.H {t} U
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ (insert t (R 2 ∪ R 3))) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨P.k,P.M,P.x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,?_,by simp⟩
      have eq : L Q = 1 := by
        have h (x) : marg P.M.joint (insert t (R 2 ∪ R 3)) x / marg P.M.joint (insert t (R 2 ∪ R 3)) x = 1 :=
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
  have ok (U : Test G) (c : ∀ a ∈ N.H ∩ (insert t (R 2 ∪ R 3)), Center U a) : L U = J U :=
    network_identity hG hr hv N U.M U.x U.K U.loc U.bd
      (fun i hi ha => c i (mem_inter.mpr ⟨hi,ha⟩))
  have e := ok (pairTest P Q) fun a ha => pair_center P Q a (Or.inr (cq a ha))
  have eq := ok Q cq
  unfold L J at e eq
  rw [pair_lhs] at e
  by_cases ht : t ∈ N.H
  · simp only [ite_eq_left ht] at eq
    exact (nq eq).elim
  simp only [ite_eq_right ht, pair_rhs] at e eq ⊢
  rw [← eq] at e
  exact mul_right_cancel₀ nq e


end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
abbrev State (n : ℕ) := Fin n → Fin 4
theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

abbrev Tables (n m : ℕ) := Fin n → (Fin n → Fin m) → Fin m → ℝ

def LocalTables (G : Graph (Fin n)) (P : Tables n m) : Prop :=
  ∀ i w w', (∀ j ∈ G i, w j = w' j) → P i w = P i w'

noncomputable def law (P : Tables n m) (w : Fin n → Fin m) : ℝ := ∏ i, P i w (w i)

def Normal (G : Graph (Fin n)) (P : Tables n m) : Prop :=
  LocalTables G P ∧ (∀ i z v, 0 ≤ P i z v) ∧ ∀ i z, ∑ v, P i z v = 1

noncomputable def segment (P Q : Tables n m) (s : ℝ) : Tables n m :=
  fun i z v => (1-s) * P i z v + s * Q i z v

def Algebraic (f : Tables n m → ℝ) :=
  ∀ P Q, Pol (fun s => f (segment P Q s))

theorem alg_margin (S : Finset (Fin n)) (x : Vec n m) :
    Algebraic (fun P => marg (law P) S x) := by
  intro P Q
  apply pol_sum _ (fun w s => law (segment P Q s) w)
  intro w
  apply pol_prod _ (fun i s => segment P Q s i w (w i))
  intro i
  refine ⟨1,fun _ => ⟨_,deg_const 0 (Q i w (w i) - P i w (w i)),?_⟩⟩
  intro s; unfold segment; ring

theorem alg_mul {f g : Tables n m → ℝ} (hf : Algebraic f) (hg : Algebraic g) :
    Algebraic (fun P => f P * g P) :=
  fun _ _ => pol_mul (hf _ _) (hg _ _)

theorem alg_sub {f g : Tables n m → ℝ} (hf : Algebraic f) (hg : Algebraic g) :
    Algebraic (fun P => f P - g P) := by
  intro P Q
  simpa only [neg_one_mul,sub_eq_add_neg] using
    pol_add (hf P Q) (pol_mul (show Pol (fun _ => -1) from ⟨0,deg_const 0 _⟩) (hg P Q))

theorem pol_zero {f : ℝ → ℝ} (h : Pol f)
    (zero : ∀ x, 0 < x → x < 1 → f x = 0) : ∀ x, f x = 0 := by
  obtain ⟨k,h⟩ := h
  exact fun x => congrFun (deg_eq h (deg_const k 0) zero_lt_one zero) x

theorem pol_cancel {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g)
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

theorem algebraic_exists (hm : 0 < m) {ι : Type} (S : Finset ι)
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

theorem colored_support {X Y Z : Finset (Fin n)} (yz : Disjoint Y Z) (h : ¬ DSep G X Y Z)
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

theorem normal_law {P : Tables n m} (hn : Normal G P)
    {x : Vec n m} (hx : 0 < law P x) (S : Finset (Fin n)) :
    0 < marg (law P) S x :=
  marg_pos (fun w => prod_nonneg fun i _ => hn.2.1 i w _) S hx

theorem contrast {X Y Z : Finset (Fin n)}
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

theorem sub_ac {J : Graph (Fin n)} (hG : Acyclic G) (s : J.Sub G) : Acyclic J := by
  obtain ⟨r,h⟩ := hG
  exact ⟨r, fun i j e => h i j (s _ e)⟩

theorem completeSep {X Y Z : Finset (Fin n)}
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

theorem moral_region (G : Graph (Fin n)) {X Y Z : Finset (Fin n)}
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

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}

def scope (G : Graph (Fin n)) (H : Finset (Fin n)) :=
  H.biUnion fun c => insert c (G c)
theorem in_scope {i : Fin n} : i ∈ scope G H ↔ ∃ c ∈ H, i ∈ insert c (G c) :=
  mem_biUnion
theorem self_scope : H ⊆ scope G H :=
  fun i hi => in_scope.mpr ⟨i,hi,mem_insert_self _ _⟩


/- On a fixed treatment slice the density ratio is P(A) P(B) / P(T,A,B). -/
noncomputable def bias (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (t : Fin n) (w : Vec n m) :=
  marg M.joint A w * marg M.joint B w / marg M.joint (insert t (A ∪ B)) w

theorem mass_identity (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (P : Test G) :
    lhsV H A B t P =
    marg (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w) {t} P.x := by
  classical
  have dis : Disjoint (A ∪ B) ({t} : Finset _) := by simp [ta,tb]
  have splitM (f : Vec n P.k → ℝ) (S : Finset (Fin n)) (hs : t ∉ S) :
      ∑ z ∈ off S P.x, marg f (insert t S) z = marg f {t} P.x := by
    induction S using Finset.induction_on with
    | empty => simp [off_empty]
    | @insert a S ha ih =>
      obtain ⟨e,nt⟩ := not_or.mp (mt mem_insert.mpr hs)
      rw [sum_off_insert ha,insert_comm t a]
      simp only [sum_marg_insert f (show a ∉ insert t S by simp [ha,Ne.symm e]), ih nt]
  rw [← splitM (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w) (A ∪ B) (by simp [ta,tb]),lhsV]
  apply sum_congr rfl
  intro z hz
  let V := insert t (A ∪ B)
  have eq (w : Vec n P.k) (hw : w ∈ agree V z) : bias P.M A B t w = bias P.M A B t z := by
    have e (S : Finset (Fin n)) (s : S ⊆ V) : marg P.M.joint S w = marg P.M.joint S z :=
      marg_congr _ _ fun _ hi => mem_agree.mp hw _ (s hi)
    rw [bias,bias,e A (subset_union_left.trans (subset_insert _ _)),
      e B (subset_union_right.trans (subset_insert _ _)), e V Subset.rfl]
  have norm : marg P.M.joint ∅ z = 1 := by
    rw [marg_empty,← P.M.doJoint_empty z,P.M.sum_doJoint hG]
  rw [marg_eq_agree (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w)]
  rw [sum_congr rfl (fun w hw => congrArg ((P.M.joint w * ∏ i ∈ H, P.K i w) * ·) (eq w hw)),
    ← sum_mul,← marg_eq_agree,cond,cond,union_empty,union_empty,norm,div_one,div_one]
  unfold V bias
  ring

theorem sep_out {X Y Z : Finset (Fin n)}
    (sub : ∀ i j, j ∈ J i → i ∈ U ∧ j ∈ U)
    (u : X ⊆ U) (v : Disjoint Y U) : DSep J X Y Z := by
  refine sep_coloring (· ∈ U) (fun _ h => u h) (fun _ h => disjoint_left.mp v h) ?_
  intro c _ i hi _ j hj _
  have step (i) (hi : i ∈ insert c (J c)) : i ∈ U ↔ c ∈ U := by
    rcases mem_insert.mp hi with rfl|e
    · rfl
    exact iff_of_true (sub _ _ e).2 (sub _ _ e).1
  exact (step _ hi).trans (step _ hj).symm

theorem bias_congr (hJ : Acyclic J) (M : Model J (fun _ => Fin m))
    (sub : ∀ i j, j ∈ J i → i ∈ U ∧ j ∈ U) (_tu : t ∈ U)
    (ab : Disjoint A B) (_tb : t ∉ B)
    {x z : Vec n m} (e : ∀ i ∈ U, x i = z i) : bias M A B t x = bias M A B t z := by
  let L := A
  have part (S : Finset (Fin n)) (w : Vec n m) :
      marg M.joint S w = marg M.joint (S ∩ U) w * marg M.joint (S \ U) w := by
    have ds : DSep J (S ∩ U) (S \ U) ∅ := sep_out sub inter_subset_right
      (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
    have h := globalMarkov hJ M ds w
    have norm : marg M.joint ∅ w = 1 := by rw [marg_empty,← M.doJoint_empty w,M.sum_doJoint hJ]
    rw [cond,cond,union_empty,union_empty,norm,div_one,show S ∩ U ∪ S \ U = S by ext; simp] at h
    exact (div_eq_iff (positive_margin _ _ _).ne').mp h
  have red (w : Vec n m) : bias M A B t w =
      marg M.joint (L ∩ U) w * marg M.joint (B ∩ U) w / marg M.joint (insert t (L ∪ B) ∩ U) w := by
    have ds : DSep J (L \ U) (B \ U) ∅ := by
      apply sep_coloring (· ∈ L \ U) (fun _ h => h)
      · exact fun i hi hh => disjoint_left.mp ab
          (mem_sdiff.mp hh).1 (mem_sdiff.mp hi).1
      intro c _ i hi _ j hj _
      have step (i) (hi : i ∈ insert c (J c)) : i ∈ L \ U ↔ c ∈ L \ U := by
        rcases mem_insert.mp hi with rfl|h
        · rfl
        exact iff_of_false (fun h' => (mem_sdiff.mp h').2 (sub _ _ h).2)
          (fun h' => (mem_sdiff.mp h').2 (sub _ _ h).1)
      exact (step _ hi).trans (step _ hj).symm
    have h := globalMarkov hJ M ds w
    have norm : marg M.joint ∅ w = 1 := by rw [marg_empty,← M.doJoint_empty w,M.sum_doJoint hJ]
    rw [cond,cond,union_empty,union_empty,norm,div_one,← union_sdiff_distrib] at h
    change marg M.joint L w * marg M.joint B w / marg M.joint (insert t (A ∪ B)) w = _
    have seteq : insert t (L ∪ B) \ U = (L ∪ B) \ U := by
      ext i
      by_cases h : i = t
      · simp [h,_tu]
      simp [h]
    rw [part L,part B,part (insert t (L ∪ B)),seteq,(div_eq_iff (positive_margin _ _ _).ne').mp h,
      mul_mul_mul_comm, mul_div_mul_right _ _ (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)).ne']
  have f (S : Finset (Fin n)) : marg M.joint (S ∩ U) x = marg M.joint (S ∩ U) z :=
    marg_congr _ _ fun _ h => e _ (mem_inter.mp h).2
  rw [red,red,f,f,f]

theorem pos_bias (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (t : Fin n) (x : Vec n m) : 0 < bias M A B t x :=
  div_pos (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)) (positive_margin _ _ _)

/- Pin all variables in the marked families except a, then contrast two
values of a. The two coefficients make the test centered in the row of a. -/
theorem pinned {M : Model G (fun _ => Fin m)} {x u : Vec n m}
    (hG : Acyclic G) (ha : a ∈ H) (e : ∀ i, i ≠ a → u i = x i) :
    ∃ P : Test G, Center P a ∧
      (∀ (A B : Finset (Fin n)) (t : Fin n), t ∉ A → t ∉ B →
       lhsV H A B t P =
        marg (fun w => M.joint w * bias M A B t w)
          (insert t (scope G H)) x * M.cpt a x (u a) -
        (if u t = x t then marg (fun w => M.joint w * bias M A B t w)
          (insert t (scope G H)) u * M.cpt a x (x a) else 0)) ∧
      (∀ t, u t = x t → rhsV H {t} P =
        marg (M.doJoint {t} x) (scope G H) x * M.cpt a x (u a) -
        marg (M.doJoint {t} x) (scope G H) u * M.cpt a x (x a)) := by
  classical
  let f (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ insert i (G i), j ≠ a → w j = x j then 1 else 0
  let p := M.cpt a x
  let d (v : Fin m) := (if v = x a then p (u a) else 0) - (if v = u a then p (x a) else 0)
  let K (i : Fin n) (w : Vec n m) := f i w * (if i = a then d (w a) else 1)
  have loc (i w z) (h : ∀ j ∈ insert i (G i), w j = z j) : K i w = K i z := by
    have eq : f i w = f i z := by
      unfold f
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h _ hj])
    by_cases hi : i = a
    · subst i; simp only [K,eq,h _ (mem_insert_self _ _)]
    simp [K,hi,eq]
  have bd (i w) : |K i w| ≤ 1 := by
    have pos (v) : 0 < p v := M.pos _ _ _
    have le (v) : p v ≤ 1 := (single_le_sum (f := p) (fun _ _ => (pos _).le)
      (mem_univ v)).trans_eq (M.norm _ _)
    have b (v) : |d v| ≤ 1 := by
      rw [abs_le]; unfold d
      split_ifs <;> constructor <;> linarith [pos (x a),pos (u a),le (x a),le (u a)]
    unfold K f; split_ifs <;> simp [b]
  let P : Test G := ⟨m,M,x,K,loc,bd⟩
  have cen : Center P a := by
    intro z
    change Vec n m at z
    change (∑ v, M.cpt a z v * K a (Function.update z a v)) = 0
    have fe (v : Fin m) : f a (Function.update z a v) = f a z := by
      unfold f; congr 1
      exact propext (forall₂_congr fun j hj => forall_congr' fun h => by rw [Function.update_of_ne h])
    simp only [K,fe,ite_true,Function.update_self]
    by_cases h : ∀ j ∈ insert a (G a), j ≠ a → z j = x j
    · obtain ⟨r,hr⟩ := hG
      have he : M.cpt a z = p := M.local_ _ _ _ fun j hj =>
        h j (mem_insert_of_mem hj) (ne_of_apply_ne r (hr _ _ hj).ne)
      simp [show f a z = 1 from ite_eq_left h,he,d,mul_sub,mul_ite,sum_sub_distrib]; ring
    simp [show f a z = 0 from ite_eq_right h]
  refine ⟨P,cen,?_,?_⟩
  all_goals
    have prodK (w : Vec n m) :
        (∏ i ∈ H, K i w) =
          (if ∀ i ∈ scope G H, w i = x i then p (u a) else 0) -
          (if ∀ i ∈ scope G H, w i = u i then p (x a) else 0) := by
      simp only [K,prod_mul_distrib,prod_ite_eq',ite_eq_left ha]
      by_cases h : ∀ j ∈ scope G H, j ≠ a → w j = x j
      · have one : (∏ i ∈ H, f i w) = 1 := prod_eq_one fun i hi =>
          ite_eq_left fun j hj => h _ (in_scope.mpr ⟨_,hi,hj⟩)
        have eq (z : Vec n m) (ez : ∀ i, i ≠ a → z i = x i) :
            (∀ i ∈ scope G H, w i = z i) ↔ w a = z a := by
          refine ⟨fun k => k a (self_scope ha),fun k i hi => ?_⟩
          by_cases ne : i = a
          · exact ne.symm ▸ k
          exact (h i hi ne).trans (ez i ne).symm
        simp only [one,one_mul,eq x (fun _ _ => rfl),eq u e,d]
      obtain ⟨j,hj,nj,dj⟩ : ∃ j ∈ scope G H, j ≠ a ∧ w j ≠ x j := by
        by_contra hh; exact h (fun j hj nj => by_contra fun d => hh ⟨j,hj,nj,d⟩)
      obtain ⟨i,hi,ji⟩ := in_scope.mp hj
      rw [prod_eq_zero hi (show f i w = 0 from ite_eq_right (fun g => dj (g j ji nj))),
        zero_mul,ite_eq_right (fun g => dj (g j hj)),
        ite_eq_right (fun g => dj ((g j hj).trans (e j nj))),sub_zero]
  · intro A B t ta tb
    rw [mass_identity hG ta tb]
    change marg (fun w => (M.joint w * ∏ i ∈ H, K i w) * bias M A B t w) {t} x = _
    by_cases et : u t = x t
    · simp only [marg,sum_filter,prodK,ite_eq_left et,sum_mul,← sum_sub_distrib]
      apply sum_congr rfl
      intro w _
      simp only [forall_mem_insert,mem_singleton,forall_eq,et,p]
      split_ifs <;> first | ring1 | tauto
    simp only [marg,sum_filter,prodK,ite_eq_right et,sum_mul,sub_zero]
    apply sum_congr rfl
    intro w _
    have ne (h : w t = x t) (g : ∀ i ∈ scope G H, w i = u i) : False := by
      have eq : t = a := by_contra fun n => et (e _ n)
      exact et ((g t (eq.symm ▸ self_scope ha)).symm.trans h)
    simp only [forall_mem_insert,mem_singleton,forall_eq,p]
    split_ifs <;> first | ring1 | tauto
  · intro t _
    change (∑ w, M.doJoint {t} x w * ∏ i ∈ H, K i w) = _
    simp only [prodK,marg,sum_filter,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl; intro w _
    simp only [p]; split_ifs <;> ring

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}

def Weak (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → lhsV H A B t P = 0 ∨
    (t ∉ H ∧ lhsV H A B t P = rhsV H {t} P)

theorem weak_exists (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (hne : (N.H ∩ insert t (R 2 ∪ R 3)).Nonempty) :
    ∃ a ∈ N.H ∩ insert t (R 2 ∪ R 3), Weak G N.H (R 2) (R 3) t a := by
  by_contra h
  obtain ⟨a,ha⟩ := hne
  apply h
  refine ⟨a,ha,fun P _ => ?_⟩
  rw [tensor_reduction hG hr hv N (fun i hi mu => h ⟨i,hi,fun P c => Or.inl (mu P c)⟩)]
  split <;> simp_all

theorem weak_t (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ht : t ∈ H) (weak : Weak G H A B t t) : False := by
  let x : State n := fun _ => 0
  let u := Function.update x t 1
  let M : Model G (fun _ => Fin 4) := {
    cpt := fun _ _ _ => 1 / 4
    pos := by intros; norm_num
    local_ := by intros; rfl
    norm := by intros; norm_num
  }
  obtain ⟨P,c,l,_⟩ := pinned (M := M) (x := x) (u := u) hG ht
    (fun i hi => Function.update_of_ne hi _ _)
  have eq := l A B t ta tb
  have ne : u t ≠ x t := by simp [u,x]
  rw [(weak P c).resolve_right (fun h => h.1 ht),ite_eq_right ne,sub_zero] at eq
  exact (mul_pos (marg_pos (fun w => (mul_pos (joint_pos M w) (pos_bias M A B t w)).le) _
    (mul_pos (joint_pos M x) (pos_bias M A B t x))) (M.pos _ _ _)).ne eq

theorem sink_prop (M : Model J (fun _ => Fin m))
    (sink : ∀ i, a ∉ J i) (ha : a ∈ U) (pa : J a ⊆ U)
    (D : Finset (Fin n)) (na : a ∉ D)
    {x u : Vec n m} (e : ∀ i, i ≠ a → u i = x i) :
    marg (M.doJoint D x) U x * M.cpt a x (u a) =
    marg (M.doJoint D x) U u * M.cpt a x (x a) := by
  classical
  let f (w : Vec n m) := Function.update w a (u a)
  let g (w : Vec n m) := Function.update w a (x a)
  rw [marg_eq_agree,marg_eq_agree,sum_mul,sum_mul]
  apply sum_nbij' f g
  · intro w hw
    apply mem_agree.mpr; intro i hi
    by_cases ia : i = a
    · simp [f,ia]
    rw [e i ia]; exact (Function.update_of_ne ia _ _).trans (mem_agree.mp hw _ hi)
  · intro w hw
    apply mem_agree.mpr; intro i hi
    by_cases ia : i = a
    · simp [g,ia]
    exact (Function.update_of_ne ia _ _).trans ((mem_agree.mp hw _ hi).trans (e _ ia))
  · intro w hw; simp only [f,g,Function.update_idem,← mem_agree.mp hw _ ha,Function.update_eq_self]
  · intro w hw; simp only [f,g,Function.update_idem,← mem_agree.mp hw _ ha,Function.update_eq_self]
  intro w hw
  have ec (i) : M.cpt i (f w) = M.cpt i w :=
    M.local_ _ _ _ fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj (sink i)) _ _
  have act : (∀ i ∈ D, f w i = x i) ↔ ∀ i ∈ D, w i = x i :=
    forall₂_congr fun i hi => by rw [show f w i = w i from Function.update_of_ne (ne_of_mem_of_not_mem hi na) _ _]
  simp only [Model.doJoint,act]
  split
  · have ah : a ∈ univ \ D := by simp [na]
    have pr : (∏ i ∈ (univ \ D).erase a, M.cpt i (f w) (f w i)) =
        ∏ i ∈ (univ \ D).erase a, M.cpt i w (w i) :=
      prod_congr rfl fun i hi => by rw [ec]; unfold f; rw [Function.update_of_ne (ne_of_mem_erase hi)]
    rw [← mul_prod_erase _ _ ah,← mul_prod_erase (univ \ D) (fun i => M.cpt i (f w) (f w i)) ah,
      pr,ec,M.local_ a w x (fun j hj => mem_agree.mp hw j (pa hj)),
      mem_agree.mp hw _ ha,show f w a = u a from Function.update_self _ _ _]
    ring
  simp

/- If a has no children in the subgraph, the contrast cancels under
intervention. The observational contrast therefore forces the change
of weight to be constant as a varies. -/
theorem weak_bias (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (at' : a ≠ t)
    (weak : Weak G H A B t a) (sub : J.Sub G)
    (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i)
    (M : Model J (fun _ => Fin m)) {x u : Vec n m} (e : ∀ i, i ≠ a → u i = x i) :
    bias M A B t x = bias M A B t u := by
  classical
  obtain ⟨P,c,l,r⟩ := pinned (M := M.lift sub) hG ha e
  let U := insert t (scope G H)
  have up : J a ⊆ scope G H := fun _ hj => in_scope.mpr ⟨_,ha,mem_insert_of_mem (sub a hj)⟩
  have et := e t at'.symm
  have hz : lhsV H A B t P = 0 := by
    rcases weak P c with h | ⟨_,h⟩
    · exact h
    rw [h,r _ et]
    exact sub_eq_zero.mpr (sink_prop M sink (self_scope ha) up {t} (by simp [at']) e)
  have q := l A B t ta tb
  rw [hz,ite_eq_left et,eq_comm,sub_eq_zero] at q
  have bb (w : Vec n m) :
      marg (fun v => M.joint v * bias M A B t v) U w = marg M.joint U w * bias M A B t w := by
    rw [marg_eq_agree,marg_eq_agree,sum_mul]
    apply sum_congr rfl; intro z hz
    congr 1
    apply bias_congr (sub_ac hG sub) M _ (mem_insert_self t (scope G H)) ab tb (mem_agree.mp hz)
    intro i j hj
    have hi := inside i j hj
    exact ⟨mem_insert_of_mem (self_scope hi),mem_insert_of_mem (in_scope.mpr ⟨_,hi,mem_insert_of_mem (sub _ hj)⟩)⟩
  have q' := sink_prop M sink (show a ∈ U from mem_insert_of_mem (self_scope ha))
    (up.trans (subset_insert _ _)) ∅ (notMem_empty _) e
  rw [M.doJoint_empty] at q'
  change marg (fun v => M.joint v * bias M A B t v) U x * M.cpt a x (u a) =
    marg (fun v => M.joint v * bias M A B t v) U u * M.cpt a x (x a) at q
  rw [bb,bb,mul_right_comm,mul_right_comm (marg M.joint U u),q'] at q
  exact mul_left_cancel₀ (mul_pos (positive_margin M _ _) (M.pos _ _ _)).ne' q

theorem flat_sep {X Y : Finset (Fin n)} (ax : a ∈ X)
    (xy : Disjoint X Y)
    (eq : ∀ (M : Model J (fun _ => Fin 4)) (x u : State n), (∀ i, i ≠ a → u i = x i) →
      marg M.joint X x * marg M.joint Y x / marg M.joint (X ∪ Y) x =
      marg M.joint X u * marg M.joint Y u / marg M.joint (X ∪ Y) u) :
    DSep J Y {a} (X \ {a}) := by
  have ay := disjoint_left.mp xy ax
  apply DSep.symm
  apply completeSep (by simp [ay]) (by simp) (xy.symm.mono_right sdiff_subset)
  intro M w
  let p := marg M.joint
  have pos (S z) : 0 < p S z := positive_margin M _ _
  have e (v : Fin 4) :
      p X w * p (X ∪ Y) (Function.update w a v) =
      p (X ∪ Y) w * p X (Function.update w a v) := by
    have q := eq M w (Function.update w a v) (fun i ne => Function.update_of_ne ne _ _)
    rw [marg_congr M.joint Y (z := Function.update w a v) (z' := w)
        (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ay) _ _),
      div_eq_div_iff (pos _ _).ne' (pos _ _).ne',mul_right_comm,mul_right_comm (marg _ _ (Function.update _ _ _))] at q
    rw [mul_comm (p (X ∪ Y) w)]
    exact mul_right_cancel₀ (pos _ _).ne' q
  have tot (S : Finset (Fin n)) (h : a ∈ S) :
      ∑ v, p S (Function.update w a v) = p (S \ {a}) w := by
    have q := sum_marg_insert M.joint (show a ∉ S.erase a by simp) w
    rw [insert_erase h,erase_eq] at q; exact q
  have q := sum_congr (s₁ := univ) rfl (fun v _ => e v)
  rw [← mul_sum,← mul_sum,tot X ax,tot _ (mem_union_left Y ax)] at q
  have e1 : Y ∪ (X \ {a}) = (X ∪ Y) \ {a} := by
    ext i
    have : i ∈ Y → i ≠ a := fun h => ne_of_mem_of_not_mem h ay
    simp only [mem_union,mem_sdiff,mem_singleton]; tauto
  rw [cond,cond,e1,singleton_union,singleton_union,← erase_eq,← erase_eq,insert_erase ax,
    insert_erase (mem_union_left Y ax),div_eq_div_iff (pos _ _).ne' (pos _ _).ne']
  simpa only [erase_eq] using q.symm


theorem flat_block (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (weak : Weak G H A B t a)
    (sub : J.Sub G) (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i)
    (aa : a ∈ A) : DSep J (insert t B) {a} (A \ {a}) := by
  have d := disjoint_insert_right.mpr ⟨ta,ab⟩
  apply flat_sep aa d
  intro M x u e
  have ne := ne_of_mem_of_not_mem aa ta
  have h := weak_bias hG ta tb ab ha ne weak sub inside sink M e
  have eu (S : Finset (Fin n)) (ns : a ∉ S) : marg M.joint S u = marg M.joint S x :=
    marg_congr _ _ (fun i hi => e i (ne_of_mem_of_not_mem hi ns))
  have nb := disjoint_left.mp ab aa
  rw [bias,bias,eu B nb, mul_div_right_comm, mul_div_right_comm (marg _ A u)] at h
  rw [union_insert,eu _ (disjoint_left.mp d aa),mul_div_right_comm,mul_div_right_comm (marg _ A u)]
  exact congrArg (· * marg M.joint (insert t B) x)
    (mul_right_cancel₀ (positive_margin M B x).ne' h)

theorem weak_sep (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (weak : Weak G H A B t a)
    (sub : J.Sub G) (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i) :
    (a ∈ A → DSep J (insert t B) {a} (A \ {a})) ∧
    (a ∈ B → DSep J (insert t A) {a} (B \ {a})) := by
  refine ⟨flat_block hG ta tb ab ha weak sub inside sink,?_⟩
  have sw : Weak G H B A t a := by
    intro P c
    have eq : lhsV H B A t P = lhsV H A B t P := by
      unfold lhsV
      rw [union_comm B A]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [eq]
    exact weak P c
  exact flat_block hG tb ta ab.symm ha sw sub inside sink
end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

/- These are the nodes that can reach Y without using an arrow out of
V. A tip is a variable in V with an arrow into this set. -/
def canopy (G : Graph (Fin n)) (V : Finset (Fin n)) (y : Fin n) :=
  ancestors (under G V) {y}

def Tip (G : Graph (Fin n)) (V : Finset (Fin n)) (y i : Fin n) :=
  i ∈ V ∧ ∃ c ∈ canopy G V y, i ∈ G c

theorem hidden_top (ny : y ∉ V) (hi : i ∈ canopy G V y) : i ∉ V := by
  intro iv
  have p := (mem_ancestors_singleton_iff _ _ _).mp hi
  exact ny ((reach_from_sink (fun _ e => (mem_sdiff.mp e).2 iv) p) ▸ iv)

theorem cut_anc (G : Graph (Fin n)) (V : Finset (Fin n)) :
    ancestors (under G V) V = ancestors G V := by
  apply Subset.antisymm
  · exact back_prop _ _ _ (fun _ h => seed_mem_ancestors _ _ h)
      (fun _ hi _ h => ancestors_parent_closed _ _ hi ((sub_under _ _) _ h))
  apply back_prop
  · exact fun _ h => seed_mem_ancestors _ _ h
  intro c hc i e
  by_cases h : i ∈ V
  · exact seed_mem_ancestors _ _ h
  exact ancestors_parent_closed _ _ hc (mem_sdiff.mpr ⟨e,h⟩)

/- Two families in the ancestors of V belong to the same component
when they are joined by arrows whose tails are outside V. We express
connectivity by propagation of arbitrary predicates. -/
def Clan (G : Graph (Fin n)) (V : Finset (Fin n)) (h i : Fin n) :=
  ∀ P : Fin n → Prop, P h →
    (∀ c ∈ ancestors G V, ∀ p ∈ G c, p ∉ V → (P p ↔ P c)) → P i

theorem clan_self : Clan G V h h := fun _ h _ => h
theorem clan_edge (hc : j ∈ ancestors G V) (e : i ∈ G j) (ni : i ∉ V) :
    Clan G V h i ↔ Clan G V h j :=
  ⟨fun l P a b => (b _ hc _ e ni).mp (l P a b),fun l P a b => (b _ hc _ e ni).mpr (l P a b)⟩
theorem clan_sub (hh : h ∈ ancestors G V) (l : Clan G V h i) :
    i ∈ ancestors G V :=
  l _ hh (fun _ hc _ hp _ => iff_of_true (ancestors_parent_closed _ _ hc hp) hc)

noncomputable def band (G : Graph (Fin n)) (V : Finset (Fin n)) (h : Fin n) : Finset (Fin n) := by
  classical
  exact (univ : Finset (Fin n)).filter (Clan G V h)

theorem in_band : i ∈ band G V h ↔ Clan G V h i := by
  classical
  simp [band]

theorem band_child (hh : h ∈ ancestors G V) (hi : i ∈ band G V h)
    (ni : i ∉ V) : ∃ c ∈ band G V h, i ∈ G c := by
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp (clan_sub hh (in_band.mp hi))
  rcases p.cases_head with rfl|⟨c,e,q⟩
  · exact (ni hv).elim
  have hc := (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,q⟩
  exact ⟨c,in_band.mpr ((clan_edge hc e ni).mp (in_band.mp hi)),e⟩

theorem build_net (G : Graph (Fin n)) (V H : Finset (Fin n)) (t y : Fin n)
    (start : y ∈ H) (out : ∀ i ∈ H, i ∉ V → i ≠ y → ∃ c ∈ H, i ∈ G c)
    (conn : ∀ P : Fin n → Prop, P y →
      (∀ c ∈ H, ∀ i ∈ G c, i ∉ V → i ∈ H → (P i ↔ P c)) → ∀ i ∈ H, P i) :
    ∃ N : Network G V t y, N.H = H := by
  let E := (univ : Finset (Fin n × Fin n)).filter fun e =>
    e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ V ∧ e.1 ∈ G e.2
  refine ⟨⟨H,E,start,fun e he => (mem_filter.mp he).2,?_,?_⟩,rfl⟩
  · intro i hi ni ne
    obtain ⟨c,hc,e⟩ := out i hi ni ne
    exact ⟨c,mem_filter.mpr ⟨mem_univ _,hi,hc,ni,e⟩⟩
  intro S ss sy se
  exact Subset.antisymm ss (fun i hi => conn (· ∈ S) sy
    (fun c hc i e ni hi => se (i,c) (mem_filter.mpr ⟨mem_univ _,hi,hc,ni,e⟩)) i hi)

theorem top_net (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (E : Finset (Fin n))
    (out : ∀ i ∈ E, i ∉ V → ∃ c ∈ E, i ∈ G c)
    (conn : ∀ P : Fin n → Prop, (∀ i ∈ canopy G V y, P i) →
      (∀ c ∈ E, ∀ i ∈ G c, i ∉ V → i ∈ E → (P i ↔ P c)) → ∀ i ∈ E, P i) :
    ∃ N : Network G V t y, N.H = canopy G V y ∪ E := by
  let L := canopy G V y
  apply build_net
  · exact mem_union_left _ (seed_mem_ancestors _ _ (mem_singleton_self _))
  · intro i hi ni ne
    rcases mem_union.mp hi with hi|hi
    · rcases ((mem_ancestors_singleton_iff _ _ _).mp hi).cases_head with e|⟨c,e,q⟩
      · exact (ne e).elim
      exact ⟨c,mem_union_left _ ((mem_ancestors_singleton_iff _ _ _).mpr q),(mem_sdiff.mp e).1⟩
    obtain ⟨c,hc,e⟩ := out _ hi ni
    exact ⟨c,mem_union_right _ hc,e⟩
  intro P py cl
  have top : ∀ i ∈ L, P i := by
    intro i hi
    have aux (i) (p : Reach (under G V) i y) : P i := by
      induction p using Relation.ReflTransGen.head_induction_on with
      | refl => exact py
      | head e q ih =>
        have hc := (mem_ancestors_singleton_iff _ _ _).mpr q
        exact (cl _ (mem_union_left _ hc) _ (mem_sdiff.mp e).1 (mem_sdiff.mp e).2
          (mem_union_left _ (ancestors_parent_closed _ _ hc e))).mpr ih
    exact aux _ ((mem_ancestors_singleton_iff _ _ _).mp hi)
  exact fun i hi => (mem_union.mp hi).elim (top i) (conn P top
    (fun _ hc _ e ni hi => cl _ (mem_union_right _ hc) _ e ni (mem_union_right _ hi)) i)

theorem band_net (t : Fin n) (hh : h ∈ ancestors G V) (ht : h ∈ canopy G V y) :
    ∃ N : Network G V t y, N.H = canopy G V y ∪ band G V h := by
  apply top_net _ _ _ _ _ (fun _ => band_child hh)
  intro P top cl i hi
  refine (in_band.mp hi (fun j => Clan G V h j → P j) (fun _ => top h ht) ?_) (in_band.mp hi)
  -- restrict the propagation to this component
  intro c hc p e np
  by_cases b : Clan G V h c
  · have d := cl _ (in_band.mpr b) p e np (in_band.mpr ((clan_edge hc e np).mpr b))
    exact ⟨fun f _ => d.mp (f ((clan_edge hc e np).mpr b)),fun f _ => d.mpr (f b)⟩
  exact iff_of_true (fun k => (b ((clan_edge hc e np).mp k)).elim) (fun k => (b k).elim)

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

theorem clan_ind (_hh : h ∈ ancestors G V) (P : Fin n → Prop)
    (cl : ∀ c ∈ band G V h, ∀ p ∈ G c, p ∉ V → (P p ↔ P c))
    (hi : i ∈ band G V h) (hj : j ∈ band G V h) : P i ↔ P j := by
  have eq (c) (_hc : i ∈ band G V h) (b : c ∈ band G V h) : P h ↔ P c := by
    refine in_band.mp b (fun k => Clan G V h k → (P h ↔ P k)) (fun _ => Iff.rfl) ?_ (in_band.mp b)
    intro d hd p e np
    have link : Clan G V h p ↔ Clan G V h d := clan_edge hd e np
    exact ⟨fun f l => (f (link.mpr l)).trans (cl _ (in_band.mpr l) _ e np),
      fun f l => (f (link.mp l)).trans (cl _ (in_band.mpr (link.mp l)) _ e np).symm⟩
  exact (eq _ hi hi).symm.trans (eq _ hi hj)

theorem band_no {X Z : Finset (Fin n)} (hh : h ∈ ancestors G V)
    (ha : a ∈ band G V h) (av : a ∈ V) (az : a ∉ Z) (xz : Disjoint X Z)
    (ax : a ∉ X) (total : {a} ∪ X ∪ Z = V)
    (keep : ∀ c ∈ band G V h, ∀ p ∈ G c, p ≠ a → p ∈ J c)
    (sep : DSep J X {a} Z) : Disjoint (scope G (band G V h)) X := by
  have anc (c) (hc : c ∈ band G V h) : c ∈ ancestors J V := by
    have u := clan_sub hh (in_band.mp hc)
    rw [← cut_anc] at u
    obtain ⟨v,hv,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp u
    have step (k) (p : Reach (under G V) c k) (q : Reach (under G V) k v) :
        k ∈ band G V h ∧ Reach J c k := by
      induction p with
      | refl => exact ⟨hc,.refl⟩
      | @tail i j r e ih =>
        obtain ⟨hi,p⟩ := ih (q.head e)
        obtain ⟨g,n⟩ := mem_sdiff.mp e
        have aj := (mem_ancestors_iff_reaches G V j).mpr ⟨v,hv,reach_mono (sub_under _ _) q⟩
        have b := in_band.mpr ((clan_edge aj g n).mp (in_band.mp hi))
        exact ⟨b,p.tail (keep _ b _ g (ne_of_mem_of_not_mem av n).symm)⟩
    exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,(step v r .refl).2⟩
  obtain ⟨P,pa,px,cl⟩ := moral_region _ sep.symm
  rw [total] at cl
  let Q (c : Fin n) := ∀ k ∈ insert c (J c), k ∉ Z → P k
  have edge (c) (hc : c ∈ band G V h) (p) (hp : p ∈ G c) (nv : p ∉ V) :
      Q p ↔ Q c := by
    have e := keep _ hc _ hp (ne_of_mem_of_not_mem av nv).symm
    have nz : p ∉ Z := fun h => nv (total ▸ mem_union_right _ h)
    exact ⟨fun f k hk nk => cl c (anc _ hc) _ (mem_insert_of_mem e) nz _ hk nk
        (f p (mem_insert_self _ _) nz),
      fun f k hk nk => cl p (ancestors_parent_closed _ _ (anc _ hc) e) _ (mem_insert_self _ _) nz
        _ hk nk (f p (mem_insert_of_mem e) nz)⟩
  have qa : Q a := fun k hk nk => cl _ (anc _ ha) a (mem_insert_self _ _) az _ hk nk
    (pa a (mem_singleton_self _) az)
  refine disjoint_left.mpr ?_
  intro i hi ix
  obtain ⟨c,hc,e⟩ := in_scope.mp hi
  apply px i ix (disjoint_left.mp xz ix)
  apply (clan_ind hh Q edge ha hc).mp qa i _ (disjoint_left.mp xz ix)
  exact mem_insert.mpr ((mem_insert.mp e).imp_right fun g =>
    keep _ hc _ g (ne_of_mem_of_not_mem ix ax))

/- A component touching the outcome region can meet only one
summed set and must avoid the treatment altogether. -/
theorem band_pure (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (hh : h ∈ ancestors G V) (ht : h ∈ canopy G V y) :
    Disjoint (scope G (band G V h)) (insert t (R 3)) ∨
    Disjoint (scope G (band G V h)) (insert t (R 2)) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨N,en⟩ := band_net t hh ht
  have non : (N.H ∩ V).Nonempty := by
    rw [← cut_anc] at hh
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hh
    have b (i) (r : Reach (under G V) h i) (q : Reach (under G V) i v) : Clan G V h i := by
      induction r with
      | refl => exact clan_self
      | tail _ e ih =>
        exact (clan_edge ((mem_ancestors_iff_reaches _ _ _).mpr
          ⟨v,hv,reach_mono (sub_under _ _) q⟩) (mem_sdiff.mp e).1 (mem_sdiff.mp e).2).mp (ih (q.head e))
    rw [en]
    exact ⟨v,mem_inter.mpr ⟨mem_union_right _ (in_band.mpr (b _ p .refl)),hv⟩⟩
  subst V
  obtain ⟨a,h1,weak⟩ := weak_exists hG hr hv N non
  obtain ⟨ah,av⟩ := mem_inter.mp h1
  have ne : a ≠ t := by rintro rfl; exact weak_t hG ta tb ah weak
  rw [en] at ah
  have ha := (mem_union.mp ah).resolve_left (fun h => hidden_top ny h av)
  let E := band G (insert t (R 2 ∪ R 3)) h
  let J : Graph (Fin n) := fun i => if i ∈ E then G i \ {a} else ∅
  have keep (i) (hi : i ∈ E) (p) (e : p ∈ G i) (n : p ≠ a) : p ∈ J i := by simp [J,hi,e,n]
  have s : J.Sub G := by intro i; unfold J; split; exact sdiff_subset; exact empty_subset _
  have d := weak_sep hG ta tb ab (by rw [en]; exact ah) weak s
    (by intro i j e; rw [en]; apply mem_union_right; by_contra ni; simp [J,show i ∉ E from ni] at e)
    (by intro i; unfold J; split <;> simp)
  rcases mem_union.mp ((mem_insert.mp av).resolve_left ne) with aa|bb
  · left
    have dj := disjoint_insert_left.mpr ⟨ta,ab.symm⟩
    refine band_no hh ha av (by simp) (dj.mono_right sdiff_subset) (disjoint_right.mp dj aa)
      ?_ keep (d.1 aa)
    ext i
    have : i = a → i ∈ R 2 := by rintro rfl; exact aa
    simp only [mem_union,mem_singleton,mem_insert,mem_sdiff]; tauto
  right
  have dj := disjoint_insert_left.mpr ⟨tb,ab⟩
  refine band_no hh ha av (by simp) (dj.mono_right sdiff_subset) (disjoint_right.mp dj bb)
    ?_ keep (d.2 bb)
  ext i
  have : i = a → i ∈ R 3 := by rintro rfl; exact bb
  simp only [mem_union,mem_singleton,mem_insert,mem_sdiff]; tauto

end

section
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
end
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
noncomputable def restricted (P : State n → ℝ) (X : Finset (Fin n)) (x w : State n) :=
  if ∀ i ∈ X, w i = x i then P w else 0

noncomputable def probAt (P : State n → ℝ) (X : Finset (Fin n)) (x : State n)
    (S : Finset (Fin n)) (w : State n) :=
  marg (restricted P X x) S w / marg P S w

theorem event_product (M : Model J (fun _ => Fin 4)) (x z : State n)
    (X Y S : Finset (Fin n)) (h : X ⊆ S ∨ Y ⊆ S) :
    probAt M.joint (X ∪ Y) x S z =
      probAt M.joint X x S z * probAt M.joint Y x S z := by
  have aux (L D : Finset (Fin n)) (sub : L ⊆ S) :
      probAt M.joint (L ∪ D) x S z = probAt M.joint L x S z * probAt M.joint D x S z := by
    have eq (D : Finset (Fin n)) : probAt M.joint (L ∪ D) x S z =
        if ∀ i ∈ L, z i = x i then probAt M.joint D x S z else 0 := by
      simp only [probAt,marg_eq_agree]
      split
      · next hl =>
          congr 1
          apply sum_congr rfl
          intro w hw
          have e : ∀ i ∈ L, w i = x i := fun i hi => (mem_agree.mp hw i (sub hi)).trans (hl _ hi)
          simp only [restricted,forall_mem_union]; split_ifs <;> tauto
      next hl =>
        apply div_eq_zero_iff.mpr
        left; apply sum_eq_zero; intro w hw
        simp only [restricted,forall_mem_union]
        exact ite_eq_right fun e => hl (fun i hi => (mem_agree.mp hw _ (sub hi)).symm.trans (e.1 _ hi))
    have e := eq ∅
    have z1 : probAt M.joint ∅ x S z = 1 := by
      rw [probAt,show restricted M.joint ∅ x = M.joint by funext w; simp [restricted],div_self (positive_margin M S z).ne']
    rw [union_empty,z1] at e
    rw [eq,e]; split <;> simp
  rcases h with h|h
  · exact aux X Y h
  rw [union_comm,mul_comm]; exact aux Y X h

theorem event_less (hJ : Acyclic J) (M : Model J (fun _ => Fin 4))
    {X S D : Finset (Fin n)} (h : X ⊆ S ∨ (Disjoint X (D ∪ S) ∧ DSep J X D S))
    (x z : State n) :
    probAt M.joint X x (D ∪ S) z = probAt M.joint X x S z := by
  classical
  rcases h with h|⟨dj,ds⟩
  · have aux (T) (sub : X ⊆ T) :
        probAt M.joint X x T z = if ∀ i ∈ X, z i = x i then 1 else 0 := by

      have m : marg (restricted M.joint X x) T z =
          if ∀ i ∈ X, z i = x i then marg M.joint T z else 0 := by
        rw [marg_eq_agree,marg_eq_agree]; split
        · next he => exact sum_congr rfl fun w hw => ite_eq_left fun i hi =>
            (mem_agree.mp hw _ (sub hi)).trans (he i hi)
        next he =>
          apply sum_eq_zero; intro w hw; unfold restricted; apply ite_eq_right; intro g; apply he
          exact fun i hi => (mem_agree.mp hw _ (sub hi)).symm.trans (g _ hi)
      rw [probAt,m]; split <;> simp [(positive_margin M _ _).ne']
    rw [aux _ (h.trans subset_union_right),aux _ h]
  let u (i : Fin n) := if i ∈ X then x i else z i
  have eq (T : Finset (Fin n)) (sub : T ⊆ D ∪ S) :
      probAt M.joint X x T z = cond M.joint X T u := by
    have eu (i) (hi : i ∈ T) : u i = z i := ite_eq_right (disjoint_right.mp dj (sub hi))
    rw [probAt,cond,marg_congr M.joint T eu]
    congr 1
    simp only [marg,sum_filter,restricted,forall_mem_union]
    apply sum_congr rfl; intro w _
    have a : (∀ i ∈ X, w i = u i) ↔ ∀ i ∈ X, w i = x i :=
      forall₂_congr fun i hi => by simp [u,hi]
    have b : (∀ i ∈ T, w i = u i) ↔ ∀ i ∈ T, w i = z i :=
      forall₂_congr fun i hi => by rw [eu _ hi]
    simp only [a,b]; split_ifs <;> tauto
  rw [eq _ Subset.rfl,eq _ subset_union_right,globalMarkov hJ M ds]

/- Mark just the ancestors reached from Y without crossing V. The two
events can then be evaluated under intervention. If their conditional
probabilities use separate groups, summing with the two weights gives
a product of ordinary probabilities. -/
theorem top_moment (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (sj : J.Sub G)
    (M : Model J (fun _ => Fin 4)) (x : State n)
    (X Y : Finset (Fin n)) (cov : X ∪ Y ⊆ scope G (canopy G V y))
    (one : X ⊆ V ∨ Y ⊆ V)
    (hx : X ⊆ R 2 ∨ (Disjoint X V ∧ DSep J X (insert t (R 3)) (R 2)))
    (hy : Y ⊆ R 3 ∨ (Disjoint Y V ∧ DSep J Y (insert t (R 2)) (R 3))) :
    marg (M.doJoint {t} x) (X ∪ Y) x =
      marg M.joint X x * marg M.joint Y x := by
  classical
  let H := canopy G V y
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨N,en⟩ := top_net G V t y ∅ (by simp) (by simp)
  rw [union_empty] at en
  have avoid (i) (hi : i ∈ N.H) := hidden_top ny (show i ∈ canopy G V y from en ▸ hi)
  let K (i : Fin n) (w : State n) : ℝ :=
    if ∀ j ∈ X ∪ Y, j ∈ insert i (G i) → w j = x j then 1 else 0
  have loc (i w z) (h : ∀ j ∈ insert i (G i), w j = z j) : K i w = K i z := by
    unfold K; congr 1
    exact propext (forall₂_congr fun j _ => forall_congr' fun e => by rw [h _ e])
  let P : Test G := ⟨4,M.lift sj,x,K,loc,by intro i w; unfold K; split <;> simp⟩
  have pe (f : State n → ℝ) (w : State n) :
      f w * (∏ i ∈ N.H, K i w) = restricted f (X ∪ Y) x w := by
    unfold restricted
    split
    next h => rw [prod_eq_one (fun i _ => show K i w = 1 from ite_eq_left fun j hj _ => h j hj),mul_one]
    next h =>
      obtain ⟨i,hi,ne⟩ : ∃ i ∈ X ∪ Y, w i ≠ x i := by
        by_contra hn; exact h fun i hi => by_contra fun ne => hn ⟨i,hi,ne⟩
      obtain ⟨c,hc,e⟩ := in_scope.mp (cov hi)
      rw [prod_eq_zero (show c ∈ N.H by rw [en]; exact hc)
        (show K c w = 0 from ite_eq_right fun g => ne (g i hi e)),mul_zero]
  have et : t ∉ N.H := fun h => avoid _ h (by simp [ev])
  have test : (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z * probAt M.joint (X ∪ Y) x V z)) =
      marg (M.doJoint {t} x) (X ∪ Y) x := by
    subst V
    have k := tensor_reduction hG hr hv N
      (fun a ha => (avoid a (mem_inter.mp ha).1 (mem_inter.mp ha).2).elim) P
    rw [ite_eq_right et] at k
    have eq (f : State n → ℝ) : (fun w => f w * ∏ i ∈ N.H, K i w) =
        restricted f (X ∪ Y) x := funext (pe f)
    change (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z * (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w)
        (insert t (R 2 ∪ R 3)) z / _))) =
        ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w at k
    rw [eq,eq] at k
    exact k.trans (by rw [marg,sum_filter]; apply sum_congr rfl; intro w _; unfold restricted; split_ifs <;> rfl)
  have ac := sub_ac hG sj

  have u : V = insert t (R 2) ∪ R 3 := by rw [ev,insert_union]
  have v : V = insert t (R 3) ∪ R 2 := by rw [ev,insert_union,union_comm (R 3)]
  have ex (z) : probAt M.joint X x V z = probAt M.joint X x (R 2) z := by
    rw [v]; apply event_less ac _ (D := insert t (R 3))
    rwa [← v]
  have ey (z) : probAt M.joint Y x V z = probAt M.joint Y x (R 3) z := by
    rw [u]; apply event_less ac _ (D := insert t (R 2))
    rwa [← u]
  have norm (z) : marg M.joint ∅ z = 1 := by rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint ac]

  have pair (z) : cond M.joint (R 2) ∅ z * (cond M.joint (R 3) ∅ z *
      probAt M.joint (X ∪ Y) x V z) =
      marg (restricted M.joint X x) (R 2) z * marg (restricted M.joint Y x) (R 3) z := by
    rw [event_product _ _ _ _ _ _ one,ex,ey,probAt,probAt,cond,cond,union_empty,union_empty,norm,div_one,div_one]
    rw [mul_left_comm (marg M.joint (R 3) z),mul_div_cancel₀ _ (positive_margin _ _ _).ne',
      ← mul_assoc,mul_div_cancel₀ _ (positive_margin _ _ _).ne']
  have total (U S : Finset (Fin n)) :
      ∑ z ∈ off S x, marg (restricted M.joint U x) S z = marg M.joint U x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint U x) (show Disjoint S ∅ by simp) x
  rw [← test,split_sum ab,← total X (R 2),← total Y (R 3),mul_sum]
  simp only [pair]
  apply sum_congr rfl
  intro z hz
  rw [sum_mul]
  have e (w : State n) (hw : w ∈ off (R 2) z) :
      marg (restricted M.joint Y x) (R 3) w = marg (restricted M.joint Y x) (R 3) z := by
    simp only [off,mem_filter] at hw
    exact marg_congr _ _ (fun i hi => hw.2 i (disjoint_right.mp ab hi))
  rw [sum_congr rfl (fun w hw => congrArg (marg (restricted M.joint X x) (R 2) w * ·) (e w hw))]
  have zs : ∑ w ∈ off (R 2) z, marg (restricted M.joint X x) (R 2) w = marg M.joint X x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint X x) (show Disjoint (R 2) ∅ by simp) z
  rw [← sum_mul,← sum_mul,zs,total]
end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
theorem marg_no_source (hG : Acyclic G) (M : Model G (fun _ => Fin m))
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

theorem action_sink (hJ : Acyclic J) (M : Model J (fun _ => Fin 4))
    (sink : ∀ i, t ∉ J i) (nt : t ∉ A) (x : State n) :
    marg (M.doJoint {t} x) A x = marg M.joint A x := by
  apply marg_no_source hJ
  intro h
  obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  exact nt ((reach_from_sink sink p).symm ▸ hj)

theorem clash (hJ : Acyclic J) (h : ∀ (M : Model J (fun _ => Fin 4)) (x : State n),
    marg M.joint ({i} ∪ {j}) x = marg M.joint {i} x * marg M.joint {j} x)
    (ne : i ≠ j) (p : Reach J a i) (q : Reach J a j) : False := by
  have ds : DSep J {i} {j} ∅ := by
    apply completeSep (by simp [ne]) (by simp) (by simp)
    intro M x
    have norm : marg M.joint ∅ x = 1 := by rw [marg_empty,← M.doJoint_empty x,M.sum_doJoint hJ]
    rw [cond,cond,union_empty,union_empty,norm,div_one,h,mul_div_cancel_right₀ _ (positive_margin _ _ _).ne']
  obtain ⟨P,pi,pj,cl⟩ := moral_region J ds
  let S : Finset (Fin n) := {i} ∪ {j} ∪ ∅
  have aux (v) (hv : v ∈ S) (u) (r : Reach J u v) : P u ↔ P v := by
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head e r ih =>
      have m := (mem_ancestors_iff_reaches _ S _).mpr ⟨v,hv,r⟩
      exact Iff.trans ⟨cl _ m _ (mem_insert_of_mem e) (notMem_empty _)
        _ (mem_insert_self _ _) (notMem_empty _),cl _ m _ (mem_insert_self _ _) (notMem_empty _)
        _ (mem_insert_of_mem e) (notMem_empty _)⟩ ih
  exact pj j (by simp) (by simp) ((aux j (by simp [S]) _ q).mp
    ((aux i (by simp [S]) _ p).mpr (pi i (by simp) (by simp))))

theorem tip_scope (hi : Tip G V y i) : i ∈ scope G (canopy G V y) := by
  obtain ⟨_,c,hc,e⟩ := hi
  exact in_scope.mpr ⟨_,hc,mem_insert_of_mem e⟩

theorem tip_pre (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (bt : Tip G V y i) (bi : i ∈ R 2 ∪ R 3) :
    ¬ Reach G t i := by
  intro p
  let J := bar G {t}
  have s : J.Sub G := by intro j; unfold J bar; split; exact empty_subset _; exact Subset.rfl
  obtain ⟨r,rank⟩ := id hG
  have p' : Reach J t i := by
    clear bt bi
    induction p with
    | refl => exact .refl
    | @tail v w q e ih =>
      have ne : w ≠ t := ne_of_apply_ne r ((reach_rank rank q).trans_lt (rank _ _ e)).ne'
      exact ih.tail (by simpa [J,bar,ne] using e)

  have nt : t ∉ R 2 ∪ R 3 := by simp [(apart hr).2.1,(apart hr).2.2.1]
  apply clash (sub_ac hG s) _ (ne_of_mem_of_not_mem bi nt) p' (Relation.ReflTransGen.refl)
  intro M x
  have norm : marg M.joint ∅ x = 1 := by
    rw [marg_empty,← M.doJoint_empty x,M.sum_doJoint (sub_ac hG s)]
  have obs : marg (M.doJoint {t} x) {i} x = marg M.joint {i} x := by
    rcases mem_union.mp bi with ai|bi
    · have e := top_moment hG hr hv ev s M x {i} ∅ (by simp [tip_scope bt])
        (Or.inr (empty_subset _)) (Or.inl (singleton_subset_iff.mpr ai)) (Or.inl (empty_subset _))
      simpa only [union_empty,norm,mul_one] using e
    have e := top_moment hG hr hv ev s M x ∅ {i} (by simp [tip_scope bt])
      (Or.inl (empty_subset _)) (Or.inl (empty_subset _)) (Or.inl (singleton_subset_iff.mpr bi))
    simpa only [empty_union,norm,one_mul] using e
  have fac (w : State n) :
      (if ∀ k ∈ ({i} ∪ {t} : Finset _), w k = x k then M.joint w else 0) =
      (if ∀ k ∈ ({i} : Finset _), w k = x k then M.doJoint {t} x w else 0) * M.cpt t x (x t) := by
    have e := M.local_ t w x (by simp [J,bar])
    by_cases h : w t = x t
    · simp only [Model.doJoint,Model.joint,← erase_eq,← mul_prod_erase univ _ (mem_univ t),
        forall_mem_union,mem_singleton,forall_eq,h,e,ite_true,and_true]
      split <;> simp [mul_comm]
    simp [Model.doJoint,h]
  have ft : marg M.joint {t} x = M.cpt t x (x t) := by
    have eq (w : State n) : (if ∀ j ∈ ({t} : Finset _), w j = x j then M.joint w else 0) =
        M.doJoint {t} x w * M.cpt t x (x t) := by
      by_cases e : w t = x t
      · have et := M.local_ t w x (by simp [J,bar])
        simp [Model.doJoint,e,Model.joint,← erase_eq,← mul_prod_erase univ _ (mem_univ t),et,mul_comm]
      simp [Model.doJoint,e]
    rw [marg,sum_filter]
    simp only [mem_singleton,forall_eq] at eq ⊢
    simp only [eq,← sum_mul,M.sum_doJoint (sub_ac hG s),one_mul]
  rw [ft,← obs]
  simp only [marg,sum_filter,sum_mul]
  exact sum_congr rfl fun w _ => fac w


theorem into_root (root : G t = ∅) (p : Reach G i t) : i = t := by
  rcases p.cases_tail with rfl|⟨j,_,e⟩
  · rfl
  simp [root] at e

theorem top_source (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3))
    (root : G t = ∅)
    (sj : J.Sub G) (sink : ∀ i, t ∉ J i)
    (si : i ∈ scope G (canopy G V y)) (it : i ≠ t)
    (hi : i ∈ R 2 ∨ (i ∉ V ∧ DSep J {i} (insert t (R 3)) (R 2)))
    (a : Fin n) (p : Reach J a i) :
    (¬ Reach J a t) ∧
    ∀ j ∈ scope G (canopy G V y), j ≠ t → i ≠ j →
      (j ∈ R 3 ∨ (j ∉ V ∧ DSep J {j} (insert t (R 2)) (R 3))) →
      (i ∈ V ∨ j ∈ V) → ¬ Reach J a j := by
  have ac := sub_ac hG sj
  have hx : ({i} : Finset _) ⊆ R 2 ∨
      (Disjoint {i} V ∧ DSep J {i} (insert t (R 3)) (R 2)) := by
    simpa [it] using hi
  constructor
  · intro q
    have e := into_root root (reach_mono sj q)
    subst a
    exact it (reach_from_sink sink p).symm
  intro j sj' jt ij hj one r
  apply clash ac _ ij p r
  intro M x
  have q := top_moment hG hr hv ev sj M x {i} {j} (union_subset (singleton_subset_iff.mpr si) (singleton_subset_iff.mpr sj'))
    (by simpa using one) hx (by simpa using hj)
  rwa [action_sink ac M sink (by simp [jt.symm,it.symm])] at q

/- Keep the part leading from h to the first member a of V, and make
a the only exit. Paths onwards from a avoiding arrows out of T survive. -/
theorem isolate_path (hG : Acyclic G) (tv : t ∈ V) (_av : a ∈ V)
    (_nh : h ∉ V) (p : Reach (under G V) h a) :
    ∃ J : Graph (Fin n), J.Sub G ∧ (∀ i, t ∉ J i) ∧ Reach J h a ∧
      (∀ j, Reach (under G {t}) a j → Reach J a j) ∧
      ∀ X Z, X ⊆ V → a ∉ X → a ∈ Z → DSep J {h} X Z := by
  classical
  let L := ancestors (under G V) {a}
  let J : Graph (Fin n) := fun i =>
    if i ∈ L then under G V i else under G {t} i \ (L \ {a})
  have sub : J.Sub G := by
    intro i j e
    unfold J at e; split at e
    · exact (mem_sdiff.mp e).1
    exact (mem_sdiff.mp (mem_sdiff.mp e).1).1
  have la : a ∈ L := seed_mem_ancestors _ _ (mem_singleton_self _)
  have only (i) (il : i ∈ L) (iv : i ∈ V) : i = a :=
    reach_from_sink (fun _ e => (mem_sdiff.mp e).2 iv) ((mem_ancestors_singleton_iff _ _ _).mp il)
  refine ⟨J,sub,?_,?_,?_,?_⟩
  · intro i; unfold J; split <;> simp [under,tv]
  · clear _nh; induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head e q ih =>
      exact ih.head (by simpa only [J,L,ite_eq_left ((mem_ancestors_singleton_iff _ _ _).mpr q)] using e)
  · obtain ⟨r,rank⟩ := id hG
    intro j q
    have le (i) (hi : i ∈ L) : r i ≤ r a :=
      reach_rank rank (reach_mono (sub_under _ _) ((mem_ancestors_singleton_iff _ _ _).mp hi))
    induction q with
    | refl => exact .refl
    | @tail i j q e ih =>
      have gi := reach_mono (sub_under _ _) q
      have ni : i ∉ L \ {a} := by
        intro hi
        exact (not_lt_of_ge (le i (mem_sdiff.mp hi).1))
          (reach_rank_strict rank gi (by simpa [eq_comm] using (mem_sdiff.mp hi).2))
      have nj : j ∉ L := fun hi => (not_lt_of_ge (le _ hi))
        ((reach_rank rank gi).trans_lt (rank _ _ (mem_sdiff.mp e).1))
      exact ih.tail (by rw [show J j = _ from ite_eq_right nj]; exact mem_sdiff.mpr ⟨e,ni⟩)
  intro X Z xv ax az
  apply sep_coloring (· ∈ L)
  · simpa [L,mem_ancestors_singleton_iff] using p
  · exact fun i hi il => ax (only i il (xv hi) ▸ hi)
  intro c _ i hi ni j hj nj
  have edge (i) (hi : i ∈ insert c (J c)) (ni : i ∉ Z) : i ∈ L ↔ c ∈ L := by
    rcases mem_insert.mp hi with rfl|e
    · rfl
    unfold J at e; split at e
    next hc => exact iff_of_true (ancestors_parent_closed _ _ hc e) hc
    next hc => exact iff_of_false (fun h => (mem_sdiff.mp e).2
      (mem_sdiff.mpr ⟨h,by simp [ne_of_mem_of_not_mem az ni |>.symm]⟩)) hc
  exact (edge i hi ni).trans (edge j hj nj).symm

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

theorem anc_piece (hc : i ∈ ancestors G (insert y V)) :
    i ∈ canopy G V y ∨ i ∈ ancestors G V := by
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  rcases mem_insert.mp hv with rfl|hv
  · rcases reach_under_or_through V p with q|⟨u,hu,q,_⟩
    · exact Or.inl ((mem_ancestors_singleton_iff _ _ _).mpr q)
    exact Or.inr ((mem_ancestors_iff_reaches _ _ _).mpr ⟨u,hu,q⟩)
  exact Or.inr ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,hv,p⟩)

def Zone (G : Graph (Fin n)) (V : Finset (Fin n)) (y i : Fin n) :=
  i ∈ canopy G V y ∨
    ∃ h ∈ canopy G V y, h ∈ ancestors G V ∧ i ∈ band G V h

theorem zone_edge (hc : j ∈ ancestors G (insert y V)) (e : i ∈ G j)
    (ni : i ∉ V) : Zone G V y i ↔ Zone G V y j := by
  have top (h : j ∈ canopy G V y) : i ∈ canopy G V y :=
    ancestors_parent_closed _ _ h (mem_sdiff.mpr ⟨e,ni⟩)
  rcases anc_piece hc with h|h
  · exact iff_of_true (Or.inl (top h)) (Or.inl h)
  constructor
  · rintro (hi|⟨v,hv,av,bi⟩)
    · exact Or.inr ⟨i,hi,ancestors_parent_closed _ _ h e,
        in_band.mpr ((clan_edge h e ni).mp clan_self)⟩
    exact Or.inr ⟨v,hv,av,in_band.mpr ((clan_edge h e ni).mp (in_band.mp bi))⟩
  rintro (hj|⟨v,hv,av,bj⟩)
  · exact Or.inl (top hj)
  exact Or.inr ⟨v,hv,av,in_band.mpr ((clan_edge h e ni).mpr (in_band.mp bj))⟩

/- Failure of the outcome removal test places each remaining variable
in a family connected to the outcome. -/
theorem zone_cover (ny : y ∉ V) (ha : a ∈ V)
    (sep : ¬ DSep G {y} {a} (V \ {a})) :
    ∃ c, Zone G V y c ∧ a ∈ insert c (G c) := by
  by_contra hn
  apply sep
  apply sep_coloring (fun i => Zone G V y i ∧ i ∉ V)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact ⟨Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _)),ny⟩
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact fun h => h.2 ha
  rw [union_assoc,singleton_union a,← erase_eq,insert_erase ha,singleton_union,erase_eq]
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ V \ {a}) :
      (Zone G V y k ∧ k ∉ V) ↔ Zone G V y c := by
    have f (z : Zone G V y c) : k ∉ V := by
      intro kv
      have e : k = a := by_contra fun ne => nk (mem_sdiff.mpr ⟨kv,by simp [ne]⟩)
      exact hn ⟨c,z,e ▸ hk⟩
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun z => ⟨z,f z⟩⟩
    exact ⟨fun z => (zone_edge hc e z.2).mp z.1,fun z => ⟨(zone_edge hc e (f z)).mpr z,f z⟩⟩
  exact (aux _ hi ni).trans (aux _ hj nj).symm

theorem red_y (hr : Binding R t y) (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3)) (ha : a ∈ V) (ne : a ≠ t) :
    ¬ DSep G {y} {a} (V \ {a}) := by
  have ab := (apart hr).2.2.2.2.2
  subst V
  rcases mem_union.mp ((mem_insert.mp ha).resolve_left ne) with aa|bb
  · have e : insert t (R 2 ∪ R 3) \ {a} = insert t (R 2 \ {a} ∪ R 3) := by
      ext i; simp only [mem_sdiff,mem_insert,mem_singleton,mem_union]
      have := disjoint_left.mp ab aa
      grind
    rw [e]; exact (red.1 a aa).2
  have e : insert t (R 2 ∪ R 3) \ {a} = insert t (R 2 ∪ R 3 \ {a}) := by
    ext i; simp only [mem_sdiff,mem_insert,mem_singleton,mem_union]
    have := disjoint_right.mp ab bb
    grind
  rw [e]; exact (red.2 a bb).2

theorem sink_block {X : Finset (Fin n)}
    (_hh : h ∈ ancestors G V) (ha : a ∈ band G V h) (av : a ∈ V)
    (sink : ∀ c ∈ ancestors G V, a ∉ G c) (xv : X ⊆ V)
    (dis : Disjoint (scope G (band G V h)) X) :
    DSep G X {a} (V \ (insert a X)) := by
  apply DSep.symm
  apply sep_coloring (fun i => i ∈ band G V h ∧ (i = a ∨ i ∉ V))
  · intro i hi; obtain rfl := mem_singleton.mp hi; exact ⟨ha,Or.inl rfl⟩
  · exact fun i hi p => disjoint_left.mp dis (self_scope p.1) hi
  have e : {a} ∪ X ∪ (V \ insert a X) = V := by
    ext i
    have x : i ∈ X → i ∈ V := fun h => xv h
    have a' : i = a → i ∈ V := by rintro rfl; exact av
    simp only [mem_union,mem_insert,mem_sdiff,mem_singleton]; tauto
  rw [e]
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ V \ insert a X) :
      (k ∈ band G V h ∧ (k = a ∨ k ∉ V)) ↔ c ∈ band G V h := by
    by_cases kv : k ∈ V
    · have vv : k = a ∨ k ∈ X := mem_insert.mp (by_contra fun e => nk (mem_sdiff.mpr ⟨kv,e⟩))
      rcases vv with rfl|x
      · have eq := (mem_insert.mp hk).resolve_right (sink _ hc)
        rw [← eq]; simp
      exact iff_of_false (fun z => disjoint_left.mp dis (self_scope z.1) x)
        (fun z => disjoint_left.mp dis (in_scope.mpr ⟨_,z,hk⟩) x)
    simp only [kv,not_false_eq_true,or_true,and_true,in_band]
    rcases mem_insert.mp hk with rfl|e
    · rfl
    exact clan_edge hc e kv
  exact (aux _ hi ni).trans (aux _ hj nj).symm

theorem terminal_tip (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3)) (ha : a ∈ V) (ne : a ≠ t)
    (sink : ∀ c ∈ ancestors G V, a ∉ G c) : Tip G V y a := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨c,hc,ac⟩ := zone_cover ny ha (red_y hr red ev ha ne)
  rcases hc with hc|⟨h,ht,hh,bc⟩
  · exact ⟨ha,c,hc,(mem_insert.mp ac).resolve_left (ne_of_mem_of_not_mem ha (hidden_top ny hc))⟩
  have eq := (mem_insert.mp ac).resolve_right (sink c (clan_sub hh (in_band.mp bc)))
  subst c
  have pure := band_pure hG hr hv ev hh ht
  have no (X) (xv : X ⊆ V) (d : Disjoint (scope G (band G V h)) X) :=
    sink_block hh bc ha sink xv d
  exfalso
  have aa := self_scope (G := G) bc
  subst V
  rcases mem_union.mp ((mem_insert.mp ha).resolve_left ne) with h2|h3
  · apply (red.1 a h2).1
    have e : insert t (R 2 ∪ R 3) \ insert a (insert t (R 3)) = R 2 \ {a} := by
      ext i; simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
      have d : i ∈ R 2 → i ∉ R 3 := fun q => disjoint_left.mp ab q
      grind
    rw [← e]
    exact no _ (insert_subset_insert _ subset_union_right)
      (pure.resolve_right (fun d => disjoint_left.mp d aa (mem_insert_of_mem h2)))
  apply (red.2 a h3).1
  have e : insert t (R 2 ∪ R 3) \ insert a (insert t (R 2)) = R 3 \ {a} := by
    ext i; simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
    have d : i ∈ R 2 → i ∉ R 3 := fun q => disjoint_left.mp ab q
    grind
  rw [← e]
  exact no _ (insert_subset_insert _ subset_union_left)
    (pure.resolve_left (fun d => disjoint_left.mp d aa (mem_insert_of_mem h3)))

def Leads (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (A : Finset (Fin n)) (i : Fin n) :=
  ∃ v ∈ A, Tip G V y v ∧ Reach (under G {t}) i v

def Other (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (B : Finset (Fin n)) (i : Fin n) :=
  Reach (under G {t}) i t ∨ Leads G V t y B i

/- In a reduced binding, a latest descendant in V is either T or has
an arrow into the ancestors of Y reached without crossing V. -/
theorem routes (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3)) (hi : i ∈ ancestors G V) :
    Leads G V t y (R 2) i ∨ Other G V t y (R 3) i := by
  classical
  obtain ⟨r,rank⟩ := id hG
  let D := V.filter (Reach G i)
  obtain ⟨k,hk,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  obtain ⟨v,hv',mx⟩ := D.exists_max_image r ⟨k,mem_filter.mpr ⟨hk,q⟩⟩
  obtain ⟨vv,p⟩ := mem_filter.mp hv'
  have sink (c) (hc : c ∈ ancestors G V) (e : v ∈ G c) : False := by
    obtain ⟨j,hj,f⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    exact (not_lt_of_ge (mx _ (mem_filter.mpr ⟨hj,(p.tail e).trans f⟩)))
      ((rank _ _ e).trans_le (reach_rank rank f))
  have tt (p : Reach G i t) : Other G V t y (R 3) i :=
    Or.inl (reach_under_of_rank rank _ p fun u hu => Or.inl (by rw [mem_singleton.mp hu]))
  by_cases ne : v = t
  · exact Or.inr (tt (ne ▸ p))
  have tip := terminal_tip hG hr hv red ev vv ne sink
  rcases reach_under_or_through {t} p with q|⟨u,hu,q,_⟩
  · rw [ev] at vv
    rcases mem_union.mp ((mem_insert.mp vv).resolve_left ne) with va|vb
    · exact Or.inl ⟨v,va,tip,q⟩
    exact Or.inr (Or.inr ⟨v,vb,tip,q⟩)
  exact Or.inr (tt (mem_singleton.mp hu ▸ q))

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
/- Classify ancestors by whether they reach an A tip in the graph
with arrows out of T removed. The moment tests exclude reaching both
an A tip and either T or a B tip. The first member of V reached from
an internal outcome ancestor must respect the same classification. -/
def PaintOK (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (A B : Finset (Fin n)) :=
  (∀ i, Leads G V t y A i → ¬ Other G V t y B i) ∧
  (∀ h ∈ canopy G V y, ∀ i ∈ V, Reach (under G V) h i →
    (i ∈ insert t A → ¬ Other G V t y B i) ∧
    (i ∈ B → ¬ Leads G V t y A i))

theorem lead_edge (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3))
    (ok : PaintOK G V t y (R 2) (R 3))
    (hj : j ∈ ancestors G V) (e : i ∈ G j) (nt : i ≠ t) :
    Leads G V t y (R 2) i ↔ Leads G V t y (R 2) j := by
  have e' : i ∈ under G {t} j := mem_sdiff.mpr ⟨e,by simp [nt]⟩
  constructor
  · intro hi
    apply (routes hG hr hv red ev hj).resolve_right
    rintro (p|⟨v,hv,tip,q⟩)
    · exact ok.1 _ hi (Or.inl (p.head e'))
    exact ok.1 _ hi (Or.inr ⟨_,hv,tip,q.head e'⟩)
  rintro ⟨v,hv,tip,q⟩
  exact ⟨_,hv,tip,q.head e'⟩

theorem band_paint (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3))
    (ok : PaintOK G V t y (R 2) (R 3))
    (hh : h ∈ ancestors G V) (ht : h ∈ canopy G V y)
    (si : i ∈ scope G (band G V h)) (iv : i ∈ V) (nt : i ≠ t) :
    Leads G V t y (R 2) i ↔ i ∈ R 2 := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have tv : t ∈ V := by simp [ev]
  have u := hh
  rw [← cut_anc] at u
  obtain ⟨k,kv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp u
  have kb : k ∈ band G V h := by
    have eq (b) (r : Reach (under G V) b k) : Clan G V h b ↔ Clan G V h k := by
      induction r using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head e q ih =>
        exact (clan_edge ((mem_ancestors_iff_reaches _ _ _).mpr ⟨k,kv,reach_mono (sub_under _ _) q⟩)
          (mem_sdiff.mp e).1 (mem_sdiff.mp e).2).trans ih
    exact in_band.mpr ((eq _ p).mp clan_self)
  have parity : Leads G V t y (R 2) i ↔ Leads G V t y (R 2) k := by
    obtain ⟨c,hc,e⟩ := in_scope.mp si
    have d := clan_sub hh (in_band.mp hc)
    have first : Leads G V t y (R 2) i ↔ Leads G V t y (R 2) c := by
      rcases mem_insert.mp e with rfl|g
      · rfl
      exact lead_edge hG hr hv red ev ok d g nt
    apply first.trans
    exact clan_ind hh _ (fun _ b _ g n =>
      lead_edge hG hr hv red ev ok (clan_sub hh (in_band.mp b)) g
        (ne_of_mem_of_not_mem tv n).symm) hc kb
  obtain ⟨ca,cb⟩ := ok.2 h ht k kv p
  have iv' := iv
  rw [ev] at iv' kv
  rw [parity]
  rcases band_pure hG hr hv ev hh ht with d|d
  · have ia := (mem_union.mp ((mem_insert.mp iv').resolve_left nt)).resolve_right (fun x => disjoint_left.mp d si (mem_insert_of_mem x))
    have ka : k ∈ insert t (R 2) := mem_insert.mpr ((mem_insert.mp kv).imp_right
      (fun h => (mem_union.mp h).resolve_right (fun x => disjoint_left.mp d (self_scope kb) (mem_insert_of_mem x))))
    exact iff_of_true ((routes hG hr hv red ev (clan_sub hh (in_band.mp kb))).resolve_right (ca ka)) ia
  have nk := disjoint_left.mp d (self_scope kb)
  have bk := (mem_union.mp ((mem_insert.mp kv).resolve_left (fun e => nk (mem_insert.mpr
    (Or.inl e))))).resolve_left (fun e => nk (mem_insert_of_mem e))
  exact iff_of_false (cb bk) (fun e => disjoint_left.mp d si (mem_insert_of_mem e))

theorem painted (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3))
    (ok : PaintOK G V t y (R 2) (R 3))
    (iv : i ∈ V) (nt : i ≠ t) :
    Leads G V t y (R 2) i ↔ i ∈ R 2 := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨c,hc,e⟩ := zone_cover ny iv (red_y hr red ev iv nt)
  rcases hc with hc|⟨h,ht,hh,b⟩
  · have tip : Tip G V y i := ⟨iv,c,hc,(mem_insert.mp e).resolve_left
      (ne_of_mem_of_not_mem iv (hidden_top ny hc))⟩
    rw [ev] at iv
    rcases mem_union.mp ((mem_insert.mp iv).resolve_left nt) with ia|ib
    · exact iff_of_true ⟨i,ia,tip,.refl⟩ ia
    exact iff_of_false (fun l => ok.1 i l (Or.inr ⟨i,ib,tip,.refl⟩)) (disjoint_right.mp ab ib)
  exact band_paint hG hr hv red ev ok hh ht (in_scope.mpr ⟨_,b,e⟩) iv nt

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

theorem paint_ok (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (root : G t = ∅) (ev : V = insert t (R 2 ∪ R 3)) :
    PaintOK G V t y (R 2) (R 3) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have tv : t ∈ V := by simp [ev]
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  have pair := disjoint_insert_left.mpr ⟨tb,ab⟩
  constructor
  · rintro i ⟨v,va,tip,q⟩
    have r := top_source hG hr hv ev root (sub_under G {t}) (by intro i; simp [under])
      (tip_scope tip) (ne_of_mem_of_not_mem va ta) (Or.inl va) i q
    rintro (it|⟨j,jb,tj,p⟩)
    · exact r.1 it
    exact r.2 j (tip_scope tj) (ne_of_mem_of_not_mem jb tb)
      (ne_of_mem_of_not_mem va (disjoint_right.mp ab jb)) (Or.inl jb) (Or.inl tip.1) p
  intro h hh i iv p
  have nh := hidden_top ny hh
  have ht := (ne_of_mem_of_not_mem tv nh).symm
  obtain ⟨J,s,sink,q,lift,sep⟩ := isolate_path hG tv iv nh p
  have left : insert t (R 2) ⊆ V := by rw [ev]; exact insert_subset_insert _ subset_union_left
  have right : insert t (R 3) ⊆ V := by rw [ev]; exact insert_subset_insert _ subset_union_right
  constructor
  · intro ia
    have ne : i ≠ t := by
      rintro rfl
      exact ht (into_root root (reach_mono s q))
    have m := (mem_insert.mp ia).resolve_left ne
    have outside : i ∉ insert t (R 3) := by simp [ne,disjoint_left.mp ab m]
    have r := top_source hG hr hv ev root s sink (self_scope hh) ht
      (Or.inr ⟨nh,sep _ _ right outside m⟩) h .refl
    rintro (it|⟨j,jb,tj,pj⟩)
    · exact r.1 (q.trans (lift _ it))
    exact r.2 j (tip_scope tj) (ne_of_mem_of_not_mem jb tb)
      (ne_of_mem_of_not_mem tj.1 nh).symm (Or.inl jb) (Or.inr tj.1) (q.trans (lift _ pj))
  rintro ib ⟨j,ja,tj,pj⟩
  have r := top_source hG hr hv ev root s sink (tip_scope tj) (ne_of_mem_of_not_mem ja ta)
    (Or.inl ja) h (q.trans (lift _ pj))
  exact r.2 h (self_scope hh) ht (ne_of_mem_of_not_mem tj.1 nh)
    (Or.inr ⟨nh,sep _ _ left (disjoint_right.mp pair ib) ib⟩) (Or.inl tj.1) .refl


theorem pre (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) :
    t ∉ ancestors G (R 2 ∪ R 3) := by
  intro h
  obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  have nt : t ∉ R 2 ∪ R 3 := by simp [(apart hr).2.1,(apart hr).2.2.1]
  have f (v) (m : v ∈ R 2 ∪ R 3) (tip : Tip G (insert t (R 2 ∪ R 3)) y v)
      (q : Reach (under G {t}) i v) : False :=
    tip_pre hG hr hv rfl tip m (p.trans (reach_mono (sub_under _ _) q))
  rcases routes hG hr hv red rfl (seed_mem_ancestors _ _ (mem_insert_of_mem hi)) with
      ⟨v,m,tip,q⟩|q|⟨v,m,tip,q⟩
  · exact f v (mem_union_left _ m) tip q
  · obtain ⟨rank,d⟩ := hG
    exact (not_lt_of_ge (reach_rank d (reach_mono (sub_under _ _) q)))
      (reach_rank_strict d p (ne_of_mem_of_not_mem hi nt).symm)
  exact f v (mem_union_right _ m) tip q

theorem pre_edge (hG : Acyclic G) (pre : t ∉ ancestors G U)
    (hc : i ∈ ancestors G (insert t U)) (e : j ∈ G i) : j ≠ t := by
  rintro rfl
  obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  rcases mem_insert.mp hk with rfl|hk
  · obtain ⟨r,d⟩ := hG
    exact (not_lt_of_ge (reach_rank d p)) (d _ _ e)
  exact pre ((mem_ancestors_iff_reaches _ _ _).mpr ⟨k,hk,p.head e⟩)

/- With a root treatment, the classification separates A from the
treatment and B in the ancestral graph. -/
theorem no_A (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (np : t ∉ ancestors G (R 2 ∪ R 3)) (ev : V = insert t (R 2 ∪ R 3)) (ok : PaintOK G V t y (R 2) (R 3)) :
    R 2 = ∅ := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro a ha
  apply (red.1 a ha).1
  have tV : t ∈ V := by simp [ev]
  have aV : a ∈ V := by simp [ev,ha]
  apply sep_coloring (fun i => ¬ Leads G V t y (R 2) i)
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact fun h => ok.1 _ h (Or.inl .refl)
    have iv : i ∈ V := by simp [ev,hi]
    exact fun h => disjoint_right.mp ab hi ((painted hG hr hv red ev ok iv
      (ne_of_mem_of_not_mem hi tb)).mp h)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact not_not.mpr ((painted hG hr hv red ev ok aV (ne_of_mem_of_not_mem ha ta)).mpr ha)
  have eq : insert t (R 3) ∪ {a} ∪ (R 2 \ {a}) = V := by
    rw [ev]; ext i
    have h : i = a → i ∈ R 2 := by rintro rfl; exact ha
    simp only [mem_union,mem_insert,mem_sdiff,mem_singleton]; tauto
  rw [eq]
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (G c)) (_nk : k ∉ (R 2 \ {a})) :
      Leads G V t y (R 2) k ↔ Leads G V t y (R 2) c := by
    rcases mem_insert.mp hk with rfl|g
    · rfl
    exact lead_edge hG hr hv red ev ok hc g (pre_edge hG np (ev ▸ hc) g)
  exact not_congr ((aux i hi ni).trans (aux j hj nj).symm)

theorem backdoor (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (v : V = insert t (R 2 ∪ R 3)) :
    DSep (under G {t}) {t} {y} (R 2 ∪ R 3) := by
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have ny : y ∉ V := by simp [v,ty.symm,ya,yb]
  have tv : t ∈ V := by simp [v]
  have nt : ¬ Zone G V y t := by
    rintro (ht|⟨h,ht,ah,b⟩)
    · exact hidden_top ny ht tv
    rcases band_pure hG hr hv v ah ht with d|d <;>
      exact disjoint_left.mp d (self_scope b) (mem_insert_self _ _)
  apply DSep.symm
  apply sep_coloring (fun i => Zone G V y i)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))
  · simpa using nt
  intro c hc i hi ni j hj nj
  have e : {y} ∪ {t} ∪ (R 2 ∪ R 3) = insert y V := by rw [union_assoc,singleton_union,singleton_union,v]
  rw [e] at hc
  obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  have gc := (mem_ancestors_iff_reaches _ _ _).mpr ⟨_,hk,reach_mono (sub_under _ _) p⟩
  have aux (i) (hi : i ∈ insert c (under G {t} c)) (ni : i ∉ R 2 ∪ R 3) :
      Zone G V y i ↔ Zone G V y c := by
    rcases mem_insert.mp hi with rfl|g
    · rfl
    exact zone_edge gc (mem_sdiff.mp g).1 (by rw [v]; simp [ni,show i ≠ t by simpa using (mem_sdiff.mp g).2])
  exact (aux _ hi ni).trans (aux _ hj nj).symm

theorem avoid_sub {S : Finset (Fin n)} (np : t ∉ ancestors G U)
    (sub : S ⊆ U) : t ∉ ancestors G S := by
  intro h
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  exact np ((mem_ancestors_iff_reaches _ _ _).mpr ⟨v,sub hv,p⟩)

theorem root_sep (hG : Acyclic G) (root : G t = ∅)
    (np : t ∉ ancestors G (insert a U)) : DSep G {t} {a} U := by
  have at' : a ≠ t := by
    rintro rfl
    exact np (seed_mem_ancestors _ _ (mem_insert_self _ _))
  apply sep_coloring (· = t) (by simp) (by simp [at'])
  rw [union_assoc,singleton_union,singleton_union]
  intro c hc i hi _ j hj _
  have e (k) (hk : k ∈ insert c (G c)) : k = t ↔ c = t := by
    rcases mem_insert.mp hk with rfl|g
    · rfl
    exact iff_of_false (pre_edge hG np hc g) (by rintro rfl; simp [root] at g)
  exact (e _ hi).trans (e _ hj).symm

/- In the graph with a root treatment, summing over its values
removes it from the conditioning set of an outcome removal. -/
theorem forget_root (hG : Acyclic G) (root : G t = ∅)
    (np : t ∉ ancestors G (insert a U)) (ty : t ≠ y)
    (ay : a ≠ y) (au : a ∉ U) (yu : y ∉ U)
    (ds : DSep G {y} {a} (insert t U)) : DSep G {a} {y} U := by
  have nt : t ∉ insert a U := fun h => np (seed_mem_ancestors _ _ h)
  obtain ⟨ta,tu⟩ := not_or.mp (mt mem_insert.mpr nt)
  apply completeSep (by simp [ay]) (by simp [au]) (by simp [yu])
  intro M w
  have he (z : State n) :
      cond M.joint {a} (insert t ({y} ∪ U)) z = cond M.joint {a} U z := by
    rw [← union_insert,globalMarkov hG M ds.symm]
    exact globalMarkov hG M (root_sep hG root np).symm z
  have tu' : t ∉ ({y} ∪ U) := by simp [ty,tu]
  have sumOne : ∑ v, cond M.joint {t} ({y} ∪ U) (Function.update w t v) = 1 := by
    have q := sum_cond_added M.joint ∅ ({y} ∪ U) (notMem_empty t) tu' w
    rw [insert_empty,show cond M.joint ∅ ({y} ∪ U) w = 1 by
      rw [cond,empty_union,div_self (positive_margin _ _ _).ne']] at q
    exact q
  rw [← tot M {a} ({y} ∪ U) (by simp [ta] : t ∉ ({a} : Finset _)) tu' w]
  simp only [he,const_cond M.joint (by simp [ta] : t ∉ ({a} : Finset _)) tu,← mul_sum,sumOne,mul_one]

theorem decompose (ds : DSep G (insert t B) {a} A)
    (ab : Disjoint A B) (na : a ∉ A) : DSep G {a} B A := by
  obtain ⟨P,l,r,h⟩ := moral_region _ ds.symm
  apply sep_coloring P
  · exact fun _ hi => l _ hi (by rwa [mem_singleton.mp hi])
  · exact fun _ hi => r _ (mem_insert_of_mem hi) (disjoint_right.mp ab hi)
  intro c hc i hi ni j hj nj
  have mem : c ∈ ancestors G ({a} ∪ insert t B ∪ A) := by
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    have sub : {a} ∪ B ∪ A ⊆ ({a} ∪ insert t B ∪ A) :=
      union_subset_union (union_subset_union Subset.rfl (subset_insert _ _)) Subset.rfl
    exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,sub hv,p⟩
  exact ⟨h _ mem _ hi ni _ hj nj,h _ mem _ hj nj _ hi ni⟩

theorem root_empty (hG : Acyclic G) (root : G t = ∅)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) : R 2 = ∅ ∧ R 3 = ∅ := by
  have np := pre hG hr hv red
  have e := no_A hG hr hv red np rfl (paint_ok hG hr hv root rfl)
  refine ⟨e,eq_empty_iff_forall_notMem.mpr ?_⟩
  intro b hb
  apply (red.2 _ hb).1
  rw [e,insert_empty]
  apply root_sep hG root
  rw [← erase_eq,insert_erase hb]
  exact avoid_sub np subset_union_right

theorem cut_sub (G : Graph (Fin n)) (t : Fin n) : (bar G {t}).Sub G := by
  intro i
  unfold bar
  split
  · exact empty_subset _
  exact Subset.rfl

theorem transfer_drop (hG : Acyclic G) (ty : t ≠ y) (ay : a ≠ y)
    (na : a ∉ A) (nb : a ∉ B) (ab : Disjoint A B) (yu : y ∉ A ∪ B)
    (np : t ∉ ancestors G (insert a (A ∪ B)))
    (hd : DSep (bar G {t}) (insert t B) {a} A ∨
          DSep (bar G {t}) {y} {a} (insert t (A ∪ B))) :
    (DSep (bar G {t}) {a} B A ∧ t ∉ ancestors G A ∧ t ∉ ancestors G {a}) ∨
      DSep (bar G {t}) {a} {y} (A ∪ B) := by
  rcases hd with d|d
  · exact Or.inl ⟨decompose d ab na,avoid_sub np (subset_union_left.trans (subset_insert _ _)),
      avoid_sub np (by simp)⟩
  right
  have s := cut_sub G t
  apply forget_root (sub_ac hG s) (by simp [bar]) _ ty ay (by simp [na,nb]) yu d
  intro h
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  exact np ((mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,reach_mono s p⟩)

theorem dropA2_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D_2 0).HoldsSets G (isolateRole R 0 v) ↔
    (DSep (bar G {t}) {v} (R 3) (R 2 \ {v}) ∧ t ∉ ancestors G (R 2 \ {v}) ∧
      t ∉ ancestors G {v}) ∨ DSep (bar G {t}) {v} {y} ((R 2 \ {v}) ∪ R 3) := by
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
  simp [D_2, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

theorem dropB2_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D_2 1).HoldsSets G (isolateRole R 1 v) ↔
    (DSep (bar G {t}) {v} (R 2) (R 3 \ {v}) ∧ t ∉ ancestors G (R 3 \ {v}) ∧
      t ∉ ancestors G {v}) ∨ DSep (bar G {t}) {v} {y} (R 2 ∪ (R 3 \ {v})) := by
  have h1 : isolateRole R 1 v 1 = {y} := (removed hr 1 v).outcome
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
  simp [D_2, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

theorem cut_drop (hG : Acyclic G) (hr : Binding R t y)
    (np : t ∉ ancestors G (R 2 ∪ R 3))
    (i : Fin 2) (v : Fin n) (hin : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets (bar G {t}) (isolateRole R i v)) :
    (D_2 i).HoldsSets G (isolateRole R i v) := by
  obtain ⟨ty,_,_,ya,yb,ab⟩ := apart hr
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · change v ∈ R 2 at hin
    apply (dropA2_iff G hr _).mpr
    exact transfer_drop hG ty (ne_of_mem_of_not_mem hin ya) (by simp)
      (disjoint_left.mp ab hin) (ab.mono_left sdiff_subset) (by simp [ya,yb])
      (by rwa [← insert_union,← erase_eq,insert_erase hin]) ((dropA_iff _ hr _).mp hd)
  change v ∈ R 3 at hin
  apply (dropB2_iff G hr _).mpr
  have d := (dropB_iff _ hr _).mp hd
  rw [union_comm (R 2)] at d ⊢
  exact transfer_drop hG ty (ne_of_mem_of_not_mem hin yb) (by simp)
    (disjoint_right.mp ab hin) (ab.symm.mono_left sdiff_subset) (by simp [ya,yb])
    (by rwa [← insert_union,← erase_eq,insert_erase hin,union_comm]) d

end

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/- Run the same reduction first in G and then in the graph with
incoming arrows at t deleted. -/
theorem reduce_valid (hG : Acyclic G) (P : (Fin 4 → Finset (Fin n)) → Prop)
    (base : ∀ R : Fin 4 → Finset (Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y →
      Reduced G t y (R 2) (R 3) → P R)
    (step : ∀ R : Fin 4 → Finset (Fin n), Binding R t y →
      ∀ (i : Fin 2) (v : Fin n), v ∈ R i.succ.succ →
        (D i).HoldsSets G (isolateRole R i v) → P (remove R i v) → P R)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    P R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply step R hr i v hin hd
      refine ih _ ((size_remove i v hin).trans_eq hm) (removed hr i v) ?_ rfl
      intro card M x
      rw [← removal_preserves hG hr i v hin hd, hv card M x]
    · refine base R hr hv ⟨?_,?_⟩
      · intro v h
        exact not_or.mp (fun hh => rem ⟨0,v,h,(dropA_iff G hr v).mpr hh⟩)
      · intro v h
        exact not_or.mp (fun hh => rem ⟨1,v,h,(dropB_iff G hr v).mpr hh⟩)

theorem cut_pruned (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (np : t ∉ ancestors G (R 2 ∪ R 3)) : Crit.Pruned C_2 D_2 G R := by
  have s := cut_sub G t
  have ac := sub_ac hG s
  have val : SetFormula.ValidAll (bar G {t}) (F.bindSets R) t y :=
    fun card => (hv card).anti s
  refine reduce_valid ac (fun S => t ∉ ancestors G (S 2 ∪ S 3) → Crit.Pruned C_2 D_2 G S)
    ?_ ?_ hr val np
  · intro S hs vs red _
    obtain ⟨e,f⟩ := root_empty ac (by simp [bar]) hs vs red
    exact Crit.Pruned.base _ (by simp [C_2,Crit.HoldsSets,e,f])
  intro S hs i v hin hd ih nt
  have sub (j : Fin 4) : remove S i v j ⊆ S j := by
    by_cases h : j = i.succ.succ
    · subst j
      rw [remove,Function.update_self]
      exact sdiff_subset
    simp [remove, Function.update_of_ne h]
  exact Crit.Pruned.step _ i v hin (cut_drop hG hs nt i v hin hd)
    (ih (avoid_sub nt (union_subset_union (sub 2) (sub 3))))

theorem regroup_id (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  have hs : ∀ i : Fin 4, (![[0], [1], [2], [3]] : Fin 4 → List (Fin 4)) i = [i] :=
    by decide
  funext i
  simp only [regroup, hs, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty]


theorem necessary : Formula.SetNecessary F H := by
  intro n G ac R t y hr hv
  refine reduce_valid ac (H n G) ?_ ?_ hr hv
  · intro S hs vs red
    unfold H
    apply GraphCond.Pruned.base
    refine Or.inr (Or.inr ⟨?_,?_⟩)
    · simpa [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, hs.treatment, hs.outcome]
        using backdoor ac hs vs rfl
    · rw [regroup_id]
      exact cut_pruned ac hs vs (pre ac hs vs red)
  intro S _ i v hin hd ih
  exact GraphCond.Pruned.step S i v hin hd ih
end


end AdjProof

set_option maxHeartbeats 2000000

/- The three displayed steps preserve the value of the bound formula. -/
def F_plain : Formula (Fin 4) :=
  .sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.prob 1 {2, 3})))

section Steps
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (hG : Acyclic G)

theorem eval_adj (S : Fin 4 → Finset (Fin n)) (x : ∀ i, V i) :
    (AdjProof.F.bindSets S).eval M.joint x =
      weighted M (S 2) (S 3) (cond M.joint (S 1) (S 0 ∪ (S 2 ∪ S 3))) x := by
  simp only [AdjProof.F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, biUnion_empty, weighted, off]

include hG in
theorem first_step (hr : Binding R t y) (hw : W_1.HoldsSets G R) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = (AdjProof.F.bindSets R).eval M.joint x := by
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  rw [eval_average, eval_adj]
  unfold average
  rw [ratio_observe M hG (hr.disjoint 1 0 (by decide)) (hr.disjoint 1 2 (by decide))
    (hr.disjoint 1 3 (by decide)) (hr.disjoint 0 2 (by decide))
    (hr.disjoint 0 3 (by decide)) (hr.disjoint 2 3 (by decide)) hw]

include hG in
theorem second_step (hr : Binding R t y) (hw : W_2.HoldsSets G R) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x =
      (AdjProof.F.bindSets ![R 0, R 1, R 2, ∅]).eval M.joint x := by
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  rw [eval_average, eval_adj]
  change average M (R 0) (R 1) (R 2) (R 3) x =
    weighted M (R 2) ∅ (cond M.joint (R 1) (R 0 ∪ (R 2 ∪ ∅))) x
  unfold average
  rw [ratio_ignoreB M hG (hr.disjoint 1 0 (by decide)) (hr.disjoint 1 2 (by decide))
    (hr.disjoint 1 3 (by decide)) (hr.disjoint 2 3 (by decide)) hw,
    weighted_cond M (hr.disjoint 3 2 (by decide)) (hr.disjoint 3 1 (by decide))
      (hr.disjoint 3 0 (by decide))]
  have one (z : ∀ i, V i) : cond M.joint ∅ ∅ z = 1 := by
    rw [cond, empty_union, div_self (Prob.joint_pos M _ _).ne']
  simp only [weighted, union_empty, one, one_mul]

include hG in
theorem third_step (hr : Binding R t y) (hw : W_3.HoldsSets G R) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = (F_plain.bindSets R).eval M.joint x := by
  simp only [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  rw [eval_average]
  unfold average
  rw [ratio_marginal M hG (hr.disjoint 1 0 (by decide)) (hr.disjoint 1 2 (by decide))
    (hr.disjoint 1 3 (by decide)) (hr.disjoint 0 2 (by decide)) hw]
  simp only [F_plain, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, biUnion_empty, weighted, off]
end Steps

section NecessityReduction
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem regroup_id (S : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] S = S := by
  have e : ∀ i : Fin 4, (![[0], [1], [2], [3]] : Fin 4 → List (Fin 4)) i = [i] := by decide
  funext i
  simp only [regroup, e, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty]

/-- Validity transfers in both directions across every allowed removal. -/
theorem valid_remove (hG : Acyclic G) (hr : Binding R t y) (i : Fin 2) (v : Fin n)
    (hin : v ∈ R i.succ.succ) (hd : (D i).HoldsSets G (isolateRole R i v)) :
    SetFormula.ValidAll G (F.bindSets R) t y ↔
      SetFormula.ValidAll G (F.bindSets (remove R i v)) t y := by
  constructor
  · intro hv card M x
    rw [← removal M hG hr i v hin hd, hv card M x]
  · intro hv card M x
    rw [removal M hG hr i v hin hd, hv card M x]

/-- Necessity is established whenever either adjustment step is available. -/
theorem necessary_of_adjustment_step (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hw : W_1.HoldsSets G R ∨ W_2.HoldsSets G R) : H n G R := by
  apply GraphCond.Pruned.base
  right
  rcases hw with hw | hw
  · left
    refine ⟨hw, ?_⟩
    rw [regroup_id]
    change AdjProof.H n G R
    apply AdjProof.necessary n G hG R t y hr
    intro card M x
    exact (first_step M hG hr hw x).symm.trans (hv card M x)
  · right
    left
    refine ⟨hw, ?_⟩
    rw [regroup2]
    change AdjProof.H n G ![R 0, R 1, R 2, ∅]
    apply AdjProof.necessary n G hG _ t y (binding_regroup hr)
    intro card M x
    exact (second_step M hG hr hw x).symm.trans (hv card M x)

theorem necessary_emptyB (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hb : R 3 = ∅) : H n G R := by
  apply necessary_of_adjustment_step hG hr hv
  right
  simpa [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, hb] using
    SetTools.sepEmpty G (R 1) (R 2)

theorem size_remove (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ) :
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

/-- The remaining task is confined to bindings with no permitted removal
and neither of the first two steps. -/
theorem necessary_of_residual
    (residual : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (S : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding S t y →
      SetFormula.ValidAll G (F.bindSets S) t y →
      (∀ (i : Fin 2) (v : Fin n), v ∈ S i.succ.succ →
        ¬ (D i).HoldsSets G (isolateRole S i v)) →
      ¬ W_1.HoldsSets G S → ¬ W_2.HoldsSets G S → H n G S) :
    Formula.SetNecessary F H := by
  intro n G hG R t y hr hv
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ (i : Fin 2) (v : Fin n), v ∈ R i.succ.succ ∧
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i, v, hin, hd⟩ := rem
      apply GraphCond.Pruned.step R i v hin hd
      exact ih _ ((size_remove i v hin).trans_eq hm) (remove R i v)
        (Prob.binding_remove hr i v) ((valid_remove hG hr i v hin hd).mp hv) rfl
    · by_cases hw : W_1.HoldsSets G R ∨ W_2.HoldsSets G R
      · exact necessary_of_adjustment_step hG hr hv hw
      · exact residual n G hG R t y hr hv (fun i v hin hd => rem ⟨i,v,hin,hd⟩)
          (not_or.mp hw).1 (not_or.mp hw).2
end NecessityReduction

namespace PlainProof
open SetTools
set_option maxHeartbeats 2000000
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (hG : Acyclic G)
/- The weight of S can be conditioned on L as well as K, or the
outcome can ignore S. Both allow us to sum out S. -/
include hG in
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
      exact Prob.markov M hG hsl hsk hkl.symm hs.symm z
    simpa only [e] using Prob.total_set M.joint hsy hw x (fun z _ => Prob.joint_pos M _ z)
  · calc
      _ = ∑ z ∈ off S x, cond M.joint S K z * cond M.joint Y (K ∪ L) x := by
        refine sum_congr rfl fun z hz => ?_
        rw [Prob.markov M hG hsy.symm hy hw hs z,
          cond_congr M.joint Y (K ∪ L) (Prob.agree_off hz (disjoint_union_right.mpr ⟨hsy, hw⟩))]
      _ = _ := by rw [← Finset.sum_mul, Prob.normalized M hsk, one_mul]

/-- T is the set of treatment variables in the outcome conditional.
It is empty after the step to the simpler formula. -/
noncomputable def average (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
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
    rw [cond, empty_union, div_self (Prob.joint_pos M _ _).ne']
  simp only [average, empty_union, e, one_mul]

/- Split S off from the first role, factor its weight by the chain rule
and sum it out under either of the two removal conditions. -/
include hG in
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
  rw [union_assoc S A B, Prob.split_sum hsr]
  refine sum_congr rfl fun z _ => ?_
  rw [union_left_comm T A B, ← collapse M hG hsa hsl hal hsy hy hs z,
    Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [Prob.chain M.joint S A ∅ w (Prob.joint_pos M _ _),
    cond_congr M.joint A ∅ (Prob.agree_off hw (by simpa only [union_empty] using hsa)),
    cond_congr M.joint B ∅ (Prob.agree_off hw (by simpa only [union_empty] using hsb)),
    union_empty, union_left_comm T S, union_left_comm T A B]
  ac_rfl

end

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
  {t y : Fin n} {A B : Finset (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
theorem eval_plain (M : Model G V) (S : Fin 4 → Finset (Fin n)) (x : ∀ i, V i) :
  (F_plain.bindSets S).eval M.joint x = average M ∅ (S 1) (S 2) (S 3) x := by
  simp only [F_plain, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, biUnion_empty, average, empty_union, off]
theorem noInfluence (hg : Acyclic G) (M : Model G V) (h : t ∉ ancestors G B)
    (w z : ∀ i, V i) : marg (M.doJoint {t} w) B z = marg M.joint B z := by
  have cl (i) (hi : i ∈ ancestors G B) := paClosed G B hi
  have eq : marg (tilted M t w).joint B z = marg M.joint B z := by
    rw [marginalAnc hg _ cl (ancSelf G B),marginalAnc hg M cl (ancSelf G B)]
    exact sum_congr rfl fun u _ => prod_congr rfl fun i hi =>
      ite_eq_right (ne_of_mem_of_not_mem hi h)
  rw [tiltedMarg] at eq
  linarith only [eq]
def Fell (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) (y : Fin n) :=
  ∀ (card : Fin n → ℕ) (M : Model G fun i => Fin (card i)) x,
    average M ∅ (R 1) (R 2) (R 3) x = marg M.joint {y} x

-- An independent treatment converts this marginal identity to Shape 13.
def extG (G : Graph (Fin n)) : Graph (Fin (n+1)) :=
  Fin.cases ∅ (fun i => (G i).image Fin.succ)

theorem extAc (hg : Acyclic G) : Acyclic (extG G) := by
  obtain ⟨r,h⟩ := hg
  refine ⟨Fin.cases 0 r, ?_⟩
  intro i
  cases i using Fin.cases with
  | zero => simp [extG]
  | succ i =>
    intro j hj
    simp only [extG,Fin.cases_succ,mem_image] at hj
    obtain ⟨k,hk,rfl⟩ := hj
    simpa using h i k hk

def extR (R : Fin 4 → Finset (Fin n)) (j : Fin 4) : Finset (Fin (n+1)) :=
  if j = 0 then {0} else (R j).image Fin.succ

theorem extBind (hr : Binding R t y) : Binding (extR R) 0 y.succ := by
  refine ⟨by simp [extR],by simp [extR,hr.outcome],?_⟩
  intro i j ij
  by_cases hi : i = 0
  · simp [extR,hi, show j ≠ 0 by omega]
  by_cases hj : j = 0
  · simp [extR,hj,hi]
  simpa [extR,hi,hj] using (Finset.disjoint_image (Fin.succ_injective n)).mpr (hr.disjoint i j ij)

theorem extendValid (_hg : Acyclic G) (hr : Binding R t y) (hv : Fell G R y) :
    SetFormula.ValidAll (extG G) (AdjProof.F.bindSets (extR R)) 0 y.succ := by
  intro card M x
  let V := fun i => Fin (card i)
  let u := x 0
  let put := Fin.cons (α := V)
  let L : Model G (fun i => V i.succ) := {
    cpt := fun i z => M.cpt i.succ (put u z)
    local_ := by
      intro i z w h
      apply M.local_
      intro j hj
      simp only [extG,Fin.cases_succ,mem_image] at hj
      obtain ⟨a,ha,rfl⟩ := hj
      simpa [put] using h a ha
    pos := fun _ _ _ => M.pos _ _ _
    norm := fun _ _ => M.norm _ _
  }
  let p := M.cpt 0 x
  have joint (v : V 0) (z : ∀ i : Fin n, V i.succ) :
      M.joint (put v z) = p v * L.joint z := by
    rw [Model.joint,Fin.prod_univ_succ]
    simp only [put, Fin.cons_zero, Fin.cons_succ]
    rw [M.local_ 0 _ x (by simp [extG])]
    congr 1
    apply prod_congr rfl
    intro i _
    change _ = M.cpt i.succ (put u z) (z i)
    rw [M.local_ i.succ _ (put u z) (by
      intro j hj
      simp only [extG,Fin.cases_succ,mem_image] at hj
      obtain ⟨a,_,rfl⟩ := hj
      simp [put])]
  have m (S : Finset (Fin n)) (w : ∀ i, V i) :
      marg M.joint (S.image Fin.succ) w = marg L.joint S (Fin.tail w) := by
    simp only [marg,sum_filter]
    rw [← (Fin.consEquiv V).sum_comp, Fintype.sum_prod_type]
    change (∑ v, ∑ z, if ∀ i ∈ S.image Fin.succ, put v z i = w i then
        M.joint (put v z) else 0) = _
    simp only [joint,forall_mem_image,put,Fin.cons_succ, ← mul_ite_zero, ← mul_sum,← sum_mul]
    rw [show ∑ v, p v = 1 from M.norm 0 x, one_mul]
    rfl
  have mt (S : Finset (Fin n)) (w : ∀ i, V i) :
      marg M.joint (insert 0 (S.image Fin.succ)) w = p (w 0) * marg L.joint S (Fin.tail w) := by
    simp only [marg,sum_filter]
    rw [← (Fin.consEquiv V).sum_comp, Fintype.sum_prod_type]
    change (∑ v, ∑ z, if ∀ i ∈ insert 0 (S.image Fin.succ), put v z i = w i then
        M.joint (put v z) else 0) = _
    rw [sum_eq_single_of_mem (w 0) (mem_univ _),mul_sum]
    · simp only [joint, forall_mem_insert,forall_mem_image,put,Fin.cons_succ,Fin.cons_zero,
        true_and,mul_ite,mul_zero]
      rfl
    intro v _ ne
    simp [put,ne]
  have eff : M.effect 0 y.succ x = marg L.joint {y} (Fin.tail x) := by
    have a : M.joint = fun z => M.cpt 0 z (z 0) * ∏ i ∈ univ \ {0}, M.cpt i z (z i) := by
      funext z
      rw [← erase_eq, mul_prod_erase _ (fun i => M.cpt i z (z i)) (mem_univ 0)]
      rfl
    have b : marg M.joint (insert 0 (({y} : Finset _).image Fin.succ)) x =
        p u * M.effect 0 y.succ x := by
      simp only [Model.effect,marg,sum_filter,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [a]
      simp only [image_singleton,forall_mem_insert,mem_singleton,forall_eq,Model.doJoint,
        M.local_ 0 z x (by simp [extG])]
      by_cases e : z 0 = x 0 <;> simp [p,u,e,mul_ite]
    rw [mt] at b
    exact (mul_left_cancel₀ (M.pos 0 x u).ne' b).symm
  rw [eff,← hv (fun i => card i.succ) L (Fin.tail x), AdjProof.eval_score (extBind hr)]
  simp only [AdjProof.score,extR,show (2 : Fin 4) ≠ 0 by decide,show (3 : Fin 4) ≠ 0 by decide,
    ite_false,← image_union,average,hr.outcome,empty_union]
  apply sum_nbij' (Fin.tail (α := V)) (put u)
  · intro w hw
    simp only [off,mem_filter,mem_univ,true_and] at hw ⊢
    exact fun i hi => hw i.succ (by simpa using hi)
  · intro z hz
    simp only [off,mem_filter,mem_univ,true_and] at hz ⊢
    intro i
    cases i using Fin.cases with
    | zero => simp [put,u]
    | succ i => simpa [put,Fin.tail] using hz i
  · intro w hw
    have he : w 0 = u := by simp only [off,mem_filter] at hw; exact hw.2 _ (by simp)
    rw [← he]
    exact Fin.cons_self_tail w
  · exact fun _ _ => Fin.tail_cons _ _
  intro w _
  have obs0 (S : Finset (Fin n)) :
      cond M.joint (S.image Fin.succ) ∅ w = cond L.joint S ∅ (Fin.tail w) := by
    have he := m ∅ w
    simp only [image_empty] at he
    rw [cond,cond,union_empty,union_empty,m,he]
  rw [obs0,obs0]
  congr 1
  congr 1
  rw [cond, cond,singleton_union,singleton_union, insert_comm,← image_insert,mt,mt,
    mul_div_mul_left _ _ (M.pos 0 x (w 0)).ne']
end

open IdTheory Finset SetTools
set_option maxHeartbeats 1200000
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} {A B : Finset (Fin n)}

theorem extSep {X Z : Finset (Fin n)} {X' Z' : Finset (Fin (n+1))} {v : Fin n}
    (xz : Disjoint X Z) (vz : v ∉ Z)
    (hx : ∀ i ∈ X, i.succ ∈ X') (hz : ∀ i : Fin n, i.succ ∈ Z' ↔ i ∈ Z)
    (ds : DSep (extG G) X' {v.succ} Z') : DSep G X {v} Z := by
  obtain ⟨P,hx',hy',step⟩ := AdjProof.moral_region _ ds
  apply AdjProof.sep_coloring (fun i => P i.succ)
  · exact fun i hi => hx' _ (hx i hi) (mt (hz i).mp (disjoint_left.mp xz hi))
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact hy' _ (mem_singleton_self _) (mt (hz _).mp vz)
  have up : ∀ i ∈ ancestors G (X ∪ {v} ∪ Z),
      i.succ ∈ ancestors (extG G) (X' ∪ {v.succ} ∪ Z') := by
    apply AdjProof.back_prop
    · intro i hi
      apply ancSelf
      simp only [mem_union,mem_singleton] at hi ⊢
      exact hi.imp (fun h => h.imp (hx i) (congrArg Fin.succ)) (hz _).mpr
    intro i h j hj
    apply paClosed _ _ h
    simp [extG,hj]
  intro c hc i hi ni j hj nj
  have lift (q : Fin n) (hq : q ∈ insert c (G c)) :
      q.succ ∈ insert c.succ (extG G c.succ) := by simpa [extG] using hq
  have s := step _ (up _ hc)
  exact ⟨s _ (lift _ hi) (mt (hz _).mp ni) _ (lift _ hj) (mt (hz _).mp nj),
         s _ (lift _ hj) (mt (hz _).mp nj) _ (lift _ hi) (mt (hz _).mp ni)⟩

def Paired (G : Graph (Fin n)) (y : Fin n) (A B : Finset (Fin n)) :=
  ∀ v ∈ A, ¬ DSep G B {v} (A \ {v}) ∧ ¬ DSep G {y} {v} ((A \ {v}) ∪ B)

theorem liftPair (d : Disjoint A B) (ya : y ∉ A) (yb : y ∉ B)
    (pa : Paired G y A B) (w : Fin (n+1)) (hw : w ∈ A.image Fin.succ) :
    ¬ DSep (extG G) (insert 0 (B.image Fin.succ)) {w} (A.image Fin.succ \ {w}) ∧
    ¬ DSep (extG G) {y.succ} {w} (insert 0 ((A.image Fin.succ \ {w}) ∪ B.image Fin.succ)) := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  have vb := disjoint_left.mp d hv
  refine ⟨fun s => (pa v hv).1 ?_,fun s => (pa v hv).2 ?_⟩
  · exact extSep (d.symm.mono_right sdiff_subset) (by simp)
      (by intro i hi; simp [hi]) (by simp) s
  · exact extSep (by simp [ya,yb]) (by simp [vb]) (by simp) (by simp) s
theorem pairA_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D_3 0).HoldsSets G (isolateRole R 0 v) ↔
    DSep G {y} {v} ((R 2 \ {v}) ∪ R 3) ∨ DSep G (R 3) {v} (R 2 \ {v}) := by
  have h0 : isolateRole R 0 v 0 = {t} := by
    change remove R 0 v 0 = _
    exact (Prob.binding_remove hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (Prob.binding_remove hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = R 3 := by
    change Function.update R 2 (R 2 \ {v}) 3 = _
    rw [Function.update_of_ne (by decide)]
  have h4 : isolateRole R 0 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D_3, Crit.HoldsSets, Mut.graphSets, roleUnion, h1,h2,h3,h4]

theorem pairB_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D_3 1).HoldsSets G (isolateRole R 1 v) ↔
    DSep G {y} {v} ((R 2) ∪ (R 3 \ {v})) ∨ DSep G (R 2) {v} (R 3 \ {v}) := by
  have h1 : isolateRole R 1 v 1 = {y} := (Prob.binding_remove hr 1 v).outcome
  have h0 : isolateRole R 1 v 0 = {t} := (Prob.binding_remove hr 1 v).treatment
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D_3, Crit.HoldsSets, Mut.graphSets, roleUnion, h1,h2,h3,h4]



variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem removal_plain (hg : Acyclic G) (hr : Binding R t y)
    (M : Model G V) (i : Fin 2) (v : Fin n) (hin : v ∈ R i.succ.succ)
    (hd : (D_3 i).HoldsSets G (isolateRole R i v)) (x : ∀ i, V i) :
    (F_plain.bindSets R).eval M.joint x =
      (F_plain.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_plain, eval_plain, (Prob.binding_remove hr i v).outcome,hr.outcome]
  have ab := hr.disjoint 2 3 (by decide)
  have ya : y ∉ R 2 := by simpa [hr.outcome] using hr.disjoint 1 2 (by decide)
  have yb : y ∉ R 3 := by simpa [hr.outcome] using hr.disjoint 1 3 (by decide)
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hin
    have eq : remove R 0 v 2 = R 2 \ {v} := Function.update_self ..
    have eq' : remove R 0 v 3 = R 3 := Function.update_of_ne (by decide) ..
    rw [eq,eq']
    have hs := (pairA_iff G hr v).mp hd
    have ha : Disjoint ({v} : Finset (Fin n)) (R 2 \ {v}) := by simp
    have hb : Disjoint ({v} : Finset (Fin n)) (R 3) := by
      simpa using disjoint_left.mp ab hin
    have hy : Disjoint ({v} : Finset (Fin n)) {y} := by
      simp [ne_of_mem_of_not_mem hin ya]
    have e : {v} ∪ (R 2 \ {v}) = R 2 := by
      rw [singleton_union, ← erase_eq, insert_erase hin]
    simpa only [e,empty_union] using drop_part M hg (S := {v}) (T := ∅) (Y := {y}) (A := R 2 \ {v}) (B := R 3) ha
      (by simpa using hb) (by simpa using ab.mono_left sdiff_subset) hy
      (by simp [ya,yb]) (by simpa using hs.symm) x
  · change v ∈ R 3 at hin
    have eq : remove R 1 v 3 = R 3 \ {v} := Function.update_self ..
    have eq' : remove R 1 v 2 = R 2 := Function.update_of_ne (by decide) ..
    rw [eq,eq',average_swap M ∅ {y} (R 2) (R 3),
      average_swap M ∅ {y} (R 2) (R 3 \ {v})]
    have hs := (pairB_iff G hr v).mp hd
    rw [union_comm (R 2)] at hs
    have ha : Disjoint ({v} : Finset (Fin n)) (R 3 \ {v}) := by simp
    have hb : Disjoint ({v} : Finset (Fin n)) (R 2) := by
      simpa using disjoint_right.mp ab hin
    have hy : Disjoint ({v} : Finset (Fin n)) {y} := by
      simp [ne_of_mem_of_not_mem hin yb]
    have e : {v} ∪ (R 3 \ {v}) = R 3 := by
      rw [singleton_union, ← erase_eq, insert_erase hin]
    simpa only [e,empty_union] using drop_part M hg (S := {v}) (T := ∅) (Y := {y}) (A := R 3 \ {v}) (B := R 2) ha
      (by simpa using hb) (by simpa using ab.symm.mono_left sdiff_subset) hy
      (by simp [ya,yb]) (by simpa using hs.symm) x
theorem pruneFell (hg : Acyclic G) (hr : Binding R t y) (hv : Fell G R y)
    (nt : t ∉ ancestors G {y}) : Crit.Pruned C_3 D_3 G R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ, (D_3 i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply Crit.Pruned.step R i v hin hd
      refine ih _ ((AdjProof.size_remove i v hin).trans_eq hm) (Prob.binding_remove hr i v) ?_ rfl
      intro card M x
      rw [← eval_plain M (remove R i v), ← removal_plain hg hr M i v hin hd, eval_plain, hv card M x]
    obtain ⟨_,_,_,ya,yb,d⟩ := AdjProof.apart hr
    have pa : Paired G y (R 2) (R 3) := by
      intro v hv
      exact not_or.mp (fun hh => rem ⟨0,v,hv,(pairA_iff G hr v).mpr hh.symm⟩)
    have pb : Paired G y (R 3) (R 2) := by
      intro v hv
      rw [union_comm]
      exact not_or.mp (fun hh => rem ⟨1,v,hv,(pairB_iff G hr v).mpr hh.symm⟩)
    have re : AdjProof.Reduced (extG G) 0 y.succ (extR R 2) (extR R 3) := by
      refine ⟨liftPair d ya yb pa,?_⟩
      intro w hw
      rw [union_comm]
      exact liftPair d.symm yb ya pb w hw
    have eq := AdjProof.root_empty (extAc hg) (by simp [extG]) (extBind hr) (extendValid hg hr hv) re
    simp [extR] at eq
    exact Crit.Pruned.base R (by
      simp [C_3,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome,eq.1,eq.2,nt])

end
end PlainProof

namespace PlainProof
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem average_update (M : Model G V) (ta : t ∉ R 2) (tb : t ∉ R 3)
    (ty : t ∉ R 1) (x : ∀ i, V i) (v : V t) :
    average M ∅ (R 1) (R 2) (R 3) x =
      average M ∅ (R 1) (R 2) (R 3) (Function.update x t v) := by
  classical
  unfold average
  apply sum_nbij' (fun z => Function.update z t v)
    (fun z => Function.update z t (x t))
  · intro z hz
    simp only [off,mem_filter,mem_univ,true_and] at hz ⊢
    intro i hi
    by_cases e : i = t
    · subst i; simp
    simp only [Function.update_of_ne e]
    exact hz i hi
  · intro z hz
    simp only [off,mem_filter,mem_univ,true_and] at hz ⊢
    intro i hi
    by_cases e : i = t
    · subst i; simp
    simpa only [Function.update_of_ne e] using hz i hi
  · intro z hz
    simp only [off,mem_filter,mem_univ,true_and] at hz
    have h := hz t (by simp [ta,tb])
    rw [Function.update_idem,← h,Function.update_eq_self]
  · intro z hz
    simp only [off,mem_filter,mem_univ,true_and] at hz
    have h := hz t (by simp [ta,tb])
    simp only [Function.update_self] at h
    rw [Function.update_idem,← h,Function.update_eq_self]
  intro z _
  have e {A B : Finset (Fin n)} (h : t ∉ A ∪ B) :
      cond M.joint A B (Function.update z t v) = cond M.joint A B z :=
    cond_congr _ _ _ fun i hi => Function.update_of_ne
      (ne_of_mem_of_not_mem hi h) _ _
  simp only [empty_union]
  rw [e (by simp [ta]),e (by simp [tb]),e (by simp [ta,tb,ty])]

end

open SetTools
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem plain_no_ancestor (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F_plain.bindSets R) t y) : t ∉ ancestors G {y} := by
  obtain ⟨ty,ta,tb,_,_,_⟩ := AdjProof.apart hr
  intro ht
  have hp := firstMoment_pos G hg t y ((AdjProof.mem_ancestors_singleton_iff G t y).mp ht)
  let M := signalModel G t
  let z := fun _ : Fin n => (0 : Fin 2)
  let w := Function.update z t 1
  have val (x : Fin n → Fin 2) : M.effect t y x =
      (1 + bitSign (x y) * atTreatment G t (x t) (scoreAt t y)) / 2 := by
    rw [← do_single G t hg (x t) y ty.symm x, Model.effect,
      M.doJoint_congr {t} (x0 := x) (x0' := fun _ => x t) (by simp)]
  have eq := average_update M (R := R) ta tb (by simp [hr.outcome,ty]) z 1
  have key (x : Fin n → Fin 2) :
      average M ∅ (R 1) (R 2) (R 3) x = M.effect t y x := by
    rw [← eval_plain]
    exact hv (fun _ => 2) M x
  rw [key,key,val,val] at eq
  simp [z,Function.update_of_ne ty.symm,bitSign,firstMoment_zero G hg t] at eq
  linarith

theorem necessary : Formula.SetNecessary F_plain (C_3.pruned D_3) := by
  intro n G hg R t y hr hv
  have nt := plain_no_ancestor hg hr hv
  apply pruneFell hg hr _ nt
  intro card M x
  rw [← eval_plain, hv card M,Model.effect,noInfluence hg M nt]
end
end PlainProof

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- Necessity for the third step, including arbitrary set-valued roles. -/
theorem necessary_of_plain_step (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hw : W_3.HoldsSets G R) : H n G R := by
  apply GraphCond.Pruned.base
  right
  right
  right
  refine ⟨hw,?_⟩
  rw [regroup_id]
  apply PlainProof.necessary n G hg R t y hr
  intro card M x
  exact (third_step M hg hr hw x).symm.trans (hv card M x)
end

section NecessityAllSteps
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- All three simplifications have their exact set-valued necessity conditions. -/
theorem necessary_of_any_step (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hw : W_1.HoldsSets G R ∨ W_2.HoldsSets G R ∨ W_3.HoldsSets G R) : H n G R := by
  rcases hw with hw | hw | hw
  · exact necessary_of_adjustment_step hg hr hv (Or.inl hw)
  · exact necessary_of_adjustment_step hg hr hv (Or.inr hw)
  · exact necessary_of_plain_step hg hr hv hw

/-- The final missing obstruction involves no removals and none of the three steps. -/
theorem necessary_of_no_step_obstruction
    (obstruction : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (S : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding S t y →
      SetFormula.ValidAll G (F.bindSets S) t y →
      (∀ (i : Fin 2) (v : Fin n), v ∈ S i.succ.succ →
        ¬ (D i).HoldsSets G (isolateRole S i v)) →
      ¬ W_1.HoldsSets G S → ¬ W_2.HoldsSets G S → ¬ W_3.HoldsSets G S → False) :
    Formula.SetNecessary F H := by
  apply necessary_of_residual
  intro n G hg S t y hr hv stuck w1 w2
  by_cases w3 : W_3.HoldsSets G S
  · exact necessary_of_plain_step hg hr hv w3
  · exact (obstruction n G hg S t y hr hv stuck w1 w2 w3).elim
end NecessityAllSteps


/- Outcome-cell scaling tests, adapted from the accepted SetShape67 proof.
   The outer weights here are P(A)P(B). -/
namespace SplitSupport
open SetTools SetTools.Binary
open Prob (joint_pos normalized total_set)
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

theorem cond_off (p : (∀ j, V j) → ℝ) {U S W : Finset ι}
    {x z : ∀ j, V j} (hz : z ∈ off U x) (hs : Disjoint U S) (hw : Disjoint U W) :
    cond p S W z = cond p S W x :=
  cond_congr p S W (agree_off hz (disjoint_union_right.mpr ⟨hs, hw⟩))

theorem markov (hg : Acyclic G) (M : Model G V)
    {Y U W : Finset ι} (_hyu : Disjoint Y U) (_hyw : Disjoint Y W)
    (_huw : Disjoint U W) (h : DSep G Y U W) (z : ∀ j, V j) :
    cond M.joint Y (U ∪ W) z = cond M.joint Y W z := by
  exact SetTools.markov hg M h z
structure Apart (T Y A B : Finset ι) : Prop where
  ty : Disjoint T Y
  ta : Disjoint T A
  tb : Disjoint T B
  ya : Disjoint Y A
  yb : Disjoint Y B
  ab : Disjoint A B

end
section
variable {n : ℕ} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
theorem apart_of_binding (hr : Binding R t y) :
    Apart (R 0) (R 1) (R 2) (R 3) :=
  ⟨hr.disjoint 0 1 (by decide), hr.disjoint 0 2 (by decide),
   hr.disjoint 0 3 (by decide), hr.disjoint 1 2 (by decide),
   hr.disjoint 1 3 (by decide), hr.disjoint 2 3 (by decide)⟩

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
noncomputable def score (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  cond M.joint T (Y ∪ A) x * cond M.joint Y (A ∪ B) x
noncomputable def kernel (T Y A B : Finset ι) : (∀ i, V i) → ℝ :=
  Kernel.norm Y (score M T Y A B)
noncomputable def weight (_T A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  cond M.joint A ∅ x * cond M.joint B ∅ x
noncomputable def value (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, weight M T A B z * kernel M T Y A B z

theorem eval_value (R : Fin 4 → Finset ι) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = value M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_div, SetFormula.eval_prob,
    value, weight, kernel, Kernel.norm, score, off]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
end
end SplitSupport

namespace SplitTest

open SetTools SetTools.Binary SetTools.Lines
open SplitSupport
open Prob (joint_pos normalized total_set)
set_option maxHeartbeats 1400000

/- Group equal roots before clearing the denominators. -/
theorem grouped {α : Type} (S : Finset α) (a : α → ℝ → ℝ) (h : α → ℝ) (pa : ∀ i, Poly (a i))
    (c : ℝ)
    (hd : ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ i ∈ S, 0 < 1 - s*h i)
    (he : ∀ s : ℝ, 0 < s → s ≤ 1 → ∑ i ∈ S, a i s / (1 - s*h i) = c)
    (r : ℝ) (hr : r ∈ S.image h) (nr : r ≠ 0) :
    ∑ i ∈ S.filter (fun i => h i = r), a i (1/r) = 0 := by
  classical
  let U := S.image h
  let D (j s : ℝ) := 1-s*j
  let N (j s : ℝ) := ∑ i ∈ S.filter (fun i => h i = j), a i s
  have e (s : ℝ) (hs : 0 < s) (es : s ≤ 1) :
      ∑ j ∈ U, N j s / D j s = c := by
    rw [← he s hs es, ← Finset.sum_fiberwise_of_maps_to (s := S) (t := U)
      (g := h) (fun i hi => mem_image_of_mem _ hi) (fun i => a i s / (1-s*h i))]
    refine sum_congr rfl fun j _ => ?_
    unfold N D
    rw [sum_div]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  let f (j s : ℝ) := N j s * ∏ k ∈ U.erase j, D k s
  let g (s : ℝ) := (∑ j ∈ U, f j s) - c * ∏ j ∈ U, D j s
  have pd (j) : Poly (D j) := by
    have idp : Poly (fun s => s) := by simpa [blend] using linear 0 1
    exact (const 1).sub (idp.mul (const j))
  have pg : Poly g := (sumP U f (fun j _ => (sumP _ a (fun k _ => pa k)).mul (prodP _ D (fun k _ => pd k)))).sub
    ((const c).mul (prodP U D (fun j _ => pd j)))
  have eg := pg.zero (infiniteLine.sdiff (Set.finite_singleton (0 : ℝ))) (by
    intro s hs
    have sp := lt_of_le_of_ne hs.1.1 (Ne.symm hs.2)
    unfold g
    rw [← e s sp hs.1.2, sum_mul, sub_eq_zero]
    refine sum_congr rfl fun j hj => ?_
    have nz : D j s ≠ 0 := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact (hd s sp hs.1.2 i hi).ne'
    rw [← mul_prod_erase U (fun k => D k s) hj,← mul_assoc, div_mul_cancel₀ _ nz]) (1/r)
  have z : D r (1/r) = 0 := by unfold D; rw [div_mul_cancel₀ _ nr,sub_self]
  unfold g at eg
  rw [prod_eq_zero hr z,mul_zero,sub_zero,sum_eq_single_of_mem r hr] at eg
  · apply (mul_eq_zero.mp eg).resolve_right
    refine prod_ne_zero_iff.mpr fun j hj hj0 => ne_of_mem_erase hj ?_
    have hh := sub_eq_zero.mp hj0
    rw [div_mul_eq_mul_div,one_mul,eq_div_iff nr,one_mul] at hh
    exact hh.symm
  · intro b _ h
    unfold f
    rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm h,hr⟩) z,mul_zero]

/- At the highest nonconstant slope, all the residues have the same sign.
The centering hypothesis is obtained by averaging B at fixed A. -/
theorem flat {α : Type} (S : Finset α) (w q h : α → ℝ)
    (c : ℝ) (hw : ∀ i ∈ S, 0 < w i) (hq : ∀ i ∈ S, 0 < q i)
    (cent : ∀ i ∈ S, h i < q i → ∃ j ∈ S, q i < h j ∧ h j ≠ q j)
    (hd : ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ i ∈ S, 0 < 1 - s*h i)
    (he : ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∑ i ∈ S, w i * ((1-s*q i)/(1-s*h i)) = c) :
    ∀ i ∈ S, h i = q i := by
  classical
  intro i hi
  by_contra hn
  let U := S.filter (fun j => h j ≠ q j)
  obtain ⟨j,hj,hm⟩ := exists_max_image U h ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
  have up (k) (hk : k ∈ S) (ek : h k = h j) : q k ≤ h k := by
    by_contra! hh
    obtain ⟨l,hl,el,hq'⟩ := cent k hk hh
    exact (not_lt.mpr (hm l (mem_filter.mpr ⟨hl,hq'⟩))) (ek ▸ hh.trans el)
  obtain ⟨hj,nj⟩ := mem_filter.mp hj
  have pos := lt_of_le_of_ne (up j hj rfl) (Ne.symm nj)
  have nz := ((hq j hj).trans pos).ne'
  have idp : Poly (fun s => s) := by simpa [blend] using linear 0 1
  have hz := grouped S (fun k s => w k * (1-s*q k)) h
      (fun k => (const _).mul ((const 1).sub (idp.mul (const _)))) c hd (by
        intro s hs es
        simpa only [mul_div_assoc] using he s hs es) (h j) (mem_image_of_mem _ hj) nz
  have jp := (hq j hj).trans pos
  have eq (k) : 1 - 1/h j*q k = (h j-q k)/h j := by
    rw [div_mul_eq_mul_div, one_mul, sub_div,div_self nz]
  simp only [eq] at hz
  apply ne_of_gt _ hz
  refine sum_pos' ?_ ⟨j,mem_filter.mpr ⟨hj,rfl⟩,mul_pos (hw _ hj)
    (div_pos (sub_pos.mpr pos) ((hq j hj).trans pos))⟩
  intro k hk
  obtain ⟨hk,ek⟩ := mem_filter.mp hk
  exact mul_nonneg (hw _ hk).le (div_nonneg (sub_nonneg.mpr ((up k hk ek).trans_eq ek))
    ((hq j hj).trans pos).le)


variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} {A B : Finset (Fin n)}

private abbrev Row (n : ℕ) := Fin n → Fin 2

theorem cp (M : Net G) (U S : Finset (Fin n)) (z : Row n) :
    0 < cond M.joint U S z := div_pos (joint_pos M _ _) (joint_pos M _ _)

def Slices (M N : Net G) (y : Fin n) (s : ℝ) : Prop :=
    (∀ S : Finset (Fin n), y ∉ S → ∀ z, marg N.joint S z = marg M.joint S z) ∧
    (∀ S : Finset (Fin n), y ∈ S → ∀ z : Row n, z y = 0 →
      marg N.joint S z = s * marg M.joint S z)

def Testable (G : Graph (Fin n)) (t y : Fin n) :=
  ∀ M : Net G, ∀ s : ℝ, 0 < s → s ≤ 1 →
    ∃ N : Net G, Slices M N y s ∧ N.effect t y (nil _) = s * M.effect t y (nil _)

theorem slices_of_sink (hG : Acyclic G) (ho : ∀ i, y ∉ G i) (ht : t ≠ y) :
    Testable G t y := by
  intro M s hs he
  have good (z : Row n) : 0 < s * M.cpt y z 0 ∧ s * M.cpt y z 0 < 1 := by
    have h := M.norm y z
    rw [Fin.sum_univ_two] at h
    exact ⟨mul_pos hs (M.pos _ _ _), (mul_le_of_le_one_left (M.pos y z 0).le he).trans_lt
      (by linarith only [h,M.pos y z 1])⟩
  let N := toss M y (fun z => s * M.cpt y z 0)
    (fun z w h => by rw [M.local_ _ _ _ h]) good
  have rest (i) (hi : i ≠ y) : M.cpt i = N.cpt i := by simp [N,toss,hi]
  have eq (z : Row n) (hz : z y = 0) (U : Finset (Fin n)) (hu : y ∈ U) :
      ∏ i ∈ U, N.cpt i z (z i) = s * ∏ i ∈ U, M.cpt i z (z i) := by
    rw [← mul_prod_erase _ (fun i => N.cpt i z (z i)) hu,
        ← mul_prod_erase _ (fun i => M.cpt i z (z i)) hu,← mul_assoc,hz]
    rw [show N.cpt y z 0 = s*M.cpt y z 0 by simp [N,toss]]
    congr 1
    exact prod_congr rfl fun i hi => by rw [rest i (ne_of_mem_erase hi)]
  refine ⟨N,⟨sameMarginSink hG ho M N rest,?_⟩,?_⟩
  · intro S hy z hz
    unfold marg
    rw [mul_sum]
    refine sum_congr rfl fun w hw => eq _ ?_ _ (mem_univ _)
    simp only [mem_filter] at hw
    exact (hw.2 _ hy).trans hz
  · unfold Model.effect marg
    rw [mul_sum]
    refine sum_congr rfl fun w hw => ?_
    simp only [mem_filter] at hw
    have e : w y = 0 := hw.2 _ (mem_singleton_self _)
    unfold Model.doJoint
    split
    · exact eq w e _ (by simp [ht.symm])
    · rw [mul_zero]

noncomputable def slope (M : Net G) (t y : Fin n) (A B : Finset (Fin n))
    (z : Row n) : ℝ :=
  let q := cond M.joint {y} A z
  let p := cond M.joint {y} (A ∪ B) z
  let r := cond M.joint {t} ({y} ∪ A) z
  let d := cond M.joint {t} A z
  q + (q - p) * (r/d - 1)

theorem identity {p q r d u v w s : ℝ}
    (h : d = s*q*r + u*v) (hu : s*q + u = 1) (hw : s*p + w = 1)
    (hd : 0 < d) (hp : 0 < p) (hr : 0 < r) (hs : 0 < s)
    (pu : 0 < u) (pv : 0 < v) (pw : 0 < w) :
    let b := q + (q-p)*(r/d-1)
    0 < 1 - s*b ∧
      r*(s*p) / (r*(s*p) + v*w) = s * (r*p/d * ((1-s*q)/(1-s*b))) := by
  intro b
  have e : d*(1-s*b) = (r*(s*p)+v*w)*u := by
    have er : d*(r/d) = r := mul_div_cancel₀ _ hd.ne'
    have ev : v*u = d-s*q*r := by linarith only [h]
    unfold b
    calc
      _ = d*(1-s*q) - s*(q-p)*(d*(r/d)-d) := by ring
      _ = r*(s*p)*u + (d-s*q*r)*w := by rw [er,show u = 1-s*q by linarith,show w = 1-s*p by linarith]; ring
      _ = _ := by rw [← ev]; ring
  have pd : 0 < r*(s*p)+v*w := by positivity
  have pb : 0 < 1-s*b := pos_of_mul_pos_right (e.symm ▸ mul_pos pd pu : 0 < d*(1-s*b)) hd.le
  refine ⟨pb,?_⟩
  rw [div_mul_div_comm,e,show 1-s*q = u by linarith, mul_div_mul_right _ _ pu.ne',
    ← mul_div_assoc,show r*(s*p) = s*(r*p) by ring]

theorem kernel_scale {M N : Net G} {s : ℝ} (hs : 0 < s)
    (sl : Slices M N y s) (d : Apart {t} {y} A B) (z : Row n) (hz : z y = 0) :
    0 < 1 - s * slope M t y A B z ∧
    kernel N {t} {y} A B z = s * (score M {t} {y} A B z / cond M.joint {t} A z *
      ((1 - s * cond M.joint {y} A z) / (1 - s * slope M t y A B z))) := by
  have ya := disjoint_singleton_left.mp d.ya
  have yab : y ∉ A ∪ B := by simp [ya, disjoint_singleton_left.mp d.yb]
  have ty : t ≠ y := by simpa using d.ty
  have h0 : Function.update z y 0 = z := by rw [← hz, Function.update_eq_self]
  have e₁ (S : Finset (Fin n)) (hy : y ∉ S) :
      cond N.joint {y} S z = s * cond M.joint {y} S z := by
    rw [cond,sl.1 S hy,sl.2 _ (by simp) z hz,mul_div_assoc]; rfl
  have e₂ : cond N.joint {t} ({y} ∪ A) z = cond M.joint {t} ({y} ∪ A) z := by
    rw [cond,sl.2 _ (by simp) z hz,sl.2 _ (by simp) z hz,mul_div_mul_left _ _ hs.ne']; rfl
  have e₃ : cond N.joint {t} A z = cond M.joint {t} A z := by
    rw [cond,sl.1 _ (by simp [ya,ty.symm]),sl.1 _ ya]; rfl
  have hu := sum_cond_one N.joint ya z (joint_pos N _ _)
  have hw := sum_cond_one N.joint yab z (joint_pos N _ _)
  have h := cond_total N.joint ya ty z (fun _ => joint_pos N _ _)
  rw [Fin.sum_univ_two,h0,e₁ _ ya] at hu
  rw [Fin.sum_univ_two,h0,e₁ _ yab] at hw
  rw [e₃,Fin.sum_univ_two,h0,e₁ _ ya,← singleton_union,e₂] at h
  unfold kernel Kernel.norm
  have ey := sum_off_insert (notMem_empty y) z (score N {t} {y} A B)
  rw [insert_empty_eq] at ey
  rw [ey, off_empty, sum_singleton,Fin.sum_univ_two,h0]
  unfold score
  rw [e₁ _ yab,e₂]
  exact identity h hu hw (cp M _ _ _) (cp M _ _ _) (cp M _ _ _) hs
    (cp N _ _ _) (cp N _ _ _) (cp N _ _ _)


theorem centered (M : Net G) (d : Apart {t} {y} A B)
    (x z : Row n) (hz : z ∈ off (A ∪ B) x)
    (h : slope M t y A B z < cond M.joint {y} A z) :
    ∃ u ∈ off (A ∪ B) x, cond M.joint {y} A z < slope M t y A B u ∧
      slope M t y A B u ≠ cond M.joint {y} A u := by
  let f := cond M.joint B A
  let q := cond M.joint {y} A
  let p := cond M.joint {y} (A ∪ B)
  let r := cond M.joint {t} ({y} ∪ A) z / cond M.joint {t} A z - 1
  have k := disjoint_union_right.mpr ⟨d.yb.symm,d.ab.symm⟩
  have eq (u) (hu : u ∈ off B z) : q u = q z := cond_off _ hu d.yb.symm d.ab.symm
  have e (u) (hu : u ∈ off B z) :
      slope M t y A B u = q z + (q z - p u)*r := by
    unfold slope
    simp only [cond_off _ hu d.yb.symm d.ab.symm,cond_off _ hu d.tb.symm k,
      cond_off _ hu d.tb.symm d.ab.symm]
    rfl
  have tot : ∑ u ∈ off B z, f u * p u = q z := by
    unfold f p q
    rw [union_comm A B]
    exact total_set _ d.yb.symm d.ab.symm z (fun _ _ => joint_pos M _ _)
  have one : ∑ u ∈ off B z, f u = 1 := normalized M d.ab.symm z
  have sum : ∑ u ∈ off B z, f u * (slope M t y A B u - q z) = 0 := by
    calc
      _ = ∑ u ∈ off B z, (f u*q z - f u*p u)*r := by
        refine sum_congr rfl fun u hu => ?_
        rw [e u hu]; ring
      _ = _ := by rw [← sum_mul,sum_sub_distrib,tot,← sum_mul,one,one_mul,sub_self,zero_mul]
  by_contra hn
  have neg : ∑ u ∈ off B z, f u * (slope M t y A B u - q z) < 0 := by
    refine sum_neg' ?_ ⟨z,by simp [off],mul_neg_of_pos_of_neg (cp M _ _ _) (sub_neg.mpr h)⟩
    intro u hu
    apply mul_nonpos_of_nonneg_of_nonpos (cp M _ _ _).le
    apply sub_nonpos.mpr
    by_contra! hlt
    apply hn
    refine ⟨u,?_,hlt,?_⟩
    · simp only [off,mem_filter] at hz hu ⊢
      exact ⟨mem_univ _, fun i hi => (hu.2 i (fun hb => hi (mem_union_right _ hb))).trans (hz.2 i hi)⟩
    · change _ ≠ q u
      rw [eq u hu]
      exact hlt.ne'
  exact neg.ne sum

theorem forced (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (test : Testable G t y) (M : Net G) :
    cond M.joint {t} ({y} ∪ R 2) (nil _) = cond M.joint {t} (R 2) (nil _) ∨
    ∀ z ∈ off (R 3) (nil _), cond M.joint {y} (R 2 ∪ R 3) z = cond M.joint {y} (R 2) z := by
  let A := R 2
  let B := R 3
  let x := nil (Fin n)
  have d : Apart {t} {y} A B := by
    simpa only [hr.outcome,hr.treatment] using apart_of_binding hr
  let q := cond M.joint {y} A
  let w := fun z => SplitSupport.weight M {t} A B z * (score M {t} {y} A B z / cond M.joint {t} A z)
  let S := off (A ∪ B) x
  have hz (z) (h : z ∈ S) : z y = 0 := by
    simp only [S,off,mem_filter] at h
    exact h.2 y (by simp [disjoint_singleton_left.mp d.ya,disjoint_singleton_left.mp d.yb])
  have hw (z) (_ : z ∈ S) : 0 < w z := mul_pos (mul_pos (cp _ _ _ _) (cp _ _ _ _))
      (div_pos (mul_pos (cp _ _ _ _) (cp _ _ _ _)) (cp _ _ _ _))
  have hd (s : ℝ) (hs : 0 < s) (he : s ≤ 1) (z) (h : z ∈ S) :
      0 < 1-s*slope M t y A B z := by
    obtain ⟨N,sl,_⟩ := test M s hs he
    exact (kernel_scale hs sl d z (hz z h)).1
  have h := flat S w q (slope M t y A B) (M.effect t y x) hw (fun _ _ => cp _ _ _ _)
    (centered M d x) hd (by
      intro s hs he
      obtain ⟨N,sl,ef⟩ := test M s hs he
      have ev := hv (fun _ => 2) N x
      rw [eval_value,hr.treatment,hr.outcome] at ev
      change value N {t} {y} A B x = N.effect t y (nil _) at ev
      rw [ef] at ev
      apply mul_left_cancel₀ hs.ne'
      rw [← ev,mul_sum]
      refine sum_congr rfl fun z h => ?_
      rw [(kernel_scale hs sl d z (hz z h)).2]
      have ya := disjoint_singleton_left.mp d.ya
      have yb := disjoint_singleton_left.mp d.yb
      have yt : y ≠ t := by simpa using d.ty.symm
      have ew : SplitSupport.weight N {t} A B z = SplitSupport.weight M {t} A B z := by
        unfold SplitSupport.weight cond
        rw [sl.1 _ (by simp [ya]),sl.1 ∅ (by simp),sl.1 _ (by simp [yb])]
      rw [ew]
      unfold w q
      ring)
  by_cases et : cond M.joint {t} ({y} ∪ A) x = cond M.joint {t} A x
  · exact Or.inl et
  right
  intro z hzb
  have hzs : z ∈ S := by
    simp only [off,mem_filter] at hzb
    simp only [S,off,mem_filter]
    exact ⟨mem_univ _,fun i hi => hzb.2 i (fun hb => hi (mem_union_right _ hb))⟩
  have e := h z hzs
  unfold slope q at e
  simp only [add_eq_left] at e
  rcases mul_eq_zero.mp e with e | e
  · exact (sub_eq_zero.mp e).symm
  · rw [cond_off _ hzb d.tb.symm (disjoint_union_right.mpr ⟨d.yb.symm,d.ab.symm⟩),
      cond_off _ hzb d.tb.symm d.ab.symm] at e
    exact (et ((div_eq_one_iff_eq (cp M {t} A x).ne').mp (sub_eq_zero.mp e))).elim

theorem cross_of_cond (M : Net G) {i j : Fin n}
    (e : cond M.joint {i} ({j} ∪ A) (nil _) = cond M.joint {i} A (nil _)) :
    cross M.joint A i j = 0 := by
  unfold cond at e
  rw [div_eq_div_iff (massPos M _ _) (massPos M _ _)] at e
  simp only [singleton_union] at e
  exact sub_eq_zero.mpr e

theorem marginalize (M : Net G) {b : Fin n} (hb : b ∈ B)
    (hy : y ∉ B) (ab : Disjoint A B)
    (eq : ∀ z ∈ off B (nil _), cond M.joint {y} (A ∪ B) z = cond M.joint {y} A z) :
    cross M.joint A y b = 0 := by
  have e : Disjoint (B.erase b) ({b} ∪ A) :=
    disjoint_union_right.mpr ⟨by simp, disjoint_of_subset_left (erase_subset _ _) ab.symm⟩
  have d : Disjoint (B.erase b) {y} := by simp [hy]
  apply cross_of_cond
  rw [← total_set M.joint d e (nil _) (fun _ _ => joint_pos M _ _)]
  have es : B.erase b ∪ ({b} ∪ A) = A ∪ B := by
    rw [← union_assoc,union_comm _ {b}, singleton_union,insert_erase hb,union_comm]
  rw [es]
  calc
    _ = ∑ z ∈ off (B.erase b) (nil _),
        cond M.joint (B.erase b) ({b} ∪ A) z * cond M.joint {y} A (nil _) := by
      refine sum_congr rfl fun z hz => ?_
      have h : z ∈ off B (nil _) := by
        simp only [off,mem_filter] at hz ⊢
        exact ⟨mem_univ _,fun i hi => hz.2 i (fun hh => hi (mem_of_mem_erase hh))⟩
      rw [eq z h,cond_off _ hz d (disjoint_of_subset_left (erase_subset _ _) ab.symm)]
    _ = _ := by rw [← sum_mul,normalized M e,one_mul]

theorem split_sep (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (test : Testable G t y) :
    DSep G {y} (R 3) (R 2) ∨ DSep G {t} {y} (R 2) := by
  have d := apart_of_binding hr
  rw [hr.treatment,hr.outcome] at d
  by_cases h : ∀ M : Net G, cross M.joint (R 2) t y = 0
  · right
    apply complete hG
    intro i hi j hj
    obtain rfl := mem_singleton.mp hi
    obtain rfl := mem_singleton.mp hj
    exact h
  push Not at h
  obtain ⟨M,hM⟩ := h
  left
  apply complete hG
  intro i hi j hj N
  obtain rfl := mem_singleton.mp hi
  refine (crossOr (i := t) (p := i) (j := i) (q := j) (Z := R 2) ?_ M N).resolve_left hM
  intro L
  rcases forced hr hv test L with e|e
  · exact Or.inl (cross_of_cond L e)
  · exact Or.inr (marginalize L hj (disjoint_singleton_left.mp d.yb) d.ab e)

/-- Even if the outcome has children, the incoming paths alone cannot
connect it to both T and B conditional on A. -/
theorem incoming (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    DSep (under G {y}) {y} (R 3) (R 2) ∨ DSep (under G {y}) {t} {y} (R 2) := by
  have sub : (under G {y}).Sub G := fun _ => sdiff_subset
  have ac := acyclic_subgraph hG sub
  have ty : t ≠ y := by simpa [hr.treatment,hr.outcome] using hr.disjoint 0 1 (by decide)
  exact split_sep ac hr (fun c => (hv c).anti sub)
    (slices_of_sink ac (fun i => by simp [under]) ty)


/- If a single child reads Y, and it sees the parents of Y too, its
table can absorb a random change of the label 0 into the label 1. -/
theorem single_child (ht : t ≠ y) (c : Fin n) (hy : y ∈ G c) (hc : y ≠ c)
    (sub : G y ⊆ G c) (only : ∀ i, i ≠ c → y ∉ G i) : Testable G t y := by
  intro M s hs he
  let a (z : Row n) := (1-s)*M.cpt y z 0
  let b (z : Row n) := M.cpt y z 1
  have ha (z) : 0 ≤ a z := mul_nonneg (sub_nonneg.mpr he) (M.pos _ _ _).le
  have hb (z) : 0 < b z := M.pos _ _ _
  have hp (z) := add_pos_of_nonneg_of_pos (ha z) (hb z)
  let tab (z : Row n) (v : Fin 2) :=
    (a z*M.cpt c (Function.update z y 0) v + b z*M.cpt c (Function.update z y 1) v)/(a z+b z)
  have localY (z w : Row n) (h : ∀ j ∈ G y, z j = w j) :
      a z = a w ∧ b z = b w := by simp [a,b,M.local_ y z w h]
  have localC (z w : Row n) (h : ∀ j ∈ G c, z j = w j) : tab z = tab w := by
    obtain ⟨ea,eb⟩ := localY z w (fun j hj => h j (sub hj))
    have e (u : Fin 2) :
        M.cpt c (Function.update z y u) = M.cpt c (Function.update w y u) := by
      apply M.local_
      intro j hj
      by_cases jh : j = y
      · simp [jh]
      · rw [Function.update_of_ne jh,Function.update_of_ne jh,h j hj]
    funext v
    simp only [tab,ea,eb,e]
  let N : Net G := {
    cpt := fun i z v =>
      if i = y then (if v = 0 then s*M.cpt y z 0 else a z+b z)
      else if i = c ∧ z y = 1 then tab z v else M.cpt i z v
    local_ := by
      intro i z w h
      by_cases ei : i = y
      · subst i
        simp only [ite_true,M.local_ _ _ _ h,(localY z w h).1,(localY z w h).2]
      by_cases ec : i = c
      · subst i
        simp only [h _ hy,localC z w h,M.local_ _ _ _ h, ite_eq_right ei]
      · simp only [ei,ec,false_and,ite_false,M.local_ i z w h]
    pos := by
      intro i z v
      split_ifs
      · exact mul_pos hs (M.pos _ _ _)
      · exact hp _
      · exact div_pos (add_pos_of_nonneg_of_pos (mul_nonneg (ha _) (M.pos _ _ _).le)
          (mul_pos (hb _) (M.pos _ _ _))) (hp _)
      · exact M.pos _ _ _
    norm := by
      intro i z
      by_cases ei : i = y
      · have h := M.norm y z
        rw [Fin.sum_univ_two] at h
        simp [Fin.sum_univ_two,ei,a,b]
        linarith
      by_cases ec : i = c ∧ z y = 1
      · simp only [ite_eq_right ei,ite_eq_left ec,tab,← sum_div,sum_add_distrib,← mul_sum,M.norm,mul_one,
          div_self (hp z).ne']
      · simp only [ite_eq_right ei,ite_eq_right ec,M.norm] }
  have zero (z : Row n) (hz : z y = 0) (U : Finset (Fin n)) (hu : y ∈ U) :
      ∏ i ∈ U, N.cpt i z (z i) = s * ∏ i ∈ U, M.cpt i z (z i) := by
    rw [← mul_prod_erase _ (fun i => N.cpt i z (z i)) hu,
        ← mul_prod_erase _ (fun i => M.cpt i z (z i)) hu,← mul_assoc,hz]
    rw [show N.cpt y z 0 = s*M.cpt y z 0 by simp [N]]
    congr 1
    exact prod_congr rfl fun i hi => by simp [N,ne_of_mem_erase hi,hz]
  have one (z : Row n) (hz : z y = 1) :
      N.joint z = M.joint z + (1-s)*M.joint (Function.update z y 0) := by
    have pc : c ∈ univ.erase y := mem_erase.mpr ⟨hc.symm,mem_univ _⟩
    let R := (univ.erase y).erase c
    have factor (Q : Net G) (w) :
        Q.joint w = Q.cpt y w (w y) * Q.cpt c w (w c) * ∏ i ∈ R, Q.cpt i w (w i) := by
      rw [decomp Q y,← mul_prod_erase _ (fun i => Q.cpt i w (w i)) pc,← mul_assoc]
    have e₀ (i) (hi : i ≠ c) : M.cpt i (Function.update z y 0) = M.cpt i z := by
      apply M.local_
      exact fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj (only i hi)) _ _
    have e₁ : ∏ i ∈ R, N.cpt i z (z i) = ∏ i ∈ R, M.cpt i z (z i) := by
      refine prod_congr rfl fun i hi => ?_
      simp [N,ne_of_mem_erase hi,ne_of_mem_erase (mem_of_mem_erase hi)]
    have e₂ : ∏ i ∈ R, M.cpt i (Function.update z y 0) (Function.update z y 0 i) =
        ∏ i ∈ R, M.cpt i z (z i) := by
      refine prod_congr rfl fun i hi => ?_
      rw [e₀ i (ne_of_mem_erase hi),Function.update_of_ne (ne_of_mem_erase (mem_of_mem_erase hi))]
    have e₃ : (a z + b z)*tab z (z c) =
        a z * M.cpt c (Function.update z y 0) (z c) + b z * M.cpt c z (z c) := by
      unfold tab
      rw [mul_div_cancel₀ _ (hp z).ne',show Function.update z y 1 = z by rw [← hz,Function.update_eq_self]]
    rw [factor N,factor M,factor M,e₁,e₂,e₀ _ hc,Function.update_self,
        Function.update_of_ne hc.symm,hz,show N.cpt y z 1 = a z + b z by simp [N],
        show N.cpt c z (z c) = tab z (z c) by simp [N,hc.symm,hz],e₃]
    unfold a b
    ring
  refine ⟨N,⟨?_,?_⟩,?_⟩
  · intro S hS z
    rw [← sum_marg_insert N.joint hS z,← sum_marg_insert M.joint hS z,
      Fin.sum_univ_two, Fin.sum_univ_two]
    have m0 : marg N.joint (insert y S) (Function.update z y 0) =
        s*marg M.joint (insert y S) (Function.update z y 0) := by
      unfold marg
      rw [mul_sum]
      refine sum_congr rfl fun w hw => zero w ?_ _ (mem_univ _)
      simp only [mem_filter] at hw
      exact (hw.2 _ (mem_insert_self _ _)).trans (Function.update_self _ _ _)
    rw [m0]
    suffices marg N.joint (insert y S) (Function.update z y 1) =
        marg M.joint (insert y S) (Function.update z y 1) +
          (1-s)*marg M.joint (insert y S) (Function.update z y 0) by rw [this]; ring
    unfold marg
    rw [mul_sum]
    let E (u : Fin 2) := @Finset.filter (Row n) (fun w : Row n => ∀ i ∈ insert y S, w i = Function.update z y u i) (fun _ => Fintype.decidableForallFintype) univ
    have eq (u : Fin 2) (w) : w ∈ E u ↔ w y = u ∧ ∀ i ∈ S, w i = z i := by
      simp only [E,mem_filter,mem_univ,true_and,forall_mem_insert,Function.update_self]
      exact and_congr_right fun _ => forall₂_congr fun i hi => by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hS)]
    have change0 : ∑ w ∈ E 0, (1-s)*M.joint w =
        ∑ w ∈ E 1, (1-s)*M.joint (Function.update w y 0) := by
      symm
      apply sum_nbij' (fun w => Function.update w y 0) (fun w => Function.update w y 1)
      · intro w hw
        rw [eq] at hw ⊢
        exact ⟨Function.update_self _ _ _,fun i hi => (Function.update_of_ne
          (ne_of_mem_of_not_mem hi hS) _ _).trans (hw.2 i hi)⟩
      · intro w hw
        rw [eq] at hw ⊢
        exact ⟨Function.update_self _ _ _,fun i hi => (Function.update_of_ne
          (ne_of_mem_of_not_mem hi hS) _ _).trans (hw.2 i hi)⟩
      · intro w hw
        rw [Function.update_idem,← ((eq _ _).mp hw).1,Function.update_eq_self]
      · intro w hw
        rw [Function.update_idem,← ((eq _ _).mp hw).1,Function.update_eq_self]
      · exact fun _ _ => rfl
    change ∑ w ∈ E 1, N.joint w = (∑ w ∈ E 1, M.joint w) + ∑ w ∈ E 0, (1-s)*M.joint w
    rw [change0,← sum_add_distrib]
    exact sum_congr rfl fun w hw => one _ ((eq _ _).mp hw).1
  · intro S hy' z hz
    unfold marg
    rw [mul_sum]
    refine sum_congr rfl fun w hw => zero w ?_ _ (mem_univ _)
    simp only [mem_filter] at hw
    exact (hw.2 _ hy').trans hz
  · unfold Model.effect marg
    rw [mul_sum]
    refine sum_congr rfl fun w hw => ?_
    simp only [mem_filter] at hw
    have e : w y = 0 := hw.2 _ (mem_singleton_self _)
    unfold Model.doJoint
    split
    · exact zero w e _ (by simp [ht.symm])
    · rw [mul_zero]

end SplitTest

namespace Channels
open SetTools SetTools.Binary
open SplitSupport (Apart apart_of_binding)
set_option maxHeartbeats 1000000
section
variable {ι : Type*}
theorem iterate_subset {f g : Finset ι → Finset ι}
    (h : ∀ U V, U ⊆ V → f U ⊆ g V) {U V : Finset ι} (hUV : U ⊆ V) (k : ℕ) :
    (f^[k]) U ⊆ (g^[k]) V := by
  induction k with
  | zero => exact hUV
  | succ k ih =>
    simpa only [Function.iterate_succ_apply'] using h _ _ ih

variable [Fintype ι] [DecidableEq ι]

theorem addParents_subset {G H : Graph ι} (hGH : G.Sub H)
    {U V : Finset ι} (hUV : U ⊆ V) : addParents G U ⊆ addParents H V := by
  intro i hi
  simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hi ⊢
  rcases hi with hi | ⟨j, hj, hij⟩
  · exact Or.inl (hUV hi)
  · exact Or.inr ⟨j, hUV hj, hGH j hij⟩

theorem dsepDir_restrict {G H : Graph ι} (hGH : G.Sub H)
    {X Y Z X' Y' Z' : Finset ι} (hx : X' ⊆ X) (hy : Y' ⊆ Y) (hz : Z ⊆ Z')
    (ha : X' ∪ Y' ∪ Z' ⊆ X ∪ Y ∪ Z) (h : DSepDir H X Y Z) :
    DSepDir G X' Y' Z' := by
  have hanc : ancestors G (X' ∪ Y' ∪ Z') ⊆ ancestors H (X ∪ Y ∪ Z) :=
    iterate_subset (fun _ _ => addParents_subset hGH) ha _
  have hdiff (U V : Finset ι) (hUV : U ⊆ V) : U \ Z' ⊆ V \ Z :=
    fun _ hi => mem_sdiff.mpr ⟨hUV (mem_sdiff.mp hi).1, fun h => (mem_sdiff.mp hi).2 (hz h)⟩
  have hstep (U V : Finset ι) (hUV : U ⊆ V) :
      addNeighbours G (ancestors G (X' ∪ Y' ∪ Z')) Z' U ⊆
        addNeighbours H (ancestors H (X ∪ Y ∪ Z)) Z V := by
    intro j hj
    simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj ⊢
    rcases hj with hj | ⟨hjz, i, hi, hia, hja, he⟩
    · exact Or.inl (hUV hj)
    · refine Or.inr ⟨fun hj => hjz (hz hj), i, hUV hi, hanc hia, hanc hja, ?_⟩
      rcases he with he | he | ⟨c, hc, hi, hj⟩
      · exact Or.inl (hGH i he)
      · exact Or.inr (Or.inl (hGH j he))
      · exact Or.inr (Or.inr ⟨c, hanc hc, hGH c hi, hGH c hj⟩)
  exact h.mono (iterate_subset hstep (hdiff _ _ hx) _) (hdiff _ _ hy)

theorem dsep_restrict {G H : Graph ι} (hGH : G.Sub H)
    {X Y Z X' Y' Z' : Finset ι} (hx : X' ⊆ X) (hy : Y' ⊆ Y) (hz : Z ⊆ Z')
    (ha : X' ∪ Y' ∪ Z' ⊆ X ∪ Y ∪ Z) (h : DSep H X Y Z) :
    DSep G X' Y' Z' :=
  ⟨dsepDir_restrict hGH hx hy hz ha h.1,
    dsepDir_restrict hGH hy hx hz (by simpa only [union_comm Y' X', union_comm Y X] using ha) h.2⟩
end

variable {n : ℕ} {G J : Graph (Fin n)} {t y : Fin n} {A B X Y Z : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}

theorem monoAnc (sub : G.Sub J) (h : X ⊆ Y) :
    ancestors G X ⊆ ancestors J Y :=
  iterate_subset (fun _ _ => addParents_subset sub) h _

theorem ancIncl (h : X ⊆ ancestors G Y) : ancestors G X ⊆ ancestors G Y := by
  intro i hi
  obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hi
  obtain ⟨k,hk,q⟩ := anc_iff_reaches.mp (h hj)
  exact anc_iff_reaches.mpr ⟨k,hk,p.trans q⟩

theorem reflex (G : Graph (Fin n)) : G.Sub G := fun _ => Subset.rfl

theorem comp (hg : Acyclic G) (a : DSep G {t} {y} A)
    (b : DSep G {t} B A) : DSep G {t} B (A ∪ {y}) := by
  have h : DSep G {t} (B ∪ {y}) A := by
    apply complete hg
    intro i hi j hj M
    obtain rfl := mem_singleton.mp hi
    apply SplitTest.cross_of_cond M
    apply SetTools.markov hg M
    rcases mem_union.mp hj with h|h
    · have sub := singleton_subset_iff.mpr h
      exact dsep_restrict (reflex _) Subset.rfl sub Subset.rfl
        (union_subset_union (union_subset_union Subset.rfl sub) Subset.rfl) b
    · obtain rfl := mem_singleton.mp h
      exact a
  exact dsep_restrict (reflex _) Subset.rfl subset_union_left subset_union_left
    (by rw [show ({t} : Finset (Fin n)) ∪ B ∪ (A ∪ {y}) = {t} ∪ (B ∪ {y}) ∪ A by ac_rfl]) h

def Stable (G : Graph (Fin n)) (L Z : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ k ∈ L, ∀ i ∈ insert k (G k), ∀ j ∈ insert k (G k), i ∉ Z → j ∉ Z → (P i ↔ P j)

theorem getPaint (h : DSep G X Y Z) :
    ∃ P : Fin n → Prop, (∀ i ∈ X, i ∉ Z → P i) ∧ (∀ j ∈ Y, j ∉ Z → ¬ P j) ∧
      Stable G (ancestors G (X ∪ Y ∪ Z)) Z P := by
  let L := ancestors G (X ∪ Y ∪ Z)
  let S := (addNeighbours G L Z)^[Fintype.card (Fin n)] (X \ Z)
  have start : X \ Z ⊆ S := subset_iterate_finset _ (fun _ => subset_union_left) _ _
  have stop : Disjoint S (Y \ Z) := h.1
  have e : addNeighbours G L Z S = S := iterate_finset_fixed _ (fun _ => subset_union_left) _
  refine ⟨fun i => i ∈ S,fun i hi hz => start (mem_sdiff.mpr ⟨hi,hz⟩),
    fun j hj hz hj' => disjoint_left.mp stop hj' (mem_sdiff.mpr ⟨hj,hz⟩),?_⟩
  intro k hk
  have sub : insert k (G k) ⊆ L := insert_subset hk (paClosed _ _ hk)
  have step (i) (hi : i ∈ insert k (G k)) (j) (hj : j ∈ insert k (G k))
      (nj : j ∉ Z) (si : i ∈ S) : j ∈ S := by
    by_cases ij : i = j
    · exact ij ▸ si
    rw [← e]
    apply mem_union_right
    simp only [mem_filter]
    refine ⟨mem_univ _,nj,i,si,sub hi,sub hj,?_⟩
    rcases mem_insert.mp hi with rfl|a
    · rcases mem_insert.mp hj with rfl|b
      · exact (False.elim (by contradiction))
      · exact Or.inl b
    · rcases mem_insert.mp hj with rfl|b
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr ⟨k,hk,a,b⟩)
  exact fun i hi j hj ni nj => ⟨step i hi j hj nj,step j hj i hi ni⟩

theorem putPaint {P : Fin n → Prop} {L : Finset (Fin n)}
    (sub : ancestors G (X ∪ Y ∪ Z) ⊆ L) (hx : ∀ i ∈ X, i ∉ Z → P i)
    (hy : ∀ i ∈ Y, i ∉ Z → ¬ P i) (h : Stable G L Z P) : DSep G X Y Z := by
  have p : Painting G (ancestors G (X ∪ Y ∪ Z)) X Y Z :=
    ⟨P,hx,hy,fun k hk => h k (sub hk)⟩
  refine ⟨paintedSep p,paintedSep ?_⟩
  rw [union_comm Y X]
  exact mirror p

theorem ancestor_split (yt : y ∉ A)
    (ht : t ∈ ancestors G ({y} ∪ B ∪ A))
    (nb : ¬ DSep G {t} B (A ∪ {y}))
    (h : DSep G {y} B A ∨ DSep G {t} {y} A) :
    DSep G {t} {y} A := by
  rcases h with h|h
  · obtain ⟨P,py,bp,st⟩ := getPaint h
    have ss := ancSelf G ({y} ∪ B ∪ A)
    by_cases pt : P t
    · exfalso
      apply nb
      apply putPaint (P := P) (L := ancestors G ({y} ∪ B ∪ A))
      · apply ancIncl
        rw [show ({t} : Finset (Fin n)) ∪ B ∪ (A ∪ {y}) = insert t ({y} ∪ B ∪ A)
          by rw [← singleton_union]; ac_rfl]
        exact insert_subset ht ss
      · exact fun i hi _ => (mem_singleton.mp hi).symm ▸ pt
      · exact fun j hj nj => bp j hj (fun a => nj (mem_union_left _ a))
      · exact fun k hk i hi j hj ni nj =>
          st k hk i hi j hj (fun a => ni (mem_union_left _ a)) (fun a => nj (mem_union_left _ a))
    · apply DSep.symm
      apply putPaint (P := P) _ py _ st
      · apply ancIncl
        intro i hi
        simp only [mem_union,mem_singleton] at hi
        rcases hi with (rfl|rfl)|a
        · exact ss (by simp)
        · exact ht
        · exact ss (by simp [a])
      · exact fun i hi _ => (mem_singleton.mp hi).symm ▸ pt
  · exact h


def channel (G : Graph (Fin n)) (y c : Fin n) : Graph (Fin n) :=
  fun k => if k = c then G k else isolate G y k

theorem channel_sub (G : Graph (Fin n)) (y c : Fin n) :
    (channel G y c).Sub G := by
  intro k
  by_cases ek : k = c
  · simp [channel,ek]
  · simpa only [channel,ite_eq_right ek] using isolate_sub G y k

theorem iso_sub (G : Graph (Fin n)) (y c : Fin n) :
    (isolate G y).Sub (channel G y c) := by
  intro k
  by_cases ek : k = c
  · simpa only [channel,ite_eq_left ek] using isolate_sub G y k
  · simp [channel,ek]

theorem iso_under (G : Graph (Fin n)) (y : Fin n) :
    (isolate G y).Sub (under G {y}) := by
  intro k
  by_cases ek : k = y <;> simp [under,isolate,ek]

theorem under_sub (G : Graph (Fin n)) (y : Fin n) :
    (under G {y}).Sub G := fun _ => sdiff_subset

/- A family on the t side of a separation from y in the incoming
graph must already be ancestral after deleting y altogether. -/
theorem support {P : Fin n → Prop}
    (st : Stable (under G {y}) (ancestors G ({t} ∪ {y} ∪ A)) A P)
    (ny : ¬ P y) (ya : y ∉ A)
    {k i : Fin n} (hk : k ∈ ancestors G ({t} ∪ {y} ∪ A)) (hi : i ∈ insert k (under G {y} k))
    (ni : i ∉ A) (pi : P i) : k ∈ ancestors (isolate G y) ({t} ∪ A) := by
  let L := ancestors (isolate G y) ({t} ∪ A)
  have aa : A ⊆ L := subset_union_right.trans (ancSelf _ _)
  have path (u) (e : Reaches G u y) : u ∉ L → ¬ P u := by
    induction e using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ => ny
    | @head a b ab by' ih =>
      intro na pa
      have ay : a ≠ y := fun h => ny (h ▸ pa)
      have hb : b ∉ L := by
        intro hb
        by_cases be : b = y
        · have hd : ∀ j, y ∉ isolate G y j := fun j => by simp [isolate]; split <;> simp
          have ha : b ∈ A ∨ b = t := by
            obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hb
            have e : b = v := by
              subst b
              rcases p.cases_head with e|⟨a,e,_⟩
              · exact e
              · exact (hd a e).elim
            simpa [← e,or_comm] using hv
          rcases ha with h|h
          · exact ya (be ▸ h)
          · exact (ny (by
              have e : b ∈ ancestors G ({t} ∪ {y} ∪ A) := anc_iff_reaches.mpr ⟨y,by simp,by'⟩
              exact be ▸ (st b e a (mem_insert_of_mem (mem_sdiff.mpr ⟨ab,by simp [ay]⟩))
                b (mem_insert_self _ _) (fun h => na (aa h)) (by rw [be]; exact ya)).mp pa)).elim
        exact na (paClosed _ _ hb (show a ∈ isolate G y b by simp [isolate,be,ab,ay]))
      have e : b ∈ ancestors G ({t} ∪ {y} ∪ A) := anc_iff_reaches.mpr ⟨y,by simp,by'⟩
      exact ih hb ((st b e a (mem_insert_of_mem (mem_sdiff.mpr ⟨ab,by simp [ay]⟩))
        b (mem_insert_self _ _) (fun h => na (aa h)) (fun h => hb (aa h))).mp pa)
  by_contra hn
  have pk := (st k hk _ hi k (mem_insert_self _ _) ni (fun h => hn (aa h))).mp pi
  obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hk
  rcases reaches_isolate_or_through (v := y) p with e|⟨e,_⟩
  · by_cases hy : w = y
    · exact path k (hy ▸ p) hn pk
    · exact hn (anc_iff_reaches.mpr ⟨w,by simp at hw; simp [hy] at hw; simpa using hw,e⟩)
  · exact path k e hn pk

theorem combine (yt : y ≠ t) (ta : t ∉ A) (ya : y ∉ A)
    (inc : DSep (under G {y}) {t} {y} A)
    (chs : ∀ c, y ∈ G c → DSep (channel G y c) {t} {y} A) :
    DSep G {t} {y} A := by
  obtain ⟨P,sp,np,hp⟩ := getPaint inc
  have py := np y (mem_singleton_self _) ya
  have st : Stable (under G {y}) (ancestors G ({t} ∪ {y} ∪ A)) A P :=
    fun k hk => hp k (ancCut (.inl (by simp)) hk)
  let L := ancestors (isolate G y) ({t} ∪ A)
  let Guard (c : Fin n) (Q : Fin n → Prop) :=
    Q t ∧ ¬Q y ∧ Stable (channel G y c) L A Q
  have guard (c) (hc : y ∈ G c) : ∃ Q, Guard c Q := by
    obtain ⟨Q,s,n,e⟩ := getPaint (chs c hc)
    exact ⟨Q,s t (mem_singleton_self _) ta,n y (mem_singleton_self _) ya,
      fun k hk => e k (monoAnc (iso_sub G y c) (by intro j hj; simp at hj ⊢; tauto) hk)⟩
  let F (i : Fin n) := P i ∧ ∀ c, y ∈ G c → ∀ Q, Guard c Q → Q i
  have step (k) (hk : k ∈ ancestors G ({t} ∪ {y} ∪ A))
      (i) (hi : i ∈ insert k (G k)) (j) (hj : j ∈ insert k (G k))
      (ni : i ∉ A) (nj : j ∉ A) (fi : F i) : F j := by
    have iy : i ≠ y := fun he => py (he ▸ fi.1)
    have hi' : i ∈ insert k (under G {y} k) := by simpa [under,iy] using hi
    have kl := support st py ya hk hi' ni fi.1
    have ky : k ≠ y := by
      intro ek
      exact py (ek ▸ (st k hk i hi' k (mem_insert_self _ _) ni (by rwa [ek])).mp fi.1)
    have lift (l) (hl : l ∈ insert k (G k)) (ly : l ≠ y) (c) : l ∈ insert k (channel G y c k) :=
      insert_subset_insert k (iso_sub G y c k) (by simpa [isolate,ky,ly] using hl)
    have jy : j ≠ y := by
      rintro rfl
      have hy := (mem_insert.mp hj).resolve_left ky.symm
      obtain ⟨Q,hq⟩ := guard k hy
      exact hq.2.1 ((hq.2.2 k kl i (lift _ hi iy _) j (by simp [channel,hy]) ni nj).mp (fi.2 k hy Q hq))
    exact ⟨(st k hk i hi' j (by simpa [under,jy] using hj) ni nj).mp fi.1,
      fun c hc Q hq => (hq.2.2 k kl i (lift _ hi iy _) j (lift _ hj jy _) ni nj).mp (fi.2 c hc Q hq)⟩
  apply putPaint (P := F) Subset.rfl
  · intro i hi ni
    obtain rfl := mem_singleton.mp hi
    exact ⟨sp _ hi ni, fun _ _ _ h => h.1⟩
  · intro i hi _
    obtain rfl := mem_singleton.mp hi
    exact fun h => py h.1
  · exact fun k hk i hi j hj ni nj => ⟨step k hk i hi j hj ni nj,step k hk j hj i hi nj ni⟩

theorem ancestor_in_iso (_ty : t ≠ y) (ta : t ∉ A) (ya : y ∉ A)
    (ht : t ∈ ancestors G ({y} ∪ B ∪ A)) (inc : DSep (under G {y}) {t} {y} A) :
    t ∈ ancestors (isolate G y) (B ∪ A) := by
  obtain ⟨P,sp,np,hp⟩ := getPaint inc
  have st : Stable (under G {y}) (ancestors G ({t} ∪ {y} ∪ A)) A P :=
    fun k hk => hp k (ancCut (.inl (by simp)) hk)
  have path (p : Reaches G t y) : t ∈ ancestors (isolate G y) (B ∪ A) := by
    have go (v) (e : Reaches G v y) : P v → v ∈ ancestors (isolate G y) (B ∪ A) := by
      induction e using Relation.ReflTransGen.head_induction_on with
      | refl => exact fun h => (np _ (mem_singleton_self _) ya h).elim
      | @head a b ab by' ih =>
        intro pa
        by_cases na : a ∈ A
        · exact ancSelf _ _ (mem_union_right _ na)
        have ay : a ≠ y := fun e => np _ (mem_singleton_self _) ya (e ▸ pa)
        have pb (nb : b ∉ A) := (st b (anc_iff_reaches.mpr ⟨y,by simp,by'⟩)
          a (mem_insert_of_mem (mem_sdiff.mpr ⟨ab,by simp [ay]⟩)) b (mem_insert_self _ _) na nb).mp pa
        have be : b ≠ y := fun e => np _ (mem_singleton_self _) ya (e ▸ pb (by rwa [e]))
        have hb : b ∈ ancestors (isolate G y) (B ∪ A) := by
          by_cases nb : b ∈ A
          · exact ancSelf _ _ (mem_union_right _ nb)
          exact ih (pb nb)
        exact paClosed _ _ hb (show a ∈ isolate G y b by simp [isolate,be,ab,ay])
    exact go t p (sp t (mem_singleton_self _) ta)
  obtain ⟨i,hi,e⟩ := anc_iff_reaches.mp ht
  rcases reaches_isolate_or_through (v := y) e with p|⟨p,_⟩
  · by_cases h : i = y
    · exact path (h ▸ e)
    exact anc_iff_reaches.mpr ⟨i,by simpa [h] using hi,p⟩
  exact path p

theorem iso_back (ty : t ≠ y) (ya : y ∉ A) (yb : y ∉ B)
    (h : DSep (isolate G y) {t} B A) :
    DSep (under G {y}) {t} B A := by
  let L := ancestors (under G {y}) ({t} ∪ B ∪ A)
  have miss : y ∉ L := by
    intro hy
    obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hy
    rcases p.cases_head with e|⟨u,e,_⟩
    · simp [← e,ty.symm,ya,yb] at hw
    · simp [under] at e
  have sub (i) (hi : i ∈ L) : under G {y} i ⊆ isolate G y i := by
    simp [under,isolate,ne_of_mem_of_not_mem hi miss]
  have s : L ⊆ ancestors (isolate G y) ({t} ∪ B ∪ A) := by
    intro j hj
    obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hj
    refine anc_iff_reaches.mpr ⟨w,hw,?_⟩
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head a b ab bw ih =>
      have hb : b ∈ L := anc_iff_reaches.mpr ⟨w,hw,bw⟩
      exact (ih hb).head (sub b hb ab)
  apply transferSep h
  intro i j _ _ e
  refine ⟨s e.1,s e.2.1,?_⟩
  rcases e.2.2 with a|a|⟨c,hc,a,b⟩
  · exact .inl (sub _ e.1 a)
  · exact .inr (.inl (sub _ e.2.1 a))
  exact .inr (.inr ⟨c,s hc,sub _ hc a,sub _ hc b⟩)

/-- When T has a descendant anywhere among the other roles, failure
of the first step forces the third step. -/
theorem active (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ht : t ∈ ancestors G ({y} ∪ R 3 ∪ R 2))
    (nb : ¬ DSep G {t} (R 3) (R 2 ∪ {y})) :
    DSep G {t} {y} (R 2) := by
  have d := apart_of_binding hr
  rw [hr.treatment,hr.outcome] at d
  have ty : t ≠ y := by simpa using d.ty
  have ta := disjoint_singleton_left.mp d.ta
  have ya := disjoint_singleton_left.mp d.ya
  have yb := disjoint_singleton_left.mp d.yb
  have no : ¬ DSep (under G {y}) {t} (R 3) (R 2 ∪ {y}) :=
    fun h => nb (uncutCond (by simp) h)
  have inc := ancestor_split ya (ancCut (.inl (by simp)) ht) no (SplitTest.incoming hg hr hv)
  have tm := ancestor_in_iso ty ta ya ht inc
  have ne : ¬ DSep (isolate G y) {t} (R 3) (R 2) :=
    fun h => no (comp (acyclic_subgraph hg (under_sub _ _)) inc (iso_back ty ya yb h))
  refine combine ty.symm ta ya inc ?_
  intro c hc
  have cy : y ≠ c := by
    intro h
    subst c
    exact mem_parent_no_reverse hg hc .refl
  have sub := channel_sub G y c
  have ac := acyclic_subgraph hg sub
  have ts : SplitTest.Testable (channel G y c) t y := by
    apply SplitTest.single_child ty c (by simp [channel,hc]) cy
    · simp [channel,cy,isolate]
    · intro i hi
      by_cases e : i = y <;> simp [channel,hi,isolate,e,cy]
  have tc : t ∈ ancestors (channel G y c) ({y} ∪ R 3 ∪ R 2) :=
    monoAnc (iso_sub G y c) (union_subset_union subset_union_right Subset.rfl) tm
  apply ancestor_split ya tc _ (SplitTest.split_sep ac hr (fun card => (hv card).anti sub) ts)
  intro hs
  apply ne
  have hi := dsep_restrict (iso_sub G y c) Subset.rfl Subset.rfl Subset.rfl Subset.rfl hs
  have det : Detached (isolate G y) y := by
    refine ⟨by simp [isolate], fun i => ?_⟩
    by_cases e : i = y <;> simp [isolate,e]
  apply complete (acyclic_subgraph hg (isolate_sub _ _))
  intro i hi' j hj M
  obtain rfl := mem_singleton.mp hi'
  apply SplitTest.cross_of_cond M
  have e₀ : DSep (isolate G y) {i} {y} (R 2) := sepDetached det ty ta ya
  have e₁ : DSep (isolate G y) {i} {y} ({j} ∪ R 2) :=
    sepDetached det ty (by simp [ta,ne_of_mem_of_not_mem hj (disjoint_singleton_left.mp d.tb) |>.symm])
      (by simp [ya,(ne_of_mem_of_not_mem hj yb).symm])
  have sub' := singleton_subset_iff.mpr hj
  have h := dsep_restrict (reflex _) Subset.rfl sub' Subset.rfl
    (union_subset_union (union_subset_union Subset.rfl sub') Subset.rfl) hi
  have ai := acyclic_subgraph hg (isolate_sub G y)
  rw [← markov ai M e₁,← markov ai M e₀,
    show ({y} : Finset (Fin n)) ∪ ({j} ∪ R 2) = {j} ∪ (R 2 ∪ {y}) by ac_rfl,
    markov ai M h,union_comm (R 2) {y}]

end Channels


namespace SinkReduction
open SetTools
set_option maxHeartbeats 1000000
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    {L X Y Z : Finset (Fin n)}

theorem uncut (hg : Acyclic G) (ht : t ∉ ancestors G L)
    (sub : X ∪ Y ∪ Z ⊆ insert t L) (sep : DSep (under G {t}) X Y Z) :
    DSep G X Y Z := by
  have no (i) (hi : i ∈ ancestors G (X ∪ Y ∪ Z)) : t ∉ G i := by
    intro e
    obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hi
    rcases mem_insert.mp (sub hj) with rfl|h
    · exact mem_parent_no_reverse hg e p
    exact ht (anc_iff_reaches.mpr ⟨j,h,p.head e⟩)
  have same : ancestors G (X ∪ Y ∪ Z) ⊆ ancestors (under G {t}) (X ∪ Y ∪ Z) := by
    intro i hi
    obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hi
    refine anc_iff_reaches.mpr ⟨j,hj,?_⟩
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head a b e bw ih =>
      have hb := anc_iff_reaches.mpr ⟨j,hj,bw⟩
      exact (ih hb).head (mem_sdiff.mpr ⟨e,fun he => no b hb (mem_singleton.mp he ▸ e)⟩)
  have inc (i) (hi : i ∈ ancestors G (X ∪ Y ∪ Z)) : G i ⊆ under G {t} i :=
    fun j hj => mem_sdiff.mpr ⟨hj,fun he => no i hi (mem_singleton.mp he ▸ hj)⟩
  apply transferSep sep
  intro i j _ _ e
  refine ⟨same e.1,same e.2.1,?_⟩
  rcases e.2.2 with a|a|⟨c,hc,a,b⟩
  · exact .inl (inc _ e.1 a)
  · exact .inr (.inl (inc _ e.2.1 a))
  exact .inr (.inr ⟨c,same hc,inc _ hc a,inc _ hc b⟩)

theorem liftDrop (hg : Acyclic G) (hr : Binding R t y)
    (ht : t ∉ ancestors G ({y} ∪ R 3 ∪ R 2)) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ)
    (hc : (D i).HoldsSets (under G {t}) (isolateRole R i v)) :
    (D i).HoldsSets G (isolateRole R i v) := by
  let S := isolateRole R i v
  let U := insert t ({y} ∪ R 3 ∪ R 2)
  have base (j : Fin 4) : R j ⊆ U := by
    rcases fin4_cases j with rfl|rfl|rfl|rfl
    · simp [hr.treatment,U]
    · simp [hr.outcome,U]
    · exact subset_union_right.trans (subset_insert _ _)
    · exact (subset_union_right.trans subset_union_left).trans (subset_insert _ _)
  have old (j : Fin 4) : S j.castSucc ⊆ U := by
    have eq : S j.castSucc = remove R i v j := by simp [S,isolateRole]
    rw [eq]
    apply Subset.trans _ (base j)
    by_cases h : j = i.succ.succ
    · subst j
      rw [remove,Function.update_self]
      exact sdiff_subset
    rw [remove,Function.update_of_ne h]
  have sub (j : Fin 5) : S j ⊆ U := by
    refine Fin.lastCases ?_ old j
    simp only [S,isolateRole,Fin.snoc_last,singleton_subset_iff]
    exact base _ hv
  have pair (p q r u : Fin 5) := uncut hg ht
    (union_subset (union_subset (sub p) (sub q)) (union_subset (sub r) (sub u)))
  have triple (p q r : Fin 5) := uncut hg ht
    (union_subset (union_subset (sub p) (sub q)) (sub r))
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
    simp only [D,Matrix.cons_val_one,Matrix.cons_val_zero,Crit.HoldsSets,Mut.graphSets,
      roleUnion,List.toFinset_cons,List.toFinset_nil,biUnion_insert,biUnion_empty,
      union_empty,bar_empty,under_empty] at hc ⊢
  · exact hc.imp (fun e => ⟨pair 0 4 2 1 e.1,pair 1 4 3 2 e.2⟩)
      (fun e => ⟨pair 3 4 2 1 e.1,pair 1 4 2 0 e.2⟩)
  · exact pair 1 4 3 2 hc

end SinkReduction

section OutcomeTests
open SetTools
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- The outcome-scaling test immediately gives one of the known steps. -/
theorem necessary_of_outcome_test (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (test : SplitTest.Testable G t y) : H n G R := by
  apply necessary_of_any_step hg hr hv
  rcases SplitTest.split_sep hg hr hv test with h | h
  · right; left
    simpa [W_2,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.outcome] using h
  · right; right
    simpa [W_3,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using h

/-- In particular, necessity is complete when the outcome is a sink. -/
theorem necessary_of_outcome_sink (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (sink : ∀ i, y ∉ G i) : H n G R := by
  have ty := (AdjProof.apart hr).1
  exact necessary_of_outcome_test hg hr hv (SplitTest.slices_of_sink hg sink ty)

/-- Necessity is also complete when the treatment reaches another role. -/
theorem necessary_of_active_treatment (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ht : t ∈ ancestors G ({y} ∪ R 3 ∪ R 2)) : H n G R := by
  by_cases w1 : W_1.HoldsSets G R
  · exact necessary_of_any_step hg hr hv (Or.inl w1)
  have nb : ¬ DSep G {t} (R 3) (R 2 ∪ {y}) := by
    simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using w1
  have hs := Channels.active hg hr hv ht nb
  apply necessary_of_any_step hg hr hv
  right; right
  simpa [W_3,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using hs

/-- If the outcome reaches none of the other roles, the incoming test
already holds in the original graph. -/
theorem necessary_of_outcome_nonancestor (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hy : y ∉ ancestors G ({t} ∪ R 3 ∪ R 2)) : H n G R := by
  apply necessary_of_any_step hg hr hv
  rcases SplitTest.incoming hg hr hv with h | h
  · right; left
    have hs : DSep G {y} (R 3) (R 2) := SinkReduction.uncut hg hy (by
      intro i hi
      simp only [mem_union,mem_singleton,mem_insert] at hi ⊢
      tauto) h
    simpa [W_2,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.outcome] using hs
  · right; right
    have hs : DSep G {t} {y} (R 2) := SinkReduction.uncut hg hy (by
      intro i hi
      simp only [mem_union,mem_singleton,mem_insert] at hi ⊢
      tauto) h
    simpa [W_3,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using hs
end OutcomeTests

section TerminalReduction
open SetTools
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- Only the case of a terminal treatment still needs a witness obstruction.
All separation and removal conditions transfer to that subgraph. -/
theorem necessary_of_sink_obstruction
    (obstruction : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (S : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding S t y →
      SetFormula.ValidAll G (F.bindSets S) t y →
      (∀ i, t ∉ G i) →
      (∀ (i : Fin 2) (v : Fin n), v ∈ S i.succ.succ →
        ¬ (D i).HoldsSets G (isolateRole S i v)) →
      ¬ DSep G {t} (S 3) (S 2 ∪ {y}) →
      ¬ DSep G {y} (S 3) (S 2) →
      ¬ DSep G {t} {y} (S 2) → False) : Formula.SetNecessary F H := by
  apply necessary_of_residual
  intro n G hg S t y hr hv stuck w1 w2
  by_cases ht : t ∈ ancestors G ({y} ∪ S 3 ∪ S 2)
  · exact necessary_of_active_treatment hg hr hv ht
  by_cases w3 : W_3.HoldsSets G S
  · exact necessary_of_plain_step hg hr hv w3
  have a : ¬ DSep G {t} (S 3) (S 2 ∪ {y}) := by
    simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using w1
  have b : ¬ DSep G {y} (S 3) (S 2) := by
    simpa [W_2,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.outcome] using w2
  have c : ¬ DSep G {t} {y} (S 2) := by
    simpa [W_3,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using w3
  let J := under G {t}
  have sub : J.Sub G := fun _ => sdiff_subset
  have dag := acyclic_subgraph hg sub
  have val : SetFormula.ValidAll J (F.bindSets S) t y := fun card => (hv card).anti sub
  have aa : ¬ DSep J {t} (S 3) (S 2 ∪ {y}) := by
    intro h
    apply a
    refine SinkReduction.uncut hg ht ?_ h
    rw [← singleton_union,
      show ({t} : Finset (Fin n)) ∪ S 3 ∪ (S 2 ∪ {y}) =
        {t} ∪ ({y} ∪ S 3 ∪ S 2) by ac_rfl]
  have bb : ¬ DSep J {y} (S 3) (S 2) := by
    intro h
    exact b (SinkReduction.uncut hg ht (subset_insert _ _) h)
  have cc : ¬ DSep J {t} {y} (S 2) := by
    intro h
    apply c
    refine SinkReduction.uncut hg ht ?_ h
    rw [union_assoc,singleton_union]
    exact insert_subset_insert t (union_subset_union subset_union_left Subset.rfl)
  exact (obstruction n J dag S t y hr val (fun i => by simp [J,under])
    (fun i v hin hd => stuck i v hin (SinkReduction.liftDrop hg hr ht i v hin hd)) aa bb cc).elim
end TerminalReduction


namespace SinkReduction
open SetTools SetTools.Binary SetTools.Lines
open SplitSupport
open Prob (joint_pos normalized total_set)
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} {A B : Finset (Fin n)}
abbrev Row (n : ℕ) := Fin n → Fin 2
theorem resetMass {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι} {t : ι} (hg : Acyclic G) (ho : ∀ j, t ∉ G j) (M : Net G)
    {S : Finset ι} (hs : t ∉ S) (x : ι → Fin 2) :
    marg (reset M t).joint (insert t S) x = marg M.joint S x / 2 := by
  let N := reset M t
  have he : marg N.joint (insert t S) x =
      marg N.joint (insert t S) (Function.update x t (flipBit (x t))) := by
    let f (z : ι → Fin 2) := Function.update z t (flipBit (z t))
    have hf : Function.Involutive f := fun z => by
      simp [f,flipBit_flipBit]
    have hm (z w : ι → Fin 2) (h : ∀ j ∈ insert t S, z j = w j) :
        ∀ j ∈ insert t S, f z j = f w j := by
      intro j hj
      by_cases e : j = t
      · simp [f,e,h t (mem_insert_self _ _)]
      · simp [f,e,h j hj]
    refine sum_nbij' f f ?_ ?_ (fun z _ => hf z) (fun z _ => hf z) ?_
    · exact fun z hz => mem_filter.mpr ⟨mem_univ _,hm z x (mem_filter.mp hz).2⟩
    · intro z hz
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have e := hm z (f x) (mem_filter.mp hz).2
      rwa [hf x] at e
    · intro z _
      refine prod_congr rfl fun i _ => ?_
      have h : M.cpt i (f z) = M.cpt i z := M.local_ i _ _ fun j hj =>
        Function.update_of_ne (show j ≠ t from fun e => ho i (e ▸ hj)) _ _
      by_cases hi : i = t
      · simp [N,reset,toss,hi]; split <;> split <;> norm_num
      · simp only [N,reset,toss,hi,ite_false,h]
        rw [show f z i = z i from Function.update_of_ne hi _ _]
  have u := sum_marg_insert N.joint hs x
  rw [sameMarginSink hg ho M N (fun i hi => by simp [N,reset,toss,hi]) _ hs,Fin.sum_univ_two] at u
  have e : marg N.joint (insert t S) x = marg M.joint S x / 2 := by
    have k := Function.update_eq_self t x
    have k' : marg N.joint (insert t S) (Function.update x t (x t)) =
        marg N.joint (insert t S) x := by rw [k]
    rcases (show ∀ v : Fin 2, v = 0 ∨ v = 1 by decide) (x t) with v|v <;>
      rw [v] at he k' <;> simp [flipBit] at he <;> linarith only [u,k',he]
  exact e

noncomputable def predicted (M : Net G) (t y : Fin n) (A B : Finset (Fin n)) (z : Row n) :=
  ∑ w ∈ off {y} z, score M {t} {y} A B w
def RationalOn (G : Graph (Fin n)) (u : Net G → ℝ) : Prop :=
    ∃ a b : Law (Fin n) → ℝ,
      (∀ M N : Net G, Poly (fun s => a (line M N s))) ∧
      (∀ M N : Net G, Poly (fun s => b (line M N s))) ∧
      (∀ M : Net G, b M.joint ≠ 0) ∧
      ∀ M, u M = a M.joint / b M.joint

theorem ratCond (G : Graph (Fin n)) (U V : Finset (Fin n)) (z : Row n) :
    RationalOn G (fun M => cond M.joint U V z) :=
  ⟨fun P => marg P (U ∪ V) z,fun P => marg P V z,
    fun M N => margPoly M N _ _,fun M N => margPoly M N _ _,fun M => massPos M _ _,fun _ => rfl⟩

theorem ratPred (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) (z : Row n) :
    RationalOn G (fun M => predicted M t y A B z) := by
  let a (w : Row n) (P : Law (Fin n)) :=
    marg P ({t} ∪ ({y} ∪ A)) w * marg P ({y} ∪ (A ∪ B)) w
  let b (w : Row n) (P : Law (Fin n)) :=
    marg P ({y} ∪ A) w * marg P (A ∪ B) w
  let x := Function.update z y 0
  let u := Function.update z y 1
  have pa (w) (M N : Net G) : Poly (fun s => a w (line M N s)) :=
    (margPoly M N _ _).mul (margPoly M N _ _)
  have pb (w) (M N : Net G) : Poly (fun s => b w (line M N s)) :=
    (margPoly M N _ _).mul (margPoly M N _ _)
  have hp (w) (M : Net G) : b w M.joint ≠ 0 := mul_ne_zero (massPos _ _ _) (massPos _ _ _)
  refine ⟨fun P => a x P*b u P + b x P*a u P, fun P => b x P*b u P,
      fun M N => ((pa _ M N).mul (pb _ M N)).add ((pb _ M N).mul (pa _ M N)),
      fun M N => (pb _ M N).mul (pb _ M N),fun M => mul_ne_zero (hp _ M) (hp _ M),?_⟩
  intro M
  have ey := sum_off_insert (notMem_empty y) z (score M {t} {y} A B)
  rw [insert_empty_eq] at ey
  change predicted M t y A B z = _
  rw [predicted,ey,off_empty,sum_singleton,Fin.sum_univ_two]
  change score M {t} {y} A B x + score M {t} {y} A B u = _
  have e (w) : score M {t} {y} A B w = a w M.joint / b w M.joint :=
    div_mul_div_comm _ _ _ _
  rw [e,e,div_add_div _ _ (hp x M) (hp u M)]

theorem genNe {u v : Net G → ℝ} (hu : RationalOn G u) (hv : RationalOn G v) :
    Generic G (fun M => u M ≠ v M) := by
  obtain ⟨a,b,pa,pb,nb,eu⟩ := hu
  obtain ⟨c,d,pc,pd,nd,ev⟩ := hv
  refine genLaw _ (fun P => a P*d P-c P*b P) (fun M => ?_)
    (fun M N => ((pa M N).mul (pd M N)).sub ((pc M N).mul (pb M N)))
  rw [eu,ev,ne_eq,div_eq_div_iff (nb M) (nd M),ne_eq,sub_eq_zero]


def flip (u v : Fin 2) := if u = 0 then v else flipBit v

theorem flip_zero (u : Fin 2) : flip u 0 = u := by
  have : ∀ u : Fin 2, flip u 0 = u := by unfold flip flipBit; decide
  exact this _


noncomputable def shiftNet (M : Net G) (z : Row n) : Net G := by
    have inv (u) : Function.Involutive (flip u) := by
      intro v
      unfold flip
      split <;> simp [flipBit_flipBit]
    let g (w : Row n) : Row n := fun k => flip (z k) (w k)
    exact {
      cpt := fun k w v => M.cpt k (g w) (flip (z k) v)
      local_ := by
        intro k w u he
        funext v
        rw [M.local_ k (g w) (g u) (fun l hl => by simp [g, he _ hl])]
      pos := fun _ _ _ => M.pos _ _ _
      norm := fun k w => (Equiv.sum_comp (inv (z k)).toPerm (M.cpt k (g w))).trans (M.norm _ _) }

theorem shiftMarg (M : Net G) (z : Row n) (S) (x u : Row n)
    (h : ∀ k ∈ S, flip (z k) (x k) = u k) :
    marg (shiftNet M z).joint S x = marg M.joint S u := by
    have inv (u) : Function.Involutive (flip u) := by
      intro v
      unfold flip
      split <;> simp [flipBit_flipBit]
    let g (w : Row n) : Row n := fun k => flip (z k) (w k)
    have ig : Function.Involutive g := fun w => funext fun k => inv _ _
    unfold marg
    simp only [sum_filter]
    symm
    rw [← Equiv.sum_comp ig.toPerm]
    refine sum_congr rfl fun w _ => ?_
    have eq : (∀ k ∈ S, g w k = u k) ↔ (∀ k ∈ S, w k = x k) := by
      apply forall_congr'
      intro k
      apply forall_congr'
      intro hk
      rw [← h k hk]
      exact (inv _).injective.eq_iff
    change (if ∀ k ∈ S, g w k = u k then M.joint (g w) else 0) = _
    simp only [eq]
    rfl


theorem relabel (M : Net G) (z : Row n) :
    ∃ N : Net G, ∀ (S : Finset (Fin n)) (x u : Row n), (∀ k ∈ S, flip (z k) (x k) = u k) →
      marg N.joint S x = marg M.joint S u := by
  exact ⟨shiftNet M z,shiftMarg M z⟩

theorem coarsen (hg : Acyclic G) (d : Apart {t} {y} A B)
    (inp : DSep G {y} B A ∨ DSep G {t} {y} A) (M : Net G) (z : Row n) :
    predicted M t y A B z = cond M.joint {t} A z := by
      unfold predicted score
      rcases inp with h|h
      · simp only [union_comm (A) (B),SetTools.markov hg M h,mul_comm (cond _ {t} _ _)]
        exact total_set M.joint d.ty.symm d.ya z (fun _ _ => joint_pos _ _ _)
      · simp only [SetTools.markov hg M h]
        calc
          _ = cond M.joint {t} (A) z * ∑ w ∈ off {y} z, cond M.joint {y} (A ∪ B) w := by
            rw [mul_sum]
            exact sum_congr rfl fun w hw => by rw [cond_off _ hw d.ty.symm d.ya]
          _ = _ := by rw [normalized M (disjoint_union_right.mpr ⟨d.ya,d.yb⟩),mul_one]

theorem pred_ne_given (hg : Acyclic G) (hr : Binding R t y)
    (h3 : ¬DSep G {t} {y} (R 2)) :
    ∃ M : Net G, cond M.joint {t} ({y} ∪ R 2) (nil _) ≠ predicted M t y (R 2) (R 3) (nil _) := by
  by_contra hn
  push Not at hn
  apply h3
  apply complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  obtain rfl := mem_singleton.mp hj
  have d := apart_of_binding hr
  rw [hr.treatment,hr.outcome] at d
  let z := nil (Fin n)
  let u := Function.update z j 1
  let r := cond M.joint {i} ({j} ∪ R 2)
  let q := cond M.joint {j} (R 2 ∪ R 3)
  have h0 : Function.update z j 0 = z := Function.update_eq_self _ _
  have ey := sum_off_insert (notMem_empty j) z (score M {i} {j} (R 2) (R 3))
  rw [insert_empty_eq,off_empty,sum_singleton,Fin.sum_univ_two,h0] at ey
  have s := hn M
  change r z = predicted M i j (R 2) (R 3) z at s
  rw [predicted,ey] at s
  change r z = r z*q z + r u*q u at s
  have one : q z + q u = 1 := by
    have e := sum_cond_one M.joint (disjoint_singleton_left.mp
      (disjoint_union_right.mpr ⟨d.ya,d.yb⟩)) z (joint_pos _ _ _)
    rwa [Fin.sum_univ_two,h0] at e
  have re : r u = r z := by
    apply mul_right_cancel₀ (show q u ≠ 0 from (SplitTest.cp _ _ _ _).ne')
    linarith only [s,congrArg (r z * ·) one]
  apply SplitTest.cross_of_cond M
  have tot := cond_total M.joint (disjoint_singleton_left.mp d.ya)
    (show i ≠ j by simpa using d.ty) z (fun _ => joint_pos _ _ _)
  have e := sum_cond_one M.joint (disjoint_singleton_left.mp d.ya) z (joint_pos _ _ _)
  rw [Fin.sum_univ_two,h0] at e
  rw [Fin.sum_univ_two,h0,← singleton_union] at tot
  change cond M.joint {i} (R 2) z =
    cond M.joint {j} (R 2) z * r z + cond M.joint {j} (R 2) u * r u at tot
  rw [re,← add_mul,e,one_mul] at tot
  exact tot.symm


theorem two_cells (M : Net G) (d : Apart {t} {y} A B) (z : Row n) (hz : z y = 0) :
    predicted M t y A B z =
      cond M.joint {t} ({y} ∪ A) z * cond M.joint {y} (A ∪ B) z +
      cond M.joint {t} ({y} ∪ A) (Function.update z y 1) * (1-cond M.joint {y} (A ∪ B) z) := by
  have h0 : Function.update z y 0 = z := by rw [← hz, Function.update_eq_self]
  have ey := sum_off_insert (notMem_empty y) z (score M {t} {y} A B)
  rw [insert_empty_eq,off_empty,sum_singleton,Fin.sum_univ_two,h0] at ey
  have e := sum_cond_one M.joint (disjoint_singleton_left.mp
    (disjoint_union_right.mpr ⟨d.ya,d.yb⟩)) z (joint_pos _ _ _)
  rw [Fin.sum_univ_two,h0] at e
  rw [predicted,ey,score,score,eq_sub_of_add_eq' e]


theorem forced_outcome (hg : Acyclic G) (hr : Binding R t y)
    (h3 : ¬DSep G {t} {y} (R 2)) {z : Row n} (zy : z y = 0)
    (rows : ∀ (M : Net G) (u : Fin 2),
      cond M.joint {t} ({y} ∪ R 2) (Function.update z y u) =
      cond M.joint {t} ({y} ∪ R 2) (Function.update (nil _) y u))
    (he : ∀ M : Net G, predicted M t y (R 2) (R 3) z = predicted M t y (R 2) (R 3) (nil _)) :
    ∀ M : Net G, cond M.joint {y} (R 2 ∪ R 3) (nil _) = cond M.joint {y} (R 2 ∪ R 3) z := by
  by_contra hn
  push Not at hn
  have d := apart_of_binding hr
  rw [hr.treatment,hr.outcome] at d
  let x := nil (Fin n)
  have g := genNe (ratCond G {t} ({y} ∪ R 2) x) (ratPred G t y (R 2) (R 3) x)
  obtain ⟨M,mp,mr⟩ := meet (genDiff G (R 2 ∪ R 3) y z) g hn (pred_ne_given hg hr h3)
  let r := cond M.joint {t} ({y} ∪ R 2)
  let p := cond M.joint {y} (R 2 ∪ R 3)
  have e := he M
  have e0 : r z = r x := by
    have u := rows M 0
    rwa [show Function.update z y 0 = z by rw [← zy,Function.update_eq_self],
      show Function.update (nil (Fin n)) y 0 = nil _ from Function.update_eq_self _ _] at u
  have e1 : r (Function.update z y 1) = r (Function.update x y 1) :=
    rows M 1
  change r x ≠ predicted M t y (R 2) (R 3) x at mr
  change predicted M t y (R 2) (R 3) z = predicted M t y (R 2) (R 3) x at e
  rw [two_cells M d z zy,two_cells M d x rfl] at e
  rw [two_cells M d x rfl] at mr
  let u := Function.update x y 1
  change r z*p z + r (Function.update z y 1)*(1-p z) = r x*p x + r u*(1-p x) at e
  rw [e0,e1] at e
  have ef : (r x-r u)*(p x-p z) = 0 := by unfold u at *; linarith only [e]
  have rr := sub_eq_zero.mp ((mul_eq_zero.mp ef).resolve_right (sub_ne_zero.mpr mp))
  apply mr
  change r x = r x*p x + r u*(1-p x)
  rw [← rr]
  ring

theorem removeA (hr : Binding R t y) {a}
    (hy : DSep G {y} {a} ((R 2).erase a ∪ R 3)) (ht : DSep G {t} {a} ((R 2).erase a ∪ {y})) :
    (D 0).HoldsSets G (isolateRole R 0 a) := by
  simp only [D,Matrix.cons_val_zero,Crit.HoldsSets,Mut.graphSets,
    roleUnion,List.toFinset_cons,List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,
    bar_empty,under_empty]
  left
  change DSep G (R 0) {a} ((R 2 \ {a}) ∪ R 1) ∧ DSep G (R 1) {a} (R 3 ∪ (R 2 \ {a}))
  rw [hr.outcome,hr.treatment,← erase_eq]
  exact ⟨ht,by simpa only [union_comm] using hy⟩

theorem same_A (hg : Acyclic G) (hr : Binding R t y)
    (h3 : ¬DSep G {t} {y} (R 2)) {z : Row n} (hz : z ∈ off (R 3) (nil _))
    (he : ∀ M : Net G, predicted M t y (R 2) (R 3) z = predicted M t y (R 2) (R 3) (nil _)) :
    ∀ M : Net G, cond M.joint {y} (R 2 ∪ R 3) (nil _) = cond M.joint {y} (R 2 ∪ R 3) z := by
  have d := apart_of_binding hr
  rw [hr.treatment,hr.outcome] at d
  have zy : z y = 0 := Prob.agree_off hz d.yb.symm _ (mem_singleton_self _)
  refine forced_outcome hg hr h3 zy ?_ he
  intro M u
  have hh := Prob.agree_off hz
    (disjoint_union_right.mpr ⟨d.tb.symm,disjoint_union_right.mpr ⟨d.yb.symm,d.ab.symm⟩⟩)
  apply cond_congr
  intro i hi
  by_cases iy : i = y
  · simp [iy]
  simp [Function.update_of_ne iy,hh i hi]

/-- Every collision that changes only B can change only coordinates
that are individually separated from Y given the other coordinates. -/
theorem shared_B (hg : Acyclic G) (hr : Binding R t y)
    (h3 : ¬DSep G {t} {y} (R 2)) {z : Row n} (hz : z ∈ off (R 3) (nil _))
    (he : ∀ M : Net G, predicted M t y (R 2) (R 3) z = predicted M t y (R 2) (R 3) (nil _))
    {b} (hb : b ∈ R 3) (diff : z b ≠ 0) :
    DSep G {y} {b} (R 2 ∪ (R 3).erase b) := by
  have d := apart_of_binding hr
  rw [hr.treatment,hr.outcome] at d
  have ya := disjoint_singleton_left.mp d.ya
  have yb := disjoint_singleton_left.mp d.yb
  have ba := disjoint_right.mp d.ab hb
  have eq : R 2 ∪ (R 3).erase b = (R 2 ∪ R 3).erase b := by
    ext k
    by_cases e : k = b <;> simp [e,ba]
  rw [eq]
  exact distinguish hg (by simp [ya,yb]) (mem_union_right _ hb) diff (same_A hg hr h3 hz he)

theorem shared_A_sub {J : Graph (Fin n)}
    (hg : Acyclic G) (hr : Binding R t y)
    {z : Row n} (he : ∀ M : Net G, predicted M t y (R 2) (R 3) z =
      predicted M t y (R 2) (R 3) (nil _))
    {a} (ha : a ∈ R 2) (diff : z a ≠ 0) (sub : J.Sub G)
    (sep : DSep J {y} (R 3) (R 2) ∨ DSep J {t} {y} (R 2)) :
    DSep J {t} {a} ((R 2).erase a) := by
  have d := apart_of_binding hr
  rw [hr.treatment,hr.outcome] at d
  have ac := acyclic_subgraph hg sub
  apply distinguish ac (disjoint_singleton_left.mp d.ta) ha diff
  intro M
  rw [← coarsen ac d sep,← coarsen ac d sep]
  exact (he (M.lift sub)).symm

theorem dropB_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
    DSep G {y} {v} ((R 2) ∪ (R 3 \ {v})) := by
  have h1 : isolateRole R 1 v 1 = {y} := (Prob.binding_remove hr 1 v).outcome
  have h0 : isolateRole R 1 v 0 = {t} := (Prob.binding_remove hr 1 v).treatment
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h1,h2,h3,h4,union_comm]




end SinkReduction


namespace SinkReduction
open SetTools SetTools.Binary SetTools.Lines
open SplitSupport
open Prob (joint_pos normalized)
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} {A B : Finset (Fin n)}

noncomputable def varyT (M : Net G) (t : Fin n) (a : ℝ) (ha : 0 < a) : Net G :=
  toss M t (fun z => (a + M.cpt t z 0) / (a+1))
    (fun z w h => by rw [M.local_ t z w h]) (fun z => by
      have h := M.norm t z
      rw [Fin.sum_univ_two] at h
      have h1 : 0 < a+1 := by linarith
      constructor
      · exact div_pos (add_pos ha (M.pos _ _ _)) h1
      · apply (div_lt_one h1).mpr
        linarith only [h,M.pos t z 1])

theorem varyOther (M : Net G) (a : ℝ) (ha : 0 < a) (i : Fin n) (hi : i ≠ t) :
    (varyT M t a ha).cpt i = M.cpt i := by
  simp [varyT,toss,hi]

theorem varyMarg (hg : Acyclic G) (sink : ∀ i, t ∉ G i)
    (M : Net G) (a : ℝ) (ha : 0 < a) (S : Finset (Fin n)) (ht : t ∉ S) (z : Row n) :
    marg (varyT M t a ha).joint S z = marg M.joint S z :=
  sameMarginSink hg sink M _ (fun i hi => (varyOther M a ha i hi).symm) S ht z

theorem varyCond (hg : Acyclic G) (sink : ∀ i, t ∉ G i)
    (M : Net G) (a : ℝ) (ha : 0 < a) (S : Finset (Fin n)) (ht : t ∉ S)
    (z : Row n) (zt : z t = 0) :
    cond (varyT M t a ha).joint {t} S z = (a + cond M.joint {t} S z)/(a+1) := by
  let N := varyT M t a ha
  have law (w : Row n) (wt : w t = 0) :
      N.joint w = (2*a*(reset M t).joint w + M.joint w)/(a+1) := by
    have e (Q : Net G) (hq : ∀ i, i ≠ t → Q.cpt i = M.cpt i) :
        Q.joint w = Q.cpt t w (w t) * ∏ i ∈ univ.erase t, M.cpt i w (w i) := by
      rw [decomp Q t]
      congr 1
      exact prod_congr rfl fun i hi => by rw [hq i (ne_of_mem_erase hi)]
    rw [e N (fun i hi => varyOther M a ha i hi),
      e (reset M t) (fun i hi => by simp [reset,toss,hi]),decomp M t,wt]
    simp only [N,varyT,reset,toss,ite_true,div_mul_eq_mul_div]
    ring
  have mg : marg N.joint (insert t S) z =
      (2*a*marg (reset M t).joint (insert t S) z + marg M.joint (insert t S) z)/(a+1) := by
    unfold marg
    rw [mul_sum,← sum_add_distrib,sum_div]
    refine sum_congr rfl fun w hw => law w ?_
    simp only [mem_filter] at hw
    exact (hw.2 t (mem_insert_self _ _)).trans zt
  rw [resetMass hg sink M ht] at mg
  change marg N.joint ({t} ∪ S) z / marg N.joint S z = _
  rw [singleton_union,mg,varyMarg hg sink M a ha S ht z]
  change _ = (a + marg M.joint (insert t S) z / marg M.joint S z)/(a+1)
  field_simp [(joint_pos M S z).ne', (show a+1 ≠ 0 from ne_of_gt (by linarith))]
  <;> ring

theorem varyEffect (M : Net G) (a : ℝ) (ha : 0 < a) (z : Row n) :
    (varyT M t a ha).effect t y z = M.effect t y z := by
  apply congrArg (fun P => marg P {y} z)
  funext w
  unfold Model.doJoint
  split
  · exact prod_congr rfl fun i hi => by
      rw [varyOther M a ha i (by simpa using (mem_sdiff.mp hi).2)]
  · rfl

theorem varyKernel (hg : Acyclic G) (sink : ∀ i, t ∉ G i)
    (M : Net G) (a : ℝ) (ha : 0 < a) (d : Apart {t} {y} A B)
    (z : Row n) (zt : z t = 0) :
    kernel (varyT M t a ha) {t} {y} A B z =
      cond M.joint {y} (A ∪ B) z *
        ((a+cond M.joint {t} ({y} ∪ A) z)/(a+predicted M t y A B z)) := by
  have ty : t ≠ y := by simpa using d.ty
  have ta := disjoint_singleton_left.mp d.ta
  have tb := disjoint_singleton_left.mp d.tb
  have yp (w : Row n) : cond (varyT M t a ha).joint {y} (A ∪ B) w =
      cond M.joint {y} (A ∪ B) w := by
    unfold cond
    rw [varyMarg hg sink M a ha _ (by simp [ta,tb,ty]),
      varyMarg hg sink M a ha _ (by simp [ta,tb])]
  have sc (w : Row n) (hw : w ∈ off {y} z) :
      score (varyT M t a ha) {t} {y} A B w =
        (a*cond M.joint {y} (A ∪ B) w + score M {t} {y} A B w)/(a+1) := by
    have wt : w t = 0 := (Prob.agree_off hw (by simp [ty.symm]) t (mem_singleton_self _)).trans zt
    unfold score
    rw [varyCond hg sink M a ha _ (by simp [ta,ty]) w wt,yp]
    ring
  have den : (∑ w ∈ off {y} z, score (varyT M t a ha) {t} {y} A B w) =
      (a+predicted M t y A B z)/(a+1) := by
    rw [sum_congr rfl sc,← sum_div,sum_add_distrib,← mul_sum,
      normalized M (disjoint_union_right.mpr ⟨d.ya,d.yb⟩),mul_one]
    rfl
  unfold kernel Kernel.norm
  rw [sc z (by simp [off]),den]
  unfold score
  have hn : a+1 ≠ 0 := ne_of_gt (by linarith)
  rw [div_div_div_cancel_right₀ hn]
  ring

theorem isolated_pred (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (sink : ∀ i, t ∉ G i)
    (M : Net G)
    (sep : ∀ z ∈ (off (R 2 ∪ R 3) (nil _)).erase (nil _),
      predicted M t y (R 2) (R 3) z ≠ predicted M t y (R 2) (R 3) (nil _)) :
    cond M.joint {t} ({y} ∪ R 2) (nil _) = predicted M t y (R 2) (R 3) (nil _) := by
  classical
  let x := nil (Fin n)
  let S := off (R 2 ∪ R 3) x
  let p := predicted M t y (R 2) (R 3)
  let r := cond M.joint {t} ({y} ∪ R 2)
  let w := fun z => SplitSupport.weight M {t} (R 2) (R 3) z *
    cond M.joint {y} (R 2 ∪ R 3) z
  let D := fun z (s : ℝ) => 1+s+p z
  let N := fun z (s : ℝ) => w z*(1+s+r z)
  have pid : Poly (fun s : ℝ => s) := by simpa [blend] using linear 0 1
  have dp (z) : Poly (D z) := ((const 1).add pid).add (const _)
  have np (z) : Poly (N z) := (const _).mul (((const 1).add pid).add (const _))
  have d := apart_of_binding hr
  rw [hr.treatment,hr.outcome] at d
  have ta := disjoint_singleton_left.mp d.ta
  have tb := disjoint_singleton_left.mp d.tb
  have same (s : ℝ) (hs : 0 ≤ s) :
      ∑ z ∈ S, N z s / D z s = M.effect t y x := by
    have hp : 0 < 1+s := by linarith
    let Q := varyT M t (1+s) hp
    have eq := hv (fun _ => 2) Q x
    rw [eval_value,hr.treatment,hr.outcome,varyEffect] at eq
    rw [← eq]
    exact sum_congr rfl fun z hz => by
      have zt : z t = 0 := Prob.agree_off hz
        (disjoint_union_left.mpr ⟨d.ta.symm,d.tb.symm⟩) _ (mem_singleton_self _)
      have we : SplitSupport.weight Q {t} (R 2) (R 3) z =
          SplitSupport.weight M {t} (R 2) (R 3) z := by
        unfold SplitSupport.weight cond
        simp only [union_empty]
        rw [varyMarg hg sink M (1+s) hp _ ta,varyMarg hg sink M (1+s) hp _ (by simp),
          varyMarg hg sink M (1+s) hp _ tb]
      rw [varyKernel hg sink M (1+s) hp d z zt,we]
      dsimp only [N,D,w,r,p]
      ring
  have pp (z : Row n) : 0 < p z := by
    apply sum_pos'
    · exact fun w _ => mul_nonneg (SplitTest.cp M _ _ _).le (SplitTest.cp M _ _ _).le
    · exact ⟨z,by simp [off],mul_pos (SplitTest.cp M _ _ _) (SplitTest.cp M _ _ _)⟩
  have root := isolateRatio (show x ∈ S by simp [S,off]) D N
    (fun _ => M.effect t y x) (-1-p x) (const _) dp np
    (fun s hs _ => same s hs) (fun s hs _ z _ => ne_of_gt (by dsimp [D]; linarith [pp z]))
    (by dsimp [D]; ring) (by
      intro z hz
      have ne := sep z hz
      change 1+(-1-p x)+p z ≠ 0
      intro e
      exact ne (by linarith only [e]))
  change w x*(1+(-1-p x)+r x) = 0 at root
  have ww : w x ≠ 0 := mul_ne_zero
    (mul_ne_zero (SplitTest.cp M _ _ _).ne' (SplitTest.cp M _ _ _).ne') (SplitTest.cp M _ _ _).ne'
  have := (mul_eq_zero.mp root).resolve_left ww
  change r x = p x
  linarith only [this]

/-- A shared denominator is forced in every terminal-treatment obstruction. -/
theorem shared_pred (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (sink : ∀ i, t ∉ G i)
    (h3 : ¬ DSep G {t} {y} (R 2)) :
    ∃ z ∈ (off (R 2 ∪ R 3) (nil _)).erase (nil _),
      ∀ M : Net G, predicted M t y (R 2) (R 3) z = predicted M t y (R 2) (R 3) (nil _) := by
  classical
  by_contra hn
  let S := (off (R 2 ∪ R 3) (nil (Fin n))).erase (nil _)
  let Q := fun z (M : Net G) => predicted M t y (R 2) (R 3) z ≠ predicted M t y (R 2) (R 3) (nil _)
  have gp (z) : Generic G (Q z) := genNe (ratPred G t y (R 2) (R 3) z)
    (ratPred G t y (R 2) (R 3) (nil _))
  obtain ⟨gen,ex⟩ := genMany S Q (fun z _ => gp z) (by
    intro z hz
    by_contra nh
    apply hn
    refine ⟨z,hz,?_⟩
    intro M
    exact Classical.byContradiction fun e => nh ⟨M,e⟩)
  have gr := genNe (ratCond G {t} ({y} ∪ R 2) (nil _))
    (ratPred G t y (R 2) (R 3) (nil _))
  obtain ⟨M,ne,nd⟩ := meet gen gr ex (pred_ne_given hg hr h3)
  exact nd (isolated_pred hg hr hv sink M ne)

theorem residual (ac : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (sink : ∀ i, t ∉ G i)
    (h3 : ¬ DSep G {t} {y} (R 2))
    (stuck : ∀ b ∈ R 3, ¬(D 1).HoldsSets G (isolateRole R 1 b)) :
    ∃ z ∈ off (R 2 ∪ R 3) (nil _), (∃ a ∈ R 2, z a ≠ 0) ∧
      ∀ M : Net G, predicted M t y (R 2) (R 3) z = predicted M t y (R 2) (R 3) (nil _) := by
  obtain ⟨z,hz,ep⟩ := shared_pred ac hr hv sink h3
  have d := apart_of_binding hr
  rw [hr.treatment,hr.outcome] at d
  have a : ∃ a ∈ R 2, z a ≠ 0 := by
    by_contra na
    have zb : z ∈ off (R 3) (nil _) := by
      have h := mem_of_mem_erase hz
      simp only [off,mem_filter] at h ⊢
      refine ⟨mem_univ _,fun i hi => ?_⟩
      by_cases ha : i ∈ R 2
      · exact Classical.byContradiction fun ne => na ⟨i,ha,ne⟩
      exact h.2 _ (by simp [hi,ha])
    apply ne_of_mem_erase hz
    funext b
    by_cases h : b ∈ R 3
    · by_contra db
      apply stuck b h
      have hs := shared_B ac hr h3 zb ep h db
      apply (dropB_iff G hr b).mpr
      simpa only [← erase_eq] using hs
    simp only [off,mem_filter] at zb
    exact zb.2 _ h
  exact ⟨z,mem_of_mem_erase hz,a,ep⟩
end SinkReduction

namespace SinkReduction
open SetTools SetTools.Binary SetTools.Lines
open SplitSupport
open Prob (joint_pos normalized total_set)
set_option maxHeartbeats 1400000
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} {A B : Finset (Fin n)}

noncomputable def plug (M : Net G) (y : Fin n) (v : Fin 2) : Net (under G {y}) where
  cpt i w := M.cpt i (Function.update w y v)
  local_ := by
    intro i w u e
    apply M.local_
    intro j hj
    by_cases h : j = y
    · simp [h]
    rw [Function.update_of_ne h,Function.update_of_ne h,e j (by simp [under,h,hj])]
  norm := fun _ _ => M.norm _ _
  pos := fun _ _ _ => M.pos _ _ _

theorem plugMarg (M : Net G) {S : Finset (Fin n)} (hy : y ∈ S)
    (z : Row n) (v : Fin 2) (hz : z y = v) :
    marg M.joint S z = marg (plug M y v).joint S z := by
  refine sum_congr rfl fun w hw => ?_
  simp only [mem_filter] at hw
  have eq : Function.update w y v = w := by rw [← (hw.2 _ hy).trans hz,Function.update_eq_self]
  exact prod_congr rfl fun i _ => by simp [plug,eq]

def Fixed (M N : Net G) (y : Fin n) := ∀ i, i ≠ y → M.cpt i = N.cpt i

theorem resetFixed (M : Net G) (y : Fin n) : Fixed M (reset M y) y :=
  fun i hi => by simp [reset,toss,hi]

theorem samePlug {M N : Net G} (ac : Acyclic G) (fix : Fixed M N y)
    (v : Fin 2) (nt : y ∉ A) (z : Row n) :
    marg (plug M y v).joint A z = marg (plug N y v).joint A z := by
  exact sameMarginSink (acyclic_subgraph ac (Channels.under_sub G y))
    (fun i => by simp [under]) _ _ (fun i hi => by simp [plug,fix i hi]) A nt z |>.symm

theorem factor (M : Net G) (ac : Acyclic G) (_d : Apart {t} {y} A B)
    (sep : DSep (under G {y}) {y} B A) (z : Row n) :
    score M {t} {y} A B z * marg M.joint (A ∪ B) z =
    marg M.joint ({t} ∪ ({y} ∪ A)) z * cond (plug M y (z y)).joint B A z := by
  let N := plug M y (z y)
  have m (S) (h : y ∈ S) : marg M.joint S z = marg N.joint S z := plugMarg M h z _ rfl
  have ey : marg N.joint ({y} ∪ (A ∪ B)) z = cond N.joint {y} A z * marg N.joint (A ∪ B) z := by
    have s := SetTools.markov (acyclic_subgraph ac (Channels.under_sub G y)) N sep z
    rw [union_comm B A] at s
    rw [← s,cond,div_mul_cancel₀ _ (massPos N _ _)]
  unfold score
  rw [mul_assoc,cond,cond,div_mul_cancel₀ _ (massPos M _ _),
    m _ (by simp),m _ (by simp),m _ (by simp),ey]
  change _ = _ * cond N.joint B A z
  rw [cond,cond,union_comm B A,← mul_assoc,div_mul_div_cancel₀ (massPos N _ _),div_mul_eq_mul_div,
    mul_div_assoc]

theorem midpoint (ac : Acyclic G) (d : Apart {t} {y} A B)
    (sep : DSep (under G {y}) {y} B A)
    (M N O : Net G) (mn : Fixed M N y) (mo : Fixed M O y)
    (eq : ∀ S z, 2*marg O.joint S z = marg M.joint S z + marg N.joint S z)
    (x : Row n) :
    2*(predicted O t y A B x*marg O.joint (A ∪ B) x) =
      predicted M t y A B x*marg M.joint (A ∪ B) x +
      predicted N t y A B x*marg N.joint (A ∪ B) x := by
  simp only [predicted,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  have ya := disjoint_singleton_left.mp d.ya
  have yb := disjoint_singleton_left.mp d.yb
  have yab := disjoint_union_right.mpr ⟨d.ya,d.yb⟩
  have h (P : Net G) := marg_congr P.joint (A ∪ B) (Prob.agree_off hz yab)
  have c (P : Net G) (f : Fixed M P y) : cond (plug P y (z y)).joint B A z =
      cond (plug M y (z y)).joint B A z := by
    rw [cond,cond,samePlug ac f _ (by simp [ya,yb]),samePlug ac f _ ya]
  rw [← h M,← h N,← h O,factor M ac d sep,factor N ac d sep,factor O ac d sep,
    c N mn,c O mo,← mul_assoc,eq,add_mul]

theorem middle_cross {a b c d v w u : ℝ}
    (h : u*(a+b)=v*a+w*b) (i : u*(c+d)=v*c+w*d) :
    v = w ∨ a*d=c*b := by
  have e : (v-w)*(a*d-c*b) = 0 := by
    linarith only [congrArg (· * (c+d)) h,congrArg (· * (a+b)) i]
  exact (mul_eq_zero.mp e).imp sub_eq_zero.mp sub_eq_zero.mp

theorem cross_mass (ac : Acyclic G) (d : Apart {t} {y} A B)
    (sep : DSep (under G {y}) {y} B A)
    {x z : Row n} (e : ∀ M : Net G, predicted M t y A B z = predicted M t y A B x)
    (M N : Net G) (mn : Fixed M N y) :
    predicted M t y A B x = predicted N t y A B x ∨
    marg M.joint (A ∪ B) x * marg N.joint (A ∪ B) z =
      marg M.joint (A ∪ B) z * marg N.joint (A ∪ B) x := by
  let O := mixedTable M N y (1/2) (by norm_num) (by norm_num)
  have f : Fixed M O y := fun i hi => by simp [O,mixedTable,hi]
  have eq (S w) : 2*marg O.joint S w = marg M.joint S w + marg N.joint S w := by
    rw [show O.joint = _ from mixedLaw M N y _ _ _ mn,margBlend,blend]
    ring
  have k (w) := midpoint ac d sep M N O mn f eq w
  have kx := k x
  have kz := k z
  rw [mul_left_comm,eq] at kx
  rw [mul_left_comm,eq,e O,e N,e M] at kz
  exact middle_cross kx kz

theorem genReset (G : Graph (Fin n)) (A B : Finset (Fin n)) (t y : Fin n) (x : Row n) :
    Generic G (fun M => predicted M t y A B x ≠ predicted (reset M y) t y A B x) := by
  obtain ⟨a,b,pa,pb,nb,h⟩ := ratPred G t y A B x
  dsimp only at h
  intro M N
  let P := reset M y
  let Q := reset N y
  have eq (U V : Net G) : predicted U t y A B x ≠ predicted V t y A B x ↔
      a U.joint*b V.joint - a V.joint*b U.joint ≠ 0 := by
    rw [h U,h V,ne_eq,div_eq_div_iff (nb _) (nb _),ne_eq,sub_eq_zero]
  refine ⟨_,((pa M N).mul (pb P Q)).sub ((pa P Q).mul (pb M N)),?_,?_,?_⟩
  · intro s hs he
    dsimp only
    rw [eq]
    have r : (reset (along M N s hs he) y).joint = line P Q s := by
      funext w
      refine prod_congr rfl fun i _ => ?_
      by_cases h : i = y
      · subst i
        simp only [P,Q,reset,toss,ite_true,blend]
        ring
      simp [P,Q,reset,toss,h,along]
    rw [r]
    rfl
  · dsimp only
    rw [eq]
    have q (U V : Net G) : line U V 0 = U.joint := by funext w; simp [line,blend,Model.joint]
    rw [q,q]
  · dsimp only
    rw [eq]
    have q (U V : Net G) : line U V 1 = V.joint := by funext w; simp [line,blend,Model.joint]
    rw [q,q]

theorem genBoth (G : Graph (Fin n)) (y : Fin n) (i : Fin 2)
    (A : Finset (Fin n)) (x z : Row n) :
    Generic G (fun M => marg M.joint A x * marg (plug M y i).joint A z ≠
      marg M.joint A z * marg (plug M y i).joint A x) := by
  intro M N
  have p (w) := margPoly M N A w
  have v (w) := margPoly (plug M y i) (plug N y i) A w
  refine ⟨_,((p x).mul (v z)).sub ((p z).mul (v x)),?_,?_,?_⟩
  · intro s hs he
    dsimp only
    rw [ne_eq,ne_eq,sub_eq_zero]
    rfl
  · have q {J : Graph (Fin n)} (U V : Net J) : line U V 0 = U.joint := by funext w; simp [line,blend,Model.joint]
    dsimp only
    rw [ne_eq,ne_eq,sub_eq_zero,q,q]
  · have q {J : Graph (Fin n)} (U V : Net J) : line U V 1 = V.joint := by funext w; simp [line,blend,Model.joint]
    dsimp only
    rw [ne_eq,ne_eq,sub_eq_zero,q,q]

noncomputable def pm (M : Net G) (y : Fin n) (i : Fin 2)
    (A : Finset (Fin n)) (x : Row n) := marg (plug M y i).joint A x

noncomputable def pt (M : Net G) (y : Fin n) (i : Fin 2) (t : Fin n)
    (A : Finset (Fin n)) (x : Row n) := cond (plug M y i).joint {t} A x

theorem plug_mass (M N : Net G) (ac : Acyclic G) (fix : Fixed M N y)
    (a : ℝ) (v : Fin 2) (hc : ∀ w, N.cpt y w v = a) (x : Row n) (hy : y ∉ A) :
    marg N.joint ({y} ∪ A) (Function.update x y v) = a * pm M y v A x := by
  let z := Function.update x y v
  let K := plug N y v
  have sub := Channels.under_sub G y
  have eq : marg K.joint ({y} ∪ A) z =
      2*a*marg (reset K y).joint ({y} ∪ A) z := by
    simp only [marg,mul_sum]
    refine sum_congr rfl fun u hu => ?_
    simp only [mem_filter] at hu
    have uv : u y = v := (hu.2 _ (mem_union_left _ (mem_singleton_self _))).trans (by simp [z])
    have r : (reset K y).cpt y u v = 1/2 := by simp [reset,toss]; norm_num
    have k : K.cpt y u v = a := hc _
    rw [decomp K y,decomp (reset K y) y,uv,k,r]
    have e : ∏ i ∈ univ.erase y, (reset K y).cpt i u (u i) =
        ∏ i ∈ univ.erase y, K.cpt i u (u i) :=
      prod_congr rfl fun i hi => by simp [reset,toss,ne_of_mem_erase hi]
    rw [e]; ring
  have ag : marg K.joint A z = marg K.joint A x :=
    marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi hy) _ _
  rw [plugMarg N (mem_union_left _ (mem_singleton_self y)) _ v (by simp),eq,
    singleton_union,resetMass (acyclic_subgraph ac sub) (fun i => by simp [under]) K hy,ag,
    pm,samePlug ac fix _ hy]
  change 2*a*(marg K.joint A x/2) = a*marg K.joint A x
  ring

theorem const_rules (M N : Net G) (ac : Acyclic G) (d : Apart {t} {y} A B)
    (sep : DSep (under G {y}) {y} B A) (fix : Fixed M N y)
    (s : ℝ) (hc : ∀ w, N.cpt y w 0 = s) (x : Row n) :
    let u := pm M y 0 (A ∪ B) x
    let v := pm M y 1 (A ∪ B) x
    let r := pt M y 0 t A x
    let q := pt M y 1 t A x
    marg N.joint (A ∪ B) x = s*u+(1-s)*v ∧
    predicted N t y A B x*marg N.joint (A ∪ B) x = s*u*r+(1-s)*v*q := by
  have ya := disjoint_singleton_left.mp d.ya
  have yb := disjoint_singleton_left.mp d.yb
  have ty : y ≠ t := by simpa using d.ty.symm
  have ym : y ∉ A ∪ B := by simp [ya,yb]
  have hc' (w) : N.cpt y w 1 = 1-s := by
    have h := N.norm y w
    rw [Fin.sum_univ_two,hc] at h
    linarith only [h]
  have m := sum_marg_insert N.joint ym x
  rw [Fin.sum_univ_two,← singleton_union,plug_mass M N ac fix s 0 hc x ym,
    plug_mass M N ac fix _ 1 hc' x ym] at m
  refine ⟨m.symm,?_⟩
  have single (a : ℝ) (v : Fin 2) (c : ∀ w, N.cpt y w v = a) :
      score N {t} {y} A B (Function.update x y v) * marg N.joint (A ∪ B) x =
        a*pm M y v (A ∪ B) x*pt M y v t A x := by
    let z := Function.update x y v
    have e (f : Row n → ℝ) (S : Finset (Fin n)) (ns : y ∉ S) : marg f S z = marg f S x :=
      marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ns) _ _
    rw [← e N.joint _ ym,factor N ac d sep,union_left_comm {t} {y},
      plug_mass M N ac fix a v c x (by simp [ya,ty]),Function.update_self,cond,
      e _ _ (by simp [ya,yb]),e _ _ ya,← samePlug ac fix v (by simp [ya,yb]),← samePlug ac fix v ya,
      union_comm B A,pm,pm,pt,cond]
    ring
  have ey := sum_off_insert (notMem_empty y) x (score N {t} {y} A B)
  rw [insert_empty_eq,off_empty,sum_singleton,Fin.sum_univ_two] at ey
  rw [predicted,ey,add_mul,single s 0 hc,single _ 1 hc']
theorem shiftPlug (M : Net G) (z : Row n) (hz : z y = 0) (v : Fin 2) :
    plug (shiftNet M z) y v = shiftNet (plug M y v) z := by
  have e (u : Row n) : (fun k => flip (z k) (Function.update u y v k)) =
      Function.update (fun k => flip (z k) (u k)) y v := by
    funext k
    by_cases h : k = y
    · simp [h,hz,flip]
    simp [Function.update_of_ne h]
  simp only [plug,shiftNet,e]

theorem shift0 (M : Net G) (z : Row n) (S) :
    marg (shiftNet M z).joint S (nil _) = marg M.joint S z :=
  shiftMarg M z S _ _ fun _ _ => flip_zero _

theorem shiftPred (M : Net G) (d : Apart {t} {y} A B)
    (z : Row n) (hz : z y = 0) :
    predicted (shiftNet M z) t y A B (nil _) = predicted M t y A B z := by
  have e (S) : marg (shiftNet M z).joint S (Function.update (nil _) y 1) =
      marg M.joint S (Function.update z y 1) := by
    apply shiftMarg
    intro k _
    by_cases h : k = y
    · simp [h,hz,flip]
    rw [Function.update_of_ne h,Function.update_of_ne h]
    exact flip_zero _
  rw [two_cells _ d _ rfl,two_cells _ d z hz]
  simp only [cond,e,shift0]

noncomputable def skew (M : Net G) (y : Fin n) := shrink (reset M y) y

theorem skewFixed (M : Net G) (y : Fin n) : Fixed M (skew M y) y :=
  fun i hi => by simp [skew,shrink,reset,toss,hi]

theorem reset_value (ac : Acyclic G) (d : Apart {t} {y} A B)
    (sep : DSep (under G {y}) {y} B A)
    (x : Row n) (h : ∀ M : Net G, predicted M t y A B x = predicted (reset M y) t y A B x)
    (M : Net G) : predicted M t y A B x = pt M y 0 t A x := by
  obtain ⟨m,e⟩ := const_rules M (reset M y) ac d sep (resetFixed M y) (1/2)
      (fun w => by simp [reset,toss]) x
  obtain ⟨n,f⟩ := const_rules M (skew M y) ac d sep (skewFixed M y) (1/4)
      (fun w => by simp [skew,shrink,reset,toss]; norm_num) x
  have r : reset (skew M y) y = reset M y := by
    simp only [skew,reset,shrink,toss]
    congr 1
    funext i w u
    by_cases h : i = y <;> simp [h]
  rw [h (skew M y),r,n,← h M] at f
  rw [m,← h M] at e
  apply mul_right_cancel₀ (show pm M y 0 (A ∪ B) x ≠ 0 from massPos _ _ _)
  linarith only [e,f]


theorem flat_sep (ac : Acyclic G) (d : Apart {t} {y} A B)
    (all : ∀ w ∈ off B (nil _), ∀ M : Net G,
      cond M.joint {y} (A ∪ B) (nil _) = cond M.joint {y} (A ∪ B) w) :
    DSep G {y} B A := by
  apply complete ac
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  apply SplitTest.marginalize M hj (disjoint_singleton_left.mp d.yb) d.ab
  intro w hw
  rw [cond_off _ hw d.yb.symm d.ab.symm,← all w hw M]
  rw [← total_set M.joint d.yb.symm d.ab.symm (nil _) (fun _ _ => joint_pos M _ _),
    union_comm B A]
  symm
  calc
    _ = ∑ v ∈ off B (nil _), cond M.joint B A v *
        cond M.joint {i} (A ∪ B) (nil _) := sum_congr rfl fun v hv => by rw [← all v hv M]
    _ = _ := by rw [← sum_mul,normalized M d.ab.symm,one_mul]

theorem vary (ac : Acyclic G) (hr : Binding R t y)
    (sep : DSep (under G {y}) {y} (R 3) (R 2))
    (h2 : ¬DSep G {y} (R 3) (R 2)) (h3 : ¬DSep G {t} {y} (R 2)) :
    ∃ M : Net G, predicted M t y (R 2) (R 3) (nil _) ≠
      predicted (reset M y) t y (R 2) (R 3) (nil _) := by
  by_contra h
  push Not at h
  have d := apart_of_binding hr
  rw [hr.treatment,hr.outcome] at d
  have e := reset_value ac d sep _ h
  apply h2
  apply flat_sep ac d
  intro z hz
  have zy : z y = 0 := Prob.agree_off hz d.yb.symm _ (mem_singleton_self _)
  apply same_A ac hr h3 hz
  intro N
  rw [← shiftPred N d z zy,e,e,pt,pt,shiftPlug N z zy]
  simp only [cond,shift0]
  exact cond_congr (plug N y 0).joint _ _ (Prob.agree_off hz (disjoint_union_right.mpr
    ⟨d.tb.symm,d.ab.symm⟩))

/-- Two distinct predictions at one assignment force a common ratio of
the two assignment probabilities throughout the family varying only Y. -/
theorem common_ratio (ac : Acyclic G) (d : Apart {t} {y} A B)
    (sep : DSep (under G {y}) {y} B A)
    {x z : Row n} (e : ∀ M : Net G, predicted M t y A B z = predicted M t y A B x)
    (M : Net G) (ne : predicted M t y A B x ≠ predicted (reset M y) t y A B x)
    (N : Net G) (f : Fixed M N y) :
    marg M.joint (A ∪ B) x * marg N.joint (A ∪ B) z =
    marg M.joint (A ∪ B) z * marg N.joint (A ∪ B) x := by
  rcases cross_mass ac d sep e M N f with same | h
  · have rf := resetFixed M y
    have rn : Fixed (reset M y) N y := fun i hi => (rf i hi).symm.trans (f i hi)
    have h := (cross_mass ac d sep e M (reset M y) rf).resolve_left ne
    have k := (cross_mass ac d sep e (reset M y) N rn).resolve_left
      (fun p => ne (same.trans p.symm))
    apply mul_left_cancel₀ (massPos (reset M y) (A ∪ B) x)
    linarith only [congrArg (· * marg N.joint (A ∪ B) x) h,
      congrArg (· * marg M.joint (A ∪ B) x) k]
  exact h

theorem plug_ratio (ac : Acyclic G) (d : Apart {t} {y} A B)
    (sep : DSep (under G {y}) {y} B A)
    {x z : Row n} (e : ∀ M : Net G, predicted M t y A B z = predicted M t y A B x)
    (ne : ∃ M : Net G, predicted M t y A B x ≠ predicted (reset M y) t y A B x)
    (N : Net G) (i : Fin 2) :
    marg N.joint (A ∪ B) x * pm N y i (A ∪ B) z =
    marg N.joint (A ∪ B) z * pm N y i (A ∪ B) x := by
  by_contra hn
  obtain ⟨M,mv,mm⟩ := meet (genReset G A B t y x) (genBoth G y i (A ∪ B) x z) ne ⟨N,hn⟩
  have u := common_ratio ac d sep e M mv (reset M y) (resetFixed M y)
  have v := common_ratio ac d sep e M mv (skew M y) (skewFixed M y)
  have half (w) := (const_rules M (reset M y) ac d sep (resetFixed M y) (1/2)
    (fun _ => by simp [reset,toss]) w).1
  have quarter (w) := (const_rules M (skew M y) ac d sep (skewFixed M y) (1/4)
    (fun _ => by simp [skew,shrink,reset,toss]; norm_num) w).1
  rw [half,half] at u
  rw [quarter,quarter] at v
  apply mm
  change marg M.joint (A ∪ B) x * pm M y i (A ∪ B) z =
    marg M.joint (A ∪ B) z * pm M y i (A ∪ B) x
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> linarith only [u,v]

noncomputable def py (M : Net G) (y : Fin n) (i : Fin 2)
    (A : Finset (Fin n)) (w : Row n) := cond (plug M y i).joint {y} A w

/-- In a cell of Y, the joint mass is read in the graph with outgoing
edges of Y cut and their inputs fixed to that cell. -/
theorem cell_mass (ac : Acyclic G) (ya : y ∉ A) (yb : y ∉ B)
    (sep : DSep (under G {y}) {y} B A) (M : Net G) (w : Row n) (i : Fin 2) :
    marg M.joint ({y} ∪ (A ∪ B)) (Function.update w y i) =
      pm M y i (A ∪ B) w * py M y i A (Function.update w y i) := by
  let N := plug M y i
  let u := Function.update w y i
  have h := SetTools.markov (acyclic_subgraph ac (Channels.under_sub G y)) N sep u
  rw [union_comm B A] at h
  have hu : marg N.joint (A ∪ B) u = marg N.joint (A ∪ B) w :=
    marg_congr _ _ fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj
      (show y ∉ A ∪ B by simp [ya,yb])) _ _
  rw [plugMarg M (mem_union_left _ (mem_singleton_self y)) _ i (by simp)]
  change marg N.joint ({y} ∪ (A ∪ B)) u = marg N.joint (A ∪ B) w * cond N.joint {y} A u
  rw [← hu,← h,cond,mul_div_cancel₀ _ (massPos N _ _)]

theorem row_mass (ac : Acyclic G) (ya : y ∉ A) (yb : y ∉ B)
    (sep : DSep (under G {y}) {y} B A) (M : Net G) (w : Row n) (wy : w y = 0) :
    marg M.joint (A ∪ B) w =
      pm M y 0 (A ∪ B) w * py M y 0 A w + pm M y 1 (A ∪ B) w * (1-py M y 1 A w) := by
  have h0 : Function.update w y 0 = w := by rw [← wy,Function.update_eq_self]
  have h := sum_cond_one (plug M y 1).joint ya w (joint_pos _ _ _)
  rw [Fin.sum_univ_two,h0] at h
  have k := sum_marg_insert M.joint (show y ∉ A ∪ B by simp [ya,yb]) w
  rw [Fin.sum_univ_two,← singleton_union,cell_mass ac ya yb sep,cell_mass ac ya yb sep,h0] at k
  rw [← k]
  unfold py
  rw [eq_sub_of_add_eq' h]

theorem ratio_balance {a b u v r s p q c d : ℝ} (nb : b ≠ 0)
    (h : a = u*p+v*(1-q)) (k : b = r*c+s*(1-d))
    (e : a*r=b*u) (f : a*s=b*v) :
    u*(p-c)=v*(q-d) := by
  apply mul_left_cancel₀ nb
  linarith only [congrArg (· * b) h,congrArg (· * a) k,congrArg (· * c) e,congrArg (· * (1-d)) f]

theorem balance (ac : Acyclic G) (d : Apart {t} {y} A B)
    (sep : DSep (under G {y}) {y} B A)
    {z : Row n} (zy : z y = 0)
    (e : ∀ M : Net G, predicted M t y A B z = predicted M t y A B (nil _))
    (ne : ∃ M : Net G, predicted M t y A B (nil _) ≠ predicted (reset M y) t y A B (nil _))
    (M : Net G) :
    pm M y 0 (A ∪ B) (nil _) * (py M y 0 A (nil _) - py M y 0 A z) =
    pm M y 1 (A ∪ B) (nil _) * (py M y 1 A (nil _) - py M y 1 A z) := by
  have m := row_mass ac (disjoint_singleton_left.mp d.ya) (disjoint_singleton_left.mp d.yb) sep M
  exact ratio_balance (massPos M _ _) (m (nil _) rfl) (m z zy)
    (plug_ratio ac d sep e ne M 0) (plug_ratio ac d sep e ne M 1)

theorem balance_off (ac : Acyclic G) (d : Apart {t} {y} A B)
    (sep : DSep (under G {y}) {y} B A)
    {z : Row n} (zy : z y = 0)
    (e : ∀ M : Net G, predicted M t y A B z = predicted M t y A B (nil _))
    (ne : ∃ M : Net G, predicted M t y A B (nil _) ≠ predicted (reset M y) t y A B (nil _))
    (M : Net G) {w : Row n} (hw : w ∈ off B (nil _)) :
    pm M y 0 (A ∪ B) w * (py M y 0 A (nil _) - py M y 0 A z) =
    pm M y 1 (A ∪ B) w * (py M y 1 A (nil _) - py M y 1 A z) := by
  have eq : ∀ i ∈ {y} ∪ A, w i = 0 :=
    Prob.agree_off hw (disjoint_union_right.mpr ⟨d.yb.symm,d.ab.symm⟩)
  have wy := eq _ (mem_union_left _ (mem_singleton_self y))
  have rel (i : Fin 2) (u : Row n) : py (shiftNet M w) y i A u = py M y i A u := by
    have hi (k) (hk : k ∈ {y} ∪ A) : flip (w k) (u k) = u k := by simp [flip,eq k hk]
    rw [py,py,shiftPlug M w wy,cond,cond,shiftMarg _ _ _ _ u hi,
      shiftMarg _ _ _ _ u (fun k hk => hi k (mem_union_right _ hk))]
  have h := balance ac d sep zy e ne (shiftNet M w)
  simp only [rel,pm,shiftPlug M w wy,shift0] at h
  exact h

theorem stable_value {a b u v r s p q c d : ℝ} (na : a ≠ 0) (nb : b ≠ 0) (nc : p ≠ c)
    (h : a = u*p+v*(1-q)) (k : b = r*p+s*(1-q))
    (e : u*(p-c)=v*(q-d)) (f : r*(p-c)=s*(q-d)) : u*p/a = r*p/b := by
  have eq : u*s=r*v := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr nc)
    linarith only [congrArg (· * s) e,congrArg (· * v) f]
  rw [div_eq_div_iff na nb,h,k]
  linarith only [congrArg (· * (p*(1-q))) eq]

theorem uniform (ac : Acyclic G) (d : Apart {t} {y} A B)
    (sep : DSep (under G {y}) {y} B A)
    {z : Row n} (zy : z y = 0)
    (e : ∀ M : Net G, predicted M t y A B z = predicted M t y A B (nil _))
    (ne : ∃ M : Net G, predicted M t y A B (nil _) ≠ predicted (reset M y) t y A B (nil _))
    (M : Net G) (nc : py M y 0 A (nil _) ≠ py M y 0 A z)
    {w : Row n} (hw : w ∈ off B (nil _)) :
    cond M.joint {y} (A ∪ B) (nil _) = cond M.joint {y} (A ∪ B) w := by
  have ya := disjoint_singleton_left.mp d.ya
  have yb := disjoint_singleton_left.mp d.yb
  have wy : w y = 0 := Prob.agree_off hw d.yb.symm _ (mem_singleton_self _)
  have cell (x : Row n) (hx : x y = 0) :
      marg M.joint ({y} ∪ (A ∪ B)) x = pm M y 0 (A ∪ B) x * py M y 0 A x := by
    have k := cell_mass ac ya yb sep M x 0
    rwa [show Function.update x y 0 = x by rw [← hx,Function.update_eq_self]] at k
  have same (i) : py M y i A w = py M y i A (nil _) :=
    cond_off _ hw d.yb.symm d.ab.symm
  have k := row_mass ac ya yb sep M w wy
  rw [same,same] at k
  rw [cond,cond,cell _ rfl,cell _ wy,same]
  exact stable_value (massPos M _ _) (massPos M _ _) nc (row_mass ac ya yb sep M _ rfl) k
    (balance ac d sep zy e ne M) (balance_off ac d sep zy e ne M hw)

/-- A change of A visible in the outcome law of the cut graph would,
by the common ratio, make the outcome independent of B in G. -/
theorem equalY (ac : Acyclic G) (hr : Binding R t y)
    (sep : DSep (under G {y}) {y} (R 3) (R 2))
    (h2 : ¬DSep G {y} (R 3) (R 2)) (h3 : ¬DSep G {t} {y} (R 2))
    {z : Row n} (zy : z y = 0)
    (e : ∀ M : Net G, predicted M t y (R 2) (R 3) z = predicted M t y (R 2) (R 3) (nil _))
    (N : Net (under G {y})) : cond N.joint {y} (R 2) (nil _) = cond N.joint {y} (R 2) z := by
  by_contra h
  have d := apart_of_binding hr
  rw [hr.treatment,hr.outcome] at d
  have ne := vary ac hr sep h2 h3
  have gen : Generic G (fun M => py M y 0 (R 2) (nil _) ≠ py M y 0 (R 2) z) :=
    fun M L => genDiff (under G {y}) (R 2) y z (plug M y 0) (plug L y 0)
  let K := N.lift (Channels.under_sub G y)
  have witness : py K y 0 (R 2) (nil _) ≠ py K y 0 (R 2) z := by
    have eq : (plug K y 0).joint = N.joint := by
      funext u
      apply prod_congr rfl
      intro i _
      change N.cpt i (Function.update u y 0) (u i) = N.cpt i u (u i)
      apply congrFun
      apply N.local_
      intro j hj
      exact Function.update_of_ne (by simpa using (mem_sdiff.mp hj).2) _ _
    rwa [py,py,eq]
  have all (w) (hw : w ∈ off (R 3) (nil _)) (M : Net G) :
      cond M.joint {y} (R 2 ∪ R 3) (nil _) = cond M.joint {y} (R 2 ∪ R 3) w := by
    by_contra hd
    obtain ⟨L,hL,diff⟩ := meet gen (genDiff G (R 2 ∪ R 3) y w) ⟨K,witness⟩ ⟨M,hd⟩
    exact diff (uniform ac d sep zy e ne L hL hw)
  exact h2 (flat_sep ac d all)

/-- Replace the differing coordinates one at a time, keeping the full
conditioning set at each application of the Markov property. -/
theorem compare_rows (ac : Acyclic G) (ta : t ∉ A) (ya : y ∉ A)
    (M : Net G) (x w : Row n) (ht : w t = x t) (hy : w y = x y)
    (S : Finset (Fin n)) (hs : ∀ i ∈ A, w i ≠ x i → i ∈ S)
    (sep : ∀ i ∈ S, i ∈ A ∧ DSep G {t} {i} (A.erase i ∪ {y})) :
    cond M.joint {t} ({y} ∪ A) w = cond M.joint {t} ({y} ∪ A) x := by
  induction S using Finset.induction_on generalizing w with
  | empty =>
    apply cond_congr
    intro i hi
    simp only [mem_union,mem_singleton] at hi
    rcases hi with rfl|rfl|hi
    · exact ht
    · exact hy
    exact Classical.byContradiction fun h => notMem_empty i (hs i hi h)
  | @insert i S hi ih =>
    obtain ⟨ha,si⟩ := sep i (mem_insert_self _ _)
    have ti := (ne_of_mem_of_not_mem ha ta).symm
    have yi := (ne_of_mem_of_not_mem ha ya).symm
    let u := Function.update w i (x i)
    have sub (j) (hj : j ∈ A) (ne : u j ≠ x j) : j ∈ S := by
      have ji : j ≠ i := by rintro rfl; exact ne (by simp [u])
      exact (mem_insert.mp (hs j hj (by simpa [u,ji] using ne))).resolve_left ji
    refine Eq.trans ?_ (ih u (by simp [u,ti,ht]) (by simp [u,yi,hy]) sub
      (fun j hj => sep j (mem_insert_of_mem hj)))
    have eq : {y} ∪ A = {i} ∪ (A.erase i ∪ {y}) := by
      rw [← union_assoc,show {i} ∪ A.erase i = A by rw [singleton_union,insert_erase ha],union_comm]
    rw [eq,SetTools.markov ac M si,SetTools.markov ac M si]
    apply cond_congr
    intro j hj
    have ji : j ≠ i := by
      rintro rfl
      simp [Ne.symm ti,Ne.symm yi] at hj
    exact (Function.update_of_ne ji _ _).symm

theorem fixed_other (ac : Acyclic G) (hr : Binding R t y)
    (sep : DSep (under G {y}) {y} (R 3) (R 2))
    (h2 : ¬DSep G {y} (R 3) (R 2)) (h3 : ¬DSep G {t} {y} (R 2))
    {z : Row n} (hz : z ∈ off (R 2 ∪ R 3) (nil _)) (zy : z y = 0)
    (he : ∀ M : Net G, predicted M t y (R 2) (R 3) z = predicted M t y (R 2) (R 3) (nil _))
    (st : ∀ i ∈ R 2, z i ≠ 0 → DSep (under G {y}) {t} {i} ((R 2).erase i))
    (M : Net G) (u : Fin 2) :
    cond M.joint {t} ({y} ∪ R 2) (Function.update z y u) =
      cond M.joint {t} ({y} ∪ R 2) (Function.update (nil _) y u) := by
  have d := apart_of_binding hr
  rw [hr.treatment,hr.outcome] at d
  have ta := disjoint_singleton_left.mp d.ta
  have ya := disjoint_singleton_left.mp d.ya
  have ty : t ≠ y := by simpa using d.ty
  have zt := Prob.agree_off hz (disjoint_union_left.mpr ⟨d.ta.symm,d.tb.symm⟩)
    _ (mem_singleton_self _)
  apply compare_rows ac ta ya M _ _ (by simp [ty,zt]) (by simp) ((R 2).filter (fun i => z i ≠ 0))
  · intro i hi ne
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ya),
      Function.update_of_ne (ne_of_mem_of_not_mem hi ya)] at ne
    exact mem_filter.mpr ⟨hi,ne⟩
  intro i hi
  obtain ⟨hin,ne⟩ := mem_filter.mp hi
  have dag := acyclic_subgraph ac (Channels.under_sub G y)
  have sy := distinguish dag ya hin ne (equalY ac hr sep h2 h3 zy he)
  exact ⟨hin,uncutCond (by simp : y ∈ (R 2).erase i ∪ {y})
    (Channels.comp dag sy.symm (st i hin ne).symm).symm⟩

theorem fixed_rows (ac : Acyclic G) (hr : Binding R t y)
    (inc : DSep (under G {y}) {t} {y} (R 2))
    {z : Row n}
    (he : ∀ M : Net G, predicted M t y (R 2) (R 3) z = predicted M t y (R 2) (R 3) (nil _))
    (M : Net G) (u : Fin 2) :
    cond M.joint {t} ({y} ∪ R 2) (Function.update z y u) =
      cond M.joint {t} ({y} ∪ R 2) (Function.update (nil _) y u) := by
  have d := apart_of_binding hr
  rw [hr.treatment,hr.outcome] at d
  let N := plug M y u
  have h (z : Row n) (hz : z y = u) :
      cond M.joint {t} ({y} ∪ R 2) z = cond N.joint {t} ({y} ∪ R 2) z := by
    rw [cond,cond,plugMarg M (by simp) z u hz,plugMarg M (by simp) z u hz]

  have sub := Channels.under_sub G y
  have dag := acyclic_subgraph ac sub
  have eq (w : Row n) : cond N.joint {t} (R 2) (Function.update w y u) =
      predicted N t y (R 2) (R 3) w := by
    rw [coarsen dag d (.inr inc)]
    apply cond_congr
    intro i hi
    exact Function.update_of_ne (ne_of_mem_of_not_mem hi (disjoint_singleton_left.mp
      (disjoint_union_right.mpr ⟨d.ty.symm,d.ya⟩))) _ _
  rw [h _ (by simp),h _ (by simp),SetTools.markov dag N inc,SetTools.markov dag N inc,eq,eq]
  exact he (N.lift sub)

theorem finish_case (ac : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (sink : ∀ i, t ∉ G i)
    (h1 : ¬DSep G {t} (R 3) (R 2 ∪ {y}))
    (h2 : ¬DSep G {y} (R 3) (R 2)) (h3 : ¬DSep G {t} {y} (R 2))
    (stuck : ∀ i : Fin 2, ∀ v ∈ R i.succ.succ, ¬(D i).HoldsSets G (isolateRole R i v)) :
    False := by
  obtain ⟨z,hz,⟨a,ha,za⟩,he⟩ := residual ac hr hv sink h3 (stuck 1)
  have incoming := SplitTest.incoming ac hr hv
  have d := apart_of_binding hr
  rw [hr.treatment,hr.outcome] at d
  have ya := disjoint_singleton_left.mp d.ya
  have yb := disjoint_singleton_left.mp d.yb
  have ta := disjoint_singleton_left.mp d.ta
  have ty : t ≠ y := by simpa using d.ty
  have ay := (ne_of_mem_of_not_mem ha ya)
  have ab := disjoint_left.mp d.ab ha
  have zy : z y = 0 := Prob.agree_off hz (disjoint_union_left.mpr ⟨d.ya.symm,d.yb.symm⟩)
    _ (mem_singleton_self _)
  have rows : ∀ (M : Net G) (u : Fin 2),
      cond M.joint {t} ({y} ∪ R 2) (Function.update z y u) =
      cond M.joint {t} ({y} ∪ R 2) (Function.update (nil _) y u) := by
    rcases incoming with sep|inc
    · exact fixed_other ac hr sep h2 h3 hz zy he (fun i hi di =>
        shared_A_sub ac hr he hi di (Channels.under_sub _ _) (.inl sep))
    exact fixed_rows ac hr inc he
  apply stuck 0 a ha
  apply removeA hr
  · rw [show (R 2).erase a ∪ R 3 = (R 2 ∪ R 3).erase a by
      ext i; by_cases e : i = a <;> simp [e,ab]]
    exact distinguish ac (by simp [ya,yb]) (mem_union_left _ ha) za (forced_outcome ac hr h3 zy rows he)
  rw [show (R 2).erase a ∪ {y} = ({y} ∪ R 2).erase a by
    ext i; by_cases e : i = a <;> simp [e,ay]]
  apply distinguish ac (by simp [ta,ty]) (mem_union_right _ ha) za
  intro M
  have u := rows M 0
  rw [show Function.update z y 0 = z by rw [← zy,Function.update_eq_self],
    show Function.update (nil (Fin n)) y 0 = nil _ from Function.update_eq_self _ _] at u
  exact u.symm


end SinkReduction

theorem necessary : Formula.SetNecessary F H := by
  apply necessary_of_sink_obstruction
  intro n G hg R t y hr hv sink stuck h1 h2 h3
  exact SinkReduction.finish_case hg hr hv sink h1 h2 h3 stuck

end IdTheory.Discovered.Shape63

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape63.F IdTheory.Discovered.Shape63.H :=
  IdTheory.Discovered.Shape63.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape63.F IdTheory.Discovered.Shape63.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape63.necessary

#print axioms IdTheory.Discovered.Shape63.necessary
