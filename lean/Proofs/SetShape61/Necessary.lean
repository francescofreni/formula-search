import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape61

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) (P(t | b, y) P(y | a, b)) / ((sum_{y} P(t | b, y) P(y | a, b)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 3}) (.prob 1 {2, 3})) (.sum {1} (.mul (.prob 0 {1, 3}) (.prob 1 {2, 3})))))))

/-- The criterion: ((({A} ⊥ {Y} | {B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({T} ⊥ {A} | {B, Y} in G) ∧ ({A} ⊥ {B} | {T} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({T} ⊥ {A} | {B, Y} in G) ∧ ({B} ⊥ {Y} | {A, T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ ({Y} ⊥ {T, A, B} | {} in G)). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [2] [1] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.dsep ⟨[], []⟩ [0] [2] [3, 1]) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3])))) (.or (.and (.dsep ⟨[], []⟩ [0] [2] [3, 1]) (.and (.dsep ⟨[], []⟩ [3] [1] [2, 0]) (.dsep ⟨[], [0]⟩ [0] [1] []))) (.dsep ⟨[], []⟩ [1] [0, 2, 3] []))))

/-- When a variable `C` may be removed, from A: ({Y} ⊥ {C} | {A, B} in G); from B: ((({T} ⊥ {C} | {B, Y} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({A} ⊥ {C} | {B, Y} in G) ∧ ({Y} ⊥ {C} | {B, T} in G))). -/
def D : Fin 2 → Crit 5 := ![(.dsep ⟨[], []⟩ [1] [4] [2, 3]), (.or (.and (.dsep ⟨[], []⟩ [0] [4] [3, 1]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.and (.dsep ⟨[], []⟩ [2] [4] [3, 1]) (.dsep ⟨[], []⟩ [1] [4] [3, 0])))]

/-- A step to Σ_{a, b} P(a | t) P(b) P(y | a, b, t): ({T} ⊥ {A} | {B, Y} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [0] [2] [3, 1])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {A, T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({Y} ⊥ {A} | {B, T} in G))). -/
def C_1 : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [3] [2, 0])) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [2] [3] [0]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])))))

/-- Its removals: (({B} ⊥ {C} | {T, A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): ({Y} ⊥ {A} | {B} in G). -/
def W_2 : Crit 4 := (.dsep ⟨[], []⟩ [1] [2] [3])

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

/-- A step to Σ_{a, b} P(a | t) P(b) P(y | a, b): ({T} ⊥ {Y} | {B} in G). -/
def W_3 : Crit 4 := (.dsep ⟨[], []⟩ [0] [1] [3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {} in G) ∧ ({Y} ⊥ {B} | {A} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {} in G) ∧ ({A} ⊥ {B} | {} in G)) ∨ (({Y} ⊥ {B} | {A} in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T]) ∧ ({Y} ⊥ {T} | {A, B} in G) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (({A} ⊥ {T} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {T} in G[bar T; under A]) ∧ ({Y} ⊥ {T} | {A} in G[bar T,A]) ∧ ¬(A ∈ An(B) in G) ∧ ({Y} ⊥ {A} | {B} in G[under A]))). -/
def C_3 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [1] [3] [2]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.dsep ⟨[], [0]⟩ [1] [0] []))) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [1] [0] [3]) (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.dsep ⟨[0], [2]⟩ [1] [2] [0]) (.and (.dsep ⟨[0, 2], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.dsep ⟨[], [2]⟩ [1] [2] [3]))))))))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A} in G))); (({A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)). -/
def D_3 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2]))), (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3]))]

/-- A step to the effect: (¬(T ∈ An(C) in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({Y} ⊥ {A} | {T, C} in G[bar T; under A]) ∧ ({Y} ⊥ {T} | {A, C} in G[bar A,T]) ∧ (({C} ⊥ {T} | {} in G) ∨ ({Y} ⊥ {C} | {} in G[bar T])) ∧ (((¬(A ∈ An(B) in G) ∧ ¬(A ∈ An(C) in G)) ∧ ({B} ⊥ {C} | {} in G) ∧ ({Y} ⊥ {A} | {B, C} in G[under A])) ∨ ((¬(A ∈ An(T) in G) ∧ ¬(A ∈ An(C) in G)) ∧ ({T} ⊥ {C} | {} in G) ∧ ({T} ⊥ {A, C} | {B} in G) ∧ ({Y} ⊥ {B} | {A, T, C} in G) ∧ ({Y} ⊥ {A} | {T, C} in G[under A])))). -/
def W_3_1 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 0 4)) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], [2]⟩ [1] [2] [0, 4]) (.and (.dsep ⟨[2, 0], []⟩ [1] [0] [2, 4]) (.and (.or (.dsep ⟨[], []⟩ [4] [0] []) (.dsep ⟨[0], []⟩ [1] [4] [])) (.or (.and (.and (.not (.anc ⟨[], []⟩ 2 3)) (.not (.anc ⟨[], []⟩ 2 4))) (.and (.dsep ⟨[], []⟩ [3] [4] []) (.dsep ⟨[], [2]⟩ [1] [2] [3, 4]))) (.and (.and (.not (.anc ⟨[], []⟩ 2 0)) (.not (.anc ⟨[], []⟩ 2 4))) (.and (.dsep ⟨[], []⟩ [0] [4] []) (.and (.dsep ⟨[], []⟩ [0] [2, 4] [3]) (.and (.dsep ⟨[], []⟩ [1] [3] [2, 0, 4]) (.dsep ⟨[], [2]⟩ [1] [2] [0, 4])))))))))))

/-- Its criterion: true. -/
def C_3_1 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_3_1 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to the effect: (¬(T ∈ An(C) in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({T} ⊥ {Y} | {A, C} in G[bar T]) ∧ (({C} ⊥ {T} | {} in G) ∨ ({Y} ⊥ {C} | {} in G[bar T])) ∧ ({T} ⊥ {C} | {} in G) ∧ ({T} ⊥ {A, C} | {B} in G) ∧ ({Y} ⊥ {B} | {A, T, C} in G)). -/
def W_3_2 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 0 4)) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], []⟩ [0] [1] [2, 4]) (.and (.or (.dsep ⟨[], []⟩ [4] [0] []) (.dsep ⟨[0], []⟩ [1] [4] [])) (.and (.dsep ⟨[], []⟩ [0] [4] []) (.and (.dsep ⟨[], []⟩ [0] [2, 4] [3]) (.dsep ⟨[], []⟩ [1] [3] [2, 0, 4])))))))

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
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.or (GraphCond.viaWhole W_2 ![[0], [1], [3], []] H_2)
    (GraphCond.viaWhole W_3 ![[0], [1], [2], [3]] H_3)))) D
/- Set-level probability and removal lemmas, adapted from the accepted
   Shape61 sufficiency proof. The Markov step uses SetTools.markov,
   so these lemmas have no DoCalculus hypothesis. -/
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

namespace Probability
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


end

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem markov (M : Model G V) (hg : Acyclic G) {Y Z K : Finset ι}
    (_hyz : Disjoint Y Z) (_hyk : Disjoint Y K) (_hzk : Disjoint Z K)
    (hs : DSep G Y Z K) (z : ∀ i, V i) :
    cond M.joint Y (Z ∪ K) z = cond M.joint Y K z :=
  SetTools.markov hg M hs z

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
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

end
end Probability

section Algebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V)

noncomputable def numerator (T Y A B : Finset ι) (z : ∀ i, V i) : ℝ :=
  cond M.joint T (Y ∪ B) z * cond M.joint Y (A ∪ B) z
noncomputable def ratio (T Y A B : Finset ι) (z : ∀ i, V i) : ℝ :=
  numerator M T Y A B z / ∑ w ∈ off Y z, numerator M T Y A B w
noncomputable def value (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A T z * (cond M.joint B ∅ z * ratio M T Y A B z)

private theorem cond_pos (U K : Finset ι) (z : ∀ i, V i) :
    0 < cond M.joint U K z := div_pos (Probability.joint_pos M _ _) (Probability.joint_pos M _ _)

private theorem off_one (v : ι) (z : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ w ∈ off {v} z, f w = ∑ u : V v, f (Function.update z v u) := by
  simpa only [off_empty, sum_singleton, LawfulSingleton.insert_empty_eq] using
    sum_off_insert (notMem_empty v) z f

private theorem numerator_congr {T Y A B : Finset ι} {z w : ∀ i, V i}
    (h : ∀ i ∈ T ∪ (Y ∪ (A ∪ B)), w i = z i) :
    numerator M T Y A B w = numerator M T Y A B z := by
  unfold numerator
  rw [cond_congr M.joint T (Y ∪ B) (fun i hi => h i (by simp only [mem_union] at hi ⊢; tauto)),
    cond_congr M.joint Y (A ∪ B) (fun i hi => h i (by simp only [mem_union] at hi ⊢; tauto))]

private theorem ratio_congr_off {T A B S : Finset ι} {y : ι}
    (hs : Disjoint S (T ∪ ({y} ∪ (A ∪ B)))) {z w : ∀ i, V i}
    (hw : w ∈ off S z) : ratio M T {y} A B w = ratio M T {y} A B z := by
  have agree := Probability.agree_off hw hs
  unfold ratio
  rw [numerator_congr M agree, off_one, off_one]
  congr 1
  apply sum_congr rfl
  intro u _
  apply numerator_congr
  intro i hi
  by_cases e : i = y
  · subst i; simp
  · simpa only [Function.update_of_ne e] using agree i hi

private theorem norm_bayes {T Y A B K : Finset ι}
    (hyt : Disjoint Y T) (hyk : Disjoint Y K)
    (h : ∀ z, numerator M T Y A B z =
      cond M.joint Y K z * cond M.joint T (Y ∪ K) z) (z : ∀ i, V i) :
    ratio M T Y A B z = cond M.joint Y (T ∪ K) z := by
  unfold ratio
  simp only [h]
  rw [Probability.total_set M.joint hyt hyk z (fun w _ => Probability.joint_pos M _ w)]
  rw [← Probability.chain M.joint T Y K z (Probability.joint_pos M _ _), union_comm T Y,
    Probability.chain M.joint Y T K z (Probability.joint_pos M _ _), mul_div_cancel_left₀ _ (cond_pos M T K z).ne']

variable (hg : Acyclic G)
include hg

private theorem ratio_full {T Y A B : Finset ι}
    (hta : Disjoint T A) (hty : Disjoint T Y) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hs : DSep G T A (B ∪ Y)) (z : ∀ i, V i) :
    ratio M T Y A B z = cond M.joint Y (T ∪ (A ∪ B)) z := by
  apply norm_bayes M hty.symm (disjoint_union_right.mpr ⟨hya,hyb⟩) _ z
  intro w
  have e := Probability.markov M hg hta (disjoint_union_right.mpr ⟨htb,hty⟩)
    (disjoint_union_right.mpr ⟨hab,hya.symm⟩) hs w
  have ec : cond M.joint T (Y ∪ (A ∪ B)) w = cond M.joint T (Y ∪ B) w := by
    simpa only [union_assoc, union_left_comm, union_comm] using e
  unfold numerator
  rw [ec, mul_comm]

private theorem ratio_noA {T Y A B : Finset ι}
    (hty : Disjoint T Y) (hyb : Disjoint Y B) (hya : Disjoint Y A)
    (hab : Disjoint A B) (hs : DSep G Y A B) (z : ∀ i, V i) :
    ratio M T Y A B z = cond M.joint Y (T ∪ B) z := by
  apply norm_bayes M hty.symm hyb _ z
  intro w
  unfold numerator
  rw [Probability.markov M hg hya hyb hab hs, mul_comm]

private theorem ratio_noY {T Y A B : Finset ι}
    (hty : Disjoint T Y) (htb : Disjoint T B) (hyb : Disjoint Y B)
    (hya : Disjoint Y A) (hs : DSep G T Y B) (z : ∀ i, V i) :
    ratio M T Y A B z = cond M.joint Y (A ∪ B) z := by
  have e (w : ∀ i, V i) : numerator M T Y A B w =
      cond M.joint T B w * cond M.joint Y (A ∪ B) w := by
    unfold numerator
    rw [Probability.markov M hg hty htb hyb hs]
  unfold ratio
  simp only [e]
  have he (w) (hw : w ∈ off Y z) : cond M.joint T B w = cond M.joint T B z :=
    cond_congr M.joint T B (Probability.agree_off hw (disjoint_union_right.mpr ⟨hty.symm,hyb⟩))
  simp_rw [Finset.sum_congr rfl (fun w hw => congrArg (fun v => v * cond M.joint Y (A ∪ B) w) (he w hw))]
  rw [← Finset.mul_sum, Probability.normalized M (disjoint_union_right.mpr ⟨hya,hyb⟩),
    mul_one, mul_div_cancel_left₀ _ (cond_pos M T B z).ne']

end Algebra
section RemovalAlgebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (hg : Acyclic G)

include hg

private theorem numerator_drop_A {T Y A B S : Finset ι}
    (hys : Disjoint Y S) (hyab : Disjoint Y (A ∪ B)) (hsab : Disjoint S (A ∪ B))
    (hs : DSep G Y S (A ∪ B)) (z : ∀ i, V i) :
    numerator M T Y (S ∪ A) B z = numerator M T Y A B z := by
  unfold numerator
  rw [union_assoc S A B, Probability.markov M hg hys hyab hsab hs]

private theorem numerator_drop_B1 {T Y A B S : Finset ι}
    (hts : Disjoint T S) (htyb : Disjoint T (Y ∪ B)) (hsyb : Disjoint S (Y ∪ B))
    (hys : Disjoint Y S) (hyab : Disjoint Y (A ∪ B)) (hsab : Disjoint S (A ∪ B))
    (h1 : DSep G T S (B ∪ Y)) (h2 : DSep G Y S (A ∪ B)) (z : ∀ i, V i) :
    numerator M T Y A (S ∪ B) z = numerator M T Y A B z := by
  have et : cond M.joint T (Y ∪ (S ∪ B)) z = cond M.joint T (Y ∪ B) z := by
    simpa only [union_assoc, union_left_comm, union_comm] using
      Probability.markov M hg hts htyb hsyb (by simpa only [union_comm] using h1) z
  have ey : cond M.joint Y (A ∪ (S ∪ B)) z = cond M.joint Y (A ∪ B) z := by
    simpa only [union_assoc, union_left_comm, union_comm] using
      Probability.markov M hg hys hyab hsab h2 z
  simp only [numerator, et, ey]

private theorem numerator_drop_B2 {T Y A B S : Finset ι}
    (hsa : Disjoint S A) (hsby : Disjoint S (B ∪ Y)) (haby : Disjoint A (B ∪ Y))
    (hsy : Disjoint S Y) (hsbt : Disjoint S (B ∪ T)) (hybt : Disjoint Y (B ∪ T))
    (h1 : DSep G A S (B ∪ Y)) (h2 : DSep G Y S (B ∪ T)) (z : ∀ i, V i) :
    numerator M T Y A (S ∪ B) z * cond M.joint S (A ∪ B) z =
      numerator M T Y A B z * cond M.joint S (T ∪ B) z := by
  have e1 : cond M.joint S (Y ∪ (A ∪ B)) z = cond M.joint S (Y ∪ B) z := by
    simpa only [union_assoc, union_left_comm, union_comm] using
      Probability.markov M hg hsa hsby haby h1.symm z
  have e2 : cond M.joint S (T ∪ (Y ∪ B)) z = cond M.joint S (T ∪ B) z := by
    simpa only [union_assoc, union_left_comm, union_comm] using
      Probability.markov M hg hsy hsbt hybt h2.symm z
  have chain_swap (U W K : Finset ι) :
      cond M.joint U K z * cond M.joint W (U ∪ K) z =
      cond M.joint W K z * cond M.joint U (W ∪ K) z := by
    rw [← Probability.chain M.joint W U K z (Probability.joint_pos M _ _),
      union_comm W U, Probability.chain M.joint U W K z (Probability.joint_pos M _ _)]
  have c1 := chain_swap S Y (A ∪ B)
  have c2 := chain_swap S T (Y ∪ B)
  rw [e1] at c1
  rw [e2] at c2
  unfold numerator
  rw [union_left_comm A S B]
  calc
    _ = cond M.joint T (Y ∪ (S ∪ B)) z *
        (cond M.joint S (A ∪ B) z * cond M.joint Y (S ∪ (A ∪ B)) z) := by ring
    _ = cond M.joint T (Y ∪ (S ∪ B)) z *
        (cond M.joint Y (A ∪ B) z * cond M.joint S (Y ∪ B) z) := by rw [c1]
    _ = cond M.joint Y (A ∪ B) z *
        (cond M.joint S (Y ∪ B) z * cond M.joint T (S ∪ (Y ∪ B)) z) := by rw [union_left_comm Y S B]; ring
    _ = _ := by rw [c2]; ring

omit hg

private theorem norm_scale {y : ι} {T A B S : Finset ι}
    (hsy : Disjoint {y} (S ∪ (A ∪ (T ∪ B))))
    (h : ∀ z, numerator M T {y} A (S ∪ B) z * cond M.joint S (A ∪ B) z =
      numerator M T {y} A B z * cond M.joint S (T ∪ B) z) (z : ∀ i, V i) :
    ratio M T {y} A (S ∪ B) z = ratio M T {y} A B z := by
  have e (w : ∀ i, V i) : numerator M T {y} A (S ∪ B) w =
      numerator M T {y} A B w * (cond M.joint S (T ∪ B) w / cond M.joint S (A ∪ B) w) := by
    rw [← mul_div_assoc]
    exact (eq_div_iff (cond_pos M S (A ∪ B) w).ne').mpr (h w)
  have hc (w) (hw : w ∈ off {y} z) :
      cond M.joint S (T ∪ B) w / cond M.joint S (A ∪ B) w =
      cond M.joint S (T ∪ B) z / cond M.joint S (A ∪ B) z := by
    have ha := Probability.agree_off hw hsy
    rw [cond_congr M.joint S (T ∪ B) (fun i hi => ha i (by simp only [mem_union] at hi ⊢; tauto)),
      cond_congr M.joint S (A ∪ B) (fun i hi => ha i (by simp only [mem_union] at hi ⊢; tauto))]
  unfold ratio
  simp only [e]
  have he := sum_congr (s₁ := off {y} z) (s₂ := off {y} z) rfl
    (fun w hw => congrArg (fun u => numerator M T {y} A B w * u) (hc w hw))
  rw [he, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (div_pos (cond_pos M S (T ∪ B) z) (cond_pos M S (A ∪ B) z)).ne'

private theorem drop_weight {S A U B W : Finset ι}
    (hsa : Disjoint S (A ∪ U)) (hsb : Disjoint S (B ∪ W)) (hsab : Disjoint S (A ∪ B))
    (f : (∀ i, V i) → ℝ) (hf : ∀ z w, w ∈ off S z → f w = f z) (x : ∀ i, V i) :
    (∑ z ∈ off ((S ∪ A) ∪ B) x, cond M.joint (S ∪ A) U z * (cond M.joint B W z * f z)) =
      ∑ z ∈ off (A ∪ B) x, cond M.joint A U z * (cond M.joint B W z * f z) := by
  rw [union_assoc S A B, Probability.split_sum hsab]
  apply sum_congr rfl
  intro z _
  have he (w) (hw : w ∈ off S z) :
      cond M.joint (S ∪ A) U w * (cond M.joint B W w * f w) =
      cond M.joint S (A ∪ U) w * (cond M.joint A U z * (cond M.joint B W z * f z)) := by
    rw [Probability.chain M.joint S A U w (Probability.joint_pos M _ _),
      cond_congr M.joint A U (Probability.agree_off hw hsa),
      cond_congr M.joint B W (Probability.agree_off hw hsb), hf z w hw]
    ring
  rw [sum_congr rfl he, ← Finset.sum_mul, Probability.normalized M hsa z, one_mul]
end RemovalAlgebra
section Bound
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (hg : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem eval_value (R : Fin 4 → Finset (Fin n)) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = value M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, SetFormula.eval_div, biUnion_insert, singleton_biUnion,
    biUnion_empty, value, ratio, numerator, off, union_empty, union_comm (R 1) (R 3)]

private theorem regroup_id (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  have hs : ∀ i : Fin 4, (![[0], [1], [2], [3]] : Fin 4 → List (Fin 4)) i = [i] := by decide
  funext i
  simp only [regroup, hs, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty]

private theorem value_drop_A {T A B S : Finset (Fin n)}
    (hsa : Disjoint S (A ∪ T)) (hsb : Disjoint S B)
    (hsy : Disjoint S {y})
    (he : ∀ z, ratio M T {y} (S ∪ A) B z = ratio M T {y} A B z)
    (x : ∀ i, V i) : value M T {y} (S ∪ A) B x = value M T {y} A B x := by
  simp only [value, he]
  exact drop_weight M hsa (by simpa only [union_empty] using hsb)
    (disjoint_union_right.mpr ⟨(disjoint_union_right.mp hsa).1,hsb⟩)
    _ (fun z w hw => ratio_congr_off M (by
      simp only [disjoint_union_right] at hsa ⊢
      exact ⟨hsa.2,hsy,hsa.1,hsb⟩) hw) x

private theorem value_drop_B {T A B S : Finset (Fin n)}
    (hsa : Disjoint S (A ∪ T)) (hsb : Disjoint S B)
    (hsy : Disjoint S {y})
    (he : ∀ z, ratio M T {y} A (S ∪ B) z = ratio M T {y} A B z)
    (x : ∀ i, V i) : value M T {y} A (S ∪ B) x = value M T {y} A B x := by
  unfold value
  simp only [he]
  simp_rw [union_comm A (S ∪ B), union_comm A B, mul_left_comm (cond M.joint A T _)]
  exact drop_weight M (by simpa only [union_empty] using hsb) hsa
    (disjoint_union_right.mpr ⟨hsb,(disjoint_union_right.mp hsa).1⟩)
    _ (fun z w hw => ratio_congr_off M (by
      simp only [disjoint_union_right] at hsa ⊢
      exact ⟨hsa.2,hsy,hsa.1,hsb⟩) hw) x


end Bound
section Finish
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (hg : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

include hg in
private theorem removal (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (hd : (D i).HoldsSets G (isolateRole R i v))
    (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  let P := remove R i v
  have hp : Binding (k := 2) P t y := Probability.binding_remove hR i v
  have hs : ∀ j, Disjoint {v} (P j) := Probability.isolated_disjoint hR hv
  have orig (j : Fin 4) (hj : j ≠ i.succ.succ) : R j = P j := by
    unfold P remove
    rw [Function.update_of_ne hj]
  have restore : R i.succ.succ = {v} ∪ P i.succ.succ := by
    unfold P remove
    rw [Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  rw [eval_value, eval_value, orig 1 (Probability.outcome_ne i), orig 0 (Probability.treatment_ne i)]
  change value M (P 0) (P 1) (R 2) (R 3) x = value M (P 0) (P 1) (P 2) (P 3) x
  rw [hp.outcome]
  have hsa : Disjoint {v} (P 2 ∪ P 0) := disjoint_union_right.mpr ⟨hs 2,hs 0⟩
  have hsy : Disjoint ({v} : Finset (Fin n)) ({y} : Finset (Fin n)) := by simpa only [hp.outcome] using hs 1
  have hyab : Disjoint {y} (P 2 ∪ P 3) := by
    rw [← hp.outcome]
    exact disjoint_union_right.mpr ⟨hp.disjoint 1 2 (by decide),hp.disjoint 1 3 (by decide)⟩
  have hsab : Disjoint {v} (P 2 ∪ P 3) := disjoint_union_right.mpr ⟨hs 2,hs 3⟩
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · change R 2 = {v} ∪ P 2 at restore
    rw [restore, orig 3 (by decide)]
    simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    change DSep G (P 1) {v} (P 2 ∪ P 3) at hd
    rw [hp.outcome] at hd
    apply value_drop_A M hsa (hs 3) hsy _ x
    intro z
    have e := numerator_drop_A M hg (T := P 0) hsy.symm hyab hsab hd
    simp only [ratio,e]
  · change R 3 = {v} ∪ P 3 at restore
    rw [restore, orig 2 (by decide)]
    simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    change (DSep G (P 0) {v} (P 3 ∪ P 1) ∧ DSep G (P 1) {v} (P 2 ∪ P 3)) ∨
      (DSep G (P 2) {v} (P 3 ∪ P 1) ∧ DSep G (P 1) {v} (P 3 ∪ P 0)) at hd
    rw [hp.outcome] at hd
    apply value_drop_B M hsa (hs 3) hsy _ x
    intro z
    rcases hd with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have e := numerator_drop_B1 M hg (T := P 0) (A := P 2) (B := P 3)
        (hs 0).symm
        (disjoint_union_right.mpr ⟨by simpa only [hp.outcome] using hp.disjoint 0 1 (by decide),hp.disjoint 0 3 (by decide)⟩)
        (disjoint_union_right.mpr ⟨hsy,hs 3⟩) hsy.symm hyab hsab h1 h2
      simp only [ratio,e]
    · apply norm_scale M _ _ z
      · rw [← hp.outcome]
        simp only [disjoint_union_right]
        exact ⟨(hs 1).symm,hp.disjoint 1 2 (by decide),hp.disjoint 1 0 (by decide),hp.disjoint 1 3 (by decide)⟩
      · intro w
        exact numerator_drop_B2 M hg (hs 2)
          (disjoint_union_right.mpr ⟨hs 3,hsy⟩)
          (disjoint_union_right.mpr ⟨hp.disjoint 2 3 (by decide),by simpa only [hp.outcome] using hp.disjoint 2 1 (by decide)⟩)
          hsy (disjoint_union_right.mpr ⟨hs 3,hs 0⟩)
          (by rw [← hp.outcome]; exact disjoint_union_right.mpr ⟨hp.disjoint 1 3 (by decide),hp.disjoint 1 0 (by decide)⟩)
          h1 h2 w

end Finish

namespace Aux12


open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) P(y | a, b, t)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.prob 1 {0, 2, 3}))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {A, T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({Y} ⊥ {A} | {B, T} in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [3] [2, 0])) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [2] [3] [0]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])))))

/-- When a variable `C` may be removed, from A: (({B} ⊥ {C} | {T, A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); from B: (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]
/-!
## Necessity for Shape 12

Write V for the union of the treatment and both summed sets.
The proof reduces to a binding in which every remaining variable fails
both removal tests. We will show that A is then empty and B satisfies
the back-door condition.

The global Markov proof, polynomial interpolation, tests with independent
signs and finite-state witnesses are adapted from SetShape06. Here the
weights of assignments of A and B factor as P(A | t) P(B), while the
conditional tested by the outcome uses all of V.
-/

set_option maxHeartbeats 1600000
section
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
    cond P A {t} z * (cond P B ∅ z * cond P {y} (insert t (A ∪ B)) z)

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
    (hd : DSep G B {v} (insert t A) ∨ DSep G {y} {v} (insert t (A ∪ B)))
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) B x = score M.joint t y A B x := by
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]

  have vt : v ∉ ({t} : Finset _) := by simp [ht]
  have vn : v ∉ insert t (A ∪ B) := by simp [ht,ha,hb]
  unfold score
  rw [insert_union, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [const_cond M.joint hb (notMem_empty v), insert_comm t v]
  rcases hd with hd | hd
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {v} (A ∪ {t}) w = cond M.joint {v} (insert t (A ∪ B)) w := by
      simpa [union_comm,union_left_comm,union_assoc] using (globalMarkov hG M hd.symm w).symm
    simp only [chain M A {t} v, he, const_cond M.joint ha vt]
    rw [← tot M {y} (insert t (A ∪ B)) hyv vn z, mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v (insert t (A ∪ B))) w =
        cond M.joint {y} (insert t (A ∪ B)) w := globalMarkov hG M hd w
    simp only [he,const_cond M.joint hyv vn, ← sum_mul]
    rw [sum_cond_added _ _ _ ha vt]

private theorem delB (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G (insert t A) {v} B ∨ DSep G {y} {v} (insert t (A ∪ B)))
    (x : ∀ i, Fin (card i)) :
    score M.joint t y A (insert v B) x = score M.joint t y A B x := by
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]

  have vt : v ∉ ({t} : Finset _) := by simp [ht]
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
    DSep G (R 3) {v} (insert t (R 2 \ {v})) ∨ DSep G {y} {v} (insert t ((R 2 \ {v}) ∪ R 3)) := by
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
  (∀ v ∈ A, ¬ DSep G B {v} (insert t (A \ {v})) ∧ ¬ DSep G {y} {v} (insert t ((A \ {v}) ∪ B))) ∧
  (∀ v ∈ B, ¬ DSep G (insert t A) {v} (B \ {v}) ∧ ¬ DSep G {y} {v} (insert t (A ∪ (B \ {v}))))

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

    (DSep (under G {t}) {t} {y} ∅ ∧ DSep G {y} (R 3) (insert t (R 2))) ∨
    (t ∉ ancestors G (R 3) ∧ DSep (under G {t}) {t} {y} (R 3) ∧ DSep G (R 2) (R 3) {t}) ∨
    (t ∉ ancestors G (R 3) ∧ DSep (under G {t}) {t} {y} (R 3) ∧ DSep G {y} (R 2) (insert t (R 3))) := by
  simp [C, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment, hr.outcome]
end Sets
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
    ∑ w ∈ off (A ∪ B) z, cond P A {t} w * cond P B ∅ w = 1 := by
  classical
  have hpos (H : Finset (Fin n)) : 0 < marg P H z := marg_pos (fun w => (hp w).le) H (hp z)
  induction A using Finset.induction_on with
  | empty =>
    have he (w : ∀ i, Fin (card i)) : cond P ∅ {t} w = 1 := by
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
      sum_cond_added P A {t} hv (by simp [hvt])]
    exact ih (fun h => ha (mem_insert_of_mem h)) hab.2

private theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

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

end Obstacles

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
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
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) {t} z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w y) * M.joint w) (insert t (R 2 ∪ R 3)) z / marg M.joint (insert t (R 2 ∪ R 3)) z))) =
      ∑ w, g (w y) * M.doJoint {t} x w := by
  classical
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have yu : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  have yn : y ∉ (insert t (R 2 ∪ R 3)) := by simp [yu, Ne.symm ty]
  have eq (v : Fin (card y)) :
      (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) {t} z *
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
      rw [cm (R 2) _ (by simp [ya,Ne.symm ty]),cm (R 3) _ (by simp [yb])]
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

private theorem test_transfer (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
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
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) {t} z *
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
  let d : Finset (Fin n) := {t}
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
    (∑ z ∈ off (A ∪ B) x, cond (wide M).joint A {t} z *
      (cond (wide M).joint B ∅ z * f (core ∘ z))) =
    ∑ z ∈ off (A ∪ B) (core ∘ x), cond M.joint A {t} z *
      (cond M.joint B ∅ z * f z) := by
  let r (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n
  let c := (r (A ∪ {t}) / r {t}) * (r (B ∪ ∅) / r ∅) *
    (tagSet (A ∪ B)ᶜ).card
  have wc (z : Scene n m) (U V : Finset (Fin n)) :
      cond (wide M).joint U V z = r (U ∪ V) / r V * cond M.joint U V (core ∘ z) := by
    have e (S : Finset (Fin n)) : marg (wide M).joint S z = r S * marg M.joint S (core ∘ z) := by
      simpa only [mul_one] using wide_marg M S z (fun _ => 1)
    rw [cond,cond,e,e,div_mul_div_comm]
  have expand (g : (Fin n → Fin m) → ℝ) :
      (∑ z ∈ off (A ∪ B) x, cond (wide M).joint A {t} z *
        (cond (wide M).joint B ∅ z * g (core ∘ z))) =
      c * ∑ z ∈ off (A ∪ B) (core ∘ x), cond M.joint A {t} z *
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
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) {t} z *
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
  ∑ z ∈ off (A ∪ B) P.x, cond P.M.joint A {t} z * (cond P.M.joint B ∅ z *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) (insert t (A ∪ B)) z / marg P.M.joint (insert t (A ∪ B)) z))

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
    cond U.M.joint A {t} z * (cond U.M.joint B ∅ z *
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

/- Products of models let us impose each centering condition in a separate
coordinate. Unless some single marked row always gives zero, cancellation
of the product yields the identity for arbitrary tests. -/
private theorem tensor_reduction (hG : Acyclic G) (hr : Binding R t y)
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
private abbrev State (n : ℕ) := Fin n → Fin 4
private theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

private abbrev Tables (n m : ℕ) := Fin n → (Fin n → Fin m) → Fin m → ℝ

private def LocalTables (G : Graph (Fin n)) (P : Tables n m) : Prop :=
  ∀ i w w', (∀ j ∈ G i, w j = w' j) → P i w = P i w'

private noncomputable def law (P : Tables n m) (w : Fin n → Fin m) : ℝ := ∏ i, P i w (w i)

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

private theorem normal_law {P : Tables n m} (hn : Normal G P)
    {x : Vec n m} (hx : 0 < law P x) (S : Finset (Fin n)) :
    0 < marg (law P) S x :=
  marg_pos (fun w => prod_nonneg fun i _ => hn.2.1 i w _) S hx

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

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}

private def scope (G : Graph (Fin n)) (H : Finset (Fin n)) :=
  H.biUnion fun c => insert c (G c)
private theorem in_scope {i : Fin n} : i ∈ scope G H ↔ ∃ c ∈ H, i ∈ insert c (G c) :=
  mem_biUnion
private theorem self_scope : H ⊆ scope G H :=
  fun i hi => in_scope.mpr ⟨i,hi,mem_insert_self _ _⟩

/- After multiplication by P(t), the change of weight from the joint
law to the formula is P(t,A) P(B) / P(V) on the slice with T fixed. -/
private noncomputable def bias (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (t : Fin n) (w : Vec n m) :=
  marg M.joint (insert t A) w * marg M.joint B w / marg M.joint (insert t (A ∪ B)) w

private theorem mass_identity (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (P : Test G) :
    marg P.M.joint {t} P.x * lhsV H A B t P =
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
  rw [← splitM (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w) (A ∪ B) (by simp [ta,tb]),lhsV,mul_sum]
  apply sum_congr rfl
  intro z hz
  let V := insert t (A ∪ B)
  have eq (w : Vec n P.k) (hw : w ∈ agree V z) : bias P.M A B t w = bias P.M A B t z := by
    have e (S : Finset (Fin n)) (s : S ⊆ V) : marg P.M.joint S w = marg P.M.joint S z :=
      marg_congr _ _ fun _ hi => mem_agree.mp hw _ (s hi)
    rw [bias,bias,e _ (insert_subset_insert _ subset_union_left),
      e B (subset_union_right.trans (subset_insert _ _)), e V Subset.rfl]
  have te : marg P.M.joint {t} P.x = marg P.M.joint {t} z :=
    marg_congr _ _ (by simp only [off,mem_filter] at hz; simpa using (hz.2 t (by simp [ta,tb])).symm)
  have norm : marg P.M.joint ∅ z = 1 := by
    rw [marg_empty,← P.M.doJoint_empty z,P.M.sum_doJoint hG]
  rw [marg_eq_agree (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w)]
  rw [sum_congr rfl (fun w hw => congrArg ((P.M.joint w * ∏ i ∈ H, P.K i w) * ·) (eq w hw)),
    ← sum_mul,← marg_eq_agree,te,cond,cond,union_empty,norm,div_one,union_comm A,singleton_union,
    ← mul_assoc,mul_div_cancel₀ _ (positive_margin _ _ _).ne']
  unfold V bias
  ring

private theorem sep_out {X Y Z : Finset (Fin n)}
    (sub : ∀ i j, j ∈ J i → i ∈ U ∧ j ∈ U)
    (u : X ⊆ U) (v : Disjoint Y U) : DSep J X Y Z := by
  refine sep_coloring (· ∈ U) (fun _ h => u h) (fun _ h => disjoint_left.mp v h) ?_
  intro c _ i hi _ j hj _
  have step (i) (hi : i ∈ insert c (J c)) : i ∈ U ↔ c ∈ U := by
    rcases mem_insert.mp hi with rfl|e
    · rfl
    exact iff_of_true (sub _ _ e).2 (sub _ _ e).1
  exact (step _ hi).trans (step _ hj).symm

private theorem bias_congr (hJ : Acyclic J) (M : Model J (fun _ => Fin m))
    (sub : ∀ i j, j ∈ J i → i ∈ U ∧ j ∈ U) (_tu : t ∈ U)
    (ab : Disjoint A B) (tb : t ∉ B)
    {x z : Vec n m} (e : ∀ i ∈ U, x i = z i) : bias M A B t x = bias M A B t z := by
  let L := insert t A
  have part (S : Finset (Fin n)) (w : Vec n m) :
      marg M.joint S w = marg M.joint (S ∩ U) w * marg M.joint (S \ U) w := by
    have ds : DSep J (S ∩ U) (S \ U) ∅ := sep_out sub inter_subset_right
      (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
    have h := globalMarkov hJ M ds w
    have norm : marg M.joint ∅ w = 1 := by rw [marg_empty,← M.doJoint_empty w,M.sum_doJoint hJ]
    rw [cond,cond,union_empty,union_empty,norm,div_one,show S ∩ U ∪ S \ U = S by ext; simp] at h
    exact (div_eq_iff (positive_margin _ _ _).ne').mp h
  have red (w : Vec n m) : bias M A B t w =
      marg M.joint (L ∩ U) w * marg M.joint (B ∩ U) w / marg M.joint ((L ∪ B) ∩ U) w := by
    have ds : DSep J (L \ U) (B \ U) ∅ := by
      apply sep_coloring (· ∈ L \ U) (fun _ h => h)
      · exact fun i hi hh => disjoint_left.mp (disjoint_insert_left.mpr ⟨tb,ab⟩)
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
    rw [← insert_union,part L,part B,part (L ∪ B),(div_eq_iff (positive_margin _ _ _).ne').mp h,
      mul_mul_mul_comm, mul_div_mul_right _ _ (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)).ne']
  have f (S : Finset (Fin n)) : marg M.joint (S ∩ U) x = marg M.joint (S ∩ U) z :=
    marg_congr _ _ fun _ h => e _ (mem_inter.mp h).2
  rw [red,red,f,f,f]

private theorem pos_bias (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (t : Fin n) (x : Vec n m) : 0 < bias M A B t x :=
  div_pos (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)) (positive_margin _ _ _)

/- Pin all variables in the marked families except a, then contrast two
values of a. The two coefficients make the test centered in the row of a. -/
private theorem pinned {M : Model G (fun _ => Fin m)} {x u : Vec n m}
    (hG : Acyclic G) (ha : a ∈ H) (e : ∀ i, i ≠ a → u i = x i) :
    ∃ P : Test G, Center P a ∧
      (∀ (A B : Finset (Fin n)) (t : Fin n), t ∉ A → t ∉ B →
       marg P.M.joint {t} P.x * lhsV H A B t P =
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

private def Weak (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → lhsV H A B t P = 0 ∨
    (t ∉ H ∧ lhsV H A B t P = rhsV H {t} P)

private theorem weak_exists (hG : Acyclic G) (hr : Binding R t y)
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

private theorem weak_t (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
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
  rw [(weak P c).resolve_right (fun h => h.1 ht),mul_zero,ite_eq_right ne,sub_zero] at eq
  exact (mul_pos (marg_pos (fun w => (mul_pos (joint_pos M w) (pos_bias M A B t w)).le) _
    (mul_pos (joint_pos M x) (pos_bias M A B t x))) (M.pos _ _ _)).ne eq

private theorem sink_prop (M : Model J (fun _ => Fin m))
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
private theorem weak_bias (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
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
  rw [hz,mul_zero,ite_eq_left et,eq_comm,sub_eq_zero] at q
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

private theorem flat_sep {X Y : Finset (Fin n)} (ax : a ∈ X)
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

private theorem weak_sep (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (weak : Weak G H A B t a)
    (sub : J.Sub G) (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i) :
    (a ∈ A → DSep J B {a} (insert t (A \ {a}))) ∧
    (a ∈ B → DSep J (insert t A) {a} (B \ {a})) := by
  have d := disjoint_insert_left.mpr ⟨tb,ab⟩
  constructor
  · intro h
    have ne := ne_of_mem_of_not_mem h ta
    have e : insert t (A \ {a}) = insert t A \ {a} := by
      ext i; simp only [mem_insert,mem_sdiff,mem_singleton]; grind
    rw [e]
    apply flat_sep (mem_insert_of_mem h) d
    intro M x u eq
    simpa only [bias,insert_union] using weak_bias hG ta tb ab ha ne weak sub inside sink M eq
  · intro h
    apply flat_sep h d.symm
    intro M x u eq
    rw [union_comm B,mul_comm,mul_comm (marg _ B u),insert_union]
    exact weak_bias hG ta tb ab ha (ne_of_mem_of_not_mem h tb) weak sub inside sink M eq

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

/- These are the nodes that can reach Y without using an arrow out of
V. A tip is a variable in V with an arrow into this set. -/
private def canopy (G : Graph (Fin n)) (V : Finset (Fin n)) (y : Fin n) :=
  ancestors (under G V) {y}

private def Tip (G : Graph (Fin n)) (V : Finset (Fin n)) (y i : Fin n) :=
  i ∈ V ∧ ∃ c ∈ canopy G V y, i ∈ G c

private theorem hidden_top (ny : y ∉ V) (hi : i ∈ canopy G V y) : i ∉ V := by
  intro iv
  have p := (mem_ancestors_singleton_iff _ _ _).mp hi
  exact ny ((reach_from_sink (fun _ e => (mem_sdiff.mp e).2 iv) p) ▸ iv)

private theorem cut_anc (G : Graph (Fin n)) (V : Finset (Fin n)) :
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
private def Clan (G : Graph (Fin n)) (V : Finset (Fin n)) (h i : Fin n) :=
  ∀ P : Fin n → Prop, P h →
    (∀ c ∈ ancestors G V, ∀ p ∈ G c, p ∉ V → (P p ↔ P c)) → P i

private theorem clan_self : Clan G V h h := fun _ h _ => h
private theorem clan_edge (hc : j ∈ ancestors G V) (e : i ∈ G j) (ni : i ∉ V) :
    Clan G V h i ↔ Clan G V h j :=
  ⟨fun l P a b => (b _ hc _ e ni).mp (l P a b),fun l P a b => (b _ hc _ e ni).mpr (l P a b)⟩
private theorem clan_sub (hh : h ∈ ancestors G V) (l : Clan G V h i) :
    i ∈ ancestors G V :=
  l _ hh (fun _ hc _ hp _ => iff_of_true (ancestors_parent_closed _ _ hc hp) hc)

private noncomputable def band (G : Graph (Fin n)) (V : Finset (Fin n)) (h : Fin n) : Finset (Fin n) := by
  classical
  exact (univ : Finset (Fin n)).filter (Clan G V h)

private theorem in_band : i ∈ band G V h ↔ Clan G V h i := by
  classical
  simp [band]

private theorem band_child (hh : h ∈ ancestors G V) (hi : i ∈ band G V h)
    (ni : i ∉ V) : ∃ c ∈ band G V h, i ∈ G c := by
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp (clan_sub hh (in_band.mp hi))
  rcases p.cases_head with rfl|⟨c,e,q⟩
  · exact (ni hv).elim
  have hc := (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,q⟩
  exact ⟨c,in_band.mpr ((clan_edge hc e ni).mp (in_band.mp hi)),e⟩

private theorem build_net (G : Graph (Fin n)) (V H : Finset (Fin n)) (t y : Fin n)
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

private theorem top_net (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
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

private theorem band_net (t : Fin n) (hh : h ∈ ancestors G V) (ht : h ∈ canopy G V y) :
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

private theorem clan_ind (_hh : h ∈ ancestors G V) (P : Fin n → Prop)
    (cl : ∀ c ∈ band G V h, ∀ p ∈ G c, p ∉ V → (P p ↔ P c))
    (hi : i ∈ band G V h) (hj : j ∈ band G V h) : P i ↔ P j := by
  have eq (c) (_hc : i ∈ band G V h) (b : c ∈ band G V h) : P h ↔ P c := by
    refine in_band.mp b (fun k => Clan G V h k → (P h ↔ P k)) (fun _ => Iff.rfl) ?_ (in_band.mp b)
    intro d hd p e np
    have link : Clan G V h p ↔ Clan G V h d := clan_edge hd e np
    exact ⟨fun f l => (f (link.mpr l)).trans (cl _ (in_band.mpr l) _ e np),
      fun f l => (f (link.mp l)).trans (cl _ (in_band.mpr (link.mp l)) _ e np).symm⟩
  exact (eq _ hi hi).symm.trans (eq _ hi hj)

private theorem band_no {X Z : Finset (Fin n)} (hh : h ∈ ancestors G V)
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

/- A component meeting the ancestors of Y reached without crossing V
cannot have both B and the other group (T or A) in its families. Mark
the whole component together with the paths to Y. In the subgraph
retaining its families and cutting the outgoing arrows of the selected
variable, the separation from weak_sep excludes the opposite group. -/
private theorem band_pure (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (hh : h ∈ ancestors G V) (ht : h ∈ canopy G V y) :
    Disjoint (scope G (band G V h)) (R 3) ∨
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
    refine band_no hh ha av (by simp [ne]) (disjoint_insert_right.mpr
      ⟨tb,ab.symm.mono_right sdiff_subset⟩) (disjoint_left.mp ab aa) ?_ keep (d.1 aa)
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
end
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
private noncomputable def restricted (P : State n → ℝ) (X : Finset (Fin n)) (x w : State n) :=
  if ∀ i ∈ X, w i = x i then P w else 0

private noncomputable def probAt (P : State n → ℝ) (X : Finset (Fin n)) (x : State n)
    (S : Finset (Fin n)) (w : State n) :=
  marg (restricted P X x) S w / marg P S w

private theorem event_product (M : Model J (fun _ => Fin 4)) (x z : State n)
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

private theorem event_less (hJ : Acyclic J) (M : Model J (fun _ => Fin 4))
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
private theorem top_moment (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (sj : J.Sub G)
    (M : Model J (fun _ => Fin 4)) (x : State n)
    (X Y : Finset (Fin n)) (cov : X ∪ Y ⊆ scope G (canopy G V y))
    (one : X ⊆ V ∨ Y ⊆ V)
    (hx : X ⊆ insert t (R 2) ∨ (Disjoint X V ∧ DSep J X (R 3) (insert t (R 2))))
    (hy : Y ⊆ R 3 ∨ (Disjoint Y V ∧ DSep J Y (insert t (R 2)) (R 3))) :
    marg (M.doJoint {t} x) (X ∪ Y) x =
      cond M.joint X {t} x * marg M.joint Y x := by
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
  have test : (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) {t} z *
      (cond M.joint (R 3) ∅ z * probAt M.joint (X ∪ Y) x V z)) =
      marg (M.doJoint {t} x) (X ∪ Y) x := by
    subst V
    have k := tensor_reduction hG hr hv N
      (fun a ha => (avoid a (mem_inter.mp ha).1 (mem_inter.mp ha).2).elim) P
    rw [ite_eq_right et] at k
    have eq (f : State n → ℝ) : (fun w => f w * ∏ i ∈ N.H, K i w) =
        restricted f (X ∪ Y) x := funext (pe f)
    change (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) {t} z *
      (cond M.joint (R 3) ∅ z * (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w)
        (insert t (R 2 ∪ R 3)) z / _))) =
        ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w at k
    rw [eq,eq] at k
    exact k.trans (by rw [marg,sum_filter]; apply sum_congr rfl; intro w _; unfold restricted; split_ifs <;> rfl)
  have ac := sub_ac hG sj
  have u : V = insert t (R 2) ∪ R 3 := by rw [ev,insert_union]
  have ex (z) : probAt M.joint X x V z = probAt M.joint X x (insert t (R 2)) z := by
    rw [u,union_comm]; apply event_less ac _ (D := R 3)
    simpa only [← union_comm (insert t (R 2)), ← u] using hx
  have ey (z) : probAt M.joint Y x V z = probAt M.joint Y x (R 3) z := by
    rw [u]; apply event_less ac _ (D := insert t (R 2))
    rwa [← u]
  have norm (z) : marg M.joint ∅ z = 1 := by rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint ac]
  have pair (z) : cond M.joint (R 2) {t} z * (cond M.joint (R 3) ∅ z *
      probAt M.joint (X ∪ Y) x V z) =
      marg (restricted M.joint X x) (R 2 ∪ {t}) z / marg M.joint {t} z *
      marg (restricted M.joint Y x) (R 3) z := by
    rw [event_product _ _ _ _ _ _ one,ex,ey,probAt,probAt,cond,cond,union_empty,norm,div_one,
      union_comm (R 2),singleton_union]
    rw [mul_left_comm (marg M.joint (R 3) z),mul_div_cancel₀ _ (positive_margin _ _ _).ne',← mul_assoc,mul_comm (_ / _) (_ / _),div_mul_div_cancel₀ (positive_margin _ _ _).ne']
  rw [← test,split_sum ab]
  simp only [pair]
  have eq (z : State n) :
      (∑ w ∈ off (R 2) z, marg (restricted M.joint X x) (R 2 ∪ {t}) w /
        marg M.joint {t} w * marg (restricted M.joint Y x) (R 3) w) =
      marg (restricted M.joint X x) {t} z / marg M.joint {t} z * marg (restricted M.joint Y x) (R 3) z := by
    rw [← sum_marg_set (restricted M.joint X x) (show Disjoint (R 2) {t} by simp [ta]) z,
      sum_div,sum_mul]
    apply sum_congr rfl
    intro w hw
    simp only [off,mem_filter] at hw
    rw [marg_congr M.joint {t} (z := w) (z' := z) (by simpa using hw.2 _ ta),
      marg_congr (restricted M.joint Y x) (R 3) (z := w) (z' := z)
        (fun i hi => hw.2 i (disjoint_right.mp ab hi))]
  simp only [eq]
  have ex' : marg (restricted M.joint X x) {t} x = marg M.joint (X ∪ {t}) x := by
    simp only [marg,sum_filter,restricted,forall_mem_union]; apply sum_congr rfl; intro w _
    split_ifs <;> tauto
  have sy : ∑ z ∈ off (R 3) x, marg (restricted M.joint Y x) (R 3) z = marg M.joint Y x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint Y x) (show Disjoint (R 3) ∅ by simp) x
  rw [cond,← ex',← sy,mul_sum]
  apply sum_congr rfl; intro z hz
  simp only [off,mem_filter] at hz
  have zt : ∀ i ∈ ({t} : Finset _), z i = x i := by simpa using hz.2 _ tb
  rw [marg_congr _ _ zt,marg_congr M.joint {t} zt]

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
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

private theorem action_sink (hJ : Acyclic J) (M : Model J (fun _ => Fin 4))
    (sink : ∀ i, t ∉ J i) (nt : t ∉ A) (x : State n) :
    marg (M.doJoint {t} x) A x = marg M.joint A x := by
  apply marg_no_source hJ
  intro h
  obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  exact nt ((reach_from_sink sink p).symm ▸ hj)

private theorem clash (hJ : Acyclic J) (h : ∀ (M : Model J (fun _ => Fin 4)) (x : State n),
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

private theorem tip_scope (hi : Tip G V y i) : i ∈ scope G (canopy G V y) := by
  obtain ⟨_,c,hc,e⟩ := hi
  exact in_scope.mpr ⟨_,hc,mem_insert_of_mem e⟩

private theorem tipB_pre (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (bt : Tip G V y i) (bi : i ∈ R 3) :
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
  have nt := (apart hr).2.2.1
  apply clash (sub_ac hG s) _ (ne_of_mem_of_not_mem bi nt) p' (Relation.ReflTransGen.refl)
  intro M x
  have obs := top_moment hG hr hv ev s M x ∅ {i} (by simp [tip_scope bt])
    (Or.inl (empty_subset _)) (Or.inl (empty_subset _)) (Or.inl (by simpa))
  rw [empty_union,cond,empty_union,div_self (positive_margin _ _ _).ne',one_mul] at obs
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

private theorem top_source (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3))
    (sj : J.Sub G) (sink : ∀ i, t ∉ J i)
    (si : i ∈ scope G (canopy G V y)) (it : i ≠ t)
    (hi : i ∈ R 2 ∨ (i ∉ V ∧ DSep J {i} (R 3) (insert t (R 2))))
    (a : Fin n) (p : Reach J a i) :
    (¬ Reach J a t) ∧
    ∀ j ∈ scope G (canopy G V y), j ≠ t → i ≠ j →
      (j ∈ R 3 ∨ (j ∉ V ∧ DSep J {j} (insert t (R 2)) (R 3))) →
      (i ∈ V ∨ j ∈ V) → ¬ Reach J a j := by
  have ac := sub_ac hG sj
  have hx : ({i} : Finset _) ⊆ insert t (R 2) ∨
      (Disjoint {i} V ∧ DSep J {i} (R 3) (insert t (R 2))) := by
    simpa [it] using hi
  have e (M : Model J (fun _ => Fin 4)) (x : State n) :
      marg M.joint {i} x = cond M.joint {i} {t} x := by
    have q := top_moment hG hr hv ev sj M x {i} ∅ (by simp [si])
      (Or.inr (empty_subset _)) hx (Or.inl (empty_subset _))
    have norm : marg M.joint ∅ x = 1 := by rw [marg_empty,← M.doJoint_empty x,M.sum_doJoint ac]
    rwa [union_empty,action_sink ac M sink (by simp [it.symm]),norm,mul_one] at q
  constructor
  · intro q
    apply clash ac _ it p q
    intro M x
    rw [e,cond,div_mul_cancel₀ _ (positive_margin _ _ _).ne']
  intro j sj' jt ij hj one r
  apply clash ac _ ij p r
  intro M x
  have q := top_moment hG hr hv ev sj M x {i} {j} (union_subset (singleton_subset_iff.mpr si) (singleton_subset_iff.mpr sj'))
    (by simpa using one) hx (by simpa using hj)
  rwa [action_sink ac M sink (by simp [jt.symm,it.symm]),← e] at q

/- Keep the part leading from h to the first member a of V, and make
a the only exit. Paths onwards from a avoiding arrows out of T survive. -/
private theorem isolate_path (hG : Acyclic G) (tv : t ∈ V) (_av : a ∈ V)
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

private theorem anc_piece (hc : i ∈ ancestors G (insert y V)) :
    i ∈ canopy G V y ∨ i ∈ ancestors G V := by
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  rcases mem_insert.mp hv with rfl|hv
  · rcases reach_under_or_through V p with q|⟨u,hu,q,_⟩
    · exact Or.inl ((mem_ancestors_singleton_iff _ _ _).mpr q)
    exact Or.inr ((mem_ancestors_iff_reaches _ _ _).mpr ⟨u,hu,q⟩)
  exact Or.inr ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,hv,p⟩)

private def Zone (G : Graph (Fin n)) (V : Finset (Fin n)) (y i : Fin n) :=
  i ∈ canopy G V y ∨
    ∃ h ∈ canopy G V y, h ∈ ancestors G V ∧ i ∈ band G V h

private theorem zone_edge (hc : j ∈ ancestors G (insert y V)) (e : i ∈ G j)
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
private theorem zone_cover (ny : y ∉ V) (ha : a ∈ V)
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

private theorem red_y (hr : Binding R t y) (red : Reduced G t y (R 2) (R 3))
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

private theorem sink_block {X : Finset (Fin n)}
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

private theorem terminal_tip (hG : Acyclic G) (hr : Binding R t y)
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
    have e : insert t (R 2 ∪ R 3) \ insert a (R 3) = insert t (R 2 \ {a}) := by
      ext i; simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
      have d : i ∈ R 2 → i ∉ R 3 := fun q => disjoint_left.mp ab q
      grind
    rw [← e]
    exact no _ (subset_union_right.trans (subset_insert _ _))
      (pure.resolve_right (fun d => disjoint_left.mp d aa (mem_insert_of_mem h2)))
  apply (red.2 a h3).1
  have e : insert t (R 2 ∪ R 3) \ insert a (insert t (R 2)) = R 3 \ {a} := by
    ext i; simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
    have d : i ∈ R 2 → i ∉ R 3 := fun q => disjoint_left.mp ab q
    grind
  rw [← e]
  exact no _ (insert_subset_insert _ subset_union_left)
    (pure.resolve_left (fun d => disjoint_left.mp d aa h3))

private def Leads (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (A : Finset (Fin n)) (i : Fin n) :=
  ∃ v ∈ A, Tip G V y v ∧ Reach (under G {t}) i v

private def Other (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (B : Finset (Fin n)) (i : Fin n) :=
  Reach (under G {t}) i t ∨ Leads G V t y B i

/- In a reduced binding, a latest descendant in V is either T or has
an arrow into the ancestors of Y reached without crossing V. -/
private theorem routes (hG : Acyclic G) (hr : Binding R t y)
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
private def PaintOK (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (A B : Finset (Fin n)) :=
  (∀ i, Leads G V t y A i → ¬ Other G V t y B i) ∧
  (∀ h ∈ canopy G V y, ∀ i ∈ V, Reach (under G V) h i →
    (i ∈ insert t A → ¬ Other G V t y B i) ∧
    (i ∈ B → ¬ Leads G V t y A i))

private theorem lead_edge (hG : Acyclic G) (hr : Binding R t y)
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

private theorem band_paint (hG : Acyclic G) (hr : Binding R t y)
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
  · have ia := (mem_union.mp ((mem_insert.mp iv').resolve_left nt)).resolve_right (disjoint_left.mp d si)
    have ka : k ∈ insert t (R 2) := mem_insert.mpr ((mem_insert.mp kv).imp_right
      (fun h => (mem_union.mp h).resolve_right (disjoint_left.mp d (self_scope kb))))
    exact iff_of_true ((routes hG hr hv red ev (clan_sub hh (in_band.mp kb))).resolve_right (ca ka)) ia
  have nk := disjoint_left.mp d (self_scope kb)
  have bk := (mem_union.mp ((mem_insert.mp kv).resolve_left (fun e => nk (mem_insert.mpr
    (Or.inl e))))).resolve_left (fun e => nk (mem_insert_of_mem e))
  exact iff_of_false (cb bk) (fun e => disjoint_left.mp d si (mem_insert_of_mem e))

private theorem painted (hG : Acyclic G) (hr : Binding R t y)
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

private theorem paint_ok (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) :
    PaintOK G V t y (R 2) (R 3) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have tv : t ∈ V := by simp [ev]
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  have pair := disjoint_insert_left.mpr ⟨tb,ab⟩
  constructor
  · rintro i ⟨v,va,tip,q⟩
    have r := top_source hG hr hv ev (sub_under G {t}) (by intro i; simp [under])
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
  have right : R 3 ⊆ V := by rw [ev]; exact subset_union_right.trans (subset_insert _ _)
  constructor
  · intro ia
    have r := top_source hG hr hv ev s sink (self_scope hh) ht
      (Or.inr ⟨nh,sep _ _ right (disjoint_left.mp pair ia) ia⟩) h .refl
    rintro (it|⟨j,jb,tj,pj⟩)
    · exact r.1 (q.trans (lift _ it))
    exact r.2 j (tip_scope tj) (ne_of_mem_of_not_mem jb tb)
      (ne_of_mem_of_not_mem tj.1 nh).symm (Or.inl jb) (Or.inr tj.1) (q.trans (lift _ pj))
  rintro ib ⟨j,ja,tj,pj⟩
  have r := top_source hG hr hv ev s sink (tip_scope tj) (ne_of_mem_of_not_mem ja ta)
    (Or.inl ja) h (q.trans (lift _ pj))
  exact r.2 h (self_scope hh) ht (ne_of_mem_of_not_mem tj.1 nh)
    (Or.inr ⟨nh,sep _ _ left (disjoint_right.mp pair ib) ib⟩) (Or.inl tj.1) .refl

/- The classification is constant across each ancestral family off T.
It separates every remaining A variable from B given T and the rest
of A, contradicting the failure of its first removal test. -/
private theorem no_A (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3)) (ok : PaintOK G V t y (R 2) (R 3)) :
    R 2 = ∅ := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro a ha
  apply (red.1 a ha).1
  have tV : t ∈ V := by simp [ev]
  have aV : a ∈ V := by simp [ev,ha]
  apply sep_coloring (fun i => ¬ Leads G V t y (R 2) i)
  · intro i hi
    have iv : i ∈ V := by simp [ev,hi]
    exact fun h => disjoint_right.mp ab hi ((painted hG hr hv red ev ok iv
      (ne_of_mem_of_not_mem hi tb)).mp h)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact not_not.mpr ((painted hG hr hv red ev ok aV (ne_of_mem_of_not_mem ha ta)).mpr ha)
  have eq : R 3 ∪ {a} ∪ insert t (R 2 \ {a}) = V := by
    rw [ev]; ext i
    have h : i = a → i ∈ R 2 := by rintro rfl; exact ha
    simp only [mem_union,mem_insert,mem_sdiff,mem_singleton]; tauto
  rw [eq]
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ insert t (R 2 \ {a})) :
      Leads G V t y (R 2) k ↔ Leads G V t y (R 2) c := by
    rcases mem_insert.mp hk with rfl|g
    · rfl
    exact lead_edge hG hr hv red ev ok hc g (fun e => nk (mem_insert.mpr (Or.inl e)))
  exact not_congr ((aux i hi ni).trans (aux j hj nj).symm)

private theorem backdoor (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (ok : PaintOK G V t y (R 2) (R 3))
    (empty : R 2 = ∅) :
    DSep (under G {t}) {t} {y} (R 3) := by
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  have v : V = insert t (R 3) := by rw [ev,empty,empty_union]
  have tv : t ∈ V := by simp [v]
  have nt : ¬ Zone G V y t := by
    rintro (ht|⟨h,ht,ah,b⟩)
    · exact hidden_top ny ht tv
    have d := (band_pure hG hr hv ev ah ht).resolve_right (fun e =>
      disjoint_left.mp e (self_scope b) (mem_insert_self _ _))
    rw [← cut_anc] at ah
    obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ah
    have bk : k ∈ band G V h := by
      have aux (i) (q : Reach (under G V) i k) : Clan G V h i ↔ Clan G V h k := by
        induction q using Relation.ReflTransGen.head_induction_on with
        | refl => rfl
        | head e r ih =>
          exact (clan_edge ((mem_ancestors_iff_reaches _ _ _).mpr ⟨k,hk,reach_mono (sub_under _ _) r⟩)
            (mem_sdiff.mp e).1 (mem_sdiff.mp e).2).trans ih
      exact in_band.mpr ((aux _ p).mp clan_self)
    have eq : k = t := (mem_insert.mp (v ▸ hk : k ∈ insert t (R 3))).resolve_right
      (disjoint_left.mp d (self_scope bk))
    subst k
    exact (ok.2 _ ht _ tv p).1 (mem_insert_self _ _) (Or.inl .refl)
  apply DSep.symm
  apply sep_coloring (fun i => Zone G V y i)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))
  · simpa using nt
  intro c hc i hi ni j hj nj
  have e : {y} ∪ {t} ∪ R 3 = insert y V := by rw [union_assoc,singleton_union,singleton_union,v]
  rw [e] at hc
  obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  have gc := (mem_ancestors_iff_reaches _ _ _).mpr ⟨_,hk,reach_mono (sub_under _ _) p⟩
  have aux (i) (hi : i ∈ insert c (under G {t} c)) (ni : i ∉ R 3) :
      Zone G V y i ↔ Zone G V y c := by
    rcases mem_insert.mp hi with rfl|g
    · rfl
    exact zone_edge gc (mem_sdiff.mp g).1 (by rw [v]; simp [ni,show i ≠ t by simpa using (mem_sdiff.mp g).2])
  exact (aux _ hi ni).trans (aux _ hj nj).symm

private theorem reduced_case (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) : C.HoldsSets G R := by
  let V := insert t (R 2 ∪ R 3)
  have ev : V = insert t (R 2 ∪ R 3) := rfl
  have ok := paint_ok hG hr hv ev
  have empty := no_A hG hr hv red ev ok
  apply (criterion_iff _ hr).mpr
  refine Or.inr (Or.inl ⟨?_,backdoor hG hr hv ev ok empty,?_⟩)
  · intro h
    obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    have iv : i ∈ V := by simp [ev,hi]
    rcases routes hG hr hv red ev (seed_mem_ancestors G V iv) with
      ⟨v,hv',_⟩|q|⟨v,bv,tip,r⟩
    · simp [empty] at hv'
    · obtain ⟨rank,h⟩ := hG
      exact (not_lt_of_ge (reach_rank h (reach_mono (sub_under _ _) q)))
        (reach_rank_strict h p (ne_of_mem_of_not_mem hi (apart hr).2.2.1).symm)
    exact tipB_pre hG hr hv ev tip bv (p.trans (reach_mono (sub_under _ _) r))
  rw [empty]
  exact sep_coloring (fun _ => False) (by simp) (by simp) (by simp)

theorem necessary : Formula.SetNecessary F (C.pruned D) := by
  intro n G hG R t y hr hv
  exact reduce_necessary hG (fun _ h v r => reduced_case hG h v r) hr hv

end



end Aux12

namespace Aux13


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
    cond P A ∅ z * (cond P B ∅ z * cond P {y} (insert t (A ∪ B)) z)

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

private theorem delB (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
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

private theorem dropB_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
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

end Sets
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

private theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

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

end Obstacles

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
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

private theorem test_transfer (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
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
  ∑ z ∈ off (A ∪ B) P.x, cond P.M.joint A ∅ z * (cond P.M.joint B ∅ z *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) (insert t (A ∪ B)) z / marg P.M.joint (insert t (A ∪ B)) z))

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

/- Products of models let us impose each centering condition in a separate
coordinate. Unless some single marked row always gives zero, cancellation
of the product yields the identity for arbitrary tests. -/
private theorem tensor_reduction (hG : Acyclic G) (hr : Binding R t y)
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
private abbrev State (n : ℕ) := Fin n → Fin 4
private theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

private abbrev Tables (n m : ℕ) := Fin n → (Fin n → Fin m) → Fin m → ℝ

private def LocalTables (G : Graph (Fin n)) (P : Tables n m) : Prop :=
  ∀ i w w', (∀ j ∈ G i, w j = w' j) → P i w = P i w'

private noncomputable def law (P : Tables n m) (w : Fin n → Fin m) : ℝ := ∏ i, P i w (w i)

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

private theorem normal_law {P : Tables n m} (hn : Normal G P)
    {x : Vec n m} (hx : 0 < law P x) (S : Finset (Fin n)) :
    0 < marg (law P) S x :=
  marg_pos (fun w => prod_nonneg fun i _ => hn.2.1 i w _) S hx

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

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}

private def scope (G : Graph (Fin n)) (H : Finset (Fin n)) :=
  H.biUnion fun c => insert c (G c)
private theorem in_scope {i : Fin n} : i ∈ scope G H ↔ ∃ c ∈ H, i ∈ insert c (G c) :=
  mem_biUnion
private theorem self_scope : H ⊆ scope G H :=
  fun i hi => in_scope.mpr ⟨i,hi,mem_insert_self _ _⟩


/- On a fixed treatment slice the density ratio is P(A) P(B) / P(T,A,B). -/
private noncomputable def bias (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (t : Fin n) (w : Vec n m) :=
  marg M.joint A w * marg M.joint B w / marg M.joint (insert t (A ∪ B)) w

private theorem mass_identity (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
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

private theorem sep_out {X Y Z : Finset (Fin n)}
    (sub : ∀ i j, j ∈ J i → i ∈ U ∧ j ∈ U)
    (u : X ⊆ U) (v : Disjoint Y U) : DSep J X Y Z := by
  refine sep_coloring (· ∈ U) (fun _ h => u h) (fun _ h => disjoint_left.mp v h) ?_
  intro c _ i hi _ j hj _
  have step (i) (hi : i ∈ insert c (J c)) : i ∈ U ↔ c ∈ U := by
    rcases mem_insert.mp hi with rfl|e
    · rfl
    exact iff_of_true (sub _ _ e).2 (sub _ _ e).1
  exact (step _ hi).trans (step _ hj).symm

private theorem bias_congr (hJ : Acyclic J) (M : Model J (fun _ => Fin m))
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

private theorem pos_bias (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (t : Fin n) (x : Vec n m) : 0 < bias M A B t x :=
  div_pos (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)) (positive_margin _ _ _)

/- Pin all variables in the marked families except a, then contrast two
values of a. The two coefficients make the test centered in the row of a. -/
private theorem pinned {M : Model G (fun _ => Fin m)} {x u : Vec n m}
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

private def Weak (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → lhsV H A B t P = 0 ∨
    (t ∉ H ∧ lhsV H A B t P = rhsV H {t} P)

private theorem weak_exists (hG : Acyclic G) (hr : Binding R t y)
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

private theorem weak_t (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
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

private theorem sink_prop (M : Model J (fun _ => Fin m))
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
private theorem weak_bias (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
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

private theorem flat_sep {X Y : Finset (Fin n)} (ax : a ∈ X)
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


private theorem flat_block (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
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

private theorem weak_sep (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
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
private def canopy (G : Graph (Fin n)) (V : Finset (Fin n)) (y : Fin n) :=
  ancestors (under G V) {y}

private def Tip (G : Graph (Fin n)) (V : Finset (Fin n)) (y i : Fin n) :=
  i ∈ V ∧ ∃ c ∈ canopy G V y, i ∈ G c

private theorem hidden_top (ny : y ∉ V) (hi : i ∈ canopy G V y) : i ∉ V := by
  intro iv
  have p := (mem_ancestors_singleton_iff _ _ _).mp hi
  exact ny ((reach_from_sink (fun _ e => (mem_sdiff.mp e).2 iv) p) ▸ iv)

private theorem cut_anc (G : Graph (Fin n)) (V : Finset (Fin n)) :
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
private def Clan (G : Graph (Fin n)) (V : Finset (Fin n)) (h i : Fin n) :=
  ∀ P : Fin n → Prop, P h →
    (∀ c ∈ ancestors G V, ∀ p ∈ G c, p ∉ V → (P p ↔ P c)) → P i

private theorem clan_self : Clan G V h h := fun _ h _ => h
private theorem clan_edge (hc : j ∈ ancestors G V) (e : i ∈ G j) (ni : i ∉ V) :
    Clan G V h i ↔ Clan G V h j :=
  ⟨fun l P a b => (b _ hc _ e ni).mp (l P a b),fun l P a b => (b _ hc _ e ni).mpr (l P a b)⟩
private theorem clan_sub (hh : h ∈ ancestors G V) (l : Clan G V h i) :
    i ∈ ancestors G V :=
  l _ hh (fun _ hc _ hp _ => iff_of_true (ancestors_parent_closed _ _ hc hp) hc)

private noncomputable def band (G : Graph (Fin n)) (V : Finset (Fin n)) (h : Fin n) : Finset (Fin n) := by
  classical
  exact (univ : Finset (Fin n)).filter (Clan G V h)

private theorem in_band : i ∈ band G V h ↔ Clan G V h i := by
  classical
  simp [band]

private theorem band_child (hh : h ∈ ancestors G V) (hi : i ∈ band G V h)
    (ni : i ∉ V) : ∃ c ∈ band G V h, i ∈ G c := by
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp (clan_sub hh (in_band.mp hi))
  rcases p.cases_head with rfl|⟨c,e,q⟩
  · exact (ni hv).elim
  have hc := (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,q⟩
  exact ⟨c,in_band.mpr ((clan_edge hc e ni).mp (in_band.mp hi)),e⟩

private theorem build_net (G : Graph (Fin n)) (V H : Finset (Fin n)) (t y : Fin n)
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

private theorem top_net (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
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

private theorem band_net (t : Fin n) (hh : h ∈ ancestors G V) (ht : h ∈ canopy G V y) :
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

private theorem clan_ind (_hh : h ∈ ancestors G V) (P : Fin n → Prop)
    (cl : ∀ c ∈ band G V h, ∀ p ∈ G c, p ∉ V → (P p ↔ P c))
    (hi : i ∈ band G V h) (hj : j ∈ band G V h) : P i ↔ P j := by
  have eq (c) (_hc : i ∈ band G V h) (b : c ∈ band G V h) : P h ↔ P c := by
    refine in_band.mp b (fun k => Clan G V h k → (P h ↔ P k)) (fun _ => Iff.rfl) ?_ (in_band.mp b)
    intro d hd p e np
    have link : Clan G V h p ↔ Clan G V h d := clan_edge hd e np
    exact ⟨fun f l => (f (link.mpr l)).trans (cl _ (in_band.mpr l) _ e np),
      fun f l => (f (link.mp l)).trans (cl _ (in_band.mpr (link.mp l)) _ e np).symm⟩
  exact (eq _ hi hi).symm.trans (eq _ hi hj)

private theorem band_no {X Z : Finset (Fin n)} (hh : h ∈ ancestors G V)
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
private theorem band_pure (hG : Acyclic G) (hr : Binding R t y)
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
end
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
private noncomputable def restricted (P : State n → ℝ) (X : Finset (Fin n)) (x w : State n) :=
  if ∀ i ∈ X, w i = x i then P w else 0

private noncomputable def probAt (P : State n → ℝ) (X : Finset (Fin n)) (x : State n)
    (S : Finset (Fin n)) (w : State n) :=
  marg (restricted P X x) S w / marg P S w

private theorem event_product (M : Model J (fun _ => Fin 4)) (x z : State n)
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

private theorem event_less (hJ : Acyclic J) (M : Model J (fun _ => Fin 4))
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
private theorem top_moment (hG : Acyclic G) (hr : Binding R t y)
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

private theorem action_sink (hJ : Acyclic J) (M : Model J (fun _ => Fin 4))
    (sink : ∀ i, t ∉ J i) (nt : t ∉ A) (x : State n) :
    marg (M.doJoint {t} x) A x = marg M.joint A x := by
  apply marg_no_source hJ
  intro h
  obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  exact nt ((reach_from_sink sink p).symm ▸ hj)

private theorem clash (hJ : Acyclic J) (h : ∀ (M : Model J (fun _ => Fin 4)) (x : State n),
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

private theorem tip_scope (hi : Tip G V y i) : i ∈ scope G (canopy G V y) := by
  obtain ⟨_,c,hc,e⟩ := hi
  exact in_scope.mpr ⟨_,hc,mem_insert_of_mem e⟩

private theorem tip_pre (hG : Acyclic G) (hr : Binding R t y)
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


private theorem into_root (root : G t = ∅) (p : Reach G i t) : i = t := by
  rcases p.cases_tail with rfl|⟨j,_,e⟩
  · rfl
  simp [root] at e

private theorem top_source (hG : Acyclic G) (hr : Binding R t y)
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
private theorem isolate_path (hG : Acyclic G) (tv : t ∈ V) (_av : a ∈ V)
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

private theorem anc_piece (hc : i ∈ ancestors G (insert y V)) :
    i ∈ canopy G V y ∨ i ∈ ancestors G V := by
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  rcases mem_insert.mp hv with rfl|hv
  · rcases reach_under_or_through V p with q|⟨u,hu,q,_⟩
    · exact Or.inl ((mem_ancestors_singleton_iff _ _ _).mpr q)
    exact Or.inr ((mem_ancestors_iff_reaches _ _ _).mpr ⟨u,hu,q⟩)
  exact Or.inr ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,hv,p⟩)

private def Zone (G : Graph (Fin n)) (V : Finset (Fin n)) (y i : Fin n) :=
  i ∈ canopy G V y ∨
    ∃ h ∈ canopy G V y, h ∈ ancestors G V ∧ i ∈ band G V h

private theorem zone_edge (hc : j ∈ ancestors G (insert y V)) (e : i ∈ G j)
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
private theorem zone_cover (ny : y ∉ V) (ha : a ∈ V)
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

private theorem red_y (hr : Binding R t y) (red : Reduced G t y (R 2) (R 3))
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

private theorem sink_block {X : Finset (Fin n)}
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

private theorem terminal_tip (hG : Acyclic G) (hr : Binding R t y)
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

private def Leads (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (A : Finset (Fin n)) (i : Fin n) :=
  ∃ v ∈ A, Tip G V y v ∧ Reach (under G {t}) i v

private def Other (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (B : Finset (Fin n)) (i : Fin n) :=
  Reach (under G {t}) i t ∨ Leads G V t y B i

/- In a reduced binding, a latest descendant in V is either T or has
an arrow into the ancestors of Y reached without crossing V. -/
private theorem routes (hG : Acyclic G) (hr : Binding R t y)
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
private def PaintOK (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (A B : Finset (Fin n)) :=
  (∀ i, Leads G V t y A i → ¬ Other G V t y B i) ∧
  (∀ h ∈ canopy G V y, ∀ i ∈ V, Reach (under G V) h i →
    (i ∈ insert t A → ¬ Other G V t y B i) ∧
    (i ∈ B → ¬ Leads G V t y A i))

private theorem lead_edge (hG : Acyclic G) (hr : Binding R t y)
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

private theorem band_paint (hG : Acyclic G) (hr : Binding R t y)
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

private theorem painted (hG : Acyclic G) (hr : Binding R t y)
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

private theorem paint_ok (hG : Acyclic G) (hr : Binding R t y)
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


private theorem pre (hG : Acyclic G) (hr : Binding R t y)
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

private theorem pre_edge (hG : Acyclic G) (pre : t ∉ ancestors G U)
    (hc : i ∈ ancestors G (insert t U)) (e : j ∈ G i) : j ≠ t := by
  rintro rfl
  obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  rcases mem_insert.mp hk with rfl|hk
  · obtain ⟨r,d⟩ := hG
    exact (not_lt_of_ge (reach_rank d p)) (d _ _ e)
  exact pre ((mem_ancestors_iff_reaches _ _ _).mpr ⟨k,hk,p.head e⟩)

/- With a root treatment, the classification separates A from the
treatment and B in the ancestral graph. -/
private theorem no_A (hG : Acyclic G) (hr : Binding R t y)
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

private theorem backdoor (hG : Acyclic G) (hr : Binding R t y)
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

private theorem avoid_sub {S : Finset (Fin n)} (np : t ∉ ancestors G U)
    (sub : S ⊆ U) : t ∉ ancestors G S := by
  intro h
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  exact np ((mem_ancestors_iff_reaches _ _ _).mpr ⟨v,sub hv,p⟩)

private theorem root_sep (hG : Acyclic G) (root : G t = ∅)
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
private theorem forget_root (hG : Acyclic G) (root : G t = ∅)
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

private theorem decompose (ds : DSep G (insert t B) {a} A)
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

private theorem root_empty (hG : Acyclic G) (root : G t = ∅)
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

private theorem cut_sub (G : Graph (Fin n)) (t : Fin n) : (bar G {t}).Sub G := by
  intro i
  unfold bar
  split
  · exact empty_subset _
  exact Subset.rfl

private theorem transfer_drop (hG : Acyclic G) (ty : t ≠ y) (ay : a ≠ y)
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

private theorem dropA2_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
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

private theorem dropB2_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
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

private theorem cut_drop (hG : Acyclic G) (hr : Binding R t y)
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
private theorem reduce_valid (hG : Acyclic G) (P : (Fin 4 → Finset (Fin n)) → Prop)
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

private theorem cut_pruned (hG : Acyclic G) (hr : Binding R t y)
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

private theorem regroup_id (R : Fin 4 → Finset (Fin n)) :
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


end Aux13

namespace Aux12
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V)
noncomputable def average (Y A U B W : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A U z *
    (cond M.joint B W z * cond M.joint Y ((A ∪ U) ∪ (B ∪ W)) z)


theorem eval_average (R : Fin 4 → Finset ι) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = average M (R 1) (R 2) (R 0) (R 3) ∅ x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, biUnion_empty,
    average, off, union_empty, union_comm (R 2) (R 0), union_assoc]
end
end Aux12

namespace Aux13
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V)
noncomputable def average (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A ∅ z *
    (cond M.joint B ∅ z * cond M.joint Y (T ∪ (A ∪ B)) z)


theorem eval_average (R : Fin 4 → Finset ι) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = average M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, biUnion_empty,
    average, off]
end
end Aux13

namespace Aux11
/-- The formula reached by W_3. -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.prob 1 {2, 3}))))
end Aux11

section Transformations
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (hg : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
include hg in
private theorem to12 (hR : Binding (k := 2) R t y) (hw : W_1.HoldsSets G R)
    (x : ∀ i, V i) : (F.bindSets R).eval M.joint x = (Aux12.F.bindSets R).eval M.joint x := by
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  rw [eval_value, Aux12.eval_average]
  unfold value Aux12.average
  apply sum_congr rfl
  intro z _
  rw [ratio_full M hg (hR.disjoint 0 2 (by decide)) (hR.disjoint 0 1 (by decide))
    (hR.disjoint 0 3 (by decide)) (hR.disjoint 1 2 (by decide))
    (hR.disjoint 1 3 (by decide)) (hR.disjoint 2 3 (by decide)) hw]
  simp only [union_empty, empty_union, union_assoc, union_left_comm, union_comm]

include hg in
private theorem reduce_B (hR : Binding (k := 2) R t y)
    (hw : DSep G (R 1) (R 2) (R 3)) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x =
      ∑ z ∈ off (R 3) x, cond M.joint (R 3) ∅ z * cond M.joint (R 1) (R 0 ∪ R 3) z := by
  rw [eval_value]
  have he (z) := ratio_noA M hg (hR.disjoint 0 1 (by decide))
    (hR.disjoint 1 3 (by decide)) (hR.disjoint 1 2 (by decide))
    (hR.disjoint 2 3 (by decide)) hw z
  simp only [value, he]
  have hd := drop_weight M (S := R 2) (A := ∅) (U := R 0) (B := R 3) (W := ∅)
    (by simpa only [empty_union] using hR.disjoint 2 0 (by decide))
    (by simpa only [union_empty] using hR.disjoint 2 3 (by decide))
    (by simpa only [empty_union] using hR.disjoint 2 3 (by decide))
    (fun z => cond M.joint (R 1) (R 0 ∪ R 3) z)
    (fun z w hw => cond_congr _ _ _ (Probability.agree_off hw (by
      simp only [disjoint_union_right]
      exact ⟨hR.disjoint 2 1 (by decide),hR.disjoint 2 0 (by decide),hR.disjoint 2 3 (by decide)⟩))) x
  simp only [union_empty, empty_union] at hd
  rw [hd]
  apply sum_congr rfl
  intro z _
  have e : cond M.joint ∅ (R 0) z = 1 := by
    rw [cond, empty_union, div_self (Probability.joint_pos M _ _).ne']
  rw [e, one_mul]

include hg in
private theorem to13 (hR : Binding (k := 2) R t y) (hw : W_2.HoldsSets G R)
    (x : ∀ i, V i) : (F.bindSets R).eval M.joint x =
      (Aux13.F.bindSets (regroup ![[0], [1], [3], []] R)).eval M.joint x := by
  have hs : DSep G (R 1) (R 2) (R 3) := by
    simpa only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] using hw
  rw [reduce_B M hg hR hs, Aux13.eval_average]
  simp only [Aux13.average, regroup, roleUnion, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
    biUnion_empty, union_empty, empty_union, off_empty, sum_singleton]
  apply sum_congr rfl
  intro z _
  have he : cond M.joint ∅ ∅ z = 1 := by
    rw [cond, empty_union, div_self (Probability.joint_pos M ∅ z).ne']
  rw [he, one_mul]

include hg in
private theorem to11 (hR : Binding (k := 2) R t y) (hw : W_3.HoldsSets G R)
    (x : ∀ i, V i) : (F.bindSets R).eval M.joint x = (Aux11.F.bindSets R).eval M.joint x := by
  have hs : DSep G (R 0) (R 1) (R 3) := by
    simpa only [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] using hw
  rw [eval_value]
  simp only [Aux11.F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, biUnion_empty, singleton_biUnion, union_empty]
  unfold value
  exact sum_congr rfl fun z _ => by
    rw [ratio_noY M hg (hR.disjoint 0 1 (by decide)) (hR.disjoint 0 3 (by decide))
      (hR.disjoint 1 3 (by decide)) (hR.disjoint 1 2 (by decide)) hs]

private theorem regroup_B_binding (hR : Binding (k := 2) R t y) :
    Binding (k := 2) (regroup ![[0],[1],[3],[]] R) t y := by
  let Q : Fin 4 → Finset (Fin n) := regroup ![[0],[1],[3],[]] R
  have q0 : Q 0 = R 0 := by simp [Q,regroup,roleUnion]
  have q1 : Q 1 = R 1 := by simp [Q,regroup,roleUnion]
  have q2 : Q 2 = R 3 := by simp [Q,regroup,roleUnion]
  have q3 : Q 3 = ∅ := by simp [Q,regroup,roleUnion]
  change Binding (k := 2) Q t y
  refine ⟨q0.trans hR.treatment,q1.trans hR.outcome,?_⟩
  change ∀ i j : Fin 4, i ≠ j → Disjoint (Q i) (Q j)
  intro i j hij
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl <;>
    simp only [q0,q1,q2,q3] <;> first
    | exact (hij rfl).elim
    | exact disjoint_empty_left _
    | exact disjoint_empty_right _
    | exact hR.disjoint _ _ (by decide)
end Transformations

section Reduction
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {t y : Fin n}

/-- Removal preserves validity, for all finite value spaces. -/
theorem removal_valid_iff (hg : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hin : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) :
    SetFormula.ValidAll G (F.bindSets R) t y ↔
      SetFormula.ValidAll G (F.bindSets (remove R i v)) t y := by
  constructor
  · intro hv card M x
    exact (removal M hg hr i v hin hd x).symm.trans (hv card M x)
  · intro hv card M x
    exact (removal M hg hr i v hin hd x).trans (hv card M x)

/-- The first simplification supplies the exact first branch of H. -/
theorem necessary_of_first_step (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hw : W_1.HoldsSets G R) : H n G R := by
  apply GraphCond.Pruned.base
  right
  left
  refine ⟨hw, ?_⟩
  rw [regroup_id]
  apply Aux12.necessary n G hg R t y hr
  intro card M x
  exact (to12 M hg hr hw x).symm.trans (hv card M x)

/-- The second simplification supplies the exact second branch of H. -/
theorem necessary_of_second_step (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hw : W_2.HoldsSets G R) : H n G R := by
  apply GraphCond.Pruned.base
  right
  right
  left
  refine ⟨hw, ?_⟩
  apply Aux13.necessary n G hg _ t y (regroup_B_binding hr)
  intro card M x
  exact (to13 M hg hr hw x).symm.trans (hv card M x)

/-- A binding in which no summand variable satisfies its removal rule. -/
def Reduced (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) : Prop :=
  ∀ i : Fin 2, ∀ v ∈ R i.succ.succ,
    ¬ (D i).HoldsSets G (isolateRole R i v)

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

/-- A graph-local reduction: only reduced bindings without the first
    two simplification independences remain to be analyzed. -/
theorem reduce_necessary (hg : Acyclic G)
    (residual : ∀ S : Fin 4 → Finset (Fin n), Binding S t y →
      SetFormula.ValidAll G (F.bindSets S) t y → Reduced G S →
      ¬ W_1.HoldsSets G S → ¬ W_2.HoldsSets G S → H n G S)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    H n G R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i, v, hin, hd⟩ := rem
      apply GraphCond.Pruned.step R i v hin hd
      refine ih _ ((size_remove i v hin).trans_eq hm)
        (Probability.binding_remove hr i v) ?_ rfl
      exact (removal_valid_iff hg hr i v hin hd).mp hv
    · by_cases first : W_1.HoldsSets G R
      · exact necessary_of_first_step hg hr hv first
      by_cases second : W_2.HoldsSets G R
      · exact necessary_of_second_step hg hr hv second
      exact residual R hr hv (fun i v hin hd => rem ⟨i,v,hin,hd⟩) first second
end Reduction

/-- Completing the residual case below is sufficient to finish necessity.
    This is a proved reduction, with the remaining obligation explicit. -/
theorem necessary_of_residual
    (residual : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Reduced G R →
      ¬ W_1.HoldsSets G R → ¬ W_2.HoldsSets G R → H n G R) :
    Formula.SetNecessary F H := by
  intro n G hg R t y hr hv
  exact reduce_necessary hg (fun S hs vs red h1 h2 =>
    residual n G hg S t y hs vs red h1 h2) hr hv

namespace Aux09

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b | t) P(y | a, b)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 {0}) (.prob 1 {2, 3}))))

/-- The criterion: (((({Y} ⊥ {B} | {A} in G) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {B} | {} in G))) ∧ ¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({Y} ⊥ {A} | {} in G))) ∨ ((({Y} ⊥ {B} | {A} in G) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {B} | {} in G))) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G)) ∨ ((({Y} ⊥ {A} | {B} in G) ∨ (({T} ⊥ {A} | {} in G) ∧ ({B} ⊥ {A} | {} in G))) ∧ ¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {} in G))) ∨ ((({Y} ⊥ {A} | {B} in G) ∨ (({T} ⊥ {A} | {} in G) ∧ ({B} ⊥ {A} | {} in G))) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {B} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A, B} in G))). -/
def C : Crit 4 := (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [1] [2] [])))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] []))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [3] [])))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] []))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [3]))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))))))

/-- When a variable `C` may be removed, from A: (({Y} ⊥ {C} | {A, B} in G) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A} in G))); from B: (({Y} ⊥ {C} | {A, B} in G) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({T} ⊥ {C} | {B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2]))), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3])))]
/- Let S = A ∪ B. First use the Markov property to remove one variable
at a time and reduce the problem to bindings where neither rule applies.

The copy models and the moral graph argument are adapted from the proofs
for SetShape14 and SetShape06. For the two separate factors P(A|t) and
P(B|t), we also use finite models with costs on local entries. These rule
out two ways in which information from the two roles can meet. One is a
component in the ancestors of S that touches both roles and can transmit
to Y outside S. The other is a common source of final inputs to Y.

For a reduced binding, color the ancestors of S according to whether
they reach T or feed a final input from A or B. The witness exclusions
make these alternatives disjoint. We show that every member of A and B
has its own role's color. This proves separation of A and B given T,
and marginal separation when T is upstream of no member of S. -/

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
    cond P A {t} z * (cond P B {t} z * cond P {y} (A ∪ B) z)

private theorem eval_score {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = score P t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion,
    hr.treatment, hr.outcome, score]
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

private theorem swap_score (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) :
    score P t y A B x = score P t y B A x := by
  unfold score
  rw [union_comm A B]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G {y} {v} (A ∪ B) ∨ DSep G B {v} A ∧ DSep G {t} {v} A)
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) B x = score M.joint t y A B x := by
  have vt : v ∉ ({t} : Finset (Fin n)) := by simp [ht]
  have vy : v ∉ ({y} : Finset (Fin n)) := by simp [hy]
  have vu : v ∉ A ∪ B := by simp [ha,hb]
  unfold score
  rw [insert_union,sum_off_insert vu]
  refine sum_congr rfl fun z _ => ?_
  simp only [const_cond M.joint hb vt]
  rcases hd with h|⟨u,w⟩
  · have he (x : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v (A ∪ B)) x = cond M.joint {y} (A ∪ B) x :=
      globalMarkov hG M h x
    simp only [he,const_cond M.joint vy vu,← sum_mul,sum_cond_added _ _ _ ha vt]
  · have he (x : ∀ i, Fin (card i)) :
        cond M.joint {v} (A ∪ {t}) x = cond M.joint {v} (A ∪ B) x := by
      rw [union_comm A,union_comm A]
      exact (globalMarkov hG M w.symm x).trans (globalMarkov hG M u.symm x).symm
    simp only [chain M A {t} v,he,const_cond M.joint ha vt]
    rw [← tot M {y} _ vy vu z,mul_sum,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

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
    DSep G {y} {v} ((R 2 \ {v}) ∪ R 3) ∨ DSep G (R 3) {v} (R 2 \ {v}) ∧ DSep G {t} {v} (R 2 \ {v}) := by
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
    DSep G {y} {v} ((R 3 \ {v}) ∪ R 2) ∨ DSep G (R 2) {v} (R 3 \ {v}) ∧ DSep G {t} {v} (R 3 \ {v}) := by
  have h0 : isolateRole R 1 v 0 = {t} := (removed hr 1 v).treatment
  have h1 : isolateRole R 1 v 1 = {y} := (removed hr 1 v).outcome
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4, union_comm]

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
    rw [swap_score,swap_score _ _ _ (R 2) (R 3 \ {v})]
    have hh := delA hG M (by simp : v ∉ R 3 \ {v}) (disjoint_left.mp hab.symm hv)
      (ne_of_mem_of_not_mem hv htb) (ne_of_mem_of_not_mem hv hyb) ((dropB_iff G hr v).mp hd) x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh

private def Hard (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  ∀ v ∈ A, ¬ DSep G {y} {v} ((A \ {v}) ∪ B) ∧ ¬ (DSep G B {v} (A \ {v}) ∧ DSep G {t} {v} (A \ {v}))

private def Reduced (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  Hard G t y A B ∧ Hard G t y B A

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

end Sets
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
  refine ⟨⟨card, M, x, ?_, ?_, hroot, hobs⟩⟩
  · intro i hi
    exact ite_eq_right (fun h : R i => h.1 hi)
  · intro i hi hp e
    have he := congrArg Fin.val e
    simp [x, show R i from ⟨hi, hp⟩] at he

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
    (7 / 8 : ℝ) < cond f S D z := by
  classical
  have hD := marginal_lt_of_outside f hf hn D z w hout hw
  have hp := marg_pos hf D (show 0 < f z by linarith)
  have hSD : f z ≤ marg f (S ∪ D) z := by
    unfold marg
    exact Finset.single_le_sum (fun v _ => hf v) (by simp)
  rw [cond, lt_div_iff₀ hp]
  linarith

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

section Obstacles
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B S : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

private def Works (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  ∀ (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)),
    score M.joint t y A B x = M.effect t y x

private theorem Works.flip (h : Works G t y A B) : Works G t y B A :=
  fun c M x => (swap_score _ _ _ _ _ _).trans (h c M x)

private theorem Works.sub (h : Works G t y A B) {J : Graph (Fin n)} (s : J.Sub G) :
    Works J t y A B := fun c M x => h c (M.lift s) x

private theorem score_trivial_sets (hG : Acyclic G)
    (hA : ∀ i ∈ (A ∪ B), card i = 1)
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    score M.joint t y A B x = marg M.joint {y} x := by
  have same (i : Fin n) (hi : i ∈ (A ∪ B)) (u v : Fin (card i)) : u = v :=
    (show Subsingleton (Fin (card i)) by rw [hA i hi]; infer_instance).elim _ _
  have he (S : Finset (Fin n)) (w : ∀ i, Fin (card i)) :
      marg M.joint (S ∪ (A ∪ B)) w = marg M.joint S w := by
    unfold marg
    apply sum_congr _ (fun _ _ => rfl)
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_union, or_imp, forall_and]
    exact and_iff_left ⟨fun i hi => same i (mem_union_left _ hi) _ _, fun i hi => same i (mem_union_right _ hi) _ _⟩
  have hz (w : ∀ i, Fin (card i)) : marg M.joint (A ∪ B) w = 1 := by
    simpa [marg_empty, ← M.doJoint_empty w, M.sum_doJoint hG] using he ∅ w
  have off_eq : off (A ∪ B) x = {x} := by
    ext z
    simp only [off,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro h
      funext i
      by_cases hi : i ∈ (A ∪ B)
      · exact same i hi _ _
      exact h i hi
    · rintro rfl i _
      rfl

  have one (D : Finset (Fin n)) (hd : D ⊆ A ∪ B) : cond M.joint D {t} x = 1 := by
    have e : marg M.joint (D ∪ {t}) x = marg M.joint {t} x := by
      unfold marg
      apply sum_congr _ (fun _ _ => rfl)
      ext
      simp only [mem_filter,mem_univ,true_and,mem_union,or_imp,forall_and]
      exact and_iff_right fun i hi => same i (hd hi) _ _
    rw [cond,e,div_self (positive_margin M _ _).ne']
  rw [score,off_eq,sum_singleton,one A subset_union_left,one B subset_union_right,
    one_mul,one_mul,cond,he,hz,div_one]

private theorem no_directed_path_avoiding_sets (hG : Acyclic G) (hty : t ≠ y) (hta : t ∉ A ∪ B) (hya : y ∉ A ∪ B)
    (hv : Works G t y A B) :
    t ∉ ancestors (under G (A ∪ B)) {y} := by
  classical
  intro hpath
  let S := (A ∪ B)
  let H := under G S
  have hsub : H.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hH : Acyclic H := by
    obtain ⟨rank, h⟩ := hG
    exact ⟨rank, fun i j hj => h i j (hsub i hj)⟩
  obtain ⟨W⟩ := copyWitness H t S hta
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
    W.different y hya ((mem_ancestors_singleton_iff _ _ _).mp hpath)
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
  have hvalid0 := (hv.sub hsub card) M z
  have hvalid1 := (hv.sub hsub card) M (x 1)
  rw [score_trivial_sets hH W.oneCard] at hvalid0 hvalid1
  have e : marg M.joint {y} z = marg M.joint {y} (x 1) :=
    marg_congr _ _ (by simpa using hzy)
  change _ = M.effect t y z at hvalid0
  change _ = M.effect t y (x 1) at hvalid1

  linarith

-- After cutting the arrows out of t, no single source may feed all
-- three of t, y and a member of A ∪ B.
private theorem no_common_source (hG : Acyclic G) (hty : t ≠ y)
    (hv : Works G t y A B) (s : Fin n) :
    let H := under G {t}
    ¬ (s ∈ ancestors H {t} ∧ s ∈ ancestors H (A ∪ B) ∧ s ∈ ancestors H {y}) := by
  classical
  dsimp only
  rintro ⟨ht, ha, hy⟩
  let S := (A ∪ B)
  let H := under G {t}
  obtain ⟨a, haA, hpa⟩ := (mem_ancestors_iff_reaches _ _ _).mp ha
  have hsub : H.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hH : Acyclic H := by
    obtain ⟨rank, hrank⟩ := hG
    exact ⟨rank, fun i j hj => hrank i j (hsub i hj)⟩
  have htH (j : Fin n) : t ∉ H j := fun h => (mem_sdiff.mp h).2 (by simp)
  obtain ⟨W⟩ := copyWitness H s ∅ (notMem_empty _) (by simp)
  let card := W.card
  let M := W.model
  let x := W.x
  have hdt : x 0 t ≠ x 1 t :=
    W.different t (notMem_empty _) ((mem_ancestors_singleton_iff _ _ _).mp ht)
  have hda : x 0 a ≠ x 1 a :=
    W.different a (notMem_empty _) hpa
  have hdy : x 0 y ≠ x 1 y :=
    W.different y (notMem_empty _) ((mem_ancestors_singleton_iff _ _ _).mp hy)
  have hf (w : ∀ i, Fin (card i)) : 0 ≤ M.joint w :=
    Finset.prod_nonneg fun i _ => (M.pos i w (w i)).le
  have hn : ∑ w, M.joint w = 1 := by
    rw [← M.doJoint_empty (x 0), M.sum_doJoint hH]

  have hX (D : Finset (Fin n)) : (7 / 8 : ℝ) < cond M.joint D {t} (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (W.obsMass 1) (W.obsMass 0) (fun h => hdt (h t (by simp)))
  have hY : (7 / 8 : ℝ) < cond M.joint {y} S (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (W.obsMass 1) (W.obsMass 0) (fun h => hda (h a haA))
  have hformula : (9 / 16 : ℝ) < score M.joint t y A B (x 1) := by
    unfold score
    have nn (X D : Finset (Fin n)) (w : ∀ i, Fin (card i)) : 0 ≤ cond M.joint X D w :=
      div_nonneg (sum_nonneg fun v _ => hf v) (sum_nonneg fun v _ => hf v)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (a := x 1) (f := fun w =>
      cond M.joint A {t} w * (cond M.joint B {t} w * cond M.joint {y} S w))
      (fun w _ => mul_nonneg (nn _ _ w) (mul_nonneg (nn _ _ w) (nn _ _ w))) (by simp [off]))
    apply lt_of_lt_of_le (by norm_num : (9/16 : ℝ) < 7/8 * (7/8 * (7/8)))
    exact mul_le_mul (hX A).le (mul_le_mul (hX B).le hY.le (by norm_num) (nn _ _ _))
      (by norm_num) (nn _ _ _)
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
  have hvalid := (hv.sub hsub card) M (x 1)
  change _ = M.effect t y (x 1) at hvalid
  linarith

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
private theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

-- Assign an integer cost to each local table entry. At small positive e
-- the probability of a configuration is comparable to e raised to its cost.
private abbrev State (n : ℕ) := Fin n → Fin 6
private abbrev Fee (n : ℕ) := Fin n → State n → Fin 6 → ℕ
private def total (f : Fee n) (x : State n) := ∑ i, f i x (x i)

-- A minimizer for the conditioning event also realizes the specified
-- values of X. Thus the conditional has a positive lower bound independent
-- of e, even if the conditioning event has vanishing probability.
private def Best (f : Fee n) (X Z : Finset (Fin n)) (z : State n) :=
  ∃ w : State n, (∀ i ∈ X ∪ Z, w i = z i) ∧ ∀ x, (∀ i ∈ Z, x i = z i) → total f w ≤ total f x

private theorem cost_test (hv : Works G t y A B) (f : Fee n)
    (hloc : ∀ i x x', (∀ j ∈ G i, x j = x' j) → f i x = f i x')
    (hd : ∀ i x, f i x 0 = 0)
    (z : State n) (ha : Best f A {t} z) (hb : Best f B {t} z)
    (hy : Best f {y} (A ∪ B) z)
    (bad : ∀ x, x t = z t → x y = z y → (∀ i, i ≠ t → f i x (x i) = 0) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/6 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let b := L / N
  have bp : 0 < b := div_pos hl hn
  let e := min 1 ((b * (b * b)) / N / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos bp (mul_pos bp bp)) hn))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*e < b*(b*b) := by
    rw [mul_comm, ← lt_div_iff₀ hn]
    exact (min_le_right _ _).trans_lt (half_lt_self (div_pos (mul_pos bp (mul_pos bp bp)) hn))
  let d (i : Fin n) (x : State n) := ∑ v, e ^ f i x v
  have dlo (i x) : 1 ≤ d i x := by
    have h := single_le_sum (s := univ) (f := fun v => e ^ f i x v)
      (fun v _ => pow_nonneg ep.le _) (mem_univ 0)
    simpa only [hd,pow_zero] using h
  have dhi (i x) : d i x ≤ 6 := by
    have h := sum_le_sum (s := univ) (fun v _ => pow_le_one₀ ep.le es (n := f i x v))
    simpa [d] using h
  have dp (i x) := zero_lt_one.trans_le (dlo i x)
  let M : Model G (fun _ => Fin 6) := {
    cpt := fun i x v => e ^ f i x v / d i x
    local_ := by intro i x x' h; simp only [d,hloc i x x' h]
    pos := fun i x v => div_pos (pow_pos ep _) (dp i x)
    norm := by intro i x; rw [← sum_div]; exact div_self (dp i x).ne'
  }
  have high (i x) : M.cpt i x (x i) ≤ e ^ f i x (x i) :=
    div_le_self (pow_nonneg ep.le _) (dlo i x)
  have upper (x) (S : Finset (Fin n)) :
      ∏ i ∈ S, M.cpt i x (x i) ≤ e ^ (∑ i ∈ S, f i x (x i)) := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod₀ (fun i _ => (M.pos _ _ _).le) fun i _ => high i x
  have lower (x) : e ^ total f x * L ≤ M.joint x := by
    rw [show L = ∏ _i : Fin n, (1/6 : ℝ) by simp [L],total,← prod_pow_eq_pow_sum,
      ← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => mul_nonneg (pow_nonneg ep.le _) (by norm_num)) ?_
    intro i _
    rw [← mul_div_assoc,mul_one]
    exact div_le_div₀ (pow_nonneg ep.le _) le_rfl (dp i x) (dhi i x)
  have up (P : State n → ℝ) (S : Finset (Fin n)) (c : ℝ) (cp : 0 ≤ c)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ c) : marg P S z ≤ N * c := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, c := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : State n, c := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => cp)
      _ = _ := by simp [N]
  have lo (X Z : Finset (Fin n)) (h : Best f X Z z) : b ≤ cond M.joint X Z z := by
    obtain ⟨w,hw,mn⟩ := h
    have hu : marg M.joint Z z ≤ N * e ^ total f w := by
      apply up _ _ _ (pow_nonneg ep.le _)
      intro x hx
      exact (upper x univ).trans (pow_le_pow_of_le_one ep.le es (mn x hx))
    have hw' : M.joint w ≤ marg M.joint (X ∪ Z) z := by
      rw [marg_eq_agree]
      exact single_le_sum (fun x _ => (joint_pos M x).le) (mem_agree.mpr hw)
    rw [cond,le_div_iff₀ (positive_margin M _ _)]
    apply (mul_le_mul_of_nonneg_left hu bp.le).trans
    rw [← mul_assoc,show b * N = L from div_mul_cancel₀ _ hn.ne',mul_comm]
    exact (lower w).trans hw'
  have u : M.effect t y z ≤ N*e := by
    apply up _ _ _ ep.le
    intro x hx
    unfold Model.doJoint
    split
    next h =>
      apply (upper x _).trans
      have p : 1 ≤ ∑ i ∈ univ \ ({t} : Finset (Fin n)), f i x (x i) := by
        by_contra! hlt
        apply bad x (h _ (by simp)) (hx _ (by simp))
        intro i hi
        have le := single_le_sum (s := univ \ ({t} : Finset (Fin n)))
          (f := fun j => f j x (x j)) (fun _ _ => Nat.zero_le _) (show i ∈ _ by simp [hi])
        omega
      simpa only [pow_one] using pow_le_pow_of_le_one ep.le es p
    next => exact ep.le
  rw [← hv (fun _ => 6) M z,score] at u
  have nn (X Z) (w : State n) : 0 ≤ cond M.joint X Z w :=
    (div_pos (positive_margin M _ _) (positive_margin M _ _)).le
  have h := single_le_sum (s := off (A ∪ B) z) (f := fun w =>
      cond M.joint A {t} w * (cond M.joint B {t} w * cond M.joint {y} (A ∪ B) w))
    (fun w _ => mul_nonneg (nn _ _ w) (mul_nonneg (nn _ _ w) (nn _ _ w)))
    (show z ∈ _ by simp [off])
  exact (not_le_of_gt small) ((mul_le_mul (lo _ _ ha)
    (mul_le_mul (lo _ _ hb) (lo _ _ hy) bp.le (nn _ _ z))
    (mul_nonneg bp.le bp.le) (nn _ _ z)).trans (h.trans u))

-- For costs zero and one it suffices to give three configurations,
-- one for each factor. Each may have a single exceptional entry if
-- the corresponding conditioning event forces at least one exception.
private theorem rare_obstruction (hty : t ≠ y) (hya : y ∉ A ∪ B)
    (hv : Works G t y A B)
    (good : Fin n → State n → Fin 6 → Prop)
    (hloc : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 0)
    (w₀ w₁ w₃ w₂ : State n)
    (h₀ : ∀ i ∈ A ∪ {t}, w₁ i = w₀ i)
    (hA : ∀ i ∈ A ∪ B, w₂ i = w₀ i)
    (hB : ∀ i ∈ B ∪ {t}, w₃ i = w₀ i)
    (p q : Fin n)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (h₃ : ∀ i, i ≠ p → good i w₃ (w₃ i))
    (h₂ : ∀ i, i ≠ q → good i w₂ (w₂ i))
    (c₁ : (good p w₁ (w₁ p) ∧ good p w₃ (w₃ p)) ∨
      ∀ x, (∀ i ∈ ({t} : Finset (Fin n)), x i = w₀ i) → (∀ i, good i x (x i)) → False)
    (c₂ : ∀ x, (∀ i ∈ A ∪ B, x i = w₀ i) → (∀ i, good i x (x i)) → False)
    (c₃ : ∀ x, x t = w₀ t → x y = w₂ y → (∀ i, i ≠ t → good i x (x i)) → False) :
    False := by
  classical
  let f : Fee n := fun i x v => if good i x v then 0 else 1
  have zr (i x) : f i x (x i) = 0 ↔ good i x (x i) := by simp [f]
  have pos (x) (h : (∀ i, good i x (x i)) → False) : 1 ≤ total f x := by
    obtain ⟨i,hi⟩ := not_forall.mp h
    have le := single_le_sum (f := fun j => f j x (x j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact le_trans (by simp [f,hi]) le
  have le (w) (j) (h : ∀ i, i ≠ j → good i w (w i)) :
      total f w = f j w (w j) := by
    unfold total
    exact sum_eq_single_of_mem j (mem_univ _) fun i _ ne => (zr _ _).mpr (h i ne)
  let z := Function.update w₀ y (w₂ y)
  have hz (i) (h : i ≠ y) : z i = w₀ i := Function.update_of_ne h _ _
  have ht : z t = w₀ t := hz _ hty
  have hy : z y = w₂ y := Function.update_self _ _ _
  have hs (i) (hi : i ∈ A ∪ B) := hz i (ne_of_mem_of_not_mem hi hya)
  have both (x) (hx : ∀ i ∈ ({t} : Finset (Fin n)), x i = z i) :
      total f w₁ ≤ total f x ∧ total f w₃ ≤ total f x := by
    rw [le _ p h₁,le _ p h₃]
    rcases c₁ with h | h
    · simp [f,h]
    · have u := pos x (h x (by simpa [ht] using hx))
      have aux (i w) : f i w (w i) ≤ 1 := by unfold f; split <;> decide
      exact ⟨(aux _ _).trans u,(aux _ _).trans u⟩
  refine cost_test hv f (fun i x x' h => by simp [f,hloc i x x' h])
    (fun i x => (ite_eq_left (hd i x))) z ⟨w₁,?_,fun x h => (both x h).1⟩
    ⟨w₃,?_,fun x h => (both x h).2⟩ ⟨w₂,?_,?_⟩ ?_
  · intro i hi
    rw [h₀ i hi]
    rcases mem_union.mp hi with e|e
    · exact (hs i (mem_union_left _ e)).symm
    · rw [mem_singleton.mp e,ht]
  · intro i hi
    rw [hB i hi]
    rcases mem_union.mp hi with e|e
    · exact (hs i (mem_union_right _ e)).symm
    · rw [mem_singleton.mp e,ht]
  · intro i hi
    rcases mem_union.mp hi with e|e
    · rw [mem_singleton.mp e,hy]
    · rw [hA i e,hs i e]
  · intro x h
    rw [le _ q h₂]
    apply le_trans _ (pos x (c₂ x fun i hi => (h i hi).trans (hs i hi)))
    unfold f; split <;> decide
  · intro x a b h
    exact c₃ x (a.trans ht) (b.trans hy) fun i hi => (zr _ _).mp (h i hi)
private theorem no_color_bridge (hty : t ≠ y) (htA : t ∉ A ∪ B) (hyA : y ∉ A ∪ B)
    (hv : Works G t y A B)
    {p u : Fin n} (hp : p ∈ ancestors (under G (A ∪ B)) {t})
    (hs : p ∈ ancestors G (A ∪ B))
    (huy : Reach (under G (A ∪ B)) u y)
    (hu : ∀ P, P p → ClosedOn G (A ∪ B) P → P u) : False := by
  classical

  let S := (A ∪ B)
  let w₁ : State n := fun _ => 1
  let w₂ : State n := fun i => if i ∈ S then 1 else 2
  let fits (i : Fin n) (x w : State n) (v : Fin 6) :=
    v = w i ∧ ∀ j ∈ G i, x j = w j
  let good (i : Fin n) (x : State n) (v : Fin 6) :=
    v = 0 ∨ (i ≠ p ∧ fits i x w₁ v) ∨ (i ≠ u ∧ fits i x w₂ v)
  have h₂ (i) : w₂ i = (if i ∈ S then 1 else 2) := rfl
  have aux : ∀ i ∈ ancestors (under G S) {t}, i ∉ S := by
    apply back_prop
    · simpa [S] using htA
    exact fun _ _ _ hj => (mem_sdiff.mp hj).2
  have pa : p ∉ S := aux p hp
  have noT (x : State n) (h : good p x (x p)) : x p ≠ 1 := by
    rcases h with h | h | h
    · rw [h]
      decide
    · exact (h.1 rfl).elim
    · rw [h.2.1,h₂,ite_eq_right pa]
      decide
  have noU (x : State n) (i : Fin n) (h : good i x (x i)) (hh : x i = 2) :
      i ≠ u ∧ fits i x w₂ (x i) := by
    rcases h with h | h | h
    · exact (by rw [hh] at h; contradiction)
    · have e : (2 : Fin 6) = 1 := hh.symm.trans h.2.1
      contradiction
    · exact h
  apply rare_obstruction hty hyA hv good _ (fun _ _ => Or.inl rfl) w₁ w₁ w₁ w₂ (fun _ _ => rfl)
    (fun _ h => ite_eq_left h) (fun _ _ => rfl) p u
    (fun _ h => Or.inr (Or.inl ⟨h,rfl,fun _ _ => rfl⟩))
    (fun _ h => Or.inr (Or.inl ⟨h,rfl,fun _ _ => rfl⟩))
    (fun _ h => Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩))
  · right; intro x h hx

    apply noT x (hx p)
    have hs' : ∀ i ∈ ancestors (under G S) {t}, i ∉ S ∧ x i = 1 := by
      apply back_prop
      · intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨htA,h _ (mem_singleton_self _)⟩
      intro i hi j hj
      obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
      refine ⟨hn,?_⟩
      rcases hx i with hd | h1 | h2
      · rw [hi.2] at hd
        contradiction
      · exact h1.2.2 _ hj
      · have e := hi.2.symm.trans h2.2.1
        simp [w₂,hi.1] at e
    exact (hs' p hp).2
  · intro x h hx
    have nonzero : ∀ i ∈ ancestors G S, x i = 1 ∨ x i = 2 := by
      refine back_prop _ _ _ (fun i hi => Or.inl (h i hi)) ?_
      intro i hi j hj
      rcases hx i with hd | h1 | h2
      · rcases hi with hi|hi <;> rw [hd] at hi <;> contradiction
      · exact Or.inl (h1.2.2 j hj)
      · rw [h2.2.2 j hj,h₂]
        split <;> simp
    have xt : x p = 2 := (nonzero p hs).resolve_left (noT _ (hx p))
    have xp : ClosedOn G S (fun i => x i = 2) := by
      intro c hc i hi ia j hj ja
      change x i = 2 ↔ x j = 2
      have all (w : State n) (hw : fits c x w (x c)) :
          ∀ k ∈ insert c (G c), x k = w k := by
        intro k hk
        rcases mem_insert.mp hk with rfl | h
        · exact hw.1
        · exact hw.2 _ h
      rcases hx c with hd|h1|h2
      · rcases nonzero c hc with he|he <;> rw [hd] at he <;> contradiction
      · rw [all _ h1.2 _ hi, all _ h1.2 _ hj]
      · rw [all _ h2.2 _ hi, all _ h2.2 _ hj,h₂,h₂,ite_eq_right ia,ite_eq_right ja]
    exact (noU x u (hx u) (hu _ xt xp)).1 rfl
  · intro x hxt hxy hx
    have ht' : x t = 1 := hxt
    have step : ∀ i ∈ ancestors (under G S) {y}, i ∉ S ∧ x i = 2 := by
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

-- The families of ancestors of S are joined through shared nodes outside S.
private def Shut (G : Graph (Fin n)) (S : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ c ∈ ancestors G S, ∀ j ∈ G c, j ∉ S → (P j ↔ P c)
private def Link (G : Graph (Fin n)) (S : Finset (Fin n)) (u c : Fin n) :=
  ∀ P, Shut G S P → P u → P c
private def Touch (G : Graph (Fin n)) (S : Finset (Fin n)) (u v : Fin n) :=
  ∃ c, Link G S u c ∧ v ∈ insert c (G c)

variable {u c v p : Fin n}

private theorem Link.symm (h : Link G S u c) : Link G S c u := by
  intro P cl hc
  by_contra hn
  exact h (fun i => ¬ P i) (fun _ hl _ he ne => not_congr (cl _ hl _ he ne)) hn hc

private theorem Link.edge (_hu : u ∈ ancestors G S) :
    Shut G S (Link G S u) := by
  intro i hi j hj nj
  exact ⟨fun h P cl pu => (cl _ hi _ hj nj).mp (h P cl pu),
    fun h P cl pu => (cl _ hi _ hj nj).mpr (h P cl pu)⟩

private theorem Link.mem (h : Link G S u c) (hu : u ∈ ancestors G S) :
    c ∈ ancestors G S :=
  h (fun i => i ∈ ancestors G S)
    (fun _ hi _ hj _ => iff_of_true (ancestors_parent_closed _ _ hi hj) hi) hu

private theorem Link.transfer (h : Link G S u p) (un : u ∉ S) (pn : p ∉ S)
    (hu : u ∈ ancestors G S) (P) (hp : P p) (cl : ClosedOn G S P) : P u := by
  let Q (c) := ∀ i ∈ insert c (G c), i ∉ S → P i
  have eq (c) (hc : c ∈ ancestors G S) (i) (hi : i ∈ insert c (G c)) (ni : i ∉ S) :
      Q c ↔ P i :=
    ⟨fun q => q i hi ni,fun e j hj nj => (cl c hc i hi ni j hj nj).mp e⟩
  have sh : Shut G S Q := fun c hc j hj nj =>
    (eq j (ancestors_parent_closed _ _ hc hj) j (mem_insert_self _ _) nj).trans
      (eq c hc j (mem_insert_of_mem hj) nj).symm
  exact h.symm Q sh ((eq p (h.mem hu) p (mem_insert_self _ _) pn).mpr hp) _ (mem_insert_self _ _) un

private theorem outside {a b : Fin n} (hb : b ∉ S) (h : Reach (under G S) a b) : a ∉ S := by
  rcases h.cases_head with rfl|⟨_,e,_⟩
  · exact hb
  · exact (mem_sdiff.mp e).2

private theorem no_linkT (hty : t ≠ y) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (hv : Works G t y A B) (hu : u ∈ ancestors G (A ∪ B))
    (uy : Reach (under G (A ∪ B)) u y) (l : Link G (A ∪ B) u p)
    (pt : Reach (under G (A ∪ B)) p t) : False :=
  no_color_bridge hty ht hy hv ((mem_ancestors_singleton_iff _ _ _).mpr pt) (l.mem hu)
    uy (l.transfer (outside hy uy) (outside ht pt) hu)

-- The first two configurations realize A and B separately. On the
-- joint conditioning event, every family linked to u must use the
-- same configuration. A and B require different choices.
private theorem no_split (hty : t ≠ y) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (ab : Disjoint A B)
    (hv : Works G t y A B) (hu : u ∈ ancestors G (A ∪ B))
    (uy : Reach (under G (A ∪ B)) u y)
    {a b : Fin n} (ha : a ∈ A) (hb : b ∈ B)
    (la : Touch G (A ∪ B) u a) (lb : Touch G (A ∪ B) u b) : False := by
  classical
  let S := A ∪ B
  have nt : ¬ Link G S u t := fun h => no_linkT hty ht hy hv hu uy h .refl
  let w : State n := fun _ => 1
  let wa : State n := fun i => if i ∈ B then 4 else 1
  let wb : State n := fun i => if i = t ∨ i ∈ B then 1 else 2
  let wy : State n := fun i => if i ∈ S then 1 else 3
  let fits (i : Fin n) (x z : State n) (r : Fin 6) :=
    r = z i ∧ ∀ j ∈ G i, x j = z j
  let good (i : Fin n) (x : State n) (r : Fin 6) :=
    r = 0 ∨ fits i x wa r ∨ fits i x wb r ∨ (i ≠ u ∧ fits i x wy r)
  have at' (i) (hi : i ∈ A ∪ {t}) : wa i = w i := by
    apply ite_eq_right
    rcases mem_union.mp hi with h|h
    · exact disjoint_left.mp ab h
    · rw [mem_singleton.mp h]; exact fun e => ht (mem_union_right _ e)
  have bt (i) (hi : i ∈ B ∪ {t}) : wb i = w i := by
    apply ite_eq_left
    exact (mem_union.mp hi).symm.imp_left mem_singleton.mp
  apply rare_obstruction hty hy hv good _ (fun _ _ => Or.inl rfl) w wa wb wy at'
    (fun i hi => ite_eq_left hi) bt u u
    (fun _ _ => .inr (.inl ⟨rfl,fun _ _ => rfl⟩))
    (fun _ _ => .inr (.inr (.inl ⟨rfl,fun _ _ => rfl⟩)))
    (fun _ h => .inr (.inr (.inr ⟨h,rfl,fun _ _ => rfl⟩)))
    (.inl ⟨.inr (.inl ⟨rfl,fun _ _ => rfl⟩),.inr (.inr (.inl ⟨rfl,fun _ _ => rfl⟩))⟩)
  · intro x hx ok
    have nz : ∀ i ∈ ancestors G S, x i ≠ 0 := by
      refine back_prop _ _ _ (fun i hi => by rw [hx i hi]; decide) ?_
      intro i hi j hj
      rcases ok i with h|h|h|h
      · contradiction
      · rw [h.2 j hj]; unfold wa; split <;> decide
      · rw [h.2 j hj]; unfold wb; split <;> decide
      · rw [h.2.2 j hj]; unfold wy; split <;> decide
    let F (z : State n) (i : Fin n) := fits i x z (x i)
    have any (i) (hi : i ∈ ancestors G S) :
        F wa i ∨ F wb i ∨ i ≠ u ∧ F wy i := (ok i).resolve_left (nz i hi)
    have prop (i) (hi : i ∈ ancestors G S) (j) (hj : j ∈ insert i (G i))
        (nj : j ∉ S) (jt : j ≠ t) :
        (F wa i ↔ x j = 1) ∧ (F wb i ↔ x j = 2) := by
      have rd (z) (e : F z i) : x j = z j := by
        rcases mem_insert.mp hj with rfl|h
        · exact e.1
        exact e.2 j h
      have nb : j ∉ B := fun h => nj (mem_union_right _ h)
      have e1 (e : F wa i) : x j = 1 := (rd wa e).trans (ite_eq_right nb)
      have e2 (e : F wb i) : x j = 2 := (rd wb e).trans (ite_eq_right (not_or.mpr ⟨jt,nb⟩))
      have e3 (e : F wy i) : x j = 3 := (rd wy e).trans (ite_eq_right nj)
      refine ⟨⟨e1,fun h => ?_⟩,⟨e2,fun h => ?_⟩⟩
      · rcases any i hi with p|p|p
        · exact p
        · have := e2 p; omega
        · have := e3 p.2; omega
      · rcases any i hi with p|p|p
        · have := e1 p; omega
        · exact p
        · have := e3 p.2; omega
    have shut (z : State n) (r : Fin 6)
        (e : ∀ i ∈ ancestors G S, ∀ j ∈ insert i (G i), j ∉ S → j ≠ t → (F z i ↔ x j = r)) :
        Shut G S (fun i => Link G S u i ∧ F z i) := by
      intro c hc j hj nj
      have l := Link.edge (S := S) hu c hc j hj nj
      dsimp only
      rw [← l]
      apply and_congr_right
      intro h
      have jt : j ≠ t := fun he => nt (he ▸ h)
      exact (e _ (ancestors_parent_closed _ _ hc hj) _ (mem_insert_self _ _) nj jt).trans
        (e c hc j (mem_insert_of_mem hj) nj jt).symm
    have self : Link G S u u := fun _ _ h => h
    rcases any u hu with p|p|p
    · obtain ⟨c,l,e⟩ := lb
      have f := (l _ (shut wa 1 fun i hi j hj nj jt => (prop i hi j hj nj jt).1) ⟨self,p⟩).2
      have h : x b = wa b := (mem_insert.mp e).elim (fun eq => eq.symm ▸ f.1) (f.2 b)
      rw [hx _ (mem_union_right _ hb),show wa b = 4 from ite_eq_left hb] at h
      unfold w at h; contradiction
    · obtain ⟨c,l,e⟩ := la
      have f := (l _ (shut wb 2 fun i hi j hj nj jt => (prop i hi j hj nj jt).2) ⟨self,p⟩).2
      have h : x a = wb a := (mem_insert.mp e).elim (fun eq => eq.symm ▸ f.1) (f.2 a)
      have ne : a ≠ t := ne_of_mem_of_not_mem (mem_union_left B ha) ht
      rw [hx _ (mem_union_left _ ha),show wb a = 2 from
        ite_eq_right (not_or.mpr ⟨ne,disjoint_left.mp ab ha⟩)] at h
      unfold w at h; contradiction
    · exact p.1 rfl
  · intro x xt xy ok
    have col (i) (h : x i = 3) : i ≠ u ∧ fits i x wy (x i) := by
      have it : i ≠ t := by rintro rfl; rw [xt] at h; unfold w at h; contradiction
      rcases ok i it with e|e|e|e
      · rw [e] at h; contradiction
      · rw [e.1] at h; unfold wa at h; split at h <;> contradiction
      · rw [e.1] at h; unfold wb at h; split at h <;> contradiction
      exact e
    have all : ∀ i ∈ ancestors (under G S) {y}, x i = 3 := by
      apply back_prop
      · intro i hi; rw [mem_singleton.mp hi,xy]; exact ite_eq_right hy
      · intro i hi j hj
        exact ((col i hi).2.2 j (mem_sdiff.mp hj).1).trans (ite_eq_right (mem_sdiff.mp hj).2)
    exact (col u (all _ ((mem_ancestors_singleton_iff _ _ _).mpr uy))).1 rfl
  · intro i x x' h
    funext v
    have e (z : State n) : fits i x z v = fits i x' z v := by
      unfold fits
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h j hj])
    simp only [good,e]

-- A final input has a positive-length path to y with no internal node in S.
private def Last (G : Graph (Fin n)) (S : Finset (Fin n)) (y a : Fin n) :=
  ∃ i, a ∈ G i ∧ Reach (under G S) i y

private def code (r : Fin 3) (b : Prop) [Decidable b] : Fin 6 :=
  ⟨r.val + if b then 3 else 0, by split <;> omega⟩
private def readC (v : Fin 6) : Fin 3 := ⟨v.val % 3,by omega⟩
private def tag (v : Fin 6) : Prop := 3 ≤ v.val
private theorem read_code (r : Fin 3) (b : Prop) [Decidable b] : readC (code r b) = r := by
  apply Fin.ext; simp only [readC,code]; split <;> omega
private theorem tag_code (r : Fin 3) (b : Prop) [Decidable b] : tag (code r b) ↔ b := by
  unfold tag code; dsimp; split <;> simp_all

-- A common source cannot feed final inputs of opposite roles. The first
-- final input can also be an unobserved source that feeds A before reaching S.
-- The low coordinate transmits a nonzero color back to the source.
-- The tag at Y requires the two different colors. The surcharge n+1
-- protects the path to the first A when the source itself is tagged.
private theorem no_fork (hty : t ≠ y) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (ab : Disjoint A B) (hv : Works G t y A B)
    {s a b : Fin n} (ha : a ∈ A) (hb : b ∈ B)
    (sa : Reach (under G {t}) s a) (sb : Reach (under G {t}) s b)
    (ay : Last G (A ∪ B) y a ∨
      (Reach (under G (A ∪ B)) s y ∧ Reach (under (under G {t}) (A ∪ B)) s a))
    (by' : Last G (A ∪ B) y b) : False := by
  classical
  let S := A ∪ B
  let J := under G {t}
  let R (i) := Reach J s i
  have at' : a ≠ t := ne_of_mem_of_not_mem (mem_union_left B ha) ht
  have bt : b ≠ t := ne_of_mem_of_not_mem (mem_union_right A hb) ht
  let L (i : Fin n) (q : Fin n → Fin 3) (r : Fin 3) : ℕ :=
    if i = t ∨ r = 0 then 0 else
    if (i = a ∨ i ∉ S) ∧ (∃ j ∈ J i, j ∉ S ∧ R j ∧ q j ≠ r) then n+1 else
    if (∃ j ∈ J i, R j ∧ q j ≠ r) then 1 else 0
  let cost (q : Fin n → Fin 3) := ∑ i, L i q (q i)
  let Check (i : Fin n) (x : State n) (v : Fin 6) :=
    tag v → (i = s → ¬ Last G S y a → readC v = 1) ∧
      ∀ j ∈ G i, (j ∉ S → tag (x j)) ∧ (j = b → readC (x j) = 2) ∧
        (j = a → Last G S y a → readC (x j) = 1)
  let f : Fee n := fun i x v =>
    L i (readC ∘ x) (readC v) + if Check i x v then 0 else 1
  have loc (i) (x x' : State n) (e : ∀ j ∈ G i, x j = x' j) : f i x = f i x' := by
    funext v
    have ej (j) (hj : j ∈ J i) := e j (mem_sdiff.mp hj).1
    have one : (∃ j ∈ J i, j ∉ S ∧ R j ∧ readC (x j) ≠ readC v) ↔
        ∃ j ∈ J i, j ∉ S ∧ R j ∧ readC (x' j) ≠ readC v :=
      exists_congr fun j => and_congr_right fun hj => by rw [ej j hj]
    have two : (∃ j ∈ J i, R j ∧ readC (x j) ≠ readC v) ↔
        ∃ j ∈ J i, R j ∧ readC (x' j) ≠ readC v :=
      exists_congr fun j => and_congr_right fun hj => by rw [ej j hj]
    have ee : Check i x v ↔ Check i x' v := by
      unfold Check
      apply imp_congr_right; intro _
      apply and_congr_right; intro _
      exact forall₂_congr fun j hj => by rw [e j hj]
    simp only [f,L,Function.comp_apply,one,two,ee]
  have deflt (i x) : f i x 0 = 0 := by
    have c : Check i x 0 := fun h => False.elim ((by unfold tag; decide : ¬ tag 0) h)
    simp [f,c,L,show readC 0 = 0 by rfl]
  let T := univ.filter fun q : Fin n → Fin 3 => (∀ i ∈ A, q i = 1) ∧ (∀ i ∈ B, q i = 2)
  let q₀ (i : Fin n) : Fin 3 := if i ∈ B then 2 else 1
  have qmem : q₀ ∈ T := mem_filter.mpr ⟨mem_univ _,
    fun i hi => ite_eq_right (disjoint_left.mp ab hi),fun i hi => ite_eq_left hi⟩
  obtain ⟨q,hq,mn⟩ := T.exists_min_image cost ⟨q₀,qmem⟩
  obtain ⟨qa,qb⟩ := (mem_filter.mp hq).2
  have low : cost q ≤ n := by
    apply (mn _ qmem).trans
    calc
      _ ≤ ∑ _i : Fin n, 1 := by
        apply sum_le_sum
        intro i _
        have ne : ¬ ((i = a ∨ i ∉ S) ∧ ∃ j ∈ J i, j ∉ S ∧ R j ∧ q₀ j ≠ q₀ i) := by
          rintro ⟨h,j,_,nj,_,e⟩
          have ni : i ∉ B := h.elim (fun eq => eq.symm ▸ disjoint_left.mp ab ha)
            (fun h e => h (mem_union_right _ e))
          exact e ((ite_eq_right (fun e => nj (mem_union_right A e)) : q₀ j = 1).trans
            (ite_eq_right ni).symm)
        unfold L
        rw [ite_eq_right ne]
        split_ifs <;> decide
      _ = n := by simp
  have input (h : ¬ Last G S y a) : q s = 1 := by
    have path := (ay.resolve_left h).2
    have aux {i} (p : Reach (under J S) s i) (hi : i ≠ t)
        (io : i = a ∨ i ∉ S) (qi : q i = 1) : q s = 1 := by
      induction p with
      | refl => exact qi
      | @tail j i p e ih =>
        obtain ⟨ej,nj⟩ := mem_sdiff.mp e
        refine ih (by simpa using (mem_sdiff.mp ej).2) (Or.inr nj) ?_
        by_contra hn
        have rj : R j := reach_mono (fun _ _ he => (mem_sdiff.mp he).1) p
        have big : L i q (q i) = n+1 := by
          unfold L
          rw [ite_eq_right (not_or.mpr ⟨hi,by rw [qi]; decide⟩),
            ite_eq_left ⟨io,j,ej,nj,rj,by rw [qi]; exact hn⟩]
        have le : L i q (q i) ≤ n :=
          (single_le_sum (f := fun j => L j q (q j)) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans low
        omega
    exact aux path at' (.inl rfl) (qa a ha)
  let z : State n := fun i => code (q i) (i ∉ S)
  let z' : State n := Function.update z t 0
  have zt : z' t = 0 := Function.update_self _ _ _
  have ze (i) (hi : i ≠ t) : z' i = z i := Function.update_of_ne hi _ _
  have rd (i) : readC (z i) = q i := read_code _ _
  have fit (i) : Check i z (z i) := by
    intro _
    refine ⟨?_,?_⟩
    · rintro rfl h; rw [rd]; exact input h
    · intro j _
      refine ⟨(tag_code _ _).mpr,?_,?_⟩
      · rintro rfl; rw [rd]; exact qb _ hb
      · rintro rfl _; rw [rd]; exact qa _ ha
  have opt : total f z = cost q := by
    have e : readC ∘ z = q := funext rd
    simp only [total,cost,f,e,rd,ite_eq_left (fit _),add_zero]
  have best (D : Finset (Fin n)) (sub : D ⊆ S) (r : Fin 3) (he : ∀ i ∈ D, q i = r) :
      Best f D {t} z' := by
    let x : State n := fun i => if i = t then 0 else code r False
    refine ⟨x,?_,?_⟩
    · intro i hi
      rcases mem_union.mp hi with h|h
      · have it := ne_of_mem_of_not_mem (sub h) ht
        rw [ze _ it]
        simp [x,it,z,he i h,sub h]
      · rw [mem_singleton.mp h,zt]; simp [x]
    · intro w _
      suffices total f x = 0 by rw [this]; exact Nat.zero_le _
      apply sum_eq_zero
      intro i _
      by_cases it : i = t
      · rw [show x i = 0 from ite_eq_left it,deflt]
      have ok : Check i x (x i) := by
        intro h
        rw [show x i = code r False from ite_eq_right it,tag_code] at h
        contradiction
      have ne : ¬ ∃ j ∈ J i, R j ∧ (readC ∘ x) j ≠ readC (x i) := by
        rintro ⟨j,hj,_,e⟩
        have jt : j ≠ t := by simpa using (mem_sdiff.mp hj).2
        simp [x,jt,it] at e
      have ne' : ¬ ∃ j ∈ J i, j ∉ S ∧ R j ∧ (readC ∘ x) j ≠ readC (x i) :=
        fun ⟨j,hj,_,p,h⟩ => ne ⟨j,hj,p,h⟩
      simp only [f,ite_eq_left ok,L,ite_eq_right ne,ite_eq_right (show ¬ ((i = a ∨ i ∉ S) ∧ ∃ j ∈ J i, j ∉ S ∧ R j ∧ (readC ∘ x) j ≠ readC (x i)) from fun h => ne' h.2),ite_self,add_zero]
  refine cost_test hv f loc deflt z' (best A subset_union_left 1 qa)
    (best B subset_union_right 2 qb) ⟨z,?_,?_⟩ ?_
  · intro i hi
    apply (ze i _).symm
    rcases mem_union.mp hi with h|h
    · rw [mem_singleton.mp h]; exact hty.symm
    · exact ne_of_mem_of_not_mem h ht
  · intro x hx
    have ex (i) (hi : i ∈ S) : readC (x i) = q i := by
      rw [hx i hi,ze _ (ne_of_mem_of_not_mem hi ht),rd]
    rw [opt]
    apply (mn (readC ∘ x) (mem_filter.mpr ⟨mem_univ _,fun i hi =>
      (ex i (mem_union_left _ hi)).trans (qa i hi),fun i hi =>
      (ex i (mem_union_right _ hi)).trans (qb i hi)⟩)).trans
    exact sum_le_sum fun i _ => Nat.le_add_right _ _
  · intro x xt xy ok
    have test (i) (h : tag (x i)) :
        (i = s → ¬ Last G S y a → readC (x i) = 1) ∧
        ∀ j ∈ G i, (j ∉ S → tag (x j)) ∧ (j = b → readC (x j) = 2) ∧
        (j = a → Last G S y a → readC (x j) = 1) := by
      have it : i ≠ t := by rintro rfl; rw [xt,zt] at h; exact (by unfold tag; decide : ¬ tag 0) h
      have e := ok i it
      unfold f at e
      by_cases chk : Check i x (x i)
      · exact chk h
      · simp [chk] at e
    have tagged {i} (p : Reach (under G S) i y) : tag (x i) := by
      refine Relation.ReflTransGen.head_induction_on p ?_ ?_
      · rw [xy,ze _ hty.symm]; exact (tag_code _ _).mpr hy
      · intro j k e _ ih
        exact ((test k ih).2 j (mem_sdiff.mp e).1).1 (mem_sdiff.mp e).2
    have pull {i} (p : Reach J s i) (it : i ≠ t) (r : Fin 3) (nr : r ≠ 0)
        (e : readC (x i) = r) : readC (x s) = r := by
      induction p with
      | refl => exact e
      | @tail j i p hj ih =>
        refine ih (by simpa using (mem_sdiff.mp hj).2) ?_
        by_contra hn
        have ex : ∃ j ∈ J i, R j ∧ (readC ∘ x) j ≠ readC (x i) :=
          ⟨j,hj,p,fun h => hn (h.trans e)⟩
        have z0 : L i (readC ∘ x) (readC (x i)) = 0 := (Nat.add_eq_zero_iff.mp (ok _ it)).1
        unfold L at z0
        rw [ite_eq_right (not_or.mpr ⟨it,by rw [e]; exact nr⟩),ite_eq_left ex] at z0
        split at z0 <;> omega
    have one : readC (x s) = 1 := by
      by_cases h : Last G S y a
      · obtain ⟨j,hj,p⟩ := h
        exact pull sa at' _ (by decide) (((test j (tagged p)).2 a hj).2.2 rfl ⟨j,hj,p⟩)
      · exact (test s (tagged (ay.resolve_left h).1)).1 rfl h
    obtain ⟨j,hj,p⟩ := by'
    have two := pull sb bt 2 (by decide) (((test j (tagged p)).2 b hj).2.1 rfl)
    omega

private def Live (G : Graph (Fin n)) (S : Finset (Fin n)) (y u : Fin n) :=
  u ∈ ancestors G S ∧ Reach (under G S) u y

-- Failure of the first removal rule places v either on a final path
-- to Y or in a family linked to an ancestor of Y outside S.
private theorem covered (hy : y ∉ S) (hv : v ∈ S)
    (h : ¬ DSep G {y} {v} (S \ {v})) :
    Last G S y v ∨ ∃ u, Live G S y u ∧ Touch G S u v := by
  classical
  by_contra hn
  obtain ⟨nl,no⟩ := not_or.mp hn
  let Q (i) := ∃ u, Live G S y u ∧ Link G S u i
  let P (i) := i ∉ S ∧ (Reach (under G S) i y ∨ Q i)
  have edge : Shut G S Q := by
    intro c hc j hj nj
    exact exists_congr fun u => and_congr_right fun h => Link.edge h.1 c hc j hj nj
  have eq (c) (hc : c ∈ ancestors G S) (i) (hi : i ∈ insert c (G c)) (ni : i ∉ S \ {v}) :
      P i ↔ Q c := by
    by_cases h : i ∈ S
    · have e : i = v := by_contra fun ne => ni (mem_sdiff.mpr ⟨h,by simp [ne]⟩)
      exact iff_of_false (fun hp => hp.1 h) (fun ⟨u,hu,l⟩ => no ⟨u,hu,c,l,e ▸ hi⟩)
    have e : Q i ↔ Q c := by
      rcases mem_insert.mp hi with rfl|he
      · rfl
      exact edge c hc i he h
    rw [← e]
    have mi : i ∈ ancestors G S := (insert_subset hc (fun _ he =>
      ancestors_parent_closed G S hc he)) hi
    exact ⟨fun hp => hp.2.elim (fun p => ⟨i,⟨mi,p⟩,fun _ _ g => g⟩) id,
      fun q => ⟨h,.inr q⟩⟩
  apply h
  refine sep_coloring P (by intro i hi; rw [mem_singleton.mp hi]; exact ⟨hy,.inl .refl⟩)
    (by intro i hi; rw [mem_singleton.mp hi]; exact fun e => e.1 hv) ?_
  intro c hc i hi ni j hj nj
  by_cases l : c ∈ ancestors G S
  · exact (eq _ l i hi ni).trans (eq _ l j hj nj).symm
  have cy : Reach (under G S) c y := by
    rw [union_assoc,show ({v} : Finset (Fin n)) ∪ (S \ {v}) = S by rw [singleton_union,← erase_eq,insert_erase hv]] at hc
    obtain ⟨d,hd,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    rcases mem_union.mp hd with e|e
    · rw [mem_singleton.mp e] at p
      exact (reach_cut_last p).resolve_right l
    exact (l ((mem_ancestors_iff_reaches _ _ _).mpr ⟨d,e,p⟩)).elim
  have all (k) (hk : k ∈ insert c (G c)) (nk : k ∉ S \ {v}) : P k := by
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨outside hy cy,.inl cy⟩
    have ne : k ≠ v := fun a => nl ⟨c,a ▸ e,cy⟩
    have ks : k ∉ S := fun a => nk (mem_sdiff.mpr ⟨a,by simp [ne]⟩)
    exact ⟨ks,.inl (cy.head (mem_sdiff.mpr ⟨e,ks⟩))⟩
  exact iff_of_true (all i hi ni) (all j hj nj)

private theorem Hard.cover (r : Hard G t y A B) (ab : Disjoint A B)
    (hy : y ∉ A ∪ B) (hv : v ∈ A) :
    Last G (A ∪ B) y v ∨ ∃ u, Live G (A ∪ B) y u ∧ Touch G (A ∪ B) u v := by
  apply covered hy (mem_union_left _ hv)
  rw [show (A ∪ B) \ {v} = (A \ {v}) ∪ B by
    ext i; by_cases e : i = v
    · simp [e,disjoint_left.mp ab hv]
    · simp [e]]
  exact (r v hv).1

-- At a sink the linked families cannot touch the other role or T.
-- Coloring just these families gives both tests of the second rule.
private theorem no_sink (hty : t ≠ y) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (ab : Disjoint A B) (hv : Works G t y A B) (r : Hard G t y A B) (ha : v ∈ A)
    (sink : ∀ c ∈ ancestors G (insert y (insert t (A ∪ B))), v ∉ G c) : False := by
  classical
  let S := A ∪ B
  let U := insert y (insert t S)
  have sub : S ⊆ U := (subset_insert _ _).trans (subset_insert _ _)
  have lift (c) (h : c ∈ ancestors G S) : c ∈ ancestors G U := by
    obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨i,sub hi,p⟩
  rcases r.cover ab hy ha with ⟨c,hc,p⟩|⟨u,⟨hu,uy⟩,tv⟩
  · exact sink c ((mem_ancestors_iff_reaches _ _ _).mpr ⟨y,mem_insert_self _ _,
      reach_mono (fun _ _ h => (mem_sdiff.mp h).1) p⟩) hc
  have lv : Link G S u v := by
    obtain ⟨c,l,e⟩ := tv
    rcases mem_insert.mp e with rfl|e
    · exact l
    exact (sink _ (lift _ (l.mem hu)) e).elim
  let P (i) := Link G S u i ∧ (i ∉ S ∨ i = v)
  have nt : ¬ P t := fun h => no_linkT hty ht hy hv hu uy h.1 .refl
  have nb (b) (hb : b ∈ B) : ¬ P b := fun h => h.2.elim
    (fun n => n (mem_union_right _ hb)) (fun e => disjoint_left.mp ab ha (e ▸ hb))
  have sep (X : Finset (Fin n)) (sx : X ⊆ insert t S) (nx : ∀ i ∈ X, ¬ P i) :
      DSep G X {v} (A \ {v}) := by
    apply DSep.symm
    refine sep_coloring P (by intro i hi; rw [mem_singleton.mp hi]; exact ⟨lv,.inr rfl⟩) nx ?_
    intro c hc i hi ni j hj nj
    have cu : c ∈ ancestors G (insert t S) := by
      obtain ⟨d,hd,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      refine (mem_ancestors_iff_reaches _ _ _).mpr ⟨d,?_,p⟩
      rcases mem_union.mp hd with e|e
      · rcases mem_union.mp e with e|e
        · rw [mem_singleton.mp e]; exact mem_insert_of_mem (mem_union_left _ ha)
        exact sx e
      exact mem_insert_of_mem (mem_union_left _ (mem_sdiff.mp e).1)
    by_cases hl : c ∈ ancestors G S
    · have iff (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A \ {v}) :
          P k ↔ Link G S u c := by
        have notb (l : Link G S u c) (h : k ∈ B) : False :=
          no_split hty ht hy ab hv hu uy ha h tv ⟨c,l,hk⟩
        rcases mem_insert.mp hk with rfl|e
        · refine ⟨And.left,fun l => ⟨l,?_⟩⟩
          by_cases a : k = v
          · exact .inr a
          exact .inl fun h => (mem_union.mp h).elim
            (fun x => nk (mem_sdiff.mpr ⟨x,by simp [a]⟩)) (notb l)
        · have ne : k ≠ v := fun g => sink _ (lift _ hl) (g ▸ e)
          refine ⟨fun h => (Link.edge hu c hl k e (h.2.resolve_right ne)).mp h.1,fun l => ?_⟩
          have ks : k ∉ S := fun h => (mem_union.mp h).elim
            (fun x => nk (mem_sdiff.mpr ⟨x,by simp [ne]⟩)) (notb l)
          exact ⟨(Link.edge hu c hl k e ks).mpr l,.inl ks⟩
      exact (iff i hi ni).trans (iff j hj nj).symm
    · have ct : Reach (under G S) c t := by
        obtain ⟨d,hd,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp cu
        rcases mem_insert.mp hd with rfl|h
        · exact (reach_cut_last p).resolve_right hl
        exact (hl ((mem_ancestors_iff_reaches _ _ _).mpr ⟨d,h,p⟩)).elim
      have neg (k) (hk : k ∈ insert c (G c)) : ¬ P k := by
        intro h
        apply no_linkT hty ht hy hv hu uy h.1
        rcases mem_insert.mp hk with rfl|e
        · exact ct
        have ne : k ≠ v := by
          intro a
          obtain ⟨d,hd,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp cu
          exact sink _ ((mem_ancestors_iff_reaches _ _ _).mpr ⟨d,mem_insert_of_mem hd,p⟩) (a ▸ e)
        exact ct.head (mem_sdiff.mpr ⟨e,h.2.resolve_right ne⟩)
      exact iff_of_false (neg i hi) (neg j hj)
  exact (r v ha).2 ⟨sep B (fun _ h => mem_insert_of_mem (mem_union_right _ h)) nb,
    sep {t} (singleton_subset_iff.mpr (mem_insert_self _ _)) (by simpa using nt)⟩

private theorem ancestry (hg : Acyclic G) (hty : t ≠ y) (ht : t ∉ A ∪ B)
    (hy : y ∉ A ∪ B) (ab : Disjoint A B) (hv : Works G t y A B)
    (r : Reduced G t y A B) (h : v ∈ A ∪ B) : Reach G v t ∨ Reach G v y := by
  classical
  obtain ⟨rank,hr⟩ := hg
  let K := (A ∪ B).filter fun i => ¬ (Reach G i t ∨ Reach G i y)
  by_contra hn
  obtain ⟨a,hk,hm⟩ := K.exists_max_image rank ⟨v,mem_filter.mpr ⟨h,hn⟩⟩
  obtain ⟨ha,na⟩ := mem_filter.mp hk
  have sink (c) (hc : c ∈ ancestors G (insert y (insert t (A ∪ B)))) (e : a ∈ G c) : False := by
    obtain ⟨z,hz,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    have q : Reach G a z := p.head e
    rcases mem_insert.mp hz with rfl|hz
    · exact na (.inr q)
    rcases mem_insert.mp hz with rfl|hz
    · exact na (.inl q)
    exact (not_lt_of_ge (hm z (mem_filter.mpr ⟨hz,fun g => na (g.imp
      (fun l => q.trans l) (fun l => q.trans l))⟩))) ((hr c a e).trans_le (reach_rank hr p))
  rcases mem_union.mp ha with ha|ha
  · exact no_sink hty ht hy ab hv r.1 ha sink
  rw [union_comm A B] at ht hy sink
  exact no_sink hty ht hy ab.symm hv.flip r.2 ha sink

private theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

private structure Facts (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop where
  ac : Acyclic G
  ty : t ≠ y
  ht : t ∉ A ∪ B
  hy : y ∉ A ∪ B
  ab : Disjoint A B
  hv : Works G t y A B
  red : Reduced G t y A B

private theorem Facts.flip (h : Facts G t y A B) : Facts G t y B A :=
  ⟨h.ac,h.ty,by rw [union_comm]; exact h.ht,by rw [union_comm]; exact h.hy,
    h.ab.symm,h.hv.flip,h.red.2,h.red.1⟩

private theorem Facts.cut (h : Facts G t y A B) (p : Reach (under G (A ∪ B)) u y) :
    Reach (under G {t}) u y := by
  have e : ¬ Reach (under G (A ∪ B)) t y := fun q =>
    no_directed_path_avoiding_sets h.ac h.ty h.ht h.hy h.hv ((mem_ancestors_singleton_iff _ _ _).mpr q)
  have q := reach_under_of_no_through {t} p (fun i hi hp => e (mem_singleton.mp hi ▸ hp.2))
  exact reach_mono (fun _ _ he =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp he).1).1,(mem_sdiff.mp he).2⟩) q

private def Feeds (G : Graph (Fin n)) (S : Finset (Fin n)) (t y : Fin n)
    (D : Finset (Fin n)) (i : Fin n) :=
  ∃ a ∈ D, Reach (under G {t}) i a ∧ Last G S y a

private theorem Feeds.back {D : Finset (Fin n)} (h : Feeds G S t y D v)
    (p : Reach (under G {t}) u v) : Feeds G S t y D u := by
  obtain ⟨a,ha,q,l⟩ := h
  exact ⟨a,ha,p.trans q,l⟩

private theorem Facts.toY (h : Facts G t y A B) {D : Finset (Fin n)} (hd : D ⊆ A ∪ B)
    (f : Feeds G (A ∪ B) t y D u) :
    u ∈ ancestors (under G {t}) (A ∪ B) ∧ Reach (under G {t}) u y := by
  obtain ⟨a,ha,p,j,e,q⟩ := f
  exact ⟨(mem_ancestors_iff_reaches _ _ _).mpr ⟨a,hd ha,p⟩,
    p.trans ((h.cut q).head (mem_sdiff.mpr ⟨e,fun g => h.ht (mem_singleton.mp g ▸ hd ha)⟩))⟩

private theorem Facts.noT (h : Facts G t y A B) (hs : u ∈ ancestors (under G {t}) (A ∪ B))
    (hy : Reach (under G {t}) u y) (ht : Reach G u t) : False := by
  have jt : Reach (under G {t}) u t := by
    obtain ⟨r,hr⟩ := h.ac
    exact reach_under_of_rank hr _ ht (fun v hv => .inl (by rw [mem_singleton.mp hv]))
  exact no_common_source h.ac h.ty h.hv u
    ⟨(mem_ancestors_singleton_iff _ _ _).mpr jt,hs,(mem_ancestors_singleton_iff _ _ _).mpr hy⟩

private theorem Facts.excl (h : Facts G t y A B) (f : Feeds G (A ∪ B) t y A u) :
    ¬ Reach G u t ∧ ¬ Feeds G (A ∪ B) t y B u := by
  obtain ⟨hs,hy⟩ := h.toY subset_union_left f
  refine ⟨h.noT hs hy,?_⟩
  obtain ⟨a,ha,p,l⟩ := f
  rintro ⟨b,hb,q,k⟩
  exact no_fork h.ty h.ht h.hy h.ab h.hv ha hb p q (.inl l) k

private theorem Facts.classify (h : Facts G t y A B) (hc : c ∈ ancestors G (A ∪ B)) :
    Reach G c t ∨ Feeds G (A ∪ B) t y A c ∨ Feeds G (A ∪ B) t y B c := by
  classical
  by_cases ct : Reach G c t
  · exact .inl ct
  right
  let S := A ∪ B
  let J := under G {t}
  obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  have ay := (ancestry h.ac h.ty h.ht h.hy h.ab h.hv h.red ha).resolve_left
    (fun e => ct (p.trans e))
  have cut {v} (q : Reach G c v) : Reach J c v :=
    reach_under_of_no_through _ q (fun i hi e => ct (mem_singleton.mp hi ▸ e.1))
  let K := S.filter fun i => Reach G c i ∧ Reach G i y
  obtain ⟨rank,hr⟩ := h.ac
  obtain ⟨d,hd,mx⟩ := K.exists_max_image rank ⟨a,mem_filter.mpr ⟨ha,p,ay⟩⟩
  obtain ⟨ds,cd,dy⟩ := mem_filter.mp hd
  have last : Last G S y d := by
    rcases dy.cases_head with rfl|⟨i,e,q⟩
    · exact (h.hy ds).elim
    refine ⟨i,e,reach_under_of_no_through _ q ?_⟩
    rintro j hj ⟨ij,jy⟩
    exact (not_lt_of_ge (mx j (mem_filter.mpr ⟨hj,cd.trans (ij.head e),jy⟩)))
      ((hr i d e).trans_le (reach_rank hr ij))
  rcases mem_union.mp ds with da|db
  · exact .inl ⟨d,da,cut cd,last⟩
  · exact .inr ⟨d,db,cut cd,last⟩

private theorem Facts.step (h : Facts G t y A B) (hc : c ∈ ancestors G (A ∪ B))
    (he : u ∈ G c) (ne : u ≠ t) :
    Feeds G (A ∪ B) t y A u ↔ Feeds G (A ∪ B) t y A c := by
  have e : Reach (under G {t}) u c := .single (mem_sdiff.mpr ⟨he,by simpa using ne⟩)
  refine ⟨fun f => ?_,fun f => f.back e⟩
  rcases h.classify hc with p|p|p
  · exact ((h.excl f).1 (p.head he)).elim
  · exact p
  · exact ((h.excl f).2 (p.back e)).elim

private theorem Facts.first (h : Facts G t y A B) (l : Live G (A ∪ B) y u) :
    ∃ a ∈ A ∪ B, Link G (A ∪ B) u a ∧ Reach (under (under G {t}) (A ∪ B)) u a := by
  classical
  let S := A ∪ B
  let J := under (under G {t}) S
  let K := (ancestors G S).filter fun i => Link G S u i ∧ Reach J u i
  obtain ⟨rank,hr⟩ := h.ac
  obtain ⟨a,ha,mx⟩ := K.exists_max_image rank
    ⟨u,mem_filter.mpr ⟨l.1,fun _ _ e => e,.refl⟩⟩
  obtain ⟨hu,lk,p⟩ := mem_filter.mp ha
  refine ⟨a,?_,lk,p⟩
  by_contra na
  have at' : a ≠ t := by
    rintro rfl
    exact no_linkT h.ty h.ht h.hy h.hv l.1 l.2 lk .refl
  obtain ⟨d,hd,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp hu
  rcases q.cases_head with rfl|⟨i,e,r⟩
  · exact na hd
  have hi := (mem_ancestors_iff_reaches _ _ _).mpr ⟨d,hd,r⟩
  have ai : a ∈ J i := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨e,by simpa using at'⟩,na⟩
  exact (not_lt_of_ge (mx i (mem_filter.mpr ⟨hi,(Link.edge l.1 i hi a e na).mp lk,p.tail ai⟩)))
    (hr i a e)

-- Every remaining member of A feeds a final input of A. Linkage to a
-- family on the outcome side suffices, even when the member is a collider.
private theorem Facts.own (h : Facts G t y A B) (ha : v ∈ A) :
    Feeds G (A ∪ B) t y A v := by
  rcases h.red.1.cover h.ab h.hy ha with e|⟨u,l,touch⟩
  · exact ⟨v,ha,.refl,e⟩
  obtain ⟨a,hs,la,ua⟩ := h.first l
  have aa : a ∈ A := (mem_union.mp hs).resolve_right (fun hb =>
    no_split h.ty h.ht h.hy h.ab h.hv l.1 l.2 ha hb touch ⟨a,la,mem_insert_self _ _⟩)
  have sa := reach_mono (sub_under _ _) ua
  have fu : Feeds G (A ∪ B) t y A u := by
    rcases h.classify l.1 with p|p|⟨b,hb,sb,k⟩
    · exact (h.noT ((mem_ancestors_iff_reaches _ _ _).mpr ⟨a,hs,sa⟩) (h.cut l.2) p).elim
    · exact p
    exact (no_fork h.ty h.ht h.hy h.ab h.hv aa hb sa sb (.inr ⟨l.2,ua⟩) k).elim
  let P := Feeds G (A ∪ B) t y A
  have cl : Shut G (A ∪ B) (fun i => Link G (A ∪ B) u i ∧ P i) := by
    intro i hi j hj nj
    dsimp only
    rw [← Link.edge l.1 i hi j hj nj]
    apply and_congr_right
    intro lj
    have jt : j ≠ t := by
      rintro rfl
      exact no_linkT h.ty h.ht h.hy h.hv l.1 l.2 lj .refl
    exact h.step hi hj jt
  obtain ⟨c,lc,e⟩ := touch
  have fc := (lc _ cl ⟨fun _ _ e => e,fu⟩).2
  rcases mem_insert.mp e with rfl|e
  · exact fc
  exact (h.step (lc.mem l.1) e (ne_of_mem_of_not_mem (mem_union_left _ ha) h.ht)).mpr fc

private theorem Facts.other (h : Facts G t y A B) (hb : v ∈ B) :
    Feeds G (A ∪ B) t y B v := by
  rw [union_comm]
  exact h.flip.own hb

private theorem Facts.separate (h : Facts G t y A B) (Z : Finset (Fin n))
    (hz : Z ⊆ {t}) (add : t ∈ ancestors G (A ∪ B) → t ∈ Z) :
    DSep G A B Z := by
  let P := Feeds G (A ∪ B) t y A
  refine sep_coloring P (fun _ hi => h.own hi) (fun _ hi f => (h.excl f).2 (h.other hi)) ?_
  intro c hc i hi ni j hj nj
  by_cases cs : c ∈ ancestors G (A ∪ B)
  · have eq (k) (hk : k ∈ insert c (G c)) (nk : k ∉ Z) : P k ↔ P c := by
      rcases mem_insert.mp hk with rfl|e
      · rfl
      exact h.step cs e (by rintro rfl; exact nk (add (ancestors_parent_closed _ _ cs e)))
    exact (eq i hi ni).trans (eq j hj nj).symm
  · have ct : Reach G c t := by
      obtain ⟨v,hm,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      rcases mem_union.mp hm with hs|hs
      · exact (cs ((mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hs,p⟩)).elim
      exact mem_singleton.mp (hz hs) ▸ p
    have neg (k) (hk : k ∈ insert c (G c)) : ¬ P k := by
      intro f
      apply (h.excl f).1
      rcases mem_insert.mp hk with rfl|e
      · exact ct
      · exact ct.head e
    exact iff_of_false (neg i hi) (neg j hj)

variable {Z : Finset (Fin n)}
private theorem sep_by_ancestors
    (neg : ∀ i ∈ A, ¬ Reach G i t)
    (closed : ∀ c ∈ ancestors G (A ∪ Z), ¬ Reach G c t →
      ∀ i ∈ G c, ¬ Reach G i t) : DSep G {t} A Z := by
  refine sep_coloring (fun i => Reach G i t) ?_ neg ?_
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact .refl
  intro c hc i hi _ j hj _
  by_cases h : Reach G c t
  · have all (k) (hk : k ∈ insert c (G c)) : Reach G k t := by
      rcases mem_insert.mp hk with rfl | hk
      · exact h
      · exact h.head hk
    exact iff_of_true (all _ hi) (all _ hj)
  · have ca : c ∈ ancestors G (A ∪ Z) := by
      rw [union_assoc] at hc
      obtain ⟨u,hu,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      rcases mem_union.mp hu with hu | hu
      · obtain rfl := mem_singleton.mp hu
        exact (h p).elim
      exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨u,hu,p⟩
    have none (k) (hk : k ∈ insert c (G c)) : ¬ Reach G k t := by
      rcases mem_insert.mp hk with rfl | hk
      · exact h
      · exact closed c ca h k hk
    exact iff_of_false (none _ hi) (none _ hj)

-- The common-ancestor argument for marginal separation in Shape14,
-- with a set as the second endpoint.
private theorem marginal_sep (h : ∀ i, Reach G i t → i ∉ ancestors G A) :
    DSep G {t} A ∅ := by
  apply sep_by_ancestors
  · exact fun i hi p => h i p (seed_mem_ancestors _ _ hi)
  rw [union_empty]
  exact fun c hc _ i hi p => h i p (ancestors_parent_closed _ _ hc hi)

private theorem out_bridge (ny : y ∉ A) (ht : t ∈ ancestors G A)
    (hf : ¬ DSep G {y} {t} A) :
    ∃ u, u ∉ A ∧ Reach (under G (A)) u y ∧
      ∀ P, P t → ClosedOn G (A) P → P u := by
  classical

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
    exact hy _ ny .refl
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

-- When t reaches A ∪ B, any common source of t and y in G[under t]
-- either also reaches A there, or reaches both endpoints avoiding A ∪ B.
-- In the latter case the source itself joins the two paths inside An(A ∪ B).
private theorem under_sep (hG : Acyclic G) (hty : t ≠ y) (nt : t ∉ A ∪ B) (ny : y ∉ A ∪ B)
    (hv : Works G t y A B)
    (ht : t ∈ ancestors G (A ∪ B)) : DSep (under G {t}) {t} {y} ∅ := by
  apply marginal_sep
  intro i it' iy
  have no : i ∉ ancestors (under G {t}) (A ∪ B) :=
    fun ia => no_common_source hG hty hv i
      ⟨(mem_ancestors_singleton_iff _ _ _).mpr it',ia,iy⟩
  have ia : i ∈ ancestors G (A ∪ B) := by
    obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ht
    exact (mem_ancestors_iff_reaches _ _ _).mpr
      ⟨a,ha,(reach_mono (sub_under _ _) it').trans p⟩
  have avoid {v : Fin n} (p : Reach (under G {t}) i v) :
      Reach (under G (A ∪ B)) i v := by
    have path := (reach_cut_last (Z := (A ∪ B)) p).resolve_right no
    refine reach_mono ?_ path
    intro c j hj
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hj).1).1,(mem_sdiff.mp hj).2⟩
  exact no_color_bridge hty nt ny hv ((mem_ancestors_singleton_iff _ _ _).mpr (avoid it')) ia
    (avoid ((mem_ancestors_singleton_iff _ _ _).mp iy)) (fun _ h _ => h)

private theorem Facts.upstream (h : Facts G t y A B) (ht : t ∉ ancestors G (A ∪ B)) :
    t ∉ ancestors G {y} ∧ DSep G {t} A ∅ := by
  constructor
  · intro ty
    exact no_directed_path_avoiding_sets h.ac h.ty h.ht h.hy h.hv
      ((mem_ancestors_singleton_iff _ _ _).mpr
        ((reach_cut_last ((mem_ancestors_singleton_iff _ _ _).mp ty)).resolve_right ht))
  · apply marginal_sep
    intro i it ia
    obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ia
    have q : Reach (under G {t}) i a := by
      apply reach_under_of_no_through _ p
      rintro j hj ⟨_,r⟩
      rw [mem_singleton.mp hj] at r
      exact ht ((mem_ancestors_iff_reaches _ _ _).mpr ⟨a,mem_union_left _ ha,r⟩)
    exact (h.excl ((h.own ha).back q)).1 it

private theorem criterion_reduced (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (r : Reduced G t y (R 2) (R 3)) : C.HoldsSets G R := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have h : Facts G t y (R 2) (R 3) := by
    refine ⟨hG,ty,by simp [ta,tb],by simp [ya,yb],ab,?_,r⟩
    intro card M x
    rw [← eval_score hr,hv card M x]
  simp [C,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome]
  by_cases ht : t ∈ ancestors G (R 2 ∪ R 3)
  · have sep : DSep G {t} {y} (R 2 ∪ R 3) := by
      apply DSep.symm
      by_contra hn
      obtain ⟨u,_,p,q⟩ := out_bridge h.hy ht hn
      exact no_color_bridge ty h.ht h.hy h.hv (seed_mem_ancestors _ _ (mem_singleton_self t))
        ht p q
    exact .inr (.inr (.inr (.inr ⟨under_sep hG ty h.ht h.hy h.hv ht,
      h.separate _ Subset.rfl (fun _ => mem_singleton_self _),sep⟩)))
  · have ht' : t ∉ ancestors G (R 3 ∪ R 2) := by rw [union_comm]; exact ht
    obtain ⟨nt,st⟩ := h.upstream ht
    exact .inl ⟨.inr ⟨(h.flip.upstream ht').2,h.separate _ (empty_subset _) (fun e => (ht e).elim)⟩,
      nt,.inl st⟩

end Obstacles

theorem necessary : Formula.SetNecessary F (C.pruned D) := by
  intro n G hG R t y hr hv
  exact reduce_necessary hG (fun _ h v r => criterion_reduced hG h v r) hr hv


end Aux09

namespace GraphFacts
open IdTheory.SetTools IdTheory.SetTools.Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι} {X Y Z L U : Finset ι}

theorem ofSep (h : DSep G X Y Z) :
    Painting G (ancestors G (X ∪ Y ∪ Z)) X Y Z := by
  let A := ancestors G (X ∪ Y ∪ Z)
  let R := (addNeighbours G A Z)^[Fintype.card ι] (X \ Z)
  have hR : X \ Z ⊆ R :=
    subset_iterate_finset (addNeighbours G A Z) (fun _ => subset_union_left) _ _
  have hd : Disjoint R (Y \ Z) := h.1
  have hcl : addNeighbours G A Z R = R :=
    iterate_finset_fixed _ (fun _ => subset_union_left) _
  refine ⟨fun i => i ∈ R,fun i hi he => hR (mem_sdiff.mpr ⟨hi,he⟩),
    fun j hj he u => disjoint_left.mp hd u (mem_sdiff.mpr ⟨hj,he⟩),?_⟩
  intro k hk i hi j hj a b
  have step (u) (hu : u ∈ insert k (G k)) (v) (hv : v ∈ insert k (G k))
      (hne : v ∉ Z) (hru : u ∈ R) : v ∈ R := by
    by_cases e : u = v
    · exact e ▸ hru
    rw [← hcl]
    have hs : insert k (G k) ⊆ A := insert_subset hk (paClosed G _ hk)
    refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hne,u,hru,hs hu,hs hv,?_⟩)
    rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
    · exfalso
      exact False.elim (by contradiction)
    · exact .inl hv
    · exact .inr (.inl hu)
    · exact .inr (.inr ⟨_,hk,hu,hv⟩)
  exact ⟨step i hi j hj b,step j hj i hi a⟩

theorem ancMon (h : X ⊆ ancestors G Y) : ancestors G X ⊆ ancestors G Y := by
  intro i hi
  obtain ⟨j,hj,hij⟩ := anc_iff_reaches.mp hi
  obtain ⟨k,hk,hjk⟩ := anc_iff_reaches.mp (h hj)
  exact anc_iff_reaches.mpr ⟨k,hk,hij.trans hjk⟩

theorem paintSep (h : Painting G L X Y Z) (hs : ancestors G (X ∪ Y ∪ Z) ⊆ L) :
    DSep G X Y Z := by
  obtain ⟨P,x,y,k⟩ := h
  have h' : Painting G (ancestors G (X ∪ Y ∪ Z)) X Y Z :=
    ⟨P,x,y,fun i hi => k i (hs hi)⟩
  refine ⟨paintedSep h',paintedSep ?_⟩
  rw [union_comm Y X]
  exact mirror h'


theorem part (h : DSep G X Y Z) (hu : U ⊆ Y) : DSep G X U Z := by
  obtain ⟨P,x,y,k⟩ := ofSep h
  refine paintSep (L := ancestors G (X ∪ Y ∪ Z))
    ⟨P,x,fun j hj => y _ (hu hj),k⟩ ?_
  exact ancMon ((union_subset_union (union_subset_union Subset.rfl hu) Subset.rfl).trans (ancSelf _ _))

theorem indep (hg : Acyclic G) (h : DSep G X Y Z) : Indep G X Y Z := by
  intro i hi j hj M
  have hs := part ((part h.symm (singleton_subset_iff.mpr hi)).symm)
    (singleton_subset_iff.mpr hj)
  have he := IdTheory.SetTools.markov hg M hs (fun _ => 0)
  unfold cond at he
  rw [div_eq_div_iff (IdTheory.SetTools.massPos M _ _) (IdTheory.SetTools.massPos M _ _)] at he
  unfold cross mass
  simp only [singleton_union] at he ⊢
  exact sub_eq_zero.mpr he

theorem compose (hg : Acyclic G) (h : DSep G X Y Z) (k : DSep G X U Z) :
    DSep G X (Y ∪ U) Z := by
  apply complete hg
  intro i hi j hj M
  exact (mem_union.mp hj).elim (fun e => indep hg h i hi j e M)
    (fun e => indep hg k i hi j e M)

theorem weakUnion (h : DSep G X (Y ∪ U) Z) : DSep G X Y (U ∪ Z) := by
  refine ⟨sepMoveDir h.1 ?_ Subset.rfl subset_union_left subset_union_right,
    sepMoveDir h.2 ?_ subset_union_left Subset.rfl subset_union_right⟩ <;>
    simp only [union_assoc,union_left_comm,union_comm]

theorem subgraph {J : Graph ι} (hs : J.Sub G) (h : DSep G X Y Z) : DSep J X Y Z := by
  have ha {S : Finset ι} : ancestors J S ⊆ ancestors G S := by
    intro i hi
    obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hi
    exact anc_iff_reaches.mpr ⟨j,hj,reaches_sub hs p⟩
  apply transferSep h
  intro i j _ _ he
  refine ⟨ha he.1,ha he.2.1,?_⟩
  rcases he.2.2 with e|e|⟨c,hc,e,f⟩
  · exact .inl (hs i e)
  · exact .inr (.inl (hs j e))
  · exact .inr (.inr ⟨c,ha hc,hs c e,hs c f⟩)

theorem not_ancestor {t : ι} (h : DSep G {t} Y ∅) : t ∉ ancestors G Y := by
  intro ht
  obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp ht
  have hd := part h (singleton_subset_iff.mpr hj)
  exact not_sep_of_common_source G G (fun _ => Subset.rfl) t j ∅
    (notMem_empty _) (notMem_empty _) (fun _ _ _ => notMem_empty _)
    t .refl p hd
end GraphFacts

namespace Aux09
section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {R : Fin 4 → Finset (Fin n)}
/-- The two alternatives established by the reduced-case proof of Shape09. -/
theorem strong_reduced (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) :
    (t ∉ ancestors G {y} ∧ DSep G (R 2) {t} ∅ ∧ DSep G (R 2) (R 3) ∅) ∨
    (DSep (under G {t}) {t} {y} ∅ ∧ DSep G (R 2) (R 3) {t} ∧
      DSep G {t} {y} (R 2 ∪ R 3)) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have h : Facts G t y (R 2) (R 3) := by
    refine ⟨hg,ty,by simp [ta,tb],by simp [ya,yb],ab,?_,red⟩
    intro card M x
    rw [← eval_score hr,hv card M x]
  by_cases ht : t ∈ ancestors G (R 2 ∪ R 3)
  · have sep : DSep G {t} {y} (R 2 ∪ R 3) := by
      apply DSep.symm
      by_contra hn
      obtain ⟨u,_,p,q⟩ := out_bridge h.hy ht hn
      exact no_color_bridge ty h.ht h.hy h.hv (seed_mem_ancestors _ _ (mem_singleton_self t))
        ht p q
    exact .inr ⟨under_sep hg ty h.ht h.hy h.hv ht,
      h.separate _ Subset.rfl (fun _ => mem_singleton_self _),sep⟩
  · obtain ⟨nt,st⟩ := h.upstream ht
    exact .inl ⟨nt,st.symm,h.separate _ (empty_subset _) (fun e => (ht e).elim)⟩
end
end Aux09

section ThirdStep
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem to09 {card : Fin n → ℕ} (hg : Acyclic G) (hr : Binding R t y)
    (hb : DSep G {t} (R 3) ∅) (M : Model G (fun i => Fin (card i)))
    (x : ∀ i, Fin (card i)) :
    (Aux11.F.bindSets R).eval M.joint x = (Aux09.F.bindSets R).eval M.joint x := by
  simp only [Aux11.F,Aux09.F,Formula.bindSets,SetFormula.eval_sum,SetFormula.eval_mul,
    SetFormula.eval_prob,biUnion_insert,biUnion_empty,singleton_biUnion]
  refine sum_congr rfl fun z _ => ?_
  have e := SetTools.markov hg M hb.symm z
  rw [union_empty] at e
  rw [hr.treatment,e]

private theorem nine_drop (i : Fin 2) (v : Fin n)
    (hd : (Aux09.D i).HoldsSets G (isolateRole R i v)) :
    (D_3 i).HoldsSets G (isolateRole R i v) := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact hd
  · simp only [Aux09.D,D_3,Matrix.cons_val_one,Matrix.cons_val_zero,Crit.HoldsSets] at hd ⊢
    exact hd.elim Or.inr (fun h => Or.inl h.1)

private theorem separated_B_remove (hb : DSep G {t} (R 3) ∅) (i : Fin 2) (v : Fin n) :
    DSep G {t} (remove R i v 3) ∅ := by
  apply GraphFacts.part hb
  by_cases he : (3 : Fin 4) = i.succ.succ
  · rw [remove,Function.update_apply,if_pos he,he]
    exact sdiff_subset
  · rw [remove,Function.update_of_ne he]

private theorem nine_reduced_to_three (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Aux09.F.bindSets R) t y)
    (hb : DSep G {t} (R 3) ∅) (red : Aux09.Reduced G t y (R 2) (R 3)) :
    C_3.HoldsSets G R := by
  obtain h|h := Aux09.strong_reduced hg hr hv red
  · simp only [C_3,Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,
      List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty,
      hr.treatment,hr.outcome,mem_singleton,exists_eq_left] 
    exact .inr (.inr (.inl h))
  · have sub : (under G {t}).Sub G := fun _ _ e => (mem_sdiff.mp e).1
    have hc : DSep (under G {t}) {t} {y} (R 3) := by
      simpa only [union_empty] using
        GraphFacts.weakUnion (GraphFacts.compose (SetTools.acyclic_subgraph hg sub)
          h.1 (GraphFacts.subgraph sub hb))
    simp only [C_3,Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,
      List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty,
      hr.treatment,hr.outcome,mem_singleton,exists_eq_left]
    exact .inr (.inr (.inr (.inr (.inl
      ⟨GraphFacts.not_ancestor hb,hc.symm,h.2.2.symm,h.2.1⟩))))

/-- Necessity for the third simplified formula when T and B are marginally
    separated. Both summed roles remain arbitrary finite sets. -/
theorem Aux11.necessary_separated_B (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Aux11.F.bindSets R) t y)
    (hb : DSep G {t} (R 3) ∅) : H_3 n G R := by
  have hn : SetFormula.ValidAll G (Aux09.F.bindSets R) t y := by
    intro card M x
    exact (to09 hg hr hb M x).symm.trans (hv card M x)
  clear hv
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (Aux09.D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply GraphCond.Pruned.step R i v hin (nine_drop i v hd)
      refine ih _ ((size_remove i v hin).trans_eq hm)
        (Probability.binding_remove hr i v) (separated_B_remove hb i v) ?_ rfl
      intro card M x
      rw [← Aux09.removal_preserves hg hr i v hin hd,hn card M x]
    · apply GraphCond.Pruned.base
      left
      apply nine_reduced_to_three hg hr hn hb
      constructor
      · intro v hin
        exact not_or.mp (fun hd => rem ⟨0,v,hin,(Aux09.dropA_iff G hr v).mpr hd⟩)
      · intro v hin
        exact not_or.mp (fun hd => rem ⟨1,v,hin,(Aux09.dropB_iff G hr v).mpr hd⟩)

/-- The third branch of H, including arbitrary A and empty B. -/
theorem necessary_of_third_step_separated_B (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hw : W_3.HoldsSets G R) (hb : DSep G {t} (R 3) ∅) : H n G R := by
  apply GraphCond.Pruned.base
  right
  right
  right
  refine ⟨hw,?_⟩
  rw [regroup_id]
  apply Aux11.necessary_separated_B hg hr ?_ hb
  intro card M x
  exact (to11 M hg hr hw x).symm.trans (hv card M x)

end ThirdStep

namespace Aux11
section Removals
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

noncomputable def score (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x,
    cond P A {t} z * (cond P B ∅ z * cond P {y} (A ∪ B) z)

private theorem eval_score {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = score P t y (R 2) (R 3) x := by
  simp only [F,Formula.bindSets,SetFormula.eval_sum,SetFormula.eval_mul,
    SetFormula.eval_prob,biUnion_insert,singleton_biUnion,biUnion_empty,
    hr.treatment,hr.outcome,score]
  unfold off
  apply sum_congr _ (fun _ _ => rfl)
  ext
  simp only [mem_filter]

private theorem delA (hg : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G {y} {v} (A ∪ B) ∨ DSep G B {v} A ∧ DSep G {t} {v} A)
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) B x = score M.joint t y A B x := by
  have vt : v ∉ ({t} : Finset (Fin n)) := by simp [ht]
  have vy : v ∉ ({y} : Finset (Fin n)) := by simp [hy]
  have vu : v ∉ A ∪ B := by simp [ha,hb]
  unfold score
  rw [insert_union,sum_off_insert vu]
  refine sum_congr rfl fun z _ => ?_
  simp only [Aux09.const_cond M.joint hb (notMem_empty v)]
  rcases hd with h|⟨u,w⟩
  · have he (q : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v (A ∪ B)) q = cond M.joint {y} (A ∪ B) q :=
      SetTools.markov hg M h q
    simp only [he,Aux09.const_cond M.joint vy vu,← sum_mul,
      Aux09.sum_cond_added _ _ _ ha vt]
  · have he (q : ∀ i, Fin (card i)) :
        cond M.joint {v} (A ∪ {t}) q = cond M.joint {v} (A ∪ B) q := by
      rw [union_comm A,union_comm A]
      exact (SetTools.markov hg M w.symm q).trans (SetTools.markov hg M u.symm q).symm
    simp only [Aux09.chain M A {t} v,he,Aux09.const_cond M.joint ha vt]
    rw [← Aux09.tot M {y} _ vy vu z,mul_sum,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

private theorem delB (hg : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G A {v} B ∨ DSep G {y} {v} (A ∪ B))
    (x : ∀ i, Fin (card i)) :
    score M.joint t y A (insert v B) x = score M.joint t y A B x := by
  have vt : v ∉ ({t} : Finset (Fin n)) := by simp [ht]
  have vy : v ∉ ({y} : Finset (Fin n)) := by simp [hy]
  have vu : v ∉ A ∪ B := by simp [ha,hb]
  unfold score
  rw [union_insert,sum_off_insert vu]
  refine sum_congr rfl fun z _ => ?_
  simp only [Aux09.const_cond M.joint ha vt]
  rcases hd with h|h
  · have he (q : ∀ i, Fin (card i)) :
        cond M.joint {v} B q = cond M.joint {v} (A ∪ B) q :=
      (SetTools.markov hg M h.symm q).symm
    simp only [Aux09.chain M B ∅ v,union_empty,he,Aux09.const_cond M.joint hb (notMem_empty v)]
    rw [← Aux09.tot M {y} _ vy vu z,mul_sum,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · have he (q : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v (A ∪ B)) q = cond M.joint {y} (A ∪ B) q :=
      SetTools.markov hg M h q
    simp only [he,Aux09.const_cond M.joint vy vu,← mul_sum,← sum_mul,
      Aux09.sum_cond_added _ _ _ hb (notMem_empty v)]

variable {R : Fin 4 → Finset (Fin n)}
private theorem dropB_iff (hr : Binding R t y) (v : Fin n) :
    (D_3 1).HoldsSets G (isolateRole R 1 v) ↔
    DSep G (R 2) {v} (R 3 \ {v}) ∨ DSep G {y} {v} (R 2 ∪ (R 3 \ {v})) := by
  have h0 : isolateRole R 1 v 0 = {t} := (Probability.binding_remove hr 1 v).treatment
  have h1 : isolateRole R 1 v 1 = {y} := (Probability.binding_remove hr 1 v).outcome
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D_3,Crit.HoldsSets,Mut.graphSets,roleUnion,h0,h1,h2,h3,h4]

/-- Every removal allowed inside H_3 preserves the third formula. -/
theorem removal_preserves (hg : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hin : v ∈ R i.succ.succ)
    (hd : (D_3 i).HoldsSets G (isolateRole R i v))
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_score hr,eval_score (Probability.binding_remove hr i v)]
  obtain ⟨_,hta,htb,hya,hyb,hab⟩ := Aux09.apart hr
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · change v ∈ R 2 at hin
    change score _ _ _ _ _ _ =
      score _ _ _ (Function.update R 2 (R 2 \ {v}) 2) (Function.update R 2 (R 2 \ {v}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have hd' : (Aux09.D 0).HoldsSets G (isolateRole R 0 v) := hd
    have hh := delA hg M (by simp : v ∉ R 2 \ {v}) (disjoint_left.mp hab hin)
      (ne_of_mem_of_not_mem hin hta) (ne_of_mem_of_not_mem hin hya)
      ((Aux09.dropA_iff G hr v).mp hd') x
    rwa [← erase_eq,insert_erase hin,erase_eq] at hh
  · change v ∈ R 3 at hin
    change score _ _ _ _ _ _ =
      score _ _ _ (Function.update R 3 (R 3 \ {v}) 2) (Function.update R 3 (R 3 \ {v}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have hh := delB hg M (disjoint_left.mp hab.symm hin) (by simp : v ∉ R 3 \ {v})
      (ne_of_mem_of_not_mem hin htb) (ne_of_mem_of_not_mem hin hyb)
      ((dropB_iff hr v).mp hd) x
    rwa [← erase_eq,insert_erase hin,erase_eq] at hh
end Removals
end Aux11

namespace Aux11
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- No further removal inside the third branch is available. -/
def Reduced (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) : Prop :=
  ∀ i : Fin 2, ∀ v ∈ R i.succ.succ,
    ¬ (D_3 i).HoldsSets G (isolateRole R i v)

/-- The unresolved part of the third branch has a reduced binding and a
    marginal connection between T and B. -/
theorem reduce_necessary (hg : Acyclic G)
    (residual : ∀ S : Fin 4 → Finset (Fin n), Binding S t y →
      SetFormula.ValidAll G (F.bindSets S) t y → Reduced G S →
      ¬ DSep G {t} (S 3) ∅ → H_3 n G S)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    H_3 n G R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases hb : DSep G {t} (R 3) ∅
    · exact necessary_separated_B hg hr hv hb
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D_3 i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply GraphCond.Pruned.step R i v hin hd
      refine ih _ ((size_remove i v hin).trans_eq hm)
        (Probability.binding_remove hr i v) ?_ rfl
      intro card M x
      rw [← removal_preserves hg hr i v hin hd,hv card M x]
    · exact residual R hr hv (fun i v hin hd => rem ⟨i,v,hin,hd⟩) hb

end
end Aux11

/-- A decomposition of the remaining proof into two reduced-case lemmas.
    The first concerns the third simpler formula; the second has none of
    the three whole-role simplification independences. -/
theorem necessary_of_final_cases
    (thirdResidual : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (Aux11.F.bindSets R) t y → Aux11.Reduced G R →
      ¬ DSep G {t} (R 3) ∅ → H_3 n G R)
    (ratioResidual : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Reduced G R →
      ¬ W_1.HoldsSets G R → ¬ W_2.HoldsSets G R → ¬ W_3.HoldsSets G R → H n G R) :
    Formula.SetNecessary F H := by
  apply necessary_of_residual
  intro n G hg R t y hr hv red h1 h2
  by_cases h3 : W_3.HoldsSets G R
  · apply GraphCond.Pruned.base
    right
    right
    right
    refine ⟨h3,?_⟩
    rw [regroup_id]
    apply Aux11.reduce_necessary hg (fun S hs vs rs hb =>
      thirdResidual n G hg S t y hs vs rs hb) hr
    intro card M x
    exact (to11 M hg hr h3 x).symm.trans (hv card M x)
  · exact ratioResidual n G hg R t y hr hv red h1 h2 h3

section MoreThirdStepCases
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- Necessity for the third formula when B can be averaged out using
    either its marginal separation from A or its outcome separation. -/
theorem Aux11.necessary_removable_B (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Aux11.F.bindSets R) t y)
    (hb : DSep G (R 2) (R 3) ∅ ∨ DSep G {y} (R 3) (R 2)) : H_3 n G R := by
  classical
  induction hm : (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases he : R 3 = ∅
    · exact Aux11.necessary_separated_B hg hr hv (by rw [he]; exact SetTools.sepEmpty _ _ _)
    obtain ⟨v,hin⟩ := nonempty_iff_ne_empty.mpr he
    have hd : (D_3 1).HoldsSets G (isolateRole R 1 v) := by
      apply (Aux11.dropB_iff hr v).mpr
      rcases hb with hb|hb
      · left
        simpa only [erase_eq,union_empty] using SetTools.sepMove hb hin
      · right
        simpa only [erase_eq,union_comm] using SetTools.sepMove hb hin
    apply GraphCond.Pruned.step R 1 v hin hd
    have hn : (remove R 1 v 3).card < m := by
      change (Function.update R 3 (R 3 \ {v}) 3).card < m
      rw [Function.update_self,← erase_eq]
      exact (card_erase_lt_of_mem hin).trans_eq hm
    apply ih _ hn (Probability.binding_remove hr 1 v)
    · intro card M x
      rw [← Aux11.removal_preserves hg hr 1 v hin hd,hv card M x]
    · have h2 : remove R 1 v 2 = R 2 := by
        exact Function.update_of_ne (by decide) _ _
      have h3 : remove R 1 v 3 = R 3 \ {v} := Function.update_self _ _ _
      rw [h2,h3]
      exact hb.elim (fun h => .inl (GraphFacts.part h sdiff_subset))
        (fun h => .inr (GraphFacts.part h sdiff_subset))
    · rfl

/-- Another complete family of cases in the third branch. -/
theorem necessary_of_third_step_removable_B (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hw : W_3.HoldsSets G R)
    (hb : DSep G (R 2) (R 3) ∅ ∨ DSep G {y} (R 3) (R 2)) : H n G R := by
  apply GraphCond.Pruned.base
  right
  right
  right
  refine ⟨hw,?_⟩
  rw [regroup_id]
  apply Aux11.necessary_removable_B hg hr ?_ hb
  intro card M x
  exact (to11 M hg hr hw x).symm.trans (hv card M x)

end MoreThirdStepCases

/- Outcome rescaling and channel arguments adapted from SetShape62. -/
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem via2_backdoor (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hw : W_2.HoldsSets G R) :
    DSep (under G {t}) {t} {y} (R 3) := by
  have hs := regroup_B_binding hr
  have vs : SetFormula.ValidAll G
      (Aux13.F.bindSets (regroup ![[0], [1], [3], []] R)) t y := by
    intro card M x
    rw [← to13 M hg hr hw x]
    exact hv card M x
  have b := Aux13.backdoor hg hs vs rfl
  simpa [regroup,roleUnion] using b
end

noncomputable section
namespace OutcomeScaling
open SetTools SetTools.Binary SetTools.Lines Probability

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

private structure Apart (T Y A B : Finset ι) : Prop where
  ty : Disjoint T Y
  ta : Disjoint T A
  tb : Disjoint T B
  ya : Disjoint Y A
  yb : Disjoint Y B
  ab : Disjoint A B

private theorem cond_off (p : (∀ j, V j) → ℝ) {U S W : Finset ι}
    {x z : ∀ j, V j} (hz : z ∈ off U x) (hs : Disjoint U S) (hw : Disjoint U W) :
    cond p S W z = cond p S W x :=
  cond_congr p S W (agree_off hz (disjoint_union_right.mpr ⟨hs, hw⟩))

private def score (M : Model G V) (T Y A B : Finset ι) (z : ∀ i, V i) : ℝ :=
  cond M.joint T (Y ∪ A) z * cond M.joint Y (A ∪ B) z
private def normalize (Y : Finset ι) (f : (∀ i, V i) → ℝ) (z : ∀ i, V i) : ℝ :=
  f z / ∑ w ∈ off Y z, f w
private def kernel (M : Model G V) (T Y A B : Finset ι) : (∀ i, V i) → ℝ :=
  normalize Y (score M T Y A B)
private def baseWeight (M : Model G V) (T A B : Finset ι) (z : ∀ i, V i) : ℝ :=
  cond M.joint B T z * cond M.joint A ∅ z
private def value (M : Model G V) (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, baseWeight M T A B z * kernel M T Y A B z
end
section
variable {n : ℕ} {G : Graph (Fin n)}
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
private theorem apart_of_binding (hr : Binding R t y) :
    Apart (R 0) (R 1) (R 3) (R 2) :=
  ⟨hr.disjoint 0 1 (by decide), hr.disjoint 0 3 (by decide),
   hr.disjoint 0 2 (by decide), hr.disjoint 1 3 (by decide),
   hr.disjoint 1 2 (by decide), hr.disjoint 3 2 (by decide)⟩

private theorem eval_value (M : Model G V) (R : Fin 4 → Finset (Fin n)) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = value M (R 0) (R 1) (R 3) (R 2) x := by
  rw [IdTheory.Discovered.Shape61.eval_value]
  unfold IdTheory.Discovered.Shape61.value IdTheory.Discovered.Shape61.ratio
    IdTheory.Discovered.Shape61.numerator value kernel normalize score baseWeight
  rw [union_comm (R 3) (R 2)]
  exact sum_congr rfl fun _ _ => by ring
end

open SetTools SetTools.Binary SetTools.Lines
set_option maxHeartbeats 1400000

/- Group equal roots before clearing the denominators. -/
private theorem grouped {α : Type} (S : Finset α) (a : α → ℝ → ℝ) (h : α → ℝ) (pa : ∀ i, Poly (a i))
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
private theorem flat {α : Type} (S : Finset α) (w q h : α → ℝ)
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

private theorem cp (M : Net G) (U S : Finset (Fin n)) (z : Row n) :
    0 < cond M.joint U S z := div_pos (joint_pos M _ _) (joint_pos M _ _)

private def Slices (M N : Net G) (y : Fin n) (s : ℝ) : Prop :=
    (∀ S : Finset (Fin n), y ∉ S → ∀ z, marg N.joint S z = marg M.joint S z) ∧
    (∀ S : Finset (Fin n), y ∈ S → ∀ z : Row n, z y = 0 →
      marg N.joint S z = s * marg M.joint S z)

private def Testable (G : Graph (Fin n)) (t y : Fin n) :=
  ∀ M : Net G, ∀ s : ℝ, 0 < s → s ≤ 1 →
    ∃ N : Net G, Slices M N y s ∧ N.effect t y (nil _) = s * M.effect t y (nil _)

private theorem slices_of_sink (hG : Acyclic G) (ho : ∀ i, y ∉ G i) (ht : t ≠ y) :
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

private noncomputable def slope (M : Net G) (t y : Fin n) (A B : Finset (Fin n))
    (z : Row n) : ℝ :=
  let q := cond M.joint {y} A z
  let p := cond M.joint {y} (A ∪ B) z
  let r := cond M.joint {t} ({y} ∪ A) z
  let d := cond M.joint {t} A z
  q + (q - p) * (r/d - 1)

private theorem identity {p q r d u v w s : ℝ}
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

private theorem kernel_scale {M N : Net G} {s : ℝ} (hs : 0 < s)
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
  unfold kernel normalize
  have ey := sum_off_insert (notMem_empty y) z (score N {t} {y} A B)
  rw [insert_empty_eq] at ey
  rw [ey, off_empty, sum_singleton,Fin.sum_univ_two,h0]
  unfold score
  rw [e₁ _ yab,e₂]
  exact identity h hu hw (cp M _ _ _) (cp M _ _ _) (cp M _ _ _) hs
    (cp N _ _ _) (cp N _ _ _) (cp N _ _ _)


private theorem centered (M : Net G) (d : Apart {t} {y} A B)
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

private theorem forced (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (test : Testable G t y) (M : Net G) :
    cond M.joint {t} ({y} ∪ R 3) (nil _) = cond M.joint {t} (R 3) (nil _) ∨
    ∀ z ∈ off (R 2) (nil _), cond M.joint {y} (R 3 ∪ R 2) z = cond M.joint {y} (R 3) z := by
  let A := R 3
  let B := R 2
  let x := nil (Fin n)
  have d : Apart {t} {y} A B := by
    simpa only [hr.outcome,hr.treatment] using apart_of_binding hr
  let q := cond M.joint {y} A
  let w := fun z => baseWeight M {t} A B z * (score M {t} {y} A B z / cond M.joint {t} A z)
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
      have ew : baseWeight N {t} A B z = baseWeight M {t} A B z := by
        unfold baseWeight cond
        rw [sl.1 _ (by simp [yt,yb]),sl.1 _ (by simp [yt]),
          sl.1 _ (by simp [ya]),sl.1 _ (by simp)]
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

private theorem cross_of_cond (M : Net G) {i j : Fin n}
    (e : cond M.joint {i} ({j} ∪ A) (nil _) = cond M.joint {i} A (nil _)) :
    cross M.joint A i j = 0 := by
  unfold cond at e
  rw [div_eq_div_iff (massPos M _ _) (massPos M _ _)] at e
  simp only [singleton_union] at e
  exact sub_eq_zero.mpr e

private theorem marginalize (M : Net G) {b : Fin n} (hb : b ∈ B)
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

private theorem split_sep (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (test : Testable G t y) :
    DSep G {y} (R 2) (R 3) ∨ DSep G {t} {y} (R 3) := by
  have d := apart_of_binding hr
  rw [hr.treatment,hr.outcome] at d
  by_cases h : ∀ M : Net G, cross M.joint (R 3) t y = 0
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
  refine (crossOr (i := t) (p := i) (j := i) (q := j) (Z := R 3) ?_ M N).resolve_left hM
  intro L
  rcases forced hr hv test L with e|e
  · exact Or.inl (cross_of_cond L e)
  · exact Or.inr (marginalize L hj (disjoint_singleton_left.mp d.yb) d.ab e)

/-- Even if the outcome has children, the incoming paths alone cannot
connect it to both T and B conditional on A. -/
theorem incoming (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    DSep (under G {y}) {y} (R 2) (R 3) ∨ DSep (under G {y}) {t} {y} (R 3) := by
  have sub : (under G {y}).Sub G := fun _ => sdiff_subset
  have ac := acyclic_subgraph hG sub
  have ty : t ≠ y := by simpa [hr.treatment,hr.outcome] using hr.disjoint 0 1 (by decide)
  exact split_sep ac hr (fun c => (hv c).anti sub)
    (slices_of_sink ac (fun i => by simp [under]) ty)


/- If a single child reads Y, and it sees the parents of Y too, its
table can absorb a random change of the label 0 into the label 1. -/
private theorem single_child (ht : t ≠ y) (c : Fin n) (hy : y ∈ G c) (hc : y ≠ c)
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

open SetTools SetTools.Binary
set_option maxHeartbeats 1000000
section
variable {ι : Type*}
private theorem iterate_subset {f g : Finset ι → Finset ι}
    (h : ∀ U V, U ⊆ V → f U ⊆ g V) {U V : Finset ι} (hUV : U ⊆ V) (k : ℕ) :
    (f^[k]) U ⊆ (g^[k]) V := by
  induction k with
  | zero => exact hUV
  | succ k ih =>
    simpa only [Function.iterate_succ_apply'] using h _ _ ih

variable [Fintype ι] [DecidableEq ι]

private theorem addParents_subset {G H : Graph ι} (hGH : G.Sub H)
    {U V : Finset ι} (hUV : U ⊆ V) : addParents G U ⊆ addParents H V := by
  intro i hi
  simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hi ⊢
  rcases hi with hi | ⟨j, hj, hij⟩
  · exact Or.inl (hUV hi)
  · exact Or.inr ⟨j, hUV hj, hGH j hij⟩

private theorem dsepDir_restrict {G H : Graph ι} (hGH : G.Sub H)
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

private theorem dsep_restrict {G H : Graph ι} (hGH : G.Sub H)
    {X Y Z X' Y' Z' : Finset ι} (hx : X' ⊆ X) (hy : Y' ⊆ Y) (hz : Z ⊆ Z')
    (ha : X' ∪ Y' ∪ Z' ⊆ X ∪ Y ∪ Z) (h : DSep H X Y Z) :
    DSep G X' Y' Z' :=
  ⟨dsepDir_restrict hGH hx hy hz ha h.1,
    dsepDir_restrict hGH hy hx hz (by simpa only [union_comm Y' X', union_comm Y X] using ha) h.2⟩
end

variable {n : ℕ} {G J : Graph (Fin n)} {t y : Fin n} {A B X Y Z : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}

private theorem monoAnc (sub : G.Sub J) (h : X ⊆ Y) :
    ancestors G X ⊆ ancestors J Y :=
  iterate_subset (fun _ _ => addParents_subset sub) h _

private theorem ancIncl (h : X ⊆ ancestors G Y) : ancestors G X ⊆ ancestors G Y := by
  intro i hi
  obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hi
  obtain ⟨k,hk,q⟩ := anc_iff_reaches.mp (h hj)
  exact anc_iff_reaches.mpr ⟨k,hk,p.trans q⟩

private theorem reflex (G : Graph (Fin n)) : G.Sub G := fun _ => Subset.rfl

private theorem comp (hg : Acyclic G) (a : DSep G {t} {y} A)
    (b : DSep G {t} B A) : DSep G {t} B (A ∪ {y}) := by
  have h : DSep G {t} (B ∪ {y}) A := by
    apply complete hg
    intro i hi j hj M
    obtain rfl := mem_singleton.mp hi
    apply cross_of_cond M
    apply SetTools.markov hg M
    rcases mem_union.mp hj with h|h
    · have sub := singleton_subset_iff.mpr h
      exact dsep_restrict (reflex _) Subset.rfl sub Subset.rfl
        (union_subset_union (union_subset_union Subset.rfl sub) Subset.rfl) b
    · obtain rfl := mem_singleton.mp h
      exact a
  exact dsep_restrict (reflex _) Subset.rfl subset_union_left subset_union_left
    (by rw [show ({t} : Finset (Fin n)) ∪ B ∪ (A ∪ {y}) = {t} ∪ (B ∪ {y}) ∪ A by ac_rfl]) h

private def Stable (G : Graph (Fin n)) (L Z : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ k ∈ L, ∀ i ∈ insert k (G k), ∀ j ∈ insert k (G k), i ∉ Z → j ∉ Z → (P i ↔ P j)

private theorem getPaint (h : DSep G X Y Z) :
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

private theorem putPaint {P : Fin n → Prop} {L : Finset (Fin n)}
    (sub : ancestors G (X ∪ Y ∪ Z) ⊆ L) (hx : ∀ i ∈ X, i ∉ Z → P i)
    (hy : ∀ i ∈ Y, i ∉ Z → ¬ P i) (h : Stable G L Z P) : DSep G X Y Z := by
  have p : Painting G (ancestors G (X ∪ Y ∪ Z)) X Y Z :=
    ⟨P,hx,hy,fun k hk => h k (sub hk)⟩
  refine ⟨paintedSep p,paintedSep ?_⟩
  rw [union_comm Y X]
  exact mirror p

private theorem ancestor_split (yt : y ∉ A)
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


private def channel (G : Graph (Fin n)) (y c : Fin n) : Graph (Fin n) :=
  fun k => if k = c then G k else isolate G y k

private theorem channel_sub (G : Graph (Fin n)) (y c : Fin n) :
    (channel G y c).Sub G := by
  intro k
  by_cases ek : k = c
  · simp [channel,ek]
  · simpa only [channel,ite_eq_right ek] using isolate_sub G y k

private theorem iso_sub (G : Graph (Fin n)) (y c : Fin n) :
    (isolate G y).Sub (channel G y c) := by
  intro k
  by_cases ek : k = c
  · simpa only [channel,ite_eq_left ek] using isolate_sub G y k
  · simp [channel,ek]

private theorem iso_under (G : Graph (Fin n)) (y : Fin n) :
    (isolate G y).Sub (under G {y}) := by
  intro k
  by_cases ek : k = y <;> simp [under,isolate,ek]

private theorem under_sub (G : Graph (Fin n)) (y : Fin n) :
    (under G {y}).Sub G := fun _ => sdiff_subset

/- A family on the t side of a separation from y in the incoming
graph must already be ancestral after deleting y altogether. -/
private theorem support {P : Fin n → Prop}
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

private theorem combine (yt : y ≠ t) (ta : t ∉ A) (ya : y ∉ A)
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

private theorem ancestor_in_iso (_ty : t ≠ y) (ta : t ∉ A) (ya : y ∉ A)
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

private theorem iso_back (ty : t ≠ y) (ya : y ∉ A) (yb : y ∉ B)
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
    (ht : t ∈ ancestors G ({y} ∪ R 2 ∪ R 3))
    (nb : ¬ DSep G {t} (R 2) (R 3 ∪ {y})) :
    DSep G {t} {y} (R 3) := by
  have d := apart_of_binding hr
  rw [hr.treatment,hr.outcome] at d
  have ty : t ≠ y := by simpa using d.ty
  have ta := disjoint_singleton_left.mp d.ta
  have ya := disjoint_singleton_left.mp d.ya
  have yb := disjoint_singleton_left.mp d.yb
  have no : ¬ DSep (under G {y}) {t} (R 2) (R 3 ∪ {y}) :=
    fun h => nb (uncutCond (by simp) h)
  have inc := ancestor_split ya (ancCut (.inl (by simp)) ht) no (incoming hg hr hv)
  have tm := ancestor_in_iso ty ta ya ht inc
  have ne : ¬ DSep (isolate G y) {t} (R 2) (R 3) :=
    fun h => no (comp (acyclic_subgraph hg (under_sub _ _)) inc (iso_back ty ya yb h))
  refine combine ty.symm ta ya inc ?_
  intro c hc
  have cy : y ≠ c := by
    intro h
    subst c
    exact mem_parent_no_reverse hg hc .refl
  have sub := channel_sub G y c
  have ac := acyclic_subgraph hg sub
  have ts : Testable (channel G y c) t y := by
    apply single_child ty c (by simp [channel,hc]) cy
    · simp [channel,cy,isolate]
    · intro i hi
      by_cases e : i = y <;> simp [channel,hi,isolate,e,cy]
  have tc : t ∈ ancestors (channel G y c) ({y} ∪ R 2 ∪ R 3) :=
    monoAnc (iso_sub G y c) (union_subset_union subset_union_right Subset.rfl) tm
  apply ancestor_split ya tc _ (split_sep ac hr (fun card => (hv card).anti sub) ts)
  intro hs
  apply ne
  have hi := dsep_restrict (iso_sub G y c) Subset.rfl Subset.rfl Subset.rfl Subset.rfl hs
  have det : Detached (isolate G y) y := by
    refine ⟨by simp [isolate], fun i => ?_⟩
    by_cases e : i = y <;> simp [isolate,e]
  apply complete (acyclic_subgraph hg (isolate_sub _ _))
  intro i hi' j hj M
  obtain rfl := mem_singleton.mp hi'
  apply cross_of_cond M
  have e₀ : DSep (isolate G y) {i} {y} (R 3) := sepDetached det ty ta ya
  have e₁ : DSep (isolate G y) {i} {y} ({j} ∪ R 3) :=
    sepDetached det ty (by simp [ta,ne_of_mem_of_not_mem hj (disjoint_singleton_left.mp d.tb) |>.symm])
      (by simp [ya,(ne_of_mem_of_not_mem hj yb).symm])
  have sub' := singleton_subset_iff.mpr hj
  have h := dsep_restrict (reflex _) Subset.rfl sub' Subset.rfl
    (union_subset_union (union_subset_union Subset.rfl sub') Subset.rfl) hi
  have ai := acyclic_subgraph hg (isolate_sub G y)
  rw [← SetTools.markov ai M e₁,← SetTools.markov ai M e₀,
    show ({y} : Finset (Fin n)) ∪ ({j} ∪ R 3) = {j} ∪ (R 3 ∪ {y}) by ac_rfl,
    SetTools.markov ai M h,union_comm (R 3) {y}]


/-- If T is terminal, the outcome-scaling tests on the incoming graph
and on each single-child channel together force separation given B. -/
theorem sink_sep (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (sink : ∀ i, t ∉ G i) : DSep G {t} {y} (R 3) := by
  have d := apart_of_binding hr
  rw [hr.treatment, hr.outcome] at d
  have ty : t ≠ y := by simpa using d.ty
  have go {J : Graph (Fin n)} (sub : J.Sub G) :
      DSep J {y} (R 2) (R 3) ∨ DSep J {t} {y} (R 3) →
      DSep J {t} {y} (R 3) := by
    rintro (e|e)
    · have ac := acyclic_subgraph hg sub
      have val : SetFormula.ValidAll J (F.bindSets R) t y :=
        fun c => (hv c).anti sub
      have w : W_2.HoldsSets J R := by
        simpa only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion,
          List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
          union_empty, bar_empty, under_empty, hr.outcome] using e
      have b := via2_backdoor ac hr val w
      have eq : under J {t} = J := by
        funext i
        ext j
        have nt : t ∉ J i := fun h => sink i (sub i h)
        by_cases ej : j = t <;> simp [under, ej, nt]
      rwa [eq] at b
    · exact e
  apply combine ty.symm (disjoint_singleton_left.mp d.ta)
    (disjoint_singleton_left.mp d.ya) (go (under_sub G y) (incoming hg hr hv))
  intro c hc
  have cy : y ≠ c := fun h => mem_parent_no_reverse hg hc (by rw [h])
  have sub := channel_sub G y c
  apply go sub
  apply split_sep (acyclic_subgraph hg sub) hr (fun card => (hv card).anti sub)
  apply single_child ty c (by simp [channel, hc]) cy
  · simp [channel, cy, isolate]
  intro i hi
  by_cases e : i = y <;> simp [channel, hi, isolate, e, cy]

/-- Outgoing treatment edges do not occur in the relevant ancestral
moral graph when T has no descendant in any of the other roles. -/
private theorem uncut (hg : Acyclic G) {L X Y Z : Finset (Fin n)}
    (ht : t ∉ ancestors G L)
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

end OutcomeScaling

set_option maxHeartbeats 1600000

/-- Universal validity forces the first whole-set step or separation
of treatment and outcome given the second summed role. -/
theorem validity_split {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    W_1.HoldsSets G R ∨ DSep G {t} {y} (R 3) := by
  classical
  by_cases hw : W_1.HoldsSets G R
  · exact Or.inl hw
  right
  by_cases ht : t ∈ ancestors G ({y} ∪ R 2 ∪ R 3)
  · apply OutcomeScaling.active hg hr hv ht
    simpa only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty, hr.treatment, hr.outcome] using hw
  · have sub : (under G {t}).Sub G := fun _ => sdiff_subset
    have e := OutcomeScaling.sink_sep (SetTools.acyclic_subgraph hg sub) hr
      (fun c => (hv c).anti sub) (fun i => by simp [under])
    exact OutcomeScaling.uncut (t := t) (L := {y} ∪ R 2 ∪ R 3)
      (X := {t}) (Y := {y}) (Z := R 3) hg ht (by
      intro i hi
      simp only [mem_union, mem_singleton, mem_insert] at hi ⊢
      tauto) e


end

section FinalReduction
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- The normalized ratio always simplifies on a graph on which it is valid. -/
theorem valid_ratio_simplifies (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    W_1.HoldsSets G R ∨ W_3.HoldsSets G R := by
  rcases validity_split hg hr hv with h|h
  · exact Or.inl h
  · right
    simpa only [W_3,Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,
      List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty,
      hr.treatment,hr.outcome] using h

/-- The previously unresolved ratio case is impossible, even without a
    reducedness hypothesis. -/
theorem ratio_residual_impossible (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (h1 : ¬ W_1.HoldsSets G R) (h3 : ¬ W_3.HoldsSets G R) : False :=
  (valid_ratio_simplifies hg hr hv).elim h1 h3

/-- Necessity for the third formula if all of A is irrelevant to Y given B. -/
theorem Aux11.necessary_removable_A (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Aux11.F.bindSets R) t y)
    (ha : DSep G {y} (R 2) (R 3)) : H_3 n G R := by
  classical
  induction hm : (R 2).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases he : R 2 = ∅
    · apply Aux11.necessary_removable_B hg hr hv
      left
      rw [he]
      exact (SetTools.sepEmpty G (R 3) ∅).symm
    obtain ⟨v,hin⟩ := Finset.ne_empty_iff_nonempty.mp he
    have hd : (D_3 0).HoldsSets G (isolateRole R 0 v) := by
      change (Aux09.D 0).HoldsSets G (isolateRole R 0 v)
      apply (Aux09.dropA_iff G hr v).mpr
      left
      simpa only [erase_eq,union_comm] using SetTools.sepMove ha hin
    apply GraphCond.Pruned.step R 0 v hin hd
    have hn : (remove R 0 v 2).card < m := by
      change (Function.update R 2 (R 2 \ {v}) 2).card < m
      rw [Function.update_self,← erase_eq]
      exact (card_erase_lt_of_mem hin).trans_eq hm
    apply ih _ hn (Probability.binding_remove hr 0 v)
    · intro card M x
      rw [← Aux11.removal_preserves hg hr 0 v hin hd,hv card M x]
    · have h2 : remove R 0 v 2 = R 2 \ {v} := Function.update_self _ _ _
      have h3 : remove R 0 v 3 = R 3 := Function.update_of_ne (by decide) _ _
      rw [h2,h3]
      exact GraphFacts.part ha sdiff_subset
    · rfl
end FinalReduction

/-- The ratio obstruction has been discharged. The sole remaining
    obligation is necessity for the reduced third simpler formula. -/
theorem necessary_of_third_residual
    (thirdResidual : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (Aux11.F.bindSets R) t y → Aux11.Reduced G R →
      ¬ DSep G {t} (R 3) ∅ → H_3 n G R) :
    Formula.SetNecessary F H := by
  apply necessary_of_final_cases thirdResidual
  intro n G hg R t y hr hv _ h1 _ h3
  exact (ratio_residual_impossible hg hr hv h1 h3).elim

/-- It suffices to analyze the third formula when neither whole role
    can be removed by the marginal and outcome independences already proved. -/
theorem necessary_of_remaining_third
    (thirdResidual : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (Aux11.F.bindSets R) t y → Aux11.Reduced G R →
      ¬ DSep G {t} (R 3) ∅ →
      ¬ DSep G (R 2) (R 3) ∅ →
      ¬ DSep G {y} (R 3) (R 2) →
      ¬ DSep G {y} (R 2) (R 3) → H_3 n G R) :
    Formula.SetNecessary F H := by
  apply necessary_of_third_residual
  intro n G hg R t y hr hv red nt
  by_cases ab : DSep G (R 2) (R 3) ∅
  · exact Aux11.necessary_removable_B hg hr hv (Or.inl ab)
  by_cases yb : DSep G {y} (R 3) (R 2)
  · exact Aux11.necessary_removable_B hg hr hv (Or.inr yb)
  by_cases ya : DSep G {y} (R 2) (R 3)
  · exact Aux11.necessary_removable_A hg hr hv ya
  exact thirdResidual n G hg R t y hr hv red nt ab yb ya

--BEGIN
namespace Final
open IdTheory.SetTools IdTheory.SetTools.Binary
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι} {X Y Z W : Finset ι}

theorem ancU {S T : Finset ι} (h : S ⊆ T) : ancestors G S ⊆ ancestors G T :=
  GraphFacts.ancMon (h.trans (ancSelf _ _))

/-- Intersection. -/
theorem inter (xy : Disjoint X Y) (xw : Disjoint X W) (yw : Disjoint Y W)
    (h : DSep G X Y (W ∪ Z)) (k : DSep G X W (Y ∪ Z)) : DSep G X (Y ∪ W) Z := by
  obtain ⟨P,px,py,ps⟩ := GraphFacts.ofSep h
  obtain ⟨Q,qx,qw,qs⟩ := GraphFacts.ofSep k
  rw [show X ∪ Y ∪ (W ∪ Z) = X ∪ (Y ∪ W) ∪ Z by simp only [union_assoc]] at ps
  rw [show X ∪ W ∪ (Y ∪ Z) = X ∪ (Y ∪ W) ∪ Z by
    ext; simp only [mem_union]; tauto] at qs
  have ny (i) (hi : i ∈ Y) (hz : i ∉ Z) : ¬ P i :=
    py i hi (by simp [hz,disjoint_left.mp yw hi])
  have nw (i) (hi : i ∈ W) (hz : i ∉ Z) : ¬ Q i :=
    qw i hi (by simp [hz,disjoint_right.mp yw hi])
  have key : ∀ k ∈ ancestors G (X ∪ (Y ∪ W) ∪ Z), ∀ i ∈ insert k (G k),
      ∀ j ∈ insert k (G k), i ∉ Z → j ∉ Z → (P i ∧ Q i) → (P j ∧ Q j) := by
    intro k hk i hi j hj iz jz pq
    have iy : i ∉ Y := fun e => ny i e iz pq.1
    have iw : i ∉ W := fun e => nw i e iz pq.2
    have jy : j ∉ Y := by
      intro e
      exact ny j e jz ((ps k hk i hi j hj (by simp [iw,iz])
        (by simp [jz,disjoint_left.mp yw e])).mp pq.1)
    have jw : j ∉ W := by
      intro e
      exact nw j e jz ((qs k hk i hi j hj (by simp [iy,iz])
        (by simp [jz,disjoint_right.mp yw e])).mp pq.2)
    exact ⟨(ps k hk i hi j hj (by simp [iw,iz]) (by simp [jw,jz])).mp pq.1,
      (qs k hk i hi j hj (by simp [iy,iz]) (by simp [jy,jz])).mp pq.2⟩
  refine GraphFacts.paintSep (L := ancestors G (X ∪ (Y ∪ W) ∪ Z))
    ⟨fun i => P i ∧ Q i,?_,?_,?_⟩ Subset.rfl
  · intro i hi hz
    exact ⟨px i hi (by simp [hz,disjoint_left.mp xw hi]),
      qx i hi (by simp [hz,disjoint_left.mp xy hi])⟩
  · intro i hi hz e
    rcases mem_union.mp hi with u|u
    · exact ny i u hz e.1
    · exact nw i u hz e.2
  · intro k hk i hi j hj iz jz
    exact ⟨key k hk i hi j hj iz jz,key k hk j hj i hi jz iz⟩

/-- A sink that keeps two sets apart is separated from one of them. -/
theorem sink {a : ι} (hg : Acyclic G) (ha : a ∉ ancestors G (X ∪ Y ∪ Z))
    (h : DSep G X Y (insert a Z)) : DSep G X {a} Z ∨ DSep G Y {a} Z := by
  obtain ⟨P,px,py,ps⟩ := GraphFacts.ofSep h
  obtain ⟨rk,hrk⟩ := hg
  have nx : a ∉ X := fun e => ha (ancSelf _ _ (by simp [e]))
  have ny : a ∉ Y := fun e => ha (ancSelf _ _ (by simp [e]))
  have lt {i j : ι} (p : Reaches G i j) : rk i ≤ rk j := by
    induction p with
    | refl => exact le_rfl
    | tail _ e ih => exact ih.trans (hrk _ _ e).le
  have na (k) (hk : k ∈ ancestors G (X ∪ Y ∪ insert a Z)) : a ∉ G k := by
    intro e
    obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hk
    have q : Reaches G a w := Relation.ReflTransGen.head e p
    by_cases wa : w = a
    · subst wa
      exact absurd (lt p) (not_le_of_gt (hrk _ _ e))
    · exact ha (anc_iff_reaches.mpr ⟨w,by
        simp only [mem_union,mem_insert] at hw ⊢; tauto,q⟩)
  have main (V : Finset ι) (Q : ι → Prop) (sub : V ⊆ X ∪ Y) (nv : a ∉ V)
      (qv : ∀ i ∈ V, i ∉ insert a Z → Q i)
      (qs : ∀ k ∈ ancestors G (X ∪ Y ∪ insert a Z), ∀ i ∈ insert k (G k),
        ∀ j ∈ insert k (G k), i ∉ insert a Z → j ∉ insert a Z → (Q i ↔ Q j))
      (qa : ∀ p ∈ G a, p ∉ Z → ¬ Q p) : DSep G V {a} Z := by
    refine GraphFacts.paintSep (L := ancestors G (X ∪ Y ∪ insert a Z))
      ⟨fun i => Q i ∧ i ≠ a,?_,?_,?_⟩ (ancU ?_)
    · intro i hi hz
      have e : i ≠ a := ne_of_mem_of_not_mem hi nv
      exact ⟨qv i hi (by simp [e,hz]),e⟩
    · intro i hi _ e
      exact e.2 (mem_singleton.mp hi)
    · intro k hk i hi j hj iz jz
      by_cases ka : k = a
      · subst ka
        have f (i) (hi : i ∈ insert k (G k)) (iz : i ∉ Z) : ¬ (Q i ∧ i ≠ k) := by
          intro e
          exact qa i ((mem_insert.mp hi).resolve_left e.2) iz e.1
        exact iff_of_false (f i hi iz) (f j hj jz)
      · have f (i) (hi : i ∈ insert k (G k)) : i ≠ a := by
          rintro rfl
          rcases mem_insert.mp hi with e|e
          · exact ka e.symm
          · exact na k hk e
        have e := qs k hk i hi j hj (by simp [f i hi,iz]) (by simp [f j hj,jz])
        simp [f i hi,f j hj,e]
    · intro i hi
      have := @sub i
      simp only [mem_union,mem_singleton,mem_insert] at hi this ⊢
      tauto
  have aL : a ∈ ancestors G (X ∪ Y ∪ insert a Z) := ancSelf _ _ (by simp)
  by_cases c : ∀ p ∈ G a, p ∉ Z → ¬ P p
  · exact Or.inl (main X P subset_union_left nx px ps c)
  · right
    push_neg at c
    obtain ⟨p,hp,pz,pp⟩ := c
    refine main Y (fun i => ¬ P i) subset_union_right ny py
      (fun k hk i hi j hj a b => not_congr (ps k hk i hi j hj a b)) ?_
    intro q hq qz e
    apply e
    have pa : p ≠ a := by rintro rfl; exact na _ aL hp
    have qa : q ≠ a := by rintro rfl; exact na _ aL hq
    exact (ps a aL p (mem_insert_of_mem hp) q (mem_insert_of_mem hq)
      (by simp [pa,pz]) (by simp [qa,qz])).mp pp

/-- Removed variables that cannot be dropped are apart from a droppable set. -/
theorem trouble (hg : Acyclic G) {t y : ι} {K U E B : Finset ι}
    (ty : t ≠ y) (ny : y ∉ K ∪ U ∪ E ∪ B) (nt : t ∉ K ∪ U ∪ E ∪ B)
    (ue : Disjoint U E) (ke : Disjoint K E) (be : Disjoint B E)
    (uk : Disjoint U K) (ub : Disjoint U B)
    (h1 : DSep G {y} {t} (K ∪ U ∪ E ∪ B)) (h2 : DSep G {y} U (insert t (K ∪ B)))
    (no : ∀ e ∈ E, ¬ DSep G {y} {e} ((K ∪ U ∪ E ∪ B).erase e))
    (no' : ∀ e ∈ E, ¬ DSep G {t} {e} ((K ∪ U ∪ E ∪ B).erase e)) :
    DSep G U E (insert t (K ∪ B)) := by
  classical
  have up : E ⊆ ancestors G ({y} ∪ U ∪ insert t (K ∪ B)) := by
    by_contra hn
    obtain ⟨rk,hrk⟩ := id hg
    have lt {i j : ι} (p : Reaches G i j) (ne : i ≠ j) : rk i < rk j := by
      induction p with
      | refl => exact absurd rfl ne
      | @tail b c p e ih =>
        by_cases ib : i = b
        · subst ib; exact hrk _ _ e
        · exact (ih ib).trans (hrk _ _ e)
    let bad := E.filter (fun e => e ∉ ancestors G ({y} ∪ U ∪ insert t (K ∪ B)))
    have hb : bad.Nonempty := by
      obtain ⟨e,he,h⟩ := not_subset.mp hn
      exact ⟨e,mem_filter.mpr ⟨he,h⟩⟩
    obtain ⟨e,he,hmax⟩ := exists_max_image bad rk hb
    obtain ⟨eE,eL⟩ := mem_filter.mp he
    have eS : e ∈ K ∪ U ∪ E ∪ B := by simp [eE]
    have ns : e ∉ ancestors G ({y} ∪ {t} ∪ (K ∪ U ∪ E ∪ B).erase e) := by
      intro ha
      obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp ha
      by_cases wL : w ∈ ancestors G ({y} ∪ U ∪ insert t (K ∪ B))
      · obtain ⟨v,hv,q⟩ := anc_iff_reaches.mp wL
        exact eL (anc_iff_reaches.mpr ⟨v,hv,p.trans q⟩)
      have wE : w ∈ E ∧ w ≠ e := by
        by_contra hc
        apply wL
        apply ancSelf
        simp only [mem_union,mem_singleton,mem_erase,mem_insert] at hw ⊢
        tauto
      exact absurd (hmax w (mem_filter.mpr ⟨wE.1,wL⟩)) (not_le_of_gt (lt p wE.2.symm))
    rcases sink hg ns (by rwa [insert_erase eS]) with h|h
    · exact no e eE h
    · exact no' e eE h
  obtain ⟨P,py,pu,ps⟩ := GraphFacts.ofSep h2
  obtain ⟨Q,qy,qt,qs⟩ := GraphFacts.ofSep h1
  have full : ancestors G ({y} ∪ {t} ∪ (K ∪ U ∪ E ∪ B)) ⊆
      ancestors G ({y} ∪ U ∪ insert t (K ∪ B)) := by
    apply GraphFacts.ancMon
    intro i hi
    by_cases iE : i ∈ E
    · exact up iE
    · apply ancSelf
      simp only [mem_union,mem_singleton,mem_insert] at hi ⊢
      tauto
  have pt : ¬ Q t := qt t (mem_singleton_self t) nt
  have pE : ∀ e ∈ E, P e := by
    intro e eE
    by_contra hp
    apply no e eE
    have ek : e ∉ insert t (K ∪ B) := by
      have a : e ≠ t := by rintro rfl; exact nt (by simp [eE])
      simp [a,disjoint_right.mp ke eE,disjoint_right.mp be eE]
    have ye : y ≠ e := by rintro rfl; exact ny (by simp [eE])
    have s1 : ({y} ∪ {e} ∪ (K ∪ U ∪ E ∪ B).erase e : Finset ι) ⊆
        {y} ∪ {t} ∪ (K ∪ U ∪ E ∪ B) := by
      intro i hi
      simp only [mem_union,mem_singleton,mem_erase] at hi ⊢
      rcases hi with (rfl|rfl)|h
      · tauto
      · tauto
      · tauto
    have key : ∀ k ∈ ancestors G ({y} ∪ {e} ∪ (K ∪ U ∪ E ∪ B).erase e),
        ∀ i ∈ insert k (G k), ∀ j ∈ insert k (G k),
        i ∉ (K ∪ U ∪ E ∪ B).erase e → j ∉ (K ∪ U ∪ E ∪ B).erase e →
        (P i ∧ Q i) → (P j ∧ Q j) := by
      intro k hk i hi j hj iz jz pq
      have kQ := ancU s1 hk
      have kP := full kQ
      have ie : i ≠ e := by rintro rfl; exact hp pq.1
      have iS : i ∉ K ∪ U ∪ E ∪ B := fun h => iz (mem_erase.mpr ⟨ie,h⟩)
      have it : i ≠ t := by rintro rfl; exact pt pq.2
      have iZ : i ∉ insert t (K ∪ B) := by
        simp only [mem_union,mem_insert,not_or] at iS ⊢
        tauto
      by_cases je : j = e
      · subst je
        exact absurd ((ps k kP i hi j hj iZ ek).mp pq.1) hp
      have jS : j ∉ K ∪ U ∪ E ∪ B := fun h => jz (mem_erase.mpr ⟨je,h⟩)
      have qj := (qs k kQ i hi j hj iS jS).mp pq.2
      have jt : j ≠ t := by rintro rfl; exact pt qj
      have jZ : j ∉ insert t (K ∪ B) := by
        simp only [mem_union,mem_insert,not_or] at jS ⊢
        tauto
      exact ⟨(ps k kP i hi j hj iZ jZ).mp pq.1,qj⟩
    refine GraphFacts.paintSep ⟨fun i => P i ∧ Q i,?_,?_,?_⟩ Subset.rfl
    · intro i hi _
      obtain rfl := mem_singleton.mp hi
      refine ⟨py i hi ?_,qy i hi ny⟩
      simp only [mem_union,mem_insert,not_or] at ny ⊢
      exact ⟨ty.symm,ny.1.1.1,ny.2⟩
    · intro i hi _ h
      obtain rfl := mem_singleton.mp hi
      exact hp h.1
    · intro k hk i hi j hj iz jz
      exact ⟨key k hk i hi j hj iz jz,key k hk j hj i hi jz iz⟩
  refine GraphFacts.paintSep (L := ancestors G ({y} ∪ U ∪ insert t (K ∪ B)))
    ⟨fun i => ¬ P i,pu,fun i hi _ h => h (pE i hi),
      fun k hk i hi j hj a b => not_congr (ps k hk i hi j hj a b)⟩ ?_
  apply GraphFacts.ancMon
  intro i hi
  by_cases iE : i ∈ E
  · exact up iE
  · apply ancSelf
    simp only [mem_union,mem_singleton,mem_insert] at hi ⊢
    tauto

/-- Contraction. -/
theorem contract (hg : Acyclic G) (xy : Disjoint X Y) (yz : Disjoint Y Z) (yw : Disjoint Y W)
    (h : DSep G X Y Z) (k : DSep G X W (Y ∪ Z)) : DSep G X (Y ∪ W) Z := by
  apply complete hg
  intro i hi j hj M
  rcases mem_union.mp hj with hj|hj
  · exact GraphFacts.indep hg h i hi j hj M
  have h' : DSep G {i} Y Z := (GraphFacts.part h.symm (singleton_subset_iff.mpr hi)).symm
  have k' : DSep G {i} {j} (Y ∪ Z) :=
    GraphFacts.part ((GraphFacts.part k.symm (singleton_subset_iff.mpr hi)).symm)
      (singleton_subset_iff.mpr hj)
  have hc (z) : cond M.joint {i} (Y ∪ ({j} ∪ Z)) z = cond M.joint {i} Z z := by
    rw [union_left_comm,markov hg M k' z,markov hg M h' z]
  have iY : Disjoint Y {i} := disjoint_singleton_right.mpr (disjoint_left.mp xy hi)
  have jY : Disjoint Y ({j} ∪ Z) := disjoint_union_right.mpr
    ⟨disjoint_singleton_right.mpr (disjoint_right.mp yw hj),yz⟩
  have tot := Probability.total_set M.joint (S := Y) (Y := {i}) (K := {j} ∪ Z) iY jY
    (fun _ => 0) (fun z _ => Probability.joint_pos M _ _)
  have fix : ∀ z ∈ off Y (fun _ => 0 : ∀ _ : ι, Fin 2),
      cond M.joint {i} (Y ∪ ({j} ∪ Z)) z = cond M.joint {i} Z (fun _ => 0) := by
    intro z hz
    rw [hc z]
    exact cond_congr _ _ _ (Probability.agree_off hz (disjoint_union_right.mpr ⟨iY,yz⟩))
  rw [sum_congr rfl (fun z hz => by rw [fix z hz]),← sum_mul,Probability.normalized M jY,
    one_mul] at tot
  unfold cond at tot
  rw [div_eq_div_iff (massPos M _ _) (massPos M _ _)] at tot
  unfold cross mass
  simp only [singleton_union] at tot ⊢
  linarith
end
end Final
--END
namespace Final
open IdTheory.SetTools IdTheory.SetTools.Binary
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}

theorem cz {X Y Z Z' : Finset ι} (h : DSep G X Y Z) (e : Z = Z') : DSep G X Y Z' := e ▸ h

/-- Roles with values in disjoint sets that avoid t and y. -/
structure Good (t y : ι) (A B : Finset ι) : Prop where
  ta : t ∉ A
  tb : t ∉ B
  ya : y ∉ A
  yb : y ∉ B
  ab : Disjoint A B

theorem Good.mono {t y : ι} {A B A' B' : Finset ι} (g : Good t y A B)
    (ha : A' ⊆ A) (hb : B' ⊆ B) : Good t y A' B' :=
  ⟨fun h => g.ta (ha h),fun h => g.tb (hb h),fun h => g.ya (ha h),fun h => g.yb (hb h),
    g.ab.mono ha hb⟩

/-- The removals and the criterion of the formula with P(y | a, b, t). -/
inductive Tw (G : Graph ι) (t y : ι) : Finset ι → Finset ι → Prop
  | ci {A B : Finset ι} : DSep (under G {t}) {y} {t} ∅ → DSep G {y} B (insert t A) → Tw G t y A B
  | cii {A B : Finset ι} : t ∉ ancestors G B → DSep (under G {t}) {y} {t} B →
      DSep G B A {t} → Tw G t y A B
  | ciii {A B : Finset ι} : t ∉ ancestors G B → DSep (under G {t}) {y} {t} B →
      DSep G {y} A (insert t B) → Tw G t y A B
  | al {A B : Finset ι} (c : ι) : c ∉ A → DSep G B {c} (insert t A) → Tw G t y A B →
      Tw G t y (insert c A) B
  | be {A B : Finset ι} (c : ι) : c ∉ A → DSep G {y} {c} (insert t (A ∪ B)) → Tw G t y A B →
      Tw G t y (insert c A) B
  | ga {A B : Finset ι} (c : ι) : c ∉ B → DSep G (insert t A) {c} B → Tw G t y A B →
      Tw G t y A (insert c B)
  | de {A B : Finset ι} (c : ι) : c ∉ B → DSep G {y} {c} (insert t (A ∪ B)) → Tw G t y A B →
      Tw G t y A (insert c B)

/-- The removals and two cases of the criterion of the formula with P(y | a, b). -/
structure Rules (G : Graph ι) (t y : ι) (P : Finset ι → Finset ι → Prop) : Prop where
  a1 : ∀ {A B : Finset ι} (c : ι), c ∉ A → Good t y (insert c A) B → DSep G {y} {c} (A ∪ B) →
    P A B → P (insert c A) B
  a2 : ∀ {A B : Finset ι} (c : ι), c ∉ A → Good t y (insert c A) B → DSep G B {c} A →
    DSep G {t} {c} A → P A B → P (insert c A) B
  b1 : ∀ {A B : Finset ι} (c : ι), c ∉ B → Good t y A (insert c B) → DSep G A {c} B →
    P A B → P A (insert c B)
  b2 : ∀ {A B : Finset ι} (c : ι), c ∉ B → Good t y A (insert c B) → DSep G {y} {c} (A ∪ B) →
    P A B → P A (insert c B)
  c4 : ∀ {A B : Finset ι}, Good t y A B → DSep G {y} B A → DSep G {y} {t} A →
    DSep (under G {t}) {y} {t} ∅ → P A B
  c5 : ∀ {A B : Finset ι}, Good t y A B → t ∉ ancestors G B → DSep (under G {t}) {y} {t} B →
    DSep G {y} {t} (A ∪ B) → DSep G A B {t} → P A B

variable {t y : ι} {P : Finset ι → Finset ι → Prop}

/-- Drop from E while possible; what is left is apart from U. -/
theorem eject (hg : Acyclic G) (r : Rules G t y P) (ty : t ≠ y) {K U B : Finset ι}
    (ku : Disjoint K U) (h2 : DSep G {y} U (insert t (K ∪ B)))
    (fin : ∀ E : Finset ι, Good t y (K ∪ U ∪ E) B → Disjoint (K ∪ U) E →
      DSep G {y} {t} (K ∪ U ∪ E ∪ B) → DSep G B E (insert t (K ∪ U)) →
      DSep G U E (insert t (K ∪ B)) → P (K ∪ U ∪ E) B) :
    ∀ E : Finset ι, Good t y (K ∪ U ∪ E) B → Disjoint (K ∪ U) E →
      DSep G {y} {t} (K ∪ U ∪ E ∪ B) → DSep G B E (insert t (K ∪ U)) →
      P (K ∪ U ∪ E) B := by
  intro E
  induction hm : E.card using Nat.strong_induction_on generalizing E with
  | ind m ih =>
  intro g dj k1 i1
  have eqs (e : ι) (he : e ∈ E) : (K ∪ U ∪ E ∪ B).erase e = K ∪ U ∪ E.erase e ∪ B ∧
      K ∪ U ∪ E = insert e (K ∪ U ∪ E.erase e) ∧ e ∉ K ∪ U ∪ E.erase e ∧ e ∉ B ∧
      e ∉ K ∪ U := by
    have e1 : e ∉ K ∪ U := disjoint_right.mp dj he
    have e2 : e ∉ B := disjoint_left.mp g.ab (by simp [he])
    refine ⟨?_,?_,by simpa using e1,e2,e1⟩
    · ext i
      by_cases ie : i = e
      · subst ie; simp only [mem_union,mem_erase] at e1 ⊢; tauto
      · simp [ie]
    · ext i
      by_cases ie : i = e
      · subst ie; simp [he]
      · simp [ie]
  by_cases no : ∃ e ∈ E, DSep G {y} {e} ((K ∪ U ∪ E ∪ B).erase e) ∨
      DSep G {t} {e} ((K ∪ U ∪ E ∪ B).erase e)
  · obtain ⟨e,he,h⟩ := no
    obtain ⟨q1,q2,q3,q4,q5⟩ := eqs e he
    have et : e ≠ t := by rintro rfl; exact g.ta (by simp [he])
    have ey : e ≠ y := by rintro rfl; exact g.ya (by simp [he])
    have es : K ∪ U ∪ E ∪ B = {e} ∪ (K ∪ U ∪ E.erase e ∪ B) := by
      rw [q2,insert_union]; rfl
    have ne : e ∉ K ∪ U ∪ E.erase e ∪ B := by
      rw [mem_union]; tauto
    have sub : K ∪ U ∪ E.erase e ⊆ K ∪ U ∪ E := by rw [q2]; exact subset_insert _ _
    have k1' : DSep G {y} {t} (K ∪ U ∪ E.erase e ∪ B) := by
      rw [q1] at h
      rcases h with h|h
      · have := contract hg (X := {y}) (Y := {e}) (W := {t}) (by simp [ey.symm]) (by simpa using ne)
          (by simp [et]) h (cz k1 es)
        exact GraphFacts.part this subset_union_right
      · have := contract hg (X := {t}) (Y := {e}) (W := {y}) (by simp [et.symm]) (by simpa using ne)
          (by simp [ey]) h (cz k1.symm es)
        exact (GraphFacts.part this subset_union_right).symm
    have i1' : DSep G B (E.erase e) (insert t (K ∪ U)) := GraphFacts.part i1 (erase_subset _ _)
    have rest := ih _ ((card_erase_lt_of_mem he).trans_eq hm) (E.erase e) rfl
      (g.mono sub Subset.rfl) (dj.mono_right (erase_subset _ _)) k1' i1'
    rw [q1] at h
    rw [q2] at g ⊢
    rcases h with h|h
    · exact r.a1 e q3 g h rest
    · have be : DSep G {e} B ({t} ∪ (K ∪ U ∪ E.erase e)) := by
        have := GraphFacts.weakUnion (Y := {e}) (U := E.erase e)
          (by rw [singleton_union,insert_erase he]; exact i1)
        refine (cz this ?_).symm
        ext i; simp only [mem_union,mem_insert,mem_singleton]; tauto
      have := inter (G := G) (X := {e}) (Y := {t}) (W := B) (Z := K ∪ U ∪ E.erase e)
        (by simp [et]) (by simpa using q4) (by simpa using g.tb)
        (cz h.symm (union_comm _ _)) be
      exact r.a2 e q3 g (GraphFacts.part this subset_union_right).symm
        (GraphFacts.part this subset_union_left).symm rest
  · refine fin E g dj k1 i1 ?_
    obtain ⟨ta,tb,ya,yb,ab⟩ := g
    simp only [mem_union,not_or] at ta ya
    simp only [disjoint_union_left] at dj ab
    exact trouble hg ty (by simp only [mem_union]; tauto) (by simp only [mem_union]; tauto)
      dj.2 dj.1 ab.2.symm ku.symm ab.1.2 k1 h2
      (fun e he h => no ⟨e,he,Or.inl h⟩) (fun e he h => no ⟨e,he,Or.inr h⟩)

/-- The first removal sequence can be followed for the second formula. -/
theorem convert (hg : Acyclic G) (r : Rules G t y P) (ty : t ≠ y) {A B : Finset ι}
    (h : Tw G t y A B) : ∀ E : Finset ι, Good t y (A ∪ E) B → Disjoint A E →
      DSep G {y} {t} (A ∪ E ∪ B) → DSep G B E (insert t A) → P (A ∪ E) B := by
  induction h with
  | @ci A B d s =>
    intro E g dj k1 i1
    have ty' : Disjoint ({y} : Finset ι) {t} := by simp [ty.symm]
    have c := GraphFacts.compose hg s.symm i1
    have c' : DSep G {y} B ({t} ∪ (A ∪ E)) := by
      refine cz (GraphFacts.weakUnion c).symm ?_
      ext i; simp only [mem_union,mem_insert,mem_singleton]; tauto
    have k := inter ty' (by simpa using g.yb) (by simpa using g.tb)
      (cz k1 (union_comm _ _)) c'
    exact r.c4 g (GraphFacts.part k subset_union_right) (GraphFacts.part k subset_union_left) d
  | @cii A B d b s =>
    intro E g dj k1 i1
    have g0 := g.mono (subset_union_left : A ⊆ A ∪ E) Subset.rfl
    have k := contract hg (X := B) (Y := A) (W := E) (Z := {t}) g0.ab.symm
      (by simpa using g0.ta) dj s (cz i1 (by rw [union_comm]; rfl))
    exact r.c5 g d b k1 k.symm
  | @ciii A B d b s =>
    intro E g dj k1 i1
    have main := eject hg r ty (K := ∅) (U := A) (B := B) (by simp)
      (by simpa only [empty_union] using s) (by
        intro E g dj k1 i1 ue
        simp only [empty_union] at g dj k1 i1 ue ⊢
        have ya : y ∉ A := fun h => g.ya (by simp [h])
        have ta : t ∉ A := fun h => g.ta (by simp [h])
        have bE : Disjoint B E := (g.ab.mono_left subset_union_right).symm
        have aB : Disjoint A B := g.ab.mono_left subset_union_left
        -- B and A are apart from E given t
        have be := inter (G := G) (X := E) (Y := B) (W := A) (Z := {t}) bE.symm dj.symm aB.symm
          (cz i1.symm (by rw [union_comm]; rfl)) (cz ue.symm (by rw [union_comm]; rfl))
        have yA : DSep G {y} A ({t} ∪ (E ∪ B)) := by
          refine cz (GraphFacts.weakUnion (GraphFacts.compose hg s.symm ue)).symm ?_
          ext i; simp only [mem_union,mem_insert,mem_singleton]; tauto
        have k := inter (G := G) (X := {y}) (Y := {t}) (W := A) (Z := E ∪ B) (by simp [ty.symm])
          (by simpa using ya) (by simpa using ta) (cz k1 (union_assoc _ _ _)) yA
        have base : P E B := r.c5 (g.mono subset_union_right Subset.rfl) d b
          (GraphFacts.part k subset_union_left) (GraphFacts.part be subset_union_left)
        have hA := GraphFacts.part k subset_union_right
        clear k be yA ue i1 k1 s
        have loop : ∀ S : Finset ι, S ⊆ A → P (S ∪ E) B := by
          intro S
          induction S using Finset.induction_on with
          | empty => intro _; simpa using base
          | @insert c S hc ih =>
            intro hs
            obtain ⟨cA,sA⟩ := insert_subset_iff.mp hs
            rw [insert_union]
            refine r.a1 c ?_ (g.mono ?_ Subset.rfl) ?_ (ih sA)
            · simp [hc,disjoint_left.mp dj cA]
            · rw [← insert_union]; exact union_subset_union hs Subset.rfl
            · have := GraphFacts.weakUnion (Y := {c}) (U := S)
                (GraphFacts.part hA (by rw [singleton_union]; exact hs))
              exact cz this (union_assoc _ _ _).symm
        exact loop A Subset.rfl) E
      (by simpa only [empty_union] using g) (by simpa only [empty_union] using dj)
      (by simpa only [empty_union] using k1) (by simpa only [empty_union] using i1)
    simpa only [empty_union] using main
  | @al A B c hc s _ ih =>
    intro E g dj k1 i1
    have e : insert c A ∪ E = A ∪ ({c} ∪ E) := by
      ext i; simp only [mem_union,mem_insert,mem_singleton]; tauto
    obtain ⟨cE,aE⟩ := disjoint_insert_left.mp dj
    have cB : c ∉ B := disjoint_left.mp g.ab (by simp)
    have ct : c ≠ t := by rintro rfl; exact g.ta (by simp)
    have k := contract hg (X := B) (Y := {c}) (W := E) (Z := insert t A) (by simpa using cB)
      (by simp [ct,hc]) (by simpa using cE) s
      (cz i1 (by ext i; simp only [mem_union,mem_insert,mem_singleton]; tauto))
    rw [e] at g k1 ⊢
    exact ih _ g (disjoint_union_right.mpr ⟨by simpa using hc,aE⟩) k1 k
  | @be A B c hc s _ ih =>
    intro E g dj k1 i1
    have q : A ∪ {c} = insert c A := by rw [union_comm]; rfl
    have main := eject hg r ty (K := A) (U := {c}) (B := B) (by simpa using hc) s (by
        intro E g dj k1 i1 ue
        rw [q] at g dj k1 i1 ⊢
        obtain ⟨cE,aE⟩ := disjoint_insert_left.mp dj
        have cB : c ∉ B := disjoint_left.mp g.ab (by simp)
        have ct : c ≠ t := by rintro rfl; exact g.ta (by simp)
        have cy : c ≠ y := by rintro rfl; exact g.ya (by simp)
        have bE : Disjoint B E := (g.ab.mono_left subset_union_right).symm
        have be := inter (G := G) (X := E) (Y := B) (W := {c}) (Z := insert t A) bE.symm
          (by simpa using cE) (by simpa using cB)
          (cz i1.symm (by ext i; simp only [mem_union,mem_insert,mem_singleton]; tauto))
          (cz ue.symm (by ext i; simp only [mem_union,mem_insert]; tauto))
        have yc : DSep G {y} {c} ({t} ∪ (A ∪ E ∪ B)) := by
          refine cz (GraphFacts.weakUnion (GraphFacts.compose hg s.symm ue)).symm ?_
          ext i; simp only [mem_union,mem_insert,mem_singleton]; tauto
        have k := inter (G := G) (X := {y}) (Y := {t}) (W := {c}) (Z := A ∪ E ∪ B)
          (by simp [ty.symm]) (by simp [cy.symm]) (by simp [ct.symm])
          (cz k1 (by rw [insert_union,insert_union]; rfl)) yc
        have g' := g
        rw [insert_union] at g' ⊢
        refine r.a1 c (by simp [hc,cE]) g' (GraphFacts.part k subset_union_right) ?_
        exact ih E (g'.mono (subset_insert _ _) Subset.rfl) aE
          (GraphFacts.part k subset_union_left) (GraphFacts.part be subset_union_left).symm) E
      (by rwa [q]) (by rwa [q]) (by rwa [q]) (by rwa [q])
    rwa [q] at main
  | @ga A B c hc s _ ih =>
    intro E g dj k1 i1
    have ct : c ≠ t := by rintro rfl; exact g.tb (by simp)
    have cy : c ≠ y := by rintro rfl; exact g.yb (by simp)
    have cAE : c ∉ A ∪ E := disjoint_right.mp g.ab (by simp)
    simp only [mem_union,not_or] at cAE
    have ce : DSep G {c} E (insert t A ∪ B) := by
      have := GraphFacts.weakUnion (X := E) (Y := {c}) (U := B) (by rw [singleton_union]; exact i1.symm)
      exact cz this.symm (union_comm _ _)
    have g0 := g.mono (subset_union_left : A ⊆ A ∪ E) (subset_insert c B)
    have k := contract hg (X := {c}) (Y := insert t A) (W := E) (Z := B) (by simp [ct,cAE.1])
      (by simp [g0.tb,g0.ab]) (by
        rw [disjoint_insert_left]
        exact ⟨fun h => g.ta (by simp [h]),dj⟩) s.symm ce
    have k2 : DSep G {t} {c} (A ∪ E ∪ B) := by
      have := GraphFacts.weakUnion (X := {c}) (Y := {t}) (U := A ∪ E) (Z := B)
        (by simpa only [singleton_union,insert_union] using k)
      exact this.symm
    have k3 := contract hg (X := {t}) (Y := {c}) (W := {y}) (Z := A ∪ E ∪ B) (by simp [ct.symm])
      (by simp [cAE,hc]) (by simp [cy]) k2 (cz k1.symm (by rw [union_insert]; rfl))
    refine r.b1 c hc g ?_ (ih E (g.mono Subset.rfl (subset_insert _ _)) dj
      (GraphFacts.part k3 subset_union_right).symm
      (GraphFacts.part i1.symm (subset_insert _ _)).symm)
    refine (GraphFacts.part k ?_).symm
    intro i; simp only [mem_union,mem_insert]; tauto
  | @de A B c hc s _ ih =>
    intro E g dj k1 i1
    have ct : c ≠ t := by rintro rfl; exact g.tb (by simp)
    have cy : c ≠ y := by rintro rfl; exact g.yb (by simp)
    have cAE : c ∉ A ∪ E := disjoint_right.mp g.ab (by simp)
    have ce : DSep G {c} E (insert t (A ∪ B)) := by
      have := GraphFacts.weakUnion (X := E) (Y := {c}) (U := B) (by rw [singleton_union]; exact i1.symm)
      refine cz this.symm ?_
      ext i; simp only [mem_union,mem_insert]; tauto
    have yc : DSep G {y} {c} ({t} ∪ (A ∪ E ∪ B)) := by
      refine cz (GraphFacts.weakUnion (GraphFacts.compose hg s.symm ce)).symm ?_
      ext i; simp only [mem_union,mem_insert,mem_singleton]; tauto
    have k := inter (G := G) (X := {y}) (Y := {t}) (W := {c}) (Z := A ∪ E ∪ B)
      (by simp [ty.symm]) (by simp [cy.symm]) (by simp [ct.symm])
      (cz k1 (by rw [union_insert]; rfl)) yc
    exact r.b2 c hc g (GraphFacts.part k subset_union_right)
      (ih E (g.mono Subset.rfl (subset_insert _ _)) dj (GraphFacts.part k subset_union_left)
        (GraphFacts.part i1.symm (subset_insert _ _)).symm)
end
end Final
namespace Final
open IdTheory.SetTools IdTheory.SetTools.Binary
section Roles
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}

/-- The binding with the given roles. -/
def mk (t y : Fin n) (A B : Finset (Fin n)) : Fin (2 + 2) → Finset (Fin n) := ![{t},{y},A,B]

theorem mk_eq {R : Fin 4 → Finset (Fin n)} (hr : Binding (k := 2) R t y) :
    R = mk t y (R 2) (R 3) := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl|rfl|rfl|rfl
  · exact hr.treatment
  · exact hr.outcome
  · rfl
  · rfl

theorem bind_mk (ty : t ≠ y) (g : Good t y A B) : Binding (k := 2) (mk t y A B) t y := by
  refine ⟨rfl,rfl,?_⟩
  obtain ⟨ta,tb,ya,yb,ab⟩ := g
  change ∀ i j : Fin 4, i ≠ j → Disjoint (mk t y A B i) (mk t y A B j)
  intro i j hij
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl <;>
    first
    | exact (hij rfl).elim
    | (simp [mk,ta,tb,ya,yb,ab,ab.symm,ty,ty.symm]; done)
    | exact ab
    | exact ab.symm

theorem good_of (hr : Binding (k := 2) (mk t y A B) t y) : t ≠ y ∧ Good t y A B := by
  have h (i j : Fin 4) (e : i ≠ j) := hr.disjoint i j e
  refine ⟨?_,?_,?_,?_,?_,h 2 3 (by decide)⟩
  · simpa [mk] using h 0 1 (by decide)
  · simpa [mk] using h 0 2 (by decide)
  · simpa [mk] using h 0 3 (by decide)
  · simpa [mk] using h 1 2 (by decide)
  · simpa [mk] using h 1 3 (by decide)

theorem rem0 (v : Fin n) : remove (mk t y A B) 0 v = mk t y (A \ {v}) B := by
  refine funext (fun (i : Fin 4) => ?_)
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl|rfl|rfl|rfl
  · exact Function.update_of_ne (by decide) _ _
  · exact Function.update_of_ne (by decide) _ _
  · exact Function.update_self _ _ _
  · exact Function.update_of_ne (by decide) _ _

theorem rem1 (v : Fin n) : remove (mk t y A B) 1 v = mk t y A (B \ {v}) := by
  refine funext (fun (i : Fin 4) => ?_)
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl|rfl|rfl|rfl
  · exact Function.update_of_ne (by decide) _ _
  · exact Function.update_of_ne (by decide) _ _
  · exact Function.update_of_ne (by decide) _ _
  · exact Function.update_self _ _ _

theorem insert_sd {c : Fin n} (hc : c ∉ A) : insert c A \ {c} = A := by
  rw [← erase_eq,erase_insert hc]

theorem drop0 (ty : t ≠ y) {c : Fin n} (hc : c ∉ A) (g : Good t y (insert c A) B)
    (h : DSep G {y} {c} (A ∪ B) ∨ DSep G B {c} A ∧ DSep G {t} {c} A) :
    (D_3 0).HoldsSets G (isolateRole (mk t y (insert c A) B) 0 c) := by
  change (Aux09.D 0).HoldsSets G (isolateRole (mk t y (insert c A) B) 0 c)
  apply (Aux09.dropA_iff G (bind_mk ty g) c).mpr
  change DSep G {y} {c} ((insert c A \ {c}) ∪ B) ∨
    DSep G B {c} (insert c A \ {c}) ∧ DSep G {t} {c} (insert c A \ {c})
  rwa [insert_sd hc]

theorem drop1 (ty : t ≠ y) {c : Fin n} (hc : c ∉ B) (g : Good t y A (insert c B))
    (h : DSep G A {c} B ∨ DSep G {y} {c} (A ∪ B)) :
    (D_3 1).HoldsSets G (isolateRole (mk t y A (insert c B)) 1 c) := by
  apply (Aux11.dropB_iff (bind_mk ty g) c).mpr
  change DSep G A {c} (insert c B \ {c}) ∨ DSep G {y} {c} (A ∪ (insert c B \ {c}))
  rwa [insert_sd hc]

theorem step0 (ty : t ≠ y) {c : Fin n} (hc : c ∉ A) (g : Good t y (insert c A) B)
    (h : DSep G {y} {c} (A ∪ B) ∨ DSep G B {c} A ∧ DSep G {t} {c} A)
    (p : H_3 n G (mk t y A B)) : H_3 n G (mk t y (insert c A) B) := by
  refine GraphCond.Pruned.step (mk t y (insert c A) B) 0 c (mem_insert_self c A) (drop0 ty hc g h) ?_
  rw [rem0,insert_sd hc]
  exact p

theorem step1 (ty : t ≠ y) {c : Fin n} (hc : c ∉ B) (g : Good t y A (insert c B))
    (h : DSep G A {c} B ∨ DSep G {y} {c} (A ∪ B))
    (p : H_3 n G (mk t y A B)) : H_3 n G (mk t y A (insert c B)) := by
  refine GraphCond.Pruned.step (mk t y A (insert c B)) 1 c (mem_insert_self c B) (drop1 ty hc g h) ?_
  rw [rem1,insert_sd hc]
  exact p

theorem rules (ty : t ≠ y) : Rules G t y (fun A B => H_3 n G (mk t y A B)) where
  a1 _ hc g h p := step0 ty hc g (.inl h) p
  a2 _ hc g h k p := step0 ty hc g (.inr ⟨h,k⟩) p
  b1 _ hc g h p := step1 ty hc g (.inl h) p
  b2 _ hc g h p := step1 ty hc g (.inr h) p
  c4 {A B} g h k d := by
    apply GraphCond.Pruned.base
    left
    have r0 : mk t y A B 0 = {t} := rfl
    have r1 : mk t y A B 1 = {y} := rfl
    have r2 : mk t y A B 2 = A := rfl
    have r3 : mk t y A B 3 = B := rfl
    simp only [Crit.sets,C_3,Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,
      List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty,
      r0,r1,r2,r3,mem_singleton,exists_eq_left]
    exact .inr (.inr (.inr (.inl ⟨h,k,d⟩)))
  c5 {A B} g a d k h := by
    apply GraphCond.Pruned.base
    left
    have r0 : mk t y A B 0 = {t} := rfl
    have r1 : mk t y A B 1 = {y} := rfl
    have r2 : mk t y A B 2 = A := rfl
    have r3 : mk t y A B 3 = B := rfl
    simp only [Crit.sets,C_3,Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,
      List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty,
      r0,r1,r2,r3,mem_singleton,exists_eq_left]
    exact .inr (.inr (.inr (.inr (.inl ⟨a,d,k,h⟩))))

theorem tw_of {R : Fin (2 + 2) → Finset (Fin n)} (h : Crit.Pruned Aux12.C Aux12.D G R) :
    Binding (k := 2) R t y → Tw G t y (R 2) (R 3) := by
  induction h with
  | base R h =>
    intro hr
    rcases (Aux12.criterion_iff G hr).mp h with ⟨a,b⟩|⟨a,b,c⟩|⟨a,b,c⟩
    · exact .ci a.symm b
    · exact .cii a b.symm c.symm
    · exact .ciii a b.symm c
  | step R i v hin hd _ ih =>
    intro hr
    have tw := ih (Probability.binding_remove hr i v)
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · have e2 : remove R 0 v 2 = R 2 \ {v} := Function.update_self _ _ _
      have e3 : remove R 0 v 3 = R 3 := Function.update_of_ne (by decide) _ _
      rw [e2,e3] at tw
      have hin' : v ∈ R 2 := hin
      have e : insert v (R 2 \ {v}) = R 2 := by rw [← erase_eq,insert_erase hin']
      rw [← e]
      rcases (Aux12.dropA_iff G hr v).mp hd with h|h
      · exact .al v (by simp) h tw
      · exact .be v (by simp) h tw
    · have e2 : remove R 1 v 2 = R 2 := Function.update_of_ne (by decide) _ _
      have e3 : remove R 1 v 3 = R 3 \ {v} := Function.update_self _ _ _
      rw [e2,e3] at tw
      have hin' : v ∈ R 3 := hin
      have e : insert v (R 3 \ {v}) = R 3 := by rw [← erase_eq,insert_erase hin']
      rw [← e]
      rcases (Aux12.dropB_iff G hr v).mp hd with h|h
      · exact .ga v (by simp) h tw
      · exact .de v (by simp) h tw

/-- Necessity for the third formula when both roles block T from Y. -/
theorem third_of_sep (hg : Acyclic G) (ty : t ≠ y) (g : Good t y A B)
    (hv : SetFormula.ValidAll G (Aux11.F.bindSets (mk t y A B)) t y)
    (k : DSep G {y} {t} (A ∪ B)) : H_3 n G (mk t y A B) := by
  have hr := bind_mk ty g
  have v12 : SetFormula.ValidAll G (Aux12.F.bindSets (mk t y A B)) t y := by
    intro card M x
    rw [← hv card M x,Aux11.eval_score hr,Aux12.eval_score hr]
    unfold Aux11.score Aux12.score
    refine sum_congr rfl fun z _ => ?_
    rw [insert_eq]
    congr 2
    exact markov hg M k z
  have tw := tw_of (Aux12.necessary n G hg _ t y hr v12) hr
  have := convert hg (rules ty) ty (A := A) (B := B) tw ∅ (by simpa using g) (by simp)
    (by simpa using k) (sepEmpty G _ _)
  simpa only [union_empty] using this
end Roles
end Final
namespace Final
open IdTheory.SetTools IdTheory.SetTools.Binary
section Cuts
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι} {X Y Z W V : Finset ι}

omit [Fintype ι] in
theorem sdSelf {s : ι} (h : s ∉ X) : X \ {s} = X := by
  rw [← erase_eq,erase_eq_of_notMem h]

theorem sinkReach {s w : ι} (hs : ∀ k, s ∉ G k) (p : Reaches G s w) : s = w := by
  rcases Relation.ReflTransGen.cases_head p with h|⟨c,hc,_⟩
  · exact h
  · exact absurd hc (hs c)

/-- Edges out of the conditioning set do not matter. -/
theorem undS (h : DSep (under G Z) X Y Z) : DSep G X Y Z := by
  have sub : ancestors G (X ∪ Y ∪ Z) ⊆ ancestors (under G Z) (X ∪ Y ∪ Z) := by
    intro i hi
    obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hi
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact ancSelf _ _ hw
    | @head a c e _ ih =>
      by_cases az : a ∈ Z
      · exact ancSelf _ _ (by simp [az])
      · exact paClosed _ _ (ih (anc_iff_reaches.mpr ⟨w,hw,by assumption⟩))
          (mem_sdiff.mpr ⟨e,az⟩)
  apply transferSep h
  intro i j iz jz e
  refine ⟨sub e.1,sub e.2.1,?_⟩
  rcases e.2.2 with e|e|⟨c,hc,e,f⟩
  · exact .inl (mem_sdiff.mpr ⟨e,jz⟩)
  · exact .inr (.inl (mem_sdiff.mpr ⟨e,iz⟩))
  · exact .inr (.inr ⟨c,sub hc,mem_sdiff.mpr ⟨e,iz⟩,mem_sdiff.mpr ⟨f,jz⟩⟩)

/-- A vertex without edges is separated from everything. -/
theorem isoSep {s : ι} (h0 : G s = ∅) (hs : ∀ k, s ∉ G k) (sx : s ∉ X) :
    DSep G X {s} Z := by
  refine GraphFacts.paintSep (L := ancestors G (X ∪ {s} ∪ Z)) ⟨fun i => i ≠ s,?_,?_,?_⟩ Subset.rfl
  · intro i hi _
    exact ne_of_mem_of_not_mem hi sx
  · intro i hi _ h
    exact h (mem_singleton.mp hi)
  · intro k _ i hi j hj _ _
    by_cases ks : k = s
    · subst ks
      rw [h0] at hi hj
      simp only [insert_empty_eq,mem_singleton] at hi hj
      rw [hi,hj]
    · have f (i) (hi : i ∈ insert k (G k)) : i ≠ s := by
        rintro rfl
        rcases mem_insert.mp hi with e|e
        · exact ks e.symm
        · exact hs k e
      exact iff_of_true (f i hi) (f j hj)

/-- Edges into an unrelated sink do not matter. -/
theorem barSink {s : ι} (hs : ∀ k, s ∉ G k) (ns : s ∉ X ∪ Y ∪ Z)
    (h : DSep (bar G {s}) X Y Z) : DSep G X Y Z := by
  have ne (i) (hi : i ∈ ancestors G (X ∪ Y ∪ Z)) : i ≠ s := by
    rintro rfl
    obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hi
    exact ns (sinkReach hs p ▸ hw)
  have ed {i j : ι} (hj : j ≠ s) (e : i ∈ G j) : i ∈ bar G {s} j := by
    simpa [bar,hj] using e
  have sub : ancestors G (X ∪ Y ∪ Z) ⊆ ancestors (bar G {s}) (X ∪ Y ∪ Z) := by
    intro i hi
    obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hi
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact ancSelf _ _ hw
    | @head a c e q ih =>
      have hc := anc_iff_reaches.mpr ⟨w,hw,q⟩
      exact paClosed _ _ (ih hc) (ed (ne c hc) e)
  apply transferSep h
  intro i j _ _ e
  refine ⟨sub e.1,sub e.2.1,?_⟩
  have h1 := ne i e.1
  have h2 := ne j e.2.1
  rcases e.2.2 with e|e|⟨c,hc,e,f⟩
  · exact .inl (ed h1 e)
  · exact .inr (.inl (ed h2 e))
  · exact .inr (.inr ⟨c,sub hc,ed (ne c hc) e,ed (ne c hc) f⟩)

/-- Conditioning on fewer sinks keeps a separation. -/
theorem fewer (hw : ∀ s ∈ W, ∀ k, s ∉ G k) (dj : Disjoint W (X ∪ Y ∪ Z))
    (h : DSep G X Y (Z ∪ W)) : DSep G X Y Z := by
  obtain ⟨P,px,py,ps⟩ := GraphFacts.ofSep h
  have nw (k) (hk : k ∈ ancestors G (X ∪ Y ∪ Z)) (i) (hi : i ∈ insert k (G k)) : i ∉ W := by
    intro iw
    rcases mem_insert.mp hi with rfl|e
    · obtain ⟨w,hw',p⟩ := anc_iff_reaches.mp hk
      have := sinkReach (hw i iw) p
      subst this
      exact disjoint_left.mp dj iw hw'
    · exact hw i iw k e
  have out {i} (hi : i ∈ X ∪ Y ∪ Z) (hz : i ∉ Z) : i ∉ Z ∪ W := by
    rw [mem_union,not_or]
    exact ⟨hz,fun e => disjoint_left.mp dj e hi⟩
  refine GraphFacts.paintSep (L := ancestors G (X ∪ Y ∪ Z)) ⟨P,?_,?_,?_⟩ Subset.rfl
  · exact fun i hi hz => px i hi (out (by simp [hi]) hz)
  · exact fun i hi hz => py i hi (out (by simp [hi]) hz)
  · intro k hk i hi j hj iz jz
    refine ps k (ancU (union_subset_union Subset.rfl subset_union_left) hk) i hi j hj ?_ ?_
    · rw [mem_union,not_or]; exact ⟨iz,nw k hk i hi⟩
    · rw [mem_union,not_or]; exact ⟨jz,nw k hk j hj⟩

/-- If X is apart from t, a separation of X without t is one with t. -/
theorem cutT {t : ι} (tZ : t ∉ Z) (sk : ∀ s ∈ V ∪ Z, ∀ k, s ∉ G k)
    (h1 : DSep G X {t} Z) (h2 : DSep (isolate G t) X V Z) : DSep G X V Z := by
  obtain ⟨Q,qx,qt,qs⟩ := GraphFacts.ofSep h1
  obtain ⟨P,px,pv,ps⟩ := GraphFacts.ofSep h2
  have nqt : ¬ Q t := qt t (mem_singleton_self t) tZ
  have tL : t ∈ ancestors G (X ∪ {t} ∪ Z) := ancSelf _ _ (by simp)
  have ZL {i} (h : i ∈ Z) : i ∈ ancestors G (X ∪ {t} ∪ Z) := ancSelf _ _ (by simp [h])
  have ed {i k : ι} (it : i ≠ t) (kt : k ≠ t) (e : i ∈ G k) : i ∈ isolate G t k := by
    simp [isolate,kt,e,it]
  have fam {i k : ι} (it : i ≠ t) (kt : k ≠ t) (e : i ∈ insert k (G k)) :
      i ∈ insert k (isolate G t k) :=
    (mem_insert.mp e).elim (fun h => h ▸ mem_insert_self _ _)
      (fun h => mem_insert_of_mem (ed it kt h))
  have down (m) (p : Reaches G m t) : m ∉ Z ∧ ¬ Q m ∧ m ∈ ancestors G (X ∪ {t} ∪ Z) := by
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨tZ,nqt,tL⟩
    | @head a c e _ ih =>
      have az : a ∉ Z := fun h => sk a (mem_union_right _ h) c e
      exact ⟨az,fun h => ih.2.1 ((qs c ih.2.2 a (mem_insert_of_mem e) c (mem_insert_self _ _)
        az ih.1).mp h),paClosed _ _ ih.2.2 e⟩
  have iso (m w) (p : Reaches G m w) : ¬ Reaches G m t → Reaches (isolate G t) m w := by
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ => .refl
    | @head a c e _ ih =>
      intro na
      have nc : ¬ Reaches G c t := fun h => na (Relation.ReflTransGen.head e h)
      exact Relation.ReflTransGen.head (ed (by rintro rfl; exact na .refl)
        (by rintro rfl; exact nc .refl) e) (ih nc)
  have up (m v) (hv : v ∈ V) (p : Reaches G m v) : m ∉ ancestors G (X ∪ {t} ∪ Z) →
      m ∈ ancestors (isolate G t) (X ∪ V ∪ Z) ∧ ¬ P m := by
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun h => ⟨ancSelf _ _ (by simp [hv]),pv v hv (fun z => h (ZL z))⟩
    | @head a c e _ ih =>
      intro na
      have nc : c ∉ ancestors G (X ∪ {t} ∪ Z) := fun h => na (paClosed _ _ h e)
      obtain ⟨cL,cP⟩ := ih nc
      have at' : a ≠ t := by rintro rfl; exact na tL
      have ct : c ≠ t := by rintro rfl; exact nc tL
      exact ⟨paClosed _ _ cL (ed at' ct e),fun h => cP ((ps c cL a (mem_insert_of_mem (ed at' ct e))
        c (mem_insert_self _ _) (fun z => na (ZL z)) (fun z => nc (ZL z))).mp h)⟩
  have key : ∀ k ∈ ancestors G (X ∪ V ∪ Z), ∀ i ∈ insert k (G k), ∀ j ∈ insert k (G k),
      i ∉ Z → j ∉ Z → (P i ∧ Q i ∧ i ∈ ancestors G (X ∪ {t} ∪ Z)) →
      (P j ∧ Q j ∧ j ∈ ancestors G (X ∪ {t} ∪ Z)) := by
    intro k hk i hi j hj iz jz ⟨pi,qi,iL⟩
    have it : i ≠ t := by rintro rfl; exact nqt qi
    obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hk
    by_cases kQ : k ∈ ancestors G (X ∪ {t} ∪ Z)
    · by_cases kt : Reaches G k t
      · obtain ⟨kz,nk,_⟩ := down k kt
        exact absurd ((qs k kQ i hi k (mem_insert_self _ _) iz kz).mp qi) nk
      · have kP : k ∈ ancestors (isolate G t) (X ∪ V ∪ Z) :=
          anc_iff_reaches.mpr ⟨w,hw,iso k w p kt⟩
        have kt' : k ≠ t := by rintro rfl; exact kt .refl
        have qj := (qs k kQ i hi j hj iz jz).mp qi
        have jt : j ≠ t := by rintro rfl; exact nqt qj
        exact ⟨(ps k kP i (fam it kt' hi) j (fam jt kt' hj) iz jz).mp pi,qj,
          insert_subset kQ (paClosed _ _ kQ) hj⟩
    · have wV : w ∈ V := by
        by_contra nv
        apply kQ
        refine anc_iff_reaches.mpr ⟨w,?_,p⟩
        simp only [mem_union,mem_singleton] at hw ⊢
        tauto
      obtain ⟨kP,nk⟩ := up k w wV p kQ
      have kt' : k ≠ t := by rintro rfl; exact kQ tL
      exact absurd ((ps k kP i (fam it kt' hi) k (mem_insert_self _ _) iz
        (fun z => kQ (ZL z))).mp pi) nk
  refine GraphFacts.paintSep (L := ancestors G (X ∪ V ∪ Z))
    ⟨fun i => P i ∧ Q i ∧ i ∈ ancestors G (X ∪ {t} ∪ Z),?_,?_,?_⟩ Subset.rfl
  · exact fun i hi hz => ⟨px i hi hz,qx i hi hz,ancSelf _ _ (by simp [hi])⟩
  · exact fun i hi hz h => pv i hi hz h.1
  · exact fun k hk i hi j hj iz jz => ⟨key k hk i hi j hj iz jz,key k hk j hj i hi jz iz⟩

/-- In a tight connection of sinks, a member of one role is not apart from the other role. -/
theorem both (hg : Acyclic G) {t y v : ι} {S U : Finset ι} (hv : v ∈ S)
    (tS : t ∉ S) (yS : y ∉ S) (sk : ∀ s ∈ S ∪ U, ∀ k, s ∉ G k)
    (mt : ¬ DSep G {t} {v} ((S \ {v}) ∪ U))
    (my : ¬ DSep (isolate G t) {y} {v} ((S \ {v}) ∪ U))
    (h : DSep (isolate G t) {v} U (S \ {v})) : ¬ DSep G {y} {t} S := by
  intro hs
  have sub : (isolate G t).Sub G := by
    intro i
    unfold isolate
    split
    · exact empty_subset _
    · exact sdiff_subset
  have ac : Acyclic (isolate G t) := by
    obtain ⟨r,hr⟩ := hg
    exact ⟨r,fun i j hj => hr i j (sub i hj)⟩
  have ny : ¬ DSep G {y} {v} (S \ {v}) := by
    intro k
    have c := GraphFacts.compose ac (GraphFacts.subgraph sub k).symm h
    exact my (cz (GraphFacts.weakUnion c).symm (union_comm _ _))
  have nt : ¬ DSep G {t} {v} (S \ {v}) := by
    intro k
    have c := cutT (X := {v}) (V := U) (Z := S \ {v}) (by simp [tS]) (by
      intro s hs'
      apply sk s
      simp only [mem_union,mem_sdiff] at hs' ⊢
      tauto) k.symm h
    exact mt (cz (GraphFacts.weakUnion (GraphFacts.compose hg k.symm c)).symm (union_comm _ _))
  have nv : v ∉ ancestors G ({y} ∪ {t} ∪ (S \ {v})) := by
    intro ha
    obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp ha
    have e := sinkReach (sk v (by simp [hv])) p
    subst e
    simp only [mem_union,mem_singleton,mem_sdiff] at hw
    rcases hw with (rfl|rfl)|⟨_,h⟩
    · exact yS hv
    · exact tS hv
    · simp at h
  have e : insert v (S \ {v}) = S := by rw [← erase_eq,insert_erase hv]
  rcases sink hg nv (by rwa [e]) with k|k
  · exact ny k
  · exact nt k
end Cuts

section Blocked
variable {n : ℕ} {t y : Fin n}

/-- Validity with T apart from Y given B keeps T apart from Y given both roles, for sinks. -/
theorem blocked (ty : t ≠ y) (m : ℕ) : ∀ (G : Graph (Fin n)) (A B : Finset (Fin n)),
    A.card + B.card = m → Acyclic G → Good t y A B → (∀ s ∈ A ∪ B, ∀ k, s ∉ G k) →
    SetFormula.ValidAll G (Aux11.F.bindSets (mk t y A B)) t y → DSep G {t} {y} B →
    DSep G {y} {t} (A ∪ B) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
  intro G A B hm hg g sk hv hw
  by_contra hn
  have min : ∀ s ∈ A ∪ B, DSep G {y} {t} ((A ∪ B) \ {s}) := by
    intro s hs
    have sub : (bar G {s}).Sub G := by
      intro i
      unfold bar
      split
      · exact empty_subset _
      · exact Subset.rfl
    have ac := acyclic_subgraph hg sub
    have j0 : bar G {s} s = ∅ := by simp [bar]
    have js : ∀ k, s ∉ bar G {s} k := fun k h => sk s hs k (sub k h)
    have st : s ≠ t := by
      rintro rfl
      exact (mem_union.mp hs).elim g.ta g.tb
    have sy : s ≠ y := by
      rintro rfl
      exact (mem_union.mp hs).elim g.ya g.yb
    have vj : SetFormula.ValidAll (bar G {s}) (Aux11.F.bindSets (mk t y A B)) t y :=
      fun card => (hv card).anti sub
    have hr := bind_mk ty g
    apply barSink (sk s hs) (by simp [st,sy])
    rcases mem_union.mp hs with sA|sB
    · have sb : s ∉ B := disjoint_left.mp g.ab sA
      have e : (A ∪ B) \ {s} = (A \ {s}) ∪ B := by
        rw [union_sdiff_distrib,sdSelf sb]
      have eA : insert s (A \ {s}) = A := by rw [← erase_eq,insert_erase sA]
      rw [e]
      have hd := drop0 (G := bar G {s}) (c := s) (A := A \ {s}) (B := B) ty (by simp)
        (by rwa [eA]) (.inl (isoSep j0 js (by simp [sy])))
      rw [eA] at hd
      refine ih _ ?_ (bar G {s}) (A \ {s}) B rfl ac (g.mono sdiff_subset Subset.rfl) ?_ ?_
        (GraphFacts.subgraph sub hw)
      · rw [← hm,← erase_eq]
        exact Nat.add_lt_add_right (card_erase_lt_of_mem sA) _
      · intro v hv k h
        refine sk v ?_ k (sub k h)
        simp only [mem_union,mem_sdiff] at hv ⊢
        tauto
      · intro card M x
        rw [← rem0,← Aux11.removal_preserves ac hr 0 s sA hd M x,vj card M x]
    · have sa : s ∉ A := disjoint_right.mp g.ab sB
      have e : (A ∪ B) \ {s} = A ∪ (B \ {s}) := by
        rw [union_sdiff_distrib,sdSelf sa]
      have eB : insert s (B \ {s}) = B := by rw [← erase_eq,insert_erase sB]
      rw [e]
      have hd := drop1 (G := bar G {s}) (c := s) (A := A) (B := B \ {s}) ty (by simp)
        (by rwa [eB]) (.inr (isoSep j0 js (by simp [sy])))
      rw [eB] at hd
      have w := contract ac (X := {t}) (Y := {s}) (W := {y}) (Z := B \ {s}) (by simp [st.symm])
        (by simp) (by simp [sy]) (isoSep j0 js (by simp [st]))
        (cz (GraphFacts.subgraph sub hw) (by rw [singleton_union,eB]))
      refine ih _ ?_ (bar G {s}) A (B \ {s}) rfl ac (g.mono Subset.rfl sdiff_subset) ?_ ?_
        (GraphFacts.part w subset_union_right)
      · rw [← hm,← erase_eq]
        exact Nat.add_lt_add_left (card_erase_lt_of_mem sB) _
      · intro v hv k h
        refine sk v ?_ k (sub k h)
        simp only [mem_union,mem_sdiff] at hv ⊢
        tauto
      · intro card M x
        rw [← rem1,← Aux11.removal_preserves ac hr 1 s sB hd M x,vj card M x]
  have full {s} (hs : s ∈ A ∪ B) : {s} ∪ (A ∪ B) \ {s} = A ∪ B := by
    rw [singleton_union,← erase_eq,insert_erase hs]
  have my : ∀ v ∈ A ∪ B, ¬ DSep G {y} {v} ((A ∪ B) \ {v}) := by
    intro v hv' h
    exact hn (cz (GraphFacts.weakUnion (GraphFacts.compose hg (min v hv') h)) (full hv'))
  have mt : ∀ v ∈ A ∪ B, ¬ DSep G {t} {v} ((A ∪ B) \ {v}) := by
    intro v hv' h
    exact hn (cz (GraphFacts.weakUnion (GraphFacts.compose hg (min v hv').symm h)) (full hv')).symm
  have eA : ∀ v ∈ A, (A ∪ B) \ {v} = (A \ {v}) ∪ B := by
    intro v hv'
    rw [union_sdiff_distrib,sdSelf (disjoint_left.mp g.ab hv')]
  have eB : ∀ v ∈ B, (A ∪ B) \ {v} = A ∪ (B \ {v}) := by
    intro v hv'
    rw [union_sdiff_distrib,sdSelf (disjoint_right.mp g.ab hv')]
  have neA : A ≠ ∅ := by
    rintro rfl
    exact hn (by simpa using hw.symm)
  obtain ⟨a,ha⟩ := nonempty_of_ne_empty neA
  have hr := bind_mk ty g
  by_cases neB : B = ∅
  · subst neB
    have v9 : SetFormula.ValidAll G (Aux09.F.bindSets (mk t y A ∅)) t y := by
      intro card M x
      rw [← to09 hg hr (sepEmpty G _ _) M x,hv card M x]
    have red : Aux09.Reduced G t y A ∅ := by
      refine ⟨?_,fun v h => absurd h (notMem_empty v)⟩
      intro v h
      have q := eA v h
      refine ⟨fun k => my v (by simp [h]) (cz k q.symm),fun k => mt v (by simp [h]) (cz k.2 ?_)⟩
      rw [q,union_empty]
    rcases Aux09.strong_reduced hg hr v9 red with ⟨_,k,_⟩|⟨_,_,k⟩
    · have k' : DSep G {t} ({a} ∪ (A \ {a})) ∅ := by
        rw [singleton_union,← erase_eq,insert_erase ha]
        exact k.symm
      refine mt a (by simp [ha]) (cz (GraphFacts.weakUnion k') ?_)
      rw [union_empty,union_empty]
    · exact hn k.symm
  obtain ⟨b,hb⟩ := nonempty_of_ne_empty neB
  have sub : (isolate G t).Sub G := by
    intro i
    unfold isolate
    split
    · exact empty_subset _
    · exact sdiff_subset
  have ac := acyclic_subgraph hg sub
  have t0 : isolate G t t = ∅ := by simp [isolate]
  have ts : ∀ k, t ∉ isolate G t k := by
    intro k
    unfold isolate
    split
    · exact notMem_empty _
    · simp
  have my' : ∀ v ∈ A ∪ B, ¬ DSep (isolate G t) {y} {v} ((A ∪ B) \ {v}) := by
    intro v hv' h
    apply my v hv'
    refine cutT ?_ ?_ (min v hv') h
    · intro e
      exact (mem_union.mp (sdiff_subset e)).elim g.ta g.tb
    · intro s hs
      apply sk s
      rcases mem_union.mp hs with h|h
      · rwa [mem_singleton.mp h]
      · exact sdiff_subset h
  have my2 : ∀ v ∈ A ∪ B, ¬ DSep (isolate G t) {y} {v} (insert t ((A ∪ B) \ {v})) := by
    intro v hv' h
    have tv : t ≠ v := by
      rintro rfl
      exact (mem_union.mp hv').elim g.ta g.tb
    have c := contract ac (X := {y}) (Y := {t}) (W := {v}) (Z := (A ∪ B) \ {v}) (by simp [ty.symm])
      (by simp [g.ta,g.tb]) (by simp [tv]) (isoSep t0 ts (by simp [ty])) h
    exact my' v hv' (GraphFacts.part c subset_union_right)
  have v13 : SetFormula.ValidAll (isolate G t) (Aux13.F.bindSets (mk t y A B)) t y := by
    intro card M x
    rw [← (hv card).anti sub M x,Aux11.eval_score hr,Aux13.eval_score hr]
    unfold Aux11.score Aux13.score
    refine sum_congr rfl fun z _ => ?_
    have e1 := markov ac M (isoSep t0 ts g.ta : DSep (isolate G t) A {t} ∅) z
    have e2 := markov ac M (isoSep t0 ts (by simp [ty]) : DSep (isolate G t) {y} {t} (A ∪ B)) z
    rw [union_empty] at e1
    rw [insert_eq]
    change cond M.joint A ∅ z * (cond M.joint B ∅ z * cond M.joint {y} ({t} ∪ (A ∪ B)) z) =
      cond M.joint A {t} z * (cond M.joint B ∅ z * cond M.joint {y} (A ∪ B) z)
    rw [e1,e2]
  have sepA : DSep G {y} {t} A := by
    have k := min b (by simp [hb])
    rw [eB b hb] at k
    refine fewer (W := B \ {b}) ?_ ?_ k
    · exact fun s hs => sk s (mem_union_right _ (sdiff_subset hs))
    · refine disjoint_of_subset_left sdiff_subset ?_
      simp only [disjoint_union_right,disjoint_singleton_right]
      exact ⟨⟨g.yb,g.tb⟩,g.ab.symm⟩
  have red : Aux13.Reduced (isolate G t) t y A B := by
    constructor
    · intro v h
      have hs : v ∈ A ∪ B := mem_union_left _ h
      constructor
      · intro k
        have k' : DSep (isolate G t) {v} B (A \ {v}) := GraphFacts.part k.symm (subset_insert _ _)
        exact both hg h g.ta g.ya sk (by rw [← eA v h]; exact mt v hs)
          (by rw [← eA v h]; exact my' v hs) k' sepA
      · rw [← eA v h]
        exact my2 v hs
    · intro v h
      have hs : v ∈ A ∪ B := mem_union_right _ h
      constructor
      · intro k
        have k' : DSep (isolate G t) {v} A (B \ {v}) := GraphFacts.part k.symm (subset_insert _ _)
        exact both hg h g.tb g.yb (by rwa [union_comm B A])
          (by rw [union_comm,← eB v h]; exact mt v hs)
          (by rw [union_comm,← eB v h]; exact my' v hs) k' hw.symm
      · rw [← eB v h]
        exact my2 v hs
  exact neA (Aux13.root_empty ac t0 hr v13 red).1

/-- Validity with T apart from Y given B keeps T apart from Y given both roles. -/
theorem blocked_all {G : Graph (Fin n)} {A B : Finset (Fin n)} (ty : t ≠ y) (hg : Acyclic G)
    (g : Good t y A B) (hv : SetFormula.ValidAll G (Aux11.F.bindSets (mk t y A B)) t y)
    (hw : DSep G {t} {y} B) : DSep G {y} {t} (A ∪ B) := by
  have sub : (under G (A ∪ B)).Sub G := fun _ => sdiff_subset
  apply undS
  refine blocked ty _ (under G (A ∪ B)) A B rfl (acyclic_subgraph hg sub) g ?_
    (fun card => (hv card).anti sub) (GraphFacts.subgraph sub hw)
  intro s hs k h
  exact (mem_sdiff.mp h).2 hs
end Blocked
end Final
/-- **Necessity for sets.** Validity leaves W_1 or W_3. In the second case T
stays apart from Y given both roles, so the third formula has the value of the
formula of the first step, whose removal sequence is followed by D_3. -/
theorem necessary : Formula.SetNecessary F H := by
  apply necessary_of_residual
  intro n G hg R t y hr hv _ h1 _
  have h3 : W_3.HoldsSets G R := (valid_ratio_simplifies hg hr hv).resolve_left h1
  have hw : DSep G {t} {y} (R 3) := by
    simpa only [W_3,Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,
      List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty,
      hr.treatment,hr.outcome] using h3
  apply GraphCond.Pruned.base
  right
  right
  right
  refine ⟨h3,?_⟩
  rw [regroup_id]
  have v11 : SetFormula.ValidAll G (Aux11.F.bindSets R) t y := by
    intro card M x
    exact (to11 M hg hr h3 x).symm.trans (hv card M x)
  have e := Final.mk_eq hr
  rw [e] at v11 hr ⊢
  obtain ⟨ty,g⟩ := Final.good_of hr
  exact Final.third_of_sep hg ty g v11 (Final.blocked_all ty hg g v11 hw)

end IdTheory.Discovered.Shape61

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape61.F IdTheory.Discovered.Shape61.H :=
  IdTheory.Discovered.Shape61.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape61.F IdTheory.Discovered.Shape61.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape61.necessary

#print axioms IdTheory.Discovered.Shape61.necessary
