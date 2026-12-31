import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape34

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b) P(t | a, y) P(y | a, b))) / ((sum_{b, y} P(b) P(t | a, y) P(y | a, b)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 ∅) (.mul (.prob 0 {1, 2}) (.prob 1 {2, 3})))) (.sum {1, 3} (.mul (.prob 3 ∅) (.mul (.prob 0 {1, 2}) (.prob 1 {2, 3})))))))

/-- The criterion: (((({A} ⊥ {B} | {} in G) ∨ ({B} ⊥ {Y} | {A} in G)) ∧ ((¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({A} ⊥ {Y} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])))) ∨ (({A} ⊥ {Y} | {B} in G) ∧ ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A} in G)) ∨ (({A} ⊥ {T} | {Y} in G) ∧ ({T} ⊥ {Y} | {} in G[under T]))))). -/
def C : Crit 4 := (.or (.and (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [3] [1] [2])) (.or (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2])) (.and (.dsep ⟨[], []⟩ [2] [1] [0]) (.dsep ⟨[], [0]⟩ [0] [1] [])))) (.and (.dsep ⟨[], []⟩ [2] [1] [3]) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [1] [2])) (.and (.dsep ⟨[], []⟩ [2] [0] [1]) (.dsep ⟨[], [0]⟩ [0] [1] [])))))

/-- When a variable `C` may be removed, from A: ((({T} ⊥ {C} | {A, Y} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({B} ⊥ {C} | {A, Y} in G) ∧ ({B} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {A, T} in G))); from B: (({Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 1]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.and (.dsep ⟨[], []⟩ [3] [4] [2, 1]) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [2, 0])))), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b, t): (({Y} ⊥ {B} | {A} in G) ∨ ({A} ⊥ {B} | {} in G)). -/
def W_1 : Crit 4 := (.or (.dsep ⟨[], []⟩ [1] [3] [2]) (.dsep ⟨[], []⟩ [2] [3] []))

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

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b): ({T} ⊥ {Y} | {A} in G). -/
def W_2 : Crit 4 := (.dsep ⟨[], []⟩ [0] [1] [2])

/-- Its criterion: (¬(T ∈ An(Y) in G) ∧ ¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_2 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], []] H_1)
    (GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2)))) D
/- The proof has three parts. The first reuses the necessity proof for
Shape 13 in the namespace Adj. The next handles the two simplifications,
removal invariance, and the case with no directed path from T to Y avoiding
A. The last part tests validity on larger value spaces along such a path.

Write Q(y | a) for the average of P(y | a,b) with weights P(b).
The key result in the path case is a dichotomy. If Y has no descendant
in A then Q is P(y | a). Otherwise Q is P(y) and T is separated from A
given Y. In either case a reduced binding with nonempty B is impossible. -/
open IdTheory Finset
namespace Adj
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

end Adj

open IdTheory Finset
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

variable (hG : Acyclic G)

include hG in
theorem markov {Y Z K : Finset ι} (_hyz : Disjoint Y Z)
    (_hyk : Disjoint Y K) (_hzk : Disjoint Z K) (hs : DSep G Y Z K)
    (z : ∀ i, V i) :
    cond M.joint Y (Z ∪ K) z = cond M.joint Y K z :=
  SetTools.markov hG M hs z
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
      exact markov M hG hsl hsk hkl.symm hs.symm z
    simpa only [e] using total_set M.joint hsy hw x (fun z _ => joint_pos M _ z)
  · calc
      _ = ∑ z ∈ off S x, cond M.joint S K z * cond M.joint Y (K ∪ L) x := by
        refine sum_congr rfl fun z hz => ?_
        rw [markov M hG hsy.symm hy hw hs z,
          cond_congr M.joint Y (K ∪ L) (agree_off hz (disjoint_union_right.mpr ⟨hsy, hw⟩))]
      _ = _ := by rw [← Finset.sum_mul, normalized M hsk, one_mul]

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
    rw [cond, empty_union, div_self (joint_pos M _ _).ne']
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
  rw [union_assoc S A B, split_sum hsr]
  refine sum_congr rfl fun z _ => ?_
  rw [union_left_comm T A B, ← collapse M hG hsa hsl hal hsy hy hs z,
    Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [chain M.joint S A ∅ w (joint_pos M _ _),
    cond_congr M.joint A ∅ (agree_off hw (by simpa only [union_empty] using hsa)),
    cond_congr M.joint B ∅ (agree_off hw (by simpa only [union_empty] using hsb)),
    union_empty, union_left_comm T S, union_left_comm T A B]
  ac_rfl

end
section

variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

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
include hG in
theorem removal (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n)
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
    refine drop_part M hG (hs 2) (disjoint_union_right.mpr ⟨hst, hs 3⟩)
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
    refine drop_part M hG (hs 3) (disjoint_union_right.mpr ⟨hst, hs 2⟩)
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


end
/- Finite averages on functions of assignments, using the approach of SetShape32. -/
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
theorem Free.mul (hf : Free A f) (hg : Free A g) : Free A (f * g) :=
  fun x z hz => congrArg₂ (· * ·) (hf x z hz) (hg x z hz)

theorem Free.div (hf : Free A f) (hg : Free A g) : Free A (f / g) :=
  fun x z hz => congrArg₂ (· / ·) (hf x z hz) (hg x z hz)

theorem total_empty (f : Fn V) : total ∅ f = f := by
  funext x
  simp [total, off_empty]

theorem total_union (h : Disjoint A B) (f : Fn V) :
    total (A ∪ B) f = total A (total B f) := by
  rw [union_comm]
  exact funext fun x => split_sum h.symm x f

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

variable (M : Model G V)

def P (A S : Finset ι) : Fn V := cond M.joint A S

def av (A S : Finset ι) (f : Fn V) := total A (P M A S * f)

theorem Ppos (A S : Finset ι) (x : ∀ j, V j) : 0 < P M A S x :=
  div_pos (joint_pos M _ _) (joint_pos M _ _)

theorem Pfree (h : Disjoint A (B ∪ S)) : Free A (P M B S) :=
  fun _ _ hz => cond_congr _ _ _ (agree_off hz h)

theorem Pchain (A B S : Finset ι) :
    P M (A ∪ B) S = P M A S * P M B (A ∪ S) := by
  rw [union_comm A B]
  exact funext fun z => chain _ B A S z (joint_pos M _ _)

theorem Pswap (A B S : Finset ι) :
    P M A S * P M B (A ∪ S) = P M B S * P M A (B ∪ S) := by
  rw [← Pchain, ← Pchain, union_comm]

theorem total_P (h : Disjoint A B) : total A (P M A B) = 1 :=
  funext fun x => normalized M h x

theorem av_total (h : Disjoint A B) (k : Disjoint A S) :
    av M A S (P M B (A ∪ S)) = P M B S :=
  funext fun x => total_set M.joint h k x (fun z _ => joint_pos M _ z)

theorem av_mul (h : Free A f) (S : Finset ι) (g : Fn V) :
    av M A S (f * g) = f * av M A S g := by
  unfold av
  rw [mul_left_comm, total_mul h]

theorem av_const (h : Disjoint A S) (hf : Free A f) : av M A S f = f := by
  rw [av, mul_comm, total_mul hf, total_P M h, mul_one]

theorem av_free (h : Disjoint A (B ∪ S)) (hf : Free A f) : Free A (av M B S f) :=
  ((Pfree M h).mul hf).totalOf (disjoint_union_right.mp h).1

omit [Fintype ι] in
theorem dj (h : Disjoint A B) (k : Disjoint A S) : Disjoint A (B ∪ S) :=
  disjoint_union_right.mpr ⟨h,k⟩

omit [Fintype ι] in
theorem de (h : Disjoint A B) : Disjoint A (B ∪ ∅) := by simpa using h

theorem av_split0 (h : Disjoint A B) (f : Fn V) :
    av M (A ∪ B) ∅ f = av M A ∅ (av M B A f) := by
  unfold av
  rw [total_union h, Pchain, union_empty, mul_assoc, total_mul (Pfree M (de h.symm))]

theorem av_average (hab : Disjoint A B) (T Y : Finset ι) (x : ∀ i, V i) :
    av M A ∅ (av M B ∅ (P M Y (T ∪ (A ∪ B)))) x = average M T Y A B x := by
  unfold av
  rw [← total_mul (Pfree M (de hab.symm)), ← total_union hab]
  rfl

def normY (Y : Finset ι) (f : Fn V) := f / total Y f

theorem normY_scale (h : Free Y f) (hp : ∀ z, 0 < f z) (g : Fn V) :
    normY Y (f * g) = normY Y g := by
  unfold normY
  rw [total_mul h]
  funext z
  exact mul_div_mul_left _ _ (hp z).ne'

theorem normY_one (h : total Y f = 1) : normY Y f = f := by
  rw [normY, h, div_one]

theorem normY_bayes (hyt : Disjoint Y T) (hya : Disjoint Y A) :
    normY Y (P M T (Y ∪ A) * P M Y A) = P M Y (T ∪ A) := by
  rw [mul_comm, Pswap, normY_scale (Pfree M (dj hyt hya)) (Ppos M _ _),
    normY_one (total_P M (dj hyt hya))]

def kernel (Y A B : Finset ι) := av M B ∅ (P M Y (A ∪ B))

def posterior (T Y A B : Finset ι) :=
  normY Y (P M T (Y ∪ A) * kernel M Y A B)

def shape (T Y A B : Finset ι) := av M A ∅ (posterior M T Y A B)

theorem kernel_total (hya : Disjoint Y A) (hyb : Disjoint Y B) :
    total Y (kernel M Y A B) = 1 := by
  rw [kernel, av, total_comm hyb, total_mul (Pfree M (de hyb)),
    total_P M (dj hya hyb), mul_one, total_P M (disjoint_empty_right _)]

theorem posterior_free (hst : Disjoint S T) (hsy : Disjoint S Y)
    (hsa : Disjoint S A) (hsb : Disjoint S B) :
    Free S (posterior M T Y A B) := by
  have h := (Pfree M (dj hst (dj hsy hsa))).mul
    (av_free M (de hsb) (Pfree M (dj hsy (dj hsa hsb))))
  exact h.div (h.totalOf hsy)

theorem eval_shape {n : ℕ} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} (hr : Binding (k := 2) R t y)
    {G' : Graph (Fin n)} {V' : Fin n → Type} [∀ i, Fintype (V' i)] [∀ i, DecidableEq (V' i)]
    (N : Model G' V') (x : ∀ j, V' j) :
    (F.bindSets R).eval N.joint x = shape N (R 0) (R 1) (R 2) (R 3) x := by
  have h := hr.disjoint 1 3 (by decide)
  have hf := Pfree N (dj (hr.disjoint 3 0 (by decide)) (dj h.symm (hr.disjoint 3 2 (by decide))))
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, SetFormula.eval_div]
  let f := P N (R 3) ∅ * (P N (R 0) (R 1 ∪ R 2) * P N (R 1) (R 2 ∪ R 3))
  change av N (R 2) ∅ (total (R 3) f / total (R 1 ∪ R 3) f) x = _
  have e : total (R 3) f = P N (R 0) (R 1 ∪ R 2) * kernel N (R 1) (R 2) (R 3) :=
    av_mul N hf ∅ _
  rw [total_union h, e]
  rfl

variable (hG : Acyclic G)
include hG

theorem obs (hs : DSep G Y X S) (hyx : Disjoint Y X)
    (hy : Disjoint Y S) (hx : Disjoint X S) :
    P M Y (X ∪ S) = P M Y S :=
  funext (markov M hG hyx hy hx hs)

omit hG in
theorem kernel_bayes (hba : Disjoint B A) (hby : Disjoint B Y) :
    kernel M Y A B = P M Y A * av M B ∅ (P M B (Y ∪ A) / P M B A) := by
  have e : P M Y (A ∪ B) = P M Y A * (P M B (Y ∪ A) / P M B A) := by
    rw [union_comm A B]
    funext z
    have swap := congrFun (Pswap M Y B A) z
    simp only [Pi.mul_apply, Pi.div_apply] at swap ⊢
    rw [← mul_div_assoc, swap, mul_div_cancel_left₀ _ (Ppos M B A z).ne']
  rw [kernel, e, av_mul M (Pfree M (dj hby hba))]

/- After swapping the two conditionals, the factor P(T | A) cancels
in the normalization. This leaves only the three conditionals used in
the second removal rule for A. -/
omit hG in
theorem posterior_bayes (hyt : Disjoint Y T) (hya : Disjoint Y A)
    (hba : Disjoint B A) (hby : Disjoint B Y) :
    posterior M T Y A B =
      normY Y (P M Y (T ∪ A) * av M B ∅ (P M B (Y ∪ A) / P M B A)) := by
  rw [posterior, kernel_bayes M hba hby, ← mul_assoc,
    mul_comm (P M T (Y ∪ A)), Pswap, mul_assoc,
    normY_scale (Pfree M (dj hyt hya)) (Ppos M _ _)]

theorem drop_A (hyt : Disjoint Y T) (hta : Disjoint T A)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hst : Disjoint S T) (hsy : Disjoint S Y) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hd : (DSep G T S (A ∪ Y) ∧ DSep G Y S (A ∪ B)) ∨
      (DSep G B S (A ∪ Y) ∧ DSep G B S A ∧ DSep G Y S (A ∪ T))) :
    shape M T Y (S ∪ A) B = shape M T Y A B := by
  have e : posterior M T Y (S ∪ A) B = posterior M T Y A B := by
    rw [union_comm A Y, union_comm A T] at hd
    rcases hd with ⟨ht, hy⟩ | ⟨hby, hb, hy⟩
    · unfold posterior kernel
      rw [union_left_comm Y S, union_assoc S A B,
        obs M hG ht hst.symm (dj hyt.symm hta) (dj hsy hsa),
        obs M hG hy hsy.symm (dj hya hyb) (dj hsa hsb)]
    · rw [posterior_bayes M hyt (dj hsy.symm hya) (dj hsb.symm hab.symm) hyb.symm,
        posterior_bayes M hyt hya hab.symm hyb.symm,
        union_left_comm T S, union_left_comm Y S,
        obs M hG hy hsy.symm (dj hyt hya) (dj hst hsa),
        obs M hG hby hsb.symm (dj hyb.symm hab.symm) (dj hsy hsa),
        obs M hG hb hsb.symm hab.symm hsa]
  unfold shape
  rw [e, union_comm S A, av_split0 M hsa.symm,
    av_const M hsa (posterior_free M hst hsy hsa hsb)]

theorem drop_B (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hsy : Disjoint S Y) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hd : DSep G Y S (A ∪ B) ∨ DSep G A S B) (T : Finset ι) :
    shape M T Y A (S ∪ B) = shape M T Y A B := by
  have e : kernel M Y A (S ∪ B) = kernel M Y A B := by
    unfold kernel
    rw [union_comm S B, av_split0 M hsb.symm,
      show A ∪ (B ∪ S) = S ∪ (B ∪ A) by ac_rfl, union_comm A B]
    rw [union_comm A B] at hd
    have ec : av M S B (P M Y (S ∪ (B ∪ A))) = P M Y (B ∪ A) :=
      funext (collapse M hG hsb hsa hab.symm hsy (dj hyb hya) hd.symm)
    rw [ec]
  rw [shape, shape, posterior, posterior, e]

end

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {A B T Y : Finset ι}
variable (M : Model G V) (hG : Acyclic G)
include hG

/- Under W₁ the inner B-average is P(Y | A). -/
theorem reduce_given (hyt : Disjoint Y T) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hw : DSep G Y B A ∨ DSep G A B ∅) :
    shape M T Y A B = av M A ∅ (P M Y (T ∪ A)) := by
  have e : kernel M Y A B = P M Y A := by
    have hd : DSep G A B ∅ ∨ DSep G Y B (∅ ∪ A) := by
      rw [empty_union]
      exact hw.symm
    have ec := collapse M hG (disjoint_empty_right B) hab.symm
      (disjoint_empty_left A) hyb.symm (by simpa using hya) hd
    simp only [empty_union] at ec
    rw [kernel, union_comm A B]
    exact funext ec
  rw [shape, posterior, e, normY_bayes M hyt hya]

/- Under W₂ the treatment factor is constant in Y. -/
theorem reduce_without (hyt : Disjoint Y T) (hta : Disjoint T A)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hw : DSep G T Y A) :
    shape M T Y A B = av M A ∅ (kernel M Y A B) := by
  rw [shape, posterior, obs M hG hw hyt.symm hta hya,
    normY_scale (Pfree M (dj hyt hya)) (Ppos M _ _), normY_one (kernel_total M hya hyb)]

theorem reduce_marginal (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hab : Disjoint A B) (hi : DSep G A Y B) :
    kernel M Y A B = P M Y ∅ := by
  rw [kernel, obs M hG hi.symm hya hyb hab]
  have ht := av_total M hyb.symm (disjoint_empty_right B)
  rw [union_empty] at ht
  exact ht


end
section
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

include hG in
theorem shape_removal (hR : Binding (k := 2) R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (hd : (D i).HoldsSets G (isolateRole R i v)) :
    shape M (R 0) (R 1) (R 2) (R 3) =
      shape M (remove R i v 0) (remove R i v 1) (remove R i v 2) (remove R i v 3) := by
  let Q := remove R i v
  have hp : Binding (k := 2) Q t y := binding_remove hR i v
  have hs : ∀ j, Disjoint {v} (Q j) := isolated_disjoint hR hv
  have orig (j : Fin 4) (hj : j ≠ i.succ.succ) : R j = Q j := by
    unfold Q remove
    rw [Function.update_of_ne hj]
  have restore : R i.succ.succ = {v} ∪ Q i.succ.succ := by
    unfold Q remove
    rw [Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  have hya := hp.disjoint 1 2 (by decide)
  have hyb := hp.disjoint 1 3 (by decide)
  have hab := hp.disjoint 2 3 (by decide)
  rw [orig 0 (treatment_ne i), orig 1 (outcome_ne i)]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · change R 2 = {v} ∪ Q 2 at restore
    rw [restore, orig 3 (by decide)]
    refine drop_A M hG (hp.disjoint 1 0 (by decide)) (hp.disjoint 0 2 (by decide))
      hya hyb hab (hs 0) (hs 1) (hs 2) (hs 3) ?_
    simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    exact hd
  · change R 3 = {v} ∪ Q 3 at restore
    rw [restore, orig 2 (by decide)]
    refine drop_B M hG hya hyb hab (hs 1) (hs 2) (hs 3) ?_ (Q 0)
    simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
      roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    exact hd

def clearB (R : Fin 4 → Finset (Fin n)) (j : Fin 4) :=
  if j = 3 then ∅ else R j

theorem regroup_clear (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], []] R = clearB R := by
  have hs : ∀ i : Fin 4, (![[0], [1], [2], []] : Fin 4 → List (Fin 4)) i =
      if i = 3 then [] else [i] := by decide
  funext i
  by_cases hi : i = 3 <;> simp [regroup, hs, clearB, hi, roleUnion]

theorem binding_clear (hR : Binding (k := 2) R t y) :
    Binding (k := 2) (clearB R) t y := by
  have h (j : Fin 4) : clearB R j ⊆ R j := by
    by_cases hj : j = 3 <;> simp [clearB, hj]
  exact ⟨hR.treatment, hR.outcome, fun i j hij =>
    disjoint_of_subset_left (h i) (disjoint_of_subset_right (h j) (hR.disjoint i j hij))⟩


end

/- The first simplification leaves an adjustment over A. For the second
one, add an independent treatment and use the root-treatment result for
Shape 13 to recover the required sequence of deletions. -/
open IdTheory Finset
open SetTools

set_option maxHeartbeats 1200000

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} {A B : Finset (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
theorem noInfluence (hg : Acyclic G) (M : Model G V) (h : t ∉ ancestors G B)
    (w z : ∀ i, V i) : marg (M.doJoint {t} w) B z = marg M.joint B z := by
  have cl (i) (hi : i ∈ ancestors G B) := paClosed G B hi
  have eq : marg (tilted M t w).joint B z = marg M.joint B z := by
    rw [marginalAnc hg _ cl (ancSelf G B),marginalAnc hg M cl (ancSelf G B)]
    exact sum_congr rfl fun u _ => prod_congr rfl fun i hi =>
      ite_eq_right (ne_of_mem_of_not_mem hi h)
  rw [tiltedMarg] at eq
  linarith only [eq]

theorem firstStep (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hw : W_1.HoldsSets G R) : H n G R := by
  apply GraphCond.Pruned.base
  refine Or.inr (Or.inl ⟨hw,?_⟩)
  rw [regroup_clear]
  apply Adj.necessary n G hg _ _ _ (binding_clear hr)
  intro card M x
  have e := hv card M x
  simp [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion] at hw
  rw [eval_shape hr, reduce_given M hg (hr.disjoint 1 0 (by decide))
    (hr.disjoint 1 2 (by decide)) (hr.disjoint 1 3 (by decide))
    (hr.disjoint 2 3 (by decide)) hw] at e
  rw [← e, Adj.eval_score (binding_clear hr)]
  change Adj.score _ _ _ (R 2) ∅ x = _
  have d (z : ∀ i, Fin (card i)) : cond M.joint ∅ ∅ z = 1 := by
    simp [cond, div_self (massPos M ∅ z)]
  simp only [Adj.score,union_empty,d,one_mul,hr.treatment,hr.outcome,singleton_union]
  rfl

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
    SetFormula.ValidAll (extG G) (Adj.F.bindSets (extR R)) 0 y.succ := by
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
  rw [eff,← hv (fun i => card i.succ) L (Fin.tail x), Adj.eval_score (extBind hr)]
  simp only [Adj.score,extR,show (2 : Fin 4) ≠ 0 by decide,show (3 : Fin 4) ≠ 0 by decide,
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
  obtain ⟨P,hx',hy',step⟩ := Adj.moral_region _ ds
  apply Adj.sep_coloring (fun i => P i.succ)
  · exact fun i hi => hx' _ (hx i hi) (mt (hz i).mp (disjoint_left.mp xz hi))
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact hy' _ (mem_singleton_self _) (mt (hz _).mp vz)
  have up : ∀ i ∈ ancestors G (X ∪ {v} ∪ Z),
      i.succ ∈ ancestors (extG G) (X' ∪ {v.succ} ∪ Z') := by
    apply Adj.back_prop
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
    (D_2 0).HoldsSets G (isolateRole R 0 v) ↔
    DSep G {y} {v} ((R 2 \ {v}) ∪ R 3) ∨ DSep G (R 3) {v} (R 2 \ {v}) := by
  have h0 : isolateRole R 0 v 0 = {t} := by
    change remove R 0 v 0 = _
    exact (binding_remove hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (binding_remove hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = R 3 := by
    change Function.update R 2 (R 2 \ {v}) 3 = _
    rw [Function.update_of_ne (by decide)]
  have h4 : isolateRole R 0 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D_2, Crit.HoldsSets, Mut.graphSets, roleUnion, h1,h2,h3,h4]

theorem pairB_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D_2 1).HoldsSets G (isolateRole R 1 v) ↔
    DSep G {y} {v} ((R 2) ∪ (R 3 \ {v})) ∨ DSep G (R 2) {v} (R 3 \ {v}) := by
  have h1 : isolateRole R 1 v 1 = {y} := (binding_remove hr 1 v).outcome
  have h0 : isolateRole R 1 v 0 = {t} := (binding_remove hr 1 v).treatment
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D_2, Crit.HoldsSets, Mut.graphSets, roleUnion, h1,h2,h3,h4]


theorem pruneFell (hg : Acyclic G) (hr : Binding R t y) (hv : Fell G R y)
    (nt : t ∉ ancestors G {y}) : Crit.Pruned C_2 D_2 G R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ, (D_2 i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply Crit.Pruned.step R i v hin hd
      refine ih _ ((Adj.size_remove i v hin).trans_eq hm) (binding_remove hr i v) ?_ rfl
      intro card M x
      rw [← removal M hg hr i v hin ∅ (Or.inr ⟨rfl,hd⟩),hv card M x]
    obtain ⟨_,_,_,ya,yb,d⟩ := Adj.apart hr
    have pa : Paired G y (R 2) (R 3) := by
      intro v hv
      exact not_or.mp (fun hh => rem ⟨0,v,hv,(pairA_iff G hr v).mpr hh.symm⟩)
    have pb : Paired G y (R 3) (R 2) := by
      intro v hv
      rw [union_comm]
      exact not_or.mp (fun hh => rem ⟨1,v,hv,(pairB_iff G hr v).mpr hh.symm⟩)
    have re : Adj.Reduced (extG G) 0 y.succ (extR R 2) (extR R 3) := by
      refine ⟨liftPair d ya yb pa,?_⟩
      intro w hw
      rw [union_comm]
      exact liftPair d.symm yb ya pb w hw
    have eq := Adj.root_empty (extAc hg) (by simp [extG]) (extBind hr) (extendValid hg hr hv) re
    simp [extR] at eq
    exact Crit.Pruned.base R (by
      simp [C_2,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome,eq.1,eq.2,nt])

theorem secondStep (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hw : DSep G {t} {y} (R 2)) : H n G R := by
  apply GraphCond.Pruned.base
  refine Or.inr (Or.inr ⟨by simpa [W_2,Crit.HoldsSets,Mut.graphSets,roleUnion,
    hr.treatment,hr.outcome] using hw,?_⟩)
  rw [Adj.regroup_id]
  have hh : DSep G (R 0) (R 1) (R 2) := by rwa [hr.treatment,hr.outcome]
  have e (card : Fin n → ℕ) (M : Model G fun i => Fin (card i)) x :
      average M ∅ (R 1) (R 2) (R 3) x = M.effect t y x := by
    have h := hv card M x
    rw [eval_shape hr,reduce_without M hg (hr.disjoint 1 0 (by decide))
      (hr.disjoint 0 2 (by decide)) (hr.disjoint 1 2 (by decide))
      (hr.disjoint 1 3 (by decide)) hh] at h
    rw [← av_average M (hr.disjoint 2 3 (by decide)),empty_union]
    exact h
  obtain ⟨ty,ta,tb,_,_,d⟩ := Adj.apart hr
  have nt : t ∉ ancestors G {y} := by
    intro ht
    have hp := firstMoment_pos G hg t y ((Adj.mem_ancestors_singleton_iff G t y).mp ht)
    let M := signalModel G t
    let z := fun _ : Fin n => (0 : Fin 2)
    let w := Function.update z t 1
    have val (x : Fin n → Fin 2) : M.effect t y x =
        (1 + bitSign (x y) * atTreatment G t (x t) (scoreAt t y)) / 2 := by
      rw [← do_single G t hg (x t) y ty.symm x, Model.effect,
        M.doJoint_congr {t} (x0 := x) (x0' := fun _ => x t) (by simp)]
    have free : Free {t} (av M (R 2) ∅ (kernel M (R 1) (R 2) (R 3))) := by
      apply av_free M (by simp [ta])
      apply av_free M (by simp [tb])
      exact Pfree M (by simp [hr.outcome,ty,ta,tb])
    have eq := free z w (by simp [off,w]; intros; rw [Function.update_of_ne (by assumption)])
    have key (x : Fin n → Fin 2) :
        av M (R 2) ∅ (kernel M (R 1) (R 2) (R 3)) x = M.effect t y x := by
      have he := e (fun _ => 2) M x
      rw [← av_average M d,empty_union] at he
      exact he
    rw [key,key,val,val] at eq
    simp [w,z,Function.update_of_ne ty.symm,bitSign,firstMoment_zero G hg t] at eq
    linarith
  apply pruneFell hg hr _ nt
  intro card M x
  rw [e card M,Model.effect,noInfluence hg M nt]
end

/- A lower bound on each summand gives an obstruction to validity.
The four-state tables below assign small probability to selected entries.
The comparison uses strictly positive probabilities throughout. -/
open IdTheory Finset SetTools
set_option maxHeartbeats 1400000
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} {A B : Finset (Fin n)}
variable {card : Fin n → ℕ} (M : Model G (fun i => Fin (card i)))

theorem totalMass (hg : Acyclic G) (x : ∀ i, Fin (card i)) : marg M.joint ∅ x = 1 := by
  rw [← M.doJoint_empty x,marg_empty,M.sum_doJoint hg]

theorem kernelBound (hg : Acyclic G) (d : Disjoint A B) (yb : y ∉ B)
    (x : ∀ i, Fin (card i)) : marg M.joint ({y} ∪ A) x ≤ kernel M {y} A B x := by
  have h : Disjoint B ({y} ∪ A) := dj (by simp [yb]) d.symm
  rw [← sum_marg_set M.joint h x]
  apply sum_le_sum
  intro z _
  have le : marg M.joint (A ∪ B) z ≤ marg M.joint B z := by
    rw [Adj.marg_eq_agree,Adj.marg_eq_agree]
    exact sum_le_sum_of_subset_of_nonneg
      (fun _ hz => Adj.mem_agree.mpr (fun _ hi => Adj.mem_agree.mp hz _ (mem_union_right _ hi)))
      (fun w _ _ => (Adj.joint_pos M w).le)
  change _ ≤ cond M.joint B ∅ z * cond M.joint {y} (A ∪ B) z
  rw [show B ∪ ({y} ∪ A) = {y} ∪ (A ∪ B) by ac_rfl,cond,union_empty,totalMass M hg,div_one,
    cond,← mul_div_assoc,le_div_iff₀ (joint_pos M _ _),mul_comm]
  exact mul_le_mul_of_nonneg_right le (joint_pos M _ _).le

theorem selfOff (A : Finset (Fin n)) (x : ∀ i, Fin (card i)) : x ∈ off A x := by simp [off]

theorem kernel_pos (Y A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) :
    0 < kernel M Y A B x :=
  sum_pos (fun w _ => mul_pos (Ppos M _ _ w) (Ppos M _ _ w)) ⟨x,selfOff _ _⟩

theorem contribution (hg : Acyclic G) (d : Disjoint A B) (ya : y ∉ A) (yb : y ∉ B)
    (t : Fin n) (x : ∀ i, Fin (card i)) {L U : ℝ} (_l : 0 < L) (u : 0 < U)
    (ha : L ≤ marg M.joint A x)
    (b : ℝ) (hb : 0 < b) (hb1 : 0 ≤ 1-b) (ht : b * U ≤ (1-b) * marg M.joint ({t} ∪ ({y} ∪ A)) x)
    (other : ∀ z ∈ off {y} x, z ≠ x → P M {t} ({y} ∪ A) z ≤ U) :
    L * b ≤ shape M {t} {y} A B x := by
  let k := kernel M {y} A B
  let q := P M {t} ({y} ∪ A) * k
  have qp (z) : 0 < q z := mul_pos (Ppos M _ _ _) (kernel_pos M _ _ _ _)
  have dp (z) : 0 < total {y} q z := sum_pos (fun w _ => qp w) ⟨z,selfOff _ _⟩
  have low : b * U ≤ (1-b) * q x := by
    have r := mul_le_mul_of_nonneg_left (kernelBound M hg d yb x)
      (Ppos M {t} ({y} ∪ A) x).le
    rw [P,cond,div_mul_cancel₀ _ (massPos M _ _)] at r
    exact ht.trans (mul_le_mul_of_nonneg_left r hb1)
  have hi : total {y} q x ≤ q x + U := by
    have e : ∑ z ∈ off {y} x, k z = 1 := congrFun
      (kernel_total M (by simp [ya] : Disjoint {y} A) (by simp [yb] : Disjoint {y} B)) x
    calc
      _ ≤ ∑ z ∈ off {y} x, ((if z = x then q x else 0) + U * k z) := by
        refine sum_le_sum fun z hz => ?_
        by_cases h : z = x
        · subst z
          rw [ite_eq_left rfl]
          exact le_add_of_nonneg_right (mul_pos u (kernel_pos M _ _ _ _)).le
        rw [ite_eq_right h,zero_add]
        exact mul_le_mul_of_nonneg_right (other z hz h) (kernel_pos M _ _ _ _).le
      _ = _ := by rw [sum_add_distrib,← mul_sum,e,mul_one,sum_ite_eq',ite_eq_left (selfOff _ _)]
  have half : b ≤ q x / total {y} q x := by
    rw [le_div_iff₀ (dp _)]
    linarith only [mul_le_mul_of_nonneg_left hi hb.le,low]
  change _ ≤ ∑ z ∈ off A x, P M A ∅ z * (q z / total {y} q z)
  apply le_trans _ (single_le_sum (f := fun z => P M A ∅ z * (q z / total {y} q z))
    (fun z _ => (mul_pos (Ppos M _ _ _) (div_pos (qp z) (dp z))).le) (selfOff A x))
  rw [P,cond,union_empty,totalMass M hg,div_one]
  exact mul_le_mul ha half hb.le (joint_pos M _ _).le

abbrev State (n : ℕ) := Fin n → Fin 4
open Adj (agree mem_agree marg_eq_agree)

theorem rare_obstruction (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (good : Fin n → State n → Fin 4 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 3)
    (w₁ : State n) (p : Fin n)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (base : ∀ v : Fin 4, v ≠ w₁ y → ∃ w : State n, w y = v ∧
      (∀ i ∈ R 2, w i = w₁ i) ∧ ∀ i, good i w (w i))
    (ys : w₁ y ≠ 3)
    (bad : ∀ x, x t = w₁ t → (∀ i ∈ R 2, x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (act : ∀ x, x t = w₁ t → x y = w₁ y → (∀ i, i ≠ t → good i x (x i)) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/4 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let b := L * L / (L * L + N)
  have bp : 0 < b := by unfold b; positivity
  let e := min 1 ((L*b) / N / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos (mul_pos hl bp) hn))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*e < L*b := by
    rw [mul_comm,← lt_div_iff₀ hn]
    exact (min_le_right _ _).trans_lt (half_lt_self (div_pos (mul_pos hl bp) hn))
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
  have up (P : State n → ℝ) (S : Finset (Fin n)) (z : State n)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ e) : marg P S z ≤ N * e := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, e := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : State n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
      _ = _ := by simp [N]
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := Adj.apart hr
  have upperAct : M.effect t y w₁ ≤ N * e := by
    apply up
    intro w hw
    unfold Model.doJoint
    split
    next h =>
      exact upper w _ fun r => act w (h t (by simp)) (hw y (by simp))
        (fun i hi => r i (by simp [hi]))
    next => exact ep.le
  have lm (S : Finset (Fin n)) (w z : State n) (h : ∀ i ∈ S, w i = z i) :
      M.joint w ≤ marg M.joint S z := by
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => (Adj.joint_pos M w).le) (mem_agree.mpr h)
  have normal (w : State n) (h : ∀ i, good i w (w i)) : L ≤ M.joint w := by
    rw [show L = ∏ _i : Fin n, (1/4 : ℝ) by simp [L]]
    exact prod_le_prod₀ (by intros; norm_num) (fun i _ => low i w (h i))
  obtain ⟨w,_,wa,gw⟩ := base 3 ys.symm
  have ha := (normal w gw).trans (lm _ w w₁ wa)
  have den := (add_pos (mul_pos hl hl) hn)
  have eb : 1-b = N / (L*L+N) := by
    unfold b
    rw [sub_eq_iff_eq_add,← add_div,add_comm N,div_self den.ne']
  have r := hv (fun _ => 4) M w₁
  rw [eval_shape hr,hr.treatment,hr.outcome] at r
  apply small.not_ge
  rw [← r] at upperAct
  refine le_trans (contribution M hG ab ya yb t w₁ hl (div_pos (mul_pos hn ep) hl)
    ha b bp (by rw [eb];exact (div_pos hn den).le) ?_ ?_) upperAct
  · apply le_trans _ (mul_le_mul_of_nonneg_left ((lower w₁ p h₁).trans
      (lm _ _ w₁ (fun _ _ => rfl))) (by rw [eb]; exact (div_pos hn den).le))
    rw [eb,show b = _ from (rfl : b = L * L / (L * L + N)),div_mul_div_comm,
      div_mul_eq_mul_div,div_le_div_iff₀ (mul_pos den hl) den]
    exact le_of_eq (by ring)
  intro z hz ne
  have hz' : ∀ i ∉ ({y} : Finset _), z i = w₁ i := by simpa only [off,mem_filter,mem_univ,true_and] using hz
  have za (i) (h : i ∈ R 2) := hz' i (by simp [ne_of_mem_of_not_mem h ya])
  have zy : z y ≠ w₁ y := by
    intro e; apply ne; funext i; by_cases h : i = y
    · rwa [h]
    exact hz' i (by simp [h])
  obtain ⟨w,wy,wa,gw⟩ := base _ zy
  have denLo : L ≤ marg M.joint ({y} ∪ R 2) z := by
    apply (normal _ gw).trans
    apply lm
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · rwa [mem_singleton.mp hi]
    exact (wa _ hi).trans (za _ hi).symm
  rw [P,cond]
  refine div_le_div₀ (mul_pos hn ep).le (up _ _ _ ?_) hl denLo
  intro w hw
  exact upper w univ fun g => bad w ((hw t (by simp)).trans (hz' t (by simp [ty])))
    (fun i hi => (hw i (mem_union_right _ (mem_union_right _ hi))).trans (za i hi))
    (fun i => g i (mem_univ i))
end

open IdTheory Finset SetTools
set_option maxHeartbeats 1200000
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y p : Fin n} {A B : Finset (Fin n)}

def area (G : Graph (Fin n)) (A : Finset (Fin n)) (t y : Fin n) :=
  ancestors (bar G {y}) (insert t A)

def Active (G : Graph (Fin n)) (A : Finset (Fin n)) (t y p : Fin n) :=
  ∀ P : Fin n → Prop, P t →
    (∀ c ∈ area G A t y, c ≠ y → ∀ i ∈ insert c (G c), i ∉ A →
      ∀ j ∈ insert c (G c), j ∉ A → (P i ↔ P j)) → P p

-- The treatment evidence and the outcome must not both need the
-- same rare entry outside the treatment table.
theorem exclude (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (active : Active G (R 2) t y p) (pt : p ≠ t) (pa : p ∉ R 2)
    (path : Reaches (under G (insert t (R 2))) p y) : False := by
  classical
  obtain ⟨ty,ta,_,ya,_⟩ := Adj.apart hr
  let A := R 2
  let w₁ : State n := fun _ => 1
  let w (v : Fin 4) : State n := fun i => if i ∈ A then 1 else if i = y then v else 0
  let good (i : Fin n) (x : State n) (u : Fin 4) :=
    u = 3 ∨ (∃ v : Fin 4, v ≠ 1 ∧ u = w v i ∧ ∀ j ∈ G i, x j = w v j) ∨
    (i ≠ p ∧ u = 1 ∧ ∀ j ∈ G i, x j = 1)
  have nb (i : Fin n) (hi : i ∉ A) (v : Fin 4) (nv : v ≠ 1) : w v i ≠ 1 := by
    simp only [w,ite_eq_right hi]; split <;> first | exact nv | decide
  have get (x : State n) (i : Fin n) (h : good i x (x i)) (ni : i ∉ A) (e : x i = 1) :
      i ≠ p ∧ ∀ j ∈ G i, x j = 1 := by
    rcases h with h|⟨v,nv,r,_⟩|⟨a,_,b⟩
    · rw [e] at h; contradiction
    · exact (nb _ ni v nv (r.symm.trans e)).elim
    exact ⟨a,b⟩
  apply rare_obstruction hg hr hv good _ (fun _ _ => Or.inl rfl) w₁ p
    (fun _ ne => Or.inr (Or.inr ⟨ne,rfl,fun _ _ => rfl⟩)) _ (by decide)
  · intro x ht ha hx
    have nd : ∀ i ∈ area G A t y, i ≠ y → x i ≠ 3 := by
      apply Adj.back_prop
      · intro i hi _
        have e : x i = 1 := by
          rcases mem_insert.mp hi with rfl|a
          · exact ht
          exact ha i a
        rw [e]; decide
      intro i hi j e jy
      have iy : i ≠ y := by rintro rfl; simp [bar] at e
      simp [bar,iy] at e
      rcases hx i with h|⟨v,_,_,b⟩|⟨_,_,b⟩
      · exact (hi iy h).elim
      · rw [b j e]
        simp only [w,ite_eq_right jy]; split <;> decide
      rw [b j e]; decide
    apply (get x p (hx p) pa (active (fun i => x i = 1) ht ?_)).1 rfl
    intro c hc cy i hi ni j hj nj
    rcases hx c with h|⟨v,nv,r,b⟩|⟨_,r,b⟩
    · exact (nd c hc cy h).elim
    · have all (k) (hk : k ∈ insert c (G c)) : x k = w v k :=
        (mem_insert.mp hk).elim (by rintro rfl; exact r) (b k)
      rw [all i hi,all j hj]
      exact iff_of_false (nb i ni _ nv) (nb j nj _ nv)
    have all (k) (hk : k ∈ insert c (G c)) : x k = 1 :=
      (mem_insert.mp hk).elim (by rintro rfl; exact r) (b k)
    exact iff_of_true (all i hi) (all j hj)
  · intro x _ hy hx
    have aux (i) (e : Reaches (under G (insert t A)) i y) : i ≠ t ∧ i ∉ A ∧ x i = 1 := by
      induction e using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨ty.symm,ya,hy⟩
      | head edge _ ih =>
        obtain ⟨a,b⟩ := mem_sdiff.mp edge
        simp only [mem_insert,not_or] at b
        exact ⟨b.1,b.2,(get x _ (hx _ ih.1) ih.2.1 ih.2.2).2 _ a⟩
    exact (get x p (hx _ pt) pa (aux p path).2.2).1 rfl
  · intro i x x' eq
    funext v
    have he (f : State n) : (∀ j ∈ G i, x j = f j) = (∀ j ∈ G i, x' j = f j) :=
      propext (forall₂_congr fun j hj => by rw [eq _ hj])
    simp only [good,he]
  · intro v nv
    exact ⟨w v,by simp [w,A,ya],fun i hi => ite_eq_left hi,
      fun _ => Or.inr (Or.inl ⟨v,nv,rfl,fun _ _ => rfl⟩)⟩

theorem separated (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (no : ¬ Reaches (under G (R 2)) t y) : DSep G {t} {y} (R 2) := by
  obtain ⟨ty,ta,_,ya,_⟩ := Adj.apart hr
  let A := R 2
  let L := area G A t y
  let Q := Active G A t y
  have out (i) (a : Q i) (ni : i ∉ A) (p : Reaches (under G A) i y) : False := by
    rcases Adj.reach_under_or_through {t} p with r|⟨k,hk,_,q⟩
    · by_cases e : i = t
      · subst i; exact no p
      apply exclude hg hr hv a e ni
      have eq : under (under G A) {t} = under G (insert t A) := by
        funext c; ext j; simp [under]; tauto
      rwa [eq] at r
    rw [mem_singleton.mp hk] at q
    exact no q
  apply Adj.sep_coloring Q
  · intro i hi; rw [mem_singleton.mp hi]; exact fun _ h _ => h
  · intro i hi; rw [mem_singleton.mp hi]; exact fun a => out _ a ya .refl
  intro c hc i hi ni j hj nj
  by_cases l : c ∈ L ∧ c ≠ y
  · exact ⟨fun a P pt st => (st c l.1 l.2 i hi ni j hj nj).mp (a P pt st),
      fun a P pt st => (st c l.1 l.2 i hi ni j hj nj).mpr (a P pt st)⟩
  have sub : insert t A ⊆ L := ancSelf _ _
  have cp : Reaches (under G A) c y := by
    obtain ⟨k,hk,r⟩ := anc_iff_reaches.mp hc
    have aux (i) (p : Reaches G i k) : i ∈ L ∨ Reaches (under G A) i y := by
      induction p using Relation.ReflTransGen.head_induction_on with
      | refl =>
        simp only [mem_union,mem_singleton] at hk
        rcases hk with (e|e)|a
        · exact Or.inl (sub (mem_insert.mpr (.inl e)))
        · exact Or.inr (by rw [e])
        · exact Or.inl (sub (mem_insert_of_mem a))
      | @head i j e _ ih =>
        by_cases h : i ∈ A
        · exact Or.inl (sub (mem_insert_of_mem h))
        rcases ih with h'|h'
        · by_cases jy : j = y
          · subst j; exact Or.inr (.single (mem_sdiff.mpr ⟨e,h⟩))
          exact Or.inl (paClosed _ _ h' (by simp [bar,jy,e]))
        exact Or.inr (h'.head (mem_sdiff.mpr ⟨e,h⟩))
    rcases aux c r with h|h
    · rw [show c = y from Classical.byContradiction (fun e => l ⟨h,e⟩)]
    exact h
  have all (u) (hu : u ∈ insert c (G c)) (nu : u ∉ A) : ¬ Q u := by
    intro a
    apply out _ a nu
    rcases mem_insert.mp hu with rfl|e
    · exact cp
    exact cp.head (mem_sdiff.mpr ⟨e,nu⟩)
  exact iff_of_false (all i hi ni) (all j hj nj)
end

/- Induct on the total number of summed variables. After applying the two
simplifications and the obstruction above, only the directed path case
remains. The final section discharges that case. -/
open IdTheory Finset SetTools

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem noOpenPath (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (no : ¬ Reaches (under G (R 2)) t y) : H n G R :=
  secondStep hg hr hv (separated hg hr hv no)

theorem noncausal (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (no : t ∉ ancestors G {y}) : H n G R :=
  noOpenPath hg hr hv fun p => no (anc_iff_reaches.mpr
    ⟨y,mem_singleton_self _,reaches_sub (Adj.sub_under G _) p⟩)

theorem backSep (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    DSep (under G {t}) {t} {y} (R 2) := by
  have sub := Adj.sub_under G {t}
  apply separated (acyclic_subgraph hg sub) hr (fun card => (hv card).anti sub)
  intro p
  rcases p.cases_head with h|⟨i,e,_⟩
  · exact (Adj.apart hr).1 h
  exact (mem_sdiff.mp (mem_sdiff.mp e).1).2 (mem_singleton_self _)

theorem cleanPath (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    {p : Fin n} (pt : p ≠ t) (py : p ≠ y)
    (h : Reaches (under G (R 2)) t p) (k : Reaches (under G (R 2)) p y) :
    p ∉ area G (R 2) t y := by
  intro hp
  have pa : p ∉ R 2 := by
    rcases k.cases_head with e|⟨i,e,_⟩
    · exact (py e).elim
    exact (mem_sdiff.mp e).2
  have aux (i : Fin n) (r : Reaches (under G (R 2)) t i)
      (s : Reaches (under G (R 2)) i y) (hi : i ∈ area G (R 2) t y) (iy : i ≠ y)
      (ni : i ∉ R 2) : Active G (R 2) t y i := by
    induction r with
    | refl => exact fun _ h _ => h
    | @tail i j r e ih =>
      obtain ⟨e',na⟩ := mem_sdiff.mp e
      have ij := paClosed (bar G {y}) _ hi (show i ∈ bar G {y} j by simp [bar,iy,e'])
      have ne : i ≠ y := by
        rintro rfl
        exact mem_parent_no_reverse hg e' (reaches_sub (Adj.sub_under _ _) s)
      intro P qt q
      exact (q j hi iy i (mem_insert_of_mem e') na j (mem_insert_self _ _) ni).mp
        (ih (s.head e) ij ne na P qt q)
  apply exclude hg hr hv (aux _ h k hp py pa) pt pa
  have nt : ¬ Reaches (under G (R 2)) p t :=
    reaches_asymm_of_ne (acyclic_subgraph hg (Adj.sub_under G _)) h pt
  have q := reach_cut_out_of_no_reaches k nt
  have eq : under (under G (R 2)) {t} = under G (insert t (R 2)) := by
    funext c; ext j; simp [under]; tauto
  rwa [eq] at q

theorem noDropB (hr : Binding R t y)
    (hh : ∀ i : Fin 2, ∀ v ∈ R i.succ.succ, ¬ (D i).HoldsSets G (isolateRole R i v)) :
    Paired G y (R 3) (R 2) := by
  intro v hv
  have h : ¬ (D_2 1).HoldsSets G (isolateRole R 1 v) := hh 1 v hv
  rw [pairB_iff G hr,not_or,union_comm] at h
  exact h.symm

end
def Remaining : Prop :=
  ∀ {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n},
    Acyclic G → Binding R t y → SetFormula.ValidAll G (F.bindSets R) t y →
    (∀ i : Fin 2, ∀ v ∈ R i.succ.succ, ¬ (D i).HoldsSets G (isolateRole R i v)) →
    (R 3).Nonempty → Paired G y (R 3) (R 2) →
    Reaches (under G (R 2)) t y → DSep (under G {t}) {t} {y} (R 2) →
    ¬ W_1.HoldsSets G R → ¬ DSep G {t} {y} (R 2) → H n G R

theorem necessary_of_remaining (remaining : Remaining) : Formula.SetNecessary F H := by
  intro n G hg R t y hr hv
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ, (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply GraphCond.Pruned.step R i v hin hd
      refine ih _ ((Adj.size_remove i v hin).trans_eq hm) (remove R i v) (binding_remove hr i v) ?_ rfl
      intro card M x
      rw [eval_shape (binding_remove hr i v), ← shape_removal M hg hr i v hin hd,
        ← eval_shape hr,hv card M x]
    push Not at rem
    by_cases h : W_1.HoldsSets G R
    · exact firstStep hg hr hv h
    by_cases s : DSep G {t} {y} (R 2)
    · exact secondStep hg hr hv s
    by_cases p : Reaches (under G (R 2)) t y
    · apply remaining hg hr hv rem _ (noDropB hr rem) p (backSep hg hr hv) h s
      by_contra hn
      apply h
      have b := not_nonempty_iff_eq_empty.mp hn
      simp only [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,List.toFinset_nil,
        biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty,b]
      exact Or.inl (sepEmpty _ _ _)
    exact noOpenPath hg hr hv p

open IdTheory Finset SetTools
set_option maxHeartbeats 1200000
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y a b : Fin n} {A B Z : Finset (Fin n)}

theorem joinTwo (hg : Acyclic G) (h : DSep G {b} {y} Z) (e : DSep G {b} {a} Z) :
    DSep G {b} {y,a} Z := by
  apply Binary.complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  have d : DSep G {i} {j} Z := by
    rcases mem_insert.mp hj with rfl|p
    · exact h
    · rwa [mem_singleton.mp p]
  have q := SetTools.markov hg M d (Binary.nil (Fin n))
  simp only [cond,singleton_union] at q
  rw [div_eq_div_iff (massPos M _ _) (massPos M _ _)] at q
  exact sub_eq_zero.mpr q

theorem pairedErase (hg : Acyclic G) (d : Disjoint A B) (ha : a ∈ A)
    (pa : Paired G y B A) (s : DSep G B {a} (A \ {a})) : Paired G y B (A \ {a}) := by
  intro b hb
  have nb := disjoint_right.mp d hb
  have ss := (sepMove s.symm hb).symm
  rw [erase_eq] at ss
  obtain ⟨one,two⟩ := pa _ hb
  let Z := B \ {b}
  let U := A \ {a}
  have undo : {a} ∪ U = A := by unfold U; rw [singleton_union,← erase_eq,insert_erase ha]
  have ex : Z ∪ A = {a} ∪ (Z ∪ U) := by rw [union_left_comm,undo]
  constructor
  · intro h
    apply one
    apply DSep.symm
    apply Adj.completeSep (by simp [nb]) (by simp) (d.mono_right sdiff_subset)
    intro M w
    rw [union_comm A,ex,SetTools.markov hg M ss,union_comm Z,SetTools.markov hg M h.symm]
  intro h
  apply two
  rw [ex]
  have e := sepMove (joinTwo hg h.symm ss) (mem_insert_self y {a})
  have ya : y ≠ a := by
    intro he
    subst y
    exact two (show DSep G {a} {b} (Z ∪ A) by
      apply Binary.complete hg
      intro i hi j _ M
      obtain rfl := mem_singleton.mp hi
      have q : i ∈ Z ∪ A := mem_union_right _ ha
      simp [Binary.cross,insert_comm i j,insert_eq_of_mem q,mul_comm])
  simpa [ya,ya.symm] using e.symm

-- If every member of A is a direct parent of the outcome, a valid
-- product average cannot have a nonempty fully dependent B.
theorem exposedEmpty (hg : Acyclic G) (hr : Binding R t y)
    (hv : Fell G R y) (pb : Paired G y (R 3) (R 2)) (par : R 2 ⊆ G y) : R 3 = ∅ := by
  classical
  induction hm : (R 2).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    obtain ⟨_,_,_,ya,yb,d⟩ := Adj.apart hr
    by_cases rem : ∃ v ∈ R 2, DSep G (R 3) {v} (R 2 \ {v})
    · obtain ⟨v,hin,hs⟩ := rem
      have hd := (pairA_iff G hr v).mpr (Or.inr hs)
      have e : remove R 0 v 2 = R 2 \ {v} := Function.update_self .. 
      have f : remove R 0 v 3 = R 3 := Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2) _ _
      rw [← f]
      refine ih _ (by rw [e,← erase_eq];exact (card_erase_lt_of_mem hin).trans_eq hm)
        (binding_remove hr 0 v) ?_ ?_ (by rw [e];exact sdiff_subset.trans par) rfl
      · intro card M x
        rw [← removal M hg hr 0 v hin ∅ (Or.inr ⟨rfl,hd⟩),hv card M x]
      rw [e,f]
      exact pairedErase hg d hin pb hs
    have pa : Paired G y (R 2) (R 3) := by
      intro v hv
      refine ⟨fun h => rem ⟨v,hv,h⟩,?_⟩
      intro h
      obtain ⟨P,py,pv,cl⟩ := Adj.moral_region _ h
      have ny : y ∉ R 2 \ {v} ∪ R 3 := by simp [ya,yb]
      have nv : v ∉ R 2 \ {v} ∪ R 3 := by simp [disjoint_left.mp d hv]
      exact pv _ (mem_singleton_self _) nv (cl y (ancSelf _ _ (by simp)) y (by simp) ny
        v (mem_insert_of_mem (par hv)) nv (py _ (mem_singleton_self _) ny))
    have re : Adj.Reduced (extG G) 0 y.succ (extR R 2) (extR R 3) := by
      refine ⟨liftPair d ya yb pa,?_⟩
      intro w hw
      rw [union_comm]
      exact liftPair d.symm yb ya pb w hw
    have eq := (Adj.root_empty (extAc hg) (by simp [extG]) (extBind hr) (extendValid hg hr hv) re).2
    simpa [extR] using eq

def monitor (G : Graph (Fin n)) (A : Finset (Fin n)) (y : Fin n) : Graph (Fin (n+1)) :=
  Fin.cases ((insert y A).image Fin.succ) (fun i => (G i).image Fin.succ)

theorem monitorAc (hg : Acyclic G) : Acyclic (monitor G A y) := by
  obtain ⟨r,h⟩ := hg
  refine ⟨Fin.cases (univ.sup r + 1) r, ?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    intro j hj
    simp only [monitor,Fin.cases_zero,mem_image] at hj
    obtain ⟨k,hk,rfl⟩ := hj
    simp only [Fin.cases_zero,Fin.cases_succ]
    exact Nat.lt_succ_of_le (le_sup (f := r) (mem_univ _))
  | succ i =>
    intro j hj
    simp only [monitor,Fin.cases_succ,mem_image] at hj
    obtain ⟨k,hk,rfl⟩ := hj
    simpa using h i k hk

theorem monitorPair (p : Paired G y B A) (d : Disjoint A B) (ya : y ∉ A) (yb : y ∉ B) :
    Paired (monitor G A y) 0 (B.image Fin.succ) (A.image Fin.succ) := by
  rintro w hw
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
  obtain ⟨one,two⟩ := p b hb
  let J := monitor G A y
  have pull {X Z : Finset (Fin n)} {X' Z' : Finset (Fin (n+1))}
      (xz : Disjoint X Z) (bz : b ∉ Z)
      (hx : ∀ i ∈ X, i.succ ∈ X' ∨ (0 ∈ X' ∧ i.succ ∈ J 0 ∧ 0 ∉ Z'))
      (hz : ∀ i : Fin n, i.succ ∈ Z' ↔ i ∈ Z)
      (ds : DSep J X' {b.succ} Z') : DSep G X {b} Z := by
    obtain ⟨P,px,pb,cl⟩ := Adj.moral_region J ds
    let W := ancestors J (X' ∪ {b.succ} ∪ Z')
    have up : ∀ i ∈ ancestors G (X ∪ {b} ∪ Z), i.succ ∈ W := by
      apply Adj.back_prop
      · intro i hi
        rcases mem_union.mp hi with hi|hi
        · rcases mem_union.mp hi with hi|hi
          · rcases hx _ hi with h|⟨h,e,_⟩
            · exact ancSelf J _ (by simp [h])
            exact paClosed J _ (ancSelf J _ (by simp [h])) e
          rw [mem_singleton.mp hi]; exact ancSelf J _ (by simp)
        exact ancSelf J _ (mem_union_right _ ((hz i).mpr hi))
      intro i h j hj
      apply paClosed J _ h
      simp [J,monitor,hj]
    apply Adj.sep_coloring (fun i => P i.succ)
    · intro i hi
      have ni := mt (hz i).mp (disjoint_left.mp xz hi)
      rcases hx _ hi with h|⟨h,e,r⟩
      · exact px _ h ni
      exact cl 0 (ancSelf J _ (by simp [h])) _ (mem_insert_self _ _) r _ (mem_insert_of_mem e)
        ni (px _ h r)
    · rintro i hi
      rw [mem_singleton.mp hi]; exact pb _ (mem_singleton_self _) (mt (hz _).mp bz)
    intro c hc i hi ni j hj nj
    have lift (q : Fin n) (hq : q ∈ insert c (G c)) :
        q.succ ∈ insert c.succ (J c.succ) := by simpa [J,monitor] using hq
    have s := cl _ (up _ hc)
    exact ⟨s _ (lift _ hi) (mt (hz _).mp ni) _ (lift _ hj) (mt (hz _).mp nj),
           s _ (lift _ hj) (mt (hz _).mp nj) _ (lift _ hi) (mt (hz _).mp ni)⟩
  exact ⟨fun ds => one (pull (d.mono_right sdiff_subset) (by simp)
      (by intro i hi; left; simp [hi]) (by simp) ds),
    fun ds => two (pull (by simp [ya,yb]) (by simp [disjoint_right.mp d hb])
      (by intro i hi; right; rw [mem_singleton.mp hi];simp [J,monitor]) (by simp) ds)⟩
end

open IdTheory Finset SetTools
set_option maxHeartbeats 1400000
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y a b : Fin n} {A B Z : Finset (Fin n)}

def ExactKernel (G : Graph (Fin n)) (y : Fin n) (A B : Finset (Fin n)) :=
  ∀ (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))), kernel M {y} A B = P M {y} A

-- Test the entire joint margin of A and y by adding one child
-- whose conditional table reads both.
theorem transferKernel (h : ExactKernel G y A B)
    (card : Fin (n+1) → ℕ) (M : Model (monitor G A y) (fun i => Fin (card i))) :
    kernel M {y.succ} (A.image Fin.succ) (B.image Fin.succ) = P M {y.succ} (A.image Fin.succ) := by
  funext x
  let V := fun i => Fin (card i)
  let u := x 0
  let put := Fin.cons (α := V)
  let L : Model G (fun i => V i.succ) := {
    cpt := fun i z => M.cpt i.succ (put u z)
    local_ := by
      intro i z w h
      apply M.local_
      intro j hj
      simp only [monitor,Fin.cases_succ,mem_image] at hj
      obtain ⟨a,ha,rfl⟩ := hj
      simpa [put] using h a ha
    pos := fun _ _ _ => M.pos _ _ _
    norm := fun _ _ => M.norm _ _
  }
  have joint (v : V 0) (z : ∀ i : Fin n, V i.succ) :
      M.joint (put v z) = M.cpt 0 (put v z) v * L.joint z := by
    rw [Model.joint,Fin.prod_univ_succ]
    simp only [put, Fin.cons_zero, Fin.cons_succ]
    congr 1
    apply prod_congr rfl
    intro i _
    change _ = M.cpt i.succ (put u z) (z i)
    rw [M.local_ i.succ _ (put u z) (by
      intro j hj
      simp only [monitor,Fin.cases_succ,mem_image] at hj
      obtain ⟨a,_,rfl⟩ := hj
      simp [put])]
  have m (S : Finset (Fin n)) (w : ∀ i, V i) :
      marg M.joint (S.image Fin.succ) w = marg L.joint S (Fin.tail w) := by
    simp only [marg,sum_filter]
    rw [← (Fin.consEquiv V).sum_comp, Fintype.sum_prod_type]
    change (∑ v, ∑ z, if ∀ i ∈ S.image Fin.succ, put v z i = w i then
        M.joint (put v z) else 0) = _
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    have h0 (v : V 0) : M.cpt 0 (put v z) = M.cpt 0 (put u z) := by
      apply M.local_
      intro i hi
      simp only [monitor,Fin.cases_zero,mem_image] at hi
      obtain ⟨a,_,rfl⟩ := hi
      simp [put]
    simp only [joint,h0,forall_mem_image,put,Fin.cons_succ,← mul_ite_zero,← sum_mul]
    rw [M.norm 0 (put u z),one_mul]
    rfl
  have cy (S : Finset (Fin n)) (w : ∀ i, V i) :
      P M {y.succ} (S.image Fin.succ) w = P L {y} S (Fin.tail w) := by
    rw [P,P,cond,cond,singleton_union,← image_insert,m,m,singleton_union]
  rw [cy,← h (fun i => card i.succ) L]
  unfold kernel av total
  rw [← image_union]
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
  simp only [Pi.mul_apply,cy]
  exact congrArg (· * _) (obs0 B)

theorem monitorFell (hg : Acyclic G) (hr : Binding R t y) (h : ExactKernel G y (R 2) (R 3)) :
    Fell (monitor G (R 2) y) (fun i => extR R (Equiv.swap 0 1 i)) 0 := by
  intro card M x
  let A := (R 2).image Fin.succ
  let B := (R 3).image Fin.succ
  let Y := ({y.succ} : Finset _)
  let O := ({0} : Finset (Fin (n+1)))
  have d : Disjoint A B := (Finset.disjoint_image (Fin.succ_injective n)).mpr (hr.disjoint 2 3 (by decide))
  have ya : Disjoint Y A := by simp [Y,A,(Adj.apart hr).2.2.2.1]
  have yb : Disjoint Y B := by simp [Y,B,(Adj.apart hr).2.2.2.2.1]
  have yo : Disjoint Y O := by simp [Y,O]
  have ao : Disjoint A O := by simp [A,O]
  have bo : Disjoint B O := by simp [B,O]
  have ds : DSep (monitor G (R 2) y) O B (Y ∪ A) := by
    apply Adj.sep_coloring (· = 0)
    · simp [O]
    · simp [B]
    intro c _ i hi ni j hj nj
    cases c using Fin.cases with
    | zero =>
      have f (q) (hq : q ∈ insert (0 : Fin (n+1)) (monitor G (R 2) y 0)) (nq : q ∉ Y ∪ A) :
          q = 0 := by
        rcases mem_insert.mp hq with hq|hq
        · exact hq
        exact (nq (by simpa [Y,A,monitor] using hq)).elim
      exact iff_of_true (f i hi ni) (f j hj nj)
    | succ c =>
      have f (q) (hq : q ∈ insert c.succ (monitor G (R 2) y c.succ)) : q ≠ 0 := by
        rintro rfl
        simp [monitor] at hq
        exact Fin.succ_ne_zero _ hq.symm
      exact iff_of_false (f i hi) (f j hj)
  have e : P M O (Y ∪ (A ∪ B)) = P M O (Y ∪ A) := by
    rw [← union_assoc,union_comm]
    exact funext (SetTools.markov (monitorAc hg) M ds)
  have k : av M B ∅ (P M Y (A ∪ B)) = P M Y A := transferKernel h card M
  have q : av M B ∅ (P M O (A ∪ B)) = P M O A := by
    rw [← av_total M yo (dj ya yb), e]
    unfold av
    unfold av at k
    rw [← total_mul (Pfree M (de yb)),total_comm yb.symm, ← mul_assoc,
      mul_comm _ (P M O (Y ∪ A)),total_mul (Pfree M (dj bo (dj yb.symm d.symm))), k,mul_comm]
    exact av_total M yo ya
  change average M ∅ O A B x = _
  rw [← av_average M d,empty_union,q]
  have t := av_total M ao (disjoint_empty_right A)
  rw [union_empty] at t
  rw [t,P,cond,union_empty,totalMass M (monitorAc hg),div_one]

theorem coreEmpty (hg : Acyclic G) (hr : Binding R t y) (pb : Paired G y (R 3) (R 2))
    (h : ExactKernel G y (R 2) (R 3)) : R 3 = ∅ := by
  let S := fun i => extR R (Equiv.swap 0 1 i)
  have b : Binding S y.succ 0 := ⟨by simp [S,(extBind hr).outcome],by simp [S,(extBind hr).treatment],
    fun _ _ hij => (extBind hr).disjoint _ _ ((Equiv.swap 0 1).injective.ne hij)⟩
  have h2 : S 2 = (R 2).image Fin.succ := rfl
  have h3 : S 3 = (R 3).image Fin.succ := rfl
  obtain ⟨_,_,_,ya,yb,d⟩ := Adj.apart hr
  have e := exposedEmpty (monitorAc hg) b (monitorFell hg hr h)
    (monitorPair pb d ya yb) (by rw [h2];simp [monitor])
  simpa [h3] using (show S 3 = ∅ from e)
end

open IdTheory Finset SetTools
set_option maxHeartbeats 1200000
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y a b p : Fin n} {A B Z S : Finset (Fin n)}

def Restricts (G : Graph (Fin n)) (y : Fin n) (A B S : Finset (Fin n)) :=
  ∀ (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))), kernel M {y} A B = P M {y} S

open Adj (agree mem_agree marg_eq_agree)

theorem rareRestricted (hg : Acyclic G) (h : Restricts G y A B S)
    (sub : S ⊆ Z) (sb : B ⊆ Z) (eq : A ∪ B = insert a Z)
    (good : Fin n → State n → Fin 4 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 3)
    (w₁ : State n) (p : Fin n)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (base : ∃ w : State n, (∀ i ∈ Z, w i = w₁ i) ∧ ∀ i, good i w (w i))
    (bad : ∀ x, x a = w₁ a → (∀ i ∈ Z, x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (act : ∀ x, x y = w₁ y → (∀ i, good i x (x i)) → False) : False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/4 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let b := L * (L / N)
  have bp : 0 < b := by unfold b; positivity
  let e := min 1 ((L*b) / N / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos (mul_pos hl bp) hn))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*e < L*b := by
    rw [mul_comm,← lt_div_iff₀ hn]
    exact (min_le_right _ _).trans_lt (half_lt_self (div_pos (mul_pos hl bp) hn))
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
  have up (P : State n → ℝ) (S : Finset (Fin n)) (z : State n)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ e) : marg P S z ≤ N * e := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, e := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : State n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
      _ = _ := by simp [N]
  have lm (S : Finset (Fin n)) (w z : State n) (h : ∀ i ∈ S, w i = z i) :
      M.joint w ≤ marg M.joint S z := by
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => (Adj.joint_pos M w).le) (mem_agree.mpr h)
  have normal (w : State n) (h : ∀ i, good i w (w i)) : L ≤ M.joint w := by
    rw [show L = ∏ _i : Fin n, (1/4 : ℝ) by simp [L]]
    exact prod_le_prod₀ (by intros; norm_num) (fun i _ => low i w (h i))
  obtain ⟨w,wa,gw⟩ := base
  have ha (U) (hu : U ⊆ Z) : L ≤ marg M.joint U w₁ :=
    (normal w gw).trans (lm _ _ _ (fun i hi => wa i (hu hi)))
  have ub : marg M.joint (A ∪ B) w₁ ≤ N * e := by
    rw [eq]
    exact up _ _ _ fun z hz => upper z _ fun g =>
      bad z (hz a (mem_insert_self _ _)) (fun i hi => hz _ (mem_insert_of_mem hi))
        (fun _ => g _ (mem_univ _))
  have lo : L/N ≤ P M {y} (A ∪ B) w₁ := by
    rw [P,cond,div_le_div_iff₀ hn (joint_pos M _ _)]
    calc
      _ ≤ L * (N * e) := mul_le_mul_of_nonneg_left ub hl.le
      _ = e * L * N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((lower w₁ _ h₁).trans (lm _ _ _ (fun _ _ => rfl))) hn.le
  have lowB : L ≤ P M B ∅ w₁ := by rw [P,cond,union_empty,totalMass M hg,div_one]; exact ha _ sb
  have l : b ≤ kernel M {y} A B w₁ := by
    apply le_trans (mul_le_mul lowB lo (div_pos hl hn).le (Ppos M _ _ _).le)
    exact single_le_sum (s := off B w₁) (f := fun z => P M B ∅ z * P M {y} (A ∪ B) z)
      (fun _ _ => (mul_pos (Ppos M _ _ _) (Ppos M _ _ _)).le) (selfOff _ _)
  rw [h (fun _ => 4) M,P,cond,le_div_iff₀ (joint_pos M _ _)] at l
  apply small.not_ge
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (ha _ sub) bp.le).trans (l.trans (up _ _ _ ?_))
  intro z hz
  exact upper z _ fun g => act z (hz y (by simp)) (fun _ => g _ (mem_univ _))

theorem restrictedSep (hg : Acyclic G) (h : Restricts G y A B S)
    (sub : S ⊆ Z) (sb : B ⊆ Z) (eq : A ∪ B = insert t Z)
    (ya : y ∉ Z) : DSep G {t} {y} Z := by
  let U := Z
  let L := area G U t y
  let Q := Active G U t y
  have out (p) (active : Q p) (pa : p ∉ U) (path : Reaches (under G U) p y) : False := by
    classical
    let w₁ : State n := fun _ => 1
    let w (v : Fin 4) : State n := fun i => if i ∈ U then 1 else if i = y then v else 0
    let good (i : Fin n) (x : State n) (u : Fin 4) :=
      u = 3 ∨ (∃ v : Fin 4, v ≠ 1 ∧ u = w v i ∧ ∀ j ∈ G i, x j = w v j) ∨
      (i ≠ p ∧ u = 1 ∧ ∀ j ∈ G i, x j = 1)
    have nb (i : Fin n) (hi : i ∉ U) (v : Fin 4) (nv : v ≠ 1) : w v i ≠ 1 := by
      simp only [w,ite_eq_right hi]; split <;> first | exact nv | decide
    have get (x : State n) (i : Fin n) (h : good i x (x i)) (ni : i ∉ U) (e : x i = 1) :
        i ≠ p ∧ ∀ j ∈ G i, x j = 1 := by
      rcases h with h|⟨v,nv,r,_⟩|⟨a,_,b⟩
      · rw [e] at h; contradiction
      · exact (nb _ ni v nv (r.symm.trans e)).elim
      exact ⟨a,b⟩
    apply rareRestricted hg h sub sb eq good _ (fun _ _ => Or.inl rfl) w₁ p
      (fun _ ne => Or.inr (Or.inr ⟨ne,rfl,fun _ _ => rfl⟩)) _
    · intro x ht ha hx
      have nd : ∀ i ∈ area G U t y, i ≠ y → x i ≠ 3 := by
        apply Adj.back_prop
        · intro i hi _
          have e : x i = 1 := by
            rcases mem_insert.mp hi with rfl|a
            · exact ht
            exact ha i a
          rw [e]; decide
        intro i hi j e jy
        have iy : i ≠ y := by rintro rfl; simp [bar] at e
        simp [bar,iy] at e
        rcases hx i with h|⟨v,_,_,b⟩|⟨_,_,b⟩
        · exact (hi iy h).elim
        · rw [b j e]
          simp only [w,ite_eq_right jy]; split <;> decide
        rw [b j e]; decide
      apply (get x p (hx p) pa (active (fun i => x i = 1) ht ?_)).1 rfl
      intro c hc cy i hi ni j hj nj
      rcases hx c with h|⟨v,nv,r,b⟩|⟨_,r,b⟩
      · exact (nd c hc cy h).elim
      · have all (k) (hk : k ∈ insert c (G c)) : x k = w v k :=
          (mem_insert.mp hk).elim (by rintro rfl; exact r) (b k)
        rw [all i hi,all j hj]
        exact iff_of_false (nb i ni _ nv) (nb j nj _ nv)
      have all (k) (hk : k ∈ insert c (G c)) : x k = 1 :=
        (mem_insert.mp hk).elim (by rintro rfl; exact r) (b k)
      exact iff_of_true (all i hi) (all j hj)
    · intro x hy hx
      have aux (i) (e : Reaches (under G U) i y) : i ∉ U ∧ x i = 1 := by
        induction e using Relation.ReflTransGen.head_induction_on with
        | refl => exact ⟨ya,hy⟩
        | head edge _ ih =>
          obtain ⟨a,b⟩ := mem_sdiff.mp edge
          exact ⟨b,(get x _ (hx _) ih.1 ih.2).2 _ a⟩
      exact (get x p (hx p) pa (aux p path).2).1 rfl
    · intro i x x' eq
      funext v
      have he (f : State n) : (∀ j ∈ G i, x j = f j) = (∀ j ∈ G i, x' j = f j) :=
        propext (forall₂_congr fun j hj => by rw [eq _ hj])
      simp only [good,he]
    · exact ⟨w 0,fun _ hi => ite_eq_left hi,fun _ => Or.inr (Or.inl ⟨0,by decide,rfl,fun _ _ => rfl⟩)⟩
  apply Adj.sep_coloring Q
  · intro i hi; rw [mem_singleton.mp hi]; exact fun _ h _ => h
  · intro i hi; rw [mem_singleton.mp hi]; exact fun a => out _ a ya .refl
  intro c hc i hi ni j hj nj
  by_cases l : c ∈ L ∧ c ≠ y
  · exact ⟨fun a P pt st => (st c l.1 l.2 i hi ni j hj nj).mp (a P pt st),
      fun a P pt st => (st c l.1 l.2 i hi ni j hj nj).mpr (a P pt st)⟩
  have sub : insert t U ⊆ L := ancSelf _ _
  have cp : Reaches (under G U) c y := by
    obtain ⟨k,hk,r⟩ := anc_iff_reaches.mp hc
    have aux (i) (p : Reaches G i k) : i ∈ L ∨ Reaches (under G U) i y := by
      induction p using Relation.ReflTransGen.head_induction_on with
      | refl =>
        simp only [mem_union,mem_singleton] at hk
        rcases hk with (e|e)|a
        · exact Or.inl (sub (mem_insert.mpr (.inl e)))
        · exact Or.inr (by rw [e])
        · exact Or.inl (sub (mem_insert_of_mem a))
      | @head i j e _ ih =>
        by_cases h : i ∈ U
        · exact Or.inl (sub (mem_insert_of_mem h))
        rcases ih with h'|h'
        · by_cases jy : j = y
          · subst j; exact Or.inr (.single (mem_sdiff.mpr ⟨e,h⟩))
          exact Or.inl (paClosed _ _ h' (by simp [bar,jy,e]))
        exact Or.inr (h'.head (mem_sdiff.mpr ⟨e,h⟩))
    rcases aux c r with h|h
    · rw [show c = y from Classical.byContradiction (fun e => l ⟨h,e⟩)]
    exact h
  have all (u) (hu : u ∈ insert c (G c)) (nu : u ∉ U) : ¬ Q u := by
    intro a
    apply out _ a nu
    rcases mem_insert.mp hu with rfl|e
    · exact cp
    exact cp.head (mem_sdiff.mpr ⟨e,nu⟩)
  exact iff_of_false (all i hi ni) (all j hj nj)
end

open IdTheory Finset SetTools
set_option maxHeartbeats 1000000
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y a b p : Fin n} {A B Z S : Finset (Fin n)}

theorem dropFirst (hr : Binding R t y)
    (h : DSep G {t} {a} ((R 2 \ {a}) ∪ {y})) (g : DSep G {y} {a} ((R 2 \ {a}) ∪ R 3)) :
    (D 0).HoldsSets G (isolateRole R 0 a) := by
  have h0 : isolateRole R 0 a 0 = {t} := (binding_remove hr 0 a).treatment
  have h1 : isolateRole R 0 a 1 = {y} := (binding_remove hr 0 a).outcome
  have h2 : isolateRole R 0 a 2 = R 2 \ {a} := by
    change Function.update R 2 (R 2 \ {a}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 a 3 = R 3 := by
    change Function.update R 2 (R 2 \ {a}) 3 = _
    rw [Function.update_of_ne (by decide)]
  have h4 : isolateRole R 0 a 4 = {a} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp only [D,Matrix.cons_val_zero,Crit.HoldsSets,Mut.graphSets,roleUnion,h0,h1,h2,h3,h4,
    List.toFinset_cons,List.toFinset_nil,biUnion_insert,biUnion_empty,union_empty,bar_empty,under_empty]
  exact Or.inl ⟨h,g⟩

theorem cannotRestrict (hg : Acyclic G) (hr : Binding R t y)
    (red : ∀ i : Fin 2, ∀ v ∈ R i.succ.succ, ¬ (D i).HoldsSets G (isolateRole R i v))
    (bn : (R 3).Nonempty) (ss : S ⊆ R 2)
    (ht : DSep G {t} (R 2 \ S) (S ∪ {y}))
    (h : Restricts G y (R 2) (R 3) S) : False := by
  by_cases e : R 2 ⊆ S
  · have e' := Subset.antisymm e ss
    subst S
    exact bn.ne_empty (coreEmpty hg hr (noDropB hr red) h)
  obtain ⟨a,ha,na⟩ := not_subset.mp e
  apply red 0 a ha
  apply dropFirst hr
  · have eq : ((R 2 \ S).erase a) ∪ (S ∪ {y}) = (R 2 \ {a}) ∪ {y} := by
      ext i
      have e : i ∈ S → i ∈ R 2 ∧ i ≠ a := fun hi => ⟨ss hi,ne_of_mem_of_not_mem hi na⟩
      simp only [mem_union,mem_sdiff,mem_singleton,mem_erase];tauto
    rw [← eq]
    exact sepMove ht (mem_sdiff.mpr ⟨ha,na⟩)
  apply DSep.symm
  obtain ⟨_,_,_,ya,yb,_⟩ := Adj.apart hr
  apply restrictedSep hg h _ subset_union_right _ (by simp [ya,yb])
  · intro i hi
    exact mem_union_left _ (mem_sdiff.mpr ⟨ss hi,fun e => na (mem_singleton.mp e ▸ hi)⟩)
  rw [← insert_union,← erase_eq,insert_erase ha]
end

def PathCase : Prop :=
  ∀ {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n},
    Acyclic G → Binding R t y → SetFormula.ValidAll G (F.bindSets R) t y →
    (∀ i : Fin 2, ∀ v ∈ R i.succ.succ, ¬ (D i).HoldsSets G (isolateRole R i v)) →
    (R 3).Nonempty → Paired G y (R 3) (R 2) →
    Reaches (under G (R 2)) t y → DSep (under G {t}) {t} {y} (R 2) →
    ¬ W_1.HoldsSets G R → ¬ DSep G {t} {y} (R 2) →
    (∃ S ⊆ R 2, DSep G {t} (R 2 \ S) (S ∪ {y}) ∧ Restricts G y (R 2) (R 3) S)

theorem necessary_of_pathCase (hc : PathCase) : Formula.SetNecessary F H := by
  apply necessary_of_remaining
  intro n G R t y hg hr hv red bn pb p ds nw nd
  obtain ⟨S,ss,ht,h⟩ := hc hg hr hv red bn pb p ds nw nd
  exact (cannotRestrict hg hr red bn ss ht h).elim

/- Use three copies of one treatment value. At a fixed outcome suppose
their contributions before normalization agree, their effects agree,
and the middle normalizer is the arithmetic mean of the other two.
Strict convexity of the reciprocal forces equality of the normalizers
separately at every value of A. -/
open IdTheory Finset SetTools
set_option maxHeartbeats 1200000

theorem positiveGap {x a b c : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (e : a + b = c + c) :
    0 ≤ (x/a + x/b) - (x/c + x/c) ∧ ((x/a + x/b) - (x/c + x/c) = 0 → a = b) := by
  have u : ((x/a + x/b) - (x/c + x/c)) * (a*b*c*2) = x * (a-b)^2 := by
    have r (d : ℝ) (p : 0 < d) := div_mul_cancel₀ x p.ne'
    calc
      _ = (x/a*a)*b*c*2 + (x/b*b)*a*c*2 - ((x/c*c)*a*b*2 + (x/c*c)*a*b*2) := by ring
      _ = x * (a-b)^2 := by
        rw [r a ha,r b hb,r c hc]
        rw [show c = (a+b)/2 by linarith]
        ring
  refine ⟨nonneg_of_mul_nonneg_left (u.symm ▸ mul_nonneg hx.le (sq_nonneg (a-b))) (by positivity : 0 < a*b*c*2),?_⟩
  intro h
  rw [h,zero_mul] at u
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp u.symm).resolve_left hx.ne'))

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} {A B : Finset (Fin n)} {card : Fin n → ℕ}
    (M : Model G (fun i => Fin (card i)))

noncomputable def wt (t y : Fin n) (A B : Finset (Fin n)) :=
  P M {t} ({y} ∪ A) * kernel M {y} A B

theorem wtPos (t y : Fin n) (A B : Finset (Fin n)) (x) :
    0 < wt M t y A B x := mul_pos (Ppos M _ _ x) (kernel_pos M _ _ _ x)

theorem threeSlices (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (x : ∀ i, Fin (card i)) (u v : Fin (card t))
    (ea : M.effect t y (Function.update x t u) = M.effect t y x)
    (eb : M.effect t y (Function.update x t v) = M.effect t y x)
    (fix : ∀ w ∈ off (R 2) x,
      wt M t y (R 2) (R 3) (Function.update w t u) = wt M t y (R 2) (R 3) w ∧
      wt M t y (R 2) (R 3) (Function.update w t v) = wt M t y (R 2) (R 3) w)
    (mid : ∀ w ∈ off (R 2) x,
      total {y} (wt M t y (R 2) (R 3)) (Function.update w t u) +
      total {y} (wt M t y (R 2) (R 3)) (Function.update w t v) =
      total {y} (wt M t y (R 2) (R 3)) w + total {y} (wt M t y (R 2) (R 3)) w) :
    total {y} (wt M t y (R 2) (R 3)) (Function.update x t u) =
    total {y} (wt M t y (R 2) (R 3)) (Function.update x t v) := by
  let A := R 2
  let q := wt M t y A (R 3)
  let den := total {y} q
  let wp := fun w => P M A ∅ w * q w
  have e (z) : ∑ w ∈ off A z, wp w / den w = M.effect t y z := by
    have h := hv card M z
    rw [eval_shape hr,hr.treatment,hr.outcome,shape,av,total,posterior,normY] at h
    simp only [Pi.mul_apply,Pi.div_apply,← mul_div_assoc] at h
    exact h
  have ta : t ∉ A := (Adj.apart hr).2.1
  have shift (r) (f : ∀ w : ∀ i, Fin (card i), w ∈ off A x → q (Function.update w t r) = q w) :
      ∑ w ∈ off A x, wp w / den (Function.update w t r) = M.effect t y (Function.update x t r) := by
    rw [← e]
    apply sum_nbij' (fun w => Function.update w t r) (fun w => Function.update w t (x t))
    · intro w hw
      simp only [off,mem_filter,mem_univ,true_and] at hw ⊢
      intro i hi; by_cases h : i = t
      · subst i; simp
      simp [Function.update_of_ne h,hw i hi]
    · intro w hw
      simp only [off,mem_filter,mem_univ,true_and] at hw ⊢
      intro i hi; by_cases h : i = t
      · subst i; simp
      simpa [Function.update_of_ne h] using hw i hi
    · intro w hw
      simp only [off,mem_filter,mem_univ,true_and] at hw
      rw [Function.update_idem,← hw t ta,Function.update_eq_self]
    · intro w hw
      simp only [off,mem_filter,mem_univ,true_and] at hw
      have ht := hw t ta
      rw [Function.update_self] at ht
      rw [Function.update_idem,← ht,Function.update_eq_self]
    intro w hw
    have h : P M A ∅ (Function.update w t r) = P M A ∅ w :=
      cond_congr M.joint A ∅ (by
                            intro i hi;rw [union_empty] at hi
                            exact Function.update_of_ne (ne_of_mem_of_not_mem hi ta) _ _)
    simp only [wp,h,f w hw]
  let gap := fun w => (wp w / den (Function.update w t u) + wp w / den (Function.update w t v)) -
    (wp w / den w + wp w / den w)
  have s : ∑ w ∈ off A x, gap w = 0 := by
    simp only [gap,sum_sub_distrib,sum_add_distrib]
    rw [shift u (fun w hw => (fix w hw).1),shift v (fun w hw => (fix w hw).2),e,ea,eb,sub_self]
  have dp (w) : 0 < den w := sum_pos (fun _ _ => wtPos M _ _ _ _ _) ⟨w,selfOff _ w⟩
  have g (w) (hw : w ∈ off A x) := positiveGap
    (show 0 < wp w from mul_pos (Ppos M _ _ _) (wtPos M _ _ _ _ _))
    (dp _) (dp _) (dp _) (mid w hw)
  have z := (sum_eq_zero_iff_of_nonneg (fun w hw => (g w hw).1)).mp s x (selfOff _ _)
  exact (g _ (selfOff _ _)).2 z
end

open IdTheory Finset SetTools
set_option maxHeartbeats 1200000
namespace Tag
noncomputable section
open Adj (agree mem_agree marg_eq_agree zipVal)
variable {n : ℕ} {card : Fin n → ℕ}
abbrev Vec (card : Fin n → ℕ) := ∀ i, Fin (card i)
abbrev tagged (card : Fin n → ℕ) (i : Fin n) := Fintype.card (Fin (card i) × Fin 3)
abbrev Flags (n : ℕ) := Fin n → Fin 3
def core (w : Vec (tagged card)) : Vec card :=
  fun i => ((zipVal (card i) 3).symm (w i)).1
def tag (w : Vec (tagged card)) : Flags n :=
  fun i => ((zipVal (card i) 3).symm (w i)).2
def pack (u : Vec card) (v : Flags n) : Vec (tagged card) :=
  fun i => zipVal (card i) 3 (u i,v i)

theorem cp (u : Vec card) (v : Flags n) : core (pack u v) = u := by
  funext i; simp [core,pack]
theorem tp (u : Vec card) (v : Flags n) : tag (pack u v) = v := by
  funext i; simp [tag,pack]
theorem pc (w : Vec (tagged card)) : pack (core w) (tag w) = w := by
  funext i; simp [pack,core,tag]

theorem zipSum (x : Vec (tagged card)) (S : Finset (Fin n))
    (f : Vec card → ℝ) (g : Flags n → ℝ) :
    marg (fun w => f (core w) * g (tag w)) S x =
    marg f S (core x) * marg g S (tag x) := by
  simp only [marg_eq_agree, sum_mul_sum]
  rw [← sum_product']
  symm
  apply sum_nbij' (fun z => pack z.1 z.2) (fun w => (core w,tag w))
  · rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := mem_product.mp h; dsimp only at hu hv
    refine mem_agree.mpr fun i hi => ?_
    simp only [pack,mem_agree.mp hu i hi,mem_agree.mp hv i hi,core,tag,
      Prod.mk.eta,Equiv.apply_symm_apply]
  · intro w h
    refine mem_product.mpr ⟨mem_agree.mpr ?_,mem_agree.mpr ?_⟩ <;>
      intro i hi <;> simp [core,tag,mem_agree.mp h i hi]
  · rintro ⟨u,v⟩ _
    simp [cp,tp]
  · intro w _
    exact pc w
  · rintro ⟨u,v⟩ _
    simp [cp,tp]

theorem splitOff (x : Vec (tagged card)) (S : Finset (Fin n))
    (f : Vec card → ℝ) (g : Flags n → ℝ) :
    ∑ w ∈ off S x, f (core w) * g (tag w) =
    (∑ u ∈ off S (core x), f u) * ∑ v ∈ off S (tag x), g v := by
  rw [sum_mul_sum,← sum_product']
  symm
  apply sum_nbij' (fun z => pack z.1 z.2) (fun w => (core w,tag w))
  · rintro ⟨u,v⟩ h
    simp only [off,mem_filter,mem_univ,true_and,mem_product] at h ⊢
    intro i hi
    simp only [pack,h.1 i hi,h.2 i hi,core,tag,Prod.mk.eta,Equiv.apply_symm_apply]
  · intro w h
    simp only [off,mem_filter,mem_univ,true_and,mem_product] at h ⊢
    constructor <;> intro i hi <;> simp [core,tag,h i hi]
  · rintro ⟨u,v⟩ _
    simp [cp,tp]
  · intro w _
    exact pc w
  · rintro ⟨u,v⟩ _
    simp [cp,tp]

def flagLaw (n : ℕ) : Flags n → ℝ := fun _ => (1/3 : ℝ)^n

theorem sameMargin (S : Finset (Fin n)) (x z : Flags n) :
    marg (flagLaw n) S x = marg (flagLaw n) S z := by
  simp only [marg_eq_agree]
  apply sum_nbij' (fun w i => if i ∈ S then z i else w i)
    (fun w i => if i ∈ S then x i else w i)
  · intro w _
    exact mem_agree.mpr fun i hi => ite_eq_left hi
  · intro w _
    exact mem_agree.mpr fun i hi => ite_eq_left hi
  · intro w hw
    funext i; by_cases h : i ∈ S
    · simp only [ite_eq_left h,mem_agree.mp hw i h]
    simp [h]
  · intro w hw
    funext i; by_cases h : i ∈ S
    · simp only [ite_eq_left h,mem_agree.mp hw i h]
    simp [h]
  · intros; rfl

theorem flagPos (S : Finset (Fin n)) (x : Flags n) : 0 < marg (flagLaw n) S x :=
  marg_pos (fun _ => (pow_pos (by norm_num) _ : 0 < (1/3 : ℝ)^n).le) _ (pow_pos (by norm_num) _)

theorem flagCond {y : Fin n} {S : Finset (Fin n)} (hy : y ∉ S) (x : Flags n) :
    cond (flagLaw n) {y} S x = 1/3 := by
  have h := sum_marg_insert (flagLaw n) hy x
  have e (u : Fin 3) := sameMargin (insert y S) (Function.update x y u) x
  rw [Fin.sum_univ_three,e,e,e] at h
  rw [cond,singleton_union,div_eq_iff (flagPos _ _).ne']
  linarith

theorem packUpdate (x : Vec (tagged card)) (i : Fin n) (v : Fin (card i)) (u : Fin 3) :
    Function.update x i (zipVal _ 3 (v,u)) =
    pack (Function.update (core x) i v) (Function.update (tag x) i u) := by
  funext j
  by_cases e : j = i
  · subst j; simp [pack]
  simp [Function.update_of_ne e,pack,core,tag]

def sign (u : Fin 3) : ℝ := if u = 1 then 1 else if u = 2 then -1 else 0
def mark (u : Fin 3) : ℝ := if u = 0 then 0 else 1
def diff {m : ℕ} (a b u : Fin m) : ℝ := (if u = a then 1 else 0) - if u = b then 1 else 0

theorem sumDiff {m : ℕ} (a b : Fin m) : ∑ u, diff a b u = 0 := by
  simp [diff,sum_sub_distrib]

end
end Tag

open IdTheory Finset SetTools
set_option maxHeartbeats 1600000
namespace Tag
noncomputable section
open Adj (agree mem_agree marg_eq_agree zipVal)
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} (M : Model G (fun i => Fin (card i)))

def rest (y : Fin n) (z : Vec card) : ℝ := ∏ i ∈ univ.erase y, M.cpt i z (z i)
def changeY (y : Fin n) (a b : Fin (card y)) (z : Vec card) := rest M y z * diff a b (z y)
variable {A B : Finset (Fin n)}
def slope (t y : Fin n) (A B : Finset (Fin n)) (a b : Fin (card y)) (x : Vec card) :=
  marg (changeY M y a b) ({t} ∪ ({y} ∪ A)) x / marg M.joint ({y} ∪ A) x *
    kernel M {y} A B x

def denom (M : Model G (fun i => Fin (card i))) (t y : Fin n) (A B : Finset (Fin n)) :=
  total {y} (wt M t y A B)

theorem totalY (y : Fin n) (f : Vec card → ℝ) (x : Vec card) :
    total {y} f x = ∑ u, f (Function.update x y u) := by
  simpa only [total,insert_empty_eq,off_empty,sum_singleton] using sum_off_insert (notMem_empty y) x f

theorem restFixed (hg : Acyclic G) (ny : y ∉ ancestors G A) (x : Vec card) :
    marg (rest M y) ({y} ∪ A) x = marg M.joint A x := by
  let K : (i : Fin n) → Vec card → Fin (card i) → ℝ :=
    Function.update M.cpt y (fun _ v => if v = x y then 1 else 0)
  have lc : ∀ i z w, (∀ j ∈ G i, z j = w j) → K i z = K i w := by
    intro i z w h
    by_cases e : i = y
    · subst i; simp [K]
    simp [K,Function.update_of_ne e,M.local_ _ _ _ h]
  have nm : ∀ i z, ∑ v, K i z v = 1 := by
    intro i z
    by_cases e : i = y
    · subst i; simp [K]
    simp [K,Function.update_of_ne e,M.norm]
  have eq : marg (rest M y) ({y} ∪ A) x = marg (fun z => ∏ i, K i z (z i)) A x := by
    have pr (z : Vec card) : (∏ i, K i z (z i)) = if z y = x y then rest M y z else 0 := by
      rw [← prod_erase_mul _ _ (mem_univ y)]
      have e : (∏ i ∈ univ.erase y, K i z (z i)) = rest M y z := by
        apply prod_congr rfl
        intro i hi
        simp only [K,Function.update_of_ne (mem_erase.mp hi).1]
      rw [e];simp [K,mul_ite]
    simp only [marg_eq_agree,pr,← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext; simp [mem_agree,and_comm]
  rw [eq,Adj.ancestral hg K lc nm (fun _ hi => paClosed _ _ hi) A (ancSelf G A) x,
    marginalAnc hg M (fun _ hi => paClosed _ _ hi) (ancSelf G A)]
  apply sum_congr rfl
  intro z _
  apply prod_congr rfl
  intro i hi
  simp only [K,Function.update_of_ne (ne_of_mem_of_not_mem hi ny)]

end
end Tag

/- Add a ternary coordinate at each vertex. A signal travels from T to
a parent of Y along the given path, with a positive attenuation factor
at each step. On T, Y and A the added coordinates have uniform joint law. -/
open IdTheory Finset SetTools
set_option maxHeartbeats 1400000
namespace Tag
noncomputable section
open Adj (agree mem_agree marg_eq_agree zipVal)
variable {n : ℕ} {G : Graph (Fin n)} {t p q y : Fin n} {A : Finset (Fin n)}

def chan (u v : Fin 3) : ℝ := (1 + sign u * sign v / 2) / 3

theorem chanPos (u v) : 0 < chan u v := by
  unfold chan sign; split_ifs <;> norm_num

theorem chanNorm (u) : ∑ v, chan u v = 1 := by
  rw [Fin.sum_univ_three]; norm_num [chan,sign]; ring

theorem chanMoment (u) : ∑ v, chan u v * sign v = sign u / 3 := by
  rw [Fin.sum_univ_three]; norm_num [chan,sign]; ring

abbrev Carrier (G : Graph (Fin n)) := Model G (fun _ => Fin 3)
def score (C : Carrier G) (p : Fin n) (z : Flags n) := C.joint z * sign (z p)

structure Relay (G : Graph (Fin n)) (A : Finset (Fin n)) (t y p : Fin n) where
  C : Carrier G
  r : ℝ
  pos : 0 < r
  base : ∀ x, marg C.joint ({t} ∪ ({y} ∪ A)) x = marg (flagLaw n) ({t} ∪ ({y} ∪ A)) x
  moment : ∀ x, marg (score C p) ({t} ∪ ({y} ∪ A)) x =
    marg (flagLaw n) ({t} ∪ ({y} ∪ A)) x * r * sign (x t)
  root : ∀ z v, C.cpt t z v = 1/3
  flat : ∀ j, ¬ Reaches (under G A) j p → ∀ z v, C.cpt j z v = 1/3
  noc : ∀ j, ¬ Reaches (under G A) j p → ∀ i z v u,
    C.cpt i (Function.update z j u) v = C.cpt i z v

def initial (G : Graph (Fin n)) (A : Finset (Fin n)) (t y : Fin n) : Relay G A t y t where
  C := { cpt := fun _ _ _ => 1/3
         local_ := by intros; rfl
         pos := by intros; norm_num
         norm := by intros; norm_num }
  r := 1
  pos := one_pos
  base := by intro x; apply congrArg (fun f => marg f _ x); funext w; simp [Model.joint,flagLaw]
  moment := by
    intro x
    simp only [marg_eq_agree,mul_one,sum_mul]
    apply sum_congr rfl
    intro w hw
    rw [score,mem_agree.mp hw t (by simp)]
    simp [Model.joint,flagLaw]
  root := by intros; rfl
  flat := by intros; rfl
  noc := by intros; rfl

def hop (C : Carrier G) (e : p ∈ G q) : Carrier G where
  cpt i z v := if i = q then chan (z p) v else C.cpt i z v
  local_ := by
    intro i x z h
    by_cases a : i = q
    · subst i; simp [h p e]
    simp [a,C.local_ i x z h]
  pos := by intro i z v;split;exact chanPos _ _;exact C.pos _ _ _
  norm := by
    intro i z
    by_cases a : i = q
    · simp only [a,ite_true,chanNorm]
    simp only [ite_eq_right a,C.norm]

theorem jointHop (L : Relay G A t y p) (e : p ∈ G q)
    (back : ¬ Reaches (under G A) q p) (pq : p ≠ q)
    (x : Flags n) (u : Fin 3) :
    (hop L.C e).joint (Function.update x q u) =
      L.C.joint x * 3 * chan (x p) u := by
  rw [Model.joint,Model.joint,← prod_erase_mul _ _ (mem_univ q),← prod_erase_mul _
      (fun i => L.C.cpt i x (x i)) (mem_univ q)]
  have eq : (∏ i ∈ univ.erase q, (hop L.C e).cpt i (Function.update x q u)
      (Function.update x q u i)) = ∏ i ∈ univ.erase q, L.C.cpt i x (x i) := by
    apply prod_congr rfl
    intro i hi
    have h := (mem_erase.mp hi).1
    simp only [hop,ite_eq_right h,Function.update_of_ne h,L.noc q back]
  rw [eq,L.flat q back]
  simp only [hop,ite_true,Function.update_self,Function.update_of_ne pq]
  ring

theorem sumVar {S : Finset (Fin n)} (nq : q ∉ S) (f : Flags n → ℝ) (x : Flags n) :
    marg f S x = ∑ z ∈ agree (insert q S) x, ∑ u, f (Function.update z q u) := by
  have eq (u : Fin 3) :
      marg f (insert q S) (Function.update x q u) =
        ∑ z ∈ agree (insert q S) x, f (Function.update z q u) := by
    rw [marg_eq_agree]
    symm
    apply sum_nbij' (fun z => Function.update z q u) (fun z => Function.update z q (x q))
    · intro z hz
      apply mem_agree.mpr; intro i hi
      by_cases h : i = q
      · subst i; simp
      simp [Function.update_of_ne h,mem_agree.mp hz i hi]
    · intro z hz
      apply mem_agree.mpr; intro i hi
      by_cases h : i = q
      · subst i; simp
      simpa [Function.update_of_ne h] using mem_agree.mp hz i hi
    · intro z hz
      rw [Function.update_idem,← mem_agree.mp hz q (mem_insert_self _ _),Function.update_eq_self]
    · intro z hz
      have h := mem_agree.mp hz q (mem_insert_self _ _)
      rw [Function.update_self] at h
      rw [Function.update_idem,← h,Function.update_eq_self]
    · intros; rfl
  rw [← sum_marg_insert _ nq,sum_comm (s := agree _ _)]
  exact sum_congr rfl fun u _ => eq u

theorem invariant (L : Relay G A t y p) (back : ¬ Reaches (under G A) q p)
    (x : Flags n) (u : Fin 3) :
    L.C.joint (Function.update x q u) = L.C.joint x := by
  apply prod_congr rfl
  intro i _
  by_cases e : i = q
  · subst i; rw [L.flat q back,L.flat q back]
  rw [L.noc q back,Function.update_of_ne e]

theorem transmit (hg : Acyclic G) (path : Reaches (under G A) t p)
    (endp : Reaches (under G A) p y) (py : p ≠ y) :
    Nonempty (Relay G A t y p) := by
  have ha := acyclic_subgraph hg (Adj.sub_under G A)
  induction path with
  | refl => exact ⟨initial _ _ _ _⟩
  | @tail p q r e ih =>
    have back := mem_parent_no_reverse ha e
    have pq : p ≠ q := by rintro rfl;exact back .refl
    obtain ⟨L⟩ := ih (endp.head e) (by rintro rfl;exact back endp)
    have tq : t ≠ q := by rintro rfl;exact back r
    have qa : q ∉ A := by
      rcases endp.cases_head with h|⟨i,h,_⟩
      · exact (py h).elim
      exact (mem_sdiff.mp h).2
    have g := (mem_sdiff.mp e).1
    have nq : q ∉ {t} ∪ ({y} ∪ A) := by simp [tq.symm,py,qa]
    refine ⟨hop L.C g,L.r / 3,div_pos L.pos (by norm_num),?_,?_,?_,?_,?_⟩
    · intro x
      rw [← L.base,sumVar nq,sumVar nq L.C.joint]
      apply sum_congr rfl
      intro z _
      simp only [jointHop L g back pq,invariant L back,← mul_sum,chanNorm,sum_const,
        card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    · intro x
      rw [show marg (flagLaw n) ({t} ∪ ({y} ∪ A)) x * (L.r / 3) * sign (x t) =
        marg (score L.C p) ({t} ∪ ({y} ∪ A)) x / 3 by rw [L.moment];ring]
      rw [sumVar nq,sumVar nq (score L.C p),sum_div]
      apply sum_congr rfl
      intro z _
      simp only [score,jointHop L g back pq,invariant L back,Function.update_self,
        Function.update_of_ne pq,mul_assoc,← mul_sum,chanMoment,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      ring
    · intro z v; simp [hop,tq,L.root]
    · intro j h z v
      have ne : j ≠ q := by rintro rfl; exact h .refl
      have bn : ¬ Reaches (under G A) j p := fun s => h (s.tail e)
      simp [hop,ne,L.flat j bn]
    · intro j h i z v u
      have ne : p ≠ j := by rintro rfl;exact h (.single e)
      have bn : ¬ Reaches (under G A) j p := fun s => h (s.tail e)
      simp only [hop,L.noc j bn,Function.update_of_ne ne]
end
end Tag

/- Perturb just the outcome table using the signal. The perturbation moves
mass between two outcome values and vanishes on a designated marker.
The two signs and the zero signal yield the three treatment copies. -/
open IdTheory Finset SetTools
set_option maxHeartbeats 1600000
namespace Tag
noncomputable section
open Adj (agree mem_agree marg_eq_agree zipVal)
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} (M : Model G (fun i => Fin (card i)))

namespace Wide
variable (C : Carrier G)

def rest (y : Fin n) (z : Vec card) : ℝ := ∏ i ∈ univ.erase y, M.cpt i z (z i)
def std (i : Fin n) (x : Vec (tagged card)) (u : Fin (tagged card i)) : ℝ :=
  M.cpt i (core x) ((zipVal _ 3).symm u).1 * C.cpt i (tag x) ((zipVal _ 3).symm u).2
def alter (t y : Fin n) (a b : Fin (card y)) (d : ℝ)
    (x : Vec (tagged card)) (u : Fin (tagged card y)) :=
  let z := (zipVal (card y) 3).symm u
  (M.cpt y (core x) z.1 + d * sign (tag x t) * mark z.2 * diff a b z.1) * C.cpt y (tag x) z.2

variable {d : ℝ}
def shifted (ty : t ∈ G y) (a b : Fin (card y)) (pd : 0 < d)
    (bd : ∀ z v, d < M.cpt y z v) : Model G (fun i => Fin (tagged card i)) where
  cpt := Function.update (std M C) y (alter M C t y a b d)
  local_ := by
    intro i x z h
    have e := M.local_ i (core x) (core z) (by intro j hj; simp [core,h j hj])
    have f := C.local_ i (tag x) (tag z) (by intro j hj; simp [tag,h j hj])
    by_cases r : i = y
    · subst i
      funext v; simp only [Function.update_self,alter,e,f,tag,h t ty]
    rw [Function.update_of_ne r]
    funext v; simp only [std,e,f]
  pos := by
    intro i x v
    by_cases r : i = y
    · subst i
      rw [Function.update_self]
      unfold alter
      dsimp only
      apply mul_pos _ (C.pos _ _ _)
      have h := bd (core x) ((zipVal (card y) 3).symm v).1
      have h1 : |sign (tag x t)| ≤ 1 := by unfold sign; split_ifs <;> norm_num
      have h2 : |mark ((zipVal (card y) 3).symm v).2| ≤ 1 := by unfold mark; split_ifs <;> norm_num
      have h3 : |diff a b ((zipVal (card y) 3).symm v).1| ≤ 1 := by unfold diff; split_ifs <;> norm_num
      have q : |d * sign (tag x t) * mark ((zipVal (card y) 3).symm v).2 *
          diff a b ((zipVal (card y) 3).symm v).1| ≤ d := by
        rw [abs_mul,abs_mul,abs_mul,abs_of_pos pd]
        exact (mul_le_of_le_one_right (by positivity) h3).trans
          ((mul_le_of_le_one_right (by positivity) h2).trans (mul_le_of_le_one_right pd.le h1))
      linarith [(abs_le.mp q).1]
    rw [Function.update_of_ne r]
    exact mul_pos (M.pos _ _ _) (C.pos _ _ _)
  norm := by
    intro i x
    by_cases r : i = y
    · subst i
      rw [Function.update_self,← Equiv.sum_comp (zipVal (card y) 3)]
      simp only [Fintype.sum_prod_type,alter,Equiv.symm_apply_apply]
      rw [sum_comm]
      simp only [← sum_mul,sum_add_distrib,← mul_sum,M.norm,sumDiff,mul_zero,add_zero]
      simp [C.norm]
    rw [Function.update_of_ne r,← Equiv.sum_comp (zipVal (card i) 3)]
    simp only [Fintype.sum_prod_type,std,Equiv.symm_apply_apply]
    rw [sum_comm]
    simp only [← sum_mul,M.norm]
    simp [C.norm]

def changeY (y : Fin n) (a b : Fin (card y)) (z : Vec card) := rest M y z * diff a b (z y)
def changeTag (t y : Fin n) (z : Flags n) := C.joint z * sign (z t) * mark (z y)

variable (ty : t ∈ G y) (a b : Fin (card y)) (pd : 0 < d)
    (bd : ∀ z v, d < M.cpt y z v)

theorem shiftedJoint (w : Vec (tagged card)) :
    (shifted M C ty a b pd bd).joint w = M.joint (core w) * C.joint (tag w) +
      d * (changeY M y a b (core w) * changeTag C t y (tag w)) := by
  have u : (∏ i ∈ univ.erase y, (shifted M C ty a b pd bd).cpt i w (w i)) =
      rest M y (core w) * (∏ i ∈ (univ : Finset (Fin n)).erase y, C.cpt i (tag w) (tag w i)) := by
    rw [rest,← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    simp only [shifted,Function.update_of_ne (mem_erase.mp hi).1,std,core,tag]
  have v : C.joint (tag w) = (∏ i ∈ (univ : Finset (Fin n)).erase y, C.cpt i (tag w) (tag w i)) *
      C.cpt y (tag w) (tag w y) := (prod_erase_mul _ _ (mem_univ y)).symm
  have eq : M.joint (core w) = rest M y (core w) * M.cpt y (core w) (core w y) :=
    (prod_erase_mul _ _ (mem_univ y)).symm
  rw [Model.joint,← prod_erase_mul _ _ (mem_univ y),u,eq,changeY,changeTag,v]
  have l : (shifted M C ty a b pd bd).cpt y w (w y) =
      (M.cpt y (core w) (core w y) + d * sign (tag w t) * mark (tag w y) * diff a b (core w y)) * C.cpt y (tag w) (tag w y) := by
    simp only [shifted,Function.update_self,alter,core,tag]
  rw [l]
  ring

theorem shiftedMarg (S : Finset (Fin n)) (w : Vec (tagged card)) :
    marg (shifted M C ty a b pd bd).joint S w =
      marg M.joint S (core w) * marg (C.joint) S (tag w) +
      d * (marg (changeY M y a b) S (core w) * marg (changeTag C t y) S (tag w)) := by
  rw [← zipSum,← zipSum]
  simp only [marg,shiftedJoint,sum_add_distrib,mul_sum]

end Wide
end
end Tag

open IdTheory Finset SetTools
set_option maxHeartbeats 1600000
namespace Tag
noncomputable section
open Adj (agree mem_agree marg_eq_agree zipVal)
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} (M : Model G (fun i => Fin (card i)))

namespace Wide
variable {A B : Finset (Fin n)} {p : Fin n} (L : Relay G A t y p)
  {d : ℝ} (py : p ∈ G y) (a b : Fin (card y)) (pd : 0 < d)
  (bd : ∀ z v, d < M.cpt y z v)

theorem tagDrop (ne : t ≠ y) (ta : t ∉ A) (x : Flags n) :
    marg L.C.joint ({y} ∪ A) x = marg (flagLaw n) ({y} ∪ A) x ∧
    marg (changeTag L.C p y) ({y} ∪ A) x = 0 := by
  have nt : t ∉ {y} ∪ A := by simp [ne,ta]
  have r (z) : marg (changeTag L.C p y) (insert t ({y} ∪ A)) z =
      marg (flagLaw n) ({t} ∪ ({y} ∪ A)) z * L.r * sign (z t) * mark (z y) := by
    rw [← L.moment,singleton_union,marg_eq_agree,marg_eq_agree,sum_mul]
    apply sum_congr rfl
    intro w hw
    rw [changeTag,score,mem_agree.mp hw y (by simp)]
  constructor
  · rw [← sum_marg_insert _ nt,← sum_marg_insert (flagLaw n) nt]
    apply sum_congr rfl
    intro u _
    simpa only [singleton_union] using L.base (Function.update x t u)
  rw [← sum_marg_insert _ nt,Fin.sum_univ_three,r,r,r]
  simp only [Function.update_self,Function.update_of_ne ne.symm,sameMargin _ _ x]
  norm_num [sign]

theorem trCond (ne : t ≠ y) (ta : t ∉ A) (x : Vec (tagged card)) :
    P (shifted M L.C py a b pd bd) {t} ({y} ∪ A) x =
      (P M {t} ({y} ∪ A) (core x) +
        d * L.r * sign (tag x t) * mark (tag x y) *
        (marg (changeY M y a b) ({t} ∪ ({y} ∪ A)) (core x) /
          marg M.joint ({y} ∪ A) (core x))) * (1/3) := by
  have nt : t ∉ {y} ∪ A := by simp [ne,ta]
  have h : marg (changeTag L.C p y) ({t} ∪ ({y} ∪ A)) (tag x) =
      marg (flagLaw n) ({t} ∪ ({y} ∪ A)) (tag x) * L.r * sign (tag x t) * mark (tag x y) := by
    rw [← L.moment,marg_eq_agree,marg_eq_agree,sum_mul]
    apply sum_congr rfl
    intro z hz
    rw [changeTag,score,mem_agree.mp hz y (by simp)]
  rw [← flagCond nt (tag x)]
  simp only [P,cond]
  rw [shiftedMarg,shiftedMarg,L.base,h,(tagDrop L ne ta _).1,(tagDrop L ne ta _).2]
  simp only [div_eq_mul_inv]
  ring

theorem effAsMarg {m : Fin n → ℕ} (N : Model G (fun i => Fin (m i))) (x : Vec m) :
    N.effect t y x =
    marg (fun w => N.joint w / N.cpt t w (w t)) ({t} ∪ {y}) x := by
  have pr (w) : N.joint w / N.cpt t w (w t) =
      ∏ i ∈ univ \ {t}, N.cpt i w (w i) := by
    rw [Model.joint,← prod_erase_mul _ _ (mem_univ t),mul_div_cancel_right₀ _ (N.pos _ _ _).ne',erase_eq]
  simp only [Model.effect,marg_eq_agree,Model.doJoint,pr,mem_singleton,forall_eq,← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext; simp [mem_agree,and_comm]

theorem effTag (ne : t ≠ y) (ta : t ∉ A) (ya : y ∉ A) (x : Vec (tagged card)) (h : tag x y = 0) :
    (shifted M L.C py a b pd bd).effect t y x = M.effect t y (core x) *
      (marg (flagLaw n) ({t} ∪ {y}) (tag x) / (1/3)) := by
  let N := shifted M L.C py a b pd bd
  have m : marg L.C.joint ({t} ∪ {y}) (tag x) = marg (flagLaw n) ({t} ∪ {y}) (tag x) := by
    have dj : Disjoint A ({t} ∪ {y}) := by simp [ta,ya]
    rw [← sum_marg_set _ dj,← sum_marg_set (flagLaw n) dj]
    apply sum_congr rfl
    intro z _
    rw [union_comm,union_assoc,L.base]
  rw [effAsMarg,effAsMarg,← m]
  have d' : marg L.C.joint ({t} ∪ {y}) (tag x) / (1/3) =
      marg (fun z => L.C.joint z / (1/3)) ({t} ∪ {y}) (tag x) := by rw [marg,marg,sum_div]
  rw [d',← zipSum,marg_eq_agree,marg_eq_agree]
  apply sum_congr rfl
  intro w hw
  have u : N.cpt t w (w t) = M.cpt t (core w) (core w t) * (1/3) := by
    simp only [N,shifted,Function.update_of_ne ne,std,L.root,core]
  rw [u,shiftedJoint,changeTag,show tag w y = 0 by
    unfold tag;rw [mem_agree.mp hw y (by simp)];exact h]
  simp only [mark,ite_true,mul_zero,add_zero,div_mul_div_comm]
end Wide
end
end Tag

open IdTheory Finset SetTools
set_option maxHeartbeats 1600000
namespace Tag
noncomputable section
open Adj (agree mem_agree marg_eq_agree zipVal)
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} (M : Model G (fun i => Fin (card i)))

namespace Wide
noncomputable section

set_option maxHeartbeats 2000000

-- Right-hand limits at zero, in the elementary epsilon-delta form.
def Lim (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → |f t - x| < e

namespace Lim
variable {f g : ℝ → ℝ} {x y : ℝ}

theorem const (x : ℝ) : Lim (fun _ => x) x :=
  fun _ he => ⟨1,one_pos,fun _ _ _ => by simpa⟩

theorem var : Lim (fun t => t) 0 :=
  fun e he => ⟨e, he, fun _ ht h => by simpa [abs_of_pos ht]⟩

theorem add (a : Lim f x) (b : Lim g y) : Lim (fun t => f t + g t) (x+y) := by
  intro e he
  obtain ⟨d, hd, h⟩ := a (e/2) (half_pos he)
  obtain ⟨c, hc, k⟩ := b (e/2) (half_pos he)
  refine ⟨min d c, lt_min hd hc, fun t ht ht' => ?_⟩
  rw [show f t + g t - (x+y) = (f t - x) + (g t - y) by ring]
  exact (abs_add_le _ _).trans_lt ((add_lt_add (h t ht (lt_min_iff.mp ht').1)
    (k t ht (lt_min_iff.mp ht').2)).trans_eq (add_halves e))

theorem mul (a : Lim f x) (b : Lim g y) : Lim (fun t => f t * g t) (x*y) := by
  intro e he
  have hx : 0 < |x| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  have hy : 0 < |y| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  obtain ⟨d,hd,h⟩ := a (min 1 (e/2/(|y| + 1))) (lt_min one_pos (div_pos (half_pos he) hy))
  obtain ⟨c,hc,k⟩ := b (e/2/(|x|+1)) (div_pos (half_pos he) hx)
  refine ⟨min d c, lt_min hd hc, fun t ht ht' => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (h t ht (lt_min_iff.mp ht').1)
  have k1 := (lt_div_iff₀ hx).mp (k t ht (lt_min_iff.mp ht').2)
  have h3 := (lt_div_iff₀ hy).mp h2
  have h4 : |f t| ≤ |x| + 1 := by
    have l := abs_add_le x (f t - x)
    rw [add_sub_cancel] at l
    exact l.trans (by gcongr)
  rw [show f t * g t - x*y = (g t - y)*f t + (f t-x)*y by ring]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_mul]
  have j1 := (mul_le_mul_of_nonneg_left h4 (abs_nonneg (g t - y))).trans_lt k1
  have j2 := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (zero_le_one' ℝ) : |y| ≤ |y|+1)
    (abs_nonneg (f t - x))).trans_lt h3
  exact (add_lt_add j1 j2).trans_eq (add_halves e)

theorem inv (a : Lim f x) (hx : 0 < x) : Lim (fun t => (f t)⁻¹) x⁻¹ := by
  intro e he
  obtain ⟨d,hd,h⟩ := a (min (x/2) (e*(x*(x/2)))) (lt_min (half_pos hx)
    (mul_pos he (mul_pos hx (half_pos hx))))
  refine ⟨d, hd, fun t ht ht' => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (h t ht ht')
  have h3 : x/2 < f t := by linarith [(abs_lt.mp h1).1]
  have h4 := (half_pos hx).trans h3
  dsimp only
  rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ h4.ne' hx.ne',
    one_mul, mul_one, abs_div, abs_sub_comm, abs_of_pos (mul_pos h4 hx),
    div_lt_iff₀ (mul_pos h4 hx), mul_comm (f t)]
  exact h2.trans (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h3 hx) he)

theorem div (a : Lim f x) (b : Lim g y) (hy : 0 < y) :
    Lim (fun t => f t / g t) (x/y) := by
  simp only [div_eq_mul_inv]
  exact a.mul (b.inv hy)

theorem sum {I : Type} (s : Finset I) {a : ℝ → I → ℝ} {b : I → ℝ}
    (h : ∀ i, Lim (fun t => a t i) (b i)) :
    Lim (fun t => ∑ i ∈ s, a t i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem prod {I : Type} (s : Finset I) {a : ℝ → I → ℝ} {b : I → ℝ}
    (h : ∀ i, Lim (fun t => a t i) (b i)) :
    Lim (fun t => ∏ i ∈ s, a t i) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | @insert i s hi ih => simp only [prod_insert hi]; exact (h i).mul ih

theorem eq (a : Lim f x) (b : Lim g y) (h : ∀ t, 0 < t → t < 1 → f t = g t) : x = y := by
  by_contra hn
  let e := |x-y|
  have he : 0 < e := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨d,hd,h1⟩ := a (e/2) (half_pos he)
  obtain ⟨c,hc,h2⟩ := b (e/2) (half_pos he)
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min (lt_min hd hc) (zero_lt_one' ℝ))
  simp only [lt_min_iff] at ht'
  have u := h1 t ht ht'.1.1
  rw [h t ht ht'.2, abs_sub_comm] at u
  have v := (add_lt_add u (h2 t ht ht'.1.2)).trans_eq (add_halves e)
  exact (abs_add_le (x-g t) (g t-y) |>.trans_lt v).ne (by unfold e; ring_nf)

end Lim

end
variable {A B : Finset (Fin n)} {p : Fin n} (L : Relay G A t y p)
  {d : ℝ} (py : p ∈ G y) (a b : Fin (card y)) (pd : 0 < d)
  (bd : ∀ z v, d < M.cpt y z v)

def massD (p y : Fin n) (C : Carrier G) (a b : Fin (card y)) (d : ℝ) (S : Finset (Fin n))
    (x : Vec (tagged card)) :=
  marg M.joint S (core x) * marg C.joint S (tag x) +
    d * (marg (changeY M y a b) S (core x) * marg (changeTag C p y) S (tag x))

def kerD (p y : Fin n) (C : Carrier G) (A B : Finset (Fin n)) (a b : Fin (card y)) (d : ℝ)
    (x : Vec (tagged card)) :=
  ∑ z ∈ off B x, (massD M p y C a b d B z / massD M p y C a b d ∅ z) *
    (massD M p y C a b d ({y} ∪ (A ∪ B)) z / massD M p y C a b d (A ∪ B) z)

theorem asKer (x : Vec (tagged card)) :
    kernel (shifted M L.C py a b pd bd) {y} A B x = kerD M p y L.C A B a b d x := by
  simp only [kernel,av,total,Pi.mul_apply,P,cond,shiftedMarg,union_empty,kerD,massD]

theorem kerLimit (d : ℝ) (x : Vec (tagged card)) :
    Lim (fun u => kerD M p y L.C A B a b (u*d) x) (kerD M p y L.C A B a b 0 x) := by
  have r (S z) : Lim (fun u => massD M p y L.C a b (u*d) S z) (massD M p y L.C a b 0 S z) := by
    unfold massD
    rw [← zero_mul d]
    exact (Lim.const _).add ((Lim.var.mul (Lim.const _)).mul (Lim.const _))
  have g (S z) : 0 < massD M p y L.C a b 0 S z := by
    rw [massD,zero_mul,add_zero];exact mul_pos (joint_pos M _ _) (joint_pos L.C _ _)
  apply Lim.sum
  intro i
  exact ((r _ _).div (r _ _) (g _ _)).mul ((r _ _).div (r _ _) (g _ _))

theorem margSame {f : Flags n → ℝ} (i : Fin n) (x : Flags n) (v : Fin 3)
    (e : ∀ z u, f (Function.update z i u) = f z) (S : Finset (Fin n)) :
    marg f (insert i S) (Function.update x i v) = marg f (insert i S) x := by
  rw [marg_eq_agree,marg_eq_agree]
  apply sum_nbij' (fun z => Function.update z i (x i)) (fun z => Function.update z i v)
  · intro z hz
    apply mem_agree.mpr; intro j hj
    by_cases h : j = i
    · subst j; simp
    simpa [Function.update_of_ne h] using mem_agree.mp hz j hj
  · intro z hz
    apply mem_agree.mpr; intro j hj
    by_cases h : j = i
    · subst j; simp
    simp [Function.update_of_ne h,mem_agree.mp hz j hj]
  · intro z hz
    have h := mem_agree.mp hz i (mem_insert_self _ _)
    rw [Function.update_self] at h
    rw [Function.update_idem,← h,Function.update_eq_self]
  · intro z hz
    rw [Function.update_idem,← mem_agree.mp hz i (mem_insert_self _ _),Function.update_eq_self]
  · intro z _; exact (e _ _).symm

theorem kerBase (back : ¬ Reaches (under G A) y p) (ya : y ∉ A) (yb : y ∉ B)
    (x : Vec (tagged card)) :
    kerD M p y L.C A B a b 0 x = kernel M {y} A B (core x) * (1/3) := by
  have ns : ∑ v ∈ off B (tag x), cond L.C.joint B ∅ v = 1 :=
    normalized L.C (disjoint_empty_right B) _
  have h (z : Flags n) : cond L.C.joint {y} (A ∪ B) z = 1/3 := by
    have m := sum_marg_insert L.C.joint (show y ∉ A ∪ B by simp [ya,yb]) z
    rw [Fin.sum_univ_three] at m
    simp only [margSame y z _ (invariant L back)] at m
    rw [cond,singleton_union,div_eq_iff (massPos L.C _ _)]
    linarith
  have eq : (1/3 : ℝ) = ∑ v ∈ off B (tag x), cond L.C.joint B ∅ v * (1/3) := by
    rw [← sum_mul,ns,one_mul]
  rw [eq]
  unfold kernel av total
  simp only [Pi.mul_apply]
  rw [← splitOff]
  unfold kerD
  apply sum_congr rfl
  intro z _
  rw [← h (tag z)]
  simp only [massD,P,cond,union_empty,zero_mul,add_zero,div_eq_mul_inv]
  ring

end Wide
end
end Tag

/- The average over B can itself vary with the perturbation size because
the path may pass through B. Compare treatment copies in the same model
first, then take the limit as the perturbation goes to zero. -/
open IdTheory Finset SetTools
set_option maxHeartbeats 1600000
namespace Tag
noncomputable section
open Adj (agree mem_agree marg_eq_agree zipVal)
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} (M : Model G (fun i => Fin (card i)))

namespace Wide
variable {A B : Finset (Fin n)} {p : Fin n} (L : Relay G A t y p)
  {d : ℝ} (py : p ∈ G y) (a b : Fin (card y)) (pd : 0 < d)
  (bd : ∀ z v, d < M.cpt y z v)
  {R : Fin 4 → Finset (Fin n)}

def move (t : Fin n) (i : Fin 3) (z : Vec (tagged card)) :=
  Function.update z t (zipVal (card t) 3 (core z t,i))

theorem movePack (t : Fin n) (i : Fin 3) (z : Vec (tagged card)) :
    move t i z = pack (core z) (Function.update (tag z) t i) := by
  rw [move,packUpdate,Function.update_eq_self]

def changeRatio (t y : Fin n) (A : Finset (Fin n)) (a b : Fin (card y)) (z : Vec card) :=
  marg (changeY M y a b) ({t} ∪ ({y} ∪ A)) z / marg M.joint ({y} ∪ A) z

def rate (t y : Fin n) (A : Finset (Fin n)) (a b : Fin (card y)) (z : Vec (tagged card)) :=
  mark (tag z y) * changeRatio M t y A a b (core z)

theorem moveWt (ne : t ≠ y) (ta : t ∉ A) (tb : t ∉ B) (z : Vec (tagged card)) (i : Fin 3) :
    wt (shifted M L.C py a b pd bd) t y A B (move t i z) =
      (P M {t} ({y} ∪ A) (core z) + d * L.r * sign i * rate M t y A a b z) * (1/3) *
        kerD M p y L.C A B a b d z := by
  let N := shifted M L.C py a b pd bd
  have q : Free {t} (kernel N {y} A B) :=
    av_free N (by simp [tb]) (Pfree N (by simp [ne,ta,tb]))
  have e := q z (move t i z) (by
    simp only [off,mem_filter,mem_univ,true_and,mem_singleton,move]
    intro j hj;exact Function.update_of_ne hj _ _)
  rw [wt,Pi.mul_apply,e,asKer M L py a b pd bd,trCond _ _ _ _ _ _ _ ne ta,
    movePack,cp,tp,Function.update_self,Function.update_of_ne ne.symm,rate,changeRatio]
  ring

def vel (p t y : Fin n) (C : Carrier G) (A B : Finset (Fin n)) (a b : Fin (card y))
    (d : ℝ) (z : Vec (tagged card)) :=
  total {y} (fun w => rate M t y A a b w * kerD M p y C A B a b d w) z

theorem moveDen (ne : t ≠ y) (ta : t ∉ A) (tb : t ∉ B) (z : Vec (tagged card)) (i : Fin 3) :
    denom (shifted M L.C py a b pd bd) t y A B (move t i z) =
      denom (shifted M L.C py a b pd bd) t y A B (move t 0 z) +
      d * L.r * sign i * (1/3) * vel M p t y L.C A B a b d z := by
  have comm (v : Fin (tagged card y)) (j : Fin 3) :
      Function.update (move t j z) y v = move t j (Function.update z y v) := by
    unfold move
    rw [Function.update_comm ne]
    simp [core,Function.update_of_ne ne]
  simp only [denom,vel,totalY,comm,moveWt M L py a b pd bd ne ta tb]
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rw [show sign 0 = 0 by simp [sign]]
  ring

theorem velZero (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (L : Relay G (R 2) t y p) (x : Vec card)
    (py : p ∈ G y) (a b : Fin (card y)) (pd : 0 < d)
    (bd : ∀ z v, d < M.cpt y z v) :
    vel M p t y L.C (R 2) (R 3) a b d (pack x (fun _ => 0)) = 0 := by
  obtain ⟨ne,ta,tb,ya,yb,_⟩ := Adj.apart hr
  let N := shifted M L.C py a b pd bd
  let A := R 2
  let B := R 3
  let z := pack x (fun _ => 0)
  let u (i : Fin 3) := zipVal (card t) 3 (x t,i)
  have h1 : tag z y = 0 := by simp [z,tp]
  have marks (w) (hw : w ∈ off A z) : core w t = x t ∧ tag w t = 0 ∧ tag w y = 0 := by
    simp only [off,mem_filter,mem_univ,true_and] at hw
    simp [tag,core,hw t ta,hw y ya,z,pack]
  have rr (w) (hw : w ∈ off A z) (i : Fin 3) : Function.update w t (u i) = move t i w := by
    rw [move,(marks w hw).1]
  have zr (w) (hw : w ∈ off A z) : move t 0 w = w := by
    rw [movePack,← (marks w hw).2.1,Function.update_eq_self,pc]
  have e (i : Fin 3) : N.effect t y (Function.update z t (u i)) = N.effect t y z := by
    rw [rr z (selfOff _ _),movePack,effTag M L py a b pd bd ne ta ya _
      (by rw [tp,Function.update_of_ne ne.symm,h1]),effTag M L py a b pd bd ne ta ya z h1,
      cp,sameMargin _ _ (tag z)]
  have fix (w) (hw : w ∈ off A z) (i : Fin 3) :
      wt N t y A B (Function.update w t (u i)) = wt N t y A B w := by
    rw [rr w hw,moveWt M L py a b pd bd ne ta tb]
    conv => rhs; rw [← zr w hw,moveWt M L py a b pd bd ne ta tb]
    simp [rate,(marks w hw).2.2,mark]
  have mid (w) (hw : w ∈ off A z) :
      denom N t y A B (Function.update w t (u 1)) + denom N t y A B (Function.update w t (u 2)) =
        denom N t y A B w + denom N t y A B w := by
    rw [rr w hw,rr w hw,moveDen M L py a b pd bd ne ta tb w 1,
      moveDen M L py a b pd bd ne ta tb w 2,zr w hw]
    norm_num [sign];ring
  have s : denom N t y A B (Function.update z t (u 1)) =
      denom N t y A B (Function.update z t (u 2)) :=
    threeSlices N hr hv z (u 1) (u 2) (e 1) (e 2)
      (fun w hw => ⟨fix w hw 1,fix w hw 2⟩) mid
  rw [rr z (selfOff _ _),rr z (selfOff _ _),moveDen M L py a b pd bd ne ta tb z 1,
    moveDen M L py a b pd bd ne ta tb z 2] at s
  norm_num [sign] at s
  exact (mul_eq_zero.mp (show d * L.r * vel M p t y L.C A B a b d z = 0 by
    linarith)).resolve_left (mul_pos pd L.pos).ne'
end Wide
end
end Tag

/- The resulting identity says that the product of Q(y | a) with
the ratio P(t,a | do y) / P(t,y,a) is constant in y. Here rest omits
the table for Y. When Y has no descendants in A, the numerator of the
ratio is constant in y, so normalization gives Q(y | a) = P(y | a). -/
open IdTheory Finset SetTools
set_option maxHeartbeats 1600000
namespace Tag
noncomputable section
open Adj (agree mem_agree marg_eq_agree zipVal)
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} (M : Model G (fun i => Fin (card i)))

namespace Wide
variable {A B : Finset (Fin n)} {p : Fin n} (L : Relay G A t y p)
  {d : ℝ} (py : p ∈ G y) (a b : Fin (card y)) (pd : 0 < d)
  (bd : ∀ z v, d < M.cpt y z v)
  {R : Fin 4 → Finset (Fin n)}

theorem byLimit (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (L : Relay G (R 2) t y p) (x : Vec card)
    (py : p ∈ G y) (a b : Fin (card y)) :
    vel M p t y L.C (R 2) (R 3) a b 0 (pack x (fun _ => 0)) = 0 := by
  let I := (univ : Finset (Vec card × Fin (card y)))
  let f (q : Vec card × Fin (card y)) := M.cpt y q.1 q.2
  obtain ⟨q,_,l⟩ := exists_min_image I f ⟨(x,x y),mem_univ _⟩
  have pp : 0 < f q := M.pos _ _ _
  let z := pack x (fun _ => 0)
  have r : Lim (fun u => vel M p t y L.C (R 2) (R 3) a b (u*f q) z)
      (vel M p t y L.C (R 2) (R 3) a b 0 z) := by
    apply Lim.sum
    intro i;exact (Lim.const _).mul (kerLimit M L a b (f q) i)
  apply r.eq (Lim.const _)
  intro u pu hu
  exact velZero M hr hv L x py a b (mul_pos pu pp) fun w v =>
    (mul_lt_of_lt_one_left pp hu).trans_le (l _ (mem_univ (w,v)))

theorem pathZero (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (path : Reaches (under G (R 2)) t y)
    (x : Vec card) (a b : Fin (card y)) :
    total {y} (Tag.slope M t y (R 2) (R 3) a b) x = 0 := by
  obtain ⟨ne,ta,tb,ya,yb,_⟩ := Adj.apart hr
  rcases path.cases_tail with h|⟨p,r,e⟩
  · exact (ne h.symm).elim
  have back := mem_parent_no_reverse (acyclic_subgraph hg (Adj.sub_under G _)) e
  have py : p ≠ y := by rintro rfl; exact back .refl
  obtain ⟨L⟩ := transmit hg r (.single e) py
  have h := byLimit M hr hv L x (mem_sdiff.mp e).1 a b
  have eq : vel M p t y L.C (R 2) (R 3) a b 0 (pack x (fun _ => 0)) =
      (2/3) * total {y} (Tag.slope M t y (R 2) (R 3) a b) x := by
    simp only [vel,totalY]
    rw [← Equiv.sum_comp (zipVal (card y) 3),Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl
    intro v _
    rw [Fin.sum_univ_three]
    simp only [kerBase M L a b back ya yb,rate,packUpdate,cp,tp,Function.update_self,
      changeRatio,Tag.slope]
    change _ = (2/3) * (marg (changeY M y a b) _ (Function.update x y v) / _ * _)
    norm_num [mark]
    ring
  rw [eq] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

end Wide
def pathRatio (t y : Fin n) (A B : Finset (Fin n)) (x : Vec card) :=
  marg (rest M y) ({t} ∪ ({y} ∪ A)) x / marg M.joint ({y} ∪ A) x * kernel M {y} A B x

theorem pathRatioFixed (hg : Acyclic G) (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (te : Reaches (under G (R 2)) t y) (x : Vec card) (a : Fin (card y)) :
    pathRatio M t y (R 2) (R 3) (Function.update x y a) = pathRatio M t y (R 2) (R 3) x := by
  have h := Wide.pathZero M hg hr hv te x a (x y)
  let f := pathRatio M t y (R 2) (R 3)
  have r (z : Vec card) : slope M t y (R 2) (R 3) a (x y) z =
      f z * diff a (x y) (z y) := by
    let U := {t} ∪ ({y} ∪ R 2)
    have e : marg (changeY M y a (x y)) U z = marg (rest M y) U z * diff a (x y) (z y) := by
      rw [marg_eq_agree,marg_eq_agree,sum_mul]
      apply sum_congr rfl
      intro w hw;rw [changeY,mem_agree.mp hw y (by simp [U])]
    unfold slope f pathRatio
    rw [e];ring
  rw [totalY] at h
  simp only [r,Function.update_self,diff,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,ite_true,Function.update_eq_self] at h
  exact sub_eq_zero.mp h

theorem exactPath (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (te : Reaches (under G (R 2)) t y) (na : y ∉ ancestors G (R 2)) :
    ExactKernel G y (R 2) (R 3) := by
  intro card N
  funext x
  let A := R 2
  let B := R 3
  obtain ⟨ne,ta,tb,ya,yb,_⟩ := Adj.apart hr
  have nt : y ∉ ancestors G ({t} ∪ A) := by
    intro h
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp h
    rcases mem_union.mp hv with r|r
    · rw [mem_singleton.mp r] at p
      exact reaches_asymm_of_ne hg (reaches_sub (Adj.sub_under G _) te) ne.symm p
    exact na (anc_iff_reaches.mpr ⟨v,r,p⟩)
  let f (z) := kernel N {y} A B z / marg N.joint ({y} ∪ A) z
  have step (v : Fin (card y)) : f (Function.update x y v) = f x := by
    have q := pathRatioFixed N hg hr hv te x v
    have e (z) : pathRatio N t y A B z = marg N.joint ({t} ∪ A) z * f z := by
      unfold pathRatio f
      rw [union_left_comm,restFixed N hg nt]
      ring
    rw [e,e,marg_congr _ ({t} ∪ A) (z' := x) (by
      intro i hi;exact Function.update_of_ne (ne_of_mem_of_not_mem hi (by simp [ne.symm,ya,A])) _ _)] at q
    exact mul_left_cancel₀ (massPos N _ x) q
  have u : total {y} (kernel N {y} A B) x = 1 := by rw [kernel_total N (by simp [ya,A]) (by simp [yb,B])]; rfl
  have m := sum_marg_insert N.joint ya x
  rw [totalY] at u
  have l : f x * marg N.joint A x = 1 := by
    rw [← m,mul_sum,← u]
    apply sum_congr rfl
    intro v _
    rw [← step v,← singleton_union]
    exact div_mul_cancel₀ _ (massPos N _ _)
  change kernel N {y} A B x = cond N.joint {y} A x
  rw [cond,eq_div_iff (massPos N _ _)]
  unfold f at l
  rw [div_mul_eq_mul_div,div_eq_iff (massPos N _ _),one_mul] at l
  exact l

end
end Tag

/- With incoming arrows at Y deleted the identity gives Q(y | a) = P(y).
Use the rare-entry obstruction and intersection to separate Y from A
given B in this graph. -/
open IdTheory Finset SetTools
set_option maxHeartbeats 1400000
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y a b : Fin n} {A B : Finset (Fin n)} {card : Fin n → ℕ}
    (M : Model G (fun i => Fin (card i)))
theorem deleteIn (G : Graph (Fin n)) (y : Fin n) : (bar G {y}).Sub G := by
  intro i
  unfold bar;split
  · exact empty_subset _
  exact Subset.rfl

theorem sepRoot (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    DSep (bar G {y}) {t} {y} (R 2) := by
  have s := deleteIn G y
  apply separated (acyclic_subgraph hg s) hr (fun c => (hv c).anti s)
  intro p
  rcases p.cases_tail with e|⟨j,_,e⟩
  · exact (Adj.apart hr).1 e.symm
  simp [under,bar] at e

theorem rootFactor (root : G y = ∅) (hi : y ∈ A) (x : Tag.Vec card) :
    marg M.joint A x = marg (Tag.rest M y) A x * M.cpt y x (x y) := by
  rw [Adj.marg_eq_agree,Adj.marg_eq_agree,sum_mul]
  apply sum_congr rfl
  intro z hz
  have u : M.cpt y z = M.cpt y x := M.local_ y z x (by simp [root])
  rw [Model.joint,← prod_erase_mul _ _ (mem_univ y),u,Adj.mem_agree.mp hz y hi];rfl

theorem rootMass (hg : Acyclic G) (root : G y = ∅) (x : Tag.Vec card) :
    P M {y} ∅ x = M.cpt y x (x y) := by
  have ny : y ∉ ancestors G ∅ := by simp
  rw [P,cond,rootFactor M root (by simp),Tag.restFixed M hg ny,totalMass M hg,one_mul,div_one]

theorem normalizedRatio (ya : y ∉ A) (yb : y ∉ B) (x : Tag.Vec card)
    (h : ∀ u : Fin (card y),
      kernel M {y} A B (Function.update x y u) / P M {y} ∅ (Function.update x y u) =
      kernel M {y} A B x / P M {y} ∅ x) :
    kernel M {y} A B x = P M {y} ∅ x := by
  let c := kernel M {y} A B x / P M {y} ∅ x
  have e : c * total {y} (P M {y} ∅) x = total {y} (kernel M {y} A B) x := by
    rw [Tag.totalY,Tag.totalY,mul_sum]
    apply sum_congr rfl
    intro u _
    unfold c;rw [← h u,div_mul_cancel₀ _ (Ppos M _ _ _).ne']
  rw [total_P M (disjoint_empty_right _),kernel_total M (by simp [ya]) (by simp [yb]),
    Pi.one_apply,mul_one] at e
  exact (div_eq_one_iff_eq (Ppos M _ _ _).ne').mp e

theorem rootRestricts (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (path : Reaches (under G (R 2)) t y) :
    Restricts (bar G {y}) y (R 2) (R 3) ∅ := by
  intro card N
  funext x
  obtain ⟨ne,ta,tb,ya,yb,_⟩ := Adj.apart hr
  have s := deleteIn G y
  let U := N.lift s
  have ac := acyclic_subgraph hg s
  have root : bar G {y} y = ∅ := by simp [bar]
  have e (z : Tag.Vec card) :
      Tag.pathRatio U t y (R 2) (R 3) z =
      P N {t} (R 2) z * (kernel N {y} (R 2) (R 3) z / P N {y} ∅ z) := by
    have m : marg (Tag.rest U y) ({t} ∪ ({y} ∪ R 2)) z =
        marg N.joint ({t} ∪ ({y} ∪ R 2)) z / P N {y} ∅ z := by
      rw [rootMass N ac root,rootFactor N root (by simp),mul_div_cancel_right₀ _ (N.pos _ _ _).ne']
      rfl
    rw [Tag.pathRatio,m,show P N {t} (R 2) z = cond N.joint {t} (R 2) z from rfl,← SetTools.markov ac N (sepRoot hg hr hv) z]
    change _ / marg N.joint ({y} ∪ R 2) z * kernel N {y} (R 2) (R 3) z = _
    rw [cond]
    ring
  apply normalizedRatio N ya yb
  intro u
  have h := Tag.pathRatioFixed U hg hr hv path x u
  have eq : P N {t} (R 2) (Function.update x y u) = P N {t} (R 2) x :=
    cond_congr N.joint _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi (by simp [ne.symm,ya])) _ _
  rw [e,e,eq] at h
  exact mul_left_cancel₀ (Ppos N _ _ _).ne' h

theorem sepIntersect (ya : y ∉ A) (yb : y ∉ B) (d : Disjoint A B)
    (h : ∀ a ∈ A, DSep G {y} {a} ((A \ {a}) ∪ B)) : DSep G {y} A B := by
  classical
  choose! P ht ha he using fun a aa => Adj.moral_region G (h a aa)
  let Q (i) := ∀ a ∈ A, P a i
  have qa (i) (hi : i ∈ A) : ¬ Q i := fun u =>
    ha i hi i (mem_singleton_self _) (by simp [disjoint_left.mp d hi]) (u i hi)
  apply Adj.sep_coloring Q
  · intro i hi a aa
    obtain rfl := mem_singleton.mp hi
    exact ht a aa _ (mem_singleton_self _) (by simp [ya,yb])
  · exact qa
  intro c hc
  have f (i) (hi : i ∈ insert c (G c)) (ni : i ∉ B)
      (j) (hj : j ∈ insert c (G c)) (nj : j ∉ B) (q : Q i) : Q j := by
    have ia : i ∉ A := fun e => qa i e q
    have step (a) (aa : a ∈ A) (n : j ∉ A \ {a}) : P a j := by
      have e : {y} ∪ {a} ∪ ((A \ {a}) ∪ B) = {y} ∪ A ∪ B := by
        rw [union_assoc,← union_assoc {a},singleton_union a,← erase_eq,insert_erase aa,union_assoc]
      apply he a aa c (e.symm ▸ hc) i hi (by simp [ia,ni]) j hj (by simp [n,nj]) (q _ aa)
    by_cases ja : j ∈ A
    · exact (ha j ja j (mem_singleton_self _) (by simp [nj]) (step _ ja (by simp))).elim
    exact fun a aa => step a aa (by simp [ja])
  exact fun i hi ni j hj nj => ⟨f i hi ni j hj nj,f j hj nj i hi ni⟩

theorem outcomeSep (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (path : Reaches (under G (R 2)) t y) :
    DSep (bar G {y}) {y} (R 2) (R 3) := by
  obtain ⟨_,_,_,ya,yb,d⟩ := Adj.apart hr
  apply sepIntersect ya yb d
  intro a ha
  apply DSep.symm
  apply restrictedSep (acyclic_subgraph hg (deleteIn G y)) (rootRestricts hg hr hv path)
    (empty_subset _) subset_union_right _ (by simp [ya,yb])
  rw [← insert_union,← erase_eq,insert_erase ha]

end

/- Only the identity just proved is extended to nonnegative tables.
Mix each table with a uniform distribution and take a right-hand
limit where all the required denominators are strictly positive. -/
open IdTheory Finset SetTools
set_option maxHeartbeats 1800000
noncomputable section
open Tag (Vec pathRatio)
open Tag.Wide (Lim)

structure Closed {n : ℕ} (G : Graph (Fin n)) (c : Fin n → ℕ) where
  tab : ∀ i, Vec c → Fin (c i) → ℝ
  loc : ∀ i x w, (∀ j ∈ G i, x j = w j) → tab i x = tab i w
  nn : ∀ i x v, 0 ≤ tab i x v
  nm : ∀ i x, ∑ v, tab i x v = 1

namespace Closed
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} {c : Fin n → ℕ} (N : Closed G c)

def smooth (u : ℝ) (i : Fin n) (x : Vec c) (v : Fin (c i)) :=
  (1 + u * (-1)) * N.tab i x v + u * (1 / (c i : ℝ))
def law (u : ℝ) (x : Vec c) := ∏ i, N.smooth u i x (x i)
def cut (u : ℝ) (y : Fin n) (x : Vec c) := ∏ i ∈ univ.erase y, N.smooth u i x (x i)
def avg (u : ℝ) (y : Fin n) (A B : Finset (Fin n)) (x : Vec c) :=
  ∑ w ∈ off B x, cond (N.law u) B ∅ w * cond (N.law u) {y} (A ∪ B) w
def quotient (u : ℝ) (t y : Fin n) (A B : Finset (Fin n)) (x : Vec c) :=
  marg (N.cut u y) ({t} ∪ ({y} ∪ A)) x / marg (N.law u) ({y} ∪ A) x * N.avg u y A B x

def positive {u : ℝ} (pu : 0 < u) (hu : u < 1) : Model G (fun i => Fin (c i)) where
  cpt := N.smooth u
  local_ := by
    intro i x w h
    funext v;rw [smooth,smooth,N.loc i x w h]
  pos := by
    intro i x v
    have h : 0 < (c i : ℝ) := Nat.cast_pos.mpr (Fin.pos v)
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith : 0 ≤ 1 + u * (-1)) (N.nn i x v))
      (mul_pos pu (div_pos one_pos h))
  norm := by
    intro i x
    have h : 0 < (c i : ℝ) := Nat.cast_pos.mpr (Fin.pos (x i))
    simp only [smooth,sum_add_distrib,← mul_sum,N.nm,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    rw [mul_one_div_cancel h.ne']
    ring

theorem smoothLim (i x v) : Lim (fun u => N.smooth u i x v) (N.smooth 0 i x v) :=
  (((Lim.const _).add (Lim.var.mul (Lim.const _))).mul (Lim.const _)).add
    (Lim.var.mul (Lim.const _))

theorem quotientLim {A B : Finset (Fin n)}
    (p0 : ∀ w, 0 < marg (N.law 0) ∅ w)
    (pab : ∀ w, 0 < marg (N.law 0) (A ∪ B) w)
    (pya : ∀ w, 0 < marg (N.law 0) ({y} ∪ A) w)
    (x : Vec c) :
    Lim (fun u => N.quotient u t y A B x) (N.quotient 0 t y A B x) := by
  have m (S z) : Lim (fun u => marg (N.law u) S z) (marg (N.law 0) S z) := by
    apply Lim.sum;intro w
    apply Lim.prod;intro i
    exact N.smoothLim _ _ _
  apply Lim.mul
  · apply Lim.div _ (m _ _) (pya _)
    apply Lim.sum;intro w
    apply Lim.prod;intro i
    exact N.smoothLim _ _ _
  apply Lim.sum;intro w
  exact ((m _ _).div (m _ _) (p0 _)).mul ((m _ _).div (m _ _) (pab _))

theorem fixed (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (path : Reaches (under G (R 2)) t y)
    (p0 : ∀ w, 0 < marg (N.law 0) ∅ w)
    (pab : ∀ w, 0 < marg (N.law 0) (R 2 ∪ R 3) w)
    (pya : ∀ w, 0 < marg (N.law 0) ({y} ∪ R 2) w) (x : Vec c) (v : Fin (c y)) :
    N.quotient 0 t y (R 2) (R 3) (Function.update x y v) =
    N.quotient 0 t y (R 2) (R 3) x :=
  (N.quotientLim p0 pab pya _).eq (N.quotientLim p0 pab pya _)
    fun _ pu hu => Tag.pathRatioFixed (N.positive pu hu) hg hr hv path x v

end Closed
end

/- If Y reaches A then the separation just proved forces a path from Y
to some b in B whose interior avoids both A and B. Send a copy of Y
along that path as an extra coordinate. The outcome is then determined
by B, and every assignment of A and B still has positive probability. -/
open IdTheory Finset SetTools
set_option maxHeartbeats 1200000
section
variable {n : ℕ} {G : Graph (Fin n)} {t y a b : Fin n} {A B : Finset (Fin n)}

structure Wire (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) where
  b : Fin n
  S : Finset (Fin n)
  bs : b ∈ S
  bb : b ∈ B
  ts : t ∉ S
  ys : y ∉ S
  sa : Disjoint S A
  sb : ∀ i ∈ S, i ∈ B → i = b
  prev : ∀ i ∈ S, ∃ j ∈ G i, j = y ∨ j ∈ S

theorem noDir (h : DSep G {y} A B) (yb : y ∉ B) (ab : Disjoint A B)
    (aa : a ∈ A) (p : Reaches (under G B) y a) : False := by
  obtain ⟨P,hx,hz,he⟩ := Adj.moral_region G h
  apply hz a aa (disjoint_left.mp ab aa)
  have aux (i) (r : Reaches (under G B) y i) (iB : i ∉ B)
      (ia : i ∈ ancestors G ({y} ∪ A ∪ B)) : P i := by
    induction r with
    | refl => exact hx _ (mem_singleton_self _) yb
    | @tail j i _ e ih =>
      obtain ⟨u,v⟩ := mem_sdiff.mp e
      exact he i ia j (mem_insert_of_mem u) v i (mem_insert_self _ _) iB
        (ih v (paClosed _ _ ia u))
  exact aux _ p (disjoint_left.mp ab aa) (ancSelf G _ (by simp [aa]))

theorem makeWire (hg : Acyclic G) (ty : t ≠ y) (_ya : y ∉ A) (yb : y ∉ B)
    (ab : Disjoint A B) (path : Reaches G t y) (anc : y ∈ ancestors G A)
    (sep : DSep (bar G {y}) {y} A B) : Nonempty (Wire G t y A B) := by
  obtain ⟨a,aa,p⟩ := anc_iff_reaches.mp anc
  let J := under G (A ∪ B)
  have step (i) (h : Reaches G y i) : Reaches J y i ∨ ∃ j ∈ A ∪ B, Reaches J y j := by
    induction h with
    | refl => exact Or.inl .refl
    | @tail j i _ e ih =>
      rcases ih with u|u
      · by_cases r : j ∈ A ∪ B
        · exact Or.inr ⟨j,r,u⟩
        exact Or.inl (u.tail (mem_sdiff.mpr ⟨e,r⟩))
      exact Or.inr u
  have reach : ∃ i ∈ A ∪ B, Reaches J y i := (step a p).elim
    (fun u => ⟨a,mem_union_left _ aa,u⟩) id
  obtain ⟨b,hb,r⟩ := reach
  have jg := Adj.sub_under G (A ∪ B)
  have nb : b ∉ A := by
    intro h
    have u : Reaches (under (bar G {y}) B) y b := by
      have q := bar_reaches_from (acyclic_subgraph hg jg) r
      refine reaches_sub ?_ q
      intro i j e
      by_cases iy : i = y
      · simp [bar,iy] at e
      simp [under,bar,iy] at e ⊢
      tauto
    exact noDir sep yb ab h u
  have bb := (mem_union.mp hb).resolve_left nb
  classical
  let S := univ.filter fun i => Reaches J y i ∧ i ≠ y ∧ i ∉ A ∧ (i ∈ B → i = b)
  have sm (i) : i ∈ S ↔ Reaches J y i ∧ i ≠ y ∧ i ∉ A ∧ (i ∈ B → i = b) := by simp [S]
  refine ⟨b,S,(sm b).mpr ⟨r,ne_of_mem_of_not_mem bb yb,nb,fun _ => rfl⟩,bb,?_,?_,?_,?_,?_⟩
  · intro h
    exact reaches_asymm_of_ne hg path ty.symm (reaches_sub jg ((sm _).mp h).1)
  · exact fun h => ((sm _).mp h).2.1 rfl
  · exact disjoint_left.mpr fun i hi => ((sm i).mp hi).2.2.1
  · exact fun i hi => ((sm i).mp hi).2.2.2
  intro i hi
  obtain ⟨u,ne,_⟩ := (sm i).mp hi
  rcases u.cases_tail with e|⟨j,s,e⟩
  · exact (ne e).elim
  obtain ⟨g,nn⟩ := mem_sdiff.mp e
  simp only [mem_union,not_or] at nn
  refine ⟨j,g,or_iff_not_imp_left.mpr fun nj => (sm j).mpr ⟨s,nj,nn.1,?_⟩⟩
  exact fun h => (nn.2 h).elim
end

open IdTheory Finset SetTools
set_option maxHeartbeats 1600000
namespace Wire
noncomputable section
open Tag (Vec)
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}
  (W : Wire G t y A B) {c : Fin n → ℕ}

def extra (c : Fin n → ℕ) (i : Fin n) := if i ∈ W.S then c y else 1
def sizes (c : Fin n → ℕ) (i : Fin n) := Fintype.card (Fin (c i) × Fin (W.extra c i))
def code (c : Fin n → ℕ) (i : Fin n) : Fin (c i) × Fin (W.extra c i) ≃ Fin (W.sizes c i) :=
  Fintype.equivFin _

def put (c : Fin n → ℕ) (i : Fin n) (v : Fin (c y)) : Fin (W.extra c i) :=
  if h : i ∈ W.S then Fin.cast (by simp [extra,h]) v else
    ⟨0,by simp [extra,h]⟩
def readAt (c : Fin n → ℕ) (i : Fin n) (hi : i ∈ W.S) (v : Fin (W.sizes c i)) : Fin (c y) :=
  Fin.cast (by simp [extra,hi]) ((W.code c i).symm v).2

def base (w : Vec (W.sizes c)) : Vec c := fun i => ((W.code c i).symm (w i)).1
def embed (x : Vec c) : Vec (W.sizes c) := fun i => W.code c i (x i,W.put c i (x y))

theorem proj (x : Vec c) : W.base (W.embed x) = x := by
  funext i; simp [base,embed]

theorem readEmbed {i} (hi : i ∈ W.S) (x : Vec c) :
    W.readAt c i hi (W.embed x i) = x y := by
  simp [readAt,embed,put,hi]

theorem outside {i} (hi : i ∉ W.S) (x : Vec c) (w : Vec (W.sizes c)) :
    W.embed x i = w i ↔ x i = W.base w i := by
  rw [embed,← Equiv.eq_symm_apply]
  have h : Subsingleton (Fin (W.extra c i)) := by simp [extra,hi];infer_instance
  exact ⟨fun u => congrArg Prod.fst u,fun e => Prod.ext e (Subsingleton.elim _ _)⟩

theorem inside {i} (hi : i ∈ W.S) (x : Vec c) (w : Vec (W.sizes c)) :
    W.embed x i = w i ↔ x i = W.base w i ∧ x y = W.readAt c i hi (w i) := by
  constructor
  · intro h
    rw [← W.readEmbed hi x,h]
    exact ⟨by simpa [base,embed] using congrArg (fun v => ((W.code c i).symm v).1) h,rfl⟩
  rintro ⟨h,e⟩
  rw [embed,← Equiv.eq_symm_apply]
  apply Prod.ext h
  simp [e,readAt,put,hi]

def relay (w : Vec (W.sizes c)) (i : Fin n) : Fin (W.extra c i) :=
  if hi : i ∈ W.S then
    let j := (W.prev i hi).choose
    if e : j = y then W.put c i (W.base w y) else
      W.put c i (W.readAt c j ((W.prev i hi).choose_spec.2.resolve_left e) (w j))
  else ⟨0,by simp [extra,hi]⟩

theorem relayLocal (i) (w z : Vec (W.sizes c)) (h : ∀ j ∈ G i, w j = z j) :
    W.relay w i = W.relay z i := by
  unfold relay
  by_cases hi : i ∈ W.S
  · simp only [dite_eq_left hi]
    have g := (W.prev i hi).choose_spec.1
    split
    · next e => simp [base,h y (e ▸ g)]
    · rw [h _ g]
  simp only [dite_eq_right hi]

theorem relayEmbed (x : Vec c) (i) : W.relay (W.embed x) i = W.put c i (x y) := by
  unfold relay
  by_cases hi : i ∈ W.S
  · simp only [dite_eq_left hi,W.proj,W.readEmbed]
    split <;> rfl
  simp [hi,put]

def model (M : Model G (fun i => Fin (c i))) : Closed G (W.sizes c) where
  tab i w v := let u := (W.code c i).symm v
               if u.2 = W.relay w i then M.cpt i (W.base w) u.1 else 0
  loc := by
    intro i w z h
    have e := M.local_ i (W.base w) (W.base z) (by intro j hj; simp [base,h j hj])
    simp only [e,W.relayLocal i w z h]
  nn := by
    intro i w v; dsimp only
    split
    · exact (M.pos _ _ _).le
    exact le_rfl
  nm := by
    intro i w
    rw [← Equiv.sum_comp (W.code c i)]
    simp [Fintype.sum_prod_type,M.norm]

theorem matchAll (hg : Acyclic G) (w : Vec (W.sizes c))
    (h : ∀ i, ((W.code c i).symm (w i)).2 = W.relay w i) : W.embed (W.base w) = w := by
  obtain ⟨rank,hr⟩ := hg
  funext i
  induction i using (measure rank).wf.induction with
  | h i ih =>
    have u := W.relayLocal i (W.embed (W.base w)) w (fun j hj => ih j (hr i j hj))
    rw [W.relayEmbed] at u
    rw [embed,← Equiv.eq_symm_apply]
    exact Prod.ext rfl (u.trans (h i).symm)

variable (M : Model G (fun i => Fin (c i)))

theorem tabEmbed (x : Vec c) (i) :
    (W.model M).smooth 0 i (W.embed x) (W.embed x i) = M.cpt i x (x i) := by
  have e := W.relayEmbed x i
  have u : (W.code c i).symm (W.embed x i) = (x i,W.put c i (x y)) :=
    Equiv.symm_apply_apply _ _
  simp [Closed.smooth,model,W.proj,e,u]

theorem offSupport (hg : Acyclic G) (w : Vec (W.sizes c)) (hw : W.embed (W.base w) ≠ w) :
    ∃ i, i ≠ y ∧ (W.model M).smooth 0 i w (w i) = 0 := by
  have nh := mt (W.matchAll hg w) hw
  push Not at nh
  obtain ⟨i,h⟩ := nh
  have ne : i ≠ y := by
    rintro rfl
    have hs : Subsingleton (Fin (W.extra c i)) := by simp [extra,W.ys];infer_instance
    exact h (Subsingleton.elim _ _)
  exact ⟨i,ne,by simp [Closed.smooth,model,h]⟩

end
end Wire

open IdTheory Finset SetTools
set_option maxHeartbeats 1600000
namespace Wire
noncomputable section
open Tag (Vec)
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}
  (W : Wire G t y A B) {c : Fin n → ℕ}
  (M : Model G (fun i => Fin (c i))) {K : Finset (Fin n)}

open Adj (agree mem_agree marg_eq_agree)
theorem lawE (x : Vec c) : (W.model M).law 0 (W.embed x) = M.joint x := by
  simp only [Closed.law,tabEmbed,Model.joint]
theorem lawZ (hg : Acyclic G) (w : Vec (W.sizes c)) (hw : W.embed (W.base w) ≠ w) :
    (W.model M).law 0 w = 0 := by
  obtain ⟨i,_,e⟩ := W.offSupport M hg _ hw
  exact prod_eq_zero (mem_univ i) e
theorem cutE (x : Vec c) : (W.model M).cut 0 y (W.embed x) = Tag.rest M y x := by
  simp only [Closed.cut,tabEmbed,Tag.rest]
theorem cutZ (hg : Acyclic G) (w : Vec (W.sizes c)) (hw : W.embed (W.base w) ≠ w) :
    (W.model M).cut 0 y w = 0 := by
  obtain ⟨i,ne,e⟩ := W.offSupport M hg _ hw
  exact prod_eq_zero (mem_erase.mpr ⟨ne,mem_univ _⟩) e

theorem margCore (f : Vec (W.sizes c) → ℝ) (g : Vec c → ℝ)
    (e : ∀ x, f (W.embed x) = g x) (z : ∀ w, W.embed (W.base w) ≠ w → f w = 0)
    (d : Disjoint W.S K) (w : Vec (W.sizes c)) :
    marg f K w = marg g K (W.base w) := by
  have ha (x) : W.embed x ∈ agree K w ↔ x ∈ agree K (W.base w) := by
    rw [mem_agree,mem_agree]
    exact forall₂_congr fun i hi => W.outside (disjoint_right.mp d hi) x w
  rw [marg_eq_agree,marg_eq_agree]
  let D := agree K (W.base w)
  have s : D.image W.embed ⊆ agree K w := by
    intro u hu;obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact (ha _).mpr hx
  rw [← sum_subset s (by
    intro v hv nv
    apply z v
    intro q
    exact nv (mem_image.mpr ⟨W.base v,(ha _).mp (q.symm ▸ hv),q⟩))]
  rw [sum_image (by
    intro x _ z _ h
    simpa only [W.proj] using congrArg W.base h)]
  exact sum_congr rfl fun i _ => e i

theorem obs (hg : Acyclic G) (d : Disjoint W.S K) (w : Vec (W.sizes c)) :
    marg ((W.model M).law 0) K w = marg M.joint K (W.base w) :=
  W.margCore _ _ (W.lawE M) (W.lawZ M hg) d w

theorem positiveOn (hg : Acyclic G) (ya : y ∉ A) (yb : y ∉ B)
    (sub : K ⊆ A ∪ B) (w : Vec (W.sizes c)) : 0 < marg ((W.model M).law 0) K w := by
  let x := Function.update (W.base w) y (W.readAt c W.b W.bs (w W.b))
  have ok : W.embed x ∈ agree K w := by
    apply mem_agree.mpr
    intro i hi
    have iK := sub hi
    have iy : i ≠ y := ne_of_mem_of_not_mem iK (by simp [ya,yb])
    have e : x i = W.base w i := Function.update_of_ne iy _ _
    by_cases h : i ∈ W.S
    · have hb := (mem_union.mp iK).resolve_left (disjoint_left.mp W.sa h)
      have q := W.sb i h hb
      subst i
      exact (W.inside h x w).mpr ⟨e,Function.update_self _ _ _⟩
    exact (W.outside h x w).mpr e
  rw [marg_eq_agree]
  apply sum_pos' _ ⟨W.embed x,ok,by rw [W.lawE];exact Adj.joint_pos _ _⟩
  intro z _
  by_cases hz : W.embed (W.base z) = z
  · rw [← hz,W.lawE]; exact (Adj.joint_pos M _).le
  rw [W.lawZ M hg z hz]

theorem determined (hg : Acyclic G) (ya : y ∉ A) (yb : y ∉ B)
    (sub : K ⊆ A ∪ B) (hb : W.b ∈ K) (w : Vec (W.sizes c)) :
    cond ((W.model M).law 0) {y} K w =
    if W.base w y = W.readAt c W.b W.bs (w W.b) then 1 else 0 := by
  let f := (W.model M).law 0
  have e (z) (hz : z ∈ agree K w) (nz : f z ≠ 0) :
      z y = w y ↔ W.base w y = W.readAt c W.b W.bs (w W.b) := by
    have h : W.embed (W.base z) = z := Classical.byContradiction fun ne => nz (W.lawZ M hg z ne)
    have q := ((W.inside W.bs (W.base z) w).mp (by rw [h,mem_agree.mp hz W.b hb])).2
    have r := W.outside W.ys (W.base z) w
    rw [h,q] at r
    exact r.trans eq_comm
  have r : agree ({y} ∪ K) w = (agree K w).filter (fun z => z y = w y) := by
    ext; simp [mem_agree,and_comm]
  rw [cond,div_eq_iff (W.positiveOn M hg ya yb sub w).ne',marg_eq_agree,marg_eq_agree,r,
    sum_filter,mul_sum]
  apply sum_congr rfl
  intro z hz
  by_cases nz : f z = 0
  · change (if z y = w y then f z else 0) = _ * f z
    simp [nz]
  simp only [e z hz nz]
  split <;> simp

theorem avgE (hg : Acyclic G) (ya : y ∉ A) (yb : y ∉ B) (w : Vec (W.sizes c)) :
    (W.model M).avg 0 y A B w = P M {y} ∅ (W.base w) := by
  have ds : Disjoint W.S {y} := by simp [W.ys]
  have dy : Disjoint B {y} := by simp [yb]
  have f (v) : marg ((W.model M).law 0) ∅ v = 1 := by
    rw [W.obs M hg (disjoint_empty_right _),totalMass M hg]
  rw [P,cond,union_empty,totalMass M hg,div_one,← W.obs M hg ds,← sum_marg_set _ dy]
  apply sum_congr rfl
  intro z _
  have e : cond ((W.model M).law 0) {y} (A ∪ B) z = cond ((W.model M).law 0) {y} B z := by
    rw [W.determined M hg ya yb Subset.rfl (mem_union_right _ W.bb),
      W.determined M hg ya yb subset_union_right W.bb]
  rw [e,cond,union_empty,f,div_one,cond,mul_div_cancel₀ _ (W.positiveOn M hg ya yb subset_union_right z).ne',
    union_comm B]
end
end Wire

/- The extra coordinates leave the two margins in the ratio unchanged,
while the average over B now gives P(y). Dividing the two identities
and normalizing shows Q(y | a) = P(y) in the original model too. -/
open IdTheory Finset SetTools
set_option maxHeartbeats 1600000
namespace Wire
noncomputable section
open Tag (Vec)
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}
  (W : Wire G t y A B) {c : Fin n → ℕ}
  (M : Model G (fun i => Fin (c i))) {R : Fin 4 → Finset (Fin n)}

def remass (t y : Fin n) (A : Finset (Fin n)) (x : Vec c) :=
  marg (Tag.rest M y) ({t} ∪ ({y} ∪ A)) x / marg M.joint ({y} ∪ A) x

theorem remassPos (t y : Fin n) (A : Finset (Fin n)) (x : Vec c) :
    0 < remass M t y A x := by
  have h (z) : 0 < Tag.rest M y z := prod_pos (fun _ _ => M.pos _ _ _)
  exact div_pos (marg_pos (fun z => (h z).le) _ (h _)) (joint_pos M _ _)

theorem quotientE (hg : Acyclic G) (ya : y ∉ A) (yb : y ∉ B) (z : Vec (W.sizes c)) :
    (W.model M).quotient 0 t y A B z =
      remass M t y A (W.base z) * P M {y} ∅ (W.base z) := by
  have d : Disjoint W.S ({y} ∪ A) := dj (by simp [W.ys]) W.sa
  have dt : Disjoint W.S ({t} ∪ ({y} ∪ A)) := dj (by simp [W.ts]) d
  rw [Closed.quotient,W.avgE M hg ya yb,
    W.margCore _ _ (W.cutE M) (W.cutZ M hg) dt,W.obs M hg d,remass]

theorem forceMarginal (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (path : Reaches (under G (R 2)) t y) (W : Wire G t y (R 2) (R 3)) :
    Restricts G y (R 2) (R 3) ∅ := by
  intro c M
  funext x
  obtain ⟨_,_,_,ya,yb,_⟩ := Adj.apart hr
  have p0 (w) : 0 < marg ((W.model M).law 0) ∅ w := by
    rw [W.obs M hg (disjoint_empty_right _)]
    exact joint_pos _ _ _
  have py (w) : 0 < marg ((W.model M).law 0) ({y} ∪ R 2) w := by
    rw [W.obs M hg (dj (by simp [W.ys]) W.sa)]
    exact joint_pos _ _ _
  apply normalizedRatio M ya yb
  intro v
  let z := Function.update x y v
  have m := (W.model M).fixed hg hr hv path p0 (W.positiveOn M hg ya yb Subset.rfl) py
    (W.embed x) (W.embed z y)
  have e : W.base (Function.update (W.embed x) y (W.embed z y)) = z := by
    funext i
    by_cases h : i = y
    · subst i; simp [base,embed]
    simp [base,embed,Function.update_of_ne h,z]
  rw [W.quotientE M hg ya yb,W.quotientE M hg ya yb,e,W.proj] at m
  have q : remass M t y (R 2) z * kernel M {y} (R 2) (R 3) z =
      remass M t y (R 2) x * kernel M {y} (R 2) (R 3) x :=
    Tag.pathRatioFixed M hg hr hv path x v
  have mulD (w) : kernel M {y} (R 2) (R 3) w / P M {y} ∅ w =
      (remass M t y (R 2) w * kernel M {y} (R 2) (R 3) w) /
      (remass M t y (R 2) w * P M {y} ∅ w) :=
    (mul_div_mul_left _ _ (remassPos M _ _ _ w).ne').symm
  rw [mulD z,mulD x,q,m]
end
end Wire

/- Delete outgoing arrows at Y to apply both kernel identities in one
graph. Completeness gives separation of Y from A there. Conditioning on
Y in the original graph then separates T from A, as needed for removal. -/
open IdTheory Finset SetTools
set_option maxHeartbeats 1500000
section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A : Finset (Fin n)}
  {R : Fin 4 → Finset (Fin n)}

theorem conditionOnY (path : Reaches (under G {y}) t y)
    (h : DSep (under G {y}) {y} A ∅) : DSep G {t} A {y} := by
  let J := under G {y}
  let L := ancestors J ({y} ∪ A ∪ ∅)
  have ys : y ∈ L := ancSelf J _ (by simp)
  have ts : t ∈ L := anc_iff_reaches.mpr ⟨y,by simp,path⟩
  have sub : ∀ i ∈ ancestors G ({t} ∪ A ∪ {y}), i ∈ L := by
    apply Adj.back_prop
    · intro i hi
      simp only [mem_union,mem_singleton] at hi
      rcases hi with (rfl|a)|rfl
      · exact ts
      · exact ancSelf J _ (by simp [a])
      · exact ys
    intro i hi j hj
    by_cases e : j = y
    · rwa [e]
    exact paClosed J _ hi (mem_sdiff.mpr ⟨hj,by simp [e]⟩)
  obtain ⟨P,py,pa,step⟩ := Adj.moral_region _ h
  have pr (i) (r : Reaches J i y) : P i := by
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl => exact py _ (mem_singleton_self _) (notMem_empty _)
    | @head j k e p ih =>
      have kL : k ∈ L := anc_iff_reaches.mpr ⟨y,by simp,p⟩
      exact step _ kL _ (mem_insert_self _ _) (notMem_empty _) j (mem_insert_of_mem e)
        (notMem_empty _) ih
  apply Adj.sep_coloring P
  · intro i hi;rw [mem_singleton.mp hi]; exact pr _ path
  · exact fun i hi => pa i hi (notMem_empty _)
  intro c hc i hi ni j hj nj
  have lift (u) (hu : u ∈ insert c (G c)) (nu : u ∉ ({y} : Finset _)) :
      u ∈ insert c (J c) := by simpa [J,under,nu] using hu
  exact ⟨step c (sub _ hc) _ (lift _ hi ni) (notMem_empty _) _ (lift _ hj nj) (notMem_empty _),
    step c (sub _ hc) _ (lift _ hj nj) (notMem_empty _) _ (lift _ hi ni) (notMem_empty _)⟩

theorem restrictTreatment (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (path : Reaches (under G (R 2)) t y)
    (h : Restricts G y (R 2) (R 3) ∅) :
    DSep G {t} (R 2) {y} := by
  let J := under G {y}
  have s : J.Sub G := Adj.sub_under G _
  have hJ := acyclic_subgraph hg s
  have vJ : SetFormula.ValidAll J (F.bindSets R) t y := fun c => (hv c).anti s
  have pathJ : Reaches (under J (R 2)) t y := by
    have p : Reaches (under (under G (R 2)) {y}) t y :=
      reach_cut_out path fun _ e => mem_parent_no_reverse (acyclic_subgraph hg (Adj.sub_under G _)) e
    have e : under (under G (R 2)) {y} = under J (R 2) := by
      funext i;ext j;simp [J,under];tauto
    rwa [e] at p
  have ya := (Adj.apart hr).2.2.2.1
  have ny : y ∉ ancestors J (R 2) := by
    intro a
    obtain ⟨i,hi,r⟩ := anc_iff_reaches.mp a
    have e : i = y := no_out_reaches (K := J) (by simp [J,under]) r
    exact ya (e ▸ hi)
  have k := Tag.exactPath hJ hr vJ pathJ ny
  apply conditionOnY (reaches_sub (Adj.sub_under J _) pathJ)
  apply Adj.completeSep (by simp [ya]) (disjoint_empty_right _) (disjoint_empty_right _)
  intro M w
  have e : P M {y} (R 2) = P M {y} ∅ := (k _ M).symm.trans (h _ (M.lift s))
  rw [union_empty]
  exact congrFun e w

theorem pathCaseProof : PathCase := by
  intro n G R t y hg hr hv _ _ _ path _ _ _
  by_cases ny : y ∈ ancestors G (R 2)
  · obtain ⟨ne,_,_,ya,yb,d⟩ := Adj.apart hr
    obtain ⟨W⟩ := makeWire hg ne ya yb d (reaches_sub (Adj.sub_under G _) path) ny
      (outcomeSep hg hr hv path)
    have h := Wire.forceMarginal hg hr hv path W
    refine ⟨∅,empty_subset _,?_,h⟩
    rw [sdiff_empty,empty_union]
    exact restrictTreatment hg hr hv path h
  refine ⟨R 2,Subset.rfl,?_,Tag.exactPath hg hr hv path ny⟩
  rw [sdiff_self]
  exact sepEmpty _ _ _

theorem necessary : Formula.SetNecessary F H := necessary_of_pathCase pathCaseProof
end


end IdTheory.Discovered.Shape34

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape34.F IdTheory.Discovered.Shape34.H :=
  IdTheory.Discovered.Shape34.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape34.F IdTheory.Discovered.Shape34.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape34.necessary

#print axioms IdTheory.Discovered.Shape34.necessary
